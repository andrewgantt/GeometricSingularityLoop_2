import os
import sys
import json
import urllib.request

TOKEN = os.environ.get("ZENODO_TOKEN", "").strip()
if not TOKEN:
    print("Error: ZENODO_TOKEN is missing.")
    sys.exit(1)

PUBLISH_NOW = False
API_URL = "https://" + "zenodo.org" + "/api/deposit/depositions"
WEB_UPLOAD_PREFIX = "https://" + "zenodo.org" + "/uploads/"
REPO_DIR = os.path.expanduser("~/Desktop/GeometricSingularityLoop")
FILES_TO_UPLOAD = [
    os.path.join(REPO_DIR, "preprint_11d_gtom", "gtom_11d_unified_preprint.pdf"),
    os.path.join(REPO_DIR, "preprint_11d_gtom", "gtom_11d_unified_preprint.tex"),
]

def api_request(url, method="GET", data=None, headers=None):
    req_headers = {"Authorization": f"Bearer {TOKEN}"}
    if headers:
        req_headers.update(headers)
    req = urllib.request.Request(url, data=data, headers=req_headers, method=method)
    with urllib.request.urlopen(req) as resp:
        return json.loads(resp.read().decode("utf-8"))

deposition = api_request(
    API_URL,
    method="POST",
    data=b"{}",
    headers={"Content-Type": "application/json"},
)
dep_id = deposition["id"]
bucket_url = deposition["links"]["bucket"]
reserved_doi = deposition["metadata"]["prereserve_doi"]["doi"]
print(f"==> Created Zenodo Deposition ID : {dep_id}")
print(f"==> Reserved Official Zenodo DOI : {reserved_doi}")

for fpath in FILES_TO_UPLOAD:
    if os.path.isfile(fpath):
        fname = os.path.basename(fpath)
        with open(fpath, "rb") as f:
            file_bytes = f.read()
        api_request(
            f"{bucket_url}/{fname}",
            method="PUT",
            data=file_bytes,
            headers={"Content-Type": "application/octet-stream"},
        )
        print(f"==> Uploaded: {fname}")
    else:
        print(f"==> Warning: File not found: {fpath}")

metadata = {
    "metadata": {
        "title": "General Theory of Mechanics (GTOM): An 11-Dimensional Bifurcated Complex Phase Framework, Covariant Field Coupling, and Superconducting Circuit QED Realization",
        "upload_type": "publication",
        "publication_type": "preprint",
        "publication_date": "2026-12-24",
        "version": "1.9.1",
        "license": "cc-by-4.0",
        "creators": [
            {
                "name": "Gantt, Andrew Casey",
                "affiliation": "Independent Researcher, USA",
            }
        ],
        "description": (
            "<p><strong>Preprint ID:</strong> <code>PREPRINT-2026-GSL-11D</code> (v1.9.1)</p>"
            "<p>An 11-dimensional restructuring of the General Theory of Mechanics (GTOM) grounded in bifurcated "
            "one-dimensional complex exponential (Euler) phase manifolds, covariant U(1) x Z2 gauge and Einstein-GTOM "
            "gravity, Dirac spinors, non-Abelian SU(2) x SU(3) color-singlet closure, unitary black hole Page curve "
            "dynamics, and a superconducting circuit QED spectroscopy protocol, verified in Lean 4 / Mathlib.</p>"
        ),
        "keywords": [
            "General Theory of Mechanics",
            "GTOM",
            "Bifurcated One-Dimensional Physics",
            "11-Dimensional Manifold",
            "Lean 4",
            "Circuit QED",
        ],
        "related_identifiers": [
            {"identifier": "10.5281/zenodo.24919222", "relation": "continues", "resource_type": "publication-preprint"},
            {"identifier": "10.5281/zenodo.25116801", "relation": "isSupplementedBy", "resource_type": "software"},
        ],
    }
}

api_request(
    f"{API_URL}/{dep_id}",
    method="PUT",
    data=json.dumps(metadata).encode("utf-8"),
    headers={"Content-Type": "application/json"},
)
print("==> Metadata attached.")

if PUBLISH_NOW:
    published = api_request(f"{API_URL}/{dep_id}/actions/publish", method="POST")
    final_doi = published["doi"]
    print(f"==> PUBLISHED LIVE! Official DOI: {final_doi}")
else:
    final_doi = reserved_doi
    print(f"==> Draft saved with reserved DOI: {final_doi}")
    print(f"==> Review/Publish in browser at: {WEB_UPLOAD_PREFIX}{dep_id}")

with open(os.path.join(REPO_DIR, ".latest_zenodo_doi"), "w") as out:
    out.write(final_doi)
