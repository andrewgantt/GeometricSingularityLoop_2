#!/usr/bin/env python3
import math
import mpmath as mp

mp.mp.dps = 60

def run_audit():
    def xi(s):
        if s == 0 or s == 1:
            return mp.mpf("0.5")
        return mp.mpf("0.5") * s * (s - 1) * (mp.pi ** (-s / 2)) * mp.gamma(s / 2) * mp.zeta(s)
    coeffs = mp.taylor(lambda s: mp.log(xi(s)), mp.mpf("0"), 6)
    sigmas = {m: -m * coeffs[m] for m in range(1, 7)}
    lambdas = {n: sum(((-1) ** (j - 1)) * math.comb(n, j) * sigmas[j] for j in range(1, n + 1)) for n in range(1, 7)}
    bounds = {
        1: (mp.mpf("0.0230"), mp.mpf("0.0232")),
        2: (mp.mpf("-0.0463"), mp.mpf("-0.0460")),
        3: (mp.mpf("-0.0002"), mp.mpf("0.0000")),
        4: (mp.mpf("0.0000"), mp.mpf("0.0002")),
        5: (mp.mpf("-0.0001"), mp.mpf("0.0001")),
        6: (mp.mpf("-0.0001"), mp.mpf("0.0001")),
    }
    for m, (lo, hi) in bounds.items():
        assert lo <= sigmas[m] <= hi, f"sigma_{m} out of bounds"
        print(f"sigma_{m} = {mp.nstr(sigmas[m], 12)} in [{lo}, {hi}] [OK]")
    for n in range(1, 7):
        assert lambdas[n] > 0, f"lambda_{n} <= 0"
        print(f"lambda_{n} = {mp.nstr(lambdas[n], 12)} > 0 [OK]")
    print("ALL v1.5.0 SPECTRAL & CUMULANT AUDITS PASSED.")

if __name__ == "__main__":
    run_audit()
