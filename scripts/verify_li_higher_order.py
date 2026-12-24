#!/usr/bin/env python3
import math, mpmath as mp
mp.mp.dps = 60
def run_audit():
    xi = lambda s: mp.mpf("0.5") if s in (0, 1) else mp.mpf("0.5")*s*(s-1)*(mp.pi**(-s/2))*mp.gamma(s/2)*mp.zeta(s)
    coeffs = mp.taylor(lambda s: mp.log(xi(s)), mp.mpf("0"), 6)
    sigmas = {m: -m * coeffs[m] for m in range(1, 7)}
    lambdas = {n: sum(((-1)**(j-1))*math.comb(n, j)*sigmas[j] for j in range(1, n+1)) for n in range(1, 7)}
    for n in range(1, 7):
        assert lambdas[n] > 0
        print(f"lambda_{n} = {mp.nstr(lambdas[n], 12)} > 0 [OK]")
    print("ALL v1.6.0 SPECTRAL AUDITS PASSED.")
if __name__ == "__main__":
    run_audit()
