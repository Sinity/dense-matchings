#!/usr/bin/env python3
# Copyright 2026 Sinity. SPDX-License-Identifier: Apache-2.0
"""Checks for Section 2 of "Perfect matchings in random graphs and in cubic graphs, and edge colourings". Standard library only, a few seconds.

S(n) = sum_{r>=1} sum_{k=r+1}^{U} n^{k+r}/(k! r!) sum_{s=r+8}^{kr} C(kr,s) (L/n)^s n^{-k},  L = log n.
1. Exact rational check, for small parameters, of the rewriting of one term used in Section 2.
2. The single term r = floor(e^2 L), k = r+1, s = r+8 divided by sqrt(e) (2 pi)^{-3/2} n^{e^2-8} L^8 r^{11/2} tends to 1.
3. The sum over the window around r = e^2 L, k <= r+40, s <= r+10, divided by e^{25/2}/(2 pi) n^{e^2-8} L^14,
   with and without the second-order factor 1 + (e - 131/6)/(e^2 L).  Floating point in logarithms; a diagnostic only.
"""
from fractions import Fraction
from math import comb, e, exp, factorial, floor, fsum, lgamma, log, pi, prod, sqrt


def exact_rewrite():
    n, L = 101, 3
    for r in range(1, 9):
        for k in range(r + 1, 14):
            s = r + 8
            if k * r < s:
                continue
            term = Fraction(n ** (k + r), factorial(k) * factorial(r)) * comb(k * r, s) * Fraction(L, n) ** s / n ** k
            P = Fraction(prod(k * r - j for j in range(s)), (k * r) ** s)
            other = Fraction(L ** 8, n ** 8) * Fraction(L ** r * (r * k) ** s, factorial(r) * factorial(k) * factorial(s)) * P
            assert term == other
            ratio_bound = Fraction(k * r * L, n * (s + 1))       # bound for consecutive s terms used in Section 2
            nxt = Fraction(n ** (k + r), factorial(k) * factorial(r)) * comb(k * r, s + 1) * Fraction(L, n) ** (s + 1) / n ** k
            assert nxt <= ratio_bound * term


def log_term(L, r, k, s):
    return (r - s) * L + s * log(L) + lgamma(k * r + 1) - lgamma(s + 1) - lgamma(k * r - s + 1) - lgamma(k + 1) - lgamma(r + 1)


def main():
    exact_rewrite()
    print("exact rewriting checked for r <= 8, k <= 13")
    print("  log n   single term / predicted   window sum / leading   with second-order factor")
    for L in (50.0, 100.0, 200.0, 400.0):
        lam = e * e * L
        log_scale = (e * e - 8) * L                                 # log of n^{e^2-8}
        r = floor(lam)
        single = exp(log_term(L, r, r + 1, r + 8) - log_scale - (0.5 - 1.5 * log(2 * pi) + 8 * log(L) + 5.5 * log(r)))
        log_main = log_scale + 12.5 - log(2 * pi) + 14 * log(L)
        lo, hi = max(1, int(lam - 14 * sqrt(lam))), int(lam + 14 * sqrt(lam))
        total = fsum(exp(log_term(L, rr, k, s) - log_main)
                     for rr in range(lo, hi + 1) for k in range(rr + 1, rr + 41) for s in range(rr + 8, rr + 11))
        second = total / (1 + (e - 131 / 6) / (e * e * L))
        print(f"  {L:5.0f}   {single:10.6f}                {total:10.6f}             {second:10.6f}")
        assert abs(second - 1) < 4 / L ** 2 * 50 and abs(single - 1) < 30 / L


if __name__ == "__main__":
    main()
