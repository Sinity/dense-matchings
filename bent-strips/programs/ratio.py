#!/usr/bin/env python3
# Copyright 2026 Sinity. SPDX-License-Identifier: Apache-2.0
"""The table after Theorem 2.3 of "Domino tilings of bent strips and Latin squares with several symbols in a cell".

Floating point arithmetic with NumPy, independent of bend.py. Takes a second."""
import numpy as np


def path(m):
    """The numbers u_j and w_j of Section 2.1."""
    angle = np.pi * np.arange(1, m // 2 + 1) / (m + 1)
    return 2 * np.cos(angle), 4 / (m + 1) * np.sin(angle) ** 2


def log_tilings(k, m):
    """Logarithm of the number of domino tilings of a k x m rectangle, both sides even."""
    r = np.arcsinh(path(m)[0] / 2)
    return np.sum((k + 1) * r + np.log1p(np.exp(-(2 * k + 2) * r)) - np.log(2 * np.cosh(r)))


print("   n   ratio  n^(1/18) * ratio")
for n in (1, 2, 5, 20, 80, 320, 1280):
    m = 2 * n
    t, w = path(m)
    h = np.zeros(n)
    for _ in range(m):
        h = 1 / (t + h)
    d = np.sqrt(t * h / (1 + h ** 2) * w)
    B = d[:, None] * d / (t[:, None] ** 2 + t ** 2)
    log_det = np.linalg.slogdet(np.eye(n) - B @ B)[1]
    ratio = np.exp(2 * log_tilings(2 * m, m) - log_tilings(m, m) - log_tilings(3 * m, m) + log_det)
    print("%4d  %.4f  %.4f" % (n, ratio, ratio * n ** (1 / 18)))
