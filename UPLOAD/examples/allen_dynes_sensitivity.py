"""Reproduce the input thresholds for the maximum of the Allen–Dynes formula.

The physical spectral ratio is optimized analytically at each parameter value.
Only Python's standard library is needed. The bisections below are numerical.
"""

from decimal import Decimal, getcontext


getcontext().prec = 45
R = Decimal
BASE_T = R("1075")
BASE_L = R("2.89")
BASE_M = R("0.10")


def envelope(temperature, coupling, repulsion):
    """Return the maximizing spectral ratio and the corresponding Tc in kelvin."""
    denominator = coupling - repulsion * (1 + R("0.62") * coupling)
    if not (temperature > 0 and coupling > 0 and repulsion >= 0 and denominator > 0):
        raise ValueError("Parameters must lie in the physical positive-denominator region.")
    scale = R("1.82") * (1 + R("6.3") * repulsion)
    ratio = 1 + (1 + (coupling / scale) ** 2).sqrt()
    s = coupling / (R("2.46") * (1 + R("3.8") * repulsion))
    strong = ((1 + s * s.sqrt()).ln() / 3).exp()
    exponent = R("1.04") * (1 + coupling) / denominator
    return ratio, strong * (ratio / 2) * temperature / R("1.2") * (-exponent).exp()


def crossing(function, target, lo, hi):
    """Bisect either a strictly increasing or a strictly decreasing function."""
    flo, fhi = function(lo) - target, function(hi) - target
    if flo * fhi >= 0:
        raise ValueError("The endpoints must straddle the requested threshold.")
    increasing = flo < fhi
    for _ in range(100):
        mid = (lo + hi) / 2
        if (function(mid) < target) == increasing:
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2


if __name__ == "__main__":
    ratio, tc = envelope(BASE_T, BASE_L, BASE_M)
    print(f"At baseline: r* = {ratio:.12f}, f2(max) = {ratio/2:.12f}, Tc(max) = {tc:.12f} K")
    print("target [K]       Tlog boundary [K]    lambda boundary    mu* boundary")
    for target in (R("279"), R("298.15")):
        tcrit = BASE_T * target / tc
        lcrit = crossing(lambda l: envelope(BASE_T, l, BASE_M)[1], target, R("2"), R("4"))
        mcrit = crossing(lambda m: envelope(BASE_T, BASE_L, m)[1], target, R("0"), R("0.16"))
        print(f"{target:10.2f} {tcrit:23.10f} {lcrit:18.12f} {mcrit:16.12f}")
    _, worst = envelope(R("1077"), R("2.90"), R("0.099"))
    print(f"Parameter box: largest envelope = {worst:.12f} K")
