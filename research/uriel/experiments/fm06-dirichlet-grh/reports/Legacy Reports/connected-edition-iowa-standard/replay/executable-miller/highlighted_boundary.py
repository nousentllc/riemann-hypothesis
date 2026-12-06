"""Reproduce the cutoff and the complete adapter's stopping point at the highlighted input."""
import importlib.util
from fractions import Fraction
import json
import math
import platform
from pathlib import Path
from check_export import digest
from compare import ADAPTER

def run():
    spec = importlib.util.spec_from_file_location("fm06_adapter", ADAPTER)
    adapter = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(adapter)
    n = 96_685_482_341_217
    floor, certificate = adapter.exact_bach_cutoff(n)
    floating = int(2 * math.log(n) ** 2)
    lo, hi = adapter.log_interval(n, certificate["terms"])
    gap_lo = 2*lo**2 - floor
    gap_hi = 2*hi**2 - floor
    if not Fraction(324, 10**16) < gap_lo <= gap_hi < Fraction(325, 10**16):
        raise ValueError("Highlighted gap escaped the recorded rational enclosure")
    result = adapter.miller(n)
    if floor != 2074 or result != dict(n=n, accept=False, reason="strong_witness", base=2, cutoff=2074):
        raise ValueError("Unexpected exact computation or adapter trace")
    if n % 3:
        raise ValueError("Factor control failed")
    return dict(input=n, certified_floor=floor, terms=certificate["terms"], floating_floor=floating,
                gap_lower=str(gap_lo), gap_upper=str(gap_hi),
                floating_value_hex=float.hex(2*math.log(n)**2), complete_adapter=result, trial_divisor=3, cofactor=n//3,
                adapter_sha256=digest(ADAPTER), python=platform.python_version(), system=platform.system(),
                architecture=platform.machine())

if __name__ == "__main__":
    out = Path(__file__).resolve().parent / "highlighted-boundary.json"
    out.write_text(json.dumps(run(), indent=2) + "\n")
