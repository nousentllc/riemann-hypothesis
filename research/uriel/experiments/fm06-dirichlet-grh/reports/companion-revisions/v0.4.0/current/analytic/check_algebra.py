#!/usr/bin/env python3
"""Bounded exact algebra checks for the W09 classical derivation.

These check signs, factors, cancellations and polynomial identities. They do
not establish analytic continuation, contour convergence, Hadamard products,
or soundness of the numerical special-function enclosures.
"""
import hashlib
import json
from pathlib import Path

import sympy as s

ROOT = Path(__file__).resolve().parent
checks = []


def zero(name, expr):
    value = s.simplify(expr)
    if value != 0:
        raise AssertionError((name, str(value)))
    checks.append({"name": name, "result": "PASS"})


h, lam, E, d0, d1, d2 = s.symbols("h lam E d0 d1 d2")
kernel = -E * s.exp(lam * h) * (d0 + d1 * h + d2 * h**2 / 2) / h**2
zero("double_kernel_pole_residue",
     s.residue(kernel, h, 0) + E * (d1 + lam * d0))

x, sigma = s.symbols("x sigma", positive=True)
pole_one = x * s.exp(lam * h) / (h * (sigma + h)**2)
zero("principal_pole_at_one_positive",
     s.residue(pole_one, h, 0) - x / sigma**2)

rho, a, multiplicity, x_to_rho = s.symbols("rho a multiplicity x_to_rho")
zero_term = -multiplicity * x_to_rho * s.exp(lam*h) / (h * (rho+a+h)**2)
zero("zero_pole_multiplicity_negative",
     s.residue(zero_term, h, 0) + multiplicity*x_to_rho/(rho+a)**2)

t, kap, conductor = s.symbols("t kap conductor")
psi = s.Function("psi")
Db = s.Function("Db")
reflection = (-conductor - psi((t+kap)/2)/2
              - psi((1-t+kap)/2)/2 - Db(1-t))
reflection_derivative = (
    -s.diff(psi((t+kap)/2), t)/2
    -s.diff(psi((1-t+kap)/2), t)/2
    +s.Subs(s.Derivative(Db(s.Symbol("z")), s.Symbol("z")),
            s.Symbol("z"), 1-t))
zero("reflected_log_derivative_last_sign_positive",
     s.diff(reflection, t) - reflection_derivative)

K, lf, lp, inv_sigma, inv_a, pv0, pv, pu, pvp, pup = s.symbols(
    "K lf lp inv_sigma inv_a pv0 pv pu pvp pup")
Dzpos, Dcpos, Dcprime, Dzneg, Dznegprime, P, Tdiff = s.symbols(
    "Dzpos Dcpos Dcprime Dzneg Dznegprime P Tdiff")
Dcneg = -lf + lp - pu/2 - pv/2 - Dcpos
Dcnegprime = -pup/4 + pvp/4 + Dcprime
zero_bound = K*(Dzpos + inv_sigma + inv_a - lp/2 + pv0/2
                + Dcpos + (lf-lp)/2 + pv/2)
comparison = (P + zero_bound + Tdiff
              + E*(Dznegprime-Dcnegprime + lam*(Dzneg-Dcneg)))
C = (K*(Dzpos-lp+inv_sigma+inv_a+pv0/2+pv/2)
     + E*(Dznegprime+lam*Dzneg+pup/4-pvp/4
          + lam*(-lp+pu/2+pv/2)) + Tdiff)
cf = K/2+E*lam
expected = C + cf*lf + P + (K+E*lam)*Dcpos - E*Dcprime
zero("comparison_reflection_and_conductor_coefficient", comparison-expected)

Z1, Z2, Phi1, Phi2, C0 = s.symbols("Z1 Z2 Phi1 Phi2 C0")
baseline_euler = (K+E*lam)*(Z1-2*Phi1)+E*(Z2-2*Phi2)
baseline = C0-2*K*Phi1+E*(Z2-2*Phi2+lam*(Z1-2*Phi1))
zero("baseline_all_prime_cancellation",
     C0-K*Z1+baseline_euler-baseline)

phase, A, W = s.symbols("phase A W")
zero("small_prime_baseline_deviation",
     (1-phase)*W-phase*A - (-A+(1-phase)*(A+W)))
zero("large_prime_favorable_residual",
     -phase*A - (A-(1+phase)*A))

C1, C2, z = s.symbols("C1 C2 z")
pair = C1*(1-z)+2*C2*(1-z**2)
zero("paired_endpoint_factor",
     2*C1-pair-(1+z)*(C1-2*C2*(1-z)))
zero("paired_unconstrained_vertex_square",
     C1+2*C2+C1**2/(8*C2)-pair-(C1+4*C2*z)**2/(8*C2))

# Optional completed-zeta reflection: the even gamma pieces cancel exactly.
pu0, pv0, pup0, pvp0 = s.symbols("pu0 pv0 pup0 pvp0")
Dzreflection = lp-pu0/2-pv0/2+Z1
Dzprime_reflection = -pup0/4+pvp0/4+Z2
even_E = (Dzprime_reflection+lam*Dzreflection+pup0/4-pvp0/4
          + lam*(-lp+pu0/2+pv0/2)
          + Z2-2*Phi2+lam*(Z1-2*Phi1))
zero("even_reflection_gamma_cancellation",
     even_E-2*(Z2-Phi2+lam*(Z1-Phi1)))

report = {
    "status": "PASS",
    "date_local": "2026-12-10",
    "sympy_version": s.__version__,
    "checks": checks,
    "check_count": len(checks),
    "scope": (
        "Exact symbolic algebra only. Analytic foundations and universal "
        "hypotheses are supplied by the written derivation, not this script."
    ),
    "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    "derivation_sha256": hashlib.sha256(
        (ROOT/"ANALYTIC-CLOSURE.md").read_bytes()).hexdigest(),
}
(ROOT/"algebra-check.json").write_text(json.dumps(report, indent=2)+"\n")
print(json.dumps(report, indent=2))
