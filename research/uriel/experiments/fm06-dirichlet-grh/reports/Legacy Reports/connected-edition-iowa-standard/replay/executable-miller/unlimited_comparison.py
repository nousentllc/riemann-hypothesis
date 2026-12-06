"""Replay the new unbounded Lean reference on the transition corpus and selected complete inputs."""
import importlib.util
from math import isqrt
from check_export import LEAN_BIN, OUT, WORK, digest, measure, record
from compare import ADAPTER


def main():
    spec = importlib.util.spec_from_file_location("fm06_adapter", ADAPTER)
    adapter = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(adapter)
    OUT.mkdir(exist_ok=True)
    base = [LEAN_BIN/"lean", "-j1", "--run", "UnlimitedReference.lean"]
    measure("unlimited-survey", [*base, "survey"])
    raw = OUT/"unlimited-survey.stdout"
    previous = WORK/"receipts-AdaptivePrecision"/"boundary-reference.stdout"
    if raw.read_bytes() != previous.read_bytes():
        raise ValueError("The unbounded reference disagrees on a surveyed floor or first precision")
    corpus = list(range(513)) + [2047, 32767, 65537, 5455590801]
    (WORK/"unlimited-complete-inputs.txt").write_text("".join(f"{n}\n" for n in corpus))
    measure("unlimited-complete", [*base[:-1], "UnlimitedComplete.lean", "complete-survey"])
    matched = 0
    rows = (OUT/"unlimited-complete.stdout").read_text().splitlines()
    if len(rows) != len(corpus):
        raise ValueError("Incomplete verdict corpus")
    for row, n in zip(rows, corpus, strict=True):
        accepted = adapter.miller(n)["accept"]
        oracle = n >= 2 and all(n % a for a in range(2, isqrt(n)+1))
        if row != f"{n},{str(accepted).lower()}" or accepted != oracle:
            raise ValueError(n)
        matched += accepted
    record("unlimited-summary", dict(adapter_sha256=digest(ADAPTER), transition_inputs=len(raw.read_text().splitlines()),
        rows_sha256=digest(raw), transition_inputs_sha256=digest(WORK/"transition-inputs.txt"),
        complete_inputs=len(corpus), complete_inputs_sha256=digest(WORK/"unlimited-complete-inputs.txt"),
        complete_rows_sha256=digest(OUT/"unlimited-complete.stdout"), primes=matched, mismatches=0))


if __name__=="__main__":
    main()
