"""Inspect and replay a joint Lean export with no project or library search path."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile


TARGETS = (
    "PPC.joint_positive", "PPC.joint_poisson", "PPC.sharp_endpoint", "PPC.slow_diverges",
    "PPC.log_above", "PPC.log_below", "PPC.log_transition",
    "PPC.scalar_positive", "PPC.scalar_poisson", "PPC.scalar_threshold_lt", "PPC.scalar_6292",
)
CHAIN = {
    "PPC.incidence_bound", "PPC.cut_convolution", "PPC.mass_square", "PPC.joint_saving",
    "PPC.arc_inter_le", "PPC.box_probability", "PPC.ae_samples_tendsto",
    "PPC.samples_tendsto_of_qbox", "PPC.pairCount_eventuallyEq_samples",
    "PPC.exists_endpoint_sequence", "PPC.ae_dense_strip", "PPC.closeCount_lower_of_strip",
    "PPC.twin_inter_le_fine", "PPC.det_bound", "PPC.twin_recurrence",
    "PPC.energyBound_near_perturb", "PPC.slow_perturb",
    "PPC.oddOmega_mean", "PPC.Stein.M_pow_five_le", "PPC.Stein.R4_bound",
    "PPC.matrix_dyadic_bound", "PPC.F10_good", "PPC.exists_trig_sandwich",
    "PPC.Scalar.good_count", "PPC.Scalar.polyCount_prob", "PPC.Scalar.arc_probability",
}
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
EXPORT = "poisson-pair-correlations.jsonl"


def inspect(path):
    expected = path.with_suffix(".sha256").read_text("ascii").split()[0]
    sha = hashlib.sha256()
    names = [""]
    axioms, proofs = set(), set()
    required = set(TARGETS) | CHAIN
    count = 0
    with path.open("rb") as stream:
        header = stream.readline()
        sha.update(header)
        meta = json.loads(header)["meta"]
        if meta["lean"]["version"] != "4.36.0" or meta["format"]["version"] != "3.1.0":
            raise ValueError("Unexpected Lean or export version")
        for line in stream:
            sha.update(line)
            if not line.startswith((b'{"in":', b'{"thm":', b'{"axiom":')):
                continue
            item = json.loads(line)
            if "in" in item:
                if item["in"] != len(names):
                    raise ValueError("Nonconsecutive name table")
                part = item.get("str", item.get("num"))
                prefix = names[part["pre"]]
                token = str(part.get("str", part.get("i")))
                names.append(f"{prefix}.{token}" if prefix else token)
            elif "axiom" in item:
                entry = item["axiom"]
                name = names[entry["name"]]
                if name not in AXIOMS or entry["isUnsafe"] or name in axioms:
                    raise ValueError(f"Unexpected axiom {name}")
                axioms.add(name)
            else:
                count += 1
                entry = item["thm"]
                name = names[entry["name"]]
                if name in required:
                    if "value" not in entry or name in proofs:
                        raise ValueError(f"Invalid theorem {name}")
                    proofs.add(name)
    if sha.hexdigest() != expected.lower():
        raise ValueError("SHA-256 mismatch")
    if axioms != AXIOMS or proofs != required:
        raise ValueError(f"Axioms {axioms}, missing proofs {required - proofs}")
    print("SHA-256", sha.hexdigest())
    print(path.stat().st_size, "bytes,", count, "theorem entries")
    print("Targets", ", ".join(TARGETS))
    print("Proof dependencies", ", ".join(sorted(CHAIN)))
    print("Axioms", ", ".join(sorted(axioms)), flush=True)


def replay(path, binaries=None):
    inspect(path)
    bundled = Path(__file__).resolve().parent.parent / "runtime/windows-x64/bin"
    if binaries is None and os.name == "nt" and bundled.is_dir():
        binaries = bundled
    checker = shutil.which("leanchecker", path=str(binaries.resolve()) if binaries else None)
    if not checker:
        raise FileNotFoundError("Pass --bin with the Lean 4.36.0 binary directory")
    env = os.environ.copy()
    for var in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT"):
        env.pop(var, None)
    env["LEAN_NUM_THREADS"] = "1"
    if os.name == "nt" and binaries is not None:
        env["PATH"] = str(Path(os.environ["SystemRoot"]) / "System32")
    with tempfile.TemporaryDirectory(prefix="poisson-") as empty:
        print("Empty directory, LEAN_PATH unset, leanchecker --from-export", flush=True)
        subprocess.run([Path(checker).resolve(), "--from-export", path.resolve()],
                       cwd=empty, env=env, check=True)
    print("leanchecker exit 0", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("export", nargs="?", type=Path,
                        default=Path(__file__).resolve().parent.parent / EXPORT)
    parser.add_argument("--bin", type=Path)
    parser.add_argument("--inspect-only", action="store_true")
    args = parser.parse_args()
    if args.inspect_only:
        inspect(args.export)
    else:
        replay(args.export, args.bin)


if __name__ == "__main__":
    main()
