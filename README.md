# Wildcard Circuit Equivalence and a Conditional Hierarchy of Quantified CSPs in coNP

Qian Peng (corresponding author) and Peiwei Wu · December 8, 2026 · Version 1.0.0

[Read the preprint](manuscript/qcsp-circuit-equivalence-and-conp-hierarchy.pdf) · [LaTeX source](manuscript/qcsp-circuit-equivalence-and-conp-hierarchy.tex) · [Citation metadata](CITATION.cff)

For every finite algebra on at least two elements, adjoining a wildcard to its operation tables gives a pinned template whose full QCSP is polynomial-time many-one equivalent to a conjunction of shared circuit identities. The pinned CSP is solved by arc consistency. An Abelian group operation allows the conjunction to be represented by one identity.

| Assumptions | Conclusion |
| --- | --- |
| None | The six-element template is in coNP and admits a reduction from circuit equivalence over the twelve-element layered algebra with primes 2, 3, 2. Both the full-product family and the axis family admit upward many-one reductions. |
| ETH | The six-element game is outside P and has no finitary unordered rank-logic definition. |
| SESH | The six-element game has deterministic time bounded by 2 to the power of a cubic polynomial in the logarithm of input length. Exact pp definitions of the nonfull cover relations on disjoint triples require size at least exponential in the square root of the number of triples. |
| ETH and SESH | The odd heights of each family form an infinite strictly ascending chain of polynomial-time Turing degrees inside coNP. Every member is above P and below coNP-completeness. |

The four-element obstructions and the conservative Taylor width-one collapse are unconditional. The exact rank-logic conclusion uses the cited finite-CSP spectrum theorem.

## Finite verification

Run from the repository root with Python 3.8 or newer and assertions enabled.

```sh
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python3 -B verification/verify_qcsp_circuit_hierarchy.py --json verification/verification_summary.json
```

The report covers literal pp projections, greedy and block-copying games, the three-element row algorithms, colouring holes, strict-marker preservation, conservative operations and the six-element fibre example. It also checks the mixed-axis witness, the zero-difference counterexample, truncations and masks at heights 3 and 5, and a canonical-form implementation against direct shared-gate evaluation. Counts are deterministic. Wall time is printed separately. [Verification report](verification/verification_summary.json)

## Replaying the proof certificate

The proof library targets Lean 4.35.0 and has no external Lake packages. The compressed export contains the transitive dependencies of the 123 theorem roots, totalling 6,462 declarations. The replay needs Python's standard library and a compatible `nanoda_bin` with Lean 4 NDJSON support. The tested checker reports version 0.4.19. [Public theorem aliases](lean/MainSpec.lean) · [Axiom audit](lean/AxiomAudit.lean) · [Compressed certificate](verification/qcsp_lean_export.ndjson.gz)

```sh
python3 -B verification/replay_nanoda.py
```

The default binary directory is `~/.elan/toolchains/leanprover--lean4---v4.35.0/bin`. Pass `--bin-dir DIRECTORY` to select another directory containing `nanoda_bin`. Replay authenticates the compressed and uncompressed bytes, checks the theorem inventory and axiom set, and invokes the Rust checker. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

| File | Bytes | SHA-256 |
| --- | ---: | --- |
| Compressed NDJSON | 5,903,777 | `9d13a4da1cad75e1bffdb46b150c93959060e0ad36e94ce713ccc596219bab2d` |
| Expanded NDJSON | 37,634,801 | `f3dd69f8c3ffb5c1d2c47c9c28b40bc6ce1bd227c6d45eef053c5682f4c569b3` |

To rebuild and compare the export using the toolchain's `leanexport`, `leanchecker` and `leanchecker-paranoid`, run these commands in a POSIX shell from the repository root. They build in a temporary directory.

```sh
set -eu
qcsp_root=$(pwd)
qcsp_check=$(mktemp -d)
qcsp_bin="$HOME/.elan/toolchains/leanprover--lean4---v4.35.0/bin"
export PATH="$qcsp_bin:$PATH"
mkdir "$qcsp_check/lean"
cp -R lean/QCSPCircuit lean/*.lean lean/lakefile.toml lean/lake-manifest.json lean/lean-toolchain "$qcsp_check/lean/"
python3 -B verification/replay_nanoda.py --list-roots > "$qcsp_check/roots.txt"
cd "$qcsp_check/lean"
lake build
lake env lean AxiomAudit.lean
python3 - <<'PY'
from pathlib import Path
import subprocess
roots = Path("../roots.txt").read_text().splitlines()
with Path("../rebuilt.ndjson").open("wb") as out:
    subprocess.run(["lake", "env", "leanexport", "MainSpec", "--", *roots], stdout=out, check=True)
PY
gzip -dc "$qcsp_root/verification/qcsp_lean_export.ndjson.gz" > "$qcsp_check/distributed.ndjson"
cmp "$qcsp_check/rebuilt.ndjson" "$qcsp_check/distributed.ndjson"
leanchecker --from-export "$qcsp_check/rebuilt.ndjson"
leanchecker-paranoid --from-export "$qcsp_check/rebuilt.ndjson"
cd "$qcsp_root"
```

The two machine-level degree theorems take explicit compiler and verifier cost premises. The manuscript gives the polynomial implementations and identifies the IKK and Kompatscher estimates it imports. The code checks the canonical forms, sparse transfer implication, number of candidates, word-language transformations and oracle simulations under their stated hypotheses. The formal development also proves the conservative copying semantics. The syntactic FO interpretations and the rank-logic applications are given in the paper.

## Building the preprint

The standalone source includes the diagram, tables and bibliography. The checked build used Tectonic 0.17.0.

```sh
cd manuscript
SOURCE_DATE_EPOCH=1796688000 tectonic --keep-logs qcsp-circuit-equivalence-and-conp-hierarchy.tex
```

## Authors and license

Qian Peng is the corresponding author at qianpeng@student.unimelb.edu.au. [ORCID](https://orcid.org/0009-0009-2486-2485)

Peiwei Wu. [ORCID](https://orcid.org/0009-0008-3096-1669)

The manuscript and documentation use CC BY 4.0. The original proof library, verification programs and associated verification material use the MIT License. [License terms](LICENSE)
