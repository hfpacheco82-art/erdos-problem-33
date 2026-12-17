# Optimality and Rigidity of Geometric Residue-Class Additive Complements of the Squares

**Formal verification supplement** — Hélio Pacheco

This archive accompanies the article identified by `ARTICLE_SHA256.txt` (the SHA-256 of the companion PDF, which may have a different filename). It contains Lean 4 sources, the correspondence with the article, the pinned dependencies and a replay program. The article itself contains the written proofs. The companion manuscript retains all 16 numbered mathematical environments exactly as in the independently checked preceding manuscript. The present revision clarifies the written arguments in Lemmas 3.4, 3.5 and 5.1 and Theorem 6.3, and improves the introduction and references. No mathematical statement or Lean source was changed. See `verification/ARTICLE_REVISION.txt` for the linkage of the new PDF to the previously verified sources.

## What is included

- `src/`: 133 proof modules forming the transitive import closure of the article correspondence. A module can contain additional auxiliary facts.
- `ARTICLE_MAP.tsv`: all 16 numbered mathematical environments, including the definition and two observations; 120 associations to 117 distinct Lean declarations.
- `VerifyArticle.lean`: checks the actual types and axioms of all 117 declarations and traverses the theorem dependencies of the included project.
- `evidence/`: historical verification evidence and its provenance, not output of a new compilation of this archive.
- `MODULES.txt`, `MATHLIB_IMPORTS.txt`, `lean-toolchain`, `Mathlib-lake-manifest.json`, `replay.py`, `SHA256SUMS.txt`: reproducibility files.

The archive selects the proof modules required for the article and uses neutral source identifiers. The reproducibility record below concerns only this archive.

The mapping distinguishes direct formal results, compositions and conventional written steps. It does not assert that every line of the PDF has been mechanically translated or that Lean certifies bibliographic attribution or originality. In particular, the class optimum assumes strictly ordered phases and isolated coverage; the replacement theorem concerns localized replacement of one block at a time.

## Reproduce

Requirements: Python 3.10+, Git, Lean 4.19.0 (revision `6caaee842e94`), Lake and Mathlib at commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`. Mathlib and its pinned dependencies are external to this archive. On Linux/macOS, with elan installed, prepare the dependencies in a separate directory:

```sh
elan toolchain install leanprover/lean4:v4.19.0
git clone https://github.com/leanprover-community/mathlib4.git
cd mathlib4
git checkout c44e0c8ee63ca166450922a373c7409c5d26b00b
lake exe cache get
```

Return to the extracted supplement. Check the archive and, optionally, the companion PDF:

```sh
python3 replay.py --integrity-only
python3 replay.py --integrity-only --article /path/to/Article.pdf
```

For independent formal verification:

```sh
python3 replay.py --mathlib /absolute/path/to/mathlib4
```

If required Mathlib objects are absent, repeat with `--prepare`. This builds the required imports before checking the project. The tool checks the pinned Mathlib revision and dependency manifest, compiles all project modules to a new temporary directory, runs `VerifyArticle.lean`, and compares the reported axiom sets and printed types with the archived evidence. A difference in type printing requires inspection; it is not automatically a proof failure. Successful execution prints `REPLAY PASS`. The integrity-only mode does not verify proofs. No private research software or calculations are necessary for the replay.

## Independent verification records

The recorded run, performed against the preceding manuscript PDF, used `replay.py --jobs 5` (omit the flag for serial verification), and verified the companion PDF using `--article`. The 133 mathematical sources, article map and original audit driver are unchanged. `verification/logs/` contains the complete compiler logs, environment and exit codes. `Article_associations.tsv` connects every article association with the type and transitive axiom set from the actual run; `Article_scope_review.tsv` distinguishes direct statements from resolutions by composition and written mathematical bridges.

For the additional safe-kernel axiom traversal and ownership check, take the temporary directory printed by the successful replay and run:

```sh
python3 verification/crosscheck.py /absolute/path/to/mathlib4 /path/printed/by/replay/objects
```

The supplementary pass starts at all safe kernel constants originating in the listed project modules, not at compiler-only entries. It follows all transitive dependencies without exclusions. The bundled records do not substitute for running the verification locally. The manuscript is not embedded in this archive.
