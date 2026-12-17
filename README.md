# Optimality and Rigidity of Geometric Residue-Class Additive Complements of the Squares

**Hélio Pacheco** — independent researcher, Portugal

A preprint on Erdős Problem #33 (additive complements of the squares), with a Lean 4 formal verification package.

## Result

For an additive complement $A$ of the squares, write
$C(A) = \limsup_{X\to\infty} A(X)/\sqrt{X}$.
The construction in this article attains

$$C^* \approx 5.876922638,$$

below the previously recorded bound $2\varphi^{5/2} \approx 6.660$ (van Doorn; see the [Erdős Problem #33 page](https://www.erdosproblems.com/33)). The known lower bound for the liminf is $4/\pi \approx 1.273$.

The value $C^*$ is proved optimal throughout the specified class of fixed-modulus, complete-pattern geometric constructions with strictly ordered phases and isolated coverage windows, with the equality case classified in the minimum-width model. No global optimality over arbitrary additive complements is claimed.

## Contents

- The article (12 pages) is in the Zenodo record linked below.
- `Erdos33_Lean4_Verification/` — Lean 4 verification package: 133 proof modules, the article-to-declaration map (`ARTICLE_MAP.tsv`, 117 declarations), pinned toolchain and Mathlib revision, and a replay program.

## Verification

Requirements: Python 3.10+, Git, Lean 4.19.0, Lake, and Mathlib at commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`. Full instructions are in `Erdos33_Lean4_Verification/README.md`. In short:

```sh
cd Erdos33_Lean4_Verification
python3 replay.py --integrity-only          # archive integrity
python3 replay.py --mathlib /path/to/mathlib4   # full formal verification
```

A successful full run prints `REPLAY PASS`. The archived axiom sets contain only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`); there is no `sorry`/`admit` and no project-specific axiom.

## Archival version

This work is deposited on Zenodo: [doi:10.5281/zenodo.25164742](https://doi.org/10.5281/zenodo.25164742) (v1, 13 December 2026, CC BY 4.0).

## AI assistance

As declared in the article: "The author acknowledges the use of artificial intelligence in the preparation of the manuscript, translation and its formal verification in Lean 4. The author assumes full responsibility for the scientific content."

## Licence

The article is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The licence for the Lean sources is stated in the repository's `LICENSE` file.
