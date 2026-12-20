# A Counterexample to Cassese's Conjecture 1 in Dimension 14 (Lean 4)

**No.** There exists $\varepsilon > 0$ such that for every $7 < p < 7 + \varepsilon$, there is a continuous rank-one convex integrand $f_p : \mathbb{R}^{14 \times 14} \to \mathbb{R}$ that is $p$-homogeneous for all real scalars ($f_p(tA) = |t|^p f_p(A)$) and invariant under independent left and right rotations ($f_p(UAV) = f_p(A)$ for all $U, V \in \mathrm{SO}(14)$), together with a Lipschitz map $u : [0,1]^{14} \to \mathbb{R}^{14}$ vanishing on $\partial [0,1]^{14}$ whose energy integral $\int_{[0,1]^{14}} f_p(\mathrm{D}u)\,\mathrm{d}x$ is finite and strictly negative.

This refutes [Gabriele Cassese, arXiv:2608.03488v3, Section 8, Conjecture 1, p. 26](https://arxiv.org/pdf/2608.03488v3#page=26). The endpoint $p = 7$ in dimension $14$ (and more generally every odd dimension $d$ or exponent $p \le d/2$) satisfies the conjecture, which is also proved in Lean (`CasseseChecks.claim_odd_or_low`).

- **Preprint (PDF):** [PAPER.pdf](PAPER.pdf) · [doi:10.5281/zenodo.25442119](https://doi.org/10.5281/zenodo.25442119)
- **Archive Page:** [aliuyar.dev/math/cassese-isotropic-morrey-dim14/](https://aliuyar.dev/math/cassese-isotropic-morrey-dim14/)
- **Author:** Ali Uyar ([ORCID 0009-0005-7490-8446](https://orcid.org/0009-0005-7490-8446))

## Distinction from Prior Work

Cassese's Theorem 1.4 requires only conjugation and transposition invariance. [Conti, Dolzmann, and Dondl](https://arxiv.org/abs/2610.31886) obtain left-only invariance ($W(QF) = W(F)$) with failure of quasiconvexity at the identity, explicitly distinguishing this from full isotropy. For $2 \times 2$ matrices, [Vu-Le, Theorem A](https://github.com/vltanh/lean4-morrey/tree/a7a9a583ad05f36ca7b6db2ac22f9f4434e4ee6f/docs/HomogeneousIsotropic) proves a positive answer at every base matrix. None of these results is used as a hypothesis here. Literature and registry checks found no prior resolution of the general isotropic conjecture; independent human peer review is pending.

## Proof Overview

1. **Cartan-cubic Hessian seed (§2):** Cartan's isoparametric cubic on traceless quaternionic Hermitian $3 \times 3$ matrices yields a negative Hessian test whose extreme eigenvalues each occur with multiplicity at least four. This lets the lowest eigenvalue stay free while retaining a triple of tied eigenvalues.
2. **Signed singular values and independent rotations (§§3–4):** Passing from symmetric eigenvalues to signed singular values preserves independent left and right $\mathrm{SO}(14)$ invariance. Averaging complementary products of seven singular values supplies a rank-one convex background; evenness for negative scalars follows from $-I \in \mathrm{SO}(14)$.
3. **Exact radial cancellation at zero (§5):** The perturbation vanishes on the entire segment $\operatorname{diag}(1, \ldots, 1, t)$ ($-1 \le t \le 1$), giving exact radial-inversion cancellation outside a ball and a strictly negative integral with compact support inside $(0,1)^{14}$.

## Formal Verification in Lean 4

The Lean 4.37.0 proof (`lean/`, **89 files, 12,018 lines**, pinned Mathlib commit `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`) is completely unconditional: **`SeedInput` is proved in Lean (`CasseseChecks.seed_input`) with zero extra hypotheses.**

| Theorem | Location | Scope |
| --- | --- | --- |
| `CasseseChecks.matrix_counterexample` | [`lean/Checks/Statement.lean`](lean/Checks/Statement.lean#L19-L31) | Standalone matrix-coordinate refutation using **zero project-defined constants** (all 173 constants come from Lean and Mathlib), including `IntegrableOn` and strict negativity. |
| `CasseseChecks.refutation` | [`lean/Checks/Refutation.lean`](lean/Checks/Refutation.lean#L37) | Closed theorem `¬ Conjecture`. |
| `CasseseChecks.failure_interval` | [`lean/Checks/Refutation.lean`](lean/Checks/Refutation.lean#L33) | Closed theorem `∃ ε > 0, ∀ p ∈ (7, 7 + ε), ¬ Claim 14 p`. |
| `CasseseChecks.counterexamples` | [`lean/Checks/Refutation.lean`](lean/Checks/Refutation.lean#L25) | Continuous witness `candidate` combining rank-one convexity with the negative cube integral for the same parameters. |
| `CasseseChecks.seed_input` | [`lean/Checks/Refutation.lean`](lean/Checks/Refutation.lean#L16) | Proves `SeedInput` unconditionally from `Seed.seed_model` and `Contact.lean`. |
| `CasseseChecks.claim_odd_or_low` | [`lean/Checks/Threshold.lean`](lean/Checks/Threshold.lean#L129) | Positive threshold: `Claim d p` holds whenever `d` is odd or `2 * p ≤ d`. |

### Independent Proof-Checker Results

All 165 `#print axioms` checks in [`lean/Checks.lean`](lean/Checks.lean) depend exclusively on `propext`, `Classical.choice`, and `Quot.sound`, with zero forbidden tokens (`sorry`, `admit`, `axiom`, `opaque`, `native_decide`, etc.). A clean rebuild completed with zero warnings, and the single exported proof bundle (~466 MiB, export format 3.1.0) for the five top-level theorems was independently verified by four proof checkers:

- `leanchecker` (fresh export + all 89 modules `-v Checks`)
- `leanchecker-paranoid` (fresh export + all 89 modules `-v Checks`)
- `lean4lean --import`
- `nanoda_bin` 0.4.31 (`Checked 58898 declarations with no errors`, permitted axioms `propext`, `Classical.choice`, `Quot.sound` only)

## Reproducing the Build and Verification

From `lean/` with [Elan](https://github.com/leanprover/elan) installed:

```sh
lake exe cache get
LEAN_NUM_THREADS=2 lake build
lake env lean --stdin <<'EOF'
import Checks
open CasseseChecks
#check matrix_counterexample
#check failure_interval
#check refutation
#check claim_odd_or_low
#print axioms seed_input
#print axioms matrix_counterexample
#print axioms refutation
EOF
```

To replay the exported proof through independent checkers:

```sh
export LEAN_NUM_THREADS=1
lake env leanexport Checks -- CasseseChecks.refutation \
  CasseseChecks.failure_interval CasseseChecks.counterexamples \
  CasseseChecks.matrix_counterexample CasseseChecks.claim_odd_or_low \
  > .lake/cassese.ndjson
lake env leanchecker --from-export .lake/cassese.ndjson
lake env leanchecker-paranoid --from-export .lake/cassese.ndjson
lake env lean4lean --import .lake/cassese.ndjson
```

To rebuild `PAPER.pdf` from the repository root:

```sh
tectonic PAPER.tex
```

## Disclosure & License

An AI coding agent operated by Ali Uyar assisted with the mathematical argument, Lean 4 formalization, verification, and exposition. Independent human peer review is pending. Code is released under the [MIT License](LICENSE); the preprint text is licensed under CC BY 4.0.
