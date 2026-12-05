module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Diptimayee Jena and Salila Dutta,
"Fractional ordered Euler Riesz difference sequence spaces" (listed in source metadata as
"Fractional ordered Euler Riesz sequence space"), arXiv:2301.05828,
https://arxiv.org/abs/2301.05828v1. Original paper copyright (c) 2023 Diptimayee Jena and Salila
Dutta, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors or copyright holders is implied. See README.md. -/

public import Papers.arxiv_2301_05828.Matrix
public import PaperLib.Analysis.SequenceSpace.MaddoxSequence.Basic

/-!
# Topological Structure of Fractional Ordered Euler-Riesz Difference Sequence Spaces

This module formalizes the fractional ordered Euler-Riesz difference sequence spaces
$[c_0, \Delta^{(\tau)}, p]_{er}$, $[c, \Delta^{(\tau)}, p]_{er}$, and
$[\ell_\infty, \Delta^{(\tau)}, p]_{er}$ as matrix domains of $\tilde{B}^{(\tau)}$ over the
Maddox spaces $c_0(p)$, $c(p)$, and $\ell_\infty(p)$, their explicit double-sum and Gamma-quotient
characterizations, classical special cases at $\tau = 0$ and $p = q = e$, the bundled complete
metric paranormed spaces `EulerRieszC0Space`, `EulerRieszCSpace`, and `EulerRieszLInftySpace`,
the paranorm $g_{\tilde{B}^{(\tau)}}$ and its continuity/sharpness properties, completeness,
paranorm-preserving linear isomorphisms onto $c_0(p)$, $c(p)$, and $\ell_\infty(p)$, and a
concrete non-degenerate intended-domain witness with strict inclusions.

## Main declarations

* **Sequence sets and explicit characterizations**: `eulerRieszC0Set`,
  `eulerRieszCSet`, `eulerRieszLInftySet`, `mem_eulerRieszC0Set_iff`,
  `mem_eulerRieszCSet_iff`, `mem_eulerRieszLInftySet_iff`,
  `mem_eulerRieszC0Set_gammaQuotient_iff`, `mem_eulerRieszCSet_gammaQuotient_iff`,
  `mem_eulerRieszLInftySet_gammaQuotient_iff`, `eulerRieszC0Set_subset_eulerRieszCSet`,
  `eulerRieszCSet_subset_eulerRieszLInftySet`, `eulerRieszC0Set_zero_one`,
  `eulerRieszCSet_zero_one`, `eulerRieszLInftySet_zero_one`,
  `eulerRieszC0Set_zero_one_one`, `eulerRieszCSet_zero_one_one`,
  `eulerRieszLInftySet_zero_one_one`.
* **Bundled spaces and sequence embeddings**: `EulerRieszC0Space`, `EulerRieszCSpace`,
  `EulerRieszLInftySpace`, `range_eulerRieszC0SpaceToSeqLM`,
  `range_eulerRieszCSpaceToSeqLM`, `range_eulerRieszLInftySpaceToSeqLM`.
* **Paranorm and topological vector space structure**: `eulerRieszParanorm`,
  `eulerRieszParanorm_eq_sSup`, `eulerRieszParanorm_eq_sSup_gammaQuotient`,
  `isTotalParanorm_eulerRieszC0Space`, `isTopologicalAddGroup_eulerRieszC0Space`,
  `continuousSMul_eulerRieszC0Space`, `isTotalParanorm_eulerRieszCSpace`,
  `isTotalParanorm_eulerRieszLInftySpace`, `isTopologicalAddGroup_eulerRieszCSpace`,
  `continuousSMul_eulerRieszCSpace`, `isTopologicalAddGroup_eulerRieszLInftySpace`,
  `continuousSMul_eulerRieszLInftySpace`, `not_isParanorm_eulerRieszCSpace_of_not_pos_sInf`,
  `not_isParanorm_eulerRieszLInftySpace_of_not_pos_sInf`, `not_isParanorm_eulerRieszCSpace_inv`,
  `not_isParanorm_eulerRieszLInftySpace_inv`.
* **Completeness**: `completeSpace_eulerRieszC0Space`, `completeSpace_eulerRieszCSpace`,
  `completeSpace_eulerRieszLInftySpace`.
* **Paranorm-preserving linear isomorphisms**: `eulerRieszC0SpaceEquiv`,
  `eulerRieszC0SpaceEquiv_apply_seq`, `isometry_eulerRieszC0SpaceEquiv`,
  `eulerRieszParanorm_eq_maddoxParanorm`, `eulerRieszCSpaceEquiv`,
  `eulerRieszCSpaceEquiv_apply_seq`, `isometry_eulerRieszCSpaceEquiv`,
  `eulerRieszParanorm_eq_maddoxParanorm_cSpace`, `eulerRieszLInftySpaceEquiv`,
  `eulerRieszLInftySpaceEquiv_apply_seq`, `isometry_eulerRieszLInftySpaceEquiv`,
  `eulerRieszParanorm_eq_maddoxParanorm_lInftySpace`.
* **Concrete non-degenerate intended-domain witness**: `witnessExp_pos`,
  `witnessExp_bddAbove`, `witnessQ_ne_zero`, `witness_standing_hypotheses`,
  `witnessEulerRieszC0`, `witnessEulerRieszC`, `witnessEulerRieszLInfty`,
  `not_eulerRieszCSet_eq_rpow_exists`, `eulerRieszC0Set_ssubset_eulerRieszCSet_witness`,
  `eulerRieszCSet_ssubset_eulerRieszLInftySet_witness`.

## Source correspondence

* `main.tex` (Sections 2–3):
  - Section 2 (lines 135–157): `[c_0, \Delta^{(\tau)}, p]_{er}`,
    `[c, \Delta^{(\tau)}, p]_{er}`, `[\ell_\infty, \Delta^{(\tau)}, p]_{er}` and special cases
    `(i)` (`eulerRiesz*_zero_one`) and `(ii)` (`eulerRiesz*_zero_one_one`).
  - Section 3: paranorm and topological vector space
    structure (`eulerRieszParanorm*`, `isTotalParanorm_eulerRiesz*`, `IsTopologicalAddGroup`,
    `ContinuousSMul`).
  - Section 3: completeness and paranorm-preserving linear
    isomorphisms onto `c_0(p)`, `c(p)`, `\ell_\infty(p)`.

## Formalization notes

* In Section 2 (lines 140, 143, 147), the outer index is $m$ while the exponent is printed as
  $p_k$ instead of $p_m$. In line 143, `[c, \Delta^{(\tau)}, p]_{er}` is printed with
  `lim_{m → ∞} |(\tilde{B}^{(\tau)} x)_m|^{p_k}` exists, whereas the intended Maddox space
  `(c(p))_{\tilde{B}^{(\tau)}}` (lines 72 and 153) requires a limit $l \in \mathbb{R}$ with
  $\lim_{m \to \infty} |(\tilde{B}^{(\tau)} x)_m - l|^{p_m} = 0$.
* In `\label{pnorm1}` (line 179), the outer supremum index is printed as `\sup_n` while the
  inner summand uses $k$.
* In the proof of `\label{th3.1}` (line 187), $h = \inf_k p_k > 0$ is assumed. This lower
  bound is needed for scalar continuity on `[c, \Delta^{(\tau)}, p]_{er}` and
  `[\ell_\infty, \Delta^{(\tau)}, p]_{er}` (`not_isParanorm_eulerRieszCSpace_of_not_pos_sInf`,
  `not_isParanorm_eulerRieszLInftySpace_of_not_pos_sInf`), whereas
  `[c_0, \Delta^{(\tau)}, p]_{er}` is a paranormed space for all $0 < p_k \le H < \infty$
  without requiring $h > 0$. In line 199, `\lambda_n u_j^n + \lambda u_j` is written for
  `\lambda_n u_j^n - \lambda u_j`.
-/

@[expose] public section

namespace Papers.arxiv_2301_05828

open Filter Topology SequenceSpace PaperLib.SequenceSpace
open scoped BigOperators Nat

/-! ### Section 1: Sequence sets, explicit sum formulas, and special cases -/

section SequenceSets

/-- The fractional ordered Euler-Riesz null difference sequence set
`[c₀, Δ^(τ), p]_{er} = (c₀(p))_{B̃^(τ)}`. -/
noncomputable def eulerRieszC0Set (τ : ℝ) (q Q p : ℕ → ℝ) : Set (ℕ → ℝ) :=
  matrixDomain (eulerRieszFracMatrix τ q Q) {x | MemMaddoxC0 p x}
theorem eulerRieszC0Set_def (τ : ℝ) (q Q p : ℕ → ℝ) :
    eulerRieszC0Set τ q Q p = matrixDomain (eulerRieszFracMatrix τ q Q) {x | MemMaddoxC0 p x} :=
  (rfl)

/-- The fractional ordered Euler-Riesz convergent difference sequence set
`[c, Δ^(τ), p]_{er} = (c(p))_{B̃^(τ)}`. -/
noncomputable def eulerRieszCSet (τ : ℝ) (q Q p : ℕ → ℝ) : Set (ℕ → ℝ) :=
  matrixDomain (eulerRieszFracMatrix τ q Q) {x | MemMaddoxC p x}
theorem eulerRieszCSet_def (τ : ℝ) (q Q p : ℕ → ℝ) :
    eulerRieszCSet τ q Q p = matrixDomain (eulerRieszFracMatrix τ q Q) {x | MemMaddoxC p x} :=
  (rfl)

/-- The fractional ordered Euler-Riesz bounded difference sequence set
`[ℓ_∞, Δ^(τ), p]_{er} = (ℓ_∞(p))_{B̃^(τ)}`. -/
noncomputable def eulerRieszLInftySet (τ : ℝ) (q Q p : ℕ → ℝ) : Set (ℕ → ℝ) :=
  matrixDomain (eulerRieszFracMatrix τ q Q) {x | MemMaddoxLInfty p x}
theorem eulerRieszLInftySet_def (τ : ℝ) (q Q p : ℕ → ℝ) :
    eulerRieszLInftySet τ q Q p =
      matrixDomain (eulerRieszFracMatrix τ q Q) {x | MemMaddoxLInfty p x} :=
  (rfl)

private lemma mem_eulerRieszMatrixDomain_iff {τ : ℝ} {q Q : ℕ → ℝ} {X : Set (ℕ → ℝ)}
    {x : ℕ → ℝ} :
    x ∈ matrixDomain (eulerRieszFracMatrix τ q Q) X ↔
      matrixTransform (eulerRieszFracMatrix τ q Q) x ∈ X := by
  rw [mem_matrixDomain_iff]
  exact and_iff_right ((isLowerTriangularMatrix_eulerRieszFracMatrix τ q Q).memCSSeq_mul x)

@[simp]
theorem mem_eulerRieszC0Set_iff_memMaddoxC0 {τ : ℝ} {q Q p x : ℕ → ℝ} :
    x ∈ eulerRieszC0Set τ q Q p ↔
      MemMaddoxC0 p (matrixTransform (eulerRieszFracMatrix τ q Q) x) := by
  rw [eulerRieszC0Set_def, mem_eulerRieszMatrixDomain_iff, Set.mem_ofPred_eq]
@[simp]
theorem mem_eulerRieszCSet_iff_memMaddoxC {τ : ℝ} {q Q p x : ℕ → ℝ} :
    x ∈ eulerRieszCSet τ q Q p ↔
      MemMaddoxC p (matrixTransform (eulerRieszFracMatrix τ q Q) x) := by
  rw [eulerRieszCSet_def, mem_eulerRieszMatrixDomain_iff, Set.mem_ofPred_eq]
@[simp]
theorem mem_eulerRieszLInftySet_iff_memMaddoxLInfty {τ : ℝ} {q Q p x : ℕ → ℝ} :
    x ∈ eulerRieszLInftySet τ q Q p ↔
      MemMaddoxLInfty p (matrixTransform (eulerRieszFracMatrix τ q Q) x) := by
  rw [eulerRieszLInftySet_def, mem_eulerRieszMatrixDomain_iff, Set.mem_ofPred_eq]

/-- Explicit double-sum characterization of `[c₀, Δ^(τ), p]_{er}`. -/
theorem mem_eulerRieszC0Set_iff {τ : ℝ} {q Q p x : ℕ → ℝ} :
    x ∈ eulerRieszC0Set τ q Q p ↔
      Tendsto (fun m ↦
        |∑ j ∈ Finset.range (m + 1), ∑ i ∈ Finset.Icc j m,
          (-1 : ℝ) ^ (i - j) * (m.choose i : ℝ) * Ring.choose τ (i - j) *
            (q i * x j / (2 ^ m * Q m))| ^ p m) atTop (𝓝 0) := by
  rw [mem_eulerRieszC0Set_iff_memMaddoxC0, memMaddoxC0_def]
  simp_rw [Real.norm_eq_abs, matrixTransform_eulerRieszFracMatrix_apply]

/-- Explicit double-sum characterization of `[c, Δ^(τ), p]_{er}`. -/
theorem mem_eulerRieszCSet_iff {τ : ℝ} {q Q p x : ℕ → ℝ} :
    x ∈ eulerRieszCSet τ q Q p ↔
      ∃ l : ℝ, Tendsto (fun m ↦
        |∑ j ∈ Finset.range (m + 1), ∑ i ∈ Finset.Icc j m,
          (-1 : ℝ) ^ (i - j) * (m.choose i : ℝ) * Ring.choose τ (i - j) *
            (q i * x j / (2 ^ m * Q m)) - l| ^ p m) atTop (𝓝 0) := by
  rw [mem_eulerRieszCSet_iff_memMaddoxC, memMaddoxC_def]
  simp_rw [Real.norm_eq_abs, matrixTransform_eulerRieszFracMatrix_apply]

/-- Explicit double-sum characterization of `[ℓ_∞, Δ^(τ), p]_{er}`. -/
theorem mem_eulerRieszLInftySet_iff {τ : ℝ} {q Q p x : ℕ → ℝ} :
    x ∈ eulerRieszLInftySet τ q Q p ↔
      BddAbove (Set.range fun m ↦
        |∑ j ∈ Finset.range (m + 1), ∑ i ∈ Finset.Icc j m,
          (-1 : ℝ) ^ (i - j) * (m.choose i : ℝ) * Ring.choose τ (i - j) *
            (q i * x j / (2 ^ m * Q m))| ^ p m) := by
  rw [mem_eulerRieszLInftySet_iff_memMaddoxLInfty, memMaddoxLInfty_def]
  simp_rw [Real.norm_eq_abs, matrixTransform_eulerRieszFracMatrix_apply]

/-- Gamma-quotient double-sum characterization of `[c₀, Δ^(τ), p]_{er}` whenever `τ` avoids
`-1, -2, …`. -/
theorem mem_eulerRieszC0Set_gammaQuotient_iff {τ : ℝ} (hτ : ¬ ∃ m : ℕ, τ = -((m : ℝ) + 1))
    {q Q p x : ℕ → ℝ} :
    x ∈ eulerRieszC0Set τ q Q p ↔
      Tendsto (fun m ↦
        |∑ j ∈ Finset.range (m + 1), ∑ i ∈ Finset.Icc j m,
          (-1 : ℝ) ^ (i - j) * (m.choose i : ℝ) *
            (Real.Gamma (τ + 1) / (((i - j)! : ℝ) * Real.Gamma (τ - (i - j : ℕ) + 1))) *
            (q i * x j / (2 ^ m * Q m))| ^ p m) atTop (𝓝 0) := by
  rw [mem_eulerRieszC0Set_iff_memMaddoxC0, memMaddoxC0_def]
  simp_rw [Real.norm_eq_abs, matrixTransform_eulerRieszFracMatrix_apply_gammaQuotient hτ]

/-- Gamma-quotient double-sum characterization of `[c, Δ^(τ), p]_{er}` whenever `τ` avoids
`-1, -2, …`. -/
theorem mem_eulerRieszCSet_gammaQuotient_iff {τ : ℝ} (hτ : ¬ ∃ m : ℕ, τ = -((m : ℝ) + 1))
    {q Q p x : ℕ → ℝ} :
    x ∈ eulerRieszCSet τ q Q p ↔
      ∃ l : ℝ, Tendsto (fun m ↦
        |∑ j ∈ Finset.range (m + 1), ∑ i ∈ Finset.Icc j m,
          (-1 : ℝ) ^ (i - j) * (m.choose i : ℝ) *
            (Real.Gamma (τ + 1) / (((i - j)! : ℝ) * Real.Gamma (τ - (i - j : ℕ) + 1))) *
            (q i * x j / (2 ^ m * Q m)) - l| ^ p m) atTop (𝓝 0) := by
  rw [mem_eulerRieszCSet_iff_memMaddoxC, memMaddoxC_def]
  simp_rw [Real.norm_eq_abs, matrixTransform_eulerRieszFracMatrix_apply_gammaQuotient hτ]

/-- Gamma-quotient double-sum characterization of `[ℓ_∞, Δ^(τ), p]_{er}` whenever `τ` avoids
`-1, -2, …`. -/
theorem mem_eulerRieszLInftySet_gammaQuotient_iff {τ : ℝ} (hτ : ¬ ∃ m : ℕ, τ = -((m : ℝ) + 1))
    {q Q p x : ℕ → ℝ} :
    x ∈ eulerRieszLInftySet τ q Q p ↔
      BddAbove (Set.range fun m ↦
        |∑ j ∈ Finset.range (m + 1), ∑ i ∈ Finset.Icc j m,
          (-1 : ℝ) ^ (i - j) * (m.choose i : ℝ) *
            (Real.Gamma (τ + 1) / (((i - j)! : ℝ) * Real.Gamma (τ - (i - j : ℕ) + 1))) *
            (q i * x j / (2 ^ m * Q m))| ^ p m) := by
  rw [mem_eulerRieszLInftySet_iff_memMaddoxLInfty, memMaddoxLInfty_def]
  simp_rw [Real.norm_eq_abs, matrixTransform_eulerRieszFracMatrix_apply_gammaQuotient hτ]

private lemma not_exists_neg_nat_succ_of_nonneg {τ : ℝ} (hτ : 0 ≤ τ) :
    ¬ ∃ m : ℕ, τ = -((m : ℝ) + 1) := by
  rintro ⟨m, rfl⟩; linarith [Nat.cast_nonneg (α := ℝ) m]

/-- Gamma-quotient double-sum characterization of `[c₀, Δ^(τ), p]_{er}` for `0 ≤ τ`. -/
theorem mem_eulerRieszC0Set_gammaQuotient_iff_of_nonneg {τ : ℝ} (hτ : 0 ≤ τ) {q Q p x : ℕ → ℝ} :
    x ∈ eulerRieszC0Set τ q Q p ↔
      Tendsto (fun m ↦
        |∑ j ∈ Finset.range (m + 1), ∑ i ∈ Finset.Icc j m,
          (-1 : ℝ) ^ (i - j) * (m.choose i : ℝ) *
            (Real.Gamma (τ + 1) / (((i - j)! : ℝ) * Real.Gamma (τ - (i - j : ℕ) + 1))) *
            (q i * x j / (2 ^ m * Q m))| ^ p m) atTop (𝓝 0) :=
  mem_eulerRieszC0Set_gammaQuotient_iff (not_exists_neg_nat_succ_of_nonneg hτ)

/-- Gamma-quotient double-sum characterization of `[c, Δ^(τ), p]_{er}` for `0 ≤ τ`. -/
theorem mem_eulerRieszCSet_gammaQuotient_iff_of_nonneg {τ : ℝ} (hτ : 0 ≤ τ) {q Q p x : ℕ → ℝ} :
    x ∈ eulerRieszCSet τ q Q p ↔
      ∃ l : ℝ, Tendsto (fun m ↦
        |∑ j ∈ Finset.range (m + 1), ∑ i ∈ Finset.Icc j m,
          (-1 : ℝ) ^ (i - j) * (m.choose i : ℝ) *
            (Real.Gamma (τ + 1) / (((i - j)! : ℝ) * Real.Gamma (τ - (i - j : ℕ) + 1))) *
            (q i * x j / (2 ^ m * Q m)) - l| ^ p m) atTop (𝓝 0) :=
  mem_eulerRieszCSet_gammaQuotient_iff (not_exists_neg_nat_succ_of_nonneg hτ)

/-- Gamma-quotient double-sum characterization of `[ℓ_∞, Δ^(τ), p]_{er}` for `0 ≤ τ`. -/
theorem mem_eulerRieszLInftySet_gammaQuotient_iff_of_nonneg {τ : ℝ} (hτ : 0 ≤ τ)
    {q Q p x : ℕ → ℝ} :
    x ∈ eulerRieszLInftySet τ q Q p ↔
      BddAbove (Set.range fun m ↦
        |∑ j ∈ Finset.range (m + 1), ∑ i ∈ Finset.Icc j m,
          (-1 : ℝ) ^ (i - j) * (m.choose i : ℝ) *
            (Real.Gamma (τ + 1) / (((i - j)! : ℝ) * Real.Gamma (τ - (i - j : ℕ) + 1))) *
            (q i * x j / (2 ^ m * Q m))| ^ p m) :=
  mem_eulerRieszLInftySet_gammaQuotient_iff (not_exists_neg_nat_succ_of_nonneg hτ)

/-- Inclusion `[c₀, Δ^(τ), p]_{er} ⊆ [c, Δ^(τ), p]_{er}`. -/
theorem eulerRieszC0Set_subset_eulerRieszCSet (τ : ℝ) (q Q p : ℕ → ℝ) :
    eulerRieszC0Set τ q Q p ⊆ eulerRieszCSet τ q Q p := fun _ hx ↦
  mem_eulerRieszCSet_iff_memMaddoxC.2 (mem_eulerRieszC0Set_iff_memMaddoxC0.1 hx).memMaddoxC

/-- Inclusion `[c, Δ^(τ), p]_{er} ⊆ [ℓ_∞, Δ^(τ), p]_{er}` when `0 < p k` and `p` is bounded above.
-/
theorem eulerRieszCSet_subset_eulerRieszLInftySet (τ : ℝ) (q Q : ℕ → ℝ) {p : ℕ → ℝ}
    (hp_pos : ∀ k, 0 < p k) (hp_bdd : BddAbove (Set.range p)) :
    eulerRieszCSet τ q Q p ⊆ eulerRieszLInftySet τ q Q p := fun _ hx ↦
  mem_eulerRieszLInftySet_iff_memMaddoxLInfty.2
    ((mem_eulerRieszCSet_iff_memMaddoxC.1 hx).memMaddoxLInfty hp_pos hp_bdd)

/-- Special case `(i)` for `c₀`: at `τ = 0` and `p = fun _ ↦ 1`, `[c₀, Δ^(0), e]_{er}` reduces to
the Ellidokuzoglu–Demiriz Euler-Riesz null sequence space `(c₀)_{B̃}`. -/
theorem eulerRieszC0Set_zero_one (q Q : ℕ → ℝ) :
    eulerRieszC0Set 0 q Q (fun _ ↦ 1) = matrixDomain (eulerRieszMatrix q Q) {x | MemC0Seq x} := by
  rw [eulerRieszC0Set_def, eulerRieszFracMatrix_zero]; congr 1; ext x; exact memMaddoxC0_one_iff x

/-- Special case `(i)` for `c`: at `τ = 0` and `p = fun _ ↦ 1`, `[c, Δ^(0), e]_{er}` reduces to
the Ellidokuzoglu–Demiriz Euler-Riesz convergent sequence space `c_{B̃}`. -/
theorem eulerRieszCSet_zero_one (q Q : ℕ → ℝ) :
    eulerRieszCSet 0 q Q (fun _ ↦ 1) =
      matrixDomain (eulerRieszMatrix q Q) {x | MemConvergentSeq x} := by
  rw [eulerRieszCSet_def, eulerRieszFracMatrix_zero]; congr 1; ext x; exact memMaddoxC_one_iff x

/-- Special case `(i)` for `ℓ_∞`: at `τ = 0` and `p = fun _ ↦ 1`, `[ℓ_∞, Δ^(0), e]_{er}` reduces
to the Ellidokuzoglu–Demiriz Euler-Riesz bounded sequence space `(ℓ_∞)_{B̃}`. -/
theorem eulerRieszLInftySet_zero_one (q Q : ℕ → ℝ) :
    eulerRieszLInftySet 0 q Q (fun _ ↦ 1) =
      matrixDomain (eulerRieszMatrix q Q) {x | MemLInftySeq x} := by
  rw [eulerRieszLInftySet_def, eulerRieszFracMatrix_zero]
  congr 1; ext x; exact memMaddoxLInfty_one_iff x

/-- Explicit Euler-Cesaro matrix entries `C(n, k) / (2^n * (n + 1))` for `q _ = 1` and
`Q_n = n + 1`. -/
theorem eulerRieszMatrix_constOne_rieszPartialSum :
    eulerRieszMatrix (fun _ ↦ 1) (rieszPartialSum (fun _ ↦ 1)) =
      fun n k ↦ if k ≤ n then (Nat.choose n k : ℝ) / (2 ^ n * ((n : ℝ) + 1)) else 0 := by
  ext n k; rw [eulerRieszMatrix_def, rieszPartialSum_constOne, mul_one]

/-- Special case `(ii)` for `c₀`: at `τ = 0`, `p = fun _ ↦ 1`, `q = fun _ ↦ 1`, and
`Q = rieszPartialSum q`, `[c₀, Δ^(0), e]_{er}` reduces to the Basar–Braha Euler-Cesaro null space
for the matrix `C(n, k) / (2^n * (n + 1))`. -/
theorem eulerRieszC0Set_zero_one_one :
    eulerRieszC0Set 0 (fun _ ↦ 1) (rieszPartialSum (fun _ ↦ 1)) (fun _ ↦ 1) =
      matrixDomain (eulerRieszMatrix (fun _ ↦ 1) (rieszPartialSum (fun _ ↦ 1)))
        {x | MemC0Seq x} :=
  eulerRieszC0Set_zero_one _ _

/-- Special case `(ii)` for `c`: at `τ = 0`, `p = fun _ ↦ 1`, `q = fun _ ↦ 1`, and
`Q = rieszPartialSum q`, `[c, Δ^(0), e]_{er}` reduces to the Basar–Braha Euler-Cesaro convergent
space for the matrix `C(n, k) / (2^n * (n + 1))`. -/
theorem eulerRieszCSet_zero_one_one :
    eulerRieszCSet 0 (fun _ ↦ 1) (rieszPartialSum (fun _ ↦ 1)) (fun _ ↦ 1) =
      matrixDomain (eulerRieszMatrix (fun _ ↦ 1) (rieszPartialSum (fun _ ↦ 1)))
        {x | MemConvergentSeq x} :=
  eulerRieszCSet_zero_one _ _

/-- Special case `(ii)` for `ℓ_∞`: at `τ = 0`, `p = fun _ ↦ 1`, `q = fun _ ↦ 1`, and
`Q = rieszPartialSum q`, `[ℓ_∞, Δ^(0), e]_{er}` reduces to the Basar–Braha Euler-Cesaro bounded
space for the matrix `C(n, k) / (2^n * (n + 1))`. -/
theorem eulerRieszLInftySet_zero_one_one :
    eulerRieszLInftySet 0 (fun _ ↦ 1) (rieszPartialSum (fun _ ↦ 1)) (fun _ ↦ 1) =
      matrixDomain (eulerRieszMatrix (fun _ ↦ 1) (rieszPartialSum (fun _ ↦ 1)))
        {x | MemLInftySeq x} :=
  eulerRieszLInftySet_zero_one _ _

end SequenceSets

/-! ### Section 2: Bundled spaces and sequence embeddings -/

section BundledSpaces

variable (τ : ℝ) {q Q : ℕ → ℝ} (hq : ∀ k, q k ≠ 0) (hQ : ∀ k, Q k ≠ 0)
  {p : ℕ → ℝ} (hp_pos : ∀ k, 0 < p k) (hp_bdd : BddAbove (Set.range p))

/-- Bundled fractional ordered Euler-Riesz null sequence space `[c₀, Δ^(τ), p]_{er}` as a
triangular `MatrixDomain` over `MaddoxC0 ℝ p hp_pos hp_bdd`. -/
abbrev EulerRieszC0Space :=
  MatrixDomain (eulerRieszFracMatrix τ q Q) (isTriangleMatrix_eulerRieszFracMatrix τ hq hQ)
    (maddoxC0ToSeqLM ℝ hp_pos hp_bdd)

/-- Bundled fractional ordered Euler-Riesz convergent sequence space `[c, Δ^(τ), p]_{er}` as a
triangular `MatrixDomain` over `MaddoxC ℝ p hp_pos hp_bdd`. -/
abbrev EulerRieszCSpace :=
  MatrixDomain (eulerRieszFracMatrix τ q Q) (isTriangleMatrix_eulerRieszFracMatrix τ hq hQ)
    (maddoxCToSeqLM ℝ hp_pos hp_bdd)

/-- Bundled fractional ordered Euler-Riesz bounded sequence space `[ℓ_∞, Δ^(τ), p]_{er}` as a
triangular `MatrixDomain` over `MaddoxLInfty ℝ p hp_pos hp_bdd`. -/
abbrev EulerRieszLInftySpace :=
  MatrixDomain (eulerRieszFracMatrix τ q Q) (isTriangleMatrix_eulerRieszFracMatrix τ hq hQ)
    (maddoxLInftyToSeqLM ℝ hp_pos hp_bdd)

/-- Range characterization of the canonical sequence embedding of `EulerRieszC0Space`. -/
theorem range_eulerRieszC0SpaceToSeqLM :
    Set.range (matrixDomainToSeqLM (eulerRieszFracMatrix τ q Q)
      (isTriangleMatrix_eulerRieszFracMatrix τ hq hQ) (maddoxC0ToSeqLM ℝ hp_pos hp_bdd)) =
      eulerRieszC0Set τ q Q p := by
  rw [range_matrixDomainToSeqLM, range_maddoxC0ToSeqLM, eulerRieszC0Set_def]

/-- Range characterization of the canonical sequence embedding of `EulerRieszCSpace`. -/
theorem range_eulerRieszCSpaceToSeqLM :
    Set.range (matrixDomainToSeqLM (eulerRieszFracMatrix τ q Q)
      (isTriangleMatrix_eulerRieszFracMatrix τ hq hQ) (maddoxCToSeqLM ℝ hp_pos hp_bdd)) =
      eulerRieszCSet τ q Q p := by
  rw [range_matrixDomainToSeqLM, range_maddoxCToSeqLM, eulerRieszCSet_def]

/-- Range characterization of the canonical sequence embedding of `EulerRieszLInftySpace`. -/
theorem range_eulerRieszLInftySpaceToSeqLM :
    Set.range (matrixDomainToSeqLM (eulerRieszFracMatrix τ q Q)
      (isTriangleMatrix_eulerRieszFracMatrix τ hq hQ) (maddoxLInftyToSeqLM ℝ hp_pos hp_bdd)) =
      eulerRieszLInftySet τ q Q p := by
  rw [range_matrixDomainToSeqLM, range_maddoxLInftyToSeqLM, eulerRieszLInftySet_def]

end BundledSpaces

/-! ### Section 3: Paranorm and topological vector space structure -/

section ParanormAndTopology

/-- The Euler-Riesz fractional Maddox functional `g_{B̃^(τ)}(x) = g_p(B̃^(τ) x)`. -/
noncomputable def eulerRieszParanorm (τ : ℝ) (q Q p x : ℕ → ℝ) : ℝ :=
  maddoxParanorm p (matrixTransform (eulerRieszFracMatrix τ q Q) x)
theorem eulerRieszParanorm_def (τ : ℝ) (q Q p x : ℕ → ℝ) :
    eulerRieszParanorm τ q Q p x =
      maddoxParanorm p (matrixTransform (eulerRieszFracMatrix τ q Q) x) :=
  (rfl)

/-- Explicit supremum formula for `eulerRieszParanorm`. -/
theorem eulerRieszParanorm_eq_sSup (τ : ℝ) (q Q p x : ℕ → ℝ) :
    eulerRieszParanorm τ q Q p x =
      sSup (Set.range fun k ↦
        |∑ j ∈ Finset.range (k + 1), ∑ i ∈ Finset.Icc j k,
          (-1 : ℝ) ^ (i - j) * (k.choose i : ℝ) * Ring.choose τ (i - j) *
            (q i * x j / (2 ^ k * Q k))| ^ (p k / maddoxExpBound p)) := by
  rw [eulerRieszParanorm_def, maddoxParanorm_def]
  simp_rw [Real.norm_eq_abs, matrixTransform_eulerRieszFracMatrix_apply]

/-- Gamma-quotient supremum formula for `eulerRieszParanorm` whenever `τ` avoids `-1, -2, …`. -/
theorem eulerRieszParanorm_eq_sSup_gammaQuotient {τ : ℝ} (hτ : ¬ ∃ m : ℕ, τ = -((m : ℝ) + 1))
    (q Q p x : ℕ → ℝ) :
    eulerRieszParanorm τ q Q p x =
      sSup (Set.range fun k ↦
        |∑ j ∈ Finset.range (k + 1), ∑ i ∈ Finset.Icc j k,
          (-1 : ℝ) ^ (i - j) * (k.choose i : ℝ) *
            (Real.Gamma (τ + 1) / (((i - j)! : ℝ) * Real.Gamma (τ - (i - j : ℕ) + 1))) *
            (q i * x j / (2 ^ k * Q k))| ^ (p k / maddoxExpBound p)) := by
  rw [eulerRieszParanorm_def, maddoxParanorm_def]
  simp_rw [Real.norm_eq_abs, matrixTransform_eulerRieszFracMatrix_apply_gammaQuotient hτ]

/-- Gamma-quotient supremum formula for `eulerRieszParanorm` when `0 ≤ τ`. -/
theorem eulerRieszParanorm_eq_sSup_gammaQuotient_of_nonneg {τ : ℝ} (hτ : 0 ≤ τ)
    (q Q p x : ℕ → ℝ) :
    eulerRieszParanorm τ q Q p x =
      sSup (Set.range fun k ↦
        |∑ j ∈ Finset.range (k + 1), ∑ i ∈ Finset.Icc j k,
          (-1 : ℝ) ^ (i - j) * (k.choose i : ℝ) *
            (Real.Gamma (τ + 1) / (((i - j)! : ℝ) * Real.Gamma (τ - (i - j : ℕ) + 1))) *
            (q i * x j / (2 ^ k * Q k))| ^ (p k / maddoxExpBound p)) :=
  eulerRieszParanorm_eq_sSup_gammaQuotient (not_exists_neg_nat_succ_of_nonneg hτ) q Q p x

/-- `eulerRieszParanorm` is always nonnegative. -/
theorem eulerRieszParanorm_nonneg (τ : ℝ) (q Q p x : ℕ → ℝ) : 0 ≤ eulerRieszParanorm τ q Q p x :=
  maddoxParanorm_nonneg p _

/-- `eulerRieszParanorm` vanishes at `0` when `0 < p k`. -/
theorem eulerRieszParanorm_zero (τ : ℝ) (q Q : ℕ → ℝ) {p : ℕ → ℝ} (hp_pos : ∀ k, 0 < p k) :
    eulerRieszParanorm τ q Q p 0 = 0 := by
  have hzero : matrixTransform (eulerRieszFracMatrix τ q Q) 0 = 0 := by
    ext k; rw [(isLowerTriangularMatrix_eulerRieszFracMatrix τ q Q).matrixTransform_apply]; simp
  rw [eulerRieszParanorm_def, hzero, maddoxParanorm_zero hp_pos]

/-- `eulerRieszParanorm` is symmetric under negation. -/
theorem eulerRieszParanorm_neg (τ : ℝ) (q Q p x : ℕ → ℝ) :
    eulerRieszParanorm τ q Q p (-x) = eulerRieszParanorm τ q Q p x := by
  have hneg : matrixTransform (eulerRieszFracMatrix τ q Q) (-x) =
      -matrixTransform (eulerRieszFracMatrix τ q Q) x := by
    rw [show (-x : ℕ → ℝ) = (-1 : ℝ) • x by ext k; simp]
    rw [matrixTransform_smul _ (-1)
      ((isLowerTriangularMatrix_eulerRieszFracMatrix τ q Q).memCSSeq_mul x)]
    ext k; simp
  rw [eulerRieszParanorm_def, hneg, maddoxParanorm_neg, eulerRieszParanorm_def]

/-- `eulerRieszParanorm` is subadditive on `[ℓ_∞, Δ^(τ), p]_{er}`. -/
theorem eulerRieszParanorm_add_le (τ : ℝ) (q Q : ℕ → ℝ) {p : ℕ → ℝ} (hp_pos : ∀ k, 0 < p k)
    (hp_bdd : BddAbove (Set.range p)) {x y : ℕ → ℝ}
    (hx : x ∈ eulerRieszLInftySet τ q Q p) (hy : y ∈ eulerRieszLInftySet τ q Q p) :
    eulerRieszParanorm τ q Q p (x + y) ≤
      eulerRieszParanorm τ q Q p x + eulerRieszParanorm τ q Q p y := by
  rw [eulerRieszParanorm_def, matrixTransform_add _
    ((isLowerTriangularMatrix_eulerRieszFracMatrix τ q Q).memCSSeq_mul x)
    ((isLowerTriangularMatrix_eulerRieszFracMatrix τ q Q).memCSSeq_mul y)]
  exact maddoxParanorm_add_le hp_pos hp_bdd
    (mem_eulerRieszLInftySet_iff_memMaddoxLInfty.1 hx)
    (mem_eulerRieszLInftySet_iff_memMaddoxLInfty.1 hy)

/-- Scalar bound for `eulerRieszParanorm` on `[ℓ_∞, Δ^(τ), p]_{er}`. -/
theorem eulerRieszParanorm_smul_le (τ : ℝ) (q Q : ℕ → ℝ) {p : ℕ → ℝ} (hp_pos : ∀ k, 0 < p k)
    (hp_bdd : BddAbove (Set.range p)) (c : ℝ) {x : ℕ → ℝ}
    (hx : x ∈ eulerRieszLInftySet τ q Q p) :
    eulerRieszParanorm τ q Q p (c • x) ≤ max 1 |c| * eulerRieszParanorm τ q Q p x := by
  rw [eulerRieszParanorm_def, matrixTransform_smul _ c
    ((isLowerTriangularMatrix_eulerRieszFracMatrix τ q Q).memCSSeq_mul x), ← Real.norm_eq_abs]
  exact maddoxParanorm_smul_le hp_pos hp_bdd c (mem_eulerRieszLInftySet_iff_memMaddoxLInfty.1 hx)

/-- Definiteness of `eulerRieszParanorm` on `[ℓ_∞, Δ^(τ), p]_{er}` when `q_k ≠ 0` and `Q_k ≠ 0`. -/
theorem eulerRieszParanorm_eq_zero_iff (τ : ℝ) {q Q : ℕ → ℝ} (hq : ∀ k, q k ≠ 0)
    (hQ : ∀ k, Q k ≠ 0) {p : ℕ → ℝ} (hp_pos : ∀ k, 0 < p k) {x : ℕ → ℝ}
    (hx : x ∈ eulerRieszLInftySet τ q Q p) :
    eulerRieszParanorm τ q Q p x = 0 ↔ x = 0 := by
  rw [eulerRieszParanorm_def,
    maddoxParanorm_eq_zero_iff hp_pos (mem_eulerRieszLInftySet_iff_memMaddoxLInfty.1 hx)]
  constructor
  · intro h
    rw [← matrixTransform_eulerRieszFracInvMatrix_left τ hq hQ x, h]
    ext k; rw [(isLowerTriangularMatrix_eulerRieszFracInvMatrix τ q Q).matrixTransform_apply]; simp
  · rintro rfl
    ext k; rw [(isLowerTriangularMatrix_eulerRieszFracMatrix τ q Q).matrixTransform_apply]; simp

private lemma eulerRieszParanorm_matrixDomainToSeqLM {E : Type*} [AddCommGroup E] [Module ℝ E]
    (τ : ℝ) {q Q : ℕ → ℝ} (hq : ∀ k, q k ≠ 0) (hQ : ∀ k, Q k ≠ 0) (p : ℕ → ℝ)
    (ι : E →ₗ[ℝ] (ℕ → ℝ))
    (x : MatrixDomain (eulerRieszFracMatrix τ q Q) (isTriangleMatrix_eulerRieszFracMatrix τ hq hQ)
      ι) :
    eulerRieszParanorm τ q Q p
      (matrixDomainToSeqLM (eulerRieszFracMatrix τ q Q)
        (isTriangleMatrix_eulerRieszFracMatrix τ hq hQ) ι x) =
      maddoxParanorm p (ι x.toTarget) := by
  rw [eulerRieszParanorm_def, matrixTransform_matrixDomainToSeqLM]

private lemma isTopologicalAddGroup_matrixDomain {𝕜 E : Type*} [DivisionRing 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [MetricSpace E] [IsTopologicalAddGroup E]
    (T : ℕ → ℕ → 𝕜) (hT : IsTriangleMatrix T) (ι : E →ₗ[𝕜] (ℕ → 𝕜)) :
    IsTopologicalAddGroup (MatrixDomain T hT ι) where
  continuous_add := by
    rw [MatrixDomain.isometry_toTarget.isEmbedding.isInducing.continuous_iff]
    exact continuous_add.comp
      (MatrixDomain.isometry_toTarget.continuous.prodMap MatrixDomain.isometry_toTarget.continuous)
  continuous_neg := by
    rw [MatrixDomain.isometry_toTarget.isEmbedding.isInducing.continuous_iff]
    exact continuous_neg.comp MatrixDomain.isometry_toTarget.continuous

private lemma continuousSMul_matrixDomain {𝕜 E : Type*} [DivisionRing 𝕜] [TopologicalSpace 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [MetricSpace E] [ContinuousSMul 𝕜 E]
    (T : ℕ → ℕ → 𝕜) (hT : IsTriangleMatrix T) (ι : E →ₗ[𝕜] (ℕ → 𝕜)) :
    ContinuousSMul 𝕜 (MatrixDomain T hT ι) :=
  ⟨by
    rw [MatrixDomain.isometry_toTarget.isEmbedding.isInducing.continuous_iff]
    exact continuous_smul.comp (continuous_id.prodMap MatrixDomain.isometry_toTarget.continuous)⟩

section BundledDistAndGroup

variable {τ : ℝ} {q Q : ℕ → ℝ} {hq : ∀ k, q k ≠ 0} {hQ : ∀ k, Q k ≠ 0}
  {p : ℕ → ℝ} {hp_pos : ∀ k, 0 < p k} {hp_bdd : BddAbove (Set.range p)}

/-- Distance on `EulerRieszC0Space` agrees with `eulerRieszParanorm` on differences. -/
theorem EulerRieszC0Space.dist_eq (x y : EulerRieszC0Space τ hq hQ hp_pos hp_bdd) :
    dist x y = eulerRieszParanorm τ q Q p
      (matrixDomainToSeqLM (eulerRieszFracMatrix τ q Q)
        (isTriangleMatrix_eulerRieszFracMatrix τ hq hQ) (maddoxC0ToSeqLM ℝ hp_pos hp_bdd)
        (x - y)) := by
  rw [← MatrixDomain.isometry_toTarget.dist_eq x y, MaddoxC0.dist_def,
    eulerRieszParanorm_matrixDomainToSeqLM τ hq hQ, MatrixDomain.toTarget_sub]
  congr 1; ext k
  change (x.toTarget - y.toTarget) k = maddoxC0ToSeqLM ℝ hp_pos hp_bdd (x.toTarget - y.toTarget) k
  rw [maddoxC0ToSeqLM_apply]

/-- Distance on `EulerRieszCSpace` agrees with `eulerRieszParanorm` on differences. -/
theorem EulerRieszCSpace.dist_eq (x y : EulerRieszCSpace τ hq hQ hp_pos hp_bdd) :
    dist x y = eulerRieszParanorm τ q Q p
      (matrixDomainToSeqLM (eulerRieszFracMatrix τ q Q)
        (isTriangleMatrix_eulerRieszFracMatrix τ hq hQ) (maddoxCToSeqLM ℝ hp_pos hp_bdd)
        (x - y)) := by
  rw [← MatrixDomain.isometry_toTarget.dist_eq x y, MaddoxC.dist_def,
    eulerRieszParanorm_matrixDomainToSeqLM τ hq hQ, MatrixDomain.toTarget_sub]
  congr 1; ext k
  change (x.toTarget - y.toTarget) k = maddoxCToSeqLM ℝ hp_pos hp_bdd (x.toTarget - y.toTarget) k
  rw [maddoxCToSeqLM_apply]

/-- Distance on `EulerRieszLInftySpace` agrees with `eulerRieszParanorm` on differences. -/
theorem EulerRieszLInftySpace.dist_eq (x y : EulerRieszLInftySpace τ hq hQ hp_pos hp_bdd) :
    dist x y = eulerRieszParanorm τ q Q p
      (matrixDomainToSeqLM (eulerRieszFracMatrix τ q Q)
        (isTriangleMatrix_eulerRieszFracMatrix τ hq hQ) (maddoxLInftyToSeqLM ℝ hp_pos hp_bdd)
        (x - y)) := by
  rw [← MatrixDomain.isometry_toTarget.dist_eq x y, MaddoxLInfty.dist_def,
    eulerRieszParanorm_matrixDomainToSeqLM τ hq hQ, MatrixDomain.toTarget_sub]
  congr 1; ext k
  change (x.toTarget - y.toTarget) k =
    maddoxLInftyToSeqLM ℝ hp_pos hp_bdd (x.toTarget - y.toTarget) k
  rw [maddoxLInftyToSeqLM_apply]

end BundledDistAndGroup

section TopologicalGroupInstances

variable (τ : ℝ) {q Q : ℕ → ℝ} (hq : ∀ k, q k ≠ 0) (hQ : ∀ k, Q k ≠ 0)
  {p : ℕ → ℝ} (hp_pos : ∀ k, 0 < p k) (hp_bdd : BddAbove (Set.range p))

/-- `EulerRieszC0Space` is a topological additive group. -/
instance instIsTopologicalAddGroupEulerRieszC0Space :
    IsTopologicalAddGroup (EulerRieszC0Space τ hq hQ hp_pos hp_bdd) :=
  isTopologicalAddGroup_matrixDomain _ _ _
/-- `EulerRieszC0Space` is a topological additive group. -/
theorem isTopologicalAddGroup_eulerRieszC0Space :
    IsTopologicalAddGroup (EulerRieszC0Space τ hq hQ hp_pos hp_bdd) := inferInstance
/-- Scalar multiplication is unconditionally jointly continuous on `EulerRieszC0Space`. -/
instance instContinuousSMulEulerRieszC0Space :
    ContinuousSMul ℝ (EulerRieszC0Space τ hq hQ hp_pos hp_bdd) :=
  continuousSMul_matrixDomain _ _ _
/-- Scalar multiplication is unconditionally jointly continuous on `EulerRieszC0Space`. -/
theorem continuousSMul_eulerRieszC0Space :
    ContinuousSMul ℝ (EulerRieszC0Space τ hq hQ hp_pos hp_bdd) := inferInstance
/-- `EulerRieszCSpace` is a topological additive group. -/
instance instIsTopologicalAddGroupEulerRieszCSpace :
    IsTopologicalAddGroup (EulerRieszCSpace τ hq hQ hp_pos hp_bdd) :=
  isTopologicalAddGroup_matrixDomain _ _ _
/-- `EulerRieszCSpace` is a topological additive group. -/
theorem isTopologicalAddGroup_eulerRieszCSpace :
    IsTopologicalAddGroup (EulerRieszCSpace τ hq hQ hp_pos hp_bdd) := inferInstance
/-- `EulerRieszLInftySpace` is a topological additive group. -/
instance instIsTopologicalAddGroupEulerRieszLInftySpace :
    IsTopologicalAddGroup (EulerRieszLInftySpace τ hq hQ hp_pos hp_bdd) :=
  isTopologicalAddGroup_matrixDomain _ _ _
/-- `EulerRieszLInftySpace` is a topological additive group. -/
theorem isTopologicalAddGroup_eulerRieszLInftySpace :
    IsTopologicalAddGroup (EulerRieszLInftySpace τ hq hQ hp_pos hp_bdd) := inferInstance

end TopologicalGroupInstances

end ParanormAndTopology

/-! ### Section 4: Completeness -/

section Completeness
variable (τ : ℝ) {q Q : ℕ → ℝ} (hq : ∀ k, q k ≠ 0) (hQ : ∀ k, Q k ≠ 0)
  {p : ℕ → ℝ} (hp_pos : ∀ k, 0 < p k) (hp_bdd : BddAbove (Set.range p))
/-- `[c₀, Δ^(τ), p]_{er}` is a complete metric space under `eulerRieszParanorm`. -/
theorem completeSpace_eulerRieszC0Space :
    CompleteSpace (EulerRieszC0Space τ hq hQ hp_pos hp_bdd) := inferInstance
/-- `[c, Δ^(τ), p]_{er}` is a complete metric space under `eulerRieszParanorm`. -/
theorem completeSpace_eulerRieszCSpace :
    CompleteSpace (EulerRieszCSpace τ hq hQ hp_pos hp_bdd) := inferInstance
/-- `[ℓ_∞, Δ^(τ), p]_{er}` is a complete metric space under `eulerRieszParanorm`. -/
theorem completeSpace_eulerRieszLInftySpace :
    CompleteSpace (EulerRieszLInftySpace τ hq hQ hp_pos hp_bdd) := inferInstance
end Completeness

/-! ### Section 5: Linear and paranorm-preserving isomorphisms and paranorms -/

section IsomorphismsAndParanorms

variable (τ : ℝ) {q Q : ℕ → ℝ} (hq : ∀ k, q k ≠ 0) (hQ : ∀ k, Q k ≠ 0)
  {p : ℕ → ℝ} (hp_pos : ∀ k, 0 < p k) (hp_bdd : BddAbove (Set.range p))

/-- The canonical linear isomorphism `EulerRieszC0Space τ hq hQ hp_pos hp_bdd ≃ₗ[ℝ] MaddoxC0 ℝ p
hp_pos hp_bdd` given by `x ↦ B̃^(τ) x`. -/
noncomputable def eulerRieszC0SpaceEquiv :
    EulerRieszC0Space τ hq hQ hp_pos hp_bdd ≃ₗ[ℝ] MaddoxC0 ℝ p hp_pos hp_bdd :=
  matrixDomainLinearEquiv (eulerRieszFracMatrix τ q Q)
    (isTriangleMatrix_eulerRieszFracMatrix τ hq hQ) (maddoxC0ToSeqLM ℝ hp_pos hp_bdd)
@[simp] theorem eulerRieszC0SpaceEquiv_apply (x : EulerRieszC0Space τ hq hQ hp_pos hp_bdd) :
    eulerRieszC0SpaceEquiv τ hq hQ hp_pos hp_bdd x = x.toTarget :=
  matrixDomainLinearEquiv_apply _ _ _ x
/-- `eulerRieszC0SpaceEquiv` acts on underlying sequences as `x ↦ B̃^(τ) x`. -/
theorem eulerRieszC0SpaceEquiv_apply_seq (x : EulerRieszC0Space τ hq hQ hp_pos hp_bdd) :
    (eulerRieszC0SpaceEquiv τ hq hQ hp_pos hp_bdd x : ℕ → ℝ) =
      matrixTransform (eulerRieszFracMatrix τ q Q)
        (matrixDomainToSeqLM (eulerRieszFracMatrix τ q Q)
          (isTriangleMatrix_eulerRieszFracMatrix τ hq hQ)
          (maddoxC0ToSeqLM ℝ hp_pos hp_bdd) x) := by
  rw [eulerRieszC0SpaceEquiv_apply, matrixTransform_matrixDomainToSeqLM]
  ext k; rw [maddoxC0ToSeqLM_apply]
@[simp] theorem eulerRieszC0SpaceEquiv_symm_apply (y : MaddoxC0 ℝ p hp_pos hp_bdd) :
    (eulerRieszC0SpaceEquiv τ hq hQ hp_pos hp_bdd).symm y = ⟨y⟩ :=
  matrixDomainLinearEquiv_symm_apply _ _ _ y
/-- `eulerRieszC0SpaceEquiv` is an isometry. -/
theorem isometry_eulerRieszC0SpaceEquiv : Isometry (eulerRieszC0SpaceEquiv τ hq hQ hp_pos hp_bdd) :=
  Isometry.of_dist_eq fun x y ↦ by
    rw [← MatrixDomain.isometry_toTarget.dist_eq x y]; simp only [eulerRieszC0SpaceEquiv_apply]
/-- `eulerRieszC0SpaceEquiv` preserves the paranorm: `g_{B̃^(τ)}(x) = g_p(B̃^(τ) x)`. -/
theorem eulerRieszParanorm_eq_maddoxParanorm (x : EulerRieszC0Space τ hq hQ hp_pos hp_bdd) :
    eulerRieszParanorm τ q Q p
      (matrixDomainToSeqLM (eulerRieszFracMatrix τ q Q)
        (isTriangleMatrix_eulerRieszFracMatrix τ hq hQ) (maddoxC0ToSeqLM ℝ hp_pos hp_bdd) x) =
      maddoxParanorm p (eulerRieszC0SpaceEquiv τ hq hQ hp_pos hp_bdd x : ℕ → ℝ) := by
  rw [eulerRieszParanorm_matrixDomainToSeqLM τ hq hQ, eulerRieszC0SpaceEquiv_apply]
  congr 1; ext k; simp [maddoxC0ToSeqLM_apply]

/-- The canonical linear isomorphism `EulerRieszCSpace τ hq hQ hp_pos hp_bdd ≃ₗ[ℝ] MaddoxC ℝ p
hp_pos hp_bdd` given by `x ↦ B̃^(τ) x`. -/
noncomputable def eulerRieszCSpaceEquiv :
    EulerRieszCSpace τ hq hQ hp_pos hp_bdd ≃ₗ[ℝ] MaddoxC ℝ p hp_pos hp_bdd :=
  matrixDomainLinearEquiv (eulerRieszFracMatrix τ q Q)
    (isTriangleMatrix_eulerRieszFracMatrix τ hq hQ) (maddoxCToSeqLM ℝ hp_pos hp_bdd)
@[simp] theorem eulerRieszCSpaceEquiv_apply (x : EulerRieszCSpace τ hq hQ hp_pos hp_bdd) :
    eulerRieszCSpaceEquiv τ hq hQ hp_pos hp_bdd x = x.toTarget :=
  matrixDomainLinearEquiv_apply _ _ _ x
/-- `eulerRieszCSpaceEquiv` acts on underlying sequences as `x ↦ B̃^(τ) x`. -/
theorem eulerRieszCSpaceEquiv_apply_seq (x : EulerRieszCSpace τ hq hQ hp_pos hp_bdd) :
    (eulerRieszCSpaceEquiv τ hq hQ hp_pos hp_bdd x : ℕ → ℝ) =
      matrixTransform (eulerRieszFracMatrix τ q Q)
        (matrixDomainToSeqLM (eulerRieszFracMatrix τ q Q)
          (isTriangleMatrix_eulerRieszFracMatrix τ hq hQ)
          (maddoxCToSeqLM ℝ hp_pos hp_bdd) x) := by
  rw [eulerRieszCSpaceEquiv_apply, matrixTransform_matrixDomainToSeqLM]
  ext k; rw [maddoxCToSeqLM_apply]
@[simp] theorem eulerRieszCSpaceEquiv_symm_apply (y : MaddoxC ℝ p hp_pos hp_bdd) :
    (eulerRieszCSpaceEquiv τ hq hQ hp_pos hp_bdd).symm y = ⟨y⟩ :=
  matrixDomainLinearEquiv_symm_apply _ _ _ y
/-- `eulerRieszCSpaceEquiv` is an isometry. -/
theorem isometry_eulerRieszCSpaceEquiv : Isometry (eulerRieszCSpaceEquiv τ hq hQ hp_pos hp_bdd) :=
  Isometry.of_dist_eq fun x y ↦ by
    rw [← MatrixDomain.isometry_toTarget.dist_eq x y]; simp only [eulerRieszCSpaceEquiv_apply]
/-- `eulerRieszCSpaceEquiv` preserves the paranorm: `g_{B̃^(τ)}(x) = g_p(B̃^(τ) x)`. -/
theorem eulerRieszParanorm_eq_maddoxParanorm_cSpace (x : EulerRieszCSpace τ hq hQ hp_pos hp_bdd) :
    eulerRieszParanorm τ q Q p
      (matrixDomainToSeqLM (eulerRieszFracMatrix τ q Q)
        (isTriangleMatrix_eulerRieszFracMatrix τ hq hQ) (maddoxCToSeqLM ℝ hp_pos hp_bdd) x) =
      maddoxParanorm p (eulerRieszCSpaceEquiv τ hq hQ hp_pos hp_bdd x : ℕ → ℝ) := by
  rw [eulerRieszParanorm_matrixDomainToSeqLM τ hq hQ, eulerRieszCSpaceEquiv_apply]
  congr 1; ext k; simp [maddoxCToSeqLM_apply]

/-- The canonical linear isomorphism `EulerRieszLInftySpace τ hq hQ hp_pos hp_bdd ≃ₗ[ℝ] MaddoxLInfty
ℝ p hp_pos hp_bdd` given by `x ↦ B̃^(τ) x`. -/
noncomputable def eulerRieszLInftySpaceEquiv :
    EulerRieszLInftySpace τ hq hQ hp_pos hp_bdd ≃ₗ[ℝ] MaddoxLInfty ℝ p hp_pos hp_bdd :=
  matrixDomainLinearEquiv (eulerRieszFracMatrix τ q Q)
    (isTriangleMatrix_eulerRieszFracMatrix τ hq hQ) (maddoxLInftyToSeqLM ℝ hp_pos hp_bdd)
@[simp] theorem eulerRieszLInftySpaceEquiv_apply
    (x : EulerRieszLInftySpace τ hq hQ hp_pos hp_bdd) :
    eulerRieszLInftySpaceEquiv τ hq hQ hp_pos hp_bdd x = x.toTarget :=
  matrixDomainLinearEquiv_apply _ _ _ x
/-- `eulerRieszLInftySpaceEquiv` acts on underlying sequences as `x ↦ B̃^(τ) x`. -/
theorem eulerRieszLInftySpaceEquiv_apply_seq (x : EulerRieszLInftySpace τ hq hQ hp_pos hp_bdd) :
    (eulerRieszLInftySpaceEquiv τ hq hQ hp_pos hp_bdd x : ℕ → ℝ) =
      matrixTransform (eulerRieszFracMatrix τ q Q)
        (matrixDomainToSeqLM (eulerRieszFracMatrix τ q Q)
          (isTriangleMatrix_eulerRieszFracMatrix τ hq hQ)
          (maddoxLInftyToSeqLM ℝ hp_pos hp_bdd) x) := by
  rw [eulerRieszLInftySpaceEquiv_apply, matrixTransform_matrixDomainToSeqLM]
  ext k; rw [maddoxLInftyToSeqLM_apply]
@[simp] theorem eulerRieszLInftySpaceEquiv_symm_apply (y : MaddoxLInfty ℝ p hp_pos hp_bdd) :
    (eulerRieszLInftySpaceEquiv τ hq hQ hp_pos hp_bdd).symm y = ⟨y⟩ :=
  matrixDomainLinearEquiv_symm_apply _ _ _ y
/-- `eulerRieszLInftySpaceEquiv` is an isometry. -/
theorem isometry_eulerRieszLInftySpaceEquiv :
    Isometry (eulerRieszLInftySpaceEquiv τ hq hQ hp_pos hp_bdd) :=
  Isometry.of_dist_eq fun x y ↦ by
    rw [← MatrixDomain.isometry_toTarget.dist_eq x y]
    simp only [eulerRieszLInftySpaceEquiv_apply]
/-- `eulerRieszLInftySpaceEquiv` preserves the paranorm: `g_{B̃^(τ)}(x) = g_p(B̃^(τ) x)`. -/
theorem eulerRieszParanorm_eq_maddoxParanorm_lInftySpace
    (x : EulerRieszLInftySpace τ hq hQ hp_pos hp_bdd) :
    eulerRieszParanorm τ q Q p
      (matrixDomainToSeqLM (eulerRieszFracMatrix τ q Q)
        (isTriangleMatrix_eulerRieszFracMatrix τ hq hQ)
        (maddoxLInftyToSeqLM ℝ hp_pos hp_bdd) x) =
      maddoxParanorm p (eulerRieszLInftySpaceEquiv τ hq hQ hp_pos hp_bdd x : ℕ → ℝ) := by
  rw [eulerRieszParanorm_matrixDomainToSeqLM τ hq hQ, eulerRieszLInftySpaceEquiv_apply]
  congr 1; ext k; simp [maddoxLInftyToSeqLM_apply]

/-- `eulerRieszParanorm` is unconditionally a total paranorm on `EulerRieszC0Space` for all
bounded strictly positive exponent sequences `0 < p k ≤ H < ∞` (without needing
`0 < sInf (Set.range p)`). -/
theorem isTotalParanorm_eulerRieszC0Space :
    IsTotalParanorm ℝ (fun x : EulerRieszC0Space τ hq hQ hp_pos hp_bdd ↦
      eulerRieszParanorm τ q Q p
        (matrixDomainToSeqLM (eulerRieszFracMatrix τ q Q)
          (isTriangleMatrix_eulerRieszFracMatrix τ hq hQ)
          (maddoxC0ToSeqLM ℝ hp_pos hp_bdd) x)) := by
  rw [show (fun x : EulerRieszC0Space τ hq hQ hp_pos hp_bdd ↦ eulerRieszParanorm τ q Q p
      (matrixDomainToSeqLM (eulerRieszFracMatrix τ q Q)
        (isTriangleMatrix_eulerRieszFracMatrix τ hq hQ) (maddoxC0ToSeqLM ℝ hp_pos hp_bdd) x)) =
      fun x ↦ maddoxParanorm p ((eulerRieszC0SpaceEquiv τ hq hQ hp_pos hp_bdd x :
        MaddoxC0 ℝ p hp_pos hp_bdd) : ℕ → ℝ) from
    funext (eulerRieszParanorm_eq_maddoxParanorm τ hq hQ hp_pos hp_bdd)]
  exact isTotalParanorm_maddoxC0.comp_linearEquiv (eulerRieszC0SpaceEquiv τ hq hQ hp_pos hp_bdd)

/-- When `0 < sInf (Set.range p)`, `eulerRieszParanorm` is a total paranorm on
`EulerRieszCSpace`. -/
theorem isTotalParanorm_eulerRieszCSpace (hsInf : 0 < sInf (Set.range p)) :
    IsTotalParanorm ℝ (fun x : EulerRieszCSpace τ hq hQ hp_pos hp_bdd ↦
      eulerRieszParanorm τ q Q p
        (matrixDomainToSeqLM (eulerRieszFracMatrix τ q Q)
          (isTriangleMatrix_eulerRieszFracMatrix τ hq hQ) (maddoxCToSeqLM ℝ hp_pos hp_bdd) x)) := by
  rw [show (fun x : EulerRieszCSpace τ hq hQ hp_pos hp_bdd ↦ eulerRieszParanorm τ q Q p
      (matrixDomainToSeqLM (eulerRieszFracMatrix τ q Q)
        (isTriangleMatrix_eulerRieszFracMatrix τ hq hQ) (maddoxCToSeqLM ℝ hp_pos hp_bdd) x)) =
      fun x ↦ maddoxParanorm p ((eulerRieszCSpaceEquiv τ hq hQ hp_pos hp_bdd x :
        MaddoxC ℝ p hp_pos hp_bdd) : ℕ → ℝ) from
    funext (eulerRieszParanorm_eq_maddoxParanorm_cSpace τ hq hQ hp_pos hp_bdd)]
  exact (isTotalParanorm_maddoxC hsInf).comp_linearEquiv
    (eulerRieszCSpaceEquiv τ hq hQ hp_pos hp_bdd)

/-- When `0 < sInf (Set.range p)`, `eulerRieszParanorm` is a total paranorm on
`EulerRieszLInftySpace`. -/
theorem isTotalParanorm_eulerRieszLInftySpace (hsInf : 0 < sInf (Set.range p)) :
    IsTotalParanorm ℝ (fun x : EulerRieszLInftySpace τ hq hQ hp_pos hp_bdd ↦
      eulerRieszParanorm τ q Q p
        (matrixDomainToSeqLM (eulerRieszFracMatrix τ q Q)
          (isTriangleMatrix_eulerRieszFracMatrix τ hq hQ)
          (maddoxLInftyToSeqLM ℝ hp_pos hp_bdd) x)) := by
  rw [show (fun x : EulerRieszLInftySpace τ hq hQ hp_pos hp_bdd ↦ eulerRieszParanorm τ q Q p
      (matrixDomainToSeqLM (eulerRieszFracMatrix τ q Q)
        (isTriangleMatrix_eulerRieszFracMatrix τ hq hQ) (maddoxLInftyToSeqLM ℝ hp_pos hp_bdd) x)) =
      fun x ↦ maddoxParanorm p ((eulerRieszLInftySpaceEquiv τ hq hQ hp_pos hp_bdd x :
        MaddoxLInfty ℝ p hp_pos hp_bdd) : ℕ → ℝ) from
    funext (eulerRieszParanorm_eq_maddoxParanorm_lInftySpace τ hq hQ hp_pos hp_bdd)]
  exact (isTotalParanorm_maddoxLInfty hsInf).comp_linearEquiv
    (eulerRieszLInftySpaceEquiv τ hq hQ hp_pos hp_bdd)

/-- When `0 < sInf (Set.range p)`, scalar multiplication is jointly continuous on
`EulerRieszCSpace`. -/
theorem continuousSMul_eulerRieszCSpace (hsInf : 0 < sInf (Set.range p)) :
    ContinuousSMul ℝ (EulerRieszCSpace τ hq hQ hp_pos hp_bdd) :=
  (isTotalParanorm_eulerRieszCSpace τ hq hQ hp_pos hp_bdd hsInf).continuousSMul
    EulerRieszCSpace.dist_eq

/-- When `0 < sInf (Set.range p)`, scalar multiplication is jointly continuous on
`EulerRieszLInftySpace`. -/
theorem continuousSMul_eulerRieszLInftySpace (hsInf : 0 < sInf (Set.range p)) :
    ContinuousSMul ℝ (EulerRieszLInftySpace τ hq hQ hp_pos hp_bdd) :=
  (isTotalParanorm_eulerRieszLInftySpace τ hq hQ hp_pos hp_bdd hsInf).continuousSMul
    EulerRieszLInftySpace.dist_eq

/-- Sharpness of `0 < sInf (Set.range p)` for `EulerRieszCSpace`: when `¬ 0 < sInf (Set.range p)`,
`eulerRieszParanorm` fails to be a paranorm on `EulerRieszCSpace`. -/
theorem not_isParanorm_eulerRieszCSpace_of_not_pos_sInf (hsInf : ¬ 0 < sInf (Set.range p)) :
    ¬ IsParanorm ℝ (fun x : EulerRieszCSpace τ hq hQ hp_pos hp_bdd ↦
      eulerRieszParanorm τ q Q p
        (matrixDomainToSeqLM (eulerRieszFracMatrix τ q Q)
          (isTriangleMatrix_eulerRieszFracMatrix τ hq hQ) (maddoxCToSeqLM ℝ hp_pos hp_bdd) x)) := by
  intro hg
  have hcomp := hg.comp_linearEquiv (eulerRieszCSpaceEquiv τ hq hQ hp_pos hp_bdd).symm
  rw [show (fun y : MaddoxC ℝ p hp_pos hp_bdd ↦ eulerRieszParanorm τ q Q p
      (matrixDomainToSeqLM (eulerRieszFracMatrix τ q Q)
        (isTriangleMatrix_eulerRieszFracMatrix τ hq hQ) (maddoxCToSeqLM ℝ hp_pos hp_bdd)
        ((eulerRieszCSpaceEquiv τ hq hQ hp_pos hp_bdd).symm y))) =
      fun y : MaddoxC ℝ p hp_pos hp_bdd ↦ maddoxParanorm p (y : ℕ → ℝ) from funext fun y ↦ by
    rw [eulerRieszParanorm_eq_maddoxParanorm_cSpace τ hq hQ hp_pos hp_bdd,
      (eulerRieszCSpaceEquiv τ hq hQ hp_pos hp_bdd).apply_symm_apply]] at hcomp
  exact not_isParanorm_maddoxC_of_not_pos_sInf hsInf hcomp

/-- Sharpness of `0 < sInf (Set.range p)` for `EulerRieszLInftySpace`: when
`¬ 0 < sInf (Set.range p)`, `eulerRieszParanorm` fails to be a paranorm on `EulerRieszLInftySpace`.
-/
theorem not_isParanorm_eulerRieszLInftySpace_of_not_pos_sInf (hsInf : ¬ 0 < sInf (Set.range p)) :
    ¬ IsParanorm ℝ (fun x : EulerRieszLInftySpace τ hq hQ hp_pos hp_bdd ↦
      eulerRieszParanorm τ q Q p
        (matrixDomainToSeqLM (eulerRieszFracMatrix τ q Q)
          (isTriangleMatrix_eulerRieszFracMatrix τ hq hQ)
          (maddoxLInftyToSeqLM ℝ hp_pos hp_bdd) x)) := by
  intro hg
  have hcomp := hg.comp_linearEquiv (eulerRieszLInftySpaceEquiv τ hq hQ hp_pos hp_bdd).symm
  rw [show (fun y : MaddoxLInfty ℝ p hp_pos hp_bdd ↦ eulerRieszParanorm τ q Q p
      (matrixDomainToSeqLM (eulerRieszFracMatrix τ q Q)
        (isTriangleMatrix_eulerRieszFracMatrix τ hq hQ) (maddoxLInftyToSeqLM ℝ hp_pos hp_bdd)
        ((eulerRieszLInftySpaceEquiv τ hq hQ hp_pos hp_bdd).symm y))) =
      fun y : MaddoxLInfty ℝ p hp_pos hp_bdd ↦ maddoxParanorm p (y : ℕ → ℝ) from funext fun y ↦ by
    rw [eulerRieszParanorm_eq_maddoxParanorm_lInftySpace τ hq hQ hp_pos hp_bdd,
      (eulerRieszLInftySpaceEquiv τ hq hQ hp_pos hp_bdd).apply_symm_apply]] at hcomp
  exact not_isParanorm_maddoxLInfty_of_not_pos_sInf hsInf hcomp

private lemma not_pos_sInf_inv_nat_succ :
    ¬ 0 < sInf (Set.range fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) := fun hpos ↦ by
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
  linarith [csInf_le ⟨(0 : ℝ), Set.forall_mem_range.2 fun j ↦ (inv_nat_succ_pos j).le⟩ ⟨k, rfl⟩]

/-- Concrete sharpness counterexample for `\label{th3.1}` on `EulerRieszCSpace`: at
`p k = 1 / ((k : ℝ) + 1)`, `eulerRieszParanorm` fails to be a paranorm. -/
theorem not_isParanorm_eulerRieszCSpace_inv :
    ¬ IsParanorm ℝ (fun x : EulerRieszCSpace τ hq hQ inv_nat_succ_pos inv_nat_succ_bddAbove ↦
      eulerRieszParanorm τ q Q (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1))
        (matrixDomainToSeqLM (eulerRieszFracMatrix τ q Q)
          (isTriangleMatrix_eulerRieszFracMatrix τ hq hQ)
          (maddoxCToSeqLM ℝ inv_nat_succ_pos inv_nat_succ_bddAbove) x)) :=
  not_isParanorm_eulerRieszCSpace_of_not_pos_sInf τ hq hQ
    (p := fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1))
    inv_nat_succ_pos inv_nat_succ_bddAbove not_pos_sInf_inv_nat_succ

/-- Concrete sharpness counterexample for `\label{th3.1}` on `EulerRieszLInftySpace`: at
`p k = 1 / ((k : ℝ) + 1)`, `eulerRieszParanorm` fails to be a paranorm. -/
theorem not_isParanorm_eulerRieszLInftySpace_inv :
    ¬ IsParanorm ℝ
      (fun x : EulerRieszLInftySpace τ hq hQ inv_nat_succ_pos inv_nat_succ_bddAbove ↦
        eulerRieszParanorm τ q Q (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1))
          (matrixDomainToSeqLM (eulerRieszFracMatrix τ q Q)
            (isTriangleMatrix_eulerRieszFracMatrix τ hq hQ)
            (maddoxLInftyToSeqLM ℝ inv_nat_succ_pos inv_nat_succ_bddAbove) x)) :=
  not_isParanorm_eulerRieszLInftySpace_of_not_pos_sInf τ hq hQ
    (p := fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1))
    inv_nat_succ_pos inv_nat_succ_bddAbove not_pos_sInf_inv_nat_succ

end IsomorphismsAndParanorms

/-! ### Section 6: Concrete non-degenerate intended-domain witness -/

section Witness

/-- Positivity of the concrete exponent sequence `p k = 1 + 1 / (k + 2)`. -/
theorem witnessExp_pos (k : ℕ) : (0 : ℝ) < 1 + 1 / ((k : ℝ) + 2) := by positivity

/-- Upper boundedness of the concrete exponent sequence `p k = 1 + 1 / (k + 2)`. -/
theorem witnessExp_bddAbove :
    BddAbove (Set.range fun k : ℕ ↦ (1 : ℝ) + 1 / ((k : ℝ) + 2)) := by
  refine ⟨3 / 2, Set.forall_mem_range.2 fun k ↦ ?_⟩
  have hk : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  linarith [one_div_le_one_div_of_le (by norm_num) hk]

private lemma witnessExp_sInf_pos :
    (0 : ℝ) < sInf (Set.range fun k : ℕ ↦ (1 : ℝ) + 1 / ((k : ℝ) + 2)) := by
  refine lt_of_lt_of_le zero_lt_one (le_csInf (Set.range_nonempty _) ?_)
  rintro _ ⟨k, rfl⟩
  linarith [show (0 : ℝ) ≤ 1 / ((k : ℝ) + 2) by positivity]

private lemma witnessQ_pos (k : ℕ) : 0 < rieszPartialSum (fun _ : ℕ ↦ (1 : ℝ)) k :=
  rieszPartialSum_pos (fun _ ↦ zero_lt_one) k

/-- Non-vanishing of the concrete Riesz partial sums `Q_k = ∑_{i=0}^k 1`. -/
theorem witnessQ_ne_zero (k : ℕ) : rieszPartialSum (fun _ : ℕ ↦ (1 : ℝ)) k ≠ 0 :=
  rieszPartialSum_ne_zero (fun _ ↦ zero_lt_one) k

/-- Joint intended-domain satisfaction of all standing hypotheses at `τ = 1 / 2`, `q _ = 1`,
`Q = rieszPartialSum q`, and `p k = 1 + 1 / (k + 2)`. -/
theorem witness_standing_hypotheses :
    let τ : ℝ := 1 / 2
    let q : ℕ → ℝ := fun _ ↦ 1
    let Q : ℕ → ℝ := rieszPartialSum q
    let p : ℕ → ℝ := fun k ↦ 1 + 1 / ((k : ℝ) + 2)
    (0 < τ ∧ τ < 1) ∧ (∀ k, 0 < q k) ∧ (∀ k, 0 < Q k) ∧ (∀ k, 0 < p k) ∧
      BddAbove (Set.range p) ∧ 0 < sInf (Set.range p) :=
  ⟨⟨by norm_num, by norm_num⟩, fun _ ↦ zero_lt_one, witnessQ_pos, witnessExp_pos,
    witnessExp_bddAbove, witnessExp_sInf_pos⟩

/-- Non-zero concrete inhabitant of `EulerRieszC0Space` at `τ = 1 / 2`, `q _ = 1`,
`Q = rieszPartialSum q`, `p k = 1 + 1 / (k + 2)` given by `(B̃^(1/2))⁻¹ e^(0)`. -/
noncomputable def witnessEulerRieszC0 :
    EulerRieszC0Space (1 / 2) (fun _ ↦ one_ne_zero) witnessQ_ne_zero
      witnessExp_pos witnessExp_bddAbove :=
  ⟨maddoxC0BasisVec ℝ witnessExp_pos witnessExp_bddAbove 0⟩
@[simp] theorem witnessEulerRieszC0_toTarget_apply (k : ℕ) :
    witnessEulerRieszC0.toTarget k = unitSeq 0 k :=
  maddoxC0BasisVec_apply ℝ 0 k

/-- Concrete inhabitant of `EulerRieszCSpace` at `τ = 1 / 2`, `q _ = 1`, `Q = rieszPartialSum q`,
`p k = 1 + 1 / (k + 2)` given by `(B̃^(1/2))⁻¹ e`. -/
noncomputable def witnessEulerRieszC :
    EulerRieszCSpace (1 / 2) (fun _ ↦ one_ne_zero) witnessQ_ne_zero
      witnessExp_pos witnessExp_bddAbove :=
  ⟨maddoxCConstOne ℝ witnessExp_pos witnessExp_bddAbove⟩
@[simp] theorem witnessEulerRieszC_toTarget_apply (k : ℕ) : witnessEulerRieszC.toTarget k = 1 :=
  maddoxCConstOne_apply ℝ k

/-- Concrete inhabitant of `EulerRieszLInftySpace` at `τ = 1 / 2`, `q _ = 1`,
`Q = rieszPartialSum q`, `p k = 1 + 1 / (k + 2)` given by `(B̃^(1/2))⁻¹ ((-1)^n)`. -/
noncomputable def witnessEulerRieszLInfty :
    EulerRieszLInftySpace (1 / 2) (fun _ ↦ one_ne_zero) witnessQ_ne_zero
      witnessExp_pos witnessExp_bddAbove :=
  ⟨⟨⟨fun n : ℕ ↦ (-1 : ℝ) ^ n, by
    rw [memMaddoxLInfty_def]
    refine ⟨1, Set.forall_mem_range.2 fun n ↦ ?_⟩
    rw [Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow, Real.one_rpow]⟩⟩⟩
@[simp] theorem witnessEulerRieszLInfty_toTarget_apply (k : ℕ) :
    witnessEulerRieszLInfty.toTarget k = (-1 : ℝ) ^ k := (rfl)

/-- `witnessEulerRieszC0` is nonzero (`1`-st coordinate is `-1 / 2`) and lies in
`[c₀, Δ^(1/2), p]_{er}`. -/
theorem witnessEulerRieszC0_mem_and_ne_zero :
    let x := matrixDomainToSeqLM (eulerRieszFracMatrix (1 / 2) (fun _ ↦ 1)
        (rieszPartialSum (fun _ ↦ 1)))
      (isTriangleMatrix_eulerRieszFracMatrix (1 / 2) (fun _ ↦ one_ne_zero) witnessQ_ne_zero)
      (maddoxC0ToSeqLM ℝ witnessExp_pos witnessExp_bddAbove) witnessEulerRieszC0
    x ∈ eulerRieszC0Set (1 / 2) (fun _ ↦ 1) (rieszPartialSum (fun _ ↦ 1))
        (fun k ↦ 1 + 1 / ((k : ℝ) + 2)) ∧ x ≠ 0 ∧ x 1 = -(1 / 2) := by
  intro x
  have hx_mem : x ∈ eulerRieszC0Set (1 / 2) (fun _ ↦ 1) (rieszPartialSum (fun _ ↦ 1))
      (fun k ↦ 1 + 1 / ((k : ℝ) + 2)) := by
    rw [← range_eulerRieszC0SpaceToSeqLM (1 / 2) (fun _ ↦ one_ne_zero) witnessQ_ne_zero
      witnessExp_pos witnessExp_bddAbove]
    exact ⟨witnessEulerRieszC0, rfl⟩
  have hx_eq : x = fun n ↦
      eulerRieszFracInvMatrix (1 / 2) (fun _ ↦ 1) (rieszPartialSum (fun _ ↦ 1)) n 0 := by
    have hx_trans : x = matrixTransform
        (eulerRieszFracInvMatrix (1 / 2) (fun _ ↦ 1) (rieszPartialSum (fun _ ↦ 1)))
        (unitSeq 0) := by
      dsimp only [x]
      rw [matrixDomainToSeqLM_apply, triMatrixInv_eulerRieszFracMatrix (1 / 2)
        (fun _ ↦ one_ne_zero) witnessQ_ne_zero]
      congr 1; ext k; rw [maddoxC0ToSeqLM_apply, witnessEulerRieszC0_toTarget_apply]
    rw [hx_trans]; exact matrixTransform_unitSeq _ 0
  have hx1 : x 1 = -(1 / 2) := by rw [hx_eq]; exact eulerRieszFracInvMatrix_half_constOne_one_zero
  refine ⟨hx_mem, fun h0 ↦ ?_, hx1⟩
  rw [h0, Pi.zero_apply] at hx1; norm_num at hx1

/-- `witnessEulerRieszC` separates `[c, Δ^(1/2), p]_{er}` from `[c₀, Δ^(1/2), p]_{er}`. -/
theorem witnessEulerRieszC_mem_diff :
    let x := matrixDomainToSeqLM (eulerRieszFracMatrix (1 / 2) (fun _ ↦ 1)
        (rieszPartialSum (fun _ ↦ 1)))
      (isTriangleMatrix_eulerRieszFracMatrix (1 / 2) (fun _ ↦ one_ne_zero) witnessQ_ne_zero)
      (maddoxCToSeqLM ℝ witnessExp_pos witnessExp_bddAbove) witnessEulerRieszC
    x ∈ eulerRieszCSet (1 / 2) (fun _ ↦ 1) (rieszPartialSum (fun _ ↦ 1))
        (fun k ↦ 1 + 1 / ((k : ℝ) + 2)) \
      eulerRieszC0Set (1 / 2) (fun _ ↦ 1) (rieszPartialSum (fun _ ↦ 1))
        (fun k ↦ 1 + 1 / ((k : ℝ) + 2)) := by
  intro x
  have hx_mem : x ∈ eulerRieszCSet (1 / 2) (fun _ ↦ 1) (rieszPartialSum (fun _ ↦ 1))
      (fun k ↦ 1 + 1 / ((k : ℝ) + 2)) := by
    rw [← range_eulerRieszCSpaceToSeqLM (1 / 2) (fun _ ↦ one_ne_zero) witnessQ_ne_zero
      witnessExp_pos witnessExp_bddAbove]
    exact ⟨witnessEulerRieszC, rfl⟩
  have hnot : x ∉ eulerRieszC0Set (1 / 2) (fun _ ↦ 1) (rieszPartialSum (fun _ ↦ 1))
      (fun k ↦ 1 + 1 / ((k : ℝ) + 2)) := by
    intro hx0
    rw [mem_eulerRieszC0Set_iff_memMaddoxC0, memMaddoxC0_def] at hx0
    have htrans : matrixTransform (eulerRieszFracMatrix (1 / 2) (fun _ ↦ 1)
        (rieszPartialSum (fun _ ↦ 1))) x = fun _ ↦ 1 := by
      dsimp only [x]; rw [matrixTransform_matrixDomainToSeqLM]
      ext k; rw [maddoxCToSeqLM_apply, witnessEulerRieszC_toTarget_apply]
    rw [htrans] at hx0
    have hconst : (fun k : ℕ ↦ ‖(1 : ℝ)‖ ^ (1 + 1 / ((k : ℝ) + 2))) = fun _ ↦ (1 : ℝ) := by
      ext k; simp
    rw [hconst] at hx0
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hx0)
  exact ⟨hx_mem, hnot⟩

private lemma not_memConvergentSeq_negOnePow : ¬ MemConvergentSeq (fun n : ℕ ↦ (-1 : ℝ) ^ n) := by
  rw [memConvergentSeq_def]; rintro ⟨l, hl⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hl 1 zero_lt_one
  have h1 := hN (2 * N) (by omega); have h2 := hN (2 * N + 1) (by omega)
  rw [pow_mul, neg_one_sq, one_pow, Real.dist_eq] at h1
  rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, Real.dist_eq] at h2
  linarith [abs_lt.1 h1, abs_lt.1 h2]

/-- Refutation of the literal `main.tex:143` condition `lim_{m → ∞} |(B̃^(τ) x)_m|^{p_k} exists`
for `[c, Δ^(τ), p]_{er}`: for `τ = 0`, `q _ = 1`, `Q = rieszPartialSum q`, `p _ = 1`, and
`x = (B̃^(0))⁻¹ ((-1)^n)`, `|(B̃^(0) x)_m|^{p_m} = 1 → 1` converges while
`x ∉ [c, Δ^(0), p]_{er}`. -/
theorem not_eulerRieszCSet_eq_rpow_exists :
    let q : ℕ → ℝ := fun _ ↦ 1
    let Q : ℕ → ℝ := rieszPartialSum q
    let p : ℕ → ℝ := fun _ ↦ 1
    let x : ℕ → ℝ :=
      matrixTransform (eulerRieszFracInvMatrix 0 q Q) (fun n : ℕ ↦ (-1 : ℝ) ^ n)
    (∃ L : ℝ,
      Tendsto (fun m ↦ |matrixTransform (eulerRieszFracMatrix 0 q Q) x m| ^ p m)
        atTop (𝓝 L)) ∧
      x ∉ eulerRieszCSet 0 q Q p := by
  intro q Q p x
  have htrans : matrixTransform (eulerRieszFracMatrix 0 q Q) x = fun n : ℕ ↦ (-1 : ℝ) ^ n :=
    matrixTransform_eulerRieszFracMatrix_right 0 (fun _ ↦ one_ne_zero) witnessQ_ne_zero
      (fun n : ℕ ↦ (-1 : ℝ) ^ n)
  refine ⟨⟨1, tendsto_const_nhds.congr fun m ↦ ?_⟩, fun hx ↦ ?_⟩
  · rw [htrans]
    dsimp only [p]
    rw [Real.rpow_one, abs_pow, abs_neg, abs_one, one_pow]
  · rw [mem_eulerRieszCSet_iff_memMaddoxC, htrans] at hx
    exact not_memConvergentSeq_negOnePow ((memMaddoxC_one_iff _).1 hx)

/-- `witnessEulerRieszLInfty` separates `[ℓ_∞, Δ^(1/2), p]_{er}` from `[c, Δ^(1/2), p]_{er}`. -/
theorem witnessEulerRieszLInfty_mem_diff :
    let x := matrixDomainToSeqLM (eulerRieszFracMatrix (1 / 2) (fun _ ↦ 1)
        (rieszPartialSum (fun _ ↦ 1)))
      (isTriangleMatrix_eulerRieszFracMatrix (1 / 2) (fun _ ↦ one_ne_zero) witnessQ_ne_zero)
      (maddoxLInftyToSeqLM ℝ witnessExp_pos witnessExp_bddAbove) witnessEulerRieszLInfty
    x ∈ eulerRieszLInftySet (1 / 2) (fun _ ↦ 1) (rieszPartialSum (fun _ ↦ 1))
        (fun k ↦ 1 + 1 / ((k : ℝ) + 2)) \
      eulerRieszCSet (1 / 2) (fun _ ↦ 1) (rieszPartialSum (fun _ ↦ 1))
        (fun k ↦ 1 + 1 / ((k : ℝ) + 2)) := by
  intro x
  have hx_mem : x ∈ eulerRieszLInftySet (1 / 2) (fun _ ↦ 1) (rieszPartialSum (fun _ ↦ 1))
      (fun k ↦ 1 + 1 / ((k : ℝ) + 2)) := by
    rw [← range_eulerRieszLInftySpaceToSeqLM (1 / 2) (fun _ ↦ one_ne_zero) witnessQ_ne_zero
      witnessExp_pos witnessExp_bddAbove]
    exact ⟨witnessEulerRieszLInfty, rfl⟩
  have hnot : x ∉ eulerRieszCSet (1 / 2) (fun _ ↦ 1) (rieszPartialSum (fun _ ↦ 1))
      (fun k ↦ 1 + 1 / ((k : ℝ) + 2)) := by
    intro hxc; rw [mem_eulerRieszCSet_iff_memMaddoxC] at hxc
    have htrans : matrixTransform (eulerRieszFracMatrix (1 / 2) (fun _ ↦ 1)
        (rieszPartialSum (fun _ ↦ 1))) x = fun n : ℕ ↦ (-1 : ℝ) ^ n := by
      dsimp only [x]; rw [matrixTransform_matrixDomainToSeqLM]
      ext k; rw [maddoxLInftyToSeqLM_apply, witnessEulerRieszLInfty_toTarget_apply]
    rw [htrans] at hxc
    exact not_memConvergentSeq_negOnePow (hxc.memConvergentSeq witnessExp_pos witnessExp_bddAbove)
  exact ⟨hx_mem, hnot⟩

/-- Strict inclusion `[c₀, Δ^(1/2), p]_{er} ⊂ [c, Δ^(1/2), p]_{er}` at the concrete witness. -/
theorem eulerRieszC0Set_ssubset_eulerRieszCSet_witness :
    eulerRieszC0Set (1 / 2) (fun _ ↦ 1) (rieszPartialSum (fun _ ↦ 1))
        (fun k ↦ 1 + 1 / ((k : ℝ) + 2)) ⊂
      eulerRieszCSet (1 / 2) (fun _ ↦ 1) (rieszPartialSum (fun _ ↦ 1))
        (fun k ↦ 1 + 1 / ((k : ℝ) + 2)) :=
  (Set.ssubset_iff_of_subset (eulerRieszC0Set_subset_eulerRieszCSet _ _ _ _)).2
    ⟨_, witnessEulerRieszC_mem_diff.1, witnessEulerRieszC_mem_diff.2⟩

/-- Strict inclusion `[c, Δ^(1/2), p]_{er} ⊂ [ℓ_∞, Δ^(1/2), p]_{er}` at the concrete witness. -/
theorem eulerRieszCSet_ssubset_eulerRieszLInftySet_witness :
    eulerRieszCSet (1 / 2) (fun _ ↦ 1) (rieszPartialSum (fun _ ↦ 1))
        (fun k ↦ 1 + 1 / ((k : ℝ) + 2)) ⊂
      eulerRieszLInftySet (1 / 2) (fun _ ↦ 1) (rieszPartialSum (fun _ ↦ 1))
        (fun k ↦ 1 + 1 / ((k : ℝ) + 2)) :=
  (Set.ssubset_iff_of_subset
    (eulerRieszCSet_subset_eulerRieszLInftySet _ _ _ witnessExp_pos witnessExp_bddAbove)).2
    ⟨_, witnessEulerRieszLInfty_mem_diff.1, witnessEulerRieszLInfty_mem_diff.2⟩

end Witness

end Papers.arxiv_2301_05828
