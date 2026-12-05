module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. Areshidze, L. -E. Persson, G. Tephnadze,
   "On the divergence of F\'ejer means with respect to Vilenkin systems on the set of measure
   zero", arXiv:2311.13780 (v1), https://arxiv.org/abs/2311.13780. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_13780.Construction

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Fejér Mean Decomposition and Everywhere Divergence on a Measure-Zero Set

This module proves the main theorem (`Theorem_11`) of `arXiv:2311.13780v1`: for every Vilenkin
system satisfying `∀ k, 2 ≤ m k`, every exponent `1 ≤ p < ∞`, and every
`Vilenkin.haarMeasure m hm`-null set `E ⊆ Vilenkin.Group m`, the explicitly constructed function
`divergentFun hm hE hp` belongs to `L^p(G_m, μ)` and both its canonical Vilenkin–Fejér means
`Vilenkin.fejerMean m hm n f x` (the zero-indexed Cesàro average on `main.tex` L259 LHS) and the
triangular-multiplier means `fejerMeanMultiplier m hm n f x` (`main.tex` L259 RHS / `\eqref{363}`)
diverge at every point `x ∈ E`.

## Main declarations

- `Papers.arxiv_2311_13780.fejerLowIdx`, `Papers.arxiv_2311_13780.fejerBlockEnd`,
  `Papers.arxiv_2311_13780.fejerHighIdx`: block frequency cutoffs `M_{α_j} + M_{β_{j+1}}`,
  `M_{α_{j+1}} + M_{β_{j+1}}`, and `(M_{α_{j+1}} + M_{β_{j+1}})^3`.
- `Papers.arxiv_2311_13780.fejerTermI`, `Papers.arxiv_2311_13780.fejerTermII`,
  `Papers.arxiv_2311_13780.fejerTermIII`, `Papers.arxiv_2311_13780.fejerDiff_eq`: exact
  `I_j - II_j + III_j` decomposition (`\eqref{363}`) of
  `σ_{(M_{α_{j+1}} + M_{β_{j+1}})^3} f - σ_{M_{α_j} + M_{β_{j+1}}} f`.
- `Papers.arxiv_2311_13780.norm_fejerTermII_le`,
  `Papers.arxiv_2311_13780.tendsto_norm_fejerTermII_zero`,
  `Papers.arxiv_2311_13780.norm_fejerTermIII_le`,
  `Papers.arxiv_2311_13780.tendsto_norm_fejerTermIII_zero`: uniform convergence of `II_j` and
  `III_j` to `0`.
- `Papers.arxiv_2311_13780.not_tendsto_fejerMeanMultiplier_divergentFun`,
  `Papers.arxiv_2311_13780.not_tendsto_vilenkinFejerMean_divergentFun`,
  `Papers.arxiv_2311_13780.vilenkinFejerMean_divergent_on_measure_zero`,
  `Papers.arxiv_2311_13780.vilenkinFejerMean_divergent_on_measure_zero_Lp`,
  `Papers.arxiv_2311_13780.fejerMeanMultiplier_divergent_on_measure_zero`: pointwise
  divergence of `divergentFun` and main theorem (`Theorem_11`) in `MemLp`, bundled `Lp`, and
  triangular-multiplier forms.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2311.13780v1`):
- Fejér decomposition `\eqref{363}` (L363–367): `Papers.arxiv_2311_13780.fejerLowIdx`,
  `Papers.arxiv_2311_13780.fejerHighIdx`, `Papers.arxiv_2311_13780.fejerTermI`,
  `Papers.arxiv_2311_13780.fejerTermII`, `Papers.arxiv_2311_13780.fejerTermIII`,
  `Papers.arxiv_2311_13780.fejerDiff_eq`.
- Remainder bounds (L369–380): `Papers.arxiv_2311_13780.norm_fejerTermII_le`,
  `Papers.arxiv_2311_13780.tendsto_norm_fejerTermII_zero`,
  `Papers.arxiv_2311_13780.norm_fejerTermIII_le`,
  `Papers.arxiv_2311_13780.tendsto_norm_fejerTermIII_zero`.
- Lower bound on `|I|` and divergence on `E` (`Theorem_11`, L304–307, L381):
  `Papers.arxiv_2311_13780.not_tendsto_fejerMeanMultiplier_divergentFun`,
  `Papers.arxiv_2311_13780.not_tendsto_vilenkinFejerMean_divergentFun`,
  `Papers.arxiv_2311_13780.vilenkinFejerMean_divergent_on_measure_zero`,
  `Papers.arxiv_2311_13780.vilenkinFejerMean_divergent_on_measure_zero_Lp`,
  `Papers.arxiv_2311_13780.fejerMeanMultiplier_divergent_on_measure_zero`.

## Formalization Notes

In `main.tex`, `\eqref{363}` writes `c_k^l` instead of the shifted
coefficient `c_{k - M_{β_{l+1}}}^l` and uses the triangular-multiplier form `fejerMeanMultiplier`
(matching `main.tex` L259 RHS) rather than the zero-indexed average `Vilenkin.fejerMean` (matching
`main.tex` L259 LHS); both forms diverge everywhere on `E`. See `README.md#formalization-notes`.
-/

public section

open Filter Set Finset MeasureTheory PaperLib
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2311_13780

/-! ### Section 1: Frequency Cutoffs and `I - II + III` Decomposition -/

/-- Lower Fejér cutoff index `n_j = M_{α_j} + M_{β_{j+1}}` of the `j`-th spectral block. -/
noncomputable def fejerLowIdx {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) (j : ℕ) : ℕ :=
  Vilenkin.radix m (alphaSeq hm hE j) + Vilenkin.radix m (betaSeq hm hE (j + 1))

/-- Definitional formula for `fejerLowIdx`. -/
theorem fejerLowIdx_def {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) (j : ℕ) :
    fejerLowIdx hm hE j =
      Vilenkin.radix m (alphaSeq hm hE j) + Vilenkin.radix m (betaSeq hm hE (j + 1)) := by
  rw [fejerLowIdx]

/-- Upper spectral endpoint `U_j = M_{α_{j+1}} + M_{β_{j+1}}` of the `j`-th shifted block. -/
noncomputable def fejerBlockEnd {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) (j : ℕ) : ℕ :=
  Vilenkin.radix m (alphaSeq hm hE (j + 1)) + Vilenkin.radix m (betaSeq hm hE (j + 1))

/-- Definitional formula for `fejerBlockEnd`. -/
theorem fejerBlockEnd_def {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) (j : ℕ) :
    fejerBlockEnd hm hE j =
      Vilenkin.radix m (alphaSeq hm hE (j + 1)) + Vilenkin.radix m (betaSeq hm hE (j + 1)) := by
  rw [fejerBlockEnd]

/-- Upper Fejér cutoff index `N_j = (M_{α_{j+1}} + M_{β_{j+1}})^3` of the `j`-th block. -/
noncomputable def fejerHighIdx {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) (j : ℕ) : ℕ :=
  fejerBlockEnd hm hE j ^ 3

/-- Definitional formula for `fejerHighIdx`. -/
theorem fejerHighIdx_def {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) (j : ℕ) :
    fejerHighIdx hm hE j =
      (Vilenkin.radix m (alphaSeq hm hE (j + 1)) +
        Vilenkin.radix m (betaSeq hm hE (j + 1))) ^ 3 := by
  rw [fejerHighIdx, fejerBlockEnd]

/-- Oscillatory main term `I_j(x) = ψ_{M_{β_{j+1}}}(x) P_j(x)` of the `j`-th Fejér difference. -/
noncomputable def fejerTermI {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) (j : ℕ)
    (x : Vilenkin.Group m) : ℂ :=
  shiftedBlockTerm hm hE j x

/-- Definitional formula for `fejerTermI`. -/
theorem fejerTermI_def {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) (j : ℕ)
    (x : Vilenkin.Group m) :
    fejerTermI hm hE j x = shiftedBlockTerm hm hE j x := by
  rw [fejerTermI]

/-- Current-block Cesàro remainder `II_j(x)` of the `j`-th Fejér difference. -/
noncomputable def fejerTermII {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) (j : ℕ)
    (x : Vilenkin.Group m) : ℂ :=
  ∑ k ∈ Finset.Ico (fejerLowIdx hm hE j) (fejerBlockEnd hm hE j),
    ((k : ℂ) / (fejerHighIdx hm hE j : ℂ)) *
      blockPolyCoeff hm hE j (k - Vilenkin.radix m (betaSeq hm hE (j + 1))) *
      Vilenkin.vilenkinFun m k x

/-- Definitional formula for `fejerTermII`. -/
theorem fejerTermII_def {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) (j : ℕ)
    (x : Vilenkin.Group m) :
    fejerTermII hm hE j x =
      ∑ k ∈ Finset.Ico (fejerLowIdx hm hE j) (fejerBlockEnd hm hE j),
        ((k : ℂ) / (fejerHighIdx hm hE j : ℂ)) *
          blockPolyCoeff hm hE j (k - Vilenkin.radix m (betaSeq hm hE (j + 1))) *
          Vilenkin.vilenkinFun m k x := by
  rw [fejerTermII]

/-- Earlier-blocks Cesàro remainder `III_j(x)` of the `j`-th Fejér difference. -/
noncomputable def fejerTermIII {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) (j : ℕ)
    (x : Vilenkin.Group m) : ℂ :=
  ∑ l ∈ Finset.range j,
    ∑ k ∈ Finset.Ico (fejerLowIdx hm hE l) (fejerBlockEnd hm hE l),
      (((k : ℂ) / (fejerLowIdx hm hE j : ℂ) - (k : ℂ) / (fejerHighIdx hm hE j : ℂ)) *
        blockPolyCoeff hm hE l (k - Vilenkin.radix m (betaSeq hm hE (l + 1)))) *
        Vilenkin.vilenkinFun m k x

/-- Definitional formula for `fejerTermIII`. -/
theorem fejerTermIII_def {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) (j : ℕ)
    (x : Vilenkin.Group m) :
    fejerTermIII hm hE j x =
      ∑ l ∈ Finset.range j,
        ∑ k ∈ Finset.Ico (fejerLowIdx hm hE l) (fejerBlockEnd hm hE l),
          (((k : ℂ) / (fejerLowIdx hm hE j : ℂ) - (k : ℂ) / (fejerHighIdx hm hE j : ℂ)) *
            blockPolyCoeff hm hE l (k - Vilenkin.radix m (betaSeq hm hE (l + 1)))) *
            Vilenkin.vilenkinFun m k x := by
  rw [fejerTermIII]

private lemma fejerLowIdx_lt_fejerBlockEnd {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) (j : ℕ) :
    fejerLowIdx hm hE j < fejerBlockEnd hm hE j := by
  rw [fejerLowIdx_def, fejerBlockEnd_def]
  exact (modulus_chain_ineq hm hE j).2.2.1

private lemma two_le_fejerBlockEnd {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) (j : ℕ) :
    2 ≤ fejerBlockEnd hm hE j := by
  rw [fejerBlockEnd_def]
  have h1 : 2 ^ 2 ≤ Vilenkin.radix m (betaSeq hm hE (j + 1)) := by
    have hpow := Vilenkin.two_pow_le_radix hm (betaSeq hm hE (j + 1))
    have hb := two_le_betaSeq_succ hm hE j
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) hb).trans hpow
  omega

private lemma fejerBlockEnd_lt_fejerHighIdx {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) (j : ℕ) :
    fejerBlockEnd hm hE j < fejerHighIdx hm hE j := by
  rw [fejerHighIdx_def, fejerBlockEnd_def]
  set U := Vilenkin.radix m (alphaSeq hm hE (j + 1)) + Vilenkin.radix m (betaSeq hm hE (j + 1))
  have hU : 2 ≤ U := by simpa only [fejerBlockEnd_def] using two_le_fejerBlockEnd hm hE j
  have hsq : 4 ≤ U * U := Nat.mul_le_mul hU hU
  calc U = 1 * U := (one_mul U).symm
    _ < (U * U) * U := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    _ = U ^ 3 := by ring

private lemma fejerLowIdx_lt_fejerHighIdx {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) (j : ℕ) :
    fejerLowIdx hm hE j < fejerHighIdx hm hE j :=
  (fejerLowIdx_lt_fejerBlockEnd hm hE j).trans (fejerBlockEnd_lt_fejerHighIdx hm hE j)

private lemma strictMono_fejerLowIdx {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) :
    StrictMono (fejerLowIdx hm hE) := by
  intro a b hab
  have h1 := fejerLowIdx_lt_fejerBlockEnd hm hE a
  have h2 := shiftedBlock_strictly_ordered hm hE hab
  rw [fejerLowIdx_def] at h1 ⊢
  rw [fejerBlockEnd_def] at h1
  exact h1.trans h2

private lemma fejerHighIdx_lt_fejerLowIdx_succ {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) (j : ℕ) :
    fejerHighIdx hm hE j < fejerLowIdx hm hE (j + 1) := by
  rw [fejerHighIdx_def, fejerLowIdx_def]
  exact (modulus_chain_ineq hm hE (j + 1)).2.1

private lemma strictMono_fejerHighIdx {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) :
    StrictMono (fejerHighIdx hm hE) :=
  strictMono_nat_of_lt_succ fun j ↦
    (fejerHighIdx_lt_fejerLowIdx_succ hm hE j).trans (fejerLowIdx_lt_fejerHighIdx hm hE (j + 1))

private lemma sum_range_divergentFun_eq {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) {p : ℝ} (hp : 1 ≤ p)
    {N J : ℕ}
    (hsub : ∀ l < J, Finset.Ico (fejerLowIdx hm hE l) (fejerBlockEnd hm hE l) ⊆ Finset.range N)
    (hdisj : ∀ l ≥ J, Disjoint (Finset.range N)
      (Finset.Ico (fejerLowIdx hm hE l) (fejerBlockEnd hm hE l)))
    (g : ℕ → ℂ) (x : Vilenkin.Group m) :
    ∑ k ∈ Finset.range N,
        (g k * Vilenkin.fourierCoeff m hm (divergentFun hm hE hp) k) *
          Vilenkin.vilenkinFun m k x =
      ∑ l ∈ Finset.range J,
        ∑ k ∈ Finset.Ico (fejerLowIdx hm hE l) (fejerBlockEnd hm hE l),
          (g k * blockPolyCoeff hm hE l (k - Vilenkin.radix m (betaSeq hm hE (l + 1)))) *
            Vilenkin.vilenkinFun m k x := by
  classical
  let B : ℕ → Finset ℕ := fun l ↦
    Finset.Ico (fejerLowIdx hm hE l) (fejerBlockEnd hm hE l)
  let S : Finset ℕ := (Finset.range J).biUnion B
  have hS : S ⊆ Finset.range N := Finset.biUnion_subset.2 fun l hl ↦ hsub l (Finset.mem_range.1 hl)
  have hzero : ∀ k ∈ Finset.range N, k ∉ S →
      (g k * Vilenkin.fourierCoeff m hm (divergentFun hm hE hp) k) *
        Vilenkin.vilenkinFun m k x = 0 := by
    intro k hkN hkS
    have hnot : ∀ l : ℕ, k ∉ Finset.Ico
        (Vilenkin.radix m (alphaSeq hm hE l) + Vilenkin.radix m (betaSeq hm hE (l + 1)))
        (Vilenkin.radix m (alphaSeq hm hE (l + 1)) +
          Vilenkin.radix m (betaSeq hm hE (l + 1))) := by
      intro l
      rw [← fejerLowIdx_def hm hE l, ← fejerBlockEnd_def hm hE l]
      change k ∉ B l
      by_cases hl : l < J
      · exact fun hmem ↦ hkS (Finset.mem_biUnion.2 ⟨l, Finset.mem_range.2 hl, hmem⟩)
      · exact Finset.disjoint_left.1 (hdisj l (not_lt.1 hl)) hkN
    rw [fourierCoeff_divergentFun_notMem hm hE hp hnot, mul_zero, zero_mul]
  have hB_disj : Set.PairwiseDisjoint (Finset.range J : Set ℕ) B := by
    intro l₁ _ l₂ _ hne
    simpa only [B, fejerLowIdx_def, fejerBlockEnd_def] using shiftedBlock_disjoint hm hE hne
  calc ∑ k ∈ Finset.range N,
        (g k * Vilenkin.fourierCoeff m hm (divergentFun hm hE hp) k) *
          Vilenkin.vilenkinFun m k x
      = ∑ k ∈ S,
          (g k * Vilenkin.fourierCoeff m hm (divergentFun hm hE hp) k) *
            Vilenkin.vilenkinFun m k x :=
          (Finset.sum_subset hS hzero).symm
    _ = ∑ l ∈ Finset.range J, ∑ k ∈ B l,
          (g k * Vilenkin.fourierCoeff m hm (divergentFun hm hE hp) k) *
            Vilenkin.vilenkinFun m k x :=
          Finset.sum_biUnion hB_disj
    _ = ∑ l ∈ Finset.range J, ∑ k ∈ B l,
          (g k * blockPolyCoeff hm hE l (k - Vilenkin.radix m (betaSeq hm hE (l + 1)))) *
            Vilenkin.vilenkinFun m k x := by
          refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k hk ↦ ?_
          have hk' : k ∈ Finset.Ico
              (Vilenkin.radix m (alphaSeq hm hE l) + Vilenkin.radix m (betaSeq hm hE (l + 1)))
              (Vilenkin.radix m (alphaSeq hm hE (l + 1)) +
                Vilenkin.radix m (betaSeq hm hE (l + 1))) := by
            simpa only [B, fejerLowIdx_def, fejerBlockEnd_def] using hk
          rw [fourierCoeff_divergentFun_mem hm hE hp hk']

private lemma fejerMeanMultiplier_low_eq {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) {p : ℝ} (hp : 1 ≤ p)
    (j : ℕ) (x : Vilenkin.Group m) :
    fejerMeanMultiplier m hm (fejerLowIdx hm hE j) (divergentFun hm hE hp) x =
      ∑ l ∈ Finset.range j,
        ∑ k ∈ Finset.Ico (fejerLowIdx hm hE l) (fejerBlockEnd hm hE l),
          ((1 - (k : ℂ) / (fejerLowIdx hm hE j : ℂ)) *
            blockPolyCoeff hm hE l (k - Vilenkin.radix m (betaSeq hm hE (l + 1)))) *
            Vilenkin.vilenkinFun m k x := by
  rw [fejerMeanMultiplier_def]
  refine sum_range_divergentFun_eq hm hE hp (fun l hl k hk ↦ ?_) (fun l hl ↦ ?_) _ x
  · rw [Finset.mem_Ico] at hk
    rw [Finset.mem_range]
    have hlt := shiftedBlock_strictly_ordered hm hE hl
    rw [← fejerBlockEnd_def hm hE l, ← fejerLowIdx_def hm hE j] at hlt
    exact hk.2.trans hlt
  · rw [Finset.disjoint_left]
    intro k hkN hkB
    rw [Finset.mem_range] at hkN
    rw [Finset.mem_Ico] at hkB
    have hle := (strictMono_fejerLowIdx hm hE).monotone hl
    omega

private lemma fejerMeanMultiplier_high_eq {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) {p : ℝ} (hp : 1 ≤ p)
    (j : ℕ) (x : Vilenkin.Group m) :
    fejerMeanMultiplier m hm (fejerHighIdx hm hE j) (divergentFun hm hE hp) x =
      (∑ l ∈ Finset.range j,
        ∑ k ∈ Finset.Ico (fejerLowIdx hm hE l) (fejerBlockEnd hm hE l),
          ((1 - (k : ℂ) / (fejerHighIdx hm hE j : ℂ)) *
            blockPolyCoeff hm hE l (k - Vilenkin.radix m (betaSeq hm hE (l + 1)))) *
            Vilenkin.vilenkinFun m k x) +
      ∑ k ∈ Finset.Ico (fejerLowIdx hm hE j) (fejerBlockEnd hm hE j),
        ((1 - (k : ℂ) / (fejerHighIdx hm hE j : ℂ)) *
          blockPolyCoeff hm hE j (k - Vilenkin.radix m (betaSeq hm hE (j + 1)))) *
          Vilenkin.vilenkinFun m k x := by
  rw [fejerMeanMultiplier_def]
  have h := sum_range_divergentFun_eq hm hE hp
    (N := fejerHighIdx hm hE j) (J := j + 1) (fun l hl k hk ↦ ?_) (fun l hl ↦ ?_)
    (fun k ↦ 1 - (k : ℂ) / (fejerHighIdx hm hE j : ℂ)) x
  · rw [h, Finset.sum_range_succ]
  · rw [Finset.mem_Ico] at hk
    rw [Finset.mem_range]
    have hlt_end : fejerBlockEnd hm hE l < fejerHighIdx hm hE j := by
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hl) with hlt | rfl
      · have hs := shiftedBlock_strictly_ordered hm hE hlt
        rw [← fejerBlockEnd_def hm hE l, ← fejerLowIdx_def hm hE j] at hs
        exact hs.trans (fejerLowIdx_lt_fejerHighIdx hm hE j)
      · exact fejerBlockEnd_lt_fejerHighIdx hm hE l
    exact hk.2.trans hlt_end
  · rw [Finset.disjoint_left]
    intro k hkN hkB
    rw [Finset.mem_range] at hkN
    rw [Finset.mem_Ico] at hkB
    have hlt := (fejerHighIdx_lt_fejerLowIdx_succ hm hE j).trans_le
      ((strictMono_fejerLowIdx hm hE).monotone hl)
    omega

/-- Exact Fejér difference identity (`\eqref{363}`, `main.tex` L363–367):
`fejerMeanMultiplier (M_{α_{j+1}} + M_{β_{j+1}})^3 f x -
 fejerMeanMultiplier (M_{α_j} + M_{β_{j+1}}) f x = I_j(x) - II_j(x) + III_j(x)`. -/
theorem fejerDiff_eq {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) {p : ℝ} (hp : 1 ≤ p)
    (j : ℕ) (x : Vilenkin.Group m) :
    fejerMeanMultiplier m hm (fejerHighIdx hm hE j) (divergentFun hm hE hp) x -
        fejerMeanMultiplier m hm (fejerLowIdx hm hE j) (divergentFun hm hE hp) x =
      fejerTermI hm hE j x - fejerTermII hm hE j x + fejerTermIII hm hE j x := by
  rw [fejerMeanMultiplier_high_eq hm hE hp j x, fejerMeanMultiplier_low_eq hm hE hp j x,
    fejerTermI_def, fejerTermII_def, fejerTermIII_def]
  have hcur :
      (∑ k ∈ Finset.Ico (fejerLowIdx hm hE j) (fejerBlockEnd hm hE j),
        ((1 - (k : ℂ) / (fejerHighIdx hm hE j : ℂ)) *
          blockPolyCoeff hm hE j (k - Vilenkin.radix m (betaSeq hm hE (j + 1)))) *
          Vilenkin.vilenkinFun m k x) =
      shiftedBlockTerm hm hE j x -
        ∑ k ∈ Finset.Ico (fejerLowIdx hm hE j) (fejerBlockEnd hm hE j),
          ((k : ℂ) / (fejerHighIdx hm hE j : ℂ)) *
            blockPolyCoeff hm hE j (k - Vilenkin.radix m (betaSeq hm hE (j + 1))) *
            Vilenkin.vilenkinFun m k x := by
    rw [shiftedBlockTerm_eq_sum hm hE j x, ← fejerLowIdx_def hm hE j, ← fejerBlockEnd_def hm hE j,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hprev :
      (∑ l ∈ Finset.range j,
        ∑ k ∈ Finset.Ico (fejerLowIdx hm hE l) (fejerBlockEnd hm hE l),
          ((1 - (k : ℂ) / (fejerHighIdx hm hE j : ℂ)) *
            blockPolyCoeff hm hE l (k - Vilenkin.radix m (betaSeq hm hE (l + 1)))) *
            Vilenkin.vilenkinFun m k x) -
      (∑ l ∈ Finset.range j,
        ∑ k ∈ Finset.Ico (fejerLowIdx hm hE l) (fejerBlockEnd hm hE l),
          ((1 - (k : ℂ) / (fejerLowIdx hm hE j : ℂ)) *
            blockPolyCoeff hm hE l (k - Vilenkin.radix m (betaSeq hm hE (l + 1)))) *
            Vilenkin.vilenkinFun m k x) =
      ∑ l ∈ Finset.range j,
        ∑ k ∈ Finset.Ico (fejerLowIdx hm hE l) (fejerBlockEnd hm hE l),
          (((k : ℂ) / (fejerLowIdx hm hE j : ℂ) - (k : ℂ) / (fejerHighIdx hm hE j : ℂ)) *
            blockPolyCoeff hm hE l (k - Vilenkin.radix m (betaSeq hm hE (l + 1)))) *
            Vilenkin.vilenkinFun m k x := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [add_sub_right_comm, hprev, hcur]
  ring

/-! ### Section 2: Uniform Convergence of `II_j` and `III_j` and Lower Bound on `|I_j|` -/

/-- Uniform norm estimate `‖II_j(x)‖ ≤ (2⁻¹) ^ (j + 1)` on `Vilenkin.Group m`. -/
theorem norm_fejerTermII_le {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) (j : ℕ)
    (x : Vilenkin.Group m) :
    ‖fejerTermII hm hE j x‖ ≤ (2⁻¹ : ℝ) ^ (j + 1) := by
  rw [fejerTermII_def]
  set U := fejerBlockEnd hm hE j
  have hU_pos : 0 < U := lt_of_lt_of_le (by decide) (two_le_fejerBlockEnd hm hE j)
  have hU_rpos : (0 : ℝ) < (U : ℝ) := Nat.cast_pos.2 hU_pos
  have hterm : ∀ k ∈ Finset.Ico (fejerLowIdx hm hE j) U,
      ‖((k : ℂ) / (fejerHighIdx hm hE j : ℂ)) *
          blockPolyCoeff hm hE j (k - Vilenkin.radix m (betaSeq hm hE (j + 1))) *
          Vilenkin.vilenkinFun m k x‖ ≤
        (U : ℝ) / (U : ℝ) ^ 3 := by
    intro k hk
    have hk_lt : k < U := (Finset.mem_Ico.1 hk).2
    rw [norm_mul, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast,
      Vilenkin.norm_vilenkinFun, mul_one, fejerHighIdx_def, ← fejerBlockEnd_def hm hE j]
    have hc : ‖blockPolyCoeff hm hE j (k - Vilenkin.radix m (betaSeq hm hE (j + 1)))‖ ≤ 1 :=
      norm_blockPolyCoeff_le_one hm hE j _
    have hk_le : (k : ℝ) / ((U ^ 3 : ℕ) : ℝ) ≤ (U : ℝ) / (U : ℝ) ^ 3 := by
      push_cast
      exact div_le_div_of_nonneg_right (Nat.cast_le.2 hk_lt.le) (by positivity)
    exact (mul_le_of_le_one_right (by positivity) hc).trans hk_le
  have hsum : ‖∑ k ∈ Finset.Ico (fejerLowIdx hm hE j) U,
      ((k : ℂ) / (fejerHighIdx hm hE j : ℂ)) *
        blockPolyCoeff hm hE j (k - Vilenkin.radix m (betaSeq hm hE (j + 1))) *
        Vilenkin.vilenkinFun m k x‖ ≤
      (U : ℝ)⁻¹ := by
    calc ‖∑ k ∈ Finset.Ico (fejerLowIdx hm hE j) U,
          ((k : ℂ) / (fejerHighIdx hm hE j : ℂ)) *
            blockPolyCoeff hm hE j (k - Vilenkin.radix m (betaSeq hm hE (j + 1))) *
            Vilenkin.vilenkinFun m k x‖
        ≤ ∑ k ∈ Finset.Ico (fejerLowIdx hm hE j) U,
            ‖((k : ℂ) / (fejerHighIdx hm hE j : ℂ)) *
              blockPolyCoeff hm hE j (k - Vilenkin.radix m (betaSeq hm hE (j + 1))) *
              Vilenkin.vilenkinFun m k x‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.Ico (fejerLowIdx hm hE j) U, (U : ℝ) / (U : ℝ) ^ 3 :=
          Finset.sum_le_sum hterm
      _ ≤ ∑ _k ∈ Finset.range U, (U : ℝ) / (U : ℝ) ^ 3 :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun k hk ↦ Finset.mem_range.2 (Finset.mem_Ico.1 hk).2) (fun _ _ _ ↦ by positivity)
      _ = (U : ℝ)⁻¹ := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp [hU_rpos.ne']
  have hpow_le : (2 ^ (j + 1) : ℕ) ≤ U := by
    have h1 : j + 1 ≤ betaSeq hm hE (j + 1) := (strictMono_betaSeq hm hE).id_le (j + 1)
    have h2 : 2 ^ (j + 1) ≤ 2 ^ betaSeq hm hE (j + 1) := Nat.pow_le_pow_right (by decide) h1
    have h3 : 2 ^ betaSeq hm hE (j + 1) ≤ Vilenkin.radix m (betaSeq hm hE (j + 1)) :=
      Vilenkin.two_pow_le_radix hm _
    have h4 : Vilenkin.radix m (betaSeq hm hE (j + 1)) ≤ U := by
      simpa only [U, fejerBlockEnd_def] using Nat.le_add_left _ _
    exact h2.trans (h3.trans h4)
  refine hsum.trans ?_
  rw [inv_pow]
  have hpow_r : ((2 : ℝ) ^ (j + 1)) ≤ (U : ℝ) := by exact_mod_cast hpow_le
  exact inv_anti₀ (by positivity) hpow_r

/-- Uniform convergence `‖II_j(x)‖ → 0` as `j → ∞`. -/
theorem tendsto_norm_fejerTermII_zero {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) (x : Vilenkin.Group m) :
    Tendsto (fun j ↦ ‖fejerTermII hm hE j x‖) atTop (𝓝 0) := by
  have htend : Tendsto (fun j ↦ (2⁻¹ : ℝ) ^ (j + 1)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).2
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend
    (fun _ ↦ norm_nonneg _) (fun j ↦ norm_fejerTermII_le hm hE j x)

/-- Uniform norm estimate `‖III_j(x)‖ ≤ 4 * (2⁻¹) ^ j` on `Vilenkin.Group m`. -/
theorem norm_fejerTermIII_le {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) (j : ℕ)
    (x : Vilenkin.Group m) :
    ‖fejerTermIII hm hE j x‖ ≤ 4 * (2⁻¹ : ℝ) ^ j := by
  rw [fejerTermIII_def]
  cases j with
  | zero =>
    simp
  | succ s =>
    set j := s + 1
    set Mj := Vilenkin.radix m (betaSeq hm hE j)
    set Mj1 := Vilenkin.radix m (betaSeq hm hE (j + 1))
    have hm_pos : ∀ k, 0 < m k := fun k ↦ lt_of_lt_of_le (by decide) (hm k)
    have hMj_pos : 0 < Mj := Vilenkin.radix_pos hm_pos _
    have hMj1_pos : 0 < Mj1 := Vilenkin.radix_pos hm_pos _
    have hn_pos : 0 < fejerLowIdx hm hE j := by
      rw [fejerLowIdx_def]
      exact Nat.add_pos_right _ hMj1_pos
    have hlt_nN : fejerLowIdx hm hE j < fejerHighIdx hm hE j := fejerLowIdx_lt_fejerHighIdx hm hE j
    let B : ℕ → Finset ℕ := fun l ↦ Finset.Ico (fejerLowIdx hm hE l) (fejerBlockEnd hm hE l)
    have hB_sub : ∀ l ∈ Finset.range j, B l ⊆ Finset.range (2 * Mj) := by
      intro l hl k hk
      rw [Finset.mem_range] at hl ⊢
      have hk_lt := (Finset.mem_Ico.1 hk).2
      have h2 := (modulus_chain_ineq hm hE l).2.2.2
      rw [← fejerBlockEnd_def hm hE l] at h2
      have hmono : Vilenkin.radix m (betaSeq hm hE (l + 1)) ≤ Mj :=
        Vilenkin.radix_le_radix hm_pos ((strictMono_betaSeq hm hE).monotone hl)
      omega
    have hB_disj : Set.PairwiseDisjoint (Finset.range j : Set ℕ) B := by
      intro l₁ _ l₂ _ hne
      simpa only [B, fejerLowIdx_def, fejerBlockEnd_def] using shiftedBlock_disjoint hm hE hne
    have hterm : ∀ l ∈ Finset.range j, ∀ k ∈ B l,
        ‖(((k : ℂ) / (fejerLowIdx hm hE j : ℂ) - (k : ℂ) / (fejerHighIdx hm hE j : ℂ)) *
            blockPolyCoeff hm hE l (k - Vilenkin.radix m (betaSeq hm hE (l + 1)))) *
            Vilenkin.vilenkinFun m k x‖ ≤
          (2 * (Mj : ℝ)) / (Mj1 : ℝ) := by
      intro l hl k hk
      have hk_lt : k < 2 * Mj := Finset.mem_range.1 (hB_sub l hl hk)
      have hsub_nn : 0 ≤ (k : ℝ) / (fejerLowIdx hm hE j : ℝ) -
          (k : ℝ) / (fejerHighIdx hm hE j : ℝ) := by
        refine sub_nonneg.2 (div_le_div_of_nonneg_left (Nat.cast_nonneg k) ?_ ?_)
        · exact Nat.cast_pos.2 hn_pos
        · exact Nat.cast_le.2 hlt_nN.le
      have hcomplex_eq :
          (k : ℂ) / (fejerLowIdx hm hE j : ℂ) - (k : ℂ) / (fejerHighIdx hm hE j : ℂ) =
            (((k : ℝ) / (fejerLowIdx hm hE j : ℝ) -
              (k : ℝ) / (fejerHighIdx hm hE j : ℝ) : ℝ) : ℂ) := by
        push_cast
        rfl
      rw [norm_mul, norm_mul, Vilenkin.norm_vilenkinFun, mul_one, hcomplex_eq, Complex.norm_real,
        Real.norm_of_nonneg hsub_nn]
      have hc : ‖blockPolyCoeff hm hE l (k - Vilenkin.radix m (betaSeq hm hE (l + 1)))‖ ≤ 1 :=
        norm_blockPolyCoeff_le_one hm hE l _
      have hM_le_n : Mj1 ≤ fejerLowIdx hm hE j := by
        rw [fejerLowIdx_def]
        exact Nat.le_add_left _ _
      have h1 : (k : ℝ) / (fejerLowIdx hm hE j : ℝ) - (k : ℝ) / (fejerHighIdx hm hE j : ℝ) ≤
          (k : ℝ) / (fejerLowIdx hm hE j : ℝ) :=
        sub_le_self _ (by positivity)
      have hk_r : (k : ℝ) ≤ 2 * (Mj : ℝ) := by exact_mod_cast hk_lt.le
      have hM_r : (Mj1 : ℝ) ≤ (fejerLowIdx hm hE j : ℝ) := by exact_mod_cast hM_le_n
      have h2 : (k : ℝ) / (fejerLowIdx hm hE j : ℝ) ≤ (2 * (Mj : ℝ)) / (Mj1 : ℝ) := by
        refine (div_le_div_of_nonneg_right hk_r (by positivity)).trans ?_
        exact div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.2 hMj1_pos) hM_r
      exact (mul_le_of_le_one_right hsub_nn hc).trans (h1.trans h2)
    have hsum_bound :
        ‖∑ l ∈ Finset.range j, ∑ k ∈ B l,
          (((k : ℂ) / (fejerLowIdx hm hE j : ℂ) - (k : ℂ) / (fejerHighIdx hm hE j : ℂ)) *
            blockPolyCoeff hm hE l (k - Vilenkin.radix m (betaSeq hm hE (l + 1)))) *
            Vilenkin.vilenkinFun m k x‖ ≤
          4 * (Mj : ℝ) ^ 2 / (Mj1 : ℝ) := by
      calc ‖∑ l ∈ Finset.range j, ∑ k ∈ B l,
            (((k : ℂ) / (fejerLowIdx hm hE j : ℂ) - (k : ℂ) / (fejerHighIdx hm hE j : ℂ)) *
              blockPolyCoeff hm hE l (k - Vilenkin.radix m (betaSeq hm hE (l + 1)))) *
              Vilenkin.vilenkinFun m k x‖
          ≤ ∑ l ∈ Finset.range j, ‖∑ k ∈ B l,
              (((k : ℂ) / (fejerLowIdx hm hE j : ℂ) - (k : ℂ) / (fejerHighIdx hm hE j : ℂ)) *
                blockPolyCoeff hm hE l (k - Vilenkin.radix m (betaSeq hm hE (l + 1)))) *
                Vilenkin.vilenkinFun m k x‖ := norm_sum_le _ _
        _ ≤ ∑ l ∈ Finset.range j, ∑ k ∈ B l,
              ‖(((k : ℂ) / (fejerLowIdx hm hE j : ℂ) - (k : ℂ) / (fejerHighIdx hm hE j : ℂ)) *
                blockPolyCoeff hm hE l (k - Vilenkin.radix m (betaSeq hm hE (l + 1)))) *
                Vilenkin.vilenkinFun m k x‖ := Finset.sum_le_sum fun l _ ↦ norm_sum_le _ _
        _ ≤ ∑ l ∈ Finset.range j, ∑ _k ∈ B l, (2 * (Mj : ℝ)) / (Mj1 : ℝ) :=
            Finset.sum_le_sum fun l hl ↦ Finset.sum_le_sum fun k hk ↦ hterm l hl k hk
        _ = ∑ _k ∈ (Finset.range j).biUnion B, (2 * (Mj : ℝ)) / (Mj1 : ℝ) :=
            (Finset.sum_biUnion hB_disj).symm
        _ ≤ ∑ _k ∈ Finset.range (2 * Mj), (2 * (Mj : ℝ)) / (Mj1 : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.biUnion_subset.2 hB_sub)
              (fun _ _ _ ↦ by positivity)
        _ = 4 * (Mj : ℝ) ^ 2 / (Mj1 : ℝ) := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            push_cast
            ring
    have hcube : Mj ^ 3 < Mj1 := by
      have h1 : Mj ≤ Vilenkin.radix m (alphaSeq hm hE j) + Mj := Nat.le_add_left _ _
      have h2 : Mj ^ 3 ≤ (Vilenkin.radix m (alphaSeq hm hE j) + Mj) ^ 3 :=
        Nat.pow_le_pow_left h1 3
      have h3 : (Vilenkin.radix m (alphaSeq hm hE j) + Mj) ^ 3 < betaSeq hm hE (j + 1) := by
        rw [betaSeq_succ]
        exact (Nat.lt_succ_self _).trans_le (le_max_right _ _)
      exact (h2.trans_lt h3).trans (Nat.lt_two_pow_self.trans_le (Vilenkin.two_pow_le_radix hm _))
    have h2pow : (2 ^ j : ℕ) ≤ Mj :=
      (Nat.pow_le_pow_right (by decide) ((strictMono_betaSeq hm hE).id_le j)).trans
        (Vilenkin.two_pow_le_radix hm _)
    have hMj_rpos : (0 : ℝ) < (Mj : ℝ) := Nat.cast_pos.2 hMj_pos
    refine hsum_bound.trans ?_
    have hstep1 : 4 * (Mj : ℝ) ^ 2 / (Mj1 : ℝ) ≤ 4 * (Mj : ℝ) ^ 2 / (Mj : ℝ) ^ 3 := by
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      exact_mod_cast hcube.le
    have hstep2 : 4 * (Mj : ℝ) ^ 2 / (Mj : ℝ) ^ 3 = 4 / (Mj : ℝ) := by
      field_simp [hMj_rpos.ne']
    have hstep3 : 4 / (Mj : ℝ) ≤ 4 * (2⁻¹ : ℝ) ^ j := by
      rw [div_eq_mul_inv, inv_pow]
      refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) ?_) (by norm_num)
      exact_mod_cast h2pow
    exact hstep1.trans (hstep2 ▸ hstep3)

/-- Uniform convergence `‖III_j(x)‖ → 0` as `j → ∞`. -/
theorem tendsto_norm_fejerTermIII_zero {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) (x : Vilenkin.Group m) :
    Tendsto (fun j ↦ ‖fejerTermIII hm hE j x‖) atTop (𝓝 0) := by
  have htend : Tendsto (fun j ↦ (4 : ℝ) * (2⁻¹ : ℝ) ^ j) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul (4 : ℝ)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend
    (fun _ ↦ norm_nonneg _) (fun j ↦ norm_fejerTermIII_le hm hE j x)

/-- Whenever `x ∈ A_j`, the oscillatory main term satisfies `‖I_j(x)‖ = 1`. -/
theorem norm_fejerTermI_eq_one_of_mem_blockSet {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) {j : ℕ}
    {x : Vilenkin.Group m} (hx : x ∈ blockSet hm hE j) :
    ‖fejerTermI hm hE j x‖ = 1 := by
  rw [fejerTermI_def, norm_shiftedBlockTerm, Set.indicator_of_mem hx]

/-! ### Section 3: Divergence on `E` and Main Theorem (`Theorem_11`) -/

/-- For every point `x ∈ E`, the triangular-multiplier Fejér means
`fejerMeanMultiplier m hm n (divergentFun hm hE hp) x` diverge. -/
theorem not_tendsto_fejerMeanMultiplier_divergentFun {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) {p : ℝ} (hp : 1 ≤ p)
    {x : Vilenkin.Group m} (hx : x ∈ E) :
    ¬ ∃ L : ℂ,
      Tendsto (fun n ↦ fejerMeanMultiplier m hm n (divergentFun hm hE hp) x) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have htend_low : Tendsto (fejerLowIdx hm hE) atTop atTop :=
    (strictMono_fejerLowIdx hm hE).tendsto_atTop
  have htend_high : Tendsto (fejerHighIdx hm hE) atTop atTop :=
    (strictMono_fejerHighIdx hm hE).tendsto_atTop
  have hdiff : Tendsto (fun j ↦
      ‖fejerMeanMultiplier m hm (fejerHighIdx hm hE j) (divergentFun hm hE hp) x -
        fejerMeanMultiplier m hm (fejerLowIdx hm hE j) (divergentFun hm hE hp) x‖)
      atTop (𝓝 0) := by
    have hsub := (hL.comp htend_high).sub (hL.comp htend_low)
    simpa only [Function.comp_def, sub_self, norm_zero] using hsub.norm
  obtain ⟨J₁, hJ₁⟩ := Filter.eventually_atTop.1
    (Metric.tendsto_nhds.1 hdiff (1 / 4 : ℝ) (by norm_num))
  obtain ⟨J₂, hJ₂⟩ := Filter.eventually_atTop.1
    (Metric.tendsto_nhds.1 (tendsto_norm_fejerTermII_zero hm hE x) (1 / 4 : ℝ) (by norm_num))
  obtain ⟨J₃, hJ₃⟩ := Filter.eventually_atTop.1
    (Metric.tendsto_nhds.1 (tendsto_norm_fejerTermIII_zero hm hE x) (1 / 4 : ℝ) (by norm_num))
  obtain ⟨j, hj_mem, hj_gt⟩ := (mem_blockSet_infinite hm hE hx).exists_gt (max J₁ (max J₂ J₃))
  have hj1 : J₁ ≤ j := (le_max_left _ _).trans hj_gt.le
  have hj2 : J₂ ≤ j := ((le_max_left _ _).trans (le_max_right _ _)).trans hj_gt.le
  have hj3 : J₃ ≤ j := ((le_max_right _ _).trans (le_max_right _ _)).trans hj_gt.le
  have hd1 : ‖fejerMeanMultiplier m hm (fejerHighIdx hm hE j) (divergentFun hm hE hp) x -
      fejerMeanMultiplier m hm (fejerLowIdx hm hE j) (divergentFun hm hE hp) x‖ < 1 / 4 := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] using hJ₁ j hj1
  have hd2 : ‖fejerTermII hm hE j x‖ < 1 / 4 := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] using hJ₂ j hj2
  have hd3 : ‖fejerTermIII hm hE j x‖ < 1 / 4 := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] using hJ₃ j hj3
  have hI : fejerTermI hm hE j x =
      (fejerMeanMultiplier m hm (fejerHighIdx hm hE j) (divergentFun hm hE hp) x -
        fejerMeanMultiplier m hm (fejerLowIdx hm hE j) (divergentFun hm hE hp) x) +
        fejerTermII hm hE j x - fejerTermIII hm hE j x := by
    rw [fejerDiff_eq hm hE hp j x]
    ring
  have hnorm_I : ‖fejerTermI hm hE j x‖ = 1 := norm_fejerTermI_eq_one_of_mem_blockSet hm hE hj_mem
  have htri : ‖fejerTermI hm hE j x‖ ≤
      ‖fejerMeanMultiplier m hm (fejerHighIdx hm hE j) (divergentFun hm hE hp) x -
        fejerMeanMultiplier m hm (fejerLowIdx hm hE j) (divergentFun hm hE hp) x‖ +
      ‖fejerTermII hm hE j x‖ + ‖fejerTermIII hm hE j x‖ := by
    rw [hI]
    exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  linarith

/-- For every point `x ∈ E`, the canonical Vilenkin–Fejér means
`Vilenkin.fejerMean m hm n (divergentFun hm hE hp) x` diverge. -/
theorem not_tendsto_vilenkinFejerMean_divergentFun {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) {p : ℝ} (hp : 1 ≤ p)
    {x : Vilenkin.Group m} (hx : x ∈ E) :
    ¬ ∃ L : ℂ,
      Tendsto (fun n ↦ Vilenkin.fejerMean m hm n (divergentFun hm hE hp) x) atTop (𝓝 L) :=
  fun ⟨L, hL⟩ ↦ not_tendsto_fejerMeanMultiplier_divergentFun hm hE hp hx
    ⟨L, (tendsto_fejerMean_iff_tendsto_fejerMeanMultiplier m hm _ x L).1 hL⟩

/-- Main theorem (`Theorem_11`, `main.tex` L304–307): for `1 ≤ p < ∞` and any
`Vilenkin.haarMeasure m hm`-null set `E ⊆ Vilenkin.Group m` (`∀ k, 2 ≤ m k`), there exists
`f ∈ L^p(G_m, μ)` whose canonical Vilenkin–Fejér means `Vilenkin.fejerMean m hm n f x` diverge at
every point `x ∈ E`. -/
theorem vilenkinFejerMean_divergent_on_measure_zero {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {p : ℝ} (hp : 1 ≤ p) {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) :
    ∃ f : Vilenkin.Group m → ℂ,
      MemLp f (ENNReal.ofReal p) (Vilenkin.haarMeasure m hm) ∧
      ∀ x ∈ E, ¬ ∃ L : ℂ, Tendsto (fun n ↦ Vilenkin.fejerMean m hm n f x) atTop (𝓝 L) :=
  ⟨divergentFun hm hE hp, memLp_divergentFun hm hE hp,
    fun _ hx ↦ not_tendsto_vilenkinFejerMean_divergentFun hm hE hp hx⟩

/-- Bundled `Lp ℂ (ENNReal.ofReal p) (Vilenkin.haarMeasure m hm)` existence of a function whose
Vilenkin–Fejér means diverge at every point `x ∈ E` for `1 ≤ p < ∞` and any null set
`E ⊆ Vilenkin.Group m` (`∀ k, 2 ≤ m k`). -/
theorem vilenkinFejerMean_divergent_on_measure_zero_Lp {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {p : ℝ} (hp : 1 ≤ p) {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) :
    ∃ f : Lp ℂ (ENNReal.ofReal p) (Vilenkin.haarMeasure m hm),
      ∀ x ∈ E, ¬ ∃ L : ℂ,
        Tendsto (fun n ↦ Vilenkin.fejerMean m hm n (f : Vilenkin.Group m → ℂ) x) atTop (𝓝 L) := by
  refine ⟨divergentLpFun hm hE hp, fun x hx ↦ ?_⟩
  rw [← divergentFun_def]
  exact not_tendsto_vilenkinFejerMean_divergentFun hm hE hp hx

/-- Triangular-multiplier Fejér mean divergence (`main.tex` L259 RHS / `\eqref{363}`): for
`1 ≤ p < ∞` and any `Vilenkin.haarMeasure m hm`-null set `E ⊆ Vilenkin.Group m`
(`∀ k, 2 ≤ m k`), there exists `f ∈ L^p(G_m, μ)` whose triangular-multiplier means
`fejerMeanMultiplier m hm n f x` diverge at every point `x ∈ E`. -/
theorem fejerMeanMultiplier_divergent_on_measure_zero {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {p : ℝ} (hp : 1 ≤ p) {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) :
    ∃ f : Vilenkin.Group m → ℂ,
      MemLp f (ENNReal.ofReal p) (Vilenkin.haarMeasure m hm) ∧
      ∀ x ∈ E, ¬ ∃ L : ℂ, Tendsto (fun n ↦ fejerMeanMultiplier m hm n f x) atTop (𝓝 L) :=
  ⟨divergentFun hm hE hp, memLp_divergentFun hm hE hp,
    fun _ hx ↦ not_tendsto_fejerMeanMultiplier_divergentFun hm hE hp hx⟩

end Papers.arxiv_2311_13780
