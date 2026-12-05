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

public import Papers.arxiv_2311_13780.Coverings
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Inductive Block Polynomials and Divergent `L^p` Vilenkin Series

This module constructs the inductive block polynomials `(P_j)`, rapidly separated shift indices
`(β_j)`, and `L^p(Vilenkin.Group m, μ)` series `f = ∑' j, ψ_{M_{β_{j+1}}} P_j` (`1 ≤ p < ∞`)
associated to a `Vilenkin.haarMeasure m hm`-null set `E` (`∀ k, 2 ≤ m k`) in `arXiv:2311.13780v1`:

1. Inductively building Vilenkin polynomials `P_j` supported spectrally on `[M_{α_j}, M_{α_{j+1}})`
   with `‖c_k^j‖ ≤ μ(A_j).toReal ≤ 1`, `‖P_j‖ = 1_{A_j}`, and `∫ ‖P_j‖^p dμ = μ(A_j).toReal`.
2. Choosing rapidly separated shift indices `(β_j)` satisfying Eq. (5) in Section 3:
   `M_{β_j}^3 < (M_{α_j} + M_{β_j})^3 < M_{α_j} + M_{β_{j+1}} < M_{α_{j+1}} + M_{β_{j+1}}`
   and `M_{α_{j+1}} + M_{β_{j+1}} < 2 M_{β_{j+1}}`.
3. Summing `f = ∑' j, ψ_{M_{β_{j+1}}} P_j` in `Lp ℂ (ENNReal.ofReal p) (Vilenkin.haarMeasure m hm)`
   and extracting all Vilenkin–Fourier coefficients `Vilenkin.fourierCoeff m hm f k`.

## Main declarations

- `Papers.arxiv_2311_13780.alphaSeq`, `Papers.arxiv_2311_13780.blockPolyCoeff`,
  `Papers.arxiv_2311_13780.blockPoly`, `Papers.arxiv_2311_13780.summable_blockPolyLp`,
  `Papers.arxiv_2311_13780.unshiftedSeriesLp`: spectral cutoffs `(α_j)`, coefficients
  `(c_k^j)`, block polynomials `(P_j)`, and the unshifted `L^p` series `g = ∑_{j=0}^∞ P_j`.
- `Papers.arxiv_2311_13780.betaSeq`, `Papers.arxiv_2311_13780.modulus_chain_ineq`,
  `Papers.arxiv_2311_13780.two_mul_radix_beta_succ_lt_cube`: shift sequence `(β_j)` and
  Eq. (5) block separation inequalities.
- `Papers.arxiv_2311_13780.shiftedBlockTerm`, `Papers.arxiv_2311_13780.divergentLpFun`,
  `Papers.arxiv_2311_13780.divergentFun`, `Papers.arxiv_2311_13780.memLp_divergentFun`:
  `L^p` series terms and convergent sum `f`.
- `Papers.arxiv_2311_13780.shiftedBlock_strictly_ordered`,
  `Papers.arxiv_2311_13780.shiftedBlock_disjoint`,
  `Papers.arxiv_2311_13780.fourierCoeff_divergentFun_mem`,
  `Papers.arxiv_2311_13780.fourierCoeff_divergentFun_notMem`: block disjointness and exact
  Vilenkin–Fourier coefficients of `f`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2311.13780v1`):
- Block polynomials `(P_j)` (Eqs. (3)–(4), Section 3, L327–338) and `g = ∑ P_j`:
  `Papers.arxiv_2311_13780.alphaSeq`, `Papers.arxiv_2311_13780.blockPolyCoeff`,
  `Papers.arxiv_2311_13780.blockPoly`, `Papers.arxiv_2311_13780.unshiftedSeriesLp`.
- Shift sequence `(β_j)` (Eq. (5), L339–344) and `L^p` series `f` with exact Fourier
  coefficients (L349–359): `Papers.arxiv_2311_13780.betaSeq`,
  `Papers.arxiv_2311_13780.modulus_chain_ineq`,
  `Papers.arxiv_2311_13780.shiftedBlockTerm`, `Papers.arxiv_2311_13780.divergentLpFun`,
  `Papers.arxiv_2311_13780.divergentFun`,
  `Papers.arxiv_2311_13780.fourierCoeff_divergentFun_mem`,
  `Papers.arxiv_2311_13780.fourierCoeff_divergentFun_notMem`.
-/

public section

open Filter Set Finset MeasureTheory PaperLib
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2311_13780

/-! ### Section 1: Inductive Block Polynomials `(P_j)` and Shift Indices `(β_j)` -/

private noncomputable def polyStep {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) (j N : ℕ) :
    ℕ × (ℕ → ℂ) :=
  let h := exists_vilenkinPoly_general_remark hm
    (Finset.Ico (cutoffIdx hm hE j) (cutoffIdx hm hE (j + 1)))
    (coverRadius hm hE) (coverCenter hm hE) N
  (Classical.choose h, Classical.choose (Classical.choose_spec h))

/-- Spectral boundary sequence `(α_j)_{j ∈ ℕ}` with `α_0 = 0 < α_1 < α_2 < …`. -/
noncomputable def alphaSeq {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) : ℕ → ℕ
  | 0 => 0
  | j + 1 => (polyStep hm hE j (alphaSeq hm hE j)).1

/-- Base case `alphaSeq hm hE 0 = 0`. -/
@[simp, grind =]
theorem alphaSeq_zero {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) :
    alphaSeq hm hE 0 = 0 := by
  rw [alphaSeq]

private lemma alphaSeq_succ {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) (j : ℕ) :
    alphaSeq hm hE (j + 1) = (polyStep hm hE j (alphaSeq hm hE j)).1 := by
  rw [alphaSeq]

/-- Vilenkin–Fourier coefficients `(c_k^j)_{k ∈ ℕ}` of the `j`-th block polynomial `P_j`. -/
noncomputable def blockPolyCoeff {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) (j : ℕ) : ℕ → ℂ :=
  (polyStep hm hE j (alphaSeq hm hE j)).2

private lemma blockPolyCoeff_def {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) (j : ℕ) :
    blockPolyCoeff hm hE j = (polyStep hm hE j (alphaSeq hm hE j)).2 := by
  rw [blockPolyCoeff]

/-- The `j`-th Vilenkin polynomial `P_j = ∑_{k = M_{α_j}}^{M_{α_{j+1}}-1} c_k^j ψ_k`. -/
noncomputable def blockPoly {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) (j : ℕ)
    (x : Vilenkin.Group m) : ℂ :=
  ∑ k ∈ Finset.Ico (Vilenkin.radix m (alphaSeq hm hE j))
      (Vilenkin.radix m (alphaSeq hm hE (j + 1))),
    blockPolyCoeff hm hE j k * Vilenkin.vilenkinFun m k x

/-- Definitional formula for `blockPoly`. -/
theorem blockPoly_def {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) (j : ℕ)
    (x : Vilenkin.Group m) :
    blockPoly hm hE j x =
      ∑ k ∈ Finset.Ico (Vilenkin.radix m (alphaSeq hm hE j))
          (Vilenkin.radix m (alphaSeq hm hE (j + 1))),
        blockPolyCoeff hm hE j k * Vilenkin.vilenkinFun m k x := by
  rw [blockPoly]

/-- `alphaSeq hm hE` is strictly increasing. -/
theorem strictMono_alphaSeq {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) :
    StrictMono (alphaSeq hm hE) := by
  refine strictMono_nat_of_lt_succ fun j ↦ ?_
  rw [alphaSeq_succ]
  dsimp only [polyStep]
  exact (Classical.choose_spec (Classical.choose_spec
    (exists_vilenkinPoly_general_remark hm
      (Finset.Ico (cutoffIdx hm hE j) (cutoffIdx hm hE (j + 1)))
      (coverRadius hm hE) (coverCenter hm hE) (alphaSeq hm hE j)))).1

/-- Coefficients of `P_j` vanish outside `[M_{α_j}, M_{α_{j+1}})`. -/
theorem blockPolyCoeff_eq_zero_of_notMem {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) {j k : ℕ}
    (hk : k ∉ Finset.Ico (Vilenkin.radix m (alphaSeq hm hE j))
      (Vilenkin.radix m (alphaSeq hm hE (j + 1)))) :
    blockPolyCoeff hm hE j k = 0 := by
  rw [blockPolyCoeff_def]
  dsimp only [polyStep]
  exact (Classical.choose_spec (Classical.choose_spec
    (exists_vilenkinPoly_general_remark hm
      (Finset.Ico (cutoffIdx hm hE j) (cutoffIdx hm hE (j + 1)))
      (coverRadius hm hE) (coverCenter hm hE) (alphaSeq hm hE j)))).2.1 k hk

/-- Uniform coefficient bound `‖c_k^j‖ ≤ μ(A_j).toReal ≤ 1`. -/
theorem norm_blockPolyCoeff_le {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) (j k : ℕ) :
    ‖blockPolyCoeff hm hE j k‖ ≤ (Vilenkin.haarMeasure m hm (blockSet hm hE j)).toReal := by
  rw [blockPolyCoeff_def, blockSet_def]
  dsimp only [polyStep]
  exact (Classical.choose_spec (Classical.choose_spec
    (exists_vilenkinPoly_general_remark hm
      (Finset.Ico (cutoffIdx hm hE j) (cutoffIdx hm hE (j + 1)))
      (coverRadius hm hE) (coverCenter hm hE) (alphaSeq hm hE j)))).2.2.1 k

/-- Uniform unit bound `‖c_k^j‖ ≤ 1` (requiring no boundedness hypothesis on `m`). -/
theorem norm_blockPolyCoeff_le_one {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) (j k : ℕ) :
    ‖blockPolyCoeff hm hE j k‖ ≤ 1 := by
  refine (norm_blockPolyCoeff_le hm hE j k).trans ?_
  have h := toReal_haarMeasure_blockSet_le hm hE j
  have hm_pos : ∀ i, 0 < m i := fun i ↦ lt_of_lt_of_le (by decide) (hm i)
  have h1 : (1 : ℝ) ≤ (Vilenkin.radix m j : ℝ) := by
    exact_mod_cast Vilenkin.radix_pos hm_pos j
  exact h.trans (inv_le_one_of_one_le₀ h1)

/-- Pointwise evaluation `‖P_j(x)‖ = 1_{A_j}(x)`. -/
theorem norm_blockPoly {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) (j : ℕ)
    (x : Vilenkin.Group m) :
    ‖blockPoly hm hE j x‖ = (blockSet hm hE j).indicator (fun _ ↦ (1 : ℝ)) x := by
  by_cases hx : x ∈ blockSet hm hE j
  · rw [Set.indicator_of_mem hx, blockPoly_def, alphaSeq_succ, blockPolyCoeff_def]
    rw [blockSet_def] at hx
    dsimp only [polyStep]
    exact (Classical.choose_spec (Classical.choose_spec
      (exists_vilenkinPoly_general_remark hm
        (Finset.Ico (cutoffIdx hm hE j) (cutoffIdx hm hE (j + 1)))
        (coverRadius hm hE) (coverCenter hm hE) (alphaSeq hm hE j)))).2.2.2.1 x hx
  · rw [Set.indicator_of_notMem hx, blockPoly_def, alphaSeq_succ, blockPolyCoeff_def]
    rw [blockSet_def] at hx
    dsimp only [polyStep]
    have h0 := (Classical.choose_spec (Classical.choose_spec
      (exists_vilenkinPoly_general_remark hm
        (Finset.Ico (cutoffIdx hm hE j) (cutoffIdx hm hE (j + 1)))
        (coverRadius hm hE) (coverCenter hm hE) (alphaSeq hm hE j)))).2.2.2.2.1 x hx
    rw [h0, norm_zero]

/-- Exact `L^p` norm identity `∫ ‖P_j‖^p dμ = μ(A_j).toReal ≤ M_j⁻¹` for `p > 0`. -/
theorem integral_norm_blockPoly_rpow {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) (j : ℕ)
    {p : ℝ} (hp : 0 < p) :
    ∫ x, ‖blockPoly hm hE j x‖ ^ p ∂(Vilenkin.haarMeasure m hm) =
      (Vilenkin.haarMeasure m hm (blockSet hm hE j)).toReal := by
  simp_rw [blockPoly_def, alphaSeq_succ, blockPolyCoeff_def]
  rw [blockSet_def]
  dsimp only [polyStep]
  exact (Classical.choose_spec (Classical.choose_spec
    (exists_vilenkinPoly_general_remark hm
      (Finset.Ico (cutoffIdx hm hE j) (cutoffIdx hm hE (j + 1)))
      (coverRadius hm hE) (coverCenter hm hE) (alphaSeq hm hE j)))).2.2.2.2.2 hp

/-- Measurability of `blockPoly hm hE j`. -/
theorem measurable_blockPoly {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) (j : ℕ) :
    Measurable (blockPoly hm hE j) := by
  rw [show blockPoly hm hE j = fun x ↦
      ∑ k ∈ Finset.Ico (Vilenkin.radix m (alphaSeq hm hE j))
          (Vilenkin.radix m (alphaSeq hm hE (j + 1))),
        blockPolyCoeff hm hE j k * Vilenkin.vilenkinFun m k x from
      funext (blockPoly_def hm hE j)]
  exact Finset.measurable_sum _ fun k _ ↦
    (Vilenkin.measurable_vilenkinFun m k).const_mul _

/-- Every `blockPoly hm hE j` belongs to `L^q(G_m, μ)` for all `q : ℝ≥0∞`. -/
theorem memLp_blockPoly {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) (j : ℕ) (q : ℝ≥0∞) :
    MemLp (blockPoly hm hE j) q (Vilenkin.haarMeasure m hm) := by
  refine MemLp.of_bound (measurable_blockPoly hm hE j).stronglyMeasurable.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [norm_blockPoly]
  by_cases hx : x ∈ blockSet hm hE j <;> simp [hx]

/-- Exact `eLpNorm` bound `(eLpNorm (blockPoly hm hE j) (ofReal p) μ).toReal ≤ (2 ^ (-(1/p))) ^ j`
for `1 ≤ p`. -/
theorem toReal_eLpNorm_blockPoly_le {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) {p : ℝ} (hp : 1 ≤ p)
    (j : ℕ) :
    (eLpNorm (blockPoly hm hE j) (ENNReal.ofReal p) (Vilenkin.haarMeasure m hm)).toReal ≤
      ((2 : ℝ) ^ (-(1 / p))) ^ j := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hq0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp_pos).ne'
  have hqt : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hnorm_ae : ∀ᵐ x ∂(Vilenkin.haarMeasure m hm),
      ‖blockPoly hm hE j x‖ = ‖(blockSet hm hE j).indicator (fun _ ↦ (1 : ℝ)) x‖ := by
    refine Filter.Eventually.of_forall fun x ↦ ?_
    rw [norm_blockPoly]
    by_cases hx : x ∈ blockSet hm hE j <;> simp [hx]
  have hind_meas : AEStronglyMeasurable
      ((blockSet hm hE j).indicator (fun _ ↦ (1 : ℝ))) (Vilenkin.haarMeasure m hm) :=
    (stronglyMeasurable_const.indicator (measurableSet_blockSet hm hE j)).aestronglyMeasurable
  have heq : eLpNorm (blockPoly hm hE j) (ENNReal.ofReal p) (Vilenkin.haarMeasure m hm) =
      Vilenkin.haarMeasure m hm (blockSet hm hE j) ^ (1 / p) := by
    rw [eLpNorm_congr_norm_ae
        (measurable_blockPoly hm hE j).stronglyMeasurable.aestronglyMeasurable
        hind_meas hnorm_ae,
      eLpNorm_indicator_const (measurableSet_blockSet hm hE j).nullMeasurableSet hq0 hqt,
      ENNReal.toReal_ofReal hp_pos.le]
    simp
  rw [heq, ← ENNReal.toReal_rpow]
  have hM : (Vilenkin.haarMeasure m hm (blockSet hm hE j)).toReal ≤ ((2 : ℝ) ^ j)⁻¹ := by
    refine (toReal_haarMeasure_blockSet_le hm hE j).trans ?_
    exact inv_anti₀ (by positivity)
      (by exact_mod_cast Vilenkin.two_pow_le_radix hm j)
  have hpow_le : (Vilenkin.haarMeasure m hm (blockSet hm hE j)).toReal ^ (1 / p) ≤
      (((2 : ℝ) ^ j)⁻¹) ^ (1 / p) :=
    Real.rpow_le_rpow ENNReal.toReal_nonneg hM (by positivity)
  refine hpow_le.trans_eq ?_
  rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_neg (by positivity),
    ← Real.rpow_mul (by positivity), ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / p))) j,
    ← Real.rpow_mul (by positivity)]
  congr 1
  ring

/-- Summability of the unshifted block polynomial series `∑ P_j` in
`Lp ℂ (ENNReal.ofReal p) (Vilenkin.haarMeasure m hm)` for `1 ≤ p`. -/
theorem summable_blockPolyLp {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) {p : ℝ} (hp : 1 ≤ p) :
    have : Fact (1 ≤ ENNReal.ofReal p) :=
      ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp⟩
    Summable (fun j ↦ (memLp_blockPoly hm hE j (ENNReal.ofReal p)).toLp
      (blockPoly hm hE j)) := by
  have : Fact (1 ≤ ENNReal.ofReal p) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp⟩
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hr_lt : (2 : ℝ) ^ (-(1 / p)) < 1 :=
    (Real.rpow_lt_one_iff_of_pos (by norm_num)).2 (Or.inl ⟨by norm_num, by
      have hpos : 0 < 1 / p := by positivity
      linarith⟩)
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one (by positivity) hr_lt) fun j ↦ ?_
  rw [Lp.norm_toLp]
  exact toReal_eLpNorm_blockPoly_le hm hE hp j

/-- Unshifted `L^p` series `g = ∑' j, P_j` (`main.tex` L338). -/
noncomputable def unshiftedSeriesLp {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) {p : ℝ} (hp : 1 ≤ p) :
    Lp ℂ (ENNReal.ofReal p) (Vilenkin.haarMeasure m hm) :=
  have : Fact (1 ≤ ENNReal.ofReal p) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp⟩
  ∑' j : ℕ, (memLp_blockPoly hm hE j (ENNReal.ofReal p)).toLp (blockPoly hm hE j)

/-- Rapidly separated frequency-shift sequence `(β_j)_{j ∈ ℕ}` with `α_j < β_j`. -/
noncomputable def betaSeq {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) : ℕ → ℕ
  | 0 => alphaSeq hm hE 0 + 1
  | j + 1 =>
    max (alphaSeq hm hE (j + 1) + 1)
      ((Vilenkin.radix m (alphaSeq hm hE j) +
        Vilenkin.radix m (betaSeq hm hE j)) ^ 3 + 1)

/-- Base value `betaSeq hm hE 0 = 1`. -/
@[simp, grind =]
theorem betaSeq_zero {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) :
    betaSeq hm hE 0 = 1 := by
  rw [betaSeq, alphaSeq_zero]

/-- Step recurrence for `betaSeq`. -/
theorem betaSeq_succ {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) (j : ℕ) :
    betaSeq hm hE (j + 1) =
      max (alphaSeq hm hE (j + 1) + 1)
        ((Vilenkin.radix m (alphaSeq hm hE j) +
          Vilenkin.radix m (betaSeq hm hE j)) ^ 3 + 1) := by
  rw [betaSeq]

/-- Separation `α_j < β_j` for all `j : ℕ`. -/
theorem alphaSeq_lt_betaSeq {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) (j : ℕ) :
    alphaSeq hm hE j < betaSeq hm hE j := by
  cases j with
  | zero => simp [alphaSeq_zero, betaSeq_zero]
  | succ j =>
    rw [betaSeq_succ]
    exact (Nat.lt_succ_self _).trans_le (le_max_left _ _)

/-- Lower bound `2 ≤ β_{j+1}` for all `j : ℕ`. -/
theorem two_le_betaSeq_succ {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) (j : ℕ) :
    2 ≤ betaSeq hm hE (j + 1) := by
  have h1 : 1 ≤ alphaSeq hm hE (j + 1) :=
    strictMono_alphaSeq hm hE (Nat.zero_lt_succ j)
  have h2 := alphaSeq_lt_betaSeq hm hE (j + 1)
  omega

/-- Strict monotonicity of `betaSeq`. -/
theorem strictMono_betaSeq {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) :
    StrictMono (betaSeq hm hE) := by
  refine strictMono_nat_of_lt_succ fun j ↦ ?_
  have hbj : betaSeq hm hE j < Vilenkin.radix m (betaSeq hm hE j) :=
    Nat.lt_two_pow_self.trans_le (Vilenkin.two_pow_le_radix hm _)
  have hcube : Vilenkin.radix m (betaSeq hm hE j) ≤
      (Vilenkin.radix m (alphaSeq hm hE j) + Vilenkin.radix m (betaSeq hm hE j)) ^ 3 := by
    have hle : Vilenkin.radix m (betaSeq hm hE j) ≤
        Vilenkin.radix m (alphaSeq hm hE j) + Vilenkin.radix m (betaSeq hm hE j) :=
      Nat.le_add_left _ _
    exact hle.trans (Nat.le_self_pow (by decide : 3 ≠ 0) _)
  rw [betaSeq_succ]
  exact hbj.trans_le (hcube.trans ((Nat.le_succ _).trans (le_max_right _ _)))

/-- Key modulus chain inequality for every `j : ℕ`:
`M_{β_j}^3 < (M_{α_j} + M_{β_j})^3 < M_{α_j} + M_{β_{j+1}} < M_{α_{j+1}} + M_{β_{j+1}}`
and `M_{α_{j+1}} + M_{β_{j+1}} < 2 M_{β_{j+1}}`. -/
theorem modulus_chain_ineq {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) (j : ℕ) :
    Vilenkin.radix m (betaSeq hm hE j) ^ 3 <
      (Vilenkin.radix m (alphaSeq hm hE j) + Vilenkin.radix m (betaSeq hm hE j)) ^ 3 ∧
    (Vilenkin.radix m (alphaSeq hm hE j) + Vilenkin.radix m (betaSeq hm hE j)) ^ 3 <
      Vilenkin.radix m (alphaSeq hm hE j) + Vilenkin.radix m (betaSeq hm hE (j + 1)) ∧
    Vilenkin.radix m (alphaSeq hm hE j) + Vilenkin.radix m (betaSeq hm hE (j + 1)) <
      Vilenkin.radix m (alphaSeq hm hE (j + 1)) + Vilenkin.radix m (betaSeq hm hE (j + 1)) ∧
    Vilenkin.radix m (alphaSeq hm hE (j + 1)) + Vilenkin.radix m (betaSeq hm hE (j + 1)) <
      2 * Vilenkin.radix m (betaSeq hm hE (j + 1)) := by
  have hm_pos : ∀ k, 0 < m k := fun k ↦ lt_of_lt_of_le (by decide) (hm k)
  have hMa_pos : 0 < Vilenkin.radix m (alphaSeq hm hE j) := Vilenkin.radix_pos hm_pos _
  have hMb_lt : Vilenkin.radix m (betaSeq hm hE j) <
      Vilenkin.radix m (alphaSeq hm hE j) + Vilenkin.radix m (betaSeq hm hE j) :=
    Nat.lt_add_of_pos_left hMa_pos
  have h1 : Vilenkin.radix m (betaSeq hm hE j) ^ 3 <
      (Vilenkin.radix m (alphaSeq hm hE j) + Vilenkin.radix m (betaSeq hm hE j)) ^ 3 :=
    Nat.pow_lt_pow_left hMb_lt (by decide)
  have hpow_le : (Vilenkin.radix m (alphaSeq hm hE j) +
      Vilenkin.radix m (betaSeq hm hE j)) ^ 3 < betaSeq hm hE (j + 1) := by
    rw [betaSeq_succ]
    exact (Nat.lt_succ_self _).trans_le (le_max_right _ _)
  have hlt_rad : betaSeq hm hE (j + 1) < Vilenkin.radix m (betaSeq hm hE (j + 1)) :=
    Nat.lt_two_pow_self.trans_le (Vilenkin.two_pow_le_radix hm _)
  have h2 : (Vilenkin.radix m (alphaSeq hm hE j) + Vilenkin.radix m (betaSeq hm hE j)) ^ 3 <
      Vilenkin.radix m (alphaSeq hm hE j) + Vilenkin.radix m (betaSeq hm hE (j + 1)) :=
    (hpow_le.trans hlt_rad).trans_le (Nat.le_add_left _ _)
  have h3 : Vilenkin.radix m (alphaSeq hm hE j) + Vilenkin.radix m (betaSeq hm hE (j + 1)) <
      Vilenkin.radix m (alphaSeq hm hE (j + 1)) + Vilenkin.radix m (betaSeq hm hE (j + 1)) :=
    Nat.add_lt_add_right
      (Vilenkin.radix_strictMono hm (strictMono_alphaSeq hm hE (Nat.lt_succ_self j))) _
  have h4 : Vilenkin.radix m (alphaSeq hm hE (j + 1)) + Vilenkin.radix m (betaSeq hm hE (j + 1)) <
      2 * Vilenkin.radix m (betaSeq hm hE (j + 1)) := by
    have hlt := Vilenkin.radix_strictMono hm (alphaSeq_lt_betaSeq hm hE (j + 1))
    omega
  exact ⟨h1, h2, h3, h4⟩

/-- Growth inequality `2 * M_{β_{j+1}} < M_{β_{j+1}}^3` for all `j : ℕ`. -/
theorem two_mul_radix_beta_succ_lt_cube {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) (j : ℕ) :
    2 * Vilenkin.radix m (betaSeq hm hE (j + 1)) <
      Vilenkin.radix m (betaSeq hm hE (j + 1)) ^ 3 := by
  have hge4 : 4 ≤ Vilenkin.radix m (betaSeq hm hE (j + 1)) := by
    have h2 := Vilenkin.two_pow_le_radix hm (betaSeq hm hE (j + 1))
    have h4 : 4 ≤ 2 ^ betaSeq hm hE (j + 1) := by
      have hb := two_le_betaSeq_succ hm hE j
      simpa only [show (4 : ℕ) = 2 ^ 2 by decide] using
        Nat.pow_le_pow_right (by decide : 0 < 2) hb
    exact h4.trans h2
  set M := Vilenkin.radix m (betaSeq hm hE (j + 1))
  have hsq : 16 ≤ M * M := Nat.mul_le_mul hge4 hge4
  calc 2 * M < 16 * M := Nat.mul_lt_mul_of_pos_right (by decide) (by omega)
    _ ≤ (M * M) * M := Nat.mul_le_mul_right M hsq
    _ = M ^ 3 := by ring

/-! ### Section 2: Shifted Series Terms, `L^p` Convergence, and Fourier Coefficients -/

/-- The `j`-th frequency-shifted summand `ψ_{M_{β_{j+1}}}(x) P_j(x)` of `f`. -/
noncomputable def shiftedBlockTerm {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) (j : ℕ)
    (x : Vilenkin.Group m) : ℂ :=
  Vilenkin.vilenkinFun m (Vilenkin.radix m (betaSeq hm hE (j + 1))) x * blockPoly hm hE j x

/-- Definitional formula for `shiftedBlockTerm`. -/
theorem shiftedBlockTerm_def {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) (j : ℕ)
    (x : Vilenkin.Group m) :
    shiftedBlockTerm hm hE j x =
      Vilenkin.vilenkinFun m (Vilenkin.radix m (betaSeq hm hE (j + 1))) x *
        blockPoly hm hE j x := by
  rw [shiftedBlockTerm]

/-- Expansion of `shiftedBlockTerm hm hE j` as a Vilenkin polynomial supported on
`[M_{α_j} + M_{β_{j+1}}, M_{α_{j+1}} + M_{β_{j+1}})`. -/
theorem shiftedBlockTerm_eq_sum {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) (j : ℕ)
    (x : Vilenkin.Group m) :
    shiftedBlockTerm hm hE j x =
      ∑ k ∈ Finset.Ico
          (Vilenkin.radix m (alphaSeq hm hE j) + Vilenkin.radix m (betaSeq hm hE (j + 1)))
          (Vilenkin.radix m (alphaSeq hm hE (j + 1)) +
            Vilenkin.radix m (betaSeq hm hE (j + 1))),
        blockPolyCoeff hm hE j (k - Vilenkin.radix m (betaSeq hm hE (j + 1))) *
          Vilenkin.vilenkinFun m k x := by
  rw [shiftedBlockTerm_def, blockPoly_def, Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun k _ ↦ k - Vilenkin.radix m (betaSeq hm hE (j + 1)))
    (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ h ↦ ?_) (fun u hu ↦ ?_) (fun k hk ↦ ?_)
  · rw [Finset.mem_Ico] at hk ⊢; omega
  · rw [Finset.mem_Ico] at hk₁ hk₂; omega
  · rw [Finset.mem_Ico] at hu
    refine ⟨u + Vilenkin.radix m (betaSeq hm hE (j + 1)), Finset.mem_Ico.2 ?_, by omega⟩
    omega
  · rw [Finset.mem_Ico] at hk
    set u := k - Vilenkin.radix m (betaSeq hm hE (j + 1))
    have hk_eq : Vilenkin.radix m (betaSeq hm hE (j + 1)) + u = k := by omega
    have hu_lt : u < Vilenkin.radix m (betaSeq hm hE (j + 1)) := by
      have hlt : Vilenkin.radix m (alphaSeq hm hE (j + 1)) <
          Vilenkin.radix m (betaSeq hm hE (j + 1)) :=
        Vilenkin.radix_strictMono hm (alphaSeq_lt_betaSeq hm hE (j + 1))
      omega
    rw [← hk_eq, vilenkinFun_radix_add hm hu_lt x]
    ring

/-- Pointwise norm `‖shiftedBlockTerm hm hE j x‖ = 1_{A_j}(x)`. -/
theorem norm_shiftedBlockTerm {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) (j : ℕ)
    (x : Vilenkin.Group m) :
    ‖shiftedBlockTerm hm hE j x‖ = (blockSet hm hE j).indicator (fun _ ↦ (1 : ℝ)) x := by
  rw [shiftedBlockTerm_def, norm_mul, Vilenkin.norm_vilenkinFun, one_mul, norm_blockPoly]

/-- Measurability of `shiftedBlockTerm hm hE j`. -/
theorem measurable_shiftedBlockTerm {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) (j : ℕ) :
    Measurable (shiftedBlockTerm hm hE j) := by
  rw [show shiftedBlockTerm hm hE j = fun x ↦
      Vilenkin.vilenkinFun m (Vilenkin.radix m (betaSeq hm hE (j + 1))) x *
        blockPoly hm hE j x from
      funext (shiftedBlockTerm_def hm hE j)]
  exact (Vilenkin.measurable_vilenkinFun m _).mul (measurable_blockPoly hm hE j)

/-- Strong measurability of `shiftedBlockTerm hm hE j`. -/
theorem stronglyMeasurable_shiftedBlockTerm {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) (j : ℕ) :
    StronglyMeasurable (shiftedBlockTerm hm hE j) :=
  (measurable_shiftedBlockTerm hm hE j).stronglyMeasurable

/-- Every `shiftedBlockTerm hm hE j` belongs to `L^q(G_m, μ)` for all `q : ℝ≥0∞`. -/
theorem memLp_shiftedBlockTerm {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) (j : ℕ) (q : ℝ≥0∞) :
    MemLp (shiftedBlockTerm hm hE j) q (Vilenkin.haarMeasure m hm) := by
  refine MemLp.of_bound (stronglyMeasurable_shiftedBlockTerm hm hE j).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [norm_shiftedBlockTerm]
  by_cases hx : x ∈ blockSet hm hE j <;> simp [hx]

/-- Exact `eLpNorm` bound `(eLpNorm (shiftedBlockTerm j) (ofReal p) μ).toReal ≤ (2 ^ (-(1/p))) ^ j`
for `1 ≤ p`. -/
theorem toReal_eLpNorm_shiftedBlockTerm_le {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) {p : ℝ} (hp : 1 ≤ p)
    (j : ℕ) :
    (eLpNorm (shiftedBlockTerm hm hE j) (ENNReal.ofReal p)
        (Vilenkin.haarMeasure m hm)).toReal ≤
      ((2 : ℝ) ^ (-(1 / p))) ^ j := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hq0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp_pos).ne'
  have hqt : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hnorm_ae : ∀ᵐ x ∂(Vilenkin.haarMeasure m hm),
      ‖shiftedBlockTerm hm hE j x‖ = ‖(blockSet hm hE j).indicator (fun _ ↦ (1 : ℝ)) x‖ := by
    refine Filter.Eventually.of_forall fun x ↦ ?_
    rw [norm_shiftedBlockTerm]
    by_cases hx : x ∈ blockSet hm hE j <;> simp [hx]
  have hind_meas : AEStronglyMeasurable
      ((blockSet hm hE j).indicator (fun _ ↦ (1 : ℝ))) (Vilenkin.haarMeasure m hm) :=
    (stronglyMeasurable_const.indicator (measurableSet_blockSet hm hE j)).aestronglyMeasurable
  have heq : eLpNorm (shiftedBlockTerm hm hE j) (ENNReal.ofReal p)
      (Vilenkin.haarMeasure m hm) =
      Vilenkin.haarMeasure m hm (blockSet hm hE j) ^ (1 / p) := by
    rw [eLpNorm_congr_norm_ae
        (stronglyMeasurable_shiftedBlockTerm hm hE j).aestronglyMeasurable hind_meas hnorm_ae,
      eLpNorm_indicator_const (measurableSet_blockSet hm hE j).nullMeasurableSet hq0 hqt,
      ENNReal.toReal_ofReal hp_pos.le]
    simp
  rw [heq, ← ENNReal.toReal_rpow]
  have hM : (Vilenkin.haarMeasure m hm (blockSet hm hE j)).toReal ≤ ((2 : ℝ) ^ j)⁻¹ := by
    refine (toReal_haarMeasure_blockSet_le hm hE j).trans ?_
    exact inv_anti₀ (by positivity)
      (by exact_mod_cast Vilenkin.two_pow_le_radix hm j)
  have hpow_le : (Vilenkin.haarMeasure m hm (blockSet hm hE j)).toReal ^ (1 / p) ≤
      (((2 : ℝ) ^ j)⁻¹) ^ (1 / p) :=
    Real.rpow_le_rpow ENNReal.toReal_nonneg hM (by positivity)
  refine hpow_le.trans_eq ?_
  rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_neg (by positivity),
    ← Real.rpow_mul (by positivity), ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / p))) j,
    ← Real.rpow_mul (by positivity)]
  congr 1
  ring

/-- Summability of the shifted polynomial sequence in
`Lp ℂ (ENNReal.ofReal p) (Vilenkin.haarMeasure m hm)` for `1 ≤ p`. -/
theorem summable_shiftedBlockTermLp {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) {p : ℝ} (hp : 1 ≤ p) :
    have : Fact (1 ≤ ENNReal.ofReal p) :=
      ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp⟩
    Summable (fun j ↦ (memLp_shiftedBlockTerm hm hE j (ENNReal.ofReal p)).toLp
      (shiftedBlockTerm hm hE j)) := by
  have : Fact (1 ≤ ENNReal.ofReal p) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp⟩
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hr_lt : (2 : ℝ) ^ (-(1 / p)) < 1 :=
    (Real.rpow_lt_one_iff_of_pos (by norm_num)).2 (Or.inl ⟨by norm_num, by
      have hpos : 0 < 1 / p := by positivity
      linarith⟩)
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one (by positivity) hr_lt) fun j ↦ ?_
  rw [Lp.norm_toLp]
  exact toReal_eLpNorm_shiftedBlockTerm_le hm hE hp j

/-- The constructed function `f ∈ Lp ℂ (ENNReal.ofReal p) (Vilenkin.haarMeasure m hm)` as the
`L^p`-norm infinite sum `∑' j, ψ_{M_{β_{j+1}}} P_j`. -/
noncomputable def divergentLpFun {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) {p : ℝ} (hp : 1 ≤ p) :
    Lp ℂ (ENNReal.ofReal p) (Vilenkin.haarMeasure m hm) :=
  have : Fact (1 ≤ ENNReal.ofReal p) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp⟩
  ∑' j : ℕ, (memLp_shiftedBlockTerm hm hE j (ENNReal.ofReal p)).toLp
    (shiftedBlockTerm hm hE j)

/-- Pointwise representative function `f : Vilenkin.Group m → ℂ` coerced from `divergentLpFun`. -/
noncomputable def divergentFun {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) {p : ℝ} (hp : 1 ≤ p) :
    Vilenkin.Group m → ℂ :=
  (divergentLpFun hm hE hp : Vilenkin.Group m → ℂ)

/-- Definitional formula relating `divergentFun` and the `Lp` element `divergentLpFun`. -/
theorem divergentFun_def {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) {p : ℝ} (hp : 1 ≤ p) :
    divergentFun hm hE hp = (divergentLpFun hm hE hp : Vilenkin.Group m → ℂ) := by
  rw [divergentFun]

/-- Membership of `divergentFun hm hE hp` in `L^p(G_m, μ)`. -/
theorem memLp_divergentFun {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) {p : ℝ} (hp : 1 ≤ p) :
    MemLp (divergentFun hm hE hp) (ENNReal.ofReal p) (Vilenkin.haarMeasure m hm) :=
  Lp.memLp (divergentLpFun hm hE hp)

/-- Integrability of `divergentFun hm hE hp`. -/
theorem integrable_divergentFun {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) {p : ℝ} (hp : 1 ≤ p) :
    Integrable (divergentFun hm hE hp) (Vilenkin.haarMeasure m hm) :=
  (memLp_divergentFun hm hE hp).integrable
    (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp)

/-- Convergence in `eLpNorm` of the finite partial sums `∑_{j=0}^{N-1} ψ_{M_{β_{j+1}}} P_j` to
`divergentFun hm hE hp`. -/
theorem tendsto_eLpNorm_partialSum_divergentFun {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) {p : ℝ} (hp : 1 ≤ p) :
    Tendsto (fun N ↦ eLpNorm
        ((fun x ↦ ∑ j ∈ Finset.range N, shiftedBlockTerm hm hE j x) - divergentFun hm hE hp)
        (ENNReal.ofReal p) (Vilenkin.haarMeasure m hm))
      atTop (𝓝 0) := by
  have : Fact (1 ≤ ENNReal.ofReal p) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp⟩
  let u : ℕ → Lp ℂ (ENNReal.ofReal p) (Vilenkin.haarMeasure m hm) := fun j ↦
    (memLp_shiftedBlockTerm hm hE j (ENNReal.ofReal p)).toLp (shiftedBlockTerm hm hE j)
  have htend_lp : Tendsto (fun N ↦ ∑ j ∈ Finset.range N, u j) atTop
      (𝓝 (divergentLpFun hm hE hp)) := by
    have hs := (summable_shiftedBlockTermLp hm hE hp).hasSum
    exact hs.tendsto_sum_nat
  have htend_enorm := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'
    (fun N ↦ ∑ j ∈ Finset.range N, u j) (divergentLpFun hm hE hp)).1 htend_lp
  refine htend_enorm.congr fun N ↦ ?_
  have hcoe : (⇑(∑ j ∈ Finset.range N, u j) : Vilenkin.Group m → ℂ) =ᵐ[Vilenkin.haarMeasure m hm]
      fun x ↦ ∑ j ∈ Finset.range N, shiftedBlockTerm hm hE j x := by
    induction N with
    | zero =>
      simp only [Finset.sum_empty, Finset.range_zero]
      exact Lp.coeFn_zero _ _ _
    | succ N ih =>
      rw [Finset.sum_range_succ]
      filter_upwards [Lp.coeFn_add (∑ j ∈ Finset.range N, u j) (u N), ih,
        MemLp.coeFn_toLp (memLp_shiftedBlockTerm hm hE N (ENNReal.ofReal p))] with x hx1 hx2 hx3
      simp only [Pi.add_apply] at hx1 ⊢
      rw [hx1, hx2, hx3, Finset.sum_range_succ]
  refine eLpNorm_congr_ae ?_
  filter_upwards [hcoe] with x hx
  simp only [Pi.sub_apply, divergentFun_def]
  rw [hx]

private lemma shiftedBlock_upper_lt_lower_succ {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) (l : ℕ) :
    Vilenkin.radix m (alphaSeq hm hE (l + 1)) + Vilenkin.radix m (betaSeq hm hE (l + 1)) <
      Vilenkin.radix m (alphaSeq hm hE (l + 1)) + Vilenkin.radix m (betaSeq hm hE (l + 2)) := by
  have hchain := modulus_chain_ineq hm hE (l + 1)
  have h2 := two_mul_radix_beta_succ_lt_cube hm hE l
  have hlast := (modulus_chain_ineq hm hE l).2.2.2
  exact hlast.trans (h2.trans (hchain.1.trans hchain.2.1))

/-- Strict ordering of shifted spectral blocks: if `l₁ < l₂`, every frequency in block `l₁` is
strictly below every frequency in block `l₂`. -/
theorem shiftedBlock_strictly_ordered {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) {l₁ l₂ : ℕ}
    (hl : l₁ < l₂) :
    Vilenkin.radix m (alphaSeq hm hE (l₁ + 1)) + Vilenkin.radix m (betaSeq hm hE (l₁ + 1)) <
      Vilenkin.radix m (alphaSeq hm hE l₂) + Vilenkin.radix m (betaSeq hm hE (l₂ + 1)) := by
  have hmono : ∀ a b, a ≤ b →
      Vilenkin.radix m (alphaSeq hm hE a) + Vilenkin.radix m (betaSeq hm hE (a + 1)) ≤
        Vilenkin.radix m (alphaSeq hm hE b) + Vilenkin.radix m (betaSeq hm hE (b + 1)) := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b _ ih =>
      have hstep :
          Vilenkin.radix m (alphaSeq hm hE b) + Vilenkin.radix m (betaSeq hm hE (b + 1)) ≤
            Vilenkin.radix m (alphaSeq hm hE (b + 1)) +
              Vilenkin.radix m (betaSeq hm hE (b + 1)) :=
        (modulus_chain_ineq hm hE b).2.2.1.le
      exact ih.trans (hstep.trans (shiftedBlock_upper_lt_lower_succ hm hE b).le)
  exact (shiftedBlock_upper_lt_lower_succ hm hE l₁).trans_le (hmono (l₁ + 1) l₂ hl)

/-- Pairwise disjointness of the shifted spectral frequency intervals across `l : ℕ`. -/
theorem shiftedBlock_disjoint {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) {l₁ l₂ : ℕ}
    (hne : l₁ ≠ l₂) :
    Disjoint
      (Finset.Ico
        (Vilenkin.radix m (alphaSeq hm hE l₁) + Vilenkin.radix m (betaSeq hm hE (l₁ + 1)))
        (Vilenkin.radix m (alphaSeq hm hE (l₁ + 1)) +
          Vilenkin.radix m (betaSeq hm hE (l₁ + 1))))
      (Finset.Ico
        (Vilenkin.radix m (alphaSeq hm hE l₂) + Vilenkin.radix m (betaSeq hm hE (l₂ + 1)))
        (Vilenkin.radix m (alphaSeq hm hE (l₂ + 1)) +
          Vilenkin.radix m (betaSeq hm hE (l₂ + 1)))) := by
  rw [Finset.disjoint_left]
  intro k hk₁ hk₂
  rw [Finset.mem_Ico] at hk₁ hk₂
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact absurd (hk₁.2.trans (shiftedBlock_strictly_ordered hm hE hlt)) (not_lt.2 hk₂.1)
  · exact absurd (hk₂.2.trans (shiftedBlock_strictly_ordered hm hE hlt)) (not_lt.2 hk₁.1)

/-- Fourier coefficients of a single `shiftedBlockTerm hm hE j`. -/
theorem fourierCoeff_shiftedBlockTerm {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) (j k : ℕ) :
    Vilenkin.fourierCoeff m hm (shiftedBlockTerm hm hE j) k =
      if k ∈ Finset.Ico
          (Vilenkin.radix m (alphaSeq hm hE j) + Vilenkin.radix m (betaSeq hm hE (j + 1)))
          (Vilenkin.radix m (alphaSeq hm hE (j + 1)) +
            Vilenkin.radix m (betaSeq hm hE (j + 1))) then
        blockPolyCoeff hm hE j (k - Vilenkin.radix m (betaSeq hm hE (j + 1)))
      else 0 := by
  have hfun : shiftedBlockTerm hm hE j =
      fun x ↦ ∑ u ∈ Finset.Ico
          (Vilenkin.radix m (alphaSeq hm hE j) + Vilenkin.radix m (betaSeq hm hE (j + 1)))
          (Vilenkin.radix m (alphaSeq hm hE (j + 1)) +
            Vilenkin.radix m (betaSeq hm hE (j + 1))),
        blockPolyCoeff hm hE j (u - Vilenkin.radix m (betaSeq hm hE (j + 1))) *
          Vilenkin.vilenkinFun m u x :=
    funext (shiftedBlockTerm_eq_sum hm hE j)
  rw [hfun, fourierCoeff_finsetSum_vilenkinFun hm]

private lemma memLp_finset_sum_shiftedBlockTerm {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) (N : ℕ) (q : ℝ≥0∞) :
    MemLp (fun x ↦ ∑ j ∈ Finset.range N, shiftedBlockTerm hm hE j x) q
      (Vilenkin.haarMeasure m hm) :=
  memLp_finsetSum (Finset.range N) fun j _ ↦ memLp_shiftedBlockTerm hm hE j q

private lemma fourierCoeff_sum_shiftedBlockTerm {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) (N k : ℕ) :
    Vilenkin.fourierCoeff m hm
        (fun x ↦ ∑ j ∈ Finset.range N, shiftedBlockTerm hm hE j x) k =
      ∑ j ∈ Finset.range N, Vilenkin.fourierCoeff m hm (shiftedBlockTerm hm hE j) k := by
  induction N with
  | zero => simp [Vilenkin.fourierCoeff_def]
  | succ n ih =>
    have hsum_int : Integrable (fun x ↦ ∑ j ∈ Finset.range n, shiftedBlockTerm hm hE j x)
        (Vilenkin.haarMeasure m hm) :=
      (memLp_finset_sum_shiftedBlockTerm hm hE n 1).integrable le_rfl
    have hterm_int : Integrable (shiftedBlockTerm hm hE n) (Vilenkin.haarMeasure m hm) :=
      (memLp_shiftedBlockTerm hm hE n 1).integrable le_rfl
    have hfun : (fun x ↦ ∑ j ∈ Finset.range (n + 1), shiftedBlockTerm hm hE j x) =
        (fun x ↦ ∑ j ∈ Finset.range n, shiftedBlockTerm hm hE j x) +
          shiftedBlockTerm hm hE n := by
      ext x; simp [Finset.sum_range_succ]
    rw [hfun, Vilenkin.fourierCoeff_add hm hsum_int hterm_int, ih, Finset.sum_range_succ]

/-- Fourier coefficient of `divergentFun hm hE hp` inside the `l`-th frequency block
`[M_{α_l} + M_{β_{l+1}}, M_{α_{l+1}} + M_{β_{l+1}})`. -/
theorem fourierCoeff_divergentFun_mem {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) {p : ℝ} (hp : 1 ≤ p)
    {l k : ℕ}
    (hk : k ∈ Finset.Ico
      (Vilenkin.radix m (alphaSeq hm hE l) + Vilenkin.radix m (betaSeq hm hE (l + 1)))
      (Vilenkin.radix m (alphaSeq hm hE (l + 1)) + Vilenkin.radix m (betaSeq hm hE (l + 1)))) :
    Vilenkin.fourierCoeff m hm (divergentFun hm hE hp) k =
      blockPolyCoeff hm hE l (k - Vilenkin.radix m (betaSeq hm hE (l + 1))) := by
  have hq : 1 ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  let S : ℕ → Vilenkin.Group m → ℂ := fun N x ↦
    ∑ j ∈ Finset.range N, shiftedBlockTerm hm hE j x
  have hS_mem : ∀ N, MemLp (S N) (ENNReal.ofReal p) (Vilenkin.haarMeasure m hm) :=
    fun N ↦ memLp_finset_sum_shiftedBlockTerm hm hE N (ENNReal.ofReal p)
  have htend := tendsto_fourierCoeff_of_tendsto_eLpNorm hm hq hS_mem
    (memLp_divergentFun hm hE hp) (tendsto_eLpNorm_partialSum_divergentFun hm hE hp) k
  have hconst : ∀ N ≥ l + 1, Vilenkin.fourierCoeff m hm (S N) k =
      blockPolyCoeff hm hE l (k - Vilenkin.radix m (betaSeq hm hE (l + 1))) := by
    intro N hN
    rw [show S = fun N x ↦ ∑ j ∈ Finset.range N, shiftedBlockTerm hm hE j x from rfl,
      fourierCoeff_sum_shiftedBlockTerm hm hE N k, Finset.sum_eq_single l]
    · rw [fourierCoeff_shiftedBlockTerm hm hE l k, ite_eq_left hk]
    · intro j _ hjl
      rw [fourierCoeff_shiftedBlockTerm hm hE j k,
        ite_eq_right (Finset.disjoint_left.1 (shiftedBlock_disjoint hm hE hjl.symm) hk)]
    · intro hmem
      exact False.elim (hmem (Finset.mem_range.2 hN))
  exact tendsto_nhds_unique htend (tendsto_const_nhds.congr'
    (Filter.eventually_atTop.2 ⟨l + 1, fun N hN ↦ (hconst N hN).symm⟩))

/-- Fourier coefficient of `divergentFun hm hE hp` outside all frequency blocks vanishes. -/
theorem fourierCoeff_divergentFun_notMem {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {E : Set (Vilenkin.Group m)} (hE : Vilenkin.haarMeasure m hm E = 0) {p : ℝ} (hp : 1 ≤ p)
    {k : ℕ}
    (hk : ∀ l : ℕ, k ∉ Finset.Ico
      (Vilenkin.radix m (alphaSeq hm hE l) + Vilenkin.radix m (betaSeq hm hE (l + 1)))
      (Vilenkin.radix m (alphaSeq hm hE (l + 1)) + Vilenkin.radix m (betaSeq hm hE (l + 1)))) :
    Vilenkin.fourierCoeff m hm (divergentFun hm hE hp) k = 0 := by
  have hq : 1 ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  let S : ℕ → Vilenkin.Group m → ℂ := fun N x ↦
    ∑ j ∈ Finset.range N, shiftedBlockTerm hm hE j x
  have hS_mem : ∀ N, MemLp (S N) (ENNReal.ofReal p) (Vilenkin.haarMeasure m hm) :=
    fun N ↦ memLp_finset_sum_shiftedBlockTerm hm hE N (ENNReal.ofReal p)
  have htend := tendsto_fourierCoeff_of_tendsto_eLpNorm hm hq hS_mem
    (memLp_divergentFun hm hE hp) (tendsto_eLpNorm_partialSum_divergentFun hm hE hp) k
  have hzero : ∀ N : ℕ, Vilenkin.fourierCoeff m hm (S N) k = 0 := by
    intro N
    rw [show S = fun N x ↦ ∑ j ∈ Finset.range N, shiftedBlockTerm hm hE j x from rfl,
      fourierCoeff_sum_shiftedBlockTerm hm hE N k]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [fourierCoeff_shiftedBlockTerm hm hE j k, ite_eq_right (hk j)]
  exact tendsto_nhds_unique htend (tendsto_const_nhds.congr fun N ↦ (hzero N).symm)

end Papers.arxiv_2311_13780
