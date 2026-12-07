module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pierre-David Letourneau, Dalton Jones, Matthew Morse, M. Harper Langston, "An Efficient Framework
for Global Non-Convex Polynomial Optimization over the Hypercube", arXiv:2308.16731
(arXiv:2308.16731v2), https://arxiv.org/abs/2308.16731. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2308_16731.Defs
public import Papers.arxiv_2308_16731.Examples

import Mathlib.Tactic.FinCases
import Papers.arxiv_2308_16731.DescentPaths
import Papers.arxiv_2308_16731.MeasureExtension

/-!
# Global Optimality of the Product-Moment Reformulation via Local Minima

Global optimality characterizations for the finite-dimensional semidefinite product-moment
reformulation of polynomial optimization over the symmetric unit hypercube `[-1, 1]^D`
(`arXiv:2308.16731v2`, `main.tex`):

1. **Elimination of single-slot spurious local minima**:
   Using `polyMinValue_le_momentReformObj` (`MeasureExtension`) together with continuous
   `(1 - t)^{1 / D}` and `t^{1 / D}` moment-path interpolation toward a Dirac global minimizer in
   an unused slot, `Papers.«arxiv-2308.16731».isMinOn_of_isLocalMinOn_singleSlot` proves that for
   `0 < D` and `2 ≤ L`, every single-slot local minimizer of `momentReformObj d L p` achieves
   `polyMinValue D p` and is globally optimal.
2. **Global optimality characterizations on parameter space (`L = 2`, `L ≥ 2`) and moment-image
   space (`\mathcal{F}_2`)**:
   `Papers.«arxiv-2308.16731».scaledSingleProductMomentGen`,
   `Papers.«arxiv-2308.16731».isMinOn_momentReformFeasible_iff_forall_localMin`, and the `L = 2`
   specialization `Papers.«arxiv-2308.16731».isMinOn_momentReformFeasible_two_iff` prove that a
   feasible parameter `μ` is a global minimizer if and only if for *every* component `l` with
   `productWeight μ l ≠ 0`, the normalized single-product parameter is a local minimizer. On the
   moment image set `momentImageSet D d 2` (`\mathcal{F}_2`),
   `Papers.«arxiv-2308.16731».isMinOn_momentImageSet_two_iff_isLocalMinOn_of_singleSlot` and
   `Papers.«arxiv-2308.16731».isMinOn_momentImageSet_two_iff_forall_isLocalMinOn` establish the
   parallel local-to-global equivalence directly via total-variation pullback
   (`MeasureExtension`) and measure-space descent (`DescentPaths`), while
   `Papers.«arxiv-2308.16731».counterexample_thm_globalmin_exists` shows that existential
   quantification over `l` does not suffice.
3. **Non-convex hypercube benchmark witnesses**:
   `Papers.«arxiv-2308.16731».exampleOne_momentReform_globalMin_witness` and
   `Papers.«arxiv-2308.16731».exampleTwo_momentReform_globalMin_witness` instantiate the global
   optimality characterization on both `exampleOnePoly D` (`d = 8 * D`, `L = 2`) and
   `exampleTwoPoly D` (`d = 4`, `L = 2`) for every `D ≥ 1`.

## Main declarations

- `Papers.«arxiv-2308.16731».isMinOn_of_isLocalMinOn_singleSlot`,
  `Papers.«arxiv-2308.16731».scaledSingleProductMomentGen`,
  `Papers.«arxiv-2308.16731».isMomentReformFeasible_scaledSingleProductMomentGen`,
  `Papers.«arxiv-2308.16731».prodMomentSum_scaledSingleProductMomentGen`,
  `Papers.«arxiv-2308.16731».momentReformObj_eq_sum_productWeight_mul_scaledGen`,
  `Papers.«arxiv-2308.16731».isMinOn_momentReformFeasible_iff_forall_localMin`,
  `Papers.«arxiv-2308.16731».isMinOn_momentReformFeasible_two_iff`,
  `Papers.«arxiv-2308.16731».isMinOn_momentImageSet_two_iff_isLocalMinOn_of_singleSlot`,
  `Papers.«arxiv-2308.16731».isMinOn_momentImageSet_two_iff_forall_isLocalMinOn`,
  `Papers.«arxiv-2308.16731».counterexample_thm_globalmin_exists`.
- `Papers.«arxiv-2308.16731».exampleOne_momentReform_globalMin_witness`,
  `Papers.«arxiv-2308.16731».exampleTwo_momentReform_globalMin_witness`.

## Source correspondence

- `\label{thm:globalmin}`, `\label{eq:reformulationcontinuous}` (and the `L ≥ 2` remark following
  `\label{thm:globalmin}`, `arXiv:2308.16731v2`):
  `Papers.«arxiv-2308.16731».isMinOn_of_isLocalMinOn_singleSlot`,
  `Papers.«arxiv-2308.16731».scaledSingleProductMomentGen`,
  `Papers.«arxiv-2308.16731».isMinOn_momentReformFeasible_iff_forall_localMin`,
  `Papers.«arxiv-2308.16731».isMinOn_momentReformFeasible_two_iff`,
  `Papers.«arxiv-2308.16731».isMinOn_momentImageSet_two_iff_isLocalMinOn_of_singleSlot`,
  `Papers.«arxiv-2308.16731».isMinOn_momentImageSet_two_iff_forall_isLocalMinOn`,
  `Papers.«arxiv-2308.16731».counterexample_thm_globalmin_exists`.
- `\label{sec:numerical_example_1}`, `\label{sec:numerical_example_2}`:
  `Papers.«arxiv-2308.16731».exampleOne_momentReform_globalMin_witness`,
  `Papers.«arxiv-2308.16731».exampleTwo_momentReform_globalMin_witness`.

## Formalization Notes

- In `\label{thm:globalmin}` (`arXiv:2308.16731v2`), the theorem statement quantifies over *all*
  `l ∈ {0, 1}` with `α^{(l)} ≠ 0`, whereas the converse proof assumes local optimality for a single
  component `l` (`Papers.«arxiv-2308.16731».counterexample_thm_globalmin_exists` shows that `∃ l`
  does not imply global or local optimality of `μ`). Using
  `Papers.«arxiv-2308.16731».momentReformObj_eq_sum_productWeight_mul_scaledGen` and
  `Papers.«arxiv-2308.16731».isMinOn_of_isLocalMinOn_singleSlot`, we establish the full universal
  equivalence `Papers.«arxiv-2308.16731».isMinOn_momentReformFeasible_two_iff` as well as its
  `L ≥ 2` generalization
  `Papers.«arxiv-2308.16731».isMinOn_momentReformFeasible_iff_forall_localMin`.
-/

public section

open MeasureTheory MvPolynomial Set Optimization Optimization.SumOfSquares
open scoped BigOperators Matrix ENNReal NNReal Polynomial

namespace Papers.arxiv_2308_16731

/-! ### 1. Global optimality for the semidefinite product-moment reformulation -/

section MomentReformOptimality

private lemma rpow_inv_nat_pow {D : ℕ} (hD : 0 < D) {r : ℝ} (hr : 0 ≤ r) :
    (r ^ (1 / (D : ℝ))) ^ D = r := by
  have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  rw [← Real.rpow_natCast, ← Real.rpow_mul hr, one_div_mul_cancel hD_ne, Real.rpow_one]

private lemma exists_singleSlot_interp_path {D d L : ℕ} (hD : 0 < D) (hL : 2 ≤ L)
    {p : MvPolynomial (Fin D) ℝ} (hp : p.totalDegree ≤ d)
    {ν : Fin L → Fin D → Fin (2 * d + 1) → ℝ} (hν : IsMomentReformFeasible D d L ν)
    {l₀ : Fin L} (hl₀ : ∀ l ≠ l₀, ν l = 0) :
    ∃ γ : ℝ → Fin L → Fin D → Fin (2 * d + 1) → ℝ,
      γ 0 = ν ∧ Continuous γ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, IsMomentReformFeasible D d L (γ t)) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        momentReformObj d L p (γ t) =
          (1 - t) * momentReformObj d L p ν + t * polyMinValue D p := by
  let s0 : Fin L := ⟨0, by omega⟩
  let s1 : Fin L := ⟨1, by omega⟩
  have hs01 : s0 ≠ s1 := fun h ↦ by have := congrArg Fin.val h; dsimp [s0, s1] at this; omega
  let l₁ : Fin L := if l₀ = s0 then s1 else s0
  have hl₁_ne : l₁ ≠ l₀ := by
    by_cases h : l₀ = s0
    · simp only [l₁, h, ↓reduceIte]; exact hs01.symm
    · simp only [l₁, h, ↓reduceIte]; exact Ne.symm h
  obtain ⟨xStar, hxStar, hevalStar⟩ := exists_eval_eq_polyMinValue D p
  let γ : ℝ → Fin L → Fin D → Fin (2 * d + 1) → ℝ := fun t l i ↦
    if l = l₀ then ((1 - t) ^ (1 / (D : ℝ))) • ν l₀ i
    else if l = l₁ then (t ^ (1 / (D : ℝ))) • diracMomentVec d (xStar i)
    else 0
  have hD_inv_pos : 0 < 1 / (D : ℝ) := by positivity
  have hγ0 : γ 0 = ν := by
    ext l i k
    by_cases h0 : l = l₀
    · subst h0; simp [γ]
    · by_cases h1 : l = l₁
      · subst h1
        dsimp only [γ]
        rw [ite_eq_right h0, ite_eq_left rfl, hl₀ l₁ h0, Pi.smul_apply, smul_eq_mul,
          Real.zero_rpow hD_inv_pos.ne', zero_mul, Pi.zero_apply, Pi.zero_apply]
      · simp [γ, h0, h1, hl₀ l h0]
  have hγ_cont : Continuous γ := by
    refine continuous_pi fun l ↦ continuous_pi fun i ↦ continuous_pi fun k ↦ ?_
    by_cases h0 : l = l₀
    · have hrew : (fun t ↦ γ t l i k) =
          fun t ↦ ((1 - t) ^ (1 / (D : ℝ))) * ν l₀ i k := by
        ext t; simp [γ, h0]
      rw [hrew]
      exact (((continuous_const.sub continuous_id).rpow_const
        fun _ ↦ Or.inr hD_inv_pos.le)).mul continuous_const
    · by_cases h1 : l = l₁
      · have hrew : (fun t ↦ γ t l i k) =
            fun t ↦ (t ^ (1 / (D : ℝ))) * diracMomentVec d (xStar i) k := by
          ext t; dsimp only [γ]; rw [ite_eq_right h0, ite_eq_left h1]; rfl
        rw [hrew]
        exact (continuous_id.rpow_const fun _ ↦ Or.inr hD_inv_pos.le).mul continuous_const
      · simp only [γ, h0, h1, ↓reduceIte, Pi.zero_apply]
        exact continuous_const
  obtain ⟨hpsd, hmass⟩ := isMomentReformFeasible_iff.mp hν
  have hwt_l₀ : (∏ i : Fin D, ν l₀ i 0) = 1 := by
    rw [← hmass, Finset.sum_eq_single l₀]
    · intro l _ hl
      exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hD⟩) (by simp [hl₀ l hl])
    · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ l₀))
  have hγ_feas : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsMomentReformFeasible D d L (γ t) := fun t ht ↦ by
    have ha_nn : 0 ≤ (1 - t) ^ (1 / (D : ℝ)) := Real.rpow_nonneg (sub_nonneg.mpr ht.2) _
    have hb_nn : 0 ≤ t ^ (1 / (D : ℝ)) := Real.rpow_nonneg ht.1 _
    refine isMomentReformFeasible_iff.mpr ⟨fun l i ↦ ?_, ?_⟩
    · by_cases h0 : l = l₀
      · dsimp only [γ]
        rw [ite_eq_left h0, momentMatrixOneD_smul, localizingMatrixBoxOneD_smul]
        exact ⟨(hpsd l₀ i).1.smul ha_nn, (hpsd l₀ i).2.smul ha_nn⟩
      · by_cases h1 : l = l₁
        · dsimp only [γ]
          rw [ite_eq_right h0, ite_eq_left h1, momentMatrixOneD_smul, localizingMatrixBoxOneD_smul]
          exact ⟨(posSemidef_momentMatrixOneD_diracMomentVec d (xStar i)).smul hb_nn,
            (posSemidef_localizingMatrixBoxOneD_diracMomentVec d
              (mem_hypercube_iff.mp hxStar i)).smul hb_nn⟩
        · simp only [γ, h0, h1, ↓reduceIte, momentMatrixOneD_zero, localizingMatrixBoxOneD_zero]
          exact ⟨Matrix.PosSemidef.zero, Matrix.PosSemidef.zero⟩
    · rw [← Finset.sum_subset (s₁ := {l₀, l₁}) (s₂ := Finset.univ) (Finset.subset_univ _)
        fun l _ hl ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
          exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hD⟩) (by simp [γ, hl.1, hl.2]),
        Finset.sum_pair hl₁_ne.symm]
      have hp0 : (∏ i : Fin D, γ t l₀ i 0) = 1 - t := by
        simp only [γ, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          rpow_inv_nat_pow hD (sub_nonneg.mpr ht.2), hwt_l₀, mul_one]
      have hp1 : (∏ i : Fin D, γ t l₁ i 0) = t := by
        simp only [γ, hl₁_ne, ↓reduceIte, Pi.smul_apply, smul_eq_mul, diracMomentVec_zero_idx,
          mul_one]
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, rpow_inv_nat_pow hD ht.1]
      rw [hp0, hp1]; ring
  refine ⟨γ, hγ0, hγ_cont, hγ_feas, fun t ht ↦ ?_⟩
  have hprod_γ : ∀ α ∈ p.support, prodMomentSum d (γ t) α =
      (1 - t) * prodMomentSum d ν α +
        t * prodMomentSum d (diracProductMoment d l₀ xStar) α := fun α _ ↦ by
    rw [prodMomentSum_def,
      ← Finset.sum_subset (s₁ := {l₀, l₁}) (s₂ := Finset.univ) (Finset.subset_univ _)
        fun l _ hl ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
          exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hD⟩) (by simp [γ, hl.1, hl.2]),
      Finset.sum_pair hl₁_ne.symm]
    have hterm0 : (∏ i : Fin D, momentVecExtend d (γ t l₀ i) (α i)) =
        (1 - t) * prodMomentSum d ν α := by
      simp only [γ, ↓reduceIte, momentVecExtend_smul]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        rpow_inv_nat_pow hD (sub_nonneg.mpr ht.2)]
      congr 1
      rw [prodMomentSum_def, Finset.sum_eq_single l₀]
      · intro l _ hl
        exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hD⟩) (by simp [hl₀ l hl])
      · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ l₀))
    have hterm1 : (∏ i : Fin D, momentVecExtend d (γ t l₁ i) (α i)) =
        t * prodMomentSum d (diracProductMoment d l₀ xStar) α := by
      simp only [γ, hl₁_ne, ↓reduceIte, momentVecExtend_smul]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        rpow_inv_nat_pow hD ht.1]
      congr 1
      rw [prodMomentSum_def, Finset.sum_eq_single l₀]
      · simp [diracProductMoment_apply]
      · intro l _ hl
        exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hD⟩)
          (by simp [diracProductMoment_apply, hl])
      · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ l₀))
    rw [hterm0, hterm1]
  calc momentReformObj d L p (γ t)
      = ∑ α ∈ p.support, p.coeff α * prodMomentSum d (γ t) α := momentReformObj_def _ _ _ _
    _ = ∑ α ∈ p.support,
          ((1 - t) * (p.coeff α * prodMomentSum d ν α) +
            t * (p.coeff α * prodMomentSum d (diracProductMoment d l₀ xStar) α)) :=
        Finset.sum_congr rfl fun α hα ↦ by rw [hprod_γ α hα]; ring
    _ = (1 - t) * momentReformObj d L p ν +
          t * momentReformObj d L p (diracProductMoment d l₀ xStar) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          ← momentReformObj_def, ← momentReformObj_def]
    _ = (1 - t) * momentReformObj d L p ν + t * polyMinValue D p := by
        rw [momentReformObj_diracProductMoment hD l₀ hp xStar, hevalStar]

/-- Elimination of spurious local minima at single-slot feasible moment tuples: for `0 < D`,
`2 ≤ L`, and `p.totalDegree ≤ d`, if `ν` satisfies `IsMomentReformFeasible D d L ν`, vanishes
outside a single slot `l₀ : Fin L`, and is a local minimizer of `momentReformObj d L p` on
`{η | IsMomentReformFeasible D d L η}`, then `momentReformObj d L p ν = polyMinValue D p` and `ν`
is a global minimizer on `{η | IsMomentReformFeasible D d L η}`. -/
theorem isMinOn_of_isLocalMinOn_singleSlot {D d L : ℕ} (hD : 0 < D) (hL : 2 ≤ L)
    {p : MvPolynomial (Fin D) ℝ} (hp : p.totalDegree ≤ d)
    {ν : Fin L → Fin D → Fin (2 * d + 1) → ℝ} (hν : IsMomentReformFeasible D d L ν)
    (hslot : ∃ l₀ : Fin L, ∀ l ≠ l₀, ν l = 0)
    (hloc : IsLocalMinOn (momentReformObj d L p) {η | IsMomentReformFeasible D d L η} ν) :
    momentReformObj d L p ν = polyMinValue D p ∧
      IsMinOn (momentReformObj d L p) {η | IsMomentReformFeasible D d L η} ν := by
  obtain ⟨l₀, hl₀⟩ := hslot
  obtain ⟨γ, hγ0, hγ_cont, hγ_feas, hγ_obj⟩ := exists_singleSlot_interp_path hD hL hp hν hl₀
  have hval_eq : momentReformObj d L p ν = polyMinValue D p := by
    refine le_antisymm ?_ (polyMinValue_le_momentReformObj hp hν)
    by_contra hgt
    push Not at hgt
    obtain ⟨U, hU_open, hν_mem, hU_sub⟩ := mem_nhdsWithin.mp hloc
    have hpre : γ ⁻¹' U ∈ nhds (0 : ℝ) := by
      refine hγ_cont.continuousAt.preimage_mem_nhds ?_
      rw [hγ0]
      exact hU_open.mem_nhds hν_mem
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hpre
    let t : ℝ := min (1 / 2) (δ / 2)
    have ht_pos : 0 < t := lt_min (by positivity) (by linarith)
    have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht_pos.le, (min_le_left _ _).trans (by norm_num)⟩
    have ht_ball : t ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      exact (min_le_right _ _).trans_lt (by linarith)
    have hle : momentReformObj d L p ν ≤ momentReformObj d L p (γ t) :=
      hU_sub ⟨hball ht_ball, hγ_feas t ht_mem⟩
    rw [hγ_obj t ht_mem] at hle
    nlinarith
  refine ⟨hval_eq, isMinOn_iff.mpr fun η hη ↦ ?_⟩
  rw [hval_eq]
  exact polyMinValue_le_momentReformObj hp hη

/-- General `L`-component normalized single-product moment tuple placing
`(μ_1^{(l)} / α^{(l)}, μ_2^{(l)}, ..., μ_D^{(l)})` in slot `0` (`r.1 = 0`) and `0` in all other
slots. -/
noncomputable def scaledSingleProductMomentGen {D d L : ℕ}
    (μ : Fin L → Fin D → Fin (2 * d + 1) → ℝ) (l : Fin L) :
    Fin L → Fin D → Fin (2 * d + 1) → ℝ :=
  fun r i ↦
    if r.1 = 0 then if i.1 = 0 then (productWeight μ l)⁻¹ • μ l i else μ l i else 0

theorem scaledSingleProductMomentGen_def {D d L : ℕ}
    (μ : Fin L → Fin D → Fin (2 * d + 1) → ℝ) (l : Fin L) :
    scaledSingleProductMomentGen μ l = fun r i ↦
      if r.1 = 0 then if i.1 = 0 then (productWeight μ l)⁻¹ • μ l i else μ l i else 0 := by rfl

@[simp, grind =]
theorem scaledSingleProductMomentGen_apply {D d L : ℕ}
    (μ : Fin L → Fin D → Fin (2 * d + 1) → ℝ) (l r : Fin L) (i : Fin D) :
    scaledSingleProductMomentGen μ l r i =
      if r.1 = 0 then if i.1 = 0 then (productWeight μ l)⁻¹ • μ l i else μ l i else 0 := by rfl

/-- At `L = 2`, `scaledSingleProductMomentGen μ l` coincides with
`scaledSingleProductMoment μ l`. -/
@[simp]
theorem scaledSingleProductMomentGen_two_eq {D d : ℕ}
    (μ : Fin 2 → Fin D → Fin (2 * d + 1) → ℝ) (l : Fin 2) :
    scaledSingleProductMomentGen μ l = scaledSingleProductMoment μ l := by
  ext r i k
  fin_cases r <;> simp [scaledSingleProductMomentGen_apply]

private lemma prod_real_scaled_first_coord {D : ℕ} (hD : 0 < D) (c : ℝ) (f : Fin D → ℝ) :
    (∏ i : Fin D, if i.1 = 0 then c * f i else f i) = c * ∏ i : Fin D, f i := by
  let i0 : Fin D := ⟨0, hD⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
  have hi0 : (if i0.1 = 0 then c * f i0 else f i0) = c * f i0 := ite_eq_left rfl
  have herase : (∏ i ∈ Finset.univ.erase i0, if i.1 = 0 then c * f i else f i) =
      ∏ i ∈ Finset.univ.erase i0, f i :=
    Finset.prod_congr rfl fun i hi ↦
      ite_eq_right fun hval ↦ (Finset.ne_of_mem_erase hi) (Fin.ext hval)
  rw [hi0, herase, mul_assoc, Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i0)]

/-- When `0 < D`, `0 < L`, `IsMomentReformFeasible D d L μ`, and `productWeight μ l ≠ 0`,
`scaledSingleProductMomentGen μ l` satisfies `IsMomentReformFeasible D d L`. -/
theorem isMomentReformFeasible_scaledSingleProductMomentGen {D d L : ℕ} (hD : 0 < D) (hL : 0 < L)
    {μ : Fin L → Fin D → Fin (2 * d + 1) → ℝ} (hμ : IsMomentReformFeasible D d L μ)
    {l : Fin L} (hl : productWeight μ l ≠ 0) :
    IsMomentReformFeasible D d L (scaledSingleProductMomentGen μ l) := by
  have hinv_nn : 0 ≤ (productWeight μ l)⁻¹ :=
    inv_nonneg.mpr (productWeight_pos_of_ne_zero hμ hl).le
  obtain ⟨hpsd, _⟩ := isMomentReformFeasible_iff.mp hμ
  refine isMomentReformFeasible_iff.mpr ⟨fun r i ↦ ?_, ?_⟩
  · by_cases hr : r.1 = 0
    · by_cases hi : i.1 = 0
      · simp only [scaledSingleProductMomentGen_apply, hr, hi, ↓reduceIte,
          momentMatrixOneD_smul, localizingMatrixBoxOneD_smul]
        exact ⟨(hpsd l i).1.smul hinv_nn, (hpsd l i).2.smul hinv_nn⟩
      · simp only [scaledSingleProductMomentGen_apply, hr, hi, ↓reduceIte]
        exact hpsd l i
    · simp only [scaledSingleProductMomentGen_apply, hr, ↓reduceIte,
        momentMatrixOneD_zero, localizingMatrixBoxOneD_zero]
      exact ⟨Matrix.PosSemidef.zero, Matrix.PosSemidef.zero⟩
  · let r0 : Fin L := ⟨0, hL⟩
    rw [Finset.sum_eq_single r0]
    · have hrew : (∏ i : Fin D, scaledSingleProductMomentGen μ l r0 i 0) =
          ∏ i : Fin D, if i.1 = 0 then (productWeight μ l)⁻¹ * μ l i 0 else μ l i 0 :=
        Finset.prod_congr rfl fun i _ ↦ by
          simp only [scaledSingleProductMomentGen_apply, r0]
          split_ifs <;> rfl
      rw [hrew, prod_real_scaled_first_coord hD, ← productWeight_def, inv_mul_cancel₀ hl]
    · intro r _ hr
      have hrval : r.1 ≠ 0 := fun hv ↦ hr (Fin.ext hv)
      exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hD⟩)
        (by simp [scaledSingleProductMomentGen_apply, hrval])
    · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ r0))

/-- In positive dimension `0 < D` with `0 < L`, `prodMomentSum` at
`scaledSingleProductMomentGen μ l` equals `(productWeight μ l)⁻¹` times the `l`-th product moment
of `μ`. -/
theorem prodMomentSum_scaledSingleProductMomentGen {D d L : ℕ} (hD : 0 < D) (hL : 0 < L)
    (μ : Fin L → Fin D → Fin (2 * d + 1) → ℝ) (l : Fin L) (α : Fin D →₀ ℕ) :
    prodMomentSum d (scaledSingleProductMomentGen μ l) α =
      (productWeight μ l)⁻¹ * ∏ i : Fin D, momentVecExtend d (μ l i) (α i) := by
  let r0 : Fin L := ⟨0, hL⟩
  rw [prodMomentSum_def, Finset.sum_eq_single r0]
  · have hrew : (∏ i : Fin D, momentVecExtend d (scaledSingleProductMomentGen μ l r0 i) (α i)) =
        ∏ i : Fin D, if i.1 = 0 then (productWeight μ l)⁻¹ * momentVecExtend d (μ l i) (α i)
          else momentVecExtend d (μ l i) (α i) :=
      Finset.prod_congr rfl fun i _ ↦ by
        simp only [scaledSingleProductMomentGen_apply, r0]
        split_ifs <;> simp [momentVecExtend_smul]
    rw [hrew, prod_real_scaled_first_coord hD]
  · intro r _ hr
    have hrval : r.1 ≠ 0 := fun hv ↦ hr (Fin.ext hv)
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hD⟩)
      (by simp [scaledSingleProductMomentGen_apply, hrval])
  · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ r0))

/-- Under `IsMomentReformFeasible D d L μ` with `0 < D`, `0 < L`, and `p.totalDegree ≤ d`,
`momentReformObj d L p μ` decomposes as the `productWeight`-weighted sum of
`momentReformObj d L p (scaledSingleProductMomentGen μ l)` over `l : Fin L`. -/
theorem momentReformObj_eq_sum_productWeight_mul_scaledGen {D d L : ℕ} (hD : 0 < D) (hL : 0 < L)
    {p : MvPolynomial (Fin D) ℝ} (hp : p.totalDegree ≤ d)
    {μ : Fin L → Fin D → Fin (2 * d + 1) → ℝ} (hμ : IsMomentReformFeasible D d L μ) :
    momentReformObj d L p μ =
      ∑ l : Fin L,
        productWeight μ l * momentReformObj d L p (scaledSingleProductMomentGen μ l) := by
  classical
  simp_rw [momentReformObj_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hle : ∀ i, α i ≤ d := apply_le_of_mem_support_of_totalDegree_le hp hα
  have hrhs : (∑ l : Fin L,
        productWeight μ l * (p.coeff α * prodMomentSum d (scaledSingleProductMomentGen μ l) α)) =
      p.coeff α * ∑ l : Fin L,
        productWeight μ l * prodMomentSum d (scaledSingleProductMomentGen μ l) α := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hrhs]
  congr 1
  rw [prodMomentSum_def]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases hl : productWeight μ l = 0
  · rw [hl, zero_mul, prod_moment_eq_zero_of_productWeight_eq_zero hμ hl hle]
  · rw [prodMomentSum_scaledSingleProductMomentGen hD hL μ l α, ← mul_assoc,
      mul_inv_cancel₀ hl, one_mul]

/-- General `L ≥ 2` global optimality characterization via local optimality of normalized single
product moments: for `0 < D`, `2 ≤ L`, `p.totalDegree ≤ d`, and `μ` satisfying
`IsMomentReformFeasible D d L μ`, `μ` globally minimizes `momentReformObj d L p` over
`{ν | IsMomentReformFeasible D d L ν}` if and only if for every `l : Fin L` with
`productWeight μ l ≠ 0`, `scaledSingleProductMomentGen μ l` is a local minimizer on
`{ν | IsMomentReformFeasible D d L ν}`. -/
theorem isMinOn_momentReformFeasible_iff_forall_localMin {D d L : ℕ} (hD : 0 < D) (hL : 2 ≤ L)
    {p : MvPolynomial (Fin D) ℝ} (hp : p.totalDegree ≤ d)
    {μ : Fin L → Fin D → Fin (2 * d + 1) → ℝ} (hμ : IsMomentReformFeasible D d L μ) :
    IsMinOn (momentReformObj d L p) {ν | IsMomentReformFeasible D d L ν} μ ↔
      ∀ l : Fin L, productWeight μ l ≠ 0 →
        IsLocalMinOn (momentReformObj d L p) {ν | IsMomentReformFeasible D d L ν}
          (scaledSingleProductMomentGen μ l) := by
  have hL_pos : 0 < L := by omega
  have hsum_wt : ∑ l : Fin L, productWeight μ l = 1 := by
    simp_rw [productWeight_def]
    exact (isMomentReformFeasible_iff.mp hμ).2
  obtain ⟨xStar, hxStar, hevalStar⟩ := exists_eval_eq_polyMinValue D p
  refine ⟨fun hmin l hl ↦ ?_, fun hall ↦ ?_⟩
  · have hμ_val : momentReformObj d L p μ = polyMinValue D p := by
      refine le_antisymm ?_ (polyMinValue_le_momentReformObj hp hμ)
      have hle := isMinOn_iff.mp hmin (diracProductMoment d ⟨0, hL_pos⟩ xStar)
        (isMomentReformFeasible_diracProductMoment hD ⟨0, hL_pos⟩ hxStar)
      rwa [momentReformObj_diracProductMoment hD ⟨0, hL_pos⟩ hp xStar, hevalStar] at hle
    have hterm_nn : ∀ r : Fin L,
        0 ≤ productWeight μ r *
          (momentReformObj d L p (scaledSingleProductMomentGen μ r) - polyMinValue D p) :=
      fun r ↦ by
        by_cases hr : productWeight μ r = 0
        · rw [hr, zero_mul]
        · exact mul_nonneg (productWeight_nonneg_of_isMomentReformFeasible hμ r)
            (sub_nonneg.mpr (polyMinValue_le_momentReformObj hp
              (isMomentReformFeasible_scaledSingleProductMomentGen hD hL_pos hμ hr)))
    have hsum_zero : ∑ r : Fin L, productWeight μ r *
        (momentReformObj d L p (scaledSingleProductMomentGen μ r) - polyMinValue D p) = 0 := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_wt, one_mul,
        ← momentReformObj_eq_sum_productWeight_mul_scaledGen hD hL_pos hp hμ, hμ_val, sub_self]
    have hl_zero := (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ hterm_nn r).mp
      hsum_zero l (Finset.mem_univ l)
    have hval_l : momentReformObj d L p (scaledSingleProductMomentGen μ l) = polyMinValue D p :=
      sub_eq_zero.mp ((mul_eq_zero.mp hl_zero).resolve_left hl)
    have hmin_l : IsMinOn (momentReformObj d L p) {ν | IsMomentReformFeasible D d L ν}
        (scaledSingleProductMomentGen μ l) :=
      isMinOn_iff.mpr fun ν hν ↦
        hval_l.trans_le (polyMinValue_le_momentReformObj hp hν)
    exact hmin_l.isLocalMinOn
  · have hμ_val : momentReformObj d L p μ = polyMinValue D p := by
      rw [momentReformObj_eq_sum_productWeight_mul_scaledGen hD hL_pos hp hμ]
      have hterm : ∀ l : Fin L,
          productWeight μ l * momentReformObj d L p (scaledSingleProductMomentGen μ l) =
            productWeight μ l * polyMinValue D p := fun l ↦ by
        by_cases hl : productWeight μ l = 0
        · rw [hl, zero_mul, zero_mul]
        · have hfeas_l := isMomentReformFeasible_scaledSingleProductMomentGen hD hL_pos hμ hl
          have hslot_l : ∃ l₀ : Fin L, ∀ r ≠ l₀, scaledSingleProductMomentGen μ l r = 0 := by
            refine ⟨⟨0, hL_pos⟩, fun r hr ↦ ?_⟩
            ext i k
            have hrval : r.1 ≠ 0 := fun hv ↦ hr (Fin.ext hv)
            simp [scaledSingleProductMomentGen_apply, hrval]
          have hval_l :=
            (isMinOn_of_isLocalMinOn_singleSlot hD hL hp hfeas_l hslot_l (hall l hl)).1
          rw [hval_l]
      rw [Finset.sum_congr rfl fun l _ ↦ hterm l, ← Finset.sum_mul, hsum_wt, one_mul]
    exact isMinOn_iff.mpr fun ν hν ↦
      hμ_val.trans_le (polyMinValue_le_momentReformObj hp hν)

/-- Global optimality characterization for the two-product moment reformulation (`L = 2`): in
positive dimension `0 < D` with `p.totalDegree ≤ d`, a feasible parameter
`μ : Fin 2 → Fin D → Fin (2 * d + 1) → ℝ` globally minimizes `momentReformObj d 2 p` over
`{ν | IsMomentReformFeasible D d 2 ν}` if and only if for every `l : Fin 2` with
`productWeight μ l ≠ 0`, `scaledSingleProductMoment μ l` is a local minimizer on
`{ν | IsMomentReformFeasible D d 2 ν}`. -/
theorem isMinOn_momentReformFeasible_two_iff {D d : ℕ} (hD : 0 < D)
    {p : MvPolynomial (Fin D) ℝ} (hp : p.totalDegree ≤ d)
    {μ : Fin 2 → Fin D → Fin (2 * d + 1) → ℝ} (hμ : IsMomentReformFeasible D d 2 μ) :
    IsMinOn (momentReformObj d 2 p) {ν | IsMomentReformFeasible D d 2 ν} μ ↔
      ∀ l : Fin 2, productWeight μ l ≠ 0 →
        IsLocalMinOn (momentReformObj d 2 p) {ν | IsMomentReformFeasible D d 2 ν}
          (scaledSingleProductMoment μ l) := by
  simpa only [scaledSingleProductMomentGen_two_eq] using
    isMinOn_momentReformFeasible_iff_forall_localMin hD (le_refl 2) hp hμ

private lemma measureProductWeight_eq_productWeight {D d L : ℕ}
    {μ : Fin L → Fin D → Fin (2 * d + 1) → ℝ} (hμ : IsMomentReformFeasible D d L μ)
    {m : Fin L → Fin D → Measure ℝ}
    (hm_Icc : ∀ l i, m l i (Set.Icc (-1 : ℝ) 1) = ENNReal.ofReal (μ l i 0)) (l : Fin L) :
    measureProductWeight m l = productWeight μ l := by
  obtain ⟨hpsd, _⟩ := isMomentReformFeasible_iff.mp hμ
  rw [measureProductWeight_def, productWeight_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Measure.real, hm_Icc l i,
    ENNReal.toReal_ofReal (moment_zero_nonneg_of_posSemidef_momentMatrixOneD (hpsd l i).1)]

private lemma momentMapζ_scaledProductMeasure_eq {D d : ℕ} (hD : 0 < D)
    {μ : Fin 2 → Fin D → Fin (2 * d + 1) → ℝ} (hμ : IsMomentReformFeasible D d 2 μ)
    {m : Fin 2 → Fin D → Measure ℝ}
    (hm_unit : ∀ l i, IsUnitIntervalMeasure (m l i))
    (hm_Icc : ∀ l i, m l i (Set.Icc (-1 : ℝ) 1) = ENNReal.ofReal (μ l i 0))
    (hm_mom : ∀ l i (k : Fin (2 * d + 1)), ∫ t in Set.Icc (-1 : ℝ) 1, t ^ k.1 ∂(m l i) = μ l i k)
    (l : Fin 2) :
    momentMapζ d (scaledProductMeasure m l) =
      prodMomentMap d (scaledSingleProductMoment μ l) := by
  have hfin : ∀ i, IsFiniteMeasure (m l i) := fun i ↦ (hm_unit l i).1
  have hwt : measureProductWeight m l = productWeight μ l :=
    measureProductWeight_eq_productWeight hμ hm_Icc l
  have hinv_nn : 0 ≤ (productWeight μ l)⁻¹ :=
    inv_nonneg.mpr (productWeight_nonneg_of_isMomentReformFeasible hμ l)
  ext α
  rw [momentMapζ_apply, scaledProductMeasure_def, hwt, Measure.restrict_smul,
    restrict_hypercube_measure_pi_eq (hm_unit l), integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_ofReal hinv_nn,
    MeasureTheory.integral_fintype_prod_eq_prod (fun i t ↦ t ^ α.1 i),
    prodMomentMap_apply, ← scaledSingleProductMomentGen_two_eq, Fin.sum_univ_two]
  have h1 : (∏ i : Fin D,
      scaledSingleProductMomentGen μ l 1 i
        ⟨α.1 i, by have := (Finsupp.le_degree i α.1).trans α.2; omega⟩) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ ⟨0, hD⟩) (by simp [scaledSingleProductMomentGen_apply])
  have h0 : (∏ i : Fin D,
      scaledSingleProductMomentGen μ l 0 i
        ⟨α.1 i, by have := (Finsupp.le_degree i α.1).trans α.2; omega⟩) =
      (productWeight μ l)⁻¹ *
        ∏ i : Fin D, μ l i ⟨α.1 i, by have := (Finsupp.le_degree i α.1).trans α.2; omega⟩ := by
    rw [← prod_real_scaled_first_coord hD]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [scaledSingleProductMomentGen_apply, Fin.val_zero, ↓reduceIte]
    split_ifs <;> rfl
  rw [h0, h1, add_zero]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← (hm_unit l i).restrict_Icc_eq]
  exact hm_mom l i ⟨α.1 i, by have := (Finsupp.le_degree i α.1).trans α.2; omega⟩

/-- Single-slot local-to-global optimality on the moment image set `momentImageSet D d 2`
(`\mathcal{F}_2`), proved directly via total-variation pullback along `momentMapζTV`
(`MeasureExtension`) and measure-space descent (`DescentPaths`, `\label{cor:descentmeasure}`). -/
theorem isMinOn_momentImageSet_two_iff_isLocalMinOn_of_singleSlot {D d : ℕ} (hD : 0 < D)
    {p : MvPolynomial (Fin D) ℝ} (hp : p.totalDegree ≤ d)
    {ν : Fin 2 → Fin D → Fin (2 * d + 1) → ℝ} (hν : IsMomentReformFeasible D d 2 ν)
    (hslot : ∃ l₀ : Fin 2, ∀ l ≠ l₀, ν l = 0) :
    IsMinOn (momentImageObj p) (momentImageSet D d 2) (prodMomentMap d ν) ↔
      IsLocalMinOn (momentImageObj p) (momentImageSet D d 2) (prodMomentMap d ν) := by
  refine ⟨fun hmin ↦ hmin.isLocalMinOn, fun hloc ↦ ?_⟩
  obtain ⟨l₀, hl₀⟩ := hslot
  obtain ⟨m, hm_unit, hm_Icc, _, hmem_sum, hζ_sum⟩ :=
    exists_measureMixture_of_isMomentReformFeasible hν
  have hfin : ∀ l i, IsFiniteMeasure (m l i) := fun l i ↦ (hm_unit l i).1
  have hwt_sum : ∑ l : Fin 2, productWeight ν l = 1 := by
    simp_rw [productWeight_def]
    exact (isMomentReformFeasible_iff.mp hν).2
  have hwt_l₀ : productWeight ν l₀ = 1 := by
    rw [← hwt_sum, Finset.sum_eq_single l₀]
    · intro l _ hl
      rw [productWeight_def]
      exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hD⟩) (by simp [hl₀ l hl])
    · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ l₀))
  have hm_wt_l₀ : measureProductWeight m l₀ = 1 :=
    (measureProductWeight_eq_productWeight hν hm_Icc l₀).trans hwt_l₀
  have hsum_eq_scaled : (∑ l : Fin 2, Measure.pi (m l)) = scaledProductMeasure m l₀ := by
    rw [Finset.sum_eq_single l₀]
    · rw [scaledProductMeasure_def, hm_wt_l₀, inv_one, ENNReal.ofReal_one, one_smul]
    · intro l _ hl
      ext s _
      refine measure_mono_null (Set.subset_univ s) ?_
      rw [Measure.pi_univ]
      refine Finset.prod_eq_zero (Finset.mem_univ ⟨0, hD⟩) ?_
      rw [(hm_unit l ⟨0, hD⟩).measure_univ_eq, hm_Icc l ⟨0, hD⟩, hl₀ l hl, Pi.zero_apply,
        Pi.zero_apply, ENNReal.ofReal_zero]
    · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ l₀))
  have hy : prodMomentMap d ν ∈ momentImageSet D d 2 := mem_momentImageSet_iff.mpr ⟨ν, hν, rfl⟩
  let hmix : IsProductMeasureMixture D 2 (∑ l : Fin 2, Measure.pi (m l)) :=
    mem_measureMixtureSet_iff.mp hmem_sum
  have hη_mem : hmix.toTVFiniteMeasure ∈ measureMixtureTVSet D 2 := by
    rw [mem_measureMixtureTVSet_iff, hmix.toTVFiniteMeasure_measure]
    exact hmem_sum
  have hη_eq : momentMapζTV d hmix.toTVFiniteMeasure = prodMomentMap d ν := by
    rw [momentMapζTV_def, hmix.toTVFiniteMeasure_measure]
    exact hζ_sum
  have hloc_tvSet :=
    (isLocalMinOn_measureMixtureTVSet_of_isLocalMinOn_momentImageSet hp hy hloc).2
      hmix.toTVFiniteMeasure hη_mem hη_eq
  have htv_loc : IsTVLocalMinOn (measurePolyObj p) (measureMixtureSet D 2)
      (scaledProductMeasure m l₀) := by
    rw [← hsum_eq_scaled]
    exact (isTVLocalMinOn_measureMixtureSet_iff_isLocalMinOn_measureMixtureTVSet hmem_sum).mpr
      hloc_tvSet
  have hmin_meas : IsMinOn (measurePolyObj p) (measureMixtureSet D 2)
      (∑ l : Fin 2, Measure.pi (m l)) := by
    rw [hsum_eq_scaled]
    exact (isMinOn_of_isTVLocalMinOn_scaledProductMeasure hD p (hm_unit l₀)
      (by rw [hm_wt_l₀]; exact one_ne_zero)).mp htv_loc
  rw [← hζ_sum]
  exact (isMinOn_measureMixtureSet_iff_isMinOn_momentImageSet hp hmem_sum).mp hmin_meas

/-- Moment-image counterpart of `isMinOn_momentReformFeasible_two_iff` (`\label{thm:globalmin}` on
`\mathcal{F}_2`): in positive dimension `0 < D` with `p.totalDegree ≤ d`, for any feasible
`μ : Fin 2 → Fin D → Fin (2 * d + 1) → ℝ`, `prodMomentMap d μ` globally minimizes `momentImageObj p`
on `momentImageSet D d 2` if and only if for every `l : Fin 2` with `productWeight μ l ≠ 0`,
`prodMomentMap d (scaledSingleProductMoment μ l)` is a local minimizer of `momentImageObj p` on
`momentImageSet D d 2`. -/
theorem isMinOn_momentImageSet_two_iff_forall_isLocalMinOn {D d : ℕ} (hD : 0 < D)
    {p : MvPolynomial (Fin D) ℝ} (hp : p.totalDegree ≤ d)
    {μ : Fin 2 → Fin D → Fin (2 * d + 1) → ℝ} (hμ : IsMomentReformFeasible D d 2 μ) :
    IsMinOn (momentImageObj p) (momentImageSet D d 2) (prodMomentMap d μ) ↔
      ∀ l : Fin 2, productWeight μ l ≠ 0 →
        IsLocalMinOn (momentImageObj p) (momentImageSet D d 2)
          (prodMomentMap d (scaledSingleProductMoment μ l)) := by
  obtain ⟨m, hm_unit, hm_Icc, hm_mom, hmem_sum, hζ_sum⟩ :=
    exists_measureMixture_of_isMomentReformFeasible hμ
  rw [← hζ_sum, ← isMinOn_measureMixtureSet_iff_isMinOn_momentImageSet hp hmem_sum,
    isMinOn_measureMixtureSet_two_iff_forall_isTVLocalMinOn hD p hm_unit hmem_sum]
  refine ⟨fun hall l hl ↦ ?_, fun hall l hl_meas ↦ ?_⟩
  · have hl_meas : measureProductWeight m l ≠ 0 := by
      rwa [measureProductWeight_eq_productWeight hμ hm_Icc l]
    have hmin_l :=
      (isMinOn_of_isTVLocalMinOn_scaledProductMeasure hD p (hm_unit l) hl_meas).mp
        (hall l hl_meas)
    have hmem_l := scaledProductMeasure_mem_measureMixtureSet hD (by decide) (hm_unit l) hl_meas
    have hmin_img := (isMinOn_measureMixtureSet_iff_isMinOn_momentImageSet hp hmem_l).mp hmin_l
    rw [momentMapζ_scaledProductMeasure_eq hD hμ hm_unit hm_Icc hm_mom l] at hmin_img
    exact hmin_img.isLocalMinOn
  · have hl : productWeight μ l ≠ 0 := by
      rwa [← measureProductWeight_eq_productWeight hμ hm_Icc l]
    have hfeas_l : IsMomentReformFeasible D d 2 (scaledSingleProductMoment μ l) := by
      rw [← scaledSingleProductMomentGen_two_eq]
      exact isMomentReformFeasible_scaledSingleProductMomentGen hD (by decide) hμ hl
    have hslot_l : ∃ l₀ : Fin 2, ∀ r ≠ l₀, scaledSingleProductMoment μ l r = 0 := by
      refine ⟨0, fun r hr ↦ ?_⟩
      ext i k
      rw [← scaledSingleProductMomentGen_two_eq]
      have hrval : r.1 ≠ 0 := fun hv ↦ hr (Fin.ext hv)
      simp [scaledSingleProductMomentGen_apply, hrval]
    have hmin_img :=
      (isMinOn_momentImageSet_two_iff_isLocalMinOn_of_singleSlot hD hp hfeas_l hslot_l).mpr
        (hall l hl)
    have hmem_l := scaledProductMeasure_mem_measureMixtureSet hD (by decide) (hm_unit l) hl_meas
    rw [← momentMapζ_scaledProductMeasure_eq hD hμ hm_unit hm_Icc hm_mom l] at hmin_img
    exact IsTVLocalMinOn.of_isMinOn hmem_l
      ((isMinOn_measureMixtureSet_iff_isMinOn_momentImageSet hp hmem_l).mpr hmin_img)

private lemma not_isLocalMinOn_half_dirac_zero_one :
    let p : MvPolynomial (Fin 1) ℝ := (MvPolynomial.X 0) ^ 2
    let μ : Fin 2 → Fin 1 → Fin (2 * 2 + 1) → ℝ := fun l _ ↦
      if l = 0 then (1 / 2 : ℝ) • diracMomentVec 2 0 else (1 / 2 : ℝ) • diracMomentVec 2 1
    p.totalDegree ≤ 2 → momentReformObj 2 2 p μ = 1 / 2 →
      ¬ IsLocalMinOn (momentReformObj 2 2 p) {ν | IsMomentReformFeasible 1 2 2 ν} μ := by
  intro p μ hp_deg hobj_μ hloc
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, zero_le_one⟩
  have h1_mem : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  let γ : ℝ → Fin 2 → Fin 1 → Fin (2 * 2 + 1) → ℝ := fun t l _ ↦
    if l = 0 then ((1 + t) / 2 : ℝ) • diracMomentVec 2 0
    else ((1 - t) / 2 : ℝ) • diracMomentVec 2 1
  have hγ0 : γ 0 = μ := by
    ext l i k; fin_cases l <;> simp [γ, μ]
  have hγ_cont : Continuous γ := by
    refine continuous_pi fun l ↦ continuous_pi fun i ↦ continuous_pi fun k ↦ ?_
    by_cases hl : l = 0
    · have hrew : (fun t ↦ γ t l i k) = fun t ↦ ((1 + t) / 2) * diracMomentVec 2 0 k := by
        ext t; dsimp only [γ]; rw [ite_eq_left hl]; rfl
      rw [hrew]; fun_prop
    · have hrew : (fun t ↦ γ t l i k) = fun t ↦ ((1 - t) / 2) * diracMomentVec 2 1 k := by
        ext t; dsimp only [γ]; rw [ite_eq_right hl]; rfl
      rw [hrew]; fun_prop
  have hγ_feas : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsMomentReformFeasible 1 2 2 (γ t) := fun t ht ↦ by
    refine isMomentReformFeasible_iff.mpr ⟨fun l _ ↦ ?_, ?_⟩
    · by_cases hl : l = 0
      · dsimp only [γ]; rw [ite_eq_left hl, momentMatrixOneD_smul, localizingMatrixBoxOneD_smul]
        have hnn : 0 ≤ (1 + t) / 2 := by linarith [ht.1]
        exact ⟨(posSemidef_momentMatrixOneD_diracMomentVec 2 0).smul hnn,
          (posSemidef_localizingMatrixBoxOneD_diracMomentVec 2 h0_mem).smul hnn⟩
      · dsimp only [γ]; rw [ite_eq_right hl, momentMatrixOneD_smul, localizingMatrixBoxOneD_smul]
        have hnn : 0 ≤ (1 - t) / 2 := by linarith [ht.2]
        exact ⟨(posSemidef_momentMatrixOneD_diracMomentVec 2 1).smul hnn,
          (posSemidef_localizingMatrixBoxOneD_diracMomentVec 2 h1_mem).smul hnn⟩
    · simp only [γ, Fin.sum_univ_two, ↓reduceIte, one_ne_zero, Fin.prod_univ_one,
        Pi.smul_apply, smul_eq_mul, diracMomentVec_zero_idx, mul_one]
      ring
  have hγ_obj : ∀ t ∈ Set.Ioo (0 : ℝ) 1, momentReformObj 2 2 p (γ t) = (1 - t) / 2 :=
    fun t ht ↦ by
      have hfeas_t := hγ_feas t ⟨ht.1.le, ht.2.le⟩
      have hwt_t0 : productWeight (γ t) 0 = (1 + t) / 2 := by simp [γ]
      have hwt_t1 : productWeight (γ t) 1 = (1 - t) / 2 := by simp [γ]
      have h1t_add_ne : 1 + t ≠ 0 := by linarith [ht.1]
      have h1t_sub_ne : 1 - t ≠ 0 := by linarith [ht.2]
      have hs0 : scaledSingleProductMoment (γ t) 0 = diracProductMoment 2 0 (0 : Fin 1 → ℝ) := by
        ext r i k; have hi : i = 0 := Subsingleton.elim i 0; subst hi
        by_cases hr : r = 0
        · subst hr
          rw [scaledSingleProductMoment_zero_apply, diracProductMoment_apply, hwt_t0]
          dsimp only [γ]
          rw [ite_eq_left (Fin.val_zero 1), ite_eq_left rfl, ite_eq_left rfl, Pi.smul_apply,
            Pi.smul_apply, smul_eq_mul, smul_eq_mul, Pi.zero_apply]
          field_simp [h1t_add_ne]
        · have hr1 : r = 1 := by fin_cases r <;> tauto
          subst hr1; simp [diracProductMoment_apply]
      have hs1 : scaledSingleProductMoment (γ t) 1 =
          diracProductMoment 2 0 (fun _ : Fin 1 ↦ (1 : ℝ)) := by
        ext r i k; have hi : i = 0 := Subsingleton.elim i 0; subst hi
        by_cases hr : r = 0
        · subst hr
          rw [scaledSingleProductMoment_zero_apply, diracProductMoment_apply, hwt_t1]
          dsimp only [γ]
          rw [ite_eq_left (Fin.val_zero 1), ite_eq_right one_ne_zero, ite_eq_left rfl,
            Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
          field_simp [h1t_sub_ne]
        · have hr1 : r = 1 := by fin_cases r <;> tauto
          subst hr1; simp [diracProductMoment_apply]
      rw [momentReformObj_eq_sum_productWeight_mul_scaled Nat.one_pos hp_deg hfeas_t,
        Fin.sum_univ_two, hwt_t0, hwt_t1, hs0, hs1,
        momentReformObj_diracProductMoment Nat.one_pos 0 hp_deg,
        momentReformObj_diracProductMoment Nat.one_pos 0 hp_deg]
      simp [p]
  obtain ⟨U, hU_open, hμ_mem_U, hU_sub⟩ := mem_nhdsWithin.mp hloc
  have hpre : γ ⁻¹' U ∈ nhds (0 : ℝ) := by
    refine hγ_cont.continuousAt.preimage_mem_nhds ?_
    rw [hγ0]; exact hU_open.mem_nhds hμ_mem_U
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hpre
  let t : ℝ := min (1 / 2) (δ / 2)
  have ht_pos : 0 < t := lt_min (by positivity) (by linarith)
  have ht_lt1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have ht_ball : t ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact (min_le_right _ _).trans_lt (by linarith)
  have hle : momentReformObj 2 2 p μ ≤ momentReformObj 2 2 p (γ t) :=
    hU_sub ⟨hball ht_ball, hγ_feas t ⟨ht_pos.le, ht_lt1.le⟩⟩
  rw [hobj_μ, hγ_obj t ⟨ht_pos, ht_lt1⟩] at hle
  linarith

/-- Counterexample showing that replacing universal quantification `∀ l : Fin 2` by existential
quantification `∃ l : Fin 2` in `isMinOn_momentReformFeasible_two_iff` fails: on `D = 1`, `d = 2`,
`p = X_0^2`, with `μ 0 0 = (1 / 2) • diracMomentVec 2 0` and
`μ 1 0 = (1 / 2) • diracMomentVec 2 1`, `μ` is feasible and `productWeight μ 0 = 1 / 2 ≠ 0` with
`scaledSingleProductMoment μ 0` globally (hence locally) optimal, yet `μ` is neither globally
optimal nor locally optimal on `{ν | IsMomentReformFeasible 1 2 2 ν}`. -/
theorem counterexample_thm_globalmin_exists :
    let p : MvPolynomial (Fin 1) ℝ := (MvPolynomial.X 0) ^ 2
    let μ : Fin 2 → Fin 1 → Fin (2 * 2 + 1) → ℝ := fun l _ ↦
      if l = 0 then (1 / 2 : ℝ) • diracMomentVec 2 0 else (1 / 2 : ℝ) • diracMomentVec 2 1
    p.totalDegree ≤ 2 ∧
      IsMomentReformFeasible 1 2 2 μ ∧
      productWeight μ 0 = 1 / 2 ∧
      productWeight μ 0 ≠ 0 ∧
      IsMinOn (momentReformObj 2 2 p) {ν | IsMomentReformFeasible 1 2 2 ν}
        (scaledSingleProductMoment μ 0) ∧
      IsLocalMinOn (momentReformObj 2 2 p) {ν | IsMomentReformFeasible 1 2 2 ν}
        (scaledSingleProductMoment μ 0) ∧
      momentReformObj 2 2 p μ = 1 / 2 ∧
      ¬ IsMinOn (momentReformObj 2 2 p) {ν | IsMomentReformFeasible 1 2 2 ν} μ ∧
      ¬ IsLocalMinOn (momentReformObj 2 2 p) {ν | IsMomentReformFeasible 1 2 2 ν} μ := by
  intro p μ
  have hp_deg : p.totalDegree ≤ 2 := by
    refine (MvPolynomial.totalDegree_pow _ 2).trans ?_
    have hX : (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ).totalDegree ≤ 1 := by
      simp [MvPolynomial.X]
    omega
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, zero_le_one⟩
  have h1_mem : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have hμ_feas : IsMomentReformFeasible 1 2 2 μ := by
    refine isMomentReformFeasible_iff.mpr ⟨fun l _ ↦ ?_, ?_⟩
    · by_cases hl : l = 0
      · dsimp only [μ]; rw [ite_eq_left hl, momentMatrixOneD_smul, localizingMatrixBoxOneD_smul]
        exact ⟨(posSemidef_momentMatrixOneD_diracMomentVec 2 0).smul (by positivity),
          (posSemidef_localizingMatrixBoxOneD_diracMomentVec 2 h0_mem).smul (by positivity)⟩
      · dsimp only [μ]; rw [ite_eq_right hl, momentMatrixOneD_smul, localizingMatrixBoxOneD_smul]
        exact ⟨(posSemidef_momentMatrixOneD_diracMomentVec 2 1).smul (by positivity),
          (posSemidef_localizingMatrixBoxOneD_diracMomentVec 2 h1_mem).smul (by positivity)⟩
    · simp only [μ, Fin.sum_univ_two, ↓reduceIte, one_ne_zero, Fin.prod_univ_one,
        Pi.smul_apply, smul_eq_mul, diracMomentVec_zero_idx, mul_one]
      norm_num
  have hwt0 : productWeight μ 0 = 1 / 2 := by simp [μ]
  have hwt1 : productWeight μ 1 = 1 / 2 := by simp [μ]
  have hwt0_ne : productWeight μ 0 ≠ 0 := by rw [hwt0]; norm_num
  have hscaled0 : scaledSingleProductMoment μ 0 = diracProductMoment 2 0 (0 : Fin 1 → ℝ) := by
    ext r i k
    fin_cases r <;> fin_cases i
    · simp [μ, diracProductMoment_apply]
    · simp [diracProductMoment_apply]
  have hscaled1 : scaledSingleProductMoment μ 1 =
      diracProductMoment 2 0 (fun _ : Fin 1 ↦ (1 : ℝ)) := by
    ext r i k
    fin_cases r <;> fin_cases i
    · simp [μ, diracProductMoment_apply]
    · simp [diracProductMoment_apply]
  have hp_min : polyMinValue 1 p = 0 := by
    refine le_antisymm ?_ (le_polyMinValue_iff.mpr fun x _ ↦ by
      simp only [p, map_pow, MvPolynomial.eval_X]; positivity)
    simpa [p] using polyMinValue_le_eval p (zero_mem_hypercube 1)
  have hmin0 : IsMinOn (momentReformObj 2 2 p) {ν | IsMomentReformFeasible 1 2 2 ν}
      (scaledSingleProductMoment μ 0) := by
    refine isMinOn_iff.mpr fun ν hν ↦ ?_
    rw [hscaled0, momentReformObj_diracProductMoment Nat.one_pos 0 hp_deg]
    have heval0 : MvPolynomial.eval (0 : Fin 1 → ℝ) p = polyMinValue 1 p := by
      rw [hp_min]; simp [p]
    rw [heval0]
    exact polyMinValue_le_momentReformObj hp_deg hν
  have hobj_μ : momentReformObj 2 2 p μ = 1 / 2 := by
    rw [momentReformObj_eq_sum_productWeight_mul_scaled Nat.one_pos hp_deg hμ_feas,
      Fin.sum_univ_two, hwt0, hwt1, hscaled0, hscaled1,
      momentReformObj_diracProductMoment Nat.one_pos 0 hp_deg,
      momentReformObj_diracProductMoment Nat.one_pos 0 hp_deg]
    simp only [p, map_pow, MvPolynomial.eval_X, Pi.zero_apply]
    norm_num
  have hnotMin_μ : ¬ IsMinOn (momentReformObj 2 2 p) {ν | IsMomentReformFeasible 1 2 2 ν} μ := by
    intro hmin
    have hle := isMinOn_iff.mp hmin (diracProductMoment 2 0 (0 : Fin 1 → ℝ))
      (isMomentReformFeasible_diracProductMoment Nat.one_pos 0 (zero_mem_hypercube 1))
    change momentReformObj 2 2 p μ ≤ momentReformObj 2 2 p (diracProductMoment 2 0 0) at hle
    rw [hobj_μ, momentReformObj_diracProductMoment Nat.one_pos 0 hp_deg] at hle
    have heval0 : MvPolynomial.eval (0 : Fin 1 → ℝ) p = 0 := by simp [p]
    linarith
  exact ⟨hp_deg, hμ_feas, hwt0, hwt0_ne, hmin0, hmin0.isLocalMinOn, hobj_μ, hnotMin_μ,
    not_isLocalMinOn_half_dirac_zero_one hp_deg hobj_μ⟩

end MomentReformOptimality

/-! ### 2. Benchmark joint non-vacuity witnesses on `exampleOnePoly` and `exampleTwoPoly` -/

section BenchmarkWitness

/-- Joint intended-domain witness connecting `isMinOn_momentReformFeasible_two_iff`,
`isMinOn_momentImageSet_two_iff_forall_isLocalMinOn`, and `isMinOn_of_isLocalMinOn_singleSlot` to
the non-convex Chebyshev benchmark family `exampleOnePoly D` (`d = 8 * D`, `L = 2`) for every
dimension `D ≥ 1`: the origin Dirac moment tuple `μ^* = diracProductMoment (8 * D) 0 0` is
feasible, achieves the global minimum value `-2`, and has every nonzero-weight scaled component
locally optimal on both parameter space and `momentImageSet D (8 * D) 2`, whereas the corner Dirac
moment tuple at `(1, ..., 1)` (`momentReformObj = 0`) is not a local minimum. -/
theorem exampleOne_momentReform_globalMin_witness {D : ℕ} (hD : 1 ≤ D) :
    let d : ℕ := 8 * D
    let μStar : Fin 2 → Fin D → Fin (2 * d + 1) → ℝ := diracProductMoment d 0 0
    let μOne : Fin 2 → Fin D → Fin (2 * d + 1) → ℝ := diracProductMoment d 0 (fun _ ↦ 1)
    (exampleOnePoly D).totalDegree ≤ d ∧
      IsMomentReformFeasible D d 2 μStar ∧
      momentReformObj d 2 (exampleOnePoly D) μStar = -2 ∧
      IsMinOn (momentReformObj d 2 (exampleOnePoly D))
        {ν | IsMomentReformFeasible D d 2 ν} μStar ∧
      (∀ l : Fin 2, productWeight μStar l ≠ 0 →
        IsLocalMinOn (momentReformObj d 2 (exampleOnePoly D))
          {ν | IsMomentReformFeasible D d 2 ν} (scaledSingleProductMoment μStar l)) ∧
      (∀ l : Fin 2, productWeight μStar l ≠ 0 →
        IsLocalMinOn (momentImageObj (exampleOnePoly D)) (momentImageSet D d 2)
          (prodMomentMap d (scaledSingleProductMoment μStar l))) ∧
      IsMomentReformFeasible D d 2 μOne ∧
      momentReformObj d 2 (exampleOnePoly D) μOne = 0 ∧
      ¬ IsLocalMinOn (momentReformObj d 2 (exampleOnePoly D))
        {ν | IsMomentReformFeasible D d 2 ν} μOne := by
  intro d μStar μOne
  have hD_pos : 0 < D := by omega
  have hp_deg : (exampleOnePoly D).totalDegree ≤ d := totalDegree_exampleOnePoly_le D
  have hμStar_feas : IsMomentReformFeasible D d 2 μStar :=
    isMomentReformFeasible_diracProductMoment hD_pos 0 (zero_mem_hypercube D)
  have hpolyMin : polyMinValue D (exampleOnePoly D) = -2 := polyMinValue_exampleOnePoly hD
  have hobj_μStar : momentReformObj d 2 (exampleOnePoly D) μStar = -2 := by
    rw [momentReformObj_diracProductMoment hD_pos 0 hp_deg 0]
    exact eval_exampleOnePoly_zero hD
  have hmin_μStar :
      IsMinOn (momentReformObj d 2 (exampleOnePoly D))
        {ν | IsMomentReformFeasible D d 2 ν} μStar :=
    isMinOn_iff.mpr fun ν hν ↦ by
      rw [hobj_μStar, ← hpolyMin]
      exact polyMinValue_le_momentReformObj hp_deg hν
  have hall_loc :
      ∀ l : Fin 2, productWeight μStar l ≠ 0 →
        IsLocalMinOn (momentReformObj d 2 (exampleOnePoly D))
          {ν | IsMomentReformFeasible D d 2 ν} (scaledSingleProductMoment μStar l) :=
    (isMinOn_momentReformFeasible_two_iff hD_pos hp_deg hμStar_feas).mp hmin_μStar
  have hmin_img :
      IsMinOn (momentImageObj (exampleOnePoly D)) (momentImageSet D d 2)
        (prodMomentMap d μStar) := by
    rw [isMinOn_momentImageSet_iff_eq_polyMinValue hD_pos (by decide) hp_deg
      (mem_momentImageSet_iff.mpr ⟨μStar, hμStar_feas, rfl⟩),
      momentImageObj_prodMomentMap_eq hp_deg μStar, hobj_μStar, hpolyMin]
  have hall_loc_img :=
    (isMinOn_momentImageSet_two_iff_forall_isLocalMinOn hD_pos hp_deg hμStar_feas).mp hmin_img
  have hone_hc : (fun _ : Fin D ↦ (1 : ℝ)) ∈ hypercube D :=
    mem_hypercube_iff.mpr fun _ ↦ ⟨by norm_num, le_rfl⟩
  have hμOne_feas : IsMomentReformFeasible D d 2 μOne :=
    isMomentReformFeasible_diracProductMoment hD_pos 0 hone_hc
  have hobj_μOne : momentReformObj d 2 (exampleOnePoly D) μOne = 0 := by
    rw [momentReformObj_diracProductMoment hD_pos 0 hp_deg (fun _ ↦ 1),
      eval_exampleOnePoly_eq_cos_arccos D hone_hc]
    have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
    simp only [one_pow, mul_one, Real.arccos_one]
    norm_num
    field_simp [hD_ne]
    ring
  have hnotLoc_μOne :
      ¬ IsLocalMinOn (momentReformObj d 2 (exampleOnePoly D))
        {ν | IsMomentReformFeasible D d 2 ν} μOne := by
    intro hloc
    have hslot : ∃ l₀ : Fin 2, ∀ l ≠ l₀, μOne l = 0 :=
      ⟨0, fun l hl ↦ by ext i k; simp [μOne, diracProductMoment_apply, hl]⟩
    have heq := (isMinOn_of_isLocalMinOn_singleSlot hD_pos (le_refl 2) hp_deg hμOne_feas
      hslot hloc).1
    rw [hobj_μOne, hpolyMin] at heq
    norm_num at heq
  exact ⟨hp_deg, hμStar_feas, hobj_μStar, hmin_μStar, hall_loc, hall_loc_img, hμOne_feas,
    hobj_μOne, hnotLoc_μOne⟩

/-- Joint intended-domain witness connecting `isMinOn_momentReformFeasible_two_iff` and
`isMinOn_of_isLocalMinOn_singleSlot` to the non-convex quartic benchmark family
`exampleTwoPoly D` (`d = 4`, `L = 2`) for every dimension `D ≥ 1`: the diagonal Dirac
moment tuple `μ^* = diracProductMoment 4 0 (fun _ ↦ exampleTwoMinCoord)` is feasible, achieves the
global minimum value `exampleTwoMinVal`, and has every nonzero-weight scaled component locally
optimal, whereas the feasible Dirac moment tuple at the origin (`momentReformObj = 1`) is not a
local minimum. -/
theorem exampleTwo_momentReform_globalMin_witness {D : ℕ} (hD : 1 ≤ D) :
    let xStar : Fin D → ℝ := fun _ ↦ exampleTwoMinCoord
    let μStar : Fin 2 → Fin D → Fin (2 * 4 + 1) → ℝ := diracProductMoment 4 0 xStar
    let μZero : Fin 2 → Fin D → Fin (2 * 4 + 1) → ℝ := diracProductMoment 4 0 0
    (exampleTwoPoly D).totalDegree ≤ 4 ∧
      IsMomentReformFeasible D 4 2 μStar ∧
      momentReformObj 4 2 (exampleTwoPoly D) μStar = exampleTwoMinVal ∧
      IsMinOn (momentReformObj 4 2 (exampleTwoPoly D))
        {ν | IsMomentReformFeasible D 4 2 ν} μStar ∧
      productWeight μStar 0 = 1 ∧
      (∀ l : Fin 2, productWeight μStar l ≠ 0 →
        IsLocalMinOn (momentReformObj 4 2 (exampleTwoPoly D))
          {ν | IsMomentReformFeasible D 4 2 ν} (scaledSingleProductMoment μStar l)) ∧
      IsMomentReformFeasible D 4 2 μZero ∧
      momentReformObj 4 2 (exampleTwoPoly D) μZero = 1 ∧
      ¬ IsLocalMinOn (momentReformObj 4 2 (exampleTwoPoly D))
        {ν | IsMomentReformFeasible D 4 2 ν} μZero := by
  intro xStar μStar μZero
  have hD_pos : 0 < D := by omega
  have hp_deg : (exampleTwoPoly D).totalDegree ≤ 4 := totalDegree_exampleTwoPoly_le D
  have hxStar : xStar ∈ hypercube D := mem_hypercube_iff.mpr fun _ ↦ exampleTwoMinCoord_mem_Icc
  have hμStar_feas : IsMomentReformFeasible D 4 2 μStar :=
    isMomentReformFeasible_diracProductMoment hD_pos 0 hxStar
  have hpolyMin : polyMinValue D (exampleTwoPoly D) = exampleTwoMinVal :=
    polyMinValue_exampleTwoPoly hD
  have hobj_μStar :
      momentReformObj 4 2 (exampleTwoPoly D) μStar = exampleTwoMinVal := by
    rw [momentReformObj_diracProductMoment hD_pos 0 hp_deg xStar]
    exact eval_exampleTwoPoly_const_minCoord hD
  have hmin_μStar :
      IsMinOn (momentReformObj 4 2 (exampleTwoPoly D))
        {ν | IsMomentReformFeasible D 4 2 ν} μStar :=
    isMinOn_iff.mpr fun ν hν ↦ by
      rw [hobj_μStar, ← hpolyMin]
      exact polyMinValue_le_momentReformObj hp_deg hν
  have hwt_μStar0 : productWeight μStar 0 = 1 := by
    simp [μStar, diracProductMoment_apply]
  have hall_loc :
      ∀ l : Fin 2, productWeight μStar l ≠ 0 →
        IsLocalMinOn (momentReformObj 4 2 (exampleTwoPoly D))
          {ν | IsMomentReformFeasible D 4 2 ν} (scaledSingleProductMoment μStar l) :=
    (isMinOn_momentReformFeasible_two_iff hD_pos hp_deg hμStar_feas).mp hmin_μStar
  have hμZero_feas : IsMomentReformFeasible D 4 2 μZero :=
    isMomentReformFeasible_diracProductMoment hD_pos 0 (zero_mem_hypercube D)
  have hobj_μZero : momentReformObj 4 2 (exampleTwoPoly D) μZero = 1 := by
    rw [momentReformObj_diracProductMoment hD_pos 0 hp_deg 0, eval_exampleTwoPoly_eq]
    have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
    simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      sub_self, zero_add, Finset.sum_const_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, add_zero]
    field_simp [hD_ne]
  have hnotLoc_μZero :
      ¬ IsLocalMinOn (momentReformObj 4 2 (exampleTwoPoly D))
        {ν | IsMomentReformFeasible D 4 2 ν} μZero := by
    intro hloc
    have hslot : ∃ l₀ : Fin 2, ∀ l ≠ l₀, μZero l = 0 :=
      ⟨0, fun l hl ↦ by ext i k; simp [μZero, diracProductMoment_apply, hl]⟩
    have heq := (isMinOn_of_isLocalMinOn_singleSlot hD_pos (le_refl 2) hp_deg hμZero_feas
      hslot hloc).1
    rw [hobj_μZero, hpolyMin] at heq
    have hlt := exampleTwoMinVal_bounds.2
    linarith
  exact ⟨hp_deg, hμStar_feas, hobj_μStar, hmin_μStar, hwt_μStar0, hall_loc, hμZero_feas,
    hobj_μZero, hnotLoc_μZero⟩

end BenchmarkWitness

end Papers.arxiv_2308_16731
