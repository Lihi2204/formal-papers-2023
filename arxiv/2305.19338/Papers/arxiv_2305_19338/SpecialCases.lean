module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoud Zargar, "The union-closed sets
   conjecture for non-uniform distributions", arXiv:2305.19338,
   https://arxiv.org/abs/2305.19338v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.SupClosed
public import Papers.arxiv_2305_19338.EnlargedFamily
public import Papers.arxiv_2305_19338.Functionals
public import Papers.arxiv_2305_19338.MeasureTypes

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2305_19338.Entropies
import Papers.arxiv_2305_19338.EntropyDifference
import Papers.arxiv_2305_19338.TypeII
import Papers.arxiv_2305_19338.TypeIIIKernel

/-!
# Entropy-Reduction Bridge and Explicit `(4, 2)`, `(5, 3)` Lower Bounds

This module proves the entropy-reduction bridge from strict positivity of `F_{k,m}` on `M_φ`
(`0 < φ < θ`) to existence of an element with weighted avoidance frequency `≥ θ`, and establishes
the explicit bounds `0.469` for `(k, m) = (4, 2)` and `0.385` for `(k, m) = (5, 3)`
(`arXiv:2305.19338v1`, Section 1, lines 226–233, equations `\eqref{km42}` and `\eqref{km53}`).

## Main declarations

* `Papers.arxiv_2305_19338.exists_weightedFreq_ge_of_F_km_pos`: entropy-reduction bridge on
  intersection-closed families.
* `Papers.arxiv_2305_19338.groundEquiv_pow_ratio`: ground-set projection from arbitrary finite
  intersection-closed families to `Fin m₀`.
* `Papers.arxiv_2305_19338.F_km_4_2_pos_of_le`, `km42_fin`, `km42`: `(4, 2)` theorem and
  Maxwell–Boltzmann `1 / 2` bound `≥ 0.469`.
* `Papers.arxiv_2305_19338.F_km_5_3_pos_of_le`, `km53_fin`, `km53`: `(5, 3)` theorem and
  Maxwell–Boltzmann `3 / 5` bound `≥ 0.385`.

## Source correspondence

* Section 1 (`arXiv:2305.19338v1`, lines 226–233, 246–296): `exists_weightedFreq_ge_of_F_km_pos`,
  `\eqref{km42}` (`km42_fin`, `km42`), and `\eqref{km53}` (`km53_fin`, `km53`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_19338

section EntropyBridge

open MeasureTheory InformationTheory

private lemma mu_km_eq_dirac_zero_of_weightedFreq_zero {m₀ : ℕ}
    (ℱ' : Finset (Finset (Fin m₀))) (k' m' : Fin m₀ → ℕ) (hk' : ∀ l, 1 ≤ k' l)
    (hm' : ∀ l, 1 ≤ m' l) (hne' : ℱ'.Nonempty) (j : Fin m₀) (hz : weightedFreq ℱ' k' m' j = 0) :
    mu_km k' m' ℱ' hk' hm' hne' j = diracProb 0 ⟨le_rfl, zero_le_one⟩ := by
  classical
  let P := unifEnlarged k' m' ℱ' hk' hm' hne'
  have hmem := mu_km_mem_M_phi k' m' ℱ' hk' hm' hne' j
  rw [hz, mem_M_phi_iff, integral_mu_km k' m' ℱ' hk' hm' hne' j continuous_subtype_val] at hmem
  rw [Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ mul_nonneg measureReal_nonneg
    (condZeroProb_mul_k_mem_Icc k' m' ℱ' hk' hm' hne' j a).1] at hmem
  have hcard_pos : (0 : ℝ) < Fintype.card (EnlargedFamily k' m' ℱ') :=
    Nat.cast_pos.mpr (@Fintype.card_pos _ _ (nonempty_enlargedFamily k' m' ℱ' hk' hm' hne'))
  have hx_zero : ∀ x : EnlargedFamily k' m' ℱ',
      (k' j : ℝ) * condZeroProb k' m' ℱ' hk' hm' hne' j (prefixTuple k' m' ℱ' j x) = 0 := fun x ↦ by
    have hle := measureReal_mono (μ := (P : Measure _)) (Set.singleton_subset_iff.mpr rfl :
      ({x} : Set _) ⊆ {y | prefixTuple k' m' ℱ' j y = prefixTuple k' m' ℱ' j x})
    rw [unifEnlarged_real_singleton] at hle
    exact (mul_eq_zero.mp (hmem (prefixTuple k' m' ℱ' j x) (Finset.mem_univ _))).resolve_left
      (lt_of_lt_of_le (inv_pos.mpr hcard_pos) hle).ne'
  apply ProbabilityMeasure.toMeasure_injective
  have hf_eq : (fun x : EnlargedFamily k' m' ℱ' ↦
      (⟨(k' j : ℝ) * condZeroProb k' m' ℱ' hk' hm' hne' j (prefixTuple k' m' ℱ' j x),
        condZeroProb_mul_k_mem_Icc k' m' ℱ' hk' hm' hne' j (prefixTuple k' m' ℱ' j x)⟩ :
        Set.Icc (0 : ℝ) 1)) = fun _ ↦ ⟨0, ⟨le_rfl, zero_le_one⟩⟩ :=
    funext fun x ↦ Subtype.ext (hx_zero x)
  change (P.map _ : Measure (Set.Icc (0 : ℝ) 1)) =
    (diracProb 0 ⟨le_rfl, zero_le_one⟩ : Measure (Set.Icc (0 : ℝ) 1))
  rw [hf_eq, Measure.map_const, toMeasure_diracProb 0 ⟨le_rfl, zero_le_one⟩, measure_univ, one_smul]

/-- Entropy-reduction bridge: if `ℱ` is intersection-closed with `|ℱ| ≥ 2` and `F_{k_i, m_i} > 0`
on `M_φ` for all `i ∈ ⋃ ℱ` and `0 < φ < θ`, then some `i ∈ ⋃ ℱ` has weighted frequency `≥ θ`. -/
theorem exists_weightedFreq_ge_of_F_km_pos {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    {k m : Fin n → ℕ} (hk : ∀ l, 1 ≤ k l) (hm : ∀ l, 1 ≤ m l)
    (hinf : InfClosed (ℱ : Set (Finset (Fin n)))) (hcard : 2 ≤ ℱ.card) {θ : ℝ}
    (hF : ∀ i ∈ ℱ.biUnion id, ∀ {φ : ℝ}, 0 < φ → φ < θ → ∀ μ ∈ M_phi φ,
      0 < F_km (k i) (m i) μ) :
    ∃ i ∈ ℱ.biUnion id, θ ≤ weightedFreq ℱ k m i := by
  classical
  let U := ℱ.biUnion id; let m₀ := Fintype.card {i : Fin n // i ∈ U}
  let e : Fin m₀ ≃ {i : Fin n // i ∈ U} := (Fintype.equivFin {i : Fin n // i ∈ U}).symm
  let proj : Finset (Fin n) → Finset (Fin m₀) :=
    fun A ↦ Finset.univ.filter fun j : Fin m₀ ↦ (e j).1 ∈ A
  let ℱ' := ℱ.image proj
  let k' : Fin m₀ → ℕ := fun j ↦ k (e j).1; let m' : Fin m₀ → ℕ := fun j ↦ m (e j).1
  have hk' j := hk (e j).1; have hm' j := hm (e j).1
  have hproj_inj : Set.InjOn proj (ℱ : Set (Finset (Fin n))) := fun A hA B hB hEq ↦ by
    ext x; constructor <;> intro hx
    · simpa [proj] using (Finset.ext_iff.mp hEq
        (e.symm ⟨x, Finset.mem_biUnion.mpr ⟨A, hA, hx⟩⟩)).mp (by simp [proj, hx])
    · simpa [proj] using (Finset.ext_iff.mp hEq
        (e.symm ⟨x, Finset.mem_biUnion.mpr ⟨B, hB, hx⟩⟩)).mpr (by simp [proj, hx])
  have hcard' : 2 ≤ ℱ'.card := by rw [Finset.card_image_of_injOn hproj_inj]; exact hcard
  have hne' : ℱ'.Nonempty := Finset.card_pos.mp (by omega)
  have hinf' : InfClosed (ℱ' : Set (Finset (Fin m₀))) := fun X hX Y hY ↦ by
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hX) with ⟨A, hA, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hY) with ⟨B, hB, rfl⟩
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨A ∩ B, hinf hA hB, ?_⟩)
    ext j; simp only [proj, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter]
  by_contra hcontra; push Not at hcontra
  have hlt_all : ∀ j : Fin m₀, weightedFreq ℱ' k' m' j < θ := fun j ↦ by
    rw [weightedFreq_map_equiv ℱ k m e j]; exact hcontra (e j).1 (e j).2
  have hnn_all (j : Fin m₀) : 0 ≤ weightedFreq ℱ' k' m' j := weightedFreq_def ℱ' k' m' j ▸
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)
      (Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)
  have hpos_ex : ∃ j₀ : Fin m₀, 0 < weightedFreq ℱ' k' m' j₀ := by
    by_contra hno; push Not at hno
    have hw_pos : ∀ B : Finset (Fin m₀), 0 < ∏ a ∈ B, (m' a : ℝ) / (k' a : ℝ) := fun B ↦
      Finset.prod_pos fun a _ ↦ div_pos (Nat.cast_pos.mpr (hm' a)) (Nat.cast_pos.mpr (hk' a))
    have hden_pos : 0 < ∑ B ∈ ℱ', ∏ a ∈ B, (m' a : ℝ) / (k' a : ℝ) :=
      Finset.sum_pos (fun B _ ↦ hw_pos B) hne'
    have hall_mem : ∀ B ∈ ℱ', ∀ j : Fin m₀, j ∈ B := fun B hB j ↦ by
      have hnum0 := (div_eq_zero_iff.mp (weightedFreq_def ℱ' k' m' j ▸
        le_antisymm (hno j) (hnn_all j))).resolve_right hden_pos.ne'
      rw [Finset.sum_eq_zero_iff_of_nonneg fun C _ ↦ (hw_pos C).le] at hnum0
      by_contra hjB; exact (hw_pos B).ne' (hnum0 B (Finset.mem_filter.mpr ⟨hB, hjB⟩))
    have : ℱ'.card ≤ 1 := Finset.card_le_one.mpr fun B₁ hB₁ B₂ hB₂ ↦
      (Finset.eq_univ_iff_forall.mpr (hall_mem B₁ hB₁)).trans
        (Finset.eq_univ_iff_forall.mpr (hall_mem B₂ hB₂)).symm
    omega
  obtain ⟨j₀, hj₀⟩ := hpos_ex
  have hF_nn : ∀ j : Fin m₀, 0 ≤ F_km (k' j) (m' j) (mu_km k' m' ℱ' hk' hm' hne' j) := fun j ↦ by
    rcases eq_or_lt_of_le (hnn_all j) with hz | hpos
    · rw [mu_km_eq_dirac_zero_of_weightedFreq_zero ℱ' k' m' hk' hm' hne' j hz.symm,
        F_km_diracProb_zero]
    · exact (hF (e j).1 (e j).2 hpos (hlt_all j) _ (mu_km_mem_M_phi k' m' ℱ' hk' hm' hne' j)).le
  have hF_j₀ := hF (e j₀).1 (e j₀).2 hj₀ (hlt_all j₀) _ (mu_km_mem_M_phi k' m' ℱ' hk' hm' hne' j₀)
  have hsum_pos : 0 < ∑ j : Fin m₀, F_km (k' j) (m' j) (mu_km k' m' ℱ' hk' hm' hne' j) :=
    Finset.sum_pos' (fun j _ ↦ hF_nn j) ⟨j₀, Finset.mem_univ j₀, hF_j₀⟩
  simp_rw [← differenceprop k' m' ℱ' hk' hm' hne', Finset.sum_sub_distrib] at hsum_pos
  linarith [chain2 k' m' ℱ' hk' hm' hne', basicineq k' m' ℱ' hinf' hk' hm' hne',
    chain1 k' m' ℱ' hk' hm' hne']

/-- Ground-set projection onto `Fin m₀` preserving intersection-closure, cardinality, and
`t ^ |A|` avoidance frequency ratios for arbitrary finite families `ℱ : Finset (Finset α)`. -/
theorem groundEquiv_pow_ratio {α : Type*} [DecidableEq α]
    (ℱ : Finset (Finset α)) (hinf : InfClosed (ℱ : Set (Finset α))) (hcard : 2 ≤ ℱ.card)
    (t : ℝ) :
    ∃ (m₀ : ℕ) (e : Fin m₀ ≃ {x : α // x ∈ ℱ.biUnion id})
      (ℱ' : Finset (Finset (Fin m₀))),
      InfClosed (ℱ' : Set (Finset (Fin m₀))) ∧ 2 ≤ ℱ'.card ∧
      ∀ j : Fin m₀,
        (∑ B ∈ ℱ' with j ∉ B, t ^ B.card) / ∑ B ∈ ℱ', t ^ B.card =
          (∑ A ∈ ℱ with (e j).1 ∉ A, t ^ A.card) / ∑ A ∈ ℱ, t ^ A.card := by
  classical
  let m₀ := Fintype.card {x : α // x ∈ ℱ.biUnion id}
  let e : Fin m₀ ≃ {x : α // x ∈ ℱ.biUnion id} :=
    (Fintype.equivFin {x : α // x ∈ ℱ.biUnion id}).symm
  let proj : Finset α → Finset (Fin m₀) :=
    fun A ↦ Finset.univ.filter fun l : Fin m₀ ↦ (e l).1 ∈ A
  have hcard_eq : ∀ A ∈ ℱ, (proj A).card = A.card := fun A hA ↦ by
    refine Finset.card_bij (fun l _ ↦ (e l).1) (fun l hl ↦ (Finset.mem_filter.mp hl).2)
      (fun l₁ _ l₂ _ h ↦ e.injective (Subtype.ext h)) ?_
    intro a ha
    have haU : a ∈ ℱ.biUnion id := Finset.mem_biUnion.mpr ⟨A, hA, ha⟩
    refine ⟨e.symm ⟨a, haU⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using ha⟩,
      by simp⟩
  have hinj : Set.InjOn proj (ℱ : Set (Finset α)) := fun A hA B hB hEq ↦ by
    ext x
    constructor <;> intro hx
    · have hxU : x ∈ ℱ.biUnion id := Finset.mem_biUnion.mpr ⟨A, hA, hx⟩
      have hmem := (Finset.ext_iff.mp hEq (e.symm ⟨x, hxU⟩)).mp
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hx⟩)
      simpa [proj] using (Finset.mem_filter.mp hmem).2
    · have hxU : x ∈ ℱ.biUnion id := Finset.mem_biUnion.mpr ⟨B, hB, hx⟩
      have hmem := (Finset.ext_iff.mp hEq (e.symm ⟨x, hxU⟩)).mpr
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hx⟩)
      simpa [proj] using (Finset.mem_filter.mp hmem).2
  have hinf' :
      InfClosed ((ℱ.image proj : Finset (Finset (Fin m₀))) : Set (Finset (Fin m₀))) := by
    intro X hX Y hY
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hX) with ⟨A, hA, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hY) with ⟨B, hB, rfl⟩
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨A ∩ B, hinf hA hB, ?_⟩)
    ext l
    simp only [proj, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter]
  have hcard' : 2 ≤ (ℱ.image proj).card := by
    rw [Finset.card_image_of_injOn hinj]; exact hcard
  refine ⟨m₀, e, ℱ.image proj, hinf', hcard', fun j ↦ ?_⟩
  have hfilt : (ℱ.image proj).filter (j ∉ ·) = (ℱ.filter ((e j).1 ∉ ·)).image proj := by
    ext B
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨A, hA, rfl⟩, hj⟩
      exact ⟨A, ⟨hA, fun hmem ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)⟩, rfl⟩
    · rintro ⟨A, ⟨hA, hj⟩, rfl⟩
      exact ⟨⟨A, hA, rfl⟩, fun hmem ↦ hj (Finset.mem_filter.mp hmem).2⟩
  have hnum : (∑ B ∈ ℱ.image proj with j ∉ B, t ^ B.card) =
      ∑ A ∈ ℱ with (e j).1 ∉ A, t ^ A.card := by
    rw [hfilt, Finset.sum_image (hinj.mono (Finset.filter_subset _ _))]
    exact Finset.sum_congr rfl fun A hA ↦ by rw [hcard_eq A (Finset.mem_filter.mp hA).1]
  have hden : (∑ B ∈ ℱ.image proj, t ^ B.card) = ∑ A ∈ ℱ, t ^ A.card := by
    rw [Finset.sum_image hinj]
    exact Finset.sum_congr rfl fun A hA ↦ by rw [hcard_eq A hA]
  rw [hnum, hden]

end EntropyBridge

section AnalyticHelpers

private lemma log_d9 :
    0.6931471803 < Real.log 2 ∧ Real.log 2 < 0.6931471808 ∧ 1.0986122885 < Real.log 3 ∧
    Real.log 3 < 1.0986122888 ∧ 1.6094379123 < Real.log 5 ∧ Real.log 5 < 1.6094379126 :=
  ⟨Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_three_gt_d9, Real.log_three_lt_d9,
    Real.log_five_gt_d9, Real.log_five_lt_d9⟩

private lemma log_235 (r : ℝ) (a b c : ℤ) (hr : r = (2 : ℝ) ^ a * 3 ^ b * 5 ^ c) :
    Real.log r = a * Real.log 2 + b * Real.log 3 + c * Real.log 5 := by
  rw [hr, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_zpow, Real.log_zpow, Real.log_zpow]

private lemma nml_235 (r : ℝ) (a b c : ℤ) (hr : r = (2 : ℝ) ^ a * 3 ^ b * 5 ^ c) :
    Real.negMulLog r = -r * (a * Real.log 2 + b * Real.log 3 + c * Real.log 5) := by
  rw [Real.negMulLog_def]; dsimp only; rw [log_235 r a b c hr]

private lemma log_thirteen_div_four_le :
    Real.log (13 / 4 : ℝ) ≤ 4 * Real.log 3 - 2 * Real.log 5 + 1 / 324 := by
  have h := log_le_approx (u := 13 / 4) (r := 3 ^ 4 / 5 ^ 2) (by norm_num) (by positivity)
  rw [show Real.log (3 ^ 4 / 5 ^ 2 : ℝ) = 4 * Real.log 3 - 2 * Real.log 5 by
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]; norm_num] at h
  norm_num at h; linarith

private lemma log_nineteen_div_five_le :
    Real.log (19 / 5 : ℝ) ≤ 5 * Real.log 3 - 6 * Real.log 2 + 1 / 1215 := by
  have h := log_le_approx (u := 19 / 5) (r := 3 ^ 5 / 2 ^ 6) (by norm_num) (by positivity)
  rw [show Real.log (3 ^ 5 / 2 ^ 6 : ℝ) = 5 * Real.log 3 - 6 * Real.log 2 by
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]; norm_num] at h
  norm_num at h; linarith

private lemma nml_le_one_sub {x : ℝ} (hx : 0 < x) : Real.negMulLog x ≤ 1 - x := by
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at hlog; rw [Real.negMulLog_def]; dsimp only; nlinarith [mul_inv_cancel₀ hx.ne']

private lemma negMulLog_ge_quad {u r : ℝ} (hu : 0 ≤ u) (hr : 0 < r) :
    u * (1 - Real.log r) - u ^ 2 / r ≤ Real.negMulLog u := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos; · simp
  have hmul := mul_le_mul_of_nonneg_left (log_le_approx hu_pos hr) hu_pos.le
  rw [Real.negMulLog_def]; dsimp only; nlinarith [show u * (u / r) = u ^ 2 / r by ring]

private lemma negMulLog_one_sub_ge {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x * (1 - x) ≤ Real.negMulLog (1 - x) := by
  rcases eq_or_lt_of_le hx1 with rfl | hx_lt; · simp
  have h1x : 0 < 1 - x := sub_pos.mpr hx_lt
  have hmul := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos h1x) h1x.le
  rw [Real.negMulLog_def]; dsimp only; linarith [hx0]

private lemma sum_range_cast (n : ℕ) :
    (∑ j ∈ Finset.range n, (j : ℝ)) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with | zero => simp | succ n ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring

private lemma sum_range_sq_cast (n : ℕ) :
    (∑ j ∈ Finset.range n, (j : ℝ) ^ 2) = ((n : ℝ) - 1) * (n : ℝ) * (2 * (n : ℝ) - 1) / 6 := by
  induction n with | zero => simp | succ n ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring

private lemma sum_ico_linear_factors_id {k : ℕ} (hk : 1 ≤ k) (φ : ℝ) :
    (2 / (k : ℝ) + ((k : ℝ) * ((k : ℝ) - 1) / 2 - 1) / (k : ℝ) ^ 2 * φ) +
        ∑ j ∈ Finset.Ico 1 k,
          (2 / (k : ℝ) - (2 * (k : ℝ) - (j : ℝ) + 1) / (k : ℝ) ^ 2 * φ) = 2 - φ := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcast : (∑ j ∈ Finset.Ico 1 k, (j : ℝ)) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
    have h := (Nat.Ico_zero_eq_range k) ▸ (Finset.sum_eq_sum_Ico_succ_bot hk (fun j ↦ (j : ℝ)))
    rw [Nat.cast_zero, zero_add] at h; linarith [sum_range_cast k]
  simp_rw [show ∀ j : ℕ, 2 / (k : ℝ) - (2 * (k : ℝ) - (j : ℝ) + 1) / (k : ℝ) ^ 2 * φ = (2 / (k : ℝ)
      - (2 * (k : ℝ) + 1) * φ / (k : ℝ) ^ 2) + (j : ℝ) * (φ / (k : ℝ) ^ 2) from fun _ ↦ by ring,
    Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, ← Finset.sum_mul, hcast,
    Nat.cast_sub hk, Nat.cast_one]; field_simp; ring

private lemma sum_one_sub_div {k : ℕ} (hk : 1 ≤ k) :
    (∑ r ∈ Finset.range (k - 1), (1 - (r : ℝ) / k)) = ((k : ℝ) * ((k : ℝ) + 1) / 2 - 1) / k := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp_rw [show ∀ r : ℕ, 1 - (r : ℝ) / k = 1 - (r : ℝ) * (1 / (k : ℝ)) from fun _ ↦ by ring,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.sum_mul,
    sum_range_cast, Nat.cast_sub hk, Nat.cast_one]; field_simp; ring

private lemma sum_one_sub_div_sq {k : ℕ} (hk : 1 ≤ k) :
    (∑ r ∈ Finset.range (k - 1), (1 - (r : ℝ) / k) ^ 2) =
      ((k : ℝ) * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) / 6 - 1) / (k : ℝ) ^ 2 := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp_rw [show ∀ r : ℕ, (1 - (r : ℝ) / k) ^ 2 = 1 - (r : ℝ) * (2 / (k : ℝ)) +
      (r : ℝ) ^ 2 * (1 / (k : ℝ) ^ 2) from fun _ ↦ by ring, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.sum_mul,
    sum_range_cast, sum_range_sq_cast, Nat.cast_sub hk, Nat.cast_one]; field_simp; ring

private lemma sum_two_sub_div {k : ℕ} (hk : 1 ≤ k) :
    (∑ r ∈ Finset.range (k - 1), (2 - (r : ℝ) / k)) =
      ((k : ℝ) - 1) * (3 * (k : ℝ) + 2) / (2 * k) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp_rw [show ∀ r : ℕ, 2 - (r : ℝ) / k = 1 + (1 - (r : ℝ) / k) from fun _ ↦ by ring,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    sum_one_sub_div hk, Nat.cast_sub hk, Nat.cast_one]; field_simp; ring

private lemma sum_two_sub_div_sq {k : ℕ} (hk : 1 ≤ k) :
    (∑ r ∈ Finset.range (k - 1), (2 - (r : ℝ) / k) ^ 2) =
      ((k : ℝ) - 1) * (14 * (k : ℝ) ^ 2 + 17 * (k : ℝ) + 6) / (6 * (k : ℝ) ^ 2) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp_rw [show ∀ r : ℕ, (2 - (r : ℝ) / k) ^ 2 = 1 + 2 * (1 - (r : ℝ) / k) +
      (1 - (r : ℝ) / k) ^ 2 from fun _ ↦ by ring, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, sum_one_sub_div hk, sum_one_sub_div_sq hk,
    Nat.cast_sub hk, Nat.cast_one]; field_simp; ring

private lemma sum_Ico_one_four (f : ℕ → ℝ) : ∑ j ∈ Finset.Ico 1 4, f j = f 1 + f 2 + f 3 := by
  rw [show Finset.Ico 1 4 = {1, 2, 3} by decide]; simp [add_assoc]

private lemma sum_Ico_one_five (f : ℕ → ℝ) :
    ∑ j ∈ Finset.Ico 1 5, f j = f 1 + f 2 + f 3 + f 4 := by
  rw [show (5 : ℕ) = 4 + 1 from rfl, Finset.sum_Ico_succ_top (by decide), sum_Ico_one_four]

private lemma forall_Ico_4 {P : ℕ → Prop} (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ j ∈ Finset.Ico 1 4, P j := fun j hj ↦ by
  rcases Finset.mem_Ico.mp hj with ⟨_, _⟩; interval_cases j <;> assumption

private lemma forall_Ico_5 {P : ℕ → Prop} (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) :
    ∀ j ∈ Finset.Ico 1 5, P j := fun j hj ↦ by
  rcases Finset.mem_Ico.mp hj with ⟨_, _⟩; interval_cases j <;> assumption

private lemma mem_Icc_3 {x a b c d : ℝ} (ha : a ≤ x) (hd : x ≤ d) :
    x ∈ Set.Icc a b ∨ x ∈ Set.Icc b c ∨ x ∈ Set.Icc c d :=
  (le_or_gt x b).elim (fun h ↦ Or.inl ⟨ha, h⟩) (fun h ↦ Or.inr
    ((le_or_gt x c).elim (fun h2 ↦ Or.inl ⟨h.le, h2⟩) fun h2 ↦ Or.inr ⟨h2.le, hd⟩))

private lemma mem_Icc_4 {x a b c d e : ℝ} (ha : a ≤ x) (he : x ≤ e) :
    x ∈ Set.Icc a b ∨ x ∈ Set.Icc b c ∨ x ∈ Set.Icc c d ∨ x ∈ Set.Icc d e :=
  (le_or_gt x b).elim (fun h ↦ Or.inl ⟨ha, h⟩) (fun h ↦ Or.inr (mem_Icc_3 h.le he))

private lemma mem_Icc_5 {x a b c d e f : ℝ} (ha : a ≤ x) (hf : x ≤ f) :
    x ∈ Set.Icc a b ∨ x ∈ Set.Icc b c ∨ x ∈ Set.Icc c d ∨ x ∈ Set.Icc d e ∨
      x ∈ Set.Icc e f :=
  (le_or_gt x b).elim (fun h ↦ Or.inl ⟨ha, h⟩) (fun h ↦ Or.inr (mem_Icc_4 h.le hf))

end AnalyticHelpers

section TypeBounds

private noncomputable def typeIQuadCoeffs (k : ℕ) (rφ lrφ r0 lr0 lk lm : ℝ)
    (rj lrj : ℕ → ℝ) : ℝ × ℝ × ℝ :=
  let α : ℝ := ((k : ℝ) * ((k : ℝ) - 1) / 2 - 1) / (k : ℝ) ^ 2
  let d : ℕ → ℝ := fun j ↦ (2 * (k : ℝ) - (j : ℝ) + 1) / (k : ℝ) ^ 2
  (2 + 1 / rφ - α ^ 2 / r0 - ∑ j ∈ Finset.Ico 1 k, (d j) ^ 2 / rj j,
    -3 + (lrφ - 1 - 1 / rφ) + α * (1 - lr0 - 4 / ((k : ℝ) * r0)) +
      (∑ j ∈ Finset.Ico 1 k, -(d j * (1 - lrj j - 4 / ((k : ℝ) * rj j)))) + lm,
    1 + (1 - lrφ) + (2 / (k : ℝ) * (1 - lr0) - 4 / ((k : ℝ) ^ 2 * r0)) +
      (∑ j ∈ Finset.Ico 1 k, (2 / (k : ℝ) * (1 - lrj j) - 4 / ((k : ℝ) ^ 2 * rj j))) - lk - lm)

private def typeIQuadPos (k : ℕ) (a b rφ lrφ r0 lr0 lk lm : ℝ) (rj lrj : ℕ → ℝ) : Prop :=
  let c := typeIQuadCoeffs k rφ lrφ r0 lr0 lk lm rj lrj
  (0 < c.1 * a ^ 2 + c.2.1 * a + c.2.2) ∧ (0 < c.1 * a * b + c.2.1 * (a + b) / 2 + c.2.2) ∧
    (0 < c.1 * b ^ 2 + c.2.1 * b + c.2.2)

private lemma typeI_lower_quad {k m : ℕ} (hk : 2 ≤ k) {a b φ rφ lrφ r0 lr0 lk lm : ℝ}
    {rj lrj : ℕ → ℝ} (hab : a ≤ b) (hb : b ≤ 1 / 2) (hφ0 : 0 < φ) (hφ : φ ∈ Set.Icc a b)
    (hrφ : 0 < rφ) (hlrφ : Real.log rφ = lrφ) (hr0 : 0 < r0) (hlr0 : Real.log r0 = lr0)
    (hrj : ∀ j ∈ Finset.Ico 1 k, 0 < rj j) (hlrj : ∀ j ∈ Finset.Ico 1 k, Real.log (rj j) = lrj j)
    (harg_nn : ∀ j ∈ Finset.Ico 1 k,
      0 ≤ 2 / (k : ℝ) - (2 * (k : ℝ) - (j : ℝ) + 1) / (k : ℝ) ^ 2 * b)
    (hlk : Real.log k = lk) (hlm : Real.log m = lm)
    (hquad : typeIQuadPos k a b rφ lrφ r0 lr0 lk lm rj lrj) :
    0 < F_km k m (diracProb φ ⟨hφ0.le, (hφ.2.trans hb).trans (by norm_num)⟩) := by
  have hk1 : 1 ≤ k := by omega
  have hk_ge2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1φ : 0 < 1 - φ := by linarith [hφ.2, hb]
  let α : ℝ := ((k : ℝ) * ((k : ℝ) - 1) / 2 - 1) / (k : ℝ) ^ 2
  let d : ℕ → ℝ := fun j ↦ (2 * (k : ℝ) - (j : ℝ) + 1) / (k : ℝ) ^ 2
  let u0 : ℝ := 2 / (k : ℝ) + α * φ; let uj : ℕ → ℝ := fun j ↦ 2 / (k : ℝ) - d j * φ
  have hu0_nn : 0 ≤ u0 := by
    have : 0 ≤ α := div_nonneg (by nlinarith) (by positivity); dsimp [u0]; positivity
  have huj_nn : ∀ j ∈ Finset.Ico 1 k, 0 ≤ uj j := fun j hj ↦ by
    have hjk : (j : ℝ) < k := by exact_mod_cast (Finset.mem_Ico.mp hj).2
    have hd_nn : 0 ≤ d j := div_nonneg (by linarith) (by positivity)
    linarith [harg_nn j hj, mul_le_mul_of_nonneg_left hφ.2 hd_nn]
  have hsq_term : φ * (2 * φ ^ 2 - 3 * φ + 1) ≤
      Real.negMulLog ((1 - φ) ^ 2) - Real.negMulLog (1 - φ) := by
    have hmul := mul_le_mul_of_nonneg_left
      (by linarith [Real.log_le_sub_one_of_pos h1φ] : φ ≤ -Real.log (1 - φ))
      (mul_nonneg h1φ.le (by linarith [hφ.2, hb] : 0 ≤ 1 - 2 * φ))
    have hid : Real.negMulLog ((1 - φ) ^ 2) - Real.negMulLog (1 - φ) =
        (1 - φ) * (1 - 2 * φ) * (-Real.log (1 - φ)) := by
      rw [sq, Real.negMulLog_mul, Real.negMulLog_def]; dsimp only; ring
    linarith [hid, show (1 - φ) * (1 - 2 * φ) * φ = φ * (2 * φ ^ 2 - 3 * φ + 1) by ring]
  have hsum_j_eq : (∑ j ∈ Finset.Ico 1 k, Real.negMulLog (φ * uj j)) =
      (∑ j ∈ Finset.Ico 1 k, uj j) * Real.negMulLog φ +
        φ * ∑ j ∈ Finset.Ico 1 k, Real.negMulLog (uj j) := by
    simp_rw [Real.negMulLog_mul, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  have hlogφ : φ * ((1 / rφ) * φ ^ 2 + (lrφ - 1 - 1 / rφ) * φ + (1 - lrφ)) ≤
      (1 - φ) * Real.negMulLog φ := by
    have hmul := mul_le_mul_of_nonneg_left
      (by linarith [log_le_approx hφ0 hrφ, hlrφ] : -(lrφ + φ / rφ - 1) ≤ -Real.log φ)
      (mul_nonneg hφ0.le h1φ.le)
    rw [Real.negMulLog_def]; dsimp only
    linarith [show φ * (1 - φ) * -(lrφ + φ / rφ - 1) =
        φ * ((1 / rφ) * φ ^ 2 + (lrφ - 1 - 1 / rφ) * φ + (1 - lrφ)) by field_simp; ring,
      show (1 - φ) * -(φ * Real.log φ) = φ * (1 - φ) * -Real.log φ by ring]
  have hquad_0 : (-α ^ 2 / r0) * φ ^ 2 + α * (1 - lr0 - 4 / ((k : ℝ) * r0)) * φ +
      (2 / (k : ℝ) * (1 - lr0) - 4 / ((k : ℝ) ^ 2 * r0)) ≤ Real.negMulLog u0 :=
    le_trans (le_of_eq (by dsimp [u0]; field_simp; ring)) (hlr0 ▸ negMulLog_ge_quad hu0_nn hr0)
  have hquad_j : ∀ j ∈ Finset.Ico 1 k,
      (-((d j) ^ 2 / rj j)) * φ ^ 2 + (-(d j * (1 - lrj j - 4 / ((k : ℝ) * rj j)))) * φ +
        (2 / (k : ℝ) * (1 - lrj j) - 4 / ((k : ℝ) ^ 2 * rj j)) ≤ Real.negMulLog (uj j) :=
    fun j hj ↦ le_trans (le_of_eq (by have := (hrj j hj).ne'; dsimp [uj]; field_simp; ring))
      (hlrj j hj ▸ negMulLog_ge_quad (huj_nn j hj) (hrj j hj))
  have hsum_quad := Finset.sum_le_sum hquad_j
  simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul] at hsum_quad
  have hF_eq := F_km_diracProb_eq (k := k) (m := m) hk1
    ⟨hφ0.le, (hφ.2.trans hb).trans (by norm_num)⟩
  simp_rw [show ∀ j : ℕ, 2 * φ / (k : ℝ) - (2 * (k : ℝ) - (j : ℝ) + 1) * φ ^ 2 / (k : ℝ) ^ 2 =
    φ * uj j from fun _ ↦ by dsimp [uj, d]; ring] at hF_eq
  rw [show 2 * φ / (k : ℝ) + ((k : ℝ) * ((k : ℝ) - 1) / 2 - 1) * φ ^ 2 / (k : ℝ) ^ 2 = φ * u0
    from by dsimp [u0, α]; ring, Real.negMulLog_mul, hsum_j_eq] at hF_eq
  have hcomb_φ : u0 * Real.negMulLog φ + (∑ j ∈ Finset.Ico 1 k, uj j) * Real.negMulLog φ -
      Real.negMulLog φ = (1 - φ) * Real.negMulLog φ := by
    rw [← add_mul, ← sub_one_mul]; congr 1; dsimp [u0, uj, α, d]
    linarith [sum_ico_linear_factors_id hk1 φ]
  dsimp only [typeIQuadPos] at hquad; set c := typeIQuadCoeffs k rφ lrφ r0 lr0 lk lm rj lrj
  have hsplit : φ * (c.1 * φ ^ 2 + c.2.1 * φ + c.2.2) = φ * (2 * φ ^ 2 - 3 * φ + 1) + φ *
      ((1 / rφ) * φ ^ 2 + (lrφ - 1 - 1 / rφ) * φ + (1 - lrφ)) + φ * ((-α ^ 2 / r0) * φ ^ 2 +
      α * (1 - lr0 - 4 / ((k : ℝ) * r0)) * φ + (2 / (k : ℝ) * (1 - lr0) - 4 / ((k : ℝ) ^ 2 *
      r0))) + φ * ((∑ j ∈ Finset.Ico 1 k, -((d j) ^ 2 / rj j)) * φ ^ 2 + (∑ j ∈ Finset.Ico 1 k,
      -(d j * (1 - lrj j - 4 / ((k : ℝ) * rj j)))) * φ + ∑ j ∈ Finset.Ico 1 k, (2 / (k : ℝ) *
      (1 - lrj j) - 4 / ((k : ℝ) ^ 2 * rj j))) - φ * lk - φ * (1 - φ) * lm := by
    dsimp only [c, typeIQuadCoeffs, α, d]; simp_rw [Finset.sum_neg_distrib]; ring
  rw [hF_eq, hlk, hlm]
  exact lt_of_lt_of_le (mul_pos hφ0 (bernstein_quad_pos hab hφ hquad.1 hquad.2.1 hquad.2.2))
    (by linarith [mul_le_mul_of_nonneg_left hquad_0 hφ0.le,
      mul_le_mul_of_nonneg_left hsum_quad hφ0.le])

private lemma typeII_one_pos_of_bound {k m : ℕ} (hk : 1 ≤ k) {φ φ₀ : ℝ} (S_lo : ℝ)
    (hφ0 : 0 < φ) (hφ1 : φ ≤ φ₀) (hφ₀ : φ₀ < 1 / 2)
    (hS_lo : S_lo < Real.negMulLog (((k : ℝ) ^ 2 + 3 * k - 2) / (2 * (k : ℝ) ^ 2)) +
      ∑ j ∈ Finset.Ico 1 k, Real.negMulLog (((j : ℝ) - 1) / (k : ℝ) ^ 2))
    (hS_lt : Real.negMulLog (((k : ℝ) ^ 2 + 3 * k - 2) / (2 * (k : ℝ) ^ 2)) +
        ∑ j ∈ Finset.Ico 1 k, Real.negMulLog (((j : ℝ) - 1) / (k : ℝ) ^ 2) ≤
      2 * Real.log k - Real.log m)
    (hmargin : 0 < (Real.log k - Real.log m) - φ₀ * (2 * Real.log k - Real.log m - S_lo)) :
    0 < F_km k m (twoPointProb 0 1 φ ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      ⟨hφ0.le, (hφ1.trans hφ₀.le).trans (by norm_num)⟩) := by
  rw [F_km_twoPointProb_zero_one k m hk ⟨hφ0.le, (hφ1.trans hφ₀.le).trans (by norm_num)⟩]
  set S := Real.negMulLog (((k : ℝ) ^ 2 + 3 * k - 2) / (2 * (k : ℝ) ^ 2)) +
    ∑ j ∈ Finset.Ico 1 k, Real.negMulLog (((j : ℝ) - 1) / (k : ℝ) ^ 2)
  rw [show φ ^ 2 * S + φ * (1 - 2 * φ) * Real.log k - φ * (1 - φ) * Real.log m =
      φ * ((Real.log k - Real.log m) - φ * (2 * Real.log k - Real.log m - S)) by ring]
  exact mul_pos hφ0 (by nlinarith)

private noncomputable def typeIIICoeffs (k : ℕ)
    (φ r0 lr0 t1 lt1 t4 lt4 t2 lt2 L_s3 L_km : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  let α : ℝ := ((k : ℝ) * ((k : ℝ) - 1) / 2 - 1) / (k : ℝ)
  let S1 : ℝ := ((k : ℝ) * ((k : ℝ) + 1) / 2 - 1) / (k : ℝ)
  let S2 : ℝ := ((k : ℝ) * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) / 6 - 1) / (k : ℝ) ^ 2
  let S_2m : ℝ := ((k : ℝ) - 1) * (3 * (k : ℝ) + 2) / (2 * (k : ℝ))
  let S_2msq : ℝ := ((k : ℝ) - 1) * (14 * (k : ℝ) ^ 2 + 17 * (k : ℝ) + 6) / (6 * (k : ℝ) ^ 2)
  let c12 : ℝ := (1 - φ) * (1 - 2 * φ); let c11 : ℝ := (1 - φ) ^ 2
  let p1_0 : ℝ := 2 * (1 - lt1) - 4 / t1 + 2 * ((k : ℝ) - 1) * (1 - lt4) - 4 * ((k : ℝ) - 1) / t4
  let p1_1 : ℝ := α * (1 - lt1) - 4 * α / t1 - S_2m * (1 - lt4) + 4 * S_2m / t4
  let p1_2 : ℝ := -α ^ 2 / t1 - S_2msq / t4; let p2_0 : ℝ := 1 - lt2 - 1 / t2
  let p2_1 : ℝ := (1 + α) * (1 - lt2) - 2 * (1 + α) / t2 + S1
  let p2_2 : ℝ := -(1 + α) ^ 2 / t2 - S2
  (c12 * (1 + 1 / r0) - c11 / r0 + (c11 / k) * p1_2 - (2 * (1 - φ) / k) * p2_2,
    -c12 * (3 - lr0 + 1 / r0) + c11 * (1 - lr0) + (c11 / k) * p1_1 +
      (2 * (1 - φ) / k) * (φ * p2_2 - p2_1) + L_s3 / k + φ * (1 - φ) * L_km,
    c12 * (2 - lr0) + (c11 / k) * p1_0 + (2 * (1 - φ) / k) * (φ * p2_1 - p2_0) -
      2 * φ * L_s3 / k - 2 * φ * (1 - φ) * L_km,
    (2 * (1 - φ) / k) * φ * p2_0 + (φ ^ 2 / k) * L_s3 + φ * (1 - φ) * L_km)

private def typeIIICubicPos (k : ℕ)
    (φ r0 lr0 t1 lt1 t4 lt4 t2 lt2 L_s3 L_km a b : ℝ) : Prop :=
  let c := typeIIICoeffs k φ r0 lr0 t1 lt1 t4 lt4 t2 lt2 L_s3 L_km
  (0 < c.1 * a ^ 3 + c.2.1 * a ^ 2 + c.2.2.1 * a + c.2.2.2) ∧
    (0 < c.1 * a ^ 2 * b + c.2.1 * a * (a + 2 * b) / 3 + c.2.2.1 * (2 * a + b) / 3 + c.2.2.2) ∧
    (0 < c.1 * a * b ^ 2 + c.2.1 * b * (2 * a + b) / 3 + c.2.2.1 * (a + 2 * b) / 3 + c.2.2.2) ∧
    (0 < c.1 * b ^ 3 + c.2.1 * b ^ 2 + c.2.2.1 * b + c.2.2.2)

private lemma typeIIIFScaled_pos_of_cubic {k m : ℕ} (hk : 2 ≤ k) {a b x φ : ℝ}
    (hab : a ≤ b) (ha0 : 0 ≤ a) (hbφ : b ≤ φ) (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1 / 2)
    (hx : x ∈ Set.Icc a b) {r0 lr0 t1 lt1 t4 lt4 t2 lt2 L_s3 L_km : ℝ}
    (hr0 : 0 < r0) (hlr0 : Real.log r0 = lr0) (ht1 : 0 < t1) (hlt1 : Real.log t1 = lt1)
    (ht4 : 0 < t4) (hlt4 : Real.log t4 = lt4) (ht2 : 0 < t2) (hlt2 : Real.log t2 = lt2)
    (hs3 : L_s3 ≤ Real.negMulLog (2 + ((k : ℝ) * ((k : ℝ) - 1) / 2 - 1) / (k : ℝ)) +
      ∑ r ∈ Finset.range (k - 1), Real.negMulLog ((r : ℝ) / k))
    (hkm : L_km ≤ Real.log ((k : ℝ) / m))
    (hcub : typeIIICubicPos k φ r0 lr0 t1 lt1 t4 lt4 t2 lt2 L_s3 L_km a b) :
    0 < typeIIIFScaled k m φ x := by
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk; have hk_ge2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1; have hk0 : (k : ℝ) ≠ 0 := hk_pos.ne'
  have hx0 : 0 ≤ x := ha0.trans hx.1; have hxφ : x ≤ φ := hx.2.trans hbφ
  have hx1 : x ≤ 1 := (hxφ.trans hφ1).trans (by norm_num)
  let α : ℝ := ((k : ℝ) * ((k : ℝ) - 1) / 2 - 1) / (k : ℝ)
  have hα_nn : 0 ≤ α := div_nonneg (by nlinarith) hk_pos.le
  have h1mx := negMulLog_one_sub_ge hx0 hx1
  have hnx : x * (1 - lr0) - x ^ 2 / r0 ≤ Real.negMulLog x := hlr0 ▸ negMulLog_ge_quad hx0 hr0
  have hn2a : (2 + α * x) * (1 - lt1) - (2 + α * x) ^ 2 / t1 ≤ Real.negMulLog (2 + α * x) :=
    hlt1 ▸ negMulLog_ge_quad (by positivity) ht1
  have hn2r : ∀ r ∈ Finset.range (k - 1), (2 - (2 - (r : ℝ) / k) * x) * (1 - lt4) -
      (2 - (2 - (r : ℝ) / k) * x) ^ 2 / t4 ≤ Real.negMulLog (2 - (2 - (r : ℝ) / k) * x) :=
    fun r _ ↦ hlt4 ▸ negMulLog_ge_quad
      (by have : 0 ≤ (r : ℝ) / k := div_nonneg (Nat.cast_nonneg r) hk_pos.le; nlinarith) ht4
  have hn1a : (1 + (1 + α) * x) * (1 - lt2) - (1 + (1 + α) * x) ^ 2 / t2 ≤
      Real.negMulLog (1 + (1 + α) * x) := hlt2 ▸ negMulLog_ge_quad (by positivity) ht2
  have hn1r : ∀ r ∈ Finset.range (k - 1), (1 - (r : ℝ) / k) * x * (1 - (1 - (r : ℝ) / k) * x) ≤
      Real.negMulLog (1 - (1 - (r : ℝ) / k) * x) := fun r hr ↦ by
    have hw0 : 0 ≤ 1 - (r : ℝ) / k := sub_nonneg.mpr ((div_le_one hk_pos).mpr
      (by exact_mod_cast (Nat.lt_of_lt_of_le (Finset.mem_range.mp hr) (Nat.sub_le k 1)).le))
    exact negMulLog_one_sub_ge (mul_nonneg hw0 hx0)
      (by nlinarith [sub_le_self 1 (div_nonneg (Nat.cast_nonneg r) hk_pos.le)])
  have hsum_2r : ∑ r ∈ Finset.range (k - 1), ((2 - (2 - (r : ℝ) / k) * x) * (1 - lt4) - (2 -
      (2 - (r : ℝ) / k) * x) ^ 2 / t4) = 2 * ((k : ℝ) - 1) * (1 - lt4) - 4 * ((k : ℝ) - 1) / t4
      + (-((k : ℝ) - 1) * (3 * (k : ℝ) + 2) / (2 * k) * (1 - lt4) + 4 * ((k : ℝ) - 1) * (3 *
      (k : ℝ) + 2) / (2 * k) / t4) * x - ((k : ℝ) - 1) * (14 * (k : ℝ) ^ 2 + 17 * (k : ℝ) + 6) /
      (6 * (k : ℝ) ^ 2) / t4 * x ^ 2 := by
    simp_rw [show ∀ r : ℕ, (2 - (2 - (r : ℝ) / k) * x) * (1 - lt4) - (2 - (2 - (r : ℝ) / k) *
        x) ^ 2 / t4 = ((2 * (1 - lt4) - 4 / t4) - (2 - (r : ℝ) / k) * (x * (1 - lt4) - 4 * x /
        t4)) - (2 - (r : ℝ) / k) ^ 2 * (x ^ 2 / t4) from fun _ ↦ by ring,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.sum_mul,
      sum_two_sub_div hk1, sum_two_sub_div_sq hk1, Nat.cast_sub hk1, Nat.cast_one]; ring
  have hsum_1r : ∑ r ∈ Finset.range (k - 1), (1 - (r : ℝ) / k) * x * (1 - (1 - (r : ℝ) / k) * x) =
      ((k : ℝ) * ((k : ℝ) + 1) / 2 - 1) / (k : ℝ) * x -
        ((k : ℝ) * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) / 6 - 1) / (k : ℝ) ^ 2 * x ^ 2 := by
    simp_rw [show ∀ r : ℕ, (1 - (r : ℝ) / k) * x * (1 - (1 - (r : ℝ) / k) * x) = (1 - (r : ℝ) / k) *
        x - (1 - (r : ℝ) / k) ^ 2 * x ^ 2 from fun _ ↦ by ring, Finset.sum_sub_distrib,
      ← Finset.sum_mul, sum_one_sub_div hk1, sum_one_sub_div_sq hk1]
  have hc12_nn : 0 ≤ (1 - φ) * (1 - x) * (1 - 2 * φ) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have h1 := mul_le_mul_of_nonneg_left (add_le_add h1mx hnx) hc12_nn
  have h2 := mul_le_mul_of_nonneg_left hnx (mul_nonneg (sq_nonneg (1 - φ)) hx0)
  have h3 := mul_le_mul_of_nonneg_left (add_le_add hn2a (Finset.sum_le_sum hn2r))
    (mul_nonneg (sq_nonneg (1 - φ)) (div_nonneg hx0 hk_pos.le))
  have hcp_nn : 0 ≤ 2 * (φ - x) * (1 - φ) / k :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hxφ)) (by linarith)) hk_pos.le
  have h4 := mul_le_mul_of_nonneg_left (add_le_add hn1a (Finset.sum_le_sum hn1r)) hcp_nn
  have h5 := mul_le_mul_of_nonneg_left hs3 (div_nonneg (sq_nonneg (φ - x)) hk_pos.le)
  have h6 := mul_le_mul_of_nonneg_left hkm
    (mul_nonneg (mul_nonneg hφ0 (by linarith : 0 ≤ 1 - φ)) (sq_nonneg (1 - x)))
  rw [hsum_2r] at h3; rw [hsum_1r] at h4; dsimp only [typeIIICubicPos] at hcub
  set c := typeIIICoeffs k φ r0 lr0 t1 lt1 t4 lt4 t2 lt2 L_s3 L_km
  have hpoly_pos := bernstein_cubic_pos hab hx hcub.1 hcub.2.1 hcub.2.2.1 hcub.2.2.2
  rw [typeIIIFScaled_apply]
  have hid : c.1 * x ^ 3 + c.2.1 * x ^ 2 + c.2.2.1 * x + c.2.2.2 = (1 - φ) * (1 - x) *
      (1 - 2 * φ) * (x * (1 - x) + (x * (1 - lr0) - x ^ 2 / r0)) + (1 - φ) ^ 2 * x *
      (x * (1 - lr0) - x ^ 2 / r0) + (1 - φ) ^ 2 * (x / k) * (((2 + α * x) * (1 - lt1) -
      (2 + α * x) ^ 2 / t1) + (2 * ((k : ℝ) - 1) * (1 - lt4) - 4 * ((k : ℝ) - 1) / t4 +
      (-((k : ℝ) - 1) * (3 * (k : ℝ) + 2) / (2 * k) * (1 - lt4) + 4 * ((k : ℝ) - 1) *
      (3 * (k : ℝ) + 2) / (2 * k) / t4) * x - ((k : ℝ) - 1) * (14 * (k : ℝ) ^ 2 + 17 * (k : ℝ)
      + 6) / (6 * (k : ℝ) ^ 2) / t4 * x ^ 2)) + (2 * (φ - x) * (1 - φ) / k) * (((1 + (1 + α) *
      x) * (1 - lt2) - (1 + (1 + α) * x) ^ 2 / t2) + (((k : ℝ) * ((k : ℝ) + 1) / 2 - 1) / (k : ℝ)
      * x - ((k : ℝ) * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) / 6 - 1) / (k : ℝ) ^ 2 * x ^ 2)) +
      ((φ - x) ^ 2 / k) * L_s3 + φ * (1 - φ) * (1 - x) ^ 2 * L_km := by
    dsimp only [c, typeIIICoeffs, α]; field_simp [hk0, hr0.ne', ht1.ne', ht4.ne', ht2.ne']; ring
  linarith [hpoly_pos, hid, h1, h2, h3, h4, h5, h6]

private lemma typeIII_235_iv (k m : ℕ) (hk : 2 ≤ k) (φ₀ a b : ℝ) {x : ℝ}
    (hx : x ∈ Set.Icc a b) (r0 : ℝ) (a0 b0 c0 : ℤ) (t1 : ℝ) (a1 b1 c1 : ℤ)
    (t4 : ℝ) (a4 b4 c4 : ℤ) (t2 : ℝ) (a2 b2 c2 : ℤ) (L_s3 L_km : ℝ)
    (hs3 : L_s3 ≤ Real.negMulLog (2 + ((k : ℝ) * ((k : ℝ) - 1) / 2 - 1) / (k : ℝ)) +
      ∑ r ∈ Finset.range (k - 1), Real.negMulLog ((r : ℝ) / k))
    (hkm : L_km ≤ Real.log ((k : ℝ) / m))
    (hcond : (a ≤ b ∧ 0 ≤ a ∧ b ≤ φ₀ ∧ 0 ≤ φ₀ ∧ φ₀ ≤ 1 / 2 ∧
        r0 = (2 : ℝ) ^ a0 * 3 ^ b0 * 5 ^ c0 ∧ t1 = (2 : ℝ) ^ a1 * 3 ^ b1 * 5 ^ c1 ∧
        t4 = (2 : ℝ) ^ a4 * 3 ^ b4 * 5 ^ c4 ∧ t2 = (2 : ℝ) ^ a2 * 3 ^ b2 * 5 ^ c2) ∧
      typeIIICubicPos k φ₀ r0 (a0 * Real.log 2 + b0 * Real.log 3 + c0 * Real.log 5)
        t1 (a1 * Real.log 2 + b1 * Real.log 3 + c1 * Real.log 5)
        t4 (a4 * Real.log 2 + b4 * Real.log 3 + c4 * Real.log 5)
        t2 (a2 * Real.log 2 + b2 * Real.log 3 + c2 * Real.log 5) L_s3 L_km a b) :
    0 < typeIIIFScaled k m φ₀ x := by
  rcases hcond with ⟨⟨hab, ha0, hb, hφ0, hφ1, hr0, ht1, ht4, ht2⟩, hcub⟩
  exact typeIIIFScaled_pos_of_cubic hk hab ha0 hb hφ0 hφ1 hx
    (hr0 ▸ by positivity) (log_235 r0 a0 b0 c0 hr0)
    (ht1 ▸ by positivity) (log_235 t1 a1 b1 c1 ht1)
    (ht4 ▸ by positivity) (log_235 t4 a4 b4 c4 ht4)
    (ht2 ▸ by positivity) (log_235 t2 a2 b2 c2 ht2) hs3 hkm hcub

private lemma F_km_pos_of_endpoints {k m : ℕ} (hk : 3 ≤ k) (hm : 1 ≤ m) {φ₀ φ : ℝ}
    (hφ0 : 0 < φ) (hφ1 : φ ≤ φ₀) (hφ₀ : φ₀ < 1 / 2)
    (hI : ∀ {ψ : ℝ} (hψ0 : 0 < ψ) (hψ1 : ψ ≤ φ₀),
      0 < F_km k m (diracProb ψ ⟨hψ0.le, (hψ1.trans hφ₀.le).trans (by norm_num)⟩))
    (hII1 : 0 < F_km k m (twoPointProb 0 1 φ ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      ⟨hφ0.le, (hφ1.trans hφ₀.le).trans (by norm_num)⟩))
    (hlead : ∀ {x : ℝ}, 0 ≤ x → x ≤ φ₀ → typeIIILead k m x ≤ 0)
    (hIII : ∀ {x : ℝ}, 0 ≤ x → x ≤ φ₀ → 0 < typeIIIFScaled k m φ₀ x) :
    ∀ μ ∈ M_phi φ, 0 < F_km k m μ := by
  have hφ_half : φ < 1 / 2 := hφ1.trans_lt hφ₀
  refine forall_F_km_pos_of_three_types hk hφ0 hφ_half (hI hφ0 hφ1) ?_ ?_
  · intro x hx
    have h1φ : 0 < 1 - φ := by linarith
    have hcomb := tau_ge_convexComb (k := k) (m := m) (by omega) hφ0 hφ_half ⟨hx.1.le, hx.2⟩
    refine pos_of_mul_pos_right (lt_of_lt_of_le ?_ hcomb) (hφ0.trans hx.1).le
    linarith [mul_nonneg (div_nonneg (sub_nonneg.mpr hx.2) h1φ.le) (mul_pos hφ0 (hI hφ0 hφ1)).le,
      mul_pos (div_pos (sub_pos.mpr hx.1) h1φ) hII1]
  · intro x hx
    have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1, (hx.2.le.trans hφ_half.le).trans (by norm_num)⟩
    have hx1 : x < 1 := hx.2.trans (hφ_half.trans (by norm_num))
    have hxφ₀ : x < φ₀ := hx.2.trans_le hφ1
    have hq₀ : (φ₀ - x) / (1 - x) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hxφ₀.le) (sub_pos.mpr hx1).le,
        (div_le_one (sub_pos.mpr hx1)).mpr (by linarith [hx.1])⟩
    have hsc_pos : 0 < (1 - x) ^ 2 * F_km k m
        (twoPointProb x 1 ((φ₀ - x) / (1 - x)) hx_mem ⟨zero_le_one, le_rfl⟩ hq₀) := by
      rw [typeIIIFScaled_eq (by omega) hm hx_mem hq₀]; exact hIII hx.1 hxφ₀.le
    exact F_km_twoPointProb_typeIII_pos_of_endpoints k m hx_mem hx1 hx.2.le hφ1 hxφ₀
      (hlead hx.1 hxφ₀.le) _ hq₀ (pos_of_mul_pos_right hsc_pos (sq_nonneg (1 - x)))
      (by rcases eq_or_lt_of_le hx.1 with rfl | hx_pos; exacts [Or.inl ⟨rfl, hφ0⟩,
        Or.inr (hI hx_pos (hx.2.le.trans hφ1))])

end TypeBounds

section Case42

private lemma F_km_4_2_typeI_pos {φ : ℝ} (hφ0 : 0 < φ) (hφ1 : φ ≤ 0.469) :
    0 < F_km 4 2 (diracProb φ ⟨hφ0.le, hφ1.trans (by norm_num)⟩) := by
  have hlog4 : Real.log ((4 : ℕ) : ℝ) = 2 * Real.log 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rcases mem_Icc_3 hφ0.le hφ1 (b := 1 / 8) (c := 1 / 4) with hφ | hφ | hφ <;>
    first
    | refine typeI_lower_quad (k := 4) (m := 2) (a := 0) (b := 1 / 8) (by decide) (by norm_num)
        (by norm_num) hφ0 hφ (by norm_num) (log_235 (1 / 8) (-3) 0 0 (by norm_num))
        (by norm_num) (log_235 (1 / 2) (-1) 0 0 (by norm_num)) (fun _ _ ↦ by norm_num)
        (fun _ _ ↦ log_235 (1 / 2) (-1) 0 0 (by norm_num))
        (forall_Ico_4 (by norm_num) (by norm_num) (by norm_num)) hlog4 rfl ?_
    | refine typeI_lower_quad (k := 4) (m := 2) (a := 1 / 8) (b := 1 / 4) (by decide) (by norm_num)
        (by norm_num) hφ0 hφ (by norm_num) (log_235 (1 / 4) (-2) 0 0 (by norm_num))
        (by norm_num) (log_235 (1 / 2) (-1) 0 0 (by norm_num)) (fun _ _ ↦ by norm_num)
        (fun _ _ ↦ log_235 (1 / 2) (-1) 0 0 (by norm_num))
        (forall_Ico_4 (by norm_num) (by norm_num) (by norm_num)) hlog4 rfl ?_
    | refine typeI_lower_quad (k := 4) (m := 2) (a := 1 / 4) (b := 0.469) (by decide) (by norm_num)
        (by norm_num) hφ0 hφ (by norm_num) (log_235 (3 / 8) (-3) 1 0 (by norm_num))
        (by norm_num) (log_235 (5 / 8) (-3) 0 1 (by norm_num))
        (rj := fun j ↦ if j = 1 then 1 / 4 else 3 / 8)
        (lrj := fun j ↦ if j = 1 then -2 * Real.log 2 else Real.log 3 - 3 * Real.log 2)
        (forall_Ico_4 (by norm_num) (by norm_num) (by norm_num)) (forall_Ico_4
          (by simp only [↓reduceIte, log_235 (1 / 4) (-2) 0 0 (by norm_num)]; push_cast; ring)
          (by simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte,
                log_235 (3 / 8) (-3) 1 0 (by norm_num)]; push_cast; ring)
          (by simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte,
                log_235 (3 / 8) (-3) 1 0 (by norm_num)]; push_cast; ring))
        (forall_Ico_4 (by norm_num) (by norm_num) (by norm_num)) hlog4 rfl ?_
  all_goals
    dsimp only [typeIQuadPos, typeIQuadCoeffs]
    rw [sum_Ico_one_four, sum_Ico_one_four, sum_Ico_one_four]
    try simp only [eq_false (by decide : (2 : ℕ) ≠ 1),
      eq_false (by decide : (3 : ℕ) ≠ 1), ite_true, ite_false]
    push_cast; refine ⟨?_, ?_, ?_⟩ <;> (ring_nf; linarith only [log_d9])

private lemma F_km_4_2_typeII_one_pos {φ : ℝ} (hφ0 : 0 < φ) (hφ1 : φ ≤ 0.469) :
    0 < F_km 4 2 (twoPointProb 0 1 φ ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      ⟨hφ0.le, hφ1.trans (by norm_num)⟩) := by
  have hn13 : -(13 / 16 : ℝ) * (4 * Real.log 3 - 2 * Real.log 5 + 1 / 324 - 2 * Real.log 2) ≤
      Real.negMulLog (13 / 16) := by
    rw [Real.negMulLog_def]; dsimp only
    rw [show Real.log (13 / 16 : ℝ) = Real.log (13 / 4 : ℝ) - 2 * Real.log 2 by
      rw [show (13 / 16 : ℝ) = (13 / 4 : ℝ) / 2 ^ 2 by norm_num,
        Real.log_div (by norm_num) (by norm_num), Real.log_pow]; norm_num]
    linarith [log_thirteen_div_four_le]
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  refine typeII_one_pos_of_bound (k := 4) (m := 2) (by decide) 0.6019 hφ0 hφ1 (by norm_num) ?_ ?_ ?_
  · rw [sum_Ico_one_four]; norm_num [Real.negMulLog_zero]
    rw [nml_235 (1 / 16) (-4) 0 0 (by norm_num), nml_235 (1 / 8) (-3) 0 0 (by norm_num)]
    push_cast; linarith only [hn13, log_d9]
  · rw [sum_Ico_one_four]; norm_num [Real.negMulLog_zero]
    rw [nml_235 (1 / 16) (-4) 0 0 (by norm_num), nml_235 (1 / 8) (-3) 0 0 (by norm_num), hlog4]
    push_cast; linarith only [nml_le_one_sub (show (0 : ℝ) < 13 / 16 by norm_num), log_d9]
  · norm_num; rw [hlog4]; linarith only [log_d9]

private lemma F_km_4_2_typeIII_pos {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 0.469) :
    0 < typeIIIFScaled 4 2 0.469 x := by
  have hs3 : -(13 / 4 : ℝ) * (4 * Real.log 3 - 2 * Real.log 5 + 1 / 324) + Real.log 2 ≤
      Real.negMulLog (2 + ((4 : ℝ) * ((4 : ℝ) - 1) / 2 - 1) / (4 : ℝ)) +
        ∑ r ∈ Finset.range (4 - 1), Real.negMulLog ((r : ℝ) / 4) := by
    rw [show 4 - 1 = 3 by rfl, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    simp only [Nat.cast_zero, zero_div, Real.negMulLog_zero, Nat.cast_one, Nat.cast_ofNat,
      zero_add, show (2 : ℝ) / 4 = 1 / 2 by norm_num, nml_235 (1 / 4) (-2) 0 0 (by norm_num),
      nml_235 (1 / 2) (-1) 0 0 (by norm_num)]
    rw [show 2 + ((4 : ℝ) * ((4 : ℝ) - 1) / 2 - 1) / (4 : ℝ) = 13 / 4 by norm_num,
      Real.negMulLog_def]; dsimp only; push_cast; linarith [log_thirteen_div_four_le]
  rcases mem_Icc_5 hx0 hx1 (b := 1 / 64) (c := 1 / 16) (d := 3 / 16) (e := 5 / 16) with
    hx | hx | hx | hx | hx <;>
    first
    | refine typeIII_235_iv 4 2 (by decide) 0.469 0 (1 / 64) hx (1 / 64) (-6) 0 0
        (9 / 4) (-2) 2 0 2 1 0 0 1 0 0 0 _ (Real.log 2) hs3 (by norm_num) ?_
    | refine typeIII_235_iv 4 2 (by decide) 0.469 (1 / 64) (1 / 16) hx (1 / 32) (-5) 0 0
        (9 / 4) (-2) 2 0 2 1 0 0 (9 / 8) (-3) 2 0 _ (Real.log 2) hs3 (by norm_num) ?_
    | refine typeIII_235_iv 4 2 (by decide) 0.469 (1 / 16) (3 / 16) hx (1 / 8) (-3) 0 0
        (9 / 4) (-2) 2 0 (9 / 5) 0 2 (-1) (5 / 4) (-2) 0 1 _ (Real.log 2) hs3 (by norm_num) ?_
    | refine typeIII_235_iv 4 2 (by decide) 0.469 (3 / 16) (5 / 16) hx (1 / 4) (-2) 0 0
        (5 / 2) (-1) 0 1 (8 / 5) 3 0 (-1) (3 / 2) (-1) 1 0 _ (Real.log 2) hs3 (by norm_num) ?_
    | refine typeIII_235_iv 4 2 (by decide) 0.469 (5 / 16) 0.469 hx (3 / 8) (-3) 1 0
        (8 / 3) 3 (-1) 0 (4 / 3) 2 (-1) 0 (9 / 5) 0 2 (-1) _ (Real.log 2) hs3 (by norm_num) ?_
  all_goals
    refine ⟨by norm_num, ?_⟩; dsimp only [typeIIICubicPos, typeIIICoeffs]; push_cast
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (ring_nf; linarith only [log_d9])

/-- Positivity of `F_{4,2}` on `M_φ` for all `0 < φ ≤ 0.469`. -/
theorem F_km_4_2_pos_of_le {φ : ℝ} (hφ0 : 0 < φ) (hφ1 : φ ≤ 0.469) :
    ∀ μ ∈ M_phi φ, 0 < F_km 4 2 μ :=
  F_km_pos_of_endpoints (by decide) (by decide) hφ0 hφ1 (by norm_num)
    (fun hψ0 hψ1 ↦ F_km_4_2_typeI_pos hψ0 hψ1) (F_km_4_2_typeII_one_pos hφ0 hφ1)
    (fun hx0 hx1 ↦ typeIIILead_nonpos_4_2 hx0 hx1) (fun hx0 hx1 ↦ F_km_4_2_typeIII_pos hx0 hx1)

/-- Weighted-frequency `0.469` lower bound for `(k, m) = (4, 2)` on `Fin n` (`\eqref{km42}`). -/
theorem km42_fin {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hinf : InfClosed (ℱ : Set (Finset (Fin n)))) (hcard : 2 ≤ ℱ.card) :
    ∃ i ∈ ℱ.biUnion id, 0.469 ≤ weightedFreq ℱ (fun _ ↦ 4) (fun _ ↦ 2) i :=
  exists_weightedFreq_ge_of_F_km_pos (fun _ ↦ by decide) (fun _ ↦ by decide) hinf hcard
    (θ := 0.469) (fun _ _ _ hφ0 hφ1 μ hμ ↦ F_km_4_2_pos_of_le hφ0 hφ1.le μ hμ)

/-- Special case `\eqref{km42}`: for any finite intersection-closed family `ℱ` of finite sets
with `|ℱ| ≥ 2`, there exists `i ∈ ⋃_{A ∈ ℱ} A` with `fᵢ(1 / 2) ≥ 0.469`
(`arXiv:2305.19338v1`, Section 1, lines 226–229). -/
theorem km42 {α : Type*} [DecidableEq α] {ℱ : Finset (Finset α)}
    (hinf : InfClosed (ℱ : Set (Finset α))) (hcard : 2 ≤ ℱ.card) :
    ∃ i ∈ ℱ.biUnion id,
      (0.469 : ℝ) ≤
        (∑ A ∈ ℱ with i ∉ A, (1 / 2 : ℝ) ^ A.card) / ∑ A ∈ ℱ, (1 / 2 : ℝ) ^ A.card := by
  obtain ⟨_, e, ℱ', hinf', hcard', hratio⟩ := groundEquiv_pow_ratio ℱ hinf hcard (1 / 2)
  obtain ⟨j, _, hfreq⟩ := km42_fin hinf' hcard'
  rw [weightedFreq_def] at hfreq
  have hpow : (0.469 : ℝ) ≤
      (∑ B ∈ ℱ' with j ∉ B, (1 / 2 : ℝ) ^ B.card) / ∑ B ∈ ℱ', (1 / 2 : ℝ) ^ B.card := by
    simpa only [Finset.prod_const,
      (show ((2 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) = 1 / 2 by norm_num)] using hfreq
  exact ⟨(e j).1, (e j).2, (hratio j) ▸ hpow⟩

end Case42

section Case53

private lemma typeI_5_3_iv (a b : ℝ) {φ rφ lrφ : ℝ} (hab : a ≤ b) (hb : b ≤ 0.385) (hφ0 : 0 < φ)
    (hφ : φ ∈ Set.Icc a b) (hrφ : 0 < rφ) (hlrφ : Real.log rφ = lrφ)
    (hquad : typeIQuadPos 5 a b rφ lrφ (2 / 5) (Real.log 2 - Real.log 5)
      (Real.log 5) (Real.log 3) (fun _ ↦ 2 / 5) (fun _ ↦ Real.log 2 - Real.log 5)) :
    0 < F_km 5 3 (diracProb φ ⟨hφ0.le, (hφ.2.trans hb).trans (by norm_num)⟩) := by
  have hlog25 : Real.log (2 / 5 : ℝ) = Real.log 2 - Real.log 5 :=
    Real.log_div (by norm_num) (by norm_num)
  refine typeI_lower_quad (k := 5) (m := 3) (by decide) hab (by linarith) hφ0 hφ hrφ hlrφ
    (by norm_num) hlog25 (fun _ _ ↦ by norm_num) (fun _ _ ↦ hlog25)
    (forall_Ico_5 (by linarith) (by linarith) (by linarith) (by linarith))
    (by norm_num) (by norm_num) hquad

private lemma F_km_5_3_typeI_pos {φ : ℝ} (hφ0 : 0 < φ) (hφ1 : φ ≤ 0.385) :
    0 < F_km 5 3 (diracProb φ ⟨hφ0.le, hφ1.trans (by norm_num)⟩) := by
  rcases mem_Icc_3 hφ0.le hφ1 (b := 1 / 8) (c := 1 / 4) with hφ | hφ | hφ <;>
    first
    | refine typeI_5_3_iv 0 (1 / 8) (by norm_num) (by norm_num) hφ0 hφ (by norm_num)
        (log_235 (1 / 8) (-3) 0 0 (by norm_num)) ?_
    | refine typeI_5_3_iv (1 / 8) (1 / 4) (by norm_num) (by norm_num) hφ0 hφ (by norm_num)
        (log_235 (1 / 4) (-2) 0 0 (by norm_num)) ?_
    | refine typeI_5_3_iv (1 / 4) 0.385 (by norm_num) (by norm_num) hφ0 hφ (by norm_num)
        (log_235 (3 / 8) (-3) 1 0 (by norm_num)) ?_
  all_goals
    dsimp only [typeIQuadPos, typeIQuadCoeffs]
    rw [sum_Ico_one_five, sum_Ico_one_five, sum_Ico_one_five]; push_cast
    refine ⟨?_, ?_, ?_⟩ <;> (ring_nf; linarith only [log_d9])

private lemma F_km_5_3_typeII_one_pos {φ : ℝ} (hφ0 : 0 < φ) (hφ1 : φ ≤ 0.385) :
    0 < F_km 5 3 (twoPointProb 0 1 φ ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      ⟨hφ0.le, hφ1.trans (by norm_num)⟩) := by
  have hn19 : -(19 / 25 : ℝ) * (5 * Real.log 3 - 6 * Real.log 2 + 1 / 1215 - Real.log 5) ≤
      Real.negMulLog (19 / 25) := by
    rw [Real.negMulLog_def]; dsimp only
    rw [show Real.log (19 / 25 : ℝ) = Real.log (19 / 5 : ℝ) - Real.log 5 by
      rw [show (19 / 25 : ℝ) = (19 / 5 : ℝ) / 5 by norm_num,
        Real.log_div (by norm_num) (by norm_num)]]
    linarith [log_nineteen_div_five_le]
  refine typeII_one_pos_of_bound (k := 5) (m := 3) (by decide) 0.7938 hφ0 hφ1 (by norm_num) ?_ ?_ ?_
  · rw [sum_Ico_one_five]; norm_num [Real.negMulLog_zero]
    rw [nml_235 (1 / 25) 0 0 (-2) (by norm_num), nml_235 (2 / 25) 1 0 (-2) (by norm_num),
      nml_235 (3 / 25) 0 1 (-2) (by norm_num)]; push_cast; linarith only [hn19, log_d9]
  · rw [sum_Ico_one_five]; norm_num [Real.negMulLog_zero]
    rw [nml_235 (1 / 25) 0 0 (-2) (by norm_num), nml_235 (2 / 25) 1 0 (-2) (by norm_num),
      nml_235 (3 / 25) 0 1 (-2) (by norm_num)]
    push_cast; linarith only [nml_le_one_sub (show (0 : ℝ) < 19 / 25 by norm_num), log_d9]
  · norm_num; linarith only [log_d9]

private lemma F_km_5_3_typeIII_pos {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 0.385) :
    0 < typeIIIFScaled 5 3 0.385 x := by
  have hs3 : -(19 / 5 : ℝ) * (5 * Real.log 3 - 6 * Real.log 2 + 1 / 1215) +
        (6 / 5 * Real.log 5 - 2 / 5 * Real.log 2 - 3 / 5 * Real.log 3) ≤
      Real.negMulLog (2 + ((5 : ℝ) * ((5 : ℝ) - 1) / 2 - 1) / (5 : ℝ)) +
        ∑ r ∈ Finset.range (5 - 1), Real.negMulLog ((r : ℝ) / 5) := by
    rw [show 5 - 1 = 4 by rfl, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    simp only [Nat.cast_zero, zero_div, Real.negMulLog_zero, Nat.cast_one, Nat.cast_ofNat,
      zero_add, nml_235 (1 / 5) 0 0 (-1) (by norm_num), nml_235 (2 / 5) 1 0 (-1) (by norm_num),
      nml_235 (3 / 5) 0 1 (-1) (by norm_num)]
    rw [show 2 + ((5 : ℝ) * ((5 : ℝ) - 1) / 2 - 1) / (5 : ℝ) = 19 / 5 by norm_num,
      Real.negMulLog_def]; dsimp only; push_cast; linarith [log_nineteen_div_five_le]
  have hkm : Real.log 5 - Real.log 3 ≤ Real.log (((5 : ℕ) : ℝ) / (3 : ℕ)) := by
    rw [Real.log_div (by norm_num) (by norm_num)]; norm_num
  rcases mem_Icc_4 hx0 hx1 (b := 1 / 64) (c := 1 / 16) (d := 3 / 16) with hx | hx | hx | hx <;>
    first
    | refine typeIII_235_iv 5 3 (by decide) 0.385 0 (1 / 64) hx (1 / 64) (-6) 0 0 2 1 0 0
        2 1 0 0 1 0 0 0 _ (Real.log 5 - Real.log 3) hs3 hkm ?_
    | refine typeIII_235_iv 5 3 (by decide) 0.385 (1 / 64) (1 / 16) hx (1 / 32) (-5) 0 0
        2 1 0 0 2 1 0 0 (9 / 8) (-3) 2 0 _ (Real.log 5 - Real.log 3) hs3 hkm ?_
    | refine typeIII_235_iv 5 3 (by decide) 0.385 (1 / 16) (3 / 16) hx (1 / 8) (-3) 0 0
        (9 / 4) (-2) 2 0 (9 / 5) 0 2 (-1) (4 / 3) 2 (-1) 0 _ (Real.log 5 - Real.log 3) hs3 hkm ?_
    | refine typeIII_235_iv 5 3 (by decide) 0.385 (3 / 16) 0.385 hx (9 / 32) (-5) 2 0
        (5 / 2) (-1) 0 1 (3 / 2) (-1) 1 0 (5 / 3) 0 (-1) 1 _ (Real.log 5 - Real.log 3) hs3 hkm ?_
  all_goals
    refine ⟨by norm_num, ?_⟩; dsimp only [typeIIICubicPos, typeIIICoeffs]; push_cast
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (ring_nf; linarith only [log_d9])

/-- Positivity of `F_{5,3}` on `M_φ` for all `0 < φ ≤ 0.385`. -/
theorem F_km_5_3_pos_of_le {φ : ℝ} (hφ0 : 0 < φ) (hφ1 : φ ≤ 0.385) :
    ∀ μ ∈ M_phi φ, 0 < F_km 5 3 μ :=
  F_km_pos_of_endpoints (by decide) (by decide) hφ0 hφ1 (by norm_num)
    (fun hψ0 hψ1 ↦ F_km_5_3_typeI_pos hψ0 hψ1) (F_km_5_3_typeII_one_pos hφ0 hφ1)
    (fun hx0 hx1 ↦ typeIIILead_nonpos_5_3 hx0 hx1) (fun hx0 hx1 ↦ F_km_5_3_typeIII_pos hx0 hx1)

/-- Weighted-frequency `0.385` lower bound for `(k, m) = (5, 3)` on `Fin n` (`\eqref{km53}`). -/
theorem km53_fin {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hinf : InfClosed (ℱ : Set (Finset (Fin n)))) (hcard : 2 ≤ ℱ.card) :
    ∃ i ∈ ℱ.biUnion id, 0.385 ≤ weightedFreq ℱ (fun _ ↦ 5) (fun _ ↦ 3) i :=
  exists_weightedFreq_ge_of_F_km_pos (fun _ ↦ by decide) (fun _ ↦ by decide) hinf hcard
    (θ := 0.385) (fun _ _ _ hφ0 hφ1 μ hμ ↦ F_km_5_3_pos_of_le hφ0 hφ1.le μ hμ)

/-- Special case `\eqref{km53}`: for any finite intersection-closed family `ℱ` of finite sets
with `|ℱ| ≥ 2`, there exists `i ∈ ⋃_{A ∈ ℱ} A` with `fᵢ(3 / 5) ≥ 0.385`
(`arXiv:2305.19338v1`, Section 1, lines 230–233). -/
theorem km53 {α : Type*} [DecidableEq α] {ℱ : Finset (Finset α)}
    (hinf : InfClosed (ℱ : Set (Finset α))) (hcard : 2 ≤ ℱ.card) :
    ∃ i ∈ ℱ.biUnion id,
      (0.385 : ℝ) ≤
        (∑ A ∈ ℱ with i ∉ A, (3 / 5 : ℝ) ^ A.card) / ∑ A ∈ ℱ, (3 / 5 : ℝ) ^ A.card := by
  obtain ⟨_, e, ℱ', hinf', hcard', hratio⟩ := groundEquiv_pow_ratio ℱ hinf hcard (3 / 5)
  obtain ⟨j, _, hfreq⟩ := km53_fin hinf' hcard'
  rw [weightedFreq_def] at hfreq
  have hpow : (0.385 : ℝ) ≤
      (∑ B ∈ ℱ' with j ∉ B, (3 / 5 : ℝ) ^ B.card) / ∑ B ∈ ℱ', (3 / 5 : ℝ) ^ B.card := by
    simpa only [Finset.prod_const,
      (show ((3 : ℕ) : ℝ) / ((5 : ℕ) : ℝ) = 3 / 5 by norm_num)] using hfreq
  exact ⟨(e j).1, (e j).2, (hratio j) ▸ hpow⟩

end Case53

end Papers.arxiv_2305_19338
