module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhangchi Chen, Dinh Tuan Huynh, Song-Yan
   Xie, "Universal Entire Curves in Projective Spaces with Slow Growth", arXiv:2304.04929,
   https://arxiv.org/abs/2304.04929, DOI: https://doi.org/10.1007/s12220-023-01368-w. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Nevanlinna.ProjectiveCurve
public import Papers.arxiv_2304_04929.Defs
public import Papers.arxiv_2304_04929.RungeApprox
public import Papers.arxiv_2304_04929.Separation

import PaperLib.Topology.ComplexProjectiveSpace.FubiniStudy.Metric
import PaperLib.Topology.Instances.AddCircle
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Data.Nat.Pairing
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Universality and Directional Hypercyclicity of the Patched Curve

This module formalizes Sections 3.1–3.2, Lemma 3.2, and the Costakis–Sambarino directional
hypercyclicity theorem at the end of Section 3.4 of Chen–Huynh–Xie (`arXiv:2304.04929`).

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), we establish:
1. Analyticity of the punctured error series `patchedError g a k j` on each closed model disc
   `closedBall (a k) (modelRadius δ C k)` (`analyticOnNhd_patchedError_closedBall`).
2. Canonical exterior decay constants `canonDecayDelta`, `canonDecayC` and rational model tuples
   `polyModelTuple` from dominant-degree tuples (`isModelDecayBound_of_dominantTuples`).
3. A countable enumeration `(modelTupleEnum, modelAngleEnum)` of
   `\mathscr{A} = \mathscr{R}_{\mathrm{cop}} \times \mathbb{Z}_+ \times E'` visiting every pair
   `(p, θ)` infinitely often, with arbitrarily large model radii along constant-`p` fibers.
4. The disc approximation bridge `patchedCurve_shift_approx_on_closedBall` for the patched entire
   curve `patchedCurve`.
5. Lemma 3.2 (`isUniversalCurve_patchedCurve`) and simultaneous Costakis–Sambarino directional
   hypercyclicity (`isHypercyclicTranslation_patchedCurve`) for rational and irrational step sizes
   `r > 0` along directions `θ ∈ E`.

## Main declarations

* `Papers.arxiv_2304_04929.analyticOnNhd_patchedError_closedBall`
* `Papers.arxiv_2304_04929.polyModelTuple`, `Papers.arxiv_2304_04929.canonDecayDelta`,
  `Papers.arxiv_2304_04929.canonDecayC`,
  `Papers.arxiv_2304_04929.isModelDecayBound_of_dominantTuples`
* `Papers.arxiv_2304_04929.dirSet`, `Papers.arxiv_2304_04929.modelTupleEnum`,
  `Papers.arxiv_2304_04929.modelAngleEnum`,
  `Papers.arxiv_2304_04929.exists_ge_modelTupleEnum_eq`
* `Papers.arxiv_2304_04929.patchedCurve`,
  `Papers.arxiv_2304_04929.patchedCurve_shift_approx_on_closedBall`
* `Papers.arxiv_2304_04929.isUniversalCurve_patchedCurve`,
  `Papers.arxiv_2304_04929.isHypercyclicTranslation_patchedCurve`

## Source correspondence

* Section 3.1 (`universal-mero.tex`, lines 182–240): `polyModelTuple`, `canonDecayDelta`,
  `canonDecayC`, `dirSet`, `modelTupleEnum`, `modelAngleEnum`, `exists_ge_modelTupleEnum_eq`.
* Section 3.2 & Lemma 3.2 (`universal-mero.tex`, lines 242–335):
  `analyticOnNhd_patchedError_closedBall`, `patchedCurve`,
  `patchedCurve_shift_approx_on_closedBall`, `isUniversalCurve_patchedCurve`.
* Section 3.4 end (`universal-mero.tex`, lines 498–500):
  `isHypercyclicTranslation_patchedCurve`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_04929

open scoped Topology

/-! ### 1. Analyticity of Punctured Error Inside Each Model Disc -/

section PuncturedErrorAnalyticity

private lemma analyticAt_finset_sum' {ι : Type*} {s : Finset ι} {f : ι → ℂ → ℂ} {z : ℂ}
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) z) :
    AnalyticAt ℂ (fun w ↦ ∑ i ∈ s, f i w) z := by
  classical
  induction s using Finset.induction with
  | empty => simp [analyticAt_const]
  | @insert a s has ih =>
    have hsum : (fun w ↦ ∑ i ∈ insert a s, f i w) = fun w ↦ f a w + ∑ i ∈ s, f i w := by
      ext w
      exact Finset.sum_insert has
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

/-- Under `IsModelDecayBound` and `IsWellSeparatedCenters`, the punctured error series
`patchedError g a k j` is analytic on the closed model disc
`closedBall (a k) (modelRadius δ C k)`. -/
theorem analyticOnNhd_patchedError_closedBall {n : ℕ} {g : ℕ → Fin n → ℂ → ℂ} {δ C : ℕ → ℝ}
    {a : ℕ → ℂ} (hg : IsModelDecayBound g δ C)
    (ha : IsWellSeparatedCenters (modelRadius δ C) a) (k : ℕ) (j : Fin n) :
    AnalyticOnNhd ℂ (patchedError g a k j)
      (Metric.closedBall (a k) (modelRadius δ C k)) := by
  classical
  let M₀ : ℝ := ‖a k‖ + modelRadius δ C k + 1
  obtain ⟨K₀, hK₀⟩ :=
    (Filter.tendsto_atTop_atTop.mp (tendsto_norm_center_sub_radius_atTop ha)) (M₀ + 1)
  let K : ℕ := max (k + 1) K₀
  have hkK : k < K := lt_of_lt_of_le (Nat.lt_succ_self k) (le_max_left _ _)
  have hKM : M₀ < ‖a K‖ - modelRadius δ C K := by
    have hle := hK₀ K (le_max_right _ _)
    linarith
  obtain ⟨hTail_an, hTail_sum⟩ := analyticOnNhd_patchedTail_closedBall hg ha hKM j
  let F : ℂ → ℂ := fun w ↦
    (∑ ℓ ∈ (Finset.range K).erase k, g ℓ j (w - a ℓ)) + patchedTail g a K j w
  intro z hz
  have hz_norm : ‖z‖ < M₀ := by
    have hzk : ‖z - a k‖ ≤ modelRadius δ C k := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have htri : ‖z‖ ≤ ‖z - a k‖ + ‖a k‖ := by
      simpa [sub_add_cancel] using norm_add_le (z - a k) (a k)
    dsimp [M₀]
    linarith
  have hz_ball : z ∈ Metric.ball (0 : ℂ) M₀ := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hz_norm
  have hEq : patchedError g a k j =ᶠ[𝓝 z] F := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz_ball] with w hw
    have hw_cb : w ∈ Metric.closedBall (0 : ℂ) M₀ := Metric.ball_subset_closedBall hw
    have hsum : Summable (fun ℓ ↦ g ℓ j (w - a ℓ)) := by
      rw [← summable_nat_add_iff K]
      simpa [Nat.add_comm] using hTail_sum w hw_cb
    have h1 := patchedCoord_eq_sum_add_patchedTail K hsum
    have h2 := patchedCoord_eq_add_patchedError_of_summable k hsum
    have hsplit : ∑ ℓ ∈ Finset.range K, g ℓ j (w - a ℓ) =
        g k j (w - a k) + ∑ ℓ ∈ (Finset.range K).erase k, g ℓ j (w - a ℓ) :=
      (Finset.add_sum_erase (Finset.range K) (fun ℓ ↦ g ℓ j (w - a ℓ))
        (Finset.mem_range.mpr hkK)).symm
    dsimp [F]
    linear_combination h1 - h2 + hsplit
  have hF_an : AnalyticAt ℂ F z := by
    refine AnalyticAt.add ?_ (hTail_an z (Metric.ball_subset_closedBall hz_ball))
    refine analyticAt_finset_sum' fun ℓ hℓ ↦ ?_
    have hℓ_ne : ℓ ≠ k := (Finset.mem_erase.mp hℓ).1
    have hrad : modelRadius δ C ℓ ≤ ‖z - a ℓ‖ := by
      rcases lt_or_gt_of_ne hℓ_ne with hlt | hgt
      · have hdist := radius_mul_lt_norm_sub_of_lt ha hlt hz
        have hRℓ_pos : 0 < modelRadius δ C ℓ := modelRadius_pos (hg.delta_pos ℓ) (hg.C_pos ℓ)
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le ℓ) hlt)
        have hpow2 : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
          exact_mod_cast Nat.one_le_pow (k + 1) 2 (by norm_num)
        have h1 : modelRadius δ C ℓ ≤ modelRadius δ C ℓ * (k : ℝ) :=
          le_mul_of_one_le_right hRℓ_pos.le hk1
        have h2 : modelRadius δ C ℓ * (k : ℝ) ≤
            modelRadius δ C ℓ * (k : ℝ) * (2 : ℝ) ^ (k + 1) :=
          le_mul_of_one_le_right (mul_nonneg hRℓ_pos.le (by positivity)) hpow2
        exact (h1.trans h2).trans hdist.le
      · exact (radius_lt_norm_sub_of_gt ha hgt hz).le
    have hδℓ : δ ℓ < ‖z - a ℓ‖ := (delta_lt_modelRadius (hg.C_pos ℓ)).trans_le hrad
    exact AnalyticAt.comp (f := fun w ↦ w - a ℓ) (g := g ℓ j)
      (hg.analytic_outside ℓ j (z - a ℓ) hδℓ) (analyticAt_id.sub analyticAt_const)
  exact hF_an.congr hEq.symm

end PuncturedErrorAnalyticity

/-! ### 2. Canonical Model Decay Data from Polynomial Tuples -/

section CanonicalDecay

/-- Affine rational function tuple `(p 1 / p 0, ..., p n / p 0)` associated to a polynomial tuple
`p : Fin (n + 1) → Polynomial ℂ`. -/
noncomputable def polyModelTuple {n : ℕ} (p : Fin (n + 1) → Polynomial ℂ) : Fin n → ℂ → ℂ :=
  fun j z ↦ (p j.succ).eval z / (p 0).eval z

/-- Unapplied unfolding lemma for `polyModelTuple`. -/
theorem polyModelTuple_def {n : ℕ} (p : Fin (n + 1) → Polynomial ℂ) :
    polyModelTuple p = fun j z ↦ (p j.succ).eval z / (p 0).eval z := by
  rfl

/-- Evaluation lemma for `polyModelTuple`. -/
@[simp]
theorem polyModelTuple_apply {n : ℕ} (p : Fin (n + 1) → Polynomial ℂ) (j : Fin n) (z : ℂ) :
    polyModelTuple p j z = (p j.succ).eval z / (p 0).eval z := by
  rfl

/-- Canonical exterior analyticity radius `δ > 0` for a dominant-degree polynomial tuple `p`. -/
noncomputable def canonDecayDelta {n : ℕ} (p : Fin (n + 1) → Polynomial ℂ) : ℝ := by
  classical
  exact if h : IsDominantDegreeTuple p then
    Classical.choose (exists_decay_bound_of_isDominantDegreeTuple h)
  else 1

/-- Canonical exterior decay constant `C > 0` for a dominant-degree polynomial tuple `p`. -/
noncomputable def canonDecayC {n : ℕ} (p : Fin (n + 1) → Polynomial ℂ) : ℝ := by
  classical
  exact if h : IsDominantDegreeTuple p then
    Classical.choose (Classical.choose_spec (exists_decay_bound_of_isDominantDegreeTuple h))
  else 1

/-- Positivity of `canonDecayDelta p`. -/
theorem canonDecayDelta_pos {n : ℕ} (p : Fin (n + 1) → Polynomial ℂ) :
    0 < canonDecayDelta p := by
  classical
  dsimp [canonDecayDelta]
  split_ifs with h
  · exact (Classical.choose_spec (Classical.choose_spec
      (exists_decay_bound_of_isDominantDegreeTuple h))).1
  · exact zero_lt_one

/-- Positivity of `canonDecayC p`. -/
theorem canonDecayC_pos {n : ℕ} (p : Fin (n + 1) → Polynomial ℂ) :
    0 < canonDecayC p := by
  classical
  dsimp [canonDecayC]
  split_ifs with h
  · exact (Classical.choose_spec (Classical.choose_spec
      (exists_decay_bound_of_isDominantDegreeTuple h))).2.1
  · exact zero_lt_one

/-- Canonical exterior decay, nonvanishing, analyticity, and meromorphicity specification for a
dominant-degree polynomial tuple `p`. -/
theorem canonDecay_spec {n : ℕ} {p : Fin (n + 1) → Polynomial ℂ}
    (hp : IsDominantDegreeTuple p) :
    (∀ z : ℂ, canonDecayDelta p < ‖z‖ → (p 0).eval z ≠ 0) ∧
      (∀ j : Fin n, Meromorphic (polyModelTuple p j)) ∧
      (∀ j : Fin n, ∀ z : ℂ, canonDecayDelta p < ‖z‖ →
        AnalyticAt ℂ (polyModelTuple p j) z ∧
        ‖polyModelTuple p j z‖ < canonDecayC p / ‖z‖) := by
  classical
  have hspec := Classical.choose_spec (Classical.choose_spec
    (exists_decay_bound_of_isDominantDegreeTuple hp))
  have hδ : canonDecayDelta p =
      Classical.choose (exists_decay_bound_of_isDominantDegreeTuple hp) := by
    dsimp [canonDecayDelta]
    split_ifs
    rfl
  have hC : canonDecayC p =
      Classical.choose
        (Classical.choose_spec (exists_decay_bound_of_isDominantDegreeTuple hp)) := by
    dsimp [canonDecayC]
    split_ifs
    rfl
  rw [hδ, hC]
  simpa only [polyModelTuple_def] using hspec.2.2

/-- Every sequence of dominant-degree polynomial tuples satisfies `IsModelDecayBound` with the
canonical parameters `canonDecayDelta` and `canonDecayC`. -/
theorem isModelDecayBound_of_dominantTuples {n : ℕ} {P : ℕ → Fin (n + 1) → Polynomial ℂ}
    (hP : ∀ k, IsDominantDegreeTuple (P k)) :
    IsModelDecayBound (fun k ↦ polyModelTuple (P k)) (fun k ↦ canonDecayDelta (P k))
      (fun k ↦ canonDecayC (P k)) where
  delta_pos k := canonDecayDelta_pos (P k)
  C_pos k := canonDecayC_pos (P k)
  meromorphic k j := (canonDecay_spec (hP k)).2.1 j
  analytic_outside k j z hz := ((canonDecay_spec (hP k)).2.2 j z hz).1
  norm_lt_div k j z hz := ((canonDecay_spec (hP k)).2.2 j z hz).2

end CanonicalDecay

/-! ### 3. Countable Enumeration of Model Tuples and Angles -/

section Enumeration

/-- Nonempty direction set associated to `E : Set ℝ`: equal to `E` when `E` is nonempty and `{0}`
otherwise. -/
noncomputable def dirSet (E : Set ℝ) : Set ℝ := by
  classical
  exact if E.Nonempty then E else {0}

/-- When `E` is nonempty, `dirSet E = E`. -/
@[simp]
theorem dirSet_eq_self {E : Set ℝ} (hE : E.Nonempty) : dirSet E = E := by
  classical
  change (if E.Nonempty then E else {0}) = E
  exact ite_eq_left_iff.mpr fun hnot ↦ absurd hE hnot

/-- When `E` is empty, `dirSet E = {0}`. -/
@[simp]
theorem dirSet_eq_singleton_zero {E : Set ℝ} (hE : ¬ E.Nonempty) : dirSet E = {0} := by
  classical
  change (if E.Nonempty then E else {0}) = {0}
  exact ite_eq_right_iff.mpr fun hpos ↦ absurd hpos hE

/-- `dirSet E` is always nonempty. -/
theorem dirSet_nonempty (E : Set ℝ) : (dirSet E).Nonempty := by
  by_cases hE : E.Nonempty
  · rwa [dirSet_eq_self hE]
  · simp [dirSet_eq_singleton_zero hE]

/-- `E` is always a subset of `dirSet E`. -/
theorem subset_dirSet (E : Set ℝ) : E ⊆ dirSet E := by
  intro θ hθ
  rw [dirSet_eq_self ⟨θ, hθ⟩]
  exact hθ

/-- Countability of `E` implies countability of `dirSet E`. -/
theorem countable_dirSet {E : Set ℝ} (hE : E.Countable) : (dirSet E).Countable := by
  by_cases hne : E.Nonempty
  · rwa [dirSet_eq_self hne]
  · rw [dirSet_eq_singleton_zero hne]
    exact Set.countable_singleton 0

private noncomputable def baseRationalCurveTuple (n : ℕ) :
    { p : Fin (n + 1) → Polynomial ℂ // IsRationalCurveTuple p ∧ isCoprimePolynomialTuple p } :=
  match n with
  | 0 =>
    ⟨fun _ ↦ 1,
      (isRationalCurveTuple_def _).mpr
        ⟨fun _ ↦ isGaussianRatPoly_one, (isDominantDegreeTuple_def _).mpr
          ⟨one_ne_zero, fun j ↦ j.elim0⟩⟩,
      (isCoprimePolynomialTuple_def _).mpr fun _ ↦ ⟨0, by simp⟩⟩
  | m + 1 =>
    ⟨Fin.cases Polynomial.X (fun _ ↦ 1),
      (isRationalCurveTuple_def _).mpr
        ⟨Fin.cases isGaussianRatPoly_X (fun _ ↦ isGaussianRatPoly_one),
          (isDominantDegreeTuple_def _).mpr ⟨by simp, fun j ↦ by simp⟩⟩,
      (isCoprimePolynomialTuple_def _).mpr fun _ ↦
        ⟨1, by rw [← Fin.succ_zero_eq_one, Fin.cases_succ]; simp⟩⟩

private lemma countable_rcop (n : ℕ) :
    Countable { p : Fin (n + 1) → Polynomial ℂ //
      IsRationalCurveTuple p ∧ isCoprimePolynomialTuple p } := by
  have : Countable { p : Fin (n + 1) → Polynomial ℂ // IsRationalCurveTuple p } :=
    countable_isRationalCurveTuple n
  refine Function.Injective.countable
    (f := fun x : { p : Fin (n + 1) → Polynomial ℂ //
        IsRationalCurveTuple p ∧ isCoprimePolynomialTuple p } ↦
      (⟨x.1, x.2.1⟩ : { p : Fin (n + 1) → Polynomial ℂ // IsRationalCurveTuple p })) ?_
  intro x y h
  exact Subtype.ext (congrArg (fun z : { p : Fin (n + 1) → Polynomial ℂ //
    IsRationalCurveTuple p } ↦ z.1) h)

private noncomputable def enumPair (n : ℕ) (E : Set ℝ) :
    ℕ → { p : Fin (n + 1) → Polynomial ℂ //
        IsRationalCurveTuple p ∧ isCoprimePolynomialTuple p } × dirSet E := by
  classical
  exact if hE : E.Countable then
    let : Countable (dirSet E) := (countable_dirSet hE).to_subtype
    let : Countable { p : Fin (n + 1) → Polynomial ℂ //
        IsRationalCurveTuple p ∧ isCoprimePolynomialTuple p } := countable_rcop n
    let : Nonempty { p : Fin (n + 1) → Polynomial ℂ //
        IsRationalCurveTuple p ∧ isCoprimePolynomialTuple p } := ⟨baseRationalCurveTuple n⟩
    let : Nonempty (dirSet E) := ⟨⟨Classical.choose (dirSet_nonempty E),
      Classical.choose_spec (dirSet_nonempty E)⟩⟩
    Classical.choose (exists_surjective_nat
      ({ p : Fin (n + 1) → Polynomial ℂ //
          IsRationalCurveTuple p ∧ isCoprimePolynomialTuple p } × dirSet E))
  else
    fun _ ↦ (baseRationalCurveTuple n,
      ⟨Classical.choose (dirSet_nonempty E), Classical.choose_spec (dirSet_nonempty E)⟩)

/-- Countable enumeration of the polynomial curve tuples in `\mathscr{R}_{\mathrm{cop}}`
paired with `ℤ₊ × dirSet E`. -/
noncomputable def modelTupleEnum (n : ℕ) (E : Set ℝ) (k : ℕ) : Fin (n + 1) → Polynomial ℂ :=
  (enumPair n E (Nat.unpair k).1).1.1

/-- Countable enumeration of the direction angles in `dirSet E` paired with
`\mathscr{R}_{\mathrm{cop}} × ℤ₊`. -/
noncomputable def modelAngleEnum (n : ℕ) (E : Set ℝ) (k : ℕ) : ℝ :=
  (enumPair n E (Nat.unpair k).1).2.1

/-- Every enumerated polynomial tuple belongs to `\mathscr{R}`. -/
theorem isRationalCurveTuple_modelTupleEnum (n : ℕ) (E : Set ℝ) (k : ℕ) :
    IsRationalCurveTuple (modelTupleEnum n E k) :=
  (enumPair n E (Nat.unpair k).1).1.2.1

/-- Every enumerated polynomial tuple is globally coprime. -/
theorem isCoprimePolynomialTuple_modelTupleEnum (n : ℕ) (E : Set ℝ) (k : ℕ) :
    isCoprimePolynomialTuple (modelTupleEnum n E k) :=
  (enumPair n E (Nat.unpair k).1).1.2.2

/-- Every enumerated angle belongs to `dirSet E`. -/
theorem modelAngleEnum_mem (n : ℕ) (E : Set ℝ) (k : ℕ) :
    modelAngleEnum n E k ∈ dirSet E :=
  (enumPair n E (Nat.unpair k).1).2.2

/-- Every pair `(p, θ)` in `\mathscr{R}_{\mathrm{cop}} × dirSet E` appears at arbitrarily large
indices `k ≥ k₀` in `(modelTupleEnum n E, modelAngleEnum n E)` when `E` is countable. -/
theorem exists_ge_modelTupleEnum_eq (n : ℕ) {E : Set ℝ} (hE : E.Countable)
    {p : Fin (n + 1) → Polynomial ℂ} (hp_rat : IsRationalCurveTuple p)
    (hp_cop : isCoprimePolynomialTuple p) {θ : ℝ} (hθ : θ ∈ dirSet E) (k₀ : ℕ) :
    ∃ k ≥ k₀, modelTupleEnum n E k = p ∧ modelAngleEnum n E k = θ := by
  classical
  let : Countable (dirSet E) := (countable_dirSet hE).to_subtype
  let : Countable { q : Fin (n + 1) → Polynomial ℂ //
      IsRationalCurveTuple q ∧ isCoprimePolynomialTuple q } := countable_rcop n
  let : Nonempty { q : Fin (n + 1) → Polynomial ℂ //
      IsRationalCurveTuple q ∧ isCoprimePolynomialTuple q } := ⟨baseRationalCurveTuple n⟩
  let : Nonempty (dirSet E) := ⟨⟨Classical.choose (dirSet_nonempty E),
    Classical.choose_spec (dirSet_nonempty E)⟩⟩
  have hsurj : Function.Surjective (enumPair n E) := by
    dsimp [enumPair]
    split_ifs
    exact Classical.choose_spec (exists_surjective_nat
      ({ q : Fin (n + 1) → Polynomial ℂ //
          IsRationalCurveTuple q ∧ isCoprimePolynomialTuple q } × dirSet E))
  obtain ⟨m, hm⟩ := hsurj (⟨p, hp_rat, hp_cop⟩, ⟨θ, hθ⟩)
  refine ⟨Nat.pair m k₀, Nat.right_le_pair m k₀, ?_, ?_⟩
  · have h1 := congrArg (fun x ↦ x.1.1) hm
    simpa [modelTupleEnum, Nat.unpair_pair] using h1
  · have h2 := congrArg (fun x ↦ x.2.1) hm
    simpa [modelAngleEnum, Nat.unpair_pair] using h2

/-- Along any constant-`p` subsequence of the canonical enumeration `(modelTupleEnum n E)`,
`(1 / 2) ^ k` becomes arbitrarily small and `modelRadius` becomes arbitrarily large. -/
theorem exists_ge_modelTupleEnum_eq_and_bounds (n : ℕ) {E : Set ℝ} (hE : E.Countable)
    {p : Fin (n + 1) → Polynomial ℂ} (hp_rat : IsRationalCurveTuple p)
    (hp_cop : isCoprimePolynomialTuple p) {θ : ℝ} (hθ : θ ∈ dirSet E) (k₀ : ℕ)
    {η : ℝ} (hη : 0 < η) (M : ℝ) :
    ∃ k ≥ k₀, modelTupleEnum n E k = p ∧ modelAngleEnum n E k = θ ∧
      (1 / 2 : ℝ) ^ k ≤ η ∧
      M < modelRadius (fun m ↦ canonDecayDelta (modelTupleEnum n E m))
        (fun m ↦ canonDecayC (modelTupleEnum n E m)) k := by
  have htend_half : Filter.Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) Filter.atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨k₁, hk₁⟩ := Metric.tendsto_atTop.mp htend_half η hη
  have htend_pow : Filter.Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ (m + 1)) Filter.atTop Filter.atTop := by
    refine Filter.Tendsto.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
      (Filter.tendsto_add_atTop_nat 1)
  have hC_pos : 0 < canonDecayC p := canonDecayC_pos p
  obtain ⟨k₂, hk₂⟩ :=
    (Filter.tendsto_atTop_atTop.mp (htend_pow.atTop_mul_const hC_pos)) (M + 1)
  obtain ⟨k, hk_ge, hkp, hkθ⟩ :=
    exists_ge_modelTupleEnum_eq n hE hp_rat hp_cop hθ (max k₀ (max k₁ k₂))
  have hk0 : k₀ ≤ k := (le_max_left _ _).trans hk_ge
  have hk1 : k₁ ≤ k := ((le_max_left _ _).trans (le_max_right _ _)).trans hk_ge
  have hk2 : k₂ ≤ k := ((le_max_right _ _).trans (le_max_right _ _)).trans hk_ge
  refine ⟨k, hk0, hkp, hkθ, ?_, ?_⟩
  · have hdist := hk₁ k hk1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
    exact hdist.le
  · rw [modelRadius_def, hkp]
    have hM1 : M + 1 ≤ (2 : ℝ) ^ (k + 1) * canonDecayC p := hk₂ k hk2
    linarith [canonDecayDelta_pos p]

end Enumeration

/-! ### 4. Disc Approximation Bridge on `closedBall 0 N` -/

section DiscApproximation

/-- Entire projective curve obtained by lifting the patched meromorphic coordinate tuple
`patchedCoord g a`. -/
noncomputable def patchedCurve {n : ℕ} {g : ℕ → Fin n → ℂ → ℂ} {δ C : ℕ → ℝ} {a : ℕ → ℂ}
    (hg : IsModelDecayBound g δ C) (ha : IsWellSeparatedCenters (modelRadius δ C) a) :
    ValueDistribution.EntireCurve n :=
  (ValueDistribution.ofMeromorphicTuple (patchedCoord g a)
    (fun j ↦ meromorphic_patchedCoord hg ha j)).1

/-- Definitional unfolding of `patchedCurve`. -/
theorem patchedCurve_def {n : ℕ} {g : ℕ → Fin n → ℂ → ℂ} {δ C : ℕ → ℝ} {a : ℕ → ℂ}
    (hg : IsModelDecayBound g δ C) (ha : IsWellSeparatedCenters (modelRadius δ C) a) :
    patchedCurve hg ha =
      (ValueDistribution.ofMeromorphicTuple (patchedCoord g a)
        (fun j ↦ meromorphic_patchedCoord hg ha j)).1 := by
  rfl

/-- At every point `z` where all `patchedCoord g a j` are analytic, `patchedCurve hg ha z` equals
`affineParam 0 (fun j ↦ patchedCoord g a j z)`. -/
theorem patchedCurve_apply_of_analyticAt {n : ℕ} {g : ℕ → Fin n → ℂ → ℂ} {δ C : ℕ → ℝ}
    {a : ℕ → ℂ} (hg : IsModelDecayBound g δ C)
    (ha : IsWellSeparatedCenters (modelRadius δ C) a) {z : ℂ}
    (hz : ∀ j, AnalyticAt ℂ (patchedCoord g a j) z) :
    patchedCurve hg ha z =
      TauCeti.ComplexProjectiveSpace.affineParam 0 (fun j ↦ patchedCoord g a j z) :=
  (ValueDistribution.ofMeromorphicTuple_apply_of_analyticAt
    (fun j ↦ meromorphic_patchedCoord hg ha j) hz).2

/-- Rescale a globally coprime polynomial tuple by a nonzero constant so that
`1 ≤ ∑ i, ‖c * (p i).eval z‖ ^ 2` and `‖c * (p 0).eval z‖ ≤ M` on `closedBall 0 N`. -/
theorem exists_rescaled_polyTuple_on_closedBall {n : ℕ} (p : Fin (n + 1) → Polynomial ℂ)
    (hp_cop : isCoprimePolynomialTuple p) (N : ℝ) :
    ∃ (c : ℂ) (M : ℝ), c ≠ 0 ∧ 0 < M ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) N, 1 ≤ ∑ i, ‖c * (p i).eval z‖ ^ 2) ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) N, ‖c * (p 0).eval z‖ ≤ M) := by
  by_cases hne : (Metric.closedBall (0 : ℂ) N).Nonempty
  · let φ : ℂ → ℝ := fun z ↦ ∑ i : Fin (n + 1), ‖(p i).eval z‖ ^ 2
    have hφ_cont : Continuous φ := by
      have hterm : ∀ i : Fin (n + 1), Continuous (fun z ↦ ‖(p i).eval z‖ ^ 2) := fun i ↦
        ((p i).continuous.norm).pow 2
      fun_prop
    have hφ_pos : ∀ z : ℂ, 0 < φ z := fun z ↦ by
      obtain ⟨i, hi⟩ := (isCoprimePolynomialTuple_def p).mp hp_cop z
      have hi_pos : 0 < ‖(p i).eval z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hi)
      exact lt_of_lt_of_le hi_pos
        (Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖(p j).eval z‖) (Finset.mem_univ i))
    obtain ⟨z₀, -, hz₀_min⟩ :=
      (isCompact_closedBall (0 : ℂ) N).exists_isMinOn hne hφ_cont.continuousOn
    let m : ℝ := φ z₀
    have hm_pos : 0 < m := hφ_pos z₀
    let c : ℂ := ((Real.sqrt m)⁻¹ : ℝ)
    have hc_ne : c ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr hm_pos).ne')
    have hc_norm_sq : ‖c‖ ^ 2 = m⁻¹ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg m)),
        inv_pow, Real.sq_sqrt hm_pos.le]
    obtain ⟨z₁, -, hz₁_max⟩ :=
      (isCompact_closedBall (0 : ℂ) N).exists_isMaxOn hne
        ((continuous_const.mul (p 0).continuous).norm.continuousOn)
    let M : ℝ := ‖c * (p 0).eval z₁‖ + 1
    have hM_pos : 0 < M := by positivity
    refine ⟨c, M, hc_ne, hM_pos, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · have hsum : ∑ i : Fin (n + 1), ‖c * (p i).eval z‖ ^ 2 = m⁻¹ * φ z := by
        simp only [norm_mul, mul_pow, ← Finset.mul_sum, hc_norm_sq, φ]
      rw [hsum, inv_mul_eq_div, one_le_div hm_pos]
      exact hz₀_min hz
    · have hle : ‖c * (p 0).eval z‖ ≤ ‖c * (p 0).eval z₁‖ := hz₁_max hz
      dsimp [M]
      linarith
  · refine ⟨1, 1, one_ne_zero, zero_lt_one,
      fun z hz ↦ False.elim (hne ⟨z, hz⟩), fun z hz ↦ False.elim (hne ⟨z, hz⟩)⟩

/-- Disc approximation bridge: when `g k = polyModelTuple p`, `N < modelRadius δ C k`, and
`(1 / 2) ^ k ≤ δ_FS / M`, the shifted patched curve `z ↦ patchedCurve hg ha (z + a k)` lies within
Fubini–Study distance `ε` of `ofHomogeneousPolyTuple p hp_cop z` on `closedBall 0 N`. -/
theorem patchedCurve_shift_approx_on_closedBall {n : ℕ} {g : ℕ → Fin n → ℂ → ℂ}
    {δ C : ℕ → ℝ} {a : ℕ → ℂ} (hg : IsModelDecayBound g δ C)
    (ha : IsWellSeparatedCenters (modelRadius δ C) a)
    {p : Fin (n + 1) → Polynomial ℂ} (hp_dom : IsDominantDegreeTuple p)
    (hp_cop : isCoprimePolynomialTuple p) {k : ℕ} (hgk : g k = polyModelTuple p)
    {N : ℝ} (hN_lt : N < modelRadius δ C k) {ε : ℝ} (hε : 0 < ε)
    {c : ℂ} (hc : c ≠ 0)
    (hnorm : ∀ z ∈ Metric.closedBall (0 : ℂ) N, 1 ≤ ∑ i, ‖c * (p i).eval z‖ ^ 2)
    {M : ℝ} (hM_pos : 0 < M) (hM : ∀ z ∈ Metric.closedBall (0 : ℂ) N, ‖c * (p 0).eval z‖ ≤ M)
    (herr : (1 / 2 : ℝ) ^ k ≤
      min (1 / 2) (ε / (Real.pi + 1)) / Real.sqrt ((n : ℝ) + 1) / M) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) N,
      TauCeti.ComplexProjectiveSpace.fubiniStudyDist
        (patchedCurve hg ha (z + a k)) (ofHomogeneousPolyTuple p hp_cop z) < ε := by
  let S : Set ℂ := Metric.ball (0 : ℂ) (modelRadius δ C k)
  let v : Fin (n + 1) → ℂ → ℂ := Fin.cases
    (fun z ↦ c * (p 0).eval z)
    (fun j z ↦ c * (p j.succ).eval z + patchedError g a k j (z + a k) * (c * (p 0).eval z))
  have hv_cop : ∀ w : ℂ, ∃ i, v i w ≠ 0 := fun w ↦ by
    by_cases hw0 : (p 0).eval w = 0
    · obtain ⟨i, hi⟩ := (isCoprimePolynomialTuple_def p).mp hp_cop w
      have hi0 : i ≠ 0 := fun h ↦ hi (h ▸ hw0)
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi0
      refine ⟨j.succ, ?_⟩
      dsimp [v]
      simp [hw0, hc, hi]
    · exact ⟨0, mul_ne_zero hc hw0⟩
  have hv_cont : ∀ i : Fin (n + 1), Continuous (fun w : S ↦ v i w.1) := fun i ↦ by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact ((continuous_const.mul (p 0).continuous)).comp continuous_subtype_val
    · have h1 : Continuous (fun w : S ↦ c * (p j.succ).eval w.1) :=
        ((continuous_const.mul (p j.succ).continuous)).comp continuous_subtype_val
      have h2 : Continuous (fun w : S ↦ c * (p 0).eval w.1) :=
        ((continuous_const.mul (p 0).continuous)).comp continuous_subtype_val
      have herr_cont : Continuous (fun w : S ↦ patchedError g a k j (w.1 + a k)) := by
        rw [continuous_iff_continuousAt]
        intro w
        have hw_ball : ‖w.1‖ < modelRadius δ C k := by
          have h := w.2
          rw [Metric.mem_ball, dist_zero_right] at h
          exact h
        have hw_cb : w.1 + a k ∈ Metric.closedBall (a k) (modelRadius δ C k) := by
          rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_right]
          exact hw_ball.le
        have hAn := analyticOnNhd_patchedError_closedBall hg ha k j (w.1 + a k) hw_cb
        have hadd : Continuous (fun u : S ↦ u.1 + a k) :=
          continuous_subtype_val.add continuous_const
        exact ContinuousAt.comp (f := fun u : S ↦ u.1 + a k) hAn.continuousAt hadd.continuousAt
      exact h1.add (herr_cont.mul h2)
  let F : S → TauCeti.ComplexProjectiveSpace n := fun w ↦
    ValueDistribution.ofHomogeneous (fun i ↦ v i w.1) (hv_cop w.1)
  let G : S → TauCeti.ComplexProjectiveSpace n := fun w ↦ patchedCurve hg ha (w.1 + a k)
  have hF_cont : Continuous F :=
    ValueDistribution.continuous_ofHomogeneous hv_cont (fun w ↦ hv_cop w.1)
  have hG_cont : Continuous G :=
    (patchedCurve hg ha).continuous.comp (continuous_subtype_val.add continuous_const)
  have hEq_nz : Set.EqOn G F {w : S | (p 0).eval w.1 ≠ 0} := fun w hw ↦ by
    have hw_nz : (p 0).eval w.1 ≠ 0 := hw
    have hw_ball : ‖w.1‖ < modelRadius δ C k := by
      have h := w.2
      rw [Metric.mem_ball, dist_zero_right] at h
      exact h
    have hw_cb : w.1 + a k ∈ Metric.closedBall (a k) (modelRadius δ C k) := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_right]
      exact hw_ball.le
    have hAn_coord : ∀ j : Fin n, AnalyticAt ℂ (patchedCoord g a j) (w.1 + a k) := fun j ↦ by
      have heq_fn : patchedCoord g a j =
          fun u ↦ g k j (u - a k) + patchedError g a k j u := by
        ext u
        exact patchedCoord_eq_add_patchedError hg ha k j u
      rw [heq_fn]
      have hg_an : AnalyticAt ℂ (fun u ↦ g k j (u - a k)) (w.1 + a k) := by
        have hpoly_eq : (fun u ↦ g k j (u - a k)) =
            fun u ↦ (p j.succ).eval (u - a k) / (p 0).eval (u - a k) := by
          ext u
          rw [hgk, polyModelTuple_apply]
        rw [hpoly_eq]
        have hnum : AnalyticAt ℂ (fun u ↦ (p j.succ).eval (u - a k)) (w.1 + a k) :=
          ((p j.succ).differentiable.comp
            (differentiable_id.sub (differentiable_const _))).analyticAt (w.1 + a k)
        have hden : AnalyticAt ℂ (fun u ↦ (p 0).eval (u - a k)) (w.1 + a k) :=
          ((p 0).differentiable.comp
            (differentiable_id.sub (differentiable_const _))).analyticAt (w.1 + a k)
        exact hnum.div hden (by simpa [add_sub_cancel_right] using hw_nz)
      exact hg_an.add (analyticOnNhd_patchedError_closedBall hg ha k j (w.1 + a k) hw_cb)
    have hG_aff := patchedCurve_apply_of_analyticAt hg ha hAn_coord
    have hcoord_val : (fun j : Fin n ↦ patchedCoord g a j (w.1 + a k)) =
        fun j : Fin n ↦
          (p j.succ).eval w.1 / (p 0).eval w.1 + patchedError g a k j (w.1 + a k) := by
      ext j
      rw [patchedCoord_eq_add_patchedError hg ha k j (w.1 + a k), add_sub_cancel_right, hgk,
        polyModelTuple_apply]
    let α : ℂ := c * (p 0).eval w.1
    have hα_ne : α ≠ 0 := mul_ne_zero hc hw_nz
    have hvec : (fun i : Fin (n + 1) ↦ v i w.1) =
        α • Fin.insertNth (α := fun _ ↦ ℂ) 0 1
          (fun j ↦ (p j.succ).eval w.1 / (p 0).eval w.1 + patchedError g a k j (w.1 + a k)) := by
      ext i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp [v, α]
      · simp only [v, Pi.smul_apply, smul_eq_mul, Fin.cases_succ]
        rw [← Fin.succAbove_zero, Fin.insertNth_apply_succAbove]
        dsimp [α]
        have hmul_div : c * (p 0).eval w.1 * ((p j.succ).eval w.1 / (p 0).eval w.1) =
            c * (p j.succ).eval w.1 := by
          rw [mul_assoc, mul_div_cancel₀ _ hw_nz]
        rw [mul_add, hmul_div, mul_comm (patchedError g a k j (w.1 + a k)) _]
    have hcop_smul : ∃ i, (α • Fin.insertNth (α := fun _ ↦ ℂ) 0 1
        (fun j ↦ (p j.succ).eval w.1 / (p 0).eval w.1 +
          patchedError g a k j (w.1 + a k))) i ≠ 0 := by
      simpa only [← hvec] using hv_cop w.1
    dsimp [G, F]
    rw [hG_aff, hcoord_val,
      ← ValueDistribution.ofHomogeneous_insertNth_one 0
        (fun j ↦ (p j.succ).eval w.1 / (p 0).eval w.1 + patchedError g a k j (w.1 + a k))]
    have hsmul := ValueDistribution.ofHomogeneous_smul hα_ne
      (v := Fin.insertNth (α := fun _ ↦ ℂ) 0 1
        (fun j ↦ (p j.succ).eval w.1 / (p 0).eval w.1 + patchedError g a k j (w.1 + a k)))
      ⟨0, by simp⟩ hcop_smul
    simpa only [← hvec] using hsmul.symm
  have hDense : Dense {w : S | (p 0).eval w.1 ≠ 0} := by
    rw [dense_iff_inter_open]
    intro U hU ⟨w₀, hw₀⟩
    rw [Metric.isOpen_iff] at hU
    obtain ⟨r₁, hr₁_pos, hr₁⟩ := hU w₀ hw₀
    have hw₀_ball : ‖w₀.1‖ < modelRadius δ C k := by
      have h := w₀.2
      rw [Metric.mem_ball, dist_zero_right] at h
      exact h
    let r : ℝ := min r₁ (modelRadius δ C k - ‖w₀.1‖)
    have hr_pos : 0 < r := lt_min hr₁_pos (sub_pos.mpr hw₀_ball)
    let roots : Finset ℂ := (p 0).roots.toFinset
    let pts : Fin (roots.card + 1) → ℂ := fun m ↦
      w₀.1 + (((r / ((m : ℕ) + 2 : ℝ)) : ℝ) : ℂ)
    have hpts_inj : Function.Injective pts := fun m₁ m₂ hm ↦ by
      have hm' : (((r / ((m₁ : ℕ) + 2 : ℝ)) : ℝ) : ℂ) =
          (((r / ((m₂ : ℕ) + 2 : ℝ)) : ℝ) : ℂ) := add_left_cancel hm
      have hm_real : r / ((m₁ : ℕ) + 2 : ℝ) = r / ((m₂ : ℕ) + 2 : ℝ) :=
        Complex.ofReal_injective hm'
      have h1 : ((m₁ : ℕ) + 2 : ℝ) ≠ 0 := by positivity
      have h2 : ((m₂ : ℕ) + 2 : ℝ) ≠ 0 := by positivity
      rw [div_eq_div_iff h1 h2, mul_comm r, mul_comm r] at hm_real
      have hm_eq : ((m₁ : ℕ) + 2 : ℝ) = ((m₂ : ℕ) + 2 : ℝ) :=
        (mul_right_cancel₀ hr_pos.ne' hm_real).symm
      have hnat : (m₁ : ℕ) + 2 = (m₂ : ℕ) + 2 := by exact_mod_cast hm_eq
      exact Fin.ext (by omega)
    have hnot_sub : ¬ Finset.univ.image pts ⊆ roots := fun hsub ↦ by
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective Finset.univ hpts_inj, Finset.card_fin] at hcard
      omega
    rw [Finset.not_subset] at hnot_sub
    obtain ⟨z, hz_img, hz_nmem⟩ := hnot_sub
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp hz_img
    have hz_dist_w₀ : dist (pts m) w₀.1 < r := by
      rw [dist_eq_norm, show pts m - w₀.1 = (((r / ((m : ℕ) + 2 : ℝ)) : ℝ) : ℂ) by simp [pts],
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact div_lt_self hr_pos (by
        have : (0 : ℝ) ≤ (m : ℕ) := Nat.cast_nonneg _
        linarith)
    have hz_norm_w₀ : ‖pts m - w₀.1‖ < r := by
      simpa [dist_eq_norm] using hz_dist_w₀
    have hz_S : pts m ∈ S := by
      have htri : ‖pts m‖ ≤ ‖pts m - w₀.1‖ + ‖w₀.1‖ := by
        simpa [sub_add_cancel] using norm_add_le (pts m - w₀.1) w₀.1
      have h1 : ‖pts m - w₀.1‖ < modelRadius δ C k - ‖w₀.1‖ :=
        lt_of_lt_of_le hz_norm_w₀ (min_le_right _ _)
      have h2 : ‖pts m‖ < modelRadius δ C k := by linarith
      rw [Metric.mem_ball, dist_zero_right]
      exact h2
    let w : S := ⟨pts m, hz_S⟩
    have hw_dist : dist w w₀ < r := by
      rw [Subtype.dist_eq]
      exact hz_dist_w₀
    have hw_U : w ∈ U := hr₁ (lt_of_lt_of_le hw_dist (min_le_left _ _))
    have hw_nz : (p 0).eval w.1 ≠ 0 := fun h0 ↦ by
      have hp0_ne : p 0 ≠ 0 := (isDominantDegreeTuple_def p).mp hp_dom |>.1
      have hroot : pts m ∈ roots :=
        Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp0_ne).mpr h0)
      exact hz_nmem hroot
    exact ⟨w, hw_U, hw_nz⟩
  have hGF : G = F := hG_cont.ext_on hDense hF_cont hEq_nz
  intro z hz
  have hz_norm : ‖z‖ ≤ N := by
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    exact hz
  have hz_ball : z ∈ S := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hz_norm.trans_lt hN_lt
  have hpatched_eq : patchedCurve hg ha (z + a k) =
      ValueDistribution.ofHomogeneous (fun i ↦ v i z) (hv_cop z) :=
    congrFun hGF ⟨z, hz_ball⟩
  have hc_cop : ∃ i, (c • fun i ↦ (p i).eval z) i ≠ 0 := by
    obtain ⟨i, hi⟩ := (isCoprimePolynomialTuple_def p).mp hp_cop z
    exact ⟨i, mul_ne_zero hc hi⟩
  have hpoly_eq : ofHomogeneousPolyTuple p hp_cop z =
      ValueDistribution.ofHomogeneous (fun i ↦ c * (p i).eval z) hc_cop := by
    rw [ofHomogeneousPolyTuple_apply]
    exact (ValueDistribution.ofHomogeneous_smul hc ((isCoprimePolynomialTuple_def p).mp hp_cop z)
      hc_cop).symm
  rw [hpatched_eq, hpoly_eq, TauCeti.ComplexProjectiveSpace.fubiniStudyDist_comm]
  let δ_FS : ℝ := min (1 / 2) (ε / (Real.pi + 1)) / Real.sqrt ((n : ℝ) + 1)
  have hδ_FS_pos : 0 < δ_FS := div_pos
    (lt_min (by norm_num) (div_pos hε (by linarith [Real.pi_pos])))
    (Real.sqrt_pos.mpr (by positivity))
  have hzak : z + a k ∈ Metric.closedBall (a k) (modelRadius δ C k) := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_right]
    exact hz_norm.trans hN_lt.le
  have hw_bound : ∀ i : Fin (n + 1), ‖v i z - c * (p i).eval z‖ < δ_FS := fun i ↦ by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simpa [v] using hδ_FS_pos
    · have hsub : v j.succ z - c * (p j.succ).eval z =
          patchedError g a k j (z + a k) * (c * (p 0).eval z) := by
        simp [v]
      rw [hsub, norm_mul]
      have herr_lt := norm_patchedError_lt_on_closedBall hg ha (j := j) hzak
      have hM_z : ‖c * (p 0).eval z‖ ≤ M := hM z hz
      calc ‖patchedError g a k j (z + a k)‖ * ‖c * (p 0).eval z‖
          ≤ ‖patchedError g a k j (z + a k)‖ * M :=
            mul_le_mul_of_nonneg_left hM_z (norm_nonneg _)
        _ < (1 / 2 : ℝ) ^ k * M := mul_lt_mul_of_pos_right herr_lt hM_pos
        _ ≤ (δ_FS / M) * M := mul_le_mul_of_nonneg_right herr hM_pos.le
        _ = δ_FS := div_mul_cancel₀ _ hM_pos.ne'
  exact ValueDistribution.fubiniStudyDist_ofHomogeneous_lt (hnorm z hz) hε hw_bound hc_cop
    (hv_cop z)

/-- Whenever `1 ≤ (p 0).natDegree` and `isCoprimePolynomialTuple p`, any subsequence of
indices `k` with `g k = polyModelTuple p` has `modelRadius δ C k → +∞`. -/
theorem exists_thresh_modelRadius_gt_of_polyModelTuple {n : ℕ} {g : ℕ → Fin n → ℂ → ℂ}
    {δ C : ℕ → ℝ} (hg : IsModelDecayBound g δ C) {p : Fin (n + 1) → Polynomial ℂ}
    (hp_deg : 1 ≤ (p 0).natDegree) (hp_cop : isCoprimePolynomialTuple p)
    (M : ℝ) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, g k = polyModelTuple p → M < modelRadius δ C k := by
  have hp0_deg_pos : 0 < (p 0).degree := by
    have hp0_ne : p 0 ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hp_deg; omega
    rw [Polynomial.degree_eq_natDegree hp0_ne]
    exact_mod_cast hp_deg
  obtain ⟨z₀, hz₀⟩ := Complex.exists_root hp0_deg_pos
  have hz₀_eval : (p 0).eval z₀ = 0 := hz₀
  obtain ⟨i, hi⟩ := (isCoprimePolynomialTuple_def p).mp hp_cop z₀
  have hi0 : i ≠ 0 := fun h ↦ hi (h ▸ hz₀_eval)
  obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi0
  have hpj_ne : p j.succ ≠ 0 := fun hj0 ↦ hi (by simp [hj0])
  have hp0_ne : p 0 ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hp_deg; omega
  let roots : Finset ℂ := (p 0).roots.toFinset ∪ (p j.succ).roots.toFinset
  have hmax : ∃ m : ℕ, max M 0 < (m : ℝ) ∧ ∀ r ∈ roots, ‖r‖ < (m : ℝ) := by
    let B : ℝ := max (max M 0) (roots.sup' ⟨z₀, Finset.mem_union_left _
      (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp0_ne).mpr hz₀_eval))⟩ (fun r ↦ ‖r‖))
    obtain ⟨m, hm⟩ := exists_nat_gt B
    refine ⟨m, lt_of_le_of_lt (le_max_left _ _) hm, fun r hr ↦ ?_⟩
    have hr_le : ‖r‖ ≤ B := (Finset.le_sup' (fun s : ℂ ↦ ‖s‖) hr).trans (le_max_right _ _)
    exact lt_of_le_of_lt hr_le hm
  obtain ⟨m, hm_gt, hm_roots⟩ := hmax
  let w : ℂ := (m : ℂ)
  have hw_norm : ‖w‖ = (m : ℝ) := by simp [w]
  have hMw : M < ‖w‖ := by rw [hw_norm]; exact lt_of_le_of_lt (le_max_left M 0) hm_gt
  have hw_pos : 0 < ‖w‖ := by rw [hw_norm]; exact lt_of_le_of_lt (le_max_right M 0) hm_gt
  have hw_p0 : (p 0).eval w ≠ 0 := fun h0 ↦ by
    have hmem : w ∈ roots := Finset.mem_union_left _
      (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp0_ne).mpr h0))
    have := hm_roots w hmem
    linarith [hw_norm]
  have hw_pj : (p j.succ).eval w ≠ 0 := fun h0 ↦ by
    have hmem : w ∈ roots := Finset.mem_union_right _
      (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpj_ne).mpr h0))
    have := hm_roots w hmem
    linarith [hw_norm]
  let c₀ : ℝ := ‖w‖ * ‖(p j.succ).eval w / (p 0).eval w‖
  have hc₀_pos : 0 < c₀ := mul_pos hw_pos (norm_pos_iff.mpr (div_ne_zero hw_pj hw_p0))
  have htend : Filter.Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ (k + 1) * c₀) Filter.atTop Filter.atTop :=
    (Filter.Tendsto.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
      (Filter.tendsto_add_atTop_nat 1)).atTop_mul_const hc₀_pos
  obtain ⟨k₀, hk₀⟩ := (Filter.tendsto_atTop_atTop.mp htend) (max M 1)
  refine ⟨k₀, fun k hk hgk ↦ ?_⟩
  by_cases hδ : ‖w‖ ≤ δ k
  · have hC : 0 < (2 : ℝ) ^ (k + 1) * C k :=
      mul_pos (pow_pos (by norm_num) (k + 1)) (hg.C_pos k)
    rw [modelRadius_def]
    linarith [hMw, hδ]
  · push Not at hδ
    have hlt := hg.norm_lt_div k j w hδ
    rw [hgk, polyModelTuple_apply] at hlt
    have hc₀_lt : c₀ < C k := (lt_div_iff₀' hw_pos).mp hlt
    have hpow_le : max M 1 ≤ (2 : ℝ) ^ (k + 1) * c₀ := hk₀ k hk
    have hM_le : M ≤ (2 : ℝ) ^ (k + 1) * c₀ := (le_max_left M 1).trans hpow_le
    have hmul_lt : (2 : ℝ) ^ (k + 1) * c₀ < (2 : ℝ) ^ (k + 1) * C k :=
      mul_lt_mul_of_pos_left hc₀_lt (by positivity)
    rw [modelRadius_def]
    linarith [hg.delta_pos k]

/-- Convenient threshold wrapper combining `patchedCurve_shift_approx_on_closedBall`, polynomial
rescaling, and `exists_thresh_modelRadius_gt_of_polyModelTuple`. -/
theorem exists_k₀_patchedCurve_shift_approx_on_closedBall {n : ℕ} {g : ℕ → Fin n → ℂ → ℂ}
    {δ C : ℕ → ℝ} {a : ℕ → ℂ} (hg : IsModelDecayBound g δ C)
    (ha : IsWellSeparatedCenters (modelRadius δ C) a)
    {p : Fin (n + 1) → Polynomial ℂ}
    (hp_dom : IsDominantDegreeTuple p) (hp_deg : 1 ≤ (p 0).natDegree)
    (hp_cop : isCoprimePolynomialTuple p) (N : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, g k = polyModelTuple p →
      ∀ z ∈ Metric.closedBall (0 : ℂ) N,
        TauCeti.ComplexProjectiveSpace.fubiniStudyDist
          (patchedCurve hg ha (z + a k)) (ofHomogeneousPolyTuple p hp_cop z) < ε := by
  obtain ⟨c, M, hc_ne, hM_pos, hnorm, hM⟩ :=
    exists_rescaled_polyTuple_on_closedBall p hp_cop N
  obtain ⟨k₁, hk₁⟩ := exists_thresh_modelRadius_gt_of_polyModelTuple hg hp_deg hp_cop N
  let η : ℝ := min (1 / 2) (ε / (Real.pi + 1)) / Real.sqrt ((n : ℝ) + 1) / M
  have hη_pos : 0 < η := div_pos
    (div_pos (lt_min (by norm_num) (div_pos hε (by linarith [Real.pi_pos])))
      (Real.sqrt_pos.mpr (by positivity)))
    hM_pos
  have htend : Filter.Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) Filter.atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨k₂, hk₂⟩ := Metric.tendsto_atTop.mp htend η hη_pos
  refine ⟨max k₁ k₂, fun k hk hgk z hz ↦ ?_⟩
  have hN_lt : N < modelRadius δ C k := hk₁ k ((le_max_left _ _).trans hk) hgk
  have herr_le : (1 / 2 : ℝ) ^ k ≤ η := by
    have hdist := hk₂ k ((le_max_right _ _).trans hk)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
    exact hdist.le
  exact patchedCurve_shift_approx_on_closedBall hg ha hp_dom hp_cop hgk hN_lt hε hc_ne hnorm
    hM_pos hM herr_le z hz

end DiscApproximation

/-! ### 5. Lemma 3.2 (Universality) and Costakis–Sambarino Directional Hypercyclicity -/

section UniversalityAndHypercyclicity

/-- **Lemma 3.2 (Universality)**: if `g` satisfies `IsModelDecayBound`, `a` satisfies
`IsWellSeparatedCenters`, and every rational curve `p ∈ \mathscr{R}_{\mathrm{cop}}` appears at
arbitrarily large indices in `g`, then `patchedCurve hg ha` is universal. -/
theorem isUniversalCurve_patchedCurve {n : ℕ} {g : ℕ → Fin n → ℂ → ℂ} {δ C : ℕ → ℝ}
    {a : ℕ → ℂ} (hg : IsModelDecayBound g δ C)
    (ha : IsWellSeparatedCenters (modelRadius δ C) a)
    (hrep : ∀ (p : Fin (n + 1) → Polynomial ℂ),
      IsRationalCurveTuple p → isCoprimePolynomialTuple p →
      ∀ k₀ : ℕ, ∃ k ≥ k₀, g k = polyModelTuple p) :
    IsUniversalCurve (patchedCurve hg ha) := by
  rw [isUniversalCurve_iff_forall_compact_fubiniStudyDist]
  intro f K hK ε hε
  cases n with
  | zero =>
    refine ⟨0, fun z _ ↦ ?_⟩
    rw [Subsingleton.elim (patchedCurve hg ha (z + 0)) (f z),
      TauCeti.ComplexProjectiveSpace.fubiniStudyDist_self]
    exact hε
  | succ m =>
    obtain ⟨N, hKN⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
    obtain ⟨p, hp_rat, hp_deg, hp_cop, hrunge⟩ :=
      runge_gaussianRat_approx f (show 0 < ε / 2 by positivity) N
    have hn1 : 1 ≤ m + 1 := Nat.succ_pos m
    have hp_dom : IsDominantDegreeTuple p := ((isRationalCurveTuple_def p).mp hp_rat).2
    obtain ⟨k₀, hk₀⟩ := exists_k₀_patchedCurve_shift_approx_on_closedBall hg ha hp_dom
      (hp_deg hn1) hp_cop N (show 0 < ε / 2 by positivity)
    obtain ⟨k, hk, hgk⟩ := hrep p hp_rat hp_cop k₀
    refine ⟨a k, fun z hz ↦ ?_⟩
    have hz_cb : z ∈ Metric.closedBall (0 : ℂ) N := hKN hz
    have h1 := hk₀ k hk hgk z hz_cb
    have h2 := hrunge z hz_cb
    calc TauCeti.ComplexProjectiveSpace.fubiniStudyDist (patchedCurve hg ha (z + a k)) (f z)
        ≤ TauCeti.ComplexProjectiveSpace.fubiniStudyDist
            (patchedCurve hg ha (z + a k)) (ofHomogeneousPolyTuple p hp_cop z) +
          TauCeti.ComplexProjectiveSpace.fubiniStudyDist
            (ofHomogeneousPolyTuple p hp_cop z) (f z) :=
          TauCeti.ComplexProjectiveSpace.fubiniStudyDist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := add_halves ε

private lemma exists_uniform_return_time_addCircle {S : ℝ} [Fact (0 < S)] {r δ_u : ℝ}
    (hδ_u : 0 < δ_u) (hord : ∀ n : ℕ, 1 ≤ n → n • (r : AddCircle S) ≠ 0) :
    ∃ T : ℕ, ∀ x : AddCircle S,
      ∃ t ≤ T, x + t • (r : AddCircle S) ∈ Metric.ball (0 : AddCircle S) δ_u := by
  have hdense : ∀ x : AddCircle S,
      Dense (Set.range fun t : ℕ ↦ x + t • (r : AddCircle S)) :=
    ((AddCircle.minimal_rotation_tfae (r : AddCircle S)).out 1 3).mp hord
  let U : ℕ → Set (AddCircle S) := fun t ↦
    {x : AddCircle S | x + t • (r : AddCircle S) ∈ Metric.ball (0 : AddCircle S) δ_u}
  have hU_open : ∀ t : ℕ, IsOpen (U t) := fun t ↦
    Metric.isOpen_ball.preimage (continuous_id.add continuous_const)
  have hU_cover : (Set.univ : Set (AddCircle S)) ⊆ ⋃ t : ℕ, U t := fun x _ ↦ by
    obtain ⟨y, hy_ball, t, rfl⟩ :=
      (hdense x).inter_open_nonempty (Metric.ball 0 δ_u) Metric.isOpen_ball
        ⟨0, Metric.mem_ball_self hδ_u⟩
    exact Set.mem_iUnion.mpr ⟨t, hy_ball⟩
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover U hU_open hU_cover
  refine ⟨F.sup id, fun x ↦ ?_⟩
  have hx := hF (Set.mem_univ x)
  rw [Set.mem_iUnion₂] at hx
  obtain ⟨t, htF, hxt⟩ := hx
  exact ⟨t, Finset.le_sup (f := id) htF, hxt⟩

/-- **Costakis–Sambarino Directional Hypercyclicity**: if `g` satisfies `IsModelDecayBound`, `a`
satisfies `IsWellSeparatedCenters`, and every `(p, θ) ∈ \mathscr{R}_{\mathrm{cop}} × E` appears
at arbitrarily large indices `k` with `a k ∈ ((k + 1)! · ℤ₊) · e^{i θ}`, then `patchedCurve hg ha`
is hypercyclic for every translation along `r · e^{i θ}` (`θ ∈ E`, `r > 0`). -/
theorem isHypercyclicTranslation_patchedCurve {n : ℕ} (E : Set ℝ)
    {g : ℕ → Fin n → ℂ → ℂ} {δ C : ℕ → ℝ} {a : ℕ → ℂ}
    (hg : IsModelDecayBound g δ C)
    (ha : IsWellSeparatedCenters (modelRadius δ C) a)
    (hrep : ∀ (p : Fin (n + 1) → Polynomial ℂ),
      IsRationalCurveTuple p → isCoprimePolynomialTuple p →
      ∀ θ ∈ E, ∀ k₀ : ℕ, ∃ k ≥ k₀, g k = polyModelTuple p ∧
        a k ∈ Set.range (fun N : ℕ ↦
          (((Nat.factorial (k + 1) * (N + 1) : ℕ) : ℝ) : ℂ) *
            Complex.exp ((θ : ℂ) * Complex.I))) :
    ∀ θ ∈ E, ∀ r : ℝ, 0 < r →
      IsHypercyclicTranslation
        ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (patchedCurve hg ha) := by
  intro θ hθ r hr
  rw [isHypercyclicTranslation_iff_forall_compact_fubiniStudyDist]
  intro f K hK ε hε
  cases n with
  | zero =>
    refine ⟨1, le_rfl, fun z _ ↦ ?_⟩
    rw [Subsingleton.elim (patchedCurve hg ha (z + (1 : ℕ) *
      ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) (f z),
      TauCeti.ComplexProjectiveSpace.fubiniStudyDist_self]
    exact hε
  | succ m =>
    have hn1 : 1 ≤ m + 1 := Nat.succ_pos m
    let α : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    let eθ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    obtain ⟨N_real, hKN_real⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
    obtain ⟨N, hN_ge⟩ := exists_nat_ge (max N_real 0)
    have hKN : K ⊆ Metric.closedBall (0 : ℂ) (N : ℝ) := fun z hz ↦ by
      have hz0 := hKN_real hz
      rw [Metric.mem_closedBall, dist_zero_right] at hz0 ⊢
      exact hz0.trans ((le_max_left N_real 0).trans hN_ge)
    by_cases hrat : ∃ q : ℚ, (q : ℝ) = r
    · rcases hrat with ⟨q, hqr⟩
      have hq_pos : 0 < q := by exact_mod_cast hqr.symm ▸ hr
      have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq_pos
      let p₀ : ℕ := q.num.natAbs
      let d₀ : ℕ := q.den
      have hp₀_pos : 1 ≤ p₀ := by omega
      have hd₀_pos : 1 ≤ d₀ := q.pos
      have hr_eq : r = (p₀ : ℝ) / (d₀ : ℝ) := by
        rw [← hqr, Rat.cast_def]
        congr 1
        have : (q.num : ℤ) = (p₀ : ℤ) := by dsimp [p₀]; omega
        exact_mod_cast this
      obtain ⟨p, hp_rat, hp_deg, hp_cop, hrunge⟩ :=
        runge_gaussianRat_approx f (show 0 < ε / 2 by positivity) (N : ℝ)
      have hp_dom : IsDominantDegreeTuple p := ((isRationalCurveTuple_def p).mp hp_rat).2
      obtain ⟨k₀, hk₀⟩ := exists_k₀_patchedCurve_shift_approx_on_closedBall hg ha hp_dom
        (hp_deg hn1) hp_cop (N : ℝ) (show 0 < ε / 2 by positivity)
      obtain ⟨k, hk, hgk, N_k', hNk⟩ := hrep p hp_rat hp_cop θ hθ (max k₀ p₀)
      have hk0 : k₀ ≤ k := (le_max_left _ _).trans hk
      have hp₀_le : p₀ ≤ k + 1 := ((le_max_right _ _).trans hk).trans (Nat.le_succ k)
      have hp₀_dvd : p₀ ∣ Nat.factorial (k + 1) := Nat.dvd_factorial hp₀_pos hp₀_le
      let m_nat : ℕ := (Nat.factorial (k + 1) / p₀) * (N_k' + 1) * d₀
      have hm_ge : 1 ≤ m_nat := by
        have hq_ge1 : 1 ≤ Nat.factorial (k + 1) / p₀ :=
          Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos _) hp₀_dvd) hp₀_pos
        exact Nat.mul_pos (Nat.mul_pos hq_ge1 (Nat.succ_pos N_k')) hd₀_pos
      have hmα : (m_nat : ℂ) * α = a k := by
        have hreal : (m_nat : ℝ) * r = ((Nat.factorial (k + 1) * (N_k' + 1) : ℕ) : ℝ) := by
          have hd₀_ne : (d₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hdiv : ((Nat.factorial (k + 1) / p₀ : ℕ) : ℝ) * (p₀ : ℝ) =
              (Nat.factorial (k + 1) : ℝ) := by
            exact_mod_cast Nat.div_mul_cancel hp₀_dvd
          dsimp [m_nat]
          rw [hr_eq]
          push_cast
          calc ((Nat.factorial (k + 1) / p₀ : ℕ) : ℝ) * ((N_k' : ℝ) + 1) * (d₀ : ℝ) *
                ((p₀ : ℝ) / (d₀ : ℝ))
              = (((Nat.factorial (k + 1) / p₀ : ℕ) : ℝ) * (p₀ : ℝ)) *
                  ((N_k' : ℝ) + 1) * ((d₀ : ℝ) / (d₀ : ℝ)) := by ring
            _ = (Nat.factorial (k + 1) : ℝ) * ((N_k' : ℝ) + 1) * 1 := by
                  rw [hdiv, div_self hd₀_ne]
            _ = (Nat.factorial (k + 1) : ℝ) * ((N_k' : ℝ) + 1) := mul_one _
        rw [← hNk]
        dsimp [α]
        calc (m_nat : ℂ) * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
            = (((m_nat : ℝ) * r : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
                push_cast; ring
          _ = (((Nat.factorial (k + 1) * (N_k' + 1) : ℕ) : ℝ) : ℂ) *
                Complex.exp ((θ : ℂ) * Complex.I) := by rw [hreal]
      refine ⟨m_nat, hm_ge, fun z hz ↦ ?_⟩
      have hz_cb : z ∈ Metric.closedBall (0 : ℂ) (N : ℝ) := hKN hz
      rw [hmα]
      calc TauCeti.ComplexProjectiveSpace.fubiniStudyDist (patchedCurve hg ha (z + a k)) (f z)
          ≤ TauCeti.ComplexProjectiveSpace.fubiniStudyDist
              (patchedCurve hg ha (z + a k)) (ofHomogeneousPolyTuple p hp_cop z) +
            TauCeti.ComplexProjectiveSpace.fubiniStudyDist
              (ofHomogeneousPolyTuple p hp_cop z) (f z) :=
            TauCeti.ComplexProjectiveSpace.fubiniStudyDist_triangle _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add (hk₀ k hk0 hgk z hz_cb) (hrunge z hz_cb)
        _ = ε := add_halves ε
    · have hirr : Irrational r := hrat
      obtain ⟨p₁, hp₁_rat, -, hp₁_cop, hγ_approx⟩ :=
        runge_gaussianRat_approx f (show 0 < ε / 4 by positivity) (N : ℝ)
      let γ : ValueDistribution.EntireCurve (m + 1) := ofHomogeneousPolyTuple p₁ hp₁_cop
      let γ_fs : ℂ → TauCeti.ComplexProjectiveSpace.WithFubiniStudy (m + 1) :=
        fun z ↦ TauCeti.ComplexProjectiveSpace.WithFubiniStudy.ofProj (γ z)
      have hγ_fs_cont : Continuous γ_fs :=
        ((TauCeti.ComplexProjectiveSpace.withFubiniStudyHomeomorph (m + 1)).continuous.comp
          γ.continuous).congr fun z ↦
            TauCeti.ComplexProjectiveSpace.withFubiniStudyHomeomorph_apply (γ z)
      have hγ_uc : UniformContinuousOn γ_fs (Metric.closedBall (0 : ℂ) ((N : ℝ) + 1)) :=
        (isCompact_closedBall (0 : ℂ) ((N : ℝ) + 1)).uniformContinuousOn_of_continuous
          hγ_fs_cont.continuousOn
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
        Metric.uniformContinuousOn_iff.mp hγ_uc (ε / 4) (by positivity)
      let δ_u : ℝ := min (δ₁ / 2) (1 / 2)
      have hδ_u_pos : 0 < δ_u := lt_min (by linarith) (by norm_num)
      have hδ_u_lt : δ_u < δ₁ := (min_le_left _ _).trans_lt (by linarith)
      have hδ_u_half : δ_u ≤ 1 / 2 := min_le_right _ _
      let S_nat : ℕ := 3 * (N + 1)
      let S : ℝ := (S_nat : ℝ)
      have hS_pos : 0 < S := by
        dsimp [S, S_nat]
        positivity
      have : Fact (0 < S) := ⟨hS_pos⟩
      have hord : ∀ s : ℕ, 1 ≤ s → s • (r : AddCircle S) ≠ 0 := fun s hs h0 ↦ by
        rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff] at h0
        obtain ⟨q_int, hq_int⟩ := h0
        rw [zsmul_eq_mul, nsmul_eq_mul] at hq_int
        apply hirr
        refine ⟨(q_int : ℚ) * (S_nat : ℚ) / (s : ℚ), ?_⟩
        have hs_real : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast
        rw [div_eq_iff hs_real]
        simpa [S, mul_comm] using hq_int
      obtain ⟨T, hT⟩ := exists_uniform_return_time_addCircle hδ_u_pos hord
      let L : ℕ := Nat.ceil ((2 * δ_u + ((T : ℝ) + 1) * r) / S)
      let c_disc : ℕ → ℂ := fun j ↦ (((j : ℝ) * S : ℝ) : ℂ) * eθ
      let r_disc : ℕ → ℝ := fun _ ↦ (N : ℝ) + 1
      have hS_eq : S = 3 * ((N : ℝ) + 1) := by
        dsimp [S, S_nat]
        push_cast
        ring
      have heθ_norm : ‖eθ‖ = 1 := by
        simp [eθ]
      have hdisj : ∀ i ∈ Finset.range (L + 1), ∀ j ∈ Finset.range (L + 1), i ≠ j →
          Disjoint (Metric.closedBall (c_disc i) (r_disc i))
            (Metric.closedBall (c_disc j) (r_disc j)) := fun i _ j _ hij ↦ by
        rw [Set.disjoint_left]
        intro z hzi hzj
        rw [Metric.mem_closedBall, dist_eq_norm] at hzi hzj
        have hdiff_abs : (1 : ℝ) ≤ |(i : ℝ) - (j : ℝ)| := by
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · have : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
            rw [abs_of_neg (by linarith)]
            linarith
          · have : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
            rw [abs_of_pos (by linarith)]
            linarith
        have hdist_c : S ≤ ‖c_disc i - c_disc j‖ := by
          have heq : c_disc i - c_disc j = ((((i : ℝ) - (j : ℝ)) * S : ℝ) : ℂ) * eθ := by
            dsimp [c_disc]
            push_cast
            ring
          rw [heq, norm_mul, heθ_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_mul, abs_of_pos hS_pos]
          nlinarith [hS_pos]
        have htri : ‖c_disc i - c_disc j‖ ≤ ‖z - c_disc i‖ + ‖z - c_disc j‖ := by
          have hsub : c_disc i - c_disc j = (z - c_disc j) - (z - c_disc i) := by ring
          rw [hsub]
          have := norm_sub_le (z - c_disc j) (z - c_disc i)
          linarith
        dsimp [r_disc] at hzi hzj
        linarith [hS_eq]
      let f_disc : ℕ → ValueDistribution.EntireCurve (m + 1) := fun j ↦ γ.shift (-c_disc j)
      obtain ⟨p₂, hp₂_rat, hp₂_deg, hp₂_cop, hp₂_approx⟩ :=
        multiDisc_runge_gaussianRat_approx (Finset.range (L + 1)) c_disc r_disc hdisj f_disc
          (show 0 < ε / 4 by positivity)
      let R_target : ℝ := (L : ℝ) * S + (N : ℝ) + 1
      have hp₂_dom : IsDominantDegreeTuple p₂ := ((isRationalCurveTuple_def p₂).mp hp₂_rat).2
      obtain ⟨k₀, hk₀⟩ := exists_k₀_patchedCurve_shift_approx_on_closedBall hg ha hp₂_dom
        (hp₂_deg hn1) hp₂_cop R_target (show 0 < ε / 4 by positivity)
      obtain ⟨k, hk, hgk, N_k', hNk⟩ := hrep p₂ hp₂_rat hp₂_cop θ hθ k₀
      let A_k : ℝ := ((Nat.factorial (k + 1) * (N_k' + 1) : ℕ) : ℝ)
      have hA_k_pos : 1 ≤ Nat.factorial (k + 1) * (N_k' + 1) :=
        Nat.mul_pos (Nat.factorial_pos _) (Nat.succ_pos _)
      have hA_k_ge1 : (1 : ℝ) ≤ A_k := by
        dsimp [A_k]
        exact_mod_cast hA_k_pos
      have ha_k_eq : a k = (A_k : ℂ) * eθ := hNk.symm
      let m₀ : ℕ := Nat.ceil ((A_k + δ_u) / r)
      have hm₀_pos : 1 ≤ m₀ :=
        Nat.succ_le_of_lt (Nat.ceil_pos.mpr (div_pos (by linarith) hr))
      let x₀ : AddCircle S := (((m₀ : ℝ) * r - A_k : ℝ) : AddCircle S)
      obtain ⟨t, htT, hxt⟩ := hT x₀
      let m_nat : ℕ := m₀ + t
      have hm_ge : 1 ≤ m_nat := hm₀_pos.trans (Nat.le_add_right m₀ t)
      have hm_coe :
          ((((m_nat : ℝ) * r - A_k : ℝ) : AddCircle S)) = x₀ + t • (r : AddCircle S) := by
        dsimp [m_nat, x₀]
        rw [Nat.cast_add, add_mul, AddCircle.coe_add, add_sub_right_comm]
        congr 1
        rw [← nsmul_eq_mul, AddCircle.coe_nsmul]
      have hnorm_lt : ‖(((m_nat : ℝ) * r - A_k : ℝ) : AddCircle S)‖ < δ_u := by
        rw [hm_coe]
        simpa [Metric.mem_ball, dist_zero_right] using hxt
      rw [AddCircle.norm_eq] at hnorm_lt
      let j_int : ℤ := round (S⁻¹ * ((m_nat : ℝ) * r - A_k))
      let c_shift : ℝ := (m_nat : ℝ) * r - A_k - (j_int : ℝ) * S
      have hc_shift_lt : |c_shift| < δ_u := hnorm_lt
      have hm₀_lo : (A_k + δ_u) / r ≤ (m₀ : ℝ) := Nat.le_ceil _
      have hm₀_hi : (m₀ : ℝ) < (A_k + δ_u) / r + 1 :=
        Nat.ceil_lt_add_one (div_nonneg (by linarith) hr.le)
      have hmr_lo : δ_u ≤ (m_nat : ℝ) * r - A_k := by
        have hm_lo : (m₀ : ℝ) ≤ (m_nat : ℝ) := by exact_mod_cast Nat.le_add_right m₀ t
        have h1 : A_k + δ_u ≤ (m₀ : ℝ) * r := (div_le_iff₀ hr).mp hm₀_lo
        nlinarith [hr]
      have hmr_hi : (m_nat : ℝ) * r - A_k < δ_u + ((T : ℝ) + 1) * r := by
        have hm_hi : (m_nat : ℝ) ≤ (m₀ : ℝ) + (T : ℝ) := by
          exact_mod_cast Nat.add_le_add_left htT m₀
        have h1 : (m₀ : ℝ) * r < A_k + δ_u + r := by
          have := mul_lt_mul_of_pos_right hm₀_hi hr
          rwa [add_mul, div_mul_cancel₀ _ hr.ne', one_mul] at this
        nlinarith [hr]
      have hj_pos : (0 : ℝ) < (j_int : ℝ) * S := by
        have := (abs_lt.mp hc_shift_lt).2
        dsimp [c_shift] at this
        linarith
      have hj_int_nonneg : 0 ≤ j_int := by
        by_contra hneg
        push Not at hneg
        have hj_le : (j_int : ℝ) ≤ 0 := by exact_mod_cast hneg.le
        have : (j_int : ℝ) * S ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hj_le hS_pos.le
        linarith
      have hj_lt_L : (j_int : ℝ) < (L : ℝ) := by
        have h1 := (abs_lt.mp hc_shift_lt).1
        dsimp [c_shift] at h1
        have hjS_lt : (j_int : ℝ) * S < 2 * δ_u + ((T : ℝ) + 1) * r := by linarith
        have hj_div : (j_int : ℝ) < (2 * δ_u + ((T : ℝ) + 1) * r) / S :=
          (lt_div_iff₀ hS_pos).mpr hjS_lt
        exact hj_div.trans_le (Nat.le_ceil _)
      let j_nat : ℕ := j_int.toNat
      have hj_cast : (j_nat : ℝ) = (j_int : ℝ) := by
        have : (j_nat : ℤ) = j_int := Int.toNat_of_nonneg hj_int_nonneg
        exact_mod_cast this
      have hj_mem : j_nat ∈ Finset.range (L + 1) := by
        rw [Finset.mem_range]
        have : (j_nat : ℝ) < (L : ℝ) := by rw [hj_cast]; exact hj_lt_L
        have hj_nat_lt : j_nat < L := by exact_mod_cast this
        omega
      refine ⟨m_nat, hm_ge, fun z hz ↦ ?_⟩
      have hz_cb : z ∈ Metric.closedBall (0 : ℂ) (N : ℝ) := hKN hz
      have hz_norm : ‖z‖ ≤ (N : ℝ) := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hz_cb
      let w : ℂ := z + (m_nat : ℂ) * α - a k
      have hw_split : w = c_disc j_nat + (z + (c_shift : ℂ) * eθ) := by
        have h1 : (m_nat : ℂ) * α - a k =
            ((((m_nat : ℝ) * r - A_k : ℝ) : ℂ)) * eθ := by
          rw [ha_k_eq]
          dsimp [α, eθ]
          push_cast
          ring
        have h2 : ((m_nat : ℝ) * r - A_k : ℝ) = (j_nat : ℝ) * S + c_shift := by
          rw [hj_cast]
          dsimp [c_shift]
          ring
        dsimp [w, c_disc]
        rw [add_sub_assoc, h1, h2]
        push_cast
        ring
      have hzc_norm : ‖(c_shift : ℂ) * eθ‖ < δ_u := by
        rw [norm_mul, heθ_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
        exact hc_shift_lt
      have hw_disc : w ∈ Metric.closedBall (c_disc j_nat) (r_disc j_nat) := by
        rw [Metric.mem_closedBall, dist_eq_norm, hw_split, add_sub_cancel_left]
        have htri := norm_add_le z ((c_shift : ℂ) * eθ)
        dsimp [r_disc]
        linarith [hδ_u_half]
      have hw_R : w ∈ Metric.closedBall (0 : ℂ) R_target := by
        rw [Metric.mem_closedBall, dist_zero_right, hw_split]
        have hc_norm : ‖c_disc j_nat‖ = (j_nat : ℝ) * S := by
          dsimp [c_disc]
          rw [norm_mul, heθ_norm, mul_one, Complex.norm_real,
            Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hS_pos.le)]
        have hj_le_L : (j_nat : ℝ) ≤ (L : ℝ) := by rw [hj_cast]; exact hj_lt_L.le
        have hc_le : ‖c_disc j_nat‖ ≤ (L : ℝ) * S := by
          rw [hc_norm]
          exact mul_le_mul_of_nonneg_right hj_le_L hS_pos.le
        have htri1 := norm_add_le (c_disc j_nat) (z + (c_shift : ℂ) * eθ)
        have htri2 := norm_add_le z ((c_shift : ℂ) * eθ)
        dsimp [R_target]
        linarith [hδ_u_half]
      have hzak_eq : z + (m_nat : ℂ) * α = w + a k := by
        dsimp [w]
        ring
      have hstep1 : TauCeti.ComplexProjectiveSpace.fubiniStudyDist
          (patchedCurve hg ha (z + (m_nat : ℂ) * α)) (ofHomogeneousPolyTuple p₂ hp₂_cop w) <
          ε / 4 := by
        rw [hzak_eq]
        exact hk₀ k hk hgk w hw_R
      have hstep2 : TauCeti.ComplexProjectiveSpace.fubiniStudyDist
          (ofHomogeneousPolyTuple p₂ hp₂_cop w) (γ (z + (c_shift : ℂ) * eθ)) < ε / 4 := by
        have h2 := hp₂_approx j_nat hj_mem w hw_disc
        have hshift_eq : f_disc j_nat w = γ (z + (c_shift : ℂ) * eθ) := by
          simp only [f_disc, ValueDistribution.EntireCurve.shift_apply, hw_split]
          congr 1
          ring
        rwa [hshift_eq] at h2
      have hstep3 : TauCeti.ComplexProjectiveSpace.fubiniStudyDist
          (γ (z + (c_shift : ℂ) * eθ)) (γ z) < ε / 4 := by
        have hz_cb1 : z ∈ Metric.closedBall (0 : ℂ) ((N : ℝ) + 1) := by
          rw [Metric.mem_closedBall, dist_zero_right]
          linarith
        have hzc_cb1 : z + (c_shift : ℂ) * eθ ∈ Metric.closedBall (0 : ℂ) ((N : ℝ) + 1) := by
          rw [Metric.mem_closedBall, dist_zero_right]
          have htri := norm_add_le z ((c_shift : ℂ) * eθ)
          linarith [hδ_u_half]
        have hdist_lt : dist (z + (c_shift : ℂ) * eθ) z < δ₁ := by
          rw [dist_eq_norm, add_sub_cancel_left]
          exact hzc_norm.trans hδ_u_lt
        have hfs := hδ₁ (z + (c_shift : ℂ) * eθ) hzc_cb1 z hz_cb1 hdist_lt
        simpa [γ_fs, TauCeti.ComplexProjectiveSpace.dist_ofProj] using hfs
      have hstep4 : TauCeti.ComplexProjectiveSpace.fubiniStudyDist (γ z) (f z) < ε / 4 :=
        hγ_approx z hz_cb
      have ht1 := TauCeti.ComplexProjectiveSpace.fubiniStudyDist_triangle
        (patchedCurve hg ha (z + (m_nat : ℂ) * α)) (ofHomogeneousPolyTuple p₂ hp₂_cop w)
        (γ (z + (c_shift : ℂ) * eθ))
      have ht2 := TauCeti.ComplexProjectiveSpace.fubiniStudyDist_triangle
        (patchedCurve hg ha (z + (m_nat : ℂ) * α)) (γ (z + (c_shift : ℂ) * eθ)) (γ z)
      have ht3 := TauCeti.ComplexProjectiveSpace.fubiniStudyDist_triangle
        (patchedCurve hg ha (z + (m_nat : ℂ) * α)) (γ z) (f z)
      linarith

end UniversalityAndHypercyclicity

end Papers.arxiv_2304_04929
