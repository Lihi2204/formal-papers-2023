module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vina Apriliani, Masato Kimura, Hiroshi
   Ohtsuka, "Two-step minimization approach to Sobolev-type inequality with bounded potential in
   1D", arXiv:2311.00708, https://arxiv.org/abs/2311.00708. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_00708.FirstMinimization

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-!
# Green Function, One-Sided Peak Derivatives, and Two-Point Ratios

Formalizes Section 3 (`\label{subsec:2.2}`, L420–533) and the energy jump identity `\eqref{F}`
of Vina Apriliani, Masato Kimura, and Hiroshi Ohtsuka, *Two-step minimization approach to
Sobolev-type inequality with bounded potential in 1D* (`arXiv:2311.00708`).

## Main declarations

* **One-sided derivatives `u_a'(a_±)` and energy formula (`\eqref{F}`)**:
  `Papers.arxiv_2311_00708.leftDerivAt`, `Papers.arxiv_2311_00708.rightDerivAt`,
  `Papers.arxiv_2311_00708.leftDerivAt_eq_integral_Iic`,
  `Papers.arxiv_2311_00708.rightDerivAt_eq_neg_integral_Ici`,
  `Papers.arxiv_2311_00708.leftDerivAt_bounds`,
  `Papers.arxiv_2311_00708.neg_rightDerivAt_bounds`,
  `Papers.arxiv_2311_00708.not_differentiableAt_firstMinSol`,
  `Papers.arxiv_2311_00708.potentialEnergy_firstMinSol_eq_sub`,
  `Papers.arxiv_2311_00708.firstMinValue_eq_leftDerivAt_sub_rightDerivAt`.
* **Green function (`\eqref{Gxy}`)**:
  `Papers.arxiv_2311_00708.greenKernel`, `Papers.arxiv_2311_00708.greenFunction`,
  `Papers.arxiv_2311_00708.potentialInner_greenKernel`,
  `Papers.arxiv_2311_00708.greenFunction_symm`.
* **Two-point ratio identities and `W^{1,\infty}_{loc}` regularity
  (`\eqref{ua'}`)**:
  `Papers.arxiv_2311_00708.firstMinSol_eq_div_of_le_left`,
  `Papers.arxiv_2311_00708.firstMinSol_eq_div_of_ge_right`,
  `Papers.arxiv_2311_00708.counterexample_firstMinSol_div_const_one`,
  `Papers.arxiv_2311_00708.not_firstMinSol_eq_div_at_left_of_lt`,
  `Papers.arxiv_2311_00708.leftDerivAt_eq_deriv_div_of_lt`,
  `Papers.arxiv_2311_00708.rightDerivAt_eq_deriv_div_of_gt`,
  `Papers.arxiv_2311_00708.memWkpLocReal_top_one_leftDerivAt`,
  `Papers.arxiv_2311_00708.memWkpLocReal_top_one_rightDerivAt`.

## Source correspondence

* `arXiv:2311.00708`, Section 3, L420–533:
  `u_a'(a_±)`, Proposition `\eqref{Gxy}`, Lemma `\label{lem-uab}`, and `\eqref{ua'}`, plus
  `\eqref{F}` from Section 4.

## Formalization Notes

* In `\label{lem-uab}` (`main.tex` L497), for `a ≤ b`, the second identity
  `u_b(x) = u_a(x) / u_a(b)` is printed with domain `(x ≥ a)`, whereas the mathematically valid
  domain is `x ≥ b` (matching the symmetric counterpart `x ≤ a` and its downstream application at
  `b < a` on L527). When `a < b`, evaluating at `x = a` gives `u_b(a) < 1 < 1 / u_a(b)`; see
  `counterexample_firstMinSol_div_const_one`, `not_firstMinSol_eq_div_at_left_of_lt`, and
  `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open TauCeti TauCeti.W1p
open scoped ContDiff Distributions ENNReal InnerProductSpace Interval NNReal Topology

namespace Papers.arxiv_2311_00708

local instance : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩

/-! ### Private integration helpers -/

section Helpers

private lemma integrable_potential_mul_firstMinSol {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (a : ℝ) :
    Integrable (fun x : ℝ ↦ V x * realLineEval (firstMinSol V a) x) volume := by
  have hs₀ : 0 < Real.sqrt v₀ := Real.sqrt_pos.mpr hV.v₀_pos
  have hexp_int : Integrable (fun x : ℝ ↦ Real.exp (-Real.sqrt v₀ * |x - a|)) volume := by
    let e := realLineExp a (Real.sqrt v₀ / 2) (by linarith)
    have hsq := ((Lp.memLp (h1ValueL e)).ae_eq (h1ValueL_ae_eq_realLineEval e)).integrable_sq
    refine hsq.congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only [e]
    rw [realLineEval_realLineExp, sq, ← Real.exp_add]
    ring_nf
  have hu_int : Integrable (realLineEval (firstMinSol V a)) volume := by
    refine hexp_int.mono' (continuous_realLineEval (firstMinSol V a)).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (firstMinSol_pos hV a x).le]
    exact firstMinSol_le_exp_neg_sqrt_v₀ hV a x
  refine hu_int.bdd_mul hV.aestronglyMeasurable (c := v₁) ?_
  filter_upwards [hV.ae_le] with x ⟨hx₀, hx₁⟩
  rw [Real.norm_of_nonneg (hV.v₀_pos.le.trans hx₀)]
  exact hx₁

private lemma setIntegral_Iic_sub {f : ℝ → ℝ} (hf : Integrable f volume) (x y : ℝ) :
    (∫ t in Iic y, f t) - ∫ t in Iic x, f t = ∫ t in x..y, f t := by
  have hle : ∀ p q : ℝ, p ≤ q → (∫ t in Iic q, f t) - ∫ t in Iic p, f t = ∫ t in p..q, f t :=
    fun p q hpq ↦ by
      rw [← Iic_union_Ioc_eq_Iic hpq, setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        hf.integrableOn hf.integrableOn, intervalIntegral.integral_of_le hpq]
      ring
  rcases le_total x y with h | h
  · exact hle x y h
  · rw [intervalIntegral.integral_symm]; linarith [hle y x h]

private lemma neg_setIntegral_Ici_sub {f : ℝ → ℝ} (hf : Integrable f volume) (x y : ℝ) :
    (-(∫ t in Ici y, f t)) - (-(∫ t in Ici x, f t)) = ∫ t in x..y, f t := by
  have hle : ∀ p q : ℝ, p ≤ q →
      (-(∫ t in Ici q, f t)) - (-(∫ t in Ici p, f t)) = ∫ t in p..q, f t :=
    fun p q hpq ↦ by
      rw [integral_Ici_eq_integral_Ioi, integral_Ici_eq_integral_Ioi]
      have hunion : Ioc p q ∪ Ioi q = Ioi p := Ioc_union_Ioi_eq_Ioi hpq
      have hdisj : Disjoint (Ioc p q) (Ioi q) :=
        Set.disjoint_iff.mpr fun _ ⟨ht1, ht2⟩ ↦ not_lt_of_ge ht1.2 ht2
      rw [← hunion, setIntegral_union hdisj measurableSet_Ioi hf.integrableOn hf.integrableOn,
        intervalIntegral.integral_of_le hpq]
      ring
  rcases le_total x y with h | h
  · exact hle x y h
  · rw [intervalIntegral.integral_symm]; linarith [hle y x h]

private lemma continuous_setIntegral_Iic {f : ℝ → ℝ} (hf : Integrable f volume) :
    Continuous (fun x : ℝ ↦ ∫ t in Iic x, f t) := by
  have heq : (fun x : ℝ ↦ ∫ t in Iic x, f t) =
      fun x : ℝ ↦ (∫ t in Iic (0 : ℝ), f t) + ∫ t in (0 : ℝ)..x, f t := by
    ext x; linarith [setIntegral_Iic_sub hf 0 x]
  rw [heq, continuous_iff_continuousAt]
  intro x
  let m := min (0 : ℝ) x - 1
  let M := max (0 : ℝ) x + 1
  have hint : IntervalIntegrable f volume m M := hf.intervalIntegrable
  have h0 : (0 : ℝ) ∈ uIcc m M :=
    Icc_subset_uIcc ⟨by dsimp [m]; linarith [min_le_left (0 : ℝ) x],
      by dsimp [M]; linarith [le_max_left (0 : ℝ) x]⟩
  have hcontOn : ContinuousOn (fun y ↦ (∫ t in Iic (0 : ℝ), f t) + ∫ t in (0 : ℝ)..y, f t)
      (Icc m M) :=
    continuousOn_const.add ((continuousOn_primitive_interval' hint h0).mono Icc_subset_uIcc)
  exact hcontOn.continuousAt (Icc_mem_nhds (by dsimp [m]; linarith [min_le_right (0 : ℝ) x])
    (by dsimp [M]; linarith [le_max_right (0 : ℝ) x]))

private lemma continuous_neg_setIntegral_Ici {f : ℝ → ℝ} (hf : Integrable f volume) :
    Continuous (fun x : ℝ ↦ -(∫ t in Ici x, f t)) := by
  have heq : (fun x : ℝ ↦ -(∫ t in Ici x, f t)) =
      fun x : ℝ ↦ (-(∫ t in Ici (0 : ℝ), f t)) + ∫ t in (0 : ℝ)..x, f t := by
    ext x; linarith [neg_setIntegral_Ici_sub hf 0 x]
  rw [heq, continuous_iff_continuousAt]
  intro x
  let m := min (0 : ℝ) x - 1
  let M := max (0 : ℝ) x + 1
  have hint : IntervalIntegrable f volume m M := hf.intervalIntegrable
  have h0 : (0 : ℝ) ∈ uIcc m M :=
    Icc_subset_uIcc ⟨by dsimp [m]; linarith [min_le_left (0 : ℝ) x],
      by dsimp [M]; linarith [le_max_left (0 : ℝ) x]⟩
  have hcontOn : ContinuousOn (fun y ↦ (-(∫ t in Ici (0 : ℝ), f t)) + ∫ t in (0 : ℝ)..y, f t)
      (Icc m M) :=
    continuousOn_const.add ((continuousOn_primitive_interval' hint h0).mono Icc_subset_uIcc)
  exact hcontOn.continuousAt (Icc_mem_nhds (by dsimp [m]; linarith [min_le_right (0 : ℝ) x])
    (by dsimp [M]; linarith [le_max_right (0 : ℝ) x]))

private lemma ae_hasDerivAt_setIntegral_Iic {f : ℝ → ℝ} (hf : Integrable f volume) :
    ∀ᵐ x ∂volume, HasDerivAt (fun y : ℝ ↦ ∫ t in Iic y, f t) (f x) x := by
  have hf_loc : MemLpLocReal 1 univ f :=
    (memLpLocReal_one_iff_locallyIntegrableOn isOpen_univ.isLocallyClosed).mpr
      (hf.locallyIntegrable.locallyIntegrableOn _)
  have htop : Opens.interior (univ : Set ℝ) = ⊤ := SetLike.coe_injective (by simp)
  have hweak : HasWeakLineDerivOn volume ⊤ (fun y : ℝ ↦ ∫ t in Iic y, f t) f 1 := by
    refine hasWeakLineDerivOn_iff_locally.mpr fun x _ ↦ ?_
    refine ⟨⟨Ioo (x - 1) (x + 1), isOpen_Ioo⟩, ⟨by linarith, by linarith⟩, ?_⟩
    refine (hasWeakLineDerivOn_Ioo_iff_exists_ae_eq_add_intervalIntegral
      (hf.locallyIntegrable.locallyIntegrableOn _) ⟨by linarith, by linarith⟩).mpr
      ⟨∫ t in Iic x, f t, Eventually.of_forall fun t ↦ ?_⟩
    linarith [setIntegral_Iic_sub hf x t]
  have hw : MemWkpLocReal 1 univ 1 (fun y : ℝ ↦ ∫ t in Iic y, f t) :=
    ⟨(continuous_setIntegral_Iic hf).continuousOn.memLpLocReal, f, by rwa [htop], hf_loc⟩
  exact hw.ae_hasDerivAt_of_continuous (continuous_setIntegral_Iic hf) hweak

private lemma ae_hasDerivAt_neg_setIntegral_Ici {f : ℝ → ℝ} (hf : Integrable f volume) :
    ∀ᵐ x ∂volume, HasDerivAt (fun y : ℝ ↦ -(∫ t in Ici y, f t)) (f x) x := by
  have hf_loc : MemLpLocReal 1 univ f :=
    (memLpLocReal_one_iff_locallyIntegrableOn isOpen_univ.isLocallyClosed).mpr
      (hf.locallyIntegrable.locallyIntegrableOn _)
  have htop : Opens.interior (univ : Set ℝ) = ⊤ := SetLike.coe_injective (by simp)
  have hweak : HasWeakLineDerivOn volume ⊤ (fun y : ℝ ↦ -(∫ t in Ici y, f t)) f 1 := by
    refine hasWeakLineDerivOn_iff_locally.mpr fun x _ ↦ ?_
    refine ⟨⟨Ioo (x - 1) (x + 1), isOpen_Ioo⟩, ⟨by linarith, by linarith⟩, ?_⟩
    refine (hasWeakLineDerivOn_Ioo_iff_exists_ae_eq_add_intervalIntegral
      (hf.locallyIntegrable.locallyIntegrableOn _) ⟨by linarith, by linarith⟩).mpr
      ⟨-(∫ t in Ici x, f t), Eventually.of_forall fun t ↦ ?_⟩
    linarith [neg_setIntegral_Ici_sub hf x t]
  have hw : MemWkpLocReal 1 univ 1 (fun y : ℝ ↦ -(∫ t in Ici y, f t)) :=
    ⟨(continuous_neg_setIntegral_Ici hf).continuousOn.memLpLocReal, f, by rwa [htop], hf_loc⟩
  exact hw.ae_hasDerivAt_of_continuous (continuous_neg_setIntegral_Ici hf) hweak

end Helpers

/-! ### One-sided derivatives `u_a'(a_±)` and energy formula `\eqref{F}` -/

section OneSidedDerivatives

/-- Left derivative `u_a'(a_-)` of `realLineEval (firstMinSol V a)` at `x = a`. -/
def leftDerivAt (V : ℝ → ℝ) (a : ℝ) : ℝ :=
  derivWithin (realLineEval (firstMinSol V a)) (Iic a) a

/-- Definitional formula for `leftDerivAt`. -/
theorem leftDerivAt_def (V : ℝ → ℝ) (a : ℝ) :
    leftDerivAt V a = derivWithin (realLineEval (firstMinSol V a)) (Iic a) a := by
  unfold leftDerivAt; rfl

/-- Right derivative `u_a'(a_+)` of `realLineEval (firstMinSol V a)` at `x = a`. -/
def rightDerivAt (V : ℝ → ℝ) (a : ℝ) : ℝ :=
  derivWithin (realLineEval (firstMinSol V a)) (Ici a) a

/-- Definitional formula for `rightDerivAt`. -/
theorem rightDerivAt_def (V : ℝ → ℝ) (a : ℝ) :
    rightDerivAt V a = derivWithin (realLineEval (firstMinSol V a)) (Ici a) a := by
  unfold rightDerivAt; rfl

/-- Existence and integral formula for the left derivative of `u_a` at `x = a`. -/
theorem hasDerivWithinAt_firstMinSol_Iic {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (a : ℝ) :
    HasDerivWithinAt (realLineEval (firstMinSol V a))
      (∫ t in Iic a, V t * realLineEval (firstMinSol V a) t) (Iic a) a := by
  let u := firstMinSol V a
  let gL : ℝ → ℝ := fun y ↦ ∫ t in Iic y, V t * realLineEval u t
  have hgL_cont : Continuous gL :=
    continuous_setIntegral_Iic (integrable_potential_mul_firstMinSol hV a)
  have hftc : ∀ y ∈ Iic a, realLineEval u y = realLineEval u a + ∫ s in a..y, gL s := by
    intro y hy
    rw [← sub_eq_iff_eq_add', realLineEval_sub_eq_integral_h1DerivL u a y]
    rcases (mem_Iic.mp hy).eq_or_lt with rfl | hlt
    · simp
    · rw [intervalIntegral.integral_symm, intervalIntegral.integral_symm (b := a)]
      congr 1
      refine intervalIntegral.integral_congr_ae ?_
      have hae_ne : ∀ᵐ s ∂volume, s ≠ a := by rw [ae_iff]; simp
      filter_upwards [h1DerivL_firstMinSol_ae_eq_deriv hV a, hae_ne] with s hs hne hsmem
      rw [uIoc_of_le hlt.le] at hsmem
      have hslt : s < a := lt_of_le_of_ne hsmem.2 hne
      rw [hs, deriv_firstMinSol_eq_integral_Iic hV hslt]
  have hprim : HasDerivAt (fun y ↦ realLineEval u a + ∫ s in a..y, gL s) (gL a) a :=
    (hgL_cont.integral_hasStrictDerivAt a a).hasDerivAt.const_add (realLineEval u a)
  exact hprim.hasDerivWithinAt.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun y hy ↦ hftc y hy)
    (hftc a le_rfl)

/-- Existence and integral formula for the right derivative of `u_a` at `x = a`. -/
theorem hasDerivWithinAt_firstMinSol_Ici {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (a : ℝ) :
    HasDerivWithinAt (realLineEval (firstMinSol V a))
      (-(∫ t in Ici a, V t * realLineEval (firstMinSol V a) t)) (Ici a) a := by
  let u := firstMinSol V a
  let gR : ℝ → ℝ := fun y ↦ -(∫ t in Ici y, V t * realLineEval u t)
  have hgR_cont : Continuous gR :=
    continuous_neg_setIntegral_Ici (integrable_potential_mul_firstMinSol hV a)
  have hftc : ∀ y ∈ Ici a, realLineEval u y = realLineEval u a + ∫ s in a..y, gR s := by
    intro y hy
    rw [← sub_eq_iff_eq_add', realLineEval_sub_eq_integral_h1DerivL u a y]
    rcases (mem_Ici.mp hy).eq_or_lt with rfl | hgt
    · simp
    · refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [h1DerivL_firstMinSol_ae_eq_deriv hV a] with s hs hsmem
      rw [uIoc_of_le hgt.le] at hsmem
      rw [hs, deriv_firstMinSol_eq_neg_integral_Ici hV hsmem.1]
  have hprim : HasDerivAt (fun y ↦ realLineEval u a + ∫ s in a..y, gR s) (gR a) a :=
    (hgR_cont.integral_hasStrictDerivAt a a).hasDerivAt.const_add (realLineEval u a)
  exact hprim.hasDerivWithinAt.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun y hy ↦ hftc y hy)
    (hftc a le_rfl)

/-- Left-tail integral formula `u_a'(a_-) = ∫_{-∞}^a V(t) u_a(t) dt`. -/
theorem leftDerivAt_eq_integral_Iic {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (a : ℝ) :
    leftDerivAt V a = ∫ t in Iic a, V t * realLineEval (firstMinSol V a) t :=
  (hasDerivWithinAt_firstMinSol_Iic hV a).derivWithin (uniqueDiffWithinAt_Iic a)

/-- Right-tail integral formula `u_a'(a_+) = -∫_a^∞ V(t) u_a(t) dt`. -/
theorem rightDerivAt_eq_neg_integral_Ici {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (a : ℝ) :
    rightDerivAt V a = -(∫ t in Ici a, V t * realLineEval (firstMinSol V a) t) :=
  (hasDerivWithinAt_firstMinSol_Ici hV a).derivWithin (uniqueDiffWithinAt_Ici a)

/-- Two-sided bounds `v₀ / √v₁ ≤ u_a'(a_-) ≤ v₁ / √v₀` for the left derivative at `a`. -/
theorem leftDerivAt_bounds {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (a : ℝ) :
    v₀ / Real.sqrt v₁ ≤ leftDerivAt V a ∧ leftDerivAt V a ≤ v₁ / Real.sqrt v₀ := by
  let gL : ℝ → ℝ := fun x ↦ ∫ t in Iic x, V t * realLineEval (firstMinSol V a) t
  have hgL_cont : Continuous gL :=
    continuous_setIntegral_Iic (integrable_potential_mul_firstMinSol hV a)
  have hlim : Tendsto gL (nhdsWithin a (Iio a)) (𝓝 (leftDerivAt V a)) := by
    rw [leftDerivAt_eq_integral_Iic hV a]
    exact hgL_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlow_lim : Tendsto (fun x : ℝ ↦ (v₀ / Real.sqrt v₁) * Real.exp (-Real.sqrt v₁ * |x - a|))
      (nhdsWithin a (Iio a)) (𝓝 (v₀ / Real.sqrt v₁)) := by
    have hcont : Continuous (fun x : ℝ ↦
        (v₀ / Real.sqrt v₁) * Real.exp (-Real.sqrt v₁ * |x - a|)) := by fun_prop
    have h1 : Tendsto (fun x : ℝ ↦ (v₀ / Real.sqrt v₁) * Real.exp (-Real.sqrt v₁ * |x - a|))
        (nhdsWithin a (Iio a)) (𝓝 ((v₀ / Real.sqrt v₁) * Real.exp (-Real.sqrt v₁ * |a - a|))) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa using h1
  have hhigh_lim : Tendsto (fun x : ℝ ↦ (v₁ / Real.sqrt v₀) * Real.exp (-Real.sqrt v₀ * |x - a|))
      (nhdsWithin a (Iio a)) (𝓝 (v₁ / Real.sqrt v₀)) := by
    have hcont : Continuous (fun x : ℝ ↦
        (v₁ / Real.sqrt v₀) * Real.exp (-Real.sqrt v₀ * |x - a|)) := by fun_prop
    have h1 : Tendsto (fun x : ℝ ↦ (v₁ / Real.sqrt v₀) * Real.exp (-Real.sqrt v₀ * |x - a|))
        (nhdsWithin a (Iio a)) (𝓝 ((v₁ / Real.sqrt v₀) * Real.exp (-Real.sqrt v₀ * |a - a|))) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa using h1
  have hev : ∀ᶠ x in nhdsWithin a (Iio a),
      (v₀ / Real.sqrt v₁) * Real.exp (-Real.sqrt v₁ * |x - a|) ≤ gL x ∧
        gL x ≤ (v₁ / Real.sqrt v₀) * Real.exp (-Real.sqrt v₀ * |x - a|) := by
    filter_upwards [self_mem_nhdsWithin] with x (hxa : x < a)
    have hb := firstMinSol_deriv_bounds hV (ne_of_lt hxa)
    rw [realSign_of_pos (sub_pos.mpr hxa), one_mul, deriv_firstMinSol_eq_integral_Iic hV hxa] at hb
    exact hb
  exact ⟨le_of_tendsto_of_tendsto hlow_lim hlim (hev.mono fun _ h ↦ h.1),
    le_of_tendsto_of_tendsto hlim hhigh_lim (hev.mono fun _ h ↦ h.2)⟩

/-- Two-sided bounds `v₀ / √v₁ ≤ -u_a'(a_+) ≤ v₁ / √v₀` for the right derivative at `a`. -/
theorem neg_rightDerivAt_bounds {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (a : ℝ) :
    v₀ / Real.sqrt v₁ ≤ -rightDerivAt V a ∧ -rightDerivAt V a ≤ v₁ / Real.sqrt v₀ := by
  let gR : ℝ → ℝ := fun x ↦ ∫ t in Ici x, V t * realLineEval (firstMinSol V a) t
  have hgR_cont : Continuous gR := by
    have hneg := continuous_neg_setIntegral_Ici (integrable_potential_mul_firstMinSol hV a)
    simpa using hneg.neg
  have hlim : Tendsto gR (nhdsWithin a (Ioi a)) (𝓝 (-rightDerivAt V a)) := by
    rw [rightDerivAt_eq_neg_integral_Ici hV a, neg_neg]
    exact hgR_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlow_lim : Tendsto (fun x : ℝ ↦ (v₀ / Real.sqrt v₁) * Real.exp (-Real.sqrt v₁ * |x - a|))
      (nhdsWithin a (Ioi a)) (𝓝 (v₀ / Real.sqrt v₁)) := by
    have hcont : Continuous (fun x : ℝ ↦
        (v₀ / Real.sqrt v₁) * Real.exp (-Real.sqrt v₁ * |x - a|)) := by fun_prop
    have h1 : Tendsto (fun x : ℝ ↦ (v₀ / Real.sqrt v₁) * Real.exp (-Real.sqrt v₁ * |x - a|))
        (nhdsWithin a (Ioi a)) (𝓝 ((v₀ / Real.sqrt v₁) * Real.exp (-Real.sqrt v₁ * |a - a|))) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa using h1
  have hhigh_lim : Tendsto (fun x : ℝ ↦ (v₁ / Real.sqrt v₀) * Real.exp (-Real.sqrt v₀ * |x - a|))
      (nhdsWithin a (Ioi a)) (𝓝 (v₁ / Real.sqrt v₀)) := by
    have hcont : Continuous (fun x : ℝ ↦
        (v₁ / Real.sqrt v₀) * Real.exp (-Real.sqrt v₀ * |x - a|)) := by fun_prop
    have h1 : Tendsto (fun x : ℝ ↦ (v₁ / Real.sqrt v₀) * Real.exp (-Real.sqrt v₀ * |x - a|))
        (nhdsWithin a (Ioi a)) (𝓝 ((v₁ / Real.sqrt v₀) * Real.exp (-Real.sqrt v₀ * |a - a|))) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa using h1
  have hev : ∀ᶠ x in nhdsWithin a (Ioi a),
      (v₀ / Real.sqrt v₁) * Real.exp (-Real.sqrt v₁ * |x - a|) ≤ gR x ∧
        gR x ≤ (v₁ / Real.sqrt v₀) * Real.exp (-Real.sqrt v₀ * |x - a|) := by
    filter_upwards [self_mem_nhdsWithin] with x (hax : a < x)
    have hb := firstMinSol_deriv_bounds hV (ne_of_gt hax)
    rw [realSign_of_neg (sub_neg.mpr hax), deriv_firstMinSol_eq_neg_integral_Ici hV hax,
      neg_one_mul, neg_neg] at hb
    exact hb
  exact ⟨le_of_tendsto_of_tendsto hlow_lim hlim (hev.mono fun _ h ↦ h.1),
    le_of_tendsto_of_tendsto hlim hhigh_lim (hev.mono fun _ h ↦ h.2)⟩

/-- Strict positivity `0 < u_a'(a_-)`. -/
theorem leftDerivAt_pos {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (a : ℝ) : 0 < leftDerivAt V a :=
  (div_pos hV.v₀_pos (Real.sqrt_pos.mpr hV.v₁_pos)).trans_le (leftDerivAt_bounds hV a).1

/-- Strict negativity `u_a'(a_+) < 0`. -/
theorem rightDerivAt_neg {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (a : ℝ) : rightDerivAt V a < 0 := by
  have h := (div_pos hV.v₀_pos (Real.sqrt_pos.mpr hV.v₁_pos)).trans_le
    (neg_rightDerivAt_bounds hV a).1
  linarith

/-- Strict positivity of the derivative jump `u_a'(a_-) - u_a'(a_+) > 0`. -/
theorem leftDerivAt_sub_rightDerivAt_pos {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (a : ℝ) :
    0 < leftDerivAt V a - rightDerivAt V a := by
  linarith [leftDerivAt_pos hV a, rightDerivAt_neg hV a]

/-- Nonvanishing of the derivative jump `u_a'(a_-) - u_a'(a_+) ≠ 0`. -/
theorem leftDerivAt_sub_rightDerivAt_ne_zero {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (a : ℝ) :
    leftDerivAt V a - rightDerivAt V a ≠ 0 :=
  (leftDerivAt_sub_rightDerivAt_pos hV a).ne'

/-- `realLineEval (firstMinSol V a)` is not differentiable at the peak `x = a`. -/
theorem not_differentiableAt_firstMinSol {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (a : ℝ) :
    ¬ DifferentiableAt ℝ (realLineEval (firstMinSol V a)) a := by
  intro hd
  have hL : leftDerivAt V a = deriv (realLineEval (firstMinSol V a)) a :=
    hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic a)
  have hR : rightDerivAt V a = deriv (realLineEval (firstMinSol V a)) a :=
    hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici a)
  linarith [leftDerivAt_sub_rightDerivAt_pos hV a]

private lemma lipschitzWith_firstMinSol {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (a : ℝ) :
    ∃ K : ℝ≥0, LipschitzWith K (realLineEval (firstMinSol V a)) := by
  let C : ℝ := v₁ / Real.sqrt v₀
  have hC : 0 ≤ C := div_nonneg hV.v₁_pos.le (Real.sqrt_nonneg _)
  refine ⟨⟨C, hC⟩, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [Real.dist_eq, Real.dist_eq, realLineEval_sub_eq_integral_h1DerivL]
  have hbd : ∀ᵐ t ∂volume, ‖(h1DerivL (firstMinSol V a) : ℝ → ℝ) t‖ ≤ C := by
    have hae_ne : ∀ᵐ t ∂volume, t ≠ a := by rw [ae_iff]; simp
    filter_upwards [h1DerivL_firstMinSol_ae_eq_deriv hV a, hae_ne] with t ht hne
    rw [ht]
    have hb := firstMinSol_deriv_bounds hV hne
    have hsgn : |realSign (a - t) * deriv (realLineEval (firstMinSol V a)) t| =
        |deriv (realLineEval (firstMinSol V a)) t| := by
      rw [abs_mul]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [realSign_of_pos (sub_pos.mpr hlt), _root_.abs_one, one_mul]
      · rw [realSign_of_neg (sub_neg.mpr hgt), _root_.abs_neg, _root_.abs_one, one_mul]
    have hpos : 0 ≤ realSign (a - t) * deriv (realLineEval (firstMinSol V a)) t :=
      (mul_nonneg (div_nonneg hV.v₀_pos.le (Real.sqrt_nonneg _)) (Real.exp_nonneg _)).trans hb.1
    rw [Real.norm_eq_abs, ← hsgn, abs_of_nonneg hpos]
    refine hb.2.trans ?_
    have hexp : Real.exp (-Real.sqrt v₀ * |t - a|) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith [Real.sqrt_pos.mpr hV.v₀_pos, abs_nonneg (t - a)]
    calc C * Real.exp (-Real.sqrt v₀ * |t - a|) ≤ C * 1 := mul_le_mul_of_nonneg_left hexp hC
      _ = C := mul_one _
  calc ‖∫ t in y..x, (h1DerivL (firstMinSol V a) : ℝ → ℝ) t‖
      ≤ C * |x - y| := intervalIntegral.norm_integral_le_of_norm_le_const_ae
        (hbd.mono fun _ h _ ↦ h)
    _ = (⟨C, hC⟩ : ℝ≥0) * |x - y| := rfl

private lemma lipschitzWith_setIntegral_Iic_potential_mul {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (a : ℝ) :
    ∃ K : ℝ≥0,
      LipschitzWith K (fun x : ℝ ↦ ∫ t in Iic x, V t * realLineEval (firstMinSol V a) t) := by
  refine ⟨⟨v₁, hV.v₁_pos.le⟩, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [Real.dist_eq, Real.dist_eq,
    setIntegral_Iic_sub (integrable_potential_mul_firstMinSol hV a) y x]
  have hbd : ∀ᵐ t ∂volume, ‖V t * realLineEval (firstMinSol V a) t‖ ≤ v₁ := by
    filter_upwards [hV.ae_le] with t ⟨ht₀, ht₁⟩
    have hu_le : |realLineEval (firstMinSol V a) t| ≤ 1 := by
      rw [← realLineSupNorm_firstMinSol hV a]
      exact abs_realLineEval_le_realLineSupNorm (firstMinSol V a) t
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hV.v₀_pos.le.trans ht₀)]
    nlinarith [abs_nonneg (realLineEval (firstMinSol V a) t), hV.v₁_pos]
  calc ‖∫ t in y..x, V t * realLineEval (firstMinSol V a) t‖
      ≤ v₁ * |x - y| := intervalIntegral.norm_integral_le_of_norm_le_const_ae
        (hbd.mono fun _ h _ ↦ h)
    _ = (⟨v₁, hV.v₁_pos.le⟩ : ℝ≥0) * |x - y| := rfl

private lemma lipschitzWith_neg_setIntegral_Ici_potential_mul {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (a : ℝ) :
    ∃ K : ℝ≥0,
      LipschitzWith K (fun x : ℝ ↦ -(∫ t in Ici x, V t * realLineEval (firstMinSol V a) t)) := by
  refine ⟨⟨v₁, hV.v₁_pos.le⟩, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [Real.dist_eq, Real.dist_eq,
    neg_setIntegral_Ici_sub (integrable_potential_mul_firstMinSol hV a) y x]
  have hbd : ∀ᵐ t ∂volume, ‖V t * realLineEval (firstMinSol V a) t‖ ≤ v₁ := by
    filter_upwards [hV.ae_le] with t ⟨ht₀, ht₁⟩
    have hu_le : |realLineEval (firstMinSol V a) t| ≤ 1 := by
      rw [← realLineSupNorm_firstMinSol hV a]
      exact abs_realLineEval_le_realLineSupNorm (firstMinSol V a) t
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hV.v₀_pos.le.trans ht₀)]
    nlinarith [abs_nonneg (realLineEval (firstMinSol V a) t), hV.v₁_pos]
  calc ‖∫ t in y..x, V t * realLineEval (firstMinSol V a) t‖
      ≤ v₁ * |x - y| := intervalIntegral.norm_integral_le_of_norm_le_const_ae
        (hbd.mono fun _ h _ ↦ h)
    _ = (⟨v₁, hV.v₁_pos.le⟩ : ℝ≥0) * |x - y| := rfl

/-- **Energy identity for `u_a`**: `I(u_a; V) = u_a'(a_-) - u_a'(a_+)`. -/
theorem potentialEnergy_firstMinSol_eq_sub {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (a : ℝ) :
    potentialEnergy V (firstMinSol V a) = leftDerivAt V a - rightDerivAt V a := by
  let u := firstMinSol V a
  let f : ℝ → ℝ := fun x ↦
    (h1DerivL u : ℝ → ℝ) x * (h1DerivL u : ℝ → ℝ) x +
      V x * (h1ValueL u : ℝ → ℝ) x * (h1ValueL u : ℝ → ℝ) x
  let gL : ℝ → ℝ := fun x ↦ ∫ t in Iic x, V t * realLineEval u t
  let gR : ℝ → ℝ := fun x ↦ -(∫ t in Ici x, V t * realLineEval u t)
  obtain ⟨Ku, hKu⟩ := lipschitzWith_firstMinSol hV a
  obtain ⟨KL, hKL⟩ := lipschitzWith_setIntegral_Iic_potential_mul hV a
  obtain ⟨KR, hKR⟩ := lipschitzWith_neg_setIntegral_Ici_potential_mul hV a
  have hf_int : Integrable f volume := integrable_potentialInner hV u u
  have h_ibp : ∀ R : ℝ, 0 < R →
      ∫ x in (a - R)..(a + R), f x =
        leftDerivAt V a - rightDerivAt V a +
          realLineEval u (a + R) * gR (a + R) - realLineEval u (a - R) * gL (a - R) := by
    intro R hR
    have hL_int : ∫ x in (a - R)..a, f x =
        realLineEval u a * gL a - realLineEval u (a - R) * gL (a - R) := by
      have hAC : AbsolutelyContinuousOnInterval (fun x ↦ realLineEval u x * gL x) (a - R) a :=
        hKu.lipschitzOnWith.absolutelyContinuousOnInterval.mul
          hKL.lipschitzOnWith.absolutelyContinuousOnInterval
      have hderiv : ∀ᵐ x, x ∈ uIoc (a - R) a →
          HasDerivAt (fun x ↦ realLineEval u x * gL x) (f x) x := by
        rw [uIoc_of_le (by linarith)]
        have hae_ne : ∀ᵐ x ∂volume, x ≠ a := by rw [ae_iff]; simp
        filter_upwards [ae_hasDerivAt_setIntegral_Iic (integrable_potential_mul_firstMinSol hV a),
          h1DerivL_firstMinSol_ae_eq_deriv hV a, h1ValueL_ae_eq_realLineEval u, hae_ne] with
          x hdgL hd1 hval hne hmem
        have hxa : x < a := lt_of_le_of_ne hmem.2 hne
        have hdu := hasDerivAt_firstMinSol_of_lt hV hxa
        have hd_prod := hdu.mul hdgL
        refine hd_prod.congr_deriv ?_
        dsimp only [f]
        rw [hd1, deriv_firstMinSol_eq_integral_Iic hV hxa, hval]
        change gL x * gL x + realLineEval u x * (V x * realLineEval u x) =
          gL x * gL x + V x * realLineEval u x * realLineEval u x
        ring
      exact hAC.integral_eq_sub_of_ae_hasDerivAt hderiv
    have hR_int : ∫ x in a..(a + R), f x =
        realLineEval u (a + R) * gR (a + R) - realLineEval u a * gR a := by
      have hAC : AbsolutelyContinuousOnInterval (fun x ↦ realLineEval u x * gR x) a (a + R) :=
        hKu.lipschitzOnWith.absolutelyContinuousOnInterval.mul
          hKR.lipschitzOnWith.absolutelyContinuousOnInterval
      have hderiv : ∀ᵐ x, x ∈ uIoc a (a + R) →
          HasDerivAt (fun x ↦ realLineEval u x * gR x) (f x) x := by
        rw [uIoc_of_le (by linarith)]
        filter_upwards [ae_hasDerivAt_neg_setIntegral_Ici
            (integrable_potential_mul_firstMinSol hV a),
          h1DerivL_firstMinSol_ae_eq_deriv hV a, h1ValueL_ae_eq_realLineEval u] with
          x hdgR hd1 hval hmem
        have hdu := hasDerivAt_firstMinSol_of_gt hV hmem.1
        have hd_prod := hdu.mul hdgR
        refine hd_prod.congr_deriv ?_
        dsimp only [f]
        rw [hd1, deriv_firstMinSol_eq_neg_integral_Ici hV hmem.1, hval]
        change gR x * gR x + realLineEval u x * (V x * realLineEval u x) =
          gR x * gR x + V x * realLineEval u x * realLineEval u x
        ring
      exact hAC.integral_eq_sub_of_ae_hasDerivAt hderiv
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hf_int.intervalIntegrable (a := a - R) (b := a))
      (hf_int.intervalIntegrable (a := a) (b := a + R)), hL_int, hR_int]
    have hua : realLineEval u a = 1 := realLineEval_firstMinSol_self hV a
    have hgLa : gL a = leftDerivAt V a := (leftDerivAt_eq_integral_Iic hV a).symm
    have hgRa : gR a = rightDerivAt V a := (rightDerivAt_eq_neg_integral_Ici hV a).symm
    rw [hua, hgLa, hgRa]
    ring
  have hlim_int : Tendsto (fun n : ℕ ↦ ∫ x in (a - ((n : ℝ) + 1))..(a + ((n : ℝ) + 1)), f x)
      atTop (𝓝 (potentialEnergy V u)) := by
    rw [potentialEnergy_def, potentialInner_def]
    have hbot : Tendsto (fun n : ℕ ↦ a - ((n : ℝ) + 1)) atTop atBot := by
      have hn : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      simpa [sub_eq_add_neg, add_comm] using
        (tendsto_neg_atTop_atBot.comp hn).atBot_add (tendsto_const_nhds (x := a))
    have htop : Tendsto (fun n : ℕ ↦ a + ((n : ℝ) + 1)) atTop atTop := by
      have hn : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      simpa [add_comm] using hn.atTop_add (tendsto_const_nhds (x := a))
    exact intervalIntegral_tendsto_integral hf_int hbot htop
  have hbd_tendsto : Tendsto (fun n : ℕ ↦
      leftDerivAt V a - rightDerivAt V a +
        realLineEval u (a + ((n : ℝ) + 1)) * gR (a + ((n : ℝ) + 1)) -
        realLineEval u (a - ((n : ℝ) + 1)) * gL (a - ((n : ℝ) + 1)))
      atTop (𝓝 (leftDerivAt V a - rightDerivAt V a)) := by
    have hR0 : Tendsto (fun n : ℕ ↦
        realLineEval u (a + ((n : ℝ) + 1)) * gR (a + ((n : ℝ) + 1))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero
        (g := fun n : ℕ ↦ Real.exp (-Real.sqrt v₀ * ((n : ℝ) + 1)) * (v₁ / Real.sqrt v₀))
        (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_
      · let R : ℝ := (n : ℝ) + 1
        have hR : 0 < R := by dsimp [R]; positivity
        have hu_bd : |realLineEval u (a + R)| ≤ Real.exp (-Real.sqrt v₀ * R) := by
          rw [abs_of_pos (firstMinSol_pos hV a _)]
          have hb := firstMinSol_le_exp_neg_sqrt_v₀ hV a (a + R)
          rwa [add_sub_cancel_left, abs_of_pos hR] at hb
        have hgR_bd : |gR (a + R)| ≤ v₁ / Real.sqrt v₀ := by
          have hb := firstMinSol_deriv_bounds hV (x := a + R) (by linarith)
          rw [realSign_of_neg (by linarith), deriv_firstMinSol_eq_neg_integral_Ici hV (by linarith),
            neg_one_mul, neg_neg] at hb
          have hnn : 0 ≤ -gR (a + R) := by
            dsimp only [gR]
            rw [neg_neg]
            exact (mul_nonneg (div_nonneg hV.v₀_pos.le (Real.sqrt_nonneg _))
              (Real.exp_nonneg _)).trans hb.1
          rw [abs_of_nonpos (by linarith)]
          have hbd2 : -gR (a + R) ≤
              (v₁ / Real.sqrt v₀) * Real.exp (-Real.sqrt v₀ * |(a + R) - a|) := by
            dsimp only [gR]
            rw [neg_neg]
            exact hb.2
          refine hbd2.trans ?_
          have hexp : Real.exp (-Real.sqrt v₀ * |(a + R) - a|) ≤ 1 := by
            rw [Real.exp_le_one_iff]
            nlinarith [Real.sqrt_pos.mpr hV.v₀_pos, abs_nonneg ((a + R) - a)]
          calc (v₁ / Real.sqrt v₀) * Real.exp (-Real.sqrt v₀ * |(a + R) - a|)
              ≤ (v₁ / Real.sqrt v₀) * 1 :=
                mul_le_mul_of_nonneg_left hexp (div_nonneg hV.v₁_pos.le (Real.sqrt_nonneg _))
            _ = v₁ / Real.sqrt v₀ := mul_one _
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul hu_bd hgR_bd (abs_nonneg _) (Real.exp_nonneg _)
      · have hn : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        have hlin : Tendsto (fun n : ℕ ↦ -Real.sqrt v₀ * ((n : ℝ) + 1)) atTop atBot :=
          Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (Real.sqrt_pos.mpr hV.v₀_pos)) hn
        simpa using (Real.tendsto_exp_atBot.comp hlin).mul_const (v₁ / Real.sqrt v₀)
    have hL0 : Tendsto (fun n : ℕ ↦
        realLineEval u (a - ((n : ℝ) + 1)) * gL (a - ((n : ℝ) + 1))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero
        (g := fun n : ℕ ↦ Real.exp (-Real.sqrt v₀ * ((n : ℝ) + 1)) * (v₁ / Real.sqrt v₀))
        (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_
      · let R : ℝ := (n : ℝ) + 1
        have hR : 0 < R := by dsimp [R]; positivity
        have hu_bd : |realLineEval u (a - R)| ≤ Real.exp (-Real.sqrt v₀ * R) := by
          rw [abs_of_pos (firstMinSol_pos hV a _)]
          have hb := firstMinSol_le_exp_neg_sqrt_v₀ hV a (a - R)
          rwa [sub_sub_cancel_left, _root_.abs_neg, abs_of_pos hR] at hb
        have hgL_bd : |gL (a - R)| ≤ v₁ / Real.sqrt v₀ := by
          have hb := firstMinSol_deriv_bounds hV (x := a - R) (by linarith)
          rw [realSign_of_pos (by linarith), one_mul,
            deriv_firstMinSol_eq_integral_Iic hV (by linarith)] at hb
          have hnn : 0 ≤ gL (a - R) :=
            (mul_nonneg (div_nonneg hV.v₀_pos.le (Real.sqrt_nonneg _)) (Real.exp_nonneg _)).trans
              hb.1
          rw [abs_of_nonneg hnn]
          refine hb.2.trans ?_
          have hexp : Real.exp (-Real.sqrt v₀ * |(a - R) - a|) ≤ 1 := by
            rw [Real.exp_le_one_iff]
            nlinarith [Real.sqrt_pos.mpr hV.v₀_pos, abs_nonneg ((a - R) - a)]
          calc (v₁ / Real.sqrt v₀) * Real.exp (-Real.sqrt v₀ * |(a - R) - a|)
              ≤ (v₁ / Real.sqrt v₀) * 1 :=
                mul_le_mul_of_nonneg_left hexp (div_nonneg hV.v₁_pos.le (Real.sqrt_nonneg _))
            _ = v₁ / Real.sqrt v₀ := mul_one _
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul hu_bd hgL_bd (abs_nonneg _) (Real.exp_nonneg _)
      · have hn : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        have hlin : Tendsto (fun n : ℕ ↦ -Real.sqrt v₀ * ((n : ℝ) + 1)) atTop atBot :=
          Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (Real.sqrt_pos.mpr hV.v₀_pos)) hn
        simpa using (Real.tendsto_exp_atBot.comp hlin).mul_const (v₁ / Real.sqrt v₀)
    simpa using (tendsto_const_nhds (x := leftDerivAt V a - rightDerivAt V a)).add hR0 |>.sub hL0
  have heq : (fun n : ℕ ↦ ∫ x in (a - ((n : ℝ) + 1))..(a + ((n : ℝ) + 1)), f x) =
      fun n : ℕ ↦ leftDerivAt V a - rightDerivAt V a +
        realLineEval u (a + ((n : ℝ) + 1)) * gR (a + ((n : ℝ) + 1)) -
        realLineEval u (a - ((n : ℝ) + 1)) * gL (a - ((n : ℝ) + 1)) :=
    funext fun n ↦ h_ibp ((n : ℝ) + 1) (by positivity)
  rw [heq] at hlim_int
  exact tendsto_nhds_unique hlim_int hbd_tendsto

/-- **Jump formula `\eqref{F}`** for the first-step minimum value: `F(a) = u_a'(a_-) - u_a'(a_+)`.
-/
theorem firstMinValue_eq_leftDerivAt_sub_rightDerivAt {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (a : ℝ) :
    firstMinValue V a = leftDerivAt V a - rightDerivAt V a := by
  rw [← potentialEnergy_firstMinSol hV a, potentialEnergy_firstMinSol_eq_sub hV a]

/-- Reproducing inner product identity `(u_a, v)_V = (u_a'(a_-) - u_a'(a_+)) v(a)` for all
`v ∈ H¹(ℝ)`. -/
theorem potentialInner_firstMinSol_eq_mul_realLineEval {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (a : ℝ) (v : W1p volume (⊤ : Opens ℝ) 2) :
    potentialInner V (firstMinSol V a) v =
      (leftDerivAt V a - rightDerivAt V a) * realLineEval v a := by
  let u := firstMinSol V a
  let w := v - realLineEval v a • u
  have hw_at : realLineEval w a = 0 := by
    rw [realLineEval_sub, realLineEval_smul, realLineEval_firstMinSol_self hV a, mul_one, sub_self]
  have hortho : potentialInner V u w = 0 := potentialInner_firstMinSol_eq_zero hV a hw_at
  have hv_eq : v = realLineEval v a • u + w := by simp [w]
  calc potentialInner V u v
      = potentialInner V u (realLineEval v a • u + w) := by rw [← hv_eq]
    _ = potentialInner V u (realLineEval v a • u) + potentialInner V u w :=
        potentialInner_add_right hV u _ w
    _ = realLineEval v a * potentialEnergy V u := by
        rw [hortho, add_zero, potentialInner_smul_right V, potentialEnergy_def]
    _ = (leftDerivAt V a - rightDerivAt V a) * realLineEval v a := by
        rw [potentialEnergy_firstMinSol_eq_sub hV a, mul_comm]

/-! ### Green function `\eqref{Gxy}` -/

/-- The Green kernel `g_y := (u_y'(y_-) - u_y'(y_+))⁻¹ • u_y ∈ H¹(ℝ)` for `L = -d²/dx² + V`. -/
def greenKernel (V : ℝ → ℝ) (y : ℝ) : W1p volume (⊤ : Opens ℝ) 2 :=
  (leftDerivAt V y - rightDerivAt V y)⁻¹ • firstMinSol V y

/-- Definitional formula for `greenKernel`. -/
theorem greenKernel_def (V : ℝ → ℝ) (y : ℝ) :
    greenKernel V y = (leftDerivAt V y - rightDerivAt V y)⁻¹ • firstMinSol V y := by
  unfold greenKernel; rfl

/-- The Green function `G(x, y) := g_y(x) = u_y(x) / (u_y'(y_-) - u_y'(y_+))` (`\eqref{Gxy}`). -/
def greenFunction (V : ℝ → ℝ) (x y : ℝ) : ℝ :=
  realLineEval (greenKernel V y) x

/-- Definitional formula for `greenFunction`. -/
theorem greenFunction_def (V : ℝ → ℝ) (x y : ℝ) :
    greenFunction V x y = realLineEval (greenKernel V y) x := by
  unfold greenFunction; rfl

/-- Explicit quotient formula `G(x, y) = u_y(x) / (u_y'(y_-) - u_y'(y_+))` (`\eqref{Gxy}`). -/
theorem greenFunction_eq_div (V : ℝ → ℝ) (x y : ℝ) :
    greenFunction V x y =
      realLineEval (firstMinSol V y) x / (leftDerivAt V y - rightDerivAt V y) := by
  rw [greenFunction_def, greenKernel_def, realLineEval_smul, div_eq_inv_mul]

/-- Weak Dirac-delta property `L g_y = δ_y` in `H⁻¹(ℝ)`: `(g_y, v)_V = v(y)` for all `v ∈ H¹(ℝ)`.
-/
theorem potentialInner_greenKernel {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (y : ℝ) (v : W1p volume (⊤ : Opens ℝ) 2) :
    potentialInner V (greenKernel V y) v = realLineEval v y := by
  rw [greenKernel_def, potentialInner_smul_left V,
    potentialInner_firstMinSol_eq_mul_realLineEval hV y v, ← mul_assoc,
    inv_mul_cancel₀ (leftDerivAt_sub_rightDerivAt_ne_zero hV y), one_mul]

/-- **Symmetry of the Green function (`\eqref{Gxy}`)**: `G(x, y) = G(y, x)` for all `x, y ∈ ℝ`. -/
theorem greenFunction_symm {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (x y : ℝ) :
    greenFunction V x y = greenFunction V y x := by
  rw [greenFunction_def, greenFunction_def, ← potentialInner_greenKernel hV x (greenKernel V y),
    potentialInner_comm, potentialInner_greenKernel hV y (greenKernel V x)]

end OneSidedDerivatives

/-! ### Two-point ratio identities, erratum counterexample, and `\eqref{ua'}` -/

section TwoPointRatios

private lemma potentialInner_firstMinSol_Iic_eq_zero {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) {a b : ℝ} (hab : a ≤ b)
    {v : W1p volume (⊤ : Opens ℝ) 2} (hva : realLineEval v a = 0) :
    ∫ x in Iic a, ((h1DerivL (firstMinSol V b) : ℝ → ℝ) x * (h1DerivL v : ℝ → ℝ) x +
      V x * (h1ValueL (firstMinSol V b) : ℝ → ℝ) x * (h1ValueL v : ℝ → ℝ) x) = 0 := by
  let vL : W1p volume (⊤ : Opens ℝ) 2 :=
    glueAtPointRealLine (x₀ := a)
      (f₁ := realLineEval v) (g₁ := (h1DerivL v : ℝ → ℝ))
      (f₂ := fun _ ↦ 0) (g₂ := fun _ ↦ 0)
      (continuous_realLineEval v).continuousOn continuousOn_const hva
      (((Lp.memLp (h1ValueL v)).ae_eq (h1ValueL_ae_eq_realLineEval v)).restrict (Iio a))
      ((Lp.memLp (h1DerivL v)).restrict (Iio a))
      MemLp.zero MemLp.zero
      (fun s t _ _ ↦ realLineEval_sub_eq_integral_h1DerivL v s t)
      (fun s t _ _ ↦ by simp)
  have hvLb : realLineEval vL b = 0 := by
    dsimp only [vL]
    exact realLineEval_glueAtPointRealLine_of_ge _ _ _ _ _ _ _ _ _ hab
  have hortho := potentialInner_firstMinSol_eq_zero hV b hvLb
  rw [potentialInner_def, ← setIntegral_univ, ← Iic_union_Ioi (a := a),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      (integrable_potentialInner hV _ _).integrableOn
      (integrable_potentialInner hV _ _).integrableOn] at hortho
  have hIic : ∫ x in Iic a, ((h1DerivL (firstMinSol V b) : ℝ → ℝ) x * (h1DerivL vL : ℝ → ℝ) x +
      V x * (h1ValueL (firstMinSol V b) : ℝ → ℝ) x * (h1ValueL vL : ℝ → ℝ) x) =
      ∫ x in Iic a, ((h1DerivL (firstMinSol V b) : ℝ → ℝ) x * (h1DerivL v : ℝ → ℝ) x +
        V x * (h1ValueL (firstMinSol V b) : ℝ → ℝ) x * (h1ValueL v : ℝ → ℝ) x) := by
    refine setIntegral_congr_ae measurableSet_Iic ?_
    have hvL_val : (h1ValueL vL : ℝ → ℝ) =ᵐ[volume.restrict (Iio a)] (h1ValueL v : ℝ → ℝ) := by
      filter_upwards [ae_restrict_of_ae (h1ValueL_ae_eq_realLineEval vL),
        ae_restrict_of_ae (h1ValueL_ae_eq_realLineEval v),
        ae_restrict_mem measurableSet_Iio] with x h1 h2 hmem
      rw [h1, h2]
      dsimp only [vL]
      exact realLineEval_glueAtPointRealLine_of_le _ _ _ _ _ _ _ _ _ hmem.le
    have hvL_der : (h1DerivL vL : ℝ → ℝ) =ᵐ[volume.restrict (Iio a)] (h1DerivL v : ℝ → ℝ) := by
      dsimp only [vL]
      exact h1DerivL_glueAtPointRealLine_Iio_ae _ _ _ _ _ _ _ _ _
    have hcongr_io : ∀ᵐ x ∂volume.restrict (Iio a),
        (h1DerivL (firstMinSol V b) : ℝ → ℝ) x * (h1DerivL vL : ℝ → ℝ) x +
          V x * (h1ValueL (firstMinSol V b) : ℝ → ℝ) x * (h1ValueL vL : ℝ → ℝ) x =
        (h1DerivL (firstMinSol V b) : ℝ → ℝ) x * (h1DerivL v : ℝ → ℝ) x +
          V x * (h1ValueL (firstMinSol V b) : ℝ → ℝ) x * (h1ValueL v : ℝ → ℝ) x := by
      filter_upwards [hvL_val, hvL_der] with x hval hder
      rw [hval, hder]
    have hIic_eq : Iic a = Iio a ∪ {a} := Iio_union_right.symm
    rw [hIic_eq]
    filter_upwards [(ae_restrict_iff' measurableSet_Iio).mp hcongr_io, volume.ae_ne a] with
      x hio hne hx
    rcases hx with hx | rfl
    · exact hio hx
    · exact absurd rfl hne
  have hIoi : ∫ x in Ioi a, ((h1DerivL (firstMinSol V b) : ℝ → ℝ) x * (h1DerivL vL : ℝ → ℝ) x +
      V x * (h1ValueL (firstMinSol V b) : ℝ → ℝ) x * (h1ValueL vL : ℝ → ℝ) x) = 0 := by
    refine integral_eq_zero_of_ae ?_
    have hvL_val : (h1ValueL vL : ℝ → ℝ) =ᵐ[volume.restrict (Ioi a)] 0 := by
      filter_upwards [ae_restrict_of_ae (h1ValueL_ae_eq_realLineEval vL),
        ae_restrict_mem measurableSet_Ioi] with x h1 hmem
      rw [h1, Pi.zero_apply]
      dsimp only [vL]
      exact realLineEval_glueAtPointRealLine_of_ge _ _ _ _ _ _ _ _ _ hmem.le
    have hvL_der : (h1DerivL vL : ℝ → ℝ) =ᵐ[volume.restrict (Ioi a)] 0 := by
      dsimp only [vL]
      exact h1DerivL_glueAtPointRealLine_Ioi_ae _ _ _ _ _ _ _ _ _
    filter_upwards [hvL_val, hvL_der] with x hval hder
    simp [hval, hder]
  linarith

private lemma potentialInner_firstMinSol_Ioi_eq_zero {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) {a b : ℝ} (hab : a ≤ b)
    {v : W1p volume (⊤ : Opens ℝ) 2} (hvb : realLineEval v b = 0) :
    ∫ x in Ioi b, ((h1DerivL (firstMinSol V a) : ℝ → ℝ) x * (h1DerivL v : ℝ → ℝ) x +
      V x * (h1ValueL (firstMinSol V a) : ℝ → ℝ) x * (h1ValueL v : ℝ → ℝ) x) = 0 := by
  let vR : W1p volume (⊤ : Opens ℝ) 2 :=
    glueAtPointRealLine (x₀ := b)
      (f₁ := fun _ ↦ 0) (g₁ := fun _ ↦ 0)
      (f₂ := realLineEval v) (g₂ := (h1DerivL v : ℝ → ℝ))
      continuousOn_const (continuous_realLineEval v).continuousOn hvb.symm
      MemLp.zero MemLp.zero
      (((Lp.memLp (h1ValueL v)).ae_eq (h1ValueL_ae_eq_realLineEval v)).restrict (Ioi b))
      ((Lp.memLp (h1DerivL v)).restrict (Ioi b))
      (fun s t _ _ ↦ by simp)
      (fun s t _ _ ↦ realLineEval_sub_eq_integral_h1DerivL v s t)
  have hvRa : realLineEval vR a = 0 := by
    dsimp only [vR]
    exact realLineEval_glueAtPointRealLine_of_le _ _ _ _ _ _ _ _ _ hab
  have hortho := potentialInner_firstMinSol_eq_zero hV a hvRa
  rw [potentialInner_def, ← setIntegral_univ, ← Iic_union_Ioi (a := b),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      (integrable_potentialInner hV _ _).integrableOn
      (integrable_potentialInner hV _ _).integrableOn] at hortho
  have hIic : ∫ x in Iic b, ((h1DerivL (firstMinSol V a) : ℝ → ℝ) x * (h1DerivL vR : ℝ → ℝ) x +
      V x * (h1ValueL (firstMinSol V a) : ℝ → ℝ) x * (h1ValueL vR : ℝ → ℝ) x) = 0 := by
    refine integral_eq_zero_of_ae ?_
    have hvR_val : (h1ValueL vR : ℝ → ℝ) =ᵐ[volume.restrict (Iio b)] 0 := by
      filter_upwards [ae_restrict_of_ae (h1ValueL_ae_eq_realLineEval vR),
        ae_restrict_mem measurableSet_Iio] with x h1 hmem
      rw [h1, Pi.zero_apply]
      dsimp only [vR]
      exact realLineEval_glueAtPointRealLine_of_le _ _ _ _ _ _ _ _ _ hmem.le
    have hvR_der : (h1DerivL vR : ℝ → ℝ) =ᵐ[volume.restrict (Iio b)] 0 := by
      dsimp only [vR]
      exact h1DerivL_glueAtPointRealLine_Iio_ae _ _ _ _ _ _ _ _ _
    have hcongr_io : ∀ᵐ x ∂volume.restrict (Iio b),
        (h1DerivL (firstMinSol V a) : ℝ → ℝ) x * (h1DerivL vR : ℝ → ℝ) x +
          V x * (h1ValueL (firstMinSol V a) : ℝ → ℝ) x * (h1ValueL vR : ℝ → ℝ) x = 0 := by
      filter_upwards [hvR_val, hvR_der] with x hval hder
      simp [hval, hder]
    have hIic_eq : Iic b = Iio b ∪ {b} := Iio_union_right.symm
    rw [hIic_eq]
    filter_upwards
      [ae_restrict_of_ae ((ae_restrict_iff' (μ := volume) measurableSet_Iio).mp hcongr_io),
       ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton b)),
       ae_restrict_mem (measurableSet_Iio.union (measurableSet_singleton b))] with x hio hne hx
    rcases hx with hx | rfl
    · exact hio hx
    · exact absurd rfl hne
  have hIoi : ∫ x in Ioi b, ((h1DerivL (firstMinSol V a) : ℝ → ℝ) x * (h1DerivL vR : ℝ → ℝ) x +
      V x * (h1ValueL (firstMinSol V a) : ℝ → ℝ) x * (h1ValueL vR : ℝ → ℝ) x) =
      ∫ x in Ioi b, ((h1DerivL (firstMinSol V a) : ℝ → ℝ) x * (h1DerivL v : ℝ → ℝ) x +
        V x * (h1ValueL (firstMinSol V a) : ℝ → ℝ) x * (h1ValueL v : ℝ → ℝ) x) := by
    refine setIntegral_congr_ae measurableSet_Ioi ?_
    have hvR_val : (h1ValueL vR : ℝ → ℝ) =ᵐ[volume.restrict (Ioi b)] (h1ValueL v : ℝ → ℝ) := by
      filter_upwards [ae_restrict_of_ae (h1ValueL_ae_eq_realLineEval vR),
        ae_restrict_of_ae (h1ValueL_ae_eq_realLineEval v),
        ae_restrict_mem measurableSet_Ioi] with x h1 h2 hmem
      rw [h1, h2]
      dsimp only [vR]
      exact realLineEval_glueAtPointRealLine_of_ge _ _ _ _ _ _ _ _ _ hmem.le
    have hvR_der : (h1DerivL vR : ℝ → ℝ) =ᵐ[volume.restrict (Ioi b)] (h1DerivL v : ℝ → ℝ) := by
      dsimp only [vR]
      exact h1DerivL_glueAtPointRealLine_Ioi_ae _ _ _ _ _ _ _ _ _
    filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp hvR_val,
      (ae_restrict_iff' measurableSet_Ioi).mp hvR_der] with x hval hder hx
    rw [hval hx, hder hx]
  linarith

/-- **Left two-point ratio identity**: for `a ≤ b` and `x ≤ a`,
`u_a(x) = u_b(x) / u_b(a)`. -/
theorem firstMinSol_eq_div_of_le_left {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) {a b x : ℝ} (hab : a ≤ b) (hxa : x ≤ a) :
    realLineEval (firstMinSol V a) x =
      realLineEval (firstMinSol V b) x / realLineEval (firstMinSol V b) a := by
  let ub := firstMinSol V b
  let ua := firstMinSol V a
  let c : ℝ := (realLineEval ub a)⁻¹
  have hc_ne : realLineEval ub a ≠ 0 := (firstMinSol_pos hV b a).ne'
  let w : W1p volume (⊤ : Opens ℝ) 2 :=
    glueAtPointRealLine (x₀ := a)
      (f₁ := fun t ↦ c * realLineEval ub t) (g₁ := fun t ↦ c * (h1DerivL ub : ℝ → ℝ) t)
      (f₂ := realLineEval ua) (g₂ := (h1DerivL ua : ℝ → ℝ))
      (continuous_const.mul (continuous_realLineEval ub)).continuousOn
      (continuous_realLineEval ua).continuousOn
      (by
        rw [inv_mul_cancel₀ hc_ne, realLineEval_firstMinSol_self hV a])
      ((((Lp.memLp (h1ValueL ub)).ae_eq (h1ValueL_ae_eq_realLineEval ub)).restrict
        (Iio a)).const_mul c)
      (((Lp.memLp (h1DerivL ub)).restrict (Iio a)).const_mul c)
      (((Lp.memLp (h1ValueL ua)).ae_eq (h1ValueL_ae_eq_realLineEval ua)).restrict (Ioi a))
      ((Lp.memLp (h1DerivL ua)).restrict (Ioi a))
      (fun s t _ _ ↦ by
        rw [← mul_sub, realLineEval_sub_eq_integral_h1DerivL ub s t,
          intervalIntegral.integral_const_mul])
      (fun s t _ _ ↦ realLineEval_sub_eq_integral_h1DerivL ua s t)
  have hw_at : realLineEval w a = 1 := by
    dsimp only [w]
    rw [realLineEval_glueAtPointRealLine_of_ge _ _ _ _ _ _ _ _ _ le_rfl]
    exact realLineEval_firstMinSol_self hV a
  have hw_ortho : ∀ v : W1p volume (⊤ : Opens ℝ) 2, realLineEval v a = 0 →
      potentialInner V w v = 0 := by
    intro v hva
    rw [potentialInner_def, ← setIntegral_univ, ← Iic_union_Ioi (a := a),
      setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        (integrable_potentialInner hV w v).integrableOn
        (integrable_potentialInner hV w v).integrableOn]
    have hL : ∫ t in Iic a, ((h1DerivL w : ℝ → ℝ) t * (h1DerivL v : ℝ → ℝ) t +
        V t * (h1ValueL w : ℝ → ℝ) t * (h1ValueL v : ℝ → ℝ) t) =
        c * ∫ t in Iic a, ((h1DerivL ub : ℝ → ℝ) t * (h1DerivL v : ℝ → ℝ) t +
          V t * (h1ValueL ub : ℝ → ℝ) t * (h1ValueL v : ℝ → ℝ) t) := by
      rw [← MeasureTheory.integral_const_mul]
      refine setIntegral_congr_ae measurableSet_Iic ?_
      have hw_val : (h1ValueL w : ℝ → ℝ) =ᵐ[volume.restrict (Iio a)]
          fun t ↦ c * (h1ValueL ub : ℝ → ℝ) t := by
        filter_upwards [ae_restrict_of_ae (h1ValueL_ae_eq_realLineEval w),
          ae_restrict_of_ae (h1ValueL_ae_eq_realLineEval ub),
          ae_restrict_mem measurableSet_Iio] with t h1 h2 hmem
        rw [h1, h2]
        dsimp only [w]
        exact realLineEval_glueAtPointRealLine_of_le _ _ _ _ _ _ _ _ _ hmem.le
      have hw_der : (h1DerivL w : ℝ → ℝ) =ᵐ[volume.restrict (Iio a)]
          fun t ↦ c * (h1DerivL ub : ℝ → ℝ) t := by
        dsimp only [w]
        exact h1DerivL_glueAtPointRealLine_Iio_ae _ _ _ _ _ _ _ _ _
      have hcongr_io : ∀ᵐ t ∂volume.restrict (Iio a),
          (h1DerivL w : ℝ → ℝ) t * (h1DerivL v : ℝ → ℝ) t +
            V t * (h1ValueL w : ℝ → ℝ) t * (h1ValueL v : ℝ → ℝ) t =
          c * ((h1DerivL ub : ℝ → ℝ) t * (h1DerivL v : ℝ → ℝ) t +
            V t * (h1ValueL ub : ℝ → ℝ) t * (h1ValueL v : ℝ → ℝ) t) := by
        filter_upwards [hw_val, hw_der] with t hval hder
        rw [hval, hder]; ring
      have hIic_eq : Iic a = Iio a ∪ {a} := Iio_union_right.symm
      rw [hIic_eq]
      filter_upwards [(ae_restrict_iff' (μ := volume) measurableSet_Iio).mp hcongr_io,
        compl_mem_ae_iff.mpr (measure_singleton a)] with t hio hne ht
      rcases ht with ht | rfl
      · exact hio ht
      · exact absurd rfl hne
    have hR : ∫ t in Ioi a, ((h1DerivL w : ℝ → ℝ) t * (h1DerivL v : ℝ → ℝ) t +
        V t * (h1ValueL w : ℝ → ℝ) t * (h1ValueL v : ℝ → ℝ) t) =
        ∫ t in Ioi a, ((h1DerivL ua : ℝ → ℝ) t * (h1DerivL v : ℝ → ℝ) t +
          V t * (h1ValueL ua : ℝ → ℝ) t * (h1ValueL v : ℝ → ℝ) t) := by
      refine setIntegral_congr_ae measurableSet_Ioi ?_
      have hw_val : (h1ValueL w : ℝ → ℝ) =ᵐ[volume.restrict (Ioi a)] (h1ValueL ua : ℝ → ℝ) := by
        filter_upwards [ae_restrict_of_ae (h1ValueL_ae_eq_realLineEval w),
          ae_restrict_of_ae (h1ValueL_ae_eq_realLineEval ua),
          ae_restrict_mem measurableSet_Ioi] with t h1 h2 hmem
        rw [h1, h2]
        dsimp only [w]
        exact realLineEval_glueAtPointRealLine_of_ge _ _ _ _ _ _ _ _ _ hmem.le
      have hw_der : (h1DerivL w : ℝ → ℝ) =ᵐ[volume.restrict (Ioi a)] (h1DerivL ua : ℝ → ℝ) := by
        dsimp only [w]
        exact h1DerivL_glueAtPointRealLine_Ioi_ae _ _ _ _ _ _ _ _ _
      filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp hw_val,
        (ae_restrict_iff' measurableSet_Ioi).mp hw_der] with t hval hder ht
      rw [hval ht, hder ht]
    rw [hL, hR, potentialInner_firstMinSol_Iic_eq_zero hV hab hva, mul_zero, zero_add]
    exact potentialInner_firstMinSol_Ioi_eq_zero hV le_rfl hva
  have hw_eq : w = ua := eq_firstMinSol_of_ortho hV hw_at hw_ortho
  have hval := congrArg (fun z ↦ realLineEval z x) hw_eq
  dsimp only [w] at hval
  rw [realLineEval_glueAtPointRealLine_of_le _ _ _ _ _ _ _ _ _ hxa] at hval
  simpa [c, ua, ub, div_eq_inv_mul] using hval.symm

/-- **Right two-point ratio identity (`\label{lem-uab}`, corrected domain `x ≥ b`)**:
for `a ≤ b` and `b ≤ x`, `u_b(x) = u_a(x) / u_a(b)`. -/
theorem firstMinSol_eq_div_of_ge_right {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) {a b x : ℝ} (hab : a ≤ b) (hbx : b ≤ x) :
    realLineEval (firstMinSol V b) x =
      realLineEval (firstMinSol V a) x / realLineEval (firstMinSol V a) b := by
  let ub := firstMinSol V b
  let ua := firstMinSol V a
  let c : ℝ := (realLineEval ua b)⁻¹
  have hc_ne : realLineEval ua b ≠ 0 := (firstMinSol_pos hV a b).ne'
  let w : W1p volume (⊤ : Opens ℝ) 2 :=
    glueAtPointRealLine (x₀ := b)
      (f₁ := realLineEval ub) (g₁ := (h1DerivL ub : ℝ → ℝ))
      (f₂ := fun t ↦ c * realLineEval ua t) (g₂ := fun t ↦ c * (h1DerivL ua : ℝ → ℝ) t)
      (continuous_realLineEval ub).continuousOn
      (continuous_const.mul (continuous_realLineEval ua)).continuousOn
      (by
        rw [realLineEval_firstMinSol_self hV b, inv_mul_cancel₀ hc_ne])
      (((Lp.memLp (h1ValueL ub)).ae_eq (h1ValueL_ae_eq_realLineEval ub)).restrict (Iio b))
      ((Lp.memLp (h1DerivL ub)).restrict (Iio b))
      ((((Lp.memLp (h1ValueL ua)).ae_eq (h1ValueL_ae_eq_realLineEval ua)).restrict
        (Ioi b)).const_mul c)
      (((Lp.memLp (h1DerivL ua)).restrict (Ioi b)).const_mul c)
      (fun s t _ _ ↦ realLineEval_sub_eq_integral_h1DerivL ub s t)
      (fun s t _ _ ↦ by
        rw [← mul_sub, realLineEval_sub_eq_integral_h1DerivL ua s t,
          intervalIntegral.integral_const_mul])
  have hw_at : realLineEval w b = 1 := by
    dsimp only [w]
    rw [realLineEval_glueAtPointRealLine_of_le _ _ _ _ _ _ _ _ _ le_rfl]
    exact realLineEval_firstMinSol_self hV b
  have hw_ortho : ∀ v : W1p volume (⊤ : Opens ℝ) 2, realLineEval v b = 0 →
      potentialInner V w v = 0 := by
    intro v hvb
    rw [potentialInner_def, ← setIntegral_univ, ← Iic_union_Ioi (a := b),
      setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        (integrable_potentialInner hV w v).integrableOn
        (integrable_potentialInner hV w v).integrableOn]
    have hL : ∫ t in Iic b, ((h1DerivL w : ℝ → ℝ) t * (h1DerivL v : ℝ → ℝ) t +
        V t * (h1ValueL w : ℝ → ℝ) t * (h1ValueL v : ℝ → ℝ) t) =
        ∫ t in Iic b, ((h1DerivL ub : ℝ → ℝ) t * (h1DerivL v : ℝ → ℝ) t +
          V t * (h1ValueL ub : ℝ → ℝ) t * (h1ValueL v : ℝ → ℝ) t) := by
      refine setIntegral_congr_ae measurableSet_Iic ?_
      have hw_val : (h1ValueL w : ℝ → ℝ) =ᵐ[volume.restrict (Iio b)] (h1ValueL ub : ℝ → ℝ) := by
        filter_upwards [ae_restrict_of_ae (h1ValueL_ae_eq_realLineEval w),
          ae_restrict_of_ae (h1ValueL_ae_eq_realLineEval ub),
          ae_restrict_mem measurableSet_Iio] with t h1 h2 hmem
        rw [h1, h2]
        dsimp only [w]
        exact realLineEval_glueAtPointRealLine_of_le _ _ _ _ _ _ _ _ _ hmem.le
      have hw_der : (h1DerivL w : ℝ → ℝ) =ᵐ[volume.restrict (Iio b)] (h1DerivL ub : ℝ → ℝ) := by
        dsimp only [w]
        exact h1DerivL_glueAtPointRealLine_Iio_ae _ _ _ _ _ _ _ _ _
      have hcongr_io : ∀ᵐ t ∂volume.restrict (Iio b),
          (h1DerivL w : ℝ → ℝ) t * (h1DerivL v : ℝ → ℝ) t +
            V t * (h1ValueL w : ℝ → ℝ) t * (h1ValueL v : ℝ → ℝ) t =
          (h1DerivL ub : ℝ → ℝ) t * (h1DerivL v : ℝ → ℝ) t +
            V t * (h1ValueL ub : ℝ → ℝ) t * (h1ValueL v : ℝ → ℝ) t := by
        filter_upwards [hw_val, hw_der] with t hval hder
        rw [hval, hder]
      have hIic_eq : Iic b = Iio b ∪ {b} := Iio_union_right.symm
      rw [hIic_eq]
      filter_upwards [(ae_restrict_iff' measurableSet_Iio).mp hcongr_io,
        compl_mem_ae_iff.mpr (measure_singleton b)] with t hio hne ht
      rcases ht with ht | rfl
      · exact hio ht
      · exact absurd rfl hne
    have hR : ∫ t in Ioi b, ((h1DerivL w : ℝ → ℝ) t * (h1DerivL v : ℝ → ℝ) t +
        V t * (h1ValueL w : ℝ → ℝ) t * (h1ValueL v : ℝ → ℝ) t) =
        c * ∫ t in Ioi b, ((h1DerivL ua : ℝ → ℝ) t * (h1DerivL v : ℝ → ℝ) t +
          V t * (h1ValueL ua : ℝ → ℝ) t * (h1ValueL v : ℝ → ℝ) t) := by
      rw [← MeasureTheory.integral_const_mul]
      refine setIntegral_congr_ae measurableSet_Ioi ?_
      have hw_val : (h1ValueL w : ℝ → ℝ) =ᵐ[volume.restrict (Ioi b)]
          fun t ↦ c * (h1ValueL ua : ℝ → ℝ) t := by
        filter_upwards [ae_restrict_of_ae (h1ValueL_ae_eq_realLineEval w),
          ae_restrict_of_ae (h1ValueL_ae_eq_realLineEval ua),
          ae_restrict_mem measurableSet_Ioi] with t h1 h2 hmem
        rw [h1, h2]
        dsimp only [w]
        exact realLineEval_glueAtPointRealLine_of_ge _ _ _ _ _ _ _ _ _ hmem.le
      have hw_der : (h1DerivL w : ℝ → ℝ) =ᵐ[volume.restrict (Ioi b)]
          fun t ↦ c * (h1DerivL ua : ℝ → ℝ) t := by
        dsimp only [w]
        exact h1DerivL_glueAtPointRealLine_Ioi_ae _ _ _ _ _ _ _ _ _
      filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp hw_val,
        (ae_restrict_iff' measurableSet_Ioi).mp hw_der] with t hval hder ht
      rw [hval ht, hder ht]; ring
    rw [hL, hR, potentialInner_firstMinSol_Iic_eq_zero hV le_rfl hvb,
      potentialInner_firstMinSol_Ioi_eq_zero hV hab hvb, mul_zero, add_zero]
  have hw_eq : w = ub := eq_firstMinSol_of_ortho hV hw_at hw_ortho
  have hval := congrArg (fun z ↦ realLineEval z x) hw_eq
  dsimp only [w] at hval
  rw [realLineEval_glueAtPointRealLine_of_ge _ _ _ _ _ _ _ _ _ hbx] at hval
  simpa [c, ua, ub, div_eq_inv_mul] using hval.symm

/-- **Erratum counterexample for `\label{lem-uab}` (`main.tex` L497)**: for any bounded positive
potential `V` and any `a < b`, the printed identity `u_b(x) = u_a(x) / u_a(b)` fails at `x = a`
because `u_b(a) < 1 < 1 / u_a(b)`. -/
theorem not_firstMinSol_eq_div_at_left_of_lt {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) {a b : ℝ} (hab : a < b) :
    realLineEval (firstMinSol V b) a ≠
      realLineEval (firstMinSol V a) a / realLineEval (firstMinSol V a) b := by
  have hs₀ : 0 < Real.sqrt v₀ := Real.sqrt_pos.mpr hV.v₀_pos
  have hub_lt : realLineEval (firstMinSol V b) a < 1 := by
    calc realLineEval (firstMinSol V b) a
        ≤ Real.exp (-Real.sqrt v₀ * |a - b|) := firstMinSol_le_exp_neg_sqrt_v₀ hV b a
      _ < Real.exp 0 := Real.exp_lt_exp.mpr (by
          have : 0 < |a - b| := abs_pos.mpr (sub_ne_zero.mpr hab.ne)
          nlinarith)
      _ = 1 := Real.exp_zero
  have hua_b_pos : 0 < realLineEval (firstMinSol V a) b := firstMinSol_pos hV a b
  have hua_b_lt : realLineEval (firstMinSol V a) b < 1 := by
    calc realLineEval (firstMinSol V a) b
        ≤ Real.exp (-Real.sqrt v₀ * |b - a|) := firstMinSol_le_exp_neg_sqrt_v₀ hV a b
      _ < Real.exp 0 := Real.exp_lt_exp.mpr (by
          have : 0 < |b - a| := abs_pos.mpr (sub_ne_zero.mpr hab.ne')
          nlinarith)
      _ = 1 := Real.exp_zero
  rw [realLineEval_firstMinSol_self hV a, one_div]
  have hone_lt : 1 < (realLineEval (firstMinSol V a) b)⁻¹ :=
    one_lt_inv₀ hua_b_pos |>.mpr hua_b_lt
  linarith

/-- Concrete constant-potential counterexample (`V ≡ 1`, `a = 0`, `b = 1`) showing that
`u_1(0) = e⁻¹ ≠ e = u_0(0) / u_0(1)` in `\label{lem-uab}` (`main.tex` L497). -/
theorem counterexample_firstMinSol_div_const_one :
    realLineEval (firstMinSol (fun _ : ℝ ↦ (1 : ℝ)) 1) 0 ≠
      realLineEval (firstMinSol (fun _ : ℝ ↦ (1 : ℝ)) 0) 0 /
        realLineEval (firstMinSol (fun _ : ℝ ↦ (1 : ℝ)) 0) 1 :=
  not_firstMinSol_eq_div_at_left_of_lt (IsBoundedPotential.const zero_lt_one) zero_lt_one

/-- Ratio formula `u_a'(a_-) = u_b'(a) / u_b(a)` for `a < b`. -/
theorem leftDerivAt_eq_deriv_div_of_lt {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) {a b : ℝ} (hab : a < b) :
    leftDerivAt V a =
      deriv (realLineEval (firstMinSol V b)) a / realLineEval (firstMinSol V b) a := by
  let ub := firstMinSol V b
  have hd : HasDerivAt (realLineEval ub) (deriv (realLineEval ub) a) a := by
    dsimp only [ub]
    exact (hasDerivAt_firstMinSol_of_lt hV hab).congr_deriv
      (deriv_firstMinSol_eq_integral_Iic hV hab).symm
  have hdiff : HasDerivAt (fun x ↦ realLineEval ub x / realLineEval ub a)
      (deriv (realLineEval ub) a / realLineEval ub a) a :=
    hd.div_const (realLineEval ub a)
  have hwithin : HasDerivWithinAt (realLineEval (firstMinSol V a))
      (deriv (realLineEval ub) a / realLineEval ub a) (Iic a) a :=
    hdiff.hasDerivWithinAt.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun x hx ↦
        firstMinSol_eq_div_of_le_left hV hab.le hx)
      (firstMinSol_eq_div_of_le_left hV hab.le le_rfl)
  exact hwithin.derivWithin (uniqueDiffWithinAt_Iic a)

/-- Ratio formula `u_a'(a_+) = u_b'(a) / u_b(a)` for `b < a`. -/
theorem rightDerivAt_eq_deriv_div_of_gt {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) {a b : ℝ} (hba : b < a) :
    rightDerivAt V a =
      deriv (realLineEval (firstMinSol V b)) a / realLineEval (firstMinSol V b) a := by
  let ub := firstMinSol V b
  have hd : HasDerivAt (realLineEval ub) (deriv (realLineEval ub) a) a := by
    dsimp only [ub]
    exact (hasDerivAt_firstMinSol_of_gt hV hba).congr_deriv
      (deriv_firstMinSol_eq_neg_integral_Ici hV hba).symm
  have hdiff : HasDerivAt (fun x ↦ realLineEval ub x / realLineEval ub a)
      (deriv (realLineEval ub) a / realLineEval ub a) a :=
    hd.div_const (realLineEval ub a)
  have hwithin : HasDerivWithinAt (realLineEval (firstMinSol V a))
      (deriv (realLineEval ub) a / realLineEval ub a) (Ici a) a :=
    hdiff.hasDerivWithinAt.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun x hx ↦
        firstMinSol_eq_div_of_ge_right hV hba.le hx)
      (firstMinSol_eq_div_of_ge_right hV hba.le le_rfl)
  exact hwithin.derivWithin (uniqueDiffWithinAt_Ici a)

private lemma absolutelyContinuousOnInterval_leftDerivAt {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) {c d : ℝ} (hcd : c ≤ d) :
    AbsolutelyContinuousOnInterval (leftDerivAt V) c d := by
  let b : ℝ := d + 1
  let ub := firstMinSol V b
  let C : ℝ := v₁ / Real.sqrt v₀
  have hC : 0 ≤ C := div_nonneg hV.v₁_pos.le (Real.sqrt_nonneg _)
  let m : ℝ := Real.exp (-Real.sqrt v₁ * (b - c))
  have hm_pos : 0 < m := Real.exp_pos _
  obtain ⟨Ku, hKu⟩ := lipschitzWith_firstMinSol hV b
  obtain ⟨Kg, hKg⟩ := lipschitzWith_setIntegral_Iic_potential_mul hV b
  let K : ℝ := ((Kg : ℝ) * 1 + C * (Ku : ℝ)) / (m * m)
  have hK : 0 ≤ K := div_nonneg (by positivity) (mul_nonneg hm_pos.le hm_pos.le)
  have hlip : LipschitzOnWith ⟨K, hK⟩ (leftDerivAt V) (Icc c d) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    have hxb : x < b := by change x < d + 1; linarith [hx.2]
    have hyb : y < b := by change y < d + 1; linarith [hy.2]
    rw [Real.dist_eq, Real.dist_eq, leftDerivAt_eq_deriv_div_of_lt hV hxb,
      leftDerivAt_eq_deriv_div_of_lt hV hyb]
    have hux_pos : 0 < realLineEval ub x := firstMinSol_pos hV b x
    have huy_pos : 0 < realLineEval ub y := firstMinSol_pos hV b y
    have hm_x : m ≤ realLineEval ub x := by
      refine (exp_neg_sqrt_v₁_le_firstMinSol hV b x).trans' (Real.exp_le_exp.mpr ?_)
      rw [abs_of_neg (by linarith)]
      nlinarith [Real.sqrt_nonneg v₁, hx.1]
    have hm_y : m ≤ realLineEval ub y := by
      refine (exp_neg_sqrt_v₁_le_firstMinSol hV b y).trans' (Real.exp_le_exp.mpr ?_)
      rw [abs_of_neg (by linarith)]
      nlinarith [Real.sqrt_nonneg v₁, hy.1]
    have huy_le : |realLineEval ub y| ≤ 1 := by
      rw [abs_of_pos huy_pos]
      exact (firstMinSol_le_exp_neg_sqrt_v₀ hV b y).trans (by
        rw [Real.exp_le_one_iff]; nlinarith [Real.sqrt_nonneg v₀, abs_nonneg (y - b)])
    have hduy_le : |deriv (realLineEval ub) y| ≤ C := by
      have hb := firstMinSol_deriv_bounds hV (a := b) (x := y) (by linarith)
      rw [realSign_of_pos (by linarith), one_mul] at hb
      have hnn : 0 ≤ deriv (realLineEval ub) y :=
        (mul_nonneg (div_nonneg hV.v₀_pos.le (Real.sqrt_nonneg _)) (Real.exp_nonneg _)).trans hb.1
      rw [abs_of_nonneg hnn]
      refine hb.2.trans ?_
      have hexp : Real.exp (-Real.sqrt v₀ * |y - b|) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        nlinarith [Real.sqrt_nonneg v₀, abs_nonneg (y - b)]
      calc C * Real.exp (-Real.sqrt v₀ * |y - b|) ≤ C * 1 := mul_le_mul_of_nonneg_left hexp hC
        _ = C := mul_one _
    have hdiff_d :
        |deriv (realLineEval ub) x - deriv (realLineEval ub) y| ≤ (Kg : ℝ) * |x - y| := by
      rw [deriv_firstMinSol_eq_integral_Iic hV hxb, deriv_firstMinSol_eq_integral_Iic hV hyb]
      simpa [Real.dist_eq] using hKg.dist_le_mul x y
    have hdiff_u : |realLineEval ub y - realLineEval ub x| ≤ (Ku : ℝ) * |x - y| := by
      rw [abs_sub_comm]
      simpa [Real.dist_eq] using hKu.dist_le_mul x y
    have hfrac : deriv (realLineEval ub) x / realLineEval ub x -
        deriv (realLineEval ub) y / realLineEval ub y =
        ((deriv (realLineEval ub) x - deriv (realLineEval ub) y) * realLineEval ub y +
          deriv (realLineEval ub) y * (realLineEval ub y - realLineEval ub x)) /
          (realLineEval ub x * realLineEval ub y) := by
      field_simp [hux_pos.ne', huy_pos.ne']
      ring
    rw [hfrac, abs_div, abs_of_pos (mul_pos hux_pos huy_pos), div_le_iff₀ (mul_pos hux_pos huy_pos)]
    have hnum : |(deriv (realLineEval ub) x - deriv (realLineEval ub) y) * realLineEval ub y +
        deriv (realLineEval ub) y * (realLineEval ub y - realLineEval ub x)| ≤
        ((Kg : ℝ) * 1 + C * (Ku : ℝ)) * |x - y| := by
      calc |(deriv (realLineEval ub) x - deriv (realLineEval ub) y) * realLineEval ub y +
            deriv (realLineEval ub) y * (realLineEval ub y - realLineEval ub x)|
          ≤ |(deriv (realLineEval ub) x - deriv (realLineEval ub) y) * realLineEval ub y| +
              |deriv (realLineEval ub) y * (realLineEval ub y - realLineEval ub x)| :=
            abs_add_le _ _
        _ = |deriv (realLineEval ub) x - deriv (realLineEval ub) y| * |realLineEval ub y| +
              |deriv (realLineEval ub) y| * |realLineEval ub y - realLineEval ub x| := by
            rw [abs_mul, abs_mul]
        _ ≤ ((Kg : ℝ) * |x - y|) * 1 + C * ((Ku : ℝ) * |x - y|) :=
            add_le_add (mul_le_mul hdiff_d huy_le (abs_nonneg _)
              (mul_nonneg (NNReal.coe_nonneg Kg) (abs_nonneg _)))
              (mul_le_mul hduy_le hdiff_u (abs_nonneg _) hC)
        _ = ((Kg : ℝ) * 1 + C * (Ku : ℝ)) * |x - y| := by ring
    calc |(deriv (realLineEval ub) x - deriv (realLineEval ub) y) * realLineEval ub y +
          deriv (realLineEval ub) y * (realLineEval ub y - realLineEval ub x)|
        ≤ ((Kg : ℝ) * 1 + C * (Ku : ℝ)) * |x - y| := hnum
      _ = K * |x - y| * (m * m) := by dsimp [K]; field_simp [hm_pos.ne']
      _ ≤ K * |x - y| * (realLineEval ub x * realLineEval ub y) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hm_x hm_y hm_pos.le hux_pos.le) (mul_nonneg hK (abs_nonneg _))
  exact (hlip.mono (by rw [uIcc_of_le hcd])).absolutelyContinuousOnInterval

private lemma ae_hasDerivAt_leftDerivAt {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) :
    ∀ᵐ a ∂volume, HasDerivAt (leftDerivAt V) (V a - (leftDerivAt V a) ^ 2) a := by
  have hn : ∀ n : ℕ, ∀ᵐ a ∂volume,
      a ∈ Ioo (-(n : ℝ) - 1) ((n : ℝ) + 1) →
        HasDerivAt (leftDerivAt V) (V a - (leftDerivAt V a) ^ 2) a := fun n ↦ by
    let b : ℝ := (n : ℝ) + 2
    let ub := firstMinSol V b
    filter_upwards [(ae_restrict_iff' isOpen_ne.measurableSet).mp
      (ae_deriv_deriv_firstMinSol_eq hV b)] with a ha hmem
    have hab : a < b := by dsimp [b]; linarith [hmem.2]
    have hnum_d : HasDerivAt (deriv (realLineEval ub)) (V a * realLineEval ub a) a :=
      (ha hab.ne).1
    have hden_d : HasDerivAt (realLineEval ub) (deriv (realLineEval ub) a) a := by
      dsimp only [ub]
      exact (hasDerivAt_firstMinSol_of_lt hV hab).congr_deriv
        (deriv_firstMinSol_eq_integral_Iic hV hab).symm
    have hq_d := hnum_d.div hden_d (firstMinSol_pos hV b a).ne'
    have hratio : deriv (realLineEval ub) a / realLineEval ub a = leftDerivAt V a :=
      (leftDerivAt_eq_deriv_div_of_lt hV hab).symm
    have hpos : realLineEval ub a ≠ 0 := (firstMinSol_pos hV b a).ne'
    have hval : (V a * realLineEval ub a * realLineEval ub a -
        deriv (realLineEval ub) a * deriv (realLineEval ub) a) / (realLineEval ub a) ^ 2 =
        V a - (leftDerivAt V a) ^ 2 := by
      rw [← hratio]; field_simp
    rw [hval] at hq_d
    exact hq_d.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Iio_mem_nhds hab) fun x hx ↦
        leftDerivAt_eq_deriv_div_of_lt hV hx)
  filter_upwards [ae_all_iff.mpr hn] with a ha
  obtain ⟨n, hn_gt⟩ := exists_nat_gt |a|
  have hmem : a ∈ Ioo (-(n : ℝ) - 1) ((n : ℝ) + 1) := by
    have := abs_lt.mp hn_gt
    exact ⟨by linarith, by linarith⟩
  exact ha n hmem

/-- Local `W^{1,\infty}_{loc}(ℝ)` regularity `\eqref{ua'}` of `a ↦ u_a'(a_-)`. -/
theorem memWkpLocReal_top_one_leftDerivAt {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) :
    MemWkpLocReal ⊤ univ 1 (leftDerivAt V) := by
  let C : ℝ := v₁ / Real.sqrt v₀
  have hC : 0 ≤ C := div_nonneg hV.v₁_pos.le (Real.sqrt_nonneg _)
  have hL_cont : Continuous (leftDerivAt V) := by
    rw [continuous_iff_continuousAt]
    intro a
    have hcontOn : ContinuousOn (leftDerivAt V) (Icc (a - 1) (a + 1)) := by
      simpa only [uIcc_of_le (by linarith : a - 1 ≤ a + 1)] using
        (absolutelyContinuousOnInterval_leftDerivAt hV (by linarith : a - 1 ≤ a + 1)).continuousOn
    exact hcontOn.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  have hD_lp : MemLpLocReal ⊤ univ (fun a ↦ V a - (leftDerivAt V a) ^ 2) := by
    refine memLpLocReal_univ_iff_forall_Icc.mpr fun c d _ ↦ ?_
    have hmeas : AEStronglyMeasurable (fun a ↦ V a - (leftDerivAt V a) ^ 2)
        (volume.restrict (Icc c d)) :=
      (hV.aestronglyMeasurable.mono_measure Measure.restrict_le_self).sub
        (hL_cont.pow 2).aestronglyMeasurable
    refine memLp_top_of_bound hmeas (v₁ + C ^ 2) ?_
    filter_upwards [ae_restrict_of_ae hV.ae_le] with a ⟨ha₀, ha₁⟩
    have hb := leftDerivAt_bounds hV a
    have hL_nonneg : 0 ≤ leftDerivAt V a :=
      (div_pos hV.v₀_pos (Real.sqrt_pos.mpr hV.v₁_pos)).le.trans hb.1
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by nlinarith [sq_nonneg (leftDerivAt V a), sq_nonneg C, hV.v₀_pos],
      by nlinarith [sq_nonneg (leftDerivAt V a), hV.v₁_pos]⟩
  exact memWkpLocReal_one_univ_of_absolutelyContinuousOnInterval
    (fun _ _ hcd ↦ absolutelyContinuousOnInterval_leftDerivAt hV hcd) hD_lp
    (ae_hasDerivAt_leftDerivAt hV)

/-- Global weak derivative `(u_a'(a_-))' = V(a) - (u_a'(a_-))^2` in `L^\infty_{loc}(ℝ)`. -/
theorem hasWeakLineDerivOn_leftDerivAt {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) :
    HasWeakLineDerivOn volume ⊤ (leftDerivAt V) (fun a ↦ V a - (leftDerivAt V a) ^ 2) 1 := by
  obtain ⟨_, D, hD, _⟩ := memWkpLocReal_top_one_leftDerivAt hV
  have htop : Opens.interior (univ : Set ℝ) = ⊤ := SetLike.coe_injective (by simp)
  rw [htop] at hD
  have hL_cont : Continuous (leftDerivAt V) := by
    rw [continuous_iff_continuousAt]
    intro a
    have hcontOn : ContinuousOn (leftDerivAt V) (Icc (a - 1) (a + 1)) := by
      simpa only [uIcc_of_le (by linarith : a - 1 ≤ a + 1)] using
        (absolutelyContinuousOnInterval_leftDerivAt hV (by linarith : a - 1 ≤ a + 1)).continuousOn
    exact hcontOn.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  have hD_ae : D =ᵐ[volume] fun a ↦ V a - (leftDerivAt V a) ^ 2 := by
    filter_upwards [(memWkpLocReal_top_one_leftDerivAt hV).ae_hasDerivAt_of_continuous hL_cont hD,
      ae_hasDerivAt_leftDerivAt hV] with a h1 h2
    exact h1.unique h2
  exact hD.congr_ae_deriv (by simpa using hD_ae)

private lemma absolutelyContinuousOnInterval_rightDerivAt {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) {c d : ℝ} (hcd : c ≤ d) :
    AbsolutelyContinuousOnInterval (rightDerivAt V) c d := by
  let b : ℝ := c - 1
  let ub := firstMinSol V b
  let C : ℝ := v₁ / Real.sqrt v₀
  have hC : 0 ≤ C := div_nonneg hV.v₁_pos.le (Real.sqrt_nonneg _)
  let m : ℝ := Real.exp (-Real.sqrt v₁ * (d - b))
  have hm_pos : 0 < m := Real.exp_pos _
  obtain ⟨Ku, hKu⟩ := lipschitzWith_firstMinSol hV b
  obtain ⟨Kg, hKg⟩ := lipschitzWith_neg_setIntegral_Ici_potential_mul hV b
  let K : ℝ := ((Kg : ℝ) * 1 + C * (Ku : ℝ)) / (m * m)
  have hK : 0 ≤ K := div_nonneg (by positivity) (mul_nonneg hm_pos.le hm_pos.le)
  have hlip : LipschitzOnWith ⟨K, hK⟩ (rightDerivAt V) (Icc c d) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    have hbx : b < x := by change c - 1 < x; linarith [hx.1]
    have hby : b < y := by change c - 1 < y; linarith [hy.1]
    rw [Real.dist_eq, Real.dist_eq, rightDerivAt_eq_deriv_div_of_gt hV hbx,
      rightDerivAt_eq_deriv_div_of_gt hV hby]
    have hux_pos : 0 < realLineEval ub x := firstMinSol_pos hV b x
    have huy_pos : 0 < realLineEval ub y := firstMinSol_pos hV b y
    have hm_x : m ≤ realLineEval ub x := by
      refine (exp_neg_sqrt_v₁_le_firstMinSol hV b x).trans' (Real.exp_le_exp.mpr ?_)
      rw [abs_of_pos (by linarith)]
      nlinarith [Real.sqrt_nonneg v₁, hx.2]
    have hm_y : m ≤ realLineEval ub y := by
      refine (exp_neg_sqrt_v₁_le_firstMinSol hV b y).trans' (Real.exp_le_exp.mpr ?_)
      rw [abs_of_pos (by linarith)]
      nlinarith [Real.sqrt_nonneg v₁, hy.2]
    have huy_le : |realLineEval ub y| ≤ 1 := by
      rw [abs_of_pos huy_pos]
      exact (firstMinSol_le_exp_neg_sqrt_v₀ hV b y).trans (by
        rw [Real.exp_le_one_iff]; nlinarith [Real.sqrt_nonneg v₀, abs_nonneg (y - b)])
    have hduy_le : |deriv (realLineEval ub) y| ≤ C := by
      have hb := firstMinSol_deriv_bounds hV (a := b) (x := y) (by linarith)
      rw [realSign_of_neg (by linarith), neg_one_mul] at hb
      have hnp : deriv (realLineEval ub) y ≤ 0 := by
        have := (mul_nonneg (div_nonneg hV.v₀_pos.le (Real.sqrt_nonneg _))
          (Real.exp_nonneg _)).trans hb.1
        linarith
      rw [abs_of_nonpos hnp]
      refine hb.2.trans ?_
      have hexp : Real.exp (-Real.sqrt v₀ * |y - b|) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        nlinarith [Real.sqrt_nonneg v₀, abs_nonneg (y - b)]
      calc C * Real.exp (-Real.sqrt v₀ * |y - b|) ≤ C * 1 := mul_le_mul_of_nonneg_left hexp hC
        _ = C := mul_one _
    have hdiff_d :
        |deriv (realLineEval ub) x - deriv (realLineEval ub) y| ≤ (Kg : ℝ) * |x - y| := by
      rw [deriv_firstMinSol_eq_neg_integral_Ici hV hbx,
        deriv_firstMinSol_eq_neg_integral_Ici hV hby]
      have hKg_xy := hKg.dist_le_mul x y
      rw [Real.dist_eq, Real.dist_eq] at hKg_xy
      exact hKg_xy
    have hdiff_u : |realLineEval ub y - realLineEval ub x| ≤ (Ku : ℝ) * |x - y| := by
      rw [abs_sub_comm]
      simpa [Real.dist_eq] using hKu.dist_le_mul x y
    have hfrac : deriv (realLineEval ub) x / realLineEval ub x -
        deriv (realLineEval ub) y / realLineEval ub y =
        ((deriv (realLineEval ub) x - deriv (realLineEval ub) y) * realLineEval ub y +
          deriv (realLineEval ub) y * (realLineEval ub y - realLineEval ub x)) /
          (realLineEval ub x * realLineEval ub y) := by
      field_simp [hux_pos.ne', huy_pos.ne']
      ring
    rw [hfrac, abs_div, abs_of_pos (mul_pos hux_pos huy_pos), div_le_iff₀ (mul_pos hux_pos huy_pos)]
    have hnum : |(deriv (realLineEval ub) x - deriv (realLineEval ub) y) * realLineEval ub y +
        deriv (realLineEval ub) y * (realLineEval ub y - realLineEval ub x)| ≤
        ((Kg : ℝ) * 1 + C * (Ku : ℝ)) * |x - y| := by
      calc |(deriv (realLineEval ub) x - deriv (realLineEval ub) y) * realLineEval ub y +
            deriv (realLineEval ub) y * (realLineEval ub y - realLineEval ub x)|
          ≤ |(deriv (realLineEval ub) x - deriv (realLineEval ub) y) * realLineEval ub y| +
              |deriv (realLineEval ub) y * (realLineEval ub y - realLineEval ub x)| :=
            abs_add_le _ _
        _ = |deriv (realLineEval ub) x - deriv (realLineEval ub) y| * |realLineEval ub y| +
              |deriv (realLineEval ub) y| * |realLineEval ub y - realLineEval ub x| := by
            rw [abs_mul, abs_mul]
        _ ≤ ((Kg : ℝ) * |x - y|) * 1 + C * ((Ku : ℝ) * |x - y|) :=
            add_le_add (mul_le_mul hdiff_d huy_le (abs_nonneg _)
              (mul_nonneg (NNReal.coe_nonneg Kg) (abs_nonneg _)))
              (mul_le_mul hduy_le hdiff_u (abs_nonneg _) hC)
        _ = ((Kg : ℝ) * 1 + C * (Ku : ℝ)) * |x - y| := by ring
    calc |(deriv (realLineEval ub) x - deriv (realLineEval ub) y) * realLineEval ub y +
          deriv (realLineEval ub) y * (realLineEval ub y - realLineEval ub x)|
        ≤ ((Kg : ℝ) * 1 + C * (Ku : ℝ)) * |x - y| := hnum
      _ = K * |x - y| * (m * m) := by dsimp [K]; field_simp [hm_pos.ne']
      _ ≤ K * |x - y| * (realLineEval ub x * realLineEval ub y) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hm_x hm_y hm_pos.le hux_pos.le) (mul_nonneg hK (abs_nonneg _))
  exact (hlip.mono (by rw [uIcc_of_le hcd])).absolutelyContinuousOnInterval

private lemma ae_hasDerivAt_rightDerivAt {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) :
    ∀ᵐ a ∂volume, HasDerivAt (rightDerivAt V) (V a - (rightDerivAt V a) ^ 2) a := by
  have hn : ∀ n : ℕ, ∀ᵐ a ∂volume,
      a ∈ Ioo (-(n : ℝ) - 1) ((n : ℝ) + 1) →
        HasDerivAt (rightDerivAt V) (V a - (rightDerivAt V a) ^ 2) a := fun n ↦ by
    let b : ℝ := -(n : ℝ) - 2
    let ub := firstMinSol V b
    filter_upwards [(ae_restrict_iff' isOpen_ne.measurableSet).mp
      (ae_deriv_deriv_firstMinSol_eq hV b)] with a ha hmem
    have hba : b < a := by dsimp [b]; linarith [hmem.1]
    have hnum_d : HasDerivAt (deriv (realLineEval ub)) (V a * realLineEval ub a) a :=
      (ha hba.ne').1
    have hden_d : HasDerivAt (realLineEval ub) (deriv (realLineEval ub) a) a := by
      dsimp only [ub]
      exact (hasDerivAt_firstMinSol_of_gt hV hba).congr_deriv
        (deriv_firstMinSol_eq_neg_integral_Ici hV hba).symm
    have hq_d := hnum_d.div hden_d (firstMinSol_pos hV b a).ne'
    have hratio : deriv (realLineEval ub) a / realLineEval ub a = rightDerivAt V a :=
      (rightDerivAt_eq_deriv_div_of_gt hV hba).symm
    have hpos : realLineEval ub a ≠ 0 := (firstMinSol_pos hV b a).ne'
    have hval : (V a * realLineEval ub a * realLineEval ub a -
        deriv (realLineEval ub) a * deriv (realLineEval ub) a) / (realLineEval ub a) ^ 2 =
        V a - (rightDerivAt V a) ^ 2 := by
      rw [← hratio]; field_simp
    rw [hval] at hq_d
    exact hq_d.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hba) fun x hx ↦
        rightDerivAt_eq_deriv_div_of_gt hV hx)
  filter_upwards [ae_all_iff.mpr hn] with a ha
  obtain ⟨n, hn_gt⟩ := exists_nat_gt |a|
  have hmem : a ∈ Ioo (-(n : ℝ) - 1) ((n : ℝ) + 1) := by
    have := abs_lt.mp hn_gt
    exact ⟨by linarith, by linarith⟩
  exact ha n hmem

/-- Local `W^{1,\infty}_{loc}(ℝ)` regularity `\eqref{ua'}` of `a ↦ u_a'(a_+)`. -/
theorem memWkpLocReal_top_one_rightDerivAt {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) :
    MemWkpLocReal ⊤ univ 1 (rightDerivAt V) := by
  let C : ℝ := v₁ / Real.sqrt v₀
  have hC : 0 ≤ C := div_nonneg hV.v₁_pos.le (Real.sqrt_nonneg _)
  have hR_cont : Continuous (rightDerivAt V) := by
    rw [continuous_iff_continuousAt]
    intro a
    have hcontOn : ContinuousOn (rightDerivAt V) (Icc (a - 1) (a + 1)) := by
      simpa only [uIcc_of_le (by linarith : a - 1 ≤ a + 1)] using
        (absolutelyContinuousOnInterval_rightDerivAt hV (by linarith : a - 1 ≤ a + 1)).continuousOn
    exact hcontOn.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  have hD_lp : MemLpLocReal ⊤ univ (fun a ↦ V a - (rightDerivAt V a) ^ 2) := by
    refine memLpLocReal_univ_iff_forall_Icc.mpr fun c d _ ↦ ?_
    have hmeas : AEStronglyMeasurable (fun a ↦ V a - (rightDerivAt V a) ^ 2)
        (volume.restrict (Icc c d)) :=
      (hV.aestronglyMeasurable.mono_measure Measure.restrict_le_self).sub
        (hR_cont.pow 2).aestronglyMeasurable
    refine memLp_top_of_bound hmeas (v₁ + C ^ 2) ?_
    filter_upwards [ae_restrict_of_ae hV.ae_le] with a ⟨ha₀, ha₁⟩
    have hb := neg_rightDerivAt_bounds hV a
    have hneg_nonneg : 0 ≤ -rightDerivAt V a :=
      (div_pos hV.v₀_pos (Real.sqrt_pos.mpr hV.v₁_pos)).le.trans hb.1
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by nlinarith [sq_nonneg (-rightDerivAt V a), sq_nonneg C, hV.v₀_pos],
      by nlinarith [sq_nonneg (-rightDerivAt V a), hV.v₁_pos]⟩
  exact memWkpLocReal_one_univ_of_absolutelyContinuousOnInterval
    (fun _ _ hcd ↦ absolutelyContinuousOnInterval_rightDerivAt hV hcd) hD_lp
    (ae_hasDerivAt_rightDerivAt hV)

/-- Global weak derivative `(u_a'(a_+))' = V(a) - (u_a'(a_+))^2` in `L^\infty_{loc}(ℝ)`. -/
theorem hasWeakLineDerivOn_rightDerivAt {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) :
    HasWeakLineDerivOn volume ⊤ (rightDerivAt V) (fun a ↦ V a - (rightDerivAt V a) ^ 2) 1 := by
  obtain ⟨_, D, hD, _⟩ := memWkpLocReal_top_one_rightDerivAt hV
  have htop : Opens.interior (univ : Set ℝ) = ⊤ := SetLike.coe_injective (by simp)
  rw [htop] at hD
  have hR_cont : Continuous (rightDerivAt V) := by
    rw [continuous_iff_continuousAt]
    intro a
    have hcontOn : ContinuousOn (rightDerivAt V) (Icc (a - 1) (a + 1)) := by
      simpa only [uIcc_of_le (by linarith : a - 1 ≤ a + 1)] using
        (absolutelyContinuousOnInterval_rightDerivAt hV (by linarith : a - 1 ≤ a + 1)).continuousOn
    exact hcontOn.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  have hD_ae : D =ᵐ[volume] fun a ↦ V a - (rightDerivAt V a) ^ 2 := by
    filter_upwards [(memWkpLocReal_top_one_rightDerivAt hV).ae_hasDerivAt_of_continuous hR_cont hD,
      ae_hasDerivAt_rightDerivAt hV] with a h1 h2
    exact h1.unique h2
  exact hD.congr_ae_deriv (by simpa using hD_ae)

end TwoPointRatios

end Papers.arxiv_2311_00708
