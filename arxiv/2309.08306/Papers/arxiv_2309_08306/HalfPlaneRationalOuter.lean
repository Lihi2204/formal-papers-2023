/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuxia Liang, Jonathan R. Partington,
   "Cyclic nearly invariant subspaces for semigroups of isometries", arXiv:2309.08306v2,
   https://arxiv.org/abs/2309.08306v1, DOI: https://doi.org/10.1007/s00209-024-03534-4. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_08306.BoundaryMultipliers
public import Papers.arxiv_2309_08306.HalfPlanePowers

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Half-Plane Rational Outer Functions, Boundary-Zero Corrections, and Shift-Cyclic Examples

Formalization of Proposition 4.9, Theorem 4.10, and
Example 4.12(1)–(2) from Section 4 of Y. Liang and J. R. Partington, *Cyclic nearly invariant
subspaces for semigroups of isometries* (`main.tex`, lines
476–508, arXiv:2309.08306v2), with sharp repairs and disproof witnesses, under standard
Lean axioms.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Polynomial Set Submodule Topology Hardy OperatorTheory TauCeti
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace NNReal Real

namespace Papers.arxiv_2309_08306

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)
private abbrev LinfT := Lp ℂ ∞ μT
private abbrev L2R := Lp ℂ 2 (volume : Measure ℝ)
private abbrev LinfR := Lp ℂ ∞ (volume : Measure ℝ)

/-! ### Internal Helpers -/

private lemma ae_norm_le_norm_LinfR (a : LinfR) : ∀ᵐ y : ℝ ∂volume, ‖a y‖ ≤ ‖a‖ := by
  have ha : eLpNormEssSup (a : ℝ → ℂ) volume = eLpNorm (a : ℝ → ℂ) ∞ volume :=
    (eLpNorm_exponent_top (Lp.aestronglyMeasurable a)).symm
  have htop : eLpNormEssSup (a : ℝ → ℂ) volume ≠ ∞ := by rw [ha]; exact Lp.eLpNorm_ne_top a
  filter_upwards [ae_le_eLpNormEssSup (f := (a : ℝ → ℂ)) (μ := volume)] with y hy
  rw [Lp.norm_def, ← ha, ← toReal_eNorm]; exact ENNReal.toReal_mono htop hy

private lemma norm_LinfR_le_of_ae {a : LinfR} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᵐ y : ℝ ∂volume, ‖a y‖ ≤ C) : ‖a‖ ≤ C := by
  rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable a)]
  refine ENNReal.toReal_le_of_le_ofReal hC ?_
  exact eLpNormEssSup_le_of_ae_bound h

private lemma norm_le_one_of_isHalfPlaneInner {b : LinfR} (hb : IsHalfPlaneInnerMultiplier b) :
    ‖b‖ ≤ 1 :=
  norm_LinfR_le_of_ae zero_le_one (((isHalfPlaneInnerMultiplier_def b).mp hb).2.mono fun _ h ↦ h.le)

private lemma hpt_mul {a b : LinfR} (hb : b ∈ halfPlaneMultiplierAlgebra) (g : HalfPlaneHardy) :
    halfPlaneToeplitz (a * b) g = halfPlaneToeplitz a (halfPlaneToeplitz b g) :=
  (DFunLike.congr_fun (halfPlaneToeplitz_comp_of_mem a hb) g).symm

private lemma hpt_add (a b : LinfR) (g : HalfPlaneHardy) :
    halfPlaneToeplitz (a + b) g = halfPlaneToeplitz a g + halfPlaneToeplitz b g := by
  simp [halfPlaneToeplitz_apply]

private lemma hpt_smul (c : ℂ) (a : LinfR) (g : HalfPlaneHardy) :
    halfPlaneToeplitz (c • a) g = c • halfPlaneToeplitz a g := by
  simp [halfPlaneToeplitz_apply]

private lemma hpt_sum {ι : Type*} (s : Finset ι) (f : ι → LinfR) (g : HalfPlaneHardy) :
    halfPlaneToeplitz (∑ i ∈ s, f i) g = ∑ i ∈ s, halfPlaneToeplitz (f i) g := by
  classical
  induction s using Finset.induction with
  | empty => simp [halfPlaneToeplitz_apply]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, hpt_add, ih]

private lemma prod_imagZero_mem {m : ℕ} (y : Fin m → ℝ) :
    (∏ k : Fin m, halfPlaneImagZeroFactor (y k)) ∈ halfPlaneMultiplierAlgebra :=
  Subalgebra.prod_mem _ fun k _ ↦ halfPlaneImagZeroFactor_mem_halfPlaneMultiplierAlgebra (y k)

private lemma cayleyLinfEquiv_symm_pow (b : LinfR) :
    ∀ r : ℕ, cayleyLinfEquiv.symm (b ^ r) = cayleyLinfEquiv.symm b ^ r
  | 0 => by rw [pow_zero, pow_zero, cayleyLinfEquiv_symm_one]
  | r + 1 => by rw [pow_succ, pow_succ, cayleyLinfEquiv_symm_mul, cayleyLinfEquiv_symm_pow b r]

private lemma isHalfPlaneInner_pow {b : LinfR} (hb : IsHalfPlaneInnerMultiplier b) :
    ∀ r : ℕ, IsHalfPlaneInnerMultiplier (b ^ r)
  | 0 => by rw [pow_zero, isHalfPlaneInnerMultiplier_iff,
    cayleyLinfEquiv_symm_one]; exact isInnerMultiplier_one
  | r + 1 => by
      rw [pow_succ', isHalfPlaneInnerMultiplier_iff, cayleyLinfEquiv_symm_mul]
      exact ((isHalfPlaneInnerMultiplier_iff b).mp hb).mul
        ((isHalfPlaneInnerMultiplier_iff _).mp (isHalfPlaneInner_pow hb r))

private lemma not_integrable_const_one (h : Integrable (fun _ : ℝ ↦ (1 : ℝ)) volume) : False := by
  have hfin := ((integrable_const_iff.mp h).resolve_left one_ne_zero).measure_univ_lt_top
  rw [Real.volume_univ] at hfin; exact lt_irrefl ∞ hfin

private lemma not_isUnit_of_small_on_Ioo {G : LinfR}
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ a b : ℝ, a < b ∧
      ∀ᵐ y : ℝ ∂volume.restrict (Ioo a b), ‖G y‖ < ε) : ¬ IsUnit G := by
  rintro ⟨u, hu⟩
  let v : LinfR := ↑u⁻¹
  have hmul : G * v = 1 := by rw [← hu]; exact Units.mul_inv u
  obtain ⟨a, b, hab, hlt⟩ := hsmall (2 * (‖v‖ + 1))⁻¹ (by positivity)
  have hvol : 0 < volume (Ioo a b) := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)
  have : NeZero (volume.restrict (Ioo a b)) :=
    ⟨fun h ↦ hvol.ne' (by simpa using congrArg (fun ν : Measure ℝ ↦ ν univ) h)⟩
  have hae : ∀ᵐ y : ℝ ∂volume.restrict (Ioo a b), False := by
    filter_upwards [hlt, ae_restrict_of_ae (Lp.coeFn_mul G v),
      ae_restrict_of_ae (Lp.coeFn_one (E := ℂ) (μ := volume)),
      ae_restrict_of_ae (ae_norm_le_norm_LinfR v)] with y hGy hm h1 hnv
    have hpt := congrFun (congrArg (fun x : LinfR ↦ (x : ℝ → ℂ)) hmul) y
    rw [hm, Pi.mul_apply, h1, Pi.one_apply] at hpt
    have hn1 := congrArg norm hpt; rw [norm_mul, norm_one] at hn1
    have hpos : 0 < (2 * (‖v‖ + 1))⁻¹ := by positivity
    have hprod : ‖G y‖ * ‖v y‖ < 1 := by
      calc ‖G y‖ * ‖v y‖ ≤ ‖G y‖ * ‖v‖ := mul_le_mul_of_nonneg_left hnv (norm_nonneg _)
        _ ≤ (2 * (‖v‖ + 1))⁻¹ * (‖v‖ + 1) := by nlinarith [hGy, hpos, norm_nonneg v]
        _ = 1 / 2 := by field_simp
        _ < 1 := by norm_num
    linarith [hn1]
  exact hae.exists.choose_spec

private lemma exists_inv_one_add_of_norm_lt_one {w : LinfR}
    (hw : w ∈ halfPlaneMultiplierAlgebra) (hnorm : ‖w‖ < 1) :
    ∃ u ∈ halfPlaneMultiplierAlgebra, (1 + w) * u = 1 := by
  have h1_le : ‖(1 : LinfR)‖ ≤ 1 :=
    norm_LinfR_le_of_ae zero_le_one ((Lp.coeFn_one (E := ℂ) (μ :=
      volume)).mono fun _ h ↦ by simp [h])
  have hsumm : Summable fun n : ℕ ↦ (-w) ^ n :=
    Summable.of_norm_bounded (g := fun n : ℕ ↦ ‖w‖ ^ n)
      (summable_geometric_of_lt_one (norm_nonneg w) hnorm) fun n ↦ by
        cases n with
        | zero => simpa only [pow_zero] using h1_le
        | succ n => exact (norm_pow_le' (-w) (Nat.succ_pos n)).trans_eq (by rw [norm_neg])
  have hmem : (∑' n : ℕ, (-w) ^ n) ∈ halfPlaneMultiplierAlgebra :=
    isClosed_halfPlaneMultiplierAlgebra.mem_of_tendsto hsumm.hasSum.tendsto_sum_nat
      (Filter.Eventually.of_forall fun N ↦ Subalgebra.sum_mem _ fun n _ ↦ pow_mem (neg_mem hw) n)
  refine ⟨∑' n : ℕ, (-w) ^ n, hmem, ?_⟩
  have hw_mul : w * (∑' n : ℕ, (-w) ^ n) = -(∑' n : ℕ, (-w) ^ (n + 1)) := by
    rw [← (hsumm.hasSum.mul_left w).tsum_eq, ← tsum_neg]
    exact tsum_congr fun n ↦ by rw [pow_succ']; ring
  rw [add_mul, one_mul, hw_mul, hsumm.tsum_eq_zero_add, pow_zero]; abel

private def halfPlaneLinearFactor (r : ℂ) : LinfR :=
  (((1 - r) / 2) : ℂ) • (1 : LinfR) - (((1 + r) / 2) : ℂ) • halfPlaneCayleyInner

private lemma halfPlaneLinearFactor_mem (r : ℂ) :
    halfPlaneLinearFactor r ∈ halfPlaneMultiplierAlgebra :=
  sub_mem (Subalgebra.smul_mem _ (one_mem _) _)
    (Subalgebra.smul_mem _
      ((isHalfPlaneInnerMultiplier_def _).mp isHalfPlaneInnerMultiplier_halfPlaneCayleyInner).1 _)

private lemma ae_halfPlaneLinearFactor (r : ℂ) :
    (halfPlaneLinearFactor r : ℝ → ℂ) =ᵐ[volume]
      fun y : ℝ ↦ (Complex.I * (y : ℂ) - r) / (1 + Complex.I * (y : ℂ)) := by
  let a₁ : ℂ := (1 - r) / 2; let a₂ : ℂ := (1 + r) / 2
  filter_upwards [Lp.coeFn_sub (a₁ • (1 : LinfR)) (a₂ • halfPlaneCayleyInner),
    Lp.coeFn_smul a₁ (1 : LinfR), Lp.coeFn_one (E := ℂ) (μ := volume),
    Lp.coeFn_smul a₂ halfPlaneCayleyInner, ae_halfPlaneCayleyInner] with y hsub hs1 h1 hs2 hc
  change (a₁ • (1 : LinfR) - a₂ • halfPlaneCayleyInner) y = _
  rw [hsub, Pi.sub_apply, hs1, Pi.smul_apply, h1, Pi.one_apply, hs2, Pi.smul_apply, hc,
    smul_eq_mul, smul_eq_mul, mul_one]
  dsimp only [a₁, a₂]; field_simp [one_add_I_mul_ne_zero y]; ring

private lemma halfPlaneFunction_linearFactor (r : ℂ) (g : HalfPlaneHardy) {s : ℂ} (hs : 0 < s.re) :
    (halfPlaneToeplitz (halfPlaneLinearFactor r) g).halfPlaneFunction s =
      ((s - r) / (1 + s)) * g.halfPlaneFunction s := by
  have hlin : halfPlaneToeplitz (halfPlaneLinearFactor r) g =
      (((1 - r) / 2) : ℂ) • g - (((1 + r) / 2) : ℂ) • halfPlaneToeplitz halfPlaneCayleyInner g := by
    rw [halfPlaneLinearFactor, sub_eq_add_neg, hpt_add, hpt_smul, ← neg_smul, hpt_smul,
      halfPlaneToeplitz_one, ContinuousLinearMap.id_apply, neg_smul, ← sub_eq_add_neg]
  rw [hlin, HalfPlaneHardy.halfPlaneFunction_sub _ _ hs, HalfPlaneHardy.halfPlaneFunction_smul,
    HalfPlaneHardy.halfPlaneFunction_smul,
      halfPlaneFunction_halfPlaneToeplitz_halfPlaneCayleyInner g hs]
  field_simp [one_add_ne_zero_of_re_pos hs]; ring

private lemma isUnit_halfPlaneLinearFactor_of_re_ne_zero {r : ℂ} (hr : r.re ≠ 0) :
    IsUnit (halfPlaneLinearFactor r) := by
  let g : ℝ → ℂ := fun y ↦ (1 + Complex.I * (y : ℂ)) / (Complex.I * (y : ℂ) - r)
  have hden (y : ℝ) : Complex.I * (y : ℂ) - r ≠ 0 := fun h0 ↦ hr <| by
    have hre := congrArg Complex.re h0; simp at hre; linarith
  have hcont : Continuous g :=
    (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).div
      ((continuous_const.mul Complex.continuous_ofReal).sub continuous_const) hden
  let M : ℝ := Real.sqrt (max 2 ((1 + 2 * r.im ^ 2) / r.re ^ 2))
  have hmem : MemLp g ∞ volume := by
    refine memLp_top_of_bound hcont.aestronglyMeasurable M (Filter.Eventually.of_forall fun y ↦ ?_)
    have h1 : ‖(1 : ℂ) + Complex.I * (y : ℂ)‖ ^ 2 = 1 + y ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
    have h2 : ‖Complex.I * (y : ℂ) - r‖ ^ 2 = r.re ^ 2 + (y - r.im) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
    have hbd_sq : (1 + y ^ 2) / (r.re ^ 2 + (y - r.im) ^ 2) ≤
        max 2 ((1 + 2 * r.im ^ 2) / r.re ^ 2) := by
      rw [div_le_iff₀ (by positivity)]
      have hA : 2 ≤ max 2 ((1 + 2 * r.im ^ 2) / r.re ^ 2) := le_max_left _ _
      have hB : 1 + 2 * r.im ^ 2 ≤ max 2 ((1 + 2 * r.im ^ 2) / r.re ^ 2) * r.re ^ 2 :=
        (div_le_iff₀ (sq_pos_of_ne_zero hr)).mp (le_max_right _ _)
      nlinarith [sq_nonneg (y - 2 * r.im), sq_nonneg (y - r.im)]
    have hns : ‖g y‖ ^ 2 ≤ M ^ 2 := by
      rw [Real.sq_sqrt (le_trans zero_le_two (le_max_left _ _))]; dsimp only [g]
      rw [norm_div, div_pow, h1, h2]; exact hbd_sq
    nlinarith [norm_nonneg (g y), Real.sqrt_nonneg (max 2 ((1 + 2 * r.im ^ 2) / r.re ^ 2))]
  refine isUnit_iff_exists_inv.mpr ⟨hmem.toLp g, Lp.ext ?_⟩
  filter_upwards [Lp.coeFn_mul (halfPlaneLinearFactor r) (hmem.toLp g), ae_halfPlaneLinearFactor r,
    hmem.coeFn_toLp, Lp.coeFn_one (E := ℂ) (μ := volume)] with y hm hf hu h1
  rw [hm, Pi.mul_apply, hf, hu, h1, Pi.one_apply]; dsimp only [g]
  field_simp [one_add_I_mul_ne_zero y, hden y]

private lemma exists_inv_halfPlaneLinearFactor_of_re_neg {r : ℂ} (hr : r.re < 0) :
    ∃ u ∈ halfPlaneMultiplierAlgebra, halfPlaneLinearFactor r * u = 1 := by
  have h1mr_ne : (1 : ℂ) - r ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0; simp at hre; linarith
  let α : ℂ := -((1 + r) / (1 - r))
  have hα_lt : ‖α‖ < 1 := by
    rw [norm_neg, norm_div, div_lt_one (norm_pos_iff.mpr h1mr_ne)]
    have hsq : ‖(1 : ℂ) + r‖ ^ 2 < ‖(1 : ℂ) - r‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        Complex.normSq_apply]; simp; linarith
    nlinarith [norm_nonneg ((1 : ℂ) + r), norm_nonneg ((1 : ℂ) - r)]
  let w : LinfR := α • halfPlaneCayleyInner
  have hw_mem : w ∈ halfPlaneMultiplierAlgebra := Subalgebra.smul_mem _
    ((isHalfPlaneInnerMultiplier_def _).mp isHalfPlaneInnerMultiplier_halfPlaneCayleyInner).1 α
  have hw_norm : ‖w‖ < 1 := by
    rw [show w = α • halfPlaneCayleyInner from rfl, norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg α)
      (norm_le_one_of_isHalfPlaneInner
        isHalfPlaneInnerMultiplier_halfPlaneCayleyInner)).trans_lt hα_lt
  obtain ⟨v, hv_mem, hv_eq⟩ := exists_inv_one_add_of_norm_lt_one hw_mem hw_norm
  let c : ℂ := (1 - r) / 2
  have hc_ne : c ≠ 0 := div_ne_zero h1mr_ne two_ne_zero
  have hfac : halfPlaneLinearFactor r = c • (1 + w) := by
    rw [halfPlaneLinearFactor, smul_add, smul_smul, sub_eq_add_neg, ← neg_smul]
    congr 1; dsimp only [c, α]; field_simp [h1mr_ne]
  refine ⟨c⁻¹ • v, Subalgebra.smul_mem _ hv_mem _, ?_⟩
  rw [hfac, smul_mul_smul_comm, mul_inv_cancel₀ hc_ne, one_smul, hv_eq]

private lemma cyclicNearlySemigroupInvariant_smul {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] (T : ℝ≥0 → H →L[ℂ] H) {c : ℂ} (hc : c ≠ 0) (x : H) :
    cyclicNearlySemigroupInvariant T (c • x) = cyclicNearlySemigroupInvariant T x :=
  le_antisymm
    (cyclicNearlySemigroupInvariant_le (isClosed_cyclicNearlySemigroupInvariant T x)
      (isNearlySemigroupInvariant_cyclicNearlySemigroupInvariant T x)
      (Submodule.smul_mem _ c (mem_cyclicNearlySemigroupInvariant_self T x)))
    (cyclicNearlySemigroupInvariant_le (isClosed_cyclicNearlySemigroupInvariant T (c • x))
      (isNearlySemigroupInvariant_cyclicNearlySemigroupInvariant T (c • x))
      (by simpa [inv_smul_smul₀ hc] using
        Submodule.smul_mem _ c⁻¹ (mem_cyclicNearlySemigroupInvariant_self T (c • x))))

private lemma cyclicNearlySemigroupInvariant_hpt_of_isUnit_alg
    {G G_inv : LinfR} (hG : G ∈ halfPlaneMultiplierAlgebra)
    (hGi : G_inv ∈ halfPlaneMultiplierAlgebra) (hGG : G * G_inv = 1) (x : HalfPlaneHardy) :
    cyclicNearlySemigroupInvariant halfPlaneMul (halfPlaneToeplitz G x) =
      (cyclicNearlySemigroupInvariant halfPlaneMul x).map (halfPlaneToeplitz G).toLinearMap := by
  have hdir (A Ai : LinfR) (hA : A ∈ halfPlaneMultiplierAlgebra)
      (hAi : Ai ∈ halfPlaneMultiplierAlgebra) (hAAi : A * Ai = 1) (y : HalfPlaneHardy) :
      cyclicNearlySemigroupInvariant halfPlaneMul (halfPlaneToeplitz A y) ≤
        (cyclicNearlySemigroupInvariant halfPlaneMul y).map (halfPlaneToeplitz A).toLinearMap := by
    have hcl : IsClosed (((cyclicNearlySemigroupInvariant halfPlaneMul y).map
        (halfPlaneToeplitz A).toLinearMap : Submodule ℂ HalfPlaneHardy) : Set HalfPlaneHardy) :=
      (isClosedEmbedding_halfPlaneToeplitz_of_isUnit hA
        (isUnit_iff_exists_inv.mpr ⟨Ai, hAAi⟩)).isClosedMap _
        (isClosed_cyclicNearlySemigroupInvariant _ _)
    refine cyclicNearlySemigroupInvariant_le hcl ?_
      ⟨y, mem_cyclicNearlySemigroupInvariant_self _ y, rfl⟩
    rw [isNearlySemigroupInvariant_def]; rintro f ⟨t, ht, ⟨z, hz, hfz⟩⟩
    have hmul_inv : halfPlaneMul t (halfPlaneToeplitz Ai f) = z := by
      have hcomm := DFunLike.congr_fun (halfPlaneToeplitz_halfPlaneMul_comm hAi t) f
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply] at hcomm
      rw [← hcomm, ← hfz, ContinuousLinearMap.coe_coe, ← hpt_mul hA, mul_comm Ai A, hAAi,
        halfPlaneToeplitz_one, ContinuousLinearMap.id_apply]
    refine ⟨halfPlaneToeplitz Ai f, (isNearlySemigroupInvariant_def _ _).mp
      (isNearlySemigroupInvariant_cyclicNearlySemigroupInvariant halfPlaneMul y) _
      ⟨t, ht, hmul_inv ▸ hz⟩, ?_⟩
    rw [ContinuousLinearMap.coe_coe, ← hpt_mul hAi, hAAi, halfPlaneToeplitz_one,
      ContinuousLinearMap.id_apply]
  refine le_antisymm (hdir G G_inv hG hGi hGG x) ?_
  rintro _ ⟨y, hy, rfl⟩
  have hback := hdir G_inv G hGi hG (mul_comm G G_inv ▸ hGG) (halfPlaneToeplitz G x)
  rw [← hpt_mul hG, mul_comm G_inv G, hGG, halfPlaneToeplitz_one,
    ContinuousLinearMap.id_apply] at hback
  rcases hback hy with ⟨z, hz, hzy⟩
  rw [← hzy, ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe, ← hpt_mul hGi, hGG,
    halfPlaneToeplitz_one, ContinuousLinearMap.id_apply]; exact hz

private lemma map_laplace_cyclicShift_of_eq_exp_mul_hpt {f : HalfLineL2} {δ : ℝ} (hδ : 0 < δ)
    {G : LinfR} (hG : G ∈ halfPlaneMultiplierAlgebra)
    (hinv : ∃ G_inv ∈ halfPlaneMultiplierAlgebra, G * G_inv = 1)
    (hlap : halfLineLaplace f =
      Real.exp (-δ) • halfPlaneMul ⟨δ, hδ.le⟩ (halfPlaneToeplitz G (halfPlaneRationalPower 0))) :
    (cyclicShiftSubspace f).map halfLineLaplace.toLinearMap =
        halfPlaneSpanN δ (halfPlaneToeplitz G (halfPlaneRationalPower 0)) ∧
      halfPlaneSpanN δ (halfPlaneToeplitz G (halfPlaneRationalPower 0)) =
        (halfPlaneModelSpace (halfPlaneCayleyInner * halfPlaneExpInner δ)).map
          (halfPlaneToeplitz G).toLinearMap := by
  obtain ⟨G_inv, hGi, hGG⟩ := hinv
  have hN : halfPlaneSpanN δ (halfPlaneToeplitz G (halfPlaneRationalPower 0)) =
      (halfPlaneModelSpace (halfPlaneCayleyInner * halfPlaneExpInner δ)).map
        (halfPlaneToeplitz G).toLinearMap := by
    rw [halfPlaneSpanN_halfPlaneToeplitz_of_isUnit hG (isUnit_iff_exists_inv.mpr ⟨G_inv, hGG⟩),
      halfPlaneSpanN_rationalPower_zero_eq_halfPlaneModelSpace hδ]
  refine ⟨?_, hN⟩
  let d : ℝ≥0 := ⟨δ, hδ.le⟩
  have hsm : Real.exp (-δ) • halfPlaneMul d (halfPlaneToeplitz G (halfPlaneRationalPower 0)) =
      ((Real.exp (-δ) : ℝ) : ℂ) • halfPlaneMul d (halfPlaneToeplitz G (halfPlaneRationalPower 0)) :=
    Subtype.ext (Complex.coe_smul (Real.exp (-δ)) _).symm
  rw [map_halfLineLaplace_cyclicShiftSubspace, hlap]
  change cyclicNearlySemigroupInvariant halfPlaneMul
    (Real.exp (-δ) • halfPlaneMul d (halfPlaneToeplitz G (halfPlaneRationalPower 0))) = _
  rw [hsm, cyclicNearlySemigroupInvariant_smul halfPlaneMul
    (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _))]
  have hcomm := DFunLike.congr_fun (halfPlaneToeplitz_halfPlaneMul_comm hG d)
    (halfPlaneRationalPower 0)
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply] at hcomm
  rw [← hcomm, cyclicNearlySemigroupInvariant_hpt_of_isUnit_alg hG hGi hGG,
    cyclicNearlySemigroupInvariant_halfPlaneMul_rationalPower 0 hδ,
    halfPlaneSpanN_rationalPower_zero_eq_halfPlaneModelSpace hδ, hN]

/-! ### Section 1: Proposition 4.9 — Sharp Repair and Strict-Inclusion Disproof -/

section Prop48

/-- Canonical half-plane rational generator $\frac{\prod_{k=1}^m (s - i y_k)}{(1 + s)^n}
\in H^2(\mathbb{C}_+)$ for $n > m$. -/
def halfPlaneImagZeroRational {m n : ℕ} (_hmn : m < n) (y : Fin m → ℝ) : HalfPlaneHardy :=
  halfPlaneToeplitz (∏ k : Fin m, halfPlaneImagZeroFactor (y k))
    (halfPlaneRationalPower (n - m - 1))

/-- Definitional formula for `halfPlaneImagZeroRational`. -/
theorem halfPlaneImagZeroRational_def {m n : ℕ} (hmn : m < n) (y : Fin m → ℝ) :
    halfPlaneImagZeroRational hmn y =
      halfPlaneToeplitz (∏ k : Fin m, halfPlaneImagZeroFactor (y k))
        (halfPlaneRationalPower (n - m - 1)) := by rfl

private lemma halfPlaneFunction_prod_imagZero {m : ℕ} (y : Fin m → ℝ) (g : HalfPlaneHardy)
    {s : ℂ} (hs : 0 < s.re) :
    (halfPlaneToeplitz (∏ k : Fin m, halfPlaneImagZeroFactor (y k)) g).halfPlaneFunction s =
      ((∏ k : Fin m, (s - Complex.I * (y k : ℂ))) / (1 + s) ^ m) * g.halfPlaneFunction s := by
  induction m with
  | zero => simp [halfPlaneToeplitz_one]
  | succ m ih =>
      let y' : Fin m → ℝ := fun k ↦ y k.castSucc
      rw [show (∏ k : Fin (m + 1), halfPlaneImagZeroFactor (y k)) =
          halfPlaneImagZeroFactor (y (Fin.last m)) * ∏ k : Fin m, halfPlaneImagZeroFactor (y' k) by
        rw [Fin.prod_univ_castSucc, mul_comm], hpt_mul (prod_imagZero_mem y'),
        halfPlaneFunction_halfPlaneToeplitz_halfPlaneImagZeroFactor _ _ hs, ih y',
        Fin.prod_univ_castSucc, pow_succ]
      field_simp [one_add_ne_zero_of_re_pos hs]; ring

/-- Right-half-plane evaluation of `halfPlaneImagZeroRational hmn y`. -/
@[simp, grind =] theorem halfPlaneFunction_halfPlaneImagZeroRational
    {m n : ℕ} (hmn : m < n) (y : Fin m → ℝ) {s : ℂ} (hs : 0 < s.re) :
    (halfPlaneImagZeroRational hmn y).halfPlaneFunction s =
      (∏ k : Fin m, (s - Complex.I * (y k : ℂ))) / (1 + s) ^ n := by
  rw [halfPlaneImagZeroRational_def, halfPlaneFunction_prod_imagZero y _ hs,
    halfPlaneFunction_halfPlaneRationalPower _ hs, div_mul_div_comm, mul_one, ← pow_add,
    show m + (n - m - 1 + 1) = n by omega]

/-- **Sharp repair of Proposition 4.9**: for $n > m$, $y : \mathrm{Fin}\,m \to \mathbb{R}$, and
$\delta > 0$,
$N(\prod_k (s - i y_k)/(1+s)^n) = (\prod_k \frac{s-iy_k}{1+s}) K_{c^{n-m} e^{-\delta s}}$. -/
theorem halfPlaneSpanN_halfPlaneImagZeroRational_eq
    {m n : ℕ} (hmn : m < n) (y : Fin m → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    halfPlaneSpanN δ (halfPlaneImagZeroRational hmn y) =
      (halfPlaneModelSpace (halfPlaneCayleyInner ^ (n - m) * halfPlaneExpInner δ)).map
        (halfPlaneToeplitz (∏ k : Fin m, halfPlaneImagZeroFactor (y k))).toLinearMap := by
  rw [halfPlaneImagZeroRational_def,
    halfPlaneSpanN_halfPlaneToeplitz_eq_topologicalClosure_map (prod_imagZero_mem y),
    halfPlaneSpanN_rationalPower_eq_halfPlaneModelSpace (n - m - 1) hδ,
    show n - m - 1 + 1 = n - m by omega]
  exact (isClosed_map_halfPlaneToeplitz_prod_halfPlaneImagZeroFactor
    (n - m) hδ y).submodule_topologicalClosure_eq

private lemma map_imagZero_le_modelSpace (r : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) (η : ℝ) :
    (halfPlaneModelSpace (halfPlaneCayleyInner ^ r * halfPlaneExpInner δ)).map
      (halfPlaneToeplitz (halfPlaneImagZeroFactor η)).toLinearMap ≤
    halfPlaneModelSpace (halfPlaneCayleyInner ^ (r + 1) * halfPlaneExpInner δ) := by
  rintro _ ⟨g, hg, rfl⟩
  rw [halfPlaneModelSpace_def] at hg
  have hθr : (halfPlaneCayleyInner ^ r * halfPlaneExpInner δ) ∈ halfPlaneMultiplierAlgebra :=
    mul_mem (((isHalfPlaneInnerMultiplier_def _).mp
        (isHalfPlaneInner_pow isHalfPlaneInnerMultiplier_halfPlaneCayleyInner r)).1)
      (((isHalfPlaneInnerMultiplier_def _).mp (isHalfPlaneInnerMultiplier_halfPlaneExpInner hδ)).1)
  have hcay_mem : halfPlaneCayleyInner ∈ halfPlaneMultiplierAlgebra :=
    ((isHalfPlaneInnerMultiplier_def _).mp isHalfPlaneInnerMultiplier_halfPlaneCayleyInner).1
  have hg_in : g ∈ halfPlaneModelSpace (halfPlaneCayleyInner ^ (r + 1) * halfPlaneExpInner δ) := by
    rw [halfPlaneModelSpace_def, Submodule.mem_orthogonal]; rintro _ ⟨u, rfl⟩
    rw [ContinuousLinearMap.coe_coe, show halfPlaneCayleyInner ^ (r + 1) * halfPlaneExpInner δ =
        (halfPlaneCayleyInner ^ r * halfPlaneExpInner δ) * halfPlaneCayleyInner by
          rw [pow_succ]; ring,
      hpt_mul hcay_mem]
    exact (Submodule.mem_orthogonal _ _).mp hg _ ⟨halfPlaneToeplitz halfPlaneCayleyInner u, rfl⟩
  have hcg_in : halfPlaneToeplitz halfPlaneCayleyInner g ∈
      halfPlaneModelSpace (halfPlaneCayleyInner ^ (r + 1) * halfPlaneExpInner δ) := by
    rw [halfPlaneModelSpace_def, Submodule.mem_orthogonal]; rintro _ ⟨u, rfl⟩
    let Tc : HalfPlaneHardy →ₗᵢ[ℂ] HalfPlaneHardy :=
      ⟨(halfPlaneToeplitz halfPlaneCayleyInner).toLinearMap,
        (isometry_halfPlaneToeplitz_of_isHalfPlaneInnerMultiplier
          isHalfPlaneInnerMultiplier_halfPlaneCayleyInner).norm_map_of_map_zero (map_zero _)⟩
    rw [ContinuousLinearMap.coe_coe, show halfPlaneCayleyInner ^ (r + 1) * halfPlaneExpInner δ =
        halfPlaneCayleyInner * (halfPlaneCayleyInner ^ r * halfPlaneExpInner δ) by
          rw [pow_succ', mul_assoc],
      hpt_mul hθr]
    change ⟪Tc _, Tc _⟫_ℂ = 0; rw [Tc.inner_map_map]
    exact (Submodule.mem_orthogonal _ _).mp hg _ ⟨u, rfl⟩
  rw [ContinuousLinearMap.coe_coe, halfPlaneImagZeroFactor_def, sub_eq_add_neg, hpt_add,
    hpt_smul, ← neg_smul, hpt_smul, halfPlaneToeplitz_one, ContinuousLinearMap.id_apply, neg_smul,
    ← sub_eq_add_neg]
  exact sub_mem (Submodule.smul_mem _ _ hg_in) (Submodule.smul_mem _ _ hcg_in)

private lemma map_prod_imagZero_le_modelSpace (r : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) :
    ∀ {m : ℕ} (y : Fin m → ℝ),
      (halfPlaneModelSpace (halfPlaneCayleyInner ^ r * halfPlaneExpInner δ)).map
        (halfPlaneToeplitz (∏ k : Fin m, halfPlaneImagZeroFactor (y k))).toLinearMap ≤
      halfPlaneModelSpace (halfPlaneCayleyInner ^ (r + m) * halfPlaneExpInner δ)
  | 0, _ => by simp [halfPlaneToeplitz_one]
  | m + 1, y => by
      let y' : Fin m → ℝ := fun k ↦ y k.castSucc
      have hcomp : (halfPlaneToeplitz (∏ k : Fin (m +
        1), halfPlaneImagZeroFactor (y k))).toLinearMap =
          (halfPlaneToeplitz (halfPlaneImagZeroFactor (y (Fin.last m)))).toLinearMap.comp
            (halfPlaneToeplitz (∏ k : Fin m, halfPlaneImagZeroFactor (y' k))).toLinearMap :=
        LinearMap.ext fun f ↦ by
          change halfPlaneToeplitz _ f = halfPlaneToeplitz _ (halfPlaneToeplitz _ f)
          rw [show (∏ k : Fin (m + 1), halfPlaneImagZeroFactor (y k)) =
            halfPlaneImagZeroFactor (y (Fin.last m)) * ∏ k : Fin m,
              halfPlaneImagZeroFactor (y' k) by
            rw [Fin.prod_univ_castSucc, mul_comm], hpt_mul (prod_imagZero_mem y')]
      rw [hcomp, Submodule.map_comp, ← Nat.add_assoc]
      exact (Submodule.map_mono (map_prod_imagZero_le_modelSpace r δ hδ y')).trans
        (map_imagZero_le_modelSpace (r + m) δ hδ (y (Fin.last m)))

private lemma rationalPower_zero_mem_modelSpace {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 ≤ δ) :
    halfPlaneRationalPower 0 ∈ halfPlaneModelSpace (halfPlaneCayleyInner ^ n * halfPlaneExpInner δ)
      := by
  rw [mem_halfPlaneModelSpace_iff, cayleyHardyEquiv_symm_halfPlaneRationalPower_zero,
    cayleyLinfEquiv_symm_mul, cayleyLinfEquiv_symm_pow, cayleyLinfEquiv_symm_halfPlaneCayleyInner,
    cayleyLinfEquiv_symm_halfPlaneExpInner]
  refine Submodule.smul_mem _ _ ((mem_modelSpace_iff _ _).mpr fun u ↦ ?_)
  have hfac : fourierLp (T := 1) ∞ 1 ^ n * diskExpInner δ =
      fourierLp (T := 1) ∞ 1 * (fourierLp (T := 1) ∞ 1 ^ (n - 1) * diskExpInner δ) := by
    rw [← mul_assoc, ← pow_succ', show n - 1 + 1 = n by omega]
  have hrest : fourierLp (T := 1) ∞ 1 ^ (n - 1) * diskExpInner δ ∈ hardyMultiplierAlgebra :=
    mul_mem (pow_mem (isInnerMultiplier_fourierLp_natCast 1).mem_hardyMultiplierAlgebra _)
      (diskExpInner_spec hδ).1.mem_hardyMultiplierAlgebra
  have hcomp := DFunLike.congr_fun
    (toeplitz_comp_of_analytic (fourierLp (T :=
      1) ∞ 1) _ ((mem_hardyMultiplierAlgebra_iff _).mp hrest)) u
  rw [hfac, ← hcomp, ContinuousLinearMap.comp_apply, ← hardyShift_def,
    ← ContinuousLinearMap.adjoint_inner_right, adjoint_hardyShift_hardyBasis_zero, inner_zero_right]

private lemma hpt_prod_imagZero_ne_rationalPower_zero {m : ℕ} (hm : 1 ≤ m)
    (y : Fin m → ℝ) (g : HalfPlaneHardy) :
    halfPlaneToeplitz (∏ k : Fin m, halfPlaneImagZeroFactor (y k)) g ≠
      halfPlaneRationalPower 0 := by
  intro heq
  let k₀ : Fin m := ⟨0, hm⟩; let η : ℝ := y k₀
  let rest : LinfR := ∏ k ∈ Finset.univ.erase k₀, halfPlaneImagZeroFactor (y k)
  have hrest_mem : rest ∈ halfPlaneMultiplierAlgebra :=
    Subalgebra.prod_mem _ fun k _ ↦ halfPlaneImagZeroFactor_mem_halfPlaneMultiplierAlgebra (y k)
  let g₁ : HalfPlaneHardy := halfPlaneToeplitz rest g
  have h1 : halfPlaneToeplitz (halfPlaneImagZeroFactor η) g₁ = halfPlaneRationalPower 0 := by
    rw [← heq, (Finset.mul_prod_erase Finset.univ (fun k ↦ halfPlaneImagZeroFactor (y k))
      (Finset.mem_univ k₀)).symm, hpt_mul hrest_mem]
  have hmul_ae : ((halfPlaneToeplitz (halfPlaneImagZeroFactor η) g₁ : HalfPlaneHardy) : L2R)
      =ᵐ[volume] fun ξ ↦ halfPlaneImagZeroFactor η ξ * (g₁ : L2R) ξ := by
    rw [coe_halfPlaneToeplitz_of_mem (halfPlaneImagZeroFactor_mem_halfPlaneMultiplierAlgebra η)]
    exact (Lp.multiplicationOperator_ae _ _).mono fun _ ht ↦ ht.trans (smul_eq_mul _ _)
  let δ : ℝ := (4 * (‖(g₁ : L2R)‖ ^ 2 + 1))⁻¹
  have hδ_pos : 0 < δ := by positivity
  let I : Set ℝ := Ioo (η + δ) (η + 2 * δ)
  have hg₁_int : Integrable (fun ξ : ℝ ↦ ‖(g₁ : L2R) ξ‖ ^ 2) volume :=
    (Lp.memLp (g₁ : L2R)).integrable_norm_pow two_ne_zero
  have hae_I : ∀ᵐ ξ : ℝ ∂(volume.restrict I), (2 * δ)⁻¹ ^ 2 ≤ ‖(g₁ : L2R) ξ‖ ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hmul_ae,
      ae_restrict_of_ae (ae_halfPlaneImagZeroFactor η),
      ae_restrict_of_ae (ae_halfPlaneRationalPower 0)] with ξ hξ hmul hf hr
    have hpt := congrFun (congrArg (fun x : HalfPlaneHardy ↦ ((x : L2R) : ℝ → ℂ)) h1) ξ
    rw [hmul, hf, hr, zero_add, pow_one] at hpt
    have hprod1 : (Complex.I * (ξ : ℂ) - Complex.I * (η : ℂ)) * (g₁ : L2R) ξ = 1 :=
      (div_left_inj₀ (one_add_I_mul_ne_zero ξ)).mp (by simpa [div_mul_eq_mul_div] using hpt)
    have hn1 := congrArg norm hprod1
    rw [norm_mul, norm_one,
      show Complex.I * (ξ : ℂ) - Complex.I * (η : ℂ) =
        Complex.I * ((ξ - η : ℝ) : ℂ) by push_cast; ring,
      norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [hξ.1])] at hn1
    have hge : (2 * δ)⁻¹ ≤ ‖(g₁ : L2R) ξ‖ := by
      rw [inv_le_iff_one_le_mul₀' (by positivity)]
      nlinarith [hξ.2, norm_nonneg ((g₁ : L2R) ξ)]
    exact pow_le_pow_left₀ (by positivity) hge 2
  have hbot : ‖(g₁ : L2R)‖ ^ 2 + 1 ≤ ∫ ξ in I, ‖(g₁ : L2R) ξ‖ ^ 2 := by
    refine le_trans ?_ (integral_mono_ae (integrableOn_const (hs := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)) hg₁_int.integrableOn hae_I)
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith), show η + 2 * δ - (η + δ) = δ by ring]
    have hval : δ * (2 * δ)⁻¹ ^ 2 = ‖(g₁ : L2R)‖ ^ 2 + 1 := by
      dsimp only [δ]; field_simp [hδ_pos.ne']; ring
    linarith [hval]
  have htop : ∫ ξ in I, ‖(g₁ : L2R) ξ‖ ^ 2 ≤ ‖(g₁ : L2R)‖ ^ 2 :=
    (setIntegral_le_integral hg₁_int (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)).trans_eq
      (Lp.integral_norm_sq_eq_norm_sq _)
  linarith

/-- **Strict inclusion / disproof of literal Proposition 4.9**: for $1 \le m < n$,
$N(\prod_k (s - i y_k)/(1 + s)^n) \subsetneq K_{((1 - s)/(1 + s))^n e^{-\delta s}}$. -/
theorem halfPlaneSpanN_halfPlaneImagZeroRational_lt_halfPlaneModelSpace
    {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) (y : Fin m → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    halfPlaneSpanN δ (halfPlaneImagZeroRational hmn y) <
      halfPlaneModelSpace (halfPlaneCayleyInner ^ n * halfPlaneExpInner δ) := by
  rw [halfPlaneSpanN_halfPlaneImagZeroRational_eq hmn y hδ]
  refine lt_of_le_of_ne ?_ fun heq ↦ ?_
  · simpa [Nat.sub_add_cancel hmn.le] using map_prod_imagZero_le_modelSpace (n - m) δ hδ.le y
  · rcases heq.symm ▸ rationalPower_zero_mem_modelSpace (hm.trans hmn.le) hδ.le with ⟨g, _, hge⟩
    exact hpt_prod_imagZero_ne_rationalPower_zero hm y g hge

/-- **Disproof of literal Proposition 4.9**:
$N(\prod_k (s - i y_k)/(1 + s)^n) \neq K_{\theta_{n,\delta}}$. -/
theorem halfPlaneSpanN_halfPlaneImagZeroRational_ne_halfPlaneModelSpace
    {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) (y : Fin m → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    halfPlaneSpanN δ (halfPlaneImagZeroRational hmn y) ≠
      halfPlaneModelSpace (halfPlaneCayleyInner ^ n * halfPlaneExpInner δ) :=
  (halfPlaneSpanN_halfPlaneImagZeroRational_lt_halfPlaneModelSpace hm hmn y hδ).ne

/-- Concrete counterexample at $m = 1, n = 2, y = (0), \delta = 1$. -/
theorem halfPlaneSpanN_imagZeroRational_counterexample :
    halfPlaneSpanN 1 (halfPlaneImagZeroRational (by omega : 1 < 2) ![0]) ≠
      halfPlaneModelSpace (halfPlaneCayleyInner ^ 2 * halfPlaneExpInner 1) :=
  halfPlaneSpanN_halfPlaneImagZeroRational_ne_halfPlaneModelSpace le_rfl (by omega) ![0] one_pos

end Prop48

/-! ### Section 2: Theorem 4.10 — Sharp Repair, Disproof, and Rational Factorization -/

section Thm49

/-- **Sharp repair of Theorem 4.10**: for $m < n$,
$G_1 \in H^\infty(\mathbb{C}_+) \cap L^\infty(\mathbb{R})^\times$,
and $\delta > 0$, $N(G_1 G_2) =
  (G_1 \prod_k \frac{s - i y_k}{1 + s}) K_{c^{n - m} e^{-\delta s}}$. -/
theorem halfPlaneSpanN_halfPlaneToeplitz_imagZeroRational_eq
    {m n : ℕ} (hmn : m < n) (y : Fin m → ℝ)
    {G₁ : Lp ℂ ∞ (volume : Measure ℝ)} (hG₁ : G₁ ∈ halfPlaneMultiplierAlgebra)
    (hu : IsUnit G₁) {δ : ℝ} (hδ : 0 < δ) :
    halfPlaneSpanN δ (halfPlaneToeplitz G₁ (halfPlaneImagZeroRational hmn y)) =
      (halfPlaneModelSpace (halfPlaneCayleyInner ^ (n - m) * halfPlaneExpInner δ)).map
        (halfPlaneToeplitz (G₁ * ∏ k : Fin m, halfPlaneImagZeroFactor (y k))).toLinearMap := by
  rw [halfPlaneSpanN_halfPlaneToeplitz_of_isUnit hG₁ hu,
    halfPlaneSpanN_halfPlaneImagZeroRational_eq hmn y hδ, ← Submodule.map_comp]
  congr 1; exact LinearMap.ext fun f ↦ (hpt_mul (prod_imagZero_mem y) f).symm

/-- Exact $m = 0$ case of Theorem 4.10:
$N(G_1(s)/(1 + s)^{n+1}) = G_1 K_{c^{n+1} e^{-\delta s}}$. -/
theorem halfPlaneSpanN_halfPlaneToeplitz_rationalPower_eq
    (n : ℕ) {G₁ : Lp ℂ ∞ (volume : Measure ℝ)} (hG₁ : G₁ ∈ halfPlaneMultiplierAlgebra)
    (hu : IsUnit G₁) {δ : ℝ} (hδ : 0 < δ) :
    halfPlaneSpanN δ (halfPlaneToeplitz G₁ (halfPlaneRationalPower n)) =
      (halfPlaneModelSpace (halfPlaneCayleyInner ^ (n + 1) * halfPlaneExpInner δ)).map
        (halfPlaneToeplitz G₁).toLinearMap := by
  rw [halfPlaneSpanN_halfPlaneToeplitz_of_isUnit hG₁ hu,
    halfPlaneSpanN_rationalPower_eq_halfPlaneModelSpace n hδ]

/-- **Disproof of literal Theorem 4.10 when $m \ge 1$**:
$N(G_1 G_2) \neq G_1 K_{c^n e^{-\delta s}}$. -/
theorem halfPlaneSpanN_halfPlaneToeplitz_imagZeroRational_ne
    {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) (y : Fin m → ℝ)
    {G₁ : Lp ℂ ∞ (volume : Measure ℝ)} (hG₁ : G₁ ∈ halfPlaneMultiplierAlgebra)
    (hu : IsUnit G₁) {δ : ℝ} (hδ : 0 < δ) :
    halfPlaneSpanN δ (halfPlaneToeplitz G₁ (halfPlaneImagZeroRational hmn y)) ≠
      (halfPlaneModelSpace (halfPlaneCayleyInner ^ n * halfPlaneExpInner δ)).map
        (halfPlaneToeplitz G₁).toLinearMap := by
  rw [halfPlaneSpanN_halfPlaneToeplitz_of_isUnit hG₁ hu]
  intro heq
  exact halfPlaneSpanN_halfPlaneImagZeroRational_ne_halfPlaneModelSpace hm hmn y hδ
    (Submodule.map_injective_of_injective
      (isClosedEmbedding_halfPlaneToeplitz_of_isUnit hG₁ hu).injective heq)

private lemma multiset_prod_linearFactor_mem (R : Multiset ℂ) :
    (R.map halfPlaneLinearFactor).prod ∈ halfPlaneMultiplierAlgebra := by
  induction R using Multiset.induction with
  | empty => simp [one_mem]
  | cons r R ih =>
      rw [Multiset.map_cons, Multiset.prod_cons]; exact mul_mem (halfPlaneLinearFactor_mem r) ih

private lemma multiset_prod_linearFactor_isUnit {R : Multiset ℂ} (hR : ∀ r ∈ R, r.re ≠ 0) :
    IsUnit (R.map halfPlaneLinearFactor).prod := by
  induction R using Multiset.induction with
  | empty => simp
  | cons r R ih =>
      rw [Multiset.map_cons, Multiset.prod_cons]
      exact (isUnit_halfPlaneLinearFactor_of_re_ne_zero (hR r (Multiset.mem_cons_self _ _))).mul
        (ih fun z hz ↦ hR z (Multiset.mem_cons_of_mem hz))

private lemma exists_inv_multiset_prod_linearFactor {R : Multiset ℂ} (hR : ∀ r ∈ R, r.re < 0) :
    ∃ u ∈ halfPlaneMultiplierAlgebra, (R.map halfPlaneLinearFactor).prod * u = 1 := by
  induction R using Multiset.induction with
  | empty => exact ⟨1, one_mem _, by simp⟩
  | cons r R ih =>
      obtain ⟨u₁, hu₁, h1⟩ :=
        exists_inv_halfPlaneLinearFactor_of_re_neg (hR r (Multiset.mem_cons_self _ _))
      obtain ⟨u₂, hu₂, h2⟩ := ih fun z hz ↦ hR z (Multiset.mem_cons_of_mem hz)
      refine ⟨u₁ * u₂, mul_mem hu₁ hu₂, ?_⟩
      rw [Multiset.map_cons, Multiset.prod_cons]
      calc halfPlaneLinearFactor r * (R.map halfPlaneLinearFactor).prod * (u₁ * u₂)
          = (halfPlaneLinearFactor r * u₁) * ((R.map halfPlaneLinearFactor).prod * u₂) := by ring
        _ = 1 := by rw [h1, h2, mul_one]

private lemma halfPlaneFunction_multiset_prod_linearFactor (R : Multiset ℂ) (g : HalfPlaneHardy)
    {s : ℂ} (hs : 0 < s.re) :
    (halfPlaneToeplitz (R.map halfPlaneLinearFactor).prod g).halfPlaneFunction s =
      ((R.map fun r ↦ s - r).prod / (1 + s) ^ R.card) * g.halfPlaneFunction s := by
  induction R using Multiset.induction with
  | empty => simp [halfPlaneToeplitz_one]
  | cons r R ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, hpt_mul (multiset_prod_linearFactor_mem R),
        halfPlaneFunction_linearFactor r _ hs, ih, Multiset.map_cons, Multiset.prod_cons,
        Multiset.card_cons, pow_succ]
      field_simp [one_add_ne_zero_of_re_pos hs]

/-- **Rational factorization in $H^2(\mathbb{C}_+)$** (Theorem 4.10): any rational function
$P(s)/Q(s)$ ($P, Q \neq 0$, $\deg P < \deg Q$, roots of $Q$ in $\{\mathrm{Re}\, z < 0\}$)
factors as $g = T_{G_1}(\mathrm{halfPlaneImagZeroRational}\;h_{mn}\;y)$ with
$G_1 \in H^\infty \cap (L^\infty)^\times$. -/
theorem exists_halfPlaneImagZeroRational_factorization
    {P Q : Polynomial ℂ} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hQ_roots : ∀ z : ℂ, Q.IsRoot z → z.re < 0) (hdeg : P.natDegree < Q.natDegree) :
    ∃ (m n : ℕ) (hmn : m < n) (y : Fin m → ℝ) (G₁ : Lp ℂ ∞ (volume : Measure ℝ)),
      G₁ ∈ halfPlaneMultiplierAlgebra ∧ IsUnit G₁ ∧
      (∀ {s : ℂ}, 0 < s.re →
        (halfPlaneToeplitz G₁ (halfPlaneImagZeroRational hmn y)).halfPlaneFunction s =
          P.eval s / Q.eval s) ∧
      (∀ {δ : ℝ}, 0 < δ →
        halfPlaneSpanN δ (halfPlaneToeplitz G₁ (halfPlaneImagZeroRational hmn y)) =
          (halfPlaneModelSpace (halfPlaneCayleyInner ^ (n - m) * halfPlaneExpInner δ)).map
            (halfPlaneToeplitz (G₁ * ∏ k : Fin m, halfPlaneImagZeroFactor (y k))).toLinearMap) := by
  let R₀ := P.roots.filter (fun r : ℂ ↦ r.re = 0); let R₁ := P.roots.filter (fun r : ℂ ↦ r.re ≠ 0)
  have hP_split : P.roots = R₀ + R₁ := (Multiset.filter_add_not (fun r : ℂ ↦ r.re = 0) P.roots).symm
  have hP_card : P.roots.card = P.natDegree :=
    Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits P)
  have hQ_card : Q.roots.card = Q.natDegree :=
    Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits Q)
  have hR_cards : R₀.card + R₁.card = P.natDegree := by
    rw [← Multiset.card_add, ← hP_split, hP_card]
  let m : ℕ := R₀.card; let n : ℕ := Q.natDegree - P.natDegree + m; have hmn : m < n := by omega
  let L₀ : List ℂ := R₀.toList; have hL₀_len : L₀.length = m := Multiset.length_toList R₀
  let y : Fin m → ℝ := fun k ↦ (L₀.get (k.cast hL₀_len.symm)).im
  have hQ_neg : ∀ r ∈ Q.roots, r.re < 0 := fun r hr ↦ hQ_roots r (Polynomial.isRoot_of_mem_roots hr)
  obtain ⟨G_di, hG_di_mem, hG_di_mul⟩ := exists_inv_multiset_prod_linearFactor hQ_neg
  let c : ℂ := P.leadingCoeff / Q.leadingCoeff
  have hc_ne : c ≠ 0 := div_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hP)
    (Polynomial.leadingCoeff_ne_zero.mpr hQ)
  let G_num : LinfR := c • (R₁.map halfPlaneLinearFactor).prod
  have hG_num_mem : G_num ∈ halfPlaneMultiplierAlgebra :=
    Subalgebra.smul_mem _ (multiset_prod_linearFactor_mem R₁) c
  obtain ⟨u₁, hu₁⟩ := isUnit_iff_exists_inv.mp
    (multiset_prod_linearFactor_isUnit fun r hr ↦ (Multiset.mem_filter.mp hr).2)
  have hG_num_unit : IsUnit G_num := isUnit_iff_exists_inv.mpr
    ⟨c⁻¹ • u₁, by rw [show G_num =
      _ from rfl, smul_mul_smul_comm, mul_inv_cancel₀ hc_ne, one_smul, hu₁]⟩
  let G₁ : LinfR := G_num * G_di
  have hG₁_mem : G₁ ∈ halfPlaneMultiplierAlgebra := mul_mem hG_num_mem hG_di_mem
  have hG₁_unit : IsUnit G₁ := hG_num_unit.mul (isUnit_iff_exists_inv'.mpr ⟨_, hG_di_mul⟩)
  refine ⟨m, n, hmn, y, G₁, hG₁_mem, hG₁_unit, ?_, fun hδ ↦
    halfPlaneSpanN_halfPlaneToeplitz_imagZeroRational_eq hmn y hG₁_mem hG₁_unit hδ⟩
  intro s hs
  have h1s := one_add_ne_zero_of_re_pos hs
  have hQ_eval : Q.eval s = Q.leadingCoeff * (Q.roots.map fun r ↦ s - r).prod := by
    simpa [Polynomial.eval_multiset_prod, Multiset.map_map] using
      (congrArg (Polynomial.eval s)
        (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hQ_card)).symm
  have hP_eval : P.eval s = P.leadingCoeff * (P.roots.map fun r ↦ s - r).prod := by
    simpa [Polynomial.eval_multiset_prod, Multiset.map_map] using
      (congrArg (Polynomial.eval s)
        (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hP_card)).symm
  have hQ_prod_ne : (Q.roots.map fun r ↦ s - r).prod ≠ 0 := by
    intro h0; rcases Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h0) with ⟨r, hr, hsr⟩
    have hre := congrArg Complex.re (sub_eq_zero.mp hsr); linarith [hQ_neg r hr]
  have hprod_y : (∏ k : Fin m, (s - Complex.I * (y k : ℂ))) = (R₀.map fun r ↦ s - r).prod := by
    have hL₀_prod : (R₀.map fun r ↦ s - r).prod = (L₀.map fun r ↦ s - r).prod := by
      rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
    rw [hL₀_prod, ← (List.ext_get (by simp) fun i hi₁ hi₂ ↦ by simp :
      (List.ofFn fun k : Fin L₀.length ↦ s - L₀.get k) = L₀.map fun r ↦ s - r), List.prod_ofFn]
    refine Fintype.prod_equiv (finCongr hL₀_len.symm) _ _ fun k ↦ ?_
    have hre0 : (L₀.get (k.cast hL₀_len.symm)).re = 0 :=
      (Multiset.mem_filter.mp ((Multiset.mem_toList (s := R₀)).mp (List.get_mem _ _))).2
    congr 1; apply Complex.ext
    · simpa [y] using hre0.symm
    · simp [y]
  have hdi_val (h : HalfPlaneHardy) : (halfPlaneToeplitz G_di h).halfPlaneFunction s =
      ((Q.roots.map fun r ↦ s - r).prod / (1 + s) ^ Q.natDegree)⁻¹ * h.halfPlaneFunction s := by
    have hden_ne : (Q.roots.map fun r ↦ s - r).prod / (1 + s) ^ Q.natDegree ≠ 0 :=
      div_ne_zero hQ_prod_ne (pow_ne_zero _ h1s)
    have h1 := halfPlaneFunction_multiset_prod_linearFactor Q.roots (halfPlaneToeplitz G_di h) hs
    rw [← hpt_mul hG_di_mem, hG_di_mul, halfPlaneToeplitz_one, ContinuousLinearMap.id_apply,
      hQ_card] at h1
    exact mul_left_cancel₀ hden_ne (by rw [← mul_assoc, mul_inv_cancel₀ hden_ne, one_mul, h1])
  rw [hpt_mul hG_di_mem, show G_num = c • (R₁.map halfPlaneLinearFactor).prod from rfl, hpt_smul,
    HalfPlaneHardy.halfPlaneFunction_smul, halfPlaneFunction_multiset_prod_linearFactor R₁ _ hs,
    hdi_val, halfPlaneFunction_halfPlaneImagZeroRational hmn y hs, hprod_y, hP_eval, hQ_eval,
    hP_split, Multiset.map_add, Multiset.prod_add, inv_div,
    show Q.natDegree = R₁.card + n by omega, pow_add]
  dsimp only [c]; field_simp [h1s, hQ_prod_ne, Polynomial.leadingCoeff_ne_zero.mpr hQ]

end Thm49

/-! ### Section 3: Example 4.12(1)–(2) — Exact Formulas and Disproof Witnesses -/

section Ex411

/-- The rational multiplier $s \mapsto (1 + s)^{-1} = \frac{1}{2}(1 + \frac{1-s}{1+s})$
in $H^\infty(\mathbb{C}_+)$. -/
def halfPlaneInvOneAdd : Lp ℂ ∞ (volume : Measure ℝ) :=
  ((1 / 2 : ℂ)) • ((1 : Lp ℂ ∞ (volume : Measure ℝ)) + halfPlaneCayleyInner)

/-- Definitional formula for `halfPlaneInvOneAdd`. -/
theorem halfPlaneInvOneAdd_def :
    halfPlaneInvOneAdd =
      ((1 / 2 : ℂ)) • ((1 : Lp ℂ ∞ (volume : Measure ℝ)) + halfPlaneCayleyInner) := by rfl

/-- `halfPlaneInvOneAdd` belongs to `Hardy.halfPlaneMultiplierAlgebra`. -/
theorem halfPlaneInvOneAdd_mem_halfPlaneMultiplierAlgebra :
    halfPlaneInvOneAdd ∈ halfPlaneMultiplierAlgebra :=
  Subalgebra.smul_mem _ (add_mem (one_mem _)
    ((isHalfPlaneInnerMultiplier_def _).mp isHalfPlaneInnerMultiplier_halfPlaneCayleyInner).1) _

/-- Almost-everywhere boundary formula for `halfPlaneInvOneAdd` on $\mathbb{R}$. -/
theorem ae_halfPlaneInvOneAdd :
    (halfPlaneInvOneAdd : ℝ → ℂ) =ᵐ[volume] fun y : ℝ ↦ 1 / (1 + Complex.I * (y : ℂ)) := by
  filter_upwards [Lp.coeFn_smul (1 / 2 : ℂ) ((1 : LinfR) + halfPlaneCayleyInner),
    Lp.coeFn_add (1 : LinfR) halfPlaneCayleyInner, Lp.coeFn_one (E := ℂ) (μ := volume),
    ae_halfPlaneCayleyInner] with y hsm hadd h1 hc
  rw [halfPlaneInvOneAdd_def, hsm, Pi.smul_apply, hadd, Pi.add_apply, h1, Pi.one_apply, hc,
    smul_eq_mul]
  field_simp [one_add_I_mul_ne_zero y]; ring

private lemma hpt_invOneAdd_pow_rationalPower_zero (k : ℕ) :
    halfPlaneToeplitz (halfPlaneInvOneAdd ^ k) (halfPlaneRationalPower 0) =
      halfPlaneRationalPower k := by
  induction k with
  | zero => simp [halfPlaneToeplitz_one]
  | succ k ih =>
      refine HalfPlaneHardy.eq_of_eqOn_halfPlaneFunction fun s hs ↦ ?_
      have hs_re := Complex.mem_openRightHalfPlane_iff.mp hs
      rw [pow_succ', hpt_mul (pow_mem halfPlaneInvOneAdd_mem_halfPlaneMultiplierAlgebra k), ih,
        halfPlaneInvOneAdd_def, hpt_smul, hpt_add, halfPlaneToeplitz_one,
          ContinuousLinearMap.id_apply,
        HalfPlaneHardy.halfPlaneFunction_smul, HalfPlaneHardy.halfPlaneFunction_add _ _ hs_re,
        halfPlaneFunction_halfPlaneToeplitz_halfPlaneCayleyInner _ hs_re,
        halfPlaneFunction_halfPlaneRationalPower k hs_re,
        halfPlaneFunction_halfPlaneRationalPower (k + 1) hs_re, pow_succ]
      field_simp [one_add_ne_zero_of_re_pos hs_re]; ring

/-- Half-line generator $f_m(\zeta) = \sum_{k=0}^m f_{\delta, k}(\zeta) \in L^2(0, \infty)$
of Ex. 4.12(1). -/
def ex411f (δ : ℝ) (m : ℕ) : HalfLineL2 := ∑ k ∈ Finset.range (m + 1), halfLineShiftedLaguerre δ k

/-- Definitional formula for `ex411f`. -/
theorem ex411f_def (δ : ℝ) (m : ℕ) :
    ex411f δ m = ∑ k ∈ Finset.range (m + 1), halfLineShiftedLaguerre δ k := by rfl

/-- Half-plane generator $F_m(s) = \sum_{k=0}^m (1 + s)^{-(k+1)} \in H^2(\mathbb{C}_+)$
of Ex. 4.12(1). -/
def ex411F (m : ℕ) : HalfPlaneHardy := ∑ k ∈ Finset.range (m + 1), halfPlaneRationalPower k

/-- Definitional formula for `ex411F`. -/
theorem ex411F_def (m : ℕ) : ex411F m = ∑ k ∈ Finset.range (m + 1), halfPlaneRationalPower k := by
  rfl

/-- Invertible multiplier $\widetilde{F}_m(s) = (1 + s) F_m(s) = \sum_{k=0}^m (1 + s)^{-k}$
of Ex. 4.12(1). -/
def ex411FTilde (m : ℕ) : Lp ℂ ∞ (volume : Measure ℝ) :=
  ∑ k ∈ Finset.range (m + 1), halfPlaneInvOneAdd ^ k

/-- Definitional formula for `ex411FTilde`. -/
theorem ex411FTilde_def (m : ℕ) :
    ex411FTilde m = ∑ k ∈ Finset.range (m + 1), halfPlaneInvOneAdd ^ k := by rfl

/-- `ex411FTilde m` belongs to `Hardy.halfPlaneMultiplierAlgebra`. -/
theorem ex411FTilde_mem_halfPlaneMultiplierAlgebra (m : ℕ) :
    ex411FTilde m ∈ halfPlaneMultiplierAlgebra :=
  Subalgebra.sum_mem _ fun k _ ↦ pow_mem halfPlaneInvOneAdd_mem_halfPlaneMultiplierAlgebra k

/-- Factorization $F_m = T_{\widetilde{F}_m}((1 + s)^{-1})$. -/
theorem ex411F_eq_halfPlaneToeplitz_ex411FTilde (m : ℕ) :
    ex411F m = halfPlaneToeplitz (ex411FTilde m) (halfPlaneRationalPower 0) := by
  rw [ex411F_def, ex411FTilde_def, hpt_sum]
  exact Finset.sum_congr rfl fun k _ ↦ (hpt_invOneAdd_pow_rationalPower_zero k).symm

/-- Laplace transform of `ex411f δ m`: $\mathcal{L}(f_m) = e^{-\delta} M(\delta) F_m$. -/
theorem halfLineLaplace_ex411f {δ : ℝ} (hδ : 0 ≤ δ) (m : ℕ) :
    halfLineLaplace (ex411f δ m) = Real.exp (-δ) • halfPlaneMul ⟨δ, hδ⟩ (ex411F m) := by
  let d : ℝ≥0 := ⟨δ, hδ⟩
  change halfLineLaplace (ex411f δ m) = Real.exp (-δ) • halfPlaneMul d (ex411F m)
  rw [ex411f_def, ex411F_def, map_sum, map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ halfLineLaplace_halfLineShiftedLaguerre hδ k

/-- For every $m \in \mathbb{N}$, `ex411FTilde m` is invertible in
`Hardy.halfPlaneMultiplierAlgebra`. -/
theorem exists_inv_ex411FTilde (m : ℕ) :
    ∃ G_inv ∈ halfPlaneMultiplierAlgebra, ex411FTilde m * G_inv = 1 := by
  let R : Polynomial ℂ := ∑ k ∈ Finset.range (m + 1), (X + C (1 : ℂ)) ^ k
  have hlt_deg (n : ℕ) : (∑ k ∈ Finset.range n, (X + C (1 : ℂ)) ^ k).natDegree <
      ((X + C (1 : ℂ)) ^ n).natDegree ∨ n = 0 := by
    cases n with
    | zero => exact Or.inr rfl
    | succ n' =>
        left; rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
        exact (Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ by
          rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
          exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans_lt (Nat.lt_succ_self n')
  have hR_deg : R.natDegree = m := by
    cases m with
    | zero => simp [R]
    | succ m' =>
        have hlt := (hlt_deg (m' + 1)).resolve_right (Nat.succ_ne_zero m')
        dsimp only [R]; rw [Finset.sum_range_succ,
          Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt,
          Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
  have hR_monic : R.Monic := by
    cases m with
    | zero => simp [R]
    | succ m' =>
        have hlt := (hlt_deg (m' + 1)).resolve_right (Nat.succ_ne_zero m')
        dsimp only [R]; rw [Finset.sum_range_succ]
        exact ((Polynomial.monic_X_add_C (1 : ℂ)).pow (m' + 1)).add_of_right
          (Polynomial.degree_lt_degree hlt)
  have heval_R (z : ℂ) : R.eval z = ∑ k ∈ Finset.range (m + 1), (z + 1) ^ k := by
    dsimp only [R]; rw [← Polynomial.coe_evalRingHom, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by simp
  have hR_roots_neg : ∀ r ∈ R.roots, r.re < 0 := fun r hr ↦ by
    have hroot : R.eval r = 0 := Polynomial.isRoot_of_mem_roots hr
    have hr_ne : r ≠ 0 := fun h0 ↦ by
      rw [h0, heval_R] at hroot
      simp only [zero_add, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_one] at hroot
      exact absurd (by exact_mod_cast hroot : m + 1 = 0) (Nat.succ_ne_zero m)
    have hgeom : r * R.eval r = (r + 1) ^ (m + 1) - 1 := by
      rw [heval_R]; linear_combination geom_sum_mul (r + 1) (m + 1)
    rw [hroot, mul_zero] at hgeom
    have hnorm1 : ‖r + 1‖ = 1 :=
      (pow_eq_one_iff_of_nonneg (norm_nonneg (r + 1)) (Nat.succ_ne_zero m)).mp
        (by rw [← norm_pow, sub_eq_zero.mp hgeom.symm, norm_one])
    have hnsq : (r.re + 1) ^ 2 + r.im ^ 2 = 1 := by
      have h := Complex.normSq_eq_norm_sq (r + 1); rw [hnorm1, one_pow, Complex.normSq_apply] at h
      simp at h; linarith
    by_contra hge; push Not at hge
    have hre0 : r.re = 0 := by nlinarith [sq_nonneg r.im]
    have him0 : r.im = 0 := by nlinarith [hre0]
    exact hr_ne (Complex.ext (by simpa using hre0) (by simpa using him0))
  have hR_card : R.roots.card = m :=
    (Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits R)).trans hR_deg
  have hpow_ae : ∀ k : ℕ, ((halfPlaneInvOneAdd ^ k : LinfR) : ℝ → ℂ) =ᵐ[volume]
      fun y : ℝ ↦ (1 / (1 + Complex.I * (y : ℂ))) ^ k := fun k ↦ by
    induction k with
    | zero => exact (Lp.coeFn_one (E := ℂ) (μ := volume)).mono fun _ h ↦ by simp [h]
    | succ k ih =>
        filter_upwards [Lp.coeFn_mul (halfPlaneInvOneAdd ^ k) halfPlaneInvOneAdd, ih,
          ae_halfPlaneInvOneAdd] with y hm hk h1
        rw [pow_succ, hm, Pi.mul_apply, hk, h1, pow_succ]
  have hsum_ae : ∀ N : ℕ, ((∑ k ∈ Finset.range N, halfPlaneInvOneAdd ^ k : LinfR) : ℝ →
    ℂ) =ᵐ[volume]
      fun y : ℝ ↦ ∑ k ∈ Finset.range N, (1 / (1 + Complex.I * (y : ℂ))) ^ k := fun N ↦ by
    induction N with
    | zero => exact (Lp.coeFn_zero ℂ ∞ volume).mono fun _ _ ↦ by simp
    | succ N ih =>
        rw [Finset.sum_range_succ]
        filter_upwards [Lp.coeFn_add (∑ k ∈ Finset.range N, halfPlaneInvOneAdd ^ k)
          (halfPlaneInvOneAdd ^ N), ih, hpow_ae N] with y ha hih hk
        rw [ha, Pi.add_apply, hih, hk, Finset.sum_range_succ]
  have hprod_ae : ∀ S : Multiset ℂ, ((S.map halfPlaneLinearFactor).prod : ℝ → ℂ) =ᵐ[volume]
      fun y : ℝ ↦ (S.map fun r ↦ Complex.I * (y : ℂ) - r).prod / (1 +
        Complex.I * (y : ℂ)) ^ S.card :=
    fun S ↦ by
      induction S using Multiset.induction with
      | empty => exact (Lp.coeFn_one (E := ℂ) (μ := volume)).mono fun _ h ↦ by simp [h]
      | cons r S ih =>
          rw [Multiset.map_cons, Multiset.prod_cons]
          filter_upwards [Lp.coeFn_mul (halfPlaneLinearFactor r) (S.map halfPlaneLinearFactor).prod,
            ae_halfPlaneLinearFactor r, ih] with y hm hr hih
          rw [hm, Pi.mul_apply, hr, hih, Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons,
            pow_succ]
          field_simp [one_add_I_mul_ne_zero y]
  have hfac_eq : ex411FTilde m = (R.roots.map halfPlaneLinearFactor).prod := Lp.ext <| by
    filter_upwards [hsum_ae (m + 1), hprod_ae R.roots] with y hsum hprod
    rw [ex411FTilde_def, hsum, hprod, hR_card]
    have hR_ev : R.eval (Complex.I * (y : ℂ)) =
      (R.roots.map fun r ↦ Complex.I * (y : ℂ) - r).prod := by
      have hf := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
        (Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits R))
      rw [hR_monic.leadingCoeff, map_one, one_mul] at hf
      simpa [Polynomial.eval_multiset_prod, Multiset.map_map] using
        (congrArg (Polynomial.eval (Complex.I * (y : ℂ))) hf).symm
    rw [← hR_ev, heval_R, eq_div_iff (pow_ne_zero m (one_add_I_mul_ne_zero y)), Finset.sum_mul,
      ← Finset.sum_range_reflect (fun k ↦ (1 / (1 + Complex.I * (y : ℂ))) ^ k *
        (1 + Complex.I * (y : ℂ)) ^ m) (m + 1)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Nat.add_sub_cancel, one_div_pow, one_div_mul_eq_div,
      div_eq_iff (pow_ne_zero _ (one_add_I_mul_ne_zero y)), add_comm (Complex.I * (y : ℂ)) 1,
      ← pow_add, Nat.add_sub_cancel' hk_le]
  rw [hfac_eq]; exact exists_inv_multiset_prod_linearFactor hR_roots_neg

/-- **Sharp Example 4.12(1)**:
$\mathcal{L}([f_m]_s) = N(F_m) = \widetilde{F}_m K_{\frac{1-s}{1+s} e^{-\delta s}}$. -/
theorem map_halfLineLaplace_cyclicShiftSubspace_ex411f (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    (cyclicShiftSubspace (ex411f δ m)).map halfLineLaplace.toLinearMap =
        halfPlaneSpanN δ (ex411F m) ∧
      halfPlaneSpanN δ (ex411F m) =
        (halfPlaneModelSpace (halfPlaneCayleyInner * halfPlaneExpInner δ)).map
          (halfPlaneToeplitz (ex411FTilde m)).toLinearMap := by
  have h := map_laplace_cyclicShift_of_eq_exp_mul_hpt hδ
    (ex411FTilde_mem_halfPlaneMultiplierAlgebra m) (exists_inv_ex411FTilde m)
    (by rw [halfLineLaplace_ex411f hδ.le m, ex411F_eq_halfPlaneToeplitz_ex411FTilde])
  rwa [← ex411F_eq_halfPlaneToeplitz_ex411FTilde] at h

/-- Bounded multiplier $F_m(s) = \sum_{k=0}^m (1 + s)^{-(k+1)} = (1 + s)^{-1} \widetilde{F}_m(s)$
in $H^\infty(\mathbb{C}_+)$ of Ex. 4.12(1). -/
def ex411FLinf (m : ℕ) : Lp ℂ ∞ (volume : Measure ℝ) :=
  halfPlaneInvOneAdd * ex411FTilde m

/-- Definitional formula for `ex411FLinf`. -/
theorem ex411FLinf_def (m : ℕ) :
    ex411FLinf m = halfPlaneInvOneAdd * ex411FTilde m := by rfl

/-- `ex411FLinf m` belongs to `Hardy.halfPlaneMultiplierAlgebra`. -/
theorem ex411FLinf_mem_halfPlaneMultiplierAlgebra (m : ℕ) :
    ex411FLinf m ∈ halfPlaneMultiplierAlgebra :=
  mul_mem halfPlaneInvOneAdd_mem_halfPlaneMultiplierAlgebra
    (ex411FTilde_mem_halfPlaneMultiplierAlgebra m)

private lemma halfPlaneToeplitz_invOneAdd_ne_rationalPower_zero (g : HalfPlaneHardy)
    (hge : halfPlaneToeplitz halfPlaneInvOneAdd g = halfPlaneRationalPower 0) : False := by
  have hgae : ((g : L2R) : ℝ → ℂ) =ᵐ[volume] fun _ ↦ (1 : ℂ) := by
    have hmul : ((halfPlaneToeplitz halfPlaneInvOneAdd g : HalfPlaneHardy) : L2R) =ᵐ[volume]
        fun y ↦ halfPlaneInvOneAdd y * (g : L2R) y := by
      rw [coe_halfPlaneToeplitz_of_mem halfPlaneInvOneAdd_mem_halfPlaneMultiplierAlgebra]
      exact (Lp.multiplicationOperator_ae _ _).mono fun _ ht ↦ ht.trans (smul_eq_mul _ _)
    filter_upwards [hmul, ae_halfPlaneInvOneAdd, ae_halfPlaneRationalPower 0] with y hm hf hr
    have hpt := congrFun (congrArg (fun x : HalfPlaneHardy ↦ ((x : L2R) : ℝ → ℂ)) hge) y
    rw [hm, hf, hr, zero_add, pow_one] at hpt
    exact mul_left_cancel₀ (div_ne_zero one_ne_zero (one_add_I_mul_ne_zero y)) (by simpa using hpt)
  exact not_integrable_const_one
    (((Lp.memLp (g : L2R)).integrable_norm_pow two_ne_zero).congr
      (hgae.mono fun _ hy ↦ by simp [hy]))

/-- **Disproof witness for Example 4.12(1)**: for every $m \in \mathbb{N}_0$ (in particular all
$m \ge 1$), `ex411FLinf m` ($F_m$) is not a unit in $L^\infty(\mathbb{R})$. -/
theorem not_isUnit_ex411FLinf (m : ℕ) : ¬ IsUnit (ex411FLinf m) :=
  not_isUnit_of_small_on_Ioo fun ε hε ↦ by
    let C : ℝ := ‖ex411FTilde m‖ + 1
    have hC_pos : 0 < C := by positivity
    refine ⟨C * ε⁻¹ + 1, C * ε⁻¹ + 2, by linarith, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae (Lp.coeFn_mul halfPlaneInvOneAdd (ex411FTilde m)),
      ae_restrict_of_ae ae_halfPlaneInvOneAdd,
      ae_restrict_of_ae (ae_norm_le_norm_LinfR (ex411FTilde m))] with y hy hm hf hnt
    rw [ex411FLinf_def, hm, Pi.mul_apply, norm_mul, hf, norm_div, norm_one]
    have hden : C * ε⁻¹ < ‖(1 : ℂ) + Complex.I * (y : ℂ)‖ := by
      have hy1 : C * ε⁻¹ < y := by linarith [hy.1]
      have hsq : (C * ε⁻¹) ^ 2 < ‖(1 : ℂ) + Complex.I * (y : ℂ)‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        have hpos : 0 < C * ε⁻¹ := by positivity
        have hy_pos : 0 < y := lt_trans hpos hy1
        have h1 : (1 : ℝ) + (Complex.I * (y : ℂ)).re = 1 := by simp
        have h2 : (0 : ℝ) + (Complex.I * (y : ℂ)).im = y := by simp
        simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im]
        rw [h1, h2]
        nlinarith [sq_lt_sq' (by linarith) hy1]
      nlinarith [norm_nonneg ((1 : ℂ) + Complex.I * (y : ℂ)), mul_pos hC_pos (inv_pos.mpr hε)]
    have hden_pos : 0 < ‖(1 : ℂ) + Complex.I * (y : ℂ)‖ := lt_trans (by positivity) hden
    have hinv_lt : 1 / ‖(1 : ℂ) + Complex.I * (y : ℂ)‖ < ε / C := by
      rw [div_lt_div_iff₀ hden_pos hC_pos, one_mul, mul_comm ε]
      calc C = C * ε⁻¹ * ε := by field_simp [hε.ne']
        _ < ‖(1 : ℂ) + Complex.I * (y : ℂ)‖ * ε := mul_lt_mul_of_pos_right hden hε
    have hle_C : ‖(ex411FTilde m : ℝ → ℂ) y‖ ≤ C := hnt.trans (by simp [C])
    calc (1 / ‖(1 : ℂ) + Complex.I * (y : ℂ)‖) * ‖(ex411FTilde m : ℝ → ℂ) y‖
        ≤ (1 / ‖(1 : ℂ) + Complex.I * (y : ℂ)‖) * C :=
          mul_le_mul_of_nonneg_left hle_C (by positivity)
      _ < (ε / C) * C := mul_lt_mul_of_pos_right hinv_lt hC_pos
      _ = ε := div_mul_cancel₀ ε hC_pos.ne'

/-- **Disproof witness for Example 4.12(1)** ($m = 0$):
`halfPlaneInvOneAdd` ($F_0$) is not a unit in $L^\infty(\mathbb{R})$. -/
theorem not_isUnit_halfPlaneInvOneAdd : ¬ IsUnit halfPlaneInvOneAdd := by
  simpa [ex411FLinf_def, ex411FTilde_def] using not_isUnit_ex411FLinf 0

/-- **Disproof witness for Example 4.12(1)**: for every $m \in \mathbb{N}_0$ (in particular all
$m \ge 1$) and $\delta > 0$,
$F_m K_{\frac{1-s}{1+s} e^{-\delta s}} \neq N(F_m)$. -/
theorem ex411FLinf_map_ne_halfPlaneSpanN (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    (halfPlaneModelSpace (halfPlaneCayleyInner * halfPlaneExpInner δ)).map
      (halfPlaneToeplitz (ex411FLinf m)).toLinearMap ≠ halfPlaneSpanN δ (ex411F m) := by
  intro heq
  have hr0_mem : halfPlaneRationalPower 0 ∈
      halfPlaneModelSpace (halfPlaneCayleyInner * halfPlaneExpInner δ) := by
    have h0 := (map_halfLineLaplace_cyclicShiftSubspace_ex411f 0 hδ).2
    have hFT0 : ex411FTilde 0 = 1 := by simp [ex411FTilde_def]
    have hF0 : ex411F 0 = halfPlaneRationalPower 0 := by simp [ex411F_def]
    rw [hFT0, halfPlaneToeplitz_one, ContinuousLinearMap.coe_id, Submodule.map_id, hF0] at h0
    rw [← h0]
    exact self_mem_halfPlaneSpanN hδ.le (halfPlaneRationalPower 0)
  have hr_mem : halfPlaneToeplitz (ex411FTilde m) (halfPlaneRationalPower 0) ∈
      halfPlaneSpanN δ (ex411F m) := by
    rw [(map_halfLineLaplace_cyclicShiftSubspace_ex411f m hδ).2]
    exact ⟨halfPlaneRationalPower 0, hr0_mem, rfl⟩
  rw [← heq] at hr_mem
  rcases hr_mem with ⟨g, _, hge⟩
  rw [ContinuousLinearMap.coe_coe] at hge
  obtain ⟨G_inv, _, hG_mul⟩ := exists_inv_ex411FTilde m
  have hinv_eq : G_inv * ex411FTilde m = 1 := by rw [mul_comm, hG_mul]
  have happ := congrArg (halfPlaneToeplitz G_inv) hge
  rw [← hpt_mul (ex411FLinf_mem_halfPlaneMultiplierAlgebra m),
    ← hpt_mul (ex411FTilde_mem_halfPlaneMultiplierAlgebra m), hinv_eq,
    halfPlaneToeplitz_one, ContinuousLinearMap.id_apply, ex411FLinf_def,
    mul_comm halfPlaneInvOneAdd (ex411FTilde m), ← mul_assoc, hinv_eq, one_mul] at happ
  exact halfPlaneToeplitz_invOneAdd_ne_rationalPower_zero g happ

/-- **Disproof witness for Example 4.12(1)** ($m = 0$): for $\delta > 0$,
$F_0 K_{\frac{1-s}{1+s} e^{-\delta s}} \neq N(F_0)$. -/
theorem ex411F_zero_map_ne_halfPlaneSpanN {δ : ℝ} (hδ : 0 < δ) :
    (halfPlaneModelSpace (halfPlaneCayleyInner * halfPlaneExpInner δ)).map
      (halfPlaneToeplitz halfPlaneInvOneAdd).toLinearMap ≠ halfPlaneSpanN δ (ex411F 0) := by
  simpa [ex411FLinf_def, ex411FTilde_def] using ex411FLinf_map_ne_halfPlaneSpanN 0 hδ

/-- Half-line generator $g_m(\zeta) = \sum_{k=0}^m e_{\delta_k}(\zeta) \in L^2(0, \infty)$
of Ex. 4.12(2). -/
def ex411g {m : ℕ} (δ : Fin (m + 1) → ℝ) : HalfLineL2 := ∑ k : Fin (m + 1), halfLineTruncExp (δ k)

/-- Definitional formula for `ex411g`. -/
theorem ex411g_def {m : ℕ} (δ : Fin (m + 1) → ℝ) :
    ex411g δ = ∑ k : Fin (m + 1), halfLineTruncExp (δ k) := by rfl

/-- Bounded exponential sum
$H_m(s) = \sum_{k=0}^m e^{-(\delta_k - \delta_0)} e^{-(\delta_k - \delta_0) s}$. -/
def ex411H {m : ℕ} (δ : Fin (m + 1) → ℝ) : Lp ℂ ∞ (volume : Measure ℝ) :=
  ∑ k : Fin (m + 1), ((Real.exp (-(δ k - δ 0)) : ℝ) : ℂ) • halfPlaneExpInner (δ k - δ 0)

/-- Definitional formula for `ex411H`. -/
theorem ex411H_def {m : ℕ} (δ : Fin (m + 1) → ℝ) :
    ex411H δ = ∑ k : Fin (m + 1),
      ((Real.exp (-(δ k - δ 0)) : ℝ) : ℂ) • halfPlaneExpInner (δ k - δ 0) := by rfl

/-- When $\delta_0 \le \delta_k$ for all $k$, `ex411H δ` belongs to
`Hardy.halfPlaneMultiplierAlgebra`. -/
theorem ex411H_mem_halfPlaneMultiplierAlgebra {m : ℕ} {δ : Fin (m + 1) → ℝ}
    (hδ : ∀ k : Fin (m + 1), δ 0 ≤ δ k) : ex411H δ ∈ halfPlaneMultiplierAlgebra :=
  Subalgebra.sum_mem _ fun k _ ↦ Subalgebra.smul_mem _
    (((isHalfPlaneInnerMultiplier_def _).mp
      (isHalfPlaneInnerMultiplier_halfPlaneExpInner (sub_nonneg.mpr (hδ k)))).1) _

/-- Laplace transform of `ex411g δ`:
$\mathcal{L}(g_m) = e^{-\delta_0} M(\delta_0) T_{H_m}((1 + s)^{-1})$. -/
theorem halfLineLaplace_ex411g {m : ℕ} {δ : Fin (m + 1) → ℝ}
    (hδ0 : 0 ≤ δ 0) (hδ : ∀ k : Fin (m + 1), δ 0 ≤ δ k) :
    halfLineLaplace (ex411g δ) =
      Real.exp (-(δ 0)) •
        halfPlaneMul ⟨δ 0, hδ0⟩ (halfPlaneToeplitz (ex411H δ) (halfPlaneRationalPower 0)) := by
  let d₀ : ℝ≥0 := ⟨δ 0, hδ0⟩
  change halfLineLaplace (ex411g δ) =
    Real.exp (-(δ 0)) • halfPlaneMul d₀ (halfPlaneToeplitz (ex411H δ) (halfPlaneRationalPower 0))
  rw [ex411g_def, ex411H_def, map_sum, hpt_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hdk : 0 ≤ δ k := hδ0.trans (hδ k)
  let dk : ℝ≥0 := ⟨δ k, hdk⟩
  have hexp_eq : (d₀ : ℝ) + (δ k - δ 0) = δ k := by change δ 0 + (δ k - δ 0) = δ k; ring
  have hmul_k : halfPlaneToeplitz (halfPlaneExpInner (δ k)) (halfPlaneRationalPower 0) =
      halfPlaneMul dk (halfPlaneRationalPower 0) := by rw [halfPlaneMul_def]; rfl
  rw [halfLineLaplace_halfLineTruncExp hdk, hpt_smul, map_smul, halfPlaneMul_def,
    ← hpt_mul (((isHalfPlaneInnerMultiplier_def _).mp
      (isHalfPlaneInnerMultiplier_halfPlaneExpInner (sub_nonneg.mpr (hδ k)))).1),
    ← halfPlaneExpInner_add, hexp_eq, hmul_k]
  change Real.exp (-(δ k)) • halfPlaneMul dk (halfPlaneRationalPower 0) = _
  let v : HalfPlaneHardy := halfPlaneMul dk (halfPlaneRationalPower 0)
  let c : ℂ := ((Real.exp (-(δ k - δ 0)) : ℝ) : ℂ)
  change Real.exp (-(δ k)) • v = Real.exp (-(δ 0)) • (c • v)
  apply Subtype.ext; apply Lp.ext
  filter_upwards [Lp.coeFn_smul (Real.exp (-(δ k))) (v : L2R),
    Lp.coeFn_smul (Real.exp (-(δ 0))) ((c • v : HalfPlaneHardy) : L2R),
    Lp.coeFn_smul c (v : L2R)] with y h3 h1 h2
  change (Real.exp (-(δ k)) • (v : L2R)) y =
    (Real.exp (-(δ 0)) • ((c • v : HalfPlaneHardy) : L2R)) y
  rw [h3, Pi.smul_apply, h1, Pi.smul_apply]
  change Real.exp (-(δ k)) • (v : L2R) y = Real.exp (-(δ 0)) • (c • (v : L2R)) y
  rw [h2, Pi.smul_apply, Complex.real_smul, Complex.real_smul, smul_eq_mul, ← mul_assoc,
    ← Complex.ofReal_mul, ← Real.exp_add]
  congr 3; ring

/-- **Sharp Example 4.12(2)** whenever `ex411H δ` is invertible in
`Hardy.halfPlaneMultiplierAlgebra`. -/
theorem map_halfLineLaplace_cyclicShiftSubspace_ex411g_of_isUnit_alg
    {m : ℕ} {δ : Fin (m + 1) → ℝ} (hδ0 : 0 < δ 0) (hδ : ∀ k : Fin (m + 1), δ 0 ≤ δ k)
    (hinv : ∃ H_inv ∈ halfPlaneMultiplierAlgebra, ex411H δ * H_inv = 1) :
    (cyclicShiftSubspace (ex411g δ)).map halfLineLaplace.toLinearMap =
        halfPlaneSpanN (δ 0) (halfPlaneToeplitz (ex411H δ) (halfPlaneRationalPower 0)) ∧
      halfPlaneSpanN (δ 0) (halfPlaneToeplitz (ex411H δ) (halfPlaneRationalPower 0)) =
        (halfPlaneModelSpace (halfPlaneCayleyInner * halfPlaneExpInner (δ 0))).map
          (halfPlaneToeplitz (ex411H δ)).toLinearMap :=
  map_laplace_cyclicShift_of_eq_exp_mul_hpt hδ0
    (ex411H_mem_halfPlaneMultiplierAlgebra hδ) hinv (halfLineLaplace_ex411g hδ0.le hδ)

/-- Sufficient condition for invertibility of `ex411H δ` in `Hardy.halfPlaneMultiplierAlgebra`. -/
theorem exists_inv_ex411H_of_sum_exp_lt_one {m : ℕ} {δ : Fin (m + 1) → ℝ}
    (hδ : ∀ k : Fin (m + 1), δ 0 ≤ δ k)
    (hsum : ∑ k ∈ Finset.univ.erase 0, Real.exp (-(δ k - δ 0)) < 1) :
    ∃ H_inv ∈ halfPlaneMultiplierAlgebra, ex411H δ * H_inv = 1 := by
  let w : LinfR := ∑ k ∈ Finset.univ.erase 0,
    ((Real.exp (-(δ k - δ 0)) : ℝ) : ℂ) • halfPlaneExpInner (δ k - δ 0)
  have hH_eq : ex411H δ = 1 + w := by
    rw [ex411H_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (m + 1)))]
    simp [w, halfPlaneExpInner_zero]
  have hw_mem : w ∈ halfPlaneMultiplierAlgebra := Subalgebra.sum_mem _ fun k _ ↦
    Subalgebra.smul_mem _ (((isHalfPlaneInnerMultiplier_def _).mp
      (isHalfPlaneInnerMultiplier_halfPlaneExpInner (sub_nonneg.mpr (hδ k)))).1) _
  have hw_norm : ‖w‖ < 1 :=
    lt_of_le_of_lt ((norm_sum_le _ _).trans <| Finset.sum_le_sum fun k _ ↦ by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_right (Real.exp_pos _).le
      (norm_le_one_of_isHalfPlaneInner
        (isHalfPlaneInnerMultiplier_halfPlaneExpInner (sub_nonneg.mpr (hδ k))))) hsum
  rw [hH_eq]; exact exists_inv_one_add_of_norm_lt_one hw_mem hw_norm

/-- Unconditional two-term case of Example 4.12(2) for $0 < \delta_0 < \delta_1$. -/
theorem map_halfLineLaplace_cyclicShiftSubspace_ex411g_two_terms
    {δ : Fin 2 → ℝ} (hδ0 : 0 < δ 0) (hδ01 : δ 0 < δ 1) :
    (cyclicShiftSubspace (ex411g δ)).map halfLineLaplace.toLinearMap =
        halfPlaneSpanN (δ 0) (halfPlaneToeplitz (ex411H δ) (halfPlaneRationalPower 0)) ∧
      halfPlaneSpanN (δ 0) (halfPlaneToeplitz (ex411H δ) (halfPlaneRationalPower 0)) =
        (halfPlaneModelSpace (halfPlaneCayleyInner * halfPlaneExpInner (δ 0))).map
          (halfPlaneToeplitz (ex411H δ)).toLinearMap := by
  have hle : ∀ k : Fin 2, δ 0 ≤ δ k := fun k ↦ by fin_cases k <;> [exact le_rfl; exact hδ01.le]
  have hsum : ∑ k ∈ Finset.univ.erase (0 : Fin 2), Real.exp (-(δ k - δ 0)) < 1 := by
    rw [show Finset.univ.erase (0 : Fin 2) = {1} by decide, Finset.sum_singleton]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  exact map_halfLineLaplace_cyclicShiftSubspace_ex411g_of_isUnit_alg hδ0 hle
    (exists_inv_ex411H_of_sum_exp_lt_one hle hsum)

/-- **Disproof counterexample for Example 4.12(2)**: there exists
$0 < \delta_0 < \delta_1 < \delta_2$ for which `ex411H δ` is not invertible in
$L^\infty(\mathbb{R})$ (nor in $H^\infty(\mathbb{C}_+)$). -/
theorem exists_strictMono_three_terms_not_isUnit_ex411H :
    ∃ δ : Fin 3 → ℝ, 0 < δ 0 ∧ StrictMono δ ∧ ¬ IsUnit (ex411H δ) ∧
      ¬ ∃ H_inv ∈ halfPlaneMultiplierAlgebra, ex411H δ * H_inv = 1 := by
  have h1_mem : (1 : ℝ) ∈ Icc ((fun r : ℝ ↦ r + r ^ 3) 0) ((fun r : ℝ ↦ r + r ^ 3) 1) := by
    norm_num
  obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc (f := fun r : ℝ ↦ r + r ^ 3) zero_le_one
    (continuous_id.add (continuous_pow 3)).continuousOn h1_mem
  have hr_pos : 0 < r := lt_of_le_of_ne hr_mem.1 fun h0 ↦ by rw [← h0] at hr_eq; norm_num at hr_eq
  have hr_lt : r < 1 := lt_of_le_of_ne hr_mem.2 fun h1 ↦ by rw [h1] at hr_eq; norm_num at hr_eq
  let a : ℝ := -Real.log r; have ha_pos : 0 < a := neg_pos.mpr (Real.log_neg hr_pos hr_lt)
  have hexp_a : Real.exp (-a) = r := by dsimp only [a]; rw [neg_neg, Real.exp_log hr_pos]
  have hexp_3a : Real.exp (-(3 * a)) = r ^ 3 := by
    rw [show -(3 * a) = ((3 : ℕ) : ℝ) * (-a) by push_cast; ring, Real.exp_nat_mul, hexp_a]
  let δ : Fin 3 → ℝ := ![1, 1 + a, 1 + 3 * a]
  have hnot_unit : ¬ IsUnit (ex411H δ) := by
    let φ : ℝ → ℂ := fun y ↦ 1 + (r : ℂ) * Complex.exp (-Complex.I * (a : ℂ) * (y : ℂ)) +
      ((r ^ 3 : ℝ) : ℂ) * Complex.exp (-Complex.I * ((3 * a : ℝ) : ℂ) * (y : ℂ))
    have hφ_ae : (ex411H δ : ℝ → ℂ) =ᵐ[volume] φ := by
      have hH_sum : ex411H δ = 1 + ((r : ℝ) : ℂ) • halfPlaneExpInner a +
          ((r ^ 3 : ℝ) : ℂ) • halfPlaneExpInner (3 * a) := by
        rw [ex411H_def, Fin.sum_univ_three]; simp [δ, halfPlaneExpInner_zero, hexp_a, hexp_3a]
      rw [hH_sum]
      filter_upwards [Lp.coeFn_add (1 + ((r : ℝ) : ℂ) • halfPlaneExpInner a)
          (((r ^ 3 : ℝ) : ℂ) • halfPlaneExpInner (3 * a)),
        Lp.coeFn_add (1 : LinfR) (((r : ℝ) : ℂ) • halfPlaneExpInner a),
        Lp.coeFn_one (E := ℂ) (μ := volume), Lp.coeFn_smul ((r : ℝ) : ℂ) (halfPlaneExpInner a),
        Lp.coeFn_smul ((r ^ 3 : ℝ) : ℂ) (halfPlaneExpInner (3 * a)),
        ae_halfPlaneExpInner a, ae_halfPlaneExpInner (3 * a)] with y ha1 ha2 h1 hs1 hs2 he1 he2
      rw [ha1, Pi.add_apply, ha2, Pi.add_apply, h1, Pi.one_apply, hs1, Pi.smul_apply, hs2,
        Pi.smul_apply, he1, he2, smul_eq_mul, smul_eq_mul]
    let y₀ : ℝ := Real.pi / a
    have hφ_y0 : φ y₀ = 0 := by
      have h1 : -Complex.I * (a : ℂ) * (y₀ : ℂ) = -((Real.pi : ℂ) * Complex.I) := by
        dsimp only [y₀]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr ha_pos.ne']
      have h3 : -Complex.I * ((3 * a : ℝ) : ℂ) * (y₀ : ℂ) =
          -((Real.pi : ℂ) * Complex.I) + (-(2 * Real.pi : ℂ) * Complex.I) := by
        dsimp only [y₀]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr ha_pos.ne']; ring
      have he1 : Complex.exp (-((Real.pi : ℂ) * Complex.I)) = -1 := by
        rw [Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
      have he3 : Complex.exp (-((Real.pi : ℂ) * Complex.I) + (-(2 * Real.pi : ℂ) * Complex.I)) =
        -1 := by
        rw [Complex.exp_add, he1, show -(2 * (Real.pi : ℂ)) * Complex.I =
          -(2 * (Real.pi : ℂ) * Complex.I) by ring, Complex.exp_neg,
          Complex.exp_two_pi_mul_I, inv_one, mul_one]
      dsimp only [φ]; rw [h1, h3, he1, he3]
      have hcast : (r : ℂ) + ((r ^ 3 : ℝ) : ℂ) = 1 := by exact_mod_cast hr_eq
      linear_combination -hcast
    refine not_isUnit_of_small_on_Ioo fun ε hε ↦ ?_
    obtain ⟨ρ, hρ_pos, hρ⟩ :=
      Metric.continuousAt_iff.mp ((by dsimp only [φ]; fun_prop : Continuous φ).continuousAt (x :=
        y₀)) ε hε
    refine ⟨y₀ - ρ, y₀ + ρ, by linarith, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hφ_ae] with y hy hφy
    rw [hφy]; simpa [hφ_y0, dist_eq_norm] using hρ (by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2])
  exact ⟨δ, by simp [δ], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [δ],
    hnot_unit, fun ⟨H_inv, _, hHH⟩ ↦ hnot_unit (isUnit_iff_exists_inv.mpr ⟨H_inv, hHH⟩)⟩

/-- **Disproof witness for Example 4.12(2)**: `ex411H δ` ($= 1$ for $m = 0$) is not in
$L^2(\mathbb{R})$. -/
theorem not_memLp_two_ex411H_singleton (δ : Fin 1 → ℝ) :
    ¬ MemLp (ex411H δ : ℝ → ℂ) 2 volume := fun hmem ↦
  not_integrable_const_one <| (hmem.integrable_norm_pow two_ne_zero).congr <| by
    have h1 : ex411H δ = 1 := by simp [ex411H_def, halfPlaneExpInner_zero]
    filter_upwards [h1 ▸ Lp.coeFn_one (E := ℂ) (μ := volume)] with y hy; simp [hy]

end Ex411

end Papers.arxiv_2309_08306
