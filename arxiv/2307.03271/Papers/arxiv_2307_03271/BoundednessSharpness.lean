module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. R. Mirotin, "On the spectra of
   multidimensional normal discrete Hausdorff operators", arXiv:2307.03271,
   https://arxiv.org/abs/2307.03271. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_03271.Basic

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Real.ConjExponents
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Sharpness of $N_p(c, A) < \infty$ (Lemma 1(ii))

This module formalizes Lemma 1(ii) of A. R. Mirotin, *On the spectra of multidimensional normal
discrete Hausdorff operators* (`arXiv:2307.03271`): on $L^p(\mathbb{R})$ for $1 \le p \le \infty$,
the finiteness condition $N_p(c, A) < \infty$ cannot be weakened in general. Following Mirotin
(and Jain–Jain–Stepanov), for any nonnegative sequence $c(k) \ge 0$ supported on $k \ge 1$ and
dilations $A(k) = (1/k)$, any bounded $L^p$-representation $T$ of $\mathcal{H}_{c, A}$ satisfies
$N_p(c, A) \le \|T\|$, and an explicit coefficient sequence exhibits unboundedness for every
$1 \le p \le \infty$.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2307_03271

section DilationFamilyAndRepresentation

/-- Predicate asserting that a bounded linear operator `T` on $L^p(\mathbb{R}^d)$ represents
the discrete Hausdorff series $\mathcal{H}_{c, A}$ almost everywhere on all $L^p$ functions. -/
@[expose]
def RepresentsDiscreteHausdorff {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (c : ℤ → ℂ) (A : ℤ → Matrix (Fin d) (Fin d) ℝ)
    (T : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d)))) : Prop :=
  ∀ f : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d))),
    (∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume, DiscreteHausdorffAbsConvergentAt c A f x) ∧
      (⇑(T f) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] discreteHausdorffPointwise c A f

/-- Unfolding of `RepresentsDiscreteHausdorff`. -/
theorem representsDiscreteHausdorff_def {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (c : ℤ → ℂ) (A : ℤ → Matrix (Fin d) (Fin d) ℝ)
    (T : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    RepresentsDiscreteHausdorff p c A T =
      (∀ f : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d))),
        (∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume, DiscreteHausdorffAbsConvergentAt c A f x) ∧
          (⇑(T f) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] discreteHausdorffPointwise c A f) :=
  rfl

/-- Every `discreteHausdorffOp` with `N_p(c, A) < ∞` satisfies `RepresentsDiscreteHausdorff`. -/
theorem discreteHausdorffOp_represents {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (c : ℤ → ℂ) (A : ℤ → Matrix (Fin d) (Fin d) ℝ)
    (hc : HasFiniteHausdorffNorm p c A) (hA : ∀ k : ℤ, (A k).det ≠ 0) :
    RepresentsDiscreteHausdorff p c A (discreteHausdorffOp p c A hc hA) := fun f ↦
  ⟨discreteHausdorffOp_ae_absConvergent p c A hc hA f,
    coeFn_discreteHausdorffOp_ae p c A hc hA f⟩

/-- One-dimensional dilation matrix family `A(k) = (1/k) I_1` for `k ≥ 1` and `I_1` for `k ≤ 0`
used in the proof of Lemma 1(ii). -/
@[expose]
noncomputable def dilationMatrix1D (k : ℤ) : Matrix (Fin 1) (Fin 1) ℝ :=
  if 0 < k then ((k : ℝ)⁻¹ : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) else 1

/-- Every matrix in `dilationMatrix1D` is invertible. -/
theorem det_dilationMatrix1D_ne_zero (k : ℤ) : (dilationMatrix1D k).det ≠ 0 := by
  by_cases hk : 0 < k
  · have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk.ne'
    simp [dilationMatrix1D, hk, hkR]
  · simp [dilationMatrix1D, hk]

/-- Determinant formula `(dilationMatrix1D (k + 1)).det = ((k : ℝ) + 1)⁻¹` for `k : ℕ`. -/
theorem det_dilationMatrix1D_succ (k : ℕ) :
    (dilationMatrix1D ((k : ℤ) + 1)).det = ((k : ℝ) + 1)⁻¹ := by
  have hk : (0 : ℤ) < (k : ℤ) + 1 := by omega
  simp [dilationMatrix1D, hk]

private noncomputable def eucl1EquivReal : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ where
  toFun x := x 0
  invFun r := WithLp.toLp 2 (fun _ ↦ r)
  left_inv x := by
    ext i
    fin_cases i
    rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    change ‖x 0‖ = ‖x‖
    rw [EuclideanSpace.norm_eq]
    simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

private lemma measurePreserving_eucl1EquivReal :
    MeasurePreserving eucl1EquivReal (volume : Measure (EuclideanSpace ℝ (Fin 1)))
      (volume : Measure ℝ) :=
  eucl1EquivReal.measurePreserving

private lemma measurePreserving_eucl1EquivReal_symm :
    MeasurePreserving eucl1EquivReal.symm (volume : Measure ℝ)
      (volume : Measure (EuclideanSpace ℝ (Fin 1))) :=
  eucl1EquivReal.symm.measurePreserving

private lemma eucl1EquivReal_toEuclideanLin_dilation (k : ℕ) (x : EuclideanSpace ℝ (Fin 1)) :
    eucl1EquivReal (Matrix.toEuclideanLin (dilationMatrix1D ((k : ℤ) + 1)) x) =
      ((k : ℝ) + 1)⁻¹ * eucl1EquivReal x := by
  have hk : (0 : ℤ) < (k : ℤ) + 1 := by omega
  have hm : dilationMatrix1D ((k : ℤ) + 1) =
      ((k : ℝ) + 1)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    simp [dilationMatrix1D, hk]
  rw [hm, map_smul, Matrix.toLpLin_one]
  rfl

private lemma eucl1EquivReal_toEuclideanLin_dilation_div (k : ℕ) (x : EuclideanSpace ℝ (Fin 1)) :
    eucl1EquivReal (Matrix.toEuclideanLin (dilationMatrix1D ((k : ℤ) + 1)) x) =
      eucl1EquivReal x / ((k : ℝ) + 1) := by
  rw [eucl1EquivReal_toEuclideanLin_dilation, div_eq_mul_inv, mul_comm]

private noncomputable def liftToEucl1Lp (p : ℝ≥0∞) {g : ℝ → ℂ}
    (hg : MemLp g p (volume : Measure ℝ)) :
    Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin 1))) :=
  (hg.comp_measurePreserving measurePreserving_eucl1EquivReal).toLp (g ∘ eucl1EquivReal)

private lemma norm_liftToEucl1Lp (p : ℝ≥0∞) {g : ℝ → ℂ}
    (hg : MemLp g p (volume : Measure ℝ)) :
    ‖liftToEucl1Lp p hg‖ = (eLpNorm g p (volume : Measure ℝ)).toReal := by
  rw [liftToEucl1Lp, Lp.norm_toLp,
    eLpNorm_comp_measurePreserving hg.aestronglyMeasurable measurePreserving_eucl1EquivReal]

private lemma coeFn_liftToEucl1Lp (p : ℝ≥0∞) {g : ℝ → ℂ}
    (hg : MemLp g p (volume : Measure ℝ)) :
    (⇑(liftToEucl1Lp p hg) : EuclideanSpace ℝ (Fin 1) → ℂ) =ᵐ[volume] g ∘ eucl1EquivReal :=
  (hg.comp_measurePreserving measurePreserving_eucl1EquivReal).coeFn_toLp

end DilationFamilyAndRepresentation

section HolderLowerBound

private lemma integral_Ioo_inv_eq_two_mul_log {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ∫ x : ℝ in Set.Ioo t t⁻¹, x⁻¹ = 2 * Real.log t⁻¹ := by
  have ht_lt_inv : t < t⁻¹ := by
    rw [inv_eq_one_div, lt_div_iff₀ ht0]
    nlinarith
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le ht_lt_inv.le,
    integral_inv_of_pos ht0 (inv_pos.mpr ht0), div_eq_mul_inv, ← sq,
    Real.log_pow, Nat.cast_ofNat]

private lemma ae_eq_comp_eucl1 {p : ℝ≥0∞} {g : ℝ → ℂ}
    (hg : MemLp g p (volume : Measure ℝ))
    (A : ℤ → Matrix (Fin 1) (Fin 1) ℝ) (hA : ∀ k : ℤ, (A k).det ≠ 0) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin 1) ∂volume, ∀ k : ℤ,
      ((liftToEucl1Lp p hg) (Matrix.toEuclideanLin (A k) x)) =
        g (eucl1EquivReal (Matrix.toEuclideanLin (A k) x)) := by
  rw [ae_all_iff]
  intro k
  have hdet : LinearMap.det (Matrix.toEuclideanLin (A k)) ≠ 0 := by
    simpa [LinearMap.det_toLpLin] using hA k
  have hmap : Measure.map (Matrix.toEuclideanLin (A k))
      (volume : Measure (EuclideanSpace ℝ (Fin 1))) =
      ENNReal.ofReal |((A k).det)⁻¹| • (volume : Measure (EuclideanSpace ℝ (Fin 1))) := by
    simpa [LinearMap.det_toLpLin] using
      Measure.map_linearMap_addHaar_eq_smul_addHaar
        (volume : Measure (EuclideanSpace ℝ (Fin 1))) hdet
  have hqmp : QuasiMeasurePreserving (Matrix.toEuclideanLin (A k)) volume volume :=
    ⟨(Matrix.toEuclideanLin (A k)).continuous_of_finiteDimensional.measurable.aemeasurable,
      by rw [hmap]; exact Measure.smul_absolutelyContinuous⟩
  exact hqmp.ae_eq_comp (coeFn_liftToEucl1Lp p hg)

private lemma ae_enorm_apply_symm_eq_tsum {p : ℝ≥0∞} [Fact (1 ≤ p)] {c : ℤ → ℂ}
    (hc_nonneg : ∀ k : ℤ, (c k).im = 0 ∧ 0 ≤ (c k).re) (hc_le : ∀ k : ℤ, k ≤ 0 → c k = 0)
    {T : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin 1))) →L[ℂ]
      Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin 1)))}
    (hT : RepresentsDiscreteHausdorff p c dilationMatrix1D T)
    {g : ℝ → ℝ} (hg_nn : ∀ y : ℝ, 0 ≤ g y)
    (hg_mem : MemLp (fun x : ℝ ↦ (g x : ℂ)) p (volume : Measure ℝ)) :
    ∀ᵐ y : ℝ ∂volume,
      ‖(⇑(T (liftToEucl1Lp p hg_mem)) : EuclideanSpace ℝ (Fin 1) → ℂ)
          (eucl1EquivReal.symm y)‖ₑ =
        ∑' k : ℕ, ENNReal.ofReal ((c ((k : ℤ) + 1)).re * g (y / ((k : ℝ) + 1))) := by
  let gC : ℝ → ℂ := fun x ↦ (g x : ℂ)
  let F := liftToEucl1Lp p hg_mem
  have h_all : ∀ᵐ x : EuclideanSpace ℝ (Fin 1) ∂volume,
      DiscreteHausdorffAbsConvergentAt c dilationMatrix1D F x ∧
        (⇑(T F) : EuclideanSpace ℝ (Fin 1) → ℂ) x =
          discreteHausdorffPointwise c dilationMatrix1D F x ∧
        ∀ k : ℤ, F (Matrix.toEuclideanLin (dilationMatrix1D k) x) =
          gC (eucl1EquivReal (Matrix.toEuclideanLin (dilationMatrix1D k) x)) :=
    (hT F).1.and
      ((hT F).2.and (ae_eq_comp_eucl1 hg_mem dilationMatrix1D det_dilationMatrix1D_ne_zero))
  filter_upwards [measurePreserving_eucl1EquivReal_symm.quasiMeasurePreserving.ae h_all]
    with y ⟨hy_abs, hy_coe, hy_comp⟩
  have hy_term : ∀ k : ℤ,
      c k * F (Matrix.toEuclideanLin (dilationMatrix1D k) (eucl1EquivReal.symm y)) =
        if 0 < k then (((c k).re * g (y / (k : ℝ)) : ℝ) : ℂ) else 0 := fun k ↦ by
    rw [hy_comp k]
    by_cases hk : 0 < k
    · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k - 1 by omega)
      have hk_eq : k = (m : ℤ) + 1 := by omega
      subst hk_eq
      have hce : c ((m : ℤ) + 1) = ((c ((m : ℤ) + 1)).re : ℂ) := Complex.ext rfl (hc_nonneg _).1
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h]
      nth_rw 1 [hce]
      rw [eucl1EquivReal_toEuclideanLin_dilation_div, LinearIsometryEquiv.apply_symm_apply]
      push_cast
      rfl
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk, hc_le k (not_lt.mp hk), zero_mul]
  have hy_abs_nat : Summable fun m : ℕ ↦ (c ((m : ℤ) + 1)).re * g (y / ((m : ℝ) + 1)) := by
    rw [discreteHausdorffAbsConvergentAt_iff] at hy_abs
    have hcomp := hy_abs.comp_injective (fun (a b : ℕ) (h : (a : ℤ) + 1 = (b : ℤ) + 1) ↦ by omega)
    refine hcomp.congr fun m ↦ ?_
    dsimp only [Function.comp_apply]
    have hm_pos : (0 : ℤ) < (m : ℤ) + 1 := by omega
    rw [hy_term ((m : ℤ) + 1), ite_eq_left_iff.mpr fun h ↦ absurd hm_pos h,
      Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (hc_nonneg _).2 (hg_nn _))]
    push_cast
    rfl
  have htsum_Z : discreteHausdorffPointwise c dilationMatrix1D F (eucl1EquivReal.symm y) =
      ((∑' m : ℕ, (c ((m : ℤ) + 1)).re * g (y / ((m : ℝ) + 1)) : ℝ) : ℂ) := by
    rw [discreteHausdorffPointwise_def, tsum_congr hy_term]
    let gZ : ℤ → ℂ := fun k ↦ if 0 < k then (((c k).re * g (y / (k : ℝ)) : ℝ) : ℂ) else 0
    have hgZ_supp : Function.support gZ ⊆ Set.range (fun m : ℕ ↦ (m : ℤ) + 1) := by
      intro k hk
      by_contra hnot
      have hk_le : k ≤ 0 := by
        by_contra hpos
        obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k - 1 by omega)
        refine hnot ⟨m, ?_⟩
        dsimp only
        omega
      exact hk (by simp [gZ, not_lt.mpr hk_le])
    have hsum_inj : (∑' m : ℕ, gZ ((m : ℤ) + 1)) = ∑' k : ℤ, gZ k :=
      Function.Injective.tsum_eq (fun a b h ↦ by omega) hgZ_supp
    change ∑' k : ℤ, gZ k = _
    rw [← hsum_inj, Complex.ofReal_tsum]
    refine tsum_congr fun m ↦ ?_
    have hm_pos : (0 : ℤ) < (m : ℤ) + 1 := by omega
    dsimp only [gZ]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hm_pos h]
    push_cast
    rfl
  rw [hy_coe, htsum_Z, ← ofReal_norm, Complex.norm_real,
    Real.norm_of_nonneg (tsum_nonneg fun m ↦ mul_nonneg (hc_nonneg _).2 (hg_nn _)),
    ENNReal.ofReal_tsum_of_nonneg (fun m ↦ mul_nonneg (hc_nonneg _).2 (hg_nn _)) hy_abs_nat]

private lemma hausdorffNormENNReal_1D_eq {p : ℝ≥0∞} (c : ℤ → ℂ)
    (hc_nonneg : ∀ k : ℤ, (c k).im = 0 ∧ 0 ≤ (c k).re)
    (hc_le : ∀ k : ℤ, k ≤ 0 → c k = 0) :
    hausdorffNormENNReal p c dilationMatrix1D =
      ∑' k : ℕ, ENNReal.ofReal ((c ((k : ℤ) + 1)).re * ((k : ℝ) + 1) ^ (1 / p).toReal) := by
  rw [hausdorffNormENNReal_def]
  let fZ : ℤ → ℝ≥0∞ := fun k ↦
    ENNReal.ofReal (‖c k‖ * |(dilationMatrix1D k).det| ^ (-(1 / p).toReal))
  have hfZ_supp : Function.support fZ ⊆ Set.range (fun k : ℕ ↦ (k : ℤ) + 1) := by
    intro k hk
    by_contra hnot
    have hk_le : k ≤ 0 := by
      by_contra hpos
      obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k - 1 by omega)
      refine hnot ⟨n, ?_⟩
      dsimp only
      omega
    have hf0 : fZ k = 0 := by simp [fZ, hc_le k hk_le]
    exact hk hf0
  have htsum : (∑' k : ℕ, fZ ((k : ℤ) + 1)) = ∑' k : ℤ, fZ k :=
    Function.Injective.tsum_eq (fun a b h ↦ by omega) hfZ_supp
  rw [← htsum]
  refine tsum_congr fun k ↦ ?_
  have hck_norm : ‖c ((k : ℤ) + 1)‖ = (c ((k : ℤ) + 1)).re := by
    have hre : c ((k : ℤ) + 1) = ((c ((k : ℤ) + 1)).re : ℂ) :=
      Complex.ext rfl (hc_nonneg _).1
    nth_rw 1 [hre]
    rw [Complex.norm_real, Real.norm_of_nonneg (hc_nonneg _).2]
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  dsimp only [fZ]
  rw [hck_norm, det_dilationMatrix1D_succ, abs_of_pos (inv_pos.mpr hk_pos),
    Real.inv_rpow hk_pos.le, Real.rpow_neg hk_pos.le, inv_inv]

private noncomputable def logWindowReal (t r x : ℝ) : ℝ :=
  if x ∈ Set.Ioo t t⁻¹ then x ^ (-r) else 0

private lemma measurable_logWindowReal (t r : ℝ) : Measurable (logWindowReal t r) :=
  Measurable.ite measurableSet_Ioo (measurable_id.pow_const (-r)) measurable_const

private lemma logWindowReal_nonneg {t r : ℝ} (ht : 0 < t) (x : ℝ) : 0 ≤ logWindowReal t r x := by
  by_cases hx : x ∈ Set.Ioo t t⁻¹
  · simp [logWindowReal, hx, Real.rpow_nonneg (ht.trans hx.1).le]
  · simp [logWindowReal, hx]

private lemma integrableOn_inv_Ioo {t b : ℝ} (ht : 0 < t) (_htb : t ≤ b) :
    IntegrableOn (fun x : ℝ ↦ x⁻¹) (Set.Ioo t b) volume := by
  have hcont : ContinuousOn (fun x : ℝ ↦ x⁻¹) (Set.Icc t b) := fun x hx ↦
    (continuousAt_inv₀ (ne_of_gt (ht.trans_le hx.1))).continuousWithinAt
  exact hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self

private lemma integral_Ioo_inv_eq_sub_log {t b : ℝ} (ht : 0 < t) (htb : t ≤ b) :
    ∫ x : ℝ in Set.Ioo t b, x⁻¹ = Real.log b - Real.log t := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le htb,
    integral_inv_of_pos ht (ht.trans_le htb), Real.log_div (ht.trans_le htb).ne' ht.ne']

private lemma lintegral_logWindowReal_rpow {t r s : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hs0 : 0 < s) (hrs : r * s = 1) :
    ∫⁻ x : ℝ, (ENNReal.ofReal (logWindowReal t r x)) ^ s =
      ENNReal.ofReal (2 * Real.log t⁻¹) := by
  have ht_le : t ≤ t⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ ht0]
    nlinarith
  have hintegrand : (fun x : ℝ ↦ (ENNReal.ofReal (logWindowReal t r x)) ^ s) =
      Set.indicator (Set.Ioo t t⁻¹) (fun x : ℝ ↦ ENNReal.ofReal x⁻¹) := by
    ext x
    by_cases hx : x ∈ Set.Ioo t t⁻¹
    · have hx0 : 0 < x := ht0.trans hx.1
      rw [logWindowReal, ite_eq_left_iff.mpr fun h ↦ absurd hx h, Set.indicator_of_mem hx,
        ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hx0 (-r)),
        ← Real.rpow_mul hx0.le, show -r * s = -1 by linarith, Real.rpow_neg_one]
    · rw [logWindowReal, ite_eq_right_iff.mpr fun h ↦ absurd h hx, Set.indicator_of_notMem hx,
        ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hs0]
  rw [hintegrand, lintegral_indicator measurableSet_Ioo,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_inv_Ioo ht0 ht_le)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦
        inv_nonneg.mpr (ht0.trans hx.1).le),
    integral_Ioo_inv_eq_two_mul_log ht0 ht1]

private lemma memLp_logWindowComplex {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p < ⊤)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    MemLp (fun x : ℝ ↦ (logWindowReal t (1 / p.toReal) x : ℂ)) p (volume : Measure ℝ) ∧
      eLpNorm (fun x : ℝ ↦ (logWindowReal t (1 / p.toReal) x : ℂ)) p (volume : Measure ℝ) =
        ENNReal.ofReal ((2 * Real.log t⁻¹) ^ (1 / p.toReal)) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hp_ne_top : p ≠ ⊤ := hp_top.ne
  have hp_real : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_ne_top
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ (logWindowReal t (1 / p.toReal) x : ℂ)) volume :=
    (Complex.continuous_ofReal.measurable.comp (measurable_logWindowReal t _)).aestronglyMeasurable
  have heq : eLpNorm (fun x : ℝ ↦ (logWindowReal t (1 / p.toReal) x : ℂ)) p volume =
      ENNReal.ofReal ((2 * Real.log t⁻¹) ^ (1 / p.toReal)) := by
    rw [eLpNorm_eq_eLpNorm' hp0 hp_ne_top hmeas, eLpNorm'_eq_lintegral_eNorm]
    have hfun : (fun x : ℝ ↦ ‖((logWindowReal t (1 / p.toReal) x : ℝ) : ℂ)‖ₑ ^ p.toReal) =
        fun x : ℝ ↦ (ENNReal.ofReal (logWindowReal t (1 / p.toReal) x)) ^ p.toReal := by
      ext x
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (logWindowReal_nonneg ht0 x)]
    have hlog : 0 ≤ 2 * Real.log t⁻¹ := by
      have h1 : 1 < t⁻¹ := (one_lt_inv₀ ht0).mpr ht1
      exact mul_nonneg (by norm_num) (Real.log_nonneg h1.le)
    rw [hfun, lintegral_logWindowReal_rpow ht0 ht1 hp_real (one_div_mul_cancel hp_real.ne'),
      ENNReal.ofReal_rpow_of_nonneg hlog (one_div_nonneg.mpr hp_real.le)]
  exact ⟨by rw [MemLp, heq]; exact ENNReal.ofReal_lt_top, heq⟩

private lemma lintegral_comp_div_pos {c : ℝ} (hc : 0 < c) (F : ℝ → ℝ≥0∞) :
    ∫⁻ y : ℝ, F (y / c) ∂(volume : Measure ℝ) =
      ENNReal.ofReal c * ∫⁻ x : ℝ, F x ∂(volume : Measure ℝ) := by
  let L : ℝ →ₗ[ℝ] ℝ := c⁻¹ • LinearMap.id
  have hdet_eq : LinearMap.det L = c⁻¹ := by
    simp [L]
  have hdet : LinearMap.det L ≠ 0 := by
    rw [hdet_eq]
    exact inv_ne_zero hc.ne'
  have hmap : Measure.map (⇑L) (volume : Measure ℝ) = ENNReal.ofReal c • (volume : Measure ℝ) := by
    have hm := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure ℝ) hdet
    rw [hdet_eq, inv_inv, abs_of_pos hc] at hm
    exact hm
  have hemb : MeasurableEmbedding (fun y : ℝ ↦ y / c) :=
    (Homeomorph.mulRight₀ c⁻¹ (inv_ne_zero hc.ne')).measurableEmbedding
  have hcomp : (fun y : ℝ ↦ y / c) = ⇑L := by
    ext y
    simp [L, div_eq_inv_mul]
  calc ∫⁻ y : ℝ, F (y / c) ∂volume
      = ∫⁻ y : ℝ, F (L y) ∂volume := by simp only [← hcomp]
    _ = ∫⁻ x : ℝ, F x ∂(Measure.map (⇑L) volume) :=
        ((hcomp ▸ hemb).lintegral_map F).symm
    _ = ∫⁻ x : ℝ, F x ∂(ENNReal.ofReal c • volume) := by rw [hmap]
    _ = ENNReal.ofReal c * ∫⁻ x : ℝ, F x ∂volume := by
        rw [lintegral_smul_measure, smul_eq_mul]

private lemma lintegral_logWindow_pair {p q t c : ℝ} (hpq : p.HolderConjugate q)
    (ht0 : 0 < t) (hc1 : 1 ≤ c) (hc_le : c ≤ t⁻¹ ^ 2) :
    ∫⁻ y : ℝ, ENNReal.ofReal (logWindowReal t (1 / q) y) *
        ENNReal.ofReal (logWindowReal t (1 / p) (y / c)) ∂(volume : Measure ℝ) =
      ENNReal.ofReal (c ^ (1 / p) * (2 * Real.log t⁻¹ - Real.log c)) := by
  have hc0 : 0 < c := zero_lt_one.trans_le hc1
  have hch : ∫⁻ y : ℝ, ENNReal.ofReal (logWindowReal t (1 / q) y) *
      ENNReal.ofReal (logWindowReal t (1 / p) (y / c)) ∂volume =
      ∫⁻ y : ℝ, ENNReal.ofReal (logWindowReal t (1 / q) (c * (y / c)) *
        logWindowReal t (1 / p) (y / c)) ∂volume := by
    refine lintegral_congr fun y ↦ ?_
    rw [mul_div_cancel₀ _ hc0.ne',
      ENNReal.ofReal_mul (logWindowReal_nonneg ht0 _)]
  rw [hch, lintegral_comp_div_pos hc0 (fun x ↦ ENNReal.ofReal (logWindowReal t (1 / q) (c * x) *
    logWindowReal t (1 / p) x))]
  have hprod : (fun x : ℝ ↦ ENNReal.ofReal (logWindowReal t (1 / q) (c * x) *
      logWindowReal t (1 / p) x)) =
      Set.indicator (Set.Ioo t (t⁻¹ / c))
        (fun x : ℝ ↦ ENNReal.ofReal (c ^ (-(1 / q)) * x⁻¹)) := by
    ext x
    by_cases hx : x ∈ Set.Ioo t (t⁻¹ / c)
    · have hxt : x ∈ Set.Ioo t t⁻¹ := ⟨hx.1, hx.2.trans_le (div_le_self (inv_pos.mpr ht0).le hc1)⟩
      have hcx : c * x ∈ Set.Ioo t t⁻¹ := by
        refine ⟨?_, (lt_div_iff₀' hc0).mp hx.2⟩
        calc t = 1 * t := (one_mul t).symm
          _ ≤ c * t := mul_le_mul_of_nonneg_right hc1 ht0.le
          _ < c * x := mul_lt_mul_of_pos_left hx.1 hc0
      have hx0 : 0 < x := ht0.trans hx.1
      rw [Set.indicator_of_mem hx, logWindowReal, ite_eq_left_iff.mpr fun h ↦ absurd hcx h,
        logWindowReal, ite_eq_left_iff.mpr fun h ↦ absurd hxt h,
        Real.mul_rpow hc0.le hx0.le, mul_assoc]
      congr 2
      rw [← Real.rpow_add hx0]
      have hsum : 1 / p + 1 / q = 1 := by simpa only [one_div] using hpq.inv_add_inv_eq_one
      rw [show -(1 / q) + -(1 / p) = -1 by linarith, Real.rpow_neg_one]
    · have hnot : ¬ (c * x ∈ Set.Ioo t t⁻¹ ∧ x ∈ Set.Ioo t t⁻¹) := fun ⟨hcx, hxt⟩ ↦
        hx ⟨hxt.1, (lt_div_iff₀' hc0).mpr hcx.2⟩
      by_cases h1 : c * x ∈ Set.Ioo t t⁻¹ <;> by_cases h2 : x ∈ Set.Ioo t t⁻¹
      · exact False.elim (hnot ⟨h1, h2⟩)
      · simp [Set.indicator_of_notMem hx, logWindowReal, h1, h2]
      · simp [Set.indicator_of_notMem hx, logWindowReal, h1, h2]
      · simp [Set.indicator_of_notMem hx, logWindowReal, h1, h2]
  have hle_right : t ≤ t⁻¹ / c := by
    rw [le_div_iff₀ hc0]
    calc t * c ≤ t * t⁻¹ ^ 2 := mul_le_mul_of_nonneg_left hc_le ht0.le
      _ = t⁻¹ := by field_simp [ht0.ne']
  rw [hprod, lintegral_indicator measurableSet_Ioo,
    ← ofReal_integral_eq_lintegral_ofReal
      ((integrableOn_inv_Ioo ht0 hle_right).const_mul (c ^ (-(1 / q))))
      (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦
        mul_nonneg (Real.rpow_nonneg hc0.le _) (inv_nonneg.mpr (ht0.trans hx.1).le)),
    integral_const_mul, integral_Ioo_inv_eq_sub_log ht0 hle_right]
  have hdiff : Real.log (t⁻¹ / c) - Real.log t = 2 * Real.log t⁻¹ - Real.log c := by
    rw [Real.log_div (inv_pos.mpr ht0).ne' hc0.ne', Real.log_inv]
    ring
  rw [hdiff, ← ENNReal.ofReal_mul hc0.le]
  congr 1
  have h1 : 1 + -(1 / q) = 1 / p := by
    have hsum : 1 / p + 1 / q = 1 := by simpa only [one_div] using hpq.inv_add_inv_eq_one
    linarith
  have hc_pow : c * c ^ (-(1 / q)) = c ^ (1 / p) := by
    calc c * c ^ (-(1 / q)) = c ^ (1 : ℝ) * c ^ (-(1 / q)) := by rw [Real.rpow_one]
      _ = c ^ (1 + -(1 / q)) := (Real.rpow_add hc0 1 (-(1 / q))).symm
      _ = c ^ (1 / p) := by rw [h1]
  rw [← mul_assoc, hc_pow]

private lemma hausdorffNormENNReal_le_ofReal_opNorm_of_one_lt_lt_top {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p < ⊤) {c : ℤ → ℂ}
    (hc_nonneg : ∀ k : ℤ, (c k).im = 0 ∧ 0 ≤ (c k).re) (hc_le : ∀ k : ℤ, k ≤ 0 → c k = 0)
    {T : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin 1))) →L[ℂ]
      Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin 1)))}
    (hT : RepresentsDiscreteHausdorff p c dilationMatrix1D T) :
    hausdorffNormENNReal p c dilationMatrix1D ≤ ENNReal.ofReal ‖T‖ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hp_ne_top : p ≠ ⊤ := hp_top.ne
  have hp_real_gt : 1 < p.toReal := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_ne_top).mpr hp1
  let q_real : ℝ := p.toReal.conjExponent
  have hpq : p.toReal.HolderConjugate q_real := Real.HolderConjugate.conjExponent hp_real_gt
  have hq_pos : 0 < q_real := zero_lt_one.trans hpq.symm.lt
  have h1p_eq : (1 / p).toReal = 1 / p.toReal := by simp
  let termN : ℕ → ℕ → ℝ≥0∞ := fun n k ↦
    let t : ℝ := ((n : ℝ) + 2)⁻¹
    ENNReal.ofReal ((c ((k : ℤ) + 1)).re * ((k : ℝ) + 1) ^ (1 / p.toReal) *
      (if (k : ℝ) + 1 ≤ t⁻¹ ^ 2 then 1 - Real.log ((k : ℝ) + 1) / (2 * Real.log t⁻¹) else 0))
  have hbound_n : ∀ n : ℕ, (∑' k : ℕ, termN n k) ≤ ENNReal.ofReal ‖T‖ := by
    intro n
    set t : ℝ := ((n : ℝ) + 2)⁻¹
    have ht0 : 0 < t := by positivity
    have ht1 : t < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    have ht_inv_gt1 : 1 < t⁻¹ := by rw [inv_inv]; linarith
    have hlogt_pos : 0 < 2 * Real.log t⁻¹ := mul_pos (by norm_num) (Real.log_pos ht_inv_gt1)
    obtain ⟨hf_mem, hf_eLp⟩ := memLp_logWindowComplex hp1 hp_top ht0 ht1
    let Ft := liftToEucl1Lp p hf_mem
    have hFt_norm : ‖Ft‖ = (2 * Real.log t⁻¹) ^ (1 / p.toReal) := by
      rw [norm_liftToEucl1Lp, hf_eLp, ENNReal.toReal_ofReal (by positivity)]
    have hTF_eq_ae := ae_enorm_apply_symm_eq_tsum hc_nonneg hc_le hT
      (logWindowReal_nonneg ht0) hf_mem
    let g_t : ℝ → ℝ := logWindowReal t (1 / q_real)
    let I : ℝ≥0∞ := ∫⁻ y : ℝ, ENNReal.ofReal (g_t y) *
      ‖(⇑(T Ft) : EuclideanSpace ℝ (Fin 1) → ℂ) (eucl1EquivReal.symm y)‖ₑ
    have hI_upper : I ≤ ENNReal.ofReal (‖T‖ * (2 * Real.log t⁻¹)) := by
      have hg_meas : AEMeasurable (fun y : ℝ ↦ ENNReal.ofReal (g_t y)) volume :=
        (ENNReal.continuous_ofReal.measurable.comp (measurable_logWindowReal t _)).aemeasurable
      have hTF_meas : AEStronglyMeasurable (fun y : ℝ ↦
          (⇑(T Ft) : EuclideanSpace ℝ (Fin 1) → ℂ) (eucl1EquivReal.symm y)) volume :=
        (Lp.aestronglyMeasurable (T Ft)).comp_quasiMeasurePreserving
          measurePreserving_eucl1EquivReal_symm.quasiMeasurePreserving
      have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume : Measure ℝ) hpq.symm
        hg_meas hTF_meas.eNorm
      have h1 : (∫⁻ y : ℝ, ENNReal.ofReal (g_t y) ^ q_real) ^ (1 / q_real) =
          ENNReal.ofReal ((2 * Real.log t⁻¹) ^ (1 / q_real)) := by
        rw [lintegral_logWindowReal_rpow ht0 ht1 hq_pos (one_div_mul_cancel hq_pos.ne'),
          ENNReal.ofReal_rpow_of_nonneg hlogt_pos.le (by positivity)]
      have h2_int : (∫⁻ y : ℝ,
          ‖(⇑(T Ft) : EuclideanSpace ℝ (Fin 1) → ℂ) (eucl1EquivReal.symm y)‖ₑ ^ p.toReal) ^
            (1 / p.toReal) = eLpNorm (⇑(T Ft)) p volume := by
        rw [← eLpNorm'_eq_lintegral_eNorm, ← eLpNorm_eq_eLpNorm' hp0 hp_ne_top hTF_meas]
        exact eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable (T Ft))
          measurePreserving_eucl1EquivReal_symm
      have h2_le : eLpNorm (⇑(T Ft)) p volume ≤
          ENNReal.ofReal (‖T‖ * (2 * Real.log t⁻¹) ^ (1 / p.toReal)) := by
        rw [← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (T Ft)), ← Lp.norm_def]
        exact ENNReal.ofReal_le_ofReal ((T.le_opNorm Ft).trans_eq (by rw [hFt_norm]))
      refine hholder.trans ?_
      rw [h1, h2_int]
      refine (mul_le_mul_right h2_le _).trans_eq ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hsum : 1 / q_real + 1 / p.toReal = 1 := by
        simpa only [one_div] using hpq.symm.inv_add_inv_eq_one
      calc (2 * Real.log t⁻¹) ^ (1 / q_real) * (‖T‖ * (2 * Real.log t⁻¹) ^ (1 / p.toReal))
          = ‖T‖ * ((2 * Real.log t⁻¹) ^ (1 / q_real) * (2 * Real.log t⁻¹) ^ (1 / p.toReal)) := by
            ring
        _ = ‖T‖ * (2 * Real.log t⁻¹) ^ (1 / q_real + 1 / p.toReal) := by
            rw [← Real.rpow_add hlogt_pos]
        _ = ‖T‖ * (2 * Real.log t⁻¹) := by rw [hsum, Real.rpow_one]
    have hI_lower : ∑' k : ℕ, ENNReal.ofReal ((c ((k : ℤ) + 1)).re *
        ((k : ℝ) + 1) ^ (1 / p.toReal) *
          (if (k : ℝ) + 1 ≤ t⁻¹ ^ 2 then 2 * Real.log t⁻¹ - Real.log ((k : ℝ) + 1) else 0)) ≤
        I := by
      have hI_eq : I = ∑' k : ℕ, ENNReal.ofReal ((c ((k : ℤ) + 1)).re) *
          ∫⁻ y : ℝ, ENNReal.ofReal (g_t y) *
            ENNReal.ofReal (logWindowReal t (1 / p.toReal) (y / ((k : ℝ) + 1))) := by
        calc I = ∫⁻ y : ℝ, ∑' k : ℕ, ENNReal.ofReal (g_t y) *
              ENNReal.ofReal ((c ((k : ℤ) + 1)).re *
                logWindowReal t (1 / p.toReal) (y / ((k : ℝ) + 1))) := by
              refine lintegral_congr_ae ?_
              filter_upwards [hTF_eq_ae] with y hy
              rw [hy, ENNReal.tsum_mul_left]
          _ = ∑' k : ℕ, ∫⁻ y : ℝ, ENNReal.ofReal (g_t y) *
              ENNReal.ofReal ((c ((k : ℤ) + 1)).re *
                logWindowReal t (1 / p.toReal) (y / ((k : ℝ) + 1))) := by
              refine lintegral_tsum fun k ↦ ?_
              exact ((ENNReal.continuous_ofReal.measurable.comp (measurable_logWindowReal t _)).mul
                (ENNReal.continuous_ofReal.measurable.comp (measurable_const.mul
                  ((measurable_logWindowReal t _).comp (measurable_id.div_const _))))).aemeasurable
          _ = ∑' k : ℕ, ENNReal.ofReal ((c ((k : ℤ) + 1)).re) *
              ∫⁻ y : ℝ, ENNReal.ofReal (g_t y) *
                ENNReal.ofReal (logWindowReal t (1 / p.toReal) (y / ((k : ℝ) + 1))) := by
              refine tsum_congr fun k ↦ ?_
              have hcongr : (fun y : ℝ ↦ ENNReal.ofReal (g_t y) *
                  ENNReal.ofReal ((c ((k : ℤ) + 1)).re *
                    logWindowReal t (1 / p.toReal) (y / ((k : ℝ) + 1)))) =
                  fun y : ℝ ↦ ENNReal.ofReal ((c ((k : ℤ) + 1)).re) *
                    (ENNReal.ofReal (g_t y) *
                      ENNReal.ofReal (logWindowReal t (1 / p.toReal) (y / ((k : ℝ) + 1)))) := by
                ext y
                rw [ENNReal.ofReal_mul (hc_nonneg _).2]
                ring
              have hf_meas : Measurable (fun y : ℝ ↦ ENNReal.ofReal (g_t y) *
                  ENNReal.ofReal (logWindowReal t (1 / p.toReal) (y / ((k : ℝ) + 1)))) :=
                (ENNReal.continuous_ofReal.measurable.comp (measurable_logWindowReal t _)).mul
                  (ENNReal.continuous_ofReal.measurable.comp
                    ((measurable_logWindowReal t _).comp (measurable_id.div_const _)))
              rw [hcongr, lintegral_const_mul _ hf_meas]
      rw [hI_eq]
      refine _root_.tsum_le_tsum fun k ↦ ?_
      by_cases hk_le : (k : ℝ) + 1 ≤ t⁻¹ ^ 2
      · have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hk_le h,
          lintegral_logWindow_pair hpq ht0 hk1 hk_le, ← ENNReal.ofReal_mul (hc_nonneg _).2,
          mul_assoc]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk_le, mul_zero, ENNReal.ofReal_zero]
        exact bot_le
    have hprod_bound : (∑' k : ℕ, termN n k) * ENNReal.ofReal (2 * Real.log t⁻¹) ≤
        ENNReal.ofReal ‖T‖ * ENNReal.ofReal (2 * Real.log t⁻¹) := by
      have hlhs : (∑' k : ℕ, termN n k) * ENNReal.ofReal (2 * Real.log t⁻¹) =
          ∑' k : ℕ, ENNReal.ofReal ((c ((k : ℤ) + 1)).re * ((k : ℝ) + 1) ^ (1 / p.toReal) *
            (if (k : ℝ) + 1 ≤ t⁻¹ ^ 2 then 2 * Real.log t⁻¹ - Real.log ((k : ℝ) + 1) else 0)) := by
        dsimp only [termN]
        rw [← ENNReal.tsum_mul_right]
        refine tsum_congr fun k ↦ ?_
        rw [← ENNReal.ofReal_mul]
        · congr 1
          split_ifs
          · rw [mul_assoc, sub_mul, one_mul, div_mul_cancel₀ _ hlogt_pos.ne']
          · simp
        · have hk1 : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
          split_ifs with hle
          · have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
            have hlog_le : Real.log ((k : ℝ) + 1) ≤ 2 * Real.log t⁻¹ := by
              calc Real.log ((k : ℝ) + 1) ≤ Real.log (t⁻¹ ^ 2) := Real.log_le_log hk_pos hle
                _ = 2 * Real.log t⁻¹ := by rw [Real.log_pow, Nat.cast_ofNat]
            exact mul_nonneg (mul_nonneg (hc_nonneg _).2 (Real.rpow_nonneg hk1 _))
              (sub_nonneg.mpr ((div_le_one hlogt_pos).mpr hlog_le))
          · exact mul_nonneg (mul_nonneg (hc_nonneg _).2 (Real.rpow_nonneg hk1 _)) le_rfl
      rw [hlhs, ← ENNReal.ofReal_mul (norm_nonneg T)]
      exact hI_lower.trans hI_upper
    exact (ENNReal.mul_le_mul_iff_left (ENNReal.ofReal_pos.mpr hlogt_pos).ne'
      ENNReal.ofReal_ne_top).mp hprod_bound
  have hmono : Monotone termN := by
    intro m n hmn k
    dsimp only [termN]
    refine ENNReal.ofReal_le_ofReal ?_
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hc_nonneg _).2 (by positivity))
    have hinv_le : (((m : ℝ) + 2)⁻¹)⁻¹ ≤ (((n : ℝ) + 2)⁻¹)⁻¹ := by
      rw [inv_inv, inv_inv]; gcongr
    have hsq_le : (((m : ℝ) + 2)⁻¹)⁻¹ ^ 2 ≤ (((n : ℝ) + 2)⁻¹)⁻¹ ^ 2 := by gcongr
    have hlogm : 0 < 2 * Real.log (((m : ℝ) + 2)⁻¹)⁻¹ := by
      have : 1 < (((m : ℝ) + 2)⁻¹)⁻¹ := by rw [inv_inv]; linarith
      exact mul_pos (by norm_num) (Real.log_pos this)
    have hlog_le : 2 * Real.log (((m : ℝ) + 2)⁻¹)⁻¹ ≤ 2 * Real.log (((n : ℝ) + 2)⁻¹)⁻¹ := by
      gcongr
    by_cases hm : (k : ℝ) + 1 ≤ (((m : ℝ) + 2)⁻¹)⁻¹ ^ 2
    · have hn : (k : ℝ) + 1 ≤ (((n : ℝ) + 2)⁻¹)⁻¹ ^ 2 := hm.trans hsq_le
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h, ite_eq_left_iff.mpr fun h ↦ absurd hn h]
      have hlogk : 0 ≤ Real.log ((k : ℝ) + 1) :=
        Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k])
      have hdiv : Real.log ((k : ℝ) + 1) / (2 * Real.log (((n : ℝ) + 2)⁻¹)⁻¹) ≤
          Real.log ((k : ℝ) + 1) / (2 * Real.log (((m : ℝ) + 2)⁻¹)⁻¹) :=
        div_le_div_of_nonneg_left hlogk hlogm hlog_le
      linarith
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm]
      by_cases hn : (k : ℝ) + 1 ≤ (((n : ℝ) + 2)⁻¹)⁻¹ ^ 2
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hn h]
        have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hlog_n_pos : 0 < 2 * Real.log (((n : ℝ) + 2)⁻¹)⁻¹ := hlogm.trans_le hlog_le
        have hlog_le2 : Real.log ((k : ℝ) + 1) ≤ 2 * Real.log (((n : ℝ) + 2)⁻¹)⁻¹ := by
          calc Real.log ((k : ℝ) + 1) ≤ Real.log ((((n : ℝ) + 2)⁻¹)⁻¹ ^ 2) :=
                Real.log_le_log hk_pos hn
            _ = 2 * Real.log (((n : ℝ) + 2)⁻¹)⁻¹ := by rw [Real.log_pow, Nat.cast_ofNat]
        exact sub_nonneg.mpr ((div_le_one hlog_n_pos).mpr hlog_le2)
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn]
  have hsup_eq : ∀ k : ℕ, ⨆ n : ℕ, termN n k =
      ENNReal.ofReal ((c ((k : ℤ) + 1)).re * ((k : ℝ) + 1) ^ (1 / p).toReal) := by
    intro k
    rw [h1p_eq]
    refine le_antisymm (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal ?_) ?_
    · refine mul_le_of_le_one_right (mul_nonneg (hc_nonneg _).2 (by positivity)) ?_
      by_cases hn : (k : ℝ) + 1 ≤ (((n : ℝ) + 2)⁻¹)⁻¹ ^ 2
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hn h]
        have hlogk : 0 ≤ Real.log ((k : ℝ) + 1) :=
          Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k])
        have h1 : 1 < (((n : ℝ) + 2)⁻¹)⁻¹ := by rw [inv_inv]; linarith
        have hlogn : 0 < 2 * Real.log (((n : ℝ) + 2)⁻¹)⁻¹ := mul_pos (by norm_num) (Real.log_pos h1)
        exact sub_le_self _ (div_nonneg hlogk hlogn.le)
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn]
        exact zero_le_one
    · have htend_log : Tendsto (fun n : ℕ ↦ 2 * Real.log ((n : ℝ) + 2)) atTop atTop :=
        (Real.tendsto_log_atTop.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul_atTop
          (by norm_num)
      have htend_div : Tendsto (fun n : ℕ ↦ Real.log ((k : ℝ) + 1) / (2 * Real.log ((n : ℝ) + 2)))
          atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop htend_log
      have htend_factor : Tendsto
          (fun n : ℕ ↦ (1 - Real.log ((k : ℝ) + 1) / (2 * Real.log ((n : ℝ) + 2)))) atTop
          (𝓝 1) := by
        simpa using tendsto_const_nhds.sub htend_div
      have htend_term : Tendsto
          (fun n : ℕ ↦ ENNReal.ofReal ((c ((k : ℤ) + 1)).re * ((k : ℝ) + 1) ^ (1 / p.toReal) *
            (1 - Real.log ((k : ℝ) + 1) / (2 * Real.log ((n : ℝ) + 2)))))
          atTop (𝓝 (ENNReal.ofReal ((c ((k : ℤ) + 1)).re * ((k : ℝ) + 1) ^ (1 / p.toReal)))) := by
        have h_real : Tendsto
            (fun n : ℕ ↦ (c ((k : ℤ) + 1)).re * ((k : ℝ) + 1) ^ (1 / p.toReal) *
              (1 - Real.log ((k : ℝ) + 1) / (2 * Real.log ((n : ℝ) + 2))))
            atTop (𝓝 ((c ((k : ℤ) + 1)).re * ((k : ℝ) + 1) ^ (1 / p.toReal) * 1)) :=
          tendsto_const_nhds.mul htend_factor
        rw [mul_one] at h_real
        exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h_real
      have hev_le : ∀ᶠ n : ℕ in atTop,
          ENNReal.ofReal ((c ((k : ℤ) + 1)).re * ((k : ℝ) + 1) ^ (1 / p.toReal) *
            (1 - Real.log ((k : ℝ) + 1) / (2 * Real.log ((n : ℝ) + 2)))) ≤ termN n k := by
        obtain ⟨N, hN⟩ := exists_nat_gt ((k : ℝ) + 1)
        refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
        have hk_sq : (k : ℝ) + 1 ≤ (((n : ℝ) + 2)⁻¹)⁻¹ ^ 2 := by
          rw [inv_inv]
          have h1 : (k : ℝ) + 1 ≤ (n : ℝ) + 2 := by
            have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
            linarith
          nlinarith
        dsimp only [termN]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hk_sq h, inv_inv]
      exact le_of_tendsto htend_term
        (hev_le.mono fun n hn ↦ hn.trans (le_iSup (fun n ↦ termN n k) n))
  rw [hausdorffNormENNReal_1D_eq c hc_nonneg hc_le]
  calc ∑' k : ℕ, ENNReal.ofReal ((c ((k : ℤ) + 1)).re * ((k : ℝ) + 1) ^ (1 / p).toReal)
      = ∑' k : ℕ, ⨆ n : ℕ, termN n k := tsum_congr fun k ↦ (hsup_eq k).symm
    _ = ∫⁻ k : ℕ, (⨆ n : ℕ, termN n k) ∂Measure.count := (lintegral_count _).symm
    _ = ⨆ n : ℕ, ∫⁻ k : ℕ, termN n k ∂Measure.count :=
        lintegral_iSup (fun n ↦ measurable_of_countable _) hmono
    _ = ⨆ n : ℕ, ∑' k : ℕ, termN n k := by simp_rw [lintegral_count]
    _ ≤ ENNReal.ofReal ‖T‖ := iSup_le hbound_n

private lemma hausdorffNormENNReal_le_ofReal_opNorm_one {c : ℤ → ℂ}
    (hc_nonneg : ∀ k : ℤ, (c k).im = 0 ∧ 0 ≤ (c k).re) (hc_le : ∀ k : ℤ, k ≤ 0 → c k = 0)
    {T : Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin 1))) →L[ℂ]
      Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin 1)))}
    (hT : RepresentsDiscreteHausdorff 1 c dilationMatrix1D T) :
    hausdorffNormENNReal 1 c dilationMatrix1D ≤ ENNReal.ofReal ‖T‖ := by
  let f₁ : ℝ → ℝ := Set.indicator (Set.Ioo 0 1) (fun _ ↦ 1)
  let f₁C : ℝ → ℂ := fun x ↦ (f₁ x : ℂ)
  have hf₁_meas : AEStronglyMeasurable f₁C volume :=
    (Complex.continuous_ofReal.measurable.comp
      (measurable_const.indicator measurableSet_Ioo)).aestronglyMeasurable
  have hf₁_eLp : eLpNorm f₁C 1 volume = 1 := by
    rw [eLpNorm_one_eq_lintegral_eNorm hf₁_meas]
    have hfun : (fun x : ℝ ↦ ‖f₁C x‖ₑ) = Set.indicator (Set.Ioo 0 1) (fun _ ↦ 1) := by
      ext x
      by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1 <;> simp [f₁C, f₁, hx]
    rw [hfun, lintegral_indicator measurableSet_Ioo, setLIntegral_const,
      Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, one_mul]
  have hf₁_mem : MemLp f₁C 1 (volume : Measure ℝ) := by
    rw [MemLp, hf₁_eLp]
    simp
  let F₁ := liftToEucl1Lp 1 hf₁_mem
  have hF₁_norm : ‖F₁‖ = 1 := by
    rw [norm_liftToEucl1Lp, hf₁_eLp, ENNReal.toReal_one]
  have hf₁_nn : ∀ y : ℝ, 0 ≤ f₁ y := fun y ↦
    Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y
  have hTF_eq_ae := ae_enorm_apply_symm_eq_tsum hc_nonneg hc_le hT hf₁_nn hf₁_mem
  have hTF_meas : AEStronglyMeasurable (fun y : ℝ ↦
      (⇑(T F₁) : EuclideanSpace ℝ (Fin 1) → ℂ) (eucl1EquivReal.symm y)) volume :=
    (Lp.aestronglyMeasurable (T F₁)).comp_quasiMeasurePreserving
      measurePreserving_eucl1EquivReal_symm.quasiMeasurePreserving
  have h1p : (1 / (1 : ℝ≥0∞)).toReal = 1 := by simp
  rw [hausdorffNormENNReal_1D_eq c hc_nonneg hc_le]
  calc ∑' k : ℕ, ENNReal.ofReal ((c ((k : ℤ) + 1)).re * ((k : ℝ) + 1) ^ (1 / (1 : ℝ≥0∞)).toReal)
      = ∑' k : ℕ, ENNReal.ofReal ((c ((k : ℤ) + 1)).re) * ENNReal.ofReal ((k : ℝ) + 1) := by
          refine tsum_congr fun k ↦ ?_
          rw [h1p, Real.rpow_one, ENNReal.ofReal_mul (hc_nonneg _).2]
    _ = ∑' k : ℕ, ENNReal.ofReal ((c ((k : ℤ) + 1)).re) *
          ∫⁻ y : ℝ, ENNReal.ofReal (f₁ (y / ((k : ℝ) + 1))) := by
          refine tsum_congr fun k ↦ ?_
          congr 1
          have hk0 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          rw [lintegral_comp_div_pos hk0 (fun x ↦ ENNReal.ofReal (f₁ x))]
          have hf₁_int : ∫⁻ x : ℝ, ENNReal.ofReal (f₁ x) ∂volume = 1 := by
            have hfun : (fun x : ℝ ↦ ENNReal.ofReal (f₁ x)) =
                Set.indicator (Set.Ioo 0 1) (fun _ ↦ 1) := by
              ext x
              by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1 <;> simp [f₁, hx]
            rw [hfun, lintegral_indicator measurableSet_Ioo, setLIntegral_const,
              Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, one_mul]
          rw [hf₁_int, mul_one]
    _ = ∑' k : ℕ, ∫⁻ y : ℝ, ENNReal.ofReal ((c ((k : ℤ) + 1)).re * f₁ (y / ((k : ℝ) + 1))) := by
          refine tsum_congr fun k ↦ ?_
          have hcongr : (fun y : ℝ ↦
              ENNReal.ofReal ((c ((k : ℤ) + 1)).re * f₁ (y / ((k : ℝ) + 1)))) =
              fun y : ℝ ↦ ENNReal.ofReal ((c ((k : ℤ) + 1)).re) *
                ENNReal.ofReal (f₁ (y / ((k : ℝ) + 1))) := funext fun y ↦
            ENNReal.ofReal_mul (hc_nonneg _).2
          have hf₁_meas_div : Measurable (fun y : ℝ ↦ ENNReal.ofReal (f₁ (y / ((k : ℝ) + 1)))) :=
            ENNReal.continuous_ofReal.measurable.comp
              ((measurable_const.indicator measurableSet_Ioo).comp (measurable_id.div_const _))
          rw [hcongr, ← lintegral_const_mul _ hf₁_meas_div]
    _ = ∫⁻ y : ℝ, ∑' k : ℕ, ENNReal.ofReal ((c ((k : ℤ) + 1)).re * f₁ (y / ((k : ℝ) + 1))) := by
          refine (lintegral_tsum fun k ↦ ?_).symm
          exact (ENNReal.continuous_ofReal.measurable.comp (measurable_const.mul
            ((measurable_const.indicator measurableSet_Ioo).comp
              (measurable_id.div_const _)))).aemeasurable
    _ = ∫⁻ y : ℝ, ‖(⇑(T F₁) : EuclideanSpace ℝ (Fin 1) → ℂ) (eucl1EquivReal.symm y)‖ₑ := by
          refine lintegral_congr_ae ?_
          filter_upwards [hTF_eq_ae] with y hy
          exact hy.symm
    _ = eLpNorm (fun y : ℝ ↦
          (⇑(T F₁) : EuclideanSpace ℝ (Fin 1) → ℂ) (eucl1EquivReal.symm y)) 1 volume :=
          (eLpNorm_one_eq_lintegral_eNorm hTF_meas).symm
    _ = eLpNorm (⇑(T F₁)) 1 volume :=
          eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable (T F₁))
            measurePreserving_eucl1EquivReal_symm
    _ ≤ ENNReal.ofReal ‖T‖ := by
          rw [← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (T F₁)), ← Lp.norm_def]
          exact ENNReal.ofReal_le_ofReal ((T.le_opNorm F₁).trans_eq (by rw [hF₁_norm, mul_one]))

private lemma hausdorffNormENNReal_le_ofReal_opNorm_top {c : ℤ → ℂ}
    (hc_nonneg : ∀ k : ℤ, (c k).im = 0 ∧ 0 ≤ (c k).re) (hc_le : ∀ k : ℤ, k ≤ 0 → c k = 0)
    {T : Lp ℂ ⊤ (volume : Measure (EuclideanSpace ℝ (Fin 1))) →L[ℂ]
      Lp ℂ ⊤ (volume : Measure (EuclideanSpace ℝ (Fin 1)))}
    (hT : RepresentsDiscreteHausdorff ⊤ c dilationMatrix1D T) :
    hausdorffNormENNReal ⊤ c dilationMatrix1D ≤ ENNReal.ofReal ‖T‖ := by
  let f_inf : ℝ → ℂ := fun _ ↦ 1
  have hf_eLp : eLpNorm f_inf ⊤ volume = 1 := by
    rw [eLpNorm_const (1 : ℂ) ENNReal.top_ne_zero (NeZero.ne volume)]
    simp
  have hf_mem : MemLp f_inf ⊤ (volume : Measure ℝ) := by
    rw [MemLp, hf_eLp]
    simp
  let F_inf := liftToEucl1Lp ⊤ hf_mem
  have hF_norm : ‖F_inf‖ = 1 := by
    rw [norm_liftToEucl1Lp, hf_eLp, ENNReal.toReal_one]
  have hTF_bound : ∀ᵐ x : EuclideanSpace ℝ (Fin 1) ∂volume, ‖(T F_inf : _ → ℂ) x‖ ≤ ‖T‖ := by
    have hle := ae_le_eLpNormEssSup (f := (⇑(T F_inf) : EuclideanSpace ℝ (Fin 1) → ℂ))
      (μ := volume)
    filter_upwards [hle] with x hx
    have h1 : ‖(T F_inf : _ → ℂ) x‖ₑ ≤ ‖T F_inf‖ₑ := by
      rw [Lp.eNorm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
      exact hx
    have h2 : ‖(T F_inf : _ → ℂ) x‖ ≤ ‖T F_inf‖ := by
      rw [← ENNReal.ofReal_le_ofReal_iff (norm_nonneg _), ofReal_norm, ofReal_norm]
      exact h1
    exact h2.trans ((T.le_opNorm F_inf).trans_eq (by rw [hF_norm, mul_one]))
  have h_all : ∀ᵐ x : EuclideanSpace ℝ (Fin 1) ∂volume,
      DiscreteHausdorffAbsConvergentAt c dilationMatrix1D F_inf x ∧
        (⇑(T F_inf) : EuclideanSpace ℝ (Fin 1) → ℂ) x =
          discreteHausdorffPointwise c dilationMatrix1D F_inf x ∧
        (∀ k : ℤ, F_inf (Matrix.toEuclideanLin (dilationMatrix1D k) x) = 1) ∧
        ‖(T F_inf : _ → ℂ) x‖ ≤ ‖T‖ :=
    (hT F_inf).1.and ((hT F_inf).2.and
      ((ae_eq_comp_eucl1 hf_mem dilationMatrix1D det_dilationMatrix1D_ne_zero).and hTF_bound))
  obtain ⟨x, hx_abs, hx_coe, hx_comp, hx_norm⟩ := h_all.exists
  have hsum_Z : Summable fun k : ℤ ↦ ‖c k‖ := by
    rw [discreteHausdorffAbsConvergentAt_iff] at hx_abs
    refine hx_abs.congr fun k ↦ ?_
    rw [hx_comp k, mul_one]
  have hsum_nat : Summable fun k : ℕ ↦ (c ((k : ℤ) + 1)).re := by
    have hs := hsum_Z.comp_injective (fun (a b : ℕ) (h : (a : ℤ) + 1 = (b : ℤ) + 1) ↦ by omega)
    refine hs.congr fun k ↦ ?_
    dsimp only [Function.comp_apply]
    have hre : c ((k : ℤ) + 1) = ((c ((k : ℤ) + 1)).re : ℂ) := Complex.ext rfl (hc_nonneg _).1
    nth_rw 1 [hre]
    rw [Complex.norm_real, Real.norm_of_nonneg (hc_nonneg _).2]
  have htsum_eq : (T F_inf : _ → ℂ) x = ((∑' k : ℕ, (c ((k : ℤ) + 1)).re : ℝ) : ℂ) := by
    rw [hx_coe, discreteHausdorffPointwise_def]
    have hterm : ∀ k : ℤ, c k * F_inf (Matrix.toEuclideanLin (dilationMatrix1D k) x) =
        if 0 < k then (((c k).re : ℝ) : ℂ) else 0 := fun k ↦ by
      rw [hx_comp k, mul_one]
      by_cases hk : 0 < k
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h]
        exact Complex.ext rfl (hc_nonneg _).1
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk, hc_le k (not_lt.mp hk)]
    rw [tsum_congr hterm]
    let gZ : ℤ → ℂ := fun k ↦ if 0 < k then (((c k).re : ℝ) : ℂ) else 0
    have hgZ_supp : Function.support gZ ⊆ Set.range (fun m : ℕ ↦ (m : ℤ) + 1) := by
      intro k hk
      by_contra hnot
      have hk_le : k ≤ 0 := by
        by_contra hpos
        obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k - 1 by omega)
        refine hnot ⟨m, ?_⟩
        dsimp only
        omega
      exact hk (by simp [gZ, not_lt.mpr hk_le])
    have hsum_inj : (∑' m : ℕ, gZ ((m : ℤ) + 1)) = ∑' k : ℤ, gZ k :=
      Function.Injective.tsum_eq (fun a b h ↦ by omega) hgZ_supp
    change ∑' k : ℤ, gZ k = _
    rw [← hsum_inj, Complex.ofReal_tsum]
    refine tsum_congr fun k ↦ ?_
    have hk_pos : (0 : ℤ) < (k : ℤ) + 1 := by omega
    dsimp only [gZ]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hk_pos h]
  have hle_real : ∑' k : ℕ, (c ((k : ℤ) + 1)).re ≤ ‖T‖ := by
    have hnonneg : 0 ≤ ∑' k : ℕ, (c ((k : ℤ) + 1)).re := tsum_nonneg fun k ↦ (hc_nonneg _).2
    have hnorm : ‖(T F_inf : _ → ℂ) x‖ = ∑' k : ℕ, (c ((k : ℤ) + 1)).re := by
      rw [htsum_eq, Complex.norm_real, Real.norm_of_nonneg hnonneg]
    exact hnorm ▸ hx_norm
  rw [hausdorffNormENNReal_1D_eq c hc_nonneg hc_le]
  have htop : (1 / (⊤ : ℝ≥0∞)).toReal = 0 := by simp
  calc ∑' k : ℕ, ENNReal.ofReal ((c ((k : ℤ) + 1)).re * ((k : ℝ) + 1) ^ (1 / (⊤ : ℝ≥0∞)).toReal)
      = ∑' k : ℕ, ENNReal.ofReal ((c ((k : ℤ) + 1)).re) := by
          refine tsum_congr fun k ↦ ?_
          rw [htop, Real.rpow_zero, mul_one]
    _ = ENNReal.ofReal (∑' k : ℕ, (c ((k : ℤ) + 1)).re) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ (hc_nonneg _).2) hsum_nat).symm
    _ ≤ ENNReal.ofReal ‖T‖ := ENNReal.ofReal_le_ofReal hle_real

/-- **Lemma 1(ii) quantitative lower bound (Mirotin / Jain–Jain–Stepanov)**: for `1 ≤ p ≤ ∞`,
nonnegative `c(k) ≥ 0` supported on `k ≥ 1`, and dilations `dilationMatrix1D` (`A(k) = 1/k`),
every bounded linear operator `T` on $L^p(\mathbb{R})$ representing $\mathcal{H}_{c, A}$ satisfies
$N_p(c, A) \le \|T\|$ in $\mathbb{R}_{\ge 0}^\infty$. -/
theorem hausdorffNormENNReal_le_ofReal_opNorm (p : ℝ≥0∞) [Fact (1 ≤ p)] (c : ℤ → ℂ)
    (hc_nonneg : ∀ k : ℤ, (c k).im = 0 ∧ 0 ≤ (c k).re) (hc_le : ∀ k : ℤ, k ≤ 0 → c k = 0)
    (T : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin 1))) →L[ℂ]
      Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin 1))))
    (hT : RepresentsDiscreteHausdorff p c dilationMatrix1D T) :
    hausdorffNormENNReal p c dilationMatrix1D ≤ ENNReal.ofReal ‖T‖ := by
  rcases eq_or_lt_of_le (Fact.out : 1 ≤ p) with rfl | hp1
  · exact hausdorffNormENNReal_le_ofReal_opNorm_one hc_nonneg hc_le hT
  · rcases eq_or_lt_of_le (le_top : p ≤ ⊤) with rfl | hp_top
    · exact hausdorffNormENNReal_le_ofReal_opNorm_top hc_nonneg hc_le hT
    · exact hausdorffNormENNReal_le_ofReal_opNorm_of_one_lt_lt_top hp1 hp_top hc_nonneg hc_le hT

/-- Under the hypotheses of `hausdorffNormENNReal_le_ofReal_opNorm`, `N_p(c, dilationMatrix1D)` is
necessarily finite (`HasFiniteHausdorffNorm p c dilationMatrix1D`). -/
theorem hasFiniteHausdorffNorm_of_representsDiscreteHausdorff (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (c : ℤ → ℂ) (hc_nonneg : ∀ k : ℤ, (c k).im = 0 ∧ 0 ≤ (c k).re)
    (hc_le : ∀ k : ℤ, k ≤ 0 → c k = 0)
    (T : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin 1))) →L[ℂ]
      Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin 1))))
    (hT : RepresentsDiscreteHausdorff p c dilationMatrix1D T) :
    HasFiniteHausdorffNorm p c dilationMatrix1D :=
  (hasFiniteHausdorffNorm_iff_hausdorffNormENNReal_lt_top p c dilationMatrix1D).mpr
    ((hausdorffNormENNReal_le_ofReal_opNorm p c hc_nonneg hc_le T hT).trans_lt
      ENNReal.ofReal_lt_top)

/-- Quantitative real lower bound `N_p(c, dilationMatrix1D) ≤ ‖T‖` for any $L^p(\mathbb{R})$
representative `T` when `c ≥ 0` is supported on `k ≥ 1`. -/
theorem hausdorffNorm_le_opNorm_of_representsDiscreteHausdorff (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (c : ℤ → ℂ) (hc_nonneg : ∀ k : ℤ, (c k).im = 0 ∧ 0 ≤ (c k).re)
    (hc_le : ∀ k : ℤ, k ≤ 0 → c k = 0)
    (T : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin 1))) →L[ℂ]
      Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin 1))))
    (hT : RepresentsDiscreteHausdorff p c dilationMatrix1D T) :
    hausdorffNorm p c dilationMatrix1D ≤ ‖T‖ := by
  have hc := hasFiniteHausdorffNorm_of_representsDiscreteHausdorff p c hc_nonneg hc_le T hT
  have hle := hausdorffNormENNReal_le_ofReal_opNorm p c hc_nonneg hc_le T hT
  rw [hausdorffNormENNReal_eq_ofReal hc] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg T)).mp hle

/-- Exact $L^p$ operator norm equality `‖H_{c, dilationMatrix1D}‖ = N_p(c, dilationMatrix1D)` for
nonnegative `c` supported on `k ≥ 1`. -/
theorem norm_discreteHausdorffOp_eq_of_nonneg_dilation (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (c : ℤ → ℂ) (hc : HasFiniteHausdorffNorm p c dilationMatrix1D)
    (hc_nonneg : ∀ k : ℤ, (c k).im = 0 ∧ 0 ≤ (c k).re) (hc_le : ∀ k : ℤ, k ≤ 0 → c k = 0) :
    ‖discreteHausdorffOp p c dilationMatrix1D hc det_dilationMatrix1D_ne_zero‖ =
      hausdorffNorm p c dilationMatrix1D :=
  le_antisymm
    (norm_discreteHausdorffOp_le p c dilationMatrix1D hc det_dilationMatrix1D_ne_zero)
    (hausdorffNorm_le_opNorm_of_representsDiscreteHausdorff p c hc_nonneg hc_le _
      (discreteHausdorffOp_represents p c dilationMatrix1D hc det_dilationMatrix1D_ne_zero))

end HolderLowerBound

section SharpnessWitness

/-- Explicit coefficient sequence $c_p(k) = k^{-(1 + 1/p)}$ for $k \ge 1$ and $0$ for $k \le 0$
(with $1/\infty = 0$), witnessing sharpness of $N_p(c, A) < \infty$ in Lemma 1(ii). -/
@[expose]
noncomputable def sharpnessCoeff (p : ℝ≥0∞) (k : ℤ) : ℂ :=
  if 0 < k then (((k : ℝ) ^ (-(1 + (1 / p).toReal)) : ℝ) : ℂ) else 0

/-- Every entry of `sharpnessCoeff p` is real and nonnegative. -/
theorem sharpnessCoeff_nonneg (p : ℝ≥0∞) (k : ℤ) :
    (sharpnessCoeff p k).im = 0 ∧ 0 ≤ (sharpnessCoeff p k).re := by
  by_cases hk : 0 < k
  · simp only [sharpnessCoeff, hk, ↓reduceIte, Complex.ofReal_im, Complex.ofReal_re, true_and]
    exact Real.rpow_nonneg (by positivity) _
  · simp [sharpnessCoeff, hk]

/-- `sharpnessCoeff p` vanishes on `k ≤ 0`. -/
theorem sharpnessCoeff_le_zero (p : ℝ≥0∞) {k : ℤ} (hk : k ≤ 0) :
    sharpnessCoeff p k = 0 := by
  simp [sharpnessCoeff, not_lt.mpr hk]

/-- `sharpnessCoeff p` fails `N_p(c, dilationMatrix1D) < ∞` for every `1 ≤ p ≤ ∞`. -/
theorem not_hasFiniteHausdorffNorm_sharpnessCoeff (p : ℝ≥0∞) :
    ¬ HasFiniteHausdorffNorm p (sharpnessCoeff p) dilationMatrix1D := by
  intro hs
  rw [hasFiniteHausdorffNorm_iff] at hs
  have hcomp := hs.comp_injective (fun (a b : ℕ) (h : (a : ℤ) + 1 = (b : ℤ) + 1) ↦ by omega)
  have hinv_sum : Summable fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ := by
    refine hcomp.congr fun n ↦ ?_
    dsimp only [Function.comp_apply]
    have hn : (0 : ℤ) < (n : ℤ) + 1 := by omega
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [sharpnessCoeff, ite_eq_left_iff.mpr fun h ↦ absurd hn h, Complex.norm_real]
    push_cast
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _), det_dilationMatrix1D_succ,
      abs_of_pos (inv_pos.mpr hpos), ← Real.rpow_neg_one, ← Real.rpow_mul hpos.le,
      ← Real.rpow_add hpos]
    ring_nf
  have hdiv : ¬ Summable (fun n : ℕ ↦ ((n : ℝ)⁻¹)) := Real.not_summable_natCast_inv
  rw [← summable_nat_add_iff 1] at hdiv
  apply hdiv
  refine hinv_sum.congr fun n ↦ ?_
  push_cast
  ring_nf

/-- **Lemma 1(ii)**: for every $1 \le p \le \infty$, there exists an explicit pair
`(sharpnessCoeff p, dilationMatrix1D)` with $N_p = \infty$ for which no bounded linear operator on
$L^p(\mathbb{R})$ represents $\mathcal{H}_{c, A}$. -/
theorem not_exists_representsDiscreteHausdorff_sharpnessCoeff (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (∀ k : ℤ, (sharpnessCoeff p k).im = 0 ∧ 0 ≤ (sharpnessCoeff p k).re) ∧
      (∀ k : ℤ, k ≤ 0 → sharpnessCoeff p k = 0) ∧
      ¬ HasFiniteHausdorffNorm p (sharpnessCoeff p) dilationMatrix1D ∧
      ¬ ∃ T : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin 1))) →L[ℂ]
        Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin 1))),
        RepresentsDiscreteHausdorff p (sharpnessCoeff p) dilationMatrix1D T :=
  ⟨sharpnessCoeff_nonneg p, fun _ hk ↦ sharpnessCoeff_le_zero p hk,
    not_hasFiniteHausdorffNorm_sharpnessCoeff p,
    fun ⟨T, hT⟩ ↦ not_hasFiniteHausdorffNorm_sharpnessCoeff p
      (hasFiniteHausdorffNorm_of_representsDiscreteHausdorff p (sharpnessCoeff p)
        (sharpnessCoeff_nonneg p) (fun _ hk ↦ sharpnessCoeff_le_zero p hk) T hT)⟩

end SharpnessWitness

end Papers.arxiv_2307_03271
