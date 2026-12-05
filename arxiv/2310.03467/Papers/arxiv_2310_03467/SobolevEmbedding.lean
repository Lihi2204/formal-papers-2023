module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Natali, Gabriel E. Bittencourt
   Moraes, "Transverse instability of periodic standing waves for the generalized nonlinear
   Schrodinger equation", arXiv:2310.03467, https://arxiv.org/abs/2310.03467. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_03467.Defs

import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.ContinuousMap.Basic
import TauCeti.Analysis.Fourier.Kronecker
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.Decay

/-!
# 1D Periodic Sobolev Embedding and Integral Correspondence (arXiv:2310.03467)

This module establishes the 1D periodic Sobolev embedding
$H^1_{\mathrm{per}}(\mathbb{T}_L) \hookrightarrow C^0_{\mathrm{per}}$ and integral identities
used throughout the formalization of arXiv:2310.03467:

1. Inverse quadratic frequency summability, uniform $L^\infty$ bounds, continuity, linearity,
   parity, and almost-everywhere identification of `evalTorus` and `eval1D`.
2. Compact uniform convergence along $H^1$-bounded $L^2$-convergent sequences and strong
   continuity of the $L^{\alpha + 2}$ constraint integral `lpPowerIntegral`.
3. Integral correspondence between `periodicBoxMeasure 1 L` and interval integrals on $[0, L]$
   for $L^2$ inner products and potential multiplication.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology UnitAddTorus
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2310_03467

/-! ### 1. 1D $H^1_{\mathrm{per}} \hookrightarrow C^0_{\mathrm{per}}$ Embedding & Compactness -/

/-- Inverse quadratic frequency summability in 1D:
$\sum_{k \in \mathbb{Z}} (1 + (2\pi k / L)^2)^{-1} < \infty$. -/
theorem summable_inv_one_add_periodicFreqSq_oneD {L : ℝ} (hL : 0 < L) :
    Summable fun k : Fin 1 → ℤ ↦ (1 + periodicFreqSq L k)⁻¹ := by
  rw [← (Equiv.funUnique (Fin 1) ℤ).symm.summable_iff]
  let c : ℝ := (2 * Real.pi / L) ^ 2
  have hc : 0 < c := sq_pos_of_pos (div_pos (by positivity) hL)
  have hval (m : ℤ) :
      (1 + periodicFreqSq L ((Equiv.funUnique (Fin 1) ℤ).symm m))⁻¹ =
        (1 + c * (m : ℝ) ^ 2)⁻¹ := by
    have h0 : (Equiv.funUnique (Fin 1) ℤ).symm m 0 = m := rfl
    rw [periodicFreqSq_def, Fin.sum_univ_one, h0]; congr 2; dsimp [c]; ring
  rw [show ((fun k : Fin 1 → ℤ ↦ (1 + periodicFreqSq L k)⁻¹) ∘ (Equiv.funUnique (Fin 1) ℤ).symm) =
      fun m : ℤ ↦ (1 + c * (m : ℝ) ^ 2)⁻¹ from funext hval]
  have hnat : Summable fun n : ℕ ↦ (1 + c * (n : ℝ) ^ 2)⁻¹ := by
    rw [← summable_nat_add_iff 1]
    have hp : Summable fun n : ℕ ↦ c⁻¹ * (1 / ((n + 1 : ℕ) : ℝ) ^ 2) :=
      ((Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2)).comp_injective
        (fun _ _ h ↦ Nat.succ.inj h)).mul_left c⁻¹
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hp
    calc (1 + c * ((n + 1 : ℕ) : ℝ) ^ 2)⁻¹
        ≤ (c * ((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ := inv_anti₀ (by positivity) (by linarith)
      _ = c⁻¹ * (1 / ((n + 1 : ℕ) : ℝ) ^ 2) := by rw [mul_inv, one_div]
  exact summable_int_iff_summable_nat_and_neg.2 ⟨hnat, hnat.congr fun n ↦ by push_cast; ring⟩

private theorem le_sqrt_of_forall_amgm {A W E : ℝ} (hA : 0 ≤ A) (hW : 0 ≤ W) (hE : 0 ≤ E)
    (h : ∀ t > 0, A ≤ t * W + (2 * t)⁻¹ * E) : A ≤ Real.sqrt (2 * W * E) := by
  rcases hW.eq_or_lt with rfl | hW_pos
  · have hA0 : A ≤ 0 := le_of_forall_pos_le_add fun ε hε ↦ by
      have ht : 0 < (E + 1) / (2 * ε) := by positivity
      have h1 := h _ ht
      have h2 : (2 * ((E + 1) / (2 * ε)))⁻¹ * E ≤ ε := by
        have hEq : (2 * ((E + 1) / (2 * ε)))⁻¹ * E = ε * (E / (E + 1)) := by
          field_simp [hε.ne', show E + 1 ≠ 0 by positivity]
        rw [hEq]
        exact (mul_le_mul_of_nonneg_left (div_le_one_of_le₀ (by linarith) (by positivity))
          hε.le).trans_eq (mul_one ε)
      linarith
    simp [le_antisymm hA0 hA]
  · rcases hE.eq_or_lt with rfl | hE_pos
    · have hA0 : A ≤ 0 := le_of_forall_pos_le_add fun ε hε ↦ by
        have h1 := h (ε / W) (div_pos hε hW_pos)
        rw [div_mul_cancel₀ _ hW_pos.ne', mul_zero, add_zero] at h1; linarith
      simp [le_antisymm hA0 hA]
    · let t : ℝ := Real.sqrt (E / (2 * W))
      have ht : 0 < t := Real.sqrt_pos.2 (by positivity)
      have hsq : (t * W + (2 * t)⁻¹ * E) ^ 2 = (Real.sqrt (2 * W * E)) ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]
        have ht2 : t ^ 2 = E / (2 * W) := Real.sq_sqrt (by positivity)
        have hexp : (t * W + (2 * t)⁻¹ * E) ^ 2 =
            t ^ 2 * W ^ 2 + W * E + (4 * t ^ 2)⁻¹ * E ^ 2 := by field_simp [ht.ne']; ring
        rw [hexp, ht2]; field_simp [hW_pos.ne', hE_pos.ne']; ring
      have heq : t * W + (2 * t)⁻¹ * E = Real.sqrt (2 * W * E) := by
        nlinarith [show 0 ≤ t * W + (2 * t)⁻¹ * E by positivity, Real.sqrt_nonneg (2 * W * E)]
      exact (h t ht).trans_eq heq

private theorem summable_abs_coeffs_tail_oneD {L : ℝ} [hL : Fact (0 < L)]
    (u : H1Per L) (S : Finset (Fin 1 → ℤ)) :
    Summable (fun k : Fin 1 → ℤ ↦
        if k ∈ S then 0 else |torusCosCoeff u.val k| + |torusSinCoeff u.val k|) ∧
      ∑' k : Fin 1 → ℤ,
          (if k ∈ S then 0 else |torusCosCoeff u.val k| + |torusSinCoeff u.val k|) ≤
        Real.sqrt (2 * (∑' k : Fin 1 → ℤ,
            if k ∈ S then 0 else (1 + periodicFreqSq L k)⁻¹) / L) * ‖u‖ := by
  have hLpos : 0 < L := hL.out
  let w : (Fin 1 → ℤ) → ℝ := fun k ↦ if k ∈ S then 0 else (1 + periodicFreqSq L k)⁻¹
  let a : (Fin 1 → ℤ) → ℝ := fun k ↦
    if k ∈ S then 0 else |torusCosCoeff u.val k| + |torusSinCoeff u.val k|
  let e : (Fin 1 → ℤ) → ℝ := fun k ↦
    (1 + periodicFreqSq L k) * (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2)
  have h1p (k : Fin 1 → ℤ) : 0 < 1 + periodicFreqSq L k :=
    lt_of_lt_of_le zero_lt_one (one_le_one_add_periodicFreqSq L k)
  have hw_nn (k : Fin 1 → ℤ) : 0 ≤ w k := by
    dsimp [w]; split_ifs
    · exact le_rfl
    · exact inv_nonneg.2 (h1p k).le
  have hw_sum : Summable w :=
    Summable.of_nonneg_of_le hw_nn (fun k ↦ by
      dsimp [w]; split_ifs
      · exact inv_nonneg.2 (h1p k).le
      · exact le_rfl) (summable_inv_one_add_periodicFreqSq_oneD hLpos)
  have he_sum : Summable e := by
    simpa only [pow_one] using (memPeriodicSobolev_iff L 1 u.val).1 u.mem
  have hpt (t : ℝ) (ht : 0 < t) (k : Fin 1 → ℤ) : a k ≤ t * w k + (2 * t)⁻¹ * e k := by
    by_cases hk : k ∈ S
    · simp only [a, w, hk, ↓reduceIte, mul_zero, zero_add]
      exact mul_nonneg (by positivity) (mul_nonneg (h1p k).le (by positivity))
    · simp only [a, w, hk, ↓reduceIte]
      have hprod : 4 * (t * (1 + periodicFreqSq L k)⁻¹) * ((2 * t)⁻¹ * e k) =
          2 * (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2) := by
        dsimp [e]; field_simp [ht.ne', (h1p k).ne']; ring
      have hsq : (|torusCosCoeff u.val k| + |torusSinCoeff u.val k|) ^ 2 ≤
          (t * (1 + periodicFreqSq L k)⁻¹ + (2 * t)⁻¹ * e k) ^ 2 := by
        have h1 : (|torusCosCoeff u.val k| + |torusSinCoeff u.val k|) ^ 2 ≤
            2 * (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2) := by
          nlinarith [sq_nonneg (|torusCosCoeff u.val k| - |torusSinCoeff u.val k|),
            sq_abs (torusCosCoeff u.val k), sq_abs (torusSinCoeff u.val k)]
        nlinarith [sq_nonneg (t * (1 + periodicFreqSq L k)⁻¹ - (2 * t)⁻¹ * e k), hprod]
      have hrhs : 0 ≤ t * (1 + periodicFreqSq L k)⁻¹ + (2 * t)⁻¹ * e k :=
        add_nonneg (mul_nonneg ht.le (inv_nonneg.2 (h1p k).le))
          (mul_nonneg (by positivity) (mul_nonneg (h1p k).le (by positivity)))
      nlinarith [abs_nonneg (torusCosCoeff u.val k), abs_nonneg (torusSinCoeff u.val k)]
  have ha_sum : Summable a :=
    Summable.of_nonneg_of_le (fun k ↦ by dsimp [a]; split_ifs <;> positivity)
      (hpt 1 zero_lt_one) ((hw_sum.mul_left 1).add (he_sum.mul_left (2 * 1)⁻¹))
  refine ⟨ha_sum, ?_⟩
  have hE : ∑' k : Fin 1 → ℤ, e k = ‖u‖ ^ 2 / L := by
    rw [eq_div_iff hLpos.ne', mul_comm]
    simpa only [pow_one, e] using (PeriodicSobolev.norm_sq_eq_tsum u).symm
  have ha_nn (k : Fin 1 → ℤ) : 0 ≤ a k := by dsimp [a]; split_ifs <;> positivity
  have hmain := le_sqrt_of_forall_amgm
    (tsum_nonneg ha_nn)
    (tsum_nonneg hw_nn) (div_nonneg (sq_nonneg ‖u‖) hLpos.le) fun t ht ↦ by
      calc ∑' k : Fin 1 → ℤ, a k
          ≤ ∑' k : Fin 1 → ℤ, (t * w k + (2 * t)⁻¹ * e k) :=
            ha_sum.tsum_le_tsum (hpt t ht) ((hw_sum.mul_left t).add (he_sum.mul_left (2 * t)⁻¹))
        _ = t * (∑' k : Fin 1 → ℤ, w k) + (2 * t)⁻¹ * (‖u‖ ^ 2 / L) := by
            rw [(hw_sum.mul_left t).tsum_add (he_sum.mul_left (2 * t)⁻¹),
              tsum_mul_left, tsum_mul_left, hE]
  refine hmain.trans_eq ?_
  rw [show 2 * (∑' k : Fin 1 → ℤ, w k) * (‖u‖ ^ 2 / L) =
      (2 * (∑' k : Fin 1 → ℤ, w k) / L) * ‖u‖ ^ 2 by ring,
    Real.sqrt_mul (div_nonneg (mul_nonneg zero_le_two (tsum_nonneg hw_nn)) hLpos.le),
    Real.sqrt_sq (norm_nonneg u)]

private theorem summable_abs_coeffs_oneD {L : ℝ} [Fact (0 < L)] (u : H1Per L) :
    Summable (fun k : Fin 1 → ℤ ↦ |torusCosCoeff u.val k| + |torusSinCoeff u.val k|) ∧
      ∑' k : Fin 1 → ℤ, (|torusCosCoeff u.val k| + |torusSinCoeff u.val k|) ≤
        Real.sqrt (2 * (∑' k : Fin 1 → ℤ, (1 + periodicFreqSq L k)⁻¹) / L) * ‖u‖ := by
  simpa using summable_abs_coeffs_tail_oneD u ∅

private theorem abs_evalTorus_term_le {L : ℝ} (u : H1Per L) (z : UnitAddTorus (Fin 1))
    (k : Fin 1 → ℤ) :
    |torusCosCoeff u.val k * (mFourier k z).re - torusSinCoeff u.val k * (mFourier k z).im| ≤
      |torusCosCoeff u.val k| + |torusSinCoeff u.val k| := by
  have hre : |(mFourier k z).re| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans_eq (norm_mFourier_apply k z)
  have him : |(mFourier k z).im| ≤ 1 :=
    (Complex.abs_im_le_norm _).trans_eq (norm_mFourier_apply k z)
  calc |torusCosCoeff u.val k * (mFourier k z).re - torusSinCoeff u.val k * (mFourier k z).im|
      ≤ |torusCosCoeff u.val k| * |(mFourier k z).re| +
          |torusSinCoeff u.val k| * |(mFourier k z).im| := by
        rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
    _ ≤ |torusCosCoeff u.val k| * 1 + |torusSinCoeff u.val k| * 1 := by gcongr
    _ = _ := by ring

/-- Absolute summability of the 1D Fourier series defining `evalTorus u z`. -/
theorem summable_evalTorus_terms {L : ℝ} [Fact (0 < L)] (u : H1Per L)
    (z : UnitAddTorus (Fin 1)) :
    Summable fun k : Fin 1 → ℤ ↦
      torusCosCoeff u.val k * (mFourier k z).re - torusSinCoeff u.val k * (mFourier k z).im :=
  Summable.of_norm_bounded (summable_abs_coeffs_oneD u).1 fun k ↦ by
    rw [Real.norm_eq_abs]; exact abs_evalTorus_term_le u z k

/-- Uniform sup-norm bound for `evalTorus`: `|evalTorus u z| ≤ C * ‖u‖`. -/
theorem exists_sup_bound_evalTorus (L : ℝ) [hL : Fact (0 < L)] :
    ∃ C > 0, ∀ (u : H1Per L) (z : UnitAddTorus (Fin 1)), |evalTorus u z| ≤ C * ‖u‖ := by
  let S1 : ℝ := ∑' k : Fin 1 → ℤ, (1 + periodicFreqSq L k)⁻¹
  have hS1_pos : 0 < S1 := lt_of_lt_of_le
    (by simp : (0 : ℝ) < (1 + periodicFreqSq (d := 1) L 0)⁻¹)
    ((summable_inv_one_add_periodicFreqSq_oneD hL.out).le_tsum 0 fun _ _ ↦
      inv_nonneg.2 (le_trans zero_le_one (one_le_one_add_periodicFreqSq L _)))
  refine ⟨Real.sqrt (2 * S1 / L), Real.sqrt_pos.2 (div_pos (mul_pos zero_lt_two hS1_pos) hL.out),
    fun u z ↦ ?_⟩
  obtain ⟨hsum, hbd⟩ := summable_abs_coeffs_oneD u
  rw [evalTorus_def, ← Real.norm_eq_abs]
  exact (tsum_of_norm_bounded hsum.hasSum fun k ↦ by
    rw [Real.norm_eq_abs]; exact abs_evalTorus_term_le u z k).trans hbd

/-- Uniform sup-norm bound for `eval1D`: $H^1_{\mathrm{per}}(\mathbb{T}_L) \hookrightarrow
L^\infty(\mathbb{R})$. -/
theorem exists_sup_bound_eval1D (L : ℝ) [Fact (0 < L)] :
    ∃ C > 0, ∀ (u : H1Per L) (x : ℝ), |eval1D u x| ≤ C * ‖u‖ := by
  obtain ⟨C, hC, hbd⟩ := exists_sup_bound_evalTorus L
  exact ⟨C, hC, fun u x ↦ by rw [eval1D_eq_evalTorus]; exact hbd u (toTorus1 L x)⟩

/-- Continuity of `evalTorus u` on `UnitAddTorus (Fin 1)` (by the Weierstrass M-test). -/
theorem continuous_evalTorus {L : ℝ} [Fact (0 < L)] (u : H1Per L) :
    Continuous (evalTorus u) := by
  rw [show evalTorus u = fun z ↦ ∑' k : Fin 1 → ℤ,
      (torusCosCoeff u.val k * (mFourier k z).re - torusSinCoeff u.val k * (mFourier k z).im) from
    funext fun z ↦ evalTorus_def u z]
  exact continuous_tsum (fun k ↦ by fun_prop) (summable_abs_coeffs_oneD u).1
    (fun k z ↦ by rw [Real.norm_eq_abs]; exact abs_evalTorus_term_le u z k)

/-- Continuity of `eval1D u` on `ℝ`. -/
theorem continuous_eval1D {L : ℝ} [Fact (0 < L)] (u : H1Per L) :
    Continuous (eval1D u) := by
  rw [show eval1D u = evalTorus u ∘ toTorus1 L from funext fun x ↦ eval1D_eq_evalTorus u x]
  exact (continuous_evalTorus u).comp (continuous_toTorus1 L)

private theorem ne_neg_of_ne_zero_oneD {k : Fin 1 → ℤ} (hk : k ≠ 0) : k ≠ -k := fun h ↦
  hk (funext fun i ↦ eq_zero_of_neg_eq (by simpa only [Pi.neg_apply] using (congrFun h i).symm))

private theorem torusCoeff_realMode_oneD (c s : ℝ) (k n : Fin 1 → ℤ) :
    let f : UnitAddTorus (Fin 1) → ℝ := fun x ↦ c * (mFourier k x).re - s * (mFourier k x).im
    torusCosCoeff f n =
      (if n = k then c / 2 + (if k = 0 then c / 2 else 0) else if n = -k then c / 2 else 0) ∧
    torusSinCoeff f n =
      (if n = k then (if k = 0 then 0 else s / 2) else if n = -k then -s / 2 else 0) := by
  intro f
  have hsplit (x : UnitAddTorus (Fin 1)) :
      ((f x : ℝ) : ℂ) = (((c : ℂ) + (s : ℂ) * I) * mFourier k x +
        ((c : ℂ) - (s : ℂ) * I) * mFourier (-k) x) / 2 := by
    have hre : (mFourier (-k) x).re = (mFourier k x).re := by rw [mFourier_neg]; simp
    have him : (mFourier (-k) x).im = -(mFourier k x).im := by rw [mFourier_neg]; simp
    apply Complex.ext
    · change c * (mFourier k x).re - s * (mFourier k x).im = _
      simp [Complex.mul_re, Complex.add_re, Complex.sub_re, hre, him]
    · simp [Complex.mul_im, Complex.add_im, Complex.sub_im, hre, him]; ring
  have hint : Integrable (fun x : UnitAddTorus (Fin 1) ↦ mFourier (-n) x * ((f x : ℝ) : ℂ)) :=
    ((mFourier (-n)).continuous.mul (Complex.continuous_ofReal.comp (by dsimp [f]; fun_prop))
      ).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hpair : ∫ x : UnitAddTorus (Fin 1), mFourier (-n) x * ((f x : ℝ) : ℂ) =
      (((c : ℂ) + (s : ℂ) * I) * (if n = k then (1 : ℂ) else 0) +
        ((c : ℂ) - (s : ℂ) * I) * (if n = -k then (1 : ℂ) else 0)) / 2 := by
    have hfun : (fun x : UnitAddTorus (Fin 1) ↦ mFourier (-n) x * ((f x : ℝ) : ℂ)) =
        fun x ↦ ((((c : ℂ) + (s : ℂ) * I) * mFourier (-n + k) x) +
          (((c : ℂ) - (s : ℂ) * I) * mFourier (-n + -k) x)) / 2 := by
      funext x; rw [hsplit x, mFourier_add, mFourier_add]; ring
    have h1 : (-n + k = 0) ↔ n = k := ⟨neg_add_eq_zero.1, fun h ↦ by simp [h]⟩
    have h2 : (-n + -k = 0) ↔ n = -k := ⟨neg_add_eq_zero.1, fun h ↦ by simp [h]⟩
    have hint1 : Integrable (fun x : UnitAddTorus (Fin 1) ↦
        ((c : ℂ) + (s : ℂ) * I) * mFourier (-n + k) x) :=
      (show Continuous fun x ↦ ((c : ℂ) + (s : ℂ) * I) * mFourier (-n + k) x by fun_prop
        ).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hint2 : Integrable (fun x : UnitAddTorus (Fin 1) ↦
        ((c : ℂ) - (s : ℂ) * I) * mFourier (-n + -k) x) :=
      (show Continuous fun x ↦ ((c : ℂ) - (s : ℂ) * I) * mFourier (-n + -k) x by fun_prop
        ).integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [hfun, integral_div, integral_add hint1 hint2,
      integral_const_mul, integral_const_mul, TauCeti.UnitAddTorus.integral_mFourier,
      TauCeti.UnitAddTorus.integral_mFourier, if_congr h1 rfl rfl, if_congr h2 rfl rfl]
  have hcos_re : torusCosCoeff f n =
      (∫ x : UnitAddTorus (Fin 1), mFourier (-n) x * ((f x : ℝ) : ℂ)).re := by
    rw [torusCosCoeff_def, show (∫ x, mFourier (-n) x * ((f x : ℝ) : ℂ)).re =
        Complex.reCLM (∫ x, mFourier (-n) x * ((f x : ℝ) : ℂ)) from rfl,
      ← Complex.reCLM.integral_comp_comm hint]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp [Complex.mul_re])
  have hsin_im : torusSinCoeff f n =
      (∫ x : UnitAddTorus (Fin 1), mFourier (-n) x * ((f x : ℝ) : ℂ)).im := by
    rw [torusSinCoeff_def, show (∫ x, mFourier (-n) x * ((f x : ℝ) : ℂ)).im =
        Complex.imCLM (∫ x, mFourier (-n) x * ((f x : ℝ) : ℂ)) from rfl,
      ← Complex.imCLM.integral_comp_comm hint]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp [Complex.mul_im])
  constructor
  · rw [hcos_re, hpair]
    by_cases hnk : n = k
    · subst hnk; by_cases hk0 : n = 0 <;> [subst hk0; skip] <;> simp [*, ne_neg_of_ne_zero_oneD]
    · by_cases hnnk : n = -k <;> [subst hnnk; skip] <;> simp [*]
  · rw [hsin_im, hpair]
    by_cases hnk : n = k
    · subst hnk; by_cases hk0 : n = 0 <;> [subst hk0; skip] <;> simp [*, ne_neg_of_ne_zero_oneD]
    · by_cases hnnk : n = -k <;> [subst hnnk; skip] <;> simp [*]

private theorem continuous_weighted_integral_C0 (w : UnitAddTorus (Fin 1) → ℝ)
    (hw : Continuous w) (hwb : ∀ x, |w x| ≤ 1) :
    Continuous fun f : C(UnitAddTorus (Fin 1), ℝ) ↦ ∫ x : UnitAddTorus (Fin 1), w x • f x := by
  let φ : C(UnitAddTorus (Fin 1), ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ ∫ x, w x • f x
      map_add' := fun f g ↦ by
        simp only [ContinuousMap.coe_add, Pi.add_apply, smul_add]
        exact integral_add
          ((hw.smul f.continuous).integrable_of_hasCompactSupport (.of_compactSpace _))
          ((hw.smul g.continuous).integrable_of_hasCompactSupport (.of_compactSpace _))
      map_smul' := fun c f ↦ by
        simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_comm _ c, integral_smul,
          RingHom.id_apply] }
  exact (φ.mkContinuous 1 fun f ↦ by
    rw [one_mul]
    calc ‖∫ x, w x • f x‖ ≤ ∫ x, ‖w x • f x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _x : UnitAddTorus (Fin 1), ‖f‖ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          (integrable_const _) (Filter.Eventually.of_forall fun x ↦ by
            change ‖w x • f x‖ ≤ ‖f‖; rw [norm_smul, Real.norm_eq_abs]
            calc |w x| * ‖f x‖ ≤ 1 * ‖f‖ :=
              mul_le_mul (hwb x) (ContinuousMap.norm_coe_le_norm f x) (norm_nonneg _) zero_le_one
              _ = ‖f‖ := one_mul _)
      _ = ‖f‖ := by simp).continuous

/-- `evalTorus u` agrees almost everywhere with the underlying $L^2$ function `u.val`. -/
theorem evalTorus_ae_eq {L : ℝ} [hL : Fact (0 < L)] (u : H1Per L) :
    (u.val : UnitAddTorus (Fin 1) → ℝ) =ᵐ[periodicBoxMeasure 1 L] evalTorus u := by
  let term : (Fin 1 → ℤ) → C(UnitAddTorus (Fin 1), ℝ) := fun k ↦
    ⟨fun x ↦ torusCosCoeff u.val k * (mFourier k x).re -
      torusSinCoeff u.val k * (mFourier k x).im, by fun_prop⟩
  have hterm_sum : Summable term :=
    Summable.of_norm_bounded (summable_abs_coeffs_oneD u).1 fun k ↦ by
      rw [ContinuousMap.norm_le _ (by positivity)]; exact fun x ↦ abs_evalTorus_term_le u x k
  let uCont : C(UnitAddTorus (Fin 1), ℝ) := ∑' k : Fin 1 → ℤ, term k
  have huCont_eq : (uCont : UnitAddTorus (Fin 1) → ℝ) = evalTorus u := funext fun z ↦ by
    rw [evalTorus_def]
    exact ((hterm_sum.hasSum.map (ContinuousMap.evalCLM ℝ z).toAddMonoidHom
      (ContinuousMap.evalCLM ℝ z).continuous).tsum_eq).symm
  have huCont_memLp : MemLp (uCont : UnitAddTorus (Fin 1) → ℝ) 2 (periodicBoxMeasure 1 L) :=
    uCont.continuous.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hu_eq_lp : u.val = huCont_memLp.toLp (uCont : UnitAddTorus (Fin 1) → ℝ) := by
    refine eq_of_torusCoeff_eq_periodic hL.out (fun n ↦ ?_) (fun n ↦ ?_)
    · rw [torusCosCoeff_congr_ae ((ae_periodicBoxMeasure_iff hL.out).1 huCont_memLp.coeFn_toLp)]
      let φ : C(UnitAddTorus (Fin 1), ℝ) →+ ℝ :=
        ⟨⟨fun f ↦ torusCosCoeff (f : UnitAddTorus (Fin 1) → ℝ) n, by simp [torusCosCoeff_def]⟩,
          fun f g ↦ torusCosCoeff_add
            (f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
            (g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)) n⟩
      have hφ_cont : Continuous φ := by
        convert continuous_weighted_integral_C0 (fun x ↦ (mFourier (-n) x).re) (by fun_prop)
          fun x ↦ (Complex.abs_re_le_norm _).trans_eq (norm_mFourier_apply _ x) using 1
        funext f; exact torusCosCoeff_def (f : UnitAddTorus (Fin 1) → ℝ) n
      symm; change φ (∑' k, term k) = _
      rw [← (hterm_sum.hasSum.map φ hφ_cont).tsum_eq,
        tsum_eq_sum (s := {n, -n}) fun k hk ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          change torusCosCoeff (fun x ↦ torusCosCoeff u.val k * (mFourier k x).re -
            torusSinCoeff u.val k * (mFourier k x).im) n = 0
          rw [(torusCoeff_realMode_oneD _ _ k n).1]
          simp [Ne.symm hk.1, show n ≠ -k from fun h ↦ hk.2 (by rw [h, neg_neg])]]
      by_cases hn0 : n = 0
      · subst hn0
        rw [show ({(0 : Fin 1 → ℤ), -0} : Finset (Fin 1 → ℤ)) = {0} by simp, Finset.sum_singleton]
        change torusCosCoeff (fun x ↦ torusCosCoeff u.val 0 * (mFourier 0 x).re -
          torusSinCoeff u.val 0 * (mFourier 0 x).im) 0 = _
        rw [(torusCoeff_realMode_oneD _ _ 0 0).1]; simp
      · have hne := ne_neg_of_ne_zero_oneD hn0; rw [Finset.sum_pair hne]
        change torusCosCoeff (fun x ↦ torusCosCoeff u.val n * (mFourier n x).re -
            torusSinCoeff u.val n * (mFourier n x).im) n +
          torusCosCoeff (fun x ↦ torusCosCoeff u.val (-n) * (mFourier (-n) x).re -
            torusSinCoeff u.val (-n) * (mFourier (-n) x).im) n = _
        rw [(torusCoeff_realMode_oneD _ _ n n).1, (torusCoeff_realMode_oneD _ _ (-n) n).1]
        simp [hn0, hne, torusCosCoeff_neg]
    · rw [torusSinCoeff_congr_ae ((ae_periodicBoxMeasure_iff hL.out).1 huCont_memLp.coeFn_toLp)]
      let φ : C(UnitAddTorus (Fin 1), ℝ) →+ ℝ :=
        ⟨⟨fun f ↦ torusSinCoeff (f : UnitAddTorus (Fin 1) → ℝ) n, by simp [torusSinCoeff_def]⟩,
          fun f g ↦ torusSinCoeff_add
            (f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
            (g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)) n⟩
      have hφ_cont : Continuous φ := by
        convert continuous_weighted_integral_C0 (fun x ↦ (mFourier (-n) x).im) (by fun_prop)
          fun x ↦ (Complex.abs_im_le_norm _).trans_eq (norm_mFourier_apply _ x) using 1
        funext f; exact torusSinCoeff_def (f : UnitAddTorus (Fin 1) → ℝ) n
      symm; change φ (∑' k, term k) = _
      rw [← (hterm_sum.hasSum.map φ hφ_cont).tsum_eq,
        tsum_eq_sum (s := {n, -n}) fun k hk ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          change torusSinCoeff (fun x ↦ torusCosCoeff u.val k * (mFourier k x).re -
            torusSinCoeff u.val k * (mFourier k x).im) n = 0
          rw [(torusCoeff_realMode_oneD _ _ k n).2]
          simp [Ne.symm hk.1, show n ≠ -k from fun h ↦ hk.2 (by rw [h, neg_neg])]]
      by_cases hn0 : n = 0
      · subst hn0
        rw [show ({(0 : Fin 1 → ℤ), -0} : Finset (Fin 1 → ℤ)) = {0} by simp, Finset.sum_singleton]
        change torusSinCoeff (fun x ↦ torusCosCoeff u.val 0 * (mFourier 0 x).re -
          torusSinCoeff u.val 0 * (mFourier 0 x).im) 0 = _
        rw [(torusCoeff_realMode_oneD _ _ 0 0).2]; simp [torusSinCoeff_zero]
      · have hne := ne_neg_of_ne_zero_oneD hn0; rw [Finset.sum_pair hne]
        change torusSinCoeff (fun x ↦ torusCosCoeff u.val n * (mFourier n x).re -
            torusSinCoeff u.val n * (mFourier n x).im) n +
          torusSinCoeff (fun x ↦ torusCosCoeff u.val (-n) * (mFourier (-n) x).re -
            torusSinCoeff u.val (-n) * (mFourier (-n) x).im) n = _
        rw [(torusCoeff_realMode_oneD _ _ n n).2, (torusCoeff_realMode_oneD _ _ (-n) n).2]
        simp [hn0, hne, torusSinCoeff_neg]
  rw [hu_eq_lp, ← huCont_eq]
  exact huCont_memLp.coeFn_toLp

/-- Additivity of `eval1D`. -/
theorem eval1D_add {L : ℝ} [hL : Fact (0 < L)] (u v : H1Per L) (x : ℝ) :
    eval1D (u + v) x = eval1D u x + eval1D v x := by
  rw [eval1D_def, eval1D_def, eval1D_def,
    ← (summable_evalTorus_terms u (toTorus1 L x)).tsum_add
      (summable_evalTorus_terms v (toTorus1 L x))]
  exact tsum_congr fun k ↦ by
    rw [PeriodicSobolev.val_add, torusCosCoeff_add_periodic hL.out,
      torusSinCoeff_add_periodic hL.out]; ring

/-- Scalar multiplication of `eval1D`. -/
theorem eval1D_smul {L : ℝ} [hL : Fact (0 < L)] (c : ℝ) (u : H1Per L) (x : ℝ) :
    eval1D (c • u) x = c * eval1D u x := by
  rw [eval1D_def, eval1D_def, ← tsum_mul_left]
  exact tsum_congr fun k ↦ by
    rw [PeriodicSobolev.val_smul, torusCosCoeff_smul_periodic hL.out,
      torusSinCoeff_smul_periodic hL.out]; ring

/-- `eval1D` vanishes on `0`. -/
@[simp]
theorem eval1D_zero {L : ℝ} [hL : Fact (0 < L)] (x : ℝ) : eval1D (0 : H1Per L) x = 0 := by
  rw [eval1D_def]
  have h0 : ∀ k : Fin 1 → ℤ, torusCosCoeff (0 : H1Per L).val k * (mFourier k (toTorus1 L x)).re -
      torusSinCoeff (0 : H1Per L).val k * (mFourier k (toTorus1 L x)).im = 0 := fun k ↦ by
    rw [PeriodicSobolev.val_zero, torusCosCoeff_zero_periodic hL.out,
      torusSinCoeff_zero_periodic hL.out]; ring
  simp only [h0, tsum_zero]

/-- Negation of `eval1D`. -/
theorem eval1D_neg {L : ℝ} [Fact (0 < L)] (u : H1Per L) (x : ℝ) : eval1D (-u) x = -eval1D u x := by
  simpa only [neg_one_smul, neg_one_mul] using eval1D_smul (-1) u x

/-- Subtraction of `eval1D`. -/
theorem eval1D_sub {L : ℝ} [Fact (0 < L)] (u v : H1Per L) (x : ℝ) :
    eval1D (u - v) x = eval1D u x - eval1D v x := by
  rw [sub_eq_add_neg, eval1D_add, eval1D_neg, sub_eq_add_neg]

private theorem mFourier_toTorus1_neg {L : ℝ} (k : Fin 1 → ℤ) (x : ℝ) :
    mFourier k (toTorus1 L (-x)) = star (mFourier k (toTorus1 L x)) := by
  simp only [toTorus1_def, TauCeti.UnitAddTorus.mFourier_coe_apply, Fin.sum_univ_one,
    Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_div₀, map_intCast,
    Complex.ofReal_neg, Complex.ofReal_div]
  ring

/-- `eval1D` of an even $H^1_{\mathrm{per}}$ function is even on `ℝ`. -/
theorem eval1D_even_of_isEvenL2 {L : ℝ} {u : H1Per L}
    (hu : IsEvenL2 u.val) (x : ℝ) : eval1D u (-x) = eval1D u x := by
  rw [eval1D_def, eval1D_def]
  exact tsum_congr fun k ↦ by rw [(isEvenL2_def u.val).1 hu k, mFourier_toTorus1_neg]; simp

/-- `eval1D` of an odd $H^1_{\mathrm{per}}$ function is odd on `ℝ`. -/
theorem eval1D_odd_of_isOddL2 {L : ℝ} {u : H1Per L}
    (hu : IsOddL2 u.val) (x : ℝ) : eval1D u (-x) = -eval1D u x := by
  rw [eval1D_def, eval1D_def, ← tsum_neg]
  exact tsum_congr fun k ↦ by rw [(isOddL2_def u.val).1 hu k, mFourier_toTorus1_neg]; simp

/-- Every odd $H^1_{\mathrm{per}}$ function vanishes at `0`. -/
theorem eval1D_odd_zero {L : ℝ} {u : H1Per L} (hu : IsOddL2 u.val) :
    eval1D u 0 = 0 := by
  have h := eval1D_odd_of_isOddL2 hu 0; rw [neg_zero] at h; linarith

/-- Every odd $H^1_{\mathrm{per}}$ function vanishes at the half-period `L / 2`. -/
theorem eval1D_odd_half_period {L : ℝ} [hL : Fact (0 < L)] {u : H1Per L} (hu : IsOddL2 u.val) :
    eval1D u (L / 2) = 0 := by
  have hper : eval1D u (L / 2) = eval1D u (-(L / 2)) := by
    have h := eval1D_periodic hL.out.ne' u (-(L / 2))
    rwa [show -(L / 2) + L = L / 2 by ring] at h
  linarith [eval1D_odd_of_isOddL2 hu (L / 2)]

/-- $L^2$-norm bound on individual real Fourier coefficients in 1D:
$|a_k(w)|, |b_k(w)| \le \|w\|_{L^2_{\mathrm{per}}} / \sqrt{L}$. -/
theorem abs_torusCoeff_le_norm_div_sqrt {L : ℝ} (hL : 0 < L) (w : L2Per L)
    (k : Fin 1 → ℤ) :
    |torusCosCoeff w k| ≤ ‖w‖ / Real.sqrt L ∧ |torusSinCoeff w k| ≤ ‖w‖ / Real.sqrt L := by
  have hts := hasSum_norm_sq_periodicBoxMeasure hL w
  have hle : L * (torusCosCoeff w k ^ 2 + torusSinCoeff w k ^ 2) ≤ ‖w‖ ^ 2 := by
    have h1 := hts.summable.le_tsum k fun _ _ ↦ by positivity
    rw [hts.tsum_eq, pow_one] at h1; exact h1
  refine ⟨?_, ?_⟩ <;> rw [le_div_iff₀ (Real.sqrt_pos.2 hL)]
  · have hsq : (|torusCosCoeff w k| * Real.sqrt L) ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [mul_pow, sq_abs, Real.sq_sqrt hL.le]; nlinarith [sq_nonneg (torusSinCoeff w k)]
    nlinarith [abs_nonneg (torusCosCoeff w k), Real.sqrt_nonneg L, norm_nonneg w]
  · have hsq : (|torusSinCoeff w k| * Real.sqrt L) ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [mul_pow, sq_abs, Real.sq_sqrt hL.le]; nlinarith [sq_nonneg (torusCosCoeff w k)]
    nlinarith [abs_nonneg (torusSinCoeff w k), Real.sqrt_nonneg L, norm_nonneg w]

/-- Compact embedding $H^1_{\mathrm{per}}(\mathbb{T}_L) \hookrightarrow C^0_{\mathrm{per}}$:
an $H^1$-bounded sequence converging strongly in $L^2_{\mathrm{per}}$ converges uniformly on
`ℝ`. -/
theorem tendsto_eval1D_uniform_of_bounded_tendsto_L2 {L : ℝ} [hL : Fact (0 < L)]
    {u : ℕ → H1Per L} {uStar : H1Per L} {M : ℝ} (hM : ∀ n, ‖u n‖ ≤ M)
    (hL2 : Tendsto (fun n ↦ PeriodicSobolev.toL2 (u n)) atTop
      (𝓝 (PeriodicSobolev.toL2 uStar))) :
    ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ x : ℝ, |eval1D (u n) x - eval1D uStar x| < ε := by
  intro ε hε
  have hLpos : 0 < L := hL.out
  let B : ℝ := max M 0 + ‖uStar‖ + 1
  have hB_pos : 0 < B := by positivity
  have hdiff_bd (n : ℕ) : ‖u n - uStar‖ ≤ B :=
    (norm_sub_le _ _).trans (by dsimp [B]; linarith [hM n, le_max_left M 0])
  have hinv_sum := summable_inv_one_add_periodicFreqSq_oneD hLpos
  let δ : ℝ := L * (ε / (4 * B)) ^ 2 / 2
  have hinv_tend : Tendsto (fun s : Finset (Fin 1 → ℤ) ↦ ∑ k ∈ s, (1 + periodicFreqSq L k)⁻¹)
      atTop (𝓝 (∑' k : Fin 1 → ℤ, (1 + periodicFreqSq L k)⁻¹)) := hinv_sum.hasSum
  obtain ⟨S, hS⟩ := Metric.tendsto_atTop.1 hinv_tend δ (by positivity)
  have htail_nn (k : Fin 1 → ℤ) :
      0 ≤ if k ∈ S then (0 : ℝ) else (1 + periodicFreqSq L k)⁻¹ := by
    split_ifs
    · exact le_rfl
    · exact inv_nonneg.2 (le_trans zero_le_one (one_le_one_add_periodicFreqSq L k))
  have htail_inv : (∑' k : Fin 1 → ℤ, if k ∈ S then 0 else (1 + periodicFreqSq L k)⁻¹) < δ := by
    have hS0 := hS S le_rfl; rw [Real.dist_eq, abs_lt] at hS0
    have hfin : HasSum (fun k : Fin 1 → ℤ ↦ if k ∈ S then (1 + periodicFreqSq L k)⁻¹ else 0)
        (∑ k ∈ S, (1 + periodicFreqSq L k)⁻¹) := by
      have h : HasSum (fun k : Fin 1 → ℤ ↦ if k ∈ S then (1 + periodicFreqSq L k)⁻¹ else 0)
          (∑ k ∈ S, if k ∈ S then (1 + periodicFreqSq L k)⁻¹ else 0) :=
        hasSum_sum_of_ne_finset_zero (s := S) (fun k hk ↦ by simp [hk])
      simpa only [Finset.sum_ite_mem, Finset.inter_self] using h
    have htail_sum : Summable (fun k : Fin 1 → ℤ ↦
        if k ∈ S then 0 else (1 + periodicFreqSq L k)⁻¹) :=
      Summable.of_nonneg_of_le htail_nn (fun k ↦ by
        split_ifs
        · exact inv_nonneg.2 (le_trans zero_le_one (one_le_one_add_periodicFreqSq L k))
        · exact le_rfl) hinv_sum
    have hadd : HasSum (fun k : Fin 1 → ℤ ↦ (1 + periodicFreqSq L k)⁻¹)
        ((∑ k ∈ S, (1 + periodicFreqSq L k)⁻¹) +
          ∑' k : Fin 1 → ℤ, if k ∈ S then 0 else (1 + periodicFreqSq L k)⁻¹) :=
      (hfin.add htail_sum.hasSum).congr_fun fun k ↦ by by_cases hk : k ∈ S <;> simp [hk]
    linarith [hadd.unique hinv_sum.hasSum]
  have htail_bd : Real.sqrt (2 * (∑' k : Fin 1 → ℤ,
      if k ∈ S then 0 else (1 + periodicFreqSq L k)⁻¹) / L) * B < ε / 2 := by
    have hsq : 2 * (∑' k : Fin 1 → ℤ,
        if k ∈ S then 0 else (1 + periodicFreqSq L k)⁻¹) / L < (ε / (4 * B)) ^ 2 := by
      rw [div_lt_iff₀ hLpos]; linarith [show 2 * δ = (ε / (4 * B)) ^ 2 * L by dsimp [δ]; ring]
    have hsqrt : Real.sqrt (2 * (∑' k : Fin 1 → ℤ,
        if k ∈ S then 0 else (1 + periodicFreqSq L k)⁻¹) / L) < ε / (4 * B) :=
      (Real.sqrt_lt_sqrt (div_nonneg (mul_nonneg zero_le_two (tsum_nonneg htail_nn)) hLpos.le)
        hsq).trans_eq (Real.sqrt_sq (by positivity))
    calc _ < (ε / (4 * B)) * B := mul_lt_mul_of_pos_right hsqrt hB_pos
      _ = ε / 4 := by field_simp [hB_pos.ne']
      _ < ε / 2 := by linarith
  let η : ℝ := ε * Real.sqrt L / (4 * ((S.card : ℝ) + 1))
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hL2 η (by positivity)
  refine ⟨N, fun n hn x ↦ ?_⟩
  let d : H1Per L := u n - uStar
  rw [← eval1D_sub, eval1D_def]
  let f : (Fin 1 → ℤ) → ℝ := fun k ↦
    torusCosCoeff d.val k * (mFourier k (toTorus1 L x)).re -
    torusSinCoeff d.val k * (mFourier k (toTorus1 L x)).im
  have hfin_f : HasSum (fun k : Fin 1 → ℤ ↦ if k ∈ S then f k else 0) (∑ k ∈ S, f k) := by
    have h : HasSum (fun k : Fin 1 → ℤ ↦ if k ∈ S then f k else 0)
        (∑ k ∈ S, if k ∈ S then f k else 0) :=
      hasSum_sum_of_ne_finset_zero (s := S) (fun k hk ↦ by simp [hk])
    simpa only [Finset.sum_ite_mem, Finset.inter_self] using h
  obtain ⟨htail_abs_sum, htail_abs_bd⟩ := summable_abs_coeffs_tail_oneD d S
  have htail_f_sum : Summable (fun k : Fin 1 → ℤ ↦ if k ∈ S then 0 else f k) :=
    Summable.of_norm_bounded htail_abs_sum fun k ↦ by
      split_ifs
      · simp
      · rw [Real.norm_eq_abs]; exact abs_evalTorus_term_le d (toTorus1 L x) k
  have hf_split : ∑' k : Fin 1 → ℤ, f k =
      (∑ k ∈ S, f k) + ∑' k : Fin 1 → ℤ, (if k ∈ S then 0 else f k) :=
    (((hfin_f.add htail_f_sum.hasSum).congr_fun fun k ↦ by
      by_cases hk : k ∈ S <;> simp [hk, f]).unique
      (summable_evalTorus_terms d (toTorus1 L x)).hasSum).symm
  have hd_lt : ‖d.val‖ < η := by
    have hdist := hN n hn; rw [dist_eq_norm] at hdist
    simpa only [d, PeriodicSobolev.val_sub, PeriodicSobolev.toL2_apply] using hdist
  have hfin_lt : |∑ k ∈ S, f k| < ε / 2 := by
    calc |∑ k ∈ S, f k|
        ≤ ∑ k ∈ S, |f k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ S, (|torusCosCoeff d.val k| + |torusSinCoeff d.val k|) :=
          Finset.sum_le_sum fun k _ ↦ abs_evalTorus_term_le d (toTorus1 L x) k
      _ ≤ ∑ _k ∈ S, (2 * (‖d.val‖ / Real.sqrt L)) := Finset.sum_le_sum fun k _ ↦ by
          have ⟨hc, hs⟩ := abs_torusCoeff_le_norm_div_sqrt hLpos d.val k; linarith
      _ = (S.card : ℝ) * (2 * (‖d.val‖ / Real.sqrt L)) := by simp
      _ ≤ ((S.card : ℝ) + 1) * (2 * (‖d.val‖ / Real.sqrt L)) := by gcongr; linarith
      _ < ((S.card : ℝ) + 1) * (2 * (η / Real.sqrt L)) := by gcongr
      _ = ε / 2 := by
          dsimp [η]; have hsq : Real.sqrt L ≠ 0 := (Real.sqrt_pos.2 hLpos).ne'
          have hcard : (S.card : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hsq, hcard]; ring
  have htail_lt : |∑' k : Fin 1 → ℤ, (if k ∈ S then 0 else f k)| < ε / 2 := by
    have h1 : |∑' k : Fin 1 → ℤ, (if k ∈ S then 0 else f k)| ≤
        ∑' k : Fin 1 → ℤ,
          (if k ∈ S then 0 else |torusCosCoeff d.val k| + |torusSinCoeff d.val k|) := by
      rw [← Real.norm_eq_abs]
      exact tsum_of_norm_bounded htail_abs_sum.hasSum fun k ↦ by
        split_ifs
        · simp
        · rw [Real.norm_eq_abs]; exact abs_evalTorus_term_le d (toTorus1 L x) k
    exact lt_of_le_of_lt (h1.trans (htail_abs_bd.trans
      (mul_le_mul_of_nonneg_left (hdiff_bd n) (Real.sqrt_nonneg _)))) htail_bd
  change |∑' k : Fin 1 → ℤ, f k| < ε
  rw [hf_split]
  linarith [abs_add_le (∑ k ∈ S, f k) (∑' k : Fin 1 → ℤ, if k ∈ S then 0 else f k)]

private theorem norm_fst_snd_le_prodH1 {L : ℝ} [Fact (0 < L)] (w : ProdH1Per L) :
    ‖w.ofLp.1‖ ≤ ‖w‖ ∧ ‖w.ofLp.2‖ ≤ ‖w‖ := by
  have hsq : ‖w‖ ^ 2 = ‖w.ofLp.1‖ ^ 2 + ‖w.ofLp.2‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 w
  exact ⟨by nlinarith [norm_nonneg w, norm_nonneg w.ofLp.1, sq_nonneg ‖w.ofLp.2‖],
    by nlinarith [norm_nonneg w, norm_nonneg w.ofLp.2, sq_nonneg ‖w.ofLp.1‖]⟩

/-- Strong continuity of the $L^{\alpha+2}$ constraint integral `lpPowerIntegral` along
$\mathbb{H}^1_{\mathrm{per}}$-bounded, $\mathbb{L}^2_{\mathrm{per}}$-convergent sequences. -/
theorem tendsto_lpPowerIntegral_of_bounded_tendsto_L2 {L α : ℝ} [hL : Fact (0 < L)]
    (hα : 0 < α) {u : ℕ → ProdH1Per L} {uStar : ProdH1Per L} {M : ℝ}
    (hM : ∀ n, ‖u n‖ ≤ M)
    (hL2 : Tendsto (fun n ↦ prodH1ToL2 L (u n)) atTop (𝓝 (prodH1ToL2 L uStar))) :
    Tendsto (fun n ↦ lpPowerIntegral L α (u n)) atTop (𝓝 (lpPowerIntegral L α uStar)) := by
  have hLpos : 0 < L := hL.out
  have hM1 (n : ℕ) : ‖(u n).ofLp.1‖ ≤ M := (norm_fst_snd_le_prodH1 (u n)).1.trans (hM n)
  have hM2 (n : ℕ) : ‖(u n).ofLp.2‖ ≤ M := (norm_fst_snd_le_prodH1 (u n)).2.trans (hM n)
  have hL2_1 : Tendsto (fun n ↦ PeriodicSobolev.toL2 (u n).ofLp.1) atTop
      (𝓝 (PeriodicSobolev.toL2 uStar.ofLp.1)) := by
    have hcont : Continuous (fun w : ProdL2Per L ↦ WithLp.fst w) :=
      continuous_fst.comp (WithLp.prodContinuousLinearEquiv 2 ℝ (L2Per L) (L2Per L)).continuous
    have hc := (hcont.tendsto _).comp hL2
    simp only [Function.comp_def, prodH1ToL2_fst] at hc
    simpa only [WithLp.ofLp_fst] using hc
  have hL2_2 : Tendsto (fun n ↦ PeriodicSobolev.toL2 (u n).ofLp.2) atTop
      (𝓝 (PeriodicSobolev.toL2 uStar.ofLp.2)) := by
    have hcont : Continuous (fun w : ProdL2Per L ↦ WithLp.snd w) :=
      continuous_snd.comp (WithLp.prodContinuousLinearEquiv 2 ℝ (L2Per L) (L2Per L)).continuous
    have hc := (hcont.tendsto _).comp hL2
    simp only [Function.comp_def, prodH1ToL2_snd] at hc
    simpa only [WithLp.ofLp_snd] using hc
  obtain ⟨C, hC_pos, hC_bd⟩ := exists_sup_bound_eval1D L
  let R : ℝ := C * (max M ‖uStar‖ + 1)
  let Φ : ℝ × ℝ → ℝ := fun p ↦ (p.1 ^ 2 + p.2 ^ 2) ^ ((α + 2) / 2)
  have hΦ_cont : Continuous Φ :=
    ((continuous_fst.pow 2).add (continuous_snd.pow 2)).rpow_const fun _ ↦ Or.inr (by linarith)
  have hunifΦ : UniformContinuousOn Φ (Metric.closedBall (0 : ℝ × ℝ) R) :=
    (isCompact_closedBall 0 R).uniformContinuousOn_of_continuous hΦ_cont.continuousOn
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.uniformContinuousOn_iff.1 hunifΦ (ε / (2 * L)) (by positivity)
  obtain ⟨N₁, hN₁⟩ := tendsto_eval1D_uniform_of_bounded_tendsto_L2 hM1 hL2_1 δ hδ_pos
  obtain ⟨N₂, hN₂⟩ := tendsto_eval1D_uniform_of_bounded_tendsto_L2 hM2 hL2_2 δ hδ_pos
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hmem (w : ProdH1Per L) (hw : ‖w‖ ≤ max M ‖uStar‖ + 1) (x : ℝ) :
      (eval1D w.ofLp.1 x, eval1D w.ofLp.2 x) ∈ Metric.closedBall (0 : ℝ × ℝ) R := by
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    simp only [Real.norm_eq_abs, max_le_iff]
    exact ⟨(hC_bd _ x).trans (mul_le_mul_of_nonneg_left
      ((norm_fst_snd_le_prodH1 w).1.trans hw) hC_pos.le),
      (hC_bd _ x).trans (mul_le_mul_of_nonneg_left
      ((norm_fst_snd_le_prodH1 w).2.trans hw) hC_pos.le)⟩
  have hpt (x : ℝ) :
      |Φ (eval1D (u n).ofLp.1 x, eval1D (u n).ofLp.2 x) -
        Φ (eval1D uStar.ofLp.1 x, eval1D uStar.ofLp.2 x)| < ε / (2 * L) := by
    have hdist : dist (eval1D (u n).ofLp.1 x, eval1D (u n).ofLp.2 x)
        (eval1D uStar.ofLp.1 x, eval1D uStar.ofLp.2 x) < δ := by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨by rw [Real.dist_eq]; exact hN₁ n (le_trans (le_max_left _ _) hn) x,
        by rw [Real.dist_eq]; exact hN₂ n (le_trans (le_max_right _ _) hn) x⟩
    simpa only [Real.dist_eq] using hδ _ (hmem (u n) (by linarith [hM n, le_max_left M ‖uStar‖]) x)
      _ (hmem uStar (by linarith [le_max_right M ‖uStar‖]) x) hdist
  have hcont_n : Continuous fun x ↦ Φ (eval1D (u n).ofLp.1 x, eval1D (u n).ofLp.2 x) :=
    hΦ_cont.comp ((continuous_eval1D _).prodMk (continuous_eval1D _))
  have hcont_s : Continuous fun x ↦ Φ (eval1D uStar.ofLp.1 x, eval1D uStar.ofLp.2 x) :=
    hΦ_cont.comp ((continuous_eval1D _).prodMk (continuous_eval1D _))
  rw [Real.dist_eq, lpPowerIntegral_def, lpPowerIntegral_def,
    ← intervalIntegral.integral_sub (hcont_n.intervalIntegrable 0 L)
      (hcont_s.intervalIntegrable 0 L)]
  have hle : ‖∫ x in (0 : ℝ)..L, (Φ (eval1D (u n).ofLp.1 x, eval1D (u n).ofLp.2 x) -
      Φ (eval1D uStar.ofLp.1 x, eval1D uStar.ofLp.2 x))‖ ≤ (ε / (2 * L)) * |L - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun x _ ↦ (hpt x).le
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos hLpos] at hle
  have hmul : ε / (2 * L) * L = ε / 2 := by field_simp [hLpos.ne']
  linarith

/-! ### 2. Integral Correspondence on `[0, L]` -/

/-- Integral correspondence between `periodicBoxMeasure 1 L` and interval integrals on `[0, L]`. -/
theorem integral_periodicBoxMeasure_eq_intervalIntegral {L : ℝ} (hL : 0 < L)
    (f : UnitAddTorus (Fin 1) → ℝ) :
    ∫ z, f z ∂(periodicBoxMeasure 1 L) = ∫ x in (0 : ℝ)..L, f (toTorus1 L x) := by
  rw [integral_periodicBoxMeasure_real hL.le, pow_one]
  let g : UnitAddCircle → ℝ := fun t ↦ f (fun _ ↦ t)
  have hvol : ∫ z : UnitAddTorus (Fin 1), f z = ∫ t : UnitAddCircle, g t := by
    have hcomp := (MeasureTheory.volume_preserving_funUnique (Fin 1) UnitAddCircle).integral_comp' g
    rw [← hcomp]; congr 1; funext z
    exact congrArg f (funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl)
  have hcircle : ∫ t : UnitAddCircle, g t = ∫ a in (0 : ℝ)..1, g (a : UnitAddCircle) := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    simpa only [zero_add] using (UnitAddCircle.integral_preimage (0 : ℝ) g).symm
  have hscale : ∫ x in (0 : ℝ)..L, f (toTorus1 L x) =
      L * ∫ a in (0 : ℝ)..1, g (a : UnitAddCircle) := by
    rw [show (fun x : ℝ ↦ f (toTorus1 L x)) = fun x : ℝ ↦ g ((x / L : ℝ) : UnitAddCircle) from
        funext fun x ↦ by simp only [g, toTorus1_def],
      intervalIntegral.integral_comp_div (f := fun a : ℝ ↦ g (a : UnitAddCircle)) hL.ne',
      zero_div, div_self hL.ne', smul_eq_mul]
  rw [hvol, hcircle, hscale]

/-- $L^2_{\mathrm{per}}$ inner product of two $H^1_{\mathrm{per}}$ functions as an interval
integral over `[0, L]`. -/
theorem inner_toL2_eq_intervalIntegral {L : ℝ} [hL : Fact (0 < L)] (u v : H1Per L) :
    ⟪PeriodicSobolev.toL2 u, PeriodicSobolev.toL2 v⟫_ℝ =
      ∫ x in (0 : ℝ)..L, eval1D u x * eval1D v x := by
  rw [L2.inner_def]
  have hae : (fun z : UnitAddTorus (Fin 1) ↦
      ⟪(PeriodicSobolev.toL2 u : UnitAddTorus (Fin 1) → ℝ) z,
        (PeriodicSobolev.toL2 v : UnitAddTorus (Fin 1) → ℝ) z⟫_ℝ) =ᵐ[periodicBoxMeasure 1 L]
      fun z ↦ evalTorus u z * evalTorus v z := by
    filter_upwards [evalTorus_ae_eq u, evalTorus_ae_eq v] with z hu hv
    simp only [PeriodicSobolev.toL2_apply, hu, hv, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [integral_congr_ae hae, integral_periodicBoxMeasure_eq_intervalIntegral hL.out]
  exact intervalIntegral.integral_congr fun x _ ↦ by
    rw [eval1D_eq_evalTorus, eval1D_eq_evalTorus]

/-- Potential inner product $\langle q u, v \rangle_{L^2}$ as an interval integral on `[0, L]`. -/
theorem inner_mulPotentialCLM_eq_intervalIntegral {L : ℝ} [hL : Fact (0 < L)]
    {q : ℝ → ℝ} (hq_cont : Continuous q) (hq_per : Function.Periodic q L) (u v : H1Per L) :
    ⟪mulPotentialCLM L q hq_cont hq_per (PeriodicSobolev.toL2 u),
        PeriodicSobolev.toL2 v⟫_ℝ =
      ∫ x in (0 : ℝ)..L, q x * eval1D u x * eval1D v x := by
  rw [L2.inner_def]
  have hae : (fun z : UnitAddTorus (Fin 1) ↦
      ⟪(mulPotentialCLM L q hq_cont hq_per (PeriodicSobolev.toL2 u) :
          UnitAddTorus (Fin 1) → ℝ) z,
        (PeriodicSobolev.toL2 v : UnitAddTorus (Fin 1) → ℝ) z⟫_ℝ) =ᵐ[periodicBoxMeasure 1 L]
      fun z ↦ liftPeriodicToTorus L q hq_per z * evalTorus u z * evalTorus v z := by
    filter_upwards [mulPotentialCLM_coeFn hq_cont hq_per (PeriodicSobolev.toL2 u),
      evalTorus_ae_eq u, evalTorus_ae_eq v] with z hq hu hv
    simp only [PeriodicSobolev.toL2_apply] at hq ⊢
    rw [hq, hu, hv]; simp only [RCLike.inner_apply, conj_trivial]; ring
  rw [integral_congr_ae hae, integral_periodicBoxMeasure_eq_intervalIntegral hL.out]
  exact intervalIntegral.integral_congr fun x _ ↦ by
    rw [liftPeriodicToTorus_toTorus1 hL.out.ne', eval1D_eq_evalTorus, eval1D_eq_evalTorus]

end Papers.arxiv_2310_03467

end
