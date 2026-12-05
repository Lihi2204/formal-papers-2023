/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hung-Hsu Chou, Holger Rauhut, Rachel Ward,
   "Robust Implicit Regularization via Weight Normalization", arXiv:2305.05448 (v4),
   https://arxiv.org/abs/2305.05448, DOI: https://doi.org/10.1093/imaiai/iaae022. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05448.Defs
import Papers.arxiv_2305_05448.Invariants
import Papers.arxiv_2305_05448.LojasiewiczTheorem
import Papers.arxiv_2305_05448.BasicDynamics
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Boundedness and Global Convergence for $L = 2$

This module formalizes Section 3.3 (`\ref{subsection:convergence for L=2}`) and
`\label{theorem:convergence}` of *Robust Implicit Regularization via Weight Normalization*
(`arXiv:2305.05448v4`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
using Łojasiewicz's gradient-flow convergence theorem from `LojasiewiczTheorem`:

- Uniform boundedness of $r(t)$ for $L \in \{1, 2\}$ when $\mathbf{u}(t)$ has coordinates
  uniformly bounded away from zero, together with unconditional
  boundedness of $r(t)$ and lower boundedness of $\mathbf{u}(t)$ for $L = 2$ when
  $\ker(\mathbf{A})$ contains a strictly positive vector.
- Application of Łojasiewicz's gradient-flow convergence theorem
  from `Papers.arxiv_2305_05448.LojasiewiczTheorem`.
- Unconditional global convergence of $\mathbf{x}(t)^{\odot 2}$ for constant-rate
  weight-normalized gradient flow with $L = 2$.

## Main declarations

- `Papers.arxiv_2305_05448.boundedness`
- `Papers.arxiv_2305_05448.boundedness_L2_unconditional`
- `Papers.arxiv_2305_05448.convergence_L2`

## Source correspondence

- `\label{lemma:boundedness}` (`main.tex:856-858`, `1549-1609`): `boundedness`.
- `\label{theorem:Lojasiewicz}` (`main.tex:863-865`): proved in `LojasiewiczTheorem` and
  used internally in `convergence_L2`.
- `\label{theorem:convergence}` (`main.tex:456-458`, `867-869`): `convergence_L2`.

## Formalization notes

None in this module.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology Real
open scoped ENNReal InnerProductSpace Matrix

namespace Papers.arxiv_2305_05448

/-! ### Boundedness for $L = 1, 2$ -/

section Boundedness

private abbrev subProjA {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) :
    EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N) :=
  LinearMap.id - projA A

private lemma hasDerivAt_euclidean_coord {N : ℕ} {x : ℝ → EuclideanSpace ℝ (Fin N)}
    {x' : EuclideanSpace ℝ (Fin N)} {t : ℝ} (hx : HasDerivAt x x' t) (i : Fin N) :
    HasDerivAt (fun s ↦ x s i) (x' i) t :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hx

private lemma continuousOn_euclidean_coord {N : ℕ} {g : ℝ → EuclideanSpace ℝ (Fin N)}
    {s : Set ℝ} (hg : ContinuousOn g s) (i : Fin N) :
    ContinuousOn (fun t ↦ g t i) s :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).continuous.comp_continuousOn hg

private lemma eq_of_continuousOn_of_hasDerivAt_Ioo_vec {N : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N)} {t : ℝ} (ht : 0 ≤ t)
    (hcont : ContinuousOn f (Icc 0 t)) (hderiv : ∀ s ∈ Ioo 0 t, HasDerivAt f 0 s) :
    f t = f 0 := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · rfl
  · ext i
    have hi_cont : ContinuousOn (fun s ↦ f s i) (Icc 0 t) := continuousOn_euclidean_coord hcont i
    have hi_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt (fun s ↦ f s i) 0 s := fun s hs ↦ by
      simpa using hasDerivAt_euclidean_coord (hderiv s hs) i
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (fun s ↦ f s i) (fun _ ↦ (0 : ℝ))
      hpos hi_cont hi_deriv
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr hpos.ne'))

private lemma isWnGradientFlow_rescale_time_norm {M N : ℕ} {A : Matrix (Fin M) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin M)} {L : ℕ} {ηtilde : ℝ}
    {r : ℝ → ℝ} {u : ℝ → EuclideanSpace ℝ (Fin N)}
    (hflow : IsWnGradientFlow A b L (fun _ ↦ ηtilde) (fun _ ↦ 1) r u)
    {a : ℝ} (ha : 0 < a) :
    IsWnGradientFlow A b L (fun _ ↦ a ^ 2 * ηtilde) (fun _ ↦ 1)
      (fun s ↦ r (a ^ 2 * s)) (fun s ↦ a⁻¹ • u (a ^ 2 * s)) := by
  have hscaled := (isWnGradientFlow_smul_of_isWnGradientFlow hflow (inv_pos.2 ha)).1
  rw [isWnGradientFlow_def] at hscaled ⊢
  intro s hs
  have ha2_pos : 0 < a ^ 2 := sq_pos_of_pos ha
  have hs' : 0 ≤ a ^ 2 * s := mul_nonneg ha2_pos.le hs
  have htime : HasDerivAt (fun τ ↦ a ^ 2 * τ) (a ^ 2) s := by
    simpa using (hasDerivAt_id s).const_mul (a ^ 2)
  have hr_comp := (hscaled (a ^ 2 * s) hs').1.comp s htime
  have hu_comp := (hscaled (a ^ 2 * s) hs').2.scomp s htime
  refine ⟨?_, ?_⟩
  · convert hr_comp using 1
    · rfl
    · ring
  · have hcoeff : a ^ 2 • (-(a⁻¹ ^ 2 * 1) •
        gradWnLossU A b L (r (a ^ 2 * s)) (a⁻¹ • u (a ^ 2 * s))) =
        -(1 : ℝ) • gradWnLossU A b L (r (a ^ 2 * s)) (a⁻¹ • u (a ^ 2 * s)) := by
      rw [smul_smul]
      congr 1
      field_simp [ha.ne']
    exact hcoeff ▸ hu_comp

private lemma projA_bound_of_isWnGradientFlow {M N : ℕ} {A : Matrix (Fin M) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin M)} {L : ℕ} (hL : 1 ≤ L) {ηtilde : ℝ} (hη : 0 < ηtilde)
    {r : ℝ → ℝ} {u : ℝ → EuclideanSpace ℝ (Fin N)}
    (hflow : IsWnGradientFlow A b L (fun _ ↦ ηtilde) (fun _ ↦ 1) r u)
    (hu0 : u 0 ≠ 0) :
    ∃ B₁ ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ),
      ‖projA A (hadamardPowNat (polarParam (r t) (u t)) L)‖ ≤ B₁ := by
  have hanti := wnLoss_antitoneOn hL (fun _ _ ↦ hη.le) (fun _ _ ↦ zero_le_one) hflow hu0
  let Cres : ℝ := Real.sqrt (2 * (L : ℝ) * wnLoss A b L (r 0) (u 0))
  let T : EuclideanSpace ℝ (Fin M) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    (LinearMap.moorePenroseInverse A.toEuclideanLin).toContinuousLinearMap
  refine ⟨‖T‖ * (Cres + ‖b‖), mul_nonneg (norm_nonneg T) (add_nonneg (Real.sqrt_nonneg _)
    (norm_nonneg b)), fun t ht ↦ ?_⟩
  have hle : wnLoss A b L (r t) (u t) ≤ wnLoss A b L (r 0) (u 0) :=
    hanti Set.self_mem_Ici ht ht
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.2 (by omega)
  have hres_sq : ‖A.toEuclideanLin (hadamardPowNat (polarParam (r t) (u t)) L) - b‖ ^ 2 ≤
      2 * (L : ℝ) * wnLoss A b L (r 0) (u 0) := by
    rw [wnLoss_def, factorizedLoss_def] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 2 * (L : ℝ))
    have hcancel : 2 * (L : ℝ) * ((1 / (2 * (L : ℝ))) *
        ‖A.toEuclideanLin (hadamardPowNat (polarParam (r t) (u t)) L) - b‖ ^ 2) =
        ‖A.toEuclideanLin (hadamardPowNat (polarParam (r t) (u t)) L) - b‖ ^ 2 := by
      field_simp [hL_pos.ne']
    linarith
  have hres_norm : ‖A.toEuclideanLin (hadamardPowNat (polarParam (r t) (u t)) L) - b‖ ≤ Cres :=
    Real.le_sqrt_of_sq_le hres_sq
  have hA_norm : ‖A.toEuclideanLin (hadamardPowNat (polarParam (r t) (u t)) L)‖ ≤ Cres + ‖b‖ := by
    have htri := norm_add_le (A.toEuclideanLin (hadamardPowNat (polarParam (r t) (u t)) L) - b) b
    rw [sub_add_cancel] at htri
    linarith
  rw [projA_apply]
  exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left hA_norm (norm_nonneg T))

private lemma wnInvariant_one_eq_init {M N : ℕ} {A : Matrix (Fin M) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin M)} {ηtilde : ℝ} (hη : 0 < ηtilde)
    {r : ℝ → ℝ} {u : ℝ → EuclideanSpace ℝ (Fin N)}
    (hflow : IsWnGradientFlow A b 1 (fun _ ↦ ηtilde) (fun _ ↦ 1) r u)
    (hu0 : ‖u 0‖ = 1) :
    ∀ t ≥ (0 : ℝ),
      subProjA A (Real.exp (r t ^ 2 / (2 * ηtilde)) • u t) =
        subProjA A (Real.exp (r 0 ^ 2 / (2 * ηtilde)) • u 0) := by
  have hunorm : ∀ s ≥ (0 : ℝ), ‖u s‖ = 1 := fun s hs ↦ (constant_norm hflow hs).trans hu0
  rw [isWnGradientFlow_def] at hflow
  intro t ht
  have hr_cont : ContinuousOn r (Icc 0 t) :=
    fun s hs ↦ (hflow s hs.1).1.continuousAt.continuousWithinAt
  have hu_cont : ContinuousOn u (Icc 0 t) :=
    fun s hs ↦ (hflow s hs.1).2.continuousAt.continuousWithinAt
  have hcont : ContinuousOn (fun s ↦ subProjA A (Real.exp (r s ^ 2 / (2 * ηtilde)) • u s))
      (Icc 0 t) :=
    (subProjA A).continuous_of_finiteDimensional.comp_continuousOn
      ((Real.continuous_exp.comp_continuousOn ((hr_cont.pow 2).div_const _)).smul hu_cont)
  refine eq_of_continuousOn_of_hasDerivAt_Ioo_vec ht hcont fun s hs ↦ ?_
  have hs0 : 0 ≤ s := le_of_lt hs.1
  let g_s := gradFactorizedLoss A b 1 (polarParam (r s) (u s))
  let w_s := Aᵀ.toEuclideanLin (A.toEuclideanLin (hadamardPowNat (polarParam (r s) (u s)) 1) - b)
  have hgw : g_s = w_s := by
    ext i
    simp [g_s, w_s, gradFactorizedLoss_apply]
  have hr_d : HasDerivAt r (-ηtilde * ⟪u s, w_s⟫_ℝ) s := by
    have h1 := (hflow s hs0).1
    rw [gradWnLossR_def, hunorm s hs0] at h1
    change HasDerivAt r (-ηtilde * (1 / 1 * ⟪u s, g_s⟫_ℝ)) s at h1
    rwa [hgw, div_one, one_mul] at h1
  have hu_d : HasDerivAt u (-r s • w_s + (r s * ⟪u s, w_s⟫_ℝ) • u s) s := by
    have h2 := (hflow s hs0).2
    rw [gradWnLossU_def, projU_apply, hunorm s hs0] at h2
    have heq : -(1 : ℝ) • ((r s / 1) • (g_s - (⟪u s, g_s⟫_ℝ / 1 ^ 2) • u s)) =
        -r s • w_s + (r s * ⟪u s, w_s⟫_ℝ) • u s := by
      rw [hgw, div_one, one_pow, div_one]
      module
    exact heq ▸ h2
  let E_s : ℝ := Real.exp (r s ^ 2 / (2 * ηtilde))
  have hE_d : HasDerivAt (fun τ ↦ Real.exp (r τ ^ 2 / (2 * ηtilde)))
      (E_s * (2 * r s * (-ηtilde * ⟪u s, w_s⟫_ℝ) / (2 * ηtilde))) s := by
    have hsq : HasDerivAt (fun τ ↦ r τ ^ 2 / (2 * ηtilde))
        (2 * r s * (-ηtilde * ⟪u s, w_s⟫_ℝ) / (2 * ηtilde)) s := by
      simpa [Nat.add_sub_cancel] using (hr_d.fun_pow 2).div_const (2 * ηtilde)
    exact hsq.exp
  have hsmul_d : HasDerivAt (fun τ ↦ Real.exp (r τ ^ 2 / (2 * ηtilde)) • u τ)
      ((-E_s * r s) • w_s) s := by
    have hm := hE_d.smul hu_d
    convert hm using 1
    have hcoeff : E_s * (2 * r s * (-ηtilde * ⟪u s, w_s⟫_ℝ) / (2 * ηtilde)) =
        -E_s * r s * ⟪u s, w_s⟫_ℝ := by
      field_simp [hη.ne']
    rw [hcoeff]
    module
  have hsub := (subProjA A).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hsmul_d
  have hzero : (subProjA A).toContinuousLinearMap ((-E_s * r s) • w_s) = 0 := by
    change subProjA A ((-E_s * r s) • w_s) = 0
    rw [map_smul, LinearMap.sub_apply, LinearMap.id_apply,
      sub_projA_transpose_mulVec_eq_zero, smul_zero]
  rw [hzero] at hsub
  exact hsub

private lemma sq_mul_log_ge {ξ : ℝ} (hξ : 0 < ξ) :
    -(2 * Real.exp 1)⁻¹ ≤ ξ ^ 2 * Real.log ξ := by
  let t : ℝ := Real.exp 1 * ξ ^ 2
  have ht : 0 < t := mul_pos (Real.exp_pos 1) (sq_pos_of_pos hξ)
  have hlog : Real.log (t⁻¹) ≤ t⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.2 ht)
  rw [Real.log_inv] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog ht.le
  rw [mul_sub, mul_inv_cancel₀ ht.ne', mul_one] at hmul
  have hlog_t : Real.log t = 1 + 2 * Real.log ξ := by
    dsimp only [t]
    rw [Real.log_mul (Real.exp_ne_zero 1) (pow_ne_zero 2 hξ.ne'), Real.log_exp, Real.log_pow]
    ring
  have hineq : -1 ≤ 2 * Real.exp 1 * (ξ ^ 2 * Real.log ξ) := by
    have h1 : -1 ≤ t * (Real.log t - 1) := by linarith
    rw [hlog_t] at h1
    dsimp only [t] at h1
    linarith
  have hden : 0 < 2 * Real.exp 1 := mul_pos two_pos (Real.exp_pos 1)
  have hdiv := div_le_div_of_nonneg_right hineq hden.le
  have hleft : (-1 : ℝ) / (2 * Real.exp 1) = -(2 * Real.exp 1)⁻¹ := by ring
  have hright : 2 * Real.exp 1 * (ξ ^ 2 * Real.log ξ) / (2 * Real.exp 1) = ξ ^ 2 * Real.log ξ := by
    field_simp [hden.ne']
  linarith [hleft, hright]

private lemma r_bound_L2_of_log_bound {M N : ℕ} {A : Matrix (Fin M) (Fin N) ℝ}
    {ηtilde B₁ B₂ K₁ K₂ : ℝ} (hη : 0 < ηtilde)
    (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    {r : ℝ} {u : EuclideanSpace ℝ (Fin N)}
    (hr : 0 < r) (hu : isPosVec u) (hu_norm : ‖u‖ = 1)
    (hPA : ‖projA A (hadamardPowNat (polarParam r u) 2)‖ ≤ B₁)
    (hinv : ‖wnInvariant A 2 ηtilde r u‖ ≤ B₂)
    (hlog : ‖vecLog u‖ ≤ K₁ * r ^ 2 + K₂) :
    r ≤ 2 * ηtilde * (B₁ * (‖onesVec N‖ / (2 * ηtilde) + K₁) + B₂ +
      (N : ℝ) / (2 * Real.exp 1)) + 2 * ηtilde * (B₁ * K₂) + 1 := by
  let E : ℝ := Real.exp (r ^ 2 / (2 * ηtilde))
  let x2 : EuclideanSpace ℝ (Fin N) := hadamardPowNat (polarParam r u) 2
  let logEu : EuclideanSpace ℝ (Fin N) := vecLog (E • u)
  have hu_pos := isPosVec_iff.1 hu
  have hnorm_sq : ∑ i : Fin N, u i ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq u
    rw [hu_norm, one_pow] at h
    simp_rw [Real.norm_eq_abs, sq_abs] at h
    exact h.symm
  have hlb : r ^ 4 / (2 * ηtilde) - ((N : ℝ) / (2 * Real.exp 1)) * r ^ 2 ≤ ⟪x2, logEu⟫_ℝ := by
    have hsum : ⟪x2, logEu⟫_ℝ =
        r ^ 2 * ((r ^ 2 / (2 * ηtilde)) * ∑ i : Fin N, u i ^ 2 +
          ∑ i : Fin N, u i ^ 2 * Real.log (u i)) := by
      rw [PiLp.inner_apply, mul_add, ← mul_assoc, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hli : Real.log (E * u i) = r ^ 2 / (2 * ηtilde) + Real.log (u i) := by
        rw [Real.log_mul (Real.exp_ne_zero _) (hu_pos i).ne', Real.log_exp]
      simp only [x2, logEu, hadamardPowNat_apply, polarParam_apply, hu_norm, div_one,
        vecLog_apply, PiLp.smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial, hli]
      ring
    have hlog_sum : -((N : ℝ) / (2 * Real.exp 1)) ≤ ∑ i : Fin N, u i ^ 2 * Real.log (u i) := by
      have hterm : ∑ _i : Fin N, -(2 * Real.exp 1)⁻¹ ≤ ∑ i : Fin N, u i ^ 2 * Real.log (u i) :=
        Finset.sum_le_sum fun i _ ↦ sq_mul_log_ge (hu_pos i)
      simpa [Finset.sum_const, nsmul_eq_mul, neg_div, div_eq_mul_inv] using hterm
    have hmul := mul_le_mul_of_nonneg_left hlog_sum (sq_nonneg r)
    rw [hsum, hnorm_sq, mul_one]
    have halg : r ^ 2 * (r ^ 2 / (2 * ηtilde) + -((N : ℝ) / (2 * Real.exp 1))) =
        r ^ 4 / (2 * ηtilde) - ((N : ℝ) / (2 * Real.exp 1)) * r ^ 2 := by ring
    linarith
  have hx2_norm : ‖x2‖ ≤ r ^ 2 := by
    have hsq : ‖x2‖ ^ 2 ≤ (r ^ 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin N, ‖x2 i‖ ^ 2
          = r ^ 4 * ∑ i : Fin N, (u i ^ 2) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [x2, hadamardPowNat_apply, polarParam_apply, hu_norm, div_one,
              Real.norm_eq_abs, sq_abs]
            ring
        _ ≤ r ^ 4 * (∑ i : Fin N, u i ^ 2) ^ 2 :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
        _ = (r ^ 2) ^ 2 := by rw [hnorm_sq, one_pow, mul_one]; ring
    nlinarith [norm_nonneg x2, sq_nonneg r]
  have hlogEu_split : logEu = (r ^ 2 / (2 * ηtilde)) • onesVec N + vecLog u := by
    ext i
    simp only [logEu, vecLog_apply, PiLp.add_apply, PiLp.smul_apply, onesVec_apply,
      smul_eq_mul, mul_one]
    rw [Real.log_mul (Real.exp_ne_zero _) (hu_pos i).ne', Real.log_exp]
  have hlogEu_norm : ‖logEu‖ ≤ (‖onesVec N‖ / (2 * ηtilde) + K₁) * r ^ 2 + K₂ := by
    rw [hlogEu_split]
    have htri := norm_add_le ((r ^ 2 / (2 * ηtilde)) • onesVec N) (vecLog u)
    have h1 : ‖(r ^ 2 / (2 * ηtilde)) • onesVec N‖ = (‖onesVec N‖ / (2 * ηtilde)) * r ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (sq_nonneg r) (by positivity))]
      ring
    linarith
  have hdecomp : ⟪x2, logEu⟫_ℝ = ⟪projA A x2, logEu⟫_ℝ + ⟪x2, wnInvariant A 2 ηtilde r u⟫_ℝ := by
    rw [wnInvariant_two]
    change ⟪x2, logEu⟫_ℝ = ⟪projA A x2, logEu⟫_ℝ + ⟪x2, logEu - projA A logEu⟫_ℝ
    rw [inner_sub_right, inner_projA_eq]
    ring
  have hub1 : ⟪projA A x2, logEu⟫_ℝ ≤
      B₁ * ((‖onesVec N‖ / (2 * ηtilde) + K₁) * r ^ 2 + K₂) :=
    (real_inner_le_norm _ _).trans
      (mul_le_mul hPA hlogEu_norm (norm_nonneg _) hB₁)
  have hub2 : ⟪x2, wnInvariant A 2 ηtilde r u⟫_ℝ ≤ B₂ * r ^ 2 := by
    calc ⟪x2, wnInvariant A 2 ηtilde r u⟫_ℝ
        ≤ ‖x2‖ * ‖wnInvariant A 2 ηtilde r u‖ := real_inner_le_norm _ _
      _ ≤ r ^ 2 * B₂ := mul_le_mul hx2_norm hinv (norm_nonneg _) (sq_nonneg r)
      _ = B₂ * r ^ 2 := mul_comm _ _
  let C₂ : ℝ := 2 * ηtilde * (B₁ * (‖onesVec N‖ / (2 * ηtilde) + K₁) + B₂ +
    (N : ℝ) / (2 * Real.exp 1))
  let C₀ : ℝ := 2 * ηtilde * (B₁ * K₂)
  have hC₂ : 0 ≤ C₂ := by positivity
  have hC₀ : 0 ≤ C₀ := by positivity
  have hquartic : r ^ 4 ≤ C₂ * r ^ 2 + C₀ := by
    have h1 : r ^ 4 / (2 * ηtilde) ≤
        (B₁ * (‖onesVec N‖ / (2 * ηtilde) + K₁) + B₂ + (N : ℝ) / (2 * Real.exp 1)) * r ^ 2 +
          B₁ * K₂ := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * ηtilde)
    have hcancel : 2 * ηtilde * (r ^ 4 / (2 * ηtilde)) = r ^ 4 := by field_simp [hη.ne']
    linarith [hcancel]
  by_contra! hgt
  have hr_gt1 : 1 < r := by linarith
  have hr2_gt : C₂ + C₀ + 1 < r ^ 2 := by
    have hR_lt : C₂ + C₀ + 1 < r := hgt
    nlinarith
  have hr4_gt : C₂ * r ^ 2 + C₀ < r ^ 4 := by
    have h1 : (C₂ + C₀ + 1) * r ^ 2 < r ^ 2 * r ^ 2 :=
      mul_lt_mul_of_pos_right hr2_gt (sq_pos_of_pos hr)
    have h2 : C₀ ≤ C₀ * r ^ 2 := le_mul_of_one_le_right hC₀ (by nlinarith)
    nlinarith
  linarith

private lemma coord_le_one_of_norm_eq_one {N : ℕ} {v : EuclideanSpace ℝ (Fin N)}
    (hv : ‖v‖ = 1) (i : Fin N) : v i ≤ 1 := by
  have hsq : v i ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp_rw [Real.norm_eq_abs, sq_abs]
    exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  rw [hv] at hsq
  nlinarith

/-- Uniform boundedness of $r(t)$ for $L \in \{1, 2\}$ when all entries of $\mathbf{u}(t)$ are
uniformly bounded away from zero. -/
theorem boundedness {M N : ℕ} {A : Matrix (Fin M) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin M)} {L : ℕ} (hL : L = 1 ∨ L = 2)
    {ηtilde : ℝ} (hη : 0 < ηtilde)
    {r : ℝ → ℝ} {u : ℝ → EuclideanSpace ℝ (Fin N)}
    (hflow : IsWnGradientFlow A b L (fun _ ↦ ηtilde) (fun _ ↦ 1) r u)
    (hr0 : 0 < r 0)
    (hc : ∃ c > 0, ∀ t ≥ (0 : ℝ), ∀ i : Fin N, c ≤ u t i) :
    ∃ B > 0, ∀ t ≥ (0 : ℝ), |r t| ≤ B := by
  by_cases hN : N = 0
  · subst hN
    refine ⟨r 0, hr0, fun t ht ↦ ?_⟩
    rw [isWnGradientFlow_def] at hflow
    have hr_const : r t = r 0 := by
      have hcont : ContinuousOn r (Icc 0 t) :=
        fun s hs ↦ (hflow s hs.1).1.continuousAt.continuousWithinAt
      rcases eq_or_lt_of_le ht with rfl | hpos
      · rfl
      · obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope r (fun _ ↦ (0 : ℝ)) hpos hcont
          fun s hs ↦ by
            have hzero : -ηtilde * gradWnLossR A b L (r s) (u s) = 0 := by
              simp [gradWnLossR_def, PiLp.inner_apply]
            simpa [hzero] using (hflow s (le_of_lt hs.1)).1
        exact sub_eq_zero.mp ((div_eq_zero_iff.mp hξ.symm).resolve_right (sub_ne_zero.mpr hpos.ne'))
    rw [hr_const, abs_of_pos hr0]
  · obtain ⟨c, hc_pos, hc_bound⟩ := hc
    have hidx : Fin N := ⟨0, Nat.pos_of_ne_zero hN⟩
    have hu0_pos_norm : 0 < ‖u 0‖ := by
      rw [norm_pos_iff]
      intro hz
      have h0 := hc_bound 0 le_rfl hidx
      rw [hz] at h0
      simp at h0
      linarith
    let a : ℝ := ‖u 0‖
    have ha_ne : a ≠ 0 := hu0_pos_norm.ne'
    let η' : ℝ := a ^ 2 * ηtilde
    have hη' : 0 < η' := mul_pos (sq_pos_of_pos hu0_pos_norm) hη
    let rtilde : ℝ → ℝ := fun s ↦ r (a ^ 2 * s)
    let utilde : ℝ → EuclideanSpace ℝ (Fin N) := fun s ↦ a⁻¹ • u (a ^ 2 * s)
    have hflow' : IsWnGradientFlow A b L (fun _ ↦ η') (fun _ ↦ 1) rtilde utilde :=
      isWnGradientFlow_rescale_time_norm hflow hu0_pos_norm
    have hutilde0_norm : ‖utilde 0‖ = 1 := by
      dsimp only [utilde]
      rw [mul_zero, norm_smul, Real.norm_of_nonneg (inv_pos.2 hu0_pos_norm).le]
      exact inv_mul_cancel₀ ha_ne
    have hutilde0_ne : utilde 0 ≠ 0 := fun hz ↦ by
      rw [hz, norm_zero] at hutilde0_norm
      norm_num at hutilde0_norm
    have hunorm : ∀ s ≥ (0 : ℝ), ‖utilde s‖ = 1 :=
      fun s hs ↦ (constant_norm hflow' hs).trans hutilde0_norm
    let c' : ℝ := c / a
    have hc'_pos : 0 < c' := div_pos hc_pos hu0_pos_norm
    have hc'_bound : ∀ s ≥ (0 : ℝ), ∀ i : Fin N, c' ≤ utilde s i := by
      intro s hs i
      simp only [utilde, PiLp.smul_apply, smul_eq_mul, c', div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left
        (hc_bound (a ^ 2 * s) (mul_nonneg (sq_nonneg a) hs) i) (inv_pos.2 hu0_pos_norm).le
    have hutilde0_pos : isPosVec (utilde 0) :=
      isPosVec_iff.2 fun i ↦ lt_of_lt_of_le hc'_pos (hc'_bound 0 le_rfl i)
    suffices hbdd : ∃ B > (0 : ℝ), ∀ s ≥ (0 : ℝ), |rtilde s| ≤ B by
      obtain ⟨B, hB_pos, hB⟩ := hbdd
      refine ⟨B, hB_pos, fun t ht ↦ ?_⟩
      have hs0 : 0 ≤ a⁻¹ ^ 2 * t := mul_nonneg (sq_nonneg _) ht
      have hreq : r t = rtilde (a⁻¹ ^ 2 * t) := by
        dsimp only [rtilde]
        congr 1
        rw [inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 ha_ne), one_mul]
      rw [hreq]
      exact hB _ hs0
    rcases hL with rfl | rfl
    · obtain ⟨B₁, hB₁_nn, hB₁⟩ := projA_bound_of_isWnGradientFlow (le_refl 1) hη' hflow' hutilde0_ne
      have hinv := wnInvariant_one_eq_init hη' hflow' hutilde0_norm
      let B₂ : ℝ := ‖subProjA A (Real.exp (rtilde 0 ^ 2 / (2 * η')) • utilde 0)‖
      have hB₂_nn : 0 ≤ B₂ := norm_nonneg _
      let B : ℝ := max (2 * B₁ + 1) (4 * η' * B₂ + 1)
      refine ⟨B, by positivity, fun s hs ↦ ?_⟩
      let E : ℝ := Real.exp (rtilde s ^ 2 / (2 * η'))
      have hE_pos : 0 < E := Real.exp_pos _
      have hun_s : ‖utilde s‖ = 1 := hunorm s hs
      have hpol : polarParam (rtilde s) (utilde s) = rtilde s • utilde s := by
        rw [polarParam_def, hun_s, div_one]
      have hPA_s : ‖projA A (rtilde s • utilde s)‖ ≤ B₁ := by
        simpa only [hadamardPowNat_one, hpol] using hB₁ s hs
      have hinner_eq : ⟪rtilde s • utilde s, E • utilde s⟫_ℝ = rtilde s * E := by
        rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
          real_inner_self_eq_norm_sq, hun_s]
        ring
      have hdecomp : ⟪rtilde s • utilde s, E • utilde s⟫_ℝ =
          ⟪projA A (rtilde s • utilde s), E • utilde s⟫_ℝ +
            ⟪rtilde s • utilde s, subProjA A (E • utilde s)⟫_ℝ := by
        calc ⟪rtilde s • utilde s, E • utilde s⟫_ℝ
            = ⟪rtilde s • utilde s, projA A (E • utilde s) + subProjA A (E • utilde s)⟫_ℝ := by
              congr 1
              change E • utilde s = projA A (E • utilde s) + (E • utilde s - projA A (E • utilde s))
              abel
          _ = ⟪rtilde s • utilde s, projA A (E • utilde s)⟫_ℝ +
                ⟪rtilde s • utilde s, subProjA A (E • utilde s)⟫_ℝ := inner_add_right _ _ _
          _ = ⟪projA A (rtilde s • utilde s), E • utilde s⟫_ℝ +
                ⟪rtilde s • utilde s, subProjA A (E • utilde s)⟫_ℝ := by
              rw [inner_projA_eq]
      have h1 : |⟪projA A (rtilde s • utilde s), E • utilde s⟫_ℝ| ≤ B₁ * E := by
        calc |⟪projA A (rtilde s • utilde s), E • utilde s⟫_ℝ|
            ≤ ‖projA A (rtilde s • utilde s)‖ * ‖E • utilde s‖ := abs_real_inner_le_norm _ _
          _ = ‖projA A (rtilde s • utilde s)‖ * E := by
              rw [norm_smul, Real.norm_of_nonneg hE_pos.le, hun_s, mul_one]
          _ ≤ B₁ * E := mul_le_mul_of_nonneg_right hPA_s hE_pos.le
      have h2 : |⟪rtilde s • utilde s, subProjA A (E • utilde s)⟫_ℝ| ≤ B₂ * |rtilde s| := by
        calc |⟪rtilde s • utilde s, subProjA A (E • utilde s)⟫_ℝ|
            ≤ ‖rtilde s • utilde s‖ * ‖subProjA A (E • utilde s)‖ := abs_real_inner_le_norm _ _
          _ = |rtilde s| * B₂ := by
              rw [norm_smul, Real.norm_eq_abs, hun_s, mul_one, hinv s hs]
          _ = B₂ * |rtilde s| := mul_comm _ _
      have hmain : |rtilde s| * E ≤ B₁ * E + B₂ * |rtilde s| := by
        calc |rtilde s| * E = |rtilde s * E| := by rw [abs_mul, abs_of_pos hE_pos]
          _ = |⟪rtilde s • utilde s, E • utilde s⟫_ℝ| := by rw [hinner_eq]
          _ ≤ |⟪projA A (rtilde s • utilde s), E • utilde s⟫_ℝ| +
                |⟪rtilde s • utilde s, subProjA A (E • utilde s)⟫_ℝ| := by
              rw [hdecomp]; exact abs_add_le _ _
          _ ≤ B₁ * E + B₂ * |rtilde s| := add_le_add h1 h2
      by_contra! hgt
      have hy1 : 2 * B₁ + 1 < |rtilde s| := (le_max_left _ _).trans_lt hgt
      have hy2 : 4 * η' * B₂ + 1 < |rtilde s| := (le_max_right _ _).trans_lt hgt
      have hy_pos : 0 < |rtilde s| := by linarith
      have hy_gt1 : 1 < |rtilde s| := by linarith
      have hE_ge : |rtilde s| ^ 2 / (2 * η') ≤ E := by
        have hexp : 1 + rtilde s ^ 2 / (2 * η') ≤ E := by
          simpa [add_comm] using Real.add_one_le_exp (rtilde s ^ 2 / (2 * η'))
        have hsq_eq : |rtilde s| ^ 2 = rtilde s ^ 2 := sq_abs _
        rw [hsq_eq]
        linarith
      have hdiff_gt : |rtilde s| / 2 < |rtilde s| - B₁ := by linarith
      have hsq_gt : 4 * η' * B₂ < |rtilde s| ^ 2 := by nlinarith
      have hprod1 : (|rtilde s| / 2) * (|rtilde s| ^ 2 / (2 * η')) < (|rtilde s| - B₁) * E := by
        have hpos_r : 0 < |rtilde s| ^ 2 / (2 * η') := by positivity
        calc (|rtilde s| / 2) * (|rtilde s| ^ 2 / (2 * η'))
            < (|rtilde s| - B₁) * (|rtilde s| ^ 2 / (2 * η')) :=
              mul_lt_mul_of_pos_right hdiff_gt hpos_r
          _ ≤ (|rtilde s| - B₁) * E :=
              mul_le_mul_of_nonneg_left hE_ge (by linarith)
      have hprod2 : B₂ * |rtilde s| < (|rtilde s| / 2) * (|rtilde s| ^ 2 / (2 * η')) := by
        have heq : (|rtilde s| / 2) * (|rtilde s| ^ 2 / (2 * η')) =
            (|rtilde s| ^ 2 / (4 * η')) * |rtilde s| := by ring
        rw [heq]
        refine mul_lt_mul_of_pos_right ?_ hy_pos
        rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * η')]
        linarith
      linarith
    · obtain ⟨B₁, hB₁_nn, hB₁⟩ := projA_bound_of_isWnGradientFlow (by omega) hη' hflow' hutilde0_ne
      have hrtilde0 : 0 < rtilde 0 := by simpa [rtilde] using hr0
      have hru_pos : ∀ s ≥ (0 : ℝ), 0 < rtilde s ∧ isPosVec (utilde s) := fun s hs ↦
        non_negative (le_refl 2) continuousOn_const continuousOn_const hflow' hrtilde0
          hutilde0_pos hs
      have hinv := inv_proj_constant_rate (by omega) hη' hflow' hutilde0_norm
        (fun s hs ↦ (hru_pos s hs).2)
      let B₂ : ℝ := ‖wnInvariant A 2 η' (rtilde 0) (utilde 0)‖
      have hc'_le1 : c' ≤ 1 :=
        (hc'_bound 0 le_rfl hidx).trans (coord_le_one_of_norm_eq_one hutilde0_norm hidx)
      let Clog : ℝ := (N : ℝ) * (-Real.log c')
      have hClog_nn : 0 ≤ Clog :=
        mul_nonneg (Nat.cast_nonneg N) (neg_nonneg.2 (Real.log_nonpos hc'_pos.le hc'_le1))
      have hlog_bound : ∀ s ≥ (0 : ℝ), ‖vecLog (utilde s)‖ ≤ 0 * rtilde s ^ 2 + Clog := by
        intro s hs
        rw [zero_mul, zero_add]
        have hsq : ‖vecLog (utilde s)‖ ^ 2 ≤ Clog ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          have hle1 : ∀ i : Fin N, utilde s i ≤ 1 := coord_le_one_of_norm_eq_one (hunorm s hs)
          calc ∑ i : Fin N, ‖vecLog (utilde s) i‖ ^ 2
              = ∑ i : Fin N, (-Real.log (utilde s i)) ^ 2 := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                simp [vecLog_apply, Real.norm_eq_abs]
            _ ≤ ∑ _i : Fin N, (-Real.log c') ^ 2 := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                have h1 : 0 ≤ -Real.log (utilde s i) :=
                  neg_nonneg.2 (Real.log_nonpos (hc'_pos.trans_le (hc'_bound s hs i)).le (hle1 i))
                have h2 : -Real.log (utilde s i) ≤ -Real.log c' :=
                  neg_le_neg (Real.log_le_log hc'_pos (hc'_bound s hs i))
                exact pow_le_pow_left₀ h1 h2 2
            _ = (N : ℝ) * (-Real.log c') ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
            _ ≤ Clog ^ 2 := by
                dsimp only [Clog]
                rw [mul_pow]
                have hN1 : (N : ℝ) ≤ (N : ℝ) ^ 2 := by
                  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by
                    exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hN)
                  nlinarith
                exact mul_le_mul_of_nonneg_right hN1 (sq_nonneg _)
        nlinarith [norm_nonneg (vecLog (utilde s)), hClog_nn]
      let R : ℝ := 2 * η' * (B₁ * (‖onesVec N‖ / (2 * η') + 0) + B₂ +
        (N : ℝ) / (2 * Real.exp 1)) + 2 * η' * (B₁ * Clog) + 1
      have hR_pos : 0 < R := by
        have hB₂ : 0 ≤ B₂ := norm_nonneg _
        dsimp only [R]
        positivity
      refine ⟨R, hR_pos, fun s hs ↦ ?_⟩
      have hrs_pos : 0 < rtilde s := (hru_pos s hs).1
      rw [abs_of_pos hrs_pos]
      exact r_bound_L2_of_log_bound hη' hB₁_nn (norm_nonneg _) le_rfl hClog_nn
        hrs_pos (hru_pos s hs).2 (hunorm s hs) (hB₁ s hs)
        (by rw [hinv s hs]) (hlog_bound s hs)

/-- Unconditional boundedness of $r(t)$ and lower boundedness of $\mathbf{u}(t)$ away from zero
for $L = 2$ when $\ker(\mathbf{A})$ contains a strictly positive vector. -/
theorem boundedness_L2_unconditional {M N : ℕ} {A : Matrix (Fin M) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin M)} {ηtilde : ℝ} (hη : 0 < ηtilde)
    {r : ℝ → ℝ} {u : ℝ → EuclideanSpace ℝ (Fin N)}
    (hflow : IsWnGradientFlow A b 2 (fun _ ↦ ηtilde) (fun _ ↦ 1) r u)
    (hr0 : 0 < r 0) (hu0_pos : isPosVec (u 0)) (hu0_norm : ‖u 0‖ = 1)
    (hv : ∃ v, isPosVec v ∧ A.toEuclideanLin v = 0) :
    ∃ R > 0, ∃ c > 0, (∀ t ≥ (0 : ℝ), r t ≤ R) ∧ (∀ t ≥ (0 : ℝ), ∀ i : Fin N, c ≤ u t i) := by
  by_cases hN : N = 0
  · subst hN
    have hu0_zero : u 0 = 0 := Subsingleton.elim (u 0) 0
    rw [hu0_zero, norm_zero] at hu0_norm
    norm_num at hu0_norm
  · have hN_pos : 0 < N := Nat.pos_of_ne_zero hN
    have : Nonempty (Fin N) := ⟨⟨0, hN_pos⟩⟩
    have hu0_ne : u 0 ≠ 0 := fun hz ↦ by
      rw [hz, norm_zero] at hu0_norm
      norm_num at hu0_norm
    have hunorm : ∀ t ≥ (0 : ℝ), ‖u t‖ = 1 :=
      fun t ht ↦ (constant_norm hflow ht).trans hu0_norm
    have hru_pos : ∀ t ≥ (0 : ℝ), 0 < r t ∧ isPosVec (u t) := fun t ht ↦
      non_negative (le_refl 2) continuousOn_const continuousOn_const hflow hr0 hu0_pos ht
    have hinv := inv_proj_constant_rate (by omega) hη hflow hu0_norm
      (fun t ht ↦ (hru_pos t ht).2)
    obtain ⟨v, hv_pos, hvA⟩ := hv
    have hv_pos' := isPosVec_iff.1 hv_pos
    let Cv : ℝ := ⟪wnInvariant A 2 ηtilde (r 0) (u 0), v⟫_ℝ
    let Vsum : ℝ := ∑ j : Fin N, v j
    have hVsum_pos : 0 < Vsum := Finset.sum_pos (fun j _ ↦ hv_pos' j) Finset.univ_nonempty
    let vmin : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun j : Fin N ↦ v j)
    have hvmin_pos : 0 < vmin := (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun j _ ↦ hv_pos' j
    have hv_ge_min : ∀ j : Fin N, vmin ≤ v j :=
      fun j ↦ Finset.inf'_le (fun k : Fin N ↦ v k) (Finset.mem_univ j)
    have hule1 : ∀ t ≥ (0 : ℝ), ∀ j : Fin N, u t j ≤ 1 :=
      fun t ht ↦ coord_le_one_of_norm_eq_one (hunorm t ht)
    have hneglog_nn : ∀ t ≥ (0 : ℝ), ∀ j : Fin N, 0 ≤ -Real.log (u t j) := fun t ht j ↦
      neg_nonneg.2 (Real.log_nonpos ((isPosVec_iff.1 (hru_pos t ht).2 j)).le (hule1 t ht j))
    have hsum_eq : ∀ t ≥ (0 : ℝ),
        ∑ j : Fin N, (-Real.log (u t j)) * v j = (r t ^ 2 / (2 * ηtilde)) * Vsum - Cv := by
      intro t ht
      have h := congrArg (fun z ↦ ⟪z, v⟫_ℝ) (hinv t ht)
      simp only [wnInvariant_two, LinearMap.sub_apply, LinearMap.id_apply, inner_sub_left,
        inner_projA_eq_zero_of_mulVec_eq_zero A hvA, sub_zero] at h
      have hsplit : vecLog (Real.exp (r t ^ 2 / (2 * ηtilde)) • u t) =
          (r t ^ 2 / (2 * ηtilde)) • onesVec N + vecLog (u t) := by
        ext i
        have hui := isPosVec_iff.1 (hru_pos t ht).2 i
        simp only [vecLog_apply, PiLp.add_apply, PiLp.smul_apply, onesVec_apply,
          smul_eq_mul, mul_one]
        rw [Real.log_mul (Real.exp_ne_zero _) hui.ne', Real.log_exp]
      have hCv_eq : ⟪vecLog (Real.exp (r 0 ^ 2 / (2 * ηtilde)) • u 0), v⟫_ℝ = Cv := by
        simp only [Cv, wnInvariant_two, LinearMap.sub_apply, LinearMap.id_apply, inner_sub_left,
          inner_projA_eq_zero_of_mulVec_eq_zero A hvA, sub_zero]
      rw [hCv_eq] at h
      rw [hsplit, inner_add_left, inner_smul_left, RCLike.conj_to_real] at h
      have hones : ⟪onesVec N, v⟫_ℝ = Vsum := by
        rw [PiLp.inner_apply]
        simp [Vsum, RCLike.inner_apply, conj_trivial]
      rw [hones, PiLp.inner_apply] at h
      have hlogv : ⟪vecLog (u t), v⟫_ℝ = -∑ j : Fin N, (-Real.log (u t j)) * v j := by
        rw [PiLp.inner_apply, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [vecLog_apply, RCLike.inner_apply, conj_trivial]
        ring
      rw [PiLp.inner_apply] at hlogv
      linarith
    let K₁ : ℝ := Vsum / (2 * ηtilde * vmin)
    let K₂ : ℝ := |Cv| / vmin
    have hK₁_nn : 0 ≤ K₁ := by positivity
    have hK₂_nn : 0 ≤ K₂ := by positivity
    have hlog_bound : ∀ t ≥ (0 : ℝ), ‖vecLog (u t)‖ ≤ K₁ * r t ^ 2 + K₂ := by
      intro t ht
      have hsum_le : vmin * ∑ j : Fin N, (-Real.log (u t j)) ≤
          (r t ^ 2 / (2 * ηtilde)) * Vsum + |Cv| := by
        calc vmin * ∑ j : Fin N, (-Real.log (u t j))
            = ∑ j : Fin N, (-Real.log (u t j)) * vmin := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
          _ ≤ ∑ j : Fin N, (-Real.log (u t j)) * v j :=
              Finset.sum_le_sum fun j _ ↦
                mul_le_mul_of_nonneg_left (hv_ge_min j) (hneglog_nn t ht j)
          _ = (r t ^ 2 / (2 * ηtilde)) * Vsum - Cv := hsum_eq t ht
          _ ≤ (r t ^ 2 / (2 * ηtilde)) * Vsum + |Cv| := by linarith [neg_abs_le Cv]
      have hnorm_sum : ‖vecLog (u t)‖ ≤ ∑ j : Fin N, (-Real.log (u t j)) := by
        have hsq : ‖vecLog (u t)‖ ^ 2 ≤ (∑ j : Fin N, (-Real.log (u t j))) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          calc ∑ j : Fin N, ‖vecLog (u t) j‖ ^ 2
              = ∑ j : Fin N, (-Real.log (u t j)) ^ 2 := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                simp [vecLog_apply, Real.norm_eq_abs]
            _ ≤ (∑ j : Fin N, (-Real.log (u t j))) ^ 2 :=
                Finset.sum_sq_le_sq_sum_of_nonneg fun j _ ↦ hneglog_nn t ht j
        have hsum_nn : 0 ≤ ∑ j : Fin N, (-Real.log (u t j)) :=
          Finset.sum_nonneg fun j _ ↦ hneglog_nn t ht j
        nlinarith [norm_nonneg (vecLog (u t))]
      have hdiv := div_le_div_of_nonneg_right hsum_le hvmin_pos.le
      rw [mul_comm vmin _, mul_div_cancel_right₀ _ hvmin_pos.ne'] at hdiv
      have heq : ((r t ^ 2 / (2 * ηtilde)) * Vsum + |Cv|) / vmin = K₁ * r t ^ 2 + K₂ := by
        dsimp only [K₁, K₂]
        ring
      linarith
    obtain ⟨B₁, hB₁_nn, hB₁⟩ := projA_bound_of_isWnGradientFlow (by omega) hη hflow hu0_ne
    let B₂ : ℝ := ‖wnInvariant A 2 ηtilde (r 0) (u 0)‖
    let R : ℝ := 2 * ηtilde * (B₁ * (‖onesVec N‖ / (2 * ηtilde) + K₁) + B₂ +
      (N : ℝ) / (2 * Real.exp 1)) + 2 * ηtilde * (B₁ * K₂) + 1
    have hR_pos : 0 < R := by
      have hB₂ : 0 ≤ B₂ := norm_nonneg _
      dsimp only [R]
      positivity
    have hr_ub : ∀ t ≥ (0 : ℝ), r t ≤ R := fun t ht ↦
      r_bound_L2_of_log_bound hη hB₁_nn (norm_nonneg _) hK₁_nn hK₂_nn
        (hru_pos t ht).1 (hru_pos t ht).2 (hunorm t ht) (hB₁ t ht)
        (by rw [hinv t ht]) (hlog_bound t ht)
    let Mval : ℝ := (R ^ 2 / (2 * ηtilde)) * Vsum + |Cv|
    let c : ℝ := Real.exp (-(Mval / vmin))
    refine ⟨R, hR_pos, c, Real.exp_pos _, hr_ub, fun t ht i ↦ ?_⟩
    have hterm_le : (-Real.log (u t i)) * vmin ≤ Mval := by
      calc (-Real.log (u t i)) * vmin
          ≤ (-Real.log (u t i)) * v i :=
            mul_le_mul_of_nonneg_left (hv_ge_min i) (hneglog_nn t ht i)
        _ ≤ ∑ j : Fin N, (-Real.log (u t j)) * v j :=
            Finset.single_le_sum (fun j _ ↦ mul_nonneg (hneglog_nn t ht j) (hv_pos' j).le)
              (Finset.mem_univ i)
        _ = (r t ^ 2 / (2 * ηtilde)) * Vsum - Cv := hsum_eq t ht
        _ ≤ (R ^ 2 / (2 * ηtilde)) * Vsum + |Cv| := by
            have hr2 : r t ^ 2 ≤ R ^ 2 :=
              sq_le_sq.2 (by rw [abs_of_pos (hru_pos t ht).1, abs_of_pos hR_pos]; exact hr_ub t ht)
            have h1 : (r t ^ 2 / (2 * ηtilde)) * Vsum ≤ (R ^ 2 / (2 * ηtilde)) * Vsum := by
              gcongr
            linarith [neg_abs_le Cv]
    have hlog_ge : -(Mval / vmin) ≤ Real.log (u t i) := by
      have hdiv := (le_div_iff₀ hvmin_pos).2 hterm_le
      linarith
    exact (Real.exp_le_exp.2 hlog_ge).trans_eq (Real.exp_log (isPosVec_iff.1 (hru_pos t ht).2 i))

end Boundedness

/-! ### Global Convergence for $L = 2$ -/

section ConvergenceL2

private def invSmooth (t : ℝ) : ℝ := (max (1 / 2 : ℝ) t)⁻¹

private lemma continuous_invSmooth : Continuous invSmooth :=
  (continuous_const.max continuous_id).inv₀ fun t ↦ by positivity

private lemma invSmooth_eq_inv {t : ℝ} (ht : 1 / 2 < t) : invSmooth t = t⁻¹ := by
  rw [invSmooth, max_eq_right ht.le]

private def wnEnergyL2 {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) (ηtilde : ℝ)
    (z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin N))) : ℝ :=
  (1 / 4) * ‖A.toEuclideanLin
    ((z.fst ^ 2 * ηtilde * invSmooth (‖z.snd‖ ^ 2)) • hadamardPowNat z.snd 2) - b‖ ^ 2

private lemma wnEnergyL2_eq_wnLoss {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) {ηtilde : ℝ} (hη : 0 < ηtilde)
    {z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin N))} (hz : 1 / 2 < ‖z.snd‖ ^ 2) :
    wnEnergyL2 A b ηtilde z = wnLoss A b 2 (Real.sqrt ηtilde * z.fst) z.snd := by
  have hpow : (z.fst ^ 2 * ηtilde * invSmooth (‖z.snd‖ ^ 2)) • hadamardPowNat z.snd 2 =
      hadamardPowNat (polarParam (Real.sqrt ηtilde * z.fst) z.snd) 2 := by
    ext i
    rw [invSmooth_eq_inv hz]
    simp only [PiLp.smul_apply, smul_eq_mul, hadamardPowNat_apply, polarParam_apply]
    rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hη.le]
    ring
  rw [wnEnergyL2, wnLoss_def, factorizedLoss_def, hpow]
  norm_num

/-- Unconditional convergence of $\mathbf{x}(t)^{\odot 2}$ for constant-rate weight-normalized
gradient flow with $L = 2$ when $\ker(\mathbf{A})$ contains a strictly positive vector. -/
theorem convergence_L2 {M N : ℕ} {A : Matrix (Fin M) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin M)} {ηtilde : ℝ} (hη : 0 < ηtilde)
    {r : ℝ → ℝ} {u : ℝ → EuclideanSpace ℝ (Fin N)}
    (hflow : IsWnGradientFlow A b 2 (fun _ ↦ ηtilde) (fun _ ↦ 1) r u)
    (hr0 : 0 < r 0) (hu0_pos : isPosVec (u 0)) (hu0_norm : ‖u 0‖ = 1)
    (hv : ∃ v, isPosVec v ∧ A.toEuclideanLin v = 0) :
    ∃ xprod_inf : EuclideanSpace ℝ (Fin N),
      Filter.Tendsto (fun t ↦ hadamardPowNat (polarParam (r t) (u t)) 2)
        Filter.atTop (nhds xprod_inf) := by
  by_cases hN : N = 0
  · subst hN
    have hu0_zero : u 0 = 0 := Subsingleton.elim (u 0) 0
    rw [hu0_zero, norm_zero] at hu0_norm
    norm_num at hu0_norm
  · let E := WithLp 2 (ℝ × EuclideanSpace ℝ (Fin N))
    let eProd := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (EuclideanSpace ℝ (Fin N))
    let fstL : E →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin N))).comp
      (eProd : E →L[ℝ] ℝ × EuclideanSpace ℝ (Fin N))
    let sndL : E →L[ℝ] EuclideanSpace ℝ (Fin N) :=
      (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin N))).comp
        (eProd : E →L[ℝ] ℝ × EuclideanSpace ℝ (Fin N))
    let U : Set E := {z | 1 / 2 < ‖z.snd‖ ^ 2}
    have hU_open : IsOpen U :=
      isOpen_lt continuous_const (sndL.continuous.norm.pow 2)
    have hf_cont : Continuous (wnEnergyL2 A b ηtilde) := by
      have hpow2 : Continuous (fun z : E ↦ hadamardPowNat z.snd 2) := by
        have hfun : (fun z : E ↦ hadamardPowNat z.snd 2) =
            (fun z : E ↦ (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ ℝ)).symm
              (fun i : Fin N ↦ z.snd i ^ 2)) :=
          funext fun z ↦ hadamardPowNat_def z.snd 2
        rw [hfun]
        refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ ℝ)).symm.continuous.comp
          (continuous_pi fun i ↦ ?_)
        exact ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).continuous.comp
          sndL.continuous).pow 2
      have hcoeff : Continuous (fun z : E ↦ z.fst ^ 2 * ηtilde * invSmooth (‖z.snd‖ ^ 2)) :=
        ((fstL.continuous.pow 2).mul continuous_const).mul
          (continuous_invSmooth.comp (sndL.continuous.norm.pow 2))
      have hres : Continuous (fun z : E ↦
          A.toEuclideanLin ((z.fst ^ 2 * ηtilde * invSmooth (‖z.snd‖ ^ 2)) •
            hadamardPowNat z.snd 2) - b) :=
        (A.toEuclideanLin.continuous_of_finiteDimensional.comp (hcoeff.smul hpow2)).sub
          continuous_const
      exact continuous_const.mul (hres.norm.pow 2)
    have hf_an : AnalyticOnNhd ℝ (wnEnergyL2 A b ηtilde) U := by
      intro z hz
      let coordL : Fin N → E →L[ℝ] ℝ := fun i ↦
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).comp sndL
      have hcoord : ∀ (w : E) (k : Fin N), coordL k w = w.snd k := fun _ _ ↦ rfl
      have hfst_eq : ∀ w : E, fstL w = w.fst := fun _ ↦ rfl
      let g : E → ℝ := fun w ↦
        (1 / 4 : ℝ) * ∑ j : Fin M,
          ((∑ i : Fin N, A j i * ((fstL w) ^ 2 * ηtilde *
            (∑ k : Fin N, (coordL k w) ^ 2)⁻¹ * (coordL i w) ^ 2)) - b j) ^ 2
      have hnorm_an : AnalyticAt ℝ (fun w : E ↦ ∑ k : Fin N, (coordL k w) ^ 2) z :=
        (Finset.analyticAt_sum Finset.univ fun k _ ↦ ((coordL k).analyticAt z).pow 2).congr
          (Filter.Eventually.of_forall fun w ↦ by simp)
      have hnorm_ne : (∑ k : Fin N, (coordL k z) ^ 2) ≠ 0 := by
        have heq : (∑ k : Fin N, (coordL k z) ^ 2) = ‖z.snd‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp_rw [hcoord, Real.norm_eq_abs, sq_abs]
        rw [heq]
        have hz' : 1 / 2 < ‖z.snd‖ ^ 2 := hz
        linarith
      have hcoeff_an : AnalyticAt ℝ (fun w : E ↦
          (fstL w) ^ 2 * ηtilde * (∑ k : Fin N, (coordL k w) ^ 2)⁻¹) z :=
        (((fstL.analyticAt z).pow 2).mul analyticAt_const).mul (hnorm_an.inv hnorm_ne)
      have hg_an : AnalyticAt ℝ g z := by
        have h1 := (analyticAt_const (v := (1 / 4 : ℝ)) (x := z)).mul
          (Finset.analyticAt_sum (Finset.univ : Finset (Fin M)) fun j _ ↦
            ((Finset.analyticAt_sum (Finset.univ : Finset (Fin N)) fun i _ ↦
              (analyticAt_const (v := A j i) (x := z)).mul
                (hcoeff_an.mul (((coordL i).analyticAt z).pow 2))).sub
              (analyticAt_const (v := b j) (x := z))).pow 2)
        exact h1.congr (Filter.Eventually.of_forall fun w ↦ by simp [g])
      refine hg_an.congr ?_
      filter_upwards [hU_open.mem_nhds hz] with w hw
      have hnorm_w : (∑ k : Fin N, (coordL k w) ^ 2) = ‖w.snd‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp_rw [hcoord, Real.norm_eq_abs, sq_abs]
      have hw' : 1 / 2 < ‖w.snd‖ ^ 2 := hw
      have hinv_w : invSmooth (‖w.snd‖ ^ 2) = (∑ k : Fin N, (coordL k w) ^ 2)⁻¹ := by
        rw [invSmooth_eq_inv hw', hnorm_w]
      dsimp only [g, wnEnergyL2]
      rw [EuclideanSpace.norm_sq_eq]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hdiff : (A.toEuclideanLin ((w.fst ^ 2 * ηtilde * invSmooth (‖w.snd‖ ^ 2)) •
          hadamardPowNat w.snd 2) - b) j =
          (∑ i : Fin N, A j i * ((fstL w) ^ 2 * ηtilde *
            (∑ k : Fin N, (coordL k w) ^ 2)⁻¹ * (coordL i w) ^ 2)) - b j := by
        rw [PiLp.sub_apply]
        congr 1
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          PiLp.smul_apply, smul_eq_mul, hadamardPowNat_apply, hinv_w, hfst_eq, hcoord]
      rw [Real.norm_eq_abs, sq_abs, hdiff]
    have hgrad_eq : ∀ z ∈ U,
        gradient (wnEnergyL2 A b ηtilde) z =
          WithLp.toLp 2 (Real.sqrt ηtilde * gradWnLossR A b 2 (Real.sqrt ηtilde * z.fst) z.snd,
            gradWnLossU A b 2 (Real.sqrt ηtilde * z.fst) z.snd) := by
      intro z hz
      let gstar : E := WithLp.toLp 2
        (Real.sqrt ηtilde * gradWnLossR A b 2 (Real.sqrt ηtilde * z.fst) z.snd,
          gradWnLossU A b 2 (Real.sqrt ηtilde * z.fst) z.snd)
      have hf_diff : DifferentiableAt ℝ (wnEnergyL2 A b ηtilde) z := (hf_an z hz).differentiableAt
      have hf_deriv : ∀ v : E, (fderiv ℝ (wnEnergyL2 A b ηtilde) z) v = ⟪gstar, v⟫_ℝ := by
        intro v
        have hline : HasDerivAt (fun τ : ℝ ↦ z + τ • v) v 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
        have hfd : HasFDerivAt (wnEnergyL2 A b ηtilde)
            (fderiv ℝ (wnEnergyL2 A b ηtilde) z) (z + (0 : ℝ) • v) := by
          convert hf_diff.hasFDerivAt
          simp
        have hcomp := hfd.comp_hasDerivAt 0 hline
        have hz_ne : z.snd ≠ 0 := by
          intro hzero
          have hz' : 1 / 2 < ‖z.snd‖ ^ 2 := hz
          rw [hzero, norm_zero] at hz'
          linarith
        have hcurve := hasDerivAt_wnLoss_comp A b (by omega : 1 ≤ 2)
          (r := fun τ ↦ Real.sqrt ηtilde * (z + τ • v).fst)
          (r' := Real.sqrt ηtilde * v.fst)
          (u := fun τ ↦ (z + τ • v).snd)
          (u' := v.snd)
          (t := 0) ?_ ?_ (by simpa using hz_ne)
        · have hev : (fun τ ↦
              wnLoss A b 2 (Real.sqrt ηtilde * (z + τ • v).fst) (z + τ • v).snd) =ᶠ[𝓝 (0 : ℝ)]
              (fun τ ↦ wnEnergyL2 A b ηtilde (z + τ • v)) := by
            filter_upwards [hline.continuousAt.eventually (hU_open.mem_nhds (by simpa using hz))]
              with τ hτ
            exact (wnEnergyL2_eq_wnLoss A b hη hτ).symm
          have hcomp' := hcomp.congr_of_eventuallyEq hev
          have huniq := hcomp'.unique hcurve
          rw [WithLp.prod_inner_apply, huniq]
          dsimp only [gstar]
          simp only [RCLike.inner_apply, conj_trivial, zero_smul, add_zero]
          ring_nf
          rfl
        · exact (fstL.hasFDerivAt.comp_hasDerivAt 0 hline).const_mul (Real.sqrt ηtilde)
        · exact sndL.hasFDerivAt.comp_hasDerivAt 0 hline
      have hfd_eq : fderiv ℝ (wnEnergyL2 A b ηtilde) z = InnerProductSpace.toDual ℝ E gstar := by
        ext v
        rw [hf_deriv v, InnerProductSpace.toDual_apply_apply]
      rw [gradient, hfd_eq, LinearIsometryEquiv.symm_apply_apply]
    obtain ⟨R, hR_pos, _, _, hr_ub, _⟩ :=
      boundedness_L2_unconditional hη hflow hr0 hu0_pos hu0_norm hv
    have hunorm : ∀ t ≥ (0 : ℝ), ‖u t‖ = 1 := fun t ht ↦ (constant_norm hflow ht).trans hu0_norm
    have hru_pos : ∀ t ≥ (0 : ℝ), 0 < r t ∧ isPosVec (u t) := fun t ht ↦
      non_negative (le_refl 2) continuousOn_const continuousOn_const hflow hr0 hu0_pos ht
    let z : ℝ → E := fun t ↦ WithLp.toLp 2 (r t / Real.sqrt ηtilde, u t)
    have hz_mem : ∀ t ≥ (0 : ℝ), z t ∈ U := fun t ht ↦ by
      change 1 / 2 < ‖(z t).snd‖ ^ 2
      have h1 : (z t).snd = u t := rfl
      rw [h1, hunorm t ht]
      norm_num
    have hz_bdd : ∃ Rz : ℝ, ∀ t ≥ (0 : ℝ), ‖z t‖ ≤ Rz := by
      refine ⟨R / Real.sqrt ηtilde + 1, fun t ht ↦ ?_⟩
      have hsq : ‖z t‖ ^ 2 = (r t / Real.sqrt ηtilde) ^ 2 + ‖u t‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
        simp only [z, RCLike.inner_apply, conj_trivial]
        rw [sq, real_inner_self_eq_norm_sq]
      rw [hunorm t ht, one_pow] at hsq
      have hr_le : r t / Real.sqrt ηtilde ≤ R / Real.sqrt ηtilde :=
        div_le_div_of_nonneg_right (hr_ub t ht) (Real.sqrt_nonneg _)
      have hr_nn : 0 ≤ r t / Real.sqrt ηtilde :=
        div_nonneg (hru_pos t ht).1.le (Real.sqrt_nonneg _)
      have hsq_le : ‖z t‖ ^ 2 ≤ (R / Real.sqrt ηtilde + 1) ^ 2 := by nlinarith
      nlinarith [norm_nonneg (z t), div_nonneg hR_pos.le (Real.sqrt_nonneg ηtilde)]
    have hz_cluster : ∀ p : E, MapClusterPt p Filter.atTop z → p ∈ U := by
      intro p hp
      have hS_closed : IsClosed {w : E | ‖w.snd‖ = 1} :=
        isClosed_eq sndL.continuous.norm continuous_const
      have hS_mem : {w : E | ‖w.snd‖ = 1} ∈ Filter.map z Filter.atTop := by
        rw [Filter.mem_map]
        filter_upwards [Filter.Ici_mem_atTop (0 : ℝ)] with t ht
        exact hunorm t ht
      have hp_mem : p ∈ closure {w : E | ‖w.snd‖ = 1} :=
        mem_closure_iff_clusterPt.2 (ClusterPt.mono hp (le_principal_iff.2 hS_mem))
      rw [hS_closed.closure_eq] at hp_mem
      have h1 : ‖p.snd‖ = 1 := hp_mem
      change 1 / 2 < ‖p.snd‖ ^ 2
      rw [h1]
      norm_num
    have hz_flow : ∀ t ≥ (0 : ℝ), HasDerivAt z (-gradient (wnEnergyL2 A b ηtilde) (z t)) t := by
      intro t ht
      rw [isWnGradientFlow_def] at hflow
      have hs_d : HasDerivAt (fun τ ↦ r τ / Real.sqrt ηtilde)
          (-(Real.sqrt ηtilde * gradWnLossR A b 2 (r t) (u t))) t := by
        have hd := (hflow t ht).1.div_const (Real.sqrt ηtilde)
        convert hd using 1
        have hsq : Real.sqrt ηtilde ^ 2 = ηtilde := Real.sq_sqrt hη.le
        field_simp [(Real.sqrt_pos.2 hη).ne']
        rw [hsq]
        ring
      have hu_d : HasDerivAt u (-gradWnLossU A b 2 (r t) (u t)) t := by
        simpa using (hflow t ht).2
      have hwith : HasDerivAt z
          (WithLp.toLp 2 (-(Real.sqrt ηtilde * gradWnLossR A b 2 (r t) (u t)),
            -gradWnLossU A b 2 (r t) (u t))) t :=
        eProd.symm.hasFDerivAt.comp_hasDerivAt t (hs_d.prodMk hu_d)
      rw [hgrad_eq (z t) (hz_mem t ht)]
      convert hwith using 1
      have hrt : Real.sqrt ηtilde * (z t).fst = r t := by
        change Real.sqrt ηtilde * (r t / Real.sqrt ηtilde) = r t
        field_simp [(Real.sqrt_pos.2 hη).ne']
      rw [hrt]
      exact WithLp.ofLp_injective _ (Prod.ext rfl rfl)
    obtain ⟨z_star, hz_star_U, hz_lim, _⟩ :=
      lojasiewicz_convergence_of_analyticOn_open hU_open hf_an hf_cont
        hz_mem hz_bdd hz_cluster hz_flow
    have hfst_lim : Filter.Tendsto (fun t ↦ (z t).fst) Filter.atTop (nhds z_star.fst) :=
      fstL.continuous.continuousAt.tendsto.comp hz_lim
    have hsnd_lim : Filter.Tendsto u Filter.atTop (nhds z_star.snd) :=
      sndL.continuous.continuousAt.tendsto.comp hz_lim
    have hr_lim : Filter.Tendsto r Filter.atTop (nhds (Real.sqrt ηtilde * z_star.fst)) := by
      refine (hfst_lim.const_mul (Real.sqrt ηtilde)).congr fun t ↦ ?_
      change Real.sqrt ηtilde * (r t / Real.sqrt ηtilde) = r t
      field_simp [(Real.sqrt_pos.2 hη).ne']
    have hzstar_ne : z_star.snd ≠ 0 := fun hzero ↦ by
      have hz' : 1 / 2 < ‖z_star.snd‖ ^ 2 := hz_star_U
      rw [hzero, norm_zero] at hz'
      linarith
    have hcont_map : ContinuousAt
        (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ hadamardPowNat (polarParam q.1 q.2) 2)
        (Real.sqrt ηtilde * z_star.fst, z_star.snd) := by
      let q0 : ℝ × EuclideanSpace ℝ (Fin N) := (Real.sqrt ηtilde * z_star.fst, z_star.snd)
      have h1 : ContinuousAt (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ q.1) q0 :=
        continuous_fst.continuousAt
      have h2 : ContinuousAt (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ q.2) q0 :=
        continuous_snd.continuousAt
      have hpol : ContinuousAt (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ polarParam q.1 q.2) q0 := by
        have hfun : (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ polarParam q.1 q.2) =
            fun q ↦ (q.1 / ‖q.2‖) • q.2 := funext fun q ↦ polarParam_def q.1 q.2
        rw [hfun]
        exact (h1.div (continuous_norm.continuousAt.comp h2) (norm_ne_zero_iff.2 hzstar_ne)).smul h2
      have hfun2 : (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ hadamardPowNat (polarParam q.1 q.2) 2) =
          fun q ↦ (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ ℝ)).symm
            (fun i ↦ polarParam q.1 q.2 i ^ 2) :=
        funext fun q ↦ hadamardPowNat_def (polarParam q.1 q.2) 2
      rw [hfun2]
      refine ((PiLp.continuousLinearEquiv 2 ℝ
        (fun _ : Fin N ↦ ℝ)).symm.continuous.continuousAt).comp ?_
      rw [continuousAt_pi]
      intro i
      exact ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).continuous.continuousAt.comp
        hpol).pow 2
    exact ⟨hadamardPowNat (polarParam (Real.sqrt ηtilde * z_star.fst) z_star.snd) 2,
      hcont_map.tendsto.comp (hr_lim.prodMk_nhds hsnd_lim)⟩

end ConvergenceL2

end Papers.arxiv_2305_05448
