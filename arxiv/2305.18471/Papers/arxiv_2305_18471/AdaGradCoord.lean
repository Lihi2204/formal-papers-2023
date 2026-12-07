module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bohan Wang, Huishuai Zhang, Zhi-Ming Ma,
   Wei Chen, "Convergence of AdaGrad for Non-convex Objectives: Simple Proofs and Relaxed
   Assumptions", arXiv:2305.18471 (v2), https://arxiv.org/abs/2305.18471. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_18471.SeriesAndProb

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.ConditionalExpectation

/-!
# Theorem 2: Convergence of Coordinatewise AdaGrad (`arXiv:2305.18471v2`)

Formalization of Section 4 (AdaGrad under coordinate-wise affine noise variance) and Appendix B.1
from Wang, Zhang, Ma, and Chen (`arXiv:2305.18471v2`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):
1. Coordinatewise constants `adaGradConstC1`, `adaGradConstC2`, `adaGradConstC3`, and `thm2Bound`.
2. Stage I: `adaGrad_coord_error_le` (`Appendix.tex:105–108`) and `adaGrad_stage1_sum_le`.
3. Stage II: `adaGrad_expected_sum_sqrt_cond_le` and `adaGrad_sq_integral_sqrt_grad_sum_le`.
4. Theorem 2 (`thm:adagrad`, `Main_Results.tex:331–334`): `adaGrad_convergence_explicit` and
   `adaGrad_convergence`.

Example 1 (`example1_linear_regression_separation`) and the joint intended-domain non-vacuity
witness (`adaGrad_intended_domain_nonvacuity`) live in `AdaGradCoordExamples.lean`.
-/

public section

namespace Papers.arxiv_2305_18471

open MeasureTheory Filter ProbabilityTheory
open scoped InnerProductSpace RealInnerProductSpace BigOperators Topology

/-! ## Theorem 2 Constants (`Appendix.tex:114–129`) -/

/-- Constant `C̃₂` in the coordinatewise Stage I bound (`Appendix.tex:114, 119`), incorporating
the exact coordinate sum `∑ l, 1 / √ν_{0,l}` and consistent `4 / η` normalization. -/
noncomputable def adaGradConstC2 {d : ℕ} (L D₁ η : ℝ) (ν₀ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  4 * ((∑ l : Fin d, 1 / Real.sqrt (ν₀.ofLp l)) *
    ((L * η * D₁) ^ 2 + (1 / 2 : ℝ) * D₁ * (L * η) ^ 2) + (L / 2) * η)

theorem adaGradConstC2_def {d : ℕ} (L D₁ η : ℝ) (ν₀ : EuclideanSpace ℝ (Fin d)) :
    adaGradConstC2 L D₁ η ν₀ = 4 * ((∑ l : Fin d, 1 / Real.sqrt (ν₀.ofLp l)) *
      ((L * η * D₁) ^ 2 + (1 / 2 : ℝ) * D₁ * (L * η) ^ 2) + (L / 2) * η) := by rfl

theorem adaGradConstC2_nonneg {d : ℕ} {L D₁ η : ℝ} (hL : 0 ≤ L) (hD₁ : 0 < D₁) (hη : 0 < η)
    (ν₀ : EuclideanSpace ℝ (Fin d)) : 0 ≤ adaGradConstC2 L D₁ η ν₀ := by
  rw [adaGradConstC2_def]
  exact mul_nonneg (by positivity) (add_nonneg (mul_nonneg
    (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)) (by positivity))

/-- Constant `C̃₁` in the coordinatewise Stage I bound (`Appendix.tex:121`), with upper-bounded
telescoping potential `∑ l, (∂_l f(w₁))^2 / √ν_{0,l}` and coordinate sum `∑ l, log ν_{0,l}`. -/
noncomputable def adaGradConstC1 {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (fStar L D₀ D₁ η : ℝ) (w₁ ν₀ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  4 * (f w₁ - fStar) / η +
    2 * D₁ * (∑ l : Fin d, (partialDeriv f l w₁) ^ 2 / Real.sqrt (ν₀.ofLp l)) +
    2 * D₀ * (∑ l : Fin d, 1 / Real.sqrt (ν₀.ofLp l)) -
    adaGradConstC2 L D₁ η ν₀ * (∑ l : Fin d, Real.log (ν₀.ofLp l))

theorem adaGradConstC1_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (fStar L D₀ D₁ η : ℝ) (w₁ ν₀ : EuclideanSpace ℝ (Fin d)) :
    adaGradConstC1 f fStar L D₀ D₁ η w₁ ν₀ = 4 * (f w₁ - fStar) / η +
      2 * D₁ * (∑ l : Fin d, (partialDeriv f l w₁) ^ 2 / Real.sqrt (ν₀.ofLp l)) +
      2 * D₀ * (∑ l : Fin d, 1 / Real.sqrt (ν₀.ofLp l)) -
      adaGradConstC2 L D₁ η ν₀ * (∑ l : Fin d, Real.log (ν₀.ofLp l)) := by rfl

/-- Constant `C̃₃` collecting the `T`-independent offset of `𝔼[∑ l, √ν_{T,l}]`
(`Appendix.tex:125–130`). -/
noncomputable def adaGradConstC3 {d : ℕ} (C₁ C₂ D₁ : ℝ) (ν₀ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  4 * D₁ * C₁ + 48 * (d : ℝ) * C₂ * D₁ * Real.log (4 * (d : ℝ) * C₂ * D₁ + Real.exp 1) +
    2 * ∑ l : Fin d, Real.sqrt (ν₀.ofLp l)

theorem adaGradConstC3_def {d : ℕ} (C₁ C₂ D₁ : ℝ) (ν₀ : EuclideanSpace ℝ (Fin d)) :
    adaGradConstC3 C₁ C₂ D₁ ν₀ = 4 * D₁ * C₁ +
      48 * (d : ℝ) * C₂ * D₁ * Real.log (4 * (d : ℝ) * C₂ * D₁ + Real.exp 1) +
      2 * ∑ l : Fin d, Real.sqrt (ν₀.ofLp l) := by rfl

/-- Explicit high-probability upper bound for coordinatewise AdaGrad in Theorem 2
(`Main_Results.tex:331–334`, `Appendix.tex:132`). -/
noncomputable def thm2Bound (d : ℕ) (D₀ C₁ C₂ C₃ : ℝ) (T : ℕ) (δ : ℝ) : ℝ :=
  2 * (d : ℝ) * Real.sqrt (2 * D₀) *
      (2 * (d : ℝ) * C₂ * Real.log (2 * (d : ℝ) * Real.sqrt (2 * D₀ * (T : ℝ)) + C₃) + C₁) /
      (Real.sqrt (T : ℝ) * δ ^ 2) +
    C₃ * (C₁ + 2 * (d : ℝ) * C₂ *
      Real.log (2 * (d : ℝ) * Real.sqrt (2 * D₀ * (T : ℝ)) + C₃)) / ((T : ℝ) * δ ^ 2)

theorem thm2Bound_def (d : ℕ) (D₀ C₁ C₂ C₃ : ℝ) (T : ℕ) (δ : ℝ) :
    thm2Bound d D₀ C₁ C₂ C₃ T δ = 2 * (d : ℝ) * Real.sqrt (2 * D₀) *
        (2 * (d : ℝ) * C₂ * Real.log (2 * (d : ℝ) * Real.sqrt (2 * D₀ * (T : ℝ)) + C₃) + C₁) /
        (Real.sqrt (T : ℝ) * δ ^ 2) +
      C₃ * (C₁ + 2 * (d : ℝ) * C₂ *
        Real.log (2 * (d : ℝ) * Real.sqrt (2 * D₀ * (T : ℝ)) + C₃)) / ((T : ℝ) * δ ^ 2) := by rfl

/-! ## Private Algebraic, Measurability, and Integrability Helpers -/

section Helpers
private theorem div_le_div_nonneg {a b c r : ℝ} (ha : 0 ≤ a) (hac : a ≤ c) (hr : 0 < r)
    (hrb : r ≤ b) : a / b ≤ c / r :=
  (div_le_div_of_nonneg_left ha hr hrb).trans (div_le_div_of_nonneg_right hac hr.le)
private theorem dim0_grad_zero (f : EuclideanSpace ℝ (Fin 0) → ℝ) (x : EuclideanSpace ℝ (Fin 0)) :
    gradient f x = 0 := by ext i; exact Fin.elim0 i

section AlgHelpers
variable {Ω : Type*} {d : ℕ}
private theorem sum_sqrt_init_pos (hd : 1 ≤ d) {ν₀ : EuclideanSpace ℝ (Fin d)}
    (hν₀ : ∀ l, 0 < ν₀.ofLp l) : 0 < ∑ l : Fin d, Real.sqrt (ν₀.ofLp l) :=
  (Real.sqrt_pos.mpr (hν₀ ⟨0, hd⟩)).trans_le (Finset.single_le_sum
    (fun _ _ ↦ Real.sqrt_nonneg _) (Finset.mem_univ (⟨0, hd⟩ : Fin d)))
private theorem norm_invSqrt_sq {ν u : EuclideanSpace ℝ (Fin d)} (hν : ∀ l, 0 < ν.ofLp l) :
    ‖hadamardMul (hadamardInvSqrt ν) u‖ ^ 2 = ∑ l : Fin d, (u.ofLp l) ^ 2 / ν.ofLp l := by
  rw [norm_hadamardMul_sq]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [hadamardInvSqrt_ofLp, div_pow, one_pow, Real.sq_sqrt (hν l).le, one_div_mul_eq_div]
private theorem cond_prev_add (ν₀ : EuclideanSpace ℝ (Fin d))
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) (l : Fin d) :
    (adaGradCond ν₀ g t ω).ofLp l = (adaGradCond ν₀ g (t - 1) ω).ofLp l + ((g t ω).ofLp l) ^ 2 :=
  by obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht; simp
private theorem cond_sum_ite (ν₀ : EuclideanSpace ℝ (Fin d))
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) (l : Fin d) (k : ℕ) :
    ∑ s ∈ Finset.Icc 0 k, (if s = 0 then ν₀.ofLp l else ((g s ω).ofLp l) ^ 2) =
      (adaGradCond ν₀ g k ω).ofLp l := by
  rw [adaGradCond_ofLp_eq_sum]; induction k with | zero => simp | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_Icc_succ_top (by omega),
      ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), add_assoc]
private theorem inv_sqrt_diff_bd {ν₀ : EuclideanSpace ℝ (Fin d)} (hν₀ : ∀ l, 0 < ν₀.ofLp l)
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) (l : Fin d) :
    0 ≤ 1 / Real.sqrt ((adaGradCond ν₀ g (t - 1) ω).ofLp l) -
        1 / Real.sqrt ((adaGradCond ν₀ g t ω).ofLp l) ∧
      1 / Real.sqrt ((adaGradCond ν₀ g (t - 1) ω).ofLp l) -
        1 / Real.sqrt ((adaGradCond ν₀ g t ω).ofLp l) ≤ 1 / Real.sqrt (ν₀.ofLp l) :=
  ⟨sub_nonneg.mpr <| one_div_le_one_div_of_le (Real.sqrt_pos.mpr (adaGradCond_ofLp_pos hν₀ g _ ω
    l)) (Real.sqrt_le_sqrt (adaGradCond_ofLp_mono ν₀ g (Nat.sub_le t 1) ω l)), by
    linarith [one_div_le_one_div_of_le (Real.sqrt_pos.mpr (hν₀ l)) (Real.sqrt_le_sqrt
      (adaGradCond_ofLp_ge_init ν₀ g (t - 1) ω l)),
      show 0 ≤ 1 / Real.sqrt ((adaGradCond ν₀ g t ω).ofLp l) by positivity]⟩
private theorem g_sq_add_le_one {ν₀ : EuclideanSpace ℝ (Fin d)} (hν₀ : ∀ l, 0 < ν₀.ofLp l)
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) (l : Fin d) :
    ((g t ω).ofLp l) ^ 2 / (Real.sqrt ((adaGradCond ν₀ g t ω).ofLp l) +
      Real.sqrt ((adaGradCond ν₀ g (t - 1) ω).ofLp l)) ^ 2 ≤ 1 := by
  have hp1 := Real.sqrt_pos.mpr (adaGradCond_ofLp_pos hν₀ g t ω l)
  have hp2 := Real.sqrt_pos.mpr (adaGradCond_ofLp_pos hν₀ g (t - 1) ω l)
  rw [div_le_one (sq_pos_of_pos (by linarith))]
  exact (sq_g_ofLp_le_adaGradCond (fun j ↦ (hν₀ j).le) g ht ω l).trans
    (by nlinarith [Real.sq_sqrt (adaGradCond_ofLp_pos hν₀ g t ω l).le, hp1, hp2])
private theorem norm_grad_bdd {f : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ} (hsm : IsLSmooth L f)
    (η : ℝ) (w₁ : EuclideanSpace ℝ (Fin d)) {ν₀ : EuclideanSpace ℝ (Fin d)}
    (hν₀ : ∀ l, 0 < ν₀.ofLp l) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ω, ‖gradient f (adaGradIter η w₁ ν₀ g t ω)‖ ≤ M := by
  rcases isLSmooth_iff.mp hsm with ⟨hL0, _, hLip⟩
  refine ⟨L * ((t : ℝ) * (|η| * Real.sqrt (d : ℝ))) + ‖gradient f w₁‖, by positivity, fun ω ↦ ?_⟩
  have h1 := norm_add_le (gradient f (adaGradIter η w₁ ν₀ g t ω) - gradient f w₁) (gradient f w₁)
  rw [sub_add_cancel] at h1; linarith [hLip (adaGradIter η w₁ ν₀ g t ω) w₁,
    mul_le_mul_of_nonneg_left (adaGradIter_sub_init_norm_le η w₁ hν₀ g t ω) hL0]
private theorem abs_pd_le (f : EuclideanSpace ℝ (Fin d) → ℝ) (l : Fin d)
    (w : EuclideanSpace ℝ (Fin d)) : |partialDeriv f l w| ≤ ‖gradient f w‖ := by
  rw [partialDeriv_def, ← Real.norm_eq_abs]; exact PiLp.norm_apply_le (gradient f w) l
private theorem sum_Icc_sub_succ (φ : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, (φ t - φ (t + 1)) = φ 1 - φ (T + 1) := by
  induction T with | zero => simp | succ k ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; ring
private theorem sum_Icc_sub_prev' (φ : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, (φ (t - 1) - φ t) = φ 0 - φ T := by
  induction T with | zero => simp | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.add_sub_cancel]; ring
private theorem sum_Icc_step_le_sum_Icc (F : ℕ → ℝ) (h0 : F 0 = 0) (hnn : ∀ s, 0 ≤ F s) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, F (t - 1) ≤ ∑ t ∈ Finset.Icc 1 T, F t := by
  have hid (n : ℕ) : ∑ t ∈ Finset.Icc 1 n, F (t - 1) + F n = F 0 + ∑ t ∈ Finset.Icc 1 n, F t := by
    induction n with | zero => simp | succ k ih =>
      rw [Finset.sum_Icc_succ_top (by omega), Nat.add_sub_cancel,
        Finset.sum_Icc_succ_top (by omega)]; linarith
  linarith [hid T, h0, hnn T]
private theorem sum_log_le_mul_log_sum_sqrt {y : Fin d → ℝ} (hy : ∀ l, 0 < y l) :
    ∑ l : Fin d, Real.log (y l) ≤ 2 * (d : ℝ) * Real.log (∑ l : Fin d, Real.sqrt (y l)) := by
  refine (Finset.sum_le_sum (g := fun _ ↦ 2 * Real.log (∑ l : Fin d, Real.sqrt (y l)))
    fun l _ ↦ ?_).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_fin]; ring)
  rw [show y l = (Real.sqrt (y l)) ^ (2 : ℕ) by rw [Real.sq_sqrt (hy l).le], Real.log_pow]
  push_cast; exact mul_le_mul_of_nonneg_left (Real.log_le_log (Real.sqrt_pos.mpr (hy l))
    (Finset.single_le_sum (fun _ _ ↦ Real.sqrt_nonneg _) (Finset.mem_univ l))) (by norm_num)
private theorem dim0_C_nn {f : EuclideanSpace ℝ (Fin 0) → ℝ} {fStar L D₀ D₁ η : ℝ} (hη : 0 < η)
    (hD₁ : 0 < D₁) (hlb : IsLowerBoundedBy fStar f) (w₁ ν₀ : EuclideanSpace ℝ (Fin 0)) :
    0 ≤ adaGradConstC1 f fStar L D₀ D₁ η w₁ ν₀ ∧ 0 ≤ adaGradConstC3
      (adaGradConstC1 f fStar L D₀ D₁ η w₁ ν₀) (adaGradConstC2 L D₁ η ν₀) D₁ ν₀ := by
  have h1 : 0 ≤ adaGradConstC1 f fStar L D₀ D₁ η w₁ ν₀ := by
    rw [adaGradConstC1_def]; simpa using div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4)
      (sub_nonneg.mpr (isLowerBoundedBy_iff.mp hlb w₁))) hη.le
  refine ⟨h1, ?_⟩; rw [adaGradConstC3_def]; simpa using mul_nonneg (by positivity) h1
private theorem C1_ge_neg_log (f : EuclideanSpace ℝ (Fin d) → ℝ) {fStar L D₀ D₁ η : ℝ}
    (hη : 0 < η) (hlb : IsLowerBoundedBy fStar f) (hD₀ : 0 ≤ D₀) (hD₁ : 0 < D₁)
    (w₁ ν₀ : EuclideanSpace ℝ (Fin d)) : -adaGradConstC2 L D₁ η ν₀ *
      ∑ l : Fin d, Real.log (ν₀.ofLp l) ≤ adaGradConstC1 f fStar L D₀ D₁ η w₁ ν₀ := by
  rw [adaGradConstC1_def]
  have h1 := div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4)
    (sub_nonneg.mpr (isLowerBoundedBy_iff.mp hlb w₁))) hη.le
  have h2 := mul_nonneg (by positivity : 0 ≤ 2 * D₁)
    (Finset.sum_nonneg (s := Finset.univ) fun (l : Fin d) _ ↦
      div_nonneg (sq_nonneg (partialDeriv f l w₁)) (Real.sqrt_nonneg (ν₀.ofLp l)))
  have h3 := mul_nonneg (by positivity : 0 ≤ 2 * D₀)
    (Finset.sum_nonneg (s := Finset.univ) fun (l : Fin d) _ ↦
      one_div_nonneg.mpr (Real.sqrt_nonneg (ν₀.ofLp l)))
  linarith
private theorem C3_ge_sum_sqrt (hd : 1 ≤ d) {C₁ C₂ D₁ : ℝ} (hC₂ : 0 ≤ C₂) (hD₁ : 0 < D₁)
    (ν₀ : EuclideanSpace ℝ (Fin d)) (hν₀ : ∀ l, 0 < ν₀.ofLp l)
    (hC₁ : -C₂ * ∑ l : Fin d, Real.log (ν₀.ofLp l) ≤ C₁) :
    ∑ l : Fin d, Real.sqrt (ν₀.ofLp l) ≤ adaGradConstC3 C₁ C₂ D₁ ν₀ ∧
      0 < adaGradConstC3 C₁ C₂ D₁ ν₀ := by
  let S := ∑ l : Fin d, Real.sqrt (ν₀.ofLp l); let a := 4 * (d : ℝ) * C₂ * D₁
  have hSpos := sum_sqrt_init_pos hd hν₀
  have h4C₁ : 0 ≤ 4 * D₁ * C₁ + 2 * a * Real.log S := by
    have := mul_le_mul_of_nonneg_left (sum_log_le_mul_log_sum_sqrt hν₀) hC₂
    nlinarith [mul_le_mul_of_nonneg_left (show 0 ≤ C₁ + C₂ * ∑ l : Fin d, Real.log (ν₀.ofLp l)
      by linarith) (by positivity : 0 ≤ 4 * D₁)]
  have hS_le : S ≤ adaGradConstC3 C₁ C₂ D₁ ν₀ := by
    rw [adaGradConstC3_def, show 48 * (d : ℝ) * C₂ * D₁ = 12 * a by dsimp [a]; ring]
    rcases eq_or_lt_of_le (by positivity : 0 ≤ a) with ha0 | hapos
    · rw [← ha0, mul_zero, zero_mul] at h4C₁ ⊢; nlinarith
    · have hmul := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
        (div_pos hSpos (by positivity : (0 : ℝ) < 2 * a))) (by positivity : 0 ≤ 2 * a)
      rw [Real.log_div hSpos.ne' (by positivity), mul_sub,
        show 2 * a * (S / (2 * a) - 1) = S - 2 * a by field_simp [hapos.ne']] at hmul
      have hlog2a : Real.log (2 * a) ≤ 2 * Real.log (a + Real.exp 1) := by
        simpa [Real.log_pow] using Real.log_le_log (by positivity : 0 < 2 * a)
          (by nlinarith [Real.one_lt_exp_iff.mpr one_pos] : 2 * a ≤ (a + Real.exp 1) ^ (2 : ℕ))
      nlinarith [mul_nonneg hapos.le (Real.log_nonneg (show 1 ≤ a + Real.exp 1 by
        linarith [Real.one_lt_exp_iff.mpr one_pos]))]
  exact ⟨hS_le, hSpos.trans_le hS_le⟩
private theorem const_log_nn (hd : 1 ≤ d) {C₁ C₂ D₁ z : ℝ} (hC₂ : 0 ≤ C₂)
    (hD₁ : 0 < D₁) (ν₀ : EuclideanSpace ℝ (Fin d)) (hν₀ : ∀ l, 0 < ν₀.ofLp l)
    (hC₁ : -C₂ * ∑ l : Fin d, Real.log (ν₀.ofLp l) ≤ C₁)
    (hz : adaGradConstC3 C₁ C₂ D₁ ν₀ ≤ z) : 0 ≤ C₁ + 2 * (d : ℝ) * C₂ * Real.log z := by
  have hlog := Real.log_le_log (sum_sqrt_init_pos hd hν₀)
    ((C3_ge_sum_sqrt hd hC₂ hD₁ ν₀ hν₀ hC₁).1.trans hz)
  nlinarith [mul_le_mul_of_nonneg_left ((sum_log_le_mul_log_sum_sqrt hν₀).trans
    (mul_le_mul_of_nonneg_left hlog (by positivity))) hC₂]
end AlgHelpers

section MeasHelpers
variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {μ : Measure Ω}
private theorem sm_pd {f : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ} (hsm : IsLSmooth L f) (η : ℝ)
    (w₁ ν₀ : EuclideanSpace ℝ (Fin d)) {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hg : ∀ s ≥ 1, Measurable (g s)) (t : ℕ) (l : Fin d) : StronglyMeasurable[gradFiltration g t]
      (fun ω ↦ partialDeriv f l (adaGradIter η w₁ ν₀ g t ω)) := by
  simp_rw [partialDeriv_def]; exact ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ)
    l).measurable.comp (stronglyMeasurable_grad_adaGradIter hsm.continuous_gradient η w₁ ν₀
    hg t).measurable).stronglyMeasurable
private theorem measurable_sqrt_cond (ν₀ : EuclideanSpace ℝ (Fin d))
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hg : ∀ s ≥ 1, Measurable (g s)) (t : ℕ) (l : Fin d) :
    Measurable (fun ω ↦ Real.sqrt ((adaGradCond ν₀ g t ω).ofLp l)) :=
  Real.continuous_sqrt.measurable.comp ((stronglyMeasurable_adaGradCond_ofLp ν₀ hg t
    l).measurable.mono ((gradFiltration g).le _) le_rfl)
private theorem sm_cond_prev (ν₀ : EuclideanSpace ℝ (Fin d))
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hg : ∀ s ≥ 1, Measurable (g s))
    {t : ℕ} (ht : 1 ≤ t) (l : Fin d) :
    StronglyMeasurable[gradFiltration g t] (fun ω ↦ (adaGradCond ν₀ g (t - 1) ω).ofLp l) := by
  have h := stronglyMeasurable_adaGradCond_ofLp ν₀ hg (t - 1) l; rwa [Nat.sub_add_cancel ht] at h
private theorem measurable_iter (η : ℝ) (w₁ ν₀ : EuclideanSpace ℝ (Fin d))
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hg : ∀ s ≥ 1, Measurable (g s)) (t : ℕ) :
    Measurable (adaGradIter η w₁ ν₀ g t) :=
  (stronglyMeasurable_adaGradIter η w₁ ν₀ hg t).measurable.mono ((gradFiltration g).le _) le_rfl
private theorem measurable_g_ofLp {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hg : ∀ s ≥ 1, Measurable (g s)) {t : ℕ} (ht : 1 ≤ t) (l : Fin d) :
    Measurable (fun ω ↦ (g t ω).ofLp l) :=
  (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) l).measurable.comp (hg t ht)
private theorem inv_sqrt_prev_sm_bd {ν₀ : EuclideanSpace ℝ (Fin d)} (hν₀ : ∀ l, 0 < ν₀.ofLp l)
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hg : ∀ s ≥ 1, Measurable (g s))
    {t : ℕ} (ht : 1 ≤ t) (l : Fin d) : StronglyMeasurable[gradFiltration g t]
      (fun ω ↦ 1 / Real.sqrt ((adaGradCond ν₀ g (t - 1) ω).ofLp l)) ∧
      ∀ ω, ‖1 / Real.sqrt ((adaGradCond ν₀ g (t - 1) ω).ofLp l)‖ ≤ 1 / Real.sqrt (ν₀.ofLp l) :=
  ⟨(measurable_const.div (Real.continuous_sqrt.measurable.comp
    (sm_cond_prev ν₀ hg ht l).measurable)).stronglyMeasurable, fun ω ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact one_div_le_one_div_of_le
      (Real.sqrt_pos.mpr (hν₀ l)) (Real.sqrt_le_sqrt (adaGradCond_ofLp_ge_init ν₀ g (t - 1) ω l))⟩
private theorem int_div_sqrt {ν₀ : EuclideanSpace ℝ (Fin d)} (hν₀ : ∀ l, 0 < ν₀.ofLp l)
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hg : ∀ s ≥ 1, Measurable (g s)) {F : Ω → ℝ}
    (hFm : Measurable F) (hFi : Integrable F μ) (hF0 : ∀ ω, 0 ≤ F ω) (k : ℕ) (l : Fin d) :
    Integrable (fun ω ↦ F ω / Real.sqrt ((adaGradCond ν₀ g k ω).ofLp l)) μ :=
  (hFi.div_const (Real.sqrt (ν₀.ofLp l))).mono' (hFm.div (measurable_sqrt_cond ν₀ hg k
    l)).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hF0 ω) (Real.sqrt_nonneg _))]
    exact div_le_div_nonneg (hF0 ω) le_rfl (Real.sqrt_pos.mpr (hν₀ l))
      (Real.sqrt_le_sqrt (adaGradCond_ofLp_ge_init ν₀ g k ω l)))
private theorem int_err_coord {f : EuclideanSpace ℝ (Fin d) → ℝ} {L η : ℝ}
    (w₁ : EuclideanSpace ℝ (Fin d)) {ν₀ : EuclideanSpace ℝ (Fin d)} (hη : 0 < η)
    (hν₀ : ∀ l, 0 < ν₀.ofLp l) (hsm : IsLSmooth L f) {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hg_meas : ∀ s ≥ 1, Measurable (g s)) (t : ℕ)
    (hgl_int : ∀ l, Integrable (fun ω ↦ (g t ω).ofLp l) μ) (l : Fin d) :
    Integrable (fun ω ↦ η * partialDeriv f l (adaGradIter η w₁ ν₀ g t ω) * (1 / Real.sqrt
      ((adaGradCond ν₀ g (t - 1) ω).ofLp l) - 1 / Real.sqrt ((adaGradCond ν₀ g t ω).ofLp l)) *
      (g t ω).ofLp l) μ := by
  obtain ⟨M, hM0, hM⟩ := norm_grad_bdd hsm η w₁ hν₀ g t
  refine (hgl_int l).bdd_mul (c := η * M / Real.sqrt (ν₀.ofLp l)) ((measurable_const.mul ((sm_pd
    hsm η w₁ ν₀ hg_meas t l).measurable.mono ((gradFiltration g).le t) le_rfl)).mul
    ((measurable_const.div (measurable_sqrt_cond ν₀ hg_meas (t - 1) l)).sub (measurable_const.div
    (measurable_sqrt_cond ν₀ hg_meas t l)))).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  obtain ⟨h0, hle⟩ := inv_sqrt_diff_bd hν₀ g t ω l
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hη, abs_of_nonneg h0, mul_assoc]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul ((abs_pd_le f l _).trans (hM ω)) hle h0 hM0)
    hη.le).trans_eq (by ring)
variable [IsProbabilityMeasure μ]
private theorem int_of_bd {φ : Ω → ℝ} (hφ : Measurable φ) (C : ℝ) (h0 : ∀ ω, 0 ≤ φ ω)
    (hC : ∀ ω, φ ω ≤ C) : Integrable φ μ := (integrable_const C).mono' hφ.aestronglyMeasurable
  (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs, abs_of_nonneg (h0 ω)] using hC ω)
private theorem int_sqrt_nn {X : Ω → ℝ} (hXm : Measurable X) (hXi : Integrable X μ)
    (hnn : ∀ ω, 0 ≤ X ω) : Integrable (fun ω ↦ Real.sqrt (X ω)) μ :=
  ((integrable_const (1 : ℝ)).add hXi).mono' (Real.continuous_sqrt.measurable.comp
    hXm).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
    dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_iff.mpr ⟨by linarith [hnn ω], by nlinarith [hnn ω]⟩)
private theorem int_pd_sq {f : EuclideanSpace ℝ (Fin d) → ℝ} {L η : ℝ} (hsm : IsLSmooth L f)
    (w₁ : EuclideanSpace ℝ (Fin d)) {ν₀ : EuclideanSpace ℝ (Fin d)} (hν₀ : ∀ l, 0 < ν₀.ofLp l)
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hg : ∀ s ≥ 1, Measurable (g s)) (l : Fin d)
    (t k : ℕ) : Integrable (fun ω ↦ (partialDeriv f l (adaGradIter η w₁ ν₀ g t ω)) ^ 2 /
      Real.sqrt ((adaGradCond ν₀ g k ω).ofLp l)) μ := by
  obtain ⟨M, _, hM⟩ := norm_grad_bdd hsm η w₁ hν₀ g t
  refine int_of_bd (((sm_pd hsm η w₁ ν₀ hg t l).pow 2).measurable.mono ((gradFiltration g).le t)
    le_rfl |>.div (measurable_sqrt_cond ν₀ hg k l)) (M ^ 2 / Real.sqrt (ν₀.ofLp l))
    (fun _ ↦ by positivity) fun ω ↦ ?_
  rw [← sq_abs (partialDeriv f l (adaGradIter η w₁ ν₀ g t ω))]
  exact div_le_div_nonneg (sq_nonneg _) (pow_le_pow_left₀ (abs_nonneg _)
    ((abs_pd_le f l _).trans (hM ω)) 2) (Real.sqrt_pos.mpr (hν₀ l))
    (Real.sqrt_le_sqrt (adaGradCond_ofLp_ge_init ν₀ g k ω l))
private theorem int_g_sq {ν₀ : EuclideanSpace ℝ (Fin d)} (hν₀ : ∀ l, 0 < ν₀.ofLp l)
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hg : ∀ s ≥ 1, Measurable (g s)) {t : ℕ} (ht : 1 ≤ t)
    (l : Fin d) : Integrable (fun ω ↦ ((g t ω).ofLp l) ^ 2 / (adaGradCond ν₀ g t ω).ofLp l) μ :=
  int_of_bd (((measurable_g_ofLp hg ht l).pow_const 2).div ((stronglyMeasurable_adaGradCond_ofLp
    ν₀ hg t l).measurable.mono ((gradFiltration g).le _) le_rfl)) 1 (fun ω ↦ div_nonneg (sq_nonneg
    _) (adaGradCond_ofLp_pos hν₀ g t ω l).le) fun ω ↦ (div_le_one (adaGradCond_ofLp_pos hν₀ g t ω
    l)).mpr (sq_g_ofLp_le_adaGradCond (fun j ↦ (hν₀ j).le) g ht ω l)
private theorem int_g_sq_add {ν₀ : EuclideanSpace ℝ (Fin d)} (hν₀ : ∀ l, 0 < ν₀.ofLp l)
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hg : ∀ s ≥ 1, Measurable (g s)) {t : ℕ} (ht : 1 ≤ t)
    (l : Fin d) : Integrable (fun ω ↦ ((g t ω).ofLp l) ^ 2 / (Real.sqrt ((adaGradCond ν₀ g t
      ω).ofLp l) + Real.sqrt ((adaGradCond ν₀ g (t - 1) ω).ofLp l)) ^ 2) μ :=
  int_of_bd (((measurable_g_ofLp hg ht l).pow_const 2).div (((measurable_sqrt_cond ν₀ hg t l).add
    (measurable_sqrt_cond ν₀ hg (t - 1) l)).pow_const 2)) 1 (fun _ ↦ by positivity)
    fun ω ↦ g_sq_add_le_one hν₀ g ht ω l
private theorem sum_log_int_le (hd : 1 ≤ d) {ν₀ : EuclideanSpace ℝ (Fin d)}
    (hν₀ : ∀ l, 0 < ν₀.ofLp l) {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hg : ∀ s ≥ 1, Measurable (g s))
    (hg2 : ∀ l : Fin d, ∀ s ≥ 1, Integrable (fun ω ↦ ((g s ω).ofLp l) ^ 2) μ) (T : ℕ) :
    ∑ l : Fin d, ∫ ω, Real.log ((adaGradCond ν₀ g T ω).ofLp l) ∂μ ≤ 2 * (d : ℝ) *
      Real.log (∫ ω, ∑ l : Fin d, Real.sqrt ((adaGradCond ν₀ g T ω).ofLp l) ∂μ) := by
  have hlog := fun l ↦ integrable_log_adaGradCond_ofLp hν₀ hg l (hg2 l) T
  have hsqrt : Integrable (fun ω ↦ ∑ l : Fin d, Real.sqrt ((adaGradCond ν₀ g T ω).ofLp l)) μ :=
    integrable_finsetSum _ fun l _ ↦ integrable_sqrt_adaGradCond_ofLp hν₀ hg l (hg2 l) T
  have hS₀ := sum_sqrt_init_pos hd hν₀
  have hge (ω) : ∑ l : Fin d, Real.sqrt (ν₀.ofLp l) ≤
      ∑ l : Fin d, Real.sqrt ((adaGradCond ν₀ g T ω).ofLp l) :=
    Finset.sum_le_sum fun l _ ↦ Real.sqrt_le_sqrt (adaGradCond_ofLp_ge_init ν₀ g T ω l)
  have hls : Integrable (fun ω ↦
      Real.log (∑ l : Fin d, Real.sqrt ((adaGradCond ν₀ g T ω).ofLp l))) μ := by
    refine ((integrable_const |Real.log (∑ l : Fin d, Real.sqrt (ν₀.ofLp l))|).add
      (hsqrt.div_const (∑ l : Fin d, Real.sqrt (ν₀.ofLp l)))).mono' (Real.measurable_log.comp
      (Finset.measurable_sum _ fun l _ ↦ measurable_sqrt_cond ν₀ hg T l)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    have hp := hS₀.trans_le (hge ω); have h1 := Real.log_le_sub_one_of_pos (div_pos hp hS₀)
    rw [Real.log_div hp.ne' hS₀.ne'] at h1; dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [Real.log_le_log hS₀ (hge ω),
        neg_abs_le (Real.log (∑ l : Fin d, Real.sqrt (ν₀.ofLp l)))],
      by linarith [le_abs_self (Real.log (∑ l : Fin d, Real.sqrt (ν₀.ofLp l))),
        div_nonneg hp.le hS₀.le]⟩
  refine (integral_finsetSum _ fun l _ ↦ hlog l).symm.trans_le ((integral_mono
    (integrable_finsetSum _ fun l _ ↦ hlog l) (hls.const_mul (2 * (d : ℝ))) fun ω ↦
    sum_log_le_mul_log_sum_sqrt fun l ↦ adaGradCond_ofLp_pos hν₀ g T ω l).trans ?_)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (integral_log_le_log_integral
    (ae_of_all _ fun ω ↦ hS₀.trans_le (hge ω)) hsqrt hls) (by positivity)
end MeasHelpers
end Helpers


/-! ## Section 1: Coordinatewise Auxiliary Bound & Stage I (`Appendix.tex:64–123`) -/

/-- Coordinatewise auxiliary error bound (`Appendix.tex:105–108`): for each coordinate `l` and
`t ≥ 1`, bounds the conditional expectation of the AdaGrad conditioner mismatch term. -/
theorem adaGrad_coord_error_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {L D₀ D₁ η : ℝ} {w₁ ν₀ : EuclideanSpace ℝ (Fin d)}
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hη : 0 < η) (hν₀ : ∀ l, 0 < ν₀.ofLp l) (hsm : IsLSmooth L f)
    (hg : IsUnbiasedStochasticGrad μ f (adaGradIter η w₁ ν₀ g) g)
    (hvar : IsCoordAffineNoiseVariance μ D₀ D₁ f (adaGradIter η w₁ ν₀ g) g)
    {t : ℕ} (ht : 1 ≤ t) (l : Fin d) :
    let w := adaGradIter η w₁ ν₀ g
    let ν := adaGradCond ν₀ g
    let ℱ := gradFiltration g
    μ[fun ω ↦ η * partialDeriv f l (w t ω) *
        (1 / Real.sqrt ((ν (t - 1) ω).ofLp l) - 1 / Real.sqrt ((ν t ω).ofLp l)) *
          (g t ω).ofLp l | ℱ t] ≤ᵐ[μ]
      fun ω ↦
        (3 / 4 : ℝ) * η * (partialDeriv f l (w t ω)) ^ 2 / Real.sqrt ((ν (t - 1) ω).ofLp l) +
          (1 / 2 : ℝ) * (η / Real.sqrt ((ν (t - 1) ω).ofLp l)) * D₀ *
            μ[fun ω' ↦ ((g t ω').ofLp l) ^ 2 /
              (Real.sqrt ((ν t ω').ofLp l) +
                Real.sqrt ((ν (t - 1) ω').ofLp l)) ^ 2 | ℱ t] ω +
          (η / 2) * D₁ *
            μ[fun ω' ↦ adaGradCoordAuxCoord f η w₁ ν₀ g l (t - 1) ω' -
              adaGradCoordAuxCoord f η w₁ ν₀ g l t ω' | ℱ t] ω +
          (η * (L * η * D₁) ^ 2 + (η / 2) * D₁ * (L * η) ^ 2) *
            (1 / Real.sqrt ((ν (t - 1) ω).ofLp l)) *
              ‖hadamardMul (hadamardInvSqrt (ν (t - 1) ω)) (stepGrad g (t - 1) ω)‖ ^ 2 := by
  intro w ν ℱ; have hνl := hν₀ l; have hLip := (isLSmooth_iff.mp hsm).2.2
  rcases isCoordAffineNoiseVariance_iff.mp hvar with ⟨hD₀, hD₁, hvs⟩
  have hgm : ∀ s ≥ 1, Measurable (g s) := fun s hs ↦ (isUnbiasedStochasticGrad_iff.mp hg s hs).1
  obtain ⟨hg2i, hvar_ae⟩ := hvs t ht l; have hm_le : ℱ t ≤ ‹MeasurableSpace Ω› := (ℱ).le t
  have hgli (j) := (EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp
    (isUnbiasedStochasticGrad_iff.mp hg t ht).2.1
  obtain ⟨hism, hibd⟩ := inv_sqrt_prev_sm_bd hν₀ hgm ht l
  have hpds := sm_pd hsm η w₁ ν₀ hgm t l; obtain ⟨M, _, hMb⟩ := norm_grad_bdd hsm η w₁ hν₀ g t
  have hpdb (ω) : |partialDeriv f l (w t ω)| ≤ M := (abs_pd_le f l (w t ω)).trans (hMb ω)
  let err (ω : Ω) := η * partialDeriv f l (w t ω) * (1 / Real.sqrt ((ν (t - 1) ω).ofLp l) -
    1 / Real.sqrt ((ν t ω).ofLp l)) * (g t ω).ofLp l
  let den (ω : Ω) := Real.sqrt ((ν t ω).ofLp l) + Real.sqrt ((ν (t - 1) ω).ofLp l)
  let Z (ω : Ω) := ((g t ω).ofLp l) ^ 2 / den ω
  have herri := int_err_coord w₁ hη hν₀ hsm hgm t hgli l
  have hY2i := int_g_sq_add (μ := μ) hν₀ hgm ht l
  have hZi : Integrable Z μ := (hg2i.div_const (2 * Real.sqrt (ν₀.ofLp l))).mono'
    (((measurable_g_ofLp hgm ht l).pow_const 2).div ((measurable_sqrt_cond ν₀ hgm t l).add
      (measurable_sqrt_cond ν₀ hgm (t - 1) l))).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
      have h1 := Real.sqrt_le_sqrt (adaGradCond_ofLp_ge_init ν₀ g t ω l)
      have h2 := Real.sqrt_le_sqrt (adaGradCond_ofLp_ge_init ν₀ g (t - 1) ω l)
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (by dsimp [den]; positivity))]
      exact div_le_div_nonneg (sq_nonneg _) le_rfl (by positivity) (by dsimp [den]; linarith))
  have hXY : (fun ω ↦ |(g t ω).ofLp l| * (|(g t ω).ofLp l| / den ω)) = Z :=
    funext fun ω ↦ by dsimp [Z]; rw [mul_div_assoc', ← sq, sq_abs]
  have hcs : (fun ω ↦ (μ[Z | ℱ t] ω) ^ 2) ≤ᵐ[μ] fun ω ↦ μ[fun ω' ↦ ((g t ω').ofLp l) ^ 2 | ℱ t]
      ω * μ[fun ω' ↦ ((g t ω').ofLp l) ^ 2 / (den ω') ^ 2 | ℱ t] ω := by
    simpa [hXY, sq_abs, div_pow] using sq_condExp_mul_le (m := ℱ t)
      (X := fun ω ↦ |(g t ω).ofLp l|) (Y := fun ω ↦ |(g t ω).ofLp l| / den ω)
      (by simpa [sq_abs] using hg2i) (by simpa [div_pow, sq_abs] using hY2i) (by rwa [hXY])
  let coef (ω : Ω) := η * |partialDeriv f l (w t ω)| / Real.sqrt ((ν (t - 1) ω).ofLp l)
  have hcs_sm : StronglyMeasurable[ℱ t] coef := ((measurable_const.mul
    (continuous_abs.measurable.comp hpds.measurable)).div (Real.continuous_sqrt.measurable.comp
      (sm_cond_prev ν₀ hgm ht l).measurable)).stronglyMeasurable
  have hcbd : ∀ᵐ ω ∂μ, ‖coef ω‖ ≤ η * M / Real.sqrt (ν₀.ofLp l) := ae_of_all _ fun ω ↦ by
    rw [Real.norm_eq_abs]; dsimp [coef]; rw [abs_of_nonneg (by positivity)]
    exact div_le_div_nonneg (by positivity) (mul_le_mul_of_nonneg_left (hpdb ω) hη.le)
      (Real.sqrt_pos.mpr hνl) (Real.sqrt_le_sqrt (adaGradCond_ofLp_ge_init ν₀ g (t - 1) ω l))
  have herr_abs (ω) : |err ω| ≤ coef ω * Z ω := by
    dsimp [err, coef, Z, den]
    have hu := adaGradCond_ofLp_pos hν₀ g (t - 1) ω l; have hsu := Real.sqrt_pos.mpr hu
    have hvp := adaGradCond_ofLp_pos hν₀ g t ω l; have hsv := Real.sqrt_pos.mpr hvp
    have hv := cond_prev_add ν₀ g ht ω l; have hdnn := (inv_sqrt_diff_bd hν₀ g t ω l).1
    have hg_le : |(g t ω).ofLp l| ≤ Real.sqrt ((ν t ω).ofLp l) :=
      (Real.sqrt_sq_eq_abs _).symm ▸ Real.sqrt_le_sqrt (by linarith [sq_nonneg ((g t ω).ofLp l)])
    have hid : (1 / Real.sqrt ((ν (t - 1) ω).ofLp l) - 1 / Real.sqrt ((ν t ω).ofLp l)) *
        Real.sqrt ((ν t ω).ofLp l) = ((g t ω).ofLp l) ^ 2 / (Real.sqrt ((ν (t - 1) ω).ofLp l) *
          (Real.sqrt ((ν t ω).ofLp l) + Real.sqrt ((ν (t - 1) ω).ofLp l))) := by
      rw [sub_mul, one_div_mul_cancel hsv.ne', one_div_mul_eq_div, div_sub_one hsu.ne',
        div_eq_div_iff hsu.ne' (mul_ne_zero hsu.ne' (add_pos hsv hsu).ne')]
      nlinarith [Real.sq_sqrt hvp.le, Real.sq_sqrt hu.le]
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hη, abs_of_nonneg hdnn, mul_assoc (η * _)]
    exact (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hg_le hdnn).trans_eq hid)
      (by positivity)).trans_eq (by rw [div_mul_div_comm, ← mul_div_assoc'])
  have hstep1 : μ[err | ℱ t] ≤ᵐ[μ] coef * μ[Z | ℱ t] := by
    filter_upwards [condExp_mono (m := ℱ t) herri herri.abs (ae_of_all _ fun _ ↦ le_abs_self _),
      condExp_mono (m := ℱ t) herri.abs (hZi.bdd_mul (hcs_sm.mono hm_le).aestronglyMeasurable
        hcbd) (ae_of_all _ herr_abs), condExp_stronglyMeasurable_mul_of_bound hm_le hcs_sm hZi
        (η * M / Real.sqrt (ν₀.ofLp l)) hcbd] with ω ha hm hp; exact ha.trans (hm.trans_eq hp)
  let invS (ω : Ω) := 1 / Real.sqrt ((ν (t - 1) ω).ofLp l)
  let pdSq (ω : Ω) := (partialDeriv f l (w t ω)) ^ 2
  let invDiff (ω : Ω) := 1 / Real.sqrt ((ν (t - 1) ω).ofLp l) - 1 / Real.sqrt ((ν t ω).ofLp l)
  have hpdS_sm : StronglyMeasurable[ℱ t] pdSq := hpds.pow 2
  have hpdS_bd : ∀ᵐ ω ∂μ, ‖pdSq ω‖ ≤ M ^ 2 := ae_of_all _ fun ω ↦ by
    rw [Real.norm_eq_abs]; dsimp [pdSq]; rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hpdb ω) 2
  have hinvDi : Integrable invDiff μ := int_of_bd ((measurable_const.div (measurable_sqrt_cond ν₀
    hgm (t - 1) l)).sub (measurable_const.div (measurable_sqrt_cond ν₀ hgm t l)))
    (1 / Real.sqrt (ν₀.ofLp l)) (fun ω ↦ (inv_sqrt_diff_bd hν₀ g t ω l).1)
    fun ω ↦ (inv_sqrt_diff_bd hν₀ g t ω l).2
  have hinvY : invS * (fun ω ↦ ((g t ω).ofLp l) ^ 2 / (den ω) ^ 2) ≤ᵐ[μ] invDiff :=
    ae_of_all _ fun ω ↦ by
      dsimp [invS, invDiff, den, Pi.mul_apply]
      have huv : (ν (t - 1) ω).ofLp l ≤ (ν t ω).ofLp l := by
        linarith [sq_nonneg ((g t ω).ofLp l), cond_prev_add ν₀ g ht ω l]
      have hdiv := div_sqrt_prev_add_sq_le_inv_sqrt_sub
        (adaGradCond_ofLp_pos hν₀ g (t - 1) ω l) huv
      rw [show (ν t ω).ofLp l - (ν (t - 1) ω).ofLp l = ((g t ω).ofLp l) ^ 2 by
        linarith [cond_prev_add ν₀ g ht ω l], add_comm (Real.sqrt _)] at hdiv
      exact hdiv.trans_eq' (by rw [one_div_mul_eq_div, div_div, mul_comm (Real.sqrt _)])
  have hpddi : Integrable (pdSq * invDiff) μ :=
    hinvDi.bdd_mul (hpdS_sm.mono hm_le).aestronglyMeasurable hpdS_bd
  have hdb (ω) : pdSq ω * invS ω - (partialDeriv f l (w (t - 1) ω)) ^ 2 * invS ω ≤
      (1 / (2 * D₁)) * pdSq ω / Real.sqrt ((ν (t - 1) ω).ofLp l) + (2 * D₁ * (L * η) ^ 2 +
      (L * η) ^ 2) * invS ω *
      ‖hadamardMul (hadamardInvSqrt (ν (t - 1) ω)) (stepGrad g (t - 1) ω)‖ ^ 2 := by
    let a := partialDeriv f l (w t ω); let b := partialDeriv f l (w (t - 1) ω)
    let S := ‖hadamardMul (hadamardInvSqrt (ν (t - 1) ω)) (stepGrad g (t - 1) ω)‖
    have hsn : ‖w t ω - w (t - 1) ω‖ = η * S := by
      dsimp [w, ν, S]; rw [adaGradIter_sub_prev η w₁ ν₀ g ht ω, norm_neg, norm_smul,
        Real.norm_eq_abs, abs_of_pos hη]
    have hab : |a - b| ≤ L * η * S := by
      have hg_le : |a - b| ≤ ‖gradient f (w t ω) - gradient f (w (t - 1) ω)‖ := by
        dsimp [a, b]; rw [partialDeriv_def, partialDeriv_def, ← PiLp.sub_apply]
        rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ l
      exact (hg_le.trans (hLip _ _)).trans_eq (by rw [hsn]; ring)
    have ham : 2 * |a| * (L * η * S) ≤ (1 / (2 * D₁)) * a ^ 2 + 2 * D₁ * (L * η * S) ^ 2 :=
      le_of_mul_le_mul_left (by nlinarith [sq_nonneg (|a| - 2 * D₁ * (L * η * S)), sq_abs a,
        show (2 * D₁) * ((1 / (2 * D₁)) * a ^ 2) = a ^ 2 by field_simp [hD₁.ne']]) (by positivity)
    have hcb : a ^ 2 - b ^ 2 ≤ (1 / (2 * D₁)) * a ^ 2 + (2 * D₁ * (L * η) ^ 2 + (L * η) ^ 2) *
        S ^ 2 := by
      have h2a : 2 * a * (a - b) ≤ 2 * |a| * |a - b| :=
        (le_abs_self _).trans_eq (by rw [abs_mul, abs_mul, abs_of_pos two_pos])
      nlinarith [sq_nonneg (a - b), sq_nonneg (L * η * S),
        mul_le_mul_of_nonneg_left hab (by positivity : 0 ≤ 2 * |a|)]
    have hmul : (a ^ 2 - b ^ 2) * invS ω ≤ ((1 / (2 * D₁)) * a ^ 2 +
        (2 * D₁ * (L * η) ^ 2 + (L * η) ^ 2) * S ^ 2) * invS ω :=
      mul_le_mul_of_nonneg_right hcb (by dsimp [invS]; positivity)
    dsimp only [pdSq, a, b, S] at hmul ⊢
    refine (hmul.trans_eq' (by ring)).trans_eq ?_
    dsimp only [invS]; simp only [div_eq_mul_inv]; ring
  have hapsm : StronglyMeasurable[ℱ t] (fun ω ↦ (partialDeriv f l (w (t - 1) ω)) ^ 2 * invS ω -
      pdSq ω * invS ω) := (((sm_pd hsm η w₁ ν₀ hgm (t - 1) l).mono ((ℱ).mono (Nat.sub_le t 1))
    |>.pow 2).mul hism).sub (hpdS_sm.mul hism)
  have hapi : Integrable (fun ω ↦ (partialDeriv f l (w (t - 1) ω)) ^ 2 * invS ω -
      pdSq ω * invS ω) μ := ((integrable_adaGradCoordAuxCoord (μ := μ)
    hsm.continuous_gradient η w₁ hν₀ hgm l (t - 1)).sub (int_pd_sq (μ := μ) hsm w₁ hν₀ hgm l t
    (t - 1))).congr (ae_of_all _ fun ω ↦ by
      dsimp only [Pi.sub_apply, w, ν, pdSq, invS]; rw [adaGradCoordAuxCoord_def]; ring)
  have hce_aux : μ[fun ω ↦ adaGradCoordAuxCoord f η w₁ ν₀ g l (t - 1) ω -
        adaGradCoordAuxCoord f η w₁ ν₀ g l t ω | ℱ t] =ᵐ[μ] fun ω ↦
      ((partialDeriv f l (w (t - 1) ω)) ^ 2 * invS ω - pdSq ω * invS ω) +
        μ[pdSq * invDiff | ℱ t] ω := by
    rw [show (fun ω ↦ adaGradCoordAuxCoord f η w₁ ν₀ g l (t - 1) ω -
        adaGradCoordAuxCoord f η w₁ ν₀ g l t ω) = (fun ω ↦
        (partialDeriv f l (w (t - 1) ω)) ^ 2 * invS ω - pdSq ω * invS ω) + (pdSq * invDiff) from
      funext fun ω ↦ by simp only [Pi.add_apply, Pi.mul_apply, pdSq, invS, invDiff,
        adaGradCoordAuxCoord_def]; ring]
    filter_upwards [condExp_add hapi hpddi (ℱ t)] with ω ha
    dsimp only [Pi.add_apply] at ha ⊢; rw [ha, condExp_of_stronglyMeasurable hm_le hapsm hapi]
  filter_upwards [hstep1, hcs, hvar_ae, condExp_nonneg (m := ℱ t) (ae_of_all _ fun ω ↦
      div_nonneg (sq_nonneg ((g t ω).ofLp l)) (sq_nonneg (den ω))),
    condExp_stronglyMeasurable_mul_of_bound hm_le hism hY2i (1 / Real.sqrt (ν₀.ofLp l))
      (ae_of_all _ hibd), condExp_mono (m := ℱ t) (hY2i.bdd_mul
      (hism.mono hm_le).aestronglyMeasurable (ae_of_all _ hibd)) hinvDi hinvY,
    condExp_stronglyMeasurable_mul_of_bound hm_le hpdS_sm hinvDi (M ^ 2) hpdS_bd,
    hce_aux] with ω h1 h2 h3 h4 h5 h6 h7 h8
  dsimp only [coef, invS, pdSq, den, Pi.mul_apply, Pi.zero_apply] at h1 h2 h3 h4 h5 h6 h7 h8 ⊢
  let s := Real.sqrt ((ν (t - 1) ω).ofLp l); let pd := partialDeriv f l (w t ω)
  let R := μ[fun ω' ↦ ((g t ω').ofLp l) ^ 2 / (Real.sqrt ((ν t ω').ofLp l) + Real.sqrt
    ((ν (t - 1) ω').ofLp l)) ^ 2 | ℱ t] ω
  let aux := μ[fun ω' ↦ adaGradCoordAuxCoord f η w₁ ν₀ g l (t - 1) ω' -
    adaGradCoordAuxCoord f η w₁ ν₀ g l t ω' | ℱ t] ω
  let step := ‖hadamardMul (hadamardInvSqrt (ν (t - 1) ω)) (stepGrad g (t - 1) ω)‖ ^ 2
  have hD₁_term : (1 / 2 : ℝ) * (η / s) * (D₁ * pd ^ 2 * R) ≤
      (η / 2) * D₁ * μ[(fun ω' ↦ (partialDeriv f l (w t ω')) ^ 2) * invDiff | ℱ t] ω :=
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((h5 : _ = (1 / s) * R).symm.trans_le
      h6) (sq_nonneg pd)) (by positivity : 0 ≤ (η / 2) * D₁)).trans_eq
      (by rw [← (h7 : _ = pd ^ 2 * _)])).trans_eq' (by ring)
  have hD₁_exp : (η / 2) * D₁ * μ[(fun ω' ↦ (partialDeriv f l (w t ω')) ^ 2) * invDiff | ℱ t]
      ω ≤ (η / 2) * D₁ * aux + (1 / 4 : ℝ) * (η * pd ^ 2 / s) +
        (η * (L * η * D₁) ^ 2 + (η / 2) * D₁ * (L * η) ^ 2) * (1 / s) * step := by
    have hdba := mul_le_mul_of_nonneg_left (hdb ω) (by positivity : 0 ≤ (η / 2) * D₁)
    rw [show μ[(fun ω' ↦ (partialDeriv f l (w t ω')) ^ 2) * invDiff | ℱ t] ω = aux + (pd ^ 2 *
        (1 / s) - (partialDeriv f l (w (t - 1) ω)) ^ 2 * (1 / s)) by linarith [h8], mul_add,
      add_assoc]
    refine add_le_add le_rfl (hdba.trans_eq ?_); dsimp only [s, pd, step]
    field_simp [hD₁.ne']; ring
  have hce : μ[err | ℱ t] ω ≤ (1 / 2 : ℝ) * (η * pd ^ 2 / s) +
      ((1 / 2 : ℝ) * (η / s) * D₀ * R + (1 / 2 : ℝ) * (η / s) * (D₁ * pd ^ 2 * R)) := by
    have hq : |pd| * μ[Z | ℱ t] ω ≤ (1 / 2 : ℝ) * pd ^ 2 + (1 / 2 : ℝ) * (μ[Z | ℱ t] ω) ^ 2 := by
      nlinarith [sq_nonneg (|pd| - μ[Z | ℱ t] ω), sq_abs pd]
    have hZ2 : (μ[Z | ℱ t] ω) ^ 2 ≤ D₀ * R + D₁ * pd ^ 2 * R := by
      nlinarith [mul_le_mul_of_nonneg_right (h3 : _ ≤ D₀ + D₁ * pd ^ 2) (h4 : 0 ≤ R), h2]
    calc μ[err | ℱ t] ω ≤ (η * |pd| / s) * μ[Z | ℱ t] ω := h1
      _ = (η / s) * (|pd| * μ[Z | ℱ t] ω) := by ring
      _ ≤ (η / s) * ((1 / 2 : ℝ) * pd ^ 2 + (1 / 2 : ℝ) * (μ[Z | ℱ t] ω) ^ 2) :=
          mul_le_mul_of_nonneg_left hq (by positivity)
      _ ≤ (η / s) * ((1 / 2 : ℝ) * pd ^ 2 + (1 / 2 : ℝ) * (D₀ * R + D₁ * pd ^ 2 * R)) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hZ2
            (by norm_num))) (by positivity)
      _ = _ := by ring
  exact (hce.trans (add_le_add le_rfl (add_le_add le_rfl (hD₁_term.trans hD₁_exp)))).trans_eq
    (by dsimp only [s, pd, R, aux, step]; ring)

private theorem coord_err_int_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {L D₀ D₁ η : ℝ} {w₁ ν₀ : EuclideanSpace ℝ (Fin d)}
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hη : 0 < η) (hν₀ : ∀ l, 0 < ν₀.ofLp l)
    (hsm : IsLSmooth L f) (hg : IsUnbiasedStochasticGrad μ f (adaGradIter η w₁ ν₀ g) g)
    (hvar : IsCoordAffineNoiseVariance μ D₀ D₁ f (adaGradIter η w₁ ν₀ g) g)
    {t : ℕ} (ht1 : 1 ≤ t) (l : Fin d) :
    let w := adaGradIter η w₁ ν₀ g; let ν := adaGradCond ν₀ g
    let c4 := η * (L * η * D₁) ^ 2 + (η / 2) * D₁ * (L * η) ^ 2
    ∫ ω, η * partialDeriv f l (w t ω) * (1 / Real.sqrt ((ν (t - 1) ω).ofLp l) -
        1 / Real.sqrt ((ν t ω).ofLp l)) * (g t ω).ofLp l ∂μ ≤
      (3 / 4 : ℝ) * η * ∫ ω, (partialDeriv f l (w t ω)) ^ 2 /
        Real.sqrt ((ν (t - 1) ω).ofLp l) ∂μ + (η / 2) * D₀ * ∫ ω, ((g t ω).ofLp l) ^ 2 /
        (Real.sqrt ((ν (t - 1) ω).ofLp l) * (Real.sqrt ((ν (t - 1) ω).ofLp l) +
          Real.sqrt ((ν t ω).ofLp l)) ^ 2) ∂μ + (η / 2) * D₁ *
        (∫ ω, adaGradCoordAuxCoord f η w₁ ν₀ g l (t - 1) ω ∂μ -
          ∫ ω, adaGradCoordAuxCoord f η w₁ ν₀ g l t ω ∂μ) + c4 * (1 / Real.sqrt (ν₀.ofLp l)) *
        ∑ l' : Fin d, ∫ ω, ((stepGrad g (t - 1) ω).ofLp l') ^ 2 / (ν (t - 1) ω).ofLp l' ∂μ := by
  intro w ν c4; let ℱ := gradFiltration g; have hℱ : ℱ t ≤ ‹MeasurableSpace Ω› := (ℱ).le t
  rcases isCoordAffineNoiseVariance_iff.mp hvar with ⟨hD₀, hD₁, _⟩
  have hgm : ∀ s ≥ 1, Measurable (g s) := fun s hs ↦ (isUnbiasedStochasticGrad_iff.mp hg s hs).1
  obtain ⟨hism, hibd⟩ := inv_sqrt_prev_sm_bd hν₀ hgm ht1 l
  let rat (ω : Ω) := ((g t ω).ofLp l) ^ 2 /
    (Real.sqrt ((ν t ω).ofLp l) + Real.sqrt ((ν (t - 1) ω).ofLp l)) ^ 2
  let t1 (ω : Ω) := (3 / 4 : ℝ) * η * (partialDeriv f l (w t ω)) ^ 2 /
    Real.sqrt ((ν (t - 1) ω).ofLp l)
  let t2 (ω : Ω) := (1 / 2 : ℝ) * (η / Real.sqrt ((ν (t - 1) ω).ofLp l)) * D₀ * μ[rat | ℱ t] ω
  let t3 (ω : Ω) := (η / 2) * D₁ * μ[fun ω' ↦ adaGradCoordAuxCoord f η w₁ ν₀ g l (t - 1) ω' -
    adaGradCoordAuxCoord f η w₁ ν₀ g l t ω' | ℱ t] ω
  let t4 (ω : Ω) := c4 * (1 / Real.sqrt ((ν (t - 1) ω).ofLp l)) *
    ‖hadamardMul (hadamardInvSqrt (ν (t - 1) ω)) (stepGrad g (t - 1) ω)‖ ^ 2
  have ht1i : Integrable t1 μ := by simpa [t1, mul_div_assoc'] using
    (int_pd_sq (μ := μ) hsm w₁ hν₀ hgm l t (t - 1)).const_mul _
  have ht2i : Integrable t2 μ := ((integrable_condExp (μ := μ) (m := ℱ t) (f := rat)).bdd_mul
    (hism.mono hℱ).aestronglyMeasurable (ae_of_all _ hibd)).const_mul ((1 / 2 : ℝ) * η * D₀)
    |>.congr (ae_of_all _ fun ω ↦ by dsimp [t2, Pi.mul_apply]; ring)
  have ht3i : Integrable t3 μ := integrable_condExp.const_mul ((η / 2) * D₁)
  have hsNeq : (fun ω ↦ ‖hadamardMul (hadamardInvSqrt (ν (t - 1) ω))
      (stepGrad g (t - 1) ω)‖ ^ 2) = fun ω ↦ ∑ l' : Fin d, ((stepGrad g (t - 1) ω).ofLp l') ^ 2 /
      (ν (t - 1) ω).ofLp l' := funext fun ω ↦ norm_invSqrt_sq (adaGradCond_ofLp_pos hν₀ g _ ω)
  have hsgi (l' : Fin d) : Integrable (fun ω ↦ ((stepGrad g (t - 1) ω).ofLp l') ^ 2 /
      (ν (t - 1) ω).ofLp l') μ := by
    rcases eq_or_lt_of_le ht1 with rfl | _; · simp
    · simpa only [stepGrad_of_pos g (by omega : 1 ≤ t - 1)] using
        int_g_sq (μ := μ) hν₀ hgm (by omega : 1 ≤ t - 1) l'
  have hsNi : Integrable (fun ω ↦ ‖hadamardMul (hadamardInvSqrt (ν (t - 1) ω))
      (stepGrad g (t - 1) ω)‖ ^ 2) μ := hsNeq ▸ integrable_finsetSum _ fun l' _ ↦ hsgi l'
  have ht4i : Integrable t4 μ := (hsNi.bdd_mul (hism.mono hℱ).aestronglyMeasurable
    (ae_of_all _ hibd)).const_mul c4 |>.congr (ae_of_all _ fun ω ↦ by
    dsimp [t4, Pi.mul_apply]; ring)
  have hmono := integral_mono_ae integrable_condExp (((ht1i.add ht2i).add ht3i).add ht4i)
    (adaGrad_coord_error_le hη hν₀ hsm hg hvar ht1 l)
  rw [integral_condExp hℱ] at hmono
  have h12 : Integrable (fun ω ↦ t1 ω + t2 ω) μ := ht1i.add ht2i
  have h123 : Integrable (fun ω ↦ t1 ω + t2 ω + t3 ω) μ := h12.add ht3i
  have hsum : ∫ ω, (t1 + t2 + t3 + t4) ω ∂μ =
      ∫ ω, t1 ω ∂μ + ∫ ω, t2 ω ∂μ + ∫ ω, t3 ω ∂μ + ∫ ω, t4 ω ∂μ := by
    change ∫ ω, (t1 ω + t2 ω + t3 ω) + t4 ω ∂μ = _
    rw [integral_add h123 ht4i, integral_add h12 ht3i, integral_add ht1i ht2i]
  have hi1 : ∫ ω, t1 ω ∂μ = (3 / 4 : ℝ) * η *
      ∫ ω, (partialDeriv f l (w t ω)) ^ 2 / Real.sqrt ((ν (t - 1) ω).ofLp l) ∂μ := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ by dsimp [t1]; ring)
  have hi2 : ∫ ω, t2 ω ∂μ = (η / 2) * D₀ * ∫ ω, ((g t ω).ofLp l) ^ 2 / (Real.sqrt
      ((ν (t - 1) ω).ofLp l) * (Real.sqrt ((ν (t - 1) ω).ofLp l) + Real.sqrt
      ((ν t ω).ofLp l)) ^ 2) ∂μ := by
    have hp := condExp_stronglyMeasurable_mul_of_bound hℱ hism (int_g_sq_add (μ := μ) hν₀ hgm
      ht1 l) (1 / Real.sqrt (ν₀.ofLp l)) (ae_of_all _ hibd)
    rw [show t2 = fun ω ↦ ((η / 2) * D₀) * ((fun ω' ↦ 1 / Real.sqrt ((ν (t - 1) ω').ofLp l)) *
        μ[rat | ℱ t]) ω from funext fun ω ↦ by dsimp [t2, Pi.mul_apply]; ring,
      integral_const_mul, integral_congr_ae hp.symm, integral_condExp hℱ]
    refine congrArg ((η / 2) * D₀ * ·) (integral_congr_ae (ae_of_all _ fun ω ↦ ?_))
    have hs1 := (Real.sqrt_pos.mpr (adaGradCond_ofLp_pos hν₀ g (t - 1) ω l)).ne'
    have hs2 : Real.sqrt ((ν (t - 1) ω).ofLp l) + Real.sqrt ((ν t ω).ofLp l) ≠ 0 := by
      have := adaGradCond_ofLp_pos hν₀ g (t - 1) ω l; positivity
    dsimp [rat, ν, Pi.mul_apply]; rw [add_comm (Real.sqrt _)]; field_simp [hs1, hs2]
  have hi3 : ∫ ω, t3 ω ∂μ = (η / 2) * D₁ * (∫ ω, adaGradCoordAuxCoord f η w₁ ν₀ g l (t - 1)
      ω ∂μ - ∫ ω, adaGradCoordAuxCoord f η w₁ ν₀ g l t ω ∂μ) := by
    have hau := integrable_adaGradCoordAuxCoord (μ := μ) hsm.continuous_gradient η w₁ hν₀ hgm l
    dsimp only [t3]; rw [integral_const_mul, integral_condExp hℱ, integral_sub (hau _) (hau _)]
  have hi4 : ∫ ω, t4 ω ∂μ ≤ c4 * (1 / Real.sqrt (ν₀.ofLp l)) * ∑ l' : Fin d, ∫ ω,
      ((stepGrad g (t - 1) ω).ofLp l') ^ 2 / (ν (t - 1) ω).ofLp l' ∂μ := by
    rw [← show ∫ ω, ‖hadamardMul (hadamardInvSqrt (ν (t - 1) ω)) (stepGrad g (t - 1) ω)‖ ^ 2
        ∂μ = ∑ l' : Fin d, ∫ ω, ((stepGrad g (t - 1) ω).ofLp l') ^ 2 / (ν (t - 1) ω).ofLp l'
        ∂μ from hsNeq ▸ integral_finsetSum _ fun l' _ ↦ hsgi l', ← integral_const_mul]
    exact integral_mono_ae ht4i (hsNi.const_mul _) (ae_of_all _ fun ω ↦
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le
        (Real.sqrt_pos.mpr (hν₀ l)) (Real.sqrt_le_sqrt
          (adaGradCond_ofLp_ge_init ν₀ g (t - 1) ω l))) (by positivity)) (sq_nonneg _))
  linarith [hmono, hsum, hi1, hi2, hi3, hi4]

/-- **Stage I coordinatewise sum bound** (`Appendix.tex:112–123`): sums the expected descent
inequality and `adaGrad_coord_error_le` over `t ∈ Icc 1 T` and `l : Fin d`. -/
theorem adaGrad_stage1_sum_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {fStar L D₀ D₁ η : ℝ} {w₁ ν₀ : EuclideanSpace ℝ (Fin d)}
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hη : 0 < η) (hν₀ : ∀ l, 0 < ν₀.ofLp l) (hlb : IsLowerBoundedBy fStar f)
    (hsm : IsLSmooth L f)
    (hg : IsUnbiasedStochasticGrad μ f (adaGradIter η w₁ ν₀ g) g)
    (hvar : IsCoordAffineNoiseVariance μ D₀ D₁ f (adaGradIter η w₁ ν₀ g) g) (T : ℕ) :
    let w := adaGradIter η w₁ ν₀ g
    let ν := adaGradCond ν₀ g
    ∑ t ∈ Finset.Icc 1 T, ∑ l : Fin d,
        ∫ ω, (partialDeriv f l (w t ω)) ^ 2 / Real.sqrt ((ν (t - 1) ω).ofLp l) ∂μ ≤
      adaGradConstC1 f fStar L D₀ D₁ η w₁ ν₀ +
        adaGradConstC2 L D₁ η ν₀ * ∑ l : Fin d, ∫ ω, Real.log ((ν T ω).ofLp l) ∂μ := by
  intro w ν; let ℱ := gradFiltration g; have hL := (isLSmooth_iff.mp hsm).1
  rcases isCoordAffineNoiseVariance_iff.mp hvar with ⟨hD₀, hD₁, hvs⟩
  have hgm : ∀ s ≥ 1, Measurable (g s) := fun s hs ↦ (isUnbiasedStochasticGrad_iff.mp hg s hs).1
  let c4 := η * (L * η * D₁) ^ 2 + (η / 2) * D₁ * (L * η) ^ 2
  have hstep : ∀ t ∈ Finset.Icc 1 T, (1 / 4 : ℝ) * η * ∑ l : Fin d,
      ∫ ω, (partialDeriv f l (w t ω)) ^ 2 / Real.sqrt ((ν (t - 1) ω).ofLp l) ∂μ ≤
      (∫ ω, f (w t ω) ∂μ - ∫ ω, f (w (t + 1) ω) ∂μ) + (η / 2) * D₀ * ∑ l : Fin d,
        ∫ ω, ((g t ω).ofLp l) ^ 2 / (Real.sqrt ((ν (t - 1) ω).ofLp l) *
          (Real.sqrt ((ν (t - 1) ω).ofLp l) + Real.sqrt ((ν t ω).ofLp l)) ^ 2) ∂μ +
        (η / 2) * D₁ * ∑ l : Fin d, (∫ ω, adaGradCoordAuxCoord f η w₁ ν₀ g l (t - 1) ω ∂μ -
          ∫ ω, adaGradCoordAuxCoord f η w₁ ν₀ g l t ω ∂μ) +
        c4 * (∑ l : Fin d, 1 / Real.sqrt (ν₀.ofLp l)) * ∑ l' : Fin d,
          ∫ ω, ((stepGrad g (t - 1) ω).ofLp l') ^ 2 / (ν (t - 1) ω).ofLp l' ∂μ +
        (L / 2) * η ^ 2 * ∑ l' : Fin d, ∫ ω, ((g t ω).ofLp l') ^ 2 / (ν t ω).ofLp l' ∂μ := by
    intro t ht; have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have hℱ : ℱ t ≤ ‹MeasurableSpace Ω› := (ℱ).le t
    have hgl (l : Fin d) := (EuclideanSpace.proj (𝕜 := ℝ) l).integrable_comp
      (isUnbiasedStochasticGrad_iff.mp hg t ht1).2.1
    obtain ⟨M, _, hMb⟩ := norm_grad_bdd hsm η w₁ hν₀ g t
    let φ (l : Fin d) (ω : Ω) := η * partialDeriv f l (w t ω) / Real.sqrt ((ν (t - 1) ω).ofLp l)
    have hφs (l : Fin d) : StronglyMeasurable[ℱ t] (φ l) := ((measurable_const.mul
      (sm_pd hsm η w₁ ν₀ hgm t l).measurable).div (Real.continuous_sqrt.measurable.comp
        (sm_cond_prev ν₀ hgm ht1 l).measurable)).stronglyMeasurable
    have hφb (l : Fin d) (ω : Ω) : ‖φ l ω‖ ≤ η * M / Real.sqrt (ν₀.ofLp l) := by
      rw [Real.norm_eq_abs]; dsimp [φ]
      rw [abs_div, abs_mul, abs_of_pos hη, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact div_le_div_nonneg (by positivity) (mul_le_mul_of_nonneg_left ((abs_pd_le f l _).trans
        (hMb ω)) hη.le) (Real.sqrt_pos.mpr (hν₀ l))
        (Real.sqrt_le_sqrt (adaGradCond_ofLp_ge_init ν₀ g (t - 1) ω l))
    have hmi (l : Fin d) : Integrable (fun ω ↦ η * partialDeriv f l (w t ω) *
        (1 / Real.sqrt ((ν (t - 1) ω).ofLp l)) * (g t ω).ofLp l) μ := by
      simpa [φ, mul_div_assoc', div_eq_mul_inv, mul_assoc] using (hgl l).bdd_mul
        ((hφs l).mono hℱ).aestronglyMeasurable (ae_of_all _ (hφb l))
    let mainS (ω : Ω) := ∑ l : Fin d, η * partialDeriv f l (w t ω) *
      (1 / Real.sqrt ((ν (t - 1) ω).ofLp l)) * (g t ω).ofLp l
    let errS (ω : Ω) := ∑ l : Fin d, η * partialDeriv f l (w t ω) * (1 / Real.sqrt
      ((ν (t - 1) ω).ofLp l) - 1 / Real.sqrt ((ν t ω).ofLp l)) * (g t ω).ofLp l
    let secS (ω : Ω) := (L / 2) * η ^ 2 * ‖hadamardMul (hadamardInvSqrt (ν t ω)) (g t ω)‖ ^ 2
    have hsec : secS = fun ω ↦ (L / 2) * η ^ 2 * ∑ l' : Fin d,
        ((g t ω).ofLp l') ^ 2 / (ν t ω).ofLp l' := funext fun ω ↦ by
      dsimp [secS]; rw [norm_invSqrt_sq (adaGradCond_ofLp_pos hν₀ g t ω)]
    have hseci : Integrable secS μ := hsec ▸ (integrable_finsetSum _ fun l' _ ↦
      int_g_sq (μ := μ) hν₀ hgm ht1 l').const_mul _
    have hpw (ω) : f (w (t + 1) ω) + mainS ω ≤ f (w t ω) + errS ω + secS ω := by
      have hdes := (show TauCeti.HasLipschitzGrad L f (gradient f) from isLSmooth_def L f ▸
        hsm).apply_le_add_inner_add_div_norm_sq (w t ω) (w (t + 1) ω)
      have hwd : w (t + 1) ω - w t ω = -(η • hadamardMul (hadamardInvSqrt (ν t ω)) (g t ω)) := by
        dsimp [w, ν]; rw [adaGradIter_succ_of_pos η w₁ ν₀ g ht1 ω, sub_sub_cancel_left]
      have hinn : ⟪gradient f (w t ω), w (t + 1) ω - w t ω⟫ = -mainS ω + errS ω := by
        dsimp only [mainS, errS]; rw [hwd, inner_neg_right, real_inner_smul_right,
          PiLp.inner_apply, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ ↦ ?_; simp only [RCLike.inner_apply, conj_trivial,
          hadamardMul_ofLp, hadamardInvSqrt_ofLp, partialDeriv_def]; ring
      have hns : (L / 2) * ‖w (t + 1) ω - w t ω‖ ^ 2 = secS ω := by
        dsimp only [secS]
        rw [hwd, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hη, mul_pow]; ring
      linarith
    have hft := integrable_f_adaGradIter (μ := μ) hsm.continuous η w₁ hν₀ hgm t
    have hft1 := integrable_f_adaGradIter (μ := μ) hsm.continuous η w₁ hν₀ hgm (t + 1)
    have hsmi := integrable_finsetSum Finset.univ fun l _ ↦ hmi l
    have hsei := integrable_finsetSum Finset.univ fun l _ ↦ int_err_coord w₁ hη hν₀ hsm hgm t hgl l
    have h12i : Integrable (fun ω ↦ f (w t ω) + errS ω) μ := hft.add hsei
    have hdes := integral_mono_ae (hft1.add hsmi) (h12i.add hseci) (ae_of_all _ hpw)
    have hdes_lhs : ∫ ω, f (w (t + 1) ω) + mainS ω ∂μ =
        ∫ ω, f (w (t + 1) ω) ∂μ + ∫ ω, mainS ω ∂μ := integral_add hft1 hsmi
    have hdes_rhs : ∫ ω, (f (w t ω) + errS ω) + secS ω ∂μ =
        ∫ ω, f (w t ω) ∂μ + ∫ ω, errS ω ∂μ + ∫ ω, secS ω ∂μ := by
      rw [integral_add h12i hseci, integral_add hft hsei]
    change ∫ ω, f (w (t + 1) ω) + mainS ω ∂μ ≤
      ∫ ω, (f (w t ω) + errS ω) + secS ω ∂μ at hdes
    rw [hdes_lhs, hdes_rhs, integral_finsetSum _ (fun l _ ↦ hmi l),
      integral_finsetSum _ (fun l _ ↦ int_err_coord w₁ hη hν₀ hsm hgm t hgl l),
      hsec, integral_const_mul,
      integral_finsetSum _ fun l' _ ↦ int_g_sq (μ := μ) hν₀ hgm ht1 l'] at hdes
    have hme (l : Fin d) : ∫ ω, η * partialDeriv f l (w t ω) *
        (1 / Real.sqrt ((ν (t - 1) ω).ofLp l)) * (g t ω).ofLp l ∂μ = η * ∫ ω,
        (partialDeriv f l (w t ω)) ^ 2 / Real.sqrt ((ν (t - 1) ω).ofLp l) ∂μ := by
      have hceg : μ[fun ω ↦ (g t ω).ofLp l | ℱ t] =ᵐ[μ] fun ω ↦ partialDeriv f l (w t ω) := by
        filter_upwards [((EuclideanSpace.proj (𝕜 := ℝ) l).comp_condExp_comm (m := ℱ t)
          ((isUnbiasedStochasticGrad_iff.mp hg t ht1).2.1)).symm,
          (isUnbiasedStochasticGrad_iff.mp hg t ht1).2.2] with ω hω1 hω2
        rw [partialDeriv_def]; exact hω1.trans (congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦
          v.ofLp l) hω2)
      rw [show (fun ω ↦ η * partialDeriv f l (w t ω) * (1 / Real.sqrt ((ν (t - 1) ω).ofLp l)) *
          (g t ω).ofLp l) = φ l * fun ω ↦ (g t ω).ofLp l from funext fun ω ↦ by
          dsimp [φ, Pi.mul_apply]; ring, ← integral_condExp hℱ, integral_congr_ae (by
          filter_upwards [condExp_stronglyMeasurable_mul_of_bound hℱ (hφs l) (hgl l)
            (η * M / Real.sqrt (ν₀.ofLp l)) (ae_of_all _ (hφb l)), hceg] with ω hp hc
          exact hp.trans (congrArg (φ l ω * ·) hc)), ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun ω ↦ by dsimp [φ, Pi.mul_apply]; ring)
    have hsm_eq : ∑ l : Fin d, ∫ ω, η * partialDeriv f l (w t ω) * (1 / Real.sqrt
        ((ν (t - 1) ω).ofLp l)) * (g t ω).ofLp l ∂μ = η * ∑ l : Fin d,
        ∫ ω, (partialDeriv f l (w t ω)) ^ 2 / Real.sqrt ((ν (t - 1) ω).ofLp l) ∂μ := by
      simp_rw [hme, Finset.mul_sum]
    have hse := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) ↦
      coord_err_int_le hη hν₀ hsm hg hvar ht1 l
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hse
    dsimp only [w, ν, c4] at hdes hsm_eq ⊢; linarith
  have hsum_step := Finset.sum_le_sum hstep
  simp only [← Finset.mul_sum, Finset.sum_add_distrib] at hsum_step
  have htel_f : ∑ t ∈ Finset.Icc 1 T, (∫ ω, f (w t ω) ∂μ - ∫ ω, f (w (t + 1) ω) ∂μ) ≤
      f w₁ - fStar := by
    rw [sum_Icc_sub_succ (fun t ↦ ∫ ω, f (w t ω) ∂μ) T,
      show ∫ ω, f (w 1 ω) ∂μ = f w₁ by simp [w, adaGradIter_one]]
    have h2 : fStar ≤ ∫ ω, f (w (T + 1) ω) ∂μ := by
      simpa [integral_const] using integral_mono (μ := μ) (integrable_const fStar)
        (integrable_f_adaGradIter (μ := μ) hsm.continuous η w₁ hν₀ hgm (T + 1))
        fun ω ↦ isLowerBoundedBy_iff.mp hlb (w (T + 1) ω)
    linarith
  have hD₀_sum : ∑ t ∈ Finset.Icc 1 T, ∑ l : Fin d, ∫ ω, ((g t ω).ofLp l) ^ 2 / (Real.sqrt
      ((ν (t - 1) ω).ofLp l) * (Real.sqrt ((ν (t - 1) ω).ofLp l) + Real.sqrt
      ((ν t ω).ofLp l)) ^ 2) ∂μ ≤ ∑ l : Fin d, 1 / Real.sqrt (ν₀.ofLp l) := by
    rw [Finset.sum_comm]; refine Finset.sum_le_sum fun l _ ↦ ?_
    have hint_t (t : ℕ) (ht : t ∈ Finset.Icc 1 T) : Integrable (fun ω ↦ ((g t ω).ofLp l) ^ 2 /
        (Real.sqrt ((ν (t - 1) ω).ofLp l) * (Real.sqrt ((ν (t - 1) ω).ofLp l) +
          Real.sqrt ((ν t ω).ofLp l)) ^ 2)) μ :=
      have ht1 := (Finset.mem_Icc.mp ht).1
      (int_div_sqrt hν₀ hgm (F := fun ω ↦ ((g t ω).ofLp l) ^ 2 / (Real.sqrt ((ν t ω).ofLp l) +
        Real.sqrt ((ν (t - 1) ω).ofLp l)) ^ 2) (((measurable_g_ofLp hgm ht1 l).pow_const 2).div
        (((measurable_sqrt_cond ν₀ hgm t l).add (measurable_sqrt_cond ν₀ hgm (t - 1)
          l)).pow_const 2)) (int_g_sq_add hν₀ hgm ht1 l) (fun _ ↦ div_nonneg (sq_nonneg _)
          (sq_nonneg _)) (t - 1) l).congr (ae_of_all _ fun ω ↦ by
            dsimp only; rw [div_div, add_comm (Real.sqrt _), mul_comm (Real.sqrt _)])
    rw [← integral_finsetSum _ hint_t]
    refine (integral_mono (integrable_finsetSum _ hint_t) (integrable_const _) fun ω ↦ ?_).trans_eq
      (by rw [integral_const, probReal_univ, smul_eq_mul, one_mul])
    let a (s : ℕ) := if s = 0 then ν₀.ofLp l else ((g s ω).ofLp l) ^ 2
    have ha (i) : 0 ≤ a i := by dsimp [a]; split_ifs; exacts [(hν₀ l).le, sq_nonneg _]
    refine (Finset.sum_le_sum fun t ht ↦ le_of_eq ?_).trans
      (sum_div_sqrt_prev_add_sq_le (a := a) (by simp [a, hν₀ l]) ha T)
    have ht1 := (Finset.mem_Icc.mp ht).1; dsimp only [ν]; simp only [← cond_sum_ite ν₀ g ω l, a]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
  have haux_tel : ∑ t ∈ Finset.Icc 1 T, ∑ l : Fin d, (∫ ω, adaGradCoordAuxCoord f η w₁ ν₀ g l
      (t - 1) ω ∂μ - ∫ ω, adaGradCoordAuxCoord f η w₁ ν₀ g l t ω ∂μ) ≤
      ∑ l : Fin d, (partialDeriv f l w₁) ^ 2 / Real.sqrt (ν₀.ofLp l) := by
    rw [Finset.sum_comm]; refine Finset.sum_le_sum fun l _ ↦ ?_
    rw [sum_Icc_sub_prev' (fun t ↦ ∫ ω, adaGradCoordAuxCoord f η w₁ ν₀ g l t ω ∂μ) T]
    linarith [integral_nonneg_of_ae (μ := μ)
        (ae_of_all μ fun ω ↦ by rw [adaGradCoordAuxCoord_def]; positivity :
          ∀ᵐ ω ∂μ, 0 ≤ adaGradCoordAuxCoord f η w₁ ν₀ g l T ω),
      show ∫ ω, adaGradCoordAuxCoord f η w₁ ν₀ g l 0 ω ∂μ = (partialDeriv f l w₁) ^ 2 /
        Real.sqrt (ν₀.ofLp l) by simp [adaGradCoordAuxCoord_def]]
  have hlog_cur : ∑ t ∈ Finset.Icc 1 T, ∑ l' : Fin d, ∫ ω, ((g t ω).ofLp l') ^ 2 /
      (ν t ω).ofLp l' ∂μ ≤ ∑ l' : Fin d, (∫ ω, Real.log ((ν T ω).ofLp l') ∂μ -
      Real.log (ν₀.ofLp l')) := by
    rw [Finset.sum_comm]; refine Finset.sum_le_sum fun l' _ ↦ ?_
    have hint_t (t : ℕ) (ht : t ∈ Finset.Icc 1 T) :=
      int_g_sq (μ := μ) hν₀ hgm (Finset.mem_Icc.mp ht).1 l'
    have hli := integrable_log_adaGradCond_ofLp hν₀ hgm l' (fun s hs ↦ (hvs s hs l').1) T
    rw [← integral_finsetSum _ hint_t, show ∫ ω, Real.log ((ν T ω).ofLp l') ∂μ - Real.log
        (ν₀.ofLp l') = ∫ ω, (Real.log ((ν T ω).ofLp l') - Real.log (ν₀.ofLp l')) ∂μ by
      rw [integral_sub hli (integrable_const _), integral_const, probReal_univ, smul_eq_mul,
        one_mul]]
    refine integral_mono (integrable_finsetSum _ hint_t) (hli.sub (integrable_const _)) fun ω ↦ ?_
    let a (s : ℕ) := if s = 0 then ν₀.ofLp l' else ((g s ω).ofLp l') ^ 2
    have ha (i) : 0 ≤ a i := by dsimp [a]; split_ifs; exacts [(hν₀ l').le, sq_nonneg _]
    have hser := sum_div_sum_le_log (a := a) (by simp [a, hν₀ l']) ha T
    simp only [a, ↓reduceIte, cond_sum_ite ν₀ g ω l'] at hser
    refine (Finset.sum_le_sum fun t ht ↦ le_of_eq ?_).trans hser
    have ht1 := (Finset.mem_Icc.mp ht).1; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
  have hlog_prev : ∑ t ∈ Finset.Icc 1 T, ∑ l' : Fin d, ∫ ω, ((stepGrad g (t - 1) ω).ofLp l') ^ 2 /
      (ν (t - 1) ω).ofLp l' ∂μ ≤ ∑ l' : Fin d, (∫ ω, Real.log ((ν T ω).ofLp l') ∂μ -
      Real.log (ν₀.ofLp l')) := by
    refine le_trans ?_ hlog_cur; rw [Finset.sum_comm, Finset.sum_comm (s := Finset.Icc 1 T)]
    refine Finset.sum_le_sum fun l' _ ↦ ?_
    let F (s : ℕ) := ∫ ω, ((stepGrad g s ω).ofLp l') ^ 2 / (ν s ω).ofLp l' ∂μ
    exact (sum_Icc_step_le_sum_Icc F (by simp [F]) (fun s ↦ integral_nonneg fun ω ↦
      div_nonneg (sq_nonneg _) (adaGradCond_ofLp_pos hν₀ g s ω l').le) T).trans (le_of_eq <|
      Finset.sum_congr rfl fun t ht ↦ by simp only [F, stepGrad_of_pos g (Finset.mem_Icc.mp ht).1])
  have hc4 : 0 ≤ c4 * ∑ l : Fin d, 1 / Real.sqrt (ν₀.ofLp l) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < (1 / 4 : ℝ) * η)
  rw [show ((1 / 4 : ℝ) * η) * (adaGradConstC1 f fStar L D₀ D₁ η w₁ ν₀ +
      adaGradConstC2 L D₁ η ν₀ * ∑ l : Fin d, ∫ ω, Real.log ((ν T ω).ofLp l) ∂μ) =
    (f w₁ - fStar) + (η / 2) * D₀ * (∑ l : Fin d, 1 / Real.sqrt (ν₀.ofLp l)) +
      (η / 2) * D₁ * (∑ l : Fin d, (partialDeriv f l w₁) ^ 2 / Real.sqrt (ν₀.ofLp l)) +
      (c4 * (∑ l : Fin d, 1 / Real.sqrt (ν₀.ofLp l)) + (L / 2) * η ^ 2) *
        ((∑ l' : Fin d, ∫ ω, Real.log ((ν T ω).ofLp l') ∂μ) -
          ∑ l' : Fin d, Real.log (ν₀.ofLp l')) by
    rw [adaGradConstC1_def, adaGradConstC2_def]; dsimp only [c4]; field_simp [hη.ne']; ring]
  rw [← Finset.sum_sub_distrib]
  linarith [mul_le_mul_of_nonneg_left hD₀_sum (by positivity : 0 ≤ (η / 2) * D₀),
    mul_le_mul_of_nonneg_left haux_tel (by positivity : 0 ≤ (η / 2) * D₁),
    mul_le_mul_of_nonneg_left hlog_prev hc4,
    mul_le_mul_of_nonneg_left hlog_cur (mul_nonneg (div_nonneg hL zero_le_two) (sq_nonneg η))]

/-! ## Section 2: Stage II Coordinatewise Bounds (`Appendix.tex:125–133`) -/

/-- **Stage II (Expected Sum of Square-Root Conditioners, `Appendix.tex:125–130`)**:
`𝔼[∑ l, √ν_{T,l}] ≤ 2 ∑ l, √(2D₀T + ν_{0,l}) + 4 D₁ C̃₁ + 48 d C̃₂ D₁ ln(4 d C̃₂ D₁ + e)`. -/
theorem adaGrad_expected_sum_sqrt_cond_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {fStar L D₀ D₁ η : ℝ} {w₁ ν₀ : EuclideanSpace ℝ (Fin d)}
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hη : 0 < η) (hν₀ : ∀ l, 0 < ν₀.ofLp l) (hlb : IsLowerBoundedBy fStar f)
    (hsm : IsLSmooth L f)
    (hg : IsUnbiasedStochasticGrad μ f (adaGradIter η w₁ ν₀ g) g)
    (hvar : IsCoordAffineNoiseVariance μ D₀ D₁ f (adaGradIter η w₁ ν₀ g) g) (T : ℕ) :
    let ν := adaGradCond ν₀ g
    let C₁ := adaGradConstC1 f fStar L D₀ D₁ η w₁ ν₀
    let C₂ := adaGradConstC2 L D₁ η ν₀
    ∫ ω, (∑ l : Fin d, Real.sqrt ((ν T ω).ofLp l)) ∂μ ≤
      2 * (∑ l : Fin d, Real.sqrt (2 * D₀ * (T : ℝ) + ν₀.ofLp l)) +
        4 * D₁ * C₁ +
        48 * (d : ℝ) * C₂ * D₁ * Real.log (4 * (d : ℝ) * C₂ * D₁ + Real.exp 1) := by
  intro ν C₁ C₂; let ℱ := gradFiltration g; have hL := (isLSmooth_iff.mp hsm).1
  rcases isCoordAffineNoiseVariance_iff.mp hvar with ⟨hD₀, hD₁, hvs⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain ⟨hC₁, _⟩ := dim0_C_nn (L := L) (D₀ := D₀) hη hD₁ hlb w₁ ν₀
    simp only [Finset.univ_eq_empty, Finset.sum_empty, integral_zero, mul_zero, zero_add,
      CharP.cast_eq_zero, zero_mul, Real.log_exp, mul_one, add_zero]
    exact mul_nonneg (by positivity) hC₁
  have hd1 : 1 ≤ d := hd; have hC₂ := adaGradConstC2_nonneg hL hD₁ hη ν₀
  have hgm : ∀ s ≥ 1, Measurable (g s) := fun s hs ↦ (isUnbiasedStochasticGrad_iff.mp hg s hs).1
  let w := adaGradIter η w₁ ν₀ g
  let A (t : ℕ) (l : Fin d) : Set Ω := {ω | D₀ / D₁ < (partialDeriv f l (w t ω)) ^ 2}
  let B (t : ℕ) (l : Fin d) : Set Ω := (A t l)ᶜ
  have hAm (t l) : MeasurableSet[ℱ t] (A t l) :=
    measurableSet_lt measurable_const ((sm_pd hsm η w₁ ν₀ hgm t l).pow 2).measurable
  have hBm (t l) : MeasurableSet[ℱ t] (B t l) := (hAm t l).compl
  have hAi (l t) (ht : t ∈ Finset.Icc 1 T) : Integrable (fun ω ↦
      (A t l).indicator (fun ω ↦ ((g t ω).ofLp l) ^ 2) ω / Real.sqrt ((ν T ω).ofLp l)) μ :=
    have ht1 := (Finset.mem_Icc.mp ht).1
    int_div_sqrt hν₀ hgm (((measurable_g_ofLp hgm ht1 l).pow_const 2).indicator ((ℱ).le t _
      (hAm t l))) ((hvs t ht1 l).1.indicator ((ℱ).le t _ (hAm t l)))
      (fun _ ↦ Set.indicator_apply_nonneg fun _ ↦ sq_nonneg _) T l
  have hAt (l t) (ht : t ∈ Finset.Icc 1 T) : (1 / (2 * D₁)) * ∫ ω,
      (A t l).indicator (fun ω ↦ ((g t ω).ofLp l) ^ 2) ω / Real.sqrt ((ν T ω).ofLp l) ∂μ ≤
      ∫ ω, (partialDeriv f l (w t ω)) ^ 2 / Real.sqrt ((ν (t - 1) ω).ofLp l) ∂μ := by
    obtain ⟨ht1, htT⟩ := Finset.mem_Icc.mp ht; obtain ⟨hg2_int, hg2_ce⟩ := hvs t ht1 l
    let φ := (A t l).indicator (fun ω ↦ 1 / Real.sqrt ((ν (t - 1) ω).ofLp l))
    have hφ_sm := (inv_sqrt_prev_sm_bd hν₀ hgm ht1 l).1.indicator (hAm t l)
    have hφ_bd : ∀ᵐ ω ∂μ, ‖φ ω‖ ≤ 1 / Real.sqrt (ν₀.ofLp l) := ae_of_all _ fun ω ↦ by
      dsimp only [φ]; rw [Set.indicator_apply]; split_ifs
      exacts [(inv_sqrt_prev_sm_bd hν₀ hgm ht1 l).2 ω, by rw [norm_zero]; positivity]
    have hle1 : ∫ ω, (A t l).indicator (fun ω ↦ ((g t ω).ofLp l) ^ 2) ω /
        Real.sqrt ((ν T ω).ofLp l) ∂μ ≤ ∫ ω, φ ω * ((g t ω).ofLp l) ^ 2 ∂μ :=
      integral_mono (hAi l t ht) (hg2_int.bdd_mul
        (hφ_sm.mono ((ℱ).le t)).aestronglyMeasurable hφ_bd) fun ω ↦ by
        by_cases hω : ω ∈ A t l
        · simp only [Set.indicator_of_mem hω, φ, one_div_mul_eq_div]
          exact div_le_div_of_nonneg_left (sq_nonneg _) (Real.sqrt_pos.mpr
            (adaGradCond_ofLp_pos hν₀ g (t - 1) ω l))
            (Real.sqrt_le_sqrt (adaGradCond_ofLp_mono ν₀ g (by omega) ω l))
        · simp [Set.indicator_of_notMem hω, φ]
    have hle2 : ∫ ω, φ ω * ((g t ω).ofLp l) ^ 2 ∂μ ≤ 2 * D₁ *
        ∫ ω, (partialDeriv f l (w t ω)) ^ 2 / Real.sqrt ((ν (t - 1) ω).ofLp l) ∂μ := by
      rw [← integral_condExp ((ℱ).le t) (f := fun ω ↦ φ ω * ((g t ω).ofLp l) ^ 2),
        ← integral_const_mul]
      refine integral_mono_ae integrable_condExp ((int_pd_sq (μ := μ)
        hsm w₁ hν₀ hgm l t (t - 1)).const_mul _) ?_
      filter_upwards [condExp_stronglyMeasurable_mul_of_bound ((ℱ).le t) hφ_sm
        hg2_int (1 / Real.sqrt (ν₀.ofLp l)) hφ_bd, hg2_ce] with ω hp hce
      rw [show μ[fun ω' ↦ φ ω' * ((g t ω').ofLp l) ^ 2 | ℱ t] ω =
        φ ω * μ[fun ω' ↦ ((g t ω').ofLp l) ^ 2 | ℱ t] ω from hp]
      refine (mul_le_mul_of_nonneg_left hce (Set.indicator_apply_nonneg fun _ ↦
        by positivity)).trans ?_
      by_cases hω : ω ∈ A t l
      · have hlt : D₀ < D₁ * (partialDeriv f l (w t ω)) ^ 2 :=
          (div_lt_iff₀ hD₁).mp hω |>.trans_eq (mul_comm _ _)
        simp only [Set.indicator_of_mem hω]
        exact (mul_le_mul_of_nonneg_left (show D₀ + D₁ * (partialDeriv f l (w t ω)) ^ 2 ≤
          2 * D₁ * (partialDeriv f l (w t ω)) ^ 2 by linarith) (by positivity :
          0 ≤ 1 / Real.sqrt ((ν (t - 1) ω).ofLp l))).trans_eq (by ring)
      · simp only [Set.indicator_of_notMem hω, zero_mul]; positivity
    exact (mul_le_mul_of_nonneg_left (hle1.trans hle2)
      (by positivity : 0 ≤ 1 / (2 * D₁))).trans_eq (by field_simp [hD₁.ne'])
  let Ss (l : Fin d) (ω : Ω) :=
    (∑ t ∈ Finset.Icc 1 T, (B t l).indicator (fun ω ↦ ((g t ω).ofLp l) ^ 2) ω) + ν₀.ofLp l
  have hSi (l) : Integrable (Ss l) μ := (integrable_finsetSum _ fun t ht ↦
    (hvs t (Finset.mem_Icc.mp ht).1 l).1.indicator ((ℱ).le t _ (hBm t l))).add (integrable_const _)
  have hSm (l) : Measurable (Ss l) := (Finset.measurable_sum _ fun t ht ↦
    ((measurable_g_ofLp hgm (Finset.mem_Icc.mp ht).1 l).pow_const 2).indicator
      ((ℱ).le t _ (hBm t l))).add measurable_const
  have hSge (l ω) : ν₀.ofLp l ≤ Ss l ω := le_add_of_nonneg_left
    (Finset.sum_nonneg fun _ _ ↦ Set.indicator_apply_nonneg fun _ ↦ sq_nonneg _)
  have hSle (l ω) : Ss l ω ≤ (ν T ω).ofLp l := by
    dsimp only [Ss, ν]; rw [adaGradCond_ofLp_eq_sum]
    linarith [Finset.sum_le_sum (s := Finset.Icc 1 T) (f := fun t ↦ (B t l).indicator
      (fun ω ↦ ((g t ω).ofLp l) ^ 2) ω) (g := fun t ↦ ((g t ω).ofLp l) ^ 2) fun t _ ↦ by
      rw [Set.indicator_apply]; split_ifs; exacts [le_rfl, sq_nonneg _]]
  have hSd (l) := int_div_sqrt hν₀ hgm (hSm l) (hSi l) (fun ω ↦ (hν₀ l).le.trans (hSge l ω)) T l
  have hBb (l : Fin d) : ∫ ω, Ss l ω / Real.sqrt ((ν T ω).ofLp l) ∂μ ≤
      Real.sqrt (2 * D₀ * (T : ℝ) + ν₀.ofLp l) := by
    have hBe : ∫ ω, Ss l ω ∂μ ≤ 2 * D₀ * (T : ℝ) + ν₀.ofLp l := by
      have hbi (t : ℕ) (ht : t ∈ Finset.Icc 1 T) :=
        (hvs t (Finset.mem_Icc.mp ht).1 l).1.indicator ((ℱ).le t _ (hBm t l))
      have hsi : ∫ ω, Ss l ω ∂μ =
          (∑ t ∈ Finset.Icc 1 T, ∫ ω in B t l, ((g t ω).ofLp l) ^ 2 ∂μ) + ν₀.ofLp l := by
        change ∫ ω, (∑ t ∈ Finset.Icc 1 T, (B t l).indicator (fun ω ↦ ((g t ω).ofLp l) ^ 2) ω) +
          ν₀.ofLp l ∂μ = _
        rw [integral_add (integrable_finsetSum _ hbi) (integrable_const _), integral_finsetSum _
          hbi, integral_const, probReal_univ, smul_eq_mul, one_mul]
        exact congrArg (· + _) (Finset.sum_congr rfl fun t _ ↦
          integral_indicator ((ℱ).le t _ (hBm t l)))
      have hsl : ∑ t ∈ Finset.Icc 1 T, ∫ ω in B t l, ((g t ω).ofLp l) ^ 2 ∂μ ≤ 2 * D₀ * T := by
        rw [show 2 * D₀ * (T : ℝ) = ∑ _ ∈ Finset.Icc 1 T, (2 * D₀) by
          rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]; simp [mul_comm]]
        refine Finset.sum_le_sum fun t ht ↦ ?_
        obtain ⟨hg2_int, hg2_ce⟩ := hvs t (Finset.mem_Icc.mp ht).1 l
        rw [← setIntegral_condExp ((ℱ).le t) hg2_int (hBm t l)]
        refine (setIntegral_mono_ae_restrict integrable_condExp.integrableOn
          (integrable_const (2 * D₀)).integrableOn ?_).trans ?_
        · filter_upwards [ae_restrict_mem ((ℱ).le t _ (hBm t l)),
            hg2_ce.filter_mono (ae_restrict_le (s := B t l))] with ω hωB hce
          linarith [(le_div_iff₀' hD₁).mp (not_lt.mp hωB)]
        · rw [setIntegral_const, smul_eq_mul, mul_comm]
          exact (mul_le_mul_of_nonneg_left measureReal_le_one (by linarith)).trans_eq (mul_one _)
      linarith [hsi]
    exact (integral_mono (hSd l) (int_sqrt_nn (hSm l) (hSi l) fun ω ↦ (hν₀ l).le.trans
      (hSge l ω)) fun ω ↦ (div_le_div_of_nonneg_left ((hν₀ l).le.trans (hSge l ω))
      (Real.sqrt_pos.mpr ((hν₀ l).trans_le (hSge l ω)))
      (Real.sqrt_le_sqrt (hSle l ω))).trans_eq Real.div_sqrt).trans
      ((integral_sqrt_le_sqrt_integral (ae_of_all _ fun ω ↦ (hν₀ l).le.trans (hSge l ω))
        (hSi l)).trans (Real.sqrt_le_sqrt hBe))
  have hsp (l : Fin d) : ∫ ω, Real.sqrt ((ν T ω).ofLp l) ∂μ = (∑ t ∈ Finset.Icc 1 T,
      ∫ ω, (A t l).indicator (fun ω ↦ ((g t ω).ofLp l) ^ 2) ω / Real.sqrt ((ν T ω).ofLp l) ∂μ) +
      ∫ ω, Ss l ω / Real.sqrt ((ν T ω).ofLp l) ∂μ := by
    rw [← integral_finsetSum _ (hAi l), ← integral_add (integrable_finsetSum _ (hAi l)) (hSd l)]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    have hind : (∑ t ∈ Finset.Icc 1 T, (A t l).indicator (fun ω ↦ ((g t ω).ofLp l) ^ 2) ω) +
        (∑ t ∈ Finset.Icc 1 T, (B t l).indicator (fun ω ↦ ((g t ω).ofLp l) ^ 2) ω) =
        ∑ t ∈ Finset.Icc 1 T, ((g t ω).ofLp l) ^ 2 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t _ ↦ by by_cases hω : ω ∈ A t l <;> simp [B, hω]
    dsimp only; rw [← Finset.sum_div, ← add_div, show (∑ t ∈ Finset.Icc 1 T,
      (A t l).indicator (fun ω ↦ ((g t ω).ofLp l) ^ 2) ω) + Ss l ω = (ν T ω).ofLp l by
      dsimp only [Ss, ν]; rw [adaGradCond_ofLp_eq_sum]; linarith [hind], Real.div_sqrt]
  have hsqi (l) := integrable_sqrt_adaGradCond_ofLp (μ := μ) hν₀ hgm l (fun s hs ↦ (hvs s hs l).1) T
  have hXp : (1 / (2 * D₁)) * ∫ ω, (∑ l : Fin d, Real.sqrt ((ν T ω).ofLp l)) ∂μ ≤ (1 / (2 * D₁)) *
      ∑ l : Fin d, Real.sqrt (2 * D₀ * (T : ℝ) + ν₀.ofLp l) + C₁ +
      C₂ * ∑ l : Fin d, ∫ ω, Real.log ((ν T ω).ofLp l) ∂μ := by
    rw [integral_finsetSum _ fun l _ ↦ hsqi l, Finset.sum_congr rfl fun l _ ↦ hsp l,
      Finset.sum_add_distrib, mul_add]
    have hAs : (1 / (2 * D₁)) * ∑ l : Fin d, ∑ t ∈ Finset.Icc 1 T, ∫ ω, (A t l).indicator
        (fun ω ↦ ((g t ω).ofLp l) ^ 2) ω / Real.sqrt ((ν T ω).ofLp l) ∂μ ≤
        ∑ t ∈ Finset.Icc 1 T, ∑ l : Fin d,
          ∫ ω, (partialDeriv f l (w t ω)) ^ 2 / Real.sqrt ((ν (t - 1) ω).ofLp l) ∂μ := by
      rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_le_sum fun t ht ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun l _ ↦ hAt l t ht
    linarith [adaGrad_stage1_sum_le hη hν₀ hlb hsm hg hvar T,
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) fun (l : Fin d) _ ↦ hBb l)
        (by positivity : 0 ≤ 1 / (2 * D₁))]
  have hXpos : 0 < ∫ ω, (∑ l : Fin d, Real.sqrt ((ν T ω).ofLp l)) ∂μ :=
    (sum_sqrt_init_pos hd1 hν₀).trans_le ((by simp : ∑ l : Fin d, Real.sqrt (ν₀.ofLp l) =
      ∫ _ : Ω, (∑ l : Fin d, Real.sqrt (ν₀.ofLp l)) ∂μ) ▸ integral_mono (integrable_const _)
      (integrable_finsetSum _ fun l _ ↦ hsqi l) fun ω ↦
      Finset.sum_le_sum fun l _ ↦ Real.sqrt_le_sqrt (adaGradCond_ofLp_ge_init ν₀ g T ω l))
  have hmul := mul_le_mul_of_nonneg_left (hXp.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (sum_log_int_le hd1 hν₀ hgm (fun l s hs ↦ (hvs s hs l).1) T) hC₂)))
    (by positivity : 0 ≤ 2 * D₁)
  rw [← mul_assoc, mul_one_div_cancel (by positivity : 2 * D₁ ≠ 0), one_mul] at hmul
  have hXi : ∫ ω, (∑ l : Fin d, Real.sqrt ((ν T ω).ofLp l)) ∂μ ≤ (∑ l : Fin d, Real.sqrt
      (2 * D₀ * (T : ℝ) + ν₀.ofLp l) + 2 * D₁ * C₁) + (4 * (d : ℝ) * C₂ * D₁) * Real.log
      (∫ ω, (∑ l : Fin d, Real.sqrt ((ν T ω).ofLp l)) ∂μ) := by
    dsimp only [ν] at hmul ⊢; refine hmul.trans_eq ?_; field_simp [hD₁.ne']; ring
  exact (le_of_le_add_mul_log (by positivity : 0 ≤ 4 * (d : ℝ) * C₂ * D₁) hXpos hXi).trans_eq
    (by ring)

/-- Shifted Stage II conditioner bound isolating the `T`-independent offset `adaGradConstC3`:
`𝔼[∑ l, √ν_{T,l}] ≤ 2 d √(2 D₀ T) + C̃₃`. -/
theorem adaGrad_expected_sum_sqrt_cond_le_add_C3 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {fStar L D₀ D₁ η : ℝ} {w₁ ν₀ : EuclideanSpace ℝ (Fin d)}
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hη : 0 < η) (hν₀ : ∀ l, 0 < ν₀.ofLp l) (hlb : IsLowerBoundedBy fStar f)
    (hsm : IsLSmooth L f)
    (hg : IsUnbiasedStochasticGrad μ f (adaGradIter η w₁ ν₀ g) g)
    (hvar : IsCoordAffineNoiseVariance μ D₀ D₁ f (adaGradIter η w₁ ν₀ g) g) (T : ℕ) :
    let ν := adaGradCond ν₀ g
    let C₁ := adaGradConstC1 f fStar L D₀ D₁ η w₁ ν₀
    let C₂ := adaGradConstC2 L D₁ η ν₀
    let C₃ := adaGradConstC3 C₁ C₂ D₁ ν₀
    ∫ ω, (∑ l : Fin d, Real.sqrt ((ν T ω).ofLp l)) ∂μ ≤
      2 * (d : ℝ) * Real.sqrt (2 * D₀ * (T : ℝ)) + C₃ := by
  intro ν C₁ C₂ C₃; have hD₀ := (isCoordAffineNoiseVariance_iff.mp hvar).1
  have h1 := adaGrad_expected_sum_sqrt_cond_le hη hν₀ hlb hsm hg hvar T
  have hsum : ∑ l : Fin d, Real.sqrt (2 * D₀ * (T : ℝ) + ν₀.ofLp l) ≤
      (d : ℝ) * Real.sqrt (2 * D₀ * (T : ℝ)) + ∑ l : Fin d, Real.sqrt (ν₀.ofLp l) :=
    (Finset.sum_le_sum (g := fun l ↦ Real.sqrt (2 * D₀ * (T : ℝ)) + Real.sqrt (ν₀.ofLp l))
      fun l _ ↦ Real.sqrt_le_iff.mpr ⟨by positivity, by
        rw [add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (hν₀ l).le]
        nlinarith [Real.sqrt_nonneg (2 * D₀ * (T : ℝ)), Real.sqrt_nonneg (ν₀.ofLp l)]⟩).trans_eq
      (by rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_fin])
  dsimp only [C₃]; rw [adaGradConstC3_def]; linarith

/-- **Stage II (Expected Gradient Sum Bound, `Appendix.tex:132`)**:
`(𝔼[√(∑_{t=1}^T ‖∇f(w_t)‖^2)])^2 ≤
(2 d √(2 D₀ T) + C̃₃)(C̃₁ + 2 d C̃₂ ln(2 d √(2 D₀ T) + C̃₃))`. -/
theorem adaGrad_sq_integral_sqrt_grad_sum_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {fStar L D₀ D₁ η : ℝ} {w₁ ν₀ : EuclideanSpace ℝ (Fin d)}
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hη : 0 < η) (hν₀ : ∀ l, 0 < ν₀.ofLp l) (hlb : IsLowerBoundedBy fStar f)
    (hsm : IsLSmooth L f)
    (hg : IsUnbiasedStochasticGrad μ f (adaGradIter η w₁ ν₀ g) g)
    (hvar : IsCoordAffineNoiseVariance μ D₀ D₁ f (adaGradIter η w₁ ν₀ g) g) (T : ℕ) :
    let w := adaGradIter η w₁ ν₀ g
    let C₁ := adaGradConstC1 f fStar L D₀ D₁ η w₁ ν₀
    let C₂ := adaGradConstC2 L D₁ η ν₀
    let C₃ := adaGradConstC3 C₁ C₂ D₁ ν₀
    (∫ ω, Real.sqrt (∑ t ∈ Finset.Icc 1 T, ‖gradient f (w t ω)‖ ^ 2) ∂μ) ^ 2 ≤
      (2 * (d : ℝ) * Real.sqrt (2 * D₀ * (T : ℝ)) + C₃) *
        (C₁ + 2 * (d : ℝ) * C₂ * Real.log (2 * (d : ℝ) * Real.sqrt (2 * D₀ * (T : ℝ)) + C₃)) := by
  intro w C₁ C₂ C₃; have hL := (isLSmooth_iff.mp hsm).1
  rcases isCoordAffineNoiseVariance_iff.mp hvar with ⟨hD₀, hD₁, hvs⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain ⟨hC₁, hC₃⟩ := dim0_C_nn (L := L) (D₀ := D₀) hη hD₁ hlb w₁ ν₀
    simp only [dim0_grad_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, Real.sqrt_zero, integral_zero, CharP.cast_eq_zero, zero_mul,
      zero_add, mul_zero, add_zero]; exact mul_nonneg hC₃ hC₁
  have hd1 : 1 ≤ d := hd; have hC₂ := adaGradConstC2_nonneg hL hD₁ hη ν₀
  have hgm : ∀ s ≥ 1, Measurable (g s) := fun s hs ↦ (isUnbiasedStochasticGrad_iff.mp hg s hs).1
  have hC₁ := C1_ge_neg_log f (L := L) hη hlb hD₀ hD₁ w₁ ν₀
  let ν := adaGradCond ν₀ g; let A : Ω → ℝ := fun ω ↦ ∑ t ∈ Finset.Icc 1 T, ‖gradient f (w t ω)‖ ^ 2
  let B : Ω → ℝ := fun ω ↦ ∑ l : Fin d, Real.sqrt ((ν T ω).ofLp l)
  have hS₀ := sum_sqrt_init_pos hd1 hν₀
  have hBge (ω) : ∑ l : Fin d, Real.sqrt (ν₀.ofLp l) ≤ B ω :=
    Finset.sum_le_sum fun l _ ↦ Real.sqrt_le_sqrt (adaGradCond_ofLp_ge_init ν₀ g T ω l)
  have hAi : Integrable A μ := integrable_finsetSum _ fun t _ ↦
    integrable_sq_norm_grad_adaGradIter (μ := μ) hsm.continuous_gradient η w₁ hν₀ hgm t
  have hBi : Integrable B μ := integrable_finsetSum _ fun l _ ↦
    integrable_sqrt_adaGradCond_ofLp (μ := μ) hν₀ hgm l (fun s hs ↦ (hvs s hs l).1) T
  have hABi : Integrable (fun ω ↦ A ω / B ω) μ := (hAi.div_const _).mono'
    ((Finset.measurable_sum _ fun t _ ↦ (hsm.continuous_gradient.measurable.comp
      (measurable_iter η w₁ ν₀ hgm t)).norm.pow_const 2).div (Finset.measurable_sum _
        fun l _ ↦ measurable_sqrt_cond ν₀ hgm T l)).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _))]
      exact div_le_div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) le_rfl hS₀ (hBge ω))
  have hcs := sq_integral_sqrt_div_le (ae_of_all _ fun ω ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (ae_of_all _ fun ω ↦ hS₀.trans_le (hBge ω)) hAi hBi hABi
  have hBle := adaGrad_expected_sum_sqrt_cond_le_add_C3 hη hν₀ hlb hsm hg hvar T
  have hBnn : 0 ≤ ∫ ω, B ω ∂μ :=
    integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  have hBpos : 0 < ∫ ω, B ω ∂μ := hS₀.trans_le ((by simp : ∑ l : Fin d, Real.sqrt (ν₀.ofLp l) =
    ∫ _ : Ω, (∑ l : Fin d, Real.sqrt (ν₀.ofLp l)) ∂μ) ▸ integral_mono (integrable_const _) hBi
    hBge)
  have hpd (t : ℕ) (_ : t ∈ Finset.Icc 1 T) (l : Fin d) :=
    int_pd_sq (μ := μ) (η := η) hsm w₁ hν₀ hgm l t (t - 1)
  have hmono : ∫ ω, A ω / B ω ∂μ ≤ ∑ t ∈ Finset.Icc 1 T, ∑ l : Fin d,
      ∫ ω, (partialDeriv f l (w t ω)) ^ 2 / Real.sqrt ((ν (t - 1) ω).ofLp l) ∂μ := by
    refine (integral_mono hABi (integrable_finsetSum (Finset.Icc 1 T) fun t ht ↦
      integrable_finsetSum Finset.univ fun l _ ↦ hpd t ht l) fun ω ↦ ?_).trans_eq ?_
    · dsimp only [A]; simp_rw [← sum_partialDeriv_sq, Finset.sum_div]
      refine Finset.sum_le_sum fun t ht ↦ Finset.sum_le_sum fun l _ ↦ ?_
      have htT := (Finset.mem_Icc.mp ht).2
      exact div_le_div_of_nonneg_left (sq_nonneg _) (Real.sqrt_pos.mpr (adaGradCond_ofLp_pos hν₀ g
        (t - 1) ω l)) ((Real.sqrt_le_sqrt (adaGradCond_ofLp_mono ν₀ g (by omega) ω l)).trans
        (Finset.single_le_sum (fun _ _ ↦ Real.sqrt_nonneg _) (Finset.mem_univ l)))
    · rw [integral_finsetSum _ fun t ht ↦ integrable_finsetSum _ fun l _ ↦ hpd t ht l]
      exact Finset.sum_congr rfl fun t ht ↦ integral_finsetSum _ fun l _ ↦ hpd t ht l
  have hAB_le : ∫ ω, A ω / B ω ∂μ ≤
      C₁ + 2 * (d : ℝ) * C₂ * Real.log (2 * (d : ℝ) * Real.sqrt (2 * D₀ * (T : ℝ)) + C₃) := by
    linarith [hmono, adaGrad_stage1_sum_le hη hν₀ hlb hsm hg hvar T, mul_le_mul_of_nonneg_left
      (sum_log_int_le hd1 hν₀ hgm (fun l s hs ↦ (hvs s hs l).1) T) hC₂,
      mul_le_mul_of_nonneg_left (Real.log_le_log hBpos hBle)
        (by positivity : 0 ≤ 2 * (d : ℝ) * C₂)]
  exact hcs.trans ((mul_le_mul hAB_le hBle hBnn (const_log_nn hd1 hC₂ hD₁ ν₀ hν₀
    hC₁ (le_add_of_nonneg_left (by positivity)))).trans_eq (mul_comm _ _))

/-! ## Section 3: Theorem 2 (`thm:adagrad`, `Main_Results.tex:331–334`) -/

/-- Explicit finite-sample high-probability convergence bound for coordinatewise AdaGrad
(`Main_Results.tex:331–334`, `Appendix.tex:132`). -/
theorem adaGrad_convergence_explicit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {fStar L D₀ D₁ η : ℝ} {w₁ ν₀ : EuclideanSpace ℝ (Fin d)}
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {T : ℕ} {δ : ℝ}
    (hη : 0 < η) (hν₀ : ∀ l, 0 < ν₀.ofLp l) (hlb : IsLowerBoundedBy fStar f)
    (hsm : IsLSmooth L f)
    (hg : IsUnbiasedStochasticGrad μ f (adaGradIter η w₁ ν₀ g) g)
    (hvar : IsCoordAffineNoiseVariance μ D₀ D₁ f (adaGradIter η w₁ ν₀ g) g)
    (hT : 1 ≤ T) (hδ : 0 < δ) :
    let C₁ := adaGradConstC1 f fStar L D₀ D₁ η w₁ ν₀
    let C₂ := adaGradConstC2 L D₁ η ν₀
    let C₃ := adaGradConstC3 C₁ C₂ D₁ ν₀
    1 - δ ≤ μ.real {ω | minGradNormSq f (fun t ↦ adaGradIter η w₁ ν₀ g t ω) T ≤
      thm2Bound d D₀ C₁ C₂ C₃ T δ} := by
  intro C₁ C₂ C₃; have hL := (isLSmooth_iff.mp hsm).1
  rcases isCoordAffineNoiseVariance_iff.mp hvar with ⟨hD₀, hD₁, _⟩
  have hgm : ∀ s ≥ 1, Measurable (g s) := fun s hs ↦ (isUnbiasedStochasticGrad_iff.mp hg s hs).1
  let M := (2 * (d : ℝ) * Real.sqrt (2 * D₀ * (T : ℝ)) + C₃) *
    (C₁ + 2 * (d : ℝ) * C₂ * Real.log (2 * (d : ℝ) * Real.sqrt (2 * D₀ * (T : ℝ)) + C₃))
  have hM_nn : 0 ≤ M := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · obtain ⟨hC₁, hC₃⟩ := dim0_C_nn (L := L) (D₀ := D₀) hη hD₁ hlb w₁ ν₀
      rw [show M = C₃ * C₁ by dsimp only [M]; simp]; exact mul_nonneg hC₃ hC₁
    · have hC₂ := adaGradConstC2_nonneg hL hD₁ hη ν₀
      have hC₁ := C1_ge_neg_log f (L := L) hη hlb hD₀ hD₁ w₁ ν₀
      have := (C3_ge_sum_sqrt hd hC₂ hD₁ ν₀ hν₀ hC₁).2
      exact mul_nonneg (by positivity) (const_log_nn hd hC₂ hD₁ ν₀ hν₀ hC₁
        (le_add_of_nonneg_left (by positivity)))
  have hR_int := int_sqrt_nn (Finset.measurable_sum (Finset.Icc 1 T) fun t _ ↦
    (hsm.continuous_gradient.measurable.comp (measurable_iter η w₁ ν₀ hgm t)).norm.pow_const 2)
    (integrable_finsetSum (Finset.Icc 1 T) fun t _ ↦ integrable_sq_norm_grad_adaGradIter
      (μ := μ) hsm.continuous_gradient η w₁ hν₀ hgm t)
    fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hbound_eq : M / ((T : ℝ) * δ ^ 2) = thm2Bound d D₀ C₁ C₂ C₃ T δ := by
    rw [thm2Bound_def]; dsimp only [M]
    rw [add_mul, add_div, Real.sqrt_mul (by positivity) (T : ℝ)]; congr 1
    rw [div_eq_div_iff (by positivity) (by positivity)]
    calc _ = 2 * (d : ℝ) * Real.sqrt (2 * D₀) * (2 * (d : ℝ) * C₂ * Real.log (2 * (d : ℝ) *
            (Real.sqrt (2 * D₀) * Real.sqrt (T : ℝ)) + C₃) + C₁) *
            (Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ)) * δ ^ 2 := by ring
      _ = _ := by rw [Real.mul_self_sqrt hTpos.le]; ring
  simpa only [hbound_eq] using prob_minGradNormSq_le_of_sq_integral_sqrt_le
    hsm.continuous_gradient hT (fun t _ ↦ measurable_iter η w₁ ν₀ hgm t) hM_nn hδ hR_int
    (adaGrad_sq_integral_sqrt_grad_sum_le hη hν₀ hlb hsm hg hvar T)

/-- **Theorem 2 (`thm:adagrad`, `Main_Results.tex:331–334`)**: high-probability convergence rate
of coordinatewise AdaGrad under `L`-smoothness and coordinatewise affine noise variance, with
constants `A, B` independent of `T` and `δ`. -/
theorem adaGrad_convergence {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {fStar L D₀ D₁ η : ℝ} {w₁ ν₀ : EuclideanSpace ℝ (Fin d)}
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hη : 0 < η) (hν₀ : ∀ l, 0 < ν₀.ofLp l) (hlb : IsLowerBoundedBy fStar f)
    (hsm : IsLSmooth L f)
    (hg : IsUnbiasedStochasticGrad μ f (adaGradIter η w₁ ν₀ g) g)
    (hvar : IsCoordAffineNoiseVariance μ D₀ D₁ f (adaGradIter η w₁ ν₀ g) g) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ T ≥ 1, ∀ δ > 0,
      1 - δ ≤ μ.real {ω | minGradNormSq f (fun t ↦ adaGradIter η w₁ ν₀ g t ω) T ≤
        A * (1 + Real.log (1 + Real.sqrt (D₀ * (T : ℝ)))) / ((T : ℝ) * δ ^ 2) +
          B * Real.sqrt D₀ * (1 + Real.log (1 + Real.sqrt (D₀ * (T : ℝ)))) /
            (Real.sqrt (T : ℝ) * δ ^ 2)} := by
  have hL := (isLSmooth_iff.mp hsm).1
  rcases isCoordAffineNoiseVariance_iff.mp hvar with ⟨hD₀, hD₁, _⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨0, 0, le_rfl, le_rfl, fun T hT δ _ ↦ ?_⟩
    have h0 (ω) : minGradNormSq f (fun t ↦ adaGradIter η w₁ ν₀ g t ω) T = 0 := le_antisymm
      ((minGradNormSq_le f _ le_rfl hT).trans_eq (by simp [dim0_grad_zero]))
      (minGradNormSq_nonneg _ _ _)
    simp only [h0, zero_mul, zero_div, add_zero, le_refl, Set.ofPred_true, probReal_univ]; linarith
  let C₁ := adaGradConstC1 f fStar L D₀ D₁ η w₁ ν₀
  let C₂ := adaGradConstC2 L D₁ η ν₀; let C₃ := adaGradConstC3 C₁ C₂ D₁ ν₀
  have hC₂ := adaGradConstC2_nonneg hL hD₁ hη ν₀
  have hC₃ := (C3_ge_sum_sqrt hd hC₂ hD₁ ν₀ hν₀ (C1_ge_neg_log f hη hlb hD₀ hD₁ w₁ ν₀)).2
  let K₀ := max (2 * (d : ℝ) * Real.sqrt 2) (max C₃ 1)
  have hK₀_ge1 : 1 ≤ K₀ := (le_max_right C₃ 1).trans (le_max_right _ _)
  let U := 2 * (d : ℝ) * C₂ * (Real.log K₀ + 1) + max C₁ 0
  have hU_nn : 0 ≤ U := by have := Real.log_nonneg hK₀_ge1; positivity
  refine ⟨C₃ * U, 2 * (d : ℝ) * Real.sqrt 2 * U, by positivity, by positivity, fun T hT δ hδ ↦ ?_⟩
  refine (adaGrad_convergence_explicit hη hν₀ hlb hsm hg hvar hT hδ).trans
    (measureReal_mono fun ω (hω : _ ≤ thm2Bound d D₀ C₁ C₂ C₃ T δ) ↦ hω.trans ?_)
  have h1s : 1 ≤ 1 + Real.sqrt (D₀ * (T : ℝ)) := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hsqrt_le : 2 * (d : ℝ) * Real.sqrt (2 * D₀ * (T : ℝ)) + C₃ ≤
      K₀ * (1 + Real.sqrt (D₀ * (T : ℝ))) := by
    rw [show 2 * D₀ * (T : ℝ) = 2 * (D₀ * (T : ℝ)) by ring, Real.sqrt_mul zero_le_two]
    nlinarith [Real.sqrt_nonneg (D₀ * (T : ℝ)),
      le_max_left (2 * (d : ℝ) * Real.sqrt 2) (max C₃ 1),
      (le_max_left C₃ 1).trans (le_max_right (2 * (d : ℝ) * Real.sqrt 2) (max C₃ 1))]
  have hlog : Real.log (2 * (d : ℝ) * Real.sqrt (2 * D₀ * (T : ℝ)) + C₃) ≤
      Real.log K₀ + Real.log (1 + Real.sqrt (D₀ * (T : ℝ))) :=
    (Real.log_le_log (by positivity) hsqrt_le).trans_eq
      (Real.log_mul (zero_lt_one.trans_le hK₀_ge1).ne' (zero_lt_one.trans_le h1s).ne')
  have hfac : C₁ + 2 * (d : ℝ) * C₂ * Real.log (2 * (d : ℝ) * Real.sqrt (2 * D₀ * (T : ℝ)) + C₃) ≤
      U * (1 + Real.log (1 + Real.sqrt (D₀ * (T : ℝ)))) := by
    have h2 := (mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 2 * (d : ℝ) * C₂)).trans_eq
      (mul_add _ _ _)
    have h4 : 2 * (d : ℝ) * C₂ ≤ U := by
      dsimp [U]; nlinarith [le_max_right C₁ 0, Real.log_nonneg hK₀_ge1]
    dsimp [U] at h4 ⊢
    nlinarith [le_max_left C₁ 0, mul_le_mul_of_nonneg_right h4 (Real.log_nonneg h1s)]
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  rw [thm2Bound_def, add_comm, Real.sqrt_mul zero_le_two D₀]
  refine add_le_add (div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left hfac hC₃.le).trans_eq
    (by ring)) (by positivity)) ?_
  rw [show 2 * (d : ℝ) * C₂ * Real.log (2 * (d : ℝ) * Real.sqrt (2 * D₀ * (T : ℝ)) + C₃) + C₁ =
      C₁ + 2 * (d : ℝ) * C₂ * Real.log (2 * (d : ℝ) * Real.sqrt (2 * D₀ * (T : ℝ)) + C₃) by ring]
  exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left hfac
    (by positivity : 0 ≤ 2 * (d : ℝ) * (Real.sqrt 2 * Real.sqrt D₀))).trans_eq (by ring))
    (by positivity)

end Papers.arxiv_2305_18471

end
