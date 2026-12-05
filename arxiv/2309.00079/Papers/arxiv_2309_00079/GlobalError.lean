module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matias D. Cattaneo, Jason M. Klusowski,
   Boris Shigida, "On the Implicit Bias of Adam", arXiv:2309.00079 (v1),
   https://arxiv.org/abs/2309.00079. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_00079.LocalError
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Global Error Bounds, Main Theorem, ODE Existence, and Non-Vacuity

This module formalizes the global $O(h^2)$ backward-error-analysis bounds for all four adaptive
optimization algorithms (RMSProp and Adam, with $\varepsilon$ outside and inside the square root),
the main backward error analysis theorem for modified Adam, piecewise modified ODE existence via
Picard–Lindelöf (both global and finite-horizon local-ball), and concrete non-degenerate
mini-batch joint non-vacuity witnesses for *On the Implicit Bias of Adam* (`arXiv:2309.00079v1`)
by Matias D. Cattaneo, Jason M. Klusowski, and Boris Shigida.

## Main declarations

* `Papers.«arxiv-2309.00079».genAvg_exp_le`, `expAvg_exp_le_of_mem_Ico`, `globalConstD2`,
  `gen_global_error_bound`: Unified discrete Grönwall induction upgrading $O(h^3)$ local error to
  $O(h^2)$ global trajectory error.
* `Papers.«arxiv-2309.00079».rmsprop_outside_global_error_bound`,
  `rmsprop_inside_global_error_bound`, `adam_outside_global_error_bound`,
  `adam_inside_global_error_bound`: Global $O(h^2)$ error theorems for all four algorithms.
* `Papers.«arxiv-2309.00079».backward_error_analysis_modified_adam`: Main backward error analysis
  theorem for Adam with $\varepsilon$ inside the square root over $0 \le n \le \lfloor T/h \rfloor$.
* `Papers.«arxiv-2309.00079».contDiffOn_genODEVec`, `contDiff_genODEVec`,
  `exists_isGenODESolution`, `exists_isGenODESolutionOn_ball`,
  `exists_isAdamInsideODESolution`, `exists_isRMSPropInsideODESolution`,
  `exists_isAdamOutsideODESolution`, `exists_isRMSPropOutsideODESolution`,
  `exists_isAdamOutsideODESolutionOn_ball`, `exists_isRMSPropOutsideODESolutionOn_ball`:
  Piecewise modified ODE existence via Picard–Lindelöf.
* `Papers.«arxiv-2309.00079».adam_inside_nonvacuous_witness`,
  `outside_assumptions_nonvacuous_witness`: Concrete 2D non-degenerate mini-batch joint
  non-vacuity witnesses.

## Source correspondence

* `main.tex:209-227` (`th:backward-error-analysis-modified-adam`)
* `sa.tex:157-243` (`th:global-error-bound`, RMSProp with $\varepsilon$ outside)
* `sa.tex:307-318` (`th:mod-rmsprop-global-error-bound`, RMSProp with $\varepsilon$ inside)
* `sa.tex:402-505` (`th:adam-global-error-bound`, Adam with $\varepsilon$ outside)
* `sa.tex:558-568` (`th:mod-adam-inside-global-error-bound`, Adam with $\varepsilon$ inside)

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2309_00079

open Set
open scoped BigOperators NNReal

/-! ### 1. Unified Global Error Induction -/

/-- Exponential-sequence bound for both normalized and unnormalized exponential averages:
for $\gamma \in (0, 1)$ and $c \ge 0$, $\mathrm{genAvg}(\mathrm{normR}, \gamma, n, e^{c \cdot})
\le e^{c n}$. -/
lemma genAvg_exp_le (normR : Bool) {γ c : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1) (hc : 0 ≤ c) (n : ℕ) :
    genAvg normR γ n (fun k ↦ Real.exp (c * (k : ℝ))) ≤ Real.exp (c * (n : ℝ)) := by
  cases normR
  · rw [genAvg_false]
    have h1 := rawExpAvg_exp_le hγ hc n
    have hle1 : 1 - γ ^ (n + 1) ≤ 1 := by linarith [pow_nonneg hγ.1.le (n + 1)]
    exact h1.trans (by simpa [one_mul] using
      mul_le_mul_of_nonneg_right hle1 (Real.exp_pos _).le)
  · rw [genAvg_true]
    exact expAvg_exp_le hγ hc n

/-- Normalized exponential-average bound on $e^{c k}$ for $\beta \in [0, 1)$ and $c \ge 0$. -/
lemma expAvg_exp_le_of_mem_Ico {β c : ℝ} (hβ : β ∈ Ico (0 : ℝ) 1) (hc : 0 ≤ c) (n : ℕ) :
    expAvg β n (fun k ↦ Real.exp (c * (k : ℝ))) ≤ Real.exp (c * (n : ℝ)) := by
  rcases eq_or_lt_of_le hβ.1 with rfl | hβ_pos
  · rw [expAvg_zero]
  · exact expAvg_exp_le ⟨hβ_pos, hβ.2⟩ hc n

/-- Exponential growth constant $d_2$ in the global $O(h^2)$ backward error bound. -/
noncomputable def globalConstD2 (p : ℕ) (M₁ M₂ R ε_out d₁ : ℝ) : ℝ :=
  (1 + (M₂ * Real.sqrt p / (R + ε_out)) * (M₁ ^ 2 / (R * (R + ε_out)) + 1) * d₁) * Real.sqrt p

/-- Definitional unfolding of `globalConstD2`. -/
lemma globalConstD2_def (p : ℕ) (M₁ M₂ R ε_out d₁ : ℝ) :
    globalConstD2 p M₁ M₂ R ε_out d₁ =
      (1 + (M₂ * Real.sqrt p / (R + ε_out)) * (M₁ ^ 2 / (R * (R + ε_out)) + 1) * d₁) *
        Real.sqrt p := by rfl

/-- Nonnegativity of `globalConstD2`. -/
lemma globalConstD2_nonneg (p : ℕ) (M₁ : ℝ) {M₂ R ε_out d₁ : ℝ} (hM₂ : 0 ≤ M₂)
    (hR : 0 < R) (hε_out : 0 ≤ ε_out) (hd₁ : 0 ≤ d₁) :
    0 ≤ globalConstD2 p M₁ M₂ R ε_out d₁ := by
  have hRε : 0 < R + ε_out := by linarith
  rw [globalConstD2_def]
  positivity

/-- Strict positivity of `globalConstD2` for $p > 0$. -/
lemma globalConstD2_pos {p : ℕ} (hp : 0 < p) (M₁ : ℝ) {M₂ R ε_out d₁ : ℝ} (hM₂ : 0 ≤ M₂)
    (hR : 0 < R) (hε_out : 0 ≤ ε_out) (hd₁ : 0 ≤ d₁) :
    0 < globalConstD2 p M₁ M₂ R ε_out d₁ := by
  have hRε : 0 < R + ε_out := by linarith
  have hsp : 0 < Real.sqrt p := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp)
  have hterm : 0 ≤ (M₂ * Real.sqrt p / (R + ε_out)) * (M₁ ^ 2 / (R * (R + ε_out)) + 1) * d₁ := by
    positivity
  rw [globalConstD2_def]
  exact mul_pos (by linarith) hsp

/-- Specialization of `globalConstD2` when $R = \sqrt{\varepsilon}$ and $\varepsilon_{\mathrm{out}}
= 0$ for $\varepsilon > 0$. -/
lemma globalConstD2_inside_eq (p : ℕ) (M₁ M₂ : ℝ) {ε : ℝ} (hε : 0 < ε) (d₁ : ℝ) :
    globalConstD2 p M₁ M₂ (Real.sqrt ε) 0 d₁ =
      (1 + (M₂ * Real.sqrt p / Real.sqrt ε) * (M₁ ^ 2 / ε + 1) * d₁) * Real.sqrt p := by
  rw [globalConstD2_def, add_zero, Real.mul_self_sqrt hε.le]

private lemma inv_sqrt_add_diff_le {R ε a b : ℝ} (hR : 0 < R) (hε : 0 ≤ ε)
    (ha : R ^ 2 ≤ a) (hb : R ^ 2 ≤ b) :
    |(Real.sqrt a + ε)⁻¹ - (Real.sqrt b + ε)⁻¹| ≤ |a - b| / (2 * R * (R + ε) ^ 2) := by
  have ha0 : 0 ≤ a := (sq_nonneg R).trans ha
  have hb0 : 0 ≤ b := (sq_nonneg R).trans hb
  have hsa : R ≤ Real.sqrt a := Real.le_sqrt_of_sq_le ha
  have hsb : R ≤ Real.sqrt b := Real.le_sqrt_of_sq_le hb
  have hda : 0 < Real.sqrt a + ε := by linarith
  have hdb : 0 < Real.sqrt b + ε := by linarith
  have hsum_pos : 0 < Real.sqrt a + Real.sqrt b := by linarith
  have hRε : 0 < R + ε := by linarith
  have hid : (Real.sqrt a + ε)⁻¹ - (Real.sqrt b + ε)⁻¹ =
      -(a - b) / ((Real.sqrt a + ε) * (Real.sqrt b + ε) * (Real.sqrt a + Real.sqrt b)) := by
    field_simp [hda.ne', hdb.ne', hsum_pos.ne']
    set u := Real.sqrt a
    set v := Real.sqrt b
    rw [show a = u ^ 2 from (Real.sq_sqrt ha0).symm, show b = v ^ 2 from (Real.sq_sqrt hb0).symm]
    ring
  rw [hid, abs_div, abs_neg, abs_of_pos (mul_pos (mul_pos hda hdb) hsum_pos)]
  have hden : 2 * R * (R + ε) ^ 2 ≤
      (Real.sqrt a + ε) * (Real.sqrt b + ε) * (Real.sqrt a + Real.sqrt b) := by
    have h1 : (R + ε) ^ 2 ≤ (Real.sqrt a + ε) * (Real.sqrt b + ε) := by
      rw [sq]; exact mul_le_mul (by linarith) (by linarith) hRε.le hda.le
    have h2 := mul_le_mul h1 (by linarith : 2 * R ≤ Real.sqrt a + Real.sqrt b)
      (by positivity) (by positivity)
    linarith
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hden

private lemma abs_genAvg_sub_le_genAvg (normR : Bool) {γ : ℝ} (hγ : γ ∈ Ico (0 : ℝ) 1) (n : ℕ)
    {a b c : ℕ → ℝ} (h : ∀ k ≤ n, |a k - b k| ≤ c k) :
    |genAvg normR γ n a - genAvg normR γ n b| ≤ genAvg normR γ n c := by
  simp_rw [genAvg_eq_sum]
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
  have hw := avgWeight_nonneg (norm := normR) hγ n k
  rw [← mul_sub, abs_mul, abs_of_nonneg hw]
  exact mul_le_mul_of_nonneg_left (h k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) hw

private lemma genAvg_const_mul_eq (normR : Bool) (γ : ℝ) (n : ℕ) (c : ℝ) (a : ℕ → ℝ) :
    genAvg normR γ n (fun k ↦ c * a k) = c * genAvg normR γ n a := by
  simp_rw [genAvg_eq_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma genAvg_zero_congr (normR : Bool) (γ : ℝ) {a b : ℕ → ℝ} (h0 : a 0 = b 0) :
    genAvg normR γ 0 a = genAvg normR γ 0 b := by
  simp only [genAvg_eq_sum, zero_add, Finset.sum_range_one, h0]

/-- Unified global $O(h^2)$ error bound over a finite horizon $0 \le n \le N$ via strong
induction, upgrading an $O(h^3)$ local truncation error estimate along the modified ODE
trajectory to global bounds on both $\|\tilde{\theta}(n h) - \theta^{(n)}\|$ and one-step error
increments. -/
theorem gen_global_error_bound {p : ℕ} {E : ℕ → ParamSpace p → ℝ} {normR : Bool}
    {β ρ ε_in ε_out h M₁ M₂ M₃ M₄ R C₁ : ℝ} (N : ℕ)
    (hs : HasBoundedFourDerivatives E M₁ M₂ M₃ M₄)
    (hβ : β ∈ Ico (0 : ℝ) 1) (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (hε_out : 0 ≤ ε_out) (hR : 0 < R) (hh : 0 < h) (hC₁ : 1 ≤ C₁)
    (θ_alg : ℕ → ParamSpace p) (θ_tilde : ℝ → ParamSpace p)
    (hinit : θ_tilde 0 = θ_alg 0)
    (hstep : ∀ n ≤ N, ∀ (j : Fin p),
      (θ_alg (n + 1)).ofLp j = (θ_alg n).ofLp j -
        h * (expAvg β n (fun k ↦ partial1 (E k) j (θ_alg k)) /
          (Real.sqrt (genAvg normR ρ n (fun k ↦ (partial1 (E k) j (θ_alg k)) ^ 2) + ε_in) +
            ε_out)))
    (htraj_sq : ∀ n ≤ N, ∀ (j : Fin p),
      R ^ 2 ≤ genAvg normR ρ n
        (fun k ↦ (partial1 (E k) j (θ_tilde ((k : ℝ) * h))) ^ 2) + ε_in)
    (halg_sq : ∀ n ≤ N, ∀ (j : Fin p),
      R ^ 2 ≤ genAvg normR ρ n (fun k ↦ (partial1 (E k) j (θ_alg k)) ^ 2) + ε_in)
    (hlocal : ∀ n ≤ N, ∀ (j : Fin p),
      |(θ_tilde (((n + 1 : ℕ) : ℝ) * h)).ofLp j - (θ_tilde ((n : ℝ) * h)).ofLp j +
        h * (expAvg β n (fun k ↦ partial1 (E k) j (θ_tilde ((k : ℝ) * h))) /
          (Real.sqrt (genAvg normR ρ n
            (fun k ↦ (partial1 (E k) j (θ_tilde ((k : ℝ) * h))) ^ 2) + ε_in) + ε_out))| ≤
        C₁ * h ^ 3) :
    let d₁ := C₁
    let d₂ := globalConstD2 p M₁ M₂ R ε_out d₁
    let d₃ := C₁ * d₂
    ∀ n ≤ N,
      ‖θ_tilde ((n : ℝ) * h) - θ_alg n‖ ≤ d₁ * Real.exp (d₂ * (n : ℝ) * h) * h ^ 2 ∧
      ‖(θ_tilde (((n + 1 : ℕ) : ℝ) * h) - θ_alg (n + 1)) -
        (θ_tilde ((n : ℝ) * h) - θ_alg n)‖ ≤ d₃ * Real.exp (d₂ * (n : ℝ) * h) * h ^ 3 := by
  intro d₁ d₂ d₃
  have hM₁ : 0 ≤ M₁ := hs.m1_pos.le
  have hM₂ : 0 ≤ M₂ := hs.m2_pos.le
  have hRε : 0 < R + ε_out := by linarith
  have hd₁_pos : 0 < d₁ := lt_of_lt_of_le zero_lt_one hC₁
  have hd₂_nn : 0 ≤ d₂ := globalConstD2_nonneg p M₁ hM₂ hR hε_out hd₁_pos.le
  have hA_nn : 0 ≤ (M₂ * Real.sqrt p / (R + ε_out)) * (M₁ ^ 2 / (R * (R + ε_out)) + 1) := by
    positivity
  set A : ℝ := (M₂ * Real.sqrt p / (R + ε_out)) * (M₁ ^ 2 / (R * (R + ε_out)) + 1)
  have hd₂_eq : d₂ = (1 + A * d₁) * Real.sqrt p := by rfl
  let e : ℕ → ParamSpace p := fun k ↦ θ_tilde ((k : ℝ) * h) - θ_alg k
  suffices hstrong : ∀ n : ℕ, n ≤ N → ∀ k ≤ n,
      ‖e k‖ ≤ d₁ * Real.exp (d₂ * (k : ℝ) * h) * h ^ 2 ∧
      ‖e (k + 1) - e k‖ ≤ d₃ * Real.exp (d₂ * (k : ℝ) * h) * h ^ 3 by
    intro n hn; exact hstrong n hn n le_rfl
  intro n
  induction n with
  | zero =>
    intro h0N k hk
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    have he0 : e 0 = 0 := by simp [e, hinit]
    refine ⟨?_, ?_⟩
    · rw [he0, norm_zero]; positivity
    · have hcoord : ∀ j : Fin p, |(e 1 - e 0).ofLp j| ≤ C₁ * h ^ 3 := fun j ↦ by
        have hN0 : expAvg β 0 (fun k ↦ partial1 (E k) j (θ_alg k)) =
            expAvg β 0 (fun k ↦ partial1 (E k) j (θ_tilde ((k : ℝ) * h))) := by
          simpa [genAvg_true] using genAvg_zero_congr true β
            (a := fun k ↦ partial1 (E k) j (θ_alg k))
            (b := fun k ↦ partial1 (E k) j (θ_tilde ((k : ℝ) * h))) (by simp [hinit])
        have hA0 : genAvg normR ρ 0 (fun k ↦ (partial1 (E k) j (θ_alg k)) ^ 2) =
            genAvg normR ρ 0 (fun k ↦ (partial1 (E k) j (θ_tilde ((k : ℝ) * h))) ^ 2) :=
          genAvg_zero_congr normR ρ (by simp [hinit])
        have hdiff : (e 1 - e 0).ofLp j =
            (θ_tilde (((0 + 1 : ℕ) : ℝ) * h)).ofLp j - (θ_tilde (((0 : ℕ) : ℝ) * h)).ofLp j +
              h * (expAvg β 0 (fun k ↦ partial1 (E k) j (θ_tilde ((k : ℝ) * h))) /
                (Real.sqrt (genAvg normR ρ 0
                  (fun k ↦ (partial1 (E k) j (θ_tilde ((k : ℝ) * h))) ^ 2) + ε_in) + ε_out)) := by
          dsimp only [e]
          simp only [PiLp.sub_apply]
          rw [hstep 0 h0N j, hN0, hA0]
          ring
        rw [hdiff]
        exact hlocal 0 h0N j
      have hnorm := norm_le_mul_sqrt_dim (by positivity : 0 ≤ C₁ * h ^ 3) hcoord
      have hsp_le : Real.sqrt p ≤ d₂ := by
        rw [hd₂_eq]
        exact le_mul_of_one_le_left (Real.sqrt_nonneg p) (by linarith [mul_nonneg hA_nn hd₁_pos.le])
      calc ‖e 1 - e 0‖ ≤ C₁ * h ^ 3 * Real.sqrt p := hnorm
        _ = C₁ * Real.sqrt p * h ^ 3 := by ring
        _ ≤ C₁ * d₂ * h ^ 3 := by gcongr
        _ = d₃ * Real.exp (d₂ * ((0 : ℕ) : ℝ) * h) * h ^ 3 := by simp [d₃]
  | succ n ih =>
    intro hmN k hk
    have ih' := ih (Nat.le_of_succ_le hmN)
    rcases Nat.of_le_succ hk with hle | rfl
    · exact ih' k hle
    · have hen := (ih' n le_rfl).1
      have hstep_n := (ih' n le_rfl).2
      have he_succ : ‖e (n + 1)‖ ≤ d₁ * Real.exp (d₂ * ((n + 1 : ℕ) : ℝ) * h) * h ^ 2 := by
        calc ‖e (n + 1)‖
            = ‖e n + (e (n + 1) - e n)‖ := by rw [add_sub_cancel]
          _ ≤ ‖e n‖ + ‖e (n + 1) - e n‖ := norm_add_le _ _
          _ ≤ d₁ * Real.exp (d₂ * (n : ℝ) * h) * h ^ 2 +
                d₃ * Real.exp (d₂ * (n : ℝ) * h) * h ^ 3 := add_le_add hen hstep_n
          _ = d₁ * Real.exp (d₂ * (n : ℝ) * h) * h ^ 2 * (d₂ * h + 1) := by dsimp [d₁, d₃]; ring
          _ ≤ d₁ * Real.exp (d₂ * (n : ℝ) * h) * h ^ 2 * Real.exp (d₂ * h) := by
                gcongr; exact Real.add_one_le_exp (d₂ * h)
          _ = d₁ * Real.exp (d₂ * ((n + 1 : ℕ) : ℝ) * h) * h ^ 2 := by
                have hexp : Real.exp (d₂ * (n : ℝ) * h) * Real.exp (d₂ * h) =
                    Real.exp (d₂ * ((n + 1 : ℕ) : ℝ) * h) := by
                  rw [← Real.exp_add]; congr 1; push_cast; ring
                calc d₁ * Real.exp (d₂ * (n : ℝ) * h) * h ^ 2 * Real.exp (d₂ * h)
                    = d₁ * (Real.exp (d₂ * (n : ℝ) * h) * Real.exp (d₂ * h)) * h ^ 2 := by ring
                  _ = d₁ * Real.exp (d₂ * ((n + 1 : ℕ) : ℝ) * h) * h ^ 2 := by rw [hexp]
      set m : ℕ := n + 1
      have hall : ∀ k ≤ m, ‖e k‖ ≤ d₁ * Real.exp (d₂ * (k : ℝ) * h) * h ^ 2 := fun k hk' ↦ by
        rcases Nat.of_le_succ hk' with hkn | rfl
        · exact (ih' k hkn).1
        · exact he_succ
      have hcoord : ∀ j : Fin p,
          |(e (m + 1) - e m).ofLp j| ≤ (C₁ + A * d₁) * Real.exp (d₂ * (m : ℝ) * h) * h ^ 3 := by
        intro j
        set N_t := expAvg β m (fun k ↦ partial1 (E k) j (θ_tilde ((k : ℝ) * h)))
        set N_a := expAvg β m (fun k ↦ partial1 (E k) j (θ_alg k))
        set A_t := genAvg normR ρ m (fun k ↦ (partial1 (E k) j (θ_tilde ((k : ℝ) * h))) ^ 2) + ε_in
        set A_a := genAvg normR ρ m (fun k ↦ (partial1 (E k) j (θ_alg k)) ^ 2) + ε_in
        set D_t := Real.sqrt A_t + ε_out
        set D_a := Real.sqrt A_a + ε_out
        have hdecomp : (e (m + 1) - e m).ofLp j =
            ((θ_tilde (((m + 1 : ℕ) : ℝ) * h)).ofLp j - (θ_tilde ((m : ℝ) * h)).ofLp j +
              h * (N_t / D_t)) + h * (N_a * (D_a⁻¹ - D_t⁻¹) + (N_a - N_t) * D_t⁻¹) := by
          dsimp only [e, N_t, N_a, A_t, A_a, D_t, D_a]
          simp only [PiLp.sub_apply]
          rw [hstep m hmN j]
          simp only [div_eq_mul_inv]
          ring
        have hNa_le : |N_a| ≤ M₁ := by
          simpa [N_a, genAvg_true] using
            abs_genAvg_le true hβ m hM₁ (fun k _ ↦ hs.bound_partial1 k j (θ_alg k))
        have hDt_ge : R + ε_out ≤ D_t := by
          dsimp only [D_t]; linarith [Real.le_sqrt_of_sq_le (htraj_sq m hmN j)]
        have hDt_pos : 0 < D_t := hRε.trans_le hDt_ge
        have hc_nn : 0 ≤ d₂ * h := mul_nonneg hd₂_nn hh.le
        have hgrad_diff : ∀ k ≤ m,
            |partial1 (E k) j (θ_alg k) - partial1 (E k) j (θ_tilde ((k : ℝ) * h))| ≤
              (M₂ * Real.sqrt p * d₁ * h ^ 2) * Real.exp ((d₂ * h) * (k : ℝ)) := fun k hk' ↦ by
          have hlip := abs_partial1_sub_le (hs.contDiff k) hM₂ (hs.bound_partial2 k) j
            (θ_alg k) (θ_tilde ((k : ℝ) * h))
          rw [norm_sub_rev] at hlip
          calc |partial1 (E k) j (θ_alg k) - partial1 (E k) j (θ_tilde ((k : ℝ) * h))|
              ≤ M₂ * Real.sqrt p * ‖e k‖ := hlip
            _ ≤ M₂ * Real.sqrt p * (d₁ * Real.exp (d₂ * (k : ℝ) * h) * h ^ 2) :=
                mul_le_mul_of_nonneg_left (hall k hk') (by positivity)
            _ = (M₂ * Real.sqrt p * d₁ * h ^ 2) * Real.exp ((d₂ * h) * (k : ℝ)) := by
                rw [show d₂ * (k : ℝ) * h = d₂ * h * (k : ℝ) by ring]; ring
        have hN_diff : |N_a - N_t| ≤
            M₂ * Real.sqrt p * d₁ * Real.exp (d₂ * (m : ℝ) * h) * h ^ 2 := by
          have h1 := abs_genAvg_sub_le_genAvg true hβ m hgrad_diff
          rw [genAvg_true, genAvg_true, genAvg_const_mul_eq, genAvg_true] at h1
          have h2 := expAvg_exp_le_of_mem_Ico hβ hc_nn m
          calc |N_a - N_t| ≤ (M₂ * Real.sqrt p * d₁ * h ^ 2) *
                expAvg β m (fun k ↦ Real.exp ((d₂ * h) * (k : ℝ))) := h1
            _ ≤ (M₂ * Real.sqrt p * d₁ * h ^ 2) * Real.exp ((d₂ * h) * (m : ℝ)) :=
                mul_le_mul_of_nonneg_left h2 (by positivity)
            _ = M₂ * Real.sqrt p * d₁ * Real.exp (d₂ * (m : ℝ) * h) * h ^ 2 := by
                rw [show d₂ * h * (m : ℝ) = d₂ * (m : ℝ) * h by ring]; ring
        have hA_diff : |A_a - A_t| ≤
            2 * M₁ * M₂ * Real.sqrt p * d₁ * Real.exp (d₂ * (m : ℝ) * h) * h ^ 2 := by
          have hsub : A_a - A_t =
              genAvg normR ρ m (fun k ↦ (partial1 (E k) j (θ_alg k)) ^ 2) -
              genAvg normR ρ m (fun k ↦ (partial1 (E k) j (θ_tilde ((k : ℝ) * h))) ^ 2) := by
            dsimp only [A_a, A_t]; ring
          rw [hsub]
          have hsq_diff : ∀ k ≤ m,
              |(partial1 (E k) j (θ_alg k)) ^ 2 -
                (partial1 (E k) j (θ_tilde ((k : ℝ) * h))) ^ 2| ≤
                (2 * M₁ * M₂ * Real.sqrt p * d₁ * h ^ 2) * Real.exp ((d₂ * h) * (k : ℝ)) := by
            intro k hk'
            rw [show (partial1 (E k) j (θ_alg k)) ^ 2 -
                  (partial1 (E k) j (θ_tilde ((k : ℝ) * h))) ^ 2 =
                (partial1 (E k) j (θ_alg k) + partial1 (E k) j (θ_tilde ((k : ℝ) * h))) *
                (partial1 (E k) j (θ_alg k) - partial1 (E k) j (θ_tilde ((k : ℝ) * h))) by ring,
              abs_mul]
            have hsum : |partial1 (E k) j (θ_alg k) +
                partial1 (E k) j (θ_tilde ((k : ℝ) * h))| ≤ 2 * M₁ :=
              (abs_add_le _ _).trans ((add_le_add (hs.bound_partial1 k j _)
                (hs.bound_partial1 k j _)).trans (le_of_eq (by ring)))
            exact (mul_le_mul hsum (hgrad_diff k hk') (abs_nonneg _) (by positivity)).trans
              (le_of_eq (by ring))
          have h1 := abs_genAvg_sub_le_genAvg normR ⟨hρ.1.le, hρ.2⟩ m hsq_diff
          rw [genAvg_const_mul_eq] at h1
          have h2 := genAvg_exp_le normR hρ hc_nn m
          calc |genAvg normR ρ m (fun k ↦ (partial1 (E k) j (θ_alg k)) ^ 2) -
                genAvg normR ρ m (fun k ↦ (partial1 (E k) j (θ_tilde ((k : ℝ) * h))) ^ 2)|
              ≤ (2 * M₁ * M₂ * Real.sqrt p * d₁ * h ^ 2) *
                  genAvg normR ρ m (fun k ↦ Real.exp ((d₂ * h) * (k : ℝ))) := h1
            _ ≤ (2 * M₁ * M₂ * Real.sqrt p * d₁ * h ^ 2) * Real.exp ((d₂ * h) * (m : ℝ)) :=
                mul_le_mul_of_nonneg_left h2 (by positivity)
            _ = 2 * M₁ * M₂ * Real.sqrt p * d₁ * Real.exp (d₂ * (m : ℝ) * h) * h ^ 2 := by
                rw [show d₂ * h * (m : ℝ) = d₂ * (m : ℝ) * h by ring]; ring
        have hterm1 : |N_a * (D_a⁻¹ - D_t⁻¹)| ≤
            (M₂ * Real.sqrt p / (R + ε_out)) * (M₁ ^ 2 / (R * (R + ε_out))) *
              d₁ * Real.exp (d₂ * (m : ℝ) * h) * h ^ 2 := by
          have hinv := (inv_sqrt_add_diff_le hR hε_out (halg_sq m hmN j) (htraj_sq m hmN j)).trans
            (div_le_div_of_nonneg_right hA_diff (by positivity))
          rw [abs_mul]
          exact (mul_le_mul hNa_le hinv (abs_nonneg _) hM₁).trans
            (le_of_eq (by field_simp [hR.ne', hRε.ne']))
        have hterm2 : |(N_a - N_t) * D_t⁻¹| ≤
            (M₂ * Real.sqrt p / (R + ε_out)) * d₁ * Real.exp (d₂ * (m : ℝ) * h) * h ^ 2 := by
          rw [abs_mul, abs_inv, abs_of_pos hDt_pos]
          exact (mul_le_mul hN_diff (inv_anti₀ hRε hDt_ge) (inv_nonneg.mpr hDt_pos.le)
            (by positivity)).trans (le_of_eq (by field_simp [hRε.ne']))
        have hlip_sum : |h * (N_a * (D_a⁻¹ - D_t⁻¹) + (N_a - N_t) * D_t⁻¹)| ≤
            A * d₁ * Real.exp (d₂ * (m : ℝ) * h) * h ^ 3 := by
          rw [abs_mul, abs_of_pos hh]
          have hadd := (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
          exact (mul_le_mul_of_nonneg_left hadd hh.le).trans (le_of_eq (by dsimp only [A]; ring))
        have hexp1 : (1 : ℝ) ≤ Real.exp (d₂ * (m : ℝ) * h) :=
          Real.one_le_exp (by positivity)
        have hloc_m : |(θ_tilde (((m + 1 : ℕ) : ℝ) * h)).ofLp j - (θ_tilde ((m : ℝ) * h)).ofLp j +
            h * (N_t / D_t)| ≤ C₁ * Real.exp (d₂ * (m : ℝ) * h) * h ^ 3 := by
          calc _ ≤ C₁ * h ^ 3 := hlocal m hmN j
            _ = C₁ * 1 * h ^ 3 := by ring
            _ ≤ C₁ * Real.exp (d₂ * (m : ℝ) * h) * h ^ 3 := by gcongr
        rw [hdecomp]
        exact (abs_add_le _ _).trans ((add_le_add hloc_m hlip_sum).trans (le_of_eq (by ring)))
      have hnorm := norm_le_mul_sqrt_dim (by positivity) hcoord
      have hcoeff : (C₁ + A * d₁) * Real.sqrt p ≤ d₃ := by
        have hA_le : A * d₁ ≤ C₁ * (A * d₁) := le_mul_of_one_le_left (by positivity) hC₁
        have h1 : C₁ + A * d₁ ≤ C₁ * (1 + A * d₁) := by linarith
        calc (C₁ + A * d₁) * Real.sqrt p
            ≤ (C₁ * (1 + A * d₁)) * Real.sqrt p :=
              mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg p)
          _ = d₃ := by dsimp only [d₃]; rw [hd₂_eq]; ring
      refine ⟨he_succ, ?_⟩
      calc ‖e (m + 1) - e m‖
          ≤ (C₁ + A * d₁) * Real.exp (d₂ * (m : ℝ) * h) * h ^ 3 * Real.sqrt p := hnorm
        _ = ((C₁ + A * d₁) * Real.sqrt p) * (Real.exp (d₂ * (m : ℝ) * h) * h ^ 3) := by ring
        _ ≤ d₃ * (Real.exp (d₂ * (m : ℝ) * h) * h ^ 3) :=
            mul_le_mul_of_nonneg_right hcoeff (by positivity)
        _ = d₃ * Real.exp (d₂ * (m : ℝ) * h) * h ^ 3 := by ring

/-! ### 2. Global Error Theorems for All Four Algorithms and Main Theorem -/

/-- Global $O(h^2)$ backward error bound for RMSProp with $\varepsilon$ outside the square root
over the finite horizon $0 \le n \le \lfloor T/h \rfloor$ (`th:global-error-bound`,
`sa.tex:157-172`). -/
theorem rmsprop_outside_global_error_bound {p : ℕ} (hp : 0 < p) {E : ℕ → ParamSpace p → ℝ}
    {ρ ε T h M₁ M₂ M₃ M₄ R : ℝ} {θ₀ : ParamSpace p} {θ_tilde : ℝ → ParamSpace p}
    (hAss : RMSPropOutsideAssumptions E ρ ε T h M₁ M₂ M₃ M₄ R θ_tilde)
    (hODE : IsRMSPropOutsideODESolutionOn E ρ ε h (Nat.floor (T / h)) θ₀ θ_tilde)
    (halg : ∀ n ≤ Nat.floor (T / h), ∀ (j : Fin p),
      R ^ 2 ≤ rawExpAvg ρ n
        (fun k ↦ (partial1 (E k) j (rmspropOutsideParam E ρ ε h θ₀ k)) ^ 2)) :
    let d₁ := constLocalError p M₁ M₂ M₃ M₄ R ε 0 ρ T
    let d₂ := (1 + (M₂ * Real.sqrt p / (R + ε)) * (M₁ ^ 2 / (R * (R + ε)) + 1) * d₁) *
      Real.sqrt p
    let d₃ := d₁ * d₂
    0 < d₁ ∧ 0 < d₂ ∧ 0 < d₃ ∧ ∀ n ≤ Nat.floor (T / h),
      ‖θ_tilde ((n : ℝ) * h) - rmspropOutsideParam E ρ ε h θ₀ n‖ ≤
        d₁ * Real.exp (d₂ * (n : ℝ) * h) * h ^ 2 ∧
      ‖(θ_tilde (((n + 1 : ℕ) : ℝ) * h) - rmspropOutsideParam E ρ ε h θ₀ (n + 1)) -
        (θ_tilde ((n : ℝ) * h) - rmspropOutsideParam E ρ ε h θ₀ n)‖ ≤
        d₃ * Real.exp (d₂ * (n : ℝ) * h) * h ^ 3 := by
  intro d₁ d₂ d₃
  have hd₁ : 0 < d₁ := constLocalError_pos p M₁ M₂ M₃ M₄ R ε 0 ρ T
  have hd₂ : 0 < d₂ := globalConstD2_pos hp M₁ hAss.smooth.m2_pos.le hAss.hR hAss.hε.le hd₁.le
  refine ⟨hd₁, hd₂, mul_pos hd₁ hd₂, ?_⟩
  exact gen_global_error_bound (normR := false) (β := 0) (ε_in := 0) (ε_out := ε)
    (Nat.floor (T / h)) hAss.smooth ⟨le_rfl, zero_lt_one⟩ hAss.hρ hAss.hε.le hAss.hR hAss.hh.1
    (one_le_constLocalError p M₁ M₂ M₃ M₄ R ε 0 ρ T)
    (rmspropOutsideParam E ρ ε h θ₀) θ_tilde
    (hODE.init.trans (rmspropOutsideParam_zero E ρ ε h θ₀).symm)
    (fun n _ j ↦ by
      rw [rmspropOutsideParam_succ_apply, genAvg_false, expAvg_zero, add_zero]; ring)
    (fun n hn j ↦ by simpa [genAvg_false, add_zero] using hAss.traj_sq_lower n hn j)
    (fun n hn j ↦ by simpa [genAvg_false, add_zero] using halg n hn j)
    (fun n hn j ↦ by
      simpa [genAvg_false, expAvg_zero, add_zero] using
        rmsprop_outside_local_error_bound hAss hODE n hn j)

/-- Global $O(h^2)$ backward error bound for RMSProp with $\varepsilon$ inside the square root
(`th:mod-rmsprop-global-error-bound`, `sa.tex:307-318`). -/
theorem rmsprop_inside_global_error_bound {p : ℕ} (hp : 0 < p) {E : ℕ → ParamSpace p → ℝ}
    {ρ ε T h M₁ M₂ M₃ M₄ : ℝ} {θ₀ : ParamSpace p} {θ_tilde : ℝ → ParamSpace p}
    (hAss : RMSPropInsideAssumptions E ρ ε T h M₁ M₂ M₃ M₄)
    (hODE : IsRMSPropInsideODESolution E ρ ε h θ₀ θ_tilde) :
    let d₁ := constLocalError p M₁ M₂ M₃ M₄ (Real.sqrt ε) 0 0 ρ T
    let d₂ := (1 + (M₂ * Real.sqrt p / Real.sqrt ε) * (M₁ ^ 2 / ε + 1) * d₁) * Real.sqrt p
    let d₃ := d₁ * d₂
    0 < d₁ ∧ 0 < d₂ ∧ 0 < d₃ ∧ ∀ n : ℕ,
      ‖θ_tilde ((n : ℝ) * h) - rmspropInsideParam E ρ ε h θ₀ n‖ ≤
        d₁ * Real.exp (d₂ * (n : ℝ) * h) * h ^ 2 ∧
      ‖(θ_tilde (((n + 1 : ℕ) : ℝ) * h) - rmspropInsideParam E ρ ε h θ₀ (n + 1)) -
        (θ_tilde ((n : ℝ) * h) - rmspropInsideParam E ρ ε h θ₀ n)‖ ≤
        d₃ * Real.exp (d₂ * (n : ℝ) * h) * h ^ 3 := by
  intro d₁ d₂ d₃
  have hd₁ : 0 < d₁ := constLocalError_pos p M₁ M₂ M₃ M₄ (Real.sqrt ε) 0 0 ρ T
  have hd₂_eq : globalConstD2 p M₁ M₂ (Real.sqrt ε) 0 d₁ = d₂ :=
    globalConstD2_inside_eq p M₁ M₂ hAss.hε d₁
  have hd₂ : 0 < d₂ := hd₂_eq ▸ globalConstD2_pos hp M₁ hAss.smooth.m2_pos.le
    (Real.sqrt_pos.mpr hAss.hε) le_rfl hd₁.le
  refine ⟨hd₁, hd₂, mul_pos hd₁ hd₂, fun n ↦ ?_⟩
  have hgen := gen_global_error_bound (normR := false) (β := 0) (ε_in := ε) (ε_out := 0)
    (R := Real.sqrt ε) n hAss.smooth ⟨le_rfl, zero_lt_one⟩ hAss.hρ le_rfl
    (Real.sqrt_pos.mpr hAss.hε) hAss.hh.1
    (one_le_constLocalError p M₁ M₂ M₃ M₄ (Real.sqrt ε) 0 0 ρ T)
    (rmspropInsideParam E ρ ε h θ₀) θ_tilde
    (hODE.init.trans (rmspropInsideParam_zero E ρ ε h θ₀).symm)
    (fun m _ j ↦ by
      rw [rmspropInsideParam_succ_apply, genAvg_false, expAvg_zero, add_zero]; ring)
    (fun m _ j ↦ by simpa [genAvg_false] using hAss.traj_sq_lower θ_tilde m j)
    (fun m _ j ↦ by
      rw [genAvg_false, Real.sq_sqrt hAss.hε.le]
      exact le_add_of_nonneg_left (rawExpAvg_sq_nonneg hAss.hρ m _))
    (fun m _ j ↦ by
      simpa [genAvg_false, expAvg_zero, add_zero] using
        rmsprop_inside_local_error_bound hAss hODE m j) n le_rfl
  dsimp only [d₁, d₃] at hd₂_eq ⊢
  rw [← hd₂_eq]
  exact hgen

/-- Global $O(h^2)$ backward error bound for Adam with $\varepsilon$ outside the square root over
the finite horizon $0 \le n \le \lfloor T/h \rfloor$ (`th:adam-global-error-bound`,
`sa.tex:402-417`). -/
theorem adam_outside_global_error_bound {p : ℕ} (hp : 0 < p) {E : ℕ → ParamSpace p → ℝ}
    {β ρ ε T h M₁ M₂ M₃ M₄ R : ℝ} {θ₀ : ParamSpace p} {θ_tilde : ℝ → ParamSpace p}
    (hAss : AdamOutsideAssumptions E β ρ ε T h M₁ M₂ M₃ M₄ R θ_tilde)
    (hODE : IsAdamOutsideODESolutionOn E β ρ ε h (Nat.floor (T / h)) θ₀ θ_tilde)
    (halg : ∀ n ≤ Nat.floor (T / h), ∀ (j : Fin p),
      R ^ 2 ≤ expAvg ρ n
        (fun k ↦ (partial1 (E k) j (adamOutsideParam E β ρ ε h θ₀ k)) ^ 2)) :
    let d₁ := constLocalError p M₁ M₂ M₃ M₄ R ε β ρ T
    let d₂ := (1 + (M₂ * Real.sqrt p / (R + ε)) * (M₁ ^ 2 / (R * (R + ε)) + 1) * d₁) *
      Real.sqrt p
    let d₃ := d₁ * d₂
    0 < d₁ ∧ 0 < d₂ ∧ 0 < d₃ ∧ ∀ n ≤ Nat.floor (T / h),
      ‖θ_tilde ((n : ℝ) * h) - adamOutsideParam E β ρ ε h θ₀ n‖ ≤
        d₁ * Real.exp (d₂ * (n : ℝ) * h) * h ^ 2 ∧
      ‖(θ_tilde (((n + 1 : ℕ) : ℝ) * h) - adamOutsideParam E β ρ ε h θ₀ (n + 1)) -
        (θ_tilde ((n : ℝ) * h) - adamOutsideParam E β ρ ε h θ₀ n)‖ ≤
        d₃ * Real.exp (d₂ * (n : ℝ) * h) * h ^ 3 := by
  intro d₁ d₂ d₃
  have hd₁ : 0 < d₁ := constLocalError_pos p M₁ M₂ M₃ M₄ R ε β ρ T
  have hd₂ : 0 < d₂ := globalConstD2_pos hp M₁ hAss.smooth.m2_pos.le hAss.hR hAss.hε.le hd₁.le
  refine ⟨hd₁, hd₂, mul_pos hd₁ hd₂, ?_⟩
  exact gen_global_error_bound (normR := true) (β := β) (ε_in := 0) (ε_out := ε)
    (Nat.floor (T / h)) hAss.smooth ⟨hAss.hβ.1.le, hAss.hβ.2⟩ hAss.hρ hAss.hε.le hAss.hR hAss.hh.1
    (one_le_constLocalError p M₁ M₂ M₃ M₄ R ε β ρ T)
    (adamOutsideParam E β ρ ε h θ₀) θ_tilde
    (hODE.init.trans (adamOutsideParam_zero E β ρ ε h θ₀).symm)
    (fun n _ j ↦ by rw [adamOutsideParam_succ_apply, genAvg_true, add_zero])
    (fun n hn j ↦ by simpa [genAvg_true, add_zero] using hAss.traj_sq_lower n hn j)
    (fun n hn j ↦ by simpa [genAvg_true, add_zero] using halg n hn j)
    (fun n hn j ↦ by
      simpa [genAvg_true, add_zero] using adam_outside_local_error_bound hAss hODE n hn j)

/-- Global $O(h^2)$ backward error bound for Adam with $\varepsilon$ inside the square root
(`th:mod-adam-inside-global-error-bound`, `sa.tex:558-568`). -/
theorem adam_inside_global_error_bound {p : ℕ} (hp : 0 < p) {E : ℕ → ParamSpace p → ℝ}
    {β ρ ε T h M₁ M₂ M₃ M₄ : ℝ} {θ₀ : ParamSpace p} {θ_tilde : ℝ → ParamSpace p}
    (hAss : AdamInsideAssumptions E β ρ ε T h M₁ M₂ M₃ M₄)
    (hODE : IsAdamInsideODESolution E β ρ ε h θ₀ θ_tilde) :
    let d₁ := constLocalError p M₁ M₂ M₃ M₄ (Real.sqrt ε) 0 β ρ T
    let d₂ := (1 + (M₂ * Real.sqrt p / Real.sqrt ε) * (M₁ ^ 2 / ε + 1) * d₁) * Real.sqrt p
    let d₃ := d₁ * d₂
    0 < d₁ ∧ 0 < d₂ ∧ 0 < d₃ ∧ ∀ n : ℕ,
      ‖θ_tilde ((n : ℝ) * h) - adamInsideParam E β ρ ε h θ₀ n‖ ≤
        d₁ * Real.exp (d₂ * (n : ℝ) * h) * h ^ 2 ∧
      ‖(θ_tilde (((n + 1 : ℕ) : ℝ) * h) - adamInsideParam E β ρ ε h θ₀ (n + 1)) -
        (θ_tilde ((n : ℝ) * h) - adamInsideParam E β ρ ε h θ₀ n)‖ ≤
        d₃ * Real.exp (d₂ * (n : ℝ) * h) * h ^ 3 := by
  intro d₁ d₂ d₃
  have hd₁ : 0 < d₁ := constLocalError_pos p M₁ M₂ M₃ M₄ (Real.sqrt ε) 0 β ρ T
  have hd₂_eq : globalConstD2 p M₁ M₂ (Real.sqrt ε) 0 d₁ = d₂ :=
    globalConstD2_inside_eq p M₁ M₂ hAss.hε d₁
  have hd₂ : 0 < d₂ := hd₂_eq ▸ globalConstD2_pos hp M₁ hAss.smooth.m2_pos.le
    (Real.sqrt_pos.mpr hAss.hε) le_rfl hd₁.le
  refine ⟨hd₁, hd₂, mul_pos hd₁ hd₂, fun n ↦ ?_⟩
  have hgen := gen_global_error_bound (normR := true) (β := β) (ε_in := ε) (ε_out := 0)
    (R := Real.sqrt ε) n hAss.smooth ⟨hAss.hβ.1.le, hAss.hβ.2⟩ hAss.hρ le_rfl
    (Real.sqrt_pos.mpr hAss.hε) hAss.hh.1
    (one_le_constLocalError p M₁ M₂ M₃ M₄ (Real.sqrt ε) 0 β ρ T)
    (adamInsideParam E β ρ ε h θ₀) θ_tilde
    (hODE.init.trans (adamInsideParam_zero E β ρ ε h θ₀).symm)
    (fun m _ j ↦ by rw [adamInsideParam_succ_apply, genAvg_true, add_zero])
    (fun m _ j ↦ by simpa [genAvg_true] using hAss.traj_sq_lower θ_tilde m j)
    (fun m _ j ↦ by
      rw [genAvg_true, Real.sq_sqrt hAss.hε.le]
      exact le_add_of_nonneg_left (expAvg_sq_nonneg hAss.hρ m _))
    (fun m _ j ↦ by
      simpa [genAvg_true, add_zero] using adam_inside_local_error_bound hAss hODE m j) n le_rfl
  dsimp only [d₁, d₃] at hd₂_eq ⊢
  rw [← hd₂_eq]
  exact hgen

/-- Main backward error analysis theorem for modified Adam with $\varepsilon$ inside the square
root (`th:backward-error-analysis-modified-adam`, `main.tex:209-227`): there exists a step-size
independent constant $C > 0$ such that for all $h \in (0, T)$, every piecewise modified ODE
solution $\tilde{\theta}$, and every $0 \le n \le \lfloor T / h \rfloor$,
$\|\tilde{\theta}(n h) - \theta^{(n)}\| \le C h^2$. -/
theorem backward_error_analysis_modified_adam {p : ℕ} {E : ℕ → ParamSpace p → ℝ}
    {M β ρ ε T : ℝ} {θ₀ : ParamSpace p}
    (hSmooth : HasUniformSmoothnessBound E M)
    (hβ : β ∈ Ioo (0 : ℝ) 1) (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hε : 0 < ε) (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ h ∈ Ioo (0 : ℝ) T, ∀ θ_tilde : ℝ → ParamSpace p,
      IsAdamInsideODESolution E β ρ ε h θ₀ θ_tilde →
      ∀ n : ℕ, n ≤ Nat.floor (T / h) →
        ‖θ_tilde ((n : ℝ) * h) - adamInsideParam E β ρ ε h θ₀ n‖ ≤ C * h ^ 2 := by
  have hs := hSmooth.toHasBoundedFourDerivatives
  set d₁ : ℝ := constLocalError p M M M M (Real.sqrt ε) 0 β ρ T
  set d₂ : ℝ := globalConstD2 p M M (Real.sqrt ε) 0 d₁
  have hd₁_pos : 0 < d₁ := constLocalError_pos p M M M M (Real.sqrt ε) 0 β ρ T
  have hd₂_nn : 0 ≤ d₂ := globalConstD2_nonneg p M hs.m2_pos.le
    (Real.sqrt_pos.mpr hε) le_rfl hd₁_pos.le
  refine ⟨d₁ * Real.exp (d₂ * T), mul_pos hd₁_pos (Real.exp_pos _), fun h hh θ_tilde hODE n hn ↦ ?_⟩
  have hAss : AdamInsideAssumptions E β ρ ε T h M M M M :=
    ⟨hβ, hρ, hε, hT, ⟨hh.1, hh.2.le⟩, hs⟩
  have hgen := (gen_global_error_bound (normR := true) (β := β) (ε_in := ε) (ε_out := 0)
    (R := Real.sqrt ε) n hs ⟨hβ.1.le, hβ.2⟩ hρ le_rfl (Real.sqrt_pos.mpr hε) hh.1
    (one_le_constLocalError p M M M M (Real.sqrt ε) 0 β ρ T)
    (adamInsideParam E β ρ ε h θ₀) θ_tilde
    (hODE.init.trans (adamInsideParam_zero E β ρ ε h θ₀).symm)
    (fun m _ j ↦ by rw [adamInsideParam_succ_apply, genAvg_true, add_zero])
    (fun m _ j ↦ by simpa [genAvg_true] using hAss.traj_sq_lower θ_tilde m j)
    (fun m _ j ↦ by
      rw [genAvg_true, Real.sq_sqrt hε.le]
      exact le_add_of_nonneg_left (expAvg_sq_nonneg hρ m _))
    (fun m _ j ↦ by
      simpa [genAvg_true, add_zero] using adam_inside_local_error_bound hAss hODE m j) n le_rfl).1
  have hnh : (n : ℝ) * h ≤ T := by
    have hfl : (n : ℝ) ≤ T / h :=
      (Nat.cast_le.mpr hn).trans (Nat.floor_le (div_nonneg hT.le hh.1.le))
    exact (mul_le_mul_of_nonneg_right hfl hh.1.le).trans_eq (div_mul_cancel₀ T hh.1.ne')
  have hexp : Real.exp (d₂ * (n : ℝ) * h) ≤ Real.exp (d₂ * T) :=
    Real.exp_le_exp.mpr (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hnh hd₂_nn)
  exact hgen.trans (by
    calc d₁ * Real.exp (d₂ * (n : ℝ) * h) * h ^ 2
        ≤ d₁ * Real.exp (d₂ * T) * h ^ 2 := by gcongr)

/-! ### 3. Piecewise Modified ODE Existence via Picard–Lindelöf -/

private lemma contDiffOn_genAvg {p : ℕ} (normR : Bool) (γ : ℝ) (n : ℕ)
    {s : Set (ParamSpace p)} {f : ℕ → ParamSpace p → ℝ}
    (hf : ∀ k ≤ n, ContDiffOn ℝ (1 : ℕ) (f k) s) :
    ContDiffOn ℝ (1 : ℕ) (fun θ ↦ genAvg normR γ n (fun k ↦ f k θ)) s := by
  rw [show (fun θ ↦ genAvg normR γ n (fun k ↦ f k θ)) =
      fun θ ↦ ∑ k ∈ Finset.range (n + 1), avgWeight normR γ n k * f k θ from
    funext fun θ ↦ genAvg_eq_sum normR γ n (fun k ↦ f k θ)]
  exact ContDiffOn.sum fun k hk ↦
    contDiffOn_const.mul (hf k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))

private lemma contDiffOn_genR {p : ℕ} {E : ℕ → ParamSpace p → ℝ} {normR : Bool}
    {ρ ε_in M₁ M₂ M₃ M₄ R : ℝ} {s : Set (ParamSpace p)}
    (hs : HasBoundedFourDerivatives E M₁ M₂ M₃ M₄) (hR : 0 < R) (l : ℕ) (i : Fin p)
    (hr : ∀ θ ∈ s, R ≤ genR E normR ρ ε_in l i θ) :
    ContDiffOn ℝ (1 : ℕ) (genR E normR ρ ε_in l i) s := by
  rw [show genR E normR ρ ε_in l i =
      fun θ ↦ Real.sqrt (genAvg normR ρ l (fun k ↦ (partial1 (E k) i θ) ^ 2) + ε_in) from
    funext fun θ ↦ genR_def E normR ρ ε_in l i θ]
  refine (contDiffOn_genAvg normR ρ l (fun k _ ↦
    (((contDiff_partial1 (hs.contDiff k) i).of_le (by norm_cast)).pow 2).contDiffOn) |>.add
    contDiffOn_const).sqrt fun θ hθ ↦ ?_
  have hpos : 0 < Real.sqrt (genAvg normR ρ l (fun k ↦ (partial1 (E k) i θ) ^ 2) + ε_in) := by
    rw [← genR_def]; exact hR.trans_le (hr θ hθ)
  exact (Real.sqrt_pos.mp hpos).ne'

private lemma contDiffOn_genM {p : ℕ} {E : ℕ → ParamSpace p → ℝ} {β M₁ M₂ M₃ M₄ : ℝ}
    {s : Set (ParamSpace p)} (hs : HasBoundedFourDerivatives E M₁ M₂ M₃ M₄) (l : ℕ) (i : Fin p) :
    ContDiffOn ℝ (1 : ℕ) (genM E β l i) s := by
  rw [show genM E β l i = fun θ ↦ genAvg true β l (fun k ↦ partial1 (E k) i θ) from
    funext fun θ ↦ by rw [genM_def, genAvg_true]]
  exact contDiffOn_genAvg true β l fun k _ ↦
    ((contDiff_partial1 (hs.contDiff k) i).of_le (by norm_cast)).contDiffOn

private lemma contDiffOn_genMainQuot {p : ℕ} {E : ℕ → ParamSpace p → ℝ} {normR : Bool}
    {β ρ ε_in ε_out M₁ M₂ M₃ M₄ R : ℝ} {s : Set (ParamSpace p)}
    (hs : HasBoundedFourDerivatives E M₁ M₂ M₃ M₄) (hε_out : 0 ≤ ε_out) (hR : 0 < R)
    (l : ℕ) (i : Fin p) (hr : ∀ θ ∈ s, R ≤ genR E normR ρ ε_in l i θ) :
    ContDiffOn ℝ (1 : ℕ) (fun θ ↦ genM E β l i θ / (genR E normR ρ ε_in l i θ + ε_out)) s :=
  (contDiffOn_genM hs l i).div ((contDiffOn_genR hs hR l i hr).add contDiffOn_const) fun θ hθ ↦
    (by linarith [hr θ hθ] : (0 : ℝ) < genR E normR ρ ε_in l i θ + ε_out).ne'

/-- Smoothness ($C^1$) of the unified modified ODE vector field `genODEVec` on a domain
$s \subseteq \mathbb{R}^p$ where $R_i^{(l)}(\theta) \ge R$ for all $l \le n$. -/
theorem contDiffOn_genODEVec {p : ℕ} {E : ℕ → ParamSpace p → ℝ} {normR : Bool}
    {β ρ ε_in ε_out M₁ M₂ M₃ M₄ R : ℝ} {s : Set (ParamSpace p)}
    (hs : HasBoundedFourDerivatives E M₁ M₂ M₃ M₄)
    (hε_out : 0 ≤ ε_out) (hR : 0 < R) (h : ℝ) (n : ℕ)
    (hr : ∀ l ≤ n, ∀ i : Fin p, ∀ θ ∈ s, R ≤ genR E normR ρ ε_in l i θ) :
    ContDiffOn ℝ (1 : ℕ) (genODEVec E normR β ρ ε_in ε_out h n) s := by
  have hq : ∀ l ≤ n, ∀ i : Fin p, ContDiffOn ℝ (1 : ℕ)
      (fun θ ↦ genM E β l i θ / (genR E normR ρ ε_in l i θ + ε_out)) s :=
    fun l hl i ↦ contDiffOn_genMainQuot hs hε_out hR l i (hr l hl i)
  have hp1 : ∀ k (j : Fin p), ContDiffOn ℝ (1 : ℕ) (partial1 (E k) j) s := fun k j ↦
    ((contDiff_partial1 (hs.contDiff k) j).of_le (by norm_cast)).contDiffOn
  have hp2 : ∀ k (i j : Fin p), ContDiffOn ℝ (1 : ℕ) (partial2 (E k) i j) s := fun k i j ↦
    ((contDiff_partial2 (hs.contDiff k) i j).of_le (by norm_cast)).contDiffOn
  have hP : ∀ j : Fin p, ContDiffOn ℝ (1 : ℕ) (genP E normR β ρ ε_in ε_out n j) s := fun j ↦ by
    rw [show genP E normR β ρ ε_in ε_out n j = fun θ ↦
        genAvg normR ρ n (fun k ↦ partial1 (E k) j θ * ∑ i : Fin p, partial2 (E k) i j θ *
          ∑ l ∈ Finset.Ico k n, genM E β l i θ / (genR E normR ρ ε_in l i θ + ε_out)) from
      funext fun θ ↦ genP_def E normR β ρ ε_in ε_out n j θ]
    exact contDiffOn_genAvg normR ρ n fun k _ ↦ (hp1 k j).mul (ContDiffOn.sum fun i _ ↦
      (hp2 k i j).mul (ContDiffOn.sum fun l hl ↦ hq l (Finset.mem_Ico.mp hl).2.le i))
  have hPBar : ∀ j : Fin p, ContDiffOn ℝ (1 : ℕ) (genPBar E normR β ρ ε_in ε_out n j) s :=
    fun j ↦ by
      rw [show genPBar E normR β ρ ε_in ε_out n j = fun θ ↦
          genAvg normR ρ n (fun k ↦ partial1 (E k) j θ * ∑ i : Fin p, partial2 (E k) i j θ *
            (genM E β n i θ / (genR E normR ρ ε_in n i θ + ε_out))) from
        funext fun θ ↦ genPBar_def E normR β ρ ε_in ε_out n j θ]
      exact contDiffOn_genAvg normR ρ n fun k _ ↦ (hp1 k j).mul (ContDiffOn.sum fun i _ ↦
        (hp2 k i j).mul (hq n le_rfl i))
  have hL : ∀ j : Fin p, ContDiffOn ℝ (1 : ℕ) (genL E normR β ρ ε_in ε_out n j) s := fun j ↦ by
    rw [show genL E normR β ρ ε_in ε_out n j = fun θ ↦
        genAvg true β n (fun k ↦ ∑ i : Fin p, partial2 (E k) i j θ *
          ∑ l ∈ Finset.Ico k n, genM E β l i θ / (genR E normR ρ ε_in l i θ + ε_out)) from
      funext fun θ ↦ by rw [genL_def, genAvg_true]]
    exact contDiffOn_genAvg true β n fun k _ ↦ ContDiffOn.sum fun i _ ↦
      (hp2 k i j).mul (ContDiffOn.sum fun l hl ↦ hq l (Finset.mem_Ico.mp hl).2.le i)
  have hLBar : ∀ j : Fin p, ContDiffOn ℝ (1 : ℕ) (genLBar E normR β ρ ε_in ε_out n j) s :=
    fun j ↦ by
      rw [show genLBar E normR β ρ ε_in ε_out n j = fun θ ↦
          genAvg true β n (fun k ↦ ∑ i : Fin p, partial2 (E k) i j θ *
            (genM E β n i θ / (genR E normR ρ ε_in n i θ + ε_out))) from
        funext fun θ ↦ by rw [genLBar_def, genAvg_true]]
      exact contDiffOn_genAvg true β n fun k _ ↦ ContDiffOn.sum fun i _ ↦
        (hp2 k i j).mul (hq n le_rfl i)
  have hcoord : ContDiffOn ℝ (1 : ℕ)
      (fun θ (j : Fin p) ↦ (genODEVec E normR β ρ ε_in ε_out h n θ).ofLp j) s := by
    refine contDiffOn_pi.mpr fun j ↦ ?_
    rw [show (fun θ ↦ (genODEVec E normR β ρ ε_in ε_out h n θ).ofLp j) = fun θ ↦
        -genM E β n j θ / (genR E normR ρ ε_in n j θ + ε_out) +
          h * ((genM E β n j θ *
                  (2 * genP E normR β ρ ε_in ε_out n j θ +
                    genPBar E normR β ρ ε_in ε_out n j θ)) /
                (2 * (genR E normR ρ ε_in n j θ + ε_out) ^ 2 * genR E normR ρ ε_in n j θ) -
              (2 * genL E normR β ρ ε_in ε_out n j θ +
                genLBar E normR β ρ ε_in ε_out n j θ) /
                (2 * (genR E normR ρ ε_in n j θ + ε_out))) from
      funext fun θ ↦ genODEVec_ofLp_apply E normR β ρ ε_in ε_out h n θ j]
    have hM := contDiffOn_genM (β := β) (s := s) hs n j
    have hRj := contDiffOn_genR hs hR n j (hr n le_rfl j)
    have hRε := hRj.add (contDiffOn_const (c := ε_out))
    have hRpos : ∀ θ ∈ s, 0 < genR E normR ρ ε_in n j θ :=
      fun θ hθ ↦ hR.trans_le (hr n le_rfl j θ hθ)
    have hRεpos : ∀ θ ∈ s, 0 < genR E normR ρ ε_in n j θ + ε_out :=
      fun θ hθ ↦ by linarith [hRpos θ hθ]
    have h1 := hM.neg.div hRε (fun θ hθ ↦ (hRεpos θ hθ).ne')
    have h2 := (hM.mul (((contDiffOn_const (c := (2 : ℝ))).mul (hP j)).add (hPBar j))).div
      (((contDiffOn_const (c := (2 : ℝ))).mul (hRε.pow 2)).mul hRj)
      (fun θ hθ ↦
        mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 (hRεpos θ hθ).ne')) (hRpos θ hθ).ne')
    have h3 := (((contDiffOn_const (c := (2 : ℝ))).mul (hL j)).add (hLBar j)).div
      ((contDiffOn_const (c := (2 : ℝ))).mul hRε)
      (fun θ hθ ↦ mul_ne_zero two_ne_zero (hRεpos θ hθ).ne')
    exact h1.add ((contDiffOn_const (c := h)).mul (h2.sub h3))
  rw [show genODEVec E normR β ρ ε_in ε_out h n =
      fun θ ↦ (EuclideanSpace.equiv (Fin p) ℝ).symm
        (fun j ↦ (genODEVec E normR β ρ ε_in ε_out h n θ).ofLp j) from
    funext fun θ ↦ by ext j; rfl]
  exact (EuclideanSpace.equiv (Fin p) ℝ).symm.contDiff.comp_contDiffOn hcoord

/-- Smoothness ($C^1$) of the unified modified ODE vector field `genODEVec` on $\mathbb{R}^p$. -/
theorem contDiff_genODEVec {p : ℕ} {E : ℕ → ParamSpace p → ℝ} {normR : Bool}
    {β ρ ε_in ε_out M₁ M₂ M₃ M₄ R : ℝ}
    (hs : HasBoundedFourDerivatives E M₁ M₂ M₃ M₄)
    (hε_out : 0 ≤ ε_out) (hR : 0 < R)
    (hr : ∀ l i θ, R ≤ genR E normR ρ ε_in l i θ) (h : ℝ) (n : ℕ) :
    ContDiff ℝ (1 : ℕ) (genODEVec E normR β ρ ε_in ε_out h n) :=
  contDiffOn_univ.mp (contDiffOn_genODEVec hs hε_out hR h n (fun l _ i θ _ ↦ hr l i θ))

private lemma exists_step_ode_sol_ball {p : ℕ} {v : ParamSpace p → ParamSpace p}
    {θ₀ x₀ : ParamSpace p} {r_ball r_open L a b : ℝ}
    (hv : ContDiffOn ℝ (1 : ℕ) v (Metric.ball θ₀ r_open)) (hr_lt : r_ball < r_open)
    (hL : 0 ≤ L) (hb : ∀ θ ∈ Metric.closedBall θ₀ r_ball, ‖v θ‖ ≤ L) (hab : a < b)
    (hx₀ : ‖x₀ - θ₀‖ + L * (b - a) ≤ r_ball) :
    ∃ α : ℝ → ParamSpace p, α a = x₀ ∧
      (∀ t ∈ Icc a b, α t ∈ Metric.closedBall x₀ (L * (b - a))) ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt α (v (α t)) (Icc a b) t := by
  let L_nn : ℝ≥0 := ⟨L, hL⟩
  let rad_nn : ℝ≥0 := ⟨L * (b - a), by nlinarith⟩
  let s : Set (ParamSpace p) := Metric.closedBall x₀ (rad_nn : ℝ)
  have hs_sub_ball : s ⊆ Metric.closedBall θ₀ r_ball := fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hx ⊢
    change ‖x - x₀‖ ≤ L * (b - a) at hx
    calc ‖x - θ₀‖ = ‖(x - x₀) + (x₀ - θ₀)‖ := by abel_nf
      _ ≤ ‖x - x₀‖ + ‖x₀ - θ₀‖ := norm_add_le _ _
      _ ≤ L * (b - a) + ‖x₀ - θ₀‖ := by linarith
      _ ≤ r_ball := by linarith
  have hs_sub_open : s ⊆ Metric.ball θ₀ r_open :=
    hs_sub_ball.trans (Metric.closedBall_subset_ball hr_lt)
  have hf_cont : ContinuousOn (fun x ↦ ‖fderiv ℝ v x‖₊) s :=
    ((hv.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by norm_cast)).mono hs_sub_open).nnNorm
  obtain ⟨x_max, _, hx_max⟩ :=
    (isCompact_closedBall x₀ (rad_nn : ℝ)).exists_isMaxOn
      ⟨x₀, Metric.mem_closedBall_self rad_nn.coe_nonneg⟩ hf_cont
  let K : ℝ≥0 := ‖fderiv ℝ v x_max‖₊
  have hlip : LipschitzOnWith K v s :=
    (convex_closedBall x₀ (rad_nn : ℝ)).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun x hx ↦ (hv.differentiableOn (by norm_cast)).differentiableAt
        (Metric.isOpen_ball.mem_nhds (hs_sub_open hx)))
      (fun x hx ↦ hx_max hx)
  have hpl : IsPicardLindelof (fun _ ↦ v) (tmin := a) (tmax := b)
      ⟨a, left_mem_Icc.mpr hab.le⟩ x₀ rad_nn 0 L_nn K :=
    IsPicardLindelof.of_time_independent (fun x hx ↦ hb x (hs_sub_ball hx)) hlip (by
      rw [max_eq_left (by linarith)]
      change L * (b - a) ≤ L * (b - a) - 0; linarith)
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hpl (Metric.mem_closedBall_self le_rfl)
  refine ⟨α.compProj,
    by rw [ODE.FunSpace.compProj_of_mem (left_mem_Icc.mpr hab.le), ← hα, ODE.FunSpace.next_apply₀],
    fun _ _ ↦ α.compProj_mem_closedBall hpl.mul_max_le, fun t ht ↦ ?_⟩
  apply (ODE.hasDerivWithinAt_picard_Icc (left_mem_Icc.mpr hab.le) hpl.continuousOn_uncurry
    α.continuous_compProj.continuousOn (fun _ _ ↦ α.compProj_mem_closedBall hpl.mul_max_le)
    x₀ ht).congr_of_mem _ ht
  intro t' ht'
  nth_rw 1 [← hα]
  rw [ODE.FunSpace.compProj_of_mem ht', ODE.FunSpace.next_apply]

private lemma glue_step_solutions {p : ℕ} {h : ℝ} (hh : 0 < h) (θ₀ : ParamSpace p)
    (stepSol : ℕ → ParamSpace p → ℝ → ParamSpace p)
    (hstep_init : ∀ n x, stepSol n x ((n : ℝ) * h) = x) :
    let knot : ℕ → ParamSpace p := Nat.rec θ₀ fun n prev ↦
      stepSol n prev (((n + 1 : ℕ) : ℝ) * h)
    let θ_tilde : ℝ → ParamSpace p := fun t ↦
      if t ≤ 0 then θ₀ else stepSol (Nat.floor (t / h)) (knot (Nat.floor (t / h))) t
    θ_tilde 0 = θ₀ ∧
      ∀ (n : ℕ) (t : ℝ), t ∈ Icc ((n : ℝ) * h) (((n + 1 : ℕ) : ℝ) * h) →
        θ_tilde t = stepSol n (knot n) t := by
  intro knot θ_tilde
  refine ⟨by simp [θ_tilde], fun n t ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · have hpos : 0 < ((n + 1 : ℕ) : ℝ) * h := by positivity
    have hfl : Nat.floor ((((n + 1 : ℕ) : ℝ) * h) / h) = n + 1 := by
      rw [mul_div_cancel_right₀ _ hh.ne', Nat.floor_natCast]
    simp only [θ_tilde, not_le.mpr hpos, ↓reduceIte, hfl, hstep_init]
    rfl
  · by_cases ht0 : t ≤ 0
    · have hn0 : n = 0 := by
        by_contra hne
        have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
        nlinarith [ht.1]
      subst hn0
      have ht_eq : t = 0 := le_antisymm ht0 (by simpa using ht.1)
      subst ht_eq
      simpa [θ_tilde, knot] using (hstep_init 0 θ₀).symm
    · have hfl : Nat.floor (t / h) = n := by
        rw [Nat.floor_eq_iff (div_nonneg (not_le.mp ht0).le hh.le)]
        exact ⟨(le_div_iff₀ hh).mpr ht.1,
          (div_lt_iff₀ hh).mpr (by simpa [Nat.cast_add] using hlt)⟩
      simp only [θ_tilde, ht0, ↓reduceIte, hfl]

/-- Existence of a piecewise solution to the unified modified ODE on all step intervals
$[n h, (n + 1) h]$ via Picard–Lindelöf and step-by-step gluing. -/
theorem exists_isGenODESolution {p : ℕ} {E : ℕ → ParamSpace p → ℝ} {normR : Bool}
    {β ρ ε_in ε_out h M₁ M₂ M₃ M₄ R : ℝ}
    (hs : HasBoundedFourDerivatives E M₁ M₂ M₃ M₄)
    (hβ : β ∈ Ico (0 : ℝ) 1) (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (hε_out : 0 ≤ ε_out) (hh : 0 < h) (hR : 0 < R)
    (hr : ∀ l i θ, R ≤ genR E normR ρ ε_in l i θ) (θ₀ : ParamSpace p) :
    ∃ θ_tilde : ℝ → ParamSpace p, θ_tilde 0 = θ₀ ∧
      ∀ (n : ℕ) (t : ℝ), t ∈ Icc ((n : ℝ) * h) (((n + 1 : ℕ) : ℝ) * h) →
        HasDerivWithinAt θ_tilde (genODEVec E normR β ρ ε_in ε_out h n (θ_tilde t))
          (Icc ((n : ℝ) * h) (((n + 1 : ℕ) : ℝ) * h)) t := by
  let L : ℝ := adamConstD1 p M₁ M₂ R ε_out β ρ h * Real.sqrt p
  have hD₁_pos : 0 < adamConstD1 p M₁ M₂ R ε_out β ρ h :=
    adamConstD1_pos p hs.m1_pos hs.m2_pos.le hR hε_out hβ hρ hh.le
  have hL_nn : 0 ≤ L := by dsimp only [L]; positivity
  have hstep_ex : ∀ (n : ℕ) (x : ParamSpace p),
      ∃ α : ℝ → ParamSpace p, α ((n : ℝ) * h) = x ∧
        ∀ t ∈ Icc ((n : ℝ) * h) (((n + 1 : ℕ) : ℝ) * h),
          HasDerivWithinAt α (genODEVec E normR β ρ ε_in ε_out h n (α t))
            (Icc ((n : ℝ) * h) (((n + 1 : ℕ) : ℝ) * h)) t := fun n x ↦ by
    obtain ⟨α, h1, _, h3⟩ := exists_step_ode_sol_ball (θ₀ := x) (x₀ := x)
      (r_ball := L * h + 1) (r_open := L * h + 2)
      (a := (n : ℝ) * h) (b := ((n + 1 : ℕ) : ℝ) * h)
      (contDiff_genODEVec hs hε_out hR hr h n).contDiffOn (by linarith) hL_nn
      (fun θ _ ↦ norm_le_mul_sqrt_dim hD₁_pos.le fun j ↦
        gen_abs_odeVec_le hs hβ hρ hε_out ⟨hh, le_rfl⟩ hR n j θ (fun l _ i ↦ hr l i θ))
      (by push_cast; nlinarith) (by rw [sub_self, norm_zero, zero_add]; push_cast; linarith)
    exact ⟨α, h1, h3⟩
  let stepSol (n : ℕ) (x : ParamSpace p) : ℝ → ParamSpace p := Classical.choose (hstep_ex n x)
  let knot : ℕ → ParamSpace p := Nat.rec θ₀ fun n prev ↦
    stepSol n prev (((n + 1 : ℕ) : ℝ) * h)
  let θ_tilde : ℝ → ParamSpace p := fun t ↦
    if t ≤ 0 then θ₀ else stepSol (Nat.floor (t / h)) (knot (Nat.floor (t / h))) t
  have hglue : θ_tilde 0 = θ₀ ∧
      ∀ (n : ℕ) (t : ℝ), t ∈ Icc ((n : ℝ) * h) (((n + 1 : ℕ) : ℝ) * h) →
        θ_tilde t = stepSol n (knot n) t :=
    glue_step_solutions hh θ₀ stepSol fun n x ↦ (Classical.choose_spec (hstep_ex n x)).1
  refine ⟨θ_tilde, hglue.1, fun n t ht ↦ ?_⟩
  have hd := ((Classical.choose_spec (hstep_ex n (knot n))).2 t ht).congr
    (fun τ hτ ↦ hglue.2 n τ hτ) (hglue.2 n t ht)
  rw [hglue.2 n t ht]
  exact hd

/-- Finite-horizon local-ball existence of a piecewise solution to the unified modified ODE on
$[0, (N + 1) h]$ staying inside `Metric.closedBall θ₀ r_ball`, requiring the denominator lower
bound $R_i^{(l)}(\theta) \ge R$ only for $l \le N$ and $\theta \in B(\theta_0, r_{\mathrm{open}})$
with $r_{\mathrm{ball}} < r_{\mathrm{open}}$. -/
theorem exists_isGenODESolutionOn_ball {p : ℕ} {E : ℕ → ParamSpace p → ℝ} {normR : Bool}
    {β ρ ε_in ε_out h M₁ M₂ M₃ M₄ R r_ball r_open : ℝ} (N : ℕ)
    (hs : HasBoundedFourDerivatives E M₁ M₂ M₃ M₄)
    (hβ : β ∈ Ico (0 : ℝ) 1) (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (hε_out : 0 ≤ ε_out) (hh : 0 < h) (hR : 0 < R) (hr_lt : r_ball < r_open)
    (θ₀ : ParamSpace p)
    (hr : ∀ l ≤ N, ∀ (i : Fin p) (θ : ParamSpace p),
      θ ∈ Metric.ball θ₀ r_open → R ≤ genR E normR ρ ε_in l i θ)
    (hstay : ((N + 1 : ℕ) : ℝ) * (adamConstD1 p M₁ M₂ R ε_out β ρ h * Real.sqrt p) * h ≤
      r_ball) :
    ∃ θ_tilde : ℝ → ParamSpace p, θ_tilde 0 = θ₀ ∧
      (∀ t ∈ Icc (0 : ℝ) (((N + 1 : ℕ) : ℝ) * h), θ_tilde t ∈ Metric.closedBall θ₀ r_ball) ∧
      ∀ n ≤ N, ∀ t ∈ Icc ((n : ℝ) * h) (((n + 1 : ℕ) : ℝ) * h),
        HasDerivWithinAt θ_tilde (genODEVec E normR β ρ ε_in ε_out h n (θ_tilde t))
          (Icc ((n : ℝ) * h) (((n + 1 : ℕ) : ℝ) * h)) t := by
  let L : ℝ := adamConstD1 p M₁ M₂ R ε_out β ρ h * Real.sqrt p
  have hD₁_pos : 0 < adamConstD1 p M₁ M₂ R ε_out β ρ h :=
    adamConstD1_pos p hs.m1_pos hs.m2_pos.le hR hε_out hβ hρ hh.le
  have hL_nn : 0 ≤ L := by dsimp only [L]; positivity
  have hstep_ex : ∀ (n : ℕ), n ≤ N → ∀ (x : ParamSpace p), ‖x - θ₀‖ + L * h ≤ r_ball →
      ∃ α : ℝ → ParamSpace p, α ((n : ℝ) * h) = x ∧
        (∀ t ∈ Icc ((n : ℝ) * h) (((n + 1 : ℕ) : ℝ) * h), α t ∈ Metric.closedBall x (L * h)) ∧
        ∀ t ∈ Icc ((n : ℝ) * h) (((n + 1 : ℕ) : ℝ) * h),
          HasDerivWithinAt α (genODEVec E normR β ρ ε_in ε_out h n (α t))
            (Icc ((n : ℝ) * h) (((n + 1 : ℕ) : ℝ) * h)) t := fun n hn x hx ↦ by
    have hdiff_eq : ((n + 1 : ℕ) : ℝ) * h - (n : ℝ) * h = h := by push_cast; ring
    have hsub := exists_step_ode_sol_ball (θ₀ := θ₀) (x₀ := x)
      (a := (n : ℝ) * h) (b := ((n + 1 : ℕ) : ℝ) * h)
      (contDiffOn_genODEVec hs hε_out hR h n fun l hl i θ hθ ↦ hr l (hl.trans hn) i θ hθ)
      hr_lt hL_nn
      (fun θ hθ ↦ norm_le_mul_sqrt_dim hD₁_pos.le fun j ↦
        gen_abs_odeVec_le hs hβ hρ hε_out ⟨hh, le_rfl⟩ hR n j θ fun l hl i ↦
          hr l (hl.trans hn) i θ (Metric.closedBall_subset_ball hr_lt hθ))
      (by push_cast; nlinarith) (by rwa [hdiff_eq])
    simpa only [hdiff_eq] using hsub
  let stepSol (n : ℕ) (x : ParamSpace p) : ℝ → ParamSpace p :=
    if hcond : n ≤ N ∧ ‖x - θ₀‖ + L * h ≤ r_ball then
      Classical.choose (hstep_ex n hcond.1 x hcond.2)
    else fun _ ↦ x
  have hstep_init : ∀ n x, stepSol n x ((n : ℝ) * h) = x := fun n x ↦ by
    dsimp only [stepSol]; split_ifs with hcond
    · exact (Classical.choose_spec (hstep_ex n hcond.1 x hcond.2)).1
    · rfl
  let knot : ℕ → ParamSpace p := Nat.rec θ₀ fun n prev ↦
    stepSol n prev (((n + 1 : ℕ) : ℝ) * h)
  let θ_tilde : ℝ → ParamSpace p := fun t ↦
    if t ≤ 0 then θ₀ else stepSol (Nat.floor (t / h)) (knot (Nat.floor (t / h))) t
  have hcond_of : ∀ m ≤ N, ‖knot m - θ₀‖ ≤ (m : ℝ) * L * h →
      m ≤ N ∧ ‖knot m - θ₀‖ + L * h ≤ r_ball := fun m hm hdist ↦ ⟨hm, by
    have hcast : ((m + 1 : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hm
    have hLh : 0 ≤ L * h := mul_nonneg hL_nn hh.le
    calc ‖knot m - θ₀‖ + L * h ≤ ((m + 1 : ℕ) : ℝ) * L * h := by push_cast; linarith
      _ ≤ ((N + 1 : ℕ) : ℝ) * L * h := by nlinarith
      _ ≤ r_ball := hstay⟩
  have hknot_dist : ∀ n ≤ N + 1, ‖knot n - θ₀‖ ≤ (n : ℝ) * L * h := by
    intro n; induction n with
    | zero => intro _; simp [knot]
    | succ m ih =>
      intro hm
      have hmN : m ≤ N := Nat.le_of_succ_le_succ hm
      have hprev := ih (Nat.le_succ_of_le hmN)
      have hcond := hcond_of m hmN hprev
      have hmem : stepSol m (knot m) (((m + 1 : ℕ) : ℝ) * h) ∈
          Metric.closedBall (knot m) (L * h) := by
        simp only [stepSol, hcond]
        exact (Classical.choose_spec (hstep_ex m hcond.1 (knot m) hcond.2)).2.1
          (((m + 1 : ℕ) : ℝ) * h) ⟨by push_cast; nlinarith, le_rfl⟩
      rw [Metric.mem_closedBall, dist_eq_norm] at hmem
      have htri := norm_sub_le_norm_sub_add_norm_sub
        (stepSol m (knot m) (((m + 1 : ℕ) : ℝ) * h)) (knot m) θ₀
      have hle : ‖stepSol m (knot m) (((m + 1 : ℕ) : ℝ) * h) - θ₀‖ ≤ L * h + (m : ℝ) * L * h := by
        linarith
      exact hle.trans_eq (by push_cast; ring)
  have hknot_cond : ∀ n ≤ N, n ≤ N ∧ ‖knot n - θ₀‖ + L * h ≤ r_ball :=
    fun n hn ↦ hcond_of n hn (hknot_dist n (Nat.le_succ_of_le hn))
  have hglue : θ_tilde 0 = θ₀ ∧
      ∀ (n : ℕ) (t : ℝ), t ∈ Icc ((n : ℝ) * h) (((n + 1 : ℕ) : ℝ) * h) →
        θ_tilde t = stepSol n (knot n) t := glue_step_solutions hh θ₀ stepSol hstep_init
  have hmem_step : ∀ n ≤ N, ∀ t ∈ Icc ((n : ℝ) * h) (((n + 1 : ℕ) : ℝ) * h),
      θ_tilde t ∈ Metric.closedBall θ₀ r_ball := fun n hn t ht ↦ by
    rw [hglue.2 n t ht]
    have hcond := hknot_cond n hn
    have hmem : stepSol n (knot n) t ∈ Metric.closedBall (knot n) (L * h) := by
      simp only [stepSol, hcond]
      exact (Classical.choose_spec (hstep_ex n hcond.1 (knot n) hcond.2)).2.1 t ht
    rw [Metric.mem_closedBall, dist_eq_norm] at hmem ⊢
    linarith [norm_sub_le_norm_sub_add_norm_sub (stepSol n (knot n) t) (knot n) θ₀, hcond.2]
  refine ⟨θ_tilde, hglue.1, fun t ht ↦ ?_, fun n hn t ht ↦ ?_⟩
  · rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · exact hmem_step N le_rfl (((N + 1 : ℕ) : ℝ) * h) ⟨by push_cast; nlinarith, le_rfl⟩
    · set m : ℕ := Nat.floor (t / h)
      have hm_le : m ≤ N := Nat.lt_succ_iff.mp
        ((Nat.floor_lt (div_nonneg ht.1 hh.le)).mpr ((div_lt_iff₀ hh).mpr hlt))
      exact hmem_step m hm_le t ⟨(le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg ht.1 hh.le)),
        ((div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (t / h))).le.trans_eq (by push_cast; rfl)⟩
  · have hcond := hknot_cond n hn
    have hode_step : HasDerivWithinAt (stepSol n (knot n))
        (genODEVec E normR β ρ ε_in ε_out h n (stepSol n (knot n) t))
        (Icc ((n : ℝ) * h) (((n + 1 : ℕ) : ℝ) * h)) t := by
      simp only [stepSol, hcond]
      exact (Classical.choose_spec (hstep_ex n hcond.1 (knot n) hcond.2)).2.2 t ht
    have hd := hode_step.congr (fun τ hτ ↦ hglue.2 n τ hτ) (hglue.2 n t ht)
    rwa [← hglue.2 n t ht] at hd

/-- Existence of a piecewise modified ODE solution for Adam with $\varepsilon$ inside the square
root. -/
theorem exists_isAdamInsideODESolution {p : ℕ} {E : ℕ → ParamSpace p → ℝ}
    {β ρ ε h M₁ M₂ M₃ M₄ : ℝ} (hs : HasBoundedFourDerivatives E M₁ M₂ M₃ M₄)
    (hβ : β ∈ Ioo (0 : ℝ) 1) (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hε : 0 < ε) (hh : 0 < h)
    (θ₀ : ParamSpace p) :
    ∃ θ_tilde : ℝ → ParamSpace p, IsAdamInsideODESolution E β ρ ε h θ₀ θ_tilde := by
  obtain ⟨θ_tilde, hinit, hode⟩ := exists_isGenODESolution (normR := true) (ε_in := ε)
    (ε_out := 0) (R := Real.sqrt ε) hs ⟨hβ.1.le, hβ.2⟩ hρ le_rfl hh (Real.sqrt_pos.mpr hε)
    (fun l i θ ↦ by
      rw [genR_def, genAvg_true]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (expAvg_sq_nonneg hρ l _))) θ₀
  exact ⟨θ_tilde, ⟨hinit, fun n t ht ↦ by simpa [genODEVec_ai] using hode n t ht⟩⟩

/-- Existence of a piecewise modified ODE solution for RMSProp with $\varepsilon$ inside the
square root. -/
theorem exists_isRMSPropInsideODESolution {p : ℕ} {E : ℕ → ParamSpace p → ℝ}
    {ρ ε h M₁ M₂ M₃ M₄ : ℝ} (hs : HasBoundedFourDerivatives E M₁ M₂ M₃ M₄)
    (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hε : 0 < ε) (hh : 0 < h) (θ₀ : ParamSpace p) :
    ∃ θ_tilde : ℝ → ParamSpace p, IsRMSPropInsideODESolution E ρ ε h θ₀ θ_tilde := by
  obtain ⟨θ_tilde, hinit, hode⟩ := exists_isGenODESolution (normR := false) (β := 0) (ε_in := ε)
    (ε_out := 0) (R := Real.sqrt ε) hs ⟨le_rfl, zero_lt_one⟩ hρ le_rfl hh (Real.sqrt_pos.mpr hε)
    (fun l i θ ↦ by
      rw [genR_def, genAvg_false]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (rawExpAvg_sq_nonneg hρ l _))) θ₀
  exact ⟨θ_tilde, ⟨hinit, fun n t ht ↦ by simpa [genODEVec_ri] using hode n t ht⟩⟩

/-- Existence of a piecewise modified ODE solution for Adam with $\varepsilon$ outside the square
root. -/
theorem exists_isAdamOutsideODESolution {p : ℕ} {E : ℕ → ParamSpace p → ℝ}
    {β ρ ε h M₁ M₂ M₃ M₄ R : ℝ} (hs : HasBoundedFourDerivatives E M₁ M₂ M₃ M₄)
    (hβ : β ∈ Ioo (0 : ℝ) 1) (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hε : 0 < ε) (hh : 0 < h) (hR : 0 < R)
    (hr : ∀ l i θ, R ≤ adamOutsideR E ρ l i θ) (θ₀ : ParamSpace p) :
    ∃ θ_tilde : ℝ → ParamSpace p, IsAdamOutsideODESolution E β ρ ε h θ₀ θ_tilde := by
  obtain ⟨θ_tilde, hinit, hode⟩ := exists_isGenODESolution (normR := true) (ε_in := 0)
    (ε_out := ε) hs ⟨hβ.1.le, hβ.2⟩ hρ hε.le hh hR
    (fun l i θ ↦ by rw [genR_ao]; exact hr l i θ) θ₀
  exact ⟨θ_tilde, ⟨hinit, fun n t ht ↦ by simpa [genODEVec_ao] using hode n t ht⟩⟩

/-- Existence of a piecewise modified ODE solution for RMSProp with $\varepsilon$ outside the
square root. -/
theorem exists_isRMSPropOutsideODESolution {p : ℕ} {E : ℕ → ParamSpace p → ℝ}
    {ρ ε h M₁ M₂ M₃ M₄ R : ℝ} (hs : HasBoundedFourDerivatives E M₁ M₂ M₃ M₄)
    (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hε : 0 < ε) (hh : 0 < h) (hR : 0 < R)
    (hr : ∀ l i θ, R ≤ rmspropOutsideR E ρ l i θ) (θ₀ : ParamSpace p) :
    ∃ θ_tilde : ℝ → ParamSpace p, IsRMSPropOutsideODESolution E ρ ε h θ₀ θ_tilde := by
  obtain ⟨θ_tilde, hinit, hode⟩ := exists_isGenODESolution (normR := false) (β := 0) (ε_in := 0)
    (ε_out := ε) hs ⟨le_rfl, zero_lt_one⟩ hρ hε.le hh hR
    (fun l i θ ↦ by rw [genR_ro]; exact hr l i θ) θ₀
  exact ⟨θ_tilde, ⟨hinit, fun n t ht ↦ by simpa [genODEVec_ro] using hode n t ht⟩⟩

/-- Finite-horizon local-ball existence of a piecewise modified ODE solution for Adam with
$\varepsilon$ outside the square root, staying inside `Metric.closedBall θ₀ r_ball` on
$[0, (N + 1) h]$. -/
theorem exists_isAdamOutsideODESolutionOn_ball {p : ℕ} {E : ℕ → ParamSpace p → ℝ}
    {β ρ ε h M₁ M₂ M₃ M₄ R r_ball r_open : ℝ} (N : ℕ)
    (hs : HasBoundedFourDerivatives E M₁ M₂ M₃ M₄)
    (hβ : β ∈ Ioo (0 : ℝ) 1) (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hε : 0 < ε) (hh : 0 < h) (hR : 0 < R)
    (hr_lt : r_ball < r_open) (θ₀ : ParamSpace p)
    (hr : ∀ l ≤ N, ∀ (i : Fin p) (θ : ParamSpace p),
      θ ∈ Metric.ball θ₀ r_open → R ≤ adamOutsideR E ρ l i θ)
    (hstay : ((N + 1 : ℕ) : ℝ) * (adamConstD1 p M₁ M₂ R ε β ρ h * Real.sqrt p) * h ≤ r_ball) :
    ∃ θ_tilde : ℝ → ParamSpace p,
      IsAdamOutsideODESolutionOn E β ρ ε h N θ₀ θ_tilde ∧
      ∀ t ∈ Icc (0 : ℝ) (((N + 1 : ℕ) : ℝ) * h), θ_tilde t ∈ Metric.closedBall θ₀ r_ball := by
  obtain ⟨θ_tilde, hinit, hball, hode⟩ := exists_isGenODESolutionOn_ball (normR := true)
    (ε_in := 0) (ε_out := ε) N hs ⟨hβ.1.le, hβ.2⟩ hρ hε.le hh hR hr_lt θ₀
    (fun l hl i θ hθ ↦ by rw [genR_ao]; exact hr l hl i θ hθ) hstay
  exact ⟨θ_tilde, ⟨hinit, fun n hn t ht ↦ by simpa [genODEVec_ao] using hode n hn t ht⟩, hball⟩

/-- Finite-horizon local-ball existence of a piecewise modified ODE solution for RMSProp with
$\varepsilon$ outside the square root, staying inside `Metric.closedBall θ₀ r_ball` on
$[0, (N + 1) h]$. -/
theorem exists_isRMSPropOutsideODESolutionOn_ball {p : ℕ} {E : ℕ → ParamSpace p → ℝ}
    {ρ ε h M₁ M₂ M₃ M₄ R r_ball r_open : ℝ} (N : ℕ)
    (hs : HasBoundedFourDerivatives E M₁ M₂ M₃ M₄)
    (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hε : 0 < ε) (hh : 0 < h) (hR : 0 < R)
    (hr_lt : r_ball < r_open) (θ₀ : ParamSpace p)
    (hr : ∀ l ≤ N, ∀ (i : Fin p) (θ : ParamSpace p),
      θ ∈ Metric.ball θ₀ r_open → R ≤ rmspropOutsideR E ρ l i θ)
    (hstay : ((N + 1 : ℕ) : ℝ) * (adamConstD1 p M₁ M₂ R ε 0 ρ h * Real.sqrt p) * h ≤ r_ball) :
    ∃ θ_tilde : ℝ → ParamSpace p,
      IsRMSPropOutsideODESolutionOn E ρ ε h N θ₀ θ_tilde ∧
      ∀ t ∈ Icc (0 : ℝ) (((N + 1 : ℕ) : ℝ) * h), θ_tilde t ∈ Metric.closedBall θ₀ r_ball := by
  obtain ⟨θ_tilde, hinit, hball, hode⟩ := exists_isGenODESolutionOn_ball (normR := false)
    (β := 0) (ε_in := 0) (ε_out := ε) N hs ⟨le_rfl, zero_lt_one⟩ hρ hε.le hh hR hr_lt θ₀
    (fun l hl i θ hθ ↦ by rw [genR_ro]; exact hr l hl i θ hθ) hstay
  exact ⟨θ_tilde, ⟨hinit, fun n hn t ht ↦ by simpa [genODEVec_ro] using hode n hn t ht⟩, hball⟩

/-! ### 4. Concrete Non-Degenerate Mini-Batch Joint Non-Vacuity Witnesses -/

private lemma coordDeriv_comp_proj {p : ℕ} {g : ℝ → ℝ} {g' : ℝ} (c i : Fin p)
    {θ : ParamSpace p} (hg : HasDerivAt g g' (θ.ofLp c)) :
    coordDeriv (fun x : ParamSpace p ↦ g (x.ofLp c)) i θ = if c = i then g' else 0 := by
  have hfd := hg.comp_hasFDerivAt θ (EuclideanSpace.proj c : ParamSpace p →L[ℝ] ℝ).hasFDerivAt
  rw [coordDeriv_def, show (fun x : ParamSpace p ↦ g (x.ofLp c)) = g ∘ EuclideanSpace.proj c from
    rfl, hfd.fderiv]
  simp only [smul_apply, smul_eq_mul]
  change g' * (basisVec i).ofLp c = _; rw [basisVec_ofLp_apply]; split_ifs <;> ring

private lemma coordDeriv_add_fn {p : ℕ} {f₁ f₂ : ParamSpace p → ℝ} {i : Fin p}
    {θ : ParamSpace p} (h₁ : DifferentiableAt ℝ f₁ θ) (h₂ : DifferentiableAt ℝ f₂ θ) :
    coordDeriv (fun x ↦ f₁ x + f₂ x) i θ = coordDeriv f₁ i θ + coordDeriv f₂ i θ := by
  rw [coordDeriv_def, coordDeriv_def, coordDeriv_def]
  change (fderiv ℝ (f₁ + f₂) θ) (basisVec i) = _
  rw [(h₁.hasFDerivAt.add h₂.hasFDerivAt).fderiv, add_apply]

private lemma coordDeriv_zero_fn {p : ℕ} (i : Fin p) (θ : ParamSpace p) :
    coordDeriv (fun _ : ParamSpace p ↦ (0 : ℝ)) i θ = 0 := by simp [coordDeriv_def]

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨_ | _ | n, h⟩; exacts [Or.inl rfl, Or.inr rfl, absurd h (by omega)]

private lemma expAvg_ge_of_forall_ge {γ c : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1) (n : ℕ)
    {a : ℕ → ℝ} (ha : ∀ k ≤ n, c ≤ a k) : c ≤ expAvg γ n a := by
  rw [← expAvg_const hγ n c, ← genAvg_true, ← genAvg_true, genAvg_eq_sum, genAvg_eq_sum]
  exact Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
    (ha k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    (avgWeight_nonneg (norm := true) ⟨hγ.1.le, hγ.2⟩ n k)

private lemma rawExpAvg_ge_of_forall_ge {γ c : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1) (n : ℕ)
    {a : ℕ → ℝ} (ha : ∀ k ≤ n, c ≤ a k) : (1 - γ ^ (n + 1)) * c ≤ rawExpAvg γ n a := by
  rw [← rawExpAvg_const γ n c, ← genAvg_false, ← genAvg_false, genAvg_eq_sum, genAvg_eq_sum]
  exact Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
    (ha k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    (avgWeight_nonneg (norm := false) ⟨hγ.1.le, hγ.2⟩ n k)

private lemma hasBoundedFourDerivatives_separable {E : ℕ → ParamSpace 2 → ℝ}
    {f0 f0' f0'' f0''' f0'''' f1 f1' f1'' f1''' f1'''' : ℕ → ℝ → ℝ} {M : ℝ} (hM : 0 < M)
    (hE : ∀ k θ, E k θ = f0 k (θ.ofLp 0) + f1 k (θ.ofLp 1))
    (hcd0 : ∀ k, ContDiff ℝ (4 : ℕ) (f0 k)) (hcd1 : ∀ k, ContDiff ℝ (4 : ℕ) (f1 k))
    (hd0 : ∀ k x, HasDerivAt (f0 k) (f0' k x) x ∧ HasDerivAt (f0' k) (f0'' k x) x ∧
      HasDerivAt (f0'' k) (f0''' k x) x ∧ HasDerivAt (f0''' k) (f0'''' k x) x)
    (hd1 : ∀ k x, HasDerivAt (f1 k) (f1' k x) x ∧ HasDerivAt (f1' k) (f1'' k x) x ∧
      HasDerivAt (f1'' k) (f1''' k x) x ∧ HasDerivAt (f1''' k) (f1'''' k x) x)
    (hb0 : ∀ k x, |f0' k x| ≤ M ∧ |f0'' k x| ≤ M ∧ |f0''' k x| ≤ M ∧ |f0'''' k x| ≤ M)
    (hb1 : ∀ k x, |f1' k x| ≤ M ∧ |f1'' k x| ≤ M ∧ |f1''' k x| ≤ M ∧ |f1'''' k x| ≤ M) :
    HasBoundedFourDerivatives E M M M M ∧
      (∀ k θ, partial1 (E k) 0 θ = f0' k (θ.ofLp 0)) ∧
      (∀ k θ, partial1 (E k) 1 θ = f1' k (θ.ofLp 1)) := by
  have hcd : ∀ k, ContDiff ℝ (4 : ℕ) (E k) := fun k ↦ by
    rw [show E k = fun θ ↦ f0 k (θ.ofLp 0) + f1 k (θ.ofLp 1) from funext (hE k)]
    exact ((hcd0 k).comp
        ((EuclideanSpace.proj 0 : ParamSpace 2 →L[ℝ] ℝ).contDiff.of_le le_top)).add
      ((hcd1 k).comp ((EuclideanSpace.proj 1 : ParamSpace 2 →L[ℝ] ℝ).contDiff.of_le le_top))
  have hd0' : ∀ k θ, DifferentiableAt ℝ (fun x : ParamSpace 2 ↦ f0 k (x.ofLp 0)) θ := fun k θ ↦
    (hd0 k (θ.ofLp 0)).1.differentiableAt.comp θ
      (EuclideanSpace.proj 0 : ParamSpace 2 →L[ℝ] ℝ).differentiableAt
  have hd1' : ∀ k θ, DifferentiableAt ℝ (fun x : ParamSpace 2 ↦ f1 k (x.ofLp 1)) θ := fun k θ ↦
    (hd1 k (θ.ofLp 1)).1.differentiableAt.comp θ
      (EuclideanSpace.proj 1 : ParamSpace 2 →L[ℝ] ℝ).differentiableAt
  have hp1_0 : ∀ k θ, partial1 (E k) 0 θ = f0' k (θ.ofLp 0) := fun k θ ↦ by
    rw [partial1_def, show E k = fun x ↦ f0 k (x.ofLp 0) + f1 k (x.ofLp 1) from funext (hE k),
      coordDeriv_add_fn (hd0' k θ) (hd1' k θ),
      coordDeriv_comp_proj (c := (0 : Fin 2)) (i := 0) (hd0 k (θ.ofLp 0)).1,
      coordDeriv_comp_proj (c := (1 : Fin 2)) (i := 0) (hd1 k (θ.ofLp 1)).1]; simp
  have hp1_1 : ∀ k θ, partial1 (E k) 1 θ = f1' k (θ.ofLp 1) := fun k θ ↦ by
    rw [partial1_def, show E k = fun x ↦ f0 k (x.ofLp 0) + f1 k (x.ofLp 1) from funext (hE k),
      coordDeriv_add_fn (hd0' k θ) (hd1' k θ),
      coordDeriv_comp_proj (c := (0 : Fin 2)) (i := 1) (hd0 k (θ.ofLp 0)).1,
      coordDeriv_comp_proj (c := (1 : Fin 2)) (i := 1) (hd1 k (θ.ofLp 1)).1]; simp
  have hp2 : ∀ k (i j : Fin 2) θ, partial2 (E k) i j θ =
      if i = 0 ∧ j = 0 then f0'' k (θ.ofLp 0)
      else if i = 1 ∧ j = 1 then f1'' k (θ.ofLp 1) else 0 := fun k i j θ ↦ by
    rw [partial2_def]
    rcases fin2_cases j with rfl | rfl
    · rw [show partial1 (E k) 0 = fun x ↦ f0' k (x.ofLp 0) from funext (hp1_0 k)]
      rcases fin2_cases i with rfl | rfl <;>
        (rw [coordDeriv_comp_proj (c := (0 : Fin 2)) (i := _) (hd0 k (θ.ofLp 0)).2.1]; simp)
    · rw [show partial1 (E k) 1 = fun x ↦ f1' k (x.ofLp 1) from funext (hp1_1 k)]
      rcases fin2_cases i with rfl | rfl <;>
        (rw [coordDeriv_comp_proj (c := (1 : Fin 2)) (i := _) (hd1 k (θ.ofLp 1)).2.1]; simp)
  have hp3 : ∀ k (i j s : Fin 2) θ, partial3 (E k) i j s θ =
      if i = 0 ∧ j = 0 ∧ s = 0 then f0''' k (θ.ofLp 0)
      else if i = 1 ∧ j = 1 ∧ s = 1 then f1''' k (θ.ofLp 1) else 0 := fun k i j s θ ↦ by
    rw [partial3_def]
    by_cases h0 : i = 0 ∧ j = 0
    · rcases h0 with ⟨rfl, rfl⟩
      rw [show partial2 (E k) 0 0 = fun x ↦ f0'' k (x.ofLp 0) from funext fun x ↦ by simp [hp2]]
      rcases fin2_cases s with rfl | rfl <;>
        (rw [coordDeriv_comp_proj (c := (0 : Fin 2)) (i := _) (hd0 k (θ.ofLp 0)).2.2.1]; simp)
    · by_cases h1 : i = 1 ∧ j = 1
      · rcases h1 with ⟨rfl, rfl⟩
        rw [show partial2 (E k) 1 1 = fun x ↦ f1'' k (x.ofLp 1) from funext fun x ↦ by simp [hp2]]
        rcases fin2_cases s with rfl | rfl <;>
          (rw [coordDeriv_comp_proj (c := (1 : Fin 2)) (i := _) (hd1 k (θ.ofLp 1)).2.2.1]; simp)
      · rw [show partial2 (E k) i j = fun _ ↦ (0 : ℝ) from
          funext fun x ↦ by simp [hp2, h0, h1], coordDeriv_zero_fn]
        have h0' : ¬(i = 0 ∧ j = 0 ∧ s = 0) := fun h ↦ h0 ⟨h.1, h.2.1⟩
        have h1' : ¬(i = 1 ∧ j = 1 ∧ s = 1) := fun h ↦ h1 ⟨h.1, h.2.1⟩
        simp [h0', h1']
  have hp4_le : ∀ k (i j s r : Fin 2) θ, |partial4 (E k) i j s r θ| ≤ M := fun k i j s r θ ↦ by
    rw [partial4_def]
    by_cases h0 : i = 0 ∧ j = 0 ∧ s = 0
    · rcases h0 with ⟨rfl, rfl, rfl⟩
      rw [show partial3 (E k) 0 0 0 = fun x ↦ f0''' k (x.ofLp 0) from funext fun x ↦ by simp [hp3]]
      rcases fin2_cases r with rfl | rfl
      · simpa [coordDeriv_comp_proj (c := (0 : Fin 2)) (i := 0) (hd0 k (θ.ofLp 0)).2.2.2] using
          (hb0 k (θ.ofLp 0)).2.2.2
      · simpa [coordDeriv_comp_proj (c := (0 : Fin 2)) (i := 1) (hd0 k (θ.ofLp 0)).2.2.2] using
          hM.le
    · by_cases h1 : i = 1 ∧ j = 1 ∧ s = 1
      · rcases h1 with ⟨rfl, rfl, rfl⟩
        rw [show partial3 (E k) 1 1 1 = fun x ↦ f1''' k (x.ofLp 1) from
          funext fun x ↦ by simp [hp3]]
        rcases fin2_cases r with rfl | rfl
        · simpa [coordDeriv_comp_proj (c := (1 : Fin 2)) (i := 0) (hd1 k (θ.ofLp 1)).2.2.2] using
            hM.le
        · simpa [coordDeriv_comp_proj (c := (1 : Fin 2)) (i := 1) (hd1 k (θ.ofLp 1)).2.2.2] using
            (hb1 k (θ.ofLp 1)).2.2.2
      · rw [show partial3 (E k) i j s = fun _ ↦ (0 : ℝ) from
          funext fun x ↦ by simp [hp3, h0, h1], coordDeriv_zero_fn, abs_zero]
        exact hM.le
  refine ⟨⟨hM, hM, hM, hM, hcd, fun k i θ ↦ ?_, fun k i j θ ↦ ?_, fun k i j s θ ↦ ?_, hp4_le⟩,
    hp1_0, hp1_1⟩
  · rcases fin2_cases i with rfl | rfl; exacts [hp1_0 k θ ▸ (hb0 k _).1, hp1_1 k θ ▸ (hb1 k _).1]
  · rw [hp2]; split_ifs; exacts [(hb0 k _).2.1, (hb1 k _).2.1, by simpa using hM.le]
  · rw [hp3]; split_ifs; exacts [(hb0 k _).2.2.1, (hb1 k _).2.2.1, by simpa using hM.le]

private lemma trig_chain_props (c : ℝ) (hc : |c| ≤ 1 / 4) :
    ContDiff ℝ (4 : ℕ) (fun x ↦ -Real.cos x + c * Real.sin x) ∧
      (∀ x,
        HasDerivAt (fun t ↦ -Real.cos t + c * Real.sin t) (Real.sin x + c * Real.cos x) x ∧
        HasDerivAt (fun t ↦ Real.sin t + c * Real.cos t) (Real.cos x - c * Real.sin x) x ∧
        HasDerivAt (fun t ↦ Real.cos t - c * Real.sin t) (-Real.sin x - c * Real.cos x) x ∧
        HasDerivAt (fun t ↦ -Real.sin t - c * Real.cos t) (-Real.cos x + c * Real.sin x) x) ∧
      (∀ x, |Real.sin x + c * Real.cos x| ≤ 5 / 4 ∧ |Real.cos x - c * Real.sin x| ≤ 5 / 4 ∧
        |-Real.sin x - c * Real.cos x| ≤ 5 / 4 ∧ |-Real.cos x + c * Real.sin x| ≤ 5 / 4) := by
  have hbound : ∀ a b : ℝ, |a| ≤ 1 → |b| ≤ 1 → |a + c * b| ≤ 5 / 4 := fun a b ha hb ↦ by
    have hcb : |c * b| ≤ 1 / 4 := by
      rw [abs_mul]; exact (mul_le_mul hc hb (abs_nonneg _) (by norm_num)).trans_eq (mul_one _)
    exact (abs_add_le a (c * b)).trans (by linarith)
  refine ⟨(Real.contDiff_cos.neg.of_le le_top).add
      (contDiff_const.mul (Real.contDiff_sin.of_le le_top)),
    fun x ↦ ⟨?_, ?_, ?_, ?_⟩, fun x ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · simpa using (Real.hasDerivAt_cos x).fun_neg.fun_add ((Real.hasDerivAt_sin x).const_mul c)
  · simpa [sub_eq_add_neg, mul_neg] using
      (Real.hasDerivAt_sin x).fun_add ((Real.hasDerivAt_cos x).const_mul c)
  · simpa [sub_eq_add_neg] using
      (Real.hasDerivAt_cos x).fun_sub ((Real.hasDerivAt_sin x).const_mul c)
  · simpa [sub_eq_add_neg, mul_neg] using
      (Real.hasDerivAt_sin x).fun_neg.fun_sub ((Real.hasDerivAt_cos x).const_mul c)
  · exact hbound _ _ (Real.abs_sin_le_one x) (Real.abs_cos_le_one x)
  · simpa [sub_eq_add_neg, mul_neg] using
      hbound _ (-Real.sin x) (Real.abs_cos_le_one x) (by rw [abs_neg]; exact Real.abs_sin_le_one x)
  · simpa [sub_eq_add_neg, mul_neg] using
      hbound (-Real.sin x) (-Real.cos x) (by rw [abs_neg]; exact Real.abs_sin_le_one x)
        (by rw [abs_neg]; exact Real.abs_cos_le_one x)
  · exact hbound (-Real.cos x) (Real.sin x)
      (by rw [abs_neg]; exact Real.abs_cos_le_one x) (Real.abs_sin_le_one x)

/-- Concrete 2D non-degenerate mini-batch joint non-vacuity witness for Adam with $\varepsilon$
inside the square root, simultaneously inhabiting distinct mini-batch losses ($E_0 \neq E_1$),
uniform fourth-order smoothness, standing assumptions, and modified ODE solution existence. -/
theorem adam_inside_nonvacuous_witness :
    let E : ℕ → ParamSpace 2 → ℝ := fun k θ ↦
      Real.sin (θ.ofLp 0) + (if Even k then Real.cos (θ.ofLp 1) else Real.sin (θ.ofLp 1))
    E 0 ≠ E 1 ∧
      HasUniformSmoothnessBound E 1 ∧
      AdamInsideAssumptions E (1 / 2) (1 / 2) 1 1 (1 / 2) 1 1 1 1 ∧
      ∃ θ_tilde : ℝ → ParamSpace 2, IsAdamInsideODESolution E (1 / 2) (1 / 2) 1 (1 / 2) 0 θ_tilde
    := by
  intro E
  have hne : E 0 ≠ E 1 := fun heq ↦ by have h0 := congrFun heq 0; simp [E] at h0
  have hsin_d : ∀ x, HasDerivAt Real.sin (Real.cos x) x ∧
      HasDerivAt Real.cos (-Real.sin x) x ∧ HasDerivAt (fun t ↦ -Real.sin t) (-Real.cos x) x ∧
      HasDerivAt (fun t ↦ -Real.cos t) (Real.sin x) x := fun x ↦
    ⟨Real.hasDerivAt_sin x, Real.hasDerivAt_cos x, (Real.hasDerivAt_sin x).fun_neg,
      by simpa using (Real.hasDerivAt_cos x).fun_neg⟩
  have hsin_b : ∀ x, |Real.cos x| ≤ 1 ∧ |-Real.sin x| ≤ 1 ∧ |-Real.cos x| ≤ 1 ∧
      |Real.sin x| ≤ 1 := fun x ↦
    ⟨Real.abs_cos_le_one x, by rw [abs_neg]; exact Real.abs_sin_le_one x,
      by rw [abs_neg]; exact Real.abs_cos_le_one x, Real.abs_sin_le_one x⟩
  have hSmooth : HasBoundedFourDerivatives E 1 1 1 1 :=
    (hasBoundedFourDerivatives_separable (E := E) (f0 := fun _ ↦ Real.sin)
      (f0' := fun _ ↦ Real.cos) (f0'' := fun _ x ↦ -Real.sin x) (f0''' := fun _ x ↦ -Real.cos x)
      (f0'''' := fun _ ↦ Real.sin)
      (f1 := fun k x ↦ if Even k then Real.cos x else Real.sin x)
      (f1' := fun k x ↦ if Even k then -Real.sin x else Real.cos x)
      (f1'' := fun k x ↦ if Even k then -Real.cos x else -Real.sin x)
      (f1''' := fun k x ↦ if Even k then Real.sin x else -Real.cos x)
      (f1'''' := fun k x ↦ if Even k then Real.cos x else Real.sin x)
      zero_lt_one (fun _ _ ↦ rfl) (fun _ ↦ Real.contDiff_sin.of_le le_top)
      (fun k ↦ by
        split_ifs; exacts [Real.contDiff_cos.of_le le_top, Real.contDiff_sin.of_le le_top])
      (fun _ ↦ hsin_d)
      (fun k x ↦ by
        by_cases hk : Even k <;> simp only [hk, ↓reduceIte]
        · exact ⟨(hsin_d x).2.1, (hsin_d x).2.2.1, (hsin_d x).2.2.2, (hsin_d x).1⟩
        · exact hsin_d x)
      (fun _ ↦ hsin_b)
      (fun k x ↦ by
        by_cases hk : Even k <;> simp only [hk, ↓reduceIte]
        · exact ⟨(hsin_b x).2.1, (hsin_b x).2.2.1, (hsin_b x).2.2.2, (hsin_b x).1⟩
        · exact hsin_b x)).1
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  exact ⟨hne, (hasUniformSmoothnessBound_iff E 1).mpr hSmooth,
    ⟨hhalf, hhalf, zero_lt_one, zero_lt_one, ⟨by norm_num, by norm_num⟩, hSmooth⟩,
    exists_isAdamInsideODESolution hSmooth hhalf hhalf zero_lt_one (by norm_num) 0⟩

/-- Concrete 2D non-degenerate bounded-below mini-batch joint non-vacuity witness for both
RMSProp and Adam with $\varepsilon$ outside the square root, simultaneously inhabiting distinct
mini-batch losses ($E_0 \neq E_1$), a global lower bound ($E_k(\theta) \ge -5/2$), an explicit
critical point of $E_0$, uniform fourth-order smoothness ($M = 5/4$), finite-horizon modified ODE
solutions, standing assumptions, and discrete-iterate squared-gradient lower bounds. -/
theorem outside_assumptions_nonvacuous_witness :
    let E : ℕ → ParamSpace 2 → ℝ := fun k θ ↦
      -Real.cos (θ.ofLp 0) - Real.cos (θ.ofLp 1) +
        (if Even k then Real.sin (θ.ofLp 0) / 4 else -Real.sin (θ.ofLp 1) / 4)
    let θ₀ : ParamSpace 2 := WithLp.toLp 2 ![Real.pi / 2, Real.pi / 2]
    E 0 ≠ E 1 ∧
      (∀ k θ, -(5 / 2 : ℝ) ≤ E k θ) ∧
      (∃ θ_c : ParamSpace 2, ∀ j : Fin 2, partial1 (E 0) j θ_c = 0) ∧
      HasUniformSmoothnessBound E (5 / 4) ∧
      (∃ θ_tilde : ℝ → ParamSpace 2,
        IsRMSPropOutsideODESolutionOn E (1 / 2) 10 (1 / 32)
          (Nat.floor ((1 / 16 : ℝ) / (1 / 32))) θ₀ θ_tilde ∧
        RMSPropOutsideAssumptions E (1 / 2) 10 (1 / 16) (1 / 32)
          (5 / 4) (5 / 4) (5 / 4) (5 / 4) (1 / 4) θ_tilde ∧
        ∀ n ≤ Nat.floor ((1 / 16 : ℝ) / (1 / 32)), ∀ j : Fin 2,
          (1 / 4 : ℝ) ^ 2 ≤ rawExpAvg (1 / 2) n
            (fun k ↦ (partial1 (E k) j
              (rmspropOutsideParam E (1 / 2) 10 (1 / 32) θ₀ k)) ^ 2)) ∧
      (∃ θ_tilde : ℝ → ParamSpace 2,
        IsAdamOutsideODESolutionOn E (1 / 2) (1 / 2) 10 (1 / 32)
          (Nat.floor ((1 / 16 : ℝ) / (1 / 32))) θ₀ θ_tilde ∧
        AdamOutsideAssumptions E (1 / 2) (1 / 2) 10 (1 / 16) (1 / 32)
          (5 / 4) (5 / 4) (5 / 4) (5 / 4) (1 / 4) θ_tilde ∧
        ∀ n ≤ Nat.floor ((1 / 16 : ℝ) / (1 / 32)), ∀ j : Fin 2,
          (1 / 4 : ℝ) ^ 2 ≤ expAvg (1 / 2) n
            (fun k ↦ (partial1 (E k) j
              (adamOutsideParam E (1 / 2) (1 / 2) 10 (1 / 32) θ₀ k)) ^ 2)) := by
  intro E θ₀
  have hne : E 0 ≠ E 1 := fun heq ↦ by
    have h0 := congrFun heq θ₀
    simp [E, θ₀, Real.cos_pi_div_two, Real.sin_pi_div_two] at h0; norm_num at h0
  have hlower : ∀ k θ, -(5 / 2 : ℝ) ≤ E k θ := fun k θ ↦ by
    dsimp only [E]
    have hc0 := (abs_le.mp (Real.abs_cos_le_one (θ.ofLp 0))).2
    have hc1 := (abs_le.mp (Real.abs_cos_le_one (θ.ofLp 1))).2
    split_ifs
    · linarith [(abs_le.mp (Real.abs_sin_le_one (θ.ofLp 0))).1]
    · linarith [(abs_le.mp (Real.abs_sin_le_one (θ.ofLp 1))).2]
  let c0 : ℕ → ℝ := fun k ↦ if Even k then 1 / 4 else 0
  let c1 : ℕ → ℝ := fun k ↦ if Even k then 0 else -(1 / 4)
  have hc0 : ∀ k, |c0 k| ≤ 1 / 4 := fun k ↦ by dsimp only [c0]; split_ifs <;> norm_num
  have hc1 : ∀ k, |c1 k| ≤ 1 / 4 := fun k ↦ by dsimp only [c1]; split_ifs <;> norm_num
  obtain ⟨hSmooth, hp1_0, hp1_1⟩ := hasBoundedFourDerivatives_separable (E := E) (M := 5 / 4)
    (f0 := fun k x ↦ -Real.cos x + c0 k * Real.sin x)
    (f0' := fun k x ↦ Real.sin x + c0 k * Real.cos x)
    (f0'' := fun k x ↦ Real.cos x - c0 k * Real.sin x)
    (f0''' := fun k x ↦ -Real.sin x - c0 k * Real.cos x)
    (f0'''' := fun k x ↦ -Real.cos x + c0 k * Real.sin x)
    (f1 := fun k y ↦ -Real.cos y + c1 k * Real.sin y)
    (f1' := fun k y ↦ Real.sin y + c1 k * Real.cos y)
    (f1'' := fun k y ↦ Real.cos y - c1 k * Real.sin y)
    (f1''' := fun k y ↦ -Real.sin y - c1 k * Real.cos y)
    (f1'''' := fun k y ↦ -Real.cos y + c1 k * Real.sin y)
    (by norm_num) (fun k θ ↦ by dsimp only [E, c0, c1]; split_ifs <;> ring)
    (fun k ↦ (trig_chain_props (c0 k) (hc0 k)).1)
    (fun k ↦ (trig_chain_props (c1 k) (hc1 k)).1)
    (fun k x ↦ (trig_chain_props (c0 k) (hc0 k)).2.1 x)
    (fun k y ↦ (trig_chain_props (c1 k) (hc1 k)).2.1 y)
    (fun k x ↦ (trig_chain_props (c0 k) (hc0 k)).2.2 x)
    (fun k y ↦ (trig_chain_props (c1 k) (hc1 k)).2.2 y)
  have hcrit : ∃ θ_c : ParamSpace 2, ∀ j : Fin 2, partial1 (E 0) j θ_c = 0 := by
    let g : ℝ → ℝ := fun x ↦ Real.sin x + (1 / 4 : ℝ) * Real.cos x
    have hmem : (0 : ℝ) ∈ Icc (g (-Real.pi / 2)) (g 0) := by
      dsimp only [g]
      rw [show -Real.pi / 2 = -(Real.pi / 2) by ring, Real.sin_neg, Real.cos_neg,
        Real.sin_pi_div_two, Real.cos_pi_div_two, Real.sin_zero, Real.cos_zero]
      constructor <;> norm_num
    obtain ⟨x_c, _, hx_c⟩ := intermediate_value_Icc
      (by linarith [Real.pi_pos] : -Real.pi / 2 ≤ 0)
      (Real.continuous_sin.add (continuous_const.mul Real.continuous_cos)).continuousOn hmem
    refine ⟨WithLp.toLp 2 ![x_c, 0], fun j ↦ ?_⟩
    rcases fin2_cases j with rfl | rfl
    · simpa [hp1_0, c0, g] using hx_c
    · simp [hp1_1, c1]
  have hgrad_ball : ∀ (k : ℕ) (j : Fin 2) (θ : ParamSpace 2),
      θ ∈ Metric.ball θ₀ (3 / 8) → (9 / 64 : ℝ) ≤ (partial1 (E k) j θ) ^ 2 := fun k j θ hθ ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hθ
    have hcoord_le : |θ.ofLp j - Real.pi / 2| ≤ 3 / 8 := by
      have h1 : ‖(θ - θ₀).ofLp j‖ ≤ ‖θ - θ₀‖ := PiLp.norm_apply_le (θ - θ₀) j
      have h2 : θ₀.ofLp j = Real.pi / 2 := by rcases fin2_cases j with rfl | rfl <;> rfl
      rw [PiLp.sub_apply, h2, Real.norm_eq_abs] at h1; linarith
    have hsin : (5 / 8 : ℝ) ≤ Real.sin (θ.ofLp j) := by
      have hlip := Real.abs_sin_sub_sin_le (θ.ofLp j) (Real.pi / 2)
      rw [Real.sin_pi_div_two, abs_le] at hlip; linarith
    have hp1_ge : (3 / 8 : ℝ) ≤ partial1 (E k) j θ := by
      rcases fin2_cases j with rfl | rfl
      · rw [hp1_0]; dsimp only [c0]; split_ifs
        · linarith [(abs_le.mp (Real.abs_cos_le_one (θ.ofLp 0))).1]
        · linarith
      · rw [hp1_1]; dsimp only [c1]; split_ifs
        · linarith
        · linarith [(abs_le.mp (Real.abs_cos_le_one (θ.ofLp 1))).2]
    nlinarith
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  let N₀ : ℕ := Nat.floor ((1 / 16 : ℝ) / (1 / 32))
  have hfl_eq : N₀ = 2 := by
    dsimp only [N₀]; rw [show (1 / 16 : ℝ) / (1 / 32) = (2 : ℕ) by norm_num, Nat.floor_natCast]
  have hraw_ge : ∀ (l : ℕ) (a : ℕ → ℝ), (∀ k ≤ l, (9 / 64 : ℝ) ≤ a k) →
      (1 / 4 : ℝ) ^ 2 ≤ rawExpAvg (1 / 2) l a := fun l a ha ↦ by
    have h1 := rawExpAvg_ge_of_forall_ge hhalf l ha
    have hpow : (1 / 2 : ℝ) ^ (l + 1) ≤ 1 / 2 :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_pos l)).trans_eq (pow_one _)
    nlinarith
  have hexp_ge : ∀ (l : ℕ) (a : ℕ → ℝ), (∀ k ≤ l, (9 / 64 : ℝ) ≤ a k) →
      (1 / 4 : ℝ) ^ 2 ≤ expAvg (1 / 2) l a := fun l a ha ↦ by
    linarith [expAvg_ge_of_forall_ge hhalf l ha]
  have hsqrt2 : Real.sqrt (2 : ℕ) ≤ 2 := by
    calc Real.sqrt (2 : ℕ) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
      _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hstay_of_D1 : ∀ β : ℝ, adamConstD1 2 (5 / 4) (5 / 4) (1 / 4) 10 β (1 / 2) (1 / 32) ≤ 1 →
      ((N₀ + 1 : ℕ) : ℝ) *
        (adamConstD1 2 (5 / 4) (5 / 4) (1 / 4) 10 β (1 / 2) (1 / 32) * Real.sqrt (2 : ℕ)) *
        (1 / 32) ≤ 1 / 4 := fun β hD1 ↦ by
    rw [hfl_eq]; push_cast
    have hmul := (mul_le_mul hD1 hsqrt2 (Real.sqrt_nonneg _) zero_le_one).trans_eq (one_mul 2)
    linarith
  have hr_rmsprop : ∀ l ≤ N₀, ∀ (i : Fin 2) (θ : ParamSpace 2),
      θ ∈ Metric.ball θ₀ (3 / 8) → (1 / 4 : ℝ) ≤ rmspropOutsideR E (1 / 2) l i θ :=
    fun l _ i θ hθ ↦ by
      rw [rmspropOutsideR_def]
      simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4)] using
        Real.sqrt_le_sqrt (hraw_ge l _ fun k _ ↦ hgrad_ball k i θ hθ)
  have hr_adam : ∀ l ≤ N₀, ∀ (i : Fin 2) (θ : ParamSpace 2),
      θ ∈ Metric.ball θ₀ (3 / 8) → (1 / 4 : ℝ) ≤ adamOutsideR E (1 / 2) l i θ :=
    fun l _ i θ hθ ↦ by
      rw [adamOutsideR_def]
      simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4)] using
        Real.sqrt_le_sqrt (hexp_ge l _ fun k _ ↦ hgrad_ball k i θ hθ)
  obtain ⟨θ_r, hODE_r, hball_r⟩ := exists_isRMSPropOutsideODESolutionOn_ball
    N₀ hSmooth hhalf (by norm_num) (by norm_num) (by norm_num)
    (by norm_num : (1 / 4 : ℝ) < 3 / 8) θ₀ hr_rmsprop
    (hstay_of_D1 0 (by rw [adamConstD1_def, constC5_def, constC6_def]; norm_num))
  obtain ⟨θ_a, hODE_a, hball_a⟩ := exists_isAdamOutsideODESolutionOn_ball
    N₀ hSmooth hhalf hhalf (by norm_num) (by norm_num) (by norm_num)
    (by norm_num : (1 / 4 : ℝ) < 3 / 8) θ₀ hr_adam
    (hstay_of_D1 (1 / 2) (by rw [adamConstD1_def, constC5_def, constC6_def]; norm_num))
  have halg_stay : ∀ (θ_alg : ℕ → ParamSpace 2), θ_alg 0 = θ₀ →
      (∀ k (j : Fin 2), |(θ_alg (k + 1)).ofLp j - (θ_alg k).ofLp j| ≤ 1 / 256) →
      ∀ k ≤ N₀, θ_alg k ∈ Metric.ball θ₀ (3 / 8) := fun θ_alg h0 hstep k hk ↦ by
    have hdist : ∀ m : ℕ, ‖θ_alg m - θ₀‖ ≤ (m : ℝ) * (1 / 128) := by
      intro m; induction m with
      | zero => simp [h0]
      | succ m ih =>
        have hsm : ‖θ_alg (m + 1) - θ_alg m‖ ≤ 1 / 128 :=
          (norm_le_mul_sqrt_dim (by norm_num : (0 : ℝ) ≤ 1 / 256)
            (fun j ↦ by simpa [PiLp.sub_apply] using hstep m j)).trans
            ((mul_le_mul_of_nonneg_left hsqrt2 (by norm_num)).trans_eq (by norm_num))
        have htri := norm_sub_le_norm_sub_add_norm_sub (θ_alg (m + 1)) (θ_alg m) θ₀
        push_cast; linarith
    rw [Metric.mem_ball, dist_eq_norm]
    have hk2 : (k : ℝ) ≤ 2 := by exact_mod_cast (hfl_eq ▸ hk)
    linarith [hdist k]
  let θ_r_alg := rmspropOutsideParam E (1 / 2) 10 (1 / 32) θ₀
  let θ_a_alg := adamOutsideParam E (1 / 2) (1 / 2) 10 (1 / 32) θ₀
  have halg_r_ball : ∀ k ≤ N₀, θ_r_alg k ∈ Metric.ball θ₀ (3 / 8) :=
    halg_stay θ_r_alg (rmspropOutsideParam_zero E (1 / 2) 10 (1 / 32) θ₀) fun k j ↦ by
      change |(rmspropOutsideParam E (1 / 2) 10 (1 / 32) θ₀ (k + 1)).ofLp j -
        (θ_r_alg k).ofLp j| ≤ 1 / 256
      rw [rmspropOutsideParam_succ_apply, sub_sub_cancel_left, abs_neg, abs_mul, abs_div]
      set den := Real.sqrt (rawExpAvg (1 / 2) k (fun l ↦ (partial1 (E l) j (θ_r_alg l)) ^ 2)) + 10
      have hden : (10 : ℝ) ≤ den := le_add_of_nonneg_left (Real.sqrt_nonneg _)
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 32), abs_of_pos (by linarith)]
      have hdiv : (1 / 32 : ℝ) / den ≤ (1 / 32) / 10 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden
      nlinarith [hSmooth.bound_partial1 k j (θ_r_alg k), abs_nonneg (partial1 (E k) j (θ_r_alg k))]
  have halg_a_ball : ∀ k ≤ N₀, θ_a_alg k ∈ Metric.ball θ₀ (3 / 8) :=
    halg_stay θ_a_alg (adamOutsideParam_zero E (1 / 2) (1 / 2) 10 (1 / 32) θ₀) fun k j ↦ by
      change |(adamOutsideParam E (1 / 2) (1 / 2) 10 (1 / 32) θ₀ (k + 1)).ofLp j -
        (θ_a_alg k).ofLp j| ≤ 1 / 256
      rw [adamOutsideParam_succ_apply, sub_sub_cancel_left, abs_neg, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 32), abs_div]
      set den := Real.sqrt (expAvg (1 / 2) k (fun l ↦ (partial1 (E l) j (θ_a_alg l)) ^ 2)) + 10
      have hden : (10 : ℝ) ≤ den := le_add_of_nonneg_left (Real.sqrt_nonneg _)
      have hden_pos : 0 < den := by linarith
      rw [abs_of_pos hden_pos]
      have hnum : |expAvg (1 / 2) k (fun l ↦ partial1 (E l) j (θ_a_alg l))| ≤ 5 / 4 :=
        abs_expAvg_le hhalf k fun l _ ↦ hSmooth.bound_partial1 l j _
      have hquot := div_le_div₀ (by norm_num) hnum (by norm_num) hden
      linarith
  have hgrid_mem : ∀ k ≤ N₀, (k : ℝ) * (1 / 32 : ℝ) ∈ Icc (0 : ℝ) (((N₀ + 1 : ℕ) : ℝ) * (1 / 32)) :=
    fun k hk ↦ ⟨by positivity, by
      have hle : (k : ℝ) ≤ ((N₀ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ_of_le hk
      linarith⟩
  refine ⟨hne, hlower, hcrit, (hasUniformSmoothnessBound_iff E (5 / 4)).mpr hSmooth,
    ⟨θ_r, hODE_r, ⟨hhalf, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num,
      hSmooth,
      fun l hl j t ht ↦ hr_rmsprop l hl j (θ_r t)
        (Metric.closedBall_subset_ball (by norm_num) (hball_r t ht)),
      fun n hn j ↦ hraw_ge n _ fun k hk ↦ hgrad_ball k j (θ_r ((k : ℝ) * (1 / 32)))
        (Metric.closedBall_subset_ball (by norm_num) (hball_r _ (hgrid_mem k (hk.trans hn))))⟩,
      fun n hn j ↦ hraw_ge n _ fun k hk ↦ hgrad_ball k j _ (halg_r_ball k (hk.trans hn))⟩,
    ⟨θ_a, hODE_a, ⟨hhalf, hhalf, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num,
      hSmooth,
      fun l hl j t ht ↦ hr_adam l hl j (θ_a t)
        (Metric.closedBall_subset_ball (by norm_num) (hball_a t ht)),
      fun n hn j ↦ hexp_ge n _ fun k hk ↦ hgrad_ball k j (θ_a ((k : ℝ) * (1 / 32)))
        (Metric.closedBall_subset_ball (by norm_num) (hball_a _ (hgrid_mem k (hk.trans hn))))⟩,
      fun n hn j ↦ hexp_ge n _ fun k hk ↦ hgrad_ball k j _ (halg_a_ball k (hk.trans hn))⟩⟩

end Papers.arxiv_2309_00079
