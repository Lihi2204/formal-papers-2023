module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guido Carnevale, Nicola Bastianello,
   Giuseppe Notarstefano, Ruggero Carli, "ADMM-Tracking Gradient for Distributed Optimization
   over Asynchronous and Unreliable Networks", arXiv:2309.14142 (v1),
   https://arxiv.org/abs/2309.14142, DOI: https://doi.org/10.1109/TAC.2025.3539454. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ControlBarrier
public import Papers.arxiv_2309_14142.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Discrete-Time Singular Perturbation, Converse Lyapunov, ISS, and Averaging

This module proves the discrete-time stability results used in `arXiv:2309.14142v1` under
standard Lean axioms:

1. Time-varying discrete-time flows (`tvFlow`) and singularly perturbed trajectories (`spTraj`).
2. Theorem 1 (`theorem_generic_family` and `theorem_generic`): exponential stability of
   time-varying discrete-time singularly perturbed systems (repaired time index `t + 1` in the
   reduced-system Lyapunov decrease, following Appendix B).
3. Converse quadratic Lyapunov theorem for uniformly globally exponentially stable time-varying
   discrete-time systems (`converse_lyapunov_ges`).
4. Input-to-state stability from a quadratic ISS-Lyapunov inequality
   (`iss_of_quadratic_lyapunov`).
5. Discrete-time averaging for quadratic Lyapunov functions via a finite-window telescoping
   corrector (`discrete_averaging_quadratic`), plus a finite-sum Cesàro averaging helper
   (`uniform_cesaro_lip_of_finite_sum`).
-/

namespace Papers.arxiv_2309_14142

open scoped BigOperators RealInnerProductSpace

public section
noncomputable section

/-! ### 1. Discrete-Time Trajectories and Uniform GES -/

/-- Time-varying discrete-time flow `ξ(t₀ + k)` starting from `ξ₀` at initial time `t₀`. -/
def tvFlow {E : Type*} (F : E → ℕ → E) (t₀ : ℕ) (ξ₀ : E) : ℕ → E
  | 0 => ξ₀
  | k + 1 => F (tvFlow F t₀ ξ₀ k) (t₀ + k)

@[simp]
lemma tvFlow_zero {E : Type*} (F : E → ℕ → E) (t₀ : ℕ) (ξ₀ : E) :
    tvFlow F t₀ ξ₀ 0 = ξ₀ := by rfl

lemma tvFlow_succ {E : Type*} (F : E → ℕ → E) (t₀ : ℕ) (ξ₀ : E) (k : ℕ) :
    tvFlow F t₀ ξ₀ (k + 1) = F (tvFlow F t₀ ξ₀ k) (t₀ + k) := by rfl

/-- One-step cocycle shift identity for `tvFlow`. -/
lemma tvFlow_shift {E : Type*} (F : E → ℕ → E) (t₀ : ℕ) (ξ₀ : E) (k : ℕ) :
    tvFlow F (t₀ + 1) (F ξ₀ t₀) k = tvFlow F t₀ ξ₀ (k + 1) := by
  induction k with
  | zero => rw [tvFlow_zero, tvFlow_succ, tvFlow_zero, Nat.add_zero]
  | succ k ih => rw [tvFlow_succ, tvFlow_succ, ih]; congr 1; omega

/-- Singularly perturbed discrete-time trajectory `(x(t₀ + k), z(t₀ + k))` starting from
`(x₀, z₀)` at initial time `t₀` with step size `γ`. -/
def spTraj {Ex Ez : Type*} [Add Ex] [SMul ℝ Ex] (f : Ex → Ez → ℕ → Ex) (g : Ez → Ex → ℕ → Ez)
    (γ : ℝ) (t₀ : ℕ) (x₀ : Ex) (z₀ : Ez) : ℕ → Ex × Ez
  | 0 => (x₀, z₀)
  | k + 1 =>
      let prev := spTraj f g γ t₀ x₀ z₀ k
      (prev.1 + γ • f prev.1 prev.2 (t₀ + k), g prev.2 prev.1 (t₀ + k))

@[simp]
lemma spTraj_zero {Ex Ez : Type*} [Add Ex] [SMul ℝ Ex] (f : Ex → Ez → ℕ → Ex)
    (g : Ez → Ex → ℕ → Ez) (γ : ℝ) (t₀ : ℕ) (x₀ : Ex) (z₀ : Ez) :
    spTraj f g γ t₀ x₀ z₀ 0 = (x₀, z₀) := by rfl

lemma spTraj_succ {Ex Ez : Type*} [Add Ex] [SMul ℝ Ex] (f : Ex → Ez → ℕ → Ex)
    (g : Ez → Ex → ℕ → Ez) (γ : ℝ) (t₀ : ℕ) (x₀ : Ex) (z₀ : Ez) (k : ℕ) :
    spTraj f g γ t₀ x₀ z₀ (k + 1) =
      let prev := spTraj f g γ t₀ x₀ z₀ k
      (prev.1 + γ • f prev.1 prev.2 (t₀ + k), g prev.2 prev.1 (t₀ + k)) := by rfl

/-! ### 2. Theorem 1: Discrete-Time Singular Perturbation (Appendix B) -/

/-- Auxiliary scalar quadratic inequality used to absorb the cross term in `ΔV`. -/
private lemma quad_cross_bound {p q r a b : ℝ} (hp : 0 < p) (hdisc : r ^ 2 ≤ 4 * p * q) :
    r * a * b ≤ p * a ^ 2 + q * b ^ 2 := by
  have h1 : 0 ≤ (2 * p * a - r * b) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (4 * p * q - r ^ 2) * b ^ 2 := mul_nonneg (sub_nonneg.2 hdisc) (sq_nonneg _)
  have h3 : 4 * p * (p * a ^ 2 + q * b ^ 2 - r * a * b) =
      (2 * p * a - r * b) ^ 2 + (4 * p * q - r ^ 2) * b ^ 2 := by ring
  nlinarith only [hp, h1, h2, h3]

/-- Convert geometric decay `V (k + 1) ≤ (1 - θ) * V k` to a square-root exponential bound. -/
private lemma sqrt_decay_of_lyapunov {V e : ℕ → ℝ} {m M θ : ℝ}
    (hm : 0 < m) (hM : 0 < M) (hθ₁ : θ < 1)
    (he_nn : ∀ k, 0 ≤ e k) (hV_bd : ∀ k, m * e k ≤ V k ∧ V k ≤ M * e k)
    (hV_step : ∀ k, V (k + 1) ≤ (1 - θ) * V k) (k : ℕ) :
    Real.sqrt (e k) ≤
      Real.sqrt (M / m) * Real.sqrt (e 0) *
        Real.exp (-(-(1 / 2) * Real.log (1 - θ)) * (k : ℝ)) := by
  have h1θ : 0 < 1 - θ := by linarith
  have hiter : ∀ n, V n ≤ (1 - θ) ^ n * V 0 := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      calc V (n + 1) ≤ (1 - θ) * V n := hV_step n
        _ ≤ (1 - θ) * ((1 - θ) ^ n * V 0) := mul_le_mul_of_nonneg_left ih (le_of_lt h1θ)
        _ = (1 - θ) ^ (n + 1) * V 0 := by rw [pow_succ']; ring
  set κ₂ : ℝ := -(1 / 2) * Real.log (1 - θ)
  have hpow : (1 - θ) ^ k = (Real.exp (-κ₂ * (k : ℝ))) ^ 2 := by
    rw [← Real.exp_nat_mul, ← Real.exp_log h1θ, ← Real.exp_nat_mul]; congr 1; simp only [κ₂]; ring
  have hek : e k ≤ (M / m) * e 0 * (Real.exp (-κ₂ * (k : ℝ))) ^ 2 := by
    have h1 : m * e k ≤ (1 - θ) ^ k * (M * e 0) :=
      le_trans (hV_bd k).1 <| le_trans (hiter k) <|
        mul_le_mul_of_nonneg_left (hV_bd 0).2 (pow_nonneg (le_of_lt h1θ) k)
    rw [hpow] at h1
    have h2 : e k ≤ ((Real.exp (-κ₂ * (k : ℝ))) ^ 2 * (M * e 0)) / m :=
      (le_div_iff₀ hm).2 (by linarith only [h1])
    linarith only [h2, (show ((Real.exp (-κ₂ * (k : ℝ))) ^ 2 * (M * e 0)) / m =
      (M / m) * e 0 * (Real.exp (-κ₂ * (k : ℝ))) ^ 2 by ring)]
  have hMm : 0 ≤ M / m := div_nonneg (le_of_lt hM) (le_of_lt hm)
  calc Real.sqrt (e k) ≤ Real.sqrt ((M / m) * e 0 * (Real.exp (-κ₂ * (k : ℝ))) ^ 2) :=
        Real.sqrt_le_sqrt hek
    _ = Real.sqrt (M / m) * Real.sqrt (e 0) * Real.sqrt ((Real.exp (-κ₂ * (k : ℝ))) ^ 2) := by
        rw [Real.sqrt_mul (mul_nonneg hMm (he_nn 0)), Real.sqrt_mul hMm]
    _ = Real.sqrt (M / m) * Real.sqrt (e 0) * Real.exp (-κ₂ * (k : ℝ)) := by
        rw [Real.sqrt_sq (le_of_lt (Real.exp_pos _))]

/-- Family version of Theorem 1 (`th:theorem_generic`, repaired time index `t + 1` in the
reduced-system Lyapunov decrease): uniform-in-`t₀` global exponential stability of a time-varying
discrete-time singularly perturbed system with a `γ`-indexed Lyapunov family `W`. -/
theorem theorem_generic_family {Ex Ez : Type*}
    [NormedAddCommGroup Ex] [NormedSpace ℝ Ex] [NormedAddCommGroup Ez]
    {f : Ex → Ez → ℕ → Ex} {g : Ez → Ex → ℕ → Ez} {zeq : Ex → Ez}
    {Lf Lg Leq γbar₁ : ℝ}
    (hLf : 0 < Lf) (hLg : 0 < Lg) (hLeq : 0 < Leq) (hγ1 : 0 < γbar₁)
    (hf_lip : ∀ x₁ x₂ z₁ z₂ t, ‖f x₁ z₁ t - f x₂ z₂ t‖ ≤ Lf * (‖x₁ - x₂‖ + ‖z₁ - z₂‖))
    (hg_lip : ∀ z₁ z₂ x t, ‖g z₁ x t - g z₂ x t‖ ≤ Lg * ‖z₁ - z₂‖)
    (hzeq_lip : ∀ x₁ x₂, ‖zeq x₁ - zeq x₂‖ ≤ Leq * ‖x₁ - x₂‖)
    (hf_eq : ∀ t, f 0 (zeq 0) t = 0)
    (hg_eq : ∀ x t, g (zeq x) x t = zeq x)
    {U : Ez → ℕ → ℝ} {b₁ b₂ b₃ b₄ : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb₃ : 0 < b₃) (hb₄ : 0 < b₄)
    (hU_bounds : ∀ z t, b₁ * ‖z‖ ^ 2 ≤ U z t ∧ U z t ≤ b₂ * ‖z‖ ^ 2)
    (hU_dec : ∀ z x t, U (g (z + zeq x) x t - zeq x) (t + 1) - U z t ≤ -b₃ * ‖z‖ ^ 2)
    (hU_lip : ∀ z₁ z₂ t, |U z₁ t - U z₂ t| ≤ b₄ * ‖z₁ - z₂‖ * (‖z₁‖ + ‖z₂‖))
    {W : ℝ → Ex → ℕ → ℝ} {c₁ c₂ c₃ c₄ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) (hc₄ : 0 < c₄)
    (hW_bounds : ∀ γ ∈ Set.Ioo 0 γbar₁, ∀ x t,
      c₁ * ‖x‖ ^ 2 ≤ W γ x t ∧ W γ x t ≤ c₂ * ‖x‖ ^ 2)
    (hW_dec : ∀ γ ∈ Set.Ioo 0 γbar₁, ∀ x t,
      W γ (x + γ • f x (zeq x) t) (t + 1) - W γ x t ≤ -c₃ * γ * ‖x‖ ^ 2)
    (hW_lip : ∀ γ ∈ Set.Ioo 0 γbar₁, ∀ x₁ x₂ t,
      |W γ x₁ t - W γ x₂ t| ≤ c₄ * ‖x₁ - x₂‖ * (‖x₁‖ + ‖x₂‖)) :
    ∃ γbar ∈ Set.Ioo 0 γbar₁, ∀ γ ∈ Set.Ioo 0 γbar, ∃ κ₁ > 0, ∃ κ₂ > 0,
      ∀ t₀ x₀ z₀ k,
        let s := spTraj f g γ t₀ x₀ z₀ k
        Real.sqrt (‖s.1‖ ^ 2 + ‖s.2 - zeq s.1‖ ^ 2) ≤
          κ₁ * Real.sqrt (‖x₀‖ ^ 2 + ‖z₀ - zeq x₀‖ ^ 2) * Real.exp (-κ₂ * (k : ℝ)) := by
  set M₁ : ℝ := Lf * (1 + Leq)
  set A₁ : ℝ := 2 * c₄ * Lf * (1 + M₁)
  set A₂ : ℝ := c₄ * Lf ^ 2
  set P₁ : ℝ := Leq * M₁
  set P₂ : ℝ := Leq * Lf
  set B₁ : ℝ := b₄ * P₁ ^ 2
  set B₂ : ℝ := b₄ * (P₁ * (2 * Lg + P₂) + P₁ * P₂)
  set B₃ : ℝ := b₄ * P₂ * (2 * Lg + P₂)
  set K₁ : ℝ := B₁
  set K₂ : ℝ := A₁ + B₂
  set K₃ : ℝ := A₂ + B₃
  have hM₁ : 0 < M₁ := by positivity
  have hP₁ : 0 < P₁ := by positivity
  have hP₂ : 0 < P₂ := by positivity
  have hA₁ : 0 < A₁ := by positivity
  have hA₂ : 0 < A₂ := by positivity
  have hB₂ : 0 < B₂ := by positivity
  have hB₃ : 0 < B₃ := by positivity
  have hK₁ : 0 < K₁ := by positivity
  have hK₂ : 0 < K₂ := by positivity
  have hK₃ : 0 < K₃ := by positivity
  set γbar : ℝ := min (γbar₁ / 2)
    (min 1 (min (c₃ / (2 * K₁)) (min (b₃ / (2 * K₃)) (c₃ * b₃ / (4 * K₂ ^ 2)))))
  have hγbar_pos : 0 < γbar := by
    simp only [γbar, lt_min_iff]
    exact ⟨by positivity, zero_lt_one, by positivity, by positivity, by positivity⟩
  have hγbar_lt : γbar < γbar₁ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hγ1)
  refine ⟨γbar, ⟨hγbar_pos, hγbar_lt⟩, fun γ hγ ↦ ?_⟩
  have hγ_pos : 0 < γ := hγ.1
  have hγ_mem : γ ∈ Set.Ioo 0 γbar₁ := ⟨hγ_pos, lt_trans hγ.2 hγbar_lt⟩
  have hγ_le_one : γ ≤ 1 :=
    le_of_lt (lt_of_lt_of_le hγ.2 (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hγsq : γ ^ 2 ≤ γ := by nlinarith only [hγ_pos, hγ_le_one]
  have hγ_K₁ : γ * K₁ ≤ c₃ / 2 := by
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * K₁)).1 <| le_of_lt <|
      lt_of_lt_of_le hγ.2 <| le_trans (min_le_right _ _) <|
        le_trans (min_le_right _ _) (min_le_left _ _)
    linarith only [h]
  have hγ_K₃ : γ * K₃ ≤ b₃ / 2 := by
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * K₃)).1 <| le_of_lt <|
      lt_of_lt_of_le hγ.2 <| le_trans (min_le_right _ _) <| le_trans (min_le_right _ _) <|
        le_trans (min_le_right _ _) (min_le_left _ _)
    linarith only [h]
  have hγ_K₂ : (γ * K₂) ^ 2 ≤ 4 * (γ * c₃ / 4) * (b₃ / 4) := by
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * K₂ ^ 2)).1 <| le_of_lt <|
      lt_of_lt_of_le hγ.2 <| le_trans (min_le_right _ _) <| le_trans (min_le_right _ _) <|
        le_trans (min_le_right _ _) (min_le_right _ _)
    nlinarith only [hγ_pos, h]
  have hstep_dec : ∀ x z t,
      let zt := z - zeq x
      let x' := x + γ • f x z t
      let zt' := g z x t - zeq x'
      (W γ x' (t + 1) + U zt' (t + 1)) - (W γ x t + U zt t) ≤
        -(γ * c₃ / 4) * ‖x‖ ^ 2 - (b₃ / 4) * ‖zt‖ ^ 2 := by
    intro x z t zt x' zt'
    set x_red : Ex := x + γ • f x (zeq x) t
    set zt_bl : Ez := g z x t - zeq x
    have hf_red : ‖f x (zeq x) t‖ ≤ M₁ * ‖x‖ := by
      calc ‖f x (zeq x) t‖ = ‖f x (zeq x) t - f 0 (zeq 0) t‖ := by rw [hf_eq t, sub_zero]
        _ ≤ Lf * (‖x - 0‖ + ‖zeq x - zeq 0‖) := hf_lip x 0 (zeq x) (zeq 0) t
        _ ≤ Lf * (‖x‖ + Leq * ‖x‖) := by rw [sub_zero]; gcongr; simpa using hzeq_lip x 0
        _ = M₁ * ‖x‖ := by simp only [M₁]; ring
    have hf_diff : ‖f x z t - f x (zeq x) t‖ ≤ Lf * ‖zt‖ := by
      simpa [zt] using hf_lip x x z (zeq x) t
    have hf_full : ‖f x z t‖ ≤ M₁ * ‖x‖ + Lf * ‖zt‖ := by
      have htri : ‖f x z t‖ ≤ ‖f x (zeq x) t‖ + ‖f x z t - f x (zeq x) t‖ := by
        simpa [add_sub_cancel] using norm_add_le (f x (zeq x) t) (f x z t - f x (zeq x) t)
      linarith only [htri, hf_red, hf_diff]
    have hx_diff : ‖x' - x_red‖ ≤ γ * Lf * ‖zt‖ := by
      have hsub : x' - x_red = γ • (f x z t - f x (zeq x) t) := by
        simp only [x', x_red, smul_sub]; abel
      rw [hsub, norm_smul, Real.norm_of_nonneg (le_of_lt hγ_pos)]
      linarith only [mul_le_mul_of_nonneg_left hf_diff (le_of_lt hγ_pos)]
    have hx_red_norm : ‖x_red‖ ≤ (1 + M₁) * ‖x‖ := by
      have h1 := norm_add_le x (γ • f x (zeq x) t)
      rw [norm_smul, Real.norm_of_nonneg (le_of_lt hγ_pos)] at h1
      have h2 : γ * ‖f x (zeq x) t‖ ≤ M₁ * ‖x‖ := by
        simpa using mul_le_mul hγ_le_one hf_red (norm_nonneg _) zero_le_one
      linarith only [h1, h2]
    have hx'_sum : ‖x'‖ + ‖x_red‖ ≤ 2 * (1 + M₁) * ‖x‖ + γ * Lf * ‖zt‖ := by
      have htri : ‖x'‖ ≤ ‖x_red‖ + ‖x' - x_red‖ := by
        simpa [add_sub_cancel] using norm_add_le x_red (x' - x_red)
      linarith only [htri, hx_red_norm, hx_diff]
    have hΔW : W γ x' (t + 1) - W γ x t ≤
        -c₃ * γ * ‖x‖ ^ 2 + γ * A₁ * ‖x‖ * ‖zt‖ + γ * A₂ * ‖zt‖ ^ 2 := by
      have h2 := le_trans (le_abs_self _) (hW_lip γ hγ_mem x' x_red (t + 1))
      have h3 : c₄ * ‖x' - x_red‖ * (‖x'‖ + ‖x_red‖) ≤
          γ * A₁ * ‖x‖ * ‖zt‖ + γ ^ 2 * A₂ * ‖zt‖ ^ 2 := by
        calc c₄ * ‖x' - x_red‖ * (‖x'‖ + ‖x_red‖)
            = c₄ * (‖x' - x_red‖ * (‖x'‖ + ‖x_red‖)) := by ring
          _ ≤ c₄ * ((γ * Lf * ‖zt‖) * (2 * (1 + M₁) * ‖x‖ + γ * Lf * ‖zt‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hx_diff hx'_sum
              (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)) (le_of_lt hc₄)
          _ = γ * A₁ * ‖x‖ * ‖zt‖ + γ ^ 2 * A₂ * ‖zt‖ ^ 2 := by simp only [A₁, A₂]; ring
      have h4 := mul_le_mul_of_nonneg_right hγsq (show 0 ≤ A₂ * ‖zt‖ ^ 2 by positivity)
      linarith only [hW_dec γ hγ_mem x t, h2, h3, h4]
    have hzt_bl_norm : ‖zt_bl‖ ≤ Lg * ‖zt‖ := by
      rw [show zt_bl = g z x t - g (zeq x) x t by rw [hg_eq x t]]; exact hg_lip z (zeq x) x t
    have hzt_diff : ‖zt' - zt_bl‖ ≤ γ * (P₁ * ‖x‖ + P₂ * ‖zt‖) := by
      rw [show zt' - zt_bl = zeq x - zeq x' by simp only [zt', zt_bl]; abel]
      calc ‖zeq x - zeq x'‖ ≤ Leq * ‖x - x'‖ := hzeq_lip x x'
        _ = Leq * (γ * ‖f x z t‖) := by
          rw [show x - x' = -(γ • f x z t) by simp only [x']; abel, norm_neg,
            norm_smul, Real.norm_of_nonneg (le_of_lt hγ_pos)]
        _ ≤ Leq * (γ * (M₁ * ‖x‖ + Lf * ‖zt‖)) := by gcongr
        _ = γ * (P₁ * ‖x‖ + P₂ * ‖zt‖) := by simp only [P₁, P₂]; ring
    have hzt'_sum : ‖zt'‖ + ‖zt_bl‖ ≤ γ * P₁ * ‖x‖ + (2 * Lg + P₂) * ‖zt‖ := by
      have htri : ‖zt'‖ ≤ ‖zt_bl‖ + ‖zt' - zt_bl‖ := by
        simpa [add_sub_cancel] using norm_add_le zt_bl (zt' - zt_bl)
      have hγP₂ := mul_le_mul_of_nonneg_right hγ_le_one (show 0 ≤ P₂ * ‖zt‖ by positivity)
      linarith only [htri, hzt_bl_norm, hzt_diff, hγP₂]
    have hΔU : U zt' (t + 1) - U zt t ≤
        -b₃ * ‖zt‖ ^ 2 + γ ^ 2 * B₁ * ‖x‖ ^ 2 + γ * B₂ * ‖x‖ * ‖zt‖ + γ * B₃ * ‖zt‖ ^ 2 := by
      have h1 : U zt_bl (t + 1) - U zt t ≤ -b₃ * ‖zt‖ ^ 2 := by
        simpa only [zt_bl, zt, sub_add_cancel] using hU_dec zt x t
      have h2 := le_trans (le_abs_self _) (hU_lip zt' zt_bl (t + 1))
      have h3 : b₄ * ‖zt' - zt_bl‖ * (‖zt'‖ + ‖zt_bl‖) ≤
          γ ^ 2 * B₁ * ‖x‖ ^ 2 +
            (γ * b₄ * P₁ * (2 * Lg + P₂) + γ ^ 2 * b₄ * P₁ * P₂) * ‖x‖ * ‖zt‖ +
            γ * B₃ * ‖zt‖ ^ 2 := by
        calc b₄ * ‖zt' - zt_bl‖ * (‖zt'‖ + ‖zt_bl‖)
            = b₄ * (‖zt' - zt_bl‖ * (‖zt'‖ + ‖zt_bl‖)) := by ring
          _ ≤ b₄ * ((γ * (P₁ * ‖x‖ + P₂ * ‖zt‖)) * (γ * P₁ * ‖x‖ + (2 * Lg + P₂) * ‖zt‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hzt_diff hzt'_sum
              (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)) (le_of_lt hb₄)
          _ = γ ^ 2 * B₁ * ‖x‖ ^ 2 +
              (γ * b₄ * P₁ * (2 * Lg + P₂) + γ ^ 2 * b₄ * P₁ * P₂) * ‖x‖ * ‖zt‖ +
              γ * B₃ * ‖zt‖ ^ 2 := by simp only [B₁, B₃]; ring
      have h5 : (γ * b₄ * P₁ * (2 * Lg + P₂) + γ ^ 2 * b₄ * P₁ * P₂) * (‖x‖ * ‖zt‖) ≤
          (γ * B₂) * (‖x‖ * ‖zt‖) := by
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        have h4 := mul_le_mul_of_nonneg_right hγsq (show 0 ≤ b₄ * P₁ * P₂ by positivity)
        simp only [B₂]; linarith only [h4]
      linarith only [h1, h2, h3, h5]
    have hcross : (γ * K₂) * ‖x‖ * ‖zt‖ ≤ (γ * c₃ / 4) * ‖x‖ ^ 2 + (b₃ / 4) * ‖zt‖ ^ 2 :=
      quad_cross_bound (by positivity) hγ_K₂
    have hqx := mul_le_mul_of_nonneg_right hγ_K₁ (show 0 ≤ γ * ‖x‖ ^ 2 by positivity)
    have hqz := mul_le_mul_of_nonneg_right hγ_K₃ (sq_nonneg ‖zt‖)
    have hK_eq :
        (-c₃ * γ * ‖x‖ ^ 2 + γ * A₁ * ‖x‖ * ‖zt‖ + γ * A₂ * ‖zt‖ ^ 2) +
          (-b₃ * ‖zt‖ ^ 2 + γ ^ 2 * B₁ * ‖x‖ ^ 2 + γ * B₂ * ‖x‖ * ‖zt‖ + γ * B₃ * ‖zt‖ ^ 2) =
        (-c₃ * γ + γ ^ 2 * K₁) * ‖x‖ ^ 2 + (γ * K₂) * ‖x‖ * ‖zt‖ +
          (-b₃ + γ * K₃) * ‖zt‖ ^ 2 := by simp only [K₁, K₂, K₃]; ring
    linarith only [hΔW, hΔU, hcross, hqx, hqz, hK_eq]
  set m : ℝ := min c₁ b₁
  set M : ℝ := c₂ + b₂
  have hm : 0 < m := lt_min hc₁ hb₁
  have hM : 0 < M := add_pos hc₂ hb₂
  set q : ℝ := min (γ * c₃ / 4) (b₃ / 4)
  have hq : 0 < q := lt_min (by positivity) (by positivity)
  set θ : ℝ := min (q / M) (1 / 2)
  have hθ₀ : 0 < θ := lt_min (div_pos hq hM) (by norm_num)
  have hθ₁ : θ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hκ₂ : 0 < -(1 / 2) * Real.log (1 - θ) := by
    have hlog := Real.log_neg (x := 1 - θ) (by linarith only [hθ₁]) (by linarith only [hθ₀])
    linarith only [hlog]
  refine ⟨Real.sqrt (M / m), Real.sqrt_pos.2 (div_pos hM hm),
    -(1 / 2) * Real.log (1 - θ), hκ₂, fun t₀ x₀ z₀ k ↦ ?_⟩
  let traj : ℕ → Ex × Ez := spTraj f g γ t₀ x₀ z₀
  let e : ℕ → ℝ := fun n ↦ ‖(traj n).1‖ ^ 2 + ‖(traj n).2 - zeq (traj n).1‖ ^ 2
  let V : ℕ → ℝ := fun n ↦ W γ (traj n).1 (t₀ + n) + U ((traj n).2 - zeq (traj n).1) (t₀ + n)
  have he_nn : ∀ n, 0 ≤ e n := fun n ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hV_bd : ∀ n, m * e n ≤ V n ∧ V n ≤ M * e n := fun n ↦ by
    have hW := hW_bounds γ hγ_mem (traj n).1 (t₀ + n)
    have hU := hU_bounds ((traj n).2 - zeq (traj n).1) (t₀ + n)
    have hm1 := mul_le_mul_of_nonneg_right (min_le_left c₁ b₁) (sq_nonneg ‖(traj n).1‖)
    have hm2 := mul_le_mul_of_nonneg_right (min_le_right c₁ b₁)
      (sq_nonneg ‖(traj n).2 - zeq (traj n).1‖)
    have hM1 : 0 ≤ b₂ * ‖(traj n).1‖ ^ 2 := mul_nonneg (le_of_lt hb₂) (sq_nonneg _)
    have hM2 : 0 ≤ c₂ * ‖(traj n).2 - zeq (traj n).1‖ ^ 2 := mul_nonneg (le_of_lt hc₂) (sq_nonneg _)
    dsimp only [V, e, M]
    exact ⟨by linarith only [hW.1, hU.1, hm1, hm2], by linarith only [hW.2, hU.2, hM1, hM2]⟩
  have hV_step : ∀ n, V (n + 1) ≤ (1 - θ) * V n := fun n ↦ by
    have hdec := hstep_dec (traj n).1 (traj n).2 (t₀ + n)
    have hVsucc : V (n + 1) =
        W γ ((traj n).1 + γ • f (traj n).1 (traj n).2 (t₀ + n)) (t₀ + n + 1) +
        U (g (traj n).2 (traj n).1 (t₀ + n) -
          zeq ((traj n).1 + γ • f (traj n).1 (traj n).2 (t₀ + n))) (t₀ + n + 1) := by
      dsimp only [V, traj]; rw [spTraj_succ, Nat.add_assoc]
    have hq1 := mul_le_mul_of_nonneg_right (min_le_left (γ * c₃ / 4) (b₃ / 4))
      (sq_nonneg ‖(traj n).1‖)
    have hq2 := mul_le_mul_of_nonneg_right (min_le_right (γ * c₃ / 4) (b₃ / 4))
      (sq_nonneg ‖(traj n).2 - zeq (traj n).1‖)
    have hnext : V (n + 1) - V n ≤ -q * e n := by
      rw [hVsucc]; dsimp only [V, e]; linarith only [hdec, hq1, hq2]
    have hθV : θ * V n ≤ q * e n := by
      calc θ * V n ≤ θ * (M * e n) := mul_le_mul_of_nonneg_left (hV_bd n).2 (le_of_lt hθ₀)
        _ = (θ * M) * e n := by ring
        _ ≤ q * e n := mul_le_mul_of_nonneg_right ((le_div_iff₀ hM).1 (min_le_left _ _)) (he_nn n)
    linarith only [hnext, hθV]
  simpa [traj, e] using sqrt_decay_of_lyapunov hm hM hθ₁ he_nn hV_bd hV_step k

/-- Theorem 1 (`th:theorem_generic`, repaired time index `t + 1`): specialization of
`theorem_generic_family` to a single reduced-system Lyapunov function `W` and initial time `0`. -/
theorem theorem_generic {Ex Ez : Type*}
    [NormedAddCommGroup Ex] [NormedSpace ℝ Ex] [NormedAddCommGroup Ez]
    {f : Ex → Ez → ℕ → Ex} {g : Ez → Ex → ℕ → Ez} {zeq : Ex → Ez}
    {Lf Lg Leq γbar₁ : ℝ}
    (hLf : 0 < Lf) (hLg : 0 < Lg) (hLeq : 0 < Leq) (hγ1 : 0 < γbar₁)
    (hf_lip : ∀ x₁ x₂ z₁ z₂ t, ‖f x₁ z₁ t - f x₂ z₂ t‖ ≤ Lf * (‖x₁ - x₂‖ + ‖z₁ - z₂‖))
    (hg_lip : ∀ z₁ z₂ x₁ x₂ t, ‖g z₁ x₁ t - g z₂ x₂ t‖ ≤ Lg * (‖z₁ - z₂‖ + ‖x₁ - x₂‖))
    (hzeq_lip : ∀ x₁ x₂, ‖zeq x₁ - zeq x₂‖ ≤ Leq * ‖x₁ - x₂‖)
    (hf_eq : ∀ t, f 0 (zeq 0) t = 0)
    (hg_eq : ∀ x t, g (zeq x) x t = zeq x)
    {U : Ez → ℕ → ℝ} {b₁ b₂ b₃ b₄ : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb₃ : 0 < b₃) (hb₄ : 0 < b₄)
    (hU_bounds : ∀ z t, b₁ * ‖z‖ ^ 2 ≤ U z t ∧ U z t ≤ b₂ * ‖z‖ ^ 2)
    (hU_dec : ∀ z x t, U (g (z + zeq x) x t - zeq x) (t + 1) - U z t ≤ -b₃ * ‖z‖ ^ 2)
    (hU_lip : ∀ z₁ z₂ t, |U z₁ t - U z₂ t| ≤ b₄ * ‖z₁ - z₂‖ * (‖z₁‖ + ‖z₂‖))
    {W : Ex → ℕ → ℝ} {c₁ c₂ c₃ c₄ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) (hc₄ : 0 < c₄)
    (hW_bounds : ∀ x t, c₁ * ‖x‖ ^ 2 ≤ W x t ∧ W x t ≤ c₂ * ‖x‖ ^ 2)
    (hW_dec : ∀ γ ∈ Set.Ioo 0 γbar₁, ∀ x t,
      W (x + γ • f x (zeq x) t) (t + 1) - W x t ≤ -c₃ * γ * ‖x‖ ^ 2)
    (hW_lip : ∀ x₁ x₂ t, |W x₁ t - W x₂ t| ≤ c₄ * ‖x₁ - x₂‖ * (‖x₁‖ + ‖x₂‖)) :
    ∃ γbar ∈ Set.Ioo 0 γbar₁, ∀ γ ∈ Set.Ioo 0 γbar, ∃ κ₁ > 0, ∃ κ₂ > 0,
      ∀ x₀ z₀ k,
        let s := spTraj f g γ 0 x₀ z₀ k
        Real.sqrt (‖s.1‖ ^ 2 + ‖s.2 - zeq s.1‖ ^ 2) ≤
          κ₁ * Real.sqrt (‖x₀‖ ^ 2 + ‖z₀ - zeq x₀‖ ^ 2) * Real.exp (-κ₂ * (k : ℝ)) := by
  have hg_lip_z : ∀ z₁ z₂ x t, ‖g z₁ x t - g z₂ x t‖ ≤ Lg * ‖z₁ - z₂‖ := fun z₁ z₂ x t ↦ by
    simpa using hg_lip z₁ z₂ x x t
  rcases theorem_generic_family (W := fun _ x t ↦ W x t)
    hLf hLg hLeq hγ1 hf_lip hg_lip_z hzeq_lip hf_eq hg_eq
    hb₁ hb₂ hb₃ hb₄ hU_bounds hU_dec hU_lip
    hc₁ hc₂ hc₃ hc₄ (fun _ _ ↦ hW_bounds) hW_dec (fun _ _ ↦ hW_lip) with
    ⟨γbar, hγbar, hmain⟩
  exact ⟨γbar, hγbar, fun γ hγ ↦ let ⟨κ₁, h₁, κ₂, h₂, hb⟩ := hmain γ hγ
    ⟨κ₁, h₁, κ₂, h₂, fun x₀ z₀ k ↦ hb 0 x₀ z₀ k⟩⟩

/-! ### 3. Converse Quadratic Lyapunov Theorem -/

/-- Uniform Lipschitz bound on the `k`-step time-varying flow `tvFlow`. -/
private lemma tvFlow_lip {E : Type*} [SeminormedAddCommGroup E] {F : E → ℕ → E} {LF : ℝ}
    (hLF : 0 ≤ LF) (hF_lip : ∀ ξ₁ ξ₂ t, ‖F ξ₁ t - F ξ₂ t‖ ≤ LF * ‖ξ₁ - ξ₂‖)
    (t₀ : ℕ) (ξ₁ ξ₂ : E) (k : ℕ) :
    ‖tvFlow F t₀ ξ₁ k - tvFlow F t₀ ξ₂ k‖ ≤ LF ^ k * ‖ξ₁ - ξ₂‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [tvFlow_succ, tvFlow_succ]
    calc ‖F (tvFlow F t₀ ξ₁ k) (t₀ + k) - F (tvFlow F t₀ ξ₂ k) (t₀ + k)‖
        ≤ LF * ‖tvFlow F t₀ ξ₁ k - tvFlow F t₀ ξ₂ k‖ := hF_lip _ _ _
      _ ≤ LF * (LF ^ k * ‖ξ₁ - ξ₂‖) := mul_le_mul_of_nonneg_left ih hLF
      _ = LF ^ (k + 1) * ‖ξ₁ - ξ₂‖ := by rw [pow_succ']; ring

/-- Converse quadratic Lyapunov theorem for a uniformly globally exponentially stable Lipschitz
time-varying discrete-time system. -/
theorem converse_lyapunov_ges {E : Type*} [SeminormedAddCommGroup E]
    {F : E → ℕ → E} {LF κ₁ κ₂ : ℝ}
    (hLF : 0 < LF) (hF_lip : ∀ ξ₁ ξ₂ t, ‖F ξ₁ t - F ξ₂ t‖ ≤ LF * ‖ξ₁ - ξ₂‖)
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂)
    (hges : ∀ t₀ ξ₀ k, ‖tvFlow F t₀ ξ₀ k‖ ≤ κ₁ * ‖ξ₀‖ * Real.exp (-κ₂ * (k : ℝ))) :
    ∃ V : E → ℕ → ℝ, ∃ a₅ a₆ a₇ a₈ : ℝ,
      0 < a₅ ∧ 0 < a₆ ∧ 0 < a₇ ∧ 0 < a₈ ∧
      (∀ ξ t, a₅ * ‖ξ‖ ^ 2 ≤ V ξ t ∧ V ξ t ≤ a₆ * ‖ξ‖ ^ 2) ∧
      (∀ ξ t, V (F ξ t) (t + 1) - V ξ t ≤ -a₇ * ‖ξ‖ ^ 2) ∧
      (∀ ξ₁ ξ₂ t, |V ξ₁ t - V ξ₂ t| ≤ a₈ * ‖ξ₁ - ξ₂‖ * (‖ξ₁‖ + ‖ξ₂‖)) := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (Real.log (2 * κ₁ ^ 2) / (2 * κ₂))
  set N_H : ℕ := max 1 N₀
  have hNH_exp : κ₁ ^ 2 * Real.exp (-2 * κ₂ * (N_H : ℝ)) ≤ 1 / 2 := by
    have hgt : Real.log (2 * κ₁ ^ 2) / (2 * κ₂) < (N_H : ℝ) :=
      lt_of_lt_of_le hN₀ (Nat.cast_le.2 (le_max_right 1 N₀))
    have hlog_lt : Real.log (2 * κ₁ ^ 2) < 2 * κ₂ * (N_H : ℝ) := by
      linarith only [(div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * κ₂)).1 hgt]
    have hexp_le : 2 * κ₁ ^ 2 ≤ Real.exp (2 * κ₂ * (N_H : ℝ)) := by
      have h := Real.exp_le_exp.2 (le_of_lt hlog_lt)
      rwa [Real.exp_log (by positivity)] at h
    have hmul : κ₁ ^ 2 * Real.exp (-2 * κ₂ * (N_H : ℝ)) * Real.exp (2 * κ₂ * (N_H : ℝ)) =
        κ₁ ^ 2 := by
      rw [mul_assoc, ← Real.exp_add,
        show -2 * κ₂ * (N_H : ℝ) + 2 * κ₂ * (N_H : ℝ) = 0 by ring, Real.exp_zero, mul_one]
    nlinarith only [hexp_le, hmul, Real.exp_pos (2 * κ₂ * (N_H : ℝ))]
  let V : E → ℕ → ℝ := fun ξ t ↦ ∑ k ∈ Finset.range N_H, ‖tvFlow F t ξ k‖ ^ 2
  set a₆ : ℝ := ∑ k ∈ Finset.range N_H, κ₁ ^ 2 * Real.exp (-2 * κ₂ * (k : ℝ))
  set a₈ : ℝ := ∑ k ∈ Finset.range N_H, LF ^ k * κ₁ * Real.exp (-κ₂ * (k : ℝ))
  have h0_mem : 0 ∈ Finset.range N_H :=
    Finset.mem_range.2 (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 N₀))
  have ha₆ : 0 < a₆ := lt_of_lt_of_le (by positivity) <|
    Finset.single_le_sum (f := fun k : ℕ ↦ κ₁ ^ 2 * Real.exp (-2 * κ₂ * (k : ℝ)))
      (fun _ _ ↦ by positivity) h0_mem
  have ha₈ : 0 < a₈ := lt_of_lt_of_le (by positivity) <|
    Finset.single_le_sum (f := fun k : ℕ ↦ LF ^ k * κ₁ * Real.exp (-κ₂ * (k : ℝ)))
      (fun _ _ ↦ by positivity) h0_mem
  refine ⟨V, 1, a₆, 1 / 2, a₈, zero_lt_one, ha₆, by positivity, ha₈, ?_, ?_, ?_⟩
  · intro ξ t
    refine ⟨?_, ?_⟩
    · calc 1 * ‖ξ‖ ^ 2 = ‖tvFlow F t ξ 0‖ ^ 2 := by simp
        _ ≤ V ξ t := Finset.single_le_sum (f := fun k ↦ ‖tvFlow F t ξ k‖ ^ 2)
            (fun _ _ ↦ sq_nonneg _) h0_mem
    · calc
        V ξ t ≤ ∑ k ∈ Finset.range N_H, (κ₁ * ‖ξ‖ * Real.exp (-κ₂ * (k : ℝ))) ^ 2 :=
            Finset.sum_le_sum fun k _ ↦ by
              nlinarith only [hges t ξ k, norm_nonneg (tvFlow F t ξ k)]
        _ = ∑ k ∈ Finset.range N_H, (κ₁ ^ 2 * Real.exp (-2 * κ₂ * (k : ℝ))) * ‖ξ‖ ^ 2 :=
            Finset.sum_congr rfl fun k _ ↦ by
              rw [show Real.exp (-2 * κ₂ * (k : ℝ)) = Real.exp (-κ₂ * (k : ℝ)) ^ 2 by
                rw [sq, ← Real.exp_add]; congr 1; ring]; ring
        _ = a₆ * ‖ξ‖ ^ 2 := by rw [← Finset.sum_mul]
  · intro ξ t
    have hshift : V (F ξ t) (t + 1) = ∑ k ∈ Finset.range N_H, ‖tvFlow F t ξ (k + 1)‖ ^ 2 :=
      Finset.sum_congr rfl fun k _ ↦ by rw [tvFlow_shift]
    have htele : V (F ξ t) (t + 1) + ‖ξ‖ ^ 2 = V ξ t + ‖tvFlow F t ξ N_H‖ ^ 2 := by
      have h1 := Finset.sum_range_succ' (fun k ↦ ‖tvFlow F t ξ k‖ ^ 2) N_H
      have h2 := Finset.sum_range_succ (fun k ↦ ‖tvFlow F t ξ k‖ ^ 2) N_H
      simp only [tvFlow_zero] at h1
      rw [hshift]; dsimp only [V] at h2 ⊢; linarith only [h1, h2]
    have hNH_norm : ‖tvFlow F t ξ N_H‖ ^ 2 ≤ (1 / 2) * ‖ξ‖ ^ 2 := by
      have hsq : ‖tvFlow F t ξ N_H‖ ^ 2 ≤ (κ₁ * ‖ξ‖ * Real.exp (-κ₂ * (N_H : ℝ))) ^ 2 := by
        nlinarith only [hges t ξ N_H, norm_nonneg (tvFlow F t ξ N_H)]
      have hrw : (κ₁ * ‖ξ‖ * Real.exp (-κ₂ * (N_H : ℝ))) ^ 2 =
          (κ₁ ^ 2 * Real.exp (-2 * κ₂ * (N_H : ℝ))) * ‖ξ‖ ^ 2 := by
        rw [show Real.exp (-2 * κ₂ * (N_H : ℝ)) = Real.exp (-κ₂ * (N_H : ℝ)) ^ 2 by
          rw [sq, ← Real.exp_add]; congr 1; ring]; ring
      exact le_trans (by linarith only [hsq, hrw])
        (mul_le_mul_of_nonneg_right hNH_exp (sq_nonneg _))
    linarith only [htele, hNH_norm]
  · intro ξ₁ ξ₂ t
    rw [show V ξ₁ t - V ξ₂ t = ∑ k ∈ Finset.range N_H, (‖tvFlow F t ξ₁ k‖ ^ 2 -
      ‖tvFlow F t ξ₂ k‖ ^ 2) by dsimp only [V]; rw [← Finset.sum_sub_distrib]]
    calc |∑ k ∈ Finset.range N_H, (‖tvFlow F t ξ₁ k‖ ^ 2 - ‖tvFlow F t ξ₂ k‖ ^ 2)|
        ≤ ∑ k ∈ Finset.range N_H, |‖tvFlow F t ξ₁ k‖ ^ 2 - ‖tvFlow F t ξ₂ k‖ ^ 2| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range N_H,
          (LF ^ k * κ₁ * Real.exp (-κ₂ * (k : ℝ))) * ‖ξ₁ - ξ₂‖ * (‖ξ₁‖ + ‖ξ₂‖) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [show ‖tvFlow F t ξ₁ k‖ ^ 2 - ‖tvFlow F t ξ₂ k‖ ^ 2 =
          (‖tvFlow F t ξ₁ k‖ - ‖tvFlow F t ξ₂ k‖) * (‖tvFlow F t ξ₁ k‖ + ‖tvFlow F t ξ₂ k‖)
          by ring, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
        have hlip_k := le_trans (abs_norm_sub_norm_le _ _)
          (tvFlow_lip (le_of_lt hLF) hF_lip t ξ₁ ξ₂ k)
        have hsum_k : ‖tvFlow F t ξ₁ k‖ + ‖tvFlow F t ξ₂ k‖ ≤
            κ₁ * Real.exp (-κ₂ * (k : ℝ)) * (‖ξ₁‖ + ‖ξ₂‖) := by
          linarith only [hges t ξ₁ k, hges t ξ₂ k]
        linarith only [mul_le_mul hlip_k hsum_k
          (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)]
      _ = a₈ * ‖ξ₁ - ξ₂‖ * (‖ξ₁‖ + ‖ξ₂‖) := by simp only [a₈, Finset.sum_mul]

/-! ### 4. Quadratic ISS-Lyapunov Theorem -/

/-- Input-to-state stability from a quadratic ISS-Lyapunov inequality, producing class-`𝒦ℒ`
and class-`𝒦_∞` comparison functions depending only on `(a₅, a₆, a₇, a₉)`. -/
theorem iss_of_quadratic_lyapunov {E : Type*} [SeminormedAddCommGroup E]
    {a₅ a₆ a₇ a₉ : ℝ} (ha₅ : 0 < a₅) (ha₆ : 0 < a₆) (ha₇ : 0 < a₇) (ha₉ : 0 < a₉) :
    ∃ (β : ℝ → ℝ → ℝ) (ν : ℝ → ℝ),
      ODE.IsClassKL β ∧ ODE.IsClassKInf ν ∧
      ∀ (ξ d : ℕ → E) (V : E → ℕ → ℝ),
        BddAbove (Set.range fun t ↦ ‖d t‖) →
        (∀ t, a₅ * ‖ξ t‖ ^ 2 ≤ V (ξ t) t ∧ V (ξ t) t ≤ a₆ * ‖ξ t‖ ^ 2) →
        (∀ t, V (ξ (t + 1)) (t + 1) - V (ξ t) t ≤ -a₇ * ‖ξ t‖ ^ 2 + a₉ * ‖d t‖ ^ 2) →
        ∀ t : ℕ, ‖ξ t‖ ≤ β ‖ξ 0‖ (t : ℝ) + ν (seqSupNorm d) := by
  set θ : ℝ := min (a₇ / a₆) (1 / 2)
  have hθ₀ : 0 < θ := lt_min (div_pos ha₇ ha₆) (by norm_num)
  have hθ₁ : θ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have h1θ : 0 < 1 - θ := by linarith only [hθ₁]
  set C : ℝ := Real.sqrt (a₆ / a₅)
  set c : ℝ := -(1 / 2) * Real.log (1 - θ)
  set D : ℝ := Real.sqrt (a₉ / (a₅ * θ))
  have hC : 0 < C := Real.sqrt_pos.2 (div_pos ha₆ ha₅)
  have hc : 0 < c := by
    have hlog := Real.log_neg h1θ (by linarith only [hθ₀])
    simp only [c]; linarith only [hlog]
  have hD : 0 < D := Real.sqrt_pos.2 (div_pos ha₉ (mul_pos ha₅ hθ₀))
  refine ⟨fun r s ↦ C * r * Real.exp (-c * s), fun r ↦ D * r,
    ODE.isClassKL_mul_exp hC hc, ODE.isClassKInf_mul_left hD, fun ξ d V hbdd hV_bd hV_dec t ↦ ?_⟩
  set M : ℝ := seqSupNorm d
  have hM_nn : 0 ≤ M := seqSupNorm_nonneg hbdd
  have hV_step : ∀ k, V (ξ (k + 1)) (k + 1) ≤ (1 - θ) * V (ξ k) k + a₉ * M ^ 2 := fun k ↦ by
    have hd_le : ‖d k‖ ^ 2 ≤ M ^ 2 := by
      nlinarith only [norm_le_seqSupNorm hbdd k, norm_nonneg (d k)]
    have hθV : θ * V (ξ k) k ≤ a₇ * ‖ξ k‖ ^ 2 := by
      calc θ * V (ξ k) k ≤ θ * (a₆ * ‖ξ k‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (hV_bd k).2 (le_of_lt hθ₀)
        _ = (θ * a₆) * ‖ξ k‖ ^ 2 := by ring
        _ ≤ a₇ * ‖ξ k‖ ^ 2 :=
            mul_le_mul_of_nonneg_right ((le_div_iff₀ ha₆).1 (min_le_left _ _)) (sq_nonneg _)
    linarith only [hV_dec k, hθV, mul_le_mul_of_nonneg_left hd_le (le_of_lt ha₉)]
  have hV_iter : ∀ k, V (ξ k) k ≤ (1 - θ) ^ k * V (ξ 0) 0 + (a₉ / θ) * M ^ 2 := fun k ↦ by
    induction k with
    | zero =>
      simp only [pow_zero, one_mul]
      linarith only [(show 0 ≤ (a₉ / θ) * M ^ 2 by positivity)]
    | succ k ih =>
      have halg : (1 - θ) * ((1 - θ) ^ k * V (ξ 0) 0 + (a₉ / θ) * M ^ 2) + a₉ * M ^ 2 =
          (1 - θ) ^ (k + 1) * V (ξ 0) 0 + (a₉ / θ) * M ^ 2 := by
        rw [pow_succ']; field_simp [ne_of_gt hθ₀]; ring
      linarith only [hV_step k, mul_le_mul_of_nonneg_left ih (le_of_lt h1θ), halg]
  have hpow : (1 - θ) ^ t = (Real.exp (-c * (t : ℝ))) ^ 2 := by
    rw [← Real.exp_nat_mul, ← Real.exp_log h1θ, ← Real.exp_nat_mul]; congr 1; simp only [c]; ring
  have h1 : a₅ * ‖ξ t‖ ^ 2 ≤
      (Real.exp (-c * (t : ℝ))) ^ 2 * (a₆ * ‖ξ 0‖ ^ 2) + (a₉ / θ) * M ^ 2 := by
    have h0 := mul_le_mul_of_nonneg_left (hV_bd 0).2 (pow_nonneg (le_of_lt h1θ) t)
    rw [← hpow]; linarith only [(hV_bd t).1, hV_iter t, h0]
  have h2 : ‖ξ t‖ ^ 2 ≤ C ^ 2 * (Real.exp (-c * (t : ℝ))) ^ 2 * ‖ξ 0‖ ^ 2 + D ^ 2 * M ^ 2 := by
    rw [Real.sq_sqrt (le_of_lt (div_pos ha₆ ha₅)),
      Real.sq_sqrt (le_of_lt (div_pos ha₉ (mul_pos ha₅ hθ₀)))]
    have hdiv : ‖ξ t‖ ^ 2 ≤
        ((Real.exp (-c * (t : ℝ))) ^ 2 * (a₆ * ‖ξ 0‖ ^ 2) + (a₉ / θ) * M ^ 2) / a₅ :=
      (le_div_iff₀ ha₅).2 (by linarith only [h1])
    have heq : ((Real.exp (-c * (t : ℝ))) ^ 2 * (a₆ * ‖ξ 0‖ ^ 2) + (a₉ / θ) * M ^ 2) / a₅ =
        (a₆ / a₅) * (Real.exp (-c * (t : ℝ))) ^ 2 * ‖ξ 0‖ ^ 2 + (a₉ / (a₅ * θ)) * M ^ 2 := by
      field_simp [ne_of_gt ha₅, ne_of_gt hθ₀]
    linarith only [hdiv, heq]
  have hcross : 0 ≤ 2 * (C * ‖ξ 0‖ * Real.exp (-c * (t : ℝ))) * (D * M) := by positivity
  have hrhs : 0 ≤ C * ‖ξ 0‖ * Real.exp (-c * (t : ℝ)) + D * M := by positivity
  nlinarith only [h2, hcross, hrhs, norm_nonneg (ξ t)]

/-! ### 5. Discrete-Time Averaging for Quadratic Lyapunov Functions -/

/-- Finite-sum helper: a finite linear combination `r x t = ∑ j, s j t • φ j x` of uniformly
Cesàro-averaging scalar signals and `Lφ`-Lipschitz maps automatically satisfies uniform
Lipschitz-sense Cesàro averaging. -/
lemma uniform_cesaro_lip_of_finite_sum {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ι → ℕ → ℝ} {s_av : ι → ℝ} {φ : ι → E → E} {Lφ : ℝ}
    (hLφ : 0 ≤ Lφ)
    (havg : ∀ j : ι, HasUniformTimeAvg (s j) (s_av j))
    (hφ_lip : ∀ j x₁ x₂, ‖φ j x₁ - φ j x₂‖ ≤ Lφ * ‖x₁ - x₂‖) :
    let r : E → ℕ → E := fun x t ↦ ∑ j : ι, s j t • φ j x
    let r_av : E → E := fun x ↦ ∑ j : ι, s_av j • φ j x
    ∀ ε > 0, ∃ T₀ : ℕ, 1 ≤ T₀ ∧ ∀ T ≥ T₀, ∀ t : ℕ, ∀ x₁ x₂ : E,
      ‖((T : ℝ)⁻¹) • (∑ τ ∈ Finset.Icc (t + 1) (t + T),
        ((r x₁ τ - r_av x₁) - (r x₂ τ - r_av x₂)))‖ ≤ ε * ‖x₁ - x₂‖ := by
  intro r r_av ε hε
  set δ : ℝ := ε / ((Fintype.card ι : ℝ) * Lφ + 1)
  have hden : 0 < (Fintype.card ι : ℝ) * Lφ + 1 := by positivity
  have hδ : 0 < δ := div_pos hε hden
  have havg' : ∀ j : ι, ∃ T₀ : ℕ, 1 ≤ T₀ ∧ ∀ T ≥ T₀, ∀ t : ℕ,
      |((T : ℝ)⁻¹) * (∑ τ ∈ Finset.Icc (t + 1) (t + T), s j τ) - s_av j| < δ := fun j ↦ by
    have hj := havg j; rw [hasUniformTimeAvg_def] at hj; exact hj δ hδ
  choose T_fn hT_ge hT_bound using havg'
  refine ⟨max 1 (Finset.univ.sup T_fn), le_max_left 1 _, fun T hT t x₁ x₂ ↦ ?_⟩
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hcard : (Finset.Icc (t + 1) (t + T)).card = T := by rw [Nat.card_Icc]; omega
  have hrew : ((T : ℝ)⁻¹) • (∑ τ ∈ Finset.Icc (t + 1) (t + T),
        ((r x₁ τ - r_av x₁) - (r x₂ τ - r_av x₂))) =
      ∑ j : ι, (((T : ℝ)⁻¹) * (∑ τ ∈ Finset.Icc (t + 1) (t + T), s j τ) - s_av j) •
        (φ j x₁ - φ j x₂) := by
    have hinner : ∀ τ, (r x₁ τ - r_av x₁) - (r x₂ τ - r_av x₂) =
        ∑ j : ι, (s j τ - s_av j) • (φ j x₁ - φ j x₂) := fun τ ↦ by
      dsimp only [r, r_av]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [← sub_smul, ← sub_smul, ← smul_sub]
    simp_rw [hinner]; rw [Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_smul, smul_smul]; congr 1
    rw [Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul, mul_sub,
      ← mul_assoc, inv_mul_cancel₀ hT_ne, one_mul]
  rw [hrew]
  calc ‖∑ j : ι, (((T : ℝ)⁻¹) * (∑ τ ∈ Finset.Icc (t + 1) (t + T), s j τ) - s_av j) •
          (φ j x₁ - φ j x₂)‖
      ≤ ∑ j : ι, ‖(((T : ℝ)⁻¹) * (∑ τ ∈ Finset.Icc (t + 1) (t + T), s j τ) - s_av j) •
          (φ j x₁ - φ j x₂)‖ := norm_sum_le _ _
    _ ≤ ∑ _j : ι, δ * (Lφ * ‖x₁ - x₂‖) := Finset.sum_le_sum fun j _ ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        have hTj := le_trans (le_trans (Finset.le_sup (Finset.mem_univ j)) (le_max_right 1 _)) hT
        exact mul_le_mul (le_of_lt (hT_bound j T hTj t)) (hφ_lip j x₁ x₂) (norm_nonneg _)
          (le_of_lt hδ)
    _ = ((Fintype.card ι : ℝ) * Lφ) * δ * ‖x₁ - x₂‖ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    _ ≤ ε * ‖x₁ - x₂‖ := mul_le_mul_of_nonneg_right (by
        calc ((Fintype.card ι : ℝ) * Lφ) * δ ≤ ((Fintype.card ι : ℝ) * Lφ + 1) * δ := by
              gcongr; linarith
          _ = ε := mul_div_cancel₀ ε (ne_of_gt hden)) (norm_nonneg _)

/-- Exact finite-window telescoping identity for the discrete averaging corrector `u_T`. -/
private lemma avg_corrector_telescope {E : Type*} [AddCommGroup E] [Module ℝ E]
    (d : ℕ → E) {T : ℕ} (hT : 1 ≤ T) (t : ℕ) :
    let u : ℕ → E := fun s ↦
      ((T : ℝ)⁻¹) • ∑ k ∈ Finset.range T, ((T - k : ℕ) : ℝ) • d (s + k)
    u (t + 1) - u t =
      ((T : ℝ)⁻¹) • (∑ τ ∈ Finset.Icc (t + 1) (t + T), d τ) - d t := by
  intro u
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T ≠ 0)
  have hT_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero m)
  have hsum_diff :
      (∑ k ∈ Finset.range (m + 1), ((m + 1 - k : ℕ) : ℝ) • d (t + 1 + k)) -
        (∑ k ∈ Finset.range (m + 1), ((m + 1 - k : ℕ) : ℝ) • d (t + k)) =
      (∑ k ∈ Finset.range (m + 1), d (t + 1 + k)) - ((m + 1 : ℕ) : ℝ) • d t := by
    rw [Finset.sum_range_succ (fun k ↦ ((m + 1 - k : ℕ) : ℝ) • d (t + 1 + k)) m,
      Finset.sum_range_succ' (fun k ↦ ((m + 1 - k : ℕ) : ℝ) • d (t + k)) m,
      Finset.sum_range_succ (fun k ↦ d (t + 1 + k)) m]
    have hmid :
        (∑ k ∈ Finset.range m, ((m + 1 - k : ℕ) : ℝ) • d (t + 1 + k)) -
          (∑ k ∈ Finset.range m, ((m + 1 - (k + 1) : ℕ) : ℝ) • d (t + (k + 1))) =
        ∑ k ∈ Finset.range m, d (t + 1 + k) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k < m := Finset.mem_range.1 hk
      have hcoef : ((m + 1 - k : ℕ) : ℝ) - ((m - k : ℕ) : ℝ) = 1 := by
        rw [show m + 1 - k = (m - k) + 1 by omega, Nat.cast_add, Nat.cast_one]; ring
      rw [show t + (k + 1) = t + 1 + k by omega, show m + 1 - (k + 1) = m - k by omega,
        ← sub_smul, hcoef, one_smul]
    rw [show ((m + 1 - m : ℕ) : ℝ) • d (t + 1 + m) = d (t + 1 + m) by
        rw [show m + 1 - m = 1 by omega, Nat.cast_one, one_smul],
      Nat.sub_zero, Nat.add_zero, ← hmid]; abel
  have hIcc : ∑ k ∈ Finset.range (m + 1), d (t + 1 + k) =
      ∑ τ ∈ Finset.Icc (t + 1) (t + (m + 1)), d τ :=
    Finset.sum_bij (fun k _ ↦ t + 1 + k)
      (fun k hk ↦ Finset.mem_Icc.2 (by have := Finset.mem_range.1 hk; omega))
      (fun _ _ _ _ h ↦ by omega)
      (fun τ hτ ↦ ⟨τ - (t + 1), Finset.mem_range.2 (by have := Finset.mem_Icc.1 hτ; omega),
        by have := Finset.mem_Icc.1 hτ; omega⟩)
      (fun _ _ ↦ rfl)
  dsimp only [u]
  rw [← smul_sub, hsum_diff, hIcc, smul_sub, smul_smul, inv_mul_cancel₀ hT_ne, one_smul]

/-- Discrete-time averaging theorem for quadratic Lyapunov functions via a finite-window
telescoping corrector `W(γ, x, t) = (1/2) ⟪x, S x⟫ + γ ⟪S x, u_T(x, t)⟫`. -/
theorem discrete_averaging_quadratic {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r : E → ℕ → E} {r_av : E → E} {Lr : ℝ}
    (hr_zero : ∀ t, r 0 t = 0) (hrav_zero : r_av 0 = 0)
    (hLr : 0 < Lr)
    (hr_lip : ∀ x₁ x₂ t, ‖r x₁ t - r x₂ t‖ ≤ Lr * ‖x₁ - x₂‖)
    (hrav_lip : ∀ x₁ x₂, ‖r_av x₁ - r_av x₂‖ ≤ Lr * ‖x₁ - x₂‖)
    (havg : ∀ ε > 0, ∃ T₀ : ℕ, 1 ≤ T₀ ∧ ∀ T ≥ T₀, ∀ t : ℕ, ∀ x₁ x₂ : E,
      ‖((T : ℝ)⁻¹) • (∑ τ ∈ Finset.Icc (t + 1) (t + T),
        ((r x₁ τ - r_av x₁) - (r x₂ τ - r_av x₂)))‖ ≤ ε * ‖x₁ - x₂‖)
    {S : E →ₗ[ℝ] E} {β₁ β₂ β₃ LS : ℝ}
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hβ₃ : 0 < β₃) (hLS : 0 < LS)
    (hS_symm : ∀ x y, ⟪x, S y⟫ = ⟪S x, y⟫)
    (hS_norm : ∀ x, ‖S x‖ ≤ LS * ‖x‖)
    (hS_bounds : ∀ x, β₁ * ‖x‖ ^ 2 ≤ (1 / 2) * ⟪x, S x⟫ ∧ (1 / 2) * ⟪x, S x⟫ ≤ β₂ * ‖x‖ ^ 2)
    (hS_dec : ∀ x, ⟪S x, r_av x⟫ ≤ -β₃ * ‖x‖ ^ 2) :
    ∃ γbar₁ > 0, ∃ W : ℝ → E → ℕ → ℝ, ∃ c₁ c₂ c₃ c₄ : ℝ,
      0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ 0 < c₄ ∧
      (∀ γ ∈ Set.Ioo 0 γbar₁, ∀ x t, c₁ * ‖x‖ ^ 2 ≤ W γ x t ∧ W γ x t ≤ c₂ * ‖x‖ ^ 2) ∧
      (∀ γ ∈ Set.Ioo 0 γbar₁, ∀ x t,
        W γ (x + γ • r x t) (t + 1) - W γ x t ≤ -c₃ * γ * ‖x‖ ^ 2) ∧
      (∀ γ ∈ Set.Ioo 0 γbar₁, ∀ x₁ x₂ t,
        |W γ x₁ t - W γ x₂ t| ≤ c₄ * ‖x₁ - x₂‖ * (‖x₁‖ + ‖x₂‖)) := by
  set ε : ℝ := β₃ / (4 * LS)
  rcases havg ε (div_pos hβ₃ (by positivity)) with ⟨T, hT_ge, hT_bound⟩
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 (by omega)
  let d : E → ℕ → E := fun x τ ↦ r x τ - r_av x
  let u : E → ℕ → E := fun x t ↦
    ((T : ℝ)⁻¹) • ∑ k ∈ Finset.range T, ((T - k : ℕ) : ℝ) • d x (t + k)
  let W : ℝ → E → ℕ → ℝ := fun γ x t ↦ (1 / 2) * ⟪x, S x⟫ + γ * ⟪S x, u x t⟫
  have hd_lip : ∀ x₁ x₂ τ, ‖d x₁ τ - d x₂ τ‖ ≤ 2 * Lr * ‖x₁ - x₂‖ := fun x₁ x₂ τ ↦ by
    rw [show d x₁ τ - d x₂ τ = (r x₁ τ - r x₂ τ) - (r_av x₁ - r_av x₂) by simp only [d]; abel]
    linarith only [norm_sub_le (r x₁ τ - r x₂ τ) (r_av x₁ - r_av x₂),
      hr_lip x₁ x₂ τ, hrav_lip x₁ x₂]
  set Lu : ℝ := 2 * Lr * (T : ℝ)
  have hLu : 0 < Lu := by positivity
  have hu_lip : ∀ x₁ x₂ t, ‖u x₁ t - u x₂ t‖ ≤ Lu * ‖x₁ - x₂‖ := fun x₁ x₂ t ↦ by
    have hsub : u x₁ t - u x₂ t = ((T : ℝ)⁻¹) • ∑ k ∈ Finset.range T,
        ((T - k : ℕ) : ℝ) • (d x₁ (t + k) - d x₂ (t + k)) := by
      dsimp only [u]; rw [← smul_sub, ← Finset.sum_sub_distrib]
      exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ by rw [← smul_sub])
    rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (le_of_lt hT_pos))]
    calc (T : ℝ)⁻¹ * ‖∑ k ∈ Finset.range T, ((T - k : ℕ) : ℝ) • (d x₁ (t + k) - d x₂ (t + k))‖
        ≤ (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T,
            ‖((T - k : ℕ) : ℝ) • (d x₁ (t + k) - d x₂ (t + k))‖ := by
          gcongr; exact norm_sum_le _ _
      _ ≤ (T : ℝ)⁻¹ * ∑ _k ∈ Finset.range T, (T : ℝ) * (2 * Lr * ‖x₁ - x₂‖) := by
          gcongr with k _
          rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
          exact mul_le_mul (Nat.cast_le.2 (Nat.sub_le T k)) (hd_lip x₁ x₂ (t + k))
            (norm_nonneg _) (le_of_lt hT_pos)
      _ = Lu * ‖x₁ - x₂‖ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          simp only [Lu]; field_simp [ne_of_gt hT_pos]
  have hu_norm : ∀ x t, ‖u x t‖ ≤ Lu * ‖x‖ := fun x t ↦ by
    simpa [show u 0 t = 0 by simp [u, d, hr_zero, hrav_zero]] using hu_lip x 0 t
  have havg_zero : ∀ t x,
      ‖((T : ℝ)⁻¹) • (∑ τ ∈ Finset.Icc (t + 1) (t + T), d x τ)‖ ≤ ε * ‖x‖ := fun t x ↦ by
    simpa [d, hr_zero, hrav_zero] using hT_bound T le_rfl t x 0
  set R : ℝ := (1 / 2) * LS * Lr ^ 2 + LS * Lu * Lr + LS * Lu * Lr * (1 + Lr)
  have hR : 0 < R := by positivity
  set γbar₁ : ℝ := min 1 (min (β₁ / (2 * LS * Lu)) (β₃ / (4 * R)))
  have hγbar₁ : 0 < γbar₁ := by
    simp only [γbar₁, lt_min_iff]; exact ⟨zero_lt_one, by positivity, by positivity⟩
  refine ⟨γbar₁, hγbar₁, W, β₁ / 2, β₂ + β₁ / 2, β₃ / 2, (1 / 2) * LS + LS * Lu,
    by positivity, by positivity, by positivity, by positivity, ?_, ?_, ?_⟩
  · intro γ hγ x t
    have hγ_pert : γ * LS * Lu ≤ β₁ / 2 := by
      have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * LS * Lu)).1 <| le_of_lt <|
        lt_of_lt_of_le hγ.2 <| le_trans (min_le_right _ _) (min_le_left _ _)
      linarith only [h]
    have hcorr : |γ * ⟪S x, u x t⟫| ≤ (β₁ / 2) * ‖x‖ ^ 2 := by
      rw [abs_mul, abs_of_pos hγ.1]
      calc γ * |⟪S x, u x t⟫| ≤ γ * ((LS * ‖x‖) * (Lu * ‖x‖)) := mul_le_mul_of_nonneg_left
            (le_trans (abs_real_inner_le_norm _ _)
              (mul_le_mul (hS_norm x) (hu_norm x t) (norm_nonneg _) (by positivity)))
            (le_of_lt hγ.1)
        _ = (γ * LS * Lu) * ‖x‖ ^ 2 := by ring
        _ ≤ (β₁ / 2) * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hγ_pert (sq_nonneg _)
    have habs := abs_le.1 hcorr; have hSbd := hS_bounds x; dsimp only [W]
    exact ⟨by linarith only [hSbd.1, habs.1], by linarith only [hSbd.2, habs.2]⟩
  · intro γ hγ x t
    have hγ_pos : 0 < γ := hγ.1
    have hγ_le_one : γ ≤ 1 := le_of_lt (lt_of_lt_of_le hγ.2 (min_le_left _ _))
    have hγ_R : R * γ ≤ β₃ / 4 := by
      have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * R)).1 <| le_of_lt <|
        lt_of_lt_of_le hγ.2 <| le_trans (min_le_right _ _) (min_le_right _ _)
      linarith only [h]
    set x' : E := x + γ • r x t
    have hr_norm : ‖r x t‖ ≤ Lr * ‖x‖ := by simpa [hr_zero t] using hr_lip x 0 t
    have hx'_diff : ‖x' - x‖ ≤ γ * Lr * ‖x‖ := by
      rw [show x' - x = γ • r x t by simp only [x']; abel, norm_smul,
        Real.norm_of_nonneg (le_of_lt hγ_pos)]
      linarith only [mul_le_mul_of_nonneg_left hr_norm (le_of_lt hγ_pos)]
    have hx'_norm : ‖x'‖ ≤ (1 + Lr) * ‖x‖ := by
      have htri : ‖x'‖ ≤ ‖x‖ + ‖x' - x‖ := by
        simpa [add_sub_cancel] using norm_add_le x (x' - x)
      linarith only [htri, hx'_diff,
        mul_le_mul_of_nonneg_right hγ_le_one (show 0 ≤ Lr * ‖x‖ by positivity)]
    have hquad_diff : (1 / 2) * ⟪x', S x'⟫ - (1 / 2) * ⟪x, S x⟫ =
        γ * ⟪S x, r x t⟫ + (1 / 2) * γ ^ 2 * ⟪r x t, S (r x t)⟫ := by
      rw [show S x' = S x + γ • S (r x t) by simp only [x', map_add, map_smul]]
      simp only [x', inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
      rw [hS_symm x (r x t), real_inner_comm (r x t) (S x)]; ring
    have hcorr_diff : γ * ⟪S x', u x' (t + 1)⟫ - γ * ⟪S x, u x t⟫ =
        γ * ⟪S x, u x (t + 1) - u x t⟫ + γ * ⟪S x, u x' (t + 1) - u x (t + 1)⟫ +
          γ * ⟪S (x' - x), u x' (t + 1)⟫ := by
      rw [show S x' = S x + S (x' - x) by rw [← map_add]; congr 1; abel,
        inner_add_left, inner_sub_right, inner_sub_right]; ring
    have hlead : γ * ⟪S x, r x t⟫ + γ * ⟪S x, u x (t + 1) - u x t⟫ =
        γ * ⟪S x, r_av x⟫ +
          γ * ⟪S x, ((T : ℝ)⁻¹) • (∑ τ ∈ Finset.Icc (t + 1) (t + T), d x τ)⟫ := by
      rw [avg_corrector_telescope (d x) hT_ge t, ← mul_add, ← inner_add_right]
      rw [show r x t + (((T : ℝ)⁻¹) • (∑ τ ∈ Finset.Icc (t + 1) (t + T), d x τ) - d x t) =
        r_av x + ((T : ℝ)⁻¹) • (∑ τ ∈ Finset.Icc (t + 1) (t + T), d x τ) by simp only [d]; abel]
      rw [inner_add_right, mul_add]
    have hb_avg : γ * ⟪S x, ((T : ℝ)⁻¹) • (∑ τ ∈ Finset.Icc (t + 1) (t + T), d x τ)⟫ ≤
        (β₃ / 4) * γ * ‖x‖ ^ 2 := by
      calc γ * ⟪S x, ((T : ℝ)⁻¹) • (∑ τ ∈ Finset.Icc (t + 1) (t + T), d x τ)⟫
          ≤ γ * ((LS * ‖x‖) * (ε * ‖x‖)) := mul_le_mul_of_nonneg_left
            (le_trans (real_inner_le_norm _ _)
              (mul_le_mul (hS_norm x) (havg_zero t x) (norm_nonneg _) (by positivity)))
            (le_of_lt hγ_pos)
        _ = (β₃ / 4) * γ * ‖x‖ ^ 2 := by simp only [ε]; field_simp [ne_of_gt hLS]
    have hb_rem1 : (1 / 2) * γ ^ 2 * ⟪r x t, S (r x t)⟫ ≤
        ((1 / 2) * LS * Lr ^ 2) * γ ^ 2 * ‖x‖ ^ 2 := by
      have h := mul_le_mul_of_nonneg_left (le_trans (real_inner_le_norm _ _)
        (mul_le_mul hr_norm (le_trans (hS_norm (r x t))
          (mul_le_mul_of_nonneg_left hr_norm (le_of_lt hLS))) (norm_nonneg _) (by positivity)))
        (show 0 ≤ (1 / 2) * γ ^ 2 by positivity)
      linarith only [h]
    have hb_rem2 : γ * ⟪S x, u x' (t + 1) - u x (t + 1)⟫ ≤ (LS * Lu * Lr) * γ ^ 2 * ‖x‖ ^ 2 := by
      have h := mul_le_mul_of_nonneg_left (le_trans (real_inner_le_norm _ _)
        (mul_le_mul (hS_norm x) (le_trans (hu_lip x' x (t + 1))
          (mul_le_mul_of_nonneg_left hx'_diff (le_of_lt hLu))) (norm_nonneg _) (by positivity)))
        (le_of_lt hγ_pos)
      linarith only [h]
    have hb_rem3 : γ * ⟪S (x' - x), u x' (t + 1)⟫ ≤
        (LS * Lu * Lr * (1 + Lr)) * γ ^ 2 * ‖x‖ ^ 2 := by
      have h := mul_le_mul_of_nonneg_left (le_trans (real_inner_le_norm _ _)
        (mul_le_mul (le_trans (hS_norm (x' - x))
          (mul_le_mul_of_nonneg_left hx'_diff (le_of_lt hLS)))
          (le_trans (hu_norm x' (t + 1)) (mul_le_mul_of_nonneg_left hx'_norm (le_of_lt hLu)))
          (norm_nonneg _) (by positivity))) (le_of_lt hγ_pos)
      linarith only [h]
    have hdec_av := mul_le_mul_of_nonneg_left (hS_dec x) (le_of_lt hγ_pos)
    have hrem := mul_le_mul_of_nonneg_right hγ_R (show 0 ≤ γ * ‖x‖ ^ 2 by positivity)
    rw [show W γ x' (t + 1) - W γ x t = ((1 / 2) * ⟪x', S x'⟫ - (1 / 2) * ⟪x, S x⟫) +
        (γ * ⟪S x', u x' (t + 1)⟫ - γ * ⟪S x, u x t⟫) by dsimp only [W]; ring,
      hquad_diff, hcorr_diff]
    simp only [R] at hrem
    linarith only [hlead, hdec_av, hb_avg, hb_rem1, hb_rem2, hb_rem3, hrem]
  · intro γ hγ x₁ x₂ t
    have hγ_le_one : γ ≤ 1 := le_of_lt (lt_of_lt_of_le hγ.2 (min_le_left _ _))
    have hpart1 : |(1 / 2) * ⟪x₁, S x₁⟫ - (1 / 2) * ⟪x₂, S x₂⟫| ≤
        (1 / 2) * LS * ‖x₁ - x₂‖ * (‖x₁‖ + ‖x₂‖) := by
      rw [show (1 / 2) * ⟪x₁, S x₁⟫ - (1 / 2) * ⟪x₂, S x₂⟫ =
          (1 / 2) * ⟪x₁ - x₂, S (x₁ + x₂)⟫ by
            rw [map_add, inner_sub_left, inner_add_right, inner_add_right,
              show ⟪x₂, S x₁⟫ = ⟪x₁, S x₂⟫ by rw [real_inner_comm, hS_symm]]; ring,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hSadd := le_trans (hS_norm (x₁ + x₂))
        (mul_le_mul_of_nonneg_left (norm_add_le x₁ x₂) (le_of_lt hLS))
      have h := mul_le_mul_of_nonneg_left
        (le_trans (abs_real_inner_le_norm (x₁ - x₂) (S (x₁ + x₂)))
          (mul_le_mul_of_nonneg_left hSadd (norm_nonneg (x₁ - x₂))))
        (by norm_num : (0 : ℝ) ≤ 1 / 2)
      linarith only [h]
    have hpart2 : |γ * ⟪S x₁, u x₁ t⟫ - γ * ⟪S x₂, u x₂ t⟫| ≤
        LS * Lu * ‖x₁ - x₂‖ * (‖x₁‖ + ‖x₂‖) := by
      rw [show γ * ⟪S x₁, u x₁ t⟫ - γ * ⟪S x₂, u x₂ t⟫ =
          γ * (⟪S (x₁ - x₂), u x₁ t⟫ + ⟪S x₂, u x₁ t - u x₂ t⟫) by
            rw [map_sub, inner_sub_left, inner_sub_right]; ring,
        abs_mul, abs_of_pos hγ.1]
      have hb1 := le_trans (abs_real_inner_le_norm (S (x₁ - x₂)) (u x₁ t))
        (mul_le_mul (hS_norm (x₁ - x₂)) (hu_norm x₁ t) (norm_nonneg _) (by positivity))
      have hb2 := le_trans (abs_real_inner_le_norm (S x₂) (u x₁ t - u x₂ t))
        (mul_le_mul (hS_norm x₂) (hu_lip x₁ x₂ t) (norm_nonneg _) (by positivity))
      have hsum : |⟪S (x₁ - x₂), u x₁ t⟫ + ⟪S x₂, u x₁ t - u x₂ t⟫| ≤
          LS * Lu * ‖x₁ - x₂‖ * (‖x₁‖ + ‖x₂‖) := by
        linarith only [abs_add_le ⟪S (x₁ - x₂), u x₁ t⟫ ⟪S x₂, u x₁ t - u x₂ t⟫, hb1, hb2]
      simpa using mul_le_mul hγ_le_one hsum (abs_nonneg _) zero_le_one
    rw [show W γ x₁ t - W γ x₂ t = ((1 / 2) * ⟪x₁, S x₁⟫ - (1 / 2) * ⟪x₂, S x₂⟫) +
      (γ * ⟪S x₁, u x₁ t⟫ - γ * ⟪S x₂, u x₂ t⟫) by dsimp only [W]; ring]
    linarith only [abs_add_le ((1 / 2) * ⟪x₁, S x₁⟫ - (1 / 2) * ⟪x₂, S x₂⟫)
      (γ * ⟪S x₁, u x₁ t⟫ - γ * ⟪S x₂, u x₂ t⟫), hpart1, hpart2]

end
end

end Papers.arxiv_2309_14142
