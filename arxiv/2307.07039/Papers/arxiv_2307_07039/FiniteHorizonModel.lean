module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Eleni Zavrakli, Andrew Parnell, Andrew Dickson, and Subhrakanti Dey, "Data-driven Linear Quadratic
Tracking based Temperature Control of a Big Area Additive Manufacturing System", arXiv:2307.07039,
https://arxiv.org/abs/2307.07039v1. Original paper copyright (c) 2023 the authors, licensed under CC
BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2307_07039/README.md. -/

public import PaperLib.Optimization.Control.Riccati.Basic

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.LinearAlgebra.Matrix.Symmetric

/-!
# Finite-Horizon and Discounted Infinite-Horizon LQT Models

Discrete-time linear time-invariant (LTI) state dynamics, finite-horizon linear quadratic tracking
(LQT) performance index, and discounted infinite-horizon LQT performance index over $\mathbb{R}$.

## Main declarations

- `Papers.arxiv_2307_07039.lqtStateTrajectory`,
  `Papers.arxiv_2307_07039.eq_lqtStateTrajectory_of_init_of_step`: time-shifted LTI state
  trajectory $x(t + 1) = A x(t) + B u(t)$ ($t \ge t_0$) and uniqueness on $[t_0, T]$.
- `Papers.arxiv_2307_07039.lqtFiniteCost`,
  `Papers.arxiv_2307_07039.lqtFiniteCost_eq_sum_Ico`,
  `Papers.arxiv_2307_07039.lqtFiniteCost_zero_init_zero_ref`: finite-horizon LQT cost
  $V_f(x, r, u)$ on $\{t_0 + 1, \dots, T\}$, reindexing to $[t_0, T)$, and reduction to
  `Matrix.lqrFiniteCost`.
- `Papers.arxiv_2307_07039.lqtInfiniteCostStage`,
  `Papers.arxiv_2307_07039.lqtInfiniteCost`,
  `Papers.arxiv_2307_07039.summable_lqtInfiniteCostStage_of_le`,
  `Papers.arxiv_2307_07039.lqtInfiniteCost_le_div_one_sub`: discounted infinite-horizon LQT
  cost $V_{\mathrm{inf}}(x, r, u)$ and `Summable` / `HasSum` APIs.

## Source correspondence

- `\label{section_model}`:
  - `\label{sys1}`: `Papers.arxiv_2307_07039.lqtStateTrajectory`,
    `Papers.arxiv_2307_07039.lqtStateTrajectory_at_init`,
    `Papers.arxiv_2307_07039.lqtStateTrajectory_succ_of_ge`,
    `Papers.arxiv_2307_07039.lqtStateTrajectory_zero`,
    `Papers.arxiv_2307_07039.eq_lqtStateTrajectory_of_init_of_step`.
  - `\label{perf_index1}`: `Papers.arxiv_2307_07039.lqtFiniteCost`,
    `Papers.arxiv_2307_07039.lqtFiniteCost_eq_sum_Ico`,
    `Papers.arxiv_2307_07039.lqtFiniteCost_of_le`,
    `Papers.arxiv_2307_07039.lqtFiniteCost_zero_init_zero_ref`.
  - `\label{perf_index2}`: `Papers.arxiv_2307_07039.lqtInfiniteCostStage`,
    `Papers.arxiv_2307_07039.lqtInfiniteCost`,
    `Papers.arxiv_2307_07039.hasSum_lqtInfiniteCost`,
    `Papers.arxiv_2307_07039.sum_range_le_lqtInfiniteCost`,
    `Papers.arxiv_2307_07039.summable_lqtInfiniteCostStage_of_le`,
    `Papers.arxiv_2307_07039.lqtInfiniteCost_le_div_one_sub`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_07039

open Matrix
open scoped Matrix

section PrivateHelpers
private lemma posSemidef_quad_nonneg {m : Type*} [Fintype m] {S : Matrix m m ℝ}
    (hS : S.PosSemidef) (v : m → ℝ) : 0 ≤ v ⬝ᵥ (S *ᵥ v) := by
  simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg v
end PrivateHelpers

/-! ### Time-shifted discrete-time linear state trajectories -/

section StateTrajectory
variable {n m : Type*} [Fintype n] [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)

/-- Discrete-time state trajectory starting from $x(t_0) = x_0$ and evolving via
$x(t + 1) = A x(t) + B u(t)$ for $t \ge t_0$ (with $x(t) = x_0$ for $t \le t_0$). -/
def lqtStateTrajectory (t₀ : ℕ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) (t : ℕ) : n → ℝ :=
  controlTrajectory A B x₀ (fun k ↦ u (t₀ + k)) (t - t₀)

/-- Definitional expression of `Papers.arxiv_2307_07039.lqtStateTrajectory` via
`Matrix.controlTrajectory`. -/
theorem lqtStateTrajectory_def (t₀ : ℕ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) (t : ℕ) :
    lqtStateTrajectory A B t₀ x₀ u t = controlTrajectory A B x₀ (fun k ↦ u (t₀ + k)) (t - t₀) :=
  rfl

/-- For $t \le t_0$, `Papers.arxiv_2307_07039.lqtStateTrajectory` equals the initial state
$x_0$. -/
theorem lqtStateTrajectory_of_le {t₀ : ℕ} (x₀ : n → ℝ) (u : ℕ → m → ℝ) {t : ℕ} (ht : t ≤ t₀) :
    lqtStateTrajectory A B t₀ x₀ u t = x₀ := by
  rw [lqtStateTrajectory_def, Nat.sub_eq_zero_of_le ht, controlTrajectory_zero]

/-- At initial time $t_0$, `Papers.arxiv_2307_07039.lqtStateTrajectory` evaluates to $x_0$. -/
@[simp, grind =]
lemma lqtStateTrajectory_at_init (t₀ : ℕ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) :
    lqtStateTrajectory A B t₀ x₀ u t₀ = x₀ :=
  lqtStateTrajectory_of_le A B x₀ u le_rfl

/-- One-step LTI state transition $x(t + 1) = A x(t) + B u(t)$ for $t \ge t_0$. -/
@[simp, grind =]
lemma lqtStateTrajectory_succ_of_ge {t₀ : ℕ} (x₀ : n → ℝ) (u : ℕ → m → ℝ) {t : ℕ} (ht : t₀ ≤ t) :
    lqtStateTrajectory A B t₀ x₀ u (t + 1) =
      A *ᵥ lqtStateTrajectory A B t₀ x₀ u t + B *ᵥ u t := by
  rw [lqtStateTrajectory_def, lqtStateTrajectory_def, Nat.succ_sub ht, controlTrajectory_succ,
    Nat.add_sub_of_le ht]

/-- At $t_0 = 0$, `Papers.arxiv_2307_07039.lqtStateTrajectory` recovers
`Matrix.controlTrajectory`. -/
@[simp, grind =]
lemma lqtStateTrajectory_zero (x₀ : n → ℝ) (u : ℕ → m → ℝ) (t : ℕ) :
    lqtStateTrajectory A B 0 x₀ u t = controlTrajectory A B x₀ u t := by
  simp [lqtStateTrajectory_def]

end StateTrajectory

section StateTrajectoryUnique
variable {n m : Type*} [Fintype n] [Fintype m] {A : Matrix n n ℝ} {B : Matrix n m ℝ}

/-- Causality of `Papers.arxiv_2307_07039.lqtStateTrajectory`: $x(t)$ depends only on $u(k)$
for $t_0 \le k < t$. -/
theorem lqtStateTrajectory_congr {t₀ : ℕ} {x₀ : n → ℝ} {u v : ℕ → m → ℝ} {t : ℕ}
    (huv : ∀ k, t₀ ≤ k → k < t → u k = v k) :
    lqtStateTrajectory A B t₀ x₀ u t = lqtStateTrajectory A B t₀ x₀ v t :=
  controlTrajectory_congr fun j hj ↦ huv (t₀ + j) (Nat.le_add_right t₀ j) (by omega)

/-- Uniqueness of discrete-time state trajectories on $[t_0, T]$: any $x : \mathbb{N} \to
\mathbb{R}^n$ with $x(t_0) = x_0$ and $x(s + 1) = A x(s) + B u(s)$ for $t_0 \le s < T$ agrees with
`Papers.arxiv_2307_07039.lqtStateTrajectory` for all $t_0 \le t \le T$. -/
theorem eq_lqtStateTrajectory_of_init_of_step {t₀ T : ℕ} {x₀ : n → ℝ} {u : ℕ → m → ℝ}
    {x : ℕ → n → ℝ} (hx₀ : x t₀ = x₀)
    (hstep : ∀ s, t₀ ≤ s → s < T → x (s + 1) = A *ᵥ x s + B *ᵥ u s) {t : ℕ}
    (ht₀ : t₀ ≤ t) (htT : t ≤ T) : x t = lqtStateTrajectory A B t₀ x₀ u t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht₀; clear ht₀
  induction k with
  | zero => simpa using hx₀
  | succ k ih =>
    have hlt : t₀ + k < T := by omega
    rw [← Nat.add_assoc, hstep (t₀ + k) (Nat.le_add_right t₀ k) hlt,
      lqtStateTrajectory_succ_of_ge A B x₀ u (Nat.le_add_right t₀ k), ih (Nat.le_of_lt hlt)]

end StateTrajectoryUnique

/-! ### Finite-horizon LQT performance index -/

section FiniteCost
variable {n m : Type*} [Fintype n] [Fintype m]
variable (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)

/-- Finite-horizon LQT performance index $V_f(x, r, u)$ summed over $t \in [t_0 + 1, T]$. -/
def lqtFiniteCost (t₀ T : ℕ) (x₀ : n → ℝ) (r : ℕ → n → ℝ) (u : ℕ → m → ℝ) : ℝ :=
  ∑ t ∈ Finset.Icc (t₀ + 1) T,
    ((lqtStateTrajectory A B t₀ x₀ u t - r t) ⬝ᵥ
        (Q *ᵥ (lqtStateTrajectory A B t₀ x₀ u t - r t)) + u (t - 1) ⬝ᵥ (R *ᵥ u (t - 1)))

/-- Definitional sum formula for `Papers.arxiv_2307_07039.lqtFiniteCost` over
`Finset.Icc (t₀ + 1) T`. -/
theorem lqtFiniteCost_def (t₀ T : ℕ) (x₀ : n → ℝ) (r : ℕ → n → ℝ) (u : ℕ → m → ℝ) :
    lqtFiniteCost A B Q R t₀ T x₀ r u =
      ∑ t ∈ Finset.Icc (t₀ + 1) T,
        ((lqtStateTrajectory A B t₀ x₀ u t - r t) ⬝ᵥ
            (Q *ᵥ (lqtStateTrajectory A B t₀ x₀ u t - r t)) + u (t - 1) ⬝ᵥ (R *ᵥ u (t - 1))) :=
  rfl

/-- Reindexing of `Papers.arxiv_2307_07039.lqtFiniteCost` to the control-time interval
`Finset.Ico t₀ T`. -/
theorem lqtFiniteCost_eq_sum_Ico (t₀ T : ℕ) (x₀ : n → ℝ) (r : ℕ → n → ℝ) (u : ℕ → m → ℝ) :
    lqtFiniteCost A B Q R t₀ T x₀ r u =
      ∑ t ∈ Finset.Ico t₀ T,
        ((lqtStateTrajectory A B t₀ x₀ u (t + 1) - r (t + 1)) ⬝ᵥ
            (Q *ᵥ (lqtStateTrajectory A B t₀ x₀ u (t + 1) - r (t + 1))) + u t ⬝ᵥ (R *ᵥ u t)) := by
  rw [lqtFiniteCost_def]
  refine Finset.sum_bij (fun s _ ↦ s - 1)
    (fun s hs ↦ by simp only [Finset.mem_Icc, Finset.mem_Ico] at hs ⊢; omega)
    (fun s₁ hs₁ s₂ hs₂ _ ↦ by simp only [Finset.mem_Icc] at hs₁ hs₂; omega)
    (fun t ht ↦ ⟨t + 1, Finset.mem_Icc.mpr (by simp only [Finset.mem_Ico] at ht; omega), rfl⟩)
    fun s hs ↦ ?_
  simp only [Finset.mem_Icc] at hs; rw [show s - 1 + 1 = s by omega]

/-- When $T \le t_0$, the tracking window is empty and `Papers.arxiv_2307_07039.lqtFiniteCost`
vanishes. -/
theorem lqtFiniteCost_of_le {t₀ T : ℕ} (x₀ : n → ℝ) (r : ℕ → n → ℝ) (u : ℕ → m → ℝ)
    (hT : T ≤ t₀) : lqtFiniteCost A B Q R t₀ T x₀ r u = 0 := by
  rw [lqtFiniteCost_eq_sum_Ico, Finset.Ico_eq_empty_of_le hT, Finset.sum_empty]

@[simp, grind =]
lemma lqtFiniteCost_self (t₀ : ℕ) (x₀ : n → ℝ) (r : ℕ → n → ℝ) (u : ℕ → m → ℝ) :
    lqtFiniteCost A B Q R t₀ t₀ x₀ r u = 0 :=
  lqtFiniteCost_of_le A B Q R x₀ r u le_rfl

/-- At $t_0 = 0$ and $r = 0$, `Papers.arxiv_2307_07039.lqtFiniteCost` equals
`Matrix.lqrFiniteCost` with terminal weight $P_f = Q$ minus $x_0^\top Q x_0$. -/
theorem lqtFiniteCost_zero_init_zero_ref (T : ℕ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) :
    lqtFiniteCost A B Q R 0 T x₀ 0 u = lqrFiniteCost A B Q R Q T x₀ u - x₀ ⬝ᵥ (Q *ᵥ x₀) := by
  rw [lqtFiniteCost_eq_sum_Ico, Nat.Ico_zero_eq_range]
  induction T with
  | zero => simp [lqrFiniteCost_zero]
  | succ T ih =>
    rw [Finset.sum_range_succ, ih, lqrFiniteCost_succ, lqrFiniteCost_def]
    simp only [lqtStateTrajectory_zero, Pi.zero_apply, sub_zero]; ring

end FiniteCost

section FiniteCostCongr
variable {n m : Type*} [Fintype n] [Fintype m]

/-- Locality of `Papers.arxiv_2307_07039.lqtFiniteCost`: depends only on $u(t)$ for
$t_0 \le t < T$. -/
theorem lqtFiniteCost_congr {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ}
    {R : Matrix m m ℝ} {t₀ T : ℕ} {x₀ : n → ℝ} {r : ℕ → n → ℝ} {u v : ℕ → m → ℝ}
    (huv : ∀ t, t₀ ≤ t → t < T → u t = v t) :
    lqtFiniteCost A B Q R t₀ T x₀ r u = lqtFiniteCost A B Q R t₀ T x₀ r v := by
  rw [lqtFiniteCost_eq_sum_Ico, lqtFiniteCost_eq_sum_Ico]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  obtain ⟨ht₀, htT⟩ := Finset.mem_Ico.mp ht
  rw [lqtStateTrajectory_congr fun k hk₀ _ ↦ huv k hk₀ (by omega), huv t ht₀ htT]

end FiniteCostCongr

/-! ### Infinite-horizon discounted LQT performance index -/

section InfiniteCost
variable {n m : Type*} [Fintype n] [Fintype m]

/-- Discounted stage cost at offset $k \in \mathbb{N}$ (time $t = t_0 + 1 + k$) for the
infinite-horizon LQT performance index. -/
def lqtInfiniteCostStage (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (γ : ℝ) (t₀ : ℕ) (x₀ : n → ℝ) (r : ℕ → n → ℝ) (u : ℕ → m → ℝ)
    (k : ℕ) : ℝ :=
  γ ^ k *
    ((lqtStateTrajectory A B t₀ x₀ u (t₀ + 1 + k) - r (t₀ + 1 + k)) ⬝ᵥ
        (Q *ᵥ (lqtStateTrajectory A B t₀ x₀ u (t₀ + 1 + k) - r (t₀ + 1 + k))) +
      u (t₀ + 1 + k) ⬝ᵥ (R *ᵥ u (t₀ + 1 + k)))

/-- Definitional formula for `Papers.arxiv_2307_07039.lqtInfiniteCostStage`. -/
theorem lqtInfiniteCostStage_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (γ : ℝ) (t₀ : ℕ) (x₀ : n → ℝ) (r : ℕ → n → ℝ) (u : ℕ → m → ℝ) (k : ℕ) :
    lqtInfiniteCostStage A B Q R γ t₀ x₀ r u k =
      γ ^ k *
        ((lqtStateTrajectory A B t₀ x₀ u (t₀ + 1 + k) - r (t₀ + 1 + k)) ⬝ᵥ
            (Q *ᵥ (lqtStateTrajectory A B t₀ x₀ u (t₀ + 1 + k) - r (t₀ + 1 + k))) +
          u (t₀ + 1 + k) ⬝ᵥ (R *ᵥ u (t₀ + 1 + k))) :=
  rfl

/-- Infinite-horizon discounted LQT performance index $V_{\mathrm{inf}}(x, r, u)$. -/
noncomputable def lqtInfiniteCost (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (γ : ℝ) (t₀ : ℕ) (x₀ : n → ℝ) (r : ℕ → n → ℝ) (u : ℕ → m → ℝ) : ℝ :=
  ∑' k : ℕ, lqtInfiniteCostStage A B Q R γ t₀ x₀ r u k

/-- Definitional `tsum` formula for `Papers.arxiv_2307_07039.lqtInfiniteCost`. -/
theorem lqtInfiniteCost_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (γ : ℝ) (t₀ : ℕ) (x₀ : n → ℝ) (r : ℕ → n → ℝ) (u : ℕ → m → ℝ) :
    lqtInfiniteCost A B Q R γ t₀ x₀ r u =
      ∑' k : ℕ,
        γ ^ k *
          ((lqtStateTrajectory A B t₀ x₀ u (t₀ + 1 + k) - r (t₀ + 1 + k)) ⬝ᵥ
              (Q *ᵥ (lqtStateTrajectory A B t₀ x₀ u (t₀ + 1 + k) - r (t₀ + 1 + k))) +
            u (t₀ + 1 + k) ⬝ᵥ (R *ᵥ u (t₀ + 1 + k))) :=
  rfl

/-- When the discounted stage sequence is summable, it has sum
`Papers.arxiv_2307_07039.lqtInfiniteCost`. -/
theorem hasSum_lqtInfiniteCost {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ}
    {R : Matrix m m ℝ} {γ : ℝ} {t₀ : ℕ} {x₀ : n → ℝ} {r : ℕ → n → ℝ} {u : ℕ → m → ℝ}
    (hsum : Summable (lqtInfiniteCostStage A B Q R γ t₀ x₀ r u)) :
    HasSum (lqtInfiniteCostStage A B Q R γ t₀ x₀ r u) (lqtInfiniteCost A B Q R γ t₀ x₀ r u) :=
  hsum.hasSum

/-- Evaluation of `Papers.arxiv_2307_07039.lqtInfiniteCost` from a `HasSum` witness. -/
theorem lqtInfiniteCost_eq_of_hasSum {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ}
    {R : Matrix m m ℝ} {γ : ℝ} {t₀ : ℕ} {x₀ : n → ℝ} {r : ℕ → n → ℝ} {u : ℕ → m → ℝ} {v : ℝ}
    (h : HasSum (lqtInfiniteCostStage A B Q R γ t₀ x₀ r u) v) :
    lqtInfiniteCost A B Q R γ t₀ x₀ r u = v :=
  h.tsum_eq

/-- Nonnegativity of `Papers.arxiv_2307_07039.lqtInfiniteCostStage` when $Q \succeq 0$,
$R \succeq 0$, and $\gamma \ge 0$. -/
theorem lqtInfiniteCostStage_nonneg (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ}
    {R : Matrix m m ℝ} {γ : ℝ} (hQ : Q.PosSemidef) (hR : R.PosSemidef) (hγ : 0 ≤ γ)
    (t₀ : ℕ) (x₀ : n → ℝ) (r : ℕ → n → ℝ) (u : ℕ → m → ℝ) (k : ℕ) :
    0 ≤ lqtInfiniteCostStage A B Q R γ t₀ x₀ r u k :=
  mul_nonneg (pow_nonneg hγ k)
    (add_nonneg (posSemidef_quad_nonneg hQ _) (posSemidef_quad_nonneg hR _))

/-- Partial sums of discounted stage costs are bounded above by
`Papers.arxiv_2307_07039.lqtInfiniteCost` when $Q \succeq 0$, $R \succeq 0$, $\gamma \ge 0$, and
the stage series is summable. -/
theorem sum_range_le_lqtInfiniteCost {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ}
    {R : Matrix m m ℝ} {γ : ℝ} {t₀ : ℕ} {x₀ : n → ℝ} {r : ℕ → n → ℝ} {u : ℕ → m → ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosSemidef) (hγ : 0 ≤ γ)
    (hsum : Summable (lqtInfiniteCostStage A B Q R γ t₀ x₀ r u)) (N : ℕ) :
    ∑ k ∈ Finset.range N, lqtInfiniteCostStage A B Q R γ t₀ x₀ r u k ≤
      lqtInfiniteCost A B Q R γ t₀ x₀ r u :=
  hsum.sum_le_tsum (Finset.range N) fun k _ ↦
    lqtInfiniteCostStage_nonneg A B hQ hR hγ t₀ x₀ r u k

/-- Under strict discounting $0 \le \gamma < 1$, $Q \succeq 0$, $R \succeq 0$, and uniform stage
bound $M$, `Papers.arxiv_2307_07039.lqtInfiniteCostStage` is summable. -/
theorem summable_lqtInfiniteCostStage_of_le {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {γ M : ℝ} {t₀ : ℕ} {x₀ : n → ℝ} {r : ℕ → n → ℝ}
    {u : ℕ → m → ℝ} (hQ : Q.PosSemidef) (hR : R.PosSemidef) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hM : ∀ k : ℕ,
      (lqtStateTrajectory A B t₀ x₀ u (t₀ + 1 + k) - r (t₀ + 1 + k)) ⬝ᵥ
          (Q *ᵥ (lqtStateTrajectory A B t₀ x₀ u (t₀ + 1 + k) - r (t₀ + 1 + k))) +
        u (t₀ + 1 + k) ⬝ᵥ (R *ᵥ u (t₀ + 1 + k)) ≤ M) :
    Summable (lqtInfiniteCostStage A B Q R γ t₀ x₀ r u) :=
  Summable.of_nonneg_of_le (lqtInfiniteCostStage_nonneg A B hQ hR hγ₀ t₀ x₀ r u)
    (fun k ↦ mul_le_mul_of_nonneg_left (hM k) (pow_nonneg hγ₀ k))
    ((summable_geometric_of_lt_one hγ₀ hγ₁).mul_right M)

/-- Under strict discounting $0 \le \gamma < 1$, $Q \succeq 0$, $R \succeq 0$, and uniform stage
bound $M$, `Papers.arxiv_2307_07039.lqtInfiniteCost` is bounded above by $M / (1 - \gamma)$. -/
theorem lqtInfiniteCost_le_div_one_sub {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {γ M : ℝ} {t₀ : ℕ} {x₀ : n → ℝ} {r : ℕ → n → ℝ}
    {u : ℕ → m → ℝ} (hQ : Q.PosSemidef) (hR : R.PosSemidef) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hM : ∀ k : ℕ,
      (lqtStateTrajectory A B t₀ x₀ u (t₀ + 1 + k) - r (t₀ + 1 + k)) ⬝ᵥ
          (Q *ᵥ (lqtStateTrajectory A B t₀ x₀ u (t₀ + 1 + k) - r (t₀ + 1 + k))) +
        u (t₀ + 1 + k) ⬝ᵥ (R *ᵥ u (t₀ + 1 + k)) ≤ M) :
    lqtInfiniteCost A B Q R γ t₀ x₀ r u ≤ M / (1 - γ) := by
  have hsum := summable_lqtInfiniteCostStage_of_le hQ hR hγ₀ hγ₁ hM
  have hgeom := (summable_geometric_of_lt_one hγ₀ hγ₁).mul_right M
  calc
    lqtInfiniteCost A B Q R γ t₀ x₀ r u
      ≤ ∑' k : ℕ, γ ^ k * M :=
        hsum.tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_left (hM k) (pow_nonneg hγ₀ k)) hgeom
    _ = M / (1 - γ) := by
        rw [tsum_mul_right, tsum_geometric_of_lt_one hγ₀ hγ₁, div_eq_mul_inv, mul_comm]

end InfiniteCost

end Papers.arxiv_2307_07039
