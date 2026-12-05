module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaozhou Li, "Efficient Time Discretization
   for Exploring Spatial Superconvergence of Discontinuous Galerkin Methods", arXiv:2312.09592
   (v1), https://arxiv.org/abs/2312.09592. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_09592.RadauSuperconvergence
public import Papers.arxiv_2312_09592.TimeDiscretization.Schemes

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Sharpness and Order-Reduction Comparisons for Non-Radau Collocation Nodes (Remark 4.2)

Formalizes the sharpness and order-reduction claims of Remark 4.2 (`TimeDG_PP2023.tex`,
lines 451–453) of Xiaozhou Li, *Efficient Time Discretization for Exploring Spatial
Superconvergence of Discontinuous Galerkin Methods* (`arXiv:2312.09592v1`), complementing the
Banach-space upper bounds in `RadauSuperconvergence.lean`:
1. **Quadrature non-exactness at degree $2p$ for endpoint-inclusive rules (`1 ≤ p`)**:
   `not_isExactOfDegree_interpolatoryUnitRule_two_mul_of_endpoints`,
   `not_isExactOfDegree_gaussLobattoUnitRule`, and `not_isExactOfDegree_closedNewtonCotesRule`,
   together with closed-form evaluations for $p = 2, 3$ (`closedNewtonCotesRule_two`,
   `isExactOfDegree_three_closedNewtonCotesRule_two`, `closedNewtonCotesRule_three`).
2. **Exact monomial local/global collocation error & order-barrier theorem**:
   `collocationPureTimeTrajectory`, `existsUnique_isStageSolutionNonauto_constState`,
   `collocation_monomial_exact_error`, and `collocation_monomial_order_barrier`.
3. **Order reduction for Gauss–Lobatto and uniform nodes (`1 ≤ p`)**:
   - `lobattoCollocation_exact_order_two_mul`: for every $p \ge 1$, `(p + 1)`-stage Gauss–Lobatto
     collocation has exact local order $2p + 1$ and exact global order $2p$, refuting local
     $O(h^{2p+2})$ and global $O(\Delta t^{2p+1})$ superconvergence.
   - `uniformCollocation_not_superconvergent_two_mul_add_one`: for every $p \ge 1$, `(p + 1)`-stage
     uniform collocation has an exact failing monomial degree $k \in [p + 1, 2p]$, refuting local
     $O(h^{2p+2})$ and global $O(\Delta t^{2p+1})$ superconvergence.
   - `uniformCollocation_one_exact_order_two` ($p = 1$) and
     `uniformCollocation_three_exact_order_four` ($p = 3$): odd-$p$ uniform collocation achieves
     exact global order $p + 1$ (refuting $p + 2$).
   - `norm_uniformCollocation_two_stageOut_superconvergence_le` and
     `uniformCollocation_two_exact_order_four` ($p = 2$, Simpson collocation): even-$p$ parity
     cancellation raises uniform collocation to exact global order $p + 2 = 4$, which remains
     strictly below the right Gauss–Radau superconvergent order $2p + 1 = 5$.
-/

public section

noncomputable section

open Finset MeasureTheory
open scoped Polynomial Topology ContDiff

namespace Papers.arxiv_2312_09592

/-! ### 1. Degree-$2p$ Non-Exactness of Endpoint-Inclusive Interpolatory Quadrature Rules -/

/-- No `(p + 1)`-node interpolatory quadrature rule on `[0, 1]` that includes both endpoints
`ξ 0 = 0` and `ξ (Fin.last p) = 1` (`1 ≤ p`) is exact for polynomials of degree `2 * p`: the
degree-`2p` polynomial `X * (1 - X) * ∏_{j ≠ 0, last p} (X - ξ_j)^2` vanishes at all `p + 1`
nodes while having a strictly positive integral over `[0, 1]`. -/
theorem not_isExactOfDegree_interpolatoryUnitRule_two_mul_of_endpoints {p : ℕ} (hp : 1 ≤ p)
    {ξ : Fin (p + 1) → ℝ} (h0 : ξ 0 = 0) (h1 : ξ (Fin.last p) = 1) :
    ¬ (Quadrature.interpolatoryUnitRule ξ).IsExactOfDegree (2 * p) := by
  have h0_ne_last : (0 : Fin (p + 1)) ≠ Fin.last p := by
    intro h; exact absurd (congrArg Fin.val h) (by simp; omega)
  let S : Finset (Fin (p + 1)) := (Finset.univ.erase 0).erase (Fin.last p)
  have hS_card : S.card = p - 1 := by
    have hmem_last : Fin.last p ∈ (Finset.univ : Finset (Fin (p + 1))).erase 0 :=
      Finset.mem_erase.mpr ⟨h0_ne_last.symm, Finset.mem_univ _⟩
    rw [Finset.card_erase_of_mem hmem_last, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_fin]
    omega
  let Qpoly : ℝ[X] := ∏ j ∈ S, (Polynomial.X - Polynomial.C (ξ j)) ^ 2
  let P : ℝ[X] := Polynomial.X * (1 - Polynomial.X) * Qpoly
  have h1mX_deg : (1 - Polynomial.X : ℝ[X]).natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le 1 Polynomial.X).trans (by simp)
  have hX1_deg : (Polynomial.X * (1 - Polynomial.X) : ℝ[X]).natDegree ≤ 2 :=
    Polynomial.natDegree_mul_le.trans (by have := Polynomial.natDegree_X_le (R := ℝ); omega)
  have hfac_deg : ∀ j : Fin (p + 1),
      ((Polynomial.X - Polynomial.C (ξ j)) ^ 2).natDegree ≤ 2 := fun j ↦ by
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C]
  have hQ_deg : Qpoly.natDegree ≤ 2 * (p - 1) :=
    (Polynomial.natDegree_prod_le S _).trans ((Finset.sum_le_sum fun j _ ↦ hfac_deg j).trans_eq
      (by rw [Finset.sum_const, smul_eq_mul, hS_card, mul_comm]))
  have hP_deg : P.natDegree ≤ 2 * p := Polynomial.natDegree_mul_le.trans (by omega)
  have h1mX_ne : (1 - Polynomial.X : ℝ[X]) ≠ 0 := fun h ↦ by
    have := congrArg (Polynomial.eval 0) h; simp at this
  have hQ_ne : Qpoly ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero (ξ j))
  have hP_ne : P ≠ 0 := mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero h1mX_ne) hQ_ne
  have hP_eval : ∀ t : ℝ, P.eval t = t * (1 - t) * ∏ j ∈ S, (t - ξ j) ^ 2 := fun t ↦ by
    simp [P, Qpoly, Polynomial.eval_prod]
  have hP_nodes : ∀ i : Fin (p + 1), P.eval (ξ i) = 0 := fun i ↦ by
    by_cases hi0 : i = 0
    · subst hi0; rw [h0, hP_eval]; ring
    · by_cases hil : i = Fin.last p
      · subst hil; rw [h1, hP_eval]; ring
      · have hiS : i ∈ S :=
          Finset.mem_erase.mpr ⟨hil, Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ i⟩⟩
        rw [hP_eval, Finset.prod_eq_zero hiS (by simp), mul_zero]
  have hrule_zero : (Quadrature.interpolatoryUnitRule ξ).eval (fun t ↦ P.eval t) = 0 := by
    rw [Quadrature.UnitRule.eval_apply, Quadrature.interpolatoryUnitRule_nodes]
    simp [hP_nodes]
  have hnonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ P.eval t := fun t ht ↦ by
    rw [hP_eval]
    exact mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))
      (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
  have hex : ∃ c ∈ Set.Icc (0 : ℝ) 1, 0 < P.eval c := by
    by_contra! hall
    have hzero : ∀ c ∈ Set.Ioo (0 : ℝ) 1, P.eval c = 0 := fun c hc ↦
      le_antisymm (hall c (Set.Ioo_subset_Icc_self hc)) (hnonneg c (Set.Ioo_subset_Icc_self hc))
    have hsub : Set.Ioo (0 : ℝ) 1 ⊆ P.roots.toFinset := fun c hc ↦
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne).mpr (hzero c hc))
    exact (Set.Ioo_infinite zero_lt_one) (Set.Finite.subset (Finset.finite_toSet _) hsub)
  have hint_pos : 0 < ∫ t in (0 : ℝ)..1, P.eval t :=
    intervalIntegral.integral_pos zero_lt_one P.continuous.continuousOn
      (fun t ht ↦ hnonneg t (Set.Ioc_subset_Icc_self ht)) hex
  intro hExact
  have heq := ((Quadrature.interpolatoryUnitRule ξ).isExactOfDegree_iff (2 * p)).mp hExact P hP_deg
  rw [hrule_zero] at heq
  linarith

/-- For every `p ≥ 1`, the `(p + 1)`-point Gauss–Lobatto quadrature rule on `[0, 1]` is exact of
degree `2 * p - 1` (`Quadrature.isExactOfDegree_gaussLobattoUnitRule`) and **not** exact of degree
`2 * p`. -/
theorem not_isExactOfDegree_gaussLobattoUnitRule {p : ℕ} (hp : 1 ≤ p) :
    ¬ (Quadrature.gaussLobattoUnitRule p).IsExactOfDegree (2 * p) := by
  rw [Quadrature.gaussLobattoUnitRule_def]
  exact not_isExactOfDegree_interpolatoryUnitRule_two_mul_of_endpoints hp
    (Quadrature.gaussLobattoUnitNodes_zero p) (Quadrature.gaussLobattoUnitNodes_last hp)

/-- For every `p ≥ 1`, the `(p + 1)`-point closed Newton–Cotes (uniform-node) quadrature rule on
`[0, 1]` is **not** exact of degree `2 * p`. -/
theorem not_isExactOfDegree_closedNewtonCotesRule {p : ℕ} (hp : 1 ≤ p) :
    ¬ (Quadrature.closedNewtonCotesRule p).IsExactOfDegree (2 * p) := by
  rw [Quadrature.closedNewtonCotesRule_def]
  exact not_isExactOfDegree_interpolatoryUnitRule_two_mul_of_endpoints hp
    (Quadrature.equidistantUnitNodes_zero p) (Quadrature.equidistantUnitNodes_last hp)

/-- Explicit evaluation of the `3`-point closed Newton–Cotes (Simpson) rule on `[0, 1]`:
nodes `![0, 1/2, 1]` and weights `![1/6, 4/6, 1/6]`. -/
theorem closedNewtonCotesRule_two :
    Quadrature.closedNewtonCotesRule 2 =
      ⟨![(0 : ℝ), 1 / 2, 1], ![(1 / 6 : ℝ), 4 / 6, 1 / 6]⟩ := by
  have hnodes : Quadrature.equidistantUnitNodes 2 = ![(0 : ℝ), 1 / 2, 1] := by
    ext j; fin_cases j <;> simp [Quadrature.equidistantUnitNodes_apply]
  let S : Quadrature.UnitRule 3 := ⟨Quadrature.equidistantUnitNodes 2, ![(1 / 6 : ℝ), 4 / 6, 1 / 6]⟩
  have hS_exact : S.IsExactOfDegree 2 :=
    Quadrature.UnitRule.isExactOfDegree_iff_pow.mpr fun k hk ↦ by
      have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases hk' with rfl | rfl | rfl <;>
        simp [S, hnodes, Quadrature.UnitRule.eval_apply, Fin.sum_univ_three] <;> norm_num
  have hEq : S = Quadrature.closedNewtonCotesRule 2 :=
    Quadrature.eq_interpolatoryUnitRule_of_isExactOfDegree
      (Quadrature.injective_equidistantUnitNodes 2) hS_exact
  exact hEq.symm.trans (Quadrature.UnitRule.ext hnodes rfl)

/-- By midpoint symmetry (parity cancellation), the `3`-point closed Newton–Cotes (Simpson) rule
`closedNewtonCotesRule 2` is exact up to degree `3 = p + 1`, and has degree-`4` monomial defect
`1 / 120 ≠ 0`. -/
theorem isExactOfDegree_three_closedNewtonCotesRule_two :
    (Quadrature.closedNewtonCotesRule 2).IsExactOfDegree 3 ∧
      (Quadrature.closedNewtonCotesRule 2).eval (fun t : ℝ ↦ t ^ 4) - ((4 : ℝ) + 1)⁻¹ = 1 / 120 ∧
      ¬ (Quadrature.closedNewtonCotesRule 2).IsExactOfDegree 4 := by
  have hex3 : (Quadrature.closedNewtonCotesRule 2).IsExactOfDegree 3 :=
    Quadrature.UnitRule.isExactOfDegree_iff_pow.mpr fun k hk ↦ by
      have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases hk' with rfl | rfl | rfl | rfl <;>
        simp [closedNewtonCotesRule_two, Quadrature.UnitRule.eval_apply, Fin.sum_univ_three] <;>
        norm_num
  have hdef4 : (Quadrature.closedNewtonCotesRule 2).eval (fun t : ℝ ↦ t ^ 4) -
      ((4 : ℝ) + 1)⁻¹ = 1 / 120 := by
    simp [closedNewtonCotesRule_two, Quadrature.UnitRule.eval_apply, Fin.sum_univ_three]
    norm_num
  refine ⟨hex3, hdef4, fun h4 ↦ ?_⟩
  have h := h4.eval_pow (k := 4) le_rfl
  norm_num at h hdef4
  linarith

/-- Explicit evaluation of the `4`-point closed Newton–Cotes (Simpson `3/8`) rule on `[0, 1]`:
nodes `![0, 1/3, 2/3, 1]` and weights `![1/8, 3/8, 3/8, 1/8]`, with degree-`4` monomial defect
`1 / 270 ≠ 0`. -/
theorem closedNewtonCotesRule_three :
    Quadrature.closedNewtonCotesRule 3 =
      ⟨![(0 : ℝ), 1 / 3, 2 / 3, 1], ![(1 / 8 : ℝ), 3 / 8, 3 / 8, 1 / 8]⟩ ∧
    (Quadrature.closedNewtonCotesRule 3).eval (fun t : ℝ ↦ t ^ 4) - ((4 : ℝ) + 1)⁻¹ = 1 / 270 ∧
    ¬ (Quadrature.closedNewtonCotesRule 3).IsExactOfDegree 4 := by
  have hnodes : Quadrature.equidistantUnitNodes 3 = ![(0 : ℝ), 1 / 3, 2 / 3, 1] := by
    ext j; fin_cases j <;> simp [Quadrature.equidistantUnitNodes_apply]
  let S : Quadrature.UnitRule 4 :=
    ⟨Quadrature.equidistantUnitNodes 3, ![(1 / 8 : ℝ), 3 / 8, 3 / 8, 1 / 8]⟩
  have hS_exact : S.IsExactOfDegree 3 :=
    Quadrature.UnitRule.isExactOfDegree_iff_pow.mpr fun k hk ↦ by
      have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases hk' with rfl | rfl | rfl | rfl <;>
        simp [S, hnodes, Quadrature.UnitRule.eval_apply, Fin.sum_univ_four] <;> norm_num
  have hEq : Quadrature.closedNewtonCotesRule 3 =
      ⟨![(0 : ℝ), 1 / 3, 2 / 3, 1], ![(1 / 8 : ℝ), 3 / 8, 3 / 8, 1 / 8]⟩ :=
    (Quadrature.eq_interpolatoryUnitRule_of_isExactOfDegree
      (Quadrature.injective_equidistantUnitNodes 3) hS_exact).symm.trans
      (Quadrature.UnitRule.ext hnodes rfl)
  have hdef4 : (Quadrature.closedNewtonCotesRule 3).eval (fun t : ℝ ↦ t ^ 4) -
      ((4 : ℝ) + 1)⁻¹ = 1 / 270 := by
    simp [hEq, Quadrature.UnitRule.eval_apply, Fin.sum_univ_four]
    norm_num
  refine ⟨hEq, hdef4, fun h4 ↦ ?_⟩
  have h := h4.eval_pow (k := 4) le_rfl
  norm_num at h hdef4
  linarith

/-! ### 2. Pure-Time Collocation Trajectory, Exact Monomial Error, and Order Barriers -/

/-- Multi-step trajectory of a Runge–Kutta tableau `B` applied to a pure-time ODE `u' = g(t)` with
initial state `u₀` at `t₀` and step size `dt`. -/
@[expose] def collocationPureTimeTrajectory {E : Type*} [AddCommGroup E] [Module ℝ E] {s : ℕ}
    (B : ButcherTableau s) (g : ℝ → E) (t₀ dt : ℝ) (u₀ : E) : ℕ → E
  | 0 => u₀
  | n + 1 =>
      collocationPureTimeTrajectory B g t₀ dt u₀ n +
        dt • ∑ j : Fin s, B.weights j • g (t₀ + (n : ℝ) * dt + dt * B.nodes j)

@[simp, grind =]
theorem collocationPureTimeTrajectory_zero {E : Type*} [AddCommGroup E] [Module ℝ E] {s : ℕ}
    (B : ButcherTableau s) (g : ℝ → E) (t₀ dt : ℝ) (u₀ : E) :
    collocationPureTimeTrajectory B g t₀ dt u₀ 0 = u₀ := rfl

@[simp, grind =]
theorem collocationPureTimeTrajectory_succ {E : Type*} [AddCommGroup E] [Module ℝ E] {s : ℕ}
    (B : ButcherTableau s) (g : ℝ → E) (t₀ dt : ℝ) (u₀ : E) (n : ℕ) :
    collocationPureTimeTrajectory B g t₀ dt u₀ (n + 1) =
      collocationPureTimeTrajectory B g t₀ dt u₀ n +
        dt • ∑ j : Fin s, B.weights j • g (t₀ + (n : ℝ) * dt + dt * B.nodes j) := rfl

/-- On any state-independent right-hand side `f(t, _) = g(t)`, every Runge–Kutta tableau `B` admits
a unique stage solution `Y`, and `B.stageOutNonauto` advances each step of
`collocationPureTimeTrajectory`. -/
theorem existsUnique_isStageSolutionNonauto_constState {E : Type*} [AddCommGroup E] [Module ℝ E]
    {s : ℕ} (B : ButcherTableau s) (g : ℝ → E) (t_n dt : ℝ) (u_n : E) :
    let f : ℝ → E → E := fun t _ ↦ g t
    (∃! Y : Fin s → E, B.IsStageSolutionNonauto f t_n dt u_n Y) ∧
      ∀ Y : Fin s → E, B.IsStageSolutionNonauto f t_n dt u_n Y →
        B.stageOutNonauto f t_n dt u_n Y =
          u_n + dt • ∑ j : Fin s, B.weights j • g (t_n + dt * B.nodes j) := by
  intro f
  let Y₀ : Fin s → E := fun i ↦ u_n + dt • ∑ j : Fin s, B.matrix i j • g (t_n + dt * B.nodes j)
  have hY₀ : B.IsStageSolutionNonauto f t_n dt u_n Y₀ :=
    ButcherTableau.isStageSolutionNonauto_iff_forall.mpr fun _ ↦ rfl
  refine ⟨⟨Y₀, hY₀, fun Y hY ↦ funext fun i ↦
      (ButcherTableau.isStageSolutionNonauto_iff_forall.mp hY i).symm⟩, fun Y _ ↦ ?_⟩
  rw [ButcherTableau.stageOutNonauto_apply]

private lemma unitRule_shifted_pow_eq {s k : ℕ} (Q : Quadrature.UnitRule s)
    (hQ : ∀ r < k, Q.eval (fun τ : ℝ ↦ τ ^ r) = ((r : ℝ) + 1)⁻¹) (t₀ h : ℝ) :
    h * Q.eval (fun τ : ℝ ↦ ((k : ℝ) + 1) * (t₀ + h * τ) ^ k) =
      ((t₀ + h) ^ (k + 1) - t₀ ^ (k + 1)) +
        ((k : ℝ) + 1) * (Q.eval (fun τ : ℝ ↦ τ ^ k) - ((k : ℝ) + 1)⁻¹) * h ^ (k + 1) := by
  let c : ℕ → ℝ := fun r ↦ (k.choose r : ℝ) * t₀ ^ (k - r) * h ^ r
  have hexp : ∀ τ : ℝ, (t₀ + h * τ) ^ k =
      (∑ r ∈ Finset.range k, c r * τ ^ r) + h ^ k * τ ^ k := fun τ ↦ by
    rw [add_comm t₀ (h * τ), add_pow, Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      dsimp only [c]; rw [mul_pow]; ring
    · simp [mul_pow]
  have hQ_low : Q.eval (fun τ : ℝ ↦ ∑ r ∈ Finset.range k, c r * τ ^ r) =
      ∑ r ∈ Finset.range k, c r * ((r : ℝ) + 1)⁻¹ := by
    rw [Quadrature.UnitRule.eval_apply]
    simp_rw [smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrk : r < k := Finset.mem_range.mp hr
    rw [← hQ r hrk, Quadrature.UnitRule.eval_apply]
    simp_rw [smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hint_low : (∫ τ in (0 : ℝ)..1, ∑ r ∈ Finset.range k, c r * τ ^ r) =
      ∑ r ∈ Finset.range k, c r * ((r : ℝ) + 1)⁻¹ := by
    rw [intervalIntegral.integral_finsetSum (f := fun r τ ↦ c r * τ ^ r) fun r _ ↦
      (continuous_const.mul (continuous_pow r)).intervalIntegrable _ _]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, integral_pow]
    simp
  have hQ_split : Q.eval (fun τ : ℝ ↦ (t₀ + h * τ) ^ k) =
      (∑ r ∈ Finset.range k, c r * ((r : ℝ) + 1)⁻¹) + h ^ k * Q.eval (fun τ : ℝ ↦ τ ^ k) := by
    have heq : (fun τ : ℝ ↦ (t₀ + h * τ) ^ k) =
        fun τ ↦ (∑ r ∈ Finset.range k, c r * τ ^ r) + h ^ k • τ ^ k :=
      funext fun τ ↦ by rw [hexp τ, smul_eq_mul]
    rw [heq, Quadrature.UnitRule.eval_add, Quadrature.UnitRule.eval_smul, hQ_low, smul_eq_mul]
  have hint_split : (∫ τ in (0 : ℝ)..1, (t₀ + h * τ) ^ k) =
      (∑ r ∈ Finset.range k, c r * ((r : ℝ) + 1)⁻¹) + h ^ k * ((k : ℝ) + 1)⁻¹ := by
    have heq : (fun τ : ℝ ↦ (t₀ + h * τ) ^ k) =
        fun τ ↦ (∑ r ∈ Finset.range k, c r * τ ^ r) + h ^ k * τ ^ k := funext hexp
    have hcont_sum : Continuous (fun τ : ℝ ↦ ∑ r ∈ Finset.range k, c r * τ ^ r) := by fun_prop
    have hadd : (∫ τ in (0 : ℝ)..1, (∑ r ∈ Finset.range k, c r * τ ^ r) + h ^ k * τ ^ k) =
        (∫ τ in (0 : ℝ)..1, ∑ r ∈ Finset.range k, c r * τ ^ r) +
          (∫ τ in (0 : ℝ)..1, h ^ k * τ ^ k) :=
      intervalIntegral.integral_add (hcont_sum.intervalIntegrable _ _)
        ((continuous_const.mul (continuous_pow k)).intervalIntegrable _ _)
    rw [heq, hadd, hint_low, intervalIntegral.integral_const_mul, integral_pow]
    simp
  have hftc : ∫ τ in (0 : ℝ)..1, h * ((k : ℝ) + 1) * (t₀ + h * τ) ^ k =
      (t₀ + h) ^ (k + 1) - t₀ ^ (k + 1) := by
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun τ : ℝ ↦ (t₀ + h * τ) ^ (k + 1))
          (h * ((k : ℝ) + 1) * (t₀ + h * x) ^ k) x := fun x _ ↦
      ((((hasDerivAt_id x).const_mul h).const_add t₀).pow (k + 1)).congr_deriv
        (by dsimp only [id]; push_cast; ring)
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_const.mul ((continuous_const.add
        (continuous_const.mul continuous_id)).pow k)).intervalIntegrable _ _)
    simpa using hint
  rw [intervalIntegral.integral_const_mul, hint_split] at hftc
  have hQ_scale : Q.eval (fun τ : ℝ ↦ ((k : ℝ) + 1) * (t₀ + h * τ) ^ k) =
      ((k : ℝ) + 1) * Q.eval (fun τ : ℝ ↦ (t₀ + h * τ) ^ k) := by
    simpa [smul_eq_mul] using Q.eval_smul ((k : ℝ) + 1) (fun τ : ℝ ↦ (t₀ + h * τ) ^ k)
  have hring : h * (((k : ℝ) + 1) * ((∑ r ∈ Finset.range k, c r * ((r : ℝ) + 1)⁻¹) +
        h ^ k * Q.eval (fun τ : ℝ ↦ τ ^ k))) =
      h * ((k : ℝ) + 1) * ((∑ r ∈ Finset.range k, c r * ((r : ℝ) + 1)⁻¹) +
        h ^ k * ((k : ℝ) + 1)⁻¹) +
      ((k : ℝ) + 1) * (Q.eval (fun τ : ℝ ↦ τ ^ k) - ((k : ℝ) + 1)⁻¹) * h ^ (k + 1) := by ring
  rw [hQ_scale, hQ_split, hring, hftc]

/-- **Exact monomial local and global collocation error formula**: if the interpolatory rule
`Q = Quadrature.interpolatoryUnitRule ξ` integrates `1, τ, …, τ^(k-1)` exactly on `[0, 1]` and has
degree-`k` quadrature defect `δ = Q.eval (· ^ k) - (k + 1)⁻¹`, then on the $C^\infty$ ODE
`u'(t) = ((k + 1) * t^k) e₀`, `u(t) = t^(k + 1) e₀` in `EuclideanSpace ℝ (Fin 1)`:
- single-step `(ButcherTableau.collocation ξ).stageOutNonauto` from `u(t₀)` has exact error norm
  `((k : ℝ) + 1) * |δ| * h ^ (k + 1)` for all `h ≥ 0`, and
- uniform `N`-step `collocationPureTimeTrajectory` on `[0, T]` (`T > 0`, `N ≥ 1`, `dt = T / N`) has
  exact global error norm `((k : ℝ) + 1) * |δ| * T * dt ^ k`. -/
theorem collocation_monomial_exact_error {p k : ℕ} (ξ : Fin (p + 1) → ℝ)
    (hQ : ∀ r < k,
      (Quadrature.interpolatoryUnitRule ξ).eval (fun τ : ℝ ↦ τ ^ r) = ((r : ℝ) + 1)⁻¹) :
    let Q := Quadrature.interpolatoryUnitRule ξ
    let δ : ℝ := Q.eval (fun τ : ℝ ↦ τ ^ k) - ((k : ℝ) + 1)⁻¹
    let g : ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun t ↦ (((k : ℝ) + 1) * t ^ k) • EuclideanSpace.single 0 1
    let u : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ (t ^ (k + 1)) • EuclideanSpace.single 0 1
    ContDiff ℝ ∞ (Function.uncurry (fun t (_ : EuclideanSpace ℝ (Fin 1)) ↦ g t)) ∧
    (∀ {T : ℝ}, 0 < T → IsODESolution (fun t _ ↦ g t) T (u 0) u) ∧
    (∀ (t₀ h : ℝ), 0 ≤ h → ∀ Y : Fin (p + 1) → EuclideanSpace ℝ (Fin 1),
      (ButcherTableau.collocation ξ).IsStageSolutionNonauto (fun t _ ↦ g t) t₀ h (u t₀) Y →
      ‖(ButcherTableau.collocation ξ).stageOutNonauto (fun t _ ↦ g t) t₀ h (u t₀) Y -
          u (t₀ + h)‖ = ((k : ℝ) + 1) * |δ| * h ^ (k + 1)) ∧
    (∀ {T : ℝ}, 0 < T → ∀ {N : ℕ}, 1 ≤ N →
      let dt := T / (N : ℝ)
      ‖collocationPureTimeTrajectory (ButcherTableau.collocation ξ) g 0 dt (u 0) N - u T‖ =
        ((k : ℝ) + 1) * |δ| * T * dt ^ k) := by
  intro Q δ g u
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let f : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun t _ ↦ g t
  have hf_smooth : ContDiff ℝ ∞ (Function.uncurry f) := by
    have hfun : Function.uncurry f =
        fun q : ℝ × EuclideanSpace ℝ (Fin 1) ↦ (((k : ℝ) + 1) * q.1 ^ k) • e₀ := rfl
    rw [hfun]
    exact (contDiff_const.mul (contDiff_fst.pow k)).smul contDiff_const
  have hu_sol : ∀ {T : ℝ}, 0 < T → IsODESolution f T (u 0) u := fun {T} hT ↦
    ⟨hT, rfl, fun t _ ↦ ((((hasDerivAt_id t).pow (k + 1)).smul_const e₀).congr_deriv
      (by dsimp only [f, g, id]; congr 1; push_cast; ring))⟩
  have hstep_vec : ∀ (t₀ h : ℝ),
      h • (∑ j : Fin (p + 1), (ButcherTableau.collocation ξ).weights j • g (t₀ + h * ξ j)) =
        (((t₀ + h) ^ (k + 1) - t₀ ^ (k + 1)) + ((k : ℝ) + 1) * δ * h ^ (k + 1)) • e₀ := by
    intro t₀ h
    have hsum : (∑ j : Fin (p + 1), (ButcherTableau.collocation ξ).weights j • g (t₀ + h * ξ j)) =
        (Q.eval (fun τ : ℝ ↦ ((k : ℝ) + 1) * (t₀ + h * τ) ^ k)) • e₀ := by
      dsimp only [g]
      simp_rw [smul_smul]
      rw [← Finset.sum_smul, Quadrature.UnitRule.eval_apply]
      congr 1
    rw [hsum, smul_smul, unitRule_shifted_pow_eq Q hQ t₀ h]
  refine ⟨hf_smooth, hu_sol, ?_, ?_⟩
  · intro t₀ h hh Y hY
    have hout := (existsUnique_isStageSolutionNonauto_constState
      (ButcherTableau.collocation ξ) g t₀ h (u t₀)).2 Y hY
    have hnodes : (ButcherTableau.collocation ξ).nodes = ξ := rfl
    rw [hout, hnodes, hstep_vec t₀ h]
    have hdiff : u t₀ + (((t₀ + h) ^ (k + 1) - t₀ ^ (k + 1)) +
          ((k : ℝ) + 1) * δ * h ^ (k + 1)) • e₀ - u (t₀ + h) =
        (((k : ℝ) + 1) * δ * h ^ (k + 1)) • e₀ := by
      dsimp only [u]
      rw [← add_smul, ← sub_smul]
      congr 1; ring
    rw [hdiff, norm_smul, Real.norm_eq_abs, PiLp.norm_single]
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    simp only [norm_one, mul_one, abs_mul, abs_of_pos hk_pos, abs_of_nonneg (pow_nonneg hh _)]
  · intro T hT N hN dt
    have htraj : ∀ n : ℕ,
        collocationPureTimeTrajectory (ButcherTableau.collocation ξ) g 0 dt (u 0) n =
          u ((n : ℝ) * dt) + ((n : ℝ) * ((k : ℝ) + 1) * δ * dt ^ (k + 1)) • e₀ := by
      intro n
      induction n with
      | zero => simp [u]
      | succ m ih =>
        rw [collocationPureTimeTrajectory_succ, ih]
        have hnodes : (ButcherTableau.collocation ξ).nodes = ξ := rfl
        rw [zero_add, hnodes, hstep_vec ((m : ℝ) * dt) dt]
        dsimp only [u]
        rw [add_assoc, ← add_smul, ← add_smul, ← add_smul]
        congr 1
        push_cast; ring
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdt_nn : 0 ≤ dt := div_nonneg hT.le (Nat.cast_nonneg N)
    have hNT : (N : ℝ) * dt = T := mul_div_cancel₀ T hN0
    have hdiff : collocationPureTimeTrajectory (ButcherTableau.collocation ξ) g 0 dt (u 0) N - u T =
        (((k : ℝ) + 1) * δ * T * dt ^ k) • e₀ := by
      rw [htraj N, hNT, add_sub_cancel_left]
      congr 1
      calc (N : ℝ) * ((k : ℝ) + 1) * δ * dt ^ (k + 1)
          = ((k : ℝ) + 1) * δ * ((N : ℝ) * dt) * dt ^ k := by rw [pow_succ]; ring
        _ = ((k : ℝ) + 1) * δ * T * dt ^ k := by rw [hNT]
    rw [hdiff, norm_smul, Real.norm_eq_abs, PiLp.norm_single]
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    simp only [norm_one, mul_one, abs_mul, abs_of_pos hk_pos, abs_of_pos hT,
      abs_of_nonneg (pow_nonneg hdt_nn _)]

/-- **Local and global order-barrier theorem for collocation methods**: if
`Q = Quadrature.interpolatoryUnitRule ξ` is exact up to degree `k - 1` and fails at degree `k`
(`Q.eval (· ^ k) ≠ (k + 1)⁻¹`), then on `u'(t) = ((k + 1) * t^k) e₀` in
`EuclideanSpace ℝ (Fin 1)`, `(ButcherTableau.collocation ξ)` fails local $O(h^q)$ accuracy for every
`q ≥ k + 2` and fails global $O(\Delta t^q)$ accuracy for every `q ≥ k + 1`. -/
theorem collocation_monomial_order_barrier {p k : ℕ} (ξ : Fin (p + 1) → ℝ)
    (hQ : ∀ r < k,
      (Quadrature.interpolatoryUnitRule ξ).eval (fun τ : ℝ ↦ τ ^ r) = ((r : ℝ) + 1)⁻¹)
    (hfail : (Quadrature.interpolatoryUnitRule ξ).eval (fun τ : ℝ ↦ τ ^ k) ≠ ((k : ℝ) + 1)⁻¹) :
    let g : ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun t ↦ (((k : ℝ) + 1) * t ^ k) • EuclideanSpace.single 0 1
    let u : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ (t ^ (k + 1)) • EuclideanSpace.single 0 1
    ContDiff ℝ ∞ (Function.uncurry (fun t (_ : EuclideanSpace ℝ (Fin 1)) ↦ g t)) ∧
    (∀ {T : ℝ}, 0 < T → IsODESolution (fun t _ ↦ g t) T (u 0) u) ∧
    (∀ {q : ℕ}, k + 2 ≤ q → ¬ ∃ h₀ > 0, ∃ C ≥ 0, ∀ h ∈ Set.Ioc (0 : ℝ) h₀,
      ∀ Y : Fin (p + 1) → EuclideanSpace ℝ (Fin 1),
        (ButcherTableau.collocation ξ).IsStageSolutionNonauto (fun t _ ↦ g t) 0 h (u 0) Y →
        ‖(ButcherTableau.collocation ξ).stageOutNonauto (fun t _ ↦ g t) 0 h (u 0) Y - u h‖ ≤
          C * h ^ q) ∧
    (∀ {T : ℝ}, 0 < T → ∀ {q : ℕ}, k + 1 ≤ q → ¬ ∃ C ≥ 0, ∃ h₀ > 0,
      ∀ N : ℕ, 1 ≤ N → T / (N : ℝ) ≤ h₀ →
        ‖collocationPureTimeTrajectory (ButcherTableau.collocation ξ) g 0 (T / (N : ℝ)) (u 0) N -
          u T‖ ≤ C * (T / (N : ℝ)) ^ q) := by
  intro g u
  obtain ⟨hf_smooth, hu_sol, hloc, hglob⟩ := collocation_monomial_exact_error ξ hQ
  let δ : ℝ := (Quadrature.interpolatoryUnitRule ξ).eval (fun τ : ℝ ↦ τ ^ k) - ((k : ℝ) + 1)⁻¹
  have hδ_pos : 0 < |δ| := abs_pos.mpr (sub_ne_zero.mpr hfail)
  have hc_pos : 0 < ((k : ℝ) + 1) * |δ| := mul_pos (by positivity) hδ_pos
  refine ⟨hf_smooth, hu_sol, ?_, ?_⟩
  · intro q hq ⟨h₀, hh₀, C, hC0, hbound⟩
    let h : ℝ := min (min h₀ 1) (((k : ℝ) + 1) * |δ| / (2 * (C + 1)))
    have hh_pos : 0 < h := lt_min (lt_min hh₀ zero_lt_one) (div_pos hc_pos (by linarith))
    have hh_le_h₀ : h ≤ h₀ := (min_le_left _ _).trans (min_le_left _ _)
    have hh_le_one : h ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
    have hh_le_c : h ≤ ((k : ℝ) + 1) * |δ| / (2 * (C + 1)) := min_le_right _ _
    obtain ⟨⟨Y, hY, _⟩, _⟩ := existsUnique_isStageSolutionNonauto_constState
      (ButcherTableau.collocation ξ) g 0 h (u 0)
    have hb := hbound h ⟨hh_pos, hh_le_h₀⟩ Y hY
    have heq := hloc 0 h hh_pos.le Y hY
    rw [zero_add] at heq
    rw [heq] at hb
    have hpow : h ^ q ≤ h ^ (k + 1) * h :=
      (pow_le_pow_of_le_one hh_pos.le hh_le_one hq).trans_eq (pow_succ h (k + 1))
    have hle1 : ((k : ℝ) + 1) * |δ| * h ^ (k + 1) ≤ (C * h) * h ^ (k + 1) :=
      hb.trans ((mul_le_mul_of_nonneg_left hpow hC0).trans_eq (by ring))
    have hle2 : ((k : ℝ) + 1) * |δ| ≤ C * h :=
      le_of_mul_le_mul_right hle1 (pow_pos hh_pos (k + 1))
    have hCh : C * h ≤ ((k : ℝ) + 1) * |δ| / 2 := by
      calc C * h ≤ (C + 1) * h := by nlinarith [hh_pos.le]
        _ ≤ (C + 1) * (((k : ℝ) + 1) * |δ| / (2 * (C + 1))) :=
            mul_le_mul_of_nonneg_left hh_le_c (by linarith)
        _ = ((k : ℝ) + 1) * |δ| / 2 := by field_simp [show (C + 1 : ℝ) ≠ 0 by linarith]
    linarith
  · intro T hT q hq ⟨C, hC0, h₀, hh₀, hbound⟩
    let B : ℝ := max (T / min h₀ 1) (2 * (C + 1) / (((k : ℝ) + 1) * |δ|))
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt B
    let N : ℕ := max N₀ 1
    have hN1 : 1 ≤ N := le_max_right N₀ 1
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hB_lt : B < (N : ℝ) := hN₀.trans_le (by exact_mod_cast le_max_left N₀ 1)
    let dt : ℝ := T / (N : ℝ)
    have hdt_pos : 0 < dt := div_pos hT hN_pos
    have hmin_pos : 0 < min h₀ 1 := lt_min hh₀ zero_lt_one
    have hdt_le_min : dt ≤ min h₀ 1 := by
      have h1 : T / min h₀ 1 ≤ (N : ℝ) := (le_max_left _ _).trans hB_lt.le
      rw [div_le_iff₀ hmin_pos] at h1
      exact (div_le_iff₀ hN_pos).mpr (by linarith)
    have hdt_le_h₀ : dt ≤ h₀ := hdt_le_min.trans (min_le_left _ _)
    have hdt_le_one : dt ≤ 1 := hdt_le_min.trans (min_le_right _ _)
    have hb := hbound N hN1 hdt_le_h₀
    have heq := hglob hT hN1
    rw [heq] at hb
    have hpow : dt ^ q ≤ dt ^ k * dt :=
      (pow_le_pow_of_le_one hdt_pos.le hdt_le_one hq).trans_eq (pow_succ dt k)
    have hle1 : (((k : ℝ) + 1) * |δ| * T) * dt ^ k ≤ (C * dt) * dt ^ k :=
      hb.trans ((mul_le_mul_of_nonneg_left hpow hC0).trans_eq (by ring))
    have hle2 : ((k : ℝ) + 1) * |δ| * T ≤ C * dt :=
      le_of_mul_le_mul_right hle1 (pow_pos hdt_pos k)
    have hN_gt_c : 2 * (C + 1) / (((k : ℝ) + 1) * |δ|) < (N : ℝ) :=
      (le_max_right _ _).trans_lt hB_lt
    rw [div_lt_iff₀ hc_pos] at hN_gt_c
    have hmulN : (N : ℝ) * (((k : ℝ) + 1) * |δ|) * T ≤ C * T := by
      calc (N : ℝ) * (((k : ℝ) + 1) * |δ|) * T
          = ((k : ℝ) + 1) * |δ| * T * (N : ℝ) := by ring
        _ ≤ (C * dt) * (N : ℝ) := mul_le_mul_of_nonneg_right hle2 hN_pos.le
        _ = C * (dt * (N : ℝ)) := by ring
        _ = C * T := by rw [div_mul_cancel₀ T hN_pos.ne']
    have hle_C : (N : ℝ) * (((k : ℝ) + 1) * |δ|) ≤ C := le_of_mul_le_mul_right hmulN hT
    linarith

private lemma collocation_scaled_monomial_spec {p k : ℕ} (B : ButcherTableau (p + 1))
    {ξ : Fin (p + 1) → ℝ} (hB : B = ButcherTableau.collocation ξ) {δ a c_err : ℝ}
    (hQ : ∀ r < k, (Quadrature.interpolatoryUnitRule ξ).eval (fun τ : ℝ ↦ τ ^ r) = ((r : ℝ) + 1)⁻¹)
    (hdef : (Quadrature.interpolatoryUnitRule ξ).eval (fun τ : ℝ ↦ τ ^ k) - ((k : ℝ) + 1)⁻¹ = δ)
    (hδ_ne : δ ≠ 0) (ha : (k : ℝ) + 1 = a) (hc_err : ((k : ℝ) + 1) * |δ| = c_err) :
    let g : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ (a * t ^ k) • EuclideanSpace.single 0 1
    let u : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ (t ^ (k + 1)) • EuclideanSpace.single 0 1
    ContDiff ℝ ∞ (Function.uncurry (fun t (_ : EuclideanSpace ℝ (Fin 1)) ↦ g t)) ∧
    (∀ {T : ℝ}, 0 < T → IsODESolution (fun t _ ↦ g t) T (u 0) u) ∧
    (∀ (h : ℝ), 0 ≤ h → ∀ Y : Fin (p + 1) → EuclideanSpace ℝ (Fin 1),
      B.IsStageSolutionNonauto (fun t _ ↦ g t) 0 h (u 0) Y →
      ‖B.stageOutNonauto (fun t _ ↦ g t) 0 h (u 0) Y - u h‖ = c_err * h ^ (k + 1)) ∧
    (∀ {T : ℝ}, 0 < T → ∀ {N : ℕ}, 1 ≤ N →
      ‖collocationPureTimeTrajectory B g 0 (T / (N : ℝ)) (u 0) N - u T‖ =
        c_err * T * (T / (N : ℝ)) ^ k) ∧
    (∀ {q : ℕ}, k + 2 ≤ q → ¬ ∃ h₀ > 0, ∃ C ≥ 0, ∀ h ∈ Set.Ioc (0 : ℝ) h₀,
      ∀ Y : Fin (p + 1) → EuclideanSpace ℝ (Fin 1),
        B.IsStageSolutionNonauto (fun t _ ↦ g t) 0 h (u 0) Y →
        ‖B.stageOutNonauto (fun t _ ↦ g t) 0 h (u 0) Y - u h‖ ≤ C * h ^ q) ∧
    (∀ {T : ℝ}, 0 < T → ∀ {q : ℕ}, k + 1 ≤ q → ¬ ∃ C ≥ 0, ∃ h₀ > 0,
      ∀ N : ℕ, 1 ≤ N → T / (N : ℝ) ≤ h₀ →
        ‖collocationPureTimeTrajectory B g 0 (T / (N : ℝ)) (u 0) N - u T‖ ≤
          C * (T / (N : ℝ)) ^ q) := by
  subst hB; subst ha; subst hc_err; subst hdef
  have hfail : (Quadrature.interpolatoryUnitRule ξ).eval (fun τ : ℝ ↦ τ ^ k) ≠ ((k : ℝ) + 1)⁻¹ :=
    sub_ne_zero.mp hδ_ne
  obtain ⟨hf_s, hu_s, hloc, hglob⟩ := collocation_monomial_exact_error ξ hQ
  obtain ⟨_, _, hbar_loc, hbar_glob⟩ := collocation_monomial_order_barrier ξ hQ hfail
  refine ⟨hf_s, hu_s, fun h hh Y hY ↦ ?_, fun {T} hT {N} hN ↦ hglob hT hN, hbar_loc, hbar_glob⟩
  have hl := hloc 0 h hh Y hY
  rwa [zero_add] at hl

/-! ### 3. Remark 4.2 Sharpness: Gauss–Lobatto and Uniform Node Families -/

/-- **Exact order `2 * p` (and failure of `2 * p + 1` superconvergence) for `(p + 1)`-stage
Gauss–Lobatto collocation (`1 ≤ p`, Remark 4.2)**: complementing the Banach-space $O(h^{2p+1})$
upper bound `norm_lobattoCollocation_stageOut_superconvergence_le`, `lobattoCollocationTableau p`
has nonzero degree-`2p` quadrature defect, exact local error $\Theta(h^{2p+1})$ and exact global
error $\Theta(\Delta t^{2p})$ on $u'(t) = (2p + 1) t^{2p}$, and fails both local $O(h^{2p+2})$ and
global $O(\Delta t^{2p+1})$ superconvergence. -/
theorem lobattoCollocation_exact_order_two_mul {p : ℕ} (hp : 1 ≤ p) :
    let Q := Quadrature.gaussLobattoUnitRule p
    let δ : ℝ := Q.eval (fun τ : ℝ ↦ τ ^ (2 * p)) - ((2 * p : ℝ) + 1)⁻¹
    let g : ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun t ↦ (((2 * p : ℝ) + 1) * t ^ (2 * p)) • EuclideanSpace.single 0 1
    let u : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ (t ^ (2 * p + 1)) • EuclideanSpace.single 0 1
    δ ≠ 0 ∧
    ContDiff ℝ ∞ (Function.uncurry (fun t (_ : EuclideanSpace ℝ (Fin 1)) ↦ g t)) ∧
    (∀ {T : ℝ}, 0 < T → IsODESolution (fun t _ ↦ g t) T (u 0) u) ∧
    (∀ (h : ℝ), 0 < h → ∀ Y : Fin (p + 1) → EuclideanSpace ℝ (Fin 1),
      (lobattoCollocationTableau p).IsStageSolutionNonauto (fun t _ ↦ g t) 0 h (u 0) Y →
      ‖(lobattoCollocationTableau p).stageOutNonauto (fun t _ ↦ g t) 0 h (u 0) Y - u h‖ =
        ((2 * p : ℝ) + 1) * |δ| * h ^ (2 * p + 1) ∧
      0 < ((2 * p : ℝ) + 1) * |δ| * h ^ (2 * p + 1)) ∧
    (∀ {T : ℝ}, 0 < T → ∀ {N : ℕ}, 1 ≤ N →
      let dt := T / (N : ℝ)
      ‖collocationPureTimeTrajectory (lobattoCollocationTableau p) g 0 dt (u 0) N - u T‖ =
        ((2 * p : ℝ) + 1) * |δ| * T * dt ^ (2 * p) ∧
      0 < ((2 * p : ℝ) + 1) * |δ| * T * dt ^ (2 * p)) ∧
    (¬ ∃ h₀ > 0, ∃ C ≥ 0, ∀ h ∈ Set.Ioc (0 : ℝ) h₀,
      ∀ Y : Fin (p + 1) → EuclideanSpace ℝ (Fin 1),
        (lobattoCollocationTableau p).IsStageSolutionNonauto (fun t _ ↦ g t) 0 h (u 0) Y →
        ‖(lobattoCollocationTableau p).stageOutNonauto (fun t _ ↦ g t) 0 h (u 0) Y - u h‖ ≤
          C * h ^ (2 * p + 2)) ∧
    (∀ {T : ℝ}, 0 < T → ¬ ∃ C ≥ 0, ∃ h₀ > 0, ∀ N : ℕ, 1 ≤ N → T / (N : ℝ) ≤ h₀ →
      ‖collocationPureTimeTrajectory (lobattoCollocationTableau p) g 0 (T / (N : ℝ)) (u 0) N -
        u T‖ ≤ C * (T / (N : ℝ)) ^ (2 * p + 1)) := by
  intro Q δ g u
  have hQ_low : ∀ r < 2 * p,
      (Quadrature.interpolatoryUnitRule (Quadrature.gaussLobattoUnitNodes p)).eval
        (fun τ : ℝ ↦ τ ^ r) = ((r : ℝ) + 1)⁻¹ := fun r hr ↦ by
    rw [← Quadrature.gaussLobattoUnitRule_def]
    exact (Quadrature.isExactOfDegree_gaussLobattoUnitRule hp).eval_pow (k := r) (by omega)
  have hdef : (Quadrature.interpolatoryUnitRule (Quadrature.gaussLobattoUnitNodes p)).eval
      (fun τ : ℝ ↦ τ ^ (2 * p)) - (((2 * p : ℕ) : ℝ) + 1)⁻¹ = δ := by
    dsimp only [δ, Q]; rw [Quadrature.gaussLobattoUnitRule_def]; push_cast; rfl
  have hδ_ne : δ ≠ 0 := by
    intro h0
    apply not_isExactOfDegree_gaussLobattoUnitRule hp
    rw [Quadrature.gaussLobattoUnitRule_def, Quadrature.UnitRule.isExactOfDegree_iff_pow]
    intro r hr
    rcases eq_or_lt_of_le hr with rfl | hlt
    · exact sub_eq_zero.mp (hdef.trans h0)
    · exact hQ_low r hlt
  have hδ_pos : 0 < |δ| := abs_pos.mpr hδ_ne
  obtain ⟨hf_s, hu_s, hloc, hglob, hbar_loc, hbar_glob⟩ :=
    collocation_scaled_monomial_spec (k := 2 * p) (lobattoCollocationTableau p)
      (lobattoCollocationTableau_def p) hQ_low hdef hδ_ne
      (by push_cast; rfl) (by push_cast; rfl)
  refine ⟨hδ_ne, hf_s, hu_s, ?_, ?_, hbar_loc le_rfl, fun {T} hT ↦ hbar_glob hT le_rfl⟩
  · intro h hh Y hY
    exact ⟨hloc h hh.le Y hY, mul_pos (mul_pos (by positivity) hδ_pos) (pow_pos hh _)⟩
  · intro T hT N hN dt
    have hdt_pos : 0 < dt := div_pos hT (by exact_mod_cast (by omega : 0 < N))
    exact ⟨hglob hT hN, mul_pos (mul_pos (mul_pos (by positivity) hδ_pos) hT) (pow_pos hdt_pos _)⟩

/-- **Strict order reduction below `2 * p + 1` for `(p + 1)`-stage uniform collocation (`1 ≤ p`,
Remark 4.2)**: for every `p ≥ 1`, `uniformCollocationTableau p` has a minimal failing monomial
quadrature degree `k ∈ [p + 1, 2 * p]`, so on $u'(t) = (k + 1) t^k$ it has exact local order
`k + 1 ≤ 2 * p + 1` and exact global order `k ≤ 2 * p`, refuting both local $O(h^{2p+2})$ and
global $O(\Delta t^{2p+1})$ superconvergence. -/
theorem uniformCollocation_not_superconvergent_two_mul_add_one {p : ℕ} (hp : 1 ≤ p) :
    ∃ k ∈ Set.Icc (p + 1) (2 * p),
      let Q := Quadrature.closedNewtonCotesRule p
      let δ : ℝ := Q.eval (fun τ : ℝ ↦ τ ^ k) - ((k : ℝ) + 1)⁻¹
      let g : ℝ → EuclideanSpace ℝ (Fin 1) :=
        fun t ↦ (((k : ℝ) + 1) * t ^ k) • EuclideanSpace.single 0 1
      let u : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ (t ^ (k + 1)) • EuclideanSpace.single 0 1
      δ ≠ 0 ∧
      ContDiff ℝ ∞ (Function.uncurry (fun t (_ : EuclideanSpace ℝ (Fin 1)) ↦ g t)) ∧
      (∀ {T : ℝ}, 0 < T → IsODESolution (fun t _ ↦ g t) T (u 0) u) ∧
      (¬ ∃ h₀ > 0, ∃ C ≥ 0, ∀ h ∈ Set.Ioc (0 : ℝ) h₀,
        ∀ Y : Fin (p + 1) → EuclideanSpace ℝ (Fin 1),
          (uniformCollocationTableau p).IsStageSolutionNonauto (fun t _ ↦ g t) 0 h (u 0) Y →
          ‖(uniformCollocationTableau p).stageOutNonauto (fun t _ ↦ g t) 0 h (u 0) Y - u h‖ ≤
            C * h ^ (2 * p + 2)) ∧
      (∀ {T : ℝ}, 0 < T → ¬ ∃ C ≥ 0, ∃ h₀ > 0, ∀ N : ℕ, 1 ≤ N → T / (N : ℝ) ≤ h₀ →
        ‖collocationPureTimeTrajectory (uniformCollocationTableau p) g 0 (T / (N : ℝ)) (u 0) N -
          u T‖ ≤ C * (T / (N : ℝ)) ^ (2 * p + 1)) := by
  classical
  have hex_le : ∃ k ≤ 2 * p,
      (Quadrature.closedNewtonCotesRule p).eval (fun τ : ℝ ↦ τ ^ k) ≠ ((k : ℝ) + 1)⁻¹ := by
    by_contra! hall
    exact not_isExactOfDegree_closedNewtonCotesRule hp
      (Quadrature.UnitRule.isExactOfDegree_iff_pow.mpr hall)
  rcases hex_le with ⟨k₀, hk₀_le, hk₀_ne⟩
  have hex : ∃ k : ℕ,
      (Quadrature.closedNewtonCotesRule p).eval (fun τ : ℝ ↦ τ ^ k) ≠ ((k : ℝ) + 1)⁻¹ :=
    ⟨k₀, hk₀_ne⟩
  let k : ℕ := Nat.find hex
  have hk_spec : (Quadrature.closedNewtonCotesRule p).eval (fun τ : ℝ ↦ τ ^ k) ≠ ((k : ℝ) + 1)⁻¹ :=
    Nat.find_spec hex
  have hk_upper : k ≤ 2 * p := (Nat.find_min' hex hk₀_ne).trans hk₀_le
  have hk_lower : p + 1 ≤ k := by
    by_contra hlt
    exact hk_spec
      ((Quadrature.isExactOfDegree_closedNewtonCotesRule p).eval_pow (k := k) (by omega))
  have hQ_low : ∀ r < k,
      (Quadrature.interpolatoryUnitRule (Quadrature.equidistantUnitNodes p)).eval
        (fun τ : ℝ ↦ τ ^ r) = ((r : ℝ) + 1)⁻¹ := fun r hr ↦ by
    rw [← Quadrature.closedNewtonCotesRule_def]
    exact not_not.mp (Nat.find_min hex hr)
  let δ : ℝ := (Quadrature.closedNewtonCotesRule p).eval (fun τ : ℝ ↦ τ ^ k) - ((k : ℝ) + 1)⁻¹
  have hdef : (Quadrature.interpolatoryUnitRule (Quadrature.equidistantUnitNodes p)).eval
      (fun τ : ℝ ↦ τ ^ k) - ((k : ℝ) + 1)⁻¹ = δ := by
    dsimp only [δ]; rw [← Quadrature.closedNewtonCotesRule_def]
  have hδ_ne : δ ≠ 0 := sub_ne_zero.mpr hk_spec
  obtain ⟨hf_s, hu_s, _, _, hbar_loc, hbar_glob⟩ :=
    collocation_scaled_monomial_spec (k := k) (uniformCollocationTableau p)
      (uniformCollocationTableau_def p) hQ_low hdef hδ_ne rfl rfl
  exact ⟨k, ⟨hk_lower, hk_upper⟩, hδ_ne, hf_s, hu_s,
    hbar_loc (by omega : k + 2 ≤ 2 * p + 2),
    fun {T} hT ↦ hbar_glob hT (by omega : k + 1 ≤ 2 * p + 1)⟩

/-- **Exact order `p + 1 = 2` for uniform collocation at `p = 1` (trapezoidal collocation)**: on
`u'(t) = 3 t^2 e₀`, `uniformCollocationTableau 1` has exact local error `(1 / 2) * h ^ 3` and exact
global error `(1 / 2) * T * dt ^ 2`, refuting local $O(h^4)$ and global $O(\Delta t^3)$. -/
theorem uniformCollocation_one_exact_order_two :
    let g : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ (3 * t ^ 2) • EuclideanSpace.single 0 1
    let u : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ (t ^ 3) • EuclideanSpace.single 0 1
    (∀ (h : ℝ), 0 ≤ h → ∀ Y : Fin 2 → EuclideanSpace ℝ (Fin 1),
      (uniformCollocationTableau 1).IsStageSolutionNonauto (fun t _ ↦ g t) 0 h (u 0) Y →
      ‖(uniformCollocationTableau 1).stageOutNonauto (fun t _ ↦ g t) 0 h (u 0) Y - u h‖ =
        (1 / 2) * h ^ 3) ∧
    (∀ {T : ℝ}, 0 < T → ∀ {N : ℕ}, 1 ≤ N →
      ‖collocationPureTimeTrajectory (uniformCollocationTableau 1) g 0 (T / (N : ℝ)) (u 0) N -
        u T‖ = (1 / 2) * T * (T / (N : ℝ)) ^ 2) ∧
    (¬ ∃ h₀ > 0, ∃ C ≥ 0, ∀ h ∈ Set.Ioc (0 : ℝ) h₀,
      ∀ Y : Fin 2 → EuclideanSpace ℝ (Fin 1),
        (uniformCollocationTableau 1).IsStageSolutionNonauto (fun t _ ↦ g t) 0 h (u 0) Y →
        ‖(uniformCollocationTableau 1).stageOutNonauto (fun t _ ↦ g t) 0 h (u 0) Y - u h‖ ≤
          C * h ^ 4) ∧
    (∀ {T : ℝ}, 0 < T → ¬ ∃ C ≥ 0, ∃ h₀ > 0, ∀ N : ℕ, 1 ≤ N → T / (N : ℝ) ≤ h₀ →
      ‖collocationPureTimeTrajectory (uniformCollocationTableau 1) g 0 (T / (N : ℝ)) (u 0) N -
        u T‖ ≤ C * (T / (N : ℝ)) ^ 3) := by
  intro g u
  have hQ_low : ∀ r : ℕ, r < 2 →
      (Quadrature.interpolatoryUnitRule (Quadrature.equidistantUnitNodes 1)).eval
        (fun τ : ℝ ↦ τ ^ r) = ((r : ℝ) + 1)⁻¹ := fun r hr ↦ by
    rw [← Quadrature.closedNewtonCotesRule_def]
    exact (Quadrature.isExactOfDegree_closedNewtonCotesRule 1).eval_pow (k := r) (by omega)
  have hdef : (Quadrature.interpolatoryUnitRule (Quadrature.equidistantUnitNodes 1)).eval
      (fun τ : ℝ ↦ τ ^ 2) - (((2 : ℕ) : ℝ) + 1)⁻¹ = 1 / 6 := by
    rw [← Quadrature.closedNewtonCotesRule_def, Quadrature.closedNewtonCotesRule_one,
      Quadrature.UnitRule.eval_apply, Fin.sum_univ_two]
    norm_num
  obtain ⟨_, _, hloc, hglob, hbar_loc, hbar_glob⟩ :=
    collocation_scaled_monomial_spec (k := 2) (a := 3) (c_err := 1 / 2)
      (uniformCollocationTableau 1) (uniformCollocationTableau_def 1) hQ_low hdef
      (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hloc, hglob, hbar_loc le_rfl, fun {T} hT ↦ hbar_glob hT le_rfl⟩

/-- **Exact order `p + 1 = 4` for uniform collocation at odd `p = 3` (Simpson `3/8` collocation)**:
on `u'(t) = 5 t^4 e₀`, `uniformCollocationTableau 3` has exact local error `(1 / 54) * h ^ 5` and
exact global error `(1 / 54) * T * dt ^ 4`, refuting local $O(h^6)$ and global $O(\Delta t^5)$. -/
theorem uniformCollocation_three_exact_order_four :
    let g : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ (5 * t ^ 4) • EuclideanSpace.single 0 1
    let u : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ (t ^ 5) • EuclideanSpace.single 0 1
    (∀ (h : ℝ), 0 ≤ h → ∀ Y : Fin 4 → EuclideanSpace ℝ (Fin 1),
      (uniformCollocationTableau 3).IsStageSolutionNonauto (fun t _ ↦ g t) 0 h (u 0) Y →
      ‖(uniformCollocationTableau 3).stageOutNonauto (fun t _ ↦ g t) 0 h (u 0) Y - u h‖ =
        (1 / 54) * h ^ 5) ∧
    (∀ {T : ℝ}, 0 < T → ∀ {N : ℕ}, 1 ≤ N →
      ‖collocationPureTimeTrajectory (uniformCollocationTableau 3) g 0 (T / (N : ℝ)) (u 0) N -
        u T‖ = (1 / 54) * T * (T / (N : ℝ)) ^ 4) ∧
    (¬ ∃ h₀ > 0, ∃ C ≥ 0, ∀ h ∈ Set.Ioc (0 : ℝ) h₀,
      ∀ Y : Fin 4 → EuclideanSpace ℝ (Fin 1),
        (uniformCollocationTableau 3).IsStageSolutionNonauto (fun t _ ↦ g t) 0 h (u 0) Y →
        ‖(uniformCollocationTableau 3).stageOutNonauto (fun t _ ↦ g t) 0 h (u 0) Y - u h‖ ≤
          C * h ^ 6) ∧
    (∀ {T : ℝ}, 0 < T → ¬ ∃ C ≥ 0, ∃ h₀ > 0, ∀ N : ℕ, 1 ≤ N → T / (N : ℝ) ≤ h₀ →
      ‖collocationPureTimeTrajectory (uniformCollocationTableau 3) g 0 (T / (N : ℝ)) (u 0) N -
        u T‖ ≤ C * (T / (N : ℝ)) ^ 5) := by
  intro g u
  have hQ_low : ∀ r : ℕ, r < 4 →
      (Quadrature.interpolatoryUnitRule (Quadrature.equidistantUnitNodes 3)).eval
        (fun τ : ℝ ↦ τ ^ r) = ((r : ℝ) + 1)⁻¹ := fun r hr ↦ by
    rw [← Quadrature.closedNewtonCotesRule_def]
    exact (Quadrature.isExactOfDegree_closedNewtonCotesRule 3).eval_pow (k := r) (by omega)
  have hdef : (Quadrature.interpolatoryUnitRule (Quadrature.equidistantUnitNodes 3)).eval
      (fun τ : ℝ ↦ τ ^ 4) - (((4 : ℕ) : ℝ) + 1)⁻¹ = 1 / 270 := by
    rw [← Quadrature.closedNewtonCotesRule_def]
    simpa using closedNewtonCotesRule_three.2.1
  obtain ⟨_, _, hloc, hglob, hbar_loc, hbar_glob⟩ :=
    collocation_scaled_monomial_spec (k := 4) (a := 5) (c_err := 1 / 54)
      (uniformCollocationTableau 3) (uniformCollocationTableau_def 3) hQ_low hdef
      (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hloc, hglob, hbar_loc le_rfl, fun {T} hT ↦ hbar_glob hT le_rfl⟩

/-- **Even-`p` parity cancellation on uniform nodes (`p = 2`, Simpson collocation)**: because
`closedNewtonCotesRule 2` is exact of degree `3`, `uniformCollocationTableau 2` achieves
Banach-space local $O(h^5)$ accuracy (`p + 3`, corresponding to global order `p + 2 = 4`),
explaining the word *"normally"* in Remark 4.2. -/
theorem norm_uniformCollocation_two_stageOut_superconvergence_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E → E}
    (hf_smooth : ContDiff ℝ 5 (Function.uncurry f)) {L Bf By : ℝ}
    (hf_lip : ∀ (t : ℝ) (u v : E), ‖f t u - f t v‖ ≤ L * ‖u - v‖)
    (hf_bound : ∀ k ≤ 5, ∀ q : ℝ × E, ‖iteratedFDeriv ℝ k (Function.uncurry f) q‖ ≤ Bf) :
    ∃ h₀ > 0, ∃ C ≥ 0, ∀ (t₀ h : ℝ) (y : ℝ → E) (Y : Fin 3 → E), h ∈ Set.Ioc 0 h₀ →
      (∀ t ∈ Set.Icc t₀ (t₀ + h), HasDerivAt y (f t (y t)) t) →
      (∀ k ≤ 5, ∀ t ∈ Set.Icc t₀ (t₀ + h),
        ‖iteratedDerivWithin k y (Set.Icc t₀ (t₀ + h)) t‖ ≤ By) →
      (uniformCollocationTableau 2).IsStageSolutionNonauto f t₀ h (y t₀) Y →
      ‖(uniformCollocationTableau 2).stageOutNonauto f t₀ h (y t₀) Y - y (t₀ + h)‖ ≤ C * h ^ 5 := by
  have h5 : ((3 : ℕ) : ℕ∞ω) + 2 = 5 := by norm_num
  exact norm_collocation_stageOut_superconvergence_le (M := 2) (d := 3) (by omega) (by omega)
    (Quadrature.injective_equidistantUnitNodes 2) (Quadrature.equidistantUnitNodes_mem_Icc 2)
    isExactOfDegree_three_closedNewtonCotesRule_two.1 (by rwa [h5]) hf_lip hf_bound

/-- **Exact order `p + 2 = 4 < 2 * p + 1 = 5` for uniform collocation at even `p = 2` (Simpson
collocation)**: on `u'(t) = 5 t^4 e₀`, `uniformCollocationTableau 2` has exact local error
`(1 / 24) * h ^ 5` and exact global error `(1 / 24) * T * dt ^ 4`, refuting local $O(h^6)$ and
right Gauss–Radau's global $O(\Delta t^5)$ superconvergent rate. -/
theorem uniformCollocation_two_exact_order_four :
    let g : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ (5 * t ^ 4) • EuclideanSpace.single 0 1
    let u : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ (t ^ 5) • EuclideanSpace.single 0 1
    (∀ (h : ℝ), 0 ≤ h → ∀ Y : Fin 3 → EuclideanSpace ℝ (Fin 1),
      (uniformCollocationTableau 2).IsStageSolutionNonauto (fun t _ ↦ g t) 0 h (u 0) Y →
      ‖(uniformCollocationTableau 2).stageOutNonauto (fun t _ ↦ g t) 0 h (u 0) Y - u h‖ =
        (1 / 24) * h ^ 5) ∧
    (∀ {T : ℝ}, 0 < T → ∀ {N : ℕ}, 1 ≤ N →
      ‖collocationPureTimeTrajectory (uniformCollocationTableau 2) g 0 (T / (N : ℝ)) (u 0) N -
        u T‖ = (1 / 24) * T * (T / (N : ℝ)) ^ 4) ∧
    (¬ ∃ h₀ > 0, ∃ C ≥ 0, ∀ h ∈ Set.Ioc (0 : ℝ) h₀,
      ∀ Y : Fin 3 → EuclideanSpace ℝ (Fin 1),
        (uniformCollocationTableau 2).IsStageSolutionNonauto (fun t _ ↦ g t) 0 h (u 0) Y →
        ‖(uniformCollocationTableau 2).stageOutNonauto (fun t _ ↦ g t) 0 h (u 0) Y - u h‖ ≤
          C * h ^ 6) ∧
    (∀ {T : ℝ}, 0 < T → ¬ ∃ C ≥ 0, ∃ h₀ > 0, ∀ N : ℕ, 1 ≤ N → T / (N : ℝ) ≤ h₀ →
      ‖collocationPureTimeTrajectory (uniformCollocationTableau 2) g 0 (T / (N : ℝ)) (u 0) N -
        u T‖ ≤ C * (T / (N : ℝ)) ^ 5) := by
  intro g u
  have hQ_low : ∀ r : ℕ, r < 4 →
      (Quadrature.interpolatoryUnitRule (Quadrature.equidistantUnitNodes 2)).eval
        (fun τ : ℝ ↦ τ ^ r) = ((r : ℝ) + 1)⁻¹ := fun r hr ↦ by
    rw [← Quadrature.closedNewtonCotesRule_def]
    exact isExactOfDegree_three_closedNewtonCotesRule_two.1.eval_pow (k := r) (by omega)
  have hdef : (Quadrature.interpolatoryUnitRule (Quadrature.equidistantUnitNodes 2)).eval
      (fun τ : ℝ ↦ τ ^ 4) - (((4 : ℕ) : ℝ) + 1)⁻¹ = 1 / 120 := by
    rw [← Quadrature.closedNewtonCotesRule_def]
    simpa using isExactOfDegree_three_closedNewtonCotesRule_two.2.1
  obtain ⟨_, _, hloc, hglob, hbar_loc, hbar_glob⟩ :=
    collocation_scaled_monomial_spec (k := 4) (a := 5) (c_err := 1 / 24)
      (uniformCollocationTableau 2) (uniformCollocationTableau_def 2) hQ_low hdef
      (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hloc, hglob, hbar_loc le_rfl, fun {T} hT ↦ hbar_glob hT le_rfl⟩

end Papers.arxiv_2312_09592
