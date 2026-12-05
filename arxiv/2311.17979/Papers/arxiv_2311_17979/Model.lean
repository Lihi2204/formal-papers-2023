module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cameron Gallinger, Lea Popovic, "Asymmetric
   autocatalytic reactions and their stationary distribution", arXiv:2311.17979,
   https://arxiv.org/abs/2311.17979. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Queueing.InfiniteServer
public import Mathlib.Algebra.Order.Antidiag.Pi

import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Open Togashi–Kaneko Autocatalytic Reaction Model, Generator, Adjoint, and Uniqueness

This module formalizes the continuous-time Markov chain for the open Togashi–Kaneko
autocatalytic reaction network on $\mathbb{N}^d$ from Section 2 of Cameron Gallinger and
Lea Popovic, *Asymmetric autocatalytic reactions and their stationary distribution*
(`arXiv:2311.17979`).

We define standard coordinate unit vectors, guarded mass-action transition rates $q_{a, b}$, the
generator $\mathcal{A}$, and its formal adjoint $\mathcal{A}^*$. We prove finite-ball duality,
total-mass lumpability to `ProbabilityTheory.mmInfGenerator` and `ProbabilityTheory.mmInfKernel`,
exact shell telescoping of $\mathcal{A}^*$ on $E_n = \{a \in \mathbb{N}^d \mid \sum_i a_i = n\}$,
stationary `ProbabilityTheory.poissonMeasure` level marginals of rate $(\sum_i \lambda_i)/\delta$,
and uniqueness of the global-balance stationary distribution.

## Main declarations

- `Papers.arxiv_2311_17979.unitVec`, `tkRate`, `tkGenerator`, `tkAdjoint`: basis vectors, rates,
  generator, and formal adjoint.
- `Papers.arxiv_2311_17979.tkBall`, `levelSum`, `tkPoissonLevel`: closed simplex ball, shell
  marginal sum, and stationary total-mass Poisson weights.
- `Papers.arxiv_2311_17979.sum_mul_tkGenerator_eq_tkAdjoint`: finite-ball duality.
- `Papers.arxiv_2311_17979.tkGenerator_comp_sum`, `tk_totalMass_kernel_invariant`: lumpability
  to `mmInfGenerator` and invariant Poisson measure for `mmInfKernel`.
- `Papers.arxiv_2311_17979.sum_ball_tkAdjoint`, `tk_stationary_level_marginal`: ball
  telescoping and stationary Poisson level marginals.
- `Papers.arxiv_2311_17979.tk_global_balance_unique`, `tk_stationary_witness_dim_one`:
  uniqueness of global-balance probability weights and $d = 1$ non-vacuity witness.

## Source correspondence

All references correspond to `CG_paper.tex` (Section 2,
lines 91–112 and 194–208):

- `\eqref{acreactions}` and `\eqref{transrates}` (species-indexed $\lambda_i$, lumped rate
  $\sum_i \lambda_i$): `tkRate`, `tkRate_self`, `tkRate_add_unitVec`, `tkRate_sub_unitVec`,
  `tkRate_swap_unitVec`.
- Total-mass lumpability and Poisson stationary distribution of $(N(t))_{t \ge 0}$:
  `tkGenerator_comp_sum`, `tkGenerator_totalMass`, `tkPoissonLevel`,
  `tkPoissonLevel_eq_poissonMeasure_real`, `hasSum_tkPoissonLevel`,
  `tk_totalMass_kernel_reversible`, `tk_totalMass_kernel_invariant`.
- `\eqref{generator}` and `\eqref{adjoint}`: `tkGenerator`, `tkAdjoint`,
  `tkGenerator_eq_sum_tkRate`, `tkAdjoint_eq_sum_tkRate`, `sum_mul_tkGenerator_eq_tkAdjoint`.
- Level marginals and uniqueness: `levelSum`, `levelSum_tkAdjoint`, `sum_ball_tkAdjoint`,
  `tk_stationary_level_marginal`, `tk_global_balance_unique`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Filter MeasureTheory Real
open scoped NNReal Topology

namespace Papers.arxiv_2311_17979

section UnitVectors

/-- The $i$-th standard unit basis vector $e_i \in \mathbb{N}^d$. -/
def unitVec {d : ℕ} (i : Fin d) : Fin d → ℕ := Pi.single i 1

/-- Definitional equation for `unitVec`. -/
lemma unitVec_def {d : ℕ} (i : Fin d) : unitVec i = Pi.single i 1 := rfl

/-- Coordinate evaluation of `unitVec i`. -/
@[simp, grind =]
lemma unitVec_apply {d : ℕ} (i k : Fin d) : unitVec i k = if k = i then 1 else 0 := by
  simp [unitVec_def, Pi.single_apply]

/-- Diagonal evaluation `(unitVec i) i = 1`. -/
lemma unitVec_self {d : ℕ} (i : Fin d) : unitVec i i = 1 := by simp

/-- Off-diagonal evaluation `(unitVec i) k = 0` for `k ≠ i`. -/
lemma unitVec_of_ne {d : ℕ} {i k : Fin d} (h : k ≠ i) : unitVec i k = 0 := by simp [h]

/-- The total mass of `unitVec i` equals $1$. -/
lemma sum_unitVec {d : ℕ} (i : Fin d) : ∑ k : Fin d, unitVec i k = 1 := by simp

/-- Distinct indices yield distinct unit basis vectors. -/
lemma unitVec_injective {d : ℕ} : Function.Injective (unitVec (d := d)) := by
  intro i j hij; have h := congrFun hij i; simp only [unitVec_apply, ↓reduceIte] at h
  by_contra hne; simp [hne] at h

private lemma sum_add_unitVec {d : ℕ} (a : Fin d → ℕ) (i : Fin d) :
    ∑ k : Fin d, (a + unitVec i) k = (∑ k : Fin d, a k) + 1 := by
  simp [Pi.add_apply, Finset.sum_add_distrib]

private lemma sum_sub_unitVec_add_one {d : ℕ} {a : Fin d → ℕ} {i : Fin d} (hi : 1 ≤ a i) :
    (∑ k : Fin d, (a - unitVec i) k) + 1 = ∑ k : Fin d, a k := by
  rw [← sum_unitVec i, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hki : k = i
  · subst hki; simp only [Pi.sub_apply, unitVec_apply, ↓reduceIte]; omega
  · simp [Pi.sub_apply, hki]

private lemma sum_sub_unitVec {d : ℕ} {a : Fin d → ℕ} {i : Fin d} (hi : 1 ≤ a i) :
    ∑ k : Fin d, (a - unitVec i) k = (∑ k : Fin d, a k) - 1 := by
  have h := sum_sub_unitVec_add_one hi; omega

private lemma sum_sub_unitVec_add_unitVec {d : ℕ} {a : Fin d → ℕ} {i j : Fin d} (hj : 1 ≤ a j) :
    ∑ k : Fin d, (a - unitVec j + unitVec i) k = ∑ k : Fin d, a k := by
  rw [sum_add_unitVec, sum_sub_unitVec_add_one hj]

private lemma sub_unitVec_add_unitVec_comm {d : ℕ} (a : Fin d → ℕ) {i j : Fin d} (hij : i ≠ j) :
    a - unitVec j + unitVec i = a + unitVec i - unitVec j := by
  ext k; by_cases hki : k = i
  · subst hki; simp [Pi.add_apply, Pi.sub_apply, hij]
  · by_cases hkj : k = j <;> simp [Pi.add_apply, Pi.sub_apply, hki, hkj, Ne.symm hij]

private lemma add_unitVec_sub_unitVec {d : ℕ} (a : Fin d → ℕ) (i : Fin d) :
    (a + unitVec i) - unitVec i = a := by ext k; simp [Pi.add_apply, Pi.sub_apply]

private lemma sub_unitVec_add_unitVec {d : ℕ} {a : Fin d → ℕ} {i : Fin d} (hi : 1 ≤ a i) :
    (a - unitVec i) + unitVec i = a := by
  ext k; by_cases hki : k = i
  · subst hki; simp only [Pi.add_apply, Pi.sub_apply, unitVec_apply, ↓reduceIte]; omega
  · simp [Pi.add_apply, Pi.sub_apply, hki]

private lemma sub_unitVec_add_unitVec_cancel {d : ℕ} {a : Fin d → ℕ} {i j : Fin d}
    (hj : 1 ≤ a j) : (a - unitVec j + unitVec i) + unitVec j - unitVec i = a := by
  rw [add_right_comm, sub_unitVec_add_unitVec hj, add_unitVec_sub_unitVec]

private lemma add_unitVec_sub_unitVec_cancel {d : ℕ} {a : Fin d → ℕ} {i j : Fin d}
    (hij : i ≠ j) (hi : 1 ≤ a i) : (a + unitVec j - unitVec i) - unitVec j + unitVec i = a := by
  rw [← sub_unitVec_add_unitVec_comm a (Ne.symm hij), add_unitVec_sub_unitVec,
    sub_unitVec_add_unitVec hi]

private lemma add_unitVec_inj {d : ℕ} (a : Fin d → ℕ) {i j : Fin d}
    (h : a + unitVec i = a + unitVec j) : i = j := unitVec_injective (add_left_cancel h)

private lemma sub_unitVec_inj {d : ℕ} {a : Fin d → ℕ} {i j : Fin d}
    (hi : 1 ≤ a i) (h : a - unitVec i = a - unitVec j) : i = j := by
  by_contra hij; have hk := congrFun h i
  simp only [Pi.sub_apply, unitVec_apply, ↓reduceIte, hij, Nat.sub_zero] at hk; omega

private lemma swap_unitVec_inj {d : ℕ} {a : Fin d → ℕ} {i j i' j' : Fin d}
    (hij : i ≠ j) (hj : 1 ≤ a j) (hi'j' : i' ≠ j')
    (h : a - unitVec j + unitVec i = a - unitVec j' + unitVec i') : i = i' ∧ j = j' := by
  have hii' : i = i' := by
    by_contra hne; have hk := congrFun h i
    simp only [Pi.add_apply, Pi.sub_apply, unitVec_apply, ↓reduceIte, hij, hne] at hk
    by_cases hij' : i = j' <;> [simp [hij'] at hk; simp [hij'] at hk]; omega
  subst hii'; refine ⟨rfl, ?_⟩; by_contra hjj'; have hk := congrFun h j
  simp only [Pi.add_apply, Pi.sub_apply, unitVec_apply, ↓reduceIte, Ne.symm hij, hjj'] at hk; omega

private lemma ne_of_sum_ne {d : ℕ} {x y : Fin d → ℕ} (h : ∑ k, x k ≠ ∑ k, y k) : x ≠ y :=
  fun heq ↦ h (congrArg (fun z : Fin d → ℕ ↦ ∑ k, z k) heq)

private lemma add_unitVec_ne_self {d : ℕ} (a : Fin d → ℕ) (i : Fin d) : a + unitVec i ≠ a :=
  ne_of_sum_ne (by rw [sum_add_unitVec]; omega)

private lemma sub_unitVec_ne_self {d : ℕ} {a : Fin d → ℕ} {i : Fin d} (hi : 1 ≤ a i) :
    a - unitVec i ≠ a := ne_of_sum_ne (by have hs1 := sum_sub_unitVec_add_one hi; omega)

private lemma swap_unitVec_ne_self {d : ℕ} {a : Fin d → ℕ} {i j : Fin d} (hij : i ≠ j) :
    a - unitVec j + unitVec i ≠ a := by
  intro h; have hk := congrFun h i
  simp only [Pi.add_apply, Pi.sub_apply, unitVec_apply, ↓reduceIte, hij] at hk; omega

private lemma add_unitVec_ne_sub_unitVec {d : ℕ} (a : Fin d → ℕ) (i : Fin d)
    {j : Fin d} (hj : 1 ≤ a j) : a + unitVec i ≠ a - unitVec j :=
  ne_of_sum_ne (by rw [sum_add_unitVec]; have hs1 := sum_sub_unitVec_add_one hj; omega)

private lemma add_unitVec_ne_swap_unitVec {d : ℕ} (a : Fin d → ℕ) (i : Fin d)
    {i' j' : Fin d} (hj' : 1 ≤ a j') : a + unitVec i ≠ a - unitVec j' + unitVec i' :=
  ne_of_sum_ne (by rw [sum_add_unitVec, sum_sub_unitVec_add_unitVec hj']; omega)

private lemma sub_unitVec_ne_swap_unitVec {d : ℕ} {a : Fin d → ℕ} {k i j : Fin d}
    (hk : 1 ≤ a k) (hj : 1 ≤ a j) : a - unitVec k ≠ a - unitVec j + unitVec i :=
  ne_of_sum_ne (by
    rw [sum_sub_unitVec_add_unitVec hj]; have hs1 := sum_sub_unitVec_add_one hk; omega)

end UnitVectors

section TransitionRates

/-- Transition rate $q_{a, b}$ of the open Togashi–Kaneko autocatalytic Markov chain from state
$a \in \mathbb{N}^d$ to state $b \in \mathbb{N}^d$, with autocatalytic rates $\kappa_i$, inflow
rates $\lambda_i$, and uniform per-molecule outflow rate $\delta$. -/
def tkRate {d : ℕ} (κ lam : Fin d → ℝ) (δ : ℝ) (a b : Fin d → ℕ) : ℝ :=
  (∑ i : Fin d, ∑ j : Fin d,
    if i ≠ j ∧ 1 ≤ a j ∧ b = a - unitVec j + unitVec i then
      κ i * (a i : ℝ) * (a j : ℝ) else 0) +
  (∑ i : Fin d, if b = a + unitVec i then lam i else 0) +
  (∑ i : Fin d, if 1 ≤ a i ∧ b = a - unitVec i then δ * (a i : ℝ) else 0)

/-- Definitional equation for `tkRate`. -/
lemma tkRate_def {d : ℕ} (κ lam : Fin d → ℝ) (δ : ℝ) (a b : Fin d → ℕ) :
    tkRate κ lam δ a b =
      (∑ i : Fin d, ∑ j : Fin d, if i ≠ j ∧ 1 ≤ a j ∧ b = a - unitVec j + unitVec i then
          κ i * (a i : ℝ) * (a j : ℝ) else 0) +
      (∑ i : Fin d, if b = a + unitVec i then lam i else 0) +
      (∑ i : Fin d, if 1 ≤ a i ∧ b = a - unitVec i then δ * (a i : ℝ) else 0) := rfl

private lemma tkRate_swap_sum_eq_zero {d : ℕ} (κ : Fin d → ℝ) {a b : Fin d → ℕ}
    (h : ∀ i j, i ≠ j → 1 ≤ a j → b ≠ a - unitVec j + unitVec i) :
    (∑ i : Fin d, ∑ j : Fin d, if i ≠ j ∧ 1 ≤ a j ∧ b = a - unitVec j + unitVec i then
        κ i * (a i : ℝ) * (a j : ℝ) else 0) = 0 :=
  Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
    split_ifs with hp <;> [exact absurd hp.2.2 (h i j hp.1 hp.2.1); rfl]

private lemma tkRate_add_sum_eq_zero {d : ℕ} (lam : Fin d → ℝ) {a b : Fin d → ℕ}
    (h : ∀ i, b ≠ a + unitVec i) :
    (∑ i : Fin d, if b = a + unitVec i then lam i else 0) = 0 :=
  Finset.sum_eq_zero fun i _ ↦ by split_ifs with hp <;> [exact absurd hp (h i); rfl]

private lemma tkRate_sub_sum_eq_zero {d : ℕ} (δ : ℝ) {a b : Fin d → ℕ}
    (h : ∀ i, 1 ≤ a i → b ≠ a - unitVec i) :
    (∑ i : Fin d, if 1 ≤ a i ∧ b = a - unitVec i then δ * (a i : ℝ) else 0) = 0 :=
  Finset.sum_eq_zero fun i _ ↦ by split_ifs with hp <;> [exact absurd hp.2 (h i hp.1); rfl]

/-- Diagonal transition rates vanish: $q_{a, a} = 0$. -/
@[simp, grind =]
lemma tkRate_self {d : ℕ} (κ lam : Fin d → ℝ) (δ : ℝ) (a : Fin d → ℕ) :
    tkRate κ lam δ a a = 0 := by
  rw [tkRate_def, tkRate_swap_sum_eq_zero κ (fun _ _ hij _ ↦ (swap_unitVec_ne_self hij).symm),
    tkRate_add_sum_eq_zero lam (fun i ↦ (add_unitVec_ne_self a i).symm),
    tkRate_sub_sum_eq_zero δ (fun _ hi ↦ (sub_unitVec_ne_self hi).symm), add_zero, add_zero]

/-- Inflow transition rate $q_{a, a + e_i} = \lambda_i$. -/
@[simp, grind =]
lemma tkRate_add_unitVec {d : ℕ} (κ lam : Fin d → ℝ) (δ : ℝ) (a : Fin d → ℕ) (i : Fin d) :
    tkRate κ lam δ a (a + unitVec i) = lam i := by
  rw [tkRate_def, tkRate_swap_sum_eq_zero κ (fun _ _ _ hj ↦ add_unitVec_ne_swap_unitVec a i hj),
    tkRate_sub_sum_eq_zero δ (fun _ hk ↦ add_unitVec_ne_sub_unitVec a i hk), zero_add, add_zero,
    Finset.sum_eq_single i]
  · simp
  · intro k _ hki; split_ifs with h <;> [exact absurd (add_unitVec_inj a h).symm hki; rfl]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

/-- Outflow transition rate $q_{a, a - e_i} = \delta a_i$. -/
lemma tkRate_sub_unitVec {d : ℕ} (κ lam : Fin d → ℝ) (δ : ℝ) (a : Fin d → ℕ) (i : Fin d) :
    tkRate κ lam δ a (a - unitVec i) = δ * (a i : ℝ) := by
  by_cases hi : 1 ≤ a i
  · rw [tkRate_def, tkRate_swap_sum_eq_zero κ (fun _ _ _ hj ↦ sub_unitVec_ne_swap_unitVec hi hj),
      tkRate_add_sum_eq_zero lam (fun k ↦ (add_unitVec_ne_sub_unitVec a k hi).symm),
      zero_add, zero_add, Finset.sum_eq_single i]
    · simp [hi]
    · intro k _ hki; split_ifs with h <;> [exact absurd (sub_unitVec_inj hi h.2).symm hki; rfl]
    · exact fun hi' ↦ absurd (Finset.mem_univ i) hi'
  · have hai : a i = 0 := by omega
    have hsub : a - unitVec i = a := by
      ext k; by_cases hki : k = i <;> simp [Pi.sub_apply, hki, hai]
    rw [hsub, tkRate_self, hai, Nat.cast_zero, mul_zero]

/-- Autocatalytic rate $q_{a, a - e_j + e_i} = \kappa_i a_i a_j$ for $i \neq j$, $a_j \ge 1$. -/
lemma tkRate_swap_unitVec {d : ℕ} (κ lam : Fin d → ℝ) (δ : ℝ) {a : Fin d → ℕ}
    {i j : Fin d} (hij : i ≠ j) (hj : 1 ≤ a j) :
    tkRate κ lam δ a (a - unitVec j + unitVec i) = κ i * (a i : ℝ) * (a j : ℝ) := by
  rw [tkRate_def, tkRate_add_sum_eq_zero lam (fun k ↦ (add_unitVec_ne_swap_unitVec a k hj).symm),
    tkRate_sub_sum_eq_zero δ (fun _ hk ↦ (sub_unitVec_ne_swap_unitVec hk hj).symm),
    add_zero, add_zero, Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp [hij, hj]
    · intro l _ hlj
      split_ifs with h <;> [exact absurd (swap_unitVec_inj hij hj h.1 h.2.2).2.symm hlj; rfl]
    · exact fun hj' ↦ absurd (Finset.mem_univ j) hj'
  · intro k _ hki; exact Finset.sum_eq_zero fun _ _ ↦ by
      split_ifs with h <;> [exact absurd (swap_unitVec_inj hij hj h.1 h.2.2).1.symm hki; rfl]
  · exact fun hi' ↦ absurd (Finset.mem_univ i) hi'

/-- Nonnegativity of `tkRate` under nonnegative reaction rate constants. -/
lemma tkRate_nonneg {d : ℕ} {κ lam : Fin d → ℝ} {δ : ℝ}
    (hκ : ∀ i, 0 ≤ κ i) (hlam : ∀ i, 0 ≤ lam i) (hδ : 0 ≤ δ)
    (a b : Fin d → ℕ) : 0 ≤ tkRate κ lam δ a b := by
  rw [tkRate_def]; refine add_nonneg (add_nonneg ?_ ?_) ?_
  · exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun _ _ ↦ by
      split_ifs <;> [exact mul_nonneg (mul_nonneg (hκ i) (Nat.cast_nonneg _)) (Nat.cast_nonneg _);
        exact le_rfl]
  · exact Finset.sum_nonneg fun i _ ↦ by split_ifs <;> [exact hlam i; exact le_rfl]
  · exact Finset.sum_nonneg fun _ _ ↦ by
      split_ifs <;> [exact mul_nonneg hδ (Nat.cast_nonneg _); exact le_rfl]

/-- Vanishing of `tkRate κ lam δ a b` whenever `b` is not reachable from `a` by an elementary
reaction transition. -/
lemma tkRate_eq_zero_of_not_adj {d : ℕ} (κ lam : Fin d → ℝ) (δ : ℝ) {a b : Fin d → ℕ}
    (hadd : ∀ i, b ≠ a + unitVec i) (hsub : ∀ i, 1 ≤ a i → b ≠ a - unitVec i)
    (hswap : ∀ i j, i ≠ j → 1 ≤ a j → b ≠ a - unitVec j + unitVec i) :
    tkRate κ lam δ a b = 0 := by
  rw [tkRate_def, tkRate_swap_sum_eq_zero κ hswap, tkRate_add_sum_eq_zero lam hadd,
    tkRate_sub_sum_eq_zero δ hsub, add_zero, add_zero]

private lemma tkRate_incoming_add {d : ℕ} (κ lam : Fin d → ℝ) (δ : ℝ)
    (a : Fin d → ℕ) (i : Fin d) :
    tkRate κ lam δ (a + unitVec i) a = δ * ((a i + 1 : ℕ) : ℝ) := by
  nth_rw 2 [← add_unitVec_sub_unitVec a i]; rw [tkRate_sub_unitVec]; simp [Pi.add_apply]

private lemma tkRate_incoming_sub {d : ℕ} (κ lam : Fin d → ℝ) (δ : ℝ)
    {a : Fin d → ℕ} {i : Fin d} (hi : 1 ≤ a i) :
    tkRate κ lam δ (a - unitVec i) a = lam i := by
  nth_rw 2 [← sub_unitVec_add_unitVec hi]; exact tkRate_add_unitVec κ lam δ (a - unitVec i) i

private lemma tkRate_incoming_swap {d : ℕ} (κ lam : Fin d → ℝ) (δ : ℝ)
    {a : Fin d → ℕ} {i j : Fin d} (hij : i ≠ j) (hi : 1 ≤ a i) :
    tkRate κ lam δ (a + unitVec j - unitVec i) a =
      κ i * ((a i - 1 : ℕ) : ℝ) * ((a j + 1 : ℕ) : ℝ) := by
  have hj : 1 ≤ (a + unitVec j - unitVec i) j := by
    simp only [Pi.sub_apply, Pi.add_apply, unitVec_apply, ↓reduceIte, Ne.symm hij, Nat.sub_zero]
    omega
  nth_rw 2 [← add_unitVec_sub_unitVec_cancel hij hi]
  rw [tkRate_swap_unitVec κ lam δ hij hj]; simp [Pi.sub_apply, Pi.add_apply, hij, Ne.symm hij]

private lemma sum_bounds_of_tkRate_ne_zero {d : ℕ} {κ lam : Fin d → ℝ} {δ : ℝ}
    {a b : Fin d → ℕ} (h : tkRate κ lam δ a b ≠ 0) :
    (∑ k, b k ≤ (∑ k, a k) + 1) ∧ (∑ k, a k ≤ (∑ k, b k) + 1) := by
  by_contra hnot; apply h; apply tkRate_eq_zero_of_not_adj
  · intro i heq; have hs := congrArg (fun x : Fin d → ℕ ↦ ∑ k, x k) heq
    rw [sum_add_unitVec] at hs; exact hnot ⟨by omega, by omega⟩
  · intro i hi heq; have hs := congrArg (fun x : Fin d → ℕ ↦ ∑ k, x k) heq
    have hs1 := sum_sub_unitVec_add_one hi; exact hnot ⟨by omega, by omega⟩
  · intro i j _ hj heq; have hs := congrArg (fun x : Fin d → ℕ ↦ ∑ k, x k) heq
    rw [sum_sub_unitVec_add_unitVec hj] at hs; exact hnot ⟨by omega, by omega⟩

private lemma tkRate_eq_lam_of_sum_succ {d : ℕ} (κ lam : Fin d → ℝ) (δ : ℝ)
    {a b : Fin d → ℕ} (hsum : ∑ k, b k = (∑ k, a k) + 1) :
    tkRate κ lam δ a b = ∑ i : Fin d, if b = a + unitVec i then lam i else 0 := by
  rw [tkRate_def, tkRate_swap_sum_eq_zero κ (fun _ _ _ hj heq ↦ by
      have hs := congrArg (fun x : Fin d → ℕ ↦ ∑ k, x k) heq
      rw [sum_sub_unitVec_add_unitVec hj] at hs; omega),
    tkRate_sub_sum_eq_zero δ (fun _ hi heq ↦ by
      have hs := congrArg (fun x : Fin d → ℕ ↦ ∑ k, x k) heq
      have hs1 := sum_sub_unitVec_add_one hi; omega), zero_add, add_zero]

private lemma tkRate_eq_delta_of_sum_pred {d : ℕ} (κ lam : Fin d → ℝ) (δ : ℝ)
    {a b : Fin d → ℕ} (hsum : ∑ k, a k = (∑ k, b k) + 1) :
    tkRate κ lam δ a b =
      ∑ i : Fin d, if a = b + unitVec i then δ * ((b i + 1 : ℕ) : ℝ) else 0 := by
  rw [tkRate_def, tkRate_swap_sum_eq_zero κ (fun _ _ _ hj heq ↦ by
      have hs := congrArg (fun x : Fin d → ℕ ↦ ∑ k, x k) heq
      rw [sum_sub_unitVec_add_unitVec hj] at hs; omega),
    tkRate_add_sum_eq_zero lam (fun i heq ↦ by
      have hs := congrArg (fun x : Fin d → ℕ ↦ ∑ k, x k) heq
      rw [sum_add_unitVec] at hs; omega), zero_add, zero_add]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hai : 1 ≤ a i
  · by_cases hsub : b = a - unitVec i
    · have heq : a = b + unitVec i := by rw [hsub, sub_unitVec_add_unitVec hai]
      have hbi : a i = b i + 1 := by simpa [Pi.add_apply] using congrFun heq i
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hai, hsub⟩ h),
        ite_eq_left_iff.mpr (fun h ↦ absurd heq h), hbi]
    · have hne : a ≠ b + unitVec i := fun heq ↦ hsub (by rw [heq, add_unitVec_sub_unitVec])
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hsub),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
  · have hne : a ≠ b + unitVec i := fun heq ↦ by
      have hpt := congrFun heq i; simp only [Pi.add_apply, unitVec_apply, ↓reduceIte] at hpt; omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hai), ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]

end TransitionRates

section GeneratorAndAdjoint

/-- Markov generator $\mathcal{A}$ acting on observables $f : \mathbb{N}^d \to \mathbb{R}$. -/
def tkGenerator {d : ℕ} (κ lam : Fin d → ℝ) (δ : ℝ)
    (f : (Fin d → ℕ) → ℝ) (a : Fin d → ℕ) : ℝ :=
  (∑ i : Fin d, ∑ j : Fin d, if i ≠ j ∧ 1 ≤ a j then
      κ i * (a i : ℝ) * (a j : ℝ) * (f (a - unitVec j + unitVec i) - f a) else 0) +
  (∑ i : Fin d, lam i * (f (a + unitVec i) - f a)) +
  (∑ i : Fin d, if 1 ≤ a i then δ * (a i : ℝ) * (f (a - unitVec i) - f a) else 0)

/-- Definitional equation for `tkGenerator`. -/
lemma tkGenerator_def {d : ℕ} (κ lam : Fin d → ℝ) (δ : ℝ)
    (f : (Fin d → ℕ) → ℝ) (a : Fin d → ℕ) :
    tkGenerator κ lam δ f a =
      (∑ i : Fin d, ∑ j : Fin d, if i ≠ j ∧ 1 ≤ a j then
          κ i * (a i : ℝ) * (a j : ℝ) * (f (a - unitVec j + unitVec i) - f a) else 0) +
      (∑ i : Fin d, lam i * (f (a + unitVec i) - f a)) +
      (∑ i : Fin d, if 1 ≤ a i then δ * (a i : ℝ) * (f (a - unitVec i) - f a) else 0) := rfl

/-- The generator vanishes on the zero observable. -/
@[simp]
lemma tkGenerator_zero {d : ℕ} (κ lam : Fin d → ℝ) (δ : ℝ) (a : Fin d → ℕ) :
    tkGenerator κ lam δ 0 a = 0 := by simp [tkGenerator_def]

/-- The generator vanishes on every constant observable. -/
lemma tkGenerator_const {d : ℕ} (κ lam : Fin d → ℝ) (δ c : ℝ) (a : Fin d → ℕ) :
    tkGenerator κ lam δ (fun _ ↦ c) a = 0 := by simp [tkGenerator_def]

/-- Pointwise additivity of `tkGenerator` in the observable. -/
lemma tkGenerator_add {d : ℕ} (κ lam : Fin d → ℝ) (δ : ℝ)
    (f g : (Fin d → ℕ) → ℝ) (a : Fin d → ℕ) :
    tkGenerator κ lam δ (f + g) a = tkGenerator κ lam δ f a + tkGenerator κ lam δ g a := by
  simp only [tkGenerator_def, Pi.add_apply]
  have h1 : (∑ i : Fin d, ∑ j : Fin d, if i ≠ j ∧ 1 ≤ a j then κ i * (a i : ℝ) * (a j : ℝ) *
      ((f (a - unitVec j + unitVec i) + g (a - unitVec j + unitVec i)) - (f a + g a)) else 0) =
      (∑ i : Fin d, ∑ j : Fin d, if i ≠ j ∧ 1 ≤ a j then κ i * (a i : ℝ) * (a j : ℝ) *
        (f (a - unitVec j + unitVec i) - f a) else 0) +
      (∑ i : Fin d, ∑ j : Fin d, if i ≠ j ∧ 1 ≤ a j then κ i * (a i : ℝ) * (a j : ℝ) *
        (g (a - unitVec j + unitVec i) - g a) else 0) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  have h2 : (∑ i : Fin d, lam i * ((f (a + unitVec i) + g (a + unitVec i)) - (f a + g a))) =
      (∑ i : Fin d, lam i * (f (a + unitVec i) - f a)) +
      (∑ i : Fin d, lam i * (g (a + unitVec i) - g a)) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h3 : (∑ i : Fin d, if 1 ≤ a i then δ * (a i : ℝ) *
      ((f (a - unitVec i) + g (a - unitVec i)) - (f a + g a)) else 0) =
      (∑ i : Fin d, if 1 ≤ a i then δ * (a i : ℝ) * (f (a - unitVec i) - f a) else 0) +
      (∑ i : Fin d, if 1 ≤ a i then δ * (a i : ℝ) * (g (a - unitVec i) - g a) else 0) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  linarith

/-- Pointwise homogeneity of `tkGenerator` under scalar multiplication. -/
lemma tkGenerator_smul {d : ℕ} (κ lam : Fin d → ℝ) (δ c : ℝ)
    (f : (Fin d → ℕ) → ℝ) (a : Fin d → ℕ) :
    tkGenerator κ lam δ (c • f) a = c * tkGenerator κ lam δ f a := by
  simp only [tkGenerator_def, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]; congr 1
  · congr 1
    · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
    · exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

/-- Pointwise subtraction of `tkGenerator` in the observable. -/
lemma tkGenerator_sub {d : ℕ} (κ lam : Fin d → ℝ) (δ : ℝ)
    (f g : (Fin d → ℕ) → ℝ) (a : Fin d → ℕ) :
    tkGenerator κ lam δ (f - g) a = tkGenerator κ lam δ f a - tkGenerator κ lam δ g a := by
  have hfg : f - g = f + (-1 : ℝ) • g := by ext x; simp [sub_eq_add_neg]
  rw [hfg, tkGenerator_add, tkGenerator_smul]; ring

/-- Formal adjoint $\mathcal{A}^*$ of `tkGenerator` acting on $p : \mathbb{N}^d \to \mathbb{R}$.
-/
def tkAdjoint {d : ℕ} (κ lam : Fin d → ℝ) (δ : ℝ)
    (p : (Fin d → ℕ) → ℝ) (a : Fin d → ℕ) : ℝ :=
  (∑ i : Fin d, ∑ j : Fin d, if i ≠ j ∧ 1 ≤ a i then
      κ i * ((a i - 1 : ℕ) : ℝ) * ((a j + 1 : ℕ) : ℝ) * p (a + unitVec j - unitVec i) -
        κ j * (a j : ℝ) * (a i : ℝ) * p a else 0) +
  (∑ i : Fin d, (δ * ((a i + 1 : ℕ) : ℝ) * p (a + unitVec i) - lam i * p a)) +
  (∑ i : Fin d, ((if 1 ≤ a i then lam i * p (a - unitVec i) else 0) - δ * (a i : ℝ) * p a))

/-- Definitional equation for `tkAdjoint`. -/
lemma tkAdjoint_def {d : ℕ} (κ lam : Fin d → ℝ) (δ : ℝ)
    (p : (Fin d → ℕ) → ℝ) (a : Fin d → ℕ) :
    tkAdjoint κ lam δ p a =
      (∑ i : Fin d, ∑ j : Fin d, if i ≠ j ∧ 1 ≤ a i then
          κ i * ((a i - 1 : ℕ) : ℝ) * ((a j + 1 : ℕ) : ℝ) * p (a + unitVec j - unitVec i) -
            κ j * (a j : ℝ) * (a i : ℝ) * p a else 0) +
      (∑ i : Fin d, (δ * ((a i + 1 : ℕ) : ℝ) * p (a + unitVec i) - lam i * p a)) +
      (∑ i : Fin d,
        ((if 1 ≤ a i then lam i * p (a - unitVec i) else 0) - δ * (a i : ℝ) * p a)) := rfl

/-- Equivalence of `tkAdjoint` with the form omitting the `1 ≤ a i` guard on outgoing
autocatalytic terms. -/
lemma tkAdjoint_eq_split {d : ℕ} (κ lam : Fin d → ℝ) (δ : ℝ)
    (p : (Fin d → ℕ) → ℝ) (a : Fin d → ℕ) :
    tkAdjoint κ lam δ p a =
      ((∑ i : Fin d, ∑ j : Fin d, if i ≠ j ∧ 1 ≤ a i then
          κ i * ((a i - 1 : ℕ) : ℝ) * ((a j + 1 : ℕ) : ℝ) * p (a + unitVec j - unitVec i)
        else 0) -
        (∑ i : Fin d, ∑ j : Fin d, if i ≠ j then κ j * (a j : ℝ) * (a i : ℝ) * p a else 0)) +
      (∑ i : Fin d, (δ * ((a i + 1 : ℕ) : ℝ) * p (a + unitVec i) - lam i * p a)) +
      (∑ i : Fin d,
        ((if 1 ≤ a i then lam i * p (a - unitVec i) else 0) - δ * (a i : ℝ) * p a)) := by
  rw [tkAdjoint_def]; congr 2; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i = j
  · subst hij; simp
  · by_cases hi : 1 ≤ a i
    · simp [hij, hi]
    · have hai : a i = 0 := by omega
      simp [hij, hai]

/-- Symmetric incoming-minus-outgoing form of `tkAdjoint`. -/
lemma tkAdjoint_eq_swap {d : ℕ} (κ lam : Fin d → ℝ) (δ : ℝ)
    (p : (Fin d → ℕ) → ℝ) (a : Fin d → ℕ) :
    tkAdjoint κ lam δ p a =
      ((∑ i : Fin d, ∑ j : Fin d, if i ≠ j ∧ 1 ≤ a i then
          κ i * ((a i - 1 : ℕ) : ℝ) * ((a j + 1 : ℕ) : ℝ) * p (a + unitVec j - unitVec i)
        else 0) +
        (∑ i : Fin d, δ * ((a i + 1 : ℕ) : ℝ) * p (a + unitVec i)) +
        (∑ i : Fin d, if 1 ≤ a i then lam i * p (a - unitVec i) else 0)) -
      ((∑ i : Fin d, ∑ j : Fin d,
          if i ≠ j ∧ 1 ≤ a j then κ i * (a i : ℝ) * (a j : ℝ) * p a else 0) +
        (∑ i : Fin d, lam i * p a) + (∑ i : Fin d, δ * (a i : ℝ) * p a)) := by
  rw [tkAdjoint_eq_split]
  have hswap : (∑ i : Fin d, ∑ j : Fin d, if i ≠ j then κ j * (a j : ℝ) * (a i : ℝ) * p a
      else 0) = ∑ i : Fin d, ∑ j : Fin d,
        if i ≠ j ∧ 1 ≤ a j then κ i * (a i : ℝ) * (a j : ℝ) * p a else 0 := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij; simp
    · by_cases hj : 1 ≤ a j
      · simp [hij, Ne.symm hij, hj]
      · have haj : a j = 0 := by omega
        simp [hij, Ne.symm hij, haj]
  simp only [Finset.sum_sub_distrib] at *; linarith

/-- The adjoint vanishes on the zero weight function. -/
@[simp]
lemma tkAdjoint_zero {d : ℕ} (κ lam : Fin d → ℝ) (δ : ℝ) (a : Fin d → ℕ) :
    tkAdjoint κ lam δ 0 a = 0 := by simp [tkAdjoint_def]

/-- Pointwise additivity of `tkAdjoint` in the weight function. -/
lemma tkAdjoint_add {d : ℕ} (κ lam : Fin d → ℝ) (δ : ℝ)
    (p q : (Fin d → ℕ) → ℝ) (a : Fin d → ℕ) :
    tkAdjoint κ lam δ (p + q) a = tkAdjoint κ lam δ p a + tkAdjoint κ lam δ q a := by
  simp only [tkAdjoint_def, Pi.add_apply]
  have h1 : (∑ i : Fin d, ∑ j : Fin d, if i ≠ j ∧ 1 ≤ a i then
      κ i * ((a i - 1 : ℕ) : ℝ) * ((a j + 1 : ℕ) : ℝ) *
        (p (a + unitVec j - unitVec i) + q (a + unitVec j - unitVec i)) -
        κ j * (a j : ℝ) * (a i : ℝ) * (p a + q a) else 0) =
      (∑ i : Fin d, ∑ j : Fin d, if i ≠ j ∧ 1 ≤ a i then
        κ i * ((a i - 1 : ℕ) : ℝ) * ((a j + 1 : ℕ) : ℝ) *
          p (a + unitVec j - unitVec i) - κ j * (a j : ℝ) * (a i : ℝ) * p a else 0) +
      (∑ i : Fin d, ∑ j : Fin d, if i ≠ j ∧ 1 ≤ a i then
        κ i * ((a i - 1 : ℕ) : ℝ) * ((a j + 1 : ℕ) : ℝ) *
          q (a + unitVec j - unitVec i) - κ j * (a j : ℝ) * (a i : ℝ) * q a else 0) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  have h2 : (∑ i : Fin d, (δ * ((a i + 1 : ℕ) : ℝ) * (p (a + unitVec i) + q (a + unitVec i)) -
        lam i * (p a + q a))) =
      (∑ i : Fin d, (δ * ((a i + 1 : ℕ) : ℝ) * p (a + unitVec i) - lam i * p a)) +
      (∑ i : Fin d, (δ * ((a i + 1 : ℕ) : ℝ) * q (a + unitVec i) - lam i * q a)) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h3 : (∑ i : Fin d, ((if 1 ≤ a i then lam i * (p (a - unitVec i) + q (a - unitVec i))
      else 0) - δ * (a i : ℝ) * (p a + q a))) =
      (∑ i : Fin d, ((if 1 ≤ a i then lam i * p (a - unitVec i) else 0) - δ * (a i : ℝ) * p a)) +
      (∑ i : Fin d, ((if 1 ≤ a i then lam i * q (a - unitVec i) else 0) -
        δ * (a i : ℝ) * q a)) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  linarith

/-- Pointwise homogeneity of `tkAdjoint` under scalar multiplication. -/
lemma tkAdjoint_smul {d : ℕ} (κ lam : Fin d → ℝ) (δ c : ℝ)
    (p : (Fin d → ℕ) → ℝ) (a : Fin d → ℕ) :
    tkAdjoint κ lam δ (c • p) a = c * tkAdjoint κ lam δ p a := by
  simp only [tkAdjoint_def, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]; congr 1
  · congr 1
    · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
    · exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

/-- Pointwise subtraction of `tkAdjoint` in the weight function. -/
lemma tkAdjoint_sub {d : ℕ} (κ lam : Fin d → ℝ) (δ : ℝ)
    (p q : (Fin d → ℕ) → ℝ) (a : Fin d → ℕ) :
    tkAdjoint κ lam δ (p - q) a = tkAdjoint κ lam δ p a - tkAdjoint κ lam δ q a := by
  have hpq : p - q = p + (-1 : ℝ) • q := by ext x; simp [sub_eq_add_neg]
  rw [hpq, tkAdjoint_add, tkAdjoint_smul]; ring

private lemma sum_of_supported_on_outNeighbors {d : ℕ} (a : Fin d → ℕ)
    {g : (Fin d → ℕ) → ℝ} {S : Finset (Fin d → ℕ)}
    (hg : ∀ b, g b ≠ 0 → b ∈ S)
    (hsupp : ∀ b, (∀ i, b ≠ a + unitVec i) → (∀ i, 1 ≤ a i → b ≠ a - unitVec i) →
      (∀ i j, i ≠ j → 1 ≤ a j → b ≠ a - unitVec j + unitVec i) → g b = 0) :
    (∑ b ∈ S, g b) =
      (∑ i : Fin d, ∑ j : Fin d,
        if i ≠ j ∧ 1 ≤ a j then g (a - unitVec j + unitVec i) else 0) +
      (∑ i : Fin d, g (a + unitVec i)) +
      (∑ i : Fin d, if 1 ≤ a i then g (a - unitVec i) else 0) := by
  classical
  let S₁ : Finset (Fin d → ℕ) := Finset.univ.image fun i : Fin d ↦ a + unitVec i
  let S₂ : Finset (Fin d → ℕ) :=
    (Finset.univ.filter fun i : Fin d ↦ 1 ≤ a i).image fun i ↦ a - unitVec i
  let S₃ : Finset (Fin d → ℕ) :=
    ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin d × Fin d ↦ p.1 ≠ p.2 ∧ 1 ≤ a p.2).image
      fun p ↦ a - unitVec p.2 + unitVec p.1
  have h12 : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun b h1 h2 ↦ by
    simp only [S₁, S₂, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with ⟨i, rfl⟩; rcases h2 with ⟨j, hj, h⟩
    exact add_unitVec_ne_sub_unitVec a i hj h.symm
  have h13 : Disjoint S₁ S₃ := Finset.disjoint_left.mpr fun b h1 h3 ↦ by
    simp only [S₁, S₃, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, true_and] at h1 h3
    rcases h1 with ⟨i, rfl⟩; rcases h3 with ⟨⟨_, _⟩, ⟨_, hj⟩, h⟩
    exact add_unitVec_ne_swap_unitVec a i hj h.symm
  have h23 : Disjoint S₂ S₃ := Finset.disjoint_left.mpr fun b h2 h3 ↦ by
    simp only [S₂, S₃, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, true_and] at h2 h3
    rcases h2 with ⟨k, hk, rfl⟩; rcases h3 with ⟨⟨_, _⟩, ⟨_, hj⟩, h⟩
    exact sub_unitVec_ne_swap_unitVec hk hj h.symm
  have hS_eq : ∑ b ∈ S, g b = ∑ b ∈ S₃ ∪ (S₁ ∪ S₂), g b := by
    have hU : ∑ b ∈ S ∪ (S₃ ∪ (S₁ ∪ S₂)), g b = ∑ b ∈ S, g b :=
      (Finset.sum_subset Finset.subset_union_left fun b _ hb ↦
        by_contra fun hgb ↦ hb (hg b hgb)).symm
    have hU2 : ∑ b ∈ S ∪ (S₃ ∪ (S₁ ∪ S₂)), g b = ∑ b ∈ S₃ ∪ (S₁ ∪ S₂), g b := by
      refine (Finset.sum_subset Finset.subset_union_right fun b _ hb ↦ ?_).symm
      rw [Finset.mem_union, Finset.mem_union] at hb
      exact hsupp b
        (fun i heq ↦ hb (Or.inr (Or.inl (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, heq.symm⟩))))
        (fun i hi heq ↦ hb (Or.inr (Or.inr (Finset.mem_image.mpr
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, heq.symm⟩))))
        (fun i j hij hj heq ↦ hb (Or.inl (Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩, hij, hj⟩, heq.symm⟩)))
    exact hU.symm.trans hU2
  rw [hS_eq, Finset.sum_union (Finset.disjoint_union_right.mpr ⟨h13.symm, h23.symm⟩),
    Finset.sum_union h12]
  have e1 : ∑ b ∈ S₁, g b = ∑ i : Fin d, g (a + unitVec i) :=
    Finset.sum_image fun _ _ _ _ hij ↦ add_unitVec_inj a hij
  have e2 : ∑ b ∈ S₂, g b = ∑ i : Fin d, if 1 ≤ a i then g (a - unitVec i) else 0 := by
    rw [Finset.sum_image, Finset.sum_filter]
    intro i hi _ _ hij; rw [Finset.mem_coe, Finset.mem_filter] at hi; exact sub_unitVec_inj hi.2 hij
  have e3 : ∑ b ∈ S₃, g b = ∑ i : Fin d, ∑ j : Fin d,
      if i ≠ j ∧ 1 ≤ a j then g (a - unitVec j + unitVec i) else 0 := by
    rw [Finset.sum_image]; · rw [Finset.sum_filter, ← Finset.sum_product']
    · intro p hp q hq hpq; rw [Finset.mem_coe, Finset.mem_filter] at hp hq
      have hinj := swap_unitVec_inj hp.2.1 hp.2.2 hq.2.1 hpq; exact Prod.ext hinj.1 hinj.2
  rw [e1, e2, e3, add_assoc]

private lemma sum_of_supported_on_inNeighbors {d : ℕ} (a : Fin d → ℕ)
    {g : (Fin d → ℕ) → ℝ} {S : Finset (Fin d → ℕ)} (hg : ∀ b, g b ≠ 0 → b ∈ S)
    (hsupp : ∀ b, (∀ i, b ≠ a + unitVec i) → (∀ i, 1 ≤ a i → b ≠ a - unitVec i) →
      (∀ i j, i ≠ j → 1 ≤ a i → b ≠ a + unitVec j - unitVec i) → g b = 0) :
    (∑ b ∈ S, g b) = (∑ i : Fin d, ∑ j : Fin d, if i ≠ j ∧ 1 ≤ a i then
        g (a + unitVec j - unitVec i) else 0) + (∑ i : Fin d, g (a + unitVec i)) +
      (∑ i : Fin d, if 1 ≤ a i then g (a - unitVec i) else 0) := by
  have hsupp' : ∀ b, (∀ i, b ≠ a + unitVec i) → (∀ i, 1 ≤ a i → b ≠ a - unitVec i) →
      (∀ i j, i ≠ j → 1 ≤ a j → b ≠ a - unitVec j + unitVec i) → g b = 0 := by
    intro b hadd hsub hswap; refine hsupp b hadd hsub fun i j hij hi ↦ ?_
    rw [← sub_unitVec_add_unitVec_comm a (Ne.symm hij)]; exact hswap j i (Ne.symm hij) hi
  rw [sum_of_supported_on_outNeighbors a hg hsupp']; congr 1; congr 1; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i = j
  · subst hij; simp
  · by_cases hi : 1 ≤ a i <;> [rw [sub_unitVec_add_unitVec_comm a (Ne.symm hij)]; skip] <;>
      simp [hij, Ne.symm hij, hi]

/-- Expression of `tkGenerator` as the sum over elementary neighbor states weighted by `tkRate`.
-/
lemma tkGenerator_eq_sum_tkRate_neighbors {d : ℕ} (κ lam : Fin d → ℝ) (δ : ℝ)
    (f : (Fin d → ℕ) → ℝ) (a : Fin d → ℕ) :
    tkGenerator κ lam δ f a =
      (∑ i : Fin d, ∑ j : Fin d, if i ≠ j ∧ 1 ≤ a j then
          tkRate κ lam δ a (a - unitVec j + unitVec i) * (f (a - unitVec j + unitVec i) - f a)
        else 0) +
      (∑ i : Fin d, tkRate κ lam δ a (a + unitVec i) * (f (a + unitVec i) - f a)) +
      (∑ i : Fin d, if 1 ≤ a i then
          tkRate κ lam δ a (a - unitVec i) * (f (a - unitVec i) - f a) else 0) := by
  rw [tkGenerator_def]; congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
      split_ifs with h <;> [rw [tkRate_swap_unitVec κ lam δ h.1 h.2]; rfl]
    · exact Finset.sum_congr rfl fun _ _ ↦ by rw [tkRate_add_unitVec]
  · refine Finset.sum_congr rfl fun _ _ ↦ ?_; split_ifs <;> [rw [tkRate_sub_unitVec]; rfl]

/-- Expression of `tkGenerator` as $\sum_{b \in S} q_{a, b} (f(b) - f(a))$ over any finset $S$
containing all outgoing transitions from $a$. -/
theorem tkGenerator_eq_sum_tkRate {d : ℕ} (κ lam : Fin d → ℝ) (δ : ℝ)
    (f : (Fin d → ℕ) → ℝ) (a : Fin d → ℕ) {S : Finset (Fin d → ℕ)}
    (hS : ∀ b, tkRate κ lam δ a b ≠ 0 → b ∈ S) :
    tkGenerator κ lam δ f a = ∑ b ∈ S, tkRate κ lam δ a b * (f b - f a) := by
  rw [tkGenerator_eq_sum_tkRate_neighbors]; symm
  refine sum_of_supported_on_outNeighbors a (fun b hb ↦ hS b (left_ne_zero_of_mul hb)) ?_
  intro b hadd hsub hswap; rw [tkRate_eq_zero_of_not_adj κ lam δ hadd hsub hswap, zero_mul]

/-- Incoming-minus-outgoing neighbor expansion of `tkAdjoint` weighted by `tkRate`. -/
lemma tkAdjoint_eq_sum_tkRate_neighbors {d : ℕ} (κ lam : Fin d → ℝ) (δ : ℝ)
    (p : (Fin d → ℕ) → ℝ) (a : Fin d → ℕ) :
    tkAdjoint κ lam δ p a =
      ((∑ i : Fin d, ∑ j : Fin d, if i ≠ j ∧ 1 ≤ a i then
            tkRate κ lam δ (a + unitVec j - unitVec i) a * p (a + unitVec j - unitVec i)
          else 0) +
        (∑ i : Fin d, tkRate κ lam δ (a + unitVec i) a * p (a + unitVec i)) +
        (∑ i : Fin d, if 1 ≤ a i then
            tkRate κ lam δ (a - unitVec i) a * p (a - unitVec i) else 0)) -
      ((∑ i : Fin d, ∑ j : Fin d, if i ≠ j ∧ 1 ≤ a j then
            tkRate κ lam δ a (a - unitVec j + unitVec i) * p a else 0) +
        (∑ i : Fin d, tkRate κ lam δ a (a + unitVec i) * p a) +
        (∑ i : Fin d, if 1 ≤ a i then tkRate κ lam δ a (a - unitVec i) * p a else 0)) := by
  rw [tkAdjoint_eq_swap]; congr 1
  · congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
        split_ifs with h <;> [rw [tkRate_incoming_swap κ lam δ h.1 h.2]; rfl]
      · exact Finset.sum_congr rfl fun _ _ ↦ by rw [tkRate_incoming_add]
    · refine Finset.sum_congr rfl fun _ _ ↦ ?_
      split_ifs with h <;> [rw [tkRate_incoming_sub κ lam δ h]; rfl]
  · congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
        split_ifs with h <;> [rw [tkRate_swap_unitVec κ lam δ h.1 h.2]; rfl]
      · exact Finset.sum_congr rfl fun _ _ ↦ by rw [tkRate_add_unitVec]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with h
      · rw [tkRate_sub_unitVec]
      · have hai : a i = 0 := by omega
        simp [hai]

/-- Expression of `tkAdjoint` as $\sum_{b \in S} (q_{b, a} p(b) - q_{a, b} p(a))$ over any
finset $S$ containing all incoming and outgoing neighbors of $a$. -/
theorem tkAdjoint_eq_sum_tkRate {d : ℕ} (κ lam : Fin d → ℝ) (δ : ℝ)
    (p : (Fin d → ℕ) → ℝ) (a : Fin d → ℕ) {S : Finset (Fin d → ℕ)}
    (h_in : ∀ b, tkRate κ lam δ b a ≠ 0 → b ∈ S)
    (h_out : ∀ b, tkRate κ lam δ a b ≠ 0 → b ∈ S) :
    tkAdjoint κ lam δ p a = ∑ b ∈ S, (tkRate κ lam δ b a * p b - tkRate κ lam δ a b * p a) := by
  rw [tkAdjoint_eq_sum_tkRate_neighbors, Finset.sum_sub_distrib]; congr 1
  · symm
    refine sum_of_supported_on_inNeighbors a (fun b hb ↦ h_in b (left_ne_zero_of_mul hb)) ?_
    intro b hadd hsub hswap
    have hzero : tkRate κ lam δ b a = 0 := by
      apply tkRate_eq_zero_of_not_adj
      · intro i heq; apply hsub i
        · have hk := congrFun heq i; simp only [Pi.add_apply, unitVec_apply, ↓reduceIte] at hk
          omega
        · rw [heq, add_unitVec_sub_unitVec]
      · intro i hi heq; apply hadd i; rw [heq, sub_unitVec_add_unitVec hi]
      · intro i j hij hj heq
        have hi : 1 ≤ a i := by
          have hk := congrFun heq i
          simp only [Pi.add_apply, Pi.sub_apply, unitVec_apply, ↓reduceIte, hij] at hk; omega
        apply hswap i j hij hi; rw [heq, sub_unitVec_add_unitVec_cancel hj]
    rw [hzero, zero_mul]
  · symm
    refine sum_of_supported_on_outNeighbors a (fun b hb ↦ h_out b (left_ne_zero_of_mul hb)) ?_
    intro b hadd hsub hswap; rw [tkRate_eq_zero_of_not_adj κ lam δ hadd hsub hswap, zero_mul]

private lemma mem_piAntidiag_univ {d n : ℕ} {a : Fin d → ℕ} :
    a ∈ Finset.piAntidiag Finset.univ n ↔ ∑ i : Fin d, a i = n := by simp [Finset.mem_piAntidiag]

private lemma pairwiseDisjoint_piAntidiag (d : ℕ) :
    Set.PairwiseDisjoint (Set.univ : Set ℕ)
      fun n ↦ Finset.piAntidiag (Finset.univ : Finset (Fin d)) n := fun m _ n _ hmn ↦ by
  dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro a hm hn
  rw [mem_piAntidiag_univ] at hm hn; exact hmn (hm.symm.trans hn)

/-- Closed simplex ball $\{a \in \mathbb{N}^d \mid \sum_{i=1}^d a_i \le N\}$. -/
def tkBall (d N : ℕ) : Finset (Fin d → ℕ) :=
  (Finset.range (N + 1)).biUnion fun n ↦ Finset.piAntidiag Finset.univ n

/-- Membership in `tkBall d N` characterizes vectors with total coordinate sum $\le N$. -/
@[simp]
lemma mem_tkBall {d N : ℕ} {a : Fin d → ℕ} : a ∈ tkBall d N ↔ ∑ i : Fin d, a i ≤ N := by
  simp only [tkBall, Finset.mem_biUnion, Finset.mem_range, mem_piAntidiag_univ]
  exact ⟨fun ⟨_, hn, h⟩ ↦ by omega, fun h ↦ ⟨∑ i, a i, by omega, rfl⟩⟩

private lemma tkBall_mono {d M N : ℕ} (hMN : M ≤ N) : tkBall d M ⊆ tkBall d N := fun _ ha ↦ by
  rw [mem_tkBall] at ha ⊢; omega

private lemma sum_tkBall_split {d : ℕ} (N : ℕ) (g : (Fin d → ℕ) → ℝ) :
    (∑ a ∈ tkBall d (N + 1), g a) =
      (∑ a ∈ tkBall d N, g a) + ∑ a ∈ Finset.piAntidiag Finset.univ (N + 1), g a := by
  have hsdiff : tkBall d (N + 1) \ tkBall d N = Finset.piAntidiag Finset.univ (N + 1) := by
    ext a; simp only [Finset.mem_sdiff, mem_tkBall, mem_piAntidiag_univ]; omega
  rw [← Finset.sum_sdiff (tkBall_mono (Nat.le_succ N)), hsdiff, add_comm]

private lemma filter_tkBall_sum_eq {d : ℕ} (N : ℕ) :
    (tkBall d N).filter (fun a ↦ ∑ k, a k = N) = Finset.piAntidiag Finset.univ N := by
  ext a; simp only [Finset.mem_filter, mem_tkBall, mem_piAntidiag_univ]; omega

private lemma sum_piAntidiag_add_unitVec {d : ℕ} (n : ℕ) (i : Fin d) (F : (Fin d → ℕ) → ℝ) :
    (∑ a ∈ Finset.piAntidiag Finset.univ n, F (a + unitVec i)) =
      ∑ b ∈ Finset.piAntidiag Finset.univ (n + 1), if 1 ≤ b i then F b else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij' (fun a _ ↦ a + unitVec i) (fun b _ ↦ b - unitVec i) ?_ ?_
    (fun a _ ↦ add_unitVec_sub_unitVec a i)
    (fun b hb ↦ sub_unitVec_add_unitVec (Finset.mem_filter.mp hb).2) (fun _ _ ↦ rfl)
  · intro a ha; rw [mem_piAntidiag_univ] at ha
    exact Finset.mem_filter.mpr ⟨mem_piAntidiag_univ.mpr (by rw [sum_add_unitVec, ha]), by
      simp [Pi.add_apply]⟩
  · intro b hb; rw [Finset.mem_filter, mem_piAntidiag_univ] at hb
    have hs := sum_sub_unitVec hb.2; exact mem_piAntidiag_univ.mpr (by omega)

private lemma sum_piAntidiag_swap {d : ℕ} (n : ℕ) {i j : Fin d} (hij : i ≠ j)
    (F : (Fin d → ℕ) → (Fin d → ℕ) → ℝ) :
    (∑ a ∈ Finset.piAntidiag Finset.univ n,
        if 1 ≤ a j then F a (a - unitVec j + unitVec i) else 0) =
      ∑ b ∈ Finset.piAntidiag Finset.univ n,
        if 1 ≤ b i then F (b + unitVec j - unitVec i) b else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij' (fun a _ ↦ a - unitVec j + unitVec i)
    (fun b _ ↦ b + unitVec j - unitVec i) ?_ ?_
    (fun a ha ↦ sub_unitVec_add_unitVec_cancel (Finset.mem_filter.mp ha).2)
    (fun b hb ↦ add_unitVec_sub_unitVec_cancel hij (Finset.mem_filter.mp hb).2)
    (fun a ha ↦ by rw [sub_unitVec_add_unitVec_cancel (Finset.mem_filter.mp ha).2])
  · intro a ha; rw [Finset.mem_filter, mem_piAntidiag_univ] at ha ⊢
    refine ⟨by rw [sum_sub_unitVec_add_unitVec ha.2, ha.1], ?_⟩
    simp only [Pi.add_apply, Pi.sub_apply, unitVec_apply, ↓reduceIte, hij]; omega
  · intro b hb; rw [Finset.mem_filter, mem_piAntidiag_univ] at hb ⊢
    refine ⟨by rw [← sub_unitVec_add_unitVec_comm b (Ne.symm hij),
      sum_sub_unitVec_add_unitVec hb.2, hb.1], ?_⟩
    simp only [Pi.sub_apply, Pi.add_apply, unitVec_apply, ↓reduceIte, Ne.symm hij, Nat.sub_zero]
    omega

private lemma sum_ball_cross_boundary {d : ℕ} (κ lam : Fin d → ℝ) (δ : ℝ)
    (p f : (Fin d → ℕ) → ℝ) (N : ℕ) :
    (∑ a ∈ tkBall d N, ∑ b ∈ Finset.piAntidiag Finset.univ (N + 1),
        tkRate κ lam δ a b * p a * f b) =
      ∑ a ∈ Finset.piAntidiag Finset.univ N, ∑ i : Fin d, lam i * p a * f (a + unitVec i) := by
  have hzero : ∀ a ∈ tkBall d N,
      (∑ b ∈ Finset.piAntidiag Finset.univ (N + 1), tkRate κ lam δ a b * p a * f b) =
        if ∑ k, a k = N then ∑ i : Fin d, lam i * p a * f (a + unitVec i) else 0 := by
    intro a ha; rw [mem_tkBall] at ha; split_ifs with hN
    · have hterm : ∀ b ∈ Finset.piAntidiag Finset.univ (N + 1), tkRate κ lam δ a b * p a * f b =
          ∑ i : Fin d, if b = a + unitVec i then lam i * p a * f (a + unitVec i) else 0 := by
        intro b hb; rw [mem_piAntidiag_univ] at hb
        rw [tkRate_eq_lam_of_sum_succ κ lam δ (by rw [hb, hN]), Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by split_ifs with h <;> [rw [h]; simp]
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_ite_eq']
      have hmem : a + unitVec i ∈ Finset.piAntidiag Finset.univ (N + 1) :=
        mem_piAntidiag_univ.mpr (by rw [sum_add_unitVec, hN])
      simp [hmem]
    · refine Finset.sum_eq_zero fun b hb ↦ ?_; rw [mem_piAntidiag_univ] at hb
      have hr : tkRate κ lam δ a b = 0 := by
        by_contra hnz; have := (sum_bounds_of_tkRate_ne_zero hnz).1; omega
      rw [hr, zero_mul, zero_mul]
  rw [Finset.sum_congr rfl hzero, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    filter_tkBall_sum_eq]

private lemma sum_boundary_out_of_ball {d : ℕ} (κ lam : Fin d → ℝ) (δ : ℝ)
    (p f : (Fin d → ℕ) → ℝ) (N : ℕ) :
    (∑ a ∈ Finset.piAntidiag Finset.univ (N + 1), ∑ b ∈ tkBall d N,
        tkRate κ lam δ a b * p a * f b) =
      ∑ a ∈ Finset.piAntidiag Finset.univ N, ∑ i : Fin d,
        δ * ((a i + 1 : ℕ) : ℝ) * p (a + unitVec i) * f a := by
  rw [Finset.sum_comm]
  have hzero : ∀ b ∈ tkBall d N,
      (∑ a ∈ Finset.piAntidiag Finset.univ (N + 1), tkRate κ lam δ a b * p a * f b) =
        if ∑ k, b k = N then
          ∑ i : Fin d, δ * ((b i + 1 : ℕ) : ℝ) * p (b + unitVec i) * f b else 0 := by
    intro b hb; rw [mem_tkBall] at hb; split_ifs with hN
    · have hterm : ∀ a ∈ Finset.piAntidiag Finset.univ (N + 1), tkRate κ lam δ a b * p a * f b =
          ∑ i : Fin d, if a = b + unitVec i then
            δ * ((b i + 1 : ℕ) : ℝ) * p (b + unitVec i) * f b else 0 := by
        intro a ha; rw [mem_piAntidiag_univ] at ha
        rw [tkRate_eq_delta_of_sum_pred κ lam δ (by rw [ha, hN]), Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by split_ifs with h <;> [rw [h]; simp]
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_ite_eq']
      have hmem : b + unitVec i ∈ Finset.piAntidiag Finset.univ (N + 1) :=
        mem_piAntidiag_univ.mpr (by rw [sum_add_unitVec, hN])
      simp [hmem]
    · refine Finset.sum_eq_zero fun a ha ↦ ?_; rw [mem_piAntidiag_univ] at ha
      have hr : tkRate κ lam δ a b = 0 := by
        by_contra hnz; have := (sum_bounds_of_tkRate_ne_zero hnz).2; omega
      rw [hr, zero_mul, zero_mul]
  rw [Finset.sum_congr rfl hzero, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    filter_tkBall_sum_eq]

/-- Exact finite-ball duality between `tkGenerator` and `tkAdjoint`, expressing the discrepancy
on `tkBall d N` as the birth–death boundary flux across shell $N$. -/
theorem sum_ball_mul_tkGenerator_sub_tkAdjoint_mul {d : ℕ} (κ lam : Fin d → ℝ) (δ : ℝ)
    (p f : (Fin d → ℕ) → ℝ) (N : ℕ) :
    (∑ a ∈ tkBall d N, p a * tkGenerator κ lam δ f a) -
      (∑ a ∈ tkBall d N, tkAdjoint κ lam δ p a * f a) =
    ∑ a ∈ Finset.piAntidiag Finset.univ N, ∑ i : Fin d,
      (lam i * p a * f (a + unitVec i) -
        δ * ((a i + 1 : ℕ) : ℝ) * p (a + unitVec i) * f a) := by
  have hgen : (∑ a ∈ tkBall d N, p a * tkGenerator κ lam δ f a) =
      ∑ a ∈ tkBall d N, ∑ b ∈ tkBall d (N + 1), tkRate κ lam δ a b * p a * (f b - f a) := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_; rw [mem_tkBall] at ha
    rw [tkGenerator_eq_sum_tkRate κ lam δ f a (S := tkBall d (N + 1)) (fun b hb ↦ by
      rw [mem_tkBall]; have := (sum_bounds_of_tkRate_ne_zero hb).1; omega), Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hadj : (∑ a ∈ tkBall d N, tkAdjoint κ lam δ p a * f a) =
      ∑ a ∈ tkBall d N, ∑ b ∈ tkBall d (N + 1),
        (tkRate κ lam δ b a * p b - tkRate κ lam δ a b * p a) * f a := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_; rw [mem_tkBall] at ha
    rw [tkAdjoint_eq_sum_tkRate κ lam δ p a (S := tkBall d (N + 1))
      (fun b hb ↦ by rw [mem_tkBall]; have := (sum_bounds_of_tkRate_ne_zero hb).2; omega)
      (fun b hb ↦ by rw [mem_tkBall]; have := (sum_bounds_of_tkRate_ne_zero hb).1; omega),
      Finset.sum_mul]
  rw [hgen, hadj]; simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib]
  have hcomm : (∑ a ∈ tkBall d N, ∑ b ∈ tkBall d (N + 1), tkRate κ lam δ b a * p b * f a) =
      ∑ a ∈ tkBall d (N + 1), ∑ b ∈ tkBall d N, tkRate κ lam δ a b * p a * f b := Finset.sum_comm
  have h1 : (∑ a ∈ tkBall d N, ∑ b ∈ tkBall d (N + 1), tkRate κ lam δ a b * p a * f b) =
      (∑ a ∈ tkBall d N, ∑ b ∈ tkBall d N, tkRate κ lam δ a b * p a * f b) +
        (∑ a ∈ tkBall d N, ∑ b ∈ Finset.piAntidiag Finset.univ (N + 1),
          tkRate κ lam δ a b * p a * f b) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ sum_tkBall_split N _
  have h2 : (∑ a ∈ tkBall d (N + 1), ∑ b ∈ tkBall d N, tkRate κ lam δ a b * p a * f b) =
      (∑ a ∈ tkBall d N, ∑ b ∈ tkBall d N, tkRate κ lam δ a b * p a * f b) +
        (∑ a ∈ Finset.piAntidiag Finset.univ (N + 1), ∑ b ∈ tkBall d N,
          tkRate κ lam δ a b * p a * f b) := sum_tkBall_split N _
  have hcancel : ∀ X Y Z W : ℝ, ((X + Y) - W) - ((X + Z) - W) = Y - Z := fun _ _ _ _ ↦ by ring
  rw [hcomm, h1, h2, hcancel, sum_ball_cross_boundary, sum_boundary_out_of_ball]

private lemma sum_eq_tkAdjoint_of_boundary_zero {d : ℕ} (κ lam : Fin d → ℝ) (δ : ℝ)
    (p f : (Fin d → ℕ) → ℝ) (M : ℕ)
    (hbd : ∀ a, ∑ i, a i = M → ∀ i : Fin d,
      lam i * p a * f (a + unitVec i) - δ * ((a i + 1 : ℕ) : ℝ) * p (a + unitVec i) * f a = 0) :
    (∑ a ∈ tkBall d M, p a * tkGenerator κ lam δ f a) =
      ∑ a ∈ tkBall d M, tkAdjoint κ lam δ p a * f a := by
  have h := sum_ball_mul_tkGenerator_sub_tkAdjoint_mul κ lam δ p f M
  rw [Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun i _ ↦
    hbd a (mem_piAntidiag_univ.mp ha) i] at h; exact sub_eq_zero.mp h

/-- Exact finite-ball duality when `f` vanishes outside `tkBall d N`: for $M \ge N + 1$,
$\sum_{a \in B_M} p(a)\,(\mathcal{A} f)(a) = \sum_{a \in B_M} (\mathcal{A}^* p)(a)\,f(a)$. -/
theorem sum_mul_tkGenerator_eq_tkAdjoint {d : ℕ} (κ lam : Fin d → ℝ) (δ : ℝ)
    (p f : (Fin d → ℕ) → ℝ) {N M : ℕ} (hNM : N + 1 ≤ M) (hf : ∀ a, N < ∑ i, a i → f a = 0) :
    (∑ a ∈ tkBall d M, p a * tkGenerator κ lam δ f a) =
      ∑ a ∈ tkBall d M, tkAdjoint κ lam δ p a * f a :=
  sum_eq_tkAdjoint_of_boundary_zero κ lam δ p f M fun a ha i ↦ by
    simp [hf a (by omega), hf (a + unitVec i) (by rw [sum_add_unitVec, ha]; omega)]

/-- Exact finite-ball duality when `p` vanishes outside `tkBall d N`: for $M \ge N + 1$,
$\sum_{a \in B_M} p(a)\,(\mathcal{A} f)(a) = \sum_{a \in B_M} (\mathcal{A}^* p)(a)\,f(a)$. -/
theorem sum_mul_tkGenerator_eq_tkAdjoint_of_supp_weights {d : ℕ} (κ lam : Fin d → ℝ) (δ : ℝ)
    (p f : (Fin d → ℕ) → ℝ) {N M : ℕ} (hNM : N + 1 ≤ M) (hp : ∀ a, N < ∑ i, a i → p a = 0) :
    (∑ a ∈ tkBall d M, p a * tkGenerator κ lam δ f a) =
      ∑ a ∈ tkBall d M, tkAdjoint κ lam δ p a * f a :=
  sum_eq_tkAdjoint_of_boundary_zero κ lam δ p f M fun a ha i ↦ by
    simp [hp a (by omega), hp (a + unitVec i) (by rw [sum_add_unitVec, ha]; omega)]

/-- Infinite-series duality for observables supported in `tkBall d N`:
$\sum_a p(a)\,(\mathcal{A} f)(a) = \sum_a (\mathcal{A}^* p)(a)\,f(a)$. -/
theorem tsum_mul_tkGenerator_eq_tsum_tkAdjoint_mul {d : ℕ} (κ lam : Fin d → ℝ) (δ : ℝ)
    (p f : (Fin d → ℕ) → ℝ) {N : ℕ} (hf : ∀ a, N < ∑ i, a i → f a = 0) :
    (∑' a : Fin d → ℕ, p a * tkGenerator κ lam δ f a) =
      ∑' a : Fin d → ℕ, tkAdjoint κ lam δ p a * f a := by
  have hL : (∑' a : Fin d → ℕ, p a * tkGenerator κ lam δ f a) =
      ∑ a ∈ tkBall d (N + 1), p a * tkGenerator κ lam δ f a := by
    refine tsum_eq_sum fun a ha ↦ ?_; rw [mem_tkBall, not_le] at ha
    have hgen : tkGenerator κ lam δ f a = 0 := by
      rw [tkGenerator_eq_sum_tkRate κ lam δ f a (S := tkBall d (∑ i, a i + 1)) (fun b hb ↦ by
        rw [mem_tkBall]; exact (sum_bounds_of_tkRate_ne_zero hb).1)]
      refine Finset.sum_eq_zero fun b _ ↦ ?_; by_cases hrate : tkRate κ lam δ a b = 0
      · simp [hrate]
      · have hle := (sum_bounds_of_tkRate_ne_zero hrate).2; simp [hf a (by omega), hf b (by omega)]
    simp [hgen]
  have hR : (∑' a : Fin d → ℕ, tkAdjoint κ lam δ p a * f a) =
      ∑ a ∈ tkBall d (N + 1), tkAdjoint κ lam δ p a * f a := by
    refine tsum_eq_sum fun a ha ↦ ?_; rw [mem_tkBall, not_le] at ha; simp [hf a (by omega)]
  rw [hL, hR]; exact sum_mul_tkGenerator_eq_tkAdjoint κ lam δ p f le_rfl hf

end GeneratorAndAdjoint

section LumpabilityAndTotalMass

/-- Total-mass lumpability: acting on any observable of the total molecule count
$N(a) = \sum_{i=1}^d a_i$, the autocatalytic generator `tkGenerator` reduces unconditionally to
the one-dimensional $M/M/\infty$ generator with arrival rate $\sum_{i=1}^d \lambda_i$ and
service rate $\delta$. -/
theorem tkGenerator_comp_sum {d : ℕ} (κ lam : Fin d → ℝ) (δ : ℝ)
    (g : ℕ → ℝ) (a : Fin d → ℕ) :
    tkGenerator κ lam δ (fun x ↦ g (∑ i, x i)) a =
      ProbabilityTheory.mmInfGenerator (∑ i, lam i) δ g (∑ i, a i) := by
  rw [tkGenerator_def, ProbabilityTheory.mmInfGenerator_apply]
  have h1 : (∑ i : Fin d, ∑ j : Fin d, if i ≠ j ∧ 1 ≤ a j then
      κ i * (a i : ℝ) * (a j : ℝ) * (g (∑ k, (a - unitVec j + unitVec i) k) - g (∑ k, a k))
      else 0) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
      split_ifs with h <;> [rw [sum_sub_unitVec_add_unitVec h.2, sub_self, mul_zero]; rfl]
  have h2 : (∑ i : Fin d, lam i * (g (∑ k, (a + unitVec i) k) - g (∑ k, a k))) =
      (∑ i : Fin d, lam i) * (g ((∑ k, a k) + 1) - g (∑ k, a k)) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [sum_add_unitVec]
  have h3 : (∑ i : Fin d,
      if 1 ≤ a i then δ * (a i : ℝ) * (g (∑ k, (a - unitVec i) k) - g (∑ k, a k)) else 0) =
      ((∑ i : Fin d, a i : ℕ) : ℝ) * δ * (g ((∑ k, a k) - 1) - g (∑ k, a k)) := by
    have hterm : ∀ i : Fin d, (if 1 ≤ a i then δ * (a i : ℝ) *
        (g (∑ k, (a - unitVec i) k) - g (∑ k, a k)) else 0) =
        (a i : ℝ) * δ * (g ((∑ k, a k) - 1) - g (∑ k, a k)) := fun i ↦ by
      split_ifs with hi
      · rw [sum_sub_unitVec hi]; ring
      · have hai : a i = 0 := by omega
        simp [hai]
    simp_rw [hterm, ← Finset.sum_mul, Nat.cast_sum]
  rw [h1, h2, h3, zero_add]

/-- Total-mass drift identity:
$(\mathcal{A}(\sum_i a_i))(a) = \sum_{i=1}^d \lambda_i - \delta \sum_{i=1}^d a_i$. -/
theorem tkGenerator_totalMass {d : ℕ} (κ lam : Fin d → ℝ) (δ : ℝ) (a : Fin d → ℕ) :
    tkGenerator κ lam δ (fun x ↦ (∑ i, x i : ℝ)) a = (∑ i, lam i) - (∑ i, a i : ℝ) * δ := by
  have hfn : (fun x : Fin d → ℕ ↦ (∑ i, x i : ℝ)) = fun x ↦ ((∑ i, x i : ℕ) : ℝ) := by
    ext x; simp [Nat.cast_sum]
  rw [hfn, tkGenerator_comp_sum κ lam δ (fun m : ℕ ↦ (m : ℝ)) a,
    ProbabilityTheory.mmInfGenerator_cast_id]; simp [Nat.cast_sum]

/-- Stationary Poisson PMF of the total-mass process with mean $(\sum_i \lambda_i)/\delta$. -/
noncomputable def tkPoissonLevel {d : ℕ} (lam : Fin d → ℝ) (δ : ℝ) (n : ℕ) : ℝ :=
  ProbabilityTheory.mmInfPoissonPMF ((∑ i, lam i) / δ) n

/-- Definitional equation for `tkPoissonLevel`. -/
lemma tkPoissonLevel_def {d : ℕ} (lam : Fin d → ℝ) (δ : ℝ) (n : ℕ) :
    tkPoissonLevel lam δ n = ProbabilityTheory.mmInfPoissonPMF ((∑ i, lam i) / δ) n := rfl

/-- Nonnegativity of `tkPoissonLevel` for all parameters. -/
lemma tkPoissonLevel_nonneg {d : ℕ} (lam : Fin d → ℝ) (δ : ℝ) (n : ℕ) :
    0 ≤ tkPoissonLevel lam δ n := ProbabilityTheory.mmInfPoissonPMF_nonneg _ n

/-- Identification of `tkPoissonLevel` with the singleton real mass of
`ProbabilityTheory.poissonMeasure` of rate $(\sum_i \lambda_i) / \delta$. -/
theorem tkPoissonLevel_eq_poissonMeasure_real {d : ℕ} {lam : Fin d → ℝ} {δ : ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hδ : 0 ≤ δ) (n : ℕ) :
    tkPoissonLevel lam δ n =
      (ProbabilityTheory.poissonMeasure
        ⟨(∑ i, lam i) / δ, div_nonneg (Finset.sum_nonneg fun i _ ↦ hlam i) hδ⟩).real {n} :=
  ProbabilityTheory.mmInfPoissonPMF_eq_poissonMeasure_real
    (div_nonneg (Finset.sum_nonneg fun i _ ↦ hlam i) hδ) n

/-- At zero total inflow $\sum_i \lambda_i = 0$, the stationary total-mass Poisson measure reduces
to `Measure.dirac 0`. -/
lemma tk_totalMass_poissonMeasure_of_sum_lam_eq_zero {d : ℕ} {lam : Fin d → ℝ} {δ : ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hδ : 0 ≤ δ) (hsum : ∑ i, lam i = 0) :
    ProbabilityTheory.poissonMeasure
        ⟨(∑ i, lam i) / δ, div_nonneg (Finset.sum_nonneg fun i _ ↦ hlam i) hδ⟩ =
      Measure.dirac 0 := by
  have hrate : (⟨(∑ i, lam i) / δ, div_nonneg (Finset.sum_nonneg fun i _ ↦ hlam i) hδ⟩ :
      ℝ≥0) = 0 := Subtype.ext (by simp [hsum])
  rw [hrate]; exact TauCeti.Probability.poissonMeasure_zero

/-- Summability of `tkPoissonLevel lam δ` to $1$ over $\mathbb{N}$ when $\lambda_i, \delta \ge 0$.
-/
theorem hasSum_tkPoissonLevel {d : ℕ} {lam : Fin d → ℝ} {δ : ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hδ : 0 ≤ δ) : HasSum (tkPoissonLevel lam δ) 1 :=
  ProbabilityTheory.hasSum_mmInfPoissonPMF (div_nonneg (Finset.sum_nonneg fun i _ ↦ hlam i) hδ)

/-- Reversibility of `mmInfKernel` with respect to the stationary total-mass Poisson measure. -/
theorem tk_totalMass_kernel_reversible {d : ℕ} {lam : Fin d → ℝ} {δ : ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hδ : 0 < δ) (t : ℝ≥0) :
    (ProbabilityTheory.mmInfKernel
      ⟨∑ i, lam i, Finset.sum_nonneg fun i _ ↦ hlam i⟩ ⟨δ, hδ.le⟩ t).IsReversible
      (ProbabilityTheory.poissonMeasure
        ⟨(∑ i, lam i) / δ, div_nonneg (Finset.sum_nonneg fun i _ ↦ hlam i) hδ.le⟩) := by
  have hrate : (⟨∑ i, lam i, Finset.sum_nonneg fun i _ ↦ hlam i⟩ : ℝ≥0) / ⟨δ, hδ.le⟩ =
      ⟨(∑ i, lam i) / δ, div_nonneg (Finset.sum_nonneg fun i _ ↦ hlam i) hδ.le⟩ := NNReal.eq rfl
  rw [← hrate]; exact ProbabilityTheory.isReversible_mmInfKernel _ _ t hδ

/-- Stationarity (invariance) of the total-mass Poisson measure under `mmInfKernel`. -/
theorem tk_totalMass_kernel_invariant {d : ℕ} {lam : Fin d → ℝ} {δ : ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hδ : 0 < δ) (t : ℝ≥0) :
    (ProbabilityTheory.mmInfKernel
      ⟨∑ i, lam i, Finset.sum_nonneg fun i _ ↦ hlam i⟩ ⟨δ, hδ.le⟩ t).Invariant
      (ProbabilityTheory.poissonMeasure
        ⟨(∑ i, lam i) / δ, div_nonneg (Finset.sum_nonneg fun i _ ↦ hlam i) hδ.le⟩) := by
  have hrate : (⟨∑ i, lam i, Finset.sum_nonneg fun i _ ↦ hlam i⟩ : ℝ≥0) / ⟨δ, hδ.le⟩ =
      ⟨(∑ i, lam i) / δ, div_nonneg (Finset.sum_nonneg fun i _ ↦ hlam i) hδ.le⟩ := NNReal.eq rfl
  rw [← hrate]; exact ProbabilityTheory.invariant_mmInfKernel _ _ t hδ

end LumpabilityAndTotalMass

section LevelMarginalsAndUniqueness

/-- Sum of $p : \mathbb{N}^d \to \mathbb{R}$ on $E_n = \{a \in \mathbb{N}^d \mid \sum_i a_i = n\}$.
-/
def levelSum {d : ℕ} (n : ℕ) (p : (Fin d → ℕ) → ℝ) : ℝ :=
  ∑ a ∈ Finset.piAntidiag Finset.univ n, p a

/-- Definitional equation for `levelSum`. -/
lemma levelSum_def {d : ℕ} (n : ℕ) (p : (Fin d → ℕ) → ℝ) :
    levelSum n p = ∑ a ∈ Finset.piAntidiag Finset.univ n, p a := rfl

/-- Evaluation of `levelSum` at total mass $0$: `levelSum 0 p = p 0`. -/
@[simp]
lemma levelSum_zero {d : ℕ} (p : (Fin d → ℕ) → ℝ) : levelSum 0 p = p 0 := by simp [levelSum_def]

/-- Nonnegativity of `levelSum` for nonnegative weight functions. -/
lemma levelSum_nonneg {d : ℕ} {p : (Fin d → ℕ) → ℝ} (hp : ∀ a, 0 ≤ p a) (n : ℕ) :
    0 ≤ levelSum n p := Finset.sum_nonneg fun _ _ ↦ hp _

/-- Monotonicity of `levelSum` in the weight function. -/
lemma levelSum_le_levelSum {d : ℕ} {p q : (Fin d → ℕ) → ℝ} (hpq : ∀ a, p a ≤ q a) (n : ℕ) :
    levelSum n p ≤ levelSum n q := Finset.sum_le_sum fun _ _ ↦ hpq _

/-- Summing `levelSum n p` over $0 \le n \le N$ recovers the sum over `tkBall d N`. -/
lemma sum_range_succ_levelSum {d : ℕ} (p : (Fin d → ℕ) → ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), levelSum n p = ∑ a ∈ tkBall d N, p a := by
  rw [tkBall, Finset.sum_biUnion ((pairwiseDisjoint_piAntidiag d).subset (Set.subset_univ _))]; rfl

/-- If `HasSum p s` over $\mathbb{N}^d$, then `HasSum (fun n ↦ levelSum n p) s`. -/
theorem hasSum_levelSum {d : ℕ} {p : (Fin d → ℕ) → ℝ} {s : ℝ} (hp : HasSum p s) :
    HasSum (fun n ↦ levelSum n p) s := by
  refine (hp.tsum_fiberwise (fun a : Fin d → ℕ ↦ ∑ i, a i)).congr_fun fun n ↦ ?_
  have hpre : ((fun a : Fin d → ℕ ↦ ∑ i, a i) ⁻¹' {n}) =
      ((Finset.piAntidiag Finset.univ n : Finset (Fin d → ℕ)) : Set (Fin d → ℕ)) := by
    ext a; simp [Finset.mem_piAntidiag]
  let e : ↥((fun a : Fin d → ℕ ↦ ∑ i, a i) ⁻¹' {n}) ≃
      ↥((Finset.piAntidiag Finset.univ n : Finset (Fin d → ℕ)) : Set (Fin d → ℕ)) :=
    ⟨fun x ↦ ⟨x.1, hpre ▸ x.2⟩, fun x ↦ ⟨x.1, hpre.symm ▸ x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [levelSum_def, ← Finset.tsum_subtype (Finset.piAntidiag Finset.univ n) p]
  exact (e.tsum_eq (fun x ↦ p x.1)).symm

/-- Exact single-shell telescoping identity for `levelSum n (tkAdjoint κ lam δ p)`. -/
theorem levelSum_tkAdjoint {d : ℕ} (κ lam : Fin d → ℝ) (δ : ℝ)
    (p : (Fin d → ℕ) → ℝ) (n : ℕ) :
    levelSum n (tkAdjoint κ lam δ p) =
      (δ * ((n + 1 : ℕ) : ℝ) * levelSum (n + 1) p - (∑ i, lam i) * levelSum n p) -
        (if n = 0 then 0 else
          δ * (n : ℝ) * levelSum n p - (∑ i, lam i) * levelSum (n - 1) p) := by
  simp only [levelSum_def, tkAdjoint_eq_swap]
  have hauto : (∑ a ∈ Finset.piAntidiag Finset.univ n, ∑ i : Fin d, ∑ j : Fin d,
        if i ≠ j ∧ 1 ≤ a i then κ i * ((a i - 1 : ℕ) : ℝ) * ((a j + 1 : ℕ) : ℝ) *
          p (a + unitVec j - unitVec i) else 0) =
      ∑ a ∈ Finset.piAntidiag Finset.univ n, ∑ i : Fin d, ∑ j : Fin d,
        if i ≠ j ∧ 1 ≤ a j then κ i * (a i : ℝ) * (a j : ℝ) * p a else 0 := by
    rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, ne_eq, not_false_eq_true, true_and]
      have hsw := (sum_piAntidiag_swap n hij (fun x _ ↦ κ i * (x i : ℝ) * (x j : ℝ) * p x)).symm
      refine Eq.trans (Finset.sum_congr rfl fun a _ ↦ ?_) hsw
      split_ifs <;> [simp [Pi.sub_apply, Pi.add_apply, hij, Ne.symm hij]; rfl]
  have hdeath_in : (∑ a ∈ Finset.piAntidiag Finset.univ n, ∑ i : Fin d,
        δ * ((a i + 1 : ℕ) : ℝ) * p (a + unitVec i)) =
      δ * ((n + 1 : ℕ) : ℝ) * ∑ b ∈ Finset.piAntidiag Finset.univ (n + 1), p b := by
    rw [Finset.sum_comm]
    have hi_term : ∀ i : Fin d,
        (∑ a ∈ Finset.piAntidiag Finset.univ n, δ * ((a i + 1 : ℕ) : ℝ) * p (a + unitVec i)) =
          ∑ b ∈ Finset.piAntidiag Finset.univ (n + 1), δ * (b i : ℝ) * p b := fun i ↦ by
      have hs := sum_piAntidiag_add_unitVec n i (fun b ↦ δ * (b i : ℝ) * p b)
      have hl : (∑ a ∈ Finset.piAntidiag Finset.univ n,
            δ * ((a + unitVec i) i : ℝ) * p (a + unitVec i)) =
          ∑ a ∈ Finset.piAntidiag Finset.univ n, δ * ((a i + 1 : ℕ) : ℝ) * p (a + unitVec i) :=
        Finset.sum_congr rfl fun _ _ ↦ by simp [Pi.add_apply]
      rw [← hl, hs]; refine Finset.sum_congr rfl fun b _ ↦ ?_
      split_ifs with hb
      · rfl
      · have hbi : b i = 0 := by omega
        simp [hbi]
    rw [Finset.sum_congr rfl fun i _ ↦ hi_term i, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb ↦ ?_; rw [mem_piAntidiag_univ] at hb
    have hsum_b : (∑ i : Fin d, (b i : ℝ)) = ((n + 1 : ℕ) : ℝ) := by rw [← Nat.cast_sum, hb]
    simp_rw [mul_assoc, ← Finset.mul_sum]; rw [← Finset.sum_mul, hsum_b]
  have hbirth_in : (∑ a ∈ Finset.piAntidiag Finset.univ n, ∑ i : Fin d,
        if 1 ≤ a i then lam i * p (a - unitVec i) else 0) =
      if n = 0 then 0 else (∑ i, lam i) * ∑ b ∈ Finset.piAntidiag Finset.univ (n - 1), p b := by
    rcases n with _ | m
    · simp only [↓reduceIte]; refine Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun i _ ↦ ?_
      rw [mem_piAntidiag_univ] at ha
      have hle : a i ≤ ∑ k, a k :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      simp [show ¬ 1 ≤ a i by omega]
    · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Finset.sum_mul]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
      exact (sum_piAntidiag_add_unitVec m i (fun a ↦ lam i * p (a - unitVec i))).symm.trans
        (Finset.sum_congr rfl fun _ _ ↦ by rw [add_unitVec_sub_unitVec])
  have hbirth_out : (∑ a ∈ Finset.piAntidiag Finset.univ n, ∑ i : Fin d, lam i * p a) =
      (∑ i, lam i) * ∑ a ∈ Finset.piAntidiag Finset.univ n, p a := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.sum_mul]
  have hdeath_out : (∑ a ∈ Finset.piAntidiag Finset.univ n, ∑ i : Fin d, δ * (a i : ℝ) * p a) =
      if n = 0 then 0 else δ * (n : ℝ) * ∑ a ∈ Finset.piAntidiag Finset.univ n, p a := by
    rcases n with _ | m
    · simp only [↓reduceIte]; refine Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun i _ ↦ ?_
      rw [mem_piAntidiag_univ] at ha
      have hle : a i ≤ ∑ k, a k :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      simp [show a i = 0 by omega]
    · simp only [Nat.succ_ne_zero, ↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha ↦ ?_; rw [mem_piAntidiag_univ] at ha
      have hsum_a : (∑ i : Fin d, (a i : ℝ)) = ((m + 1 : ℕ) : ℝ) := by rw [← Nat.cast_sum, ha]
      simp_rw [mul_assoc, ← Finset.mul_sum]; rw [← Finset.sum_mul, hsum_a]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hauto, hdeath_in, hbirth_in, hbirth_out, hdeath_out]; split_ifs <;> ring

/-- Exact ball telescoping identity for `tkAdjoint`. -/
theorem sum_ball_tkAdjoint {d : ℕ} (κ lam : Fin d → ℝ) (δ : ℝ)
    (p : (Fin d → ℕ) → ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), levelSum n (tkAdjoint κ lam δ p) =
      δ * ((N + 1 : ℕ) : ℝ) * levelSum (N + 1) p - (∑ i, lam i) * levelSum N p := by
  induction N with
  | zero => simp [levelSum_tkAdjoint]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, levelSum_tkAdjoint]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]; ring

/-- Stationary level marginals: every summable solution $p$ to $\mathcal{A}^* p = 0$ with total mass
$1$ under $\delta > 0$ and $\lambda_i \ge 0$ has shell marginals equal to `tkPoissonLevel lam δ`. -/
theorem tk_stationary_level_marginal {d : ℕ} {κ lam : Fin d → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hlam : ∀ i, 0 ≤ lam i) {p : (Fin d → ℕ) → ℝ}
    (hp_sum : HasSum p 1) (hp_stat : ∀ a, tkAdjoint κ lam δ p a = 0) (n : ℕ) :
    levelSum n p = tkPoissonLevel lam δ n := by
  let ρ : ℝ := (∑ i, lam i) / δ
  have hρ : 0 ≤ ρ := div_nonneg (Finset.sum_nonneg fun i _ ↦ hlam i) hδ.le
  have hrec : ∀ m : ℕ, δ * ((m + 1 : ℕ) : ℝ) * levelSum (m + 1) p =
      (∑ i, lam i) * levelSum m p := fun m ↦ by
    have hball := sum_ball_tkAdjoint κ lam δ p m
    have hz : ∑ k ∈ Finset.range (m + 1), levelSum k (tkAdjoint κ lam δ p) = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun a _ ↦ hp_stat a
    linarith
  have hpow : ∀ m : ℕ, levelSum m p = (ρ ^ m / (m.factorial : ℝ)) * levelSum 0 p := fun m ↦ by
    induction m with
    | zero => simp
    | succ k ih =>
      have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hdiv : levelSum (k + 1) p = (ρ / ((k + 1 : ℕ) : ℝ)) * levelSum k p := by
        rw [← sub_eq_zero]
        have heq : levelSum (k + 1) p - ρ / ((k + 1 : ℕ) : ℝ) * levelSum k p =
            (δ * ((k + 1 : ℕ) : ℝ) * levelSum (k + 1) p - (∑ i, lam i) * levelSum k p) /
              (δ * ((k + 1 : ℕ) : ℝ)) := by simp only [ρ]; field_simp [hδ.ne', hk1]
        rw [heq, hrec k, sub_self, zero_div]
      rw [hdiv, ih, Nat.factorial_succ, Nat.cast_mul, pow_succ]; field_simp [hk1, hfac]
  have hscale : ∀ m : ℕ, levelSum m p = (Real.exp ρ * levelSum 0 p) * tkPoissonLevel lam δ m :=
    fun m ↦ by
      rw [hpow m, tkPoissonLevel_def, ProbabilityTheory.mmInfPoissonPMF_of_nonneg hρ]
      have hexp : Real.exp ρ * Real.exp (-ρ) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      linear_combination ((ρ ^ m / (m.factorial : ℝ)) * levelSum 0 p) * hexp.symm
  have hhas : HasSum (fun m ↦ (Real.exp ρ * levelSum 0 p) * tkPoissonLevel lam δ m) 1 :=
    (hasSum_levelSum hp_sum).congr_fun fun m ↦ (hscale m).symm
  have hconst : Real.exp ρ * levelSum 0 p = 1 := by
    have hu := hhas.unique ((hasSum_tkPoissonLevel hlam hδ.le).mul_left (Real.exp ρ * levelSum 0 p))
    linarith
  rw [hscale n, hconst, one_mul]

/-- Stationary level marginals expressed directly in terms of `ProbabilityTheory.poissonMeasure`. -/
theorem tk_stationary_level_marginal_poissonMeasure {d : ℕ} {κ lam : Fin d → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hlam : ∀ i, 0 ≤ lam i) {p : (Fin d → ℕ) → ℝ}
    (hp_sum : HasSum p 1) (hp_stat : ∀ a, tkAdjoint κ lam δ p a = 0) (n : ℕ) :
    levelSum n p =
      (ProbabilityTheory.poissonMeasure
        ⟨(∑ i, lam i) / δ, div_nonneg (Finset.sum_nonneg fun i _ ↦ hlam i) hδ.le⟩).real {n} :=
  (tk_stationary_level_marginal hδ hlam hp_sum hp_stat n).trans
    (tkPoissonLevel_eq_poissonMeasure_real hlam hδ.le n)

private lemma tkAdjoint_nonneg_of_eq_zero {d : ℕ} {κ lam : Fin d → ℝ} {δ : ℝ}
    (hκ : ∀ i, 0 ≤ κ i) (hlam : ∀ i, 0 ≤ lam i) (hδ : 0 ≤ δ)
    {u : (Fin d → ℕ) → ℝ} (hu_nn : ∀ x, 0 ≤ u x) {a : Fin d → ℕ} (hua : u a = 0) :
    0 ≤ tkAdjoint κ lam δ u a := by
  rw [tkAdjoint_eq_swap]
  have hout : (∑ i : Fin d, ∑ j : Fin d, if i ≠ j ∧ 1 ≤ a j then
        κ i * (a i : ℝ) * (a j : ℝ) * u a else 0) +
      (∑ i : Fin d, lam i * u a) + (∑ i : Fin d, δ * (a i : ℝ) * u a) = 0 := by simp [hua]
  rw [hout, sub_zero]; refine add_nonneg (add_nonneg ?_ ?_) ?_
  · exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun _ _ ↦ by
      split_ifs <;> [exact mul_nonneg (mul_nonneg (mul_nonneg (hκ i) (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)) (hu_nn _); exact le_rfl]
  · exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (mul_nonneg hδ (Nat.cast_nonneg _)) (hu_nn _)
  · exact Finset.sum_nonneg fun i _ ↦ by
      split_ifs <;> [exact mul_nonneg (hlam i) (hu_nn _); exact le_rfl]

private lemma tkAdjoint_posPart_nonneg {d : ℕ} {κ lam : Fin d → ℝ} {δ : ℝ}
    (hκ : ∀ i, 0 ≤ κ i) (hlam : ∀ i, 0 ≤ lam i) (hδ : 0 ≤ δ)
    {w : (Fin d → ℕ) → ℝ} (hw : ∀ a, tkAdjoint κ lam δ w a = 0) (a : Fin d → ℕ) :
    0 ≤ tkAdjoint κ lam δ (fun x ↦ max (w x) 0) a := by
  by_cases hwa : w a ≤ 0
  · exact tkAdjoint_nonneg_of_eq_zero hκ hlam hδ (fun _ ↦ le_max_right _ _) (max_eq_right hwa)
  · push Not at hwa
    have hdiff := tkAdjoint_sub κ lam δ (fun x ↦ max (w x) 0) w a
    rw [hw a, sub_zero] at hdiff; rw [← hdiff]
    exact tkAdjoint_nonneg_of_eq_zero hκ hlam hδ (fun _ ↦ sub_nonneg.mpr (le_max_left _ _))
      (by simp [max_eq_left hwa.le])

private lemma eq_zero_of_tkAdjoint_eq_zero_of_zero {d : ℕ} {κ lam : Fin d → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hκ : ∀ i, 0 ≤ κ i) (hlam : ∀ i, 0 ≤ lam i) {u : (Fin d → ℕ) → ℝ}
    (hu_nn : ∀ a, 0 ≤ u a) (hu_stat : ∀ a, tkAdjoint κ lam δ u a = 0)
    (hu0 : u 0 = 0) : ∀ a, u a = 0 := by
  have hlevel : ∀ n : ℕ, ∀ a : Fin d → ℕ, ∑ i, a i = n → u a = 0 := by
    intro n; induction n with
    | zero =>
      intro a ha; have ha0 : a = 0 := by
        ext i; have hle : a i ≤ ∑ k, a k :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        simp only [Pi.zero_apply]; omega
      rwa [ha0]
    | succ m ih =>
      intro b hb; have hex : ∃ i : Fin d, 1 ≤ b i := by
        by_contra hnone; push Not at hnone
        have hsum0 : ∑ i : Fin d, b i = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by have := hnone i; omega
        omega
      rcases hex with ⟨i, hi⟩; let a : Fin d → ℕ := b - unitVec i
      have hua : u a = 0 := ih a (by rw [sum_sub_unitVec hi, hb, Nat.add_sub_cancel])
      have hstat := hu_stat a; rw [tkAdjoint_eq_swap] at hstat
      have hout : (∑ k : Fin d, ∑ j : Fin d, if k ≠ j ∧ 1 ≤ a j then
            κ k * (a k : ℝ) * (a j : ℝ) * u a else 0) +
          (∑ k : Fin d, lam k * u a) + (∑ k : Fin d, δ * (a k : ℝ) * u a) = 0 := by simp [hua]
      rw [hout, sub_zero] at hstat
      have h1_nn : 0 ≤ ∑ k : Fin d, ∑ j : Fin d, if k ≠ j ∧ 1 ≤ a k then
          κ k * ((a k - 1 : ℕ) : ℝ) * ((a j + 1 : ℕ) : ℝ) * u (a + unitVec j - unitVec k)
          else 0 := Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun _ _ ↦ by
        split_ifs <;> [exact mul_nonneg (mul_nonneg (mul_nonneg (hκ k) (Nat.cast_nonneg _))
          (Nat.cast_nonneg _)) (hu_nn _); exact le_rfl]
      have h3_nn : 0 ≤ ∑ k : Fin d, if 1 ≤ a k then lam k * u (a - unitVec k) else 0 :=
        Finset.sum_nonneg fun k _ ↦ by
          split_ifs <;> [exact mul_nonneg (hlam k) (hu_nn _); exact le_rfl]
      have h2_le : (∑ k : Fin d, δ * ((a k + 1 : ℕ) : ℝ) * u (a + unitVec k)) ≤ 0 := by linarith
      have h2_term : δ * ((a i + 1 : ℕ) : ℝ) * u (a + unitVec i) ≤
          ∑ k : Fin d, δ * ((a k + 1 : ℕ) : ℝ) * u (a + unitVec k) :=
        Finset.single_le_sum (f := fun k : Fin d ↦ δ * ((a k + 1 : ℕ) : ℝ) * u (a + unitVec k))
          (fun k _ ↦ mul_nonneg (mul_nonneg hδ.le (Nat.cast_nonneg _)) (hu_nn _)) (mem_univ i)
      have hab : a + unitVec i = b := sub_unitVec_add_unitVec hi
      have hbi : ((a i + 1 : ℕ) : ℝ) = (b i : ℝ) := by
        have := congrFun hab i; simp only [Pi.add_apply, unitVec_apply, ↓reduceIte] at this
        exact_mod_cast this
      have hprod_zero : δ * (b i : ℝ) * u b = 0 := le_antisymm
        (by rw [← hbi, ← hab]; exact h2_term.trans h2_le)
        (mul_nonneg (mul_nonneg hδ.le (Nat.cast_nonneg _)) (hu_nn b))
      rcases mul_eq_zero.mp hprod_zero with hδbi | hub
      · exact absurd hδbi (mul_pos hδ (Nat.cast_pos.mpr hi)).ne'
      · exact hub
  exact fun a ↦ hlevel (∑ i, a i) a rfl

private lemma global_balance_le_of_base {d : ℕ} {κ lam : Fin d → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hlam : ∀ i, 0 ≤ lam i) (hκ : ∀ i, 0 ≤ κ i) {p₁ p₂ : (Fin d → ℕ) → ℝ}
    (hp₁_nn : ∀ a, 0 ≤ p₁ a) (hp₁_sum : HasSum p₁ 1) (hp₁_stat : ∀ a, tkAdjoint κ lam δ p₁ a = 0)
    (hp₂_nn : ∀ a, 0 ≤ p₂ a) (hp₂_stat : ∀ a, tkAdjoint κ lam δ p₂ a = 0)
    (h0 : p₁ 0 ≤ p₂ 0) : ∀ a, p₁ a ≤ p₂ a := by
  let u : (Fin d → ℕ) → ℝ := fun a ↦ max (p₁ a - p₂ a) 0
  have hw_stat : ∀ a, tkAdjoint κ lam δ (fun x ↦ p₁ x - p₂ x) a = 0 := fun a ↦ by
    change tkAdjoint κ lam δ (p₁ - p₂) a = 0; rw [tkAdjoint_sub, hp₁_stat, hp₂_stat, sub_zero]
  have hu_nn : ∀ a, 0 ≤ u a := fun _ ↦ le_max_right _ _
  have hu_adj_nn : ∀ a, 0 ≤ tkAdjoint κ lam δ u a := tkAdjoint_posPart_nonneg hκ hlam hδ.le hw_stat
  have hu_le_p₁ : ∀ a, u a ≤ p₁ a := fun a ↦ max_le (sub_le_self _ (hp₂_nn a)) (hp₁_nn a)
  have hu_stat : ∀ a, tkAdjoint κ lam δ u a = 0 := by
    intro a; have hρ : 0 ≤ (∑ i, lam i) / δ := div_nonneg (Finset.sum_nonneg fun i _ ↦ hlam i) hδ.le
    have hbd : ∀ N : ℕ, ∑ i, a i ≤ N →
        tkAdjoint κ lam δ u a ≤ (∑ i, lam i) * tkPoissonLevel lam δ N := fun N hN ↦ by
      have h_le_shell := Finset.single_le_sum (fun b _ ↦ hu_adj_nn b)
        (mem_piAntidiag_univ (a := a).mpr rfl)
      have h_le_ball := Finset.single_le_sum (fun n _ ↦ levelSum_nonneg hu_adj_nn n)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hN))
      have h_succ : δ * ((N + 1 : ℕ) : ℝ) * tkPoissonLevel lam δ (N + 1) =
          (∑ i, lam i) * tkPoissonLevel lam δ N := by
        simp only [tkPoissonLevel_def]
        have hmul := congrArg (· * δ) (ProbabilityTheory.mmInfPoissonPMF_succ_mul hρ N)
        linear_combination hmul +
          ProbabilityTheory.mmInfPoissonPMF ((∑ i, lam i) / δ) N *
            div_mul_cancel₀ (∑ i, lam i) hδ.ne'
      calc tkAdjoint κ lam δ u a
        _ ≤ ∑ n ∈ Finset.range (N + 1), levelSum n (tkAdjoint κ lam δ u) :=
          h_le_shell.trans h_le_ball
        _ = δ * ((N + 1 : ℕ) : ℝ) * levelSum (N + 1) u - (∑ i, lam i) * levelSum N u :=
          sum_ball_tkAdjoint κ lam δ u N
        _ ≤ δ * ((N + 1 : ℕ) : ℝ) * levelSum (N + 1) p₁ :=
          (sub_le_self _ (mul_nonneg (Finset.sum_nonneg fun i _ ↦ hlam i)
            (levelSum_nonneg hu_nn N))).trans (mul_le_mul_of_nonneg_left
              (levelSum_le_levelSum hu_le_p₁ (N + 1)) (mul_nonneg hδ.le (Nat.cast_nonneg _)))
        _ = (∑ i, lam i) * tkPoissonLevel lam δ N := by
          rw [tk_stationary_level_marginal hδ hlam hp₁_sum hp₁_stat (N + 1), h_succ]
    have htend : Tendsto (fun N ↦ (∑ i, lam i) * tkPoissonLevel lam δ N) atTop (𝓝 0) := by
      simpa only [tkPoissonLevel_def, mul_zero] using
        (ProbabilityTheory.tendsto_mmInfPoissonPMF_atTop ((∑ i, lam i) / δ)).const_mul (∑ i, lam i)
    exact le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds htend
      (Filter.eventually_atTop.mpr ⟨∑ i, a i, hbd⟩)) (hu_adj_nn a)
  have hu_zero := eq_zero_of_tkAdjoint_eq_zero_of_zero hδ hκ hlam hu_nn hu_stat
    (max_eq_right (sub_nonpos.mpr h0))
  intro a; have hle : p₁ a - p₂ a ≤ 0 := (le_max_left (p₁ a - p₂ a) 0).trans (hu_zero a).le
  linarith

/-- Global-balance uniqueness: for $\delta > 0$, $\lambda_i \ge 0$, and $\kappa_i \ge 0$, there is
at most one nonnegative probability distribution $p : \mathbb{N}^d \to \mathbb{R}$ summing to $1$
and satisfying $\mathcal{A}^* p = 0$. -/
theorem tk_global_balance_unique {d : ℕ} {κ lam : Fin d → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hlam : ∀ i, 0 ≤ lam i) (hκ : ∀ i, 0 ≤ κ i) {p₁ p₂ : (Fin d → ℕ) → ℝ}
    (hp₁_nn : ∀ a, 0 ≤ p₁ a) (hp₁_sum : HasSum p₁ 1) (hp₁_stat : ∀ a, tkAdjoint κ lam δ p₁ a = 0)
    (hp₂_nn : ∀ a, 0 ≤ p₂ a) (hp₂_sum : HasSum p₂ 1) (hp₂_stat : ∀ a, tkAdjoint κ lam δ p₂ a = 0) :
    p₁ = p₂ := by
  have eq_of_le : ∀ {q₁ q₂ : (Fin d → ℕ) → ℝ},
      HasSum q₁ 1 → HasSum q₂ 1 → (∀ a, q₁ a ≤ q₂ a) → q₁ = q₂ := by
    intro q₁ q₂ hq₁ hq₂ hle
    have hdiff_sum : HasSum (fun a ↦ q₂ a - q₁ a) 0 := by simpa using hq₂.sub hq₁
    have hdiff_nn : ∀ a, 0 ≤ q₂ a - q₁ a := fun a ↦ sub_nonneg.mpr (hle a)
    ext a; have hle0 : q₂ a - q₁ a ≤ 0 :=
      (hdiff_sum.summable.le_tsum a fun b _ ↦ hdiff_nn b).trans_eq hdiff_sum.tsum_eq
    linarith [hdiff_nn a]
  rcases le_total (p₁ 0) (p₂ 0) with h0 | h0
  · exact eq_of_le hp₁_sum hp₂_sum
      (global_balance_le_of_base hδ hlam hκ hp₁_nn hp₁_sum hp₁_stat hp₂_nn hp₂_stat h0)
  · exact (eq_of_le hp₂_sum hp₁_sum
      (global_balance_le_of_base hδ hlam hκ hp₂_nn hp₂_sum hp₂_stat hp₁_nn hp₁_stat h0)).symm

/-- Non-vacuity witness in dimension $d = 1$: $p(a) = \mathrm{tkPoissonLevel}(\lambda, \delta)(a_0)$
satisfies $p \ge 0$, `HasSum p 1`, and $\mathcal{A}^* p = 0$ for $\kappa$, $\lambda \ge 0$,
and $\delta > 0$. -/
theorem tk_stationary_witness_dim_one (κ lam : Fin 1 → ℝ) {δ : ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hδ : 0 < δ) :
    (∀ a : Fin 1 → ℕ, 0 ≤ tkPoissonLevel lam δ (a 0)) ∧
      HasSum (fun a : Fin 1 → ℕ ↦ tkPoissonLevel lam δ (a 0)) 1 ∧
      (∀ a : Fin 1 → ℕ, tkAdjoint κ lam δ (fun x ↦ tkPoissonLevel lam δ (x 0)) a = 0) := by
  refine ⟨fun a ↦ tkPoissonLevel_nonneg lam δ (a 0),
    ((Equiv.funUnique (Fin 1) ℕ).symm.hasSum_iff).mp (hasSum_tkPoissonLevel hlam hδ.le), ?_⟩
  intro a; rw [tkAdjoint_def]
  have h1 : (∑ i : Fin 1, ∑ j : Fin 1, if i ≠ j ∧ 1 ≤ a i then
      κ i * ((a i - 1 : ℕ) : ℝ) * ((a j + 1 : ℕ) : ℝ) *
        tkPoissonLevel lam δ ((a + unitVec j - unitVec i) 0) -
        κ j * (a j : ℝ) * (a i : ℝ) * tkPoissonLevel lam δ (a 0) else 0) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by simp [Subsingleton.elim i j]
  have hbal : ∀ m : ℕ, δ * ((m + 1 : ℕ) : ℝ) * tkPoissonLevel lam δ (m + 1) =
      lam 0 * tkPoissonLevel lam δ m := fun m ↦ by
    simp only [tkPoissonLevel_def, Fin.sum_univ_one]
    have hmul := congrArg (· * δ)
      (ProbabilityTheory.mmInfPoissonPMF_succ_mul (div_nonneg (hlam 0) hδ.le) m)
    linear_combination hmul +
      ProbabilityTheory.mmInfPoissonPMF (lam 0 / δ) m * div_mul_cancel₀ (lam 0) hδ.ne'
  have hadd0 : (a + unitVec (d := 1) 0) 0 = a 0 + 1 := by simp
  have h2 : (∑ i : Fin 1, (δ * ((a i + 1 : ℕ) : ℝ) * tkPoissonLevel lam δ ((a + unitVec i) 0) -
      lam i * tkPoissonLevel lam δ (a 0))) = 0 := by
    rw [Fin.sum_univ_one, hadd0, hbal (a 0), sub_self]
  have h3 : (∑ i : Fin 1, ((if 1 ≤ a i then lam i * tkPoissonLevel lam δ ((a - unitVec i) 0)
      else 0) - δ * (a i : ℝ) * tkPoissonLevel lam δ (a 0))) = 0 := by
    rw [Fin.sum_univ_one]
    by_cases ha0 : 1 ≤ a 0
    · have hb := hbal (a 0 - 1); rw [show (a 0 - 1) + 1 = a 0 by omega] at hb; simp [ha0, hb]
    · simp [show a 0 = 0 by omega]
  rw [h1, h2, h3, add_zero, add_zero]

end LevelMarginalsAndUniqueness

end Papers.arxiv_2311_17979
