module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Blanes, Fernando Casas, Cesáreo
   González, Mechthild Thalhammer, "Generalization of splitting methods based on modified
   potentials to nonlinear evolution equations of parabolic and Schr\"odinger type",
   arXiv:2310.08969, https://arxiv.org/abs/2310.08969. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Commutators and Standard Operator Splitting Methods

This module formalizes Sections 1–2 of Blanes, Casas, González, and Thalhammer
(`arXiv:2310.08969`), introducing ring and iterated commutators, general multi-stage linear and
nonlinear splitting schemes, consistency and palindromic symmetry conditions, and the classical
Lie--Trotter, Strang, and real/complex Yoshida splitting schemes under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2310_08969.ringCommutator` and `Papers.arxiv_2310_08969.iteratedCommutator`:
  ring commutator $[B, A] = B A - A B$ and double commutator
  $[B, [B, A]] = B^2 A - 2 B A B + A B^2$ (`iteratedCommutator_eq`).
* `Papers.arxiv_2310_08969.SplittingScheme`, `Papers.arxiv_2310_08969.IsConsistentScheme`,
  `Papers.arxiv_2310_08969.IsSymmetricScheme`,
  `Papers.arxiv_2310_08969.linearMatrixSplittingStep`, and
  `Papers.arxiv_2310_08969.nonlinearSplittingStep`: general $s$-stage splitting schemes
  $(a_j, b_j)_{j=1}^s$, consistency and palindromic symmetry, and linear/nonlinear step
  compositions (`\eqref{eq:SplittingNonlinear}`).
* `Papers.arxiv_2310_08969.lieTrotterScheme`, `Papers.arxiv_2310_08969.strangScheme`,
  `Papers.arxiv_2310_08969.yoshidaRealScheme`, and
  `Papers.arxiv_2310_08969.yoshidaComplexScheme`:
  first-order Lie--Trotter, second-order Strang, and fourth-order real and complex Yoshida schemes,
  including triple-jump order conditions, the negative real coefficient barrier ($a_3 < 0$), and
  non-negative real parts ($\Re(a_j) \ge 0$) for the complex Yoshida scheme.

## Source correspondence

* Section 1, `\eqref{eq:BBAIntroduction}`, and Section 2, `\eqref{eq:IteratedCommutatorLinear}`:
  `ringCommutator`, `iteratedCommutator`, `iteratedCommutator_eq`.
* Section 2, lines 259–263 and `\eqref{eq:SplittingNonlinear}`: `SplittingScheme`,
  `linearMatrixSplittingStep`, `nonlinearSplittingStep`.
* Section 2, `\eqref{eq:CoefficientsLie}`: `lieTrotterScheme`.
* Section 2, `\eqref{eq:CoefficientsStrang}`: `strangScheme`, `strangScheme_second_order`.
* Section 2, `\eqref{eq:CoefficientsYoshida}`: `yoshidaRealScheme`,
  `yoshidaRealScheme_triple_jump`, `yoshidaRealScheme_neg_coeff`.
* Section 2, `\eqref{eq:CoefficientsYoshidaComplex}`: `yoshidaComplexScheme`,
  `yoshidaComplexScheme_triple_jump`, `yoshidaComplexScheme_re_nonneg`.

## Formalization Notes

None in Sections 1–2.
-/

public section

namespace Papers.arxiv_2310_08969

open scoped BigOperators

/-! ### Ring and operator commutators -/

/-- The ring commutator $[B, A] = B A - A B$ of two elements in a ring. -/
def ringCommutator {R : Type*} [Ring R] (B A : R) : R :=
  B * A - A * B

/-- The double (iterated) ring commutator $[B, [B, A]]$ of two elements in a ring. -/
def iteratedCommutator {R : Type*} [Ring R] (B A : R) : R :=
  ringCommutator B (ringCommutator B A)

/-- Definitional unfolding of `ringCommutator`. -/
theorem ringCommutator_def {R : Type*} [Ring R] (B A : R) :
    ringCommutator B A = B * A - A * B := by
  unfold ringCommutator
  rfl

/-- Definitional unfolding of `iteratedCommutator`. -/
theorem iteratedCommutator_def {R : Type*} [Ring R] (B A : R) :
    iteratedCommutator B A = ringCommutator B (ringCommutator B A) := by
  unfold iteratedCommutator
  rfl

@[simp]
theorem ringCommutator_self {R : Type*} [Ring R] (A : R) :
    ringCommutator A A = 0 :=
  sub_self _

theorem ringCommutator_eq_zero_of_commute {R : Type*} [Ring R] {B A : R} (h : Commute B A) :
    ringCommutator B A = 0 :=
  sub_eq_zero.mpr h.eq

theorem ringCommutator_antisymm {R : Type*} [Ring R] (B A : R) :
    ringCommutator B A = -ringCommutator A B := by
  simp only [ringCommutator_def, neg_sub]

/-- Expansion $[B, [B, A]] = B^2 A - 2 B A B + A B^2$ from `\eqref{eq:IteratedCommutatorLinear}`. -/
theorem iteratedCommutator_eq {R : Type*} [Ring R] (B A : R) :
    iteratedCommutator B A = B ^ 2 * A - 2 * B * A * B + A * B ^ 2 := by
  simp only [iteratedCommutator_def, ringCommutator_def]
  noncomm_ring

@[simp]
theorem iteratedCommutator_self {R : Type*} [Ring R] (A : R) :
    iteratedCommutator A A = 0 := by
  simp [iteratedCommutator_def, ringCommutator_def]

theorem iteratedCommutator_eq_zero_of_commute {R : Type*} [Ring R] {B A : R} (h : Commute B A) :
    iteratedCommutator B A = 0 := by
  rw [iteratedCommutator_def, ringCommutator_eq_zero_of_commute h, ringCommutator_def, mul_zero,
    zero_mul, sub_self]

/-! ### Multi-stage splitting schemes -/

/-- Coefficients $(a_j, b_j)_{j=1}^s$ of an $s$-stage operator splitting scheme, indexed by
`Fin s` (`0`-based). -/
@[ext]
structure SplittingScheme (𝕜 : Type*) (s : ℕ) where
  /-- Stage weights multiplying the first vector field / operator $F_1$ (or $A$). -/
  a : Fin s → 𝕜
  /-- Stage weights multiplying the second vector field / operator $F_2$ (or $B$). -/
  b : Fin s → 𝕜

/-- First-order consistency condition $\sum_{j=1}^s a_j = 1$ and $\sum_{j=1}^s b_j = 1$. -/
def IsConsistentScheme {𝕜 : Type*} [AddCommMonoid 𝕜] [One 𝕜] {s : ℕ}
    (scheme : SplittingScheme 𝕜 s) : Prop :=
  (∑ j : Fin s, scheme.a j = 1) ∧ (∑ j : Fin s, scheme.b j = 1)

@[simp]
theorem isConsistentScheme_iff {𝕜 : Type*} [AddCommMonoid 𝕜] [One 𝕜] {s : ℕ}
    (scheme : SplittingScheme 𝕜 s) :
    IsConsistentScheme scheme ↔
      (∑ j : Fin s, scheme.a j = 1) ∧ (∑ j : Fin s, scheme.b j = 1) := by
  unfold IsConsistentScheme
  rfl

/-- Palindromic symmetry condition for a splitting scheme with $s \ge 1$ stages: in 0-based
indexing, $a_0 = 0$, $a_{j+1} = a_{s-1-j}$ for $j + 1 < s$, and $b_j = b_{s-1-j}$ for all
$j < s$. -/
def IsSymmetricScheme {𝕜 : Type*} [Zero 𝕜] {s : ℕ} (scheme : SplittingScheme 𝕜 s) : Prop :=
  ∃ hs : 1 ≤ s,
    scheme.a ⟨0, hs⟩ = 0 ∧
    (∀ (j : ℕ) (hj : j + 1 < s),
      scheme.a ⟨j + 1, hj⟩ = scheme.a ⟨s - 1 - j, by omega⟩) ∧
    (∀ j : Fin s,
      scheme.b j = scheme.b ⟨s - 1 - j.1, by omega⟩)

/-- Definitional equivalence for `IsSymmetricScheme`. -/
theorem isSymmetricScheme_iff {𝕜 : Type*} [Zero 𝕜] {s : ℕ} (scheme : SplittingScheme 𝕜 s) :
    IsSymmetricScheme scheme ↔
      ∃ hs : 1 ≤ s,
        scheme.a ⟨0, hs⟩ = 0 ∧
        (∀ (j : ℕ) (hj : j + 1 < s),
          scheme.a ⟨j + 1, hj⟩ = scheme.a ⟨s - 1 - j, by omega⟩) ∧
        (∀ j : Fin s,
          scheme.b j = scheme.b ⟨s - 1 - j.1, by omega⟩) := by
  unfold IsSymmetricScheme
  rfl

/-- One step of size $\tau$ of an $s$-stage linear splitting method (Section 2, lines 259–263):
$$\mathcal{E}(b_s \tau B) \mathcal{E}(a_s \tau A) \cdots \mathcal{E}(b_1 \tau B)
\mathcal{E}(a_1 \tau A).$$ -/
def linearMatrixSplittingStep {𝕜 R : Type*} [Mul 𝕜] [Ring R] [SMul 𝕜 R] {s : ℕ}
    (expOp : R → R) (A B : R) (τ : 𝕜) (scheme : SplittingScheme 𝕜 s) : R :=
  (List.finRange s).foldl
    (fun M j ↦ expOp ((scheme.b j * τ) • B) * expOp ((scheme.a j * τ) • A) * M) 1

/-- Definitional unfolding of `linearMatrixSplittingStep`. -/
theorem linearMatrixSplittingStep_def {𝕜 R : Type*} [Mul 𝕜] [Ring R] [SMul 𝕜 R] {s : ℕ}
    (expOp : R → R) (A B : R) (τ : 𝕜) (scheme : SplittingScheme 𝕜 s) :
    linearMatrixSplittingStep expOp A B τ scheme =
      (List.finRange s).foldl
        (fun M j ↦ expOp ((scheme.b j * τ) • B) * expOp ((scheme.a j * τ) • A) * M) 1 := by
  unfold linearMatrixSplittingStep
  rfl

/-- One step of size $\tau$ of an $s$-stage splitting method (`\eqref{eq:SplittingNonlinear}`):
$$u_{n+1} = (\mathcal{E}_{\tau, b_s F_2} \circ \mathcal{E}_{\tau, a_s F_1} \circ \cdots \circ
\mathcal{E}_{\tau, b_1 F_2} \circ \mathcal{E}_{\tau, a_1 F_1})(u_n),$$
where `flow α F` represents the exact or approximate time-$\alpha$ flow $\mathcal{E}_{1, \alpha F}$.
-/
def nonlinearSplittingStep {𝕜 X : Type*} [Mul 𝕜] {s : ℕ}
    (flow : 𝕜 → (X → X) → X → X) (F₁ F₂ : X → X) (τ : 𝕜)
    (scheme : SplittingScheme 𝕜 s) (u₀ : X) : X :=
  (List.finRange s).foldl
    (fun u j ↦ flow (scheme.b j * τ) F₂ (flow (scheme.a j * τ) F₁ u)) u₀

/-- Definitional unfolding of `nonlinearSplittingStep`. -/
theorem nonlinearSplittingStep_def {𝕜 X : Type*} [Mul 𝕜] {s : ℕ}
    (flow : 𝕜 → (X → X) → X → X) (F₁ F₂ : X → X) (τ : 𝕜)
    (scheme : SplittingScheme 𝕜 s) (u₀ : X) :
    nonlinearSplittingStep flow F₁ F₂ τ scheme u₀ =
      (List.finRange s).foldl
        (fun u j ↦ flow (scheme.b j * τ) F₂ (flow (scheme.a j * τ) F₁ u)) u₀ := by
  unfold nonlinearSplittingStep
  rfl

/-! ### Classical splitting schemes: Lie–Trotter, Strang, and Yoshida (real & complex) -/

/-- First-order Lie--Trotter splitting scheme ($s = 1$, $a_1 = 1$, $b_1 = 1$,
`\eqref{eq:CoefficientsLie}`). -/
def lieTrotterScheme {𝕜 : Type*} [One 𝕜] : SplittingScheme 𝕜 1 where
  a := ![1]
  b := ![1]

theorem lieTrotterScheme_a_def {𝕜 : Type*} [One 𝕜] :
    (lieTrotterScheme (𝕜 := 𝕜)).a = ![1] := by
  unfold lieTrotterScheme
  rfl

theorem lieTrotterScheme_b_def {𝕜 : Type*} [One 𝕜] :
    (lieTrotterScheme (𝕜 := 𝕜)).b = ![1] := by
  unfold lieTrotterScheme
  rfl

theorem lieTrotterScheme_consistent {𝕜 : Type*} [AddCommMonoid 𝕜] [One 𝕜] :
    IsConsistentScheme (lieTrotterScheme (𝕜 := 𝕜)) := by
  simp [isConsistentScheme_iff, lieTrotterScheme_a_def, lieTrotterScheme_b_def]

theorem linearMatrixSplittingStep_lieTrotter {𝕜 R : Type*} [Mul 𝕜] [One 𝕜] [Ring R] [SMul 𝕜 R]
    (expOp : R → R) (A B : R) (τ : 𝕜) :
    linearMatrixSplittingStep expOp A B τ lieTrotterScheme =
      expOp ((1 * τ) • B) * expOp ((1 * τ) • A) := by
  simp [linearMatrixSplittingStep_def, lieTrotterScheme_a_def, lieTrotterScheme_b_def,
    List.finRange_succ]

theorem nonlinearSplittingStep_lieTrotter {𝕜 X : Type*} [Mul 𝕜] [One 𝕜]
    (flow : 𝕜 → (X → X) → X → X) (F₁ F₂ : X → X) (τ : 𝕜) (u₀ : X) :
    nonlinearSplittingStep flow F₁ F₂ τ lieTrotterScheme u₀ =
      flow (1 * τ) F₂ (flow (1 * τ) F₁ u₀) := by
  simp [nonlinearSplittingStep_def, lieTrotterScheme_a_def, lieTrotterScheme_b_def,
    List.finRange_succ]

/-- Second-order Strang splitting scheme ($s = 2$, $a_1 = 0$, $a_2 = 1$, $b_1 = b_2 = \frac{1}{2}$,
`\eqref{eq:CoefficientsStrang}`). -/
def strangScheme {𝕜 : Type*} [DivisionRing 𝕜] : SplittingScheme 𝕜 2 where
  a := ![0, 1]
  b := ![1 / 2, 1 / 2]

theorem strangScheme_a_def {𝕜 : Type*} [DivisionRing 𝕜] :
    (strangScheme (𝕜 := 𝕜)).a = ![0, 1] := by
  unfold strangScheme
  rfl

theorem strangScheme_b_def {𝕜 : Type*} [DivisionRing 𝕜] :
    (strangScheme (𝕜 := 𝕜)).b = ![1 / 2, 1 / 2] := by
  unfold strangScheme
  rfl

theorem strangScheme_consistent {𝕜 : Type*} [DivisionRing 𝕜] [CharZero 𝕜] :
    IsConsistentScheme (strangScheme (𝕜 := 𝕜)) := by
  have ha0 : (strangScheme (𝕜 := 𝕜)).a 0 = 0 := by rw [strangScheme_a_def]; rfl
  have ha1 : (strangScheme (𝕜 := 𝕜)).a 1 = 1 := by rw [strangScheme_a_def]; rfl
  have hb0 : (strangScheme (𝕜 := 𝕜)).b 0 = 1 / 2 := by rw [strangScheme_b_def]; rfl
  have hb1 : (strangScheme (𝕜 := 𝕜)).b 1 = 1 / 2 := by rw [strangScheme_b_def]; rfl
  constructor
  · rw [Fin.sum_univ_two, ha0, ha1, zero_add]
  · rw [Fin.sum_univ_two, hb0, hb1]
    norm_num

theorem strangScheme_symmetric {𝕜 : Type*} [DivisionRing 𝕜] :
    IsSymmetricScheme (strangScheme (𝕜 := 𝕜)) := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · rw [strangScheme_a_def]; rfl
  · intro j hj
    rcases j with _ | j
    · simp [strangScheme_a_def]
    · omega
  · intro j
    fin_cases j <;> simp [strangScheme_b_def]

/-- Second-order algebraic order conditions $\sum_j b_j \sum_{k \le j} a_k = \frac{1}{2}$ and
$\sum_j a_j \sum_{k < j} b_k = \frac{1}{2}$ satisfied by the Strang splitting scheme. -/
theorem strangScheme_second_order {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] :
    (∑ j : Fin 2, strangScheme.b j * ∑ k ∈ Finset.Iic j, strangScheme.a k = (1 / 2 : 𝕜)) ∧
    (∑ j : Fin 2, strangScheme.a j * ∑ k ∈ Finset.Iio j, strangScheme.b k = (1 / 2 : 𝕜)) := by
  have hi0 : Finset.Iic (0 : Fin 2) = {0} := rfl
  have hi1 : Finset.Iic (1 : Fin 2) = {0, 1} := rfl
  have ho0 : Finset.Iio (0 : Fin 2) = ∅ := rfl
  have ho1 : Finset.Iio (1 : Fin 2) = {0} := rfl
  have ha0 : (strangScheme (𝕜 := 𝕜)).a 0 = 0 := by rw [strangScheme_a_def]; rfl
  have ha1 : (strangScheme (𝕜 := 𝕜)).a 1 = 1 := by rw [strangScheme_a_def]; rfl
  have hb0 : (strangScheme (𝕜 := 𝕜)).b 0 = 1 / 2 := by rw [strangScheme_b_def]; rfl
  have hb1 : (strangScheme (𝕜 := 𝕜)).b 1 = 1 / 2 := by rw [strangScheme_b_def]; rfl
  constructor
  · simp only [Fin.sum_univ_two, hi0, hi1, Finset.sum_singleton,
      Finset.sum_pair (show (0 : Fin 2) ≠ 1 by decide), ha0, ha1, hb0, hb1]
    norm_num
  · simp only [Fin.sum_univ_two, ho0, ho1, Finset.sum_empty, Finset.sum_singleton,
      ha0, ha1, hb0]
    norm_num

/-- Real cube root $2^{1/3}$ appearing in Yoshida's fourth-order splitting schemes. -/
noncomputable def yoshidaCubeRootTwo : ℝ :=
  (2 : ℝ) ^ ((1 : ℝ) / 3)

/-- Real cube root $4^{1/3}$ appearing in Yoshida's fourth-order splitting schemes. -/
noncomputable def yoshidaCubeRootFour : ℝ :=
  (4 : ℝ) ^ ((1 : ℝ) / 3)

theorem yoshidaCubeRootTwo_def : yoshidaCubeRootTwo = (2 : ℝ) ^ ((1 : ℝ) / 3) := by
  unfold yoshidaCubeRootTwo
  rfl

theorem yoshidaCubeRootFour_def : yoshidaCubeRootFour = (4 : ℝ) ^ ((1 : ℝ) / 3) := by
  unfold yoshidaCubeRootFour
  rfl

theorem yoshidaCubeRootTwo_pos : 0 < yoshidaCubeRootTwo := by
  rw [yoshidaCubeRootTwo_def]
  exact Real.rpow_pos_of_pos (by norm_num) _

theorem yoshidaCubeRootFour_pos : 0 < yoshidaCubeRootFour := by
  rw [yoshidaCubeRootFour_def]
  exact Real.rpow_pos_of_pos (by norm_num) _

theorem yoshidaCubeRootTwo_cubed : yoshidaCubeRootTwo ^ 3 = 2 := by
  rw [yoshidaCubeRootTwo_def, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

theorem yoshidaCubeRootFour_cubed : yoshidaCubeRootFour ^ 3 = 4 := by
  rw [yoshidaCubeRootFour_def, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

theorem yoshidaCubeRootFour_eq_sq : yoshidaCubeRootFour = yoshidaCubeRootTwo ^ 2 := by
  have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
  rw [yoshidaCubeRootFour_def, h4, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
    Real.rpow_mul (by norm_num), Real.rpow_natCast, yoshidaCubeRootTwo_def]

theorem yoshidaCubeRootTwo_mul_four : yoshidaCubeRootTwo * yoshidaCubeRootFour = 2 := by
  rw [yoshidaCubeRootFour_eq_sq, ← pow_succ', yoshidaCubeRootTwo_cubed]

/-- Coefficient $b_2 = b_3 = \frac{1}{6}(1 - \sqrt[3]{2} - \frac{1}{2}\sqrt[3]{4})$ of Yoshida's
real fourth-order splitting scheme (`\eqref{eq:CoefficientsYoshida}`). -/
noncomputable def yoshidaRealB2 : ℝ :=
  (1 / 6 : ℝ) * (1 - yoshidaCubeRootTwo - (1 / 2 : ℝ) * yoshidaCubeRootFour)

theorem yoshidaRealB2_def :
    yoshidaRealB2 = (1 / 6 : ℝ) * (1 - yoshidaCubeRootTwo - (1 / 2 : ℝ) * yoshidaCubeRootFour) :=
  by unfold yoshidaRealB2; rfl

/-- Yoshida's fourth-order splitting scheme with real coefficients
(`\eqref{eq:CoefficientsYoshida}`): $s = 4$, $a_1 = 0$, $a_2 = a_4 = 1 - 2 b_2$,
$a_3 = 4 b_2 - 1$, $b_1 = b_4 = \frac{1}{2} - b_2$, $b_2 = b_3$. -/
noncomputable def yoshidaRealScheme : SplittingScheme ℝ 4 where
  a := ![0, 1 - 2 * yoshidaRealB2, 4 * yoshidaRealB2 - 1, 1 - 2 * yoshidaRealB2]
  b := ![1 / 2 - yoshidaRealB2, yoshidaRealB2, yoshidaRealB2, 1 / 2 - yoshidaRealB2]

theorem yoshidaRealScheme_a_def :
    yoshidaRealScheme.a =
      ![0, 1 - 2 * yoshidaRealB2, 4 * yoshidaRealB2 - 1, 1 - 2 * yoshidaRealB2] := by
  unfold yoshidaRealScheme
  rfl

theorem yoshidaRealScheme_b_def :
    yoshidaRealScheme.b =
      ![1 / 2 - yoshidaRealB2, yoshidaRealB2, yoshidaRealB2, 1 / 2 - yoshidaRealB2] := by
  unfold yoshidaRealScheme
  rfl

theorem yoshidaRealScheme_consistent : IsConsistentScheme yoshidaRealScheme := by
  have ha0 : yoshidaRealScheme.a 0 = 0 := by rw [yoshidaRealScheme_a_def]; rfl
  have ha1 : yoshidaRealScheme.a 1 = 1 - 2 * yoshidaRealB2 := by rw [yoshidaRealScheme_a_def]; rfl
  have ha2 : yoshidaRealScheme.a 2 = 4 * yoshidaRealB2 - 1 := by rw [yoshidaRealScheme_a_def]; rfl
  have ha3 : yoshidaRealScheme.a 3 = 1 - 2 * yoshidaRealB2 := by rw [yoshidaRealScheme_a_def]; rfl
  have hb0 : yoshidaRealScheme.b 0 = 1 / 2 - yoshidaRealB2 := by rw [yoshidaRealScheme_b_def]; rfl
  have hb1 : yoshidaRealScheme.b 1 = yoshidaRealB2 := by rw [yoshidaRealScheme_b_def]; rfl
  have hb2 : yoshidaRealScheme.b 2 = yoshidaRealB2 := by rw [yoshidaRealScheme_b_def]; rfl
  have hb3 : yoshidaRealScheme.b 3 = 1 / 2 - yoshidaRealB2 := by rw [yoshidaRealScheme_b_def]; rfl
  constructor
  · rw [Fin.sum_univ_four, ha0, ha1, ha2, ha3]
    ring
  · rw [Fin.sum_univ_four, hb0, hb1, hb2, hb3]
    ring

theorem yoshidaRealScheme_symmetric : IsSymmetricScheme yoshidaRealScheme := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · rw [yoshidaRealScheme_a_def]; rfl
  · intro j hj
    rcases j with _ | _ | _ | j
    · simp [yoshidaRealScheme_a_def]
    · simp [yoshidaRealScheme_a_def]
    · simp [yoshidaRealScheme_a_def]
    · omega
  · intro j
    fin_cases j <;> simp [yoshidaRealScheme_b_def]

/-- Triple-jump fourth-order condition $a_2^3 + a_3^3 + a_4^3 = 0$ (in 0-based indexing,
$a_1^3 + a_2^3 + a_3^3 = 0$) for Yoshida's real scheme. -/
theorem yoshidaRealScheme_triple_jump :
    yoshidaRealScheme.a 1 ^ 3 + yoshidaRealScheme.a 2 ^ 3 + yoshidaRealScheme.a 3 ^ 3 = 0 := by
  have h2 := yoshidaCubeRootTwo_cubed
  have h2' : yoshidaCubeRootTwo ^ 4 = 2 * yoshidaCubeRootTwo := by
    linear_combination yoshidaCubeRootTwo * h2
  have h2'' : yoshidaCubeRootTwo ^ 5 = 2 * yoshidaCubeRootTwo ^ 2 := by
    linear_combination yoshidaCubeRootTwo ^ 2 * h2
  have h2''' : yoshidaCubeRootTwo ^ 6 = 4 := by
    linear_combination (yoshidaCubeRootTwo ^ 3 + 2) * h2
  have h4 := yoshidaCubeRootFour_eq_sq
  have ha1 : yoshidaRealScheme.a 1 = 1 - 2 * yoshidaRealB2 := by rw [yoshidaRealScheme_a_def]; rfl
  have ha2 : yoshidaRealScheme.a 2 = 4 * yoshidaRealB2 - 1 := by rw [yoshidaRealScheme_a_def]; rfl
  have ha3 : yoshidaRealScheme.a 3 = 1 - 2 * yoshidaRealB2 := by rw [yoshidaRealScheme_a_def]; rfl
  rw [ha1, ha2, ha3, yoshidaRealB2_def, h4]
  ring_nf
  rw [h2''', h2'', h2', h2]
  ring

private lemma one_lt_yoshidaCubeRootTwo : 1 < yoshidaCubeRootTwo := by
  nlinarith [yoshidaCubeRootTwo_pos, yoshidaCubeRootTwo_cubed, sq_nonneg (yoshidaCubeRootTwo - 1)]

private lemma one_lt_yoshidaCubeRootFour : 1 < yoshidaCubeRootFour := by
  nlinarith [yoshidaCubeRootFour_pos, yoshidaCubeRootFour_cubed,
    sq_nonneg (yoshidaCubeRootFour - 1)]

/-- Order-2 barrier witness for Yoshida's real fourth-order scheme: $b_2 < 0$ and $a_3 < 0$
(in 0-based indexing, `b 1 < 0` and `a 2 < 0`). -/
theorem yoshidaRealScheme_neg_coeff :
    yoshidaRealScheme.b 1 < 0 ∧ yoshidaRealScheme.a 2 < 0 := by
  have h2 := one_lt_yoshidaCubeRootTwo
  have h4 := one_lt_yoshidaCubeRootFour
  have hb1 : yoshidaRealScheme.b 1 = yoshidaRealB2 := by rw [yoshidaRealScheme_b_def]; rfl
  have ha2 : yoshidaRealScheme.a 2 = 4 * yoshidaRealB2 - 1 := by rw [yoshidaRealScheme_a_def]; rfl
  rw [hb1, ha2, yoshidaRealB2_def]
  constructor <;> linarith

/-- Coefficient $b_2 = b_3 = \frac{1}{6}(1 + \frac{1}{2}\sqrt[3]{2} + \frac{1}{4}\sqrt[3]{4}) +
\mathrm{i}\frac{\sqrt{3}}{12}(\frac{1}{2}\sqrt[3]{4} - \sqrt[3]{2})$ of Yoshida's complex
fourth-order splitting scheme (`\eqref{eq:CoefficientsYoshidaComplex}`). -/
noncomputable def yoshidaComplexB2 : ℂ :=
  (((1 / 6 : ℝ) * (1 + (1 / 2 : ℝ) * yoshidaCubeRootTwo + (1 / 4 : ℝ) * yoshidaCubeRootFour) :
      ℝ) : ℂ) +
    Complex.I *
      (((Real.sqrt 3 / 12 : ℝ) * ((1 / 2 : ℝ) * yoshidaCubeRootFour - yoshidaCubeRootTwo) :
        ℝ) : ℂ)

theorem yoshidaComplexB2_re :
    yoshidaComplexB2.re =
      (1 / 6 : ℝ) * (1 + (1 / 2 : ℝ) * yoshidaCubeRootTwo + (1 / 4 : ℝ) * yoshidaCubeRootFour) :=
  by unfold yoshidaComplexB2; simp

theorem yoshidaComplexB2_im :
    yoshidaComplexB2.im =
      (Real.sqrt 3 / 12 : ℝ) * ((1 / 2 : ℝ) * yoshidaCubeRootFour - yoshidaCubeRootTwo) := by
  unfold yoshidaComplexB2
  simp

/-- Yoshida's fourth-order splitting scheme with complex coefficients
(`\eqref{eq:CoefficientsYoshidaComplex}`). -/
noncomputable def yoshidaComplexScheme : SplittingScheme ℂ 4 where
  a := ![0, 1 - 2 * yoshidaComplexB2, 4 * yoshidaComplexB2 - 1, 1 - 2 * yoshidaComplexB2]
  b := ![1 / 2 - yoshidaComplexB2, yoshidaComplexB2, yoshidaComplexB2, 1 / 2 - yoshidaComplexB2]

theorem yoshidaComplexScheme_a_def :
    yoshidaComplexScheme.a =
      ![0, 1 - 2 * yoshidaComplexB2, 4 * yoshidaComplexB2 - 1, 1 - 2 * yoshidaComplexB2] := by
  unfold yoshidaComplexScheme
  rfl

theorem yoshidaComplexScheme_b_def :
    yoshidaComplexScheme.b =
      ![1 / 2 - yoshidaComplexB2, yoshidaComplexB2, yoshidaComplexB2, 1 / 2 - yoshidaComplexB2] :=
  by unfold yoshidaComplexScheme; rfl

theorem yoshidaComplexScheme_b_0 : yoshidaComplexScheme.b 0 = 1 / 2 - yoshidaComplexB2 := by
  rw [yoshidaComplexScheme_b_def]; rfl

theorem yoshidaComplexScheme_b_1 : yoshidaComplexScheme.b 1 = yoshidaComplexB2 := by
  rw [yoshidaComplexScheme_b_def]; rfl

theorem yoshidaComplexScheme_b_2 : yoshidaComplexScheme.b 2 = yoshidaComplexB2 := by
  rw [yoshidaComplexScheme_b_def]; rfl

theorem yoshidaComplexScheme_b_3 : yoshidaComplexScheme.b 3 = 1 / 2 - yoshidaComplexB2 := by
  rw [yoshidaComplexScheme_b_def]; rfl

theorem yoshidaComplexScheme_consistent : IsConsistentScheme yoshidaComplexScheme := by
  have ha0 : yoshidaComplexScheme.a 0 = 0 := by rw [yoshidaComplexScheme_a_def]; rfl
  have ha1 : yoshidaComplexScheme.a 1 = 1 - 2 * yoshidaComplexB2 := by
    rw [yoshidaComplexScheme_a_def]; rfl
  have ha2 : yoshidaComplexScheme.a 2 = 4 * yoshidaComplexB2 - 1 := by
    rw [yoshidaComplexScheme_a_def]; rfl
  have ha3 : yoshidaComplexScheme.a 3 = 1 - 2 * yoshidaComplexB2 := by
    rw [yoshidaComplexScheme_a_def]; rfl
  constructor
  · rw [Fin.sum_univ_four, ha0, ha1, ha2, ha3]
    ring
  · rw [Fin.sum_univ_four, yoshidaComplexScheme_b_0, yoshidaComplexScheme_b_1,
      yoshidaComplexScheme_b_2, yoshidaComplexScheme_b_3]
    ring

theorem yoshidaComplexScheme_symmetric : IsSymmetricScheme yoshidaComplexScheme := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · rw [yoshidaComplexScheme_a_def]; rfl
  · intro j hj
    rcases j with _ | _ | _ | j
    · simp [yoshidaComplexScheme_a_def]
    · simp [yoshidaComplexScheme_a_def]
    · simp [yoshidaComplexScheme_a_def]
    · omega
  · intro j
    fin_cases j <;> simp [yoshidaComplexScheme_b_def]

/-- Triple-jump fourth-order condition $a_2^3 + a_3^3 + a_4^3 = 0$ (in 0-based indexing,
$a_1^3 + a_2^3 + a_3^3 = 0$) for Yoshida's complex scheme. -/
theorem yoshidaComplexScheme_triple_jump :
    yoshidaComplexScheme.a 1 ^ 3 + yoshidaComplexScheme.a 2 ^ 3 +
      yoshidaComplexScheme.a 3 ^ 3 = 0 := by
  have h2 := yoshidaCubeRootTwo_cubed
  have h2' : yoshidaCubeRootTwo ^ 4 = 2 * yoshidaCubeRootTwo := by
    linear_combination yoshidaCubeRootTwo * h2
  have h2'' : yoshidaCubeRootTwo ^ 5 = 2 * yoshidaCubeRootTwo ^ 2 := by
    linear_combination yoshidaCubeRootTwo ^ 2 * h2
  have h2''' : yoshidaCubeRootTwo ^ 6 = 4 := by
    linear_combination (yoshidaCubeRootTwo ^ 3 + 2) * h2
  have h4 := yoshidaCubeRootFour_eq_sq
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3' : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
    linear_combination Real.sqrt 3 * hs3
  have ha1 : yoshidaComplexScheme.a 1 = 1 - 2 * yoshidaComplexB2 := by
    rw [yoshidaComplexScheme_a_def]; rfl
  have ha2 : yoshidaComplexScheme.a 2 = 4 * yoshidaComplexB2 - 1 := by
    rw [yoshidaComplexScheme_a_def]; rfl
  have ha3 : yoshidaComplexScheme.a 3 = 1 - 2 * yoshidaComplexB2 := by
    rw [yoshidaComplexScheme_a_def]; rfl
  rw [ha1, ha2, ha3]
  apply Complex.ext
  · simp [pow_three, yoshidaComplexB2_re, yoshidaComplexB2_im, h4]
    ring_nf
    rw [h2''', h2'', h2', h2, hs3]
    ring
  · simp [pow_three, yoshidaComplexB2_re, yoshidaComplexB2_im, h4]
    ring_nf
    rw [h2''', h2'', h2', h2, hs3']
    ring

private lemma yoshidaCubeRootTwo_bounds :
    (5 / 4 : ℝ) < yoshidaCubeRootTwo ∧ yoshidaCubeRootTwo < (13 / 10 : ℝ) := by
  have hpos := yoshidaCubeRootTwo_pos
  have hcub := yoshidaCubeRootTwo_cubed
  constructor
  · nlinarith [sq_nonneg (yoshidaCubeRootTwo - 5 / 4)]
  · nlinarith [sq_nonneg (yoshidaCubeRootTwo - 13 / 10)]

private lemma yoshidaCubeRootFour_bounds :
    (3 / 2 : ℝ) < yoshidaCubeRootFour ∧ yoshidaCubeRootFour < (8 / 5 : ℝ) := by
  have hpos := yoshidaCubeRootFour_pos
  have hcub := yoshidaCubeRootFour_cubed
  constructor
  · nlinarith [sq_nonneg (yoshidaCubeRootFour - 3 / 2)]
  · nlinarith [sq_nonneg (yoshidaCubeRootFour - 8 / 5)]

/-- Non-negativity of the real parts $\Re(a_j) \ge 0$ for Yoshida's complex fourth-order scheme,
with $a_1 = 0$, $\Re(a_2) = \Re(a_4) > 0$, and $\Re(a_3) > 0$
(in 0-based indexing, `j = 0, 1, 2, 3`). -/
theorem yoshidaComplexScheme_re_nonneg :
    (yoshidaComplexScheme.a 0).re = 0 ∧
    (yoshidaComplexScheme.a 1).re = (yoshidaComplexScheme.a 3).re ∧
    0 < (yoshidaComplexScheme.a 1).re ∧
    0 < (yoshidaComplexScheme.a 2).re ∧
    ∀ j : Fin 4, 0 ≤ (yoshidaComplexScheme.a j).re := by
  obtain ⟨h2l, h2u⟩ := yoshidaCubeRootTwo_bounds
  obtain ⟨h4l, h4u⟩ := yoshidaCubeRootFour_bounds
  have ha0 : (yoshidaComplexScheme.a 0).re = 0 := by rw [yoshidaComplexScheme_a_def]; rfl
  have ha13 : (yoshidaComplexScheme.a 1).re = (yoshidaComplexScheme.a 3).re := by
    rw [yoshidaComplexScheme_a_def]; rfl
  have ha1_eq : yoshidaComplexScheme.a 1 = 1 - 2 * yoshidaComplexB2 := by
    rw [yoshidaComplexScheme_a_def]; rfl
  have ha2_eq : yoshidaComplexScheme.a 2 = 4 * yoshidaComplexB2 - 1 := by
    rw [yoshidaComplexScheme_a_def]; rfl
  have ha1 : 0 < (yoshidaComplexScheme.a 1).re := by
    rw [ha1_eq]
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      yoshidaComplexB2_re]
    linarith
  have ha2 : 0 < (yoshidaComplexScheme.a 2).re := by
    rw [ha2_eq]
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      yoshidaComplexB2_re]
    linarith
  refine ⟨ha0, ha13, ha1, ha2, ?_⟩
  intro j
  fin_cases j
  · exact le_of_eq ha0.symm
  · exact le_of_lt ha1
  · exact le_of_lt ha2
  · exact le_of_lt (ha13 ▸ ha1)

end Papers.arxiv_2310_08969
