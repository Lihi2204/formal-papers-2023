module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Bunder, Joseph Tonien, "On the
   linear space of the two-sided generalized Fibonacci sequences", arXiv:2304.02871,
   https://arxiv.org/abs/2304.02871v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.LinearRecurrence.Basic
public import PaperLib.NumberTheory.Diophantine.KGeneralizedFibonacci.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.Equiv.Defs
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Linear Space and Operators of Two-Sided Generalized Fibonacci Sequences

This module formalizes Section 1 (concrete pentanacci benchmark) and Section 2 of Bunder and
Tonien, *On the linear space of the two-sided generalized Fibonacci sequences* (`arXiv:2304.02871`),
under standard Lean axioms.

We define the order-`k` two-sided generalized Fibonacci recurrence
`F n = ∑ i ∈ Finset.Icc 1 k, F (n - i)` for sequences indexed by `ℤ`, construct the `R`-submodule
`fibonacciSpace R k`, prove unique two-sided extension from `k` consecutive initial values
`F 0, ..., F (k - 1)`, establish bridges to `Mathlib`'s `LinearRecurrence.solSpace` and
`PaperLib`'s `Int.kGenSeq` / `Int.kGenFib`, construct the standard basis sequences
`B^{(0)}, ..., B^{(k-1)}` and their sum sequence `S`, and formalize the shift and difference
operators `I, L, R, Δ, ∇` together with all operator and basis identities of Section 2.

## Main declarations

* `Papers.arxiv_2304_02871.IsFibonacciSeq`: predicate for two-sided generalized Fibonacci
  sequences of order `k`.
* `Papers.arxiv_2304_02871.fibonacciSpace`: the `R`-submodule of `ℤ → R` consisting of
  order-`k` Fibonacci sequences.
* `Papers.arxiv_2304_02871.extendInit` / `Papers.arxiv_2304_02871.initEquiv`: unique two-sided
  extension from initial values `Fin k → R` and linear isomorphism `fibonacciSpace R k ≃ₗ[R]
  (Fin k → R)`.
* `Papers.arxiv_2304_02871.fibonacciSpaceSolSpaceEquiv`: linear isomorphism between
  `fibonacciSpace R k` and
  `((LinearRecurrence.kGenFibRecurrence k).map (Int.castRingHom R)).solSpace`.
* `Papers.arxiv_2304_02871.fibonacciBasis` / `Papers.arxiv_2304_02871.rank_fibonacciSpace` /
  `Papers.arxiv_2304_02871.finrank_fibonacciSpace`: standard basis, rank `k`, finite
  dimensionality, and `finrank` of `fibonacciSpace R k`.
* `Papers.arxiv_2304_02871.examplePentanacci`: concrete order-`5` Fibonacci sequence benchmark
  and bridge `examplePentanacci_eq_kGenSeq`.
* `Papers.arxiv_2304_02871.basisElem` / `Papers.arxiv_2304_02871.basisSeq`: standard basis
  elements `B^{(j)}` in `fibonacciSpace R k`, their underlying sequences, and bridges to
  `Int.kGenFib`.
* `Papers.arxiv_2304_02871.fibonacciSeq_eq_sum_basisSeq_mul`: expansion of any order-`k`
  Fibonacci sequence in the standard basis.
* `Papers.arxiv_2304_02871.sumBasisElem` / `Papers.arxiv_2304_02871.sumBasisSeq`: sum `S` of
  all `k` standard basis sequences.
* `Papers.arxiv_2304_02871.idEnd`, `Papers.arxiv_2304_02871.leftShiftEnd`,
  `Papers.arxiv_2304_02871.rightShiftEnd`, `Papers.arxiv_2304_02871.forwardDiffEnd`,
  `Papers.arxiv_2304_02871.backwardDiffEnd`: restricted linear operators on `fibonacciSpace R k`,
  their linear automorphisms, operator identities, and intended-domain non-vacuity witness
  `nonempty_nontrivial_fibonacciSpace`.

## Source correspondence

* Section 1 (, pentanacci example): `IsFibonacciSeq`, `examplePentanacci`,
  `isFibonacciSeq_examplePentanacci`, `examplePentanacci_values`, `examplePentanacci_eq_kGenSeq`.
* Section 2, Definition 1: `IsFibonacciSeq`,
  `fibonacciSpace`, `isSolution_kGenFibRecurrence_map_iff`, `fibonacciSpaceSolSpaceEquiv`,
  `initEquiv`, `extendInit_int_eq_kGenSeq`, `fibonacciBasis`, `rank_fibonacciSpace`,
  `finrank_fibonacciSpace`.
* Section 2, Definition 2: `basisElem`, `basisSeq`, `basisSeq_last_eq_kGenFib`,
  `basisSeq_zero_eq_kGenFib`, `basisSeq_eq_sum_kGenFib`.
* Section 2, Theorem 1: `fibonacciSeq_eq_sum_basisSeq_mul`,
  `fibonacciSpace_eq_sum_smul_basisElem`.
* Section 2.1, Theorem 2: `bijective_idEnd`, `bijective_leftShiftEnd`,
  `bijective_rightShiftEnd`, `bijective_forwardDiffEnd`, `bijective_backwardDiffEnd`,
  `leftShiftEnd_pow_eq_sum`, `rightShiftEnd_eq_leftShiftEnd_inv`, `rightShiftEnd_eq_sub_sum`,
  `rightShiftEnd_pow_eq_id_sub_sum`, `leftShiftEnd_eq_rightShiftEnd_inv`,
  `leftShiftEnd_eq_sum_rightShiftEnd`, `leftShiftEnd_pow_succ`, `rightShiftEnd_pow_succ`,
  `forwardDiffEnd_mul_weighted_sum`, `backwardDiffEnd_mul_weighted_sum`,
  `sum_choose_mul_forwardDiffEnd_pow`, `add_sum_choose_backwardDiffEnd_pow`,
  `nonempty_nontrivial_fibonacciSpace`.
* Section 2.1, Theorem 3: `basisElem_sub_pred_eq_rightShiftEnd_pow`,
  `basisElem_eq_sum_rightShiftEnd_pow`, `basisElem_zero_eq_rightShiftEnd_last`,
  `basisElem_last_eq_leftShiftEnd_zero`, `basisElem_eq_sum_rightShiftEnd_succ_last`,
  `sumBasisElem_eq_weighted_sum_basisElem_zero`, `sumBasisElem_eq_initEquiv_symm_const_one`,
  `backwardDiffEnd_sumBasisElem`, `idEnd_sub_rightShiftEnd_pow_sumBasisElem`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_02871

/-! ### Order-`k` two-sided Fibonacci sequences and submodule structure -/

section Recurrence

/-- A two-sided sequence `F : ℤ → R` is a generalized Fibonacci sequence of order `k` if
`F n = ∑ i ∈ Finset.Icc 1 k, F (n - i)` holds for every integer index `n`. -/
def IsFibonacciSeq (k : ℕ) {R : Type*} [AddCommMonoid R] (F : ℤ → R) : Prop :=
  ∀ n : ℤ, F n = ∑ i ∈ Finset.Icc 1 k, F (n - (i : ℤ))

theorem isFibonacciSeq_def (k : ℕ) {R : Type*} [AddCommMonoid R] (F : ℤ → R) :
    IsFibonacciSeq k F = ∀ n : ℤ, F n = ∑ i ∈ Finset.Icc 1 k, F (n - (i : ℤ)) := by rfl

@[simp, grind =]
theorem isFibonacciSeq_iff {k : ℕ} {R : Type*} [AddCommMonoid R] {F : ℤ → R} :
    IsFibonacciSeq k F ↔ ∀ n : ℤ, F n = ∑ i ∈ Finset.Icc 1 k, F (n - (i : ℤ)) := by rfl

namespace IsFibonacciSeq

theorem apply {k : ℕ} {R : Type*} [AddCommMonoid R] {F : ℤ → R}
    (hF : IsFibonacciSeq k F) (n : ℤ) : F n = ∑ i ∈ Finset.Icc 1 k, F (n - (i : ℤ)) := hF n

theorem zero {k : ℕ} {R : Type*} [AddCommMonoid R] : IsFibonacciSeq k (0 : ℤ → R) :=
  fun _ ↦ by simp

theorem add {k : ℕ} {R : Type*} [AddCommMonoid R] {F G : ℤ → R}
    (hF : IsFibonacciSeq k F) (hG : IsFibonacciSeq k G) : IsFibonacciSeq k (F + G) :=
  fun n ↦ by simp only [Pi.add_apply, Finset.sum_add_distrib]; rw [hF.apply n, hG.apply n]

theorem neg {k : ℕ} {R : Type*} [AddCommGroup R] {F : ℤ → R}
    (hF : IsFibonacciSeq k F) : IsFibonacciSeq k (-F) :=
  fun n ↦ by simp only [Pi.neg_apply, Finset.sum_neg_distrib]; rw [hF.apply n]

theorem sub {k : ℕ} {R : Type*} [AddCommGroup R] {F G : ℤ → R}
    (hF : IsFibonacciSeq k F) (hG : IsFibonacciSeq k G) : IsFibonacciSeq k (F - G) :=
  fun n ↦ by simp only [Pi.sub_apply, Finset.sum_sub_distrib]; rw [hF.apply n, hG.apply n]

theorem smul {k : ℕ} {M R : Type*} [AddCommMonoid R] [DistribSMul M R] (c : M) {F : ℤ → R}
    (hF : IsFibonacciSeq k F) : IsFibonacciSeq k (c • F) :=
  fun n ↦ by simp only [Pi.smul_apply, ← Finset.smul_sum]; rw [hF.apply n]

theorem map {k : ℕ} {R S F : Type*} [AddCommMonoid R] [AddCommMonoid S]
    [FunLike F R S] [AddMonoidHomClass F R S] (f : F) {X : ℤ → R}
    (hX : IsFibonacciSeq k X) : IsFibonacciSeq k (f ∘ X) :=
  fun n ↦ by simp only [Function.comp_apply, ← map_sum]; exact congr_arg f (hX.apply n)

theorem shift {k : ℕ} {R : Type*} [AddCommMonoid R] {F : ℤ → R}
    (hF : IsFibonacciSeq k F) (d : ℤ) : IsFibonacciSeq k (fun n ↦ F (n + d)) := fun n ↦ by
  dsimp only; rw [hF.apply (n + d)]; exact Finset.sum_congr rfl fun _ _ ↦ congr_arg F (by ring)

end IsFibonacciSeq

/-- The `R`-submodule of two-sided sequences `ℤ → R` satisfying the order-`k` Fibonacci
recurrence. -/
def fibonacciSpace (R : Type*) [Semiring R] (k : ℕ) : Submodule R (ℤ → R) where
  carrier := {F | IsFibonacciSeq k F}
  zero_mem' := IsFibonacciSeq.zero
  add_mem' hF hG := hF.add hG
  smul_mem' c _ hF := hF.smul c

@[simp, grind =]
theorem mem_fibonacciSpace_iff {R : Type*} [Semiring R] {k : ℕ} {F : ℤ → R} :
    F ∈ fibonacciSpace R k ↔ IsFibonacciSeq k F := by rfl

end Recurrence

/-! ### Unique two-sided extension, standard basis, and basis expansion -/

section ExtensionAndBasis

private lemma sum_Icc_one_split {M : Type*} [AddCommMonoid M] {k : ℕ} (hk : 1 ≤ k) (f : ℕ → M) :
    ∑ i ∈ Finset.Icc 1 k, f i = (∑ i ∈ Finset.Icc 1 (k - 1), f i) + f k := by
  cases k with | zero => omega | succ m =>
    simpa using Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le m)) f

private def stepFwd {R : Type*} [Ring R] (m : ℕ) (w : Fin (m + 1) → R) : Fin (m + 1) → R :=
  Fin.snoc (fun i : Fin m ↦ w i.succ) (∑ r : Fin (m + 1), w r)

private def stepBwd {R : Type*} [Ring R] (m : ℕ) (w : Fin (m + 1) → R) : Fin (m + 1) → R :=
  Fin.cons (w (Fin.last m) - ∑ r : Fin m, w r.castSucc) (fun i : Fin m ↦ w i.castSucc)

private def stepPerm {R : Type*} [Ring R] (m : ℕ) : Equiv.Perm (Fin (m + 1) → R) where
  toFun := stepFwd m; invFun := stepBwd m
  left_inv w := by
    ext j; refine Fin.cases ?_ (fun r ↦ by simp [stepBwd, stepFwd]) j
    simp [stepBwd, stepFwd, Fin.sum_univ_succ]
  right_inv w := by
    ext j; refine Fin.lastCases ?_ (fun r ↦ by simp [stepFwd, stepBwd]) j
    simp [stepFwd, stepBwd, Fin.sum_univ_succ]

private lemma stepPerm_zpow_succ {R : Type*} [Ring R] (m : ℕ) (init : Fin (m + 1) → R) (n : ℤ) :
    ((stepPerm m ^ (n + 1)) init) = stepFwd m ((stepPerm m ^ n) init) := by
  rw [add_comm n 1, zpow_add, zpow_one]; rfl

private lemma stepPerm_zpow_coord {R : Type*} [Ring R] (m : ℕ) (init : Fin (m + 1) → R) :
    ∀ (j : ℕ) (hj : j < m + 1) (n : ℤ),
      ((stepPerm m ^ n) init) ⟨j, hj⟩ = ((stepPerm m ^ (n + (j : ℤ))) init) 0
  | 0, _, n => by simp
  | j + 1, hj, n => by
    have hj' : j < m := Nat.lt_of_succ_lt_succ hj
    have hstep : ((stepPerm m ^ (n + 1)) init) ⟨j, Nat.lt_succ_of_lt hj'⟩ =
        ((stepPerm m ^ n) init) ⟨j + 1, hj⟩ := by
      rw [stepPerm_zpow_succ]
      have hcast : (⟨j, Nat.lt_succ_of_lt hj'⟩ : Fin (m + 1)) = (⟨j, hj'⟩ : Fin m).castSucc := rfl
      rw [hcast, stepFwd, Fin.snoc_castSucc]; rfl
    rw [← hstep, stepPerm_zpow_coord m init j (Nat.lt_succ_of_lt hj') (n + 1)]
    exact congr_arg (fun t : ℤ ↦ ((stepPerm m ^ t) init) 0) (by push_cast; ring)

/-- Extends an initial tuple `init : Fin k → R` uniquely to a two-sided order-`k` Fibonacci
sequence `ℤ → R`. -/
def extendInit {R : Type*} [Ring R] : (k : ℕ) → (Fin k → R) → ℤ → R
  | 0, _, _ => 0
  | m + 1, init, n => ((stepPerm m ^ n) init) 0

/-- The two-sided extension `extendInit k init` satisfies the order-`k` Fibonacci recurrence. -/
theorem isFibonacciSeq_extendInit {R : Type*} [Ring R] (k : ℕ) (init : Fin k → R) :
    IsFibonacciSeq k (extendInit k init) := by
  cases k with
  | zero => intro n; simp [extendInit]
  | succ m =>
    intro n; simp only [extendInit]
    set n' : ℤ := n - ((m : ℤ) + 1)
    have hlast : ((stepPerm m ^ n) init) 0 = ((stepPerm m ^ (n' + 1)) init) (Fin.last m) := by
      rw [Fin.last, stepPerm_zpow_coord m init m (Nat.lt_succ_self m) (n' + 1),
        show n' + 1 + (m : ℤ) = n by dsimp [n']; ring]
    rw [hlast, stepPerm_zpow_succ]; simp only [stepFwd, Fin.snoc_last]
    simp_rw [fun r : Fin (m + 1) ↦ stepPerm_zpow_coord m init r.1 r.2 n']; symm
    refine Finset.sum_bij (fun i hi ↦ ⟨m + 1 - i, by rw [Finset.mem_Icc] at hi; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ hi₁ _ hi₂ heq ↦ by
        rw [Finset.mem_Icc] at hi₁ hi₂; have h := congr_arg Fin.val heq; dsimp at h; omega)
      (fun r _ ↦ ⟨m + 1 - r.1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Fin.ext (by dsimp; omega)⟩)
      fun i hi ↦ by
        rw [Finset.mem_Icc] at hi
        exact congr_arg (fun t : ℤ ↦ ((stepPerm m ^ t) init) 0) (by dsimp [n']; omega)

@[simp, grind =]
theorem extendInit_natCast_of_lt {R : Type*} [Ring R] {k : ℕ} (init : Fin k → R) {n : ℕ}
    (hn : n < k) : extendInit k init (n : ℤ) = init ⟨n, hn⟩ := by
  cases k with
  | zero => exact absurd hn (Nat.not_lt_zero n)
  | succ m => simpa [extendInit] using (stepPerm_zpow_coord m init n hn 0).symm

private lemma eq_zero_of_isFibonacciSeq_pos {R : Type*} [Ring R] {k : ℕ} (hk : 0 < k)
    {H : ℤ → R} (hH : IsFibonacciSeq k H) (hinit : ∀ j : ℕ, j < k → H (j : ℤ) = 0) :
    ∀ n : ℤ, H n = 0 := by
  have hfwd : ∀ m j : ℕ, j < k → H ((m : ℤ) + (j : ℤ)) = 0 := by
    intro m; induction m with
    | zero => intro j hj; simpa using hinit j hj
    | succ m ih =>
      intro j hj; by_cases hjk : j + 1 < k
      · rw [show ((m + 1 : ℕ) : ℤ) + (j : ℤ) = (m : ℤ) + ((j + 1 : ℕ) : ℤ) by push_cast; ring]
        exact ih (j + 1) hjk
      · rw [show ((m + 1 : ℕ) : ℤ) + (j : ℤ) = (m : ℤ) + (k : ℤ) by omega,
          hH.apply ((m : ℤ) + (k : ℤ))]
        refine Finset.sum_eq_zero fun i hi ↦ ?_; rw [Finset.mem_Icc] at hi
        rw [show (m : ℤ) + (k : ℤ) - (i : ℤ) = (m : ℤ) + ((k - i : ℕ) : ℤ) by omega]
        exact ih (k - i) (by omega)
  have hbwd : ∀ m j : ℕ, j < k → H (-(m : ℤ) + (j : ℤ)) = 0 := by
    intro m; induction m with
    | zero => intro j hj; simpa using hinit j hj
    | succ m ih =>
      intro j hj; rcases eq_or_ne j 0 with rfl | hj0
      · have htop : H (-((m + 1 : ℕ) : ℤ) + (k : ℤ)) = 0 := by
          rw [show -((m + 1 : ℕ) : ℤ) + (k : ℤ) = -(m : ℤ) + ((k - 1 : ℕ) : ℤ) by omega]
          exact ih (k - 1) (by omega)
        rw [hH.apply (-((m + 1 : ℕ) : ℤ) + (k : ℤ)), sum_Icc_one_split hk] at htop
        have hrest : ∑ i ∈ Finset.Icc 1 (k - 1),
            H (-((m + 1 : ℕ) : ℤ) + (k : ℤ) - (i : ℤ)) = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            rw [Finset.mem_Icc] at hi
            rw [show -((m + 1 : ℕ) : ℤ) + (k : ℤ) - (i : ℤ) =
                -(m : ℤ) + ((k - 1 - i : ℕ) : ℤ) by omega]
            exact ih (k - 1 - i) (by omega)
        rw [hrest, zero_add, add_sub_cancel_right] at htop; simpa using htop
      · rw [show -((m + 1 : ℕ) : ℤ) + (j : ℤ) = -(m : ℤ) + ((j - 1 : ℕ) : ℤ) by omega]
        exact ih (j - 1) (by omega)
  intro n; by_cases hn : 0 ≤ n
  · lift n to ℕ using hn; simpa using hfwd n 0 hk
  · push Not at hn; lift -n to ℕ using (by omega : 0 ≤ -n) with m hm
    rw [show n = -(m : ℤ) by omega]; simpa using hbwd m 0 hk

/-- Two order-`k` Fibonacci sequences over a ring `R` that agree on `0, 1, ..., k - 1` are equal
everywhere on `ℤ`. -/
theorem eq_of_isFibonacciSeq_of_eq_init {R : Type*} [Ring R] {k : ℕ} {F G : ℤ → R}
    (hF : IsFibonacciSeq k F) (hG : IsFibonacciSeq k G)
    (hinit : ∀ j : ℕ, j < k → F (j : ℤ) = G (j : ℤ)) : F = G := by
  ext n; rw [← sub_eq_zero]; change (F - G) n = 0
  cases k with
  | zero => simpa using (hF.sub hG).apply n
  | succ m =>
    exact eq_zero_of_isFibonacciSeq_pos (Nat.succ_pos m) (hF.sub hG)
      (fun j hj ↦ sub_eq_zero.mpr (hinit j hj)) n

/-- Extensionality for elements of `fibonacciSpace R k` via their `k` initial values. -/
theorem ext_fibonacciSpace {R : Type*} [Ring R] {k : ℕ} {F G : fibonacciSpace R k}
    (h : ∀ j : ℕ, j < k → F.1 (j : ℤ) = G.1 (j : ℤ)) : F = G :=
  Subtype.ext (eq_of_isFibonacciSeq_of_eq_init F.2 G.2 h)

/-- The `R`-linear isomorphism sending an order-`k` Fibonacci sequence to its tuple of `k`
initial values `(F 0, ..., F (k - 1))`. -/
def initEquiv (R : Type*) [Ring R] (k : ℕ) : fibonacciSpace R k ≃ₗ[R] (Fin k → R) where
  toFun F j := F.1 (j : ℤ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun init := ⟨extendInit k init, isFibonacciSeq_extendInit k init⟩
  left_inv F := ext_fibonacciSpace fun j hj ↦
    extendInit_natCast_of_lt (fun i : Fin k ↦ F.1 (i : ℤ)) (n := j) hj
  right_inv init := funext fun j ↦ extendInit_natCast_of_lt init j.2

@[simp, grind =]
theorem initEquiv_apply {R : Type*} [Ring R] {k : ℕ} (F : fibonacciSpace R k) (j : Fin k) :
    initEquiv R k F j = F.1 (j : ℤ) := by rfl

@[simp, grind =]
theorem coe_initEquiv_symm_apply {R : Type*} [Ring R] {k : ℕ} (init : Fin k → R) :
    ((initEquiv R k).symm init : ℤ → R) = extendInit k init := by rfl

/-- The standard `R`-basis of `fibonacciSpace R k` indexed by `Fin k`, corresponding to unit
initial value vectors. -/
noncomputable def fibonacciBasis (R : Type*) [Ring R] (k : ℕ) :
    Module.Basis (Fin k) R (fibonacciSpace R k) :=
  (Pi.basisFun R (Fin k)).map (initEquiv R k).symm

/-- Over a ring satisfying the strong rank condition, the module of order-`k` Fibonacci sequences
has rank `k`. -/
theorem rank_fibonacciSpace (R : Type*) [Ring R] [StrongRankCondition R] (k : ℕ) :
    Module.rank R (fibonacciSpace R k) = k := by
  rw [(initEquiv R k).rank_eq, rank_fin_fun]

/-- The real vector space of order-`k` two-sided Fibonacci sequences has dimension `k`. -/
theorem rank_fibonacciSpace_real (k : ℕ) : Module.rank ℝ (fibonacciSpace ℝ k) = k :=
  rank_fibonacciSpace ℝ k

/-- The complex vector space of order-`k` two-sided Fibonacci sequences has dimension `k`. -/
theorem rank_fibonacciSpace_complex (k : ℕ) : Module.rank ℂ (fibonacciSpace ℂ k) = k :=
  rank_fibonacciSpace ℂ k

/-- Concrete two-sided pentanacci sequence with initial values `(3, 1, 4, 1, 5)`. -/
def examplePentanacci : ℤ → ℤ := extendInit 5 ![3, 1, 4, 1, 5]

/-- The benchmark sequence `examplePentanacci` satisfies the order-`5` Fibonacci recurrence. -/
theorem isFibonacciSeq_examplePentanacci : IsFibonacciSeq 5 examplePentanacci :=
  isFibonacciSeq_extendInit 5 ![3, 1, 4, 1, 5]

private lemma examplePentanacci_rec (n : ℤ) :
    examplePentanacci n = examplePentanacci (n - 1) + examplePentanacci (n - 2) +
      examplePentanacci (n - 3) + examplePentanacci (n - 4) + examplePentanacci (n - 5) := by
  have h := isFibonacciSeq_examplePentanacci.apply n
  have hIcc : (Finset.Icc 1 5 : Finset ℕ) = {1, 2, 3, 4, 5} := by decide
  rw [hIcc] at h; simpa [add_assoc] using h

/-- Verification of all explicit values of `examplePentanacci` on `-4, ..., 6`. -/
theorem examplePentanacci_values :
    examplePentanacci (-4) = -2 ∧ examplePentanacci (-3) = 7 ∧
    examplePentanacci (-2) = -3 ∧ examplePentanacci (-1) = -4 ∧
    examplePentanacci 0 = 3 ∧ examplePentanacci 1 = 1 ∧ examplePentanacci 2 = 4 ∧
    examplePentanacci 3 = 1 ∧ examplePentanacci 4 = 5 ∧
    examplePentanacci 5 = 14 ∧ examplePentanacci 6 = 25 := by
  have hi (j : Fin 5) : examplePentanacci (j : ℤ) = (![3, 1, 4, 1, 5] : Fin 5 → ℤ) j :=
    extendInit_natCast_of_lt (![3, 1, 4, 1, 5] : Fin 5 → ℤ) j.2
  have h0 : examplePentanacci 0 = 3 := hi 0; have h1 : examplePentanacci 1 = 1 := hi 1
  have h2 : examplePentanacci 2 = 4 := hi 2; have h3 : examplePentanacci 3 = 1 := hi 3
  have h4 : examplePentanacci 4 = 5 := hi 4
  have h5 : examplePentanacci 5 = 14 := by have e := examplePentanacci_rec 5; norm_num at e; omega
  have h6 : examplePentanacci 6 = 25 := by have e := examplePentanacci_rec 6; norm_num at e; omega
  have hm1 : examplePentanacci (-1) = -4 := by
    have e := examplePentanacci_rec 4; norm_num at e; omega
  have hm2 : examplePentanacci (-2) = -3 := by
    have e := examplePentanacci_rec 3; norm_num at e; omega
  have hm3 : examplePentanacci (-3) = 7 := by
    have e := examplePentanacci_rec 2; norm_num at e; omega
  have hm4 : examplePentanacci (-4) = -2 := by
    have e := examplePentanacci_rec 1; norm_num at e; omega
  exact ⟨hm4, hm3, hm2, hm1, h0, h1, h2, h3, h4, h5, h6⟩

/-- The `j`-th standard basis element `B^{(j)}` of `fibonacciSpace R k`, determined by initial
values `1` at `j` and `0` at all `n ≠ j` with `0 ≤ n < k` (and `0` if `j ≥ k`). -/
def basisElem (R : Type*) [Ring R] (k j : ℕ) : fibonacciSpace R k :=
  if hj : j < k then (initEquiv R k).symm (Pi.single ⟨j, hj⟩ 1) else 0

/-- The underlying two-sided sequence `ℤ → R` of the `j`-th standard basis element `B^{(j)}`. -/
def basisSeq (R : Type*) [Ring R] (k j : ℕ) : ℤ → R := (basisElem R k j : ℤ → R)

theorem basisSeq_def (R : Type*) [Ring R] (k j : ℕ) :
    basisSeq R k j = (basisElem R k j : ℤ → R) := by rfl

@[simp, grind =]
theorem coe_basisElem {R : Type*} [Ring R] {k j : ℕ} :
    (basisElem R k j : ℤ → R) = basisSeq R k j := by rfl

/-- Every standard basis sequence `basisSeq R k j` is an order-`k` Fibonacci sequence. -/
theorem isFibonacciSeq_basisSeq {R : Type*} [Ring R] {k j : ℕ} :
    IsFibonacciSeq k (basisSeq R k j) := (basisElem R k j).2

theorem basisSeq_natCast_of_lt {R : Type*} [Ring R] {k j n : ℕ} (hn : n < k) :
    basisSeq R k j (n : ℤ) = if n = j then 1 else 0 := by
  rw [basisSeq_def, basisElem]; split_ifs with hj hnj
  · subst hnj; rw [coe_initEquiv_symm_apply, extendInit_natCast_of_lt _ hj, Pi.single_eq_same]
  · rw [coe_initEquiv_symm_apply, extendInit_natCast_of_lt _ hn,
      Pi.single_eq_of_ne fun (h : (⟨n, hn⟩ : Fin k) = ⟨j, hj⟩) ↦ hnj (congr_arg Fin.val h)]
  · omega
  · rfl

theorem basisSeq_of_lt_int {R : Type*} [Ring R] {k j : ℕ} (hj : j < k) {n : ℤ}
    (hn0 : 0 ≤ n) (hnk : n < (k : ℤ)) :
    basisSeq R k j n = if n = (j : ℤ) then 1 else 0 := by
  lift n to ℕ using hn0; have hn : n < k := by exact_mod_cast hnk
  rw [basisSeq_def, basisElem, dite_eq_left_of_eq_true (eq_true hj), coe_initEquiv_symm_apply,
    extendInit_natCast_of_lt _ hn]
  rcases eq_or_ne n j with rfl | hnj
  · simp
  · rw [Pi.single_eq_of_ne fun (h : (⟨n, hn⟩ : Fin k) = ⟨j, hj⟩) ↦ hnj (congr_arg Fin.val h)]
    simp [Nat.cast_inj, hnj]

@[simp]
theorem basisSeq_self {R : Type*} [Ring R] {k j : ℕ} (hj : j < k) :
    basisSeq R k j (j : ℤ) = 1 := by simp [basisSeq_natCast_of_lt hj]

theorem basisSeq_of_lt_ne {R : Type*} [Ring R] {k n j : ℕ} (hn : n < k) (hne : n ≠ j) :
    basisSeq R k j (n : ℤ) = 0 := by simp [basisSeq_natCast_of_lt hn, hne]

@[simp]
theorem fibonacciBasis_apply {R : Type*} [Ring R] {k : ℕ} (j : Fin k) :
    fibonacciBasis R k j = basisElem R k j.1 := by simp [fibonacciBasis, basisElem, j.2]

/-- Ring homomorphisms preserve the standard basis sequences `basisSeq`. -/
theorem map_basisSeq {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (k j : ℕ) (n : ℤ) :
    f (basisSeq R k j n) = basisSeq S k j n := by
  refine congr_fun (eq_of_isFibonacciSeq_of_eq_init (isFibonacciSeq_basisSeq.map f)
    isFibonacciSeq_basisSeq fun m hm ↦ ?_) n
  simp only [Function.comp_apply, basisSeq_natCast_of_lt hm]; split_ifs <;> simp

@[simp]
theorem intCast_basisSeq (R : Type*) [Ring R] (k j : ℕ) (n : ℤ) :
    (basisSeq ℤ k j n : R) = basisSeq R k j n := map_basisSeq (Int.castRingHom R) k j n

/-- Expansion of any element `F : fibonacciSpace R k` as an `R`-linear combination of the
standard basis elements `basisElem R k j`. -/
theorem fibonacciSpace_eq_sum_smul_basisElem {R : Type*} [Ring R] {k : ℕ}
    (F : fibonacciSpace R k) :
    F = ∑ j ∈ Finset.range k, F.1 (j : ℤ) • basisElem R k j := by
  refine ext_fibonacciSpace fun n hn ↦ ?_; rw [Submodule.coe_sum, Finset.sum_apply]
  have hterm : ∀ j ∈ Finset.range k,
      ((F.1 (j : ℤ) • basisElem R k j : fibonacciSpace R k) : ℤ → R) (n : ℤ) =
        if n = j then F.1 (j : ℤ) else 0 := fun _ _ ↦ by simp [basisSeq_natCast_of_lt hn]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]; simp [Finset.mem_range.mpr hn]

/-- Pointwise basis expansion of an order-`k` Fibonacci sequence over a commutative ring for
arbitrary `k : ℕ`. -/
theorem fibonacciSeq_eq_sum_basisSeq_mul_of_nat {R : Type*} [CommRing R] {k : ℕ} {F : ℤ → R}
    (hF : IsFibonacciSeq k F) (n : ℤ) :
    F n = ∑ j ∈ Finset.range k, basisSeq R k j n * F (j : ℤ) := by
  have hX := congr_arg (fun Y : fibonacciSpace R k ↦ Y.1 n)
    (fibonacciSpace_eq_sum_smul_basisElem ⟨F, hF⟩)
  dsimp only at hX; rw [hX, Submodule.coe_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm (F (j : ℤ)) (basisSeq R k j n)

/-- Every order-`k` Fibonacci sequence (`2 ≤ k`) over a commutative ring is determined by its
initial values via `F n = ∑ j ∈ Finset.range k, basisSeq R k j n * F j`. -/
theorem fibonacciSeq_eq_sum_basisSeq_mul {R : Type*} [CommRing R] {k : ℕ} (hk : 2 ≤ k)
    {F : ℤ → R} (hF : IsFibonacciSeq k F) (n : ℤ) :
    F n = ∑ j ∈ Finset.range k, basisSeq R k j n * F (j : ℤ) := by
  have hsum : IsFibonacciSeq k (fun m ↦ ∑ j ∈ Finset.range k, basisSeq R k j m * F (j : ℤ)) :=
    fun m ↦ by
      calc ∑ j ∈ Finset.range k, basisSeq R k j m * F (j : ℤ)
          = ∑ j ∈ Finset.range k, ∑ i ∈ Finset.Icc 1 k, basisSeq R k j (m - (i : ℤ)) * F (j : ℤ) :=
              Finset.sum_congr rfl fun _ _ ↦ by
                rw [← Finset.sum_mul, ← isFibonacciSeq_basisSeq.apply m]
        _ = ∑ i ∈ Finset.Icc 1 k, ∑ j ∈ Finset.range k, basisSeq R k j (m - (i : ℤ)) * F (j : ℤ) :=
              Finset.sum_comm
  exact sub_eq_zero.mp (eq_zero_of_isFibonacciSeq_pos (Nat.zero_lt_of_lt hk) (hF.sub hsum)
    (fun m hm ↦ by simp [basisSeq_natCast_of_lt hm, Finset.mem_range.mpr hm]) n)

/-- The sum `S = ∑ j ∈ Finset.range k, B^{(j)}` of all `k` standard basis elements in
`fibonacciSpace R k`. -/
def sumBasisElem (R : Type*) [Ring R] (k : ℕ) : fibonacciSpace R k :=
  ∑ j ∈ Finset.range k, basisElem R k j

/-- The underlying two-sided sequence `S` of `sumBasisElem R k`. -/
def sumBasisSeq (R : Type*) [Ring R] (k : ℕ) : ℤ → R := (sumBasisElem R k : ℤ → R)

theorem sumBasisElem_def (R : Type*) [Ring R] (k : ℕ) :
    sumBasisElem R k = ∑ j ∈ Finset.range k, basisElem R k j := by rfl

theorem sumBasisSeq_def (R : Type*) [Ring R] (k : ℕ) :
    sumBasisSeq R k = (sumBasisElem R k : ℤ → R) := by rfl

@[simp, grind =]
theorem coe_sumBasisElem {R : Type*} [Ring R] {k : ℕ} :
    (sumBasisElem R k : ℤ → R) = sumBasisSeq R k := by rfl

theorem sumBasisSeq_apply {R : Type*} [Ring R] {k : ℕ} (n : ℤ) :
    sumBasisSeq R k n = ∑ j ∈ Finset.range k, basisSeq R k j n := by
  rw [sumBasisSeq_def, sumBasisElem_def, Submodule.coe_sum, Finset.sum_apply]; rfl

/-- The sum sequence `sumBasisSeq R k` satisfies the order-`k` Fibonacci recurrence. -/
theorem isFibonacciSeq_sumBasisSeq {R : Type*} [Ring R] {k : ℕ} :
    IsFibonacciSeq k (sumBasisSeq R k) := (sumBasisElem R k).2

theorem sumBasisSeq_natCast_of_lt {R : Type*} [Ring R] {k n : ℕ} (hn : n < k) :
    sumBasisSeq R k (n : ℤ) = 1 := by
  rw [sumBasisSeq_apply]; simp [basisSeq_natCast_of_lt hn, Finset.mem_range.mpr hn]

theorem sumBasisSeq_of_lt_int {R : Type*} [Ring R] {k : ℕ} {n : ℤ}
    (hn0 : 0 ≤ n) (hnk : n < (k : ℤ)) : sumBasisSeq R k n = 1 := by
  lift n to ℕ using hn0; exact sumBasisSeq_natCast_of_lt (by exact_mod_cast hnk)

theorem sumBasisSeq_self {R : Type*} [Ring R] {k : ℕ} (hk : 2 ≤ k) :
    sumBasisSeq R k (k : ℤ) = (k : R) := by
  rcases k with _ | _ | m
  · omega
  · omega
  rw [isFibonacciSeq_sumBasisSeq.apply ((m + 2 : ℕ) : ℤ)]
  have hconst : ∀ i ∈ Finset.Icc 1 (m + 2), sumBasisSeq R (m + 2) (((m + 2 : ℕ) : ℤ) - i) = 1 :=
    fun i hi ↦ by rw [Finset.mem_Icc] at hi; exact sumBasisSeq_of_lt_int (by omega) (by omega)
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_one]

/-- Ring homomorphisms preserve the sum sequence `sumBasisSeq`. -/
theorem map_sumBasisSeq {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (k : ℕ) (n : ℤ) :
    f (sumBasisSeq R k n) = sumBasisSeq S k n := by simp [sumBasisSeq_apply, map_basisSeq]

@[simp]
theorem intCast_sumBasisSeq (R : Type*) [Ring R] (k : ℕ) (n : ℤ) :
    (sumBasisSeq ℤ k n : R) = sumBasisSeq R k n :=
  map_sumBasisSeq (Int.castRingHom R) k n

end ExtensionAndBasis

/-! ### Ambient and restricted linear operators and operator identities -/

section Operators

/-- The ambient identity operator `I` on two-sided sequences `ℤ → R`. -/
def idOp (R : Type*) [Ring R] : Module.End R (ℤ → R) := LinearMap.id

/-- The ambient left-shift operator `L` on two-sided sequences `ℤ → R`. -/
def leftShiftOp (R : Type*) [Ring R] : Module.End R (ℤ → R) where
  toFun X n := X (n + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The ambient right-shift operator `R` on two-sided sequences `ℤ → R`. -/
def rightShiftOp (R : Type*) [Ring R] : Module.End R (ℤ → R) where
  toFun X n := X (n - 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The ambient forward-difference operator `Δ = L - I` on two-sided sequences `ℤ → R`. -/
def forwardDiffOp (R : Type*) [Ring R] : Module.End R (ℤ → R) := leftShiftOp R - idOp R

/-- The ambient backward-difference operator `∇ = I - R` on two-sided sequences `ℤ → R`. -/
def backwardDiffOp (R : Type*) [Ring R] : Module.End R (ℤ → R) := idOp R - rightShiftOp R

@[simp, grind =]
theorem idOp_apply {R : Type*} [Ring R] (X : ℤ → R) (n : ℤ) : idOp R X n = X n := by rfl

@[simp, grind =]
theorem leftShiftOp_apply {R : Type*} [Ring R] (X : ℤ → R) (n : ℤ) :
    leftShiftOp R X n = X (n + 1) := by rfl

@[simp, grind =]
theorem rightShiftOp_apply {R : Type*} [Ring R] (X : ℤ → R) (n : ℤ) :
    rightShiftOp R X n = X (n - 1) := by rfl

@[simp, grind =]
theorem forwardDiffOp_apply {R : Type*} [Ring R] (X : ℤ → R) (n : ℤ) :
    forwardDiffOp R X n = X (n + 1) - X n := by rfl

@[simp, grind =]
theorem backwardDiffOp_apply {R : Type*} [Ring R] (X : ℤ → R) (n : ℤ) :
    backwardDiffOp R X n = X n - X (n - 1) := by rfl

theorem idOp_eq_one (R : Type*) [Ring R] : idOp R = 1 := by rfl

theorem leftShiftOp_mul_rightShiftOp (R : Type*) [Ring R] :
    leftShiftOp R * rightShiftOp R = 1 := by ext X n; simp

theorem rightShiftOp_mul_leftShiftOp (R : Type*) [Ring R] :
    rightShiftOp R * leftShiftOp R = 1 := by ext X n; simp

theorem forwardDiffOp_eq_sub (R : Type*) [Ring R] :
    forwardDiffOp R = leftShiftOp R - 1 := by rfl

theorem backwardDiffOp_eq_sub (R : Type*) [Ring R] :
    backwardDiffOp R = 1 - rightShiftOp R := by rfl

theorem leftShiftOp_mul_backwardDiffOp (R : Type*) [Ring R] :
    leftShiftOp R * backwardDiffOp R = forwardDiffOp R := by ext X n; simp

theorem rightShiftOp_mul_forwardDiffOp (R : Type*) [Ring R] :
    rightShiftOp R * forwardDiffOp R = backwardDiffOp R := by ext X n; simp

/-- The restricted identity endomorphism `I` on `fibonacciSpace R k`. -/
def idEnd (R : Type*) [Ring R] (k : ℕ) : Module.End R (fibonacciSpace R k) := LinearMap.id

/-- The restricted left-shift endomorphism `L` on `fibonacciSpace R k`. -/
def leftShiftEnd (R : Type*) [Ring R] (k : ℕ) : Module.End R (fibonacciSpace R k) where
  toFun X := ⟨leftShiftOp R X.1, X.2.shift 1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The restricted right-shift endomorphism `R` on `fibonacciSpace R k`. -/
def rightShiftEnd (R : Type*) [Ring R] (k : ℕ) : Module.End R (fibonacciSpace R k) where
  toFun X := ⟨rightShiftOp R X.1, by simpa [sub_eq_add_neg] using X.2.shift (-1)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The restricted forward-difference endomorphism `Δ = L - I` on `fibonacciSpace R k`. -/
def forwardDiffEnd (R : Type*) [Ring R] (k : ℕ) : Module.End R (fibonacciSpace R k) :=
  leftShiftEnd R k - idEnd R k

/-- The restricted backward-difference endomorphism `∇ = I - R` on `fibonacciSpace R k`. -/
def backwardDiffEnd (R : Type*) [Ring R] (k : ℕ) : Module.End R (fibonacciSpace R k) :=
  idEnd R k - rightShiftEnd R k

@[simp, grind =]
theorem coe_idEnd_apply {R : Type*} [Ring R] {k : ℕ} (X : fibonacciSpace R k) (n : ℤ) :
    (idEnd R k X : ℤ → R) n = X.1 n := by rfl

@[simp, grind =]
theorem coe_leftShiftEnd_apply {R : Type*} [Ring R] {k : ℕ} (X : fibonacciSpace R k) (n : ℤ) :
    (leftShiftEnd R k X : ℤ → R) n = X.1 (n + 1) := by rfl

@[simp, grind =]
theorem coe_rightShiftEnd_apply {R : Type*} [Ring R] {k : ℕ} (X : fibonacciSpace R k) (n : ℤ) :
    (rightShiftEnd R k X : ℤ → R) n = X.1 (n - 1) := by rfl

@[simp, grind =]
theorem coe_forwardDiffEnd_apply {R : Type*} [Ring R] {k : ℕ} (X : fibonacciSpace R k) (n : ℤ) :
    (forwardDiffEnd R k X : ℤ → R) n = X.1 (n + 1) - X.1 n := by rfl

@[simp, grind =]
theorem coe_backwardDiffEnd_apply {R : Type*} [Ring R] {k : ℕ} (X : fibonacciSpace R k) (n : ℤ) :
    (backwardDiffEnd R k X : ℤ → R) n = X.1 n - X.1 (n - 1) := by rfl

theorem idEnd_eq_one (R : Type*) [Ring R] (k : ℕ) : idEnd R k = 1 := by rfl

theorem leftShiftEnd_mul_rightShiftEnd (R : Type*) [Ring R] (k : ℕ) :
    leftShiftEnd R k * rightShiftEnd R k = 1 := by ext X : 1; refine Subtype.ext ?_; ext n; simp

theorem rightShiftEnd_mul_leftShiftEnd (R : Type*) [Ring R] (k : ℕ) :
    rightShiftEnd R k * leftShiftEnd R k = 1 := by ext X : 1; refine Subtype.ext ?_; ext n; simp

theorem forwardDiffEnd_eq_sub (R : Type*) [Ring R] (k : ℕ) :
    forwardDiffEnd R k = leftShiftEnd R k - idEnd R k := by rfl

theorem backwardDiffEnd_eq_sub (R : Type*) [Ring R] (k : ℕ) :
    backwardDiffEnd R k = idEnd R k - rightShiftEnd R k := by rfl

theorem leftShiftEnd_mul_backwardDiffEnd (R : Type*) [Ring R] (k : ℕ) :
    leftShiftEnd R k * backwardDiffEnd R k = forwardDiffEnd R k := by
  rw [backwardDiffEnd_eq_sub, mul_sub, idEnd_eq_one, mul_one, leftShiftEnd_mul_rightShiftEnd,
    forwardDiffEnd_eq_sub, idEnd_eq_one]

theorem rightShiftEnd_mul_forwardDiffEnd (R : Type*) [Ring R] (k : ℕ) :
    rightShiftEnd R k * forwardDiffEnd R k = backwardDiffEnd R k := by
  rw [forwardDiffEnd_eq_sub, mul_sub, rightShiftEnd_mul_leftShiftEnd, idEnd_eq_one, mul_one,
    backwardDiffEnd_eq_sub, idEnd_eq_one]

/-- Pointwise evaluation of iterates of `leftShiftEnd R k`. -/
theorem coe_leftShiftEnd_pow (R : Type*) [Ring R] (k m : ℕ) (X : fibonacciSpace R k) (n : ℤ) :
    ((leftShiftEnd R k ^ m) X : ℤ → R) n = X.1 (n + (m : ℤ)) := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, coe_leftShiftEnd_apply, ih]
    exact congr_arg X.1 (by push_cast; ring)

/-- Pointwise evaluation of iterates of `rightShiftEnd R k`. -/
theorem coe_rightShiftEnd_pow (R : Type*) [Ring R] (k m : ℕ) (X : fibonacciSpace R k) (n : ℤ) :
    ((rightShiftEnd R k ^ m) X : ℤ → R) n = X.1 (n - (m : ℤ)) := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, coe_rightShiftEnd_apply, ih]
    exact congr_arg X.1 (by push_cast; ring)

/-- The identity linear automorphism `I` on `fibonacciSpace R k`. -/
def idEquiv (R : Type*) [Ring R] (k : ℕ) : fibonacciSpace R k ≃ₗ[R] fibonacciSpace R k :=
  LinearEquiv.refl R (fibonacciSpace R k)

/-- The left-shift linear automorphism `L` on `fibonacciSpace R k`, with inverse `R`. -/
def leftShiftEquiv (R : Type*) [Ring R] (k : ℕ) : fibonacciSpace R k ≃ₗ[R] fibonacciSpace R k :=
  LinearEquiv.ofLinearMap (leftShiftEnd R k) (rightShiftEnd R k)
    (leftShiftEnd_mul_rightShiftEnd R k) (rightShiftEnd_mul_leftShiftEnd R k)

/-- The right-shift linear automorphism `R` on `fibonacciSpace R k`, with inverse `L`. -/
def rightShiftEquiv (R : Type*) [Ring R] (k : ℕ) : fibonacciSpace R k ≃ₗ[R] fibonacciSpace R k :=
  (leftShiftEquiv R k).symm

@[simp]
theorem idEquiv_toLinearMap (R : Type*) [Ring R] (k : ℕ) :
    (idEquiv R k).toLinearMap = idEnd R k := by rfl

@[simp]
theorem leftShiftEquiv_toLinearMap (R : Type*) [Ring R] (k : ℕ) :
    (leftShiftEquiv R k).toLinearMap = leftShiftEnd R k := by rfl

@[simp]
theorem rightShiftEquiv_toLinearMap (R : Type*) [Ring R] (k : ℕ) :
    (rightShiftEquiv R k).toLinearMap = rightShiftEnd R k := by rfl

/-- Relation `L^k = I + L + L^2 + ... + L^{k-1}` on `fibonacciSpace R k`. -/
theorem leftShiftEnd_pow_eq_sum {R : Type*} [Ring R] {k : ℕ} (hk : 2 ≤ k) :
    leftShiftEnd R k ^ k = ∑ i ∈ Finset.range k, leftShiftEnd R k ^ i := by
  rcases k with _ | _ | m
  · omega
  · omega
  ext X : 1; refine Subtype.ext ?_; ext n
  rw [coe_leftShiftEnd_pow, LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply]
  simp_rw [coe_leftShiftEnd_pow]
  rw [X.2.apply (n + ((m + 2 : ℕ) : ℤ))]
  refine Finset.sum_bij (fun j _ ↦ m + 2 - j)
    (fun j hj ↦ by rw [Finset.mem_Icc] at hj; exact Finset.mem_range.mpr (by omega))
    (fun _ hj₁ _ hj₂ _ ↦ by rw [Finset.mem_Icc] at hj₁ hj₂; omega)
    (fun i hi ↦ by
      rw [Finset.mem_range] at hi
      exact ⟨m + 2 - i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
    fun j hj ↦ by rw [Finset.mem_Icc] at hj; exact congr_arg X.1 (by rw [Nat.cast_sub hj.2]; ring)

/-- The restricted right-shift operator `R` equals `L⁻¹`. -/
theorem rightShiftEnd_eq_leftShiftEnd_inv (R : Type*) [Ring R] (k : ℕ) :
    rightShiftEnd R k = (leftShiftEquiv R k).symm.toLinearMap := by rfl

/-- Relation `R = L^{k-1} - (I + L + ... + L^{k-2})` on `fibonacciSpace R k`. -/
theorem rightShiftEnd_eq_sub_sum {R : Type*} [Ring R] {k : ℕ} (hk : 2 ≤ k) :
    rightShiftEnd R k =
      leftShiftEnd R k ^ (k - 1) - ∑ i ∈ Finset.range (k - 1), leftShiftEnd R k ^ i := by
  rcases k with _ | _ | m
  · omega
  · omega
  have hpow := leftShiftEnd_pow_eq_sum (R := R) (k := m + 2) (by omega)
  simp only [Nat.add_sub_cancel]
  rw [pow_succ', Finset.sum_range_succ, Finset.sum_range_succ', pow_zero] at hpow
  have hmul := congr_arg (rightShiftEnd R (m + 2) * ·) hpow
  simp only [← mul_assoc, rightShiftEnd_mul_leftShiftEnd, one_mul, mul_add, mul_one,
    Finset.mul_sum] at hmul
  have hcancel (x : ℕ) :
      rightShiftEnd R (m + 2) * leftShiftEnd R (m + 2) ^ (x + 1) = leftShiftEnd R (m + 2) ^ x := by
    rw [pow_succ', ← mul_assoc, rightShiftEnd_mul_leftShiftEnd, one_mul]
  simp_rw [hcancel] at hmul
  have hrearr : leftShiftEnd R (m + 2) ^ (m + 1) =
      (∑ i ∈ Finset.range (m + 1), leftShiftEnd R (m + 2) ^ i) + rightShiftEnd R (m + 2) := by
    rw [Finset.sum_range_succ, hmul]; abel
  rw [hrearr, add_sub_cancel_left]

/-- Relation `R^k = I - (R + R^2 + ... + R^{k-1})` on `fibonacciSpace R k`. -/
theorem rightShiftEnd_pow_eq_id_sub_sum {R : Type*} [Ring R] {k : ℕ} (hk : 2 ≤ k) :
    rightShiftEnd R k ^ k = idEnd R k - ∑ i ∈ Finset.Icc 1 (k - 1), rightShiftEnd R k ^ i := by
  ext X : 1; refine Subtype.ext ?_; ext n
  rw [coe_rightShiftEnd_pow, LinearMap.sub_apply, Submodule.coe_sub, Pi.sub_apply,
    coe_idEnd_apply, LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply]
  simp_rw [coe_rightShiftEnd_pow]
  have hrec := X.2.apply n; rw [sum_Icc_one_split (by omega : 1 ≤ k)] at hrec
  rw [hrec, add_sub_cancel_left]

/-- The restricted left-shift operator `L` equals `R⁻¹`. -/
theorem leftShiftEnd_eq_rightShiftEnd_inv (R : Type*) [Ring R] (k : ℕ) :
    leftShiftEnd R k = (rightShiftEquiv R k).symm.toLinearMap := by rfl

/-- Relation `L = I + R + R^2 + ... + R^{k-1}` on `fibonacciSpace R k`. -/
theorem leftShiftEnd_eq_sum_rightShiftEnd {R : Type*} [Ring R] {k : ℕ} (hk : 2 ≤ k) :
    leftShiftEnd R k = ∑ i ∈ Finset.range k, rightShiftEnd R k ^ i := by
  have hsum1 : ∑ i ∈ Finset.Icc 1 k, rightShiftEnd R k ^ i = idEnd R k := by
    rw [sum_Icc_one_split (by omega : 1 ≤ k), rightShiftEnd_pow_eq_id_sub_sum hk, add_sub_cancel]
  have hmul := congr_arg (leftShiftEnd R k * ·) hsum1
  rw [idEnd_eq_one, mul_one, Finset.mul_sum] at hmul; rw [← hmul]
  refine Finset.sum_bij (fun j _ ↦ j - 1)
    (fun j hj ↦ by rw [Finset.mem_Icc] at hj; exact Finset.mem_range.mpr (by omega))
    (fun _ hj₁ _ hj₂ _ ↦ by rw [Finset.mem_Icc] at hj₁ hj₂; omega)
    (fun i hi ↦ by
      rw [Finset.mem_range] at hi; exact ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
    fun j hj ↦ by
      rw [Finset.mem_Icc] at hj; conv_lhs => rw [← Nat.sub_add_cancel hj.1, pow_succ', ← mul_assoc,
        leftShiftEnd_mul_rightShiftEnd, one_mul]

/-- Relation `L^{k+1} = 2 L^k - I` on `fibonacciSpace R k`. -/
theorem leftShiftEnd_pow_succ {R : Type*} [Ring R] {k : ℕ} (hk : 2 ≤ k) :
    leftShiftEnd R k ^ (k + 1) = 2 • leftShiftEnd R k ^ k - idEnd R k := by
  have h1 := leftShiftEnd_pow_eq_sum (R := R) hk
  have hsum : (1 : Module.End R (fibonacciSpace R k)) + leftShiftEnd R k ^ (k + 1) =
      (∑ i ∈ Finset.range k, leftShiftEnd R k ^ i) + leftShiftEnd R k ^ k := by
    calc (1 : Module.End R (fibonacciSpace R k)) + leftShiftEnd R k ^ (k + 1)
        = leftShiftEnd R k ^ 0 + ∑ i ∈ Finset.range k, leftShiftEnd R k ^ (i + 1) := by
            rw [pow_zero, pow_succ', h1, Finset.mul_sum]
            exact congr_arg _ (Finset.sum_congr rfl fun _ _ ↦ (pow_succ' _ _).symm)
      _ = ∑ i ∈ Finset.range (k + 1), leftShiftEnd R k ^ i := by
            rw [Finset.sum_range_succ', add_comm]
      _ = (∑ i ∈ Finset.range k, leftShiftEnd R k ^ i) + leftShiftEnd R k ^ k :=
            Finset.sum_range_succ _ k
  rw [← h1, two_nsmul] at *; rw [idEnd_eq_one, ← hsum]; abel

/-- Relation `R^{k+1} = 2 R - I` on `fibonacciSpace R k`. -/
theorem rightShiftEnd_pow_succ {R : Type*} [Ring R] {k : ℕ} (hk : 2 ≤ k) :
    rightShiftEnd R k ^ (k + 1) = 2 • rightShiftEnd R k - idEnd R k := by
  have h3 := rightShiftEnd_pow_eq_id_sub_sum (R := R) hk
  have hshift : rightShiftEnd R k * ∑ i ∈ Finset.Icc 1 (k - 1), rightShiftEnd R k ^ i =
      ∑ j ∈ Finset.Icc 2 k, rightShiftEnd R k ^ j := by
    rw [Finset.mul_sum]; refine Finset.sum_bij (fun i _ ↦ i + 1)
      (fun i hi ↦ by rw [Finset.mem_Icc] at hi ⊢; omega) (fun _ _ _ _ _ ↦ by omega)
      (fun j hj ↦ by
        rw [Finset.mem_Icc] at hj; exact ⟨j - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      fun _ _ ↦ (pow_succ' _ _).symm
  have hsum2 : rightShiftEnd R k + ∑ j ∈ Finset.Icc 2 k, rightShiftEnd R k ^ j = 1 := by
    have heq : Finset.Icc 1 k = insert 1 (Finset.Icc 2 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hsplit : ∑ j ∈ Finset.Icc 1 k, rightShiftEnd R k ^ j =
        rightShiftEnd R k + ∑ j ∈ Finset.Icc 2 k, rightShiftEnd R k ^ j := by
      rw [heq, Finset.sum_insert (by simp), pow_one]
    rw [← hsplit, sum_Icc_one_split (by omega : 1 ≤ k), h3, idEnd_eq_one, add_sub_cancel]
  calc rightShiftEnd R k ^ (k + 1)
      = rightShiftEnd R k * (1 - ∑ i ∈ Finset.Icc 1 (k - 1), rightShiftEnd R k ^ i) := by
          rw [pow_succ', h3, idEnd_eq_one]
    _ = rightShiftEnd R k - ∑ j ∈ Finset.Icc 2 k, rightShiftEnd R k ^ j := by
          rw [mul_sub, mul_one, hshift]
    _ = 2 • rightShiftEnd R k - idEnd R k := by rw [idEnd_eq_one, ← hsum2, two_nsmul]; abel

/-- Pointwise backward two-term identity `F (n - k - 1) = 2 * F (n - 1) - F n` for any order-`k`
Fibonacci sequence (`2 ≤ k`). -/
theorem IsFibonacciSeq.sub_cast_sub_one {R : Type*} [Ring R] {k : ℕ} (hk : 2 ≤ k) {F : ℤ → R}
    (hF : IsFibonacciSeq k F) (n : ℤ) :
    F (n - (k : ℤ) - 1) = 2 * F (n - 1) - F n := by
  have h := congr_arg (fun T : Module.End R (fibonacciSpace R k) ↦ (T ⟨F, hF⟩ : ℤ → R) n)
    (rightShiftEnd_pow_succ (R := R) hk)
  simp only [coe_rightShiftEnd_pow, Nat.cast_add, Nat.cast_one, LinearMap.sub_apply,
    Submodule.coe_sub, Pi.sub_apply, two_nsmul, LinearMap.add_apply, Submodule.coe_add,
    Pi.add_apply, coe_rightShiftEnd_apply, coe_idEnd_apply] at h
  rw [show n - (k : ℤ) - 1 = n - ((k : ℤ) + 1) by ring, h, two_mul]

/-- Pointwise forward two-term identity `F m = 2 * F (m - 1) - F (m - k - 1)` for any order-`k`
Fibonacci sequence (`2 ≤ k`). -/
theorem IsFibonacciSeq.apply_eq_two_mul_sub {R : Type*} [Ring R] {k : ℕ} (hk : 2 ≤ k) {F : ℤ → R}
    (hF : IsFibonacciSeq k F) (m : ℤ) :
    F m = 2 * F (m - 1) - F (m - (k : ℤ) - 1) := by
  rw [hF.sub_cast_sub_one hk m, sub_sub_cancel]

/-- Relation `∇ (k I + (k - 1) R + ... + R^{k-1}) = (k - 1) I` on `fibonacciSpace R k`. -/
theorem backwardDiffEnd_mul_weighted_sum {R : Type*} [CommRing R] {k : ℕ} (hk : 2 ≤ k) :
    backwardDiffEnd R k *
      (∑ i ∈ Finset.range k, ((k - i : ℕ) : R) • rightShiftEnd R k ^ i) =
      ((k - 1 : ℕ) : R) • idEnd R k := by
  set R_op := rightShiftEnd R k
  rw [backwardDiffEnd_eq_sub, idEnd_eq_one, sub_mul, one_mul, Finset.mul_sum]
  have hmul_pow : ∀ i ∈ Finset.range k,
      R_op * (((k - i : ℕ) : R) • R_op ^ i) = ((k - i : ℕ) : R) • R_op ^ (i + 1) :=
    fun _ _ ↦ by rw [mul_smul_comm, ← pow_succ']
  rw [Finset.sum_congr rfl hmul_pow]
  have hsplit : Finset.range k = insert 0 (Finset.Icc 1 (k - 1)) := by
    ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have hfirst : ∑ i ∈ Finset.range k, ((k - i : ℕ) : R) • R_op ^ i =
      (k : R) • 1 + ∑ i ∈ Finset.Icc 1 (k - 1), ((k - i : ℕ) : R) • R_op ^ i := by
    rw [hsplit, Finset.sum_insert (by simp), Nat.sub_zero, pow_zero]
  have hsecond : ∑ i ∈ Finset.range k, ((k - i : ℕ) : R) • R_op ^ (i + 1) =
      (∑ j ∈ Finset.Icc 1 (k - 1), ((k - j + 1 : ℕ) : R) • R_op ^ j) + R_op ^ k := by
    have hbij : ∑ i ∈ Finset.range k, ((k - i : ℕ) : R) • R_op ^ (i + 1) =
        ∑ j ∈ Finset.Icc 1 k, ((k - j + 1 : ℕ) : R) • R_op ^ j :=
      Finset.sum_bij (fun i _ ↦ i + 1)
        (fun i hi ↦ by rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega)
        (fun _ _ _ _ _ ↦ by omega)
        (fun j hj ↦ by
          rw [Finset.mem_Icc] at hj; exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩)
        fun i hi ↦ by rw [Finset.mem_range] at hi; rw [show k - i = k - (i + 1) + 1 by omega]
    rw [hbij, sum_Icc_one_split (by omega : 1 ≤ k), Nat.sub_self, zero_add, Nat.cast_one, one_smul]
  have hdiff : (∑ i ∈ Finset.Icc 1 (k - 1), ((k - i : ℕ) : R) • R_op ^ i) -
      (∑ j ∈ Finset.Icc 1 (k - 1), ((k - j + 1 : ℕ) : R) • R_op ^ j) =
      -∑ j ∈ Finset.Icc 1 (k - 1), R_op ^ j := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [← sub_smul]; push_cast; simp
  have h3 : (∑ j ∈ Finset.Icc 1 (k - 1), R_op ^ j) + R_op ^ k = 1 := by
    rw [rightShiftEnd_pow_eq_id_sub_sum (R := R) hk, idEnd_eq_one, add_sub_cancel]
  rw [hfirst, hsecond]
  calc (k : R) • (1 : Module.End R (fibonacciSpace R k)) +
        (∑ i ∈ Finset.Icc 1 (k - 1), ((k - i : ℕ) : R) • R_op ^ i) -
        ((∑ j ∈ Finset.Icc 1 (k - 1), ((k - j + 1 : ℕ) : R) • R_op ^ j) + R_op ^ k)
      = (k : R) • 1 + ((∑ i ∈ Finset.Icc 1 (k - 1), ((k - i : ℕ) : R) • R_op ^ i) -
          (∑ j ∈ Finset.Icc 1 (k - 1), ((k - j + 1 : ℕ) : R) • R_op ^ j)) - R_op ^ k := by abel
    _ = (k : R) • 1 - ((∑ j ∈ Finset.Icc 1 (k - 1), R_op ^ j) + R_op ^ k) := by rw [hdiff]; abel
    _ = ((k - 1 : ℕ) : R) • 1 := by
          rw [h3, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one, sub_smul, one_smul]

/-- Relation `Δ (I + (k - 1) R + ... + R^{k-1}) = (k - 1) I` on `fibonacciSpace R k`. -/
theorem forwardDiffEnd_mul_weighted_sum {R : Type*} [CommRing R] {k : ℕ} (hk : 2 ≤ k) :
    forwardDiffEnd R k *
      (idEnd R k + ∑ i ∈ Finset.Icc 1 (k - 1), ((k - i : ℕ) : R) • rightShiftEnd R k ^ i) =
      ((k - 1 : ℕ) : R) • idEnd R k := by
  set W := ∑ i ∈ Finset.range k, ((k - i : ℕ) : R) • rightShiftEnd R k ^ i
  have hW : idEnd R k + ∑ i ∈ Finset.Icc 1 (k - 1), ((k - i : ℕ) : R) • rightShiftEnd R k ^ i =
      W - ((k - 1 : ℕ) : R) • idEnd R k := by
    have hsplit : Finset.range k = insert 0 (Finset.Icc 1 (k - 1)) := by
      ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    dsimp [W]; rw [hsplit, Finset.sum_insert (by simp), Nat.sub_zero, pow_zero, idEnd_eq_one,
      Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one, sub_smul, one_smul]; abel
  have hΔW : forwardDiffEnd R k * W = ((k - 1 : ℕ) : R) • leftShiftEnd R k := by
    rw [← leftShiftEnd_mul_backwardDiffEnd, mul_assoc, backwardDiffEnd_mul_weighted_sum hk,
      mul_smul_comm, idEnd_eq_one, mul_one]
  rw [hW, mul_sub, hΔW, mul_smul_comm, idEnd_eq_one, mul_one, forwardDiffEnd_eq_sub,
    idEnd_eq_one, smul_sub, sub_sub_cancel]

private lemma commute_forwardDiffEnd_weighted {R : Type*} [CommRing R] (k : ℕ) :
    Commute (forwardDiffEnd R k)
      (idEnd R k + ∑ i ∈ Finset.Icc 1 (k - 1), ((k - i : ℕ) : R) • rightShiftEnd R k ^ i) := by
  have hLR : Commute (leftShiftEnd R k) (rightShiftEnd R k) := by
    change leftShiftEnd R k * rightShiftEnd R k = rightShiftEnd R k * leftShiftEnd R k
    rw [leftShiftEnd_mul_rightShiftEnd, rightShiftEnd_mul_leftShiftEnd]
  rw [forwardDiffEnd_eq_sub, idEnd_eq_one]
  exact Commute.add_right (Commute.one_right _) (Commute.sum_right _ _ _ fun i _ ↦
    ((hLR.sub_left (Commute.one_left _)).pow_right i).smul_right _)

private lemma commute_backwardDiffEnd_weighted {R : Type*} [CommRing R] (k : ℕ) :
    Commute (backwardDiffEnd R k)
      (∑ i ∈ Finset.range k, ((k - i : ℕ) : R) • rightShiftEnd R k ^ i) := by
  rw [backwardDiffEnd_eq_sub, idEnd_eq_one]
  exact Commute.sum_right _ _ _ fun i _ ↦
    (((Commute.one_left (rightShiftEnd R k)).sub_left (Commute.refl _)).pow_right i).smul_right _

/-- Over a characteristic-zero field `K` and `2 ≤ k`, the forward-difference operator `Δ` on
`fibonacciSpace K k` is a `K`-linear automorphism. -/
noncomputable def forwardDiffEquiv (K : Type*) [Field K] [CharZero K] {k : ℕ} (hk : 2 ≤ k) :
    fibonacciSpace K k ≃ₗ[K] fibonacciSpace K k := by
  let c : K := ((k - 1 : ℕ) : K)
  let U : Module.End K (fibonacciSpace K k) :=
    idEnd K k + ∑ i ∈ Finset.Icc 1 (k - 1), ((k - i : ℕ) : K) • rightShiftEnd K k ^ i
  have hc : c ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hright : forwardDiffEnd K k * (c⁻¹ • U) = 1 := by
    rw [mul_smul_comm, forwardDiffEnd_mul_weighted_sum hk, smul_smul, inv_mul_cancel₀ hc, one_smul,
      idEnd_eq_one]
  have hleft : (c⁻¹ • U) * forwardDiffEnd K k = 1 := by
    rw [smul_mul_assoc, ← (commute_forwardDiffEnd_weighted (R := K) k).eq, ← mul_smul_comm, hright]
  exact LinearEquiv.ofLinearMap (forwardDiffEnd K k) (c⁻¹ • U) hright hleft

/-- Over a characteristic-zero field `K` and `2 ≤ k`, the backward-difference operator `∇` on
`fibonacciSpace K k` is a `K`-linear automorphism. -/
noncomputable def backwardDiffEquiv (K : Type*) [Field K] [CharZero K] {k : ℕ} (hk : 2 ≤ k) :
    fibonacciSpace K k ≃ₗ[K] fibonacciSpace K k := by
  let c : K := ((k - 1 : ℕ) : K)
  let W : Module.End K (fibonacciSpace K k) :=
    ∑ i ∈ Finset.range k, ((k - i : ℕ) : K) • rightShiftEnd K k ^ i
  have hc : c ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hright : backwardDiffEnd K k * (c⁻¹ • W) = 1 := by
    rw [mul_smul_comm, backwardDiffEnd_mul_weighted_sum hk, smul_smul, inv_mul_cancel₀ hc, one_smul,
      idEnd_eq_one]
  have hleft : (c⁻¹ • W) * backwardDiffEnd K k = 1 := by
    rw [smul_mul_assoc, ← (commute_backwardDiffEnd_weighted (R := K) k).eq, ← mul_smul_comm, hright]
  exact LinearEquiv.ofLinearMap (backwardDiffEnd K k) (c⁻¹ • W) hright hleft

@[simp]
theorem forwardDiffEquiv_toLinearMap (K : Type*) [Field K] [CharZero K] {k : ℕ} (hk : 2 ≤ k) :
    (forwardDiffEquiv K hk).toLinearMap = forwardDiffEnd K k := by rfl

@[simp]
theorem backwardDiffEquiv_toLinearMap (K : Type*) [Field K] [CharZero K] {k : ℕ} (hk : 2 ≤ k) :
    (backwardDiffEquiv K hk).toLinearMap = backwardDiffEnd K k := by rfl

/-- Bijectivity of the restricted identity operator `idEnd R k`. -/
theorem bijective_idEnd (R : Type*) [Ring R] (k : ℕ) :
    Function.Bijective (idEnd R k) := (idEquiv R k).bijective

/-- Bijectivity of the restricted left-shift operator `leftShiftEnd R k`. -/
theorem bijective_leftShiftEnd (R : Type*) [Ring R] (k : ℕ) :
    Function.Bijective (leftShiftEnd R k) := (leftShiftEquiv R k).bijective

/-- Bijectivity of the restricted right-shift operator `rightShiftEnd R k`. -/
theorem bijective_rightShiftEnd (R : Type*) [Ring R] (k : ℕ) :
    Function.Bijective (rightShiftEnd R k) := (rightShiftEquiv R k).bijective

/-- Bijectivity of the restricted forward-difference operator `forwardDiffEnd K k` (`2 ≤ k`). -/
theorem bijective_forwardDiffEnd (K : Type*) [Field K] [CharZero K] {k : ℕ} (hk : 2 ≤ k) :
    Function.Bijective (forwardDiffEnd K k) := (forwardDiffEquiv K hk).bijective

/-- Bijectivity of the restricted backward-difference operator `backwardDiffEnd K k` (`2 ≤ k`). -/
theorem bijective_backwardDiffEnd (K : Type*) [Field K] [CharZero K] {k : ℕ} (hk : 2 ≤ k) :
    Function.Bijective (backwardDiffEnd K k) := (backwardDiffEquiv K hk).bijective

/-- Invertibility (`IsUnit`) of `idEnd R k` in `Module.End R (fibonacciSpace R k)`. -/
theorem isUnit_idEnd (R : Type*) [Ring R] (k : ℕ) : IsUnit (idEnd R k) := isUnit_one

/-- Invertibility (`IsUnit`) of `leftShiftEnd R k` in `Module.End R (fibonacciSpace R k)`. -/
theorem isUnit_leftShiftEnd (R : Type*) [Ring R] (k : ℕ) : IsUnit (leftShiftEnd R k) :=
  ⟨⟨leftShiftEnd R k, rightShiftEnd R k, leftShiftEnd_mul_rightShiftEnd R k,
    rightShiftEnd_mul_leftShiftEnd R k⟩, rfl⟩

/-- Invertibility (`IsUnit`) of `rightShiftEnd R k` in `Module.End R (fibonacciSpace R k)`. -/
theorem isUnit_rightShiftEnd (R : Type*) [Ring R] (k : ℕ) : IsUnit (rightShiftEnd R k) :=
  ⟨⟨rightShiftEnd R k, leftShiftEnd R k, rightShiftEnd_mul_leftShiftEnd R k,
    leftShiftEnd_mul_rightShiftEnd R k⟩, rfl⟩

/-- Invertibility (`IsUnit`) of `forwardDiffEnd K k` in `Module.End K (fibonacciSpace K k)`
(`2 ≤ k`). -/
theorem isUnit_forwardDiffEnd (K : Type*) [Field K] [CharZero K] {k : ℕ} (hk : 2 ≤ k) :
    IsUnit (forwardDiffEnd K k) :=
  ⟨⟨(forwardDiffEquiv K hk).toLinearMap, (forwardDiffEquiv K hk).symm.toLinearMap,
    (forwardDiffEquiv K hk).comp_symm, (forwardDiffEquiv K hk).symm_comp⟩,
    (forwardDiffEquiv_toLinearMap K hk).symm⟩

/-- Invertibility (`IsUnit`) of `backwardDiffEnd K k` in `Module.End K (fibonacciSpace K k)`
(`2 ≤ k`). -/
theorem isUnit_backwardDiffEnd (K : Type*) [Field K] [CharZero K] {k : ℕ} (hk : 2 ≤ k) :
    IsUnit (backwardDiffEnd K k) :=
  ⟨⟨(backwardDiffEquiv K hk).toLinearMap, (backwardDiffEquiv K hk).symm.toLinearMap,
    (backwardDiffEquiv K hk).comp_symm, (backwardDiffEquiv K hk).symm_comp⟩,
    (backwardDiffEquiv_toLinearMap K hk).symm⟩

private lemma sum_range_choose_top (k i : ℕ) :
    ∑ j ∈ Finset.range k, j.choose i = k.choose (i + 1) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ', add_comm]

private lemma one_add_pow_eq_sum_choose {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (D : A) (m : ℕ) :
    (1 + D) ^ m = ∑ i ∈ Finset.range (m + 1), (m.choose i : R) • D ^ i := by
  rw [add_comm (1 : A) D, (Commute.one_right D).add_pow]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [one_pow, mul_one, ← Nat.cast_comm, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul R]

/-- Polynomial relation `∑ i ∈ Finset.range (k + 1), C(k + 1, i + 1) * ((k - 1 - 2 i) / (k + 1))
• Δ^i = 0` for the restricted forward-difference operator `Δ` (`2 ≤ k`). -/
theorem sum_choose_mul_forwardDiffEnd_pow {K : Type*} [Field K] [CharZero K] {k : ℕ}
    (hk : 2 ≤ k) :
    ∑ i ∈ Finset.range (k + 1),
      (((k + 1).choose (i + 1) : K) * (((k : K) - 1 - 2 * (i : K)) / ((k : K) + 1))) •
        forwardDiffEnd K k ^ i = 0 := by
  set Δ := forwardDiffEnd K k
  have hL : leftShiftEnd K k = 1 + Δ := by
    dsimp [Δ]; rw [forwardDiffEnd_eq_sub, idEnd_eq_one, add_sub_cancel]
  have h1 := leftShiftEnd_pow_eq_sum (R := K) hk
  rw [hL, one_add_pow_eq_sum_choose (R := K) Δ k] at h1
  have hrhs : ∑ j ∈ Finset.range k, (1 + Δ) ^ j =
      ∑ i ∈ Finset.range (k + 1), (k.choose (i + 1) : K) • Δ ^ i := by
    calc ∑ j ∈ Finset.range k, (1 + Δ) ^ j
        = ∑ j ∈ Finset.range k, ∑ i ∈ Finset.range (j + 1), (j.choose i : K) • Δ ^ i :=
            Finset.sum_congr rfl fun j _ ↦ one_add_pow_eq_sum_choose (R := K) Δ j
      _ = ∑ j ∈ Finset.range k, ∑ i ∈ Finset.range k, (j.choose i : K) • Δ ^ i :=
            Finset.sum_congr rfl fun j hj ↦ Finset.sum_subset
              (Finset.range_mono (by rw [Finset.mem_range] at hj; omega)) fun i _ hij ↦ by
                rw [Finset.mem_range, not_lt] at hij
                rw [Nat.choose_eq_zero_of_lt hij, Nat.cast_zero, zero_smul]
      _ = ∑ i ∈ Finset.range k, (∑ j ∈ Finset.range k, (j.choose i : K)) • Δ ^ i := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_smul).symm
      _ = ∑ i ∈ Finset.range k, (k.choose (i + 1) : K) • Δ ^ i :=
            Finset.sum_congr rfl fun _ _ ↦ by rw [← Nat.cast_sum, sum_range_choose_top]
      _ = ∑ i ∈ Finset.range (k + 1), (k.choose (i + 1) : K) • Δ ^ i := by
            rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k),
              Nat.cast_zero, zero_smul, add_zero]
  rw [hrhs] at h1
  have hsub : ∑ i ∈ Finset.range (k + 1),
      ((k.choose (i + 1) : K) - (k.choose i : K)) • Δ ^ i = 0 := by
    simp_rw [sub_smul]; rw [Finset.sum_sub_distrib, h1, sub_self]
  rw [← hsub]; refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1
  have hpascal : ((k + 1).choose (i + 1) : K) = (k.choose i : K) + (k.choose (i + 1) : K) := by
    exact_mod_cast Nat.choose_succ_succ' k i
  have habsorb : ((k + 1 : ℕ) : K) * (k.choose i : K) =
      ((k + 1).choose (i + 1) : K) * ((i + 1 : ℕ) : K) := by
    exact_mod_cast Nat.add_one_mul_choose_eq k i
  have hk1_ne : (k : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  push_cast at habsorb; rw [mul_div_assoc', div_eq_iff hk1_ne]
  linear_combination ((k : K) + 1) * hpascal - 2 * habsorb.symm

/-- Polynomial relation `(k - 1) I + ∑ i ∈ Finset.Icc 1 k, C(k + 1, i + 1) * (-1)^i • ∇^i = 0`
for the restricted backward-difference operator `∇` (`2 ≤ k`). -/
theorem add_sum_choose_backwardDiffEnd_pow {R : Type*} [CommRing R] {k : ℕ} (hk : 2 ≤ k) :
    ((k - 1 : ℕ) : R) • idEnd R k +
      ∑ i ∈ Finset.Icc 1 k,
        (((k + 1).choose (i + 1) : R) * (-1 : R) ^ i) • backwardDiffEnd R k ^ i = 0 := by
  set D : Module.End R (fibonacciSpace R k) := -backwardDiffEnd R k
  have hR : rightShiftEnd R k = 1 + D := by
    dsimp [D]; rw [backwardDiffEnd_eq_sub, idEnd_eq_one]; abel
  have hpow_split (m : ℕ) (hm : m ≤ k) :
      (1 + D) ^ m = 1 + ∑ i ∈ Finset.Icc 1 k, (m.choose i : R) • D ^ i := by
    rw [one_add_pow_eq_sum_choose (R := R) D m]
    have hext : ∑ i ∈ Finset.range (m + 1), (m.choose i : R) • D ^ i =
        ∑ i ∈ Finset.range (k + 1), (m.choose i : R) • D ^ i :=
      Finset.sum_subset (Finset.range_mono (by omega)) fun i _ him ↦ by
        rw [Finset.mem_range, not_lt] at him
        rw [Nat.choose_eq_zero_of_lt him, Nat.cast_zero, zero_smul]
    have hsplit : Finset.range (k + 1) = insert 0 (Finset.Icc 1 k) := by
      ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hext, hsplit, Finset.sum_insert (by simp), Nat.choose_zero_right, Nat.cast_one, pow_zero,
      one_smul]
  have h3 : (∑ j ∈ Finset.Icc 1 (k - 1), rightShiftEnd R k ^ j) + rightShiftEnd R k ^ k = 1 := by
    rw [rightShiftEnd_pow_eq_id_sub_sum (R := R) hk, idEnd_eq_one, add_sub_cancel]
  rw [hR] at h3
  have hsumJ : ∑ j ∈ Finset.Icc 1 (k - 1), (1 + D) ^ j =
      ((k - 1 : ℕ) : R) • 1 + ∑ i ∈ Finset.Icc 1 k, (k.choose (i + 1) : R) • D ^ i := by
    calc ∑ j ∈ Finset.Icc 1 (k - 1), (1 + D) ^ j
        = ∑ j ∈ Finset.Icc 1 (k - 1), (1 + ∑ i ∈ Finset.Icc 1 k, (j.choose i : R) • D ^ i) :=
            Finset.sum_congr rfl fun j hj ↦ hpow_split j (by rw [Finset.mem_Icc] at hj; omega)
      _ = ((k - 1 : ℕ) : R) • 1 +
            ∑ i ∈ Finset.Icc 1 k, (∑ j ∈ Finset.Icc 1 (k - 1), (j.choose i : R)) • D ^ i := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
              ← Nat.cast_smul_eq_nsmul R, Finset.sum_comm]
            exact congr_arg _ (Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_smul).symm)
      _ = ((k - 1 : ℕ) : R) • 1 + ∑ i ∈ Finset.Icc 1 k, (k.choose (i + 1) : R) • D ^ i := by
            refine congr_arg _ (Finset.sum_congr rfl fun i hi ↦ ?_); rw [Finset.mem_Icc] at hi
            have hrange : Finset.range k = insert 0 (Finset.Icc 1 (k - 1)) := by
              ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
            have h := sum_range_choose_top k i
            rw [hrange, Finset.sum_insert (by simp),
              Nat.choose_eq_zero_of_lt (by omega : 0 < i), zero_add] at h
            rw [← Nat.cast_sum, h]
  rw [hsumJ, hpow_split k le_rfl] at h3
  have hadd : (∑ i ∈ Finset.Icc 1 k, (k.choose (i + 1) : R) • D ^ i) +
      (∑ i ∈ Finset.Icc 1 k, (k.choose i : R) • D ^ i) =
      ∑ i ∈ Finset.Icc 1 k, ((k + 1).choose (i + 1) : R) • D ^ i := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← add_smul, ← Nat.cast_add, add_comm (k.choose (i + 1)), ← Nat.choose_succ_succ' k i]
  have hlin : (((k - 1 : ℕ) : R) • (1 : Module.End R (fibonacciSpace R k)) +
      ((∑ i ∈ Finset.Icc 1 k, (k.choose (i + 1) : R) • D ^ i) +
        ∑ i ∈ Finset.Icc 1 k, (k.choose i : R) • D ^ i)) + 1 = 0 + 1 := by
    rw [zero_add]; convert h3 using 1; abel
  rw [hadd] at hlin; rw [idEnd_eq_one, ← add_right_cancel hlin]
  refine congr_arg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [show D = (-1 : R) • backwardDiffEnd R k by simp [D], smul_pow, smul_smul]

end Operators

/-! ### Basis shift identities and sum sequence relations -/

section BasisRelations

/-- Negative-index value `B^{(0)}_{-1} = -1` for `2 ≤ k`. -/
theorem basisSeq_zero_neg_one {R : Type*} [Ring R] {k : ℕ} (hk : 2 ≤ k) :
    basisSeq R k 0 (-1) = -1 := by
  have hk0 : 0 < k := Nat.zero_lt_of_lt hk
  have hsub := isFibonacciSeq_basisSeq (R := R) (k := k) (j := 0).sub_cast_sub_one hk (k : ℤ)
  rw [show (k : ℤ) - (k : ℤ) - 1 = -1 by ring] at hsub
  have hk_sub : basisSeq R k 0 ((k : ℤ) - 1) = 0 := by
    rw [basisSeq_of_lt_int hk0 (by omega) (by omega), ite_eq_right_iff.mpr fun _ ↦ by omega]
  have hk_val : basisSeq R k 0 (k : ℤ) = 1 := by
    rw [isFibonacciSeq_basisSeq.apply (k : ℤ), sum_Icc_one_split (by omega : 1 ≤ k), sub_self]
    have hrest : ∑ x ∈ Finset.Icc 1 (k - 1), basisSeq R k 0 ((k : ℤ) - (x : ℤ)) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        rw [Finset.mem_Icc] at hx
        rw [basisSeq_of_lt_int hk0 (by omega) (by omega), ite_eq_right_iff.mpr fun _ ↦ by omega]
    rw [hrest, zero_add]; simpa using basisSeq_self (R := R) hk0
  rw [hsub, hk_sub, hk_val]; simp

/-- Vanishing of `B^{(0)}_m` on the negative window `-(k - 1) ≤ m ≤ -2` (`2 ≤ k`). -/
theorem basisSeq_zero_of_neg_window {R : Type*} [Ring R] {k : ℕ} (hk : 2 ≤ k) {m : ℤ}
    (hm_lo : -(k : ℤ) + 1 ≤ m) (hm_hi : m ≤ -2) :
    basisSeq R k 0 m = 0 := by
  have hk0 : 0 < k := Nat.zero_lt_of_lt hk; set n : ℤ := m + (k : ℤ) + 1
  rw [show m = n - (k : ℤ) - 1 by dsimp [n]; ring, isFibonacciSeq_basisSeq.sub_cast_sub_one hk n,
    basisSeq_of_lt_int hk0 (by omega) (by omega), ite_eq_right_iff.mpr fun _ ↦ by omega,
    basisSeq_of_lt_int hk0 (by omega) (by omega), ite_eq_right_iff.mpr fun _ ↦ by omega]
  simp

/-- Relation `B^{(j)} - B^{(j-1)} = R^j (B^{(0)})` for `1 ≤ j < k` (`2 ≤ k`). -/
theorem basisElem_sub_pred_eq_rightShiftEnd_pow {R : Type*} [CommRing R] {k j : ℕ}
    (hk : 2 ≤ k) (hj1 : 1 ≤ j) (hjk : j < k) :
    basisElem R k j - basisElem R k (j - 1) = (rightShiftEnd R k ^ j) (basisElem R k 0) := by
  have hk0 : 0 < k := Nat.zero_lt_of_lt hk; refine ext_fibonacciSpace fun n hn ↦ ?_
  rw [Submodule.coe_sub, Pi.sub_apply, coe_basisElem, coe_basisElem, coe_rightShiftEnd_pow,
    coe_basisElem, basisSeq_natCast_of_lt hn, basisSeq_natCast_of_lt hn]
  by_cases hnj : j ≤ n
  · rw [basisSeq_of_lt_int hk0 (by omega) (by omega)]; split_ifs <;> first | omega | simp
  · rcases eq_or_ne n (j - 1) with rfl | hpred
    · rw [show ((j - 1 : ℕ) : ℤ) - (j : ℤ) = -1 by omega, basisSeq_zero_neg_one hk]
      split_ifs <;> first | omega | simp
    · rw [basisSeq_zero_of_neg_window hk (by omega) (by omega)]
      split_ifs <;> first | omega | simp

/-- Relation `B^{(j)} = ∑ i ∈ Finset.range (j + 1), R^i (B^{(0)})` for `0 ≤ j < k` (`2 ≤ k`). -/
theorem basisElem_eq_sum_rightShiftEnd_pow {R : Type*} [CommRing R] {k j : ℕ}
    (hk : 2 ≤ k) (hjk : j < k) :
    basisElem R k j = ∑ i ∈ Finset.range (j + 1), (rightShiftEnd R k ^ i) (basisElem R k 0) := by
  induction j with
  | zero => simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero,
    one_apply_eq_self]
  | succ j ih =>
    rw [Finset.sum_range_succ, ← ih (Nat.lt_of_succ_lt hjk)]
    have hstep :=
      basisElem_sub_pred_eq_rightShiftEnd_pow (R := R) (j := j + 1) hk (Nat.succ_pos j) hjk
    change basisElem R k (j + 1) - basisElem R k j = _ at hstep; rw [← hstep, add_sub_cancel]

/-- Pointwise formula `B^{(j)}_n = ∑ i ∈ Finset.range (j + 1), B^{(0)}_{n - i}` for `0 ≤ j < k`
(`2 ≤ k`). -/
theorem basisSeq_eq_sum_basisSeq_zero {R : Type*} [CommRing R] {k j : ℕ}
    (hk : 2 ≤ k) (hjk : j < k) (n : ℤ) :
    basisSeq R k j n = ∑ i ∈ Finset.range (j + 1), basisSeq R k 0 (n - (i : ℤ)) := by
  have h := congr_arg (fun Y : fibonacciSpace R k ↦ (Y : ℤ → R) n)
    (basisElem_eq_sum_rightShiftEnd_pow (R := R) hk hjk)
  rw [coe_basisElem, Submodule.coe_sum, Finset.sum_apply] at h; rw [h]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [coe_rightShiftEnd_pow, coe_basisElem]

/-- Relation `B^{(k-1)} = L (B^{(0)})` (`2 ≤ k`). -/
theorem basisElem_last_eq_leftShiftEnd_zero {R : Type*} [CommRing R] {k : ℕ} (hk : 2 ≤ k) :
    basisElem R k (k - 1) = leftShiftEnd R k (basisElem R k 0) := by
  have h := basisElem_eq_sum_rightShiftEnd_pow (R := R) hk (j := k - 1) (by omega)
  rwa [show k - 1 + 1 = k by omega, ← LinearMap.sum_apply, ← leftShiftEnd_eq_sum_rightShiftEnd hk]
    at h

/-- Relation `B^{(0)} = R (B^{(k-1)})` (`2 ≤ k`). -/
theorem basisElem_zero_eq_rightShiftEnd_last {R : Type*} [CommRing R] {k : ℕ} (hk : 2 ≤ k) :
    basisElem R k 0 = rightShiftEnd R k (basisElem R k (k - 1)) := by
  rw [basisElem_last_eq_leftShiftEnd_zero hk, ← mul_apply_eq_comp,
    rightShiftEnd_mul_leftShiftEnd, one_apply_eq_self]

/-- Pointwise shift relation `B^{(k-1)}_n = B^{(0)}_{n + 1}` (`2 ≤ k`). -/
theorem basisSeq_last_eq_basisSeq_zero_add_one {R : Type*} [CommRing R] {k : ℕ} (hk : 2 ≤ k)
    (n : ℤ) : basisSeq R k (k - 1) n = basisSeq R k 0 (n + 1) := by
  simpa using congr_arg (fun Y : fibonacciSpace R k ↦ (Y : ℤ → R) n)
    (basisElem_last_eq_leftShiftEnd_zero (R := R) hk)

/-- Pointwise shift relation `B^{(0)}_n = B^{(k-1)}_{n - 1}` (`2 ≤ k`). -/
theorem basisSeq_zero_eq_basisSeq_last_sub_one {R : Type*} [CommRing R] {k : ℕ} (hk : 2 ≤ k)
    (n : ℤ) : basisSeq R k 0 n = basisSeq R k (k - 1) (n - 1) := by
  simpa using congr_arg (fun Y : fibonacciSpace R k ↦ (Y : ℤ → R) n)
    (basisElem_zero_eq_rightShiftEnd_last (R := R) hk)

/-- Relation `B^{(j)} = ∑ i ∈ Finset.range (j + 1), R^{i + 1} (B^{(k-1)})` for `0 ≤ j < k`
(`2 ≤ k`). -/
theorem basisElem_eq_sum_rightShiftEnd_succ_last {R : Type*} [CommRing R] {k j : ℕ}
    (hk : 2 ≤ k) (hjk : j < k) :
    basisElem R k j =
      ∑ i ∈ Finset.range (j + 1), (rightShiftEnd R k ^ (i + 1)) (basisElem R k (k - 1)) := by
  rw [basisElem_eq_sum_rightShiftEnd_pow hk hjk]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [pow_succ, mul_apply_eq_comp, ← basisElem_zero_eq_rightShiftEnd_last hk]

/-- Relation `S = (k I + (k - 1) R + ... + R^{k-1}) (B^{(0)})` (`2 ≤ k`). -/
theorem sumBasisElem_eq_weighted_sum_basisElem_zero {R : Type*} [CommRing R] {k : ℕ}
    (hk : 2 ≤ k) :
    sumBasisElem R k =
      (∑ i ∈ Finset.range k, ((k - i : ℕ) : R) • rightShiftEnd R k ^ i) (basisElem R k 0) := by
  rw [sumBasisElem_def, LinearMap.sum_apply]
  calc ∑ j ∈ Finset.range k, basisElem R k j
      = ∑ j ∈ Finset.range k, ∑ i ∈ Finset.range k,
          if i ≤ j then (rightShiftEnd R k ^ i) (basisElem R k 0) else 0 :=
          Finset.sum_congr rfl fun j hj ↦ by
            rw [basisElem_eq_sum_rightShiftEnd_pow hk (Finset.mem_range.mp hj),
              ← Finset.sum_filter]
            rw [Finset.mem_range] at hj
            exact Finset.sum_congr (by ext i; simp [Finset.mem_range]; omega) fun _ _ ↦ rfl
    _ = ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k,
          if i ≤ j then (rightShiftEnd R k ^ i) (basisElem R k 0) else 0 := Finset.sum_comm
    _ = ∑ i ∈ Finset.range k, (((k - i : ℕ) : R) • rightShiftEnd R k ^ i) (basisElem R k 0) :=
          Finset.sum_congr rfl fun i hi ↦ by
            rw [Finset.mem_range] at hi; rw [← Finset.sum_filter]
            have hfilt : {j ∈ Finset.range k | i ≤ j} = Finset.Ico i k := by
              ext j; simp [Finset.mem_range, Finset.mem_Ico, and_comm]
            rw [hfilt, Finset.sum_const, Nat.card_Ico, ← Nat.cast_smul_eq_nsmul R,
              LinearMap.smul_apply]

/-- Relation `∇(S) = (k - 1) B^{(0)}` (`2 ≤ k`). -/
theorem backwardDiffEnd_sumBasisElem {R : Type*} [CommRing R] {k : ℕ} (hk : 2 ≤ k) :
    backwardDiffEnd R k (sumBasisElem R k) = ((k - 1 : ℕ) : R) • basisElem R k 0 := by
  rw [sumBasisElem_eq_weighted_sum_basisElem_zero hk, ← mul_apply_eq_comp,
    backwardDiffEnd_mul_weighted_sum hk, LinearMap.smul_apply, idEnd_eq_one, one_apply_eq_self]

/-- Relation `(I - R^{j + 1})(S) = (k - 1) B^{(j)}` for `0 ≤ j < k` (`2 ≤ k`). -/
theorem idEnd_sub_rightShiftEnd_pow_sumBasisElem {R : Type*} [CommRing R] {k j : ℕ}
    (hk : 2 ≤ k) (hjk : j < k) :
    (idEnd R k - rightShiftEnd R k ^ (j + 1)) (sumBasisElem R k) =
      ((k - 1 : ℕ) : R) • basisElem R k j := by
  symm
  calc ((k - 1 : ℕ) : R) • basisElem R k j
      = ∑ i ∈ Finset.range (j + 1),
          ((rightShiftEnd R k ^ i * backwardDiffEnd R k) (sumBasisElem R k)) := by
          rw [basisElem_eq_sum_rightShiftEnd_pow hk hjk, Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← map_smul, mul_apply_eq_comp, backwardDiffEnd_sumBasisElem hk]
    _ = (∑ i ∈ Finset.range (j + 1),
          (rightShiftEnd R k ^ i - rightShiftEnd R k ^ (i + 1))) (sumBasisElem R k) := by
          rw [← LinearMap.sum_apply]
          refine congr_arg (fun T : Module.End R (fibonacciSpace R k) ↦ T (sumBasisElem R k))
            (Finset.sum_congr rfl fun i _ ↦ ?_)
          rw [backwardDiffEnd_eq_sub, idEnd_eq_one, mul_sub, mul_one, pow_succ]
    _ = (idEnd R k - rightShiftEnd R k ^ (j + 1)) (sumBasisElem R k) := by
          refine congr_arg (fun T : Module.End R (fibonacciSpace R k) ↦ T (sumBasisElem R k)) ?_
          have htel := Finset.sum_range_sub' (fun i ↦ rightShiftEnd R k ^ i) (j + 1)
          rw [pow_zero, ← idEnd_eq_one] at htel; exact htel

/-- Pointwise difference formula `S_n - S_{n - j - 1} = (k - 1) * B^{(j)}_n` for `0 ≤ j < k`
(`2 ≤ k`). -/
theorem sumBasisSeq_sub_shift_eq_mul_basisSeq {R : Type*} [CommRing R] {k j : ℕ}
    (hk : 2 ≤ k) (hjk : j < k) (n : ℤ) :
    sumBasisSeq R k n - sumBasisSeq R k (n - (j : ℤ) - 1) =
      ((k : R) - 1) * basisSeq R k j n := by
  have h := congr_arg (fun Y : fibonacciSpace R k ↦ (Y : ℤ → R) n)
    (idEnd_sub_rightShiftEnd_pow_sumBasisElem (R := R) hk hjk)
  simp only [LinearMap.sub_apply, Submodule.coe_sub, Pi.sub_apply, coe_idEnd_apply,
    coe_sumBasisElem, coe_rightShiftEnd_pow, Nat.cast_add, Nat.cast_one, Submodule.coe_smul,
    Pi.smul_apply, coe_basisElem, smul_eq_mul] at h
  rwa [show n - ((j : ℤ) + 1) = n - (j : ℤ) - 1 by ring, Nat.cast_sub (by omega : 1 ≤ k),
    Nat.cast_one] at h

end BasisRelations

/-! ### Canonical bridges to `LinearRecurrence` and `Int.kGenSeq` / `Int.kGenFib` -/

section CanonicalBridges

open PaperLib

private lemma isSolution_kGenFibRecurrence_map_eval_iff {R : Type*} [CommRing R] {k : ℕ}
    {u : ℕ → R} :
    ((LinearRecurrence.kGenFibRecurrence k).map (Int.castRingHom R)).IsSolution u ↔
      ∀ n : ℕ, u (n + k) = ∑ i : Fin k, u (n + i) :=
  forall_congr' fun _ ↦ by
    rw [LinearRecurrence.map_def, LinearRecurrence.kGenFibRecurrence_def]; simp

/-- Two-sided order-`k` Fibonacci sequences are precisely those sequences whose forward rays
`m ↦ F (c + m)` solve `(LinearRecurrence.kGenFibRecurrence k).map (Int.castRingHom R)`. -/
theorem isSolution_kGenFibRecurrence_map_iff {R : Type*} [CommRing R] {k : ℕ} (hk : 2 ≤ k)
    {F : ℤ → R} :
    IsFibonacciSeq k F ↔
      ∀ c : ℤ,
        ((LinearRecurrence.kGenFibRecurrence k).map (Int.castRingHom R)).IsSolution
          (fun m : ℕ ↦ F (c + (m : ℤ))) := by
  have hk0 : 0 < k := Nat.zero_lt_of_lt hk
  simp_rw [isSolution_kGenFibRecurrence_map_eval_iff]
  refine ⟨fun hF c n ↦ ?_, fun hsol n ↦ ?_⟩
  · rw [hF.apply (c + ((n + k : ℕ) : ℤ))]
    refine Finset.sum_bij (fun j hj ↦ ⟨k - j, by rw [Finset.mem_Icc] at hj; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ hj₁ _ hj₂ h ↦ by
        rw [Finset.mem_Icc] at hj₁ hj₂; have hv := congr_arg Fin.val h; dsimp at hv; omega)
      (fun i _ ↦ ⟨k - i.1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Fin.ext (by dsimp; omega)⟩)
      fun j hj ↦ by rw [Finset.mem_Icc] at hj; congr 1; dsimp; omega
  · have h0 := hsol (n - (k : ℤ)) 0
    rw [zero_add, show n - (k : ℤ) + (k : ℤ) = n by ring] at h0; rw [h0]
    refine Finset.sum_bij (fun i _ ↦ k - i.1)
      (fun i _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (fun _ _ _ _ h ↦ Fin.ext (by omega))
      (fun j hj ↦ ⟨⟨k - j, by rw [Finset.mem_Icc] at hj; omega⟩, Finset.mem_univ _, by
        rw [Finset.mem_Icc] at hj; dsimp; omega⟩)
      fun _ _ ↦ by congr 1; omega

/-- `R`-linear isomorphism between `fibonacciSpace R k` and the one-sided solution space of
`(LinearRecurrence.kGenFibRecurrence k).map (Int.castRingHom R)`. -/
noncomputable def fibonacciSpaceSolSpaceEquiv (R : Type*) [CommRing R] {k : ℕ} (hk : 2 ≤ k) :
    fibonacciSpace R k ≃ₗ[R]
      ((LinearRecurrence.kGenFibRecurrence k).map (Int.castRingHom R)).solSpace where
  toFun F := ⟨fun m : ℕ ↦ F.1 (m : ℤ), (LinearRecurrence.is_sol_iff_mem_solSpace _ _).mp (by
    simpa using (isSolution_kGenFibRecurrence_map_iff (R := R) hk).mp F.2 0)⟩
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  invFun u := ⟨fun n : ℤ ↦ extendInit k (fun i : Fin k ↦ u.1 i.1) n,
    isFibonacciSeq_extendInit k (fun i : Fin k ↦ u.1 i.1)⟩
  left_inv F := ext_fibonacciSpace fun j hj ↦
    extendInit_natCast_of_lt (fun i : Fin k ↦ F.1 (i.1 : ℤ)) (n := j) hj
  right_inv u := by
    refine Subtype.ext (funext fun m ↦ ?_); dsimp only
    have hv := isSolution_kGenFibRecurrence_map_eval_iff.mp (by
      simpa using (isSolution_kGenFibRecurrence_map_iff (R := R) hk).mp
        (isFibonacciSeq_extendInit k (fun i : Fin k ↦ u.1 i.1)) 0)
    have hu := isSolution_kGenFibRecurrence_map_eval_iff.mp u.2
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      by_cases hm : m < k
      · exact extendInit_natCast_of_lt (fun i : Fin k ↦ u.1 i.1) hm
      · obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = n + k := ⟨m - k, by omega⟩
        rw [hv n, hu n]; exact Finset.sum_congr rfl fun i _ ↦ ih (n + i.1) (by omega)

/-- Over `ℤ`, `extendInit k init` agrees with `Int.kGenSeq` shifted by `k - 2`. -/
theorem extendInit_int_eq_kGenSeq {k : ℕ} (hk : 2 ≤ k) (init : Fin k → ℤ) (n : ℤ) :
    extendInit k init n = Int.kGenSeq k init (n - ((k : ℤ) - 2)) := by
  let v : ℤ → ℤ := fun m ↦ Int.kGenSeq k init (m - ((k : ℤ) - 2))
  have hv : IsFibonacciSeq k v := fun m ↦ by
    dsimp [v]; rw [Int.kGenSeq_eq_sum hk init (m - ((k : ℤ) - 2))]
    refine Finset.sum_bij (fun i _ ↦ i.toNat)
      (fun i hi ↦ by have := Finset.mem_Icc.mp hi; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun i₁ hi₁ i₂ hi₂ _ ↦ by
        have := Finset.mem_Icc.mp hi₁; have := Finset.mem_Icc.mp hi₂; omega)
      (fun j hj ↦ ⟨(j : ℤ), Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hj; omega),
        Int.toNat_natCast j⟩)
      fun i hi ↦ by have := Finset.mem_Icc.mp hi; congr 1; omega
  refine congr_fun (eq_of_isFibonacciSeq_of_eq_init (isFibonacciSeq_extendInit k init) hv ?_) n
  intro j hj; rw [extendInit_natCast_of_lt init hj]; dsimp [v]
  let i : Fin k := ⟨j, hj⟩
  rw [show (j : ℤ) - ((k : ℤ) - 2) = (i : ℤ) + 2 - (k : ℤ) by dsimp [i]; omega,
    Int.kGenSeq_init hk init i]

/-- Bridge identifying `basisSeq R k (k - 1)` with `Int.kGenFib k` shifted by `k - 2`. -/
theorem basisSeq_last_eq_kGenFib (R : Type*) [Ring R] {k : ℕ} (hk : 2 ≤ k) (n : ℤ) :
    basisSeq R k (k - 1) n = (Int.kGenFib k (n - ((k : ℤ) - 2)) : R) := by
  have hZ : basisSeq ℤ k (k - 1) n = Int.kGenFib k (n - ((k : ℤ) - 2)) := by
    have hlt : k - 1 < k := by omega
    rw [basisSeq_def, basisElem, dite_eq_left_of_eq_true (eq_true hlt), coe_initEquiv_symm_apply,
      extendInit_int_eq_kGenSeq hk, Int.kGenFib_def]
    congr 1; ext i; by_cases hi : i = ⟨k - 1, hlt⟩
    · subst hi; simp [Pi.single_eq_same, show k - 1 + 1 = k by omega]
    · rw [Pi.single_eq_of_ne hi,
        ite_eq_right_iff.mpr fun h ↦ absurd h fun hEq ↦ hi (Fin.ext (by dsimp; omega))]
  rw [← intCast_basisSeq R k (k - 1) n, hZ]

/-- Bridge identifying `basisSeq R k 0` with `Int.kGenFib k` shifted by `k - 1`. -/
theorem basisSeq_zero_eq_kGenFib (R : Type*) [Ring R] {k : ℕ} (hk : 2 ≤ k) (n : ℤ) :
    basisSeq R k 0 n = (Int.kGenFib k (n - ((k : ℤ) - 1)) : R) := by
  have hZ : basisSeq ℤ k 0 n = Int.kGenFib k (n - ((k : ℤ) - 1)) := by
    rw [basisSeq_zero_eq_basisSeq_last_sub_one (R := ℤ) hk n, basisSeq_last_eq_kGenFib ℤ hk (n - 1),
      Int.cast_id, show n - 1 - ((k : ℤ) - 2) = n - ((k : ℤ) - 1) by ring]
  rw [← intCast_basisSeq R k 0 n, hZ]

/-- Bridge expressing `basisSeq R k j` (`0 ≤ j < k`) as a partial sum of shifted `Int.kGenFib k`. -/
theorem basisSeq_eq_sum_kGenFib (R : Type*) [CommRing R] {k j : ℕ} (hk : 2 ≤ k) (hj : j < k)
    (n : ℤ) :
    basisSeq R k j n =
      ∑ i ∈ Finset.range (j + 1), (Int.kGenFib k (n - ((k : ℤ) - 1) - (i : ℤ)) : R) := by
  rw [basisSeq_eq_sum_basisSeq_zero hk hj n]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [basisSeq_zero_eq_kGenFib R hk (n - (i : ℤ)),
      show n - (i : ℤ) - ((k : ℤ) - 1) = n - ((k : ℤ) - 1) - (i : ℤ) by ring]

/-- Bridge identifying `examplePentanacci` with `Int.kGenSeq 5 ![3, 1, 4, 1, 5]` shifted by `3`. -/
theorem examplePentanacci_eq_kGenSeq (n : ℤ) :
    examplePentanacci n = Int.kGenSeq 5 ![3, 1, 4, 1, 5] (n - 3) := by
  rw [examplePentanacci, extendInit_int_eq_kGenSeq (k := 5) (by omega)]; norm_num

/-- `fibonacciSpace R k` is finite-dimensional over any division ring `R`. -/
instance instFiniteDimensionalFibonacciSpace (R : Type*) [DivisionRing R] (k : ℕ) :
    FiniteDimensional R (fibonacciSpace R k) := Module.Finite.equiv (initEquiv R k).symm

/-- Over any field `R`, `fibonacciSpace R k` has `Module.finrank` equal to `k`. -/
theorem finrank_fibonacciSpace (R : Type*) [Field R] (k : ℕ) :
    Module.finrank R (fibonacciSpace R k) = k := by
      rw [(initEquiv R k).finrank_eq, Module.finrank_fin_fun]

/-- The real vector space `fibonacciSpace ℝ k` has `Module.finrank` equal to `k`. -/
theorem finrank_fibonacciSpace_real (k : ℕ) : Module.finrank ℝ (fibonacciSpace ℝ k) = k :=
  finrank_fibonacciSpace ℝ k

/-- The complex vector space `fibonacciSpace ℂ k` has `Module.finrank` equal to `k`. -/
theorem finrank_fibonacciSpace_complex (k : ℕ) : Module.finrank ℂ (fibonacciSpace ℂ k) = k :=
  finrank_fibonacciSpace ℂ k

/-- Characterization of `sumBasisElem R k` as `(initEquiv R k).symm (fun _ ↦ 1)`. -/
theorem sumBasisElem_eq_initEquiv_symm_const_one (R : Type*) [Ring R] (k : ℕ) :
    sumBasisElem R k = (initEquiv R k).symm (fun _ ↦ 1) := ext_fibonacciSpace fun j hj ↦ by
  rw [coe_sumBasisElem, sumBasisSeq_natCast_of_lt hj, coe_initEquiv_symm_apply,
    extendInit_natCast_of_lt _ hj]

/-- Intended-domain non-vacuity witness for `fibonacciSpace K k` (`2 ≤ k`, `CharZero K`). -/
theorem nonempty_nontrivial_fibonacciSpace (K : Type*) [Field K] [CharZero K] {k : ℕ} (hk : 2 ≤ k) :
    Nontrivial (fibonacciSpace K k) ∧ Module.finrank K (fibonacciSpace K k) = k ∧
      Function.Bijective (forwardDiffEnd K k) ∧ Function.Bijective (backwardDiffEnd K k) := by
  have hne : (0 : fibonacciSpace K k) ≠ sumBasisElem K k := fun h ↦ by
    have h0 := congr_arg (fun Y : fibonacciSpace K k ↦ Y.1 0) h
    simp only [ZeroMemClass.coe_zero, Pi.zero_apply, coe_sumBasisElem] at h0
    have h1 := sumBasisSeq_natCast_of_lt (R := K) (Nat.zero_lt_of_lt hk)
    rw [Nat.cast_zero, ← h0] at h1; exact zero_ne_one h1
  exact ⟨⟨⟨0, sumBasisElem K k, hne⟩⟩, finrank_fibonacciSpace K k,
    bijective_forwardDiffEnd K hk, bijective_backwardDiffEnd K hk⟩

end CanonicalBridges

end Papers.arxiv_2304_02871
