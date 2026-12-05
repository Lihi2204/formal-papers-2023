module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. V. Razumov, "On Poincar\'e-Birkhoff-Witt
   basis of quantum general linear superalgebra", arXiv:2301.08574 (v1),
   https://arxiv.org/abs/2301.08574. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.MonoidAlgebra.Grading
public import Papers.arxiv_2301_08574.Basic
public import Papers.arxiv_2301_08574.RootSystem

import Mathlib.Tactic
import TauCeti.Algebra.DirectSum.Internal

/-!
# Root Lattice `Q` and `Q`-Grading of the Free Algebra

This module formalizes the root lattice `Q = ⊕_{k=1}^{M+N-1} ℤ α_k`, its integer bilinear form,
`ZMod 2`-parity homomorphism, strict lattice order `rootLt`, and the canonical `Q`-grading on the
free algebra `FreeAlgebra ℂ (UqGen M N)`.

## Main declarations

- `RootLattice`, `simpleLatticeRoot`, `latticePosRoot`, `rootToWeight`: the root lattice `Q` and
  its injective embedding `Q →+ k^*`.
- `rootBilin`, `rootParity`, `rootLt`: bilinear pairing, parity `[·] : Q →+ ZMod 2`, and partial
  order `≺` on `Q` equivalent to `ltWeight` under `rootToWeight`.
- `UqGen`, `uqGenDeg`, `freeQGrade`, `instGradedAlgebraFreeQGrade`: Drinfeld–Jimbo generators
  and the `Q`-graded algebra structure on `FreeAlgebra ℂ (UqGen M N)`.

## Source correspondence

- `arXiv.tex`, Section 3 (lines 162–182).

## Formalization Notes

- None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2301_08574

/-- The root lattice `Q = ⊕_{k=1}^{M+N-1} ℤ α_k`. -/
abbrev RootLattice (M N : ℕ) : Type := Fin (M + N - 1) → ℤ

/-- Simple lattice root `α_k` in `Q`. -/
def simpleLatticeRoot {M N : ℕ} (k : Fin (M + N - 1)) : RootLattice M N :=
  Pi.single k 1

theorem simpleLatticeRoot_def {M N : ℕ} (k : Fin (M + N - 1)) :
    simpleLatticeRoot k = (Pi.single k 1 : RootLattice M N) := rfl

@[simp] theorem simpleLatticeRoot_apply {M N : ℕ} (k r : Fin (M + N - 1)) :
    simpleLatticeRoot k r = if r = k then 1 else 0 := by
  simp [simpleLatticeRoot, Pi.single_apply]

/-- Positive lattice root `α_{ij} = ∑_{k=i}^{j-1} α_k` in `Q`. -/
def latticePosRoot {M N : ℕ} (i j : Fin (M + N)) : RootLattice M N :=
  fun k ↦ if i.val ≤ k.val ∧ k.val < j.val then 1 else 0

theorem latticePosRoot_def {M N : ℕ} (i j : Fin (M + N)) (k : Fin (M + N - 1)) :
    latticePosRoot i j k = if i.val ≤ k.val ∧ k.val < j.val then 1 else 0 := rfl

@[simp] theorem latticePosRoot_succ {M N : ℕ} (k : Fin (M + N - 1)) :
    latticePosRoot (⟨k.val, by omega⟩ : Fin (M + N)) ⟨k.val + 1, by omega⟩ =
      simpleLatticeRoot k := by
  ext r
  rw [latticePosRoot_def, simpleLatticeRoot_apply]
  dsimp only
  by_cases hr : r = k
  · subst hr
    simp
  · have hnot : ¬ (k.val ≤ r.val ∧ r.val < k.val + 1) := by
      intro ⟨ha, hb⟩; exact hr (Fin.ext (by omega))
    simp only [hnot, hr, ↓reduceIte]

theorem latticePosRoot_add_succ {M N : ℕ} {i j : Fin (M + N)} (hij : i < j)
    (hj : j.val + 1 < M + N) :
    latticePosRoot i j + simpleLatticeRoot ⟨j.val, by omega⟩ =
      latticePosRoot i ⟨j.val + 1, hj⟩ := by
  ext k
  rw [Pi.add_apply, latticePosRoot_def, simpleLatticeRoot_apply, latticePosRoot_def]
  dsimp only
  have hij' : i.val < j.val := hij
  by_cases hk : k = ⟨j.val, by omega⟩
  · subst hk
    dsimp only
    have hle : i.val ≤ j.val := hij'.le
    simp [hle]
  · have hne : k.val ≠ j.val := fun heq ↦ hk (Fin.ext heq)
    by_cases h1 : i.val ≤ k.val ∧ k.val < j.val
    · have h3 : i.val ≤ k.val ∧ k.val < j.val + 1 := ⟨h1.1, by omega⟩
      simp only [h1, hk, h3, ↓reduceIte, add_zero]
    · have h3 : ¬ (i.val ≤ k.val ∧ k.val < j.val + 1) := by omega
      simp only [h1, hk, h3, ↓reduceIte, add_zero]

/-- Canonical embedding `Q →+ k^*`. -/
noncomputable def rootToWeight (M N : ℕ) :
    RootLattice M N →+ Module.Dual ℂ (Cartan M N) where
  toFun c := ∑ k : Fin (M + N - 1), (c k : ℂ) • simpleRoot M N k
  map_zero' := by simp
  map_add' a b := by
    simp only [Pi.add_apply, Int.cast_add, add_smul, Finset.sum_add_distrib]

theorem rootToWeight_apply (M N : ℕ) (c : RootLattice M N) :
    rootToWeight M N c = ∑ k : Fin (M + N - 1), (c k : ℂ) • simpleRoot M N k := rfl

@[simp] theorem rootToWeight_simple (M N : ℕ) (k : Fin (M + N - 1)) :
    rootToWeight M N (simpleLatticeRoot k) = simpleRoot M N k := by
  simp [rootToWeight, simpleLatticeRoot, Pi.single_apply]

theorem rootToWeight_latticePosRoot (M N : ℕ) {i j : Fin (M + N)} (hij : i < j) :
    rootToWeight M N (latticePosRoot i j) = rootVec M N i j := by
  rw [rootVec_eq_sum_simpleRoot M N hij, rootToWeight_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [latticePosRoot_def]
  split_ifs with hk <;> simp

private theorem rootToWeight_cartanUnit (M N : ℕ) (c : RootLattice M N) (m : Fin (M + N)) :
    rootToWeight M N c (cartanUnit M N m) =
      ((if h : m.val < M + N - 1 then c ⟨m.val, h⟩ else 0) -
        (if h : 0 < m.val then c ⟨m.val - 1, by omega⟩ else 0) : ℤ) := by
  rw [rootToWeight_apply]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, simpleRoot_apply,
    coe_cartanUnit, matUnit_apply, Int.cast_sub]
  have hsum : (∑ k : Fin (M + N - 1), (c k : ℂ) *
      ((if m = (⟨k.val, by omega⟩ : Fin (M + N)) ∧
          m = (⟨k.val, by omega⟩ : Fin (M + N)) then (1 : ℂ) else 0) -
       (if m = (⟨k.val + 1, by omega⟩ : Fin (M + N)) ∧
          m = (⟨k.val + 1, by omega⟩ : Fin (M + N)) then 1 else 0))) =
      (∑ k : Fin (M + N - 1), (if k.val = m.val then (c k : ℂ) else 0)) -
        (∑ k : Fin (M + N - 1), (if k.val + 1 = m.val then (c k : ℂ) else 0)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h1 : (m = (⟨k.val, by omega⟩ : Fin (M + N)) ∧
        m = (⟨k.val, by omega⟩ : Fin (M + N))) ↔ k.val = m.val := by
      simp [Fin.ext_iff, eq_comm]
    have h2 : (m = (⟨k.val + 1, by omega⟩ : Fin (M + N)) ∧
        m = (⟨k.val + 1, by omega⟩ : Fin (M + N))) ↔ k.val + 1 = m.val := by
      simp [Fin.ext_iff, eq_comm]
    simp only [h1, h2]
    split_ifs <;> ring
  rw [hsum]
  have hA : (∑ k : Fin (M + N - 1), if k.val = m.val then (c k : ℂ) else 0) =
      if h : m.val < M + N - 1 then (c ⟨m.val, h⟩ : ℂ) else 0 := by
    split_ifs with hm
    · rw [Finset.sum_eq_single ⟨m.val, hm⟩]
      · simp
      · intro k _ hk
        split_ifs with heq
        · exact absurd (Fin.ext heq) hk
        · rfl
      · intro hm'; exact absurd (Finset.mem_univ _) hm'
    · refine Finset.sum_eq_zero fun k _ ↦ ?_
      split_ifs with hk
      · omega
      · rfl
  have hB : (∑ k : Fin (M + N - 1), if k.val + 1 = m.val then (c k : ℂ) else 0) =
      if h : 0 < m.val then (c ⟨m.val - 1, by omega⟩ : ℂ) else 0 := by
    split_ifs with hm
    · rw [Finset.sum_eq_single ⟨m.val - 1, by omega⟩]
      · simp [Nat.sub_add_cancel hm]
      · intro k _ hk
        split_ifs with heq
        · exact absurd (Fin.ext (by dsimp; omega)) hk
        · rfl
      · intro hm'; exact absurd (Finset.mem_univ _) hm'
    · refine Finset.sum_eq_zero fun k _ ↦ ?_
      split_ifs with hk
      · omega
      · rfl
  rw [hA, hB]
  by_cases hm1 : m.val < M + N - 1 <;> by_cases hm2 : 0 < m.val <;>
    simp [hm1, hm2]

/-- Injectivity of `rootToWeight M N : Q →+ k^*`. -/
theorem rootToWeight_injective (M N : ℕ) : Function.Injective (rootToWeight M N) := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  have hzero : ∀ n : ℕ, ∀ hn : n < M + N - 1, c ⟨n, hn⟩ = 0 := by
    intro n
    induction n with
    | zero =>
      intro hn
      have h0 := rootToWeight_cartanUnit M N c ⟨0, by omega⟩
      rw [hc, LinearMap.zero_apply] at h0
      simp only [hn, ↓reduceDIte, lt_self_iff_false, sub_zero] at h0
      exact Int.cast_eq_zero.mp h0.symm
    | succ n ih =>
      intro hn
      have hn' : n < M + N - 1 := by omega
      have h1 := rootToWeight_cartanUnit M N c ⟨n + 1, by omega⟩
      rw [hc, LinearMap.zero_apply] at h1
      have hm0 : (0 : ℕ) < n + 1 := Nat.succ_pos n
      simp only [hn, ↓reduceDIte, hm0, Nat.add_sub_cancel, ih hn', sub_zero] at h1
      exact Int.cast_eq_zero.mp h1.symm
  ext k
  exact hzero k.val k.isLt

/-- Integer-valued bilinear form on `RootLattice M N`. -/
def rootBilin (M N : ℕ) (α β : RootLattice M N) : ℤ :=
  ∑ i : Fin (M + N),
    dIdx M i *
      ((if h : 0 < i.val then α ⟨i.val - 1, by omega⟩ else 0) -
        (if h : i.val < M + N - 1 then α ⟨i.val, h⟩ else 0)) *
      ((if h : 0 < i.val then β ⟨i.val - 1, by omega⟩ else 0) -
        (if h : i.val < M + N - 1 then β ⟨i.val, h⟩ else 0))

theorem rootBilin_def (M N : ℕ) (α β : RootLattice M N) :
    rootBilin M N α β =
      ∑ i : Fin (M + N),
        dIdx M i *
          ((if h : 0 < i.val then α ⟨i.val - 1, by omega⟩ else 0) -
            (if h : i.val < M + N - 1 then α ⟨i.val, h⟩ else 0)) *
          ((if h : 0 < i.val then β ⟨i.val - 1, by omega⟩ else 0) -
            (if h : i.val < M + N - 1 then β ⟨i.val, h⟩ else 0)) := rfl

/-- Compatibility of `rootBilin` with `bilinForm` under `rootToWeight`. -/
theorem bilinForm_rootToWeight (M N : ℕ) (α β : RootLattice M N) :
    bilinForm M N (rootToWeight M N α) (rootToWeight M N β) = (rootBilin M N α β : ℂ) := by
  simp only [bilinForm_apply, rootBilin, Int.cast_sum, Int.cast_mul, Int.cast_sub,
    rootToWeight_cartanUnit]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> ring

theorem rootBilin_comm (M N : ℕ) (α β : RootLattice M N) :
    rootBilin M N α β = rootBilin M N β α := by
  simp only [rootBilin]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

theorem rootBilin_neg_left (M N : ℕ) (α β : RootLattice M N) :
    rootBilin M N (-α) β = -rootBilin M N α β := by
  have h := bilinForm_rootToWeight M N (-α) β
  rw [map_neg, map_neg, LinearMap.neg_apply, bilinForm_rootToWeight] at h
  have h' : (rootBilin M N (-α) β : ℂ) = ((-rootBilin M N α β : ℤ) : ℂ) := by
    rw [Int.cast_neg]
    exact h.symm
  exact Int.cast_inj.mp h'

theorem rootBilin_neg_right (M N : ℕ) (α β : RootLattice M N) :
    rootBilin M N α (-β) = -rootBilin M N α β := by
  rw [rootBilin_comm, rootBilin_neg_left, rootBilin_comm]

@[simp] theorem rootBilin_neg_neg (M N : ℕ) (α β : RootLattice M N) :
    rootBilin M N (-α) (-β) = rootBilin M N α β := by
  rw [rootBilin_neg_left, rootBilin_neg_right, neg_neg]

theorem rootBilin_add_left (M N : ℕ) (α₁ α₂ β : RootLattice M N) :
    rootBilin M N (α₁ + α₂) β = rootBilin M N α₁ β + rootBilin M N α₂ β := by
  have h := bilinForm_rootToWeight M N (α₁ + α₂) β
  rw [map_add, map_add, LinearMap.add_apply, bilinForm_rootToWeight,
    bilinForm_rootToWeight] at h
  exact Int.cast_inj.mp (by rw [← h, Int.cast_add])

theorem rootBilin_add_right (M N : ℕ) (α β₁ β₂ : RootLattice M N) :
    rootBilin M N α (β₁ + β₂) = rootBilin M N α β₁ + rootBilin M N α β₂ := by
  rw [rootBilin_comm, rootBilin_add_left, rootBilin_comm M N α β₁, rootBilin_comm M N α β₂]

@[simp] theorem rootBilin_zero_left (M N : ℕ) (β : RootLattice M N) :
    rootBilin M N 0 β = 0 := by
  have h := bilinForm_rootToWeight M N 0 β
  rw [map_zero, map_zero, LinearMap.zero_apply] at h
  exact Int.cast_inj.mp (h.symm.trans Int.cast_zero.symm)

@[simp] theorem rootBilin_zero_right (M N : ℕ) (α : RootLattice M N) :
    rootBilin M N α 0 = 0 := by
  rw [rootBilin_comm, rootBilin_zero_left]

/-- Compatibility of `rootBilin` on `latticePosRoot` with `bilinForm` on `rootVec`. -/
theorem rootBilin_latticePosRoot (M N : ℕ) {i j m n : Fin (M + N)}
    (hij : i < j) (hmn : m < n) :
    (rootBilin M N (latticePosRoot i j) (latticePosRoot m n) : ℂ) =
      bilinForm M N (rootVec M N i j) (rootVec M N m n) := by
  rw [← bilinForm_rootToWeight, rootToWeight_latticePosRoot M N hij,
    rootToWeight_latticePosRoot M N hmn]

/-- `(α_i | α_i) = d_i + d_{i+1}` in `RootLattice M N`. -/
theorem rootBilin_simple_self (M N : ℕ) (i : Fin (M + N - 1)) :
    rootBilin M N (simpleLatticeRoot i) (simpleLatticeRoot i) =
      dIdx M (⟨i.val, by omega⟩ : Fin (M + N)) +
        dIdx M (⟨i.val + 1, by omega⟩ : Fin (M + N)) := by
  refine (Int.cast_inj (α := ℂ)).mp ?_
  rw [← bilinForm_rootToWeight, rootToWeight_simple, simpleRoot_def,
    bilin_bfb_self (M := M) (N := N)]
  · simp only [Int.cast_add]
  · simp [Fin.lt_def]

/-- `(α_i | α_i) ≠ 0` iff `i` is not the odd simple root `M` (`i.val + 1 ≠ M`). -/
theorem rootBilin_simple_self_ne_zero_iff (M N : ℕ) (i : Fin (M + N - 1)) :
    rootBilin M N (simpleLatticeRoot i) (simpleLatticeRoot i) ≠ 0 ↔ i.val + 1 ≠ M := by
  rw [rootBilin_simple_self]
  by_cases h1 : i.val < M <;> by_cases h2 : i.val + 1 < M
  · rw [dIdx_of_lt h1, dIdx_of_lt h2]; omega
  · have heq : i.val + 1 = M := by omega
    rw [dIdx_of_lt h1, dIdx_of_le (Nat.not_lt.mp h2)]; simp [heq]
  · exfalso; omega
  · have hne : i.val + 1 ≠ M := by omega
    rw [dIdx_of_le (Nat.not_lt.mp h1), dIdx_of_le (Nat.not_lt.mp h2)]; omega

/-- Explicit formula for `(α_i | α_j)` on simple roots. -/
theorem rootBilin_simple (M N : ℕ) (i j : Fin (M + N - 1)) :
    rootBilin M N (simpleLatticeRoot i) (simpleLatticeRoot j) =
      if i = j then
        dIdx M (⟨i.val, by omega⟩ : Fin (M + N)) +
          dIdx M (⟨i.val + 1, by omega⟩ : Fin (M + N))
      else if i.val + 1 = j.val then -dIdx M (⟨j.val, by omega⟩ : Fin (M + N))
      else if j.val + 1 = i.val then -dIdx M (⟨i.val, by omega⟩ : Fin (M + N))
      else 0 := by
  refine (Int.cast_inj (α := ℂ)).mp ?_
  rw [← bilinForm_rootToWeight, rootToWeight_simple, rootToWeight_simple, simpleRoot_def,
    simpleRoot_def, bilinForm_rootVec (M := M) (N := N)]
  by_cases hij : i = j
  · subst hij; simp [Fin.ext_iff, Int.cast_add]
  · have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
    by_cases h1 : i.val + 1 = j.val
    · have h2 : i.val ≠ j.val + 1 := by omega
      simp [hij, h1, hne, h2, Fin.ext_iff]
    · by_cases h2 : j.val + 1 = i.val
      · simp [hij, h1, h2, hne, Fin.ext_iff]
      · have h2' : i.val ≠ j.val + 1 := fun h ↦ h2 h.symm
        simp [hij, h1, h2, h2', hne, Fin.ext_iff]

/-- Characterization of `(α_i | α_j) = 0` for simple roots. -/
theorem rootBilin_simple_eq_zero_iff (M N : ℕ) (i j : Fin (M + N - 1)) :
    rootBilin M N (simpleLatticeRoot i) (simpleLatticeRoot j) = 0 ↔
      (i = j ∧ i.val + 1 = M) ∨
        (i ≠ j ∧ i.val + 1 ≠ j.val ∧ j.val + 1 ≠ i.val) := by
  by_cases hij : i = j
  · subst hij
    have hne := (rootBilin_simple_self_ne_zero_iff M N i).not
    push Not at hne
    simp [hne]
  · rw [rootBilin_simple]
    by_cases h1 : i.val + 1 = j.val
    · simp [hij, h1, dIdx_ne_zero]
    · by_cases h2 : j.val + 1 = i.val
      · simp [hij, h1, h2, dIdx_ne_zero]
      · simp [hij, h1, h2]

/-- `ZMod 2`-parity homomorphism `[·] : Q →+ ZMod 2`, evaluating the coefficient of the unique
odd simple root `α_M`. -/
def rootParity (M N : ℕ) : RootLattice M N →+ ZMod 2 where
  toFun c := ∑ k : Fin (M + N - 1), if k.val + 1 = M then (c k : ZMod 2) else 0
  map_zero' := by simp
  map_add' a b := by
    simp only [Pi.add_apply, Int.cast_add]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> simp

theorem rootParity_apply (M N : ℕ) (c : RootLattice M N) :
    rootParity M N c = ∑ k : Fin (M + N - 1), if k.val + 1 = M then (c k : ZMod 2) else 0 := rfl

@[simp] theorem rootParity_simple {M N : ℕ} (k : Fin (M + N - 1)) :
    rootParity M N (simpleLatticeRoot k) = if k.val + 1 = M then 1 else 0 := by
  rw [rootParity_apply, Finset.sum_eq_single k]
  · simp [simpleLatticeRoot_apply]
  · intro r _ hr
    simp [simpleLatticeRoot_apply, hr]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

@[simp] theorem rootParity_neg (M N : ℕ) (c : RootLattice M N) :
    rootParity M N (-c) = rootParity M N c := by
  rw [map_neg]
  rcases Superalgebra.eq_zero_or_eq_one (rootParity M N c) with h | h <;> rw [h] <;> decide

theorem rootParity_simple_mul_eq_zero_of_ne {M N : ℕ} {i j : Fin (M + N - 1)} (hij : i ≠ j) :
    rootParity M N (simpleLatticeRoot i) * rootParity M N (simpleLatticeRoot j) = 0 := by
  rw [rootParity_simple, rootParity_simple]
  by_cases hi : i.val + 1 = M
  · have hj : j.val + 1 ≠ M := fun h ↦ hij (Fin.ext (by omega))
    simp [hi, hj]
  · simp [hi]


/-- Parity of a positive root `α_{ij}` equals `[i] + [j]`. -/
theorem rootParity_latticePosRoot {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    {i j : Fin (M + N)} (hij : i < j) :
    rootParity M N (latticePosRoot i j) = parityIdx M i + parityIdx M j := by
  have hk_lt : M - 1 < M + N - 1 := by omega
  let kM : Fin (M + N - 1) := ⟨M - 1, hk_lt⟩
  rw [rootParity_apply, Finset.sum_eq_single kM]
  · have hM1 : kM.val + 1 = M := by dsimp [kM]; omega
    simp only [hM1, ↓reduceIte, latticePosRoot_def]
    have hij' : i.val < j.val := hij
    by_cases hi : i.val < M <;> by_cases hj : j.val < M
    · have hfalse : ¬ (i.val ≤ kM.val ∧ kM.val < j.val) := by dsimp [kM]; omega
      rw [parityIdx_of_lt hi, parityIdx_of_lt hj, add_zero]
      simp [hfalse]
    · have hj' : M ≤ j.val := Nat.not_lt.mp hj
      have htrue : i.val ≤ kM.val ∧ kM.val < j.val := by dsimp [kM]; omega
      rw [parityIdx_of_lt hi, parityIdx_of_le hj', zero_add]
      simp [htrue]
    · omega
    · have hi' : M ≤ i.val := Nat.not_lt.mp hi
      have hj' : M ≤ j.val := Nat.not_lt.mp hj
      have hfalse : ¬ (i.val ≤ kM.val ∧ kM.val < j.val) := by dsimp [kM]; omega
      rw [parityIdx_of_le hi', parityIdx_of_le hj']
      simp only [hfalse, ↓reduceIte, Int.cast_zero]
      decide
  · intro r _ hr
    split_ifs with hreq
    · exfalso; apply hr; ext; dsimp [kM]; omega
    · rfl
  · intro hmem
    exact absurd (Finset.mem_univ kM) hmem

/-- Strict root-lattice order `β ≺ α` on `Q` (`β ≠ α ∧ ∀ k, β k ≤ α k`). -/
def rootLt (M N : ℕ) (β α : RootLattice M N) : Prop :=
  β ≠ α ∧ ∀ k : Fin (M + N - 1), β k ≤ α k

theorem rootLt_def (M N : ℕ) (β α : RootLattice M N) :
    rootLt M N β α = (β ≠ α ∧ ∀ k : Fin (M + N - 1), β k ≤ α k) := rfl

theorem zero_rootLt_simple {M N : ℕ} (k : Fin (M + N - 1)) :
    rootLt M N 0 (simpleLatticeRoot k) := by
  refine ⟨?_, fun r ↦ ?_⟩
  · intro h
    have hk := congrFun h k
    simp at hk
  · by_cases hr : r = k <;> simp [hr]

theorem neg_simple_rootLt_zero {M N : ℕ} (k : Fin (M + N - 1)) :
    rootLt M N (-simpleLatticeRoot k) 0 := by
  refine ⟨?_, fun r ↦ ?_⟩
  · intro h
    have hk := congrFun h k
    simp at hk
  · by_cases hr : r = k <;> simp [hr]

theorem rootLt_add {M N : ℕ} {α₁ β₁ α₂ β₂ : RootLattice M N}
    (h₁ : rootLt M N α₁ β₁) (h₂ : rootLt M N α₂ β₂) :
    rootLt M N (α₁ + α₂) (β₁ + β₂) := by
  refine ⟨?_, fun k ↦ add_le_add (h₁.2 k) (h₂.2 k)⟩
  intro h
  have hsum : ∑ k : Fin (M + N - 1), (β₁ k - α₁ k) = 0 := by
    have h0 : ∑ k : Fin (M + N - 1), ((β₁ k - α₁ k) + (β₂ k - α₂ k)) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hk := congrFun h k
      simp only [Pi.add_apply] at hk
      omega
    rw [Finset.sum_add_distrib] at h0
    have hge1 : 0 ≤ ∑ k : Fin (M + N - 1), (β₁ k - α₁ k) :=
      Finset.sum_nonneg fun k _ ↦ sub_nonneg.mpr (h₁.2 k)
    have hge2 : 0 ≤ ∑ k : Fin (M + N - 1), (β₂ k - α₂ k) :=
      Finset.sum_nonneg fun k _ ↦ sub_nonneg.mpr (h₂.2 k)
    omega
  apply h₁.1
  ext k
  have hk_nonneg : ∀ r : Fin (M + N - 1), 0 ≤ β₁ r - α₁ r := fun r ↦ sub_nonneg.mpr (h₁.2 r)
  have hk := (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ hk_nonneg r).mp hsum k
    (Finset.mem_univ k)
  omega

theorem zero_rootLt_latticePosRoot {M N : ℕ} {i j : Fin (M + N)} (hij : i < j) :
    rootLt M N 0 (latticePosRoot i j) := by
  refine ⟨?_, fun k ↦ ?_⟩
  · intro h
    have hk := congrFun h ⟨i.val, by omega⟩
    have hij' : i.val < j.val := hij
    simp [latticePosRoot_def, hij'] at hk
  · rw [latticePosRoot_def]
    split_ifs <;> norm_num

theorem neg_latticePosRoot_rootLt_zero {M N : ℕ} {i j : Fin (M + N)} (hij : i < j) :
    rootLt M N (-latticePosRoot i j) 0 := by
  refine ⟨?_, fun k ↦ ?_⟩
  · intro h
    have hk := congrFun h ⟨i.val, by omega⟩
    have hij' : i.val < j.val := hij
    simp [latticePosRoot_def, hij'] at hk
  · rw [Pi.neg_apply, latticePosRoot_def]
    split_ifs <;> norm_num

theorem rootLt_neg_iff {M N : ℕ} (α β : RootLattice M N) :
    rootLt M N (-β) (-α) ↔ rootLt M N α β := by
  refine ⟨fun ⟨hne, hle⟩ ↦ ⟨fun h ↦ hne (congrArg Neg.neg h.symm), fun k ↦ ?_⟩,
    fun ⟨hne, hle⟩ ↦ ⟨fun h ↦ hne (neg_inj.mp h).symm, fun k ↦ ?_⟩⟩
  · have hk := hle k; change -β k ≤ -α k at hk; omega
  · have hk := hle k; change -β k ≤ -α k; omega

theorem rootLt_zero_add {M N : ℕ} {α β : RootLattice M N}
    (hα : rootLt M N 0 α) (hβ : rootLt M N 0 β) : rootLt M N 0 (α + β) := by
  simpa using rootLt_add hα hβ

theorem rootLt_add_zero {M N : ℕ} {α β : RootLattice M N}
    (hα : rootLt M N α 0) (hβ : rootLt M N β 0) : rootLt M N (α + β) 0 := by
  simpa using rootLt_add hα hβ

theorem rootLt_pos_neg_false {M N : ℕ} {α : RootLattice M N}
    (h1 : rootLt M N 0 α) (h2 : rootLt M N α 0) : False := by
  apply h1.1
  ext k
  have hk1 : (0 : ℤ) ≤ α k := h1.2 k
  have hk2 : α k ≤ 0 := h2.2 k
  change (0 : ℤ) = α k
  omega

/-- Equivalence between `rootLt` on `Q` and `ltWeight` on `k^*`. -/
theorem ltWeight_rootToWeight_iff (M N : ℕ) (α β : RootLattice M N) :
    ltWeight M N (rootToWeight M N α) (rootToWeight M N β) ↔ rootLt M N α β := by
  constructor
  · intro h
    rw [ltWeight_def, ← map_sub] at h
    have hcoeff : ∀ (w : Module.Dual ℂ (Cartan M N)),
        w ∈ AddSubsemigroup.closure (posRoots M N) →
        ∃ d : RootLattice M N, d ≠ 0 ∧ (∀ k, 0 ≤ d k) ∧ rootToWeight M N d = w := by
      intro w hw
      induction hw using AddSubsemigroup.closure_induction with
      | mem _ hx =>
        obtain ⟨i, j, hij, rfl⟩ := hx
        refine ⟨latticePosRoot i j, ?_, fun k ↦ ?_, rootToWeight_latticePosRoot M N hij⟩
        · exact (zero_rootLt_latticePosRoot hij).1.symm
        · rw [latticePosRoot_def]; split_ifs <;> norm_num
      | add x y _ _ hx hy =>
        obtain ⟨dx, hdx0, hdx_ge, rfl⟩ := hx
        obtain ⟨dy, hdy0, hdy_ge, rfl⟩ := hy
        refine ⟨dx + dy, ?_, fun k ↦ add_nonneg (hdx_ge k) (hdy_ge k),
          (rootToWeight M N).map_add dx dy⟩
        intro heq
        apply hdx0
        ext k
        change dx k = 0
        have h1 := hdx_ge k
        have h2 := hdy_ge k
        have hk := congrFun heq k
        simp only [Pi.add_apply, Pi.zero_apply] at hk
        omega
    obtain ⟨d, hd0, hdge, hdw⟩ := hcoeff (rootToWeight M N (β - α)) h
    have hEq := rootToWeight_injective M N hdw
    refine ⟨fun hba ↦ hd0 ?_, fun k ↦ ?_⟩
    · rw [hEq, hba, sub_self]
    · have hk := congrFun hEq k
      simp only [Pi.sub_apply] at hk
      linarith [hdge k]
  · intro ⟨hne, hle⟩
    rw [ltWeight_def]
    have hdiff : rootToWeight M N β - rootToWeight M N α = rootToWeight M N (β - α) :=
      ((rootToWeight M N).map_sub β α).symm
    rw [hdiff]
    have hmem : ∀ (d₀ : RootLattice M N), d₀ ≠ 0 → (∀ k, 0 ≤ d₀ k) →
        rootToWeight M N d₀ ∈ AddSubsemigroup.closure (posRoots M N) := by
      intro d₀ hd0 hdge
      have hS_pos : 0 < ∑ k : Fin (M + N - 1), (d₀ k).toNat := by
        by_contra hS
        have hS0 : (∑ k : Fin (M + N - 1), (d₀ k).toNat) = 0 := by omega
        apply hd0
        ext k
        change d₀ k = 0
        have hk0 := Finset.sum_eq_zero_iff.mp hS0 k (Finset.mem_univ k)
        have hdk := hdge k
        omega
      have hInd : ∀ n : ℕ, 0 < n → ∀ d : RootLattice M N,
          (∀ k, 0 ≤ d k) → (∑ k : Fin (M + N - 1), (d k).toNat) = n →
          rootToWeight M N d ∈ AddSubsemigroup.closure (posRoots M N) := by
        intro n
        induction n with
        | zero => intro h; omega
        | succ n ih =>
          intro _ d hdge hSn
          have hex : ∃ k : Fin (M + N - 1), 0 < (d k).toNat := by
            by_contra hno
            push Not at hno
            have h0 : ∑ r : Fin (M + N - 1), (d r).toNat = 0 :=
              Finset.sum_eq_zero fun r _ ↦ Nat.eq_zero_of_le_zero (hno r)
            omega
          obtain ⟨k, hk⟩ := hex
          by_cases hn0 : n = 0
          · subst hn0
            have hdk1 : d k = 1 := by
              have hle1 : (d k).toNat ≤ 1 := by
                calc (d k).toNat ≤ ∑ r : Fin (M + N - 1), (d r).toNat :=
                      Finset.single_le_sum (f := fun r ↦ (d r).toNat)
                        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
                  _ = 1 := hSn
              have hdk := hdge k
              omega
            have hd_eq : d = simpleLatticeRoot k := by
              ext r
              by_cases hr : r = k
              · subst hr; simp [hdk1]
              · have hsum_rem : (d k).toNat + (d r).toNat ≤ 1 := by
                  have := Finset.add_sum_erase (Finset.univ : Finset (Fin (M + N - 1)))
                    (fun t ↦ (d t).toNat) (Finset.mem_univ k)
                  have hle2 : (d r).toNat ≤ ∑ t ∈ Finset.univ.erase k, (d t).toNat :=
                    Finset.single_le_sum (f := fun t ↦ (d t).toNat)
                      (fun _ _ ↦ Nat.zero_le _)
                      (Finset.mem_erase.mpr ⟨hr, Finset.mem_univ r⟩)
                  omega
                have hdr := hdge r
                simp [simpleLatticeRoot_apply, hr]
                omega
            rw [hd_eq, rootToWeight_simple]
            exact AddSubsemigroup.subset_closure (simpleRoot_mem_posRoots M N k)
          · let d' := d - simpleLatticeRoot k
            have hd'ge : ∀ r, 0 ≤ d' r := fun r ↦ by
              by_cases hr : r = k
              · subst hr; simp only [d', Pi.sub_apply, simpleLatticeRoot_apply, ↓reduceIte]; omega
              · simp only [d', Pi.sub_apply, simpleLatticeRoot_apply, hr, ↓reduceIte, sub_zero]
                exact hdge r
            have hSd' : (∑ r : Fin (M + N - 1), (d' r).toNat) = n := by
              have h1 : ∑ r ∈ Finset.univ.erase k, (d' r).toNat =
                  ∑ r ∈ Finset.univ.erase k, (d r).toNat := by
                refine Finset.sum_congr rfl fun r hr ↦ ?_
                have hrk : r ≠ k := (Finset.mem_erase.mp hr).1
                simp [d', simpleLatticeRoot_apply, hrk]
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), h1]
              have h2 := Finset.add_sum_erase (Finset.univ : Finset (Fin (M + N - 1)))
                (fun r ↦ (d r).toNat) (Finset.mem_univ k)
              have hk' : (d' k).toNat + 1 = (d k).toNat := by
                simp only [d', Pi.sub_apply, simpleLatticeRoot_apply, ↓reduceIte]
                have hdk := hdge k
                omega
              omega
            have hmem' := ih (Nat.pos_of_ne_zero hn0) d' hd'ge hSd'
            have hdeq : d = d' + simpleLatticeRoot k := by simp [d']
            rw [hdeq, map_add, rootToWeight_simple]
            exact AddSubsemigroup.add_mem _ hmem'
              (AddSubsemigroup.subset_closure (simpleRoot_mem_posRoots M N k))
      exact hInd _ hS_pos d₀ hdge rfl
    exact hmem (β - α) (sub_ne_zero.mpr hne.symm) (fun k ↦ sub_nonneg.mpr (hle k))

/-- Generators of the quantum superalgebra `U_q(gl_{M|N})`: `E_i`, `F_i`, and `q^X`. -/
inductive UqGen (M N : ℕ) : Type
  | e : Fin (M + N - 1) → UqGen M N
  | f : Fin (M + N - 1) → UqGen M N
  | k : Cartan M N → UqGen M N

/-- Root-lattice degree assigned to each generator of `U_q(gl_{M|N})`. -/
def uqGenDeg {M N : ℕ} : UqGen M N → RootLattice M N
  | .e i => simpleLatticeRoot i
  | .f i => -simpleLatticeRoot i
  | .k _ => 0

@[simp] theorem uqGenDeg_e {M N : ℕ} (i : Fin (M + N - 1)) :
    uqGenDeg (UqGen.e (M := M) (N := N) i) = simpleLatticeRoot i := rfl

@[simp] theorem uqGenDeg_f {M N : ℕ} (i : Fin (M + N - 1)) :
    uqGenDeg (UqGen.f (M := M) (N := N) i) = -simpleLatticeRoot i := rfl

@[simp] theorem uqGenDeg_k {M N : ℕ} (X : Cartan M N) :
    uqGenDeg (UqGen.k (M := M) (N := N) X) = 0 := rfl

/-- Algebra equivalence identifying `FreeAlgebra ℂ (UqGen M N)` with
`AddMonoidAlgebra ℂ (Additive (FreeMonoid (UqGen M N)))`. -/
noncomputable def freeEquivAddMonoidAlgebra (M N : ℕ) :
    FreeAlgebra ℂ (UqGen M N) ≃ₐ[ℂ] AddMonoidAlgebra ℂ (Additive (FreeMonoid (UqGen M N))) :=
  FreeAlgebra.equivMonoidAlgebraFreeMonoid.trans
    (MonoidAlgebra.toAdditiveAlgEquiv ℂ ℂ (FreeMonoid (UqGen M N)))

theorem freeEquivAddMonoidAlgebra_def (M N : ℕ) :
    freeEquivAddMonoidAlgebra M N =
      FreeAlgebra.equivMonoidAlgebraFreeMonoid.trans
        (MonoidAlgebra.toAdditiveAlgEquiv ℂ ℂ (FreeMonoid (UqGen M N))) := rfl

/-- Additive monoid homomorphism computing the root-lattice degree of a generator word. -/
def wordDegHom (M N : ℕ) : Additive (FreeMonoid (UqGen M N)) →+ RootLattice M N where
  toFun w := (w.toMul.toList.map uqGenDeg).sum
  map_zero' := by simp [toMul_zero]
  map_add' x y := by simp [toMul_add, List.map_append, List.sum_append]

theorem wordDegHom_apply (M N : ℕ) (w : Additive (FreeMonoid (UqGen M N))) :
    wordDegHom M N w = (w.toMul.toList.map uqGenDeg).sum := rfl

/-- Canonical `Q`-grading on the free algebra `FreeAlgebra ℂ (UqGen M N)`. -/
noncomputable def freeQGrade (M N : ℕ) (q : RootLattice M N) :
    Submodule ℂ (FreeAlgebra ℂ (UqGen M N)) :=
  (AddMonoidAlgebra.gradeBy ℂ (wordDegHom M N) q).comap
    (freeEquivAddMonoidAlgebra M N).toLinearMap

theorem freeQGrade_def (M N : ℕ) (q : RootLattice M N) :
    freeQGrade M N q =
      (AddMonoidAlgebra.gradeBy ℂ (wordDegHom M N) q).comap
        (freeEquivAddMonoidAlgebra M N).toLinearMap := rfl

theorem mem_freeQGrade_iff (M N : ℕ) (q : RootLattice M N) (x : FreeAlgebra ℂ (UqGen M N)) :
    x ∈ freeQGrade M N q ↔
      freeEquivAddMonoidAlgebra M N x ∈ AddMonoidAlgebra.gradeBy ℂ (wordDegHom M N) q :=
  Iff.rfl

/-- Internal `Q`-graded algebra structure on `FreeAlgebra ℂ (UqGen M N)`. -/
noncomputable scoped instance instGradedAlgebraFreeQGrade (M N : ℕ) :
    GradedAlgebra (freeQGrade M N) :=
  let e : FreeAlgebra ℂ (UqGen M N) ≃ₐ[ℂ]
      AddMonoidAlgebra ℂ (Additive (FreeMonoid (UqGen M N))) :=
    freeEquivAddMonoidAlgebra M N
  have hInt : DirectSum.IsInternal (freeQGrade M N) := by
    refine TauCeti.DirectSum.isInternal_comap
      (AddMonoidAlgebra.gradeBy ℂ (wordDegHom M N)) (freeQGrade M N)
      e.toLinearMap e.injective (fun _ _ ↦ Iff.rfl) fun i x ↦ ?_
    refine LinearMap.mem_range.mpr ⟨e.symm
      (DirectSum.decompose (AddMonoidAlgebra.gradeBy ℂ (wordDegHom M N)) (e x) i :
        AddMonoidAlgebra ℂ (Additive (FreeMonoid (UqGen M N)))), ?_⟩
    exact e.apply_symm_apply _
  { hInt.chooseDecomposition with
    one_mem := by
      rw [mem_freeQGrade_iff, map_one]
      exact SetLike.one_mem_graded _
    mul_mem := fun {p q x y} hx hy ↦ by
      rw [mem_freeQGrade_iff, map_mul]
      exact SetLike.mul_mem_graded ((mem_freeQGrade_iff M N p x).mp hx)
        ((mem_freeQGrade_iff M N q y).mp hy) }

/-- Each free generator `ι g` lies in `freeQGrade M N (uqGenDeg g)`. -/
theorem ι_mem_freeQGrade {M N : ℕ} (g : UqGen M N) :
    FreeAlgebra.ι ℂ g ∈ freeQGrade M N (uqGenDeg g) := by
  rw [mem_freeQGrade_iff]
  have he : freeEquivAddMonoidAlgebra M N (FreeAlgebra.ι ℂ g) =
      AddMonoidAlgebra.single (Additive.ofMul (FreeMonoid.of g)) (1 : ℂ) := by
    simp [freeEquivAddMonoidAlgebra, FreeAlgebra.equivMonoidAlgebraFreeMonoid]
  rw [he]
  have hdeg : wordDegHom M N (Additive.ofMul (FreeMonoid.of g)) = uqGenDeg g := by
    simp [wordDegHom]
  rw [← hdeg]
  exact AddMonoidAlgebra.single_mem_gradeBy (wordDegHom M N) _ _

end Papers.arxiv_2301_08574
