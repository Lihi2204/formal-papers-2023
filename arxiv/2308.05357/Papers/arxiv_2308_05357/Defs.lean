module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qing Zhou, Xueming Tang, Songfeng Lu, Hao
   Yang, "Quantum-inspired Hash Function Based on Parity-dependent Quantum Walks with Memory",
   arXiv:2308.05357, https://arxiv.org/abs/2308.05357. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Core Definitions for CQWM-P and QHFM-P (`arXiv:2308.05357`, Sections 2–3)

This module defines the controlled alternate quantum walks with parity-dependent memory
(CQWM-P) from Section 2 (`main.tex:56–98`, Equations (1)–(6)) and the resulting quantum-inspired
hash function QHFM-P on cycles from Section 3 (`main.tex:101–109`), together with the concrete
instances `QHFM-P-296` and `QHFM-P-264` from Section 4 (`main.tex:114`).

## Main definitions

- `coinMatrixOf`, `coinMatrix`, `coinUnitary`: the `2 × 2` parameterized coin operator `C(θ)`
  (Eq. (1), `main.tex:58–64`) and its generic-entry form (Section 6, `main.tex:320`).
- `ifeven`, `dirDetermineEmbeddedPerm`, `dirDeterminePerm`: the parity predicate and general
  `m`-step / embedded `(s₀, s₁)`-step direction-determine permutations (Eqs. (2) and (4),
  `main.tex:66–86`).
- `lineShiftPerm`, `cycleShiftPerm`, `shiftPerm`, `shiftUnitary`: shift operators on `ℤ` and on
  the `n`-cycle `ZMod n` (Eq. (3), `main.tex:73–76`).
- `stepUnitary`, `evolutionUnitary`, `generalStepUnitary`, `generalEvolutionUnitary`: controlled
  one-step and multi-step unitary evolution operators (Eqs. (5)–(6), `main.tex:78–97`).
- `QHFMParams`, `initialState`, `finalState`, `posProb`, `posPMF`, `blockVal`, `blockBits`,
  `qhfmHash`: the QHFM-P hashing scheme (Section 3, `main.tex:101–109`).
- `basisToFin8`, `amp`: the binary basis encoding `|x, d₂, d₁, c⟩ ↔ |x, 4 d₂ + 2 d₁ + c⟩`
  (Eq. (11), `main.tex:316–319`).
-/

public section

namespace Papers.arxiv_2308_05357

open Matrix Finset
open scoped Kronecker

/-! ### Unitary helpers for permutations and Kronecker products -/

/-- The unitary permutation matrix sending `|x⟩ ↦ |σ x⟩` (column `x` has `1` in row `σ x`). -/
public noncomputable def permUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) : Matrix.unitaryGroup ι ℂ :=
  ⟨σ⁻¹.permMatrix ℂ, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel,
      Matrix.permMatrix_one]⟩

/-- Matrix entries of `permUnitary σ`: `(y, x)` is `1` iff `y = σ x`. -/
public theorem permUnitary_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (y x : ι) :
    (permUnitary σ : Matrix ι ι ℂ) y x = if y = σ x then 1 else 0 := by
  by_cases h : y = σ x
  · simp [permUnitary, h]
  · simp [permUnitary, h, Equiv.symm_apply_eq]

/-- `permUnitary σ` maps the computational basis state `|x⟩` to `|σ x⟩`. -/
public theorem unitaryEquiv_permUnitary_ket {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (x : ι) :
    Cslib.Quantum.unitaryEquiv (permUnitary σ) (Cslib.Quantum.ket x) =
      Cslib.Quantum.ket (σ x) := by
  ext y
  simp [Cslib.Quantum.unitaryEquiv_apply, Matrix.mulVec, dotProduct, permUnitary_apply]

/-- Amplitude of `permUnitary σ` applied to an arbitrary state `ψ`: evaluates `ψ` at `σ⁻¹ y`. -/
public theorem unitaryEquiv_permUnitary_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (ψ : EuclideanSpace ℂ ι) (y : ι) :
    (Cslib.Quantum.unitaryEquiv (permUnitary σ) ψ).ofLp y = ψ.ofLp (σ⁻¹ y) := by
  have hrow (z : ι) : (permUnitary σ : Matrix ι ι ℂ) y z = if z = σ⁻¹ y then 1 else 0 := by
    rw [permUnitary_apply]
    exact if_congr (by constructor <;> intro h <;> simp [h]) rfl rfl
  simp only [Cslib.Quantum.unitaryEquiv_apply, Matrix.mulVec, dotProduct, hrow, ite_mul, one_mul,
    zero_mul, sum_ite_eq', mem_univ, ite_true]

/-- Helper turning a unitary matrix Kronecker product `1 ⊗ U` into a `unitaryGroup` element. -/
public noncomputable def oneKroneckerUnitary (α : Type*) {β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (U : Matrix.unitaryGroup β ℂ) :
    Matrix.unitaryGroup (α × β) ℂ :=
  ⟨(1 : Matrix α α ℂ) ⊗ₖ (U : Matrix β β ℂ),
    Matrix.kronecker_mem_unitary (one_mem _) U.2⟩

/-- Matrix entries of `oneKroneckerUnitary α U`. -/
public theorem oneKroneckerUnitary_apply {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (U : Matrix.unitaryGroup β ℂ) (y x : α × β) :
    (oneKroneckerUnitary α U : Matrix (α × β) (α × β) ℂ) y x =
      if y.1 = x.1 then (U : Matrix β β ℂ) y.2 x.2 else 0 := by
  simp only [oneKroneckerUnitary, Matrix.kroneckerMap_apply, Matrix.one_apply]
  split_ifs <;> simp

/-! ### Section 2: Coin Operator `C(θ)` (Eq. (1)) -/

/-- Generic `2 × 2` coin matrix `[[a, b], [c, d]]` indexed by `ZMod 2` (`main.tex:320`). -/
public def coinMatrixOf (a b c d : ℂ) : Matrix (ZMod 2) (ZMod 2) ℂ :=
  fun i j ↦
    if i = 0 then (if j = 0 then a else b)
    else (if j = 0 then c else d)

@[simp] public theorem coinMatrixOf_00 (a b c d : ℂ) : coinMatrixOf a b c d 0 0 = a := by rfl
@[simp] public theorem coinMatrixOf_01 (a b c d : ℂ) : coinMatrixOf a b c d 0 1 = b := by rfl
@[simp] public theorem coinMatrixOf_10 (a b c d : ℂ) : coinMatrixOf a b c d 1 0 = c := by rfl
@[simp] public theorem coinMatrixOf_11 (a b c d : ℂ) : coinMatrixOf a b c d 1 1 = d := by rfl

/-- The coin operator `C(θ) = [[cos θ, sin θ], [sin θ, -cos θ]]` (Eq. (1), `main.tex:58–64`). -/
public noncomputable def coinMatrix (θ : ℝ) : Matrix (ZMod 2) (ZMod 2) ℂ :=
  coinMatrixOf (Real.cos θ) (Real.sin θ) (Real.sin θ) (-(Real.cos θ : ℂ))

/-- `coinMatrix θ` in terms of `coinMatrixOf`. -/
public theorem coinMatrix_eq (θ : ℝ) :
    coinMatrix θ = coinMatrixOf (Real.cos θ) (Real.sin θ) (Real.sin θ) (-(Real.cos θ : ℂ)) := by
  rfl

private theorem zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The coin matrix `C(θ)` is Hermitian (self-adjoint). -/
public theorem coinMatrix_conjTranspose (θ : ℝ) : (coinMatrix θ)ᴴ = coinMatrix θ := by
  ext i j
  rw [Matrix.conjTranspose_apply, coinMatrix]
  rcases zmod2_eq_zero_or_one i with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one j with rfl | rfl <;>
    simp only [coinMatrixOf_00, coinMatrixOf_01, coinMatrixOf_10, coinMatrixOf_11, star_neg,
      Complex.star_def, Complex.conj_ofReal]

private theorem sum_zmod2 {α : Type*} [AddCommMonoid α] (f : ZMod 2 → α) :
    ∑ x : ZMod 2, f x = f 0 + f 1 :=
  Fin.sum_univ_two f

/-- The coin matrix `C(θ)` is an involution: `C(θ) * C(θ) = 1`. -/
public theorem coinMatrix_mul_self (θ : ℝ) : coinMatrix θ * coinMatrix θ = 1 := by
  have hcs : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  have h01 : (1 : Matrix (ZMod 2) (ZMod 2) ℂ) 0 1 = 0 :=
    Matrix.one_apply_ne (zero_ne_one (α := ZMod 2))
  have h10 : (1 : Matrix (ZMod 2) (ZMod 2) ℂ) 1 0 = 0 :=
    Matrix.one_apply_ne (one_ne_zero (α := ZMod 2))
  ext i j
  rw [Matrix.mul_apply, sum_zmod2, coinMatrix]
  rcases zmod2_eq_zero_or_one i with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one j with rfl | rfl <;>
    simp only [coinMatrixOf_00, coinMatrixOf_01, coinMatrixOf_10, coinMatrixOf_11,
      Matrix.one_apply_eq, h01, h10]
  · linear_combination hcs
  · ring
  · ring
  · linear_combination hcs

/-- The coin matrix `C(θ)` is unitary (Eq. (1), `main.tex:58–64`). -/
public theorem coinMatrix_mem_unitaryGroup (θ : ℝ) :
    coinMatrix θ ∈ Matrix.unitaryGroup (ZMod 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, coinMatrix_conjTranspose]
  exact coinMatrix_mul_self θ

/-- The coin operator `C(θ)` bundled as an element of `Matrix.unitaryGroup (ZMod 2) ℂ`. -/
public noncomputable def coinUnitary (θ : ℝ) : Matrix.unitaryGroup (ZMod 2) ℂ :=
  ⟨coinMatrix θ, coinMatrix_mem_unitaryGroup θ⟩

@[simp] public theorem coe_coinUnitary (θ : ℝ) :
    (coinUnitary θ : Matrix (ZMod 2) (ZMod 2) ℂ) = coinMatrix θ := by rfl

/-! ### Section 2: General `m`-Step and Embedded `(s₀, s₁)`-Step Direction-Determine Operators -/

/-- Parity predicate `ifeven(d_m, ..., d_1)`: equals `1` if the number of zeros among the memorized
directions is even, and `0` if odd (`main.tex:72`). -/
public def ifeven {m : ℕ} (d : Fin m → ZMod 2) : ZMod 2 :=
  if Even (Finset.univ.filter fun i : Fin m ↦ d i = 0).card then 1 else 0

/-- Closed algebraic formula in `ZMod 2`: `ifeven d = 1 + m + ∑ i, d i`. -/
public theorem ifeven_eq_sum {m : ℕ} (d : Fin m → ZMod 2) :
    ifeven d = 1 + (m : ZMod 2) + ∑ i : Fin m, d i := by
  set c₀ := (Finset.univ.filter fun i : Fin m ↦ d i = 0).card
  set c₁ := (Finset.univ.filter fun i : Fin m ↦ d i = 1).card
  have hpart : c₀ + c₁ = m := by
    have hdisj : Disjoint (Finset.univ.filter fun i : Fin m ↦ d i = 0)
        (Finset.univ.filter fun i : Fin m ↦ d i = 1) := by
      rw [Finset.disjoint_filter]
      intro i _ h0 h1
      rw [h0] at h1
      exact zero_ne_one h1
    have hunion : (Finset.univ.filter fun i : Fin m ↦ d i = 0) ∪
        (Finset.univ.filter fun i : Fin m ↦ d i = 1) = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact zmod2_eq_zero_or_one (d i)
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hsum : ∑ i : Fin m, d i = (c₁ : ZMod 2) := by
    have hval : ∀ i : Fin m, d i = if d i = 1 then 1 else 0 := by
      intro i
      rcases zmod2_eq_zero_or_one (d i) with h0 | h1
      · simp [h0]
      · simp [h1]
    conv_lhs => arg 2; ext i; rw [hval i]
    simp [c₁]
  have heven : ifeven d = 1 + (c₀ : ZMod 2) := by
    change (if Even c₀ then (1 : ZMod 2) else 0) = 1 + (c₀ : ZMod 2)
    rcases Nat.even_or_odd c₀ with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hk' : Even c₀ := ⟨k, hk⟩
      have hcz : (c₀ : ZMod 2) = 0 := by
        rw [hk]
        push_cast
        exact CharTwo.add_self_eq_zero (k : ZMod 2)
      simp only [hk', ↓reduceIte, hcz, add_zero]
    · have hne : ¬Even c₀ := by
        rw [Nat.not_even_iff_odd]
        exact ⟨k, hk⟩
      have h2 : (2 : ZMod 2) = 0 := rfl
      have hcz : (c₀ : ZMod 2) = 1 := by
        rw [hk]
        push_cast
        simp only [h2, zero_mul, zero_add]
      have h11 : (1 : ZMod 2) + 1 = 0 := CharTwo.add_self_eq_zero 1
      simp only [hne, ↓reduceIte, hcz, h11]
  rw [heven, hsum, ← hpart]
  push_cast
  have hc₁ : (c₁ : ZMod 2) + (c₁ : ZMod 2) = 0 := CharTwo.add_self_eq_zero _
  linear_combination -hc₁

/-- Forward map of the embedded direction-determine operator `D` for `0 < s₀ ≤ s₁` (Eq. (4),
`main.tex:81–86`), using 0-based memory indexing where `d 0 = d₁` (most recent) and
`d ⟨k, _⟩ = d_{k+1}` (leaving qubits `s₀, ..., s₁ - 1` invariant). -/
public def dirDetermineEmbeddedFun (s₀ s₁ : ℕ) (hs₀ : 0 < s₀) (hle : s₀ ≤ s₁)
    (p : (Fin s₁ → ZMod 2) × ZMod 2) : (Fin s₁ → ZMod 2) × ZMod 2 :=
  let active : Fin s₀ → ZMod 2 := fun i ↦ p.1 ⟨i.val, lt_of_lt_of_le i.isLt hle⟩
  (fun k ↦
    if hk : k.val < s₀ then
      if k.val = 0 then p.2 + 1 + ifeven active
      else p.1 ⟨k.val - 1, by omega⟩
    else p.1 k,
   p.2)

/-- Explicit inverse of `dirDetermineEmbeddedFun` for `0 < s₀ ≤ s₁`. -/
public def dirDetermineEmbeddedInv (s₀ s₁ : ℕ) (hs₀ : 0 < s₀) (hle : s₀ ≤ s₁)
    (p : (Fin s₁ → ZMod 2) × ZMod 2) : (Fin s₁ → ZMod 2) × ZMod 2 :=
  (fun k ↦
    if hk : k.val < s₀ then
      if hk' : k.val + 1 < s₀ then p.1 ⟨k.val + 1, by omega⟩
      else p.1 ⟨0, lt_of_lt_of_le hs₀ hle⟩ + p.2 + (s₀ : ZMod 2) +
        ∑ i : Fin (s₀ - 1), p.1 ⟨i.val + 1, by omega⟩
    else p.1 k,
   p.2)

private theorem sum_fin_split_last {m : ℕ} (hm : 0 < m) (f : Fin m → ZMod 2) :
    ∑ i : Fin m, f i = (∑ i : Fin (m - 1), f ⟨i.val, by omega⟩) + f ⟨m - 1, by omega⟩ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  rw [Fin.sum_univ_castSucc]
  rfl

/-- The embedded direction-determine operator `D` for `0 < s₀ ≤ s₁` as a permutation of
`(Fin s₁ → ZMod 2) × ZMod 2` (Eq. (4), `main.tex:81–86`). -/
public def dirDetermineEmbeddedPerm (s₀ s₁ : ℕ) (hs₀ : 0 < s₀) (hle : s₀ ≤ s₁) :
    Equiv.Perm ((Fin s₁ → ZMod 2) × ZMod 2) where
  toFun := dirDetermineEmbeddedFun s₀ s₁ hs₀ hle
  invFun := dirDetermineEmbeddedInv s₀ s₁ hs₀ hle
  left_inv := by
    intro ⟨d, c⟩
    refine Prod.ext ?_ rfl
    funext k
    simp only [dirDetermineEmbeddedInv, dirDetermineEmbeddedFun]
    by_cases hk : k.val < s₀
    · simp only [hk, ↓reduceDIte]
      by_cases hk' : k.val + 1 < s₀
      · have hne : k.val + 1 ≠ 0 := by omega
        simp only [hk', ↓reduceDIte, hne, ↓reduceIte, Nat.add_sub_cancel]
      · have hkeq : k.val = s₀ - 1 := by omega
        have hsum_eq : ∑ i : Fin (s₀ - 1),
            (if hk2 : i.val + 1 < s₀ then
              if i.val + 1 = 0 then c + 1 + ifeven (fun j : Fin s₀ ↦ d ⟨j.val, by omega⟩)
              else d ⟨i.val + 1 - 1, by omega⟩
            else d ⟨i.val + 1, by omega⟩) =
            ∑ i : Fin (s₀ - 1), d ⟨i.val, by omega⟩ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hi : i.val + 1 < s₀ := by omega
          have hne : i.val + 1 ≠ 0 := by omega
          simp only [hi, ↓reduceDIte, hne, ↓reduceIte, Nat.add_sub_cancel]
        simp only [hk', ↓reduceDIte, hs₀, ↓reduceIte, hsum_eq]
        rw [ifeven_eq_sum, sum_fin_split_last hs₀]
        have hkeq' : (⟨s₀ - 1, lt_of_lt_of_le (by omega) hle⟩ : Fin s₁) = k :=
          Fin.ext hkeq.symm
        rw [hkeq']
        have h1 : (1 : ZMod 2) + 1 = 0 := CharTwo.add_self_eq_zero 1
        have hc : c + c = 0 := CharTwo.add_self_eq_zero c
        have hs : (s₀ : ZMod 2) + (s₀ : ZMod 2) = 0 := CharTwo.add_self_eq_zero _
        have hss : (∑ i : Fin (s₀ - 1), d ⟨i.val, by omega⟩) +
            (∑ i : Fin (s₀ - 1), d ⟨i.val, by omega⟩) = 0 := CharTwo.add_self_eq_zero _
        linear_combination h1 + hc + hs + hss
    · simp only [hk, ↓reduceDIte]
  right_inv := by
    intro ⟨d, c⟩
    refine Prod.ext ?_ rfl
    funext k
    simp only [dirDetermineEmbeddedFun, dirDetermineEmbeddedInv]
    by_cases hk : k.val < s₀
    · simp only [hk, ↓reduceDIte]
      by_cases hk0 : k.val = 0
      · simp only [hk0, ↓reduceIte]
        rw [ifeven_eq_sum, sum_fin_split_last hs₀]
        have hpart1 : ∑ i : Fin (s₀ - 1),
            (if h1 : i.val < s₀ then
              if h2 : i.val + 1 < s₀ then d ⟨i.val + 1, by omega⟩
              else d ⟨0, lt_of_lt_of_le hs₀ hle⟩ + c + (s₀ : ZMod 2) +
                ∑ j : Fin (s₀ - 1), d ⟨j.val + 1, by omega⟩
            else d ⟨i.val, by omega⟩) =
            ∑ i : Fin (s₀ - 1), d ⟨i.val + 1, by omega⟩ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hi1 : i.val < s₀ := by omega
          have hi2 : i.val + 1 < s₀ := by omega
          simp only [hi1, hi2, ↓reduceDIte]
        have hlast1 : s₀ - 1 < s₀ := by omega
        have hlast2 : ¬(s₀ - 1 + 1 < s₀) := by omega
        rw [hpart1]
        simp only [hlast1, hlast2, ↓reduceDIte]
        have hk_zero : k = ⟨0, lt_of_lt_of_le hs₀ hle⟩ := Fin.ext hk0
        rw [hk_zero]
        have h1 : (1 : ZMod 2) + 1 = 0 := CharTwo.add_self_eq_zero 1
        have hc : c + c = 0 := CharTwo.add_self_eq_zero c
        have hs : (s₀ : ZMod 2) + (s₀ : ZMod 2) = 0 := CharTwo.add_self_eq_zero _
        have hss : (∑ i : Fin (s₀ - 1), d ⟨i.val + 1, by omega⟩) +
            (∑ i : Fin (s₀ - 1), d ⟨i.val + 1, by omega⟩) = 0 := CharTwo.add_self_eq_zero _
        linear_combination h1 + hc + hs + hss
      · have hlt1 : k.val - 1 < s₀ := by omega
        have hlt2 : k.val - 1 + 1 < s₀ := by omega
        simp only [hk0, ↓reduceIte, hlt1, hlt2, ↓reduceDIte]
        congr 1
        exact Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0))
    · simp only [hk, ↓reduceDIte]

/-- Evaluation of `dirDetermineEmbeddedPerm`. -/
public theorem dirDetermineEmbeddedPerm_apply (s₀ s₁ : ℕ) (hs₀ : 0 < s₀) (hle : s₀ ≤ s₁)
    (p : (Fin s₁ → ZMod 2) × ZMod 2) :
    dirDetermineEmbeddedPerm s₀ s₁ hs₀ hle p = dirDetermineEmbeddedFun s₀ s₁ hs₀ hle p := by
  rfl

/-- First component of `dirDetermineEmbeddedPerm`: shifts active memory registers `< s₀` and leaves
registers `≥ s₀` invariant (Eq. (4), `main.tex:81–86`). -/
public theorem dirDetermineEmbeddedPerm_fst (s₀ s₁ : ℕ) (hs₀ : 0 < s₀) (hle : s₀ ≤ s₁)
    (d : Fin s₁ → ZMod 2) (c : ZMod 2) (k : Fin s₁) :
    (dirDetermineEmbeddedPerm s₀ s₁ hs₀ hle (d, c)).1 k =
      if k.val < s₀ then
        if k.val = 0 then c + 1 + ifeven (fun i : Fin s₀ ↦ d ⟨i.val, lt_of_lt_of_le i.isLt hle⟩)
        else d ⟨k.val - 1, by omega⟩
      else d k := by
  rfl

/-- Second component of `dirDetermineEmbeddedPerm`: the coin bit `c` is preserved. -/
public theorem dirDetermineEmbeddedPerm_snd (s₀ s₁ : ℕ) (hs₀ : 0 < s₀) (hle : s₀ ≤ s₁)
    (d : Fin s₁ → ZMod 2) (c : ZMod 2) :
    (dirDetermineEmbeddedPerm s₀ s₁ hs₀ hle (d, c)).2 = c := by
  rfl

/-- The `m`-step direction-determine permutation `D̂` (Eq. (2), `main.tex:66–72`). -/
public def dirDeterminePerm (m : ℕ) (hm : 0 < m) : Equiv.Perm ((Fin m → ZMod 2) × ZMod 2) :=
  dirDetermineEmbeddedPerm m m hm le_rfl

/-- The embedded direction-determine unitary operator for `0 < s₀ ≤ s₁` (Eq. (4)). -/
public noncomputable def dirDetermineEmbeddedUnitary (s₀ s₁ : ℕ) (hs₀ : 0 < s₀) (hle : s₀ ≤ s₁) :
    Matrix.unitaryGroup ((Fin s₁ → ZMod 2) × ZMod 2) ℂ :=
  permUnitary (dirDetermineEmbeddedPerm s₀ s₁ hs₀ hle)

/-- Matrix entries of `dirDetermineEmbeddedUnitary`. -/
public theorem dirDetermineEmbeddedUnitary_apply (s₀ s₁ : ℕ) (hs₀ : 0 < s₀) (hle : s₀ ≤ s₁)
    (y x : (Fin s₁ → ZMod 2) × ZMod 2) :
    (dirDetermineEmbeddedUnitary s₀ s₁ hs₀ hle : Matrix _ _ ℂ) y x =
      if y = dirDetermineEmbeddedPerm s₀ s₁ hs₀ hle x then 1 else 0 := by
  exact permUnitary_apply _ y x

/-! ### Section 2: Shift Operators on `ℤ` and on the Cycle `ZMod n` (Eq. (3)) -/

/-- Step displacement `2 d₁ - 1` on `ℤ`: `-1` when `d₁ = 0` (left) and `+1` when `d₁ = 1`
(right). -/
public def lineStepDir (d₁ : ZMod 2) : ℤ :=
  2 * (d₁.val : ℤ) - 1

/-- Shift permutation `S : |x, d₁⟩ ↦ |x + 2 d₁ - 1, d₁⟩` on the line `ℤ` (Eq. (3),
`main.tex:73–75`). -/
public def lineShiftPerm : Equiv.Perm (ℤ × ZMod 2) where
  toFun p := (p.1 + lineStepDir p.2, p.2)
  invFun p := (p.1 - lineStepDir p.2, p.2)
  left_inv p := by simp
  right_inv p := by simp

/-- Step displacement `2 d₁ - 1 (mod n)` on `ZMod n`: `-1` when `d₁ = 0`, `+1` when `d₁ = 1`. -/
public def cycleStepDir (n : ℕ) (d₁ : ZMod 2) : ZMod n :=
  2 * (d₁.val : ZMod n) - 1

@[simp] public theorem cycleStepDir_zero (n : ℕ) : cycleStepDir n 0 = -1 := by
  simp [cycleStepDir]

@[simp] public theorem cycleStepDir_one (n : ℕ) : cycleStepDir n 1 = 1 := by
  have hval : (1 : ZMod 2).val = 1 := rfl
  simp only [cycleStepDir, hval, Nat.cast_one, mul_one]
  ring

/-- Shift permutation `S : |x, d₁⟩ ↦ |x + 2 d₁ - 1 (mod n), d₁⟩` on the `n`-cycle `ZMod n`
(`main.tex:76`). -/
public def cycleShiftPerm (n : ℕ) : Equiv.Perm (ZMod n × ZMod 2) where
  toFun p := (p.1 + cycleStepDir n p.2, p.2)
  invFun p := (p.1 - cycleStepDir n p.2, p.2)
  left_inv p := by simp
  right_inv p := by simp

/-! ### Section 2: General `(s₀, s₁)`-Step CQWM-P Evolution (Eqs. (4)–(6)) -/

/-- Basis state index `(x, (d, c))` for general `s₁`-step memory CQWM-P on the `n`-cycle. -/
public abbrev GeneralWalkBasis (n s₁ : ℕ) := ZMod n × ((Fin s₁ → ZMod 2) × ZMod 2)

/-- Associativity equivalence separating the coin register in `GeneralWalkBasis n s₁`. -/
public def generalCoinAssoc (n s₁ : ℕ) :
    GeneralWalkBasis n s₁ ≃ (ZMod n × (Fin s₁ → ZMod 2)) × ZMod 2 :=
  (Equiv.prodAssoc (ZMod n) (Fin s₁ → ZMod 2) (ZMod 2)).symm

/-- Coin layer `I_{2^{s₁} n} ⊗ C(θ)` for general `s₁`-step CQWM-P. -/
public noncomputable def generalCoinLayerUnitary (n s₁ : ℕ) [NeZero n] (θ : ℝ) :
    Matrix.unitaryGroup (GeneralWalkBasis n s₁) ℂ :=
  ⟨((oneKroneckerUnitary (ZMod n × (Fin s₁ → ZMod 2)) (coinUnitary θ) :
        Matrix _ _ ℂ)).submatrix (generalCoinAssoc n s₁) (generalCoinAssoc n s₁),
    Matrix.submatrix_equiv_mem_unitary.mpr (oneKroneckerUnitary _ _).2⟩

/-- Matrix entries of `generalCoinLayerUnitary`. -/
public theorem generalCoinLayerUnitary_apply (n s₁ : ℕ) [NeZero n] (θ : ℝ)
    (y x : GeneralWalkBasis n s₁) :
    (generalCoinLayerUnitary n s₁ θ : Matrix _ _ ℂ) y x =
      if y.1 = x.1 ∧ y.2.1 = x.2.1 then coinMatrix θ y.2.2 x.2.2 else 0 := by
  change (oneKroneckerUnitary (ZMod n × (Fin s₁ → ZMod 2)) (coinUnitary θ) : Matrix _ _ ℂ)
    ((y.1, y.2.1), y.2.2) ((x.1, x.2.1), x.2.2) = _
  rw [oneKroneckerUnitary_apply, coe_coinUnitary]
  simp only [Prod.mk.injEq]

/-- Direction-determine layer `I_n ⊗ D` for `0 < s₀ ≤ s₁`. -/
public noncomputable def generalDirLayerUnitary (n s₀ s₁ : ℕ) [NeZero n]
    (hs₀ : 0 < s₀) (hle : s₀ ≤ s₁) :
    Matrix.unitaryGroup (GeneralWalkBasis n s₁) ℂ :=
  oneKroneckerUnitary (ZMod n) (dirDetermineEmbeddedUnitary s₀ s₁ hs₀ hle)

/-- Matrix entries of `generalDirLayerUnitary`. -/
public theorem generalDirLayerUnitary_apply (n s₀ s₁ : ℕ) [NeZero n]
    (hs₀ : 0 < s₀) (hle : s₀ ≤ s₁) (y x : GeneralWalkBasis n s₁) :
    (generalDirLayerUnitary n s₀ s₁ hs₀ hle : Matrix _ _ ℂ) y x =
      if y.1 = x.1 ∧ y.2 = dirDetermineEmbeddedPerm s₀ s₁ hs₀ hle x.2 then 1 else 0 := by
  rw [generalDirLayerUnitary, oneKroneckerUnitary_apply, dirDetermineEmbeddedUnitary_apply]
  by_cases h1 : y.1 = x.1 <;>
    by_cases h2 : y.2 = dirDetermineEmbeddedPerm s₀ s₁ hs₀ hle x.2 <;> simp [h1, h2]

/-- Shift permutation on `GeneralWalkBasis n s₁` controlled by the most recent direction `d 0`. -/
public def generalShiftPerm (n s₁ : ℕ) (hs₁ : 0 < s₁) :
    Equiv.Perm (GeneralWalkBasis n s₁) where
  toFun p := (p.1 + cycleStepDir n (p.2.1 ⟨0, hs₁⟩), p.2)
  invFun p := (p.1 - cycleStepDir n (p.2.1 ⟨0, hs₁⟩), p.2)
  left_inv p := by simp
  right_inv p := by simp

/-- Evaluation of `generalShiftPerm`. -/
public theorem generalShiftPerm_apply (n s₁ : ℕ) (hs₁ : 0 < s₁)
    (p : GeneralWalkBasis n s₁) :
    generalShiftPerm n s₁ hs₁ p = (p.1 + cycleStepDir n (p.2.1 ⟨0, hs₁⟩), p.2) := by rfl

/-- Shift unitary `S` for general `s₁`-step CQWM-P (`0 < s₁`). -/
public noncomputable def generalShiftUnitary (n s₁ : ℕ) [NeZero n] (hs₁ : 0 < s₁) :
    Matrix.unitaryGroup (GeneralWalkBasis n s₁) ℂ :=
  permUnitary (generalShiftPerm n s₁ hs₁)

/-- Matrix entries of `generalShiftUnitary`. -/
public theorem generalShiftUnitary_apply (n s₁ : ℕ) [NeZero n] (hs₁ : 0 < s₁)
    (y x : GeneralWalkBasis n s₁) :
    (generalShiftUnitary n s₁ hs₁ : Matrix _ _ ℂ) y x =
      if y = generalShiftPerm n s₁ hs₁ x then 1 else 0 := by
  exact permUnitary_apply _ y x

/-- One-step unitary evolution `U^{(b)}` for general `(s₀, s₁)`-step CQWM-P (`0 < s₀ ≤ s₁`,
`main.tex:78–86`). -/
public noncomputable def generalStepUnitary (n s₀ s₁ : ℕ) [NeZero n]
    (hs₀ : 0 < s₀) (hle : s₀ ≤ s₁) (θ₀ θ₁ : ℝ) (bit : Bool) :
    Matrix.unitaryGroup (GeneralWalkBasis n s₁) ℂ :=
  let hs₁ : 0 < s₁ := lt_of_lt_of_le hs₀ hle
  if bit then
    generalShiftUnitary n s₁ hs₁ * generalDirLayerUnitary n s₁ s₁ hs₁ le_rfl *
      generalCoinLayerUnitary n s₁ θ₁
  else
    generalShiftUnitary n s₁ hs₁ * generalDirLayerUnitary n s₀ s₁ hs₀ hle *
      generalCoinLayerUnitary n s₁ θ₀

/-- One-step general evolution on message bit `0` (`false`). -/
public theorem generalStepUnitary_false (n s₀ s₁ : ℕ) [NeZero n]
    (hs₀ : 0 < s₀) (hle : s₀ ≤ s₁) (θ₀ θ₁ : ℝ) :
    generalStepUnitary n s₀ s₁ hs₀ hle θ₀ θ₁ false =
      generalShiftUnitary n s₁ (lt_of_lt_of_le hs₀ hle) *
        generalDirLayerUnitary n s₀ s₁ hs₀ hle * generalCoinLayerUnitary n s₁ θ₀ := by
  rfl

/-- One-step general evolution on message bit `1` (`true`). -/
public theorem generalStepUnitary_true (n s₀ s₁ : ℕ) [NeZero n]
    (hs₀ : 0 < s₀) (hle : s₀ ≤ s₁) (θ₀ θ₁ : ℝ) :
    generalStepUnitary n s₀ s₁ hs₀ hle θ₀ θ₁ true =
      generalShiftUnitary n s₁ (lt_of_lt_of_le hs₀ hle) *
        generalDirLayerUnitary n s₁ s₁ (lt_of_lt_of_le hs₀ hle) le_rfl *
        generalCoinLayerUnitary n s₁ θ₁ := by
  rfl

/-- Multi-step evolution `U_{msg} = U^{(m_t)} ⋯ U^{(m_1)}` for general `(s₀, s₁)`-step CQWM-P
(`main.tex:78–91`). -/
public noncomputable def generalEvolutionUnitary (n s₀ s₁ : ℕ) [NeZero n]
    (hs₀ : 0 < s₀) (hle : s₀ ≤ s₁) (θ₀ θ₁ : ℝ) :
    List Bool → Matrix.unitaryGroup (GeneralWalkBasis n s₁) ℂ
  | [] => 1
  | b :: bs =>
    generalEvolutionUnitary n s₀ s₁ hs₀ hle θ₀ θ₁ bs *
      generalStepUnitary n s₀ s₁ hs₀ hle θ₀ θ₁ b

@[simp] public theorem generalEvolutionUnitary_nil (n s₀ s₁ : ℕ) [NeZero n]
    (hs₀ : 0 < s₀) (hle : s₀ ≤ s₁) (θ₀ θ₁ : ℝ) :
    generalEvolutionUnitary n s₀ s₁ hs₀ hle θ₀ θ₁ [] = 1 := by rfl

@[simp] public theorem generalEvolutionUnitary_cons (n s₀ s₁ : ℕ) [NeZero n]
    (hs₀ : 0 < s₀) (hle : s₀ ≤ s₁) (θ₀ θ₁ : ℝ) (b : Bool) (bs : List Bool) :
    generalEvolutionUnitary n s₀ s₁ hs₀ hle θ₀ θ₁ (b :: bs) =
      generalEvolutionUnitary n s₀ s₁ hs₀ hle θ₀ θ₁ bs *
        generalStepUnitary n s₀ s₁ hs₀ hle θ₀ θ₁ b := by rfl

/-! ### Section 2 & 3: Focus Model — One- and Two-Step Memory CQWM-P (Eqs. (5)–(6)) -/

/-- Local memory-and-coin basis `(d₂, d₁, c) ∈ ZMod 2 × ZMod 2 × ZMod 2` for 1- and 2-step memory
CQWM-P (`main.tex:88–97`). -/
public abbrev LocalBasis := ZMod 2 × ZMod 2 × ZMod 2

/-- Full basis state `(x, (d₂, d₁, c))` of the 1- and 2-step memory walk on the `n`-cycle. -/
public abbrev WalkBasis (n : ℕ) := ZMod n × LocalBasis

/-- Canonical equivalence identifying `(d₂, d₁, c)` with `((d₁, d₂), c)` in
`(Fin 2 → ZMod 2) × ZMod 2`. -/
public def localBasisEquivFin2 : LocalBasis ≃ (Fin 2 → ZMod 2) × ZMod 2 where
  toFun s := (![s.2.1, s.1], s.2.2)
  invFun p := (p.1 1, p.1 0, p.2)
  left_inv s := by
    rcases s with ⟨d₂, d₁, c⟩
    rfl
  right_inv p := by
    rcases p with ⟨d, c⟩
    refine Prod.ext ?_ rfl
    funext i
    fin_cases i <;> rfl

/-- Evaluation of `localBasisEquivFin2`. -/
public theorem localBasisEquivFin2_apply (d₂ d₁ c : ZMod 2) :
    localBasisEquivFin2 (d₂, d₁, c) = (![d₁, d₂], c) := by rfl

/-- Evaluation of `localBasisEquivFin2.symm`. -/
public theorem localBasisEquivFin2_symm_apply (d : Fin 2 → ZMod 2) (c : ZMod 2) :
    localBasisEquivFin2.symm (d, c) = (d 1, d 0, c) := by rfl

/-- Direction-determine permutation `D^{(0)} : |d₂, d₁, c⟩ ↦ |d₂, c ⊕ 1 ⊕ d₁, c⟩` for QW1M-P
with redundant qubit `d₂` (`main.tex:97`). -/
public def dirPermZero : Equiv.Perm LocalBasis where
  toFun s := (s.1, s.2.2 + 1 + s.2.1, s.2.2)
  invFun s := (s.1, s.2.2 + 1 + s.2.1, s.2.2)
  left_inv s := by
    rcases s with ⟨d₂, d₁, c⟩
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    have hc : c + c = 0 := CharTwo.add_self_eq_zero c
    have h1 : (1 : ZMod 2) + 1 = 0 := CharTwo.add_self_eq_zero 1
    dsimp only
    linear_combination hc + h1
  right_inv s := by
    rcases s with ⟨d₂, d₁, c⟩
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    have hc : c + c = 0 := CharTwo.add_self_eq_zero c
    have h1 : (1 : ZMod 2) + 1 = 0 := CharTwo.add_self_eq_zero 1
    dsimp only
    linear_combination hc + h1

/-- Evaluation of `dirPermZero`. -/
@[simp] public theorem dirPermZero_apply (d₂ d₁ c : ZMod 2) :
    dirPermZero (d₂, d₁, c) = (d₂, c + 1 + d₁, c) := by rfl

/-- Direction-determine permutation `D^{(1)} : |d₂, d₁, c⟩ ↦ |d₁, c ⊕ (d₁ ⊕ d₂), c⟩` for QW2M-P
(`main.tex:97`). -/
public def dirPermOne : Equiv.Perm LocalBasis where
  toFun s := (s.2.1, s.2.2 + (s.2.1 + s.1), s.2.2)
  invFun s := (s.2.1 + s.2.2 + s.1, s.1, s.2.2)
  left_inv s := by
    rcases s with ⟨d₂, d₁, c⟩
    refine Prod.ext ?_ rfl
    have hc : c + c = 0 := CharTwo.add_self_eq_zero c
    have hd : d₁ + d₁ = 0 := CharTwo.add_self_eq_zero d₁
    dsimp only
    linear_combination hc + hd
  right_inv s := by
    rcases s with ⟨d₂, d₁, c⟩
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    have hc : c + c = 0 := CharTwo.add_self_eq_zero c
    have hd : d₂ + d₂ = 0 := CharTwo.add_self_eq_zero d₂
    dsimp only
    linear_combination hc + hd

/-- Evaluation of `dirPermOne`. -/
@[simp] public theorem dirPermOne_apply (d₂ d₁ c : ZMod 2) :
    dirPermOne (d₂, d₁, c) = (d₁, c + (d₁ + d₂), c) := by rfl

/-- The `8 × 8` unitary direction-determine operator `D^{(0)}` (for `false`) or `D^{(1)}` (for
`true`) (`main.tex:97`). -/
public noncomputable def dirUnitary (bit : Bool) : Matrix.unitaryGroup LocalBasis ℂ :=
  permUnitary (if bit then dirPermOne else dirPermZero)

/-- Matrix entries of `dirUnitary`. -/
public theorem dirUnitary_apply (bit : Bool) (y x : LocalBasis) :
    (dirUnitary bit : Matrix LocalBasis LocalBasis ℂ) y x =
      if y = (if bit then dirPermOne else dirPermZero) x then 1 else 0 := by
  exact permUnitary_apply _ y x

/-- The operator `I_n ⊗ D^{(bit)}` on `WalkBasis n` (Eq. (6), `main.tex:94`). -/
public noncomputable def dirLayerUnitary (n : ℕ) [NeZero n] (bit : Bool) :
    Matrix.unitaryGroup (WalkBasis n) ℂ :=
  oneKroneckerUnitary (ZMod n) (dirUnitary bit)

/-- Matrix entries of `dirLayerUnitary`. -/
public theorem dirLayerUnitary_apply (n : ℕ) [NeZero n] (bit : Bool) (y x : WalkBasis n) :
    (dirLayerUnitary n bit : Matrix (WalkBasis n) (WalkBasis n) ℂ) y x =
      if y.1 = x.1 ∧ y.2 = (if bit then dirPermOne else dirPermZero) x.2 then 1 else 0 := by
  rw [dirLayerUnitary, oneKroneckerUnitary_apply, dirUnitary_apply]
  by_cases h1 : y.1 = x.1 <;> by_cases h2 : y.2 = (if bit then dirPermOne else dirPermZero) x.2 <;>
    simp [h1, h2]

/-- Associativity equivalence `(x, (d₂, d₁, c)) ≃ ((x, d₂, d₁), c)` separating the coin qubit. -/
public def walkCoinAssoc (n : ℕ) : WalkBasis n ≃ (ZMod n × ZMod 2 × ZMod 2) × ZMod 2 where
  toFun s := ((s.1, s.2.1, s.2.2.1), s.2.2.2)
  invFun s := (s.1.1, s.1.2.1, s.1.2.2, s.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Generic coin layer `I_{4n} ⊗ C` for an arbitrary `2 × 2` matrix `C` (Section 6,
`main.tex:320–326`). -/
public def coinLayerMatOf (n : ℕ) (C : Matrix (ZMod 2) (ZMod 2) ℂ) :
    Matrix (WalkBasis n) (WalkBasis n) ℂ :=
  ((1 : Matrix (ZMod n × ZMod 2 × ZMod 2) (ZMod n × ZMod 2 × ZMod 2) ℂ) ⊗ₖ C).submatrix
    (walkCoinAssoc n) (walkCoinAssoc n)

/-- Matrix entries of `coinLayerMatOf`. -/
public theorem coinLayerMatOf_apply (n : ℕ) (C : Matrix (ZMod 2) (ZMod 2) ℂ) (y x : WalkBasis n) :
    coinLayerMatOf n C y x =
      if y.1 = x.1 ∧ y.2.1 = x.2.1 ∧ y.2.2.1 = x.2.2.1 then C y.2.2.2 x.2.2.2 else 0 := by
  simp only [coinLayerMatOf, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, walkCoinAssoc,
    Equiv.coe_fn_mk, Matrix.one_apply, Prod.mk.injEq]
  split_ifs <;> simp

/-- The unitary coin layer `I_{4n} ⊗ C(θ)` (Eq. (6), `main.tex:94`). -/
public noncomputable def coinLayerUnitary (n : ℕ) [NeZero n] (θ : ℝ) :
    Matrix.unitaryGroup (WalkBasis n) ℂ :=
  ⟨coinLayerMatOf n (coinMatrix θ),
    Matrix.submatrix_equiv_mem_unitary.mpr
      (Matrix.kronecker_mem_unitary (one_mem _) (coinMatrix_mem_unitaryGroup θ))⟩

/-- Matrix entries of `coinLayerUnitary`. -/
public theorem coe_coinLayerUnitary (n : ℕ) [NeZero n] (θ : ℝ) :
    (coinLayerUnitary n θ : Matrix (WalkBasis n) (WalkBasis n) ℂ) =
      coinLayerMatOf n (coinMatrix θ) := by rfl

/-- Shift permutation `S : |x, d₂, d₁, c⟩ ↦ |x + 2 d₁ - 1 (mod n), d₂, d₁, c⟩` on `WalkBasis n`
(Eqs. (3) and (6), `main.tex:76, 94`). -/
public def shiftPerm (n : ℕ) : Equiv.Perm (WalkBasis n) where
  toFun s := (s.1 + cycleStepDir n s.2.2.1, s.2)
  invFun s := (s.1 - cycleStepDir n s.2.2.1, s.2)
  left_inv s := by simp
  right_inv s := by simp

/-- Evaluation of `shiftPerm`. -/
@[simp] public theorem shiftPerm_apply (n : ℕ) (x : ZMod n) (d₂ d₁ c : ZMod 2) :
    shiftPerm n (x, (d₂, d₁, c)) = (x + cycleStepDir n d₁, (d₂, d₁, c)) := by rfl

/-- Evaluation of `(shiftPerm n).symm`. -/
@[simp] public theorem shiftPerm_symm_apply (n : ℕ) (x : ZMod n) (d₂ d₁ c : ZMod 2) :
    (shiftPerm n).symm (x, (d₂, d₁, c)) = (x - cycleStepDir n d₁, (d₂, d₁, c)) := by rfl

/-- The unitary shift operator `S` on `WalkBasis n` (Eq. (6), `main.tex:94`). -/
public noncomputable def shiftUnitary (n : ℕ) [NeZero n] :
    Matrix.unitaryGroup (WalkBasis n) ℂ :=
  permUnitary (shiftPerm n)

/-- Matrix entries of `shiftUnitary`. -/
public theorem shiftUnitary_apply (n : ℕ) [NeZero n] (y x : WalkBasis n) :
    (shiftUnitary n : Matrix (WalkBasis n) (WalkBasis n) ℂ) y x =
      if y = shiftPerm n x then 1 else 0 := by
  exact permUnitary_apply (shiftPerm n) y x

/-- One-step unitary operator `U^{(bit)} = S · (I_n ⊗ D^{(bit)}) · (I_{4n} ⊗ C^{(bit)})`
(Eq. (6), `main.tex:94`). -/
public noncomputable def stepUnitary (n : ℕ) [NeZero n] (θ₀ θ₁ : ℝ) (bit : Bool) :
    Matrix.unitaryGroup (WalkBasis n) ℂ :=
  shiftUnitary n * dirLayerUnitary n bit * coinLayerUnitary n (if bit then θ₁ else θ₀)

/-- Generic one-step matrix `S · (I_n ⊗ D^{(bit)}) · (I_{4n} ⊗ C)` for an arbitrary `2 × 2` coin
matrix `C` (Table 4 and Eq. (12), `main.tex:320–352`). -/
public noncomputable def stepMatOf (n : ℕ) [NeZero n] (C : Matrix (ZMod 2) (ZMod 2) ℂ)
    (bit : Bool) : Matrix (WalkBasis n) (WalkBasis n) ℂ :=
  (shiftUnitary n : Matrix _ _ ℂ) * (dirLayerUnitary n bit : Matrix _ _ ℂ) * coinLayerMatOf n C

/-- Factorization of `stepUnitary` into its three unitary layers (Eq. (6), `main.tex:94`). -/
public theorem stepUnitary_eq (n : ℕ) [NeZero n] (θ₀ θ₁ : ℝ) (bit : Bool) :
    stepUnitary n θ₀ θ₁ bit =
      shiftUnitary n * dirLayerUnitary n bit * coinLayerUnitary n (if bit then θ₁ else θ₀) := by
  rfl

/-- Factorization of `stepMatOf` into its three matrix layers (`main.tex:320–326`). -/
public theorem stepMatOf_eq (n : ℕ) [NeZero n] (C : Matrix (ZMod 2) (ZMod 2) ℂ) (bit : Bool) :
    stepMatOf n C bit =
      (shiftUnitary n : Matrix _ _ ℂ) * (dirLayerUnitary n bit : Matrix _ _ ℂ) *
        coinLayerMatOf n C := by
  rfl

/-- The specialized matrix `stepMatOf` with `coinMatrix` equals `stepUnitary`. -/
public theorem stepMatOf_coinMatrix (n : ℕ) [NeZero n] (θ₀ θ₁ : ℝ) (bit : Bool) :
    stepMatOf n (coinMatrix (if bit then θ₁ else θ₀)) bit =
      (stepUnitary n θ₀ θ₁ bit : Matrix (WalkBasis n) (WalkBasis n) ℂ) := by
  rfl

/-- Multi-step unitary evolution `U_{msg} = U^{(m_t)} ⋯ U^{(m_1)}` controlled by a binary message
`msg = [m_1, ..., m_t]` (Eq. (5), `main.tex:90`). -/
public noncomputable def evolutionUnitary (n : ℕ) [NeZero n] (θ₀ θ₁ : ℝ) :
    List Bool → Matrix.unitaryGroup (WalkBasis n) ℂ
  | [] => 1
  | b :: bs => evolutionUnitary n θ₀ θ₁ bs * stepUnitary n θ₀ θ₁ b

@[simp] public theorem evolutionUnitary_nil (n : ℕ) [NeZero n] (θ₀ θ₁ : ℝ) :
    evolutionUnitary n θ₀ θ₁ [] = 1 := by rfl

@[simp] public theorem evolutionUnitary_cons (n : ℕ) [NeZero n] (θ₀ θ₁ : ℝ)
    (b : Bool) (bs : List Bool) :
    evolutionUnitary n θ₀ θ₁ (b :: bs) =
      evolutionUnitary n θ₀ θ₁ bs * stepUnitary n θ₀ θ₁ b := by rfl

/-! ### Section 6 Basis Encoding `|x, j⟩ = |x, 4 d₂ + 2 d₁ + c⟩` (Eq. (11)) -/

/-- Binary encoding `basisToFin8 : (d₂, d₁, c) ↦ 2² d₂ + 2¹ d₁ + 2⁰ c ∈ Fin 8`
(Eq. (11), `main.tex:316`). -/
public def basisToFin8 : LocalBasis ≃ Fin 8 where
  toFun s := ⟨4 * s.1.val + 2 * s.2.1.val + s.2.2.val, by
    have h0 := s.1.val_lt
    have h1 := s.2.1.val_lt
    have h2 := s.2.2.val_lt
    omega⟩
  invFun j := (((j.val / 4 : ℕ) : ZMod 2), ((j.val / 2 : ℕ) : ZMod 2), ((j.val : ℕ) : ZMod 2))
  left_inv s := by
    rcases s with ⟨d₂, d₁, c⟩
    fin_cases d₂ <;> fin_cases d₁ <;> fin_cases c <;> decide
  right_inv j := by
    fin_cases j <;> decide

/-- Explicit decoding values of `basisToFin8.symm` on `Fin 8`. -/
@[simp] public theorem basisToFin8_symm_0 : basisToFin8.symm 0 = (0, 0, 0) := by decide
@[simp] public theorem basisToFin8_symm_1 : basisToFin8.symm 1 = (0, 0, 1) := by decide
@[simp] public theorem basisToFin8_symm_2 : basisToFin8.symm 2 = (0, 1, 0) := by decide
@[simp] public theorem basisToFin8_symm_3 : basisToFin8.symm 3 = (0, 1, 1) := by decide
@[simp] public theorem basisToFin8_symm_4 : basisToFin8.symm 4 = (1, 0, 0) := by decide
@[simp] public theorem basisToFin8_symm_5 : basisToFin8.symm 5 = (1, 0, 1) := by decide
@[simp] public theorem basisToFin8_symm_6 : basisToFin8.symm 6 = (1, 1, 0) := by decide
@[simp] public theorem basisToFin8_symm_7 : basisToFin8.symm 7 = (1, 1, 1) := by decide

/-- Amplitude `A^{x, j}` of a quantum state `ψ` at position `x ∈ ZMod n` and internal index
`j ∈ Fin 8` (Eq. (11), `main.tex:318`). -/
public def amp {n : ℕ} (ψ : EuclideanSpace ℂ (WalkBasis n)) (x : ZMod n) (j : Fin 8) : ℂ :=
  ψ.ofLp (x, basisToFin8.symm j)

/-- Unfolding lemma for `amp`. -/
public theorem amp_eq {n : ℕ} (ψ : EuclideanSpace ℂ (WalkBasis n)) (x : ZMod n) (j : Fin 8) :
    amp ψ x j = ψ.ofLp (x, basisToFin8.symm j) := by rfl

/-- Computational basis state `|x, j⟩` indexed by `x ∈ ZMod n` and `j ∈ Fin 8` (`main.tex:316`). -/
public noncomputable def ketXJ {n : ℕ} (x : ZMod n) (j : Fin 8) :
    EuclideanSpace ℂ (WalkBasis n) :=
  Cslib.Quantum.ket (x, basisToFin8.symm j)

/-- Component evaluation of `ketXJ`. -/
public theorem ketXJ_ofLp {n : ℕ} (x : ZMod n) (j : Fin 8) (y : WalkBasis n) :
    (ketXJ x j).ofLp y = if y = (x, basisToFin8.symm j) then 1 else 0 := by
  exact Cslib.Quantum.ket_apply _ _

/-! ### Section 3: QHFM-P Parameters, Initial State, Probabilities, and Hash Function -/

/-- Parameter tuple `(n, m, l, θ₀, θ₁, α)` of the QHFM-P hash scheme (Section 3,
`main.tex:104`). -/
public structure QHFMParams where
  /-- Number of nodes in the cycle (odd positive integer). -/
  n : ℕ
  /-- Number of hash bits contributed by each node. -/
  m : ℕ
  /-- Number of decimal digits extracted from each node probability. -/
  l : ℕ
  /-- `n` is odd (hence positive). -/
  hn_odd : n % 2 = 1
  /-- `m` is positive. -/
  hm_pos : 0 < m
  /-- `l` is positive. -/
  hl_pos : 0 < l
  /-- Coin parameter `θ₀ ∈ (0, π/2)` for QW1M-P. -/
  θ₀ : ℝ
  /-- Coin parameter `θ₁ ∈ (0, π/2)` for QW2M-P. -/
  θ₁ : ℝ
  /-- Initial-state parameter `α ∈ (0, π/2)`. -/
  α : ℝ
  /-- `θ₀ ∈ (0, π/2)`. -/
  hθ₀ : θ₀ ∈ Set.Ioo 0 (Real.pi / 2)
  /-- `θ₁ ∈ (0, π/2)`. -/
  hθ₁ : θ₁ ∈ Set.Ioo 0 (Real.pi / 2)
  /-- `α ∈ (0, π/2)`. -/
  hα : α ∈ Set.Ioo 0 (Real.pi / 2)

/-- Every `QHFMParams` has `0 < n` since `n % 2 = 1`. -/
public theorem QHFMParams.n_pos (P : QHFMParams) : 0 < P.n := by
  have := P.hn_odd
  omega

/-- Every `QHFMParams` yields `[NeZero P.n]`. -/
public instance instNeZeroQHFMParamsN (P : QHFMParams) : NeZero P.n :=
  ⟨Nat.ne_of_gt P.n_pos⟩

/-- Initial quantum state `|ψ₀⟩ = cos α |0, 1, 0, 0⟩ + sin α |0, 1, 0, 1⟩` (Step 1,
`main.tex:106`). -/
public noncomputable def initialState (n : ℕ) (α : ℝ) :
    EuclideanSpace ℂ (WalkBasis n) :=
  (Real.cos α : ℂ) • Cslib.Quantum.ket (0, (1, 0, 0)) +
    (Real.sin α : ℂ) • Cslib.Quantum.ket (0, (1, 0, 1))

/-- Component amplitudes of `initialState n α`. -/
public theorem initialState_ofLp (n : ℕ) (α : ℝ) (s : WalkBasis n) :
    (initialState n α).ofLp s =
      (if s = (0, (1, 0, 0)) then (Real.cos α : ℂ) else 0) +
      (if s = (0, (1, 0, 1)) then (Real.sin α : ℂ) else 0) := by
  simp only [initialState, WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply,
    Cslib.Quantum.ket_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]

/-- The initial state `|ψ₀⟩` has unit `ℓ²`-norm: `‖|ψ₀⟩‖ = 1` (`main.tex:106`). -/
public theorem norm_initialState (n : ℕ) [NeZero n] (α : ℝ) :
    ‖initialState n α‖ = 1 := by
  have hsq : ‖initialState n α‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hne : ((0 : ZMod n), ((1 : ZMod 2), (0 : ZMod 2), (0 : ZMod 2))) ≠
        ((0 : ZMod n), ((1 : ZMod 2), (0 : ZMod 2), (1 : ZMod 2))) := by
      intro h
      have h' := congrArg (fun p : WalkBasis n ↦ p.2.2.2) h
      exact zero_ne_one h'
    have hterm : ∀ s : WalkBasis n, ‖(initialState n α).ofLp s‖ ^ 2 =
        (if s = (0, (1, 0, 0)) then (Real.cos α) ^ 2 else 0) +
        (if s = (0, (1, 0, 1)) then (Real.sin α) ^ 2 else 0) := by
      intro s
      rw [initialState_ofLp]
      by_cases hs0 : s = (0, (1, 0, 0))
      · simp only [hs0, hne, ↓reduceIte, add_zero, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      · by_cases hs1 : s = (0, (1, 0, 1))
        · simp only [hs1, hne.symm, ↓reduceIte, zero_add, Complex.norm_real, Real.norm_eq_abs,
            sq_abs]
        · simp only [hs0, hs1, ↓reduceIte, add_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, zero_pow]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact Real.cos_sq_add_sin_sq α
  nlinarith [norm_nonneg (initialState n α)]

/-- Final quantum state `|ψ_t⟩ = U_{msg} |ψ₀⟩` after processing `msg` (Step 2, `main.tex:107`). -/
public noncomputable def finalState (n : ℕ) [NeZero n] (θ₀ θ₁ α : ℝ) (msg : List Bool) :
    EuclideanSpace ℂ (WalkBasis n) :=
  Cslib.Quantum.unitaryEquiv (evolutionUnitary n θ₀ θ₁ msg) (initialState n α)

/-- Unfolding of `finalState`. -/
public theorem finalState_eq (n : ℕ) [NeZero n] (θ₀ θ₁ α : ℝ) (msg : List Bool) :
    finalState n θ₀ θ₁ α msg =
      Cslib.Quantum.unitaryEquiv (evolutionUnitary n θ₀ θ₁ msg) (initialState n α) := by rfl

/-- Unitary evolution preserves normalization: `‖U_{msg} |ψ₀⟩‖ = 1` (`main.tex:107`). -/
public theorem norm_finalState (n : ℕ) [NeZero n] (θ₀ θ₁ α : ℝ) (msg : List Bool) :
    ‖finalState n θ₀ θ₁ α msg‖ = 1 := by
  rw [finalState, LinearIsometryEquiv.norm_map, norm_initialState]

/-- Probability `p_x = ∑_{d₂, d₁, c} |⟨x, d₂, d₁, c | ψ⟩|²` of locating the walker at node `x`
(Step 2, `main.tex:107`), defined via `Cslib.Quantum.measureProb`. -/
public noncomputable def posProb {n : ℕ} [NeZero n] (ψ : EuclideanSpace ℂ (WalkBasis n))
    (x : ZMod n) : ℝ :=
  Cslib.Quantum.measureProb ψ (Finset.univ.filter fun s : WalkBasis n ↦ s.1 = x)

/-- Explicit sum formula for `posProb`: `p_x = ∑ s : LocalBasis, ‖ψ (x, s)‖ ^ 2`. -/
public theorem posProb_eq_sum_local {n : ℕ} [NeZero n] (ψ : EuclideanSpace ℂ (WalkBasis n))
    (x : ZMod n) :
    posProb ψ x = ∑ s : LocalBasis, ‖ψ.ofLp (x, s)‖ ^ 2 := by
  unfold posProb Cslib.Quantum.measureProb
  refine Finset.sum_bij (fun p _ ↦ p.2) ?_ ?_ ?_ ?_
  · intro _ _
    exact Finset.mem_univ _
  · intro a ha b hb h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact Prod.ext (ha.trans hb.symm) h2
  · intro s _
    exact ⟨(x, s), by simp, rfl⟩
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [← hp]

/-- Explicit sum formula over `j ∈ Fin 8`: `p_x = ∑ j : Fin 8, ‖amp ψ x j‖ ^ 2`. -/
public theorem posProb_eq_sum_fin8 {n : ℕ} [NeZero n] (ψ : EuclideanSpace ℂ (WalkBasis n))
    (x : ZMod n) :
    posProb ψ x = ∑ j : Fin 8, ‖amp ψ x j‖ ^ 2 := by
  rw [posProb_eq_sum_local]
  exact (Equiv.sum_comp basisToFin8.symm (fun s : LocalBasis ↦ ‖ψ.ofLp (x, s)‖ ^ 2)).symm

/-- Position probability distribution `prob = (p_0, ..., p_{n-1})` as a `PMF (ZMod n)`, obtained
by marginalizing `Cslib.Quantum.measure` onto the position register (Step 2, `main.tex:107`). -/
public noncomputable def posPMF (n : ℕ) [NeZero n] (θ₀ θ₁ α : ℝ) (msg : List Bool) :
    PMF (ZMod n) :=
  (Cslib.Quantum.measure (finalState n θ₀ θ₁ α msg) (norm_finalState n θ₀ θ₁ α msg)).map Prod.fst

/-- `posPMF` evaluates at `x ∈ ZMod n` to `ENNReal.ofReal (posProb (finalState ...) x)`. -/
public theorem posPMF_apply (n : ℕ) [NeZero n] (θ₀ θ₁ α : ℝ) (msg : List Bool) (x : ZMod n) :
    posPMF n θ₀ θ₁ α msg x = ENNReal.ofReal (posProb (finalState n θ₀ θ₁ α msg) x) := by
  rw [posPMF, PMF.map_apply, tsum_fintype, posProb_eq_sum_local,
    ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _, Fintype.sum_prod_type]
  trans ∑ y : ZMod n,
      if x = y then
        ∑ s : LocalBasis, ENNReal.ofReal (‖(finalState n θ₀ θ₁ α msg).ofLp (y, s)‖ ^ 2)
      else 0
  · refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hxy : x = y
    · simp only [hxy, ↓reduceIte, Cslib.Quantum.measure_apply]
    · simp only [hxy, ↓reduceIte, Finset.sum_const_zero]
  · simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Integer value `⌊p_x · 10^l⌋ mod 2^m` extracted at a node probability `p_x ≥ 0` (Step 3,
`main.tex:108`). -/
public noncomputable def blockVal (m l : ℕ) (p : ℝ) : ℕ :=
  Nat.floor (p * (10 : ℝ) ^ l) % 2 ^ m

/-- Every extracted node integer lies in `[0, 2^m)`. -/
public theorem blockVal_lt (m l : ℕ) (p : ℝ) : blockVal m l p < 2 ^ m :=
  Nat.mod_lt _ (Nat.two_pow_pos m)

/-- Unfolding of `blockVal`. -/
public theorem blockVal_eq (m l : ℕ) (p : ℝ) :
    blockVal m l p = Nat.floor (p * (10 : ℝ) ^ l) % 2 ^ m := by rfl

/-- The `m`-bit binary representation (MSB-first) of `v mod 2^m` (Step 3, `main.tex:108`). -/
public def blockBits (m : ℕ) (v : ℕ) : Fin m → Bool :=
  fun k ↦ Nat.testBit v (m - 1 - k.val)

/-- Bit evaluation of `blockBits`. -/
public theorem blockBits_apply (m v : ℕ) (k : Fin m) :
    blockBits m v k = Nat.testBit v (m - 1 - k.val) := by rfl

/-- The `n × m`-bit QHFM-P hash value `H(msg) = B_0 ‖ B_1 ‖ ... ‖ B_{n-1}` (Step 3,
`main.tex:108`). -/
public noncomputable def qhfmHash (P : QHFMParams) (msg : List Bool) : Fin (P.n * P.m) → Bool :=
  fun idx ↦
    let pair := finProdFinEquiv.symm idx
    let x : ZMod P.n := (pair.1.val : ZMod P.n)
    let p := posProb (finalState P.n P.θ₀ P.θ₁ P.α msg) x
    blockBits P.m (blockVal P.m P.l p) pair.2

/-- Explicit bit-index characterization of `qhfmHash`. -/
public theorem qhfmHash_apply (P : QHFMParams) (msg : List Bool) (idx : Fin (P.n * P.m)) :
    qhfmHash P msg idx =
      blockBits P.m
        (blockVal P.m P.l
          (posProb (finalState P.n P.θ₀ P.θ₁ P.α msg)
            ((finProdFinEquiv.symm idx).1.val : ZMod P.n)))
        (finProdFinEquiv.symm idx).2 := by
  rfl

/-! ### Concrete Paper Instances: `QHFM-P-296` and `QHFM-P-264` (Section 4, `main.tex:114`) -/

/-- The `QHFM-P-296` parameter instance: `n = 37, m = 8, l = 8, θ₀ = π/4, θ₁ = π/3, α = π/4`
(`main.tex:114`). -/
public noncomputable def qhfmP296Params : QHFMParams where
  n := 37
  m := 8
  l := 8
  hn_odd := by decide
  hm_pos := by decide
  hl_pos := by decide
  θ₀ := Real.pi / 4
  θ₁ := Real.pi / 3
  α := Real.pi / 4
  hθ₀ := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  hθ₁ := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  hα := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

/-- The `QHFM-P-264` parameter instance: `n = 33, m = 8, l = 8, θ₀ = π/4, θ₁ = π/3, α = π/4`
(`main.tex:114`). -/
public noncomputable def qhfmP264Params : QHFMParams where
  n := 33
  m := 8
  l := 8
  hn_odd := by decide
  hm_pos := by decide
  hl_pos := by decide
  θ₀ := Real.pi / 4
  θ₁ := Real.pi / 3
  α := Real.pi / 4
  hθ₀ := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  hθ₁ := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  hα := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

/-- Parameter projections for `qhfmP296Params`. -/
@[simp] public theorem qhfmP296Params_n : qhfmP296Params.n = 37 := by rfl
/-- `m = 8` for `qhfmP296Params`. -/
@[simp] public theorem qhfmP296Params_m : qhfmP296Params.m = 8 := by rfl
/-- `l = 8` for `qhfmP296Params`. -/
@[simp] public theorem qhfmP296Params_l : qhfmP296Params.l = 8 := by rfl
/-- `θ₀ = π/4` for `qhfmP296Params`. -/
@[simp] public theorem qhfmP296Params_θ₀ : qhfmP296Params.θ₀ = Real.pi / 4 := by rfl
/-- `θ₁ = π/3` for `qhfmP296Params`. -/
@[simp] public theorem qhfmP296Params_θ₁ : qhfmP296Params.θ₁ = Real.pi / 3 := by rfl
/-- `α = π/4` for `qhfmP296Params`. -/
@[simp] public theorem qhfmP296Params_α : qhfmP296Params.α = Real.pi / 4 := by rfl

/-- Parameter projections for `qhfmP264Params`. -/
@[simp] public theorem qhfmP264Params_n : qhfmP264Params.n = 33 := by rfl
/-- `m = 8` for `qhfmP264Params`. -/
@[simp] public theorem qhfmP264Params_m : qhfmP264Params.m = 8 := by rfl
/-- `l = 8` for `qhfmP264Params`. -/
@[simp] public theorem qhfmP264Params_l : qhfmP264Params.l = 8 := by rfl
/-- `θ₀ = π/4` for `qhfmP264Params`. -/
@[simp] public theorem qhfmP264Params_θ₀ : qhfmP264Params.θ₀ = Real.pi / 4 := by rfl
/-- `θ₁ = π/3` for `qhfmP264Params`. -/
@[simp] public theorem qhfmP264Params_θ₁ : qhfmP264Params.θ₁ = Real.pi / 3 := by rfl
/-- `α = π/4` for `qhfmP264Params`. -/
@[simp] public theorem qhfmP264Params_α : qhfmP264Params.α = Real.pi / 4 := by rfl

/-- Output length of `QHFM-P-296` is `37 × 8 = 296` bits (`main.tex:114`). -/
public theorem qhfmP296_output_len : qhfmP296Params.n * qhfmP296Params.m = 296 := by rfl

/-- Output length of `QHFM-P-264` is `33 × 8 = 264` bits (`main.tex:114`). -/
public theorem qhfmP264_output_len : qhfmP264Params.n * qhfmP264Params.m = 264 := by rfl

end Papers.arxiv_2308_05357
