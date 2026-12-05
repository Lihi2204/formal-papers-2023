module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Lyu, Avishay Tal, Hongxun Wu, Junzhao
   Yang, "Tight Time-Space Lower Bounds for Constant-Pass Learning", arXiv:2310.08070,
   https://arxiv.org/abs/2310.08070. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2310_08070.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Block Gaussian Elimination over `𝔽₂` (`arXiv:2310.08070`, Appendix C.2)

This module formalizes the linear-algebraic core of Appendix C (`upperbound.tex:58-75`) of
Lyu–Tal–Wu–Yang (`arXiv:2310.08070`):

- The invertibility probability bound (`≥ 1 / 4`) for uniformly random `b × b` matrices over
  `ZMod 2` (`unifProb_isUnit_det_zmod2`).
- Padded block Gauss–Jordan elimination over `ZMod 2` (`blockGEStep`, `blockGERun`, `PivotsOK`).
- Algebraic correctness of block Gauss–Jordan elimination when all `K` pivots are invertible
  (`blockGE_correct`).
- Schur-complement independence and pivot invertibility lower bound `≥ 4^(-K)` on uniformly
  random `n × n` matrices over `ZMod 2` (`unifProb_pivotsOK`).

## Main definitions

- `padMatrix`, `padVec`, `matBlock`, `vecBlock`, `vecToBlock`, `initAugBlocks`
- `blockGEStep`, `blockGERun`, `blockGEEntry`, `PivotsOK`

## Main results

- `unifProb_isUnit_det_zmod2`: `unifProb (fun M => IsUnit M.det) ≥ 1 / 4`.
- `blockGE_correct`: exact recovery of `x` from `A *ᵥ x = rhs` when `PivotsOK A K`.
- `unifProb_pivotsOK`: `unifProb (fun A => PivotsOK A K) ≥ (1 / 4) ^ K`.
-/

public section

namespace Papers.arxiv_2310_08070

open scoped Matrix

/-! ### Invertibility probability of random `𝔽₂` matrices (`upperbound.tex:64`) -/

private theorem prod_one_sub_inv_two_pow_ge (b : ℕ) :
    (1 : ℝ) / 4 ≤ ∏ i : Fin b, (1 - (2 : ℝ)⁻¹ ^ (i.val + 1)) := by
  have htail : ∀ m : ℕ,
      (1 : ℝ) / 2 + (2 : ℝ)⁻¹ ^ (m + 1) ≤
        ∏ j ∈ Finset.range m, (1 - (2 : ℝ)⁻¹ ^ (j + 2)) := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [Finset.prod_range_succ]
      have hpow_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (m + 2) := by positivity
      have hpow_le : (2 : ℝ)⁻¹ ^ (m + 2) ≤ 1 / 4 := by
        calc (2 : ℝ)⁻¹ ^ (m + 2) = (2 : ℝ)⁻¹ ^ m * ((2 : ℝ)⁻¹ ^ 2) := by ring
          _ ≤ 1 * (1 / 4) := by
              have h1 : (2 : ℝ)⁻¹ ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
              linarith
          _ = 1 / 4 := one_mul _
      have hhalf : (2 : ℝ)⁻¹ ^ (m + 1) = 2 * (2 : ℝ)⁻¹ ^ (m + 2) := by ring
      have hnonneg : (0 : ℝ) ≤ 1 - (2 : ℝ)⁻¹ ^ (m + 2) := by linarith
      calc (1 : ℝ) / 2 + (2 : ℝ)⁻¹ ^ (m + 2)
          ≤ ((1 : ℝ) / 2 + (2 : ℝ)⁻¹ ^ (m + 1)) * (1 - (2 : ℝ)⁻¹ ^ (m + 2)) := by
            rw [hhalf]
            nlinarith
        _ ≤ (∏ j ∈ Finset.range m, (1 - (2 : ℝ)⁻¹ ^ (j + 2))) *
              (1 - (2 : ℝ)⁻¹ ^ (m + 2)) :=
            mul_le_mul_of_nonneg_right ih hnonneg
  cases b with
  | zero => norm_num
  | succ m =>
    rw [Fin.prod_univ_succ]
    simp only [Fin.val_zero]
    have h0 : (1 - (2 : ℝ)⁻¹ ^ (0 + 1)) = 1 / 2 := by norm_num
    rw [h0]
    have hfin : (∏ x : Fin m, (1 - (2 : ℝ)⁻¹ ^ (x.succ.val + 1))) =
        ∏ j ∈ Finset.range m, (1 - (2 : ℝ)⁻¹ ^ (j + 2)) := by
      rw [← Fin.prod_univ_eq_prod_range (fun j => 1 - (2 : ℝ)⁻¹ ^ (j + 2)) m]
      rfl
    rw [hfin]
    have hm := htail m
    have hpos : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (m + 1) := by positivity
    linarith

/-- A uniformly random `b × b` matrix over `ZMod 2` is invertible with probability at least `1/4`
(`upperbound.tex:64`). -/
theorem unifProb_isUnit_det_zmod2 (b : ℕ) :
    (1 : ℝ) / 4 ≤ unifProb (fun M : Matrix (Fin b) (Fin b) (ZMod 2) => IsUnit M.det) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [unifProb_eq_card_div]
  have hbij :
      (Finset.univ.filter fun M : Matrix (Fin b) (Fin b) (ZMod 2) => IsUnit M.det).card =
      Nat.card (Matrix.GeneralLinearGroup (Fin b) (ZMod 2)) := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
    let e : { M : Matrix (Fin b) (Fin b) (ZMod 2) // IsUnit M.det } ≃
        Matrix.GeneralLinearGroup (Fin b) (ZMod 2) :=
      { toFun := fun M => Matrix.GeneralLinearGroup.mkOfDetNeZero M.1 M.2.ne_zero
        invFun := fun g => ⟨g.1, (Matrix.isUnit_iff_isUnit_det g.1).mp g.isUnit⟩
        left_inv := fun M => by ext i j; rfl
        right_inv := fun g => by ext i j; rfl }
    exact Fintype.card_congr e
  rw [hbij, Matrix.card_GL_field]
  have hcardM : (Fintype.card (Matrix (Fin b) (Fin b) (ZMod 2)) : ℝ) =
      ∏ _i : Fin b, (2 : ℝ) ^ b := by
    have hcard_nat : Fintype.card (Matrix (Fin b) (Fin b) (ZMod 2)) = 2 ^ (b * b) := by
      change Fintype.card (Fin b → Fin b → ZMod 2) = 2 ^ (b * b)
      simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_mul]
    rw [hcard_nat, Nat.cast_pow, Nat.cast_ofNat, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← pow_mul]
  rw [hcardM, ZMod.card, Nat.cast_prod, ← Finset.prod_div_distrib]
  have hrev : (∏ i : Fin b, ((2 ^ b - 2 ^ i.val : ℕ) : ℝ) / (2 : ℝ) ^ b) =
      ∏ i : Fin b, (1 - (2 : ℝ)⁻¹ ^ (i.val + 1)) := by
    rw [← Equiv.prod_comp (Fin.revPerm (n := b))]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Fin.revPerm_apply]
    have hle : 2 ^ (Fin.rev i).val ≤ 2 ^ b :=
      Nat.pow_le_pow_right (by norm_num) (le_of_lt (Fin.rev i).isLt)
    rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, sub_div,
      div_self (pow_ne_zero b (by norm_num))]
    congr 1
    have hval : (Fin.rev i).val + (i.val + 1) = b := by
      have := i.isLt
      simp only [Fin.val_rev]
      omega
    rw [inv_pow, ← one_div, div_eq_div_iff (pow_ne_zero b (by norm_num))
      (pow_ne_zero (i.val + 1) (by norm_num)), one_mul, ← pow_add, hval]
  rw [hrev]
  exact prod_one_sub_inv_two_pow_ge b

/-! ### Block Gaussian elimination over `𝔽₂` (`upperbound.tex:58-75`) -/

/-- Padded `(K · b) × (K · b)` matrix embedding `A : Matrix (Fin n) (Fin n) (ZMod 2)` in the
top-left `n × n` corner and the identity matrix on indices `≥ n`. -/
def padMatrix {n K b : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2)) :
    Matrix (Fin (K * b)) (Fin (K * b)) (ZMod 2) :=
  Matrix.of fun i j =>
    if hi : i.val < n then
      if hj : j.val < n then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else
      if i = j then 1 else 0

theorem padMatrix_apply {n K b : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2))
    (i j : Fin (K * b)) :
    padMatrix (K := K) (b := b) A i j =
      if hi : i.val < n then
        if hj : j.val < n then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
      else if i = j then 1 else 0 := by
  rfl

/-- Padded length-`(K · b)` vector embedding `v : Fin n → ZMod 2` with zeros at indices `≥ n`. -/
def padVec {n K b : ℕ} (v : Fin n → ZMod 2) : Fin (K * b) → ZMod 2 :=
  fun i => if hi : i.val < n then v ⟨i.val, hi⟩ else 0

theorem padVec_apply {n K b : ℕ} (v : Fin n → ZMod 2) (i : Fin (K * b)) :
    padVec (K := K) (b := b) v i = if hi : i.val < n then v ⟨i.val, hi⟩ else 0 := by
  rfl

/-- Extract the `(j, k)`-th `b × b` block of a `(K · b) × (K · b)` matrix. -/
def matBlock {K b : ℕ} (M : Matrix (Fin (K * b)) (Fin (K * b)) (ZMod 2))
    (j k : Fin K) : Matrix (Fin b) (Fin b) (ZMod 2) :=
  Matrix.of fun r c =>
    M ⟨j.val * b + r.val, by have := j.isLt; have := r.isLt; nlinarith⟩
      ⟨k.val * b + c.val, by have := k.isLt; have := c.isLt; nlinarith⟩

theorem matBlock_apply {K b : ℕ} (M : Matrix (Fin (K * b)) (Fin (K * b)) (ZMod 2))
    (j k : Fin K) (r c : Fin b) :
    matBlock M j k r c =
      M ⟨j.val * b + r.val, by have := j.isLt; have := r.isLt; nlinarith⟩
        ⟨k.val * b + c.val, by have := k.isLt; have := c.isLt; nlinarith⟩ := by
  rfl

/-- Extract the `j`-th `b`-vector slice of a length-`(K · b)` vector. -/
def vecBlock {K b : ℕ} (v : Fin (K * b) → ZMod 2) (j : Fin K) : Fin b → ZMod 2 :=
  fun r => v ⟨j.val * b + r.val, by have := j.isLt; have := r.isLt; nlinarith⟩

theorem vecBlock_apply {K b : ℕ} (v : Fin (K * b) → ZMod 2) (j : Fin K) (r : Fin b) :
    vecBlock v j r = v ⟨j.val * b + r.val, by have := j.isLt; have := r.isLt; nlinarith⟩ := by
  rfl

/-- Place a `b`-vector into column `0` of a `b × b` block (with zeros elsewhere). -/
def vecToBlock {b : ℕ} (v : Fin b → ZMod 2) : Matrix (Fin b) (Fin b) (ZMod 2) :=
  Matrix.of fun r c => if c.val = 0 then v r else 0

theorem vecToBlock_apply {b : ℕ} (v : Fin b → ZMod 2) (r c : Fin b) :
    vecToBlock v r c = if c.val = 0 then v r else 0 := by
  rfl

/-- One step of block Gauss–Jordan elimination on an augmented `K × (K + 1)` block matrix
of `Option (Matrix (Fin b) (Fin b) (ZMod 2))` blocks, pivoting on diagonal block `p : Fin K`. -/
noncomputable def blockGEStep {K b : ℕ} (p : Fin K)
    (M : Fin K → Fin (K + 1) → Option (Matrix (Fin b) (Fin b) (ZMod 2))) :
    Fin K → Fin (K + 1) → Option (Matrix (Fin b) (Fin b) (ZMod 2)) := by
  classical
  exact fun j k =>
    match M p ⟨p.val, Nat.lt_succ_of_lt p.isLt⟩,
          M p k, M j ⟨p.val, Nat.lt_succ_of_lt p.isLt⟩, M j k with
    | some piv, some row_pk, some col_jp, some cur_jk =>
      if IsUnit piv.det then
        if j = p then some (piv⁻¹ * row_pk)
        else some (cur_jk - col_jp * piv⁻¹ * row_pk)
      else none
    | _, _, _, _ => none

theorem blockGEStep_apply {K b : ℕ} (p : Fin K)
    (M : Fin K → Fin (K + 1) → Option (Matrix (Fin b) (Fin b) (ZMod 2)))
    (j : Fin K) (k : Fin (K + 1)) :
    blockGEStep p M j k =
      match M p ⟨p.val, Nat.lt_succ_of_lt p.isLt⟩,
            M p k, M j ⟨p.val, Nat.lt_succ_of_lt p.isLt⟩, M j k with
      | some piv, some row_pk, some col_jp, some cur_jk =>
        @ite _ (IsUnit piv.det) (Classical.propDecidable _)
          (if j = p then some (piv⁻¹ * row_pk)
           else some (cur_jk - col_jp * piv⁻¹ * row_pk))
          none
      | _, _, _, _ => none := by
  classical
  simp only [blockGEStep]
  cases M p ⟨p.val, Nat.lt_succ_of_lt p.isLt⟩ <;>
    cases M p k <;> cases M j ⟨p.val, Nat.lt_succ_of_lt p.isLt⟩ <;> cases M j k <;>
    simp

/-- State of block Gauss–Jordan elimination after `s ≤ K` pivot steps. -/
noncomputable def blockGERun {K b : ℕ}
    (M₀ : Fin K → Fin (K + 1) → Option (Matrix (Fin b) (Fin b) (ZMod 2))) :
    (s : ℕ) → s ≤ K → Fin K → Fin (K + 1) → Option (Matrix (Fin b) (Fin b) (ZMod 2))
  | 0, _ => M₀
  | s + 1, hs => blockGEStep ⟨s, hs⟩ (blockGERun M₀ s (Nat.le_of_succ_le hs))

@[simp]
theorem blockGERun_zero {K b : ℕ}
    (M₀ : Fin K → Fin (K + 1) → Option (Matrix (Fin b) (Fin b) (ZMod 2)))
    (h0 : 0 ≤ K) :
    blockGERun M₀ 0 h0 = M₀ := by
  rfl

@[simp]
theorem blockGERun_succ {K b : ℕ}
    (M₀ : Fin K → Fin (K + 1) → Option (Matrix (Fin b) (Fin b) (ZMod 2)))
    (s : ℕ) (hs : s + 1 ≤ K) :
    blockGERun M₀ (s + 1) hs = blockGEStep ⟨s, hs⟩ (blockGERun M₀ s (Nat.le_of_succ_le hs)) := by
  rfl

/-- Initial augmented block matrix for `[padMatrix A | padVec rhs]`. -/
def initAugBlocks {n K b : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2))
    (rhs : Fin n → ZMod 2) :
    Fin K → Fin (K + 1) → Option (Matrix (Fin b) (Fin b) (ZMod 2)) :=
  fun j k =>
    if hk : k.val < K then some (matBlock (padMatrix (K := K) (b := b) A) j ⟨k.val, hk⟩)
    else some (vecToBlock (vecBlock (padVec (K := K) (b := b) rhs) j))

theorem initAugBlocks_apply {n K b : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2))
    (rhs : Fin n → ZMod 2) (j : Fin K) (k : Fin (K + 1)) :
    initAugBlocks (K := K) (b := b) A rhs j k =
      if hk : k.val < K then some (matBlock (padMatrix (K := K) (b := b) A) j ⟨k.val, hk⟩)
      else some (vecToBlock (vecBlock (padVec (K := K) (b := b) rhs) j)) := by
  rfl

/-- Block matrix entry extracted from `blockGERun` (returns `0` on `none`). -/
noncomputable def blockGEEntry {n K b : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2))
    (rhs : Fin n → ZMod 2) (s : ℕ) (hs : s ≤ K) (j : Fin K) (k : Fin (K + 1)) :
    Matrix (Fin b) (Fin b) (ZMod 2) :=
  (blockGERun (initAugBlocks (K := K) (b := b) A rhs) s hs j k).getD 0

/-- Predicate asserting that the first `s ≤ K` pivots of block Gauss–Jordan elimination on
`padMatrix A` are all invertible. -/
def PivotsOK {n K b : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2)) (s : ℕ) (hs : s ≤ K) : Prop :=
  ∀ i : Fin s,
    ∃ P : Matrix (Fin b) (Fin b) (ZMod 2),
      blockGERun (initAugBlocks (K := K) (b := b) A 0) i.val (by omega)
        ⟨i.val, by omega⟩ ⟨i.val, by omega⟩ = some P ∧ IsUnit P.det

theorem pivotsOK_iff {n K b : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2)) (s : ℕ) (hs : s ≤ K) :
    PivotsOK (K := K) (b := b) A s hs ↔
      ∀ i : Fin s,
        ∃ P : Matrix (Fin b) (Fin b) (ZMod 2),
          blockGERun (initAugBlocks (K := K) (b := b) A 0) i.val (by omega)
            ⟨i.val, by omega⟩ ⟨i.val, by omega⟩ = some P ∧ IsUnit P.det := by
  rfl

theorem blockGERun_A_indep_rhs {n K b : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2))
    (rhs : Fin n → ZMod 2) (s : ℕ) (hs : s ≤ K) (j k : Fin K) :
    blockGERun (initAugBlocks (K := K) (b := b) A rhs) s hs j ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ =
      blockGERun (initAugBlocks (K := K) (b := b) A 0) s hs j
        ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ := by
  induction s generalizing j k with
  | zero => simp [blockGERun, initAugBlocks, k.isLt]
  | succ s ih =>
    simp only [blockGERun, blockGEStep]
    have hs' : s ≤ K := Nat.le_of_succ_le hs
    rw [ih hs' ⟨s, hs⟩ ⟨s, hs⟩, ih hs' ⟨s, hs⟩ k, ih hs' j ⟨s, hs⟩, ih hs' j k]

theorem blockGERun_some_of_pivotsOK {n K b : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2))
    (rhs : Fin n → ZMod 2) (s : ℕ) (hs : s ≤ K) (hok : PivotsOK (K := K) (b := b) A s hs)
    (j : Fin K) (k : Fin (K + 1)) :
    (blockGERun (initAugBlocks (K := K) (b := b) A rhs) s hs j k).isSome := by
  classical
  induction s generalizing j k with
  | zero =>
    simp only [blockGERun, initAugBlocks]
    split_ifs <;> rfl
  | succ s ih =>
    have hs' : s ≤ K := Nat.le_of_succ_le hs
    have hok_prev : PivotsOK (K := K) (b := b) A s hs' :=
      fun i => hok ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    have hs2 := ih hs' hok_prev ⟨s, hs⟩ k
    have hs3 := ih hs' hok_prev j ⟨s, Nat.lt_succ_of_lt hs⟩
    have hs4 := ih hs' hok_prev j k
    obtain ⟨P, hP, hPunit⟩ := hok ⟨s, Nat.lt_succ_self s⟩
    rw [← blockGERun_A_indep_rhs A rhs s hs' ⟨s, hs⟩ ⟨s, hs⟩] at hP
    rcases Option.isSome_iff_exists.mp hs2 with ⟨m2, hm2⟩
    rcases Option.isSome_iff_exists.mp hs3 with ⟨m3, hm3⟩
    rcases Option.isSome_iff_exists.mp hs4 with ⟨m4, hm4⟩
    simp only [blockGERun, blockGEStep, hP, hm2, hm3, hm4, hPunit, ↓reduceIte]
    split_ifs <;> rfl

/-- **Algebraic correctness of block Gauss–Jordan elimination** (`upperbound.tex:62-64`):
if all `K` pivots are invertible and `A *ᵥ x = rhs` (with `n ≤ K * b` and `b ≥ 1`), then the
final RHS blocks of `blockGERun` equal `vecToBlock (vecBlock (padVec x) j)` for every `j`. -/
theorem blockGE_correct {n K b : ℕ} (hb : 0 < b) (hn : n ≤ K * b)
    (A : Matrix (Fin n) (Fin n) (ZMod 2)) (x rhs : Fin n → ZMod 2)
    (hAx : A *ᵥ x = rhs) (hok : PivotsOK (K := K) (b := b) A K le_rfl) :
    ∀ j : Fin K,
      blockGERun (initAugBlocks (K := K) (b := b) A rhs) K le_rfl j ⟨K, Nat.lt_succ_self K⟩ =
        some (vecToBlock (vecBlock (padVec (K := K) (b := b) x) j)) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hinv : ∀ (s : ℕ) (hs : s ≤ K),
      (∀ j : Fin K,
        (∑ k : Fin K,
          blockGEEntry (K := K) (b := b) A rhs s hs j ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ *ᵥ
          vecBlock (padVec (K := K) (b := b) x) k) =
          fun r => blockGEEntry (K := K) (b := b) A rhs s hs j ⟨K, Nat.lt_succ_self K⟩ r ⟨0, hb⟩) ∧
      (∀ j : Fin K, ∀ r c : Fin b, c.val ≠ 0 →
        blockGEEntry (K := K) (b := b) A rhs s hs j ⟨K, Nat.lt_succ_self K⟩ r c = 0) ∧
      (∀ j k : Fin K, k.val < s →
        blockGEEntry (K := K) (b := b) A rhs s hs j ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ =
          if j = k then 1 else 0) := by
    intro s hs
    induction s with
    | zero =>
      refine ⟨fun j => ?_, fun j r c hc => ?_, fun _ _ hk => absurd hk (Nat.not_lt_zero _)⟩
      · funext r
        simp only [blockGEEntry, blockGERun, initAugBlocks, Fin.isLt, ↓reduceDIte,
          Option.getD_some, Finset.sum_apply, Matrix.mulVec, dotProduct, matBlock,
          Matrix.of_apply, vecBlock, vecToBlock, lt_irrefl, ite_true]
        let idx : Fin (K * b) :=
          ⟨j.val * b + r.val, by have := j.isLt; have := r.isLt; nlinarith⟩
        have hsum_eq : (∑ k : Fin K, ∑ c : Fin b,
            padMatrix (K := K) (b := b) A idx
              ⟨k.val * b + c.val, by have := k.isLt; have := c.isLt; nlinarith⟩ *
            padVec (K := K) (b := b) x
              ⟨k.val * b + c.val, by have := k.isLt; have := c.isLt; nlinarith⟩) =
            ∑ m : Fin (K * b), padMatrix (K := K) (b := b) A idx m *
              padVec (K := K) (b := b) x m := by
          let e : Fin K × Fin b ≃ Fin (K * b) := finProdFinEquiv
          rw [← Fintype.sum_prod_type']
          refine Fintype.sum_equiv e _ _ fun p => ?_
          have hp : finProdFinEquiv p =
              ⟨p.1.val * b + p.2.val, by have := p.1.isLt; have := p.2.isLt; nlinarith⟩ :=
            Fin.ext (by simp [finProdFinEquiv]; ring)
          simp only [e, hp]
        rw [hsum_eq]
        by_cases hidx : idx.val < n
        · have hrhs : padVec (K := K) (b := b) rhs idx = rhs ⟨idx.val, hidx⟩ := by
            simp [padVec, hidx]
          rw [hrhs, ← hAx, Matrix.mulVec, dotProduct]
          let emb : Fin n ↪ Fin (K * b) := (Fin.castLEOrderEmb hn).toEmbedding
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
          · rw [Finset.sum_map]
            refine Finset.sum_congr rfl fun t _ => ?_
            simp [emb, padMatrix, padVec, hidx, t.isLt]
          · intro m _ hm
            have hge : ¬ m.val < n := fun hlt =>
              hm (Finset.mem_map.mpr ⟨⟨m.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            simp [padVec, hge]
        · have hrhs : padVec (K := K) (b := b) rhs idx = 0 := by simp [padVec, hidx]
          rw [hrhs]
          refine Finset.sum_eq_zero fun m _ => ?_
          by_cases hm : m.val < n
          · have hne : idx ≠ m := fun h => hidx (h ▸ hm)
            simp [padMatrix, hidx, hne]
          · simp [padVec, hm]
      · simp [blockGEEntry, blockGERun, initAugBlocks, vecToBlock, hc]
    | succ s ih =>
      obtain ⟨hlin, hzero, hid⟩ := ih (Nat.le_of_succ_le hs)
      have hok_s : PivotsOK (K := K) (b := b) A s (Nat.le_of_succ_le hs) :=
        fun i => hok ⟨i.val, by omega⟩
      obtain ⟨P, hP0, hPunit⟩ := hok ⟨s, by omega⟩
      have hP := hP0
      rw [← blockGERun_A_indep_rhs A rhs s (Nat.le_of_succ_le hs) ⟨s, hs⟩ ⟨s, hs⟩] at hP
      have hPentry : blockGEEntry (K := K) (b := b) A rhs s (Nat.le_of_succ_le hs)
          ⟨s, hs⟩ ⟨s, Nat.lt_succ_of_lt hs⟩ = P := by
        simp [blockGEEntry, hP]
      have hstep_eq : ∀ j : Fin K, ∀ k : Fin (K + 1),
          blockGEEntry (K := K) (b := b) A rhs (s + 1) hs j k =
            if j = ⟨s, hs⟩ then
              P⁻¹ * blockGEEntry (K := K) (b := b) A rhs s (Nat.le_of_succ_le hs) ⟨s, hs⟩ k
            else
              blockGEEntry (K := K) (b := b) A rhs s (Nat.le_of_succ_le hs) j k -
                blockGEEntry (K := K) (b := b) A rhs s (Nat.le_of_succ_le hs) j
                  ⟨s, Nat.lt_succ_of_lt hs⟩ * P⁻¹ *
                blockGEEntry (K := K) (b := b) A rhs s (Nat.le_of_succ_le hs) ⟨s, hs⟩ k := by
        intro j k
        rcases Option.isSome_iff_exists.mp
            (blockGERun_some_of_pivotsOK A rhs s (Nat.le_of_succ_le hs) hok_s ⟨s, hs⟩ k)
            with ⟨mk, hmk⟩
        rcases Option.isSome_iff_exists.mp
            (blockGERun_some_of_pivotsOK A rhs s (Nat.le_of_succ_le hs) hok_s j
              ⟨s, Nat.lt_succ_of_lt hs⟩) with ⟨mjp, hmjp⟩
        rcases Option.isSome_iff_exists.mp
            (blockGERun_some_of_pivotsOK A rhs s (Nat.le_of_succ_le hs) hok_s j k)
            with ⟨mjk, hmjk⟩
        simp only [blockGEEntry, blockGERun, blockGEStep, hP, hmk, hmjp, hmjk, hPunit,
          ↓reduceIte, Option.getD_some]
        split_ifs <;> rfl
      have hPinv : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hPunit
      refine ⟨fun j => ?_, fun j r c hc => ?_, fun j k hk => ?_⟩
      · simp_rw [hstep_eq]
        by_cases hj : j = ⟨s, hs⟩
        · simp only [hj, ↓reduceIte]
          calc (∑ k : Fin K, (P⁻¹ * blockGEEntry (K := K) (b := b) A rhs s
                  (Nat.le_of_succ_le hs) ⟨s, hs⟩ ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) *ᵥ
                vecBlock (padVec (K := K) (b := b) x) k)
              = ∑ k : Fin K, P⁻¹ *ᵥ (blockGEEntry (K := K) (b := b) A rhs s
                  (Nat.le_of_succ_le hs) ⟨s, hs⟩ ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ *ᵥ
                vecBlock (padVec (K := K) (b := b) x) k) := by
                refine Finset.sum_congr rfl fun k _ => (Matrix.mulVec_mulVec _ _ _).symm
            _ = P⁻¹ *ᵥ ∑ k : Fin K, blockGEEntry (K := K) (b := b) A rhs s
                  (Nat.le_of_succ_le hs) ⟨s, hs⟩ ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ *ᵥ
                vecBlock (padVec (K := K) (b := b) x) k := (Matrix.mulVec_sum _ _ _).symm
            _ = P⁻¹ *ᵥ fun r => blockGEEntry (K := K) (b := b) A rhs s (Nat.le_of_succ_le hs)
                  ⟨s, hs⟩ ⟨K, Nat.lt_succ_self K⟩ r ⟨0, hb⟩ := by rw [hlin ⟨s, hs⟩]
            _ = fun r => (P⁻¹ * blockGEEntry (K := K) (b := b) A rhs s (Nat.le_of_succ_le hs)
                  ⟨s, hs⟩ ⟨K, Nat.lt_succ_self K⟩) r ⟨0, hb⟩ := rfl
        · simp only [hj, ↓reduceIte]
          set Q := blockGEEntry (K := K) (b := b) A rhs s (Nat.le_of_succ_le hs) j
            ⟨s, Nat.lt_succ_of_lt hs⟩ * P⁻¹
          have hsub : (∑ k : Fin K,
              (blockGEEntry (K := K) (b := b) A rhs s (Nat.le_of_succ_le hs) j
                ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ -
                Q * blockGEEntry (K := K) (b := b) A rhs s (Nat.le_of_succ_le hs) ⟨s, hs⟩
                ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) *ᵥ
              vecBlock (padVec (K := K) (b := b) x) k) =
              (∑ k : Fin K, blockGEEntry (K := K) (b := b) A rhs s (Nat.le_of_succ_le hs) j
                ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ *ᵥ vecBlock (padVec (K := K) (b := b) x) k) -
              Q *ᵥ (∑ k : Fin K, blockGEEntry (K := K) (b := b) A rhs s (Nat.le_of_succ_le hs)
                ⟨s, hs⟩ ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ *ᵥ
                vecBlock (padVec (K := K) (b := b) x) k) := by
            simp_rw [Matrix.sub_mulVec, Finset.sum_sub_distrib, ← Matrix.mulVec_mulVec,
              ← Matrix.mulVec_sum]
          rw [hsub, hlin j, hlin ⟨s, hs⟩]
          rfl
      · rw [hstep_eq]
        by_cases hj : j = ⟨s, hs⟩
        · simp only [hj, ↓reduceIte, Matrix.mul_apply]
          exact Finset.sum_eq_zero fun t _ => by rw [hzero ⟨s, hs⟩ t c hc, mul_zero]
        · simp only [hj, ↓reduceIte, Matrix.sub_apply, Matrix.mul_apply, hzero j r c hc, zero_sub,
            neg_eq_zero]
          exact Finset.sum_eq_zero fun t _ => by rw [hzero ⟨s, hs⟩ t c hc, mul_zero]
      · rw [hstep_eq]
        by_cases hks : k.val < s
        · have hkne : ⟨s, hs⟩ ≠ k := fun h => by
            have := congrArg Fin.val h; dsimp only at this; omega
          have hsk : blockGEEntry (K := K) (b := b) A rhs s (Nat.le_of_succ_le hs) ⟨s, hs⟩
              ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ = 0 := by
            rw [hid ⟨s, hs⟩ k hks]
            simp [hkne]
          by_cases hj : j = ⟨s, hs⟩
          · simp [hj, hsk, hkne]
          · simp [hj, hsk, hid j k hks]
        · have hkeq : k = ⟨s, hs⟩ := Fin.ext (by dsimp only; omega)
          subst hkeq
          by_cases hj : j = ⟨s, hs⟩
          · simp [hj, hPentry, hPinv]
          · simp [hj, hPentry, mul_assoc, hPinv]
  obtain ⟨hlin, hzero, hid⟩ := hinv K le_rfl
  intro j
  rcases Option.isSome_iff_exists.mp (blockGERun_some_of_pivotsOK A rhs K le_rfl hok j
    ⟨K, Nat.lt_succ_self K⟩) with ⟨M, hM⟩
  rw [hM]
  congr 1
  have hMentry :
      blockGEEntry (K := K) (b := b) A rhs K le_rfl j ⟨K, Nat.lt_succ_self K⟩ = M := by
    simp [blockGEEntry, hM]
  ext r c
  by_cases hc : c.val = 0
  · have hc0 : c = ⟨0, hb⟩ := Fin.ext hc
    rw [hc0, ← hMentry]
    simp only [vecToBlock, Matrix.of_apply, ↓reduceIte]
    have hlj := congrFun (hlin j) r
    rw [← hlj, Finset.sum_apply, Finset.sum_eq_single j]
    · rw [hid j j j.isLt]
      simp
    · intro k _ hkj
      have hne : j ≠ k := Ne.symm hkj
      rw [hid j k k.isLt]
      simp [hne]
    · intro hnj; exact absurd (Finset.mem_univ j) hnj
  · rw [← hMentry, hzero j r c hc, vecToBlock, Matrix.of_apply]
    simp [hc]

private def activeLen (n b j : ℕ) : ℕ := min b (n - j * b)

private def BlockZeroOutside {b : ℕ} (r c : ℕ) (M : Matrix (Fin b) (Fin b) (ZMod 2)) : Prop :=
  ∀ i j : Fin b, ¬ (i.val < r ∧ j.val < c) → M i j = 0

private def DiagBlockPadded {b : ℕ} (r : ℕ) (M : Matrix (Fin b) (Fin b) (ZMod 2)) : Prop :=
  ∀ i j : Fin b, ¬ (i.val < r ∧ j.val < r) → M i j = if i = j then 1 else 0

private theorem diagBlockPadded_det_eq {b r : ℕ} (hr : r ≤ b)
    (M : Matrix (Fin b) (Fin b) (ZMod 2)) (hM : DiagBlockPadded r M) :
    M.det = (Matrix.of fun i j : Fin r =>
      M ⟨i.val, lt_of_lt_of_le i.isLt hr⟩ ⟨j.val, lt_of_lt_of_le j.isLt hr⟩).det := by
  let e : Fin b ≃ Fin r ⊕ Fin (b - r) :=
    (finCongr (by omega : b = r + (b - r))).trans finSumFinEquiv.symm
  let M' : Matrix (Fin r ⊕ Fin (b - r)) (Fin r ⊕ Fin (b - r)) (ZMod 2) :=
    Matrix.reindex e e M
  have hdet : M.det = M'.det := (Matrix.det_reindex_self e M).symm
  rw [hdet]
  have hblocks : M' = Matrix.fromBlocks
      (Matrix.of fun i j : Fin r =>
        M ⟨i.val, lt_of_lt_of_le i.isLt hr⟩ ⟨j.val, lt_of_lt_of_le j.isLt hr⟩)
      0 0 1 := by
    ext x y
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        simp only [M', e, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁,
          Matrix.of_apply, Equiv.symm_trans_apply, Equiv.symm_symm, finSumFinEquiv_apply_left,
          finCongr_symm, finCongr_apply]
        congr 1
      | inr j =>
        simp only [M', e, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂,
          Matrix.zero_apply, Equiv.symm_trans_apply, Equiv.symm_symm]
        have hnot :
            ¬ ((finCongr (by omega : b = r + (b - r))).symm
              (finSumFinEquiv (Sum.inr j))).val < r := by
          simp
        rw [hM _ _ (fun hc => hnot hc.2)]
        simp only [ite_eq_right_iff, one_ne_zero, imp_false]
        intro h
        have := congrArg Fin.val h
        simp at this
        omega
    | inr i =>
      cases y with
      | inl j =>
        simp only [M', e, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁,
          Matrix.zero_apply, Equiv.symm_trans_apply, Equiv.symm_symm]
        have hnot :
            ¬ ((finCongr (by omega : b = r + (b - r))).symm
              (finSumFinEquiv (Sum.inr i))).val < r := by
          simp
        rw [hM _ _ (fun hc => hnot hc.1)]
        simp only [ite_eq_right_iff, one_ne_zero, imp_false]
        intro h
        have := congrArg Fin.val h
        simp at this
        omega
      | inr j =>
        simp only [M', e, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂,
          Matrix.one_apply, Equiv.symm_trans_apply, Equiv.symm_symm]
        have hnot :
            ¬ ((finCongr (by omega : b = r + (b - r))).symm
              (finSumFinEquiv (Sum.inr i))).val < r := by
          simp
        rw [hM _ _ (fun hc => hnot hc.1)]
        simp
  rw [hblocks, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]

/-- Schur-complement dependence and padding invariant of `blockGERun` on `[padMatrix A | 0]`. -/
private theorem blockGERun_schur_structure {n K b : ℕ}
    (s : ℕ) (hs : s ≤ K) :
    (∀ A₁ A₂ : Matrix (Fin n) (Fin n) (ZMod 2),
      (∀ u v : Fin n, u.val < s * b ∧ v.val < s * b → A₁ u v = A₂ u v) →
      (PivotsOK (K := K) (b := b) A₁ s hs ↔ PivotsOK (K := K) (b := b) A₂ s hs)) ∧
    (∀ (A : Matrix (Fin n) (Fin n) (ZMod 2)), PivotsOK (K := K) (b := b) A s hs →
      ∀ j k : Fin K, s ≤ j.val → s ≤ k.val →
        BlockZeroOutside (activeLen n b j.val) (activeLen n b k.val)
          (blockGEEntry (K := K) (b := b) A 0 s hs j ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ -
            matBlock (padMatrix (K := K) (b := b) A) j k)) ∧
    (∀ (A₁ A₂ : Matrix (Fin n) (Fin n) (ZMod 2)),
      (∀ u v : Fin n, u.val < s * b ∨ v.val < s * b → A₁ u v = A₂ u v) →
      ∀ j k : Fin K, s ≤ j.val → s ≤ k.val →
        PivotsOK (K := K) (b := b) A₁ s hs →
        blockGEEntry (K := K) (b := b) A₁ 0 s hs j ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ -
          matBlock (padMatrix (K := K) (b := b) A₁) j k =
        blockGEEntry (K := K) (b := b) A₂ 0 s hs j ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ -
          matBlock (padMatrix (K := K) (b := b) A₂) j k) := by
  classical
  induction s with
  | zero =>
    refine ⟨fun _ _ _ => ⟨fun h i => Fin.elim0 i, fun h i => Fin.elim0 i⟩,
      fun A _ j k _ _ r c _ => by simp [blockGEEntry, blockGERun, initAugBlocks, k.isLt],
      fun A₁ A₂ _ j k _ _ _ => by simp [blockGEEntry, blockGERun, initAugBlocks, k.isLt]⟩
  | succ s ih =>
    obtain ⟨ih_ok, ih_zero, ih_dep⟩ := ih (Nat.le_of_succ_le hs)
    have hmat_eq_lt : ∀ (A₁ A₂ : Matrix (Fin n) (Fin n) (ZMod 2)),
        (∀ u v : Fin n, u.val < (s + 1) * b ∧ v.val < (s + 1) * b → A₁ u v = A₂ u v) →
        matBlock (padMatrix (K := K) (b := b) A₁) ⟨s, hs⟩ ⟨s, hs⟩ =
          matBlock (padMatrix (K := K) (b := b) A₂) ⟨s, hs⟩ ⟨s, hs⟩ := by
      intro A₁ A₂ hA
      ext r c
      simp only [matBlock, padMatrix, Matrix.of_apply]
      split_ifs with hr hc
      · exact hA ⟨s * b + r.val, hr⟩ ⟨s * b + c.val, hc⟩
          ⟨by have := r.isLt; nlinarith, by have := c.isLt; nlinarith⟩
      · rfl
      · rfl
      · rfl
    have hstep_entry : ∀ (A : Matrix (Fin n) (Fin n) (ZMod 2))
        (hok_s : PivotsOK (K := K) (b := b) A s (Nat.le_of_succ_le hs))
        (P : Matrix (Fin b) (Fin b) (ZMod 2))
        (hP : blockGERun (initAugBlocks (K := K) (b := b) A 0) s (Nat.le_of_succ_le hs)
          ⟨s, hs⟩ ⟨s, Nat.lt_succ_of_lt hs⟩ = some P)
        (hPunit : IsUnit P.det)
        (j k : Fin K) (hj : s + 1 ≤ j.val) (_hk : s + 1 ≤ k.val),
        blockGEEntry (K := K) (b := b) A 0 (s + 1) hs j ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ -
          matBlock (padMatrix (K := K) (b := b) A) j k =
        (blockGEEntry (K := K) (b := b) A 0 s (Nat.le_of_succ_le hs) j
            ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ -
          matBlock (padMatrix (K := K) (b := b) A) j k) -
        blockGEEntry (K := K) (b := b) A 0 s (Nat.le_of_succ_le hs) j ⟨s, Nat.lt_succ_of_lt hs⟩ *
          P⁻¹ *
          blockGEEntry (K := K) (b := b) A 0 s (Nat.le_of_succ_le hs) ⟨s, hs⟩
            ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ := by
      intro A hok_s P hP hPunit j k hj _hk
      rcases Option.isSome_iff_exists.mp
          (blockGERun_some_of_pivotsOK A 0 s (Nat.le_of_succ_le hs) hok_s ⟨s, hs⟩
            ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) with ⟨mk, hmk⟩
      rcases Option.isSome_iff_exists.mp
          (blockGERun_some_of_pivotsOK A 0 s (Nat.le_of_succ_le hs) hok_s j
            ⟨s, Nat.lt_succ_of_lt hs⟩) with ⟨mjp, hmjp⟩
      rcases Option.isSome_iff_exists.mp
          (blockGERun_some_of_pivotsOK A 0 s (Nat.le_of_succ_le hs) hok_s j
            ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) with ⟨mjk, hmjk⟩
      have hjne : j ≠ ⟨s, hs⟩ := fun h => by
        have := congrArg Fin.val h; dsimp only at this; omega
      simp only [blockGEEntry, blockGERun, blockGEStep, hP, hmk, hmjp, hmjk, hPunit,
        ↓reduceIte, hjne, Option.getD_some]
      abel
    have hok_iff : ∀ A₁ A₂ : Matrix (Fin n) (Fin n) (ZMod 2),
        (∀ u v : Fin n, u.val < (s + 1) * b ∧ v.val < (s + 1) * b → A₁ u v = A₂ u v) →
        (PivotsOK (K := K) (b := b) A₁ (s + 1) hs ↔ PivotsOK (K := K) (b := b) A₂ (s + 1) hs) := by
      intro A₁ A₂ hA
      have hprev_eq : ∀ u v : Fin n, u.val < s * b ∧ v.val < s * b → A₁ u v = A₂ u v :=
        fun u v huv => hA u v ⟨by nlinarith, by nlinarith⟩
      have hsub_eq : ∀ (t : ℕ) (ht : t ≤ s) (j k : Fin K), j.val ≤ s → k.val ≤ s →
          blockGERun (initAugBlocks (K := K) (b := b) A₁ 0) t (by omega)
            j ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ =
          blockGERun (initAugBlocks (K := K) (b := b) A₂ 0) t (by omega)
            j ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ := by
        intro t ht
        induction t with
        | zero =>
          intro j k hj hk
          simp only [blockGERun, initAugBlocks, k.isLt, ↓reduceDIte]
          congr 1
          ext r c
          simp only [matBlock, padMatrix, Matrix.of_apply]
          split_ifs with hr hc
          · exact hA ⟨j.val * b + r.val, hr⟩ ⟨k.val * b + c.val, hc⟩
              ⟨by have := r.isLt; nlinarith, by have := c.isLt; nlinarith⟩
          · rfl
          · rfl
          · rfl
        | succ t iht =>
          intro j k hj hk
          simp only [blockGERun, blockGEStep]
          rw [iht (Nat.le_of_succ_le ht) ⟨t, by omega⟩ ⟨t, by omega⟩
                (by dsimp only; omega) (by dsimp only; omega),
              iht (Nat.le_of_succ_le ht) ⟨t, by omega⟩ k (by dsimp only; omega) hk,
              iht (Nat.le_of_succ_le ht) j ⟨t, by omega⟩ hj (by dsimp only; omega),
              iht (Nat.le_of_succ_le ht) j k hj hk]
      constructor <;> intro h i
      · by_cases hi : i.val < s
        · have hok2 : PivotsOK (K := K) (b := b) A₂ s (Nat.le_of_succ_le hs) :=
            (ih_ok A₁ A₂ hprev_eq).mp (fun t => h ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩)
          exact hok2 ⟨i.val, hi⟩
        · have hieq : i.val = s := by omega
          obtain ⟨P, hP, hPu⟩ := h ⟨s, Nat.lt_succ_self s⟩
          refine ⟨P, ?_, hPu⟩
          have hsq := hsub_eq s le_rfl ⟨s, hs⟩ ⟨s, hs⟩ le_rfl le_rfl
          simpa [hieq, ← hsq] using hP
      · by_cases hi : i.val < s
        · have hok1 : PivotsOK (K := K) (b := b) A₁ s (Nat.le_of_succ_le hs) :=
            (ih_ok A₁ A₂ hprev_eq).mpr (fun t => h ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩)
          exact hok1 ⟨i.val, hi⟩
        · have hieq : i.val = s := by omega
          obtain ⟨P, hP, hPu⟩ := h ⟨s, Nat.lt_succ_self s⟩
          refine ⟨P, ?_, hPu⟩
          have hsq := hsub_eq s le_rfl ⟨s, hs⟩ ⟨s, hs⟩ le_rfl le_rfl
          simpa [hieq, hsq] using hP
    refine ⟨hok_iff, fun A hok j k hj hk => ?_, fun A₁ A₂ hA j k hj hk hok₁ => ?_⟩
    · have hok_s : PivotsOK (K := K) (b := b) A s (Nat.le_of_succ_le hs) :=
        fun i => hok ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      obtain ⟨P, hP, hPu⟩ := hok ⟨s, Nat.lt_succ_self s⟩
      rw [hstep_entry A hok_s P hP hPu j k hj hk]
      intro r c hrc
      simp only [Matrix.sub_apply]
      have h1 : (blockGEEntry (K := K) (b := b) A 0 s (Nat.le_of_succ_le hs) j
          ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ -
          matBlock (padMatrix (K := K) (b := b) A) j k) r c = 0 :=
        ih_zero A hok_s j k (by omega) (by omega) r c hrc
      simp only [Matrix.sub_apply] at h1
      rw [h1, zero_sub, neg_eq_zero]
      have hMjs_zero : ∀ u v : Fin b, ¬ (u.val < activeLen n b j.val ∧ v.val < activeLen n b s) →
          blockGEEntry (K := K) (b := b) A 0 s (Nat.le_of_succ_le hs) j
            ⟨s, Nat.lt_succ_of_lt hs⟩ u v = 0 := by
        intro u v huv
        have hd := ih_zero A hok_s j ⟨s, hs⟩ (by omega) le_rfl u v huv
        have hmat0 : matBlock (padMatrix (K := K) (b := b) A) j ⟨s, hs⟩ u v = 0 := by
          simp only [matBlock, padMatrix, Matrix.of_apply]
          have hne :
              (⟨j.val * b + u.val, by have := j.isLt; have := u.isLt; nlinarith⟩ : Fin (K * b)) ≠
              ⟨s * b + v.val, by have := v.isLt; nlinarith⟩ := by
            intro h
            have hv := congrArg Fin.val h
            have := v.isLt
            nlinarith
          have hnot : ¬ (j.val * b + u.val < n ∧ s * b + v.val < n) := by
            intro ⟨h1, h2⟩
            exact huv ⟨by simp only [activeLen, lt_min_iff]; exact ⟨u.isLt, by omega⟩,
                       by simp only [activeLen, lt_min_iff]; exact ⟨v.isLt, by omega⟩⟩
          split_ifs with h1 h2
          · exact absurd ⟨h1, h2⟩ hnot
          · rfl
          · rfl
        have hsub0 : (blockGEEntry (K := K) (b := b) A 0 s (Nat.le_of_succ_le hs) j
            ⟨s, Nat.lt_succ_of_lt hs⟩) u v -
            matBlock (padMatrix (K := K) (b := b) A) j ⟨s, hs⟩ u v = 0 := hd
        rw [hmat0, sub_zero] at hsub0
        exact hsub0
      have hMsk_zero : ∀ u v : Fin b, ¬ (u.val < activeLen n b s ∧ v.val < activeLen n b k.val) →
          blockGEEntry (K := K) (b := b) A 0 s (Nat.le_of_succ_le hs) ⟨s, hs⟩
            ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ u v = 0 := by
        intro u v huv
        have hd := ih_zero A hok_s ⟨s, hs⟩ k le_rfl (by omega) u v huv
        have hmat0 : matBlock (padMatrix (K := K) (b := b) A) ⟨s, hs⟩ k u v = 0 := by
          simp only [matBlock, padMatrix, Matrix.of_apply]
          have hne : (⟨s * b + u.val, by have := u.isLt; nlinarith⟩ : Fin (K * b)) ≠
              ⟨k.val * b + v.val, by have := k.isLt; have := v.isLt; nlinarith⟩ := by
            intro h
            have hv := congrArg Fin.val h
            have := u.isLt
            nlinarith
          have hnot : ¬ (s * b + u.val < n ∧ k.val * b + v.val < n) := by
            intro ⟨h1, h2⟩
            exact huv ⟨by simp only [activeLen, lt_min_iff]; exact ⟨u.isLt, by omega⟩,
                       by simp only [activeLen, lt_min_iff]; exact ⟨v.isLt, by omega⟩⟩
          split_ifs with h1 h2
          · exact absurd ⟨h1, h2⟩ hnot
          · rfl
          · rfl
        have hsub0 : (blockGEEntry (K := K) (b := b) A 0 s (Nat.le_of_succ_le hs) ⟨s, hs⟩
            ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) u v -
            matBlock (padMatrix (K := K) (b := b) A) ⟨s, hs⟩ k u v = 0 := hd
        rw [hmat0, sub_zero] at hsub0
        exact hsub0
      simp only [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun t _ => ?_
      by_cases hr_ok : r.val < activeLen n b j.val
      · have hc_bad : ¬ c.val < activeLen n b k.val := fun hc => hrc ⟨hr_ok, hc⟩
        rw [hMsk_zero t c (fun h => hc_bad h.2), mul_zero]
      · have h0 : ∑ w : Fin b,
            blockGEEntry (K := K) (b := b) A 0 s (Nat.le_of_succ_le hs) j
              ⟨s, Nat.lt_succ_of_lt hs⟩ r w * P⁻¹ w t = 0 :=
          Finset.sum_eq_zero fun w _ => by rw [hMjs_zero r w (fun h => hr_ok h.1), zero_mul]
        rw [h0, zero_mul]
    · have hok₁_s : PivotsOK (K := K) (b := b) A₁ s (Nat.le_of_succ_le hs) :=
        fun i => hok₁ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      have hA_prev : ∀ u v : Fin n, u.val < s * b ∨ v.val < s * b → A₁ u v = A₂ u v :=
        fun u v huv => hA u v (by rcases huv with h | h <;> [left; right] <;> nlinarith)
      have hok₂ : PivotsOK (K := K) (b := b) A₂ (s + 1) hs :=
        (hok_iff A₁ A₂ (fun u v huv => hA u v (Or.inl huv.1))).mp hok₁
      have hok₂_s : PivotsOK (K := K) (b := b) A₂ s (Nat.le_of_succ_le hs) :=
        fun i => hok₂ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      obtain ⟨P₁, hP₁, hPu₁⟩ := hok₁ ⟨s, Nat.lt_succ_self s⟩
      obtain ⟨P₂, hP₂, hPu₂⟩ := hok₂ ⟨s, Nat.lt_succ_self s⟩
      have hP12 : P₁ = P₂ := by
        have hdiff := ih_dep A₁ A₂ hA_prev ⟨s, hs⟩ ⟨s, hs⟩ le_rfl le_rfl hok₁_s
        have hm := hmat_eq_lt A₁ A₂ (fun u v huv => hA u v (Or.inl huv.1))
        have hE1 : blockGEEntry (K := K) (b := b) A₁ 0 s (Nat.le_of_succ_le hs)
            ⟨s, hs⟩ ⟨s, Nat.lt_succ_of_lt hs⟩ = P₁ := by simp [blockGEEntry, hP₁]
        have hE2 : blockGEEntry (K := K) (b := b) A₂ 0 s (Nat.le_of_succ_le hs)
            ⟨s, hs⟩ ⟨s, Nat.lt_succ_of_lt hs⟩ = P₂ := by simp [blockGEEntry, hP₂]
        rw [hE1, hE2, hm] at hdiff
        exact sub_left_inj.mp hdiff
      subst hP12
      rw [hstep_entry A₁ hok₁_s P₁ hP₁ hPu₁ j k hj hk,
          hstep_entry A₂ hok₂_s P₁ hP₂ hPu₂ j k hj hk]
      have h1 := ih_dep A₁ A₂ hA_prev j k (by omega) (by omega) hok₁_s
      have h2 : blockGEEntry (K := K) (b := b) A₁ 0 s (Nat.le_of_succ_le hs) j
            ⟨s, Nat.lt_succ_of_lt hs⟩ =
          blockGEEntry (K := K) (b := b) A₂ 0 s (Nat.le_of_succ_le hs) j
            ⟨s, Nat.lt_succ_of_lt hs⟩ := by
        have hd := ih_dep A₁ A₂ hA_prev j ⟨s, hs⟩ (by omega) le_rfl hok₁_s
        have hm : matBlock (padMatrix (K := K) (b := b) A₁) j ⟨s, hs⟩ =
            matBlock (padMatrix (K := K) (b := b) A₂) j ⟨s, hs⟩ := by
          ext r c
          simp only [matBlock, padMatrix, Matrix.of_apply]
          split_ifs with hr hc
          · exact hA ⟨j.val * b + r.val, hr⟩ ⟨s * b + c.val, hc⟩
              (Or.inr (by have := c.isLt; nlinarith))
          · rfl
          · rfl
          · rfl
        rw [hm] at hd
        exact sub_left_inj.mp hd
      have h3 : blockGEEntry (K := K) (b := b) A₁ 0 s (Nat.le_of_succ_le hs) ⟨s, hs⟩
            ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ =
          blockGEEntry (K := K) (b := b) A₂ 0 s (Nat.le_of_succ_le hs) ⟨s, hs⟩
            ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ := by
        have hd := ih_dep A₁ A₂ hA_prev ⟨s, hs⟩ k le_rfl (by omega) hok₁_s
        have hm : matBlock (padMatrix (K := K) (b := b) A₁) ⟨s, hs⟩ k =
            matBlock (padMatrix (K := K) (b := b) A₂) ⟨s, hs⟩ k := by
          ext r c
          simp only [matBlock, padMatrix, Matrix.of_apply]
          split_ifs with hr hc
          · exact hA ⟨s * b + r.val, hr⟩ ⟨k.val * b + c.val, hc⟩
              (Or.inl (by have := r.isLt; nlinarith))
          · rfl
          · rfl
          · rfl
        rw [hm] at hd
        exact sub_left_inj.mp hd
      rw [h1, h2, h3]

/-- **Pivot invertibility probability** (`upperbound.tex:64`): for a uniformly random
`n × n` matrix `A` over `ZMod 2`, all `K` pivots of block Gauss–Jordan elimination are invertible
with probability at least `4^(-K)`. -/
theorem unifProb_pivotsOK {n K b : ℕ} :
    ((1 : ℝ) / 4) ^ K ≤ unifProb (fun A : Matrix (Fin n) (Fin n) (ZMod 2) =>
      PivotsOK (K := K) (b := b) A K le_rfl) := by
  classical
  suffices ∀ (s : ℕ) (hs : s ≤ K),
      ((1 : ℝ) / 4) ^ s ≤ unifProb (fun A : Matrix (Fin n) (Fin n) (ZMod 2) =>
        PivotsOK (K := K) (b := b) A s hs) from this K le_rfl
  intro s hs
  induction s with
  | zero =>
    have htr : unifProb (fun A : Matrix (Fin n) (Fin n) (ZMod 2) =>
        PivotsOK (K := K) (b := b) A 0 (Nat.zero_le K)) = 1 := by
      rw [unifProb_congr (E₂ := fun _ => True)
        (fun _ => ⟨fun _ => trivial, fun _ i => Fin.elim0 i⟩)]
      exact unifProb_true
    rw [pow_zero, htr]
  | succ s ih =>
    obtain ⟨hok_dep, hzero, hschur_dep⟩ := blockGERun_schur_structure (n := n) (K := K) (b := b)
      s (Nat.le_of_succ_le hs)
    let r := activeLen n b s
    let inDiag : Fin n × Fin n → Prop := fun p =>
      s * b ≤ p.1.val ∧ p.1.val < s * b + r ∧ s * b ≤ p.2.val ∧ p.2.val < s * b + r
    let Rest := { p : Fin n × Fin n // ¬ inDiag p } → ZMod 2
    let eSplit : Matrix (Fin n) (Fin n) (ZMod 2) ≃ Rest × Matrix (Fin r) (Fin r) (ZMod 2) :=
      { toFun := fun A =>
          (fun p => A p.1.1 p.1.2,
           Matrix.of fun u v =>
             A ⟨s * b + u.val, by have := u.isLt; simp only [r, activeLen] at this; omega⟩
               ⟨s * b + v.val, by have := v.isLt; simp only [r, activeLen] at this; omega⟩)
        invFun := fun pair =>
          Matrix.of fun u v =>
            if h : inDiag (u, v) then
              pair.2 ⟨u.val - s * b, by dsimp only [inDiag] at h; omega⟩
                ⟨v.val - s * b, by dsimp only [inDiag] at h; omega⟩
            else
              pair.1 ⟨(u, v), h⟩
        left_inv := fun A => by
          ext u v
          by_cases h : inDiag (u, v)
          · simp only [h, ↓reduceDIte, Matrix.of_apply]
            dsimp only [inDiag] at h
            congr 1 <;> apply Fin.ext <;> dsimp only <;> omega
          · simp [h]
        right_inv := fun pair => by
          rcases pair with ⟨rest, D⟩
          apply Prod.ext
          · funext p
            simp [p.2]
          · ext u v
            have hu : s * b + u.val < n := by
              have := u.isLt; simp only [r, activeLen] at this; omega
            have hv : s * b + v.val < n := by
              have := v.isLt; simp only [r, activeLen] at this; omega
            have hin : inDiag (⟨s * b + u.val, hu⟩, ⟨s * b + v.val, hv⟩) :=
              ⟨by dsimp only; omega, by have := u.isLt; dsimp only; omega,
               by dsimp only; omega, by have := v.isLt; dsimp only; omega⟩
            simp only [Matrix.of_apply]
            split_ifs with h'
            · congr 1 <;> apply Fin.ext <;> dsimp only <;> omega
            · exact absurd hin h' }
    rw [← unifProb_equiv eSplit.symm, unifProb_prod]
    have hstep : ∀ rest : Rest,
        (1 : ℝ) / 4 * unifProb (fun D : Matrix (Fin r) (Fin r) (ZMod 2) =>
          PivotsOK (K := K) (b := b) (eSplit.symm (rest, D)) s (Nat.le_of_succ_le hs)) ≤
        unifProb (fun D : Matrix (Fin r) (Fin r) (ZMod 2) =>
          PivotsOK (K := K) (b := b) (eSplit.symm (rest, D)) (s + 1) hs) := by
      intro rest
      have hrest_eq : ∀ D₁ D₂ : Matrix (Fin r) (Fin r) (ZMod 2),
          ∀ u v : Fin n, u.val < s * b ∨ v.val < s * b →
            eSplit.symm (rest, D₁) u v = eSplit.symm (rest, D₂) u v := by
        intro D₁ D₂ u v huv
        have hnot : ¬ inDiag (u, v) := by
          intro h
          dsimp only [inDiag] at h
          rcases huv with h1 | h2 <;> omega
        simp [eSplit, hnot]
      by_cases hok0 :
          PivotsOK (K := K) (b := b) (eSplit.symm (rest, 0)) s (Nat.le_of_succ_le hs)
      · have hok_all : ∀ D : Matrix (Fin r) (Fin r) (ZMod 2),
            PivotsOK (K := K) (b := b) (eSplit.symm (rest, D)) s (Nat.le_of_succ_le hs) := fun D =>
          (hok_dep (eSplit.symm (rest, 0)) (eSplit.symm (rest, D))
            (fun u v huv => hrest_eq 0 D u v (Or.inl huv.1))).mp hok0
        have hprob_s : unifProb (fun D : Matrix (Fin r) (Fin r) (ZMod 2) =>
            PivotsOK (K := K) (b := b) (eSplit.symm (rest, D)) s (Nat.le_of_succ_le hs)) = 1 := by
          rw [unifProb_congr (E₂ := fun _ => True)
            (fun D => ⟨fun _ => trivial, fun _ => hok_all D⟩)]
          exact unifProb_true
        rw [hprob_s, mul_one]
        let S := blockGEEntry (K := K) (b := b) (eSplit.symm (rest, 0)) 0 s
          (Nat.le_of_succ_le hs) ⟨s, hs⟩ ⟨s, Nat.lt_succ_of_lt hs⟩ -
          matBlock (padMatrix (K := K) (b := b) (eSplit.symm (rest, 0))) ⟨s, hs⟩ ⟨s, hs⟩
        have hrle : r ≤ b := min_le_left _ _
        let S_sub : Matrix (Fin r) (Fin r) (ZMod 2) :=
          Matrix.of fun u v =>
            S ⟨u.val, lt_of_lt_of_le u.isLt hrle⟩ ⟨v.val, lt_of_lt_of_le v.isLt hrle⟩
        have hiff : ∀ D : Matrix (Fin r) (Fin r) (ZMod 2),
            PivotsOK (K := K) (b := b) (eSplit.symm (rest, D)) (s + 1) hs ↔
              IsUnit (D + S_sub).det := by
          intro D
          have hS_eq : blockGEEntry (K := K) (b := b) (eSplit.symm (rest, D)) 0 s
              (Nat.le_of_succ_le hs) ⟨s, hs⟩ ⟨s, Nat.lt_succ_of_lt hs⟩ =
              matBlock (padMatrix (K := K) (b := b) (eSplit.symm (rest, D))) ⟨s, hs⟩ ⟨s, hs⟩ +
                S := by
            have hd := hschur_dep (eSplit.symm (rest, 0)) (eSplit.symm (rest, D))
              (hrest_eq 0 D) ⟨s, hs⟩ ⟨s, hs⟩ le_rfl le_rfl hok0
            exact (eq_add_of_sub_eq hd.symm).trans (add_comm _ _)
          have hpad : DiagBlockPadded r
              (blockGEEntry (K := K) (b := b) (eSplit.symm (rest, D)) 0 s
                (Nat.le_of_succ_le hs) ⟨s, hs⟩ ⟨s, Nat.lt_succ_of_lt hs⟩) := by
            rw [hS_eq]
            intro u v huv
            have hS0 : S u v = 0 :=
              hzero (eSplit.symm (rest, 0)) hok0 ⟨s, hs⟩ ⟨s, hs⟩ le_rfl le_rfl u v huv
            simp only [Matrix.add_apply, hS0, add_zero, matBlock, padMatrix, Matrix.of_apply]
            have hnot : ¬ (s * b + u.val < n ∧ s * b + v.val < n) := by
              intro ⟨h1, h2⟩
              exact huv ⟨by simp only [r, activeLen, lt_min_iff]; exact ⟨u.isLt, by omega⟩,
                         by simp only [r, activeLen, lt_min_iff]; exact ⟨v.isLt, by omega⟩⟩
            have hfin_iff : (⟨s * b + u.val, by have := u.isLt; nlinarith⟩ : Fin (K * b)) =
                ⟨s * b + v.val, by have := v.isLt; nlinarith⟩ ↔ u = v := by
              constructor
              · intro h
                have hv := congrArg Fin.val h
                dsimp only at hv
                exact Fin.ext (by omega)
              · intro h; subst h; rfl
            by_cases hu : s * b + u.val < n
            · have hv : ¬ s * b + v.val < n := fun hv => hnot ⟨hu, hv⟩
              have hne : u ≠ v := fun h => hv (h ▸ hu)
              simp [hu, hv, hne]
            · simp [hu, hfin_iff]
          have hdet_eq : (blockGEEntry (K := K) (b := b) (eSplit.symm (rest, D)) 0 s
              (Nat.le_of_succ_le hs) ⟨s, hs⟩ ⟨s, Nat.lt_succ_of_lt hs⟩).det =
              (D + S_sub).det := by
            rw [diagBlockPadded_det_eq hrle _ hpad]
            congr 1
            ext u v
            rw [hS_eq]
            have hu : s * b + u.val < n := by
              have := u.isLt; simp only [r, activeLen] at this; omega
            have hv : s * b + v.val < n := by
              have := v.isLt; simp only [r, activeLen] at this; omega
            have hin : inDiag (⟨s * b + u.val, hu⟩, ⟨s * b + v.val, hv⟩) :=
              ⟨by dsimp only; omega, by have := u.isLt; dsimp only; omega,
               by dsimp only; omega, by have := v.isLt; dsimp only; omega⟩
            simp only [Matrix.of_apply, Matrix.add_apply, matBlock, padMatrix, hu, hv, ↓reduceDIte,
              eSplit, Equiv.coe_fn_symm_mk, S_sub]
            split_ifs with h'
            · congr 2 <;> apply Fin.ext <;> dsimp only <;> omega
            · exact absurd hin h'
          rcases Option.isSome_iff_exists.mp
              (blockGERun_some_of_pivotsOK (eSplit.symm (rest, D)) 0 s (Nat.le_of_succ_le hs)
                (hok_all D) ⟨s, hs⟩ ⟨s, Nat.lt_succ_of_lt hs⟩) with ⟨P, hP⟩
          have hPentry : blockGEEntry (K := K) (b := b) (eSplit.symm (rest, D)) 0 s
              (Nat.le_of_succ_le hs) ⟨s, hs⟩ ⟨s, Nat.lt_succ_of_lt hs⟩ = P := by
            simp [blockGEEntry, hP]
          rw [hPentry] at hdet_eq
          constructor
          · intro hok1
            obtain ⟨P', hP', hP'u⟩ := hok1 ⟨s, Nat.lt_succ_self s⟩
            have hPP' : P = P' := Option.some.inj (hP.symm.trans hP')
            rwa [← hdet_eq, hPP']
          · intro hunit i
            by_cases hi : i.val < s
            · exact hok_all D ⟨i.val, hi⟩
            · have hieq : i.val = s := by omega
              refine ⟨P, ?_, hdet_eq.symm ▸ hunit⟩
              simpa [hieq] using hP
        rw [unifProb_congr hiff]
        let eShift : Matrix (Fin r) (Fin r) (ZMod 2) ≃ Matrix (Fin r) (Fin r) (ZMod 2) :=
          Equiv.addRight S_sub
        rw [show (fun D => IsUnit (D + S_sub).det) =
              (fun D => (fun M : Matrix (Fin r) (Fin r) (ZMod 2) => IsUnit M.det) (eShift D))
            from rfl,
          unifProb_equiv eShift (fun M => IsUnit M.det)]
        exact unifProb_isUnit_det_zmod2 r
      · have hnot_all : ∀ D : Matrix (Fin r) (Fin r) (ZMod 2),
            ¬ PivotsOK (K := K) (b := b) (eSplit.symm (rest, D)) s (Nat.le_of_succ_le hs) :=
          fun D h =>
            hok0 ((hok_dep (eSplit.symm (rest, 0)) (eSplit.symm (rest, D))
              (fun u v huv => hrest_eq 0 D u v (Or.inl huv.1))).mpr h)
        have h0 : unifProb (fun D : Matrix (Fin r) (Fin r) (ZMod 2) =>
            PivotsOK (K := K) (b := b) (eSplit.symm (rest, D)) s (Nat.le_of_succ_le hs)) = 0 :=
          (unifProb_eq_zero_iff _).mpr hnot_all
        rw [h0, mul_zero]
        exact unifProb_nonneg _
    calc ((1 : ℝ) / 4) ^ (s + 1)
        = (1 : ℝ) / 4 * ((1 : ℝ) / 4) ^ s := by ring
      _ ≤ (1 : ℝ) / 4 * unifProb (fun A : Matrix (Fin n) (Fin n) (ZMod 2) =>
            PivotsOK (K := K) (b := b) A s (Nat.le_of_succ_le hs)) :=
          mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hs)) (by norm_num)
      _ = unifExpect (fun rest : Rest =>
            (1 : ℝ) / 4 * unifProb (fun D : Matrix (Fin r) (Fin r) (ZMod 2) =>
              PivotsOK (K := K) (b := b) (eSplit.symm (rest, D)) s (Nat.le_of_succ_le hs))) := by
          rw [← unifProb_equiv eSplit.symm, unifProb_prod, unifExpect_const_mul]
      _ ≤ unifExpect (fun rest : Rest =>
            unifProb (fun D : Matrix (Fin r) (Fin r) (ZMod 2) =>
              PivotsOK (K := K) (b := b) (eSplit.symm (rest, D)) (s + 1) hs)) :=
          unifExpect_mono hstep

end Papers.arxiv_2310_08070
