module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haihua Deng, Hexiang Huang, Guobiao Weng,
   Qing Xiang, "The BCH Family of Storage Codes on Triangle-Free Graphs is of Unit Rate",
   arXiv:2310.04820 (v1), https://arxiv.org/abs/2310.04820. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_04820.BinarySets
public import Papers.arxiv_2310_04820.CayleyBCH
public import Papers.arxiv_2310_04820.StorageCodes

import Mathlib.Algebra.CharP.Two
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Unit Rate of the BCH and Generalized BCH Storage Code Families

This module formalizes the polynomial-method rank bounds and unit-rate proofs from Sections 2.1,
2.3, and 4 of `arXiv:2310.04820v1`: polynomial evaluation of the shifted parity-check matrix
$W_{n,m}$, row/column equivalence to the permuted matrix $D_m^{(r)}$ for $n = 2^r + 1$, the
monomial factorization $D_m^{(r)} = L R$ via multinomial Lucas modulo $2$, the rank bound
$\mathrm{rank}(W_{2^r+1, m}) \le N_m^{(r)}$, and the resulting unit-rate theorems for both the
original BCH family ($r = 1$, $n = 3$) and the generalized family $F_{2^r+1}$ ($r \ge 1$).

All results are proved under standard Lean axioms.

## Main declarations

- `bchShiftedMatrix_eval`: evaluation of `bchShiftedMatrix n m` over `GaloisField 2 m` as
  `((x.1 + y.1) ^ n + x.2 + y.2) ^ (2 ^ m - 1)`.
- `bchPermutedMatrix`, `bchPermEquiv`, `rank_bchPermutedMatrix_eq`,
  `rank_bchPermutedMatrix_one_eq`: the permuted matrix `D_m^{(r)}` (specializing to `D_m` at
  `r = 1`) and rank invariance `rank(D_m^{(r)}) = rank(W_{2^r+1, m})`.
- `bchMonomialIndex`, `card_bchMonomialIndex`, `bchLeftFactor`, `bchRightFactor`,
  `bchPermutedMatrix_eq_mul`, `rank_bchPermutedMatrix_le`, `rank_bchShiftedMatrix_le_bchCarrySum`:
  explicit `D_m^{(r)} = L * R` factorization over `S_{r, m}` of size `N_m^{(r)}` and the rank
  bound `rank(W_{2^r+1, m}) ≤ bchCarrySum r m`.
- `upper_bound_theorem`, `bch_isUnitRateFamily`: Section 2 rank/rate upper bounds and unit-rate
  triangle-free connected family theorem for `n = 3`.
- `generalized_bch_matrixRate_bound`, `generalized_bch_isUnitRateFamily`: Section 4 exponential
  matrix-rate bounds and unit-rate theorem for `n = 2^r + 1`, including the infinite connected
  triangle-free subfamily `{m | 2 * r < m ∧ Nat.gcd r m = 1}`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2310.04820v1`):
- Section 2.1 (L282–315) and Section 4 (L669–682): `bchShiftedMatrix_eval`, `bchPermutedMatrix`,
  `bchPermutedMatrix_one_apply`, `bchPermEquiv`, `rank_bchPermutedMatrix_eq`,
  `rank_bchPermutedMatrix_one_eq`.
- Section 2.1 (L317–347) and Section 4 (L683–695): `bchMonomialIndex`, `card_bchMonomialIndex`,
  `bchLeftFactor`, `bchRightFactor`, `bchPermutedMatrix_eq_mul`, `rank_bchPermutedMatrix_le`,
  `rank_bchShiftedMatrix_le_bchCarrySum`.
- Section 2.1–2.3 (L350–360, L534–563): `upper_bound_theorem`, `bch_isUnitRateFamily`.
- Section 4 (L762–770): `generalized_bch_matrixRate_bound`, `generalized_bch_isUnitRateFamily`.

## Formalization notes

In Section 4 (L739–741, L757, L767–768), `arXiv:2310.04820v1` writes the real-exponent bound
`R(D_m) ≤ (15 / 16) ^ (m / (r + 1))` by replacing `t = ⌊m / (r + 1)⌋` with `m / (r + 1)`, which
reverses monotonicity when `(r + 1) ∤ m`. In `generalized_bch_matrixRate_bound`, we prove both the
exact integer-division bound `(15 / 16) ^ (m / (r + 1))` and the repaired real-exponent bound
`(16 / 15) * (15 / 16) ^ ((m : ℝ) / (r + 1))`.
-/

public section

namespace Papers.arxiv_2310_04820

open Filter Finset

open scoped Papers.arxiv_2310_04820

/-! ### 1. Polynomial Representation and Permuted Matrix `D_m^{(r)}` -/

private lemma galoisField_two_card_val {m : ℕ} (hm : 1 ≤ m) :
    Fintype.card (GaloisField 2 m) = 2 ^ m := by
  rw [← Nat.card_eq_fintype_card, GaloisField.card 2 m (by omega)]

private lemma galoisField_prod_card_real {m : ℕ} (hm : 1 ≤ m) :
    (Fintype.card (GaloisField 2 m × GaloisField 2 m) : ℝ) = (4 : ℝ) ^ m := by
  rw [Fintype.card_prod, galoisField_two_card_val hm]
  push_cast
  rw [← mul_pow]
  norm_num

/-- Over `GaloisField 2 m` (`n ≥ 1`, `m ≥ 1`), the `(x, y)`-entry of `bchShiftedMatrix n m`
evaluates to `((x.1 + y.1) ^ n + x.2 + y.2) ^ (2 ^ m - 1)`. -/
theorem bchShiftedMatrix_eval {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (x y : GaloisField 2 m × GaloisField 2 m) :
    algebraMap (ZMod 2) (GaloisField 2 m) (bchShiftedMatrix n m x y) =
      ((x.1 + y.1) ^ n + x.2 + y.2) ^ (2 ^ m - 1) := by
  classical
  have hcard : Fintype.card (GaloisField 2 m) = 2 ^ m := galoisField_two_card_val hm
  have hz_iff : x - y ∈ bchGenSet n m ↔ (x.1 + y.1) ^ n + x.2 + y.2 = 0 := by
    rw [mem_bchGenSet_iff, Prod.snd_sub, Prod.fst_sub, CharTwo.sub_eq_add, CharTwo.sub_eq_add,
      add_assoc, CharTwo.add_eq_zero, eq_comm]
  rw [bchShiftedMatrix_apply hn]
  set z : GaloisField 2 m := (x.1 + y.1) ^ n + x.2 + y.2
  by_cases hz : z = 0
  · have hmem : x - y ∈ bchGenSet n m := hz_iff.mpr hz
    have hpow_ne : 2 ^ m - 1 ≠ 0 := by
      have : 1 < 2 ^ m := Nat.one_lt_two_pow (by omega)
      omega
    simp [hmem, hz, zero_pow hpow_ne]
  · have hnot : x - y ∉ bchGenSet n m := fun hmem ↦ hz (hz_iff.mp hmem)
    have hpow1 : z ^ (2 ^ m - 1) = 1 := by
      rw [← hcard]
      exact FiniteField.pow_card_sub_one_eq_one z hz
    simp [hnot, hpow1]

/-- The permuted polynomial matrix `D_m^{(r)}` over `GaloisField 2 m`, whose `(x, y)`-entry is
`(x.1 ^ (2 ^ r) * y.1 + x.1 * y.1 ^ (2 ^ r) + x.2 + y.2) ^ (2 ^ m - 1)`. -/
noncomputable def bchPermutedMatrix (r m : ℕ) :
    Matrix (GaloisField 2 m × GaloisField 2 m) (GaloisField 2 m × GaloisField 2 m)
      (GaloisField 2 m) :=
  Matrix.of fun x y ↦
    (x.1 ^ (2 ^ r) * y.1 + x.1 * y.1 ^ (2 ^ r) + x.2 + y.2) ^ (2 ^ m - 1)

/-- Definitional expansion of `bchPermutedMatrix`. -/
theorem bchPermutedMatrix_def (r m : ℕ) :
    bchPermutedMatrix r m =
      Matrix.of fun x y ↦
        (x.1 ^ (2 ^ r) * y.1 + x.1 * y.1 ^ (2 ^ r) + x.2 + y.2) ^ (2 ^ m - 1) := by
  rfl

/-- Entrywise evaluation of `bchPermutedMatrix`. -/
@[simp]
theorem bchPermutedMatrix_apply (r m : ℕ) (x y : GaloisField 2 m × GaloisField 2 m) :
    bchPermutedMatrix r m x y =
      (x.1 ^ (2 ^ r) * y.1 + x.1 * y.1 ^ (2 ^ r) + x.2 + y.2) ^ (2 ^ m - 1) := by
  rfl

/-- Specialization of `bchPermutedMatrix` at `r = 1` (Section 2.1 `D_m`). -/
theorem bchPermutedMatrix_one_apply (m : ℕ) (x y : GaloisField 2 m × GaloisField 2 m) :
    bchPermutedMatrix 1 m x y =
      (x.1 ^ 2 * y.1 + x.1 * y.1 ^ 2 + x.2 + y.2) ^ (2 ^ m - 1) := by
  simp

/-- Involution `p ↦ (p.1, p.2 + p.1 ^ (2 ^ r + 1))` on `GaloisField 2 m × GaloisField 2 m`
relating `W_{2^r + 1, m}` and `D_m^{(r)}`. -/
noncomputable def bchPermEquiv (r m : ℕ) :
    (GaloisField 2 m × GaloisField 2 m) ≃ (GaloisField 2 m × GaloisField 2 m) where
  toFun p := (p.1, p.2 + p.1 ^ (2 ^ r + 1))
  invFun p := (p.1, p.2 + p.1 ^ (2 ^ r + 1))
  left_inv p := by ext <;> simp [add_assoc, CharTwo.add_self_eq_zero]
  right_inv p := by ext <;> simp [add_assoc, CharTwo.add_self_eq_zero]

/-- Definitional expansion of `bchPermEquiv`. -/
theorem bchPermEquiv_def (r m : ℕ) :
    (bchPermEquiv r m :
        (GaloisField 2 m × GaloisField 2 m) → (GaloisField 2 m × GaloisField 2 m)) =
      fun p ↦ (p.1, p.2 + p.1 ^ (2 ^ r + 1)) := by
  rfl

/-- Evaluation of `bchPermEquiv`. -/
@[simp]
theorem bchPermEquiv_apply (r m : ℕ) (p : GaloisField 2 m × GaloisField 2 m) :
    bchPermEquiv r m p = (p.1, p.2 + p.1 ^ (2 ^ r + 1)) := by
  rfl

/-- Evaluation of `(bchPermEquiv r m).symm`. -/
@[simp]
theorem bchPermEquiv_symm_apply (r m : ℕ) (p : GaloisField 2 m × GaloisField 2 m) :
    (bchPermEquiv r m).symm p = (p.1, p.2 + p.1 ^ (2 ^ r + 1)) := by
  rfl

/-- Over `GaloisField 2 m` (`m ≥ 1`), `bchShiftedMatrix (2 ^ r + 1) m` is the submatrix of
`bchPermutedMatrix r m` under `bchPermEquiv r m`. -/
theorem bchShiftedMatrix_map_eq_submatrix_bchPermutedMatrix (r : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (bchShiftedMatrix (2 ^ r + 1) m).map (algebraMap (ZMod 2) (GaloisField 2 m)) =
      (bchPermutedMatrix r m).submatrix (bchPermEquiv r m) (bchPermEquiv r m) := by
  ext x y
  rw [Matrix.map_apply, Matrix.submatrix_apply,
    bchShiftedMatrix_eval (Nat.succ_le_succ (Nat.zero_le _)) hm x y,
    bchPermutedMatrix_apply, bchPermEquiv_apply]
  congr 1
  have hfrob : (x.1 + y.1) ^ (2 ^ r) = x.1 ^ (2 ^ r) + y.1 ^ (2 ^ r) :=
    add_pow_char_pow (p := 2) (n := r) x.1 y.1
  calc (x.1 + y.1) ^ (2 ^ r + 1) + x.2 + y.2
      = (x.1 + y.1) ^ (2 ^ r) * (x.1 + y.1) + x.2 + y.2 := by rw [pow_succ]
    _ = (x.1 ^ (2 ^ r) + y.1 ^ (2 ^ r)) * (x.1 + y.1) + x.2 + y.2 := by rw [hfrob]
    _ = x.1 ^ (2 ^ r) * x.1 + x.1 ^ (2 ^ r) * y.1 +
          x.1 * y.1 ^ (2 ^ r) + y.1 ^ (2 ^ r) * y.1 + x.2 + y.2 := by ring
    _ = x.1 ^ (2 ^ r + 1) + x.1 ^ (2 ^ r) * y.1 +
          x.1 * y.1 ^ (2 ^ r) + y.1 ^ (2 ^ r + 1) + x.2 + y.2 := by rw [← pow_succ, ← pow_succ]
    _ = x.1 ^ (2 ^ r) * y.1 + x.1 * y.1 ^ (2 ^ r) +
          (x.2 + x.1 ^ (2 ^ r + 1)) + (y.2 + y.1 ^ (2 ^ r + 1)) := by ring

/-- Rank invariance (Propositions L307–311 and L678–681): for `m ≥ 1`, `D_m^{(r)}` has the same
rank as `W_{2^r + 1, m}`. -/
theorem rank_bchPermutedMatrix_eq {r m : ℕ} (hm : 1 ≤ m) :
    (bchPermutedMatrix r m).rank = (bchShiftedMatrix (2 ^ r + 1) m).rank := by
  rw [← Matrix.rank_submatrix (bchPermutedMatrix r m) (bchPermEquiv r m) (bchPermEquiv r m),
    ← bchShiftedMatrix_map_eq_submatrix_bchPermutedMatrix r hm, Matrix.rank_map]

/-- Specialization of `rank_bchPermutedMatrix_eq` to `r = 1` (`n = 3`). -/
theorem rank_bchPermutedMatrix_one_eq {m : ℕ} (hm : 1 ≤ m) :
    (bchPermutedMatrix 1 m).rank = (bchShiftedMatrix 3 m).rank := by
  simpa using rank_bchPermutedMatrix_eq (r := 1) hm

/-! ### 2. `D_m^{(r)} = L R` Factorization and Rank Bound `rank(D_m^{(r)}) ≤ N_m^{(r)}` -/

/-- The monomial index finset
`S_{r, m} := {(u, 2 ^ m - 1 - s) | s < 2 ^ m, u ∈ bchCarrySet r s}`. -/
def bchMonomialIndex (r m : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (2 ^ m)).biUnion fun s ↦
    (bchCarrySet r s).image fun u ↦ (u, 2 ^ m - 1 - s)

/-- Definitional expansion of `bchMonomialIndex`. -/
theorem bchMonomialIndex_def (r m : ℕ) :
    bchMonomialIndex r m =
      (Finset.range (2 ^ m)).biUnion fun s ↦
        (bchCarrySet r s).image fun u ↦ (u, 2 ^ m - 1 - s) := by
  rfl

/-- Membership characterization of `bchMonomialIndex r m`. -/
theorem mem_bchMonomialIndex_iff {r m : ℕ} {p : ℕ × ℕ} :
    p ∈ bchMonomialIndex r m ↔
      ∃ s < 2 ^ m, p.1 ∈ bchCarrySet r s ∧ p.2 = 2 ^ m - 1 - s := by
  rw [bchMonomialIndex_def, Finset.mem_biUnion]
  constructor
  · rintro ⟨s, hs, hp⟩
    rw [Finset.mem_image] at hp
    rcases hp with ⟨u, hu, rfl⟩
    exact ⟨s, Finset.mem_range.mp hs, hu, rfl⟩
  · rintro ⟨s, hs, hu, hp2⟩
    refine ⟨s, Finset.mem_range.mpr hs, Finset.mem_image.mpr ⟨p.1, hu, ?_⟩⟩
    exact Prod.ext rfl hp2.symm

/-- Exact cardinality of `bchMonomialIndex r m`:
`(bchMonomialIndex r m).card = bchCarrySum r m`. -/
theorem card_bchMonomialIndex (r m : ℕ) :
    (bchMonomialIndex r m).card = bchCarrySum r m := by
  rw [bchMonomialIndex_def, bchCarrySum_def, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), bchCarryCard_def]
  · intro s₁ hs₁ s₂ hs₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp₁ hp₂
    rw [Finset.mem_image] at hp₁ hp₂
    rcases hp₁ with ⟨u₁, _, rfl⟩
    rcases hp₂ with ⟨u₂, _, heq⟩
    have hs₁_lt : s₁ < 2 ^ m := Finset.mem_range.mp hs₁
    have hs₂_lt : s₂ < 2 ^ m := Finset.mem_range.mp hs₂
    have h2 : 2 ^ m - 1 - s₂ = 2 ^ m - 1 - s₁ := (Prod.mk.inj heq).2
    exact hne (by omega)

/-- Left factor `L` in the factorization `D_m^{(r)} = L * R`, with `(x, p)`-entry
`x.1 ^ p.1.1 * x.2 ^ p.1.2`. -/
noncomputable def bchLeftFactor (r m : ℕ) :
    Matrix (GaloisField 2 m × GaloisField 2 m) {p : ℕ × ℕ // p ∈ bchMonomialIndex r m}
      (GaloisField 2 m) :=
  Matrix.of fun x p ↦ x.1 ^ p.1.1 * x.2 ^ p.1.2

/-- Definitional expansion of `bchLeftFactor`. -/
theorem bchLeftFactor_def (r m : ℕ) :
    bchLeftFactor r m =
      Matrix.of fun x (p : {p : ℕ × ℕ // p ∈ bchMonomialIndex r m}) ↦
        x.1 ^ p.1.1 * x.2 ^ p.1.2 := by
  rfl

/-- Entrywise evaluation of `bchLeftFactor`. -/
@[simp]
theorem bchLeftFactor_apply (r m : ℕ) (x : GaloisField 2 m × GaloisField 2 m)
    (p : {p : ℕ × ℕ // p ∈ bchMonomialIndex r m}) :
    bchLeftFactor r m x p = x.1 ^ p.1.1 * x.2 ^ p.1.2 := by
  rfl

/-- Right factor `R` in `D_m^{(r)} = L * R`, summing `y.1 ^ (k 0 + 2 ^ r * k 1) * y.2 ^ k 3`
over odd-multinomial 4-tuples `k ∈ piAntidiag univ (2 ^ m - 1)` in the fiber
`(2 ^ r * k 0 + k 1, k 2) = p`. -/
noncomputable def bchRightFactor (r m : ℕ) :
    Matrix {p : ℕ × ℕ // p ∈ bchMonomialIndex r m} (GaloisField 2 m × GaloisField 2 m)
      (GaloisField 2 m) :=
  Matrix.of fun p y ↦
    ∑ k ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin 4)) (2 ^ m - 1)).filter
        (fun k ↦ Nat.multinomial Finset.univ k % 2 = 1 ∧ (2 ^ r * k 0 + k 1, k 2) = p.1),
      y.1 ^ (k 0 + 2 ^ r * k 1) * y.2 ^ k 3

/-- Definitional expansion of `bchRightFactor`. -/
theorem bchRightFactor_def (r m : ℕ) :
    bchRightFactor r m =
      Matrix.of fun (p : {p : ℕ × ℕ // p ∈ bchMonomialIndex r m}) y ↦
        ∑ k ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin 4)) (2 ^ m - 1)).filter
            (fun k ↦ Nat.multinomial Finset.univ k % 2 = 1 ∧ (2 ^ r * k 0 + k 1, k 2) = p.1),
          y.1 ^ (k 0 + 2 ^ r * k 1) * y.2 ^ k 3 := by
  rfl

/-- Entrywise evaluation of `bchRightFactor`. -/
@[simp]
theorem bchRightFactor_apply (r m : ℕ) (p : {p : ℕ × ℕ // p ∈ bchMonomialIndex r m})
    (y : GaloisField 2 m × GaloisField 2 m) :
    bchRightFactor r m p y =
      ∑ k ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin 4)) (2 ^ m - 1)).filter
          (fun k ↦ Nat.multinomial Finset.univ k % 2 = 1 ∧ (2 ^ r * k 0 + k 1, k 2) = p.1),
        y.1 ^ (k 0 + 2 ^ r * k 1) * y.2 ^ k 3 := by
  rfl

private lemma natCast_galoisField_two_eq_ite (m c : ℕ) :
    (c : GaloisField 2 m) = if c % 2 = 1 then 1 else 0 := by
  have h2 : (2 : GaloisField 2 m) = 0 := CharTwo.two_eq_zero
  have hc : c = 2 * (c / 2) + c % 2 := (Nat.div_add_mod c 2).symm
  rcases Nat.mod_two_eq_zero_or_one c with h0 | h1
  · rw [ite_eq_right_iff.mpr (by omega)]
    calc (c : GaloisField 2 m) = ((2 * (c / 2) + 0 : ℕ) : GaloisField 2 m) := by rw [← h0, ← hc]
      _ = (2 : GaloisField 2 m) * ((c / 2 : ℕ) : GaloisField 2 m) := by
            rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero, add_zero]
      _ = 0 := by rw [h2, zero_mul]
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h)]
    calc (c : GaloisField 2 m) = ((2 * (c / 2) + 1 : ℕ) : GaloisField 2 m) := by rw [← h1, ← hc]
      _ = (2 : GaloisField 2 m) * ((c / 2 : ℕ) : GaloisField 2 m) + 1 := by
            rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      _ = 1 := by rw [h2, zero_mul, zero_add]

private lemma piAntidiag_odd_maps_to_bchMonomialIndex (r m : ℕ) :
    ∀ k ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin 4)) (2 ^ m - 1)).filter
        (fun k ↦ Nat.multinomial Finset.univ k % 2 = 1),
      (2 ^ r * k 0 + k 1, k 2) ∈ bchMonomialIndex r m := by
  intro k hk
  rw [Finset.mem_filter, Finset.mem_piAntidiag] at hk
  rcases hk with ⟨⟨hsum, _⟩, hmod⟩
  rw [Fin.sum_univ_four] at hsum
  have h2m_pos : 1 ≤ 2 ^ m := Nat.two_pow_pos m
  let s : ℕ := 2 ^ m - 1 - k 2
  have hs : s < 2 ^ m := by omega
  have hs_comp : 2 ^ m - 1 - s = k 2 := by omega
  let k' : Fin 4 → ℕ := ![k 0, k 1, 2 ^ m - 1 - s, k 3]
  have hk_eq : ∀ i ∈ (Finset.univ : Finset (Fin 4)), k' i = k i := by
    intro i _
    fin_cases i <;> simp [k', hs_comp]
  have hsum' : ∑ i : Fin 4, k' i = 2 ^ m - 1 := by
    rw [Finset.sum_congr rfl hk_eq, Fin.sum_univ_four, hsum]
  have hmult : Nat.multinomialOf (Finset.univ : Finset (Fin 4)) (2 ^ m - 1) k' =
      Nat.multinomial Finset.univ k := by
    rw [Nat.multinomialOf_eq_multinomial hsum']
    exact Nat.multinomial_congr hk_eq
  have hmod' :
      Nat.multinomialOf (Finset.univ : Finset (Fin 4)) (2 ^ m - 1)
          ![k 0, k 1, 2 ^ m - 1 - s, k 3] % 2 = 1 := by
    change Nat.multinomialOf (Finset.univ : Finset (Fin 4)) (2 ^ m - 1) k' % 2 = 1
    rw [hmult, hmod]
  have hcal := ((Nat.carrylessAddLe_iff_multinomialOf_two_pow_sub_one_mod_two hs).mp hmod').1
  rw [mem_bchMonomialIndex_iff]
  exact ⟨s, hs, mem_bchCarrySet_iff.mpr ⟨k 0, k 1, hcal, rfl⟩, hs_comp.symm⟩

/-- Matrix factorization `D_m^{(r)} = L * R` over `GaloisField 2 m` (Section 2.1 L330–337 and
Section 4 L683–687). -/
theorem bchPermutedMatrix_eq_mul (r m : ℕ) :
    bchPermutedMatrix r m = bchLeftFactor r m * bchRightFactor r m := by
  ext x y
  rw [bchPermutedMatrix_apply, Matrix.mul_apply]
  let t : Fin 4 → GaloisField 2 m := ![x.1 ^ (2 ^ r) * y.1, x.1 * y.1 ^ (2 ^ r), x.2, y.2]
  have hsum_t :
      ∑ i ∈ (Finset.univ : Finset (Fin 4)), t i =
        x.1 ^ (2 ^ r) * y.1 + x.1 * y.1 ^ (2 ^ r) + x.2 + y.2 := by
    simp [t, Fin.sum_univ_four, add_assoc]
  rw [← hsum_t, Finset.sum_pow_eq_sum_piAntidiag]
  let Ω := (Finset.piAntidiag (Finset.univ : Finset (Fin 4)) (2 ^ m - 1)).filter
    fun k ↦ Nat.multinomial Finset.univ k % 2 = 1
  have hcast :
      ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 4)) (2 ^ m - 1),
          (Nat.multinomial Finset.univ k : GaloisField 2 m) * ∏ i ∈ Finset.univ, t i ^ k i =
        ∑ k ∈ Ω, ∏ i ∈ Finset.univ, t i ^ k i := by
    have hterm :
        ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 4)) (2 ^ m - 1),
            (Nat.multinomial Finset.univ k : GaloisField 2 m) * ∏ i ∈ Finset.univ, t i ^ k i =
          ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 4)) (2 ^ m - 1),
            if Nat.multinomial Finset.univ k % 2 = 1 then
              ∏ i ∈ Finset.univ, t i ^ k i
            else 0 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [natCast_galoisField_two_eq_ite]
      split_ifs <;> simp
    rw [hterm, ← Finset.sum_filter]
  have hprod : ∀ k : Fin 4 → ℕ,
      ∏ i ∈ (Finset.univ : Finset (Fin 4)), t i ^ k i =
        (x.1 ^ (2 ^ r * k 0 + k 1) * x.2 ^ k 2) * (y.1 ^ (k 0 + 2 ^ r * k 1) * y.2 ^ k 3) := by
    intro k
    rw [Fin.prod_univ_four]
    dsimp [t]
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, pow_add, pow_add]
    ring
  rw [hcast, Finset.sum_congr rfl fun k _ ↦ hprod k,
    ← Finset.sum_fiberwise_of_maps_to (piAntidiag_odd_maps_to_bchMonomialIndex r m)]
  rw [← Finset.sum_coe_sort (bchMonomialIndex r m)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [bchLeftFactor_apply, bchRightFactor_apply, Finset.mul_sum, Finset.filter_filter]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_filter] at hk
  have hp1 : 2 ^ r * k 0 + k 1 = p.1.1 := congrArg Prod.fst hk.2.2
  have hp2 : k 2 = p.1.2 := congrArg Prod.snd hk.2.2
  rw [hp1, hp2]

/-- Rank bound on `D_m^{(r)}`: `rank(bchPermutedMatrix r m) ≤ bchCarrySum r m`. -/
theorem rank_bchPermutedMatrix_le (r m : ℕ) :
    (bchPermutedMatrix r m).rank ≤ bchCarrySum r m := by
  rw [bchPermutedMatrix_eq_mul]
  calc (bchLeftFactor r m * bchRightFactor r m).rank
      ≤ (bchLeftFactor r m).rank := Matrix.rank_mul_le_left _ _
    _ ≤ Fintype.card {p : ℕ × ℕ // p ∈ bchMonomialIndex r m} := Matrix.rank_le_card_width _
    _ = (bchMonomialIndex r m).card := Fintype.card_coe _
    _ = bchCarrySum r m := card_bchMonomialIndex r m

/-- Rank bound on `W_{2^r + 1, m}` for `m ≥ 1`:
`(bchShiftedMatrix (2 ^ r + 1) m).rank ≤ bchCarrySum r m`. -/
theorem rank_bchShiftedMatrix_le_bchCarrySum {r m : ℕ} (hm : 1 ≤ m) :
    (bchShiftedMatrix (2 ^ r + 1) m).rank ≤ bchCarrySum r m := by
  rw [← rank_bchPermutedMatrix_eq hm]
  exact rank_bchPermutedMatrix_le r m

/-! ### 3. Main Theorems of Sections 2 and 4 -/

private lemma one_lt_sqrt_two : (1 : ℝ) < Real.sqrt 2 := by
  rw [← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma sqrt_two_lt_two : Real.sqrt 2 < 2 := by
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]

/-- Theorem `\label{upper_bound_theorem}` (Section 2.1, L350–360): for `m ≥ 1`,
`rank(D_m) ≤ ((1 + √2) / 2) * (2 + √2) ^ m` and
`R(W_{3, m}) = R(D_m) ≤ ((1 + √2) / 2) * ((2 + √2) / 4) ^ m`. -/
theorem upper_bound_theorem {m : ℕ} (hm : 1 ≤ m) :
    ((bchPermutedMatrix 1 m).rank : ℝ) ≤ ((1 + Real.sqrt 2) / 2) * (2 + Real.sqrt 2) ^ m ∧
      matrixRate (bchShiftedMatrix 3 m) ≤
        ((1 + Real.sqrt 2) / 2) * ((2 + Real.sqrt 2) / 4) ^ m := by
  have htail_nonpos : ((1 - Real.sqrt 2) / 2) * (2 - Real.sqrt 2) ^ m ≤ 0 := by
    have h1 : (1 - Real.sqrt 2) / 2 ≤ 0 := by linarith [one_lt_sqrt_two]
    have h2 : 0 ≤ (2 - Real.sqrt 2) ^ m := pow_nonneg (by linarith [sqrt_two_lt_two]) m
    exact mul_nonpos_of_nonpos_of_nonneg h1 h2
  have hN_le : ((bchCarrySum 1 m : ℕ) : ℝ) ≤ ((1 + Real.sqrt 2) / 2) * (2 + Real.sqrt 2) ^ m := by
    rw [bchCarrySum_one_eq m]
    linarith
  have hrank :
      ((bchPermutedMatrix 1 m).rank : ℝ) ≤ ((1 + Real.sqrt 2) / 2) * (2 + Real.sqrt 2) ^ m := by
    have hr : ((bchPermutedMatrix 1 m).rank : ℝ) ≤ ((bchCarrySum 1 m : ℕ) : ℝ) := by
      exact_mod_cast rank_bchPermutedMatrix_le 1 m
    exact hr.trans hN_le
  refine ⟨hrank, ?_⟩
  rw [matrixRate_def, galoisField_prod_card_real hm, ← rank_bchPermutedMatrix_one_eq hm]
  calc ((bchPermutedMatrix 1 m).rank : ℝ) / (4 : ℝ) ^ m
      ≤ (((1 + Real.sqrt 2) / 2) * (2 + Real.sqrt 2) ^ m) / (4 : ℝ) ^ m :=
        div_le_div_of_nonneg_right hrank (by positivity)
    _ = ((1 + Real.sqrt 2) / 2) * ((2 + Real.sqrt 2) / 4) ^ m := by
        rw [mul_div_assoc, div_pow]

/-- Section 2.1 matrix rate equality `R(D_m) = R(W_{3, m})` for `m ≥ 1`. -/
theorem matrixRate_bchPermutedMatrix_one_eq {m : ℕ} (hm : 1 ≤ m) :
    matrixRate (bchPermutedMatrix 1 m) = matrixRate (bchShiftedMatrix 3 m) := by
  rw [matrixRate_def, matrixRate_def, rank_bchPermutedMatrix_one_eq hm]

/-- Convergence of the shifted matrix rate `matrixRate (bchShiftedMatrix 3 m)` to `0`. -/
theorem tendsto_matrixRate_bchShiftedMatrix_three :
    Tendsto (fun m ↦ matrixRate (bchShiftedMatrix 3 m)) atTop (nhds 0) := by
  have hq0 : 0 ≤ (2 + Real.sqrt 2) / 4 := by
    have : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    linarith
  have hq1 : (2 + Real.sqrt 2) / 4 < 1 := by linarith [sqrt_two_lt_two]
  have hpow : Tendsto (fun m : ℕ ↦ ((2 + Real.sqrt 2) / 4) ^ m) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
  have hrhs :
      Tendsto (fun m : ℕ ↦ ((1 + Real.sqrt 2) / 2) * ((2 + Real.sqrt 2) / 4) ^ m)
        atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul hpow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
    (Eventually.of_forall fun m ↦ ?_) ?_
  · rw [matrixRate_def]
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · filter_upwards [eventually_ge_atTop 1] with m hm
    exact (upper_bound_theorem hm).2

/-- Main result of Section 2 (`arXiv:2310.04820v1`): the original BCH storage code family
`{bchStorageCode 3 m}` is of unit rate, every graph `bchGraph 3 m` is triangle-free, and
`bchGraph 3 m` is connected for all `m > 2`. -/
theorem bch_isUnitRateFamily :
    IsUnitRateFamily (fun m ↦ codeRate (bchStorageCode 3 m)) ∧
      (∀ m : ℕ, (bchGraph 3 m).CliqueFree 3) ∧
      (∀ m : ℕ, 2 < m → (bchGraph 3 m).Connected) :=
  ⟨tendsto_codeRate_bchStorageCode_one_of_matrixRate tendsto_matrixRate_bchShiftedMatrix_three,
    bchGraph_three_cliqueFree, fun _ hm ↦ bchGraph_three_connected hm⟩

/-- Section 4 exponential upper bounds on `matrixRate (bchShiftedMatrix (2 ^ r + 1) m)` for
`1 ≤ r` and `1 ≤ m`: both the integer-division bound `(15 / 16) ^ (m / (r + 1))` and the repaired
real-exponent bound `(16 / 15) * (15 / 16) ^ ((m : ℝ) / (r + 1))`. -/
theorem generalized_bch_matrixRate_bound {r m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m) :
    matrixRate (bchShiftedMatrix (2 ^ r + 1) m) ≤ (15 / 16 : ℝ) ^ (m / (r + 1)) ∧
      matrixRate (bchShiftedMatrix (2 ^ r + 1) m) ≤
        (16 / 15 : ℝ) * (15 / 16 : ℝ) ^ ((m : ℝ) / ((r + 1 : ℕ) : ℝ)) := by
  have hr_le : ((bchShiftedMatrix (2 ^ r + 1) m).rank : ℝ) ≤ ((bchCarrySum r m : ℕ) : ℝ) := by
    exact_mod_cast rank_bchShiftedMatrix_le_bchCarrySum hm
  rw [matrixRate_def, galoisField_prod_card_real hm]
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ m := by positivity
  constructor
  · calc ((bchShiftedMatrix (2 ^ r + 1) m).rank : ℝ) / (4 : ℝ) ^ m
        ≤ ((bchCarrySum r m : ℕ) : ℝ) / (4 : ℝ) ^ m := div_le_div_of_nonneg_right hr_le h4pos.le
      _ ≤ ((15 / 16 : ℝ) ^ (m / (r + 1)) * (4 : ℝ) ^ m) / (4 : ℝ) ^ m :=
          div_le_div_of_nonneg_right (bchCarrySum_le_pow_div hr m) h4pos.le
      _ = (15 / 16 : ℝ) ^ (m / (r + 1)) := mul_div_cancel_right₀ _ h4pos.ne'
  · calc ((bchShiftedMatrix (2 ^ r + 1) m).rank : ℝ) / (4 : ℝ) ^ m
        ≤ ((bchCarrySum r m : ℕ) : ℝ) / (4 : ℝ) ^ m := div_le_div_of_nonneg_right hr_le h4pos.le
      _ ≤ ((16 / 15 : ℝ) * (15 / 16 : ℝ) ^ ((m : ℝ) / ((r + 1 : ℕ) : ℝ)) * (4 : ℝ) ^ m) /
            (4 : ℝ) ^ m :=
          div_le_div_of_nonneg_right (bchCarrySum_le_real hr m) h4pos.le
      _ = (16 / 15 : ℝ) * (15 / 16 : ℝ) ^ ((m : ℝ) / ((r + 1 : ℕ) : ℝ)) :=
          mul_div_cancel_right₀ _ h4pos.ne'

/-- Section 4 matrix rate equality `R(D_m^{(r)}) = R(W_{2^r + 1, m})` for `m ≥ 1`. -/
theorem matrixRate_bchPermutedMatrix_eq {r m : ℕ} (hm : 1 ≤ m) :
    matrixRate (bchPermutedMatrix r m) = matrixRate (bchShiftedMatrix (2 ^ r + 1) m) := by
  rw [matrixRate_def, matrixRate_def, rank_bchPermutedMatrix_eq hm]

/-- Main result of Section 4 (Corollary L762–764): for every `r ≥ 1`,
`matrixRate (bchShiftedMatrix (2 ^ r + 1) m) → 0`, `{bchStorageCode (2 ^ r + 1) m}` is of unit
rate, and the subfamily `{m : ℕ | 2 * r < m ∧ Nat.gcd r m = 1}` is infinite (`∀ M, ∃ m ≥ M, ...`)
with every `bchGraph (2 ^ r + 1) m` connected and triangle-free and rate tending to `1`. -/
theorem generalized_bch_isUnitRateFamily {r : ℕ} (hr : 1 ≤ r) :
    Tendsto (fun m ↦ matrixRate (bchShiftedMatrix (2 ^ r + 1) m)) atTop (nhds 0) ∧
      IsUnitRateFamily (fun m ↦ codeRate (bchStorageCode (2 ^ r + 1) m)) ∧
      (∀ m : ℕ, 2 * r < m → Nat.gcd r m = 1 →
        (bchGraph (2 ^ r + 1) m).Connected ∧ (bchGraph (2 ^ r + 1) m).CliqueFree 3) ∧
      (∀ M : ℕ, ∃ m ≥ M, 2 * r < m ∧ Nat.gcd r m = 1) ∧
      Tendsto (fun m ↦ codeRate (bchStorageCode (2 ^ r + 1) m))
        (atTop ⊓ Filter.principal {m : ℕ | 2 * r < m ∧ Nat.gcd r m = 1}) (nhds 1) := by
  have hdiv_tendsto : Tendsto (fun m : ℕ ↦ m / (r + 1)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    exact ⟨b * (r + 1), fun m hm ↦ (Nat.le_div_iff_mul_le (Nat.succ_pos r)).mpr hm⟩
  have hrhs : Tendsto (fun m : ℕ ↦ (15 / 16 : ℝ) ^ (m / (r + 1))) atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp hdiv_tendsto
  have hW : Tendsto (fun m ↦ matrixRate (bchShiftedMatrix (2 ^ r + 1) m)) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
      (Eventually.of_forall fun m ↦ ?_) ?_
    · rw [matrixRate_def]
      exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · filter_upwards [eventually_ge_atTop 1] with m hm
      exact (generalized_bch_matrixRate_bound hr hm).1
  have hunit : IsUnitRateFamily (fun m ↦ codeRate (bchStorageCode (2 ^ r + 1) m)) :=
    tendsto_codeRate_bchStorageCode_one_of_matrixRate hW
  have hunit_t : Tendsto (fun m ↦ codeRate (bchStorageCode (2 ^ r + 1) m)) atTop (nhds 1) := by
    rwa [← isUnitRateFamily_def]
  refine ⟨hW, hunit, ?_, ?_, hunit_t.mono_left inf_le_left⟩
  · intro m hm_gt hgcd
    exact ⟨bchGraph_connected_two_pow_add_one hr hm_gt,
      (bchGraph_two_pow_add_one_cliqueFree_iff hr (by omega)).mpr hgcd⟩
  · intro M
    refine ⟨(M + 3) * r + 1, ?_, ?_, ?_⟩
    · nlinarith
    · nlinarith
    · refine Nat.dvd_one.mp ?_
      have h1 : Nat.gcd r ((M + 3) * r + 1) ∣ r := Nat.gcd_dvd_left _ _
      have h2 : Nat.gcd r ((M + 3) * r + 1) ∣ (M + 3) * r + 1 := Nat.gcd_dvd_right _ _
      exact (Nat.dvd_add_right (h1.mul_left (M + 3))).mp h2

end Papers.arxiv_2310_04820
