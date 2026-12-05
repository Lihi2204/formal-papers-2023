module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emre Yolcu and Marijn J. H. Heule,
   "Exponential Separations Using Guarded Extension Variables", lipics-itcs-2023-101, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2023.101. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2023_101.Pigeonhole
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bit Pigeonhole Principle `BPHP_{2^k}` and Its `ER` Upper Bound (Buss–Thapen 2019)

Formalization of the bit pigeonhole principle `BPHP_{2^k}` (Section 5.2 of Yolcu and Heule,
*Exponential Separations Using Guarded Extension Variables*, LIPIcs ITCS 2023) and Buss and
Thapen's polynomial-size extended resolution (`ER`) proof of `BPHP_{2^k}` [Buss and Thapen 2019,
Theorem 4.4] via a binary prefix-tree reduction to Cook's `ER` proof of `PHP_{2^k}`.

## Main definitions

* `bphpVar`, `bphpLit`, `bphpClause`, `BPHP`: the bit pigeonhole principle `BPHP_{2^k}` on
  `2^k + 1` pigeons and `2^k` holes using `k` bit variables per pigeon.

## Main results

* `BPHP_not_satisfiable`: `BPHP k` is unsatisfiable for every `k`.
* `sizeER_BPHP_le`: `sizeER (BPHP k) ≤ 40 * (2 ^ k) ^ 4 + 40` for every `k ≥ 1`.
-/

public section

namespace Papers.lipics_itcs_2023_101

open Cslib.Logic.PL Finset

/-! ### Definition and Unsatisfiability of `BPHP_{2^k}` -/

/-- Variable encoding `p^i_ℓ` for pigeon `i : Fin (2 ^ k + 1)` and bit index `ℓ : Fin k`. -/
def bphpVar (k : ℕ) (i : Fin (2 ^ k + 1)) (ℓ : Fin k) : ℕ :=
  i.1 * k + ℓ.1

theorem bphpVar_lt (k : ℕ) (i : Fin (2 ^ k + 1)) (ℓ : Fin k) :
    bphpVar k i ℓ < (2 ^ k + 1) * k := by
  unfold bphpVar
  have hi : i.1 ≤ 2 ^ k := Nat.lt_succ_iff.1 i.2
  have hℓ : ℓ.1 < k := ℓ.2
  nlinarith

theorem bphpVar_injective (k : ℕ) :
    Function.Injective (fun p : Fin (2 ^ k + 1) × Fin k => bphpVar k p.1 p.2) := by
  rintro ⟨i₁, ℓ₁⟩ ⟨i₂, ℓ₂⟩ h
  unfold bphpVar at h
  have h1 : ℓ₁.1 < k := ℓ₁.2
  have h2 : ℓ₂.1 < k := ℓ₂.2
  have hi : i₁.1 = i₂.1 := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have : (i₁.1 + 1) * k ≤ i₂.1 * k := Nat.mul_le_mul_right k hlt
      nlinarith
    · have : (i₂.1 + 1) * k ≤ i₁.1 * k := Nat.mul_le_mul_right k hgt
      nlinarith
  have hℓ : ℓ₁.1 = ℓ₂.1 := by nlinarith
  exact Prod.ext (Fin.ext hi) (Fin.ext hℓ)

theorem bphpVar_eq {k : ℕ} {i₁ i₂ : Fin (2 ^ k + 1)} {ℓ₁ ℓ₂ : Fin k}
    (h : bphpVar k i₁ ℓ₁ = bphpVar k i₂ ℓ₂) : i₁ = i₂ ∧ ℓ₁ = ℓ₂ :=
  Prod.mk.inj (bphpVar_injective k (a₁ := (i₁, ℓ₁)) (a₂ := (i₂, ℓ₂)) h)

theorem bphpVar_div {k : ℕ} (i : Fin (2 ^ k + 1)) (ℓ : Fin k) :
    bphpVar k i ℓ / k = i.1 := by
  have hkpos : 0 < k := lt_of_le_of_lt (Nat.zero_le _) ℓ.2
  unfold bphpVar
  rw [mul_comm, Nat.mul_add_div hkpos, Nat.div_eq_of_lt ℓ.2, add_zero]

theorem bphpVar_mod {k : ℕ} (i : Fin (2 ^ k + 1)) (ℓ : Fin k) :
    bphpVar k i ℓ % k = ℓ.1 := by
  unfold bphpVar
  rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ℓ.2]

/-- The literal `(p^i_ℓ ≠ h_ℓ)` asserting that bit `ℓ` of pigeon `i` disagrees with hole `h`. -/
def bphpLit (k : ℕ) (i : Fin (2 ^ k + 1)) (h : Fin (2 ^ k)) (ℓ : Fin k) : Literal ℕ :=
  (bphpVar k i ℓ, !(Nat.testBit h.1 ℓ.1))

theorem bphpLit_eq {k : ℕ} (i : Fin (2 ^ k + 1)) (h : Fin (2 ^ k)) (ℓ : Fin k) :
    bphpLit k i h ℓ = (bphpVar k i ℓ, !(Nat.testBit h.1 ℓ.1)) := by rfl

/-- The clause asserting that distinct pigeons `i ≠ j` do not both map to hole `h`. -/
def bphpClause (k : ℕ) (i j : Fin (2 ^ k + 1)) (h : Fin (2 ^ k)) (hij : i ≠ j) : Clause ℕ :=
  ⟨Finset.univ.image (bphpLit k i h) ∪ Finset.univ.image (bphpLit k j h), by
    rintro ⟨l, h1, h2⟩
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with ⟨ℓ₁, h1⟩ | ⟨ℓ₁, h1⟩ <;> rcases h2 with ⟨ℓ₂, h2⟩ | ⟨ℓ₂, h2⟩
    · have hv : bphpVar k i ℓ₁ = bphpVar k i ℓ₂ := by
        have a := congrArg Prod.fst h1; have b := congrArg Prod.fst h2
        simp only [bphpLit, litNeg_fst] at a b; exact a.trans b.symm
      have hℓ := (bphpVar_eq hv).2; subst hℓ
      rw [h1] at h2; exact litNeg_ne_self l h2.symm
    · have hv : bphpVar k i ℓ₁ = bphpVar k j ℓ₂ := by
        have a := congrArg Prod.fst h1; have b := congrArg Prod.fst h2
        simp only [bphpLit, litNeg_fst] at a b; exact a.trans b.symm
      exact hij (bphpVar_eq hv).1
    · have hv : bphpVar k j ℓ₁ = bphpVar k i ℓ₂ := by
        have a := congrArg Prod.fst h1; have b := congrArg Prod.fst h2
        simp only [bphpLit, litNeg_fst] at a b; exact a.trans b.symm
      exact hij (bphpVar_eq hv).1.symm
    · have hv : bphpVar k j ℓ₁ = bphpVar k j ℓ₂ := by
        have a := congrArg Prod.fst h1; have b := congrArg Prod.fst h2
        simp only [bphpLit, litNeg_fst] at a b; exact a.trans b.symm
      have hℓ := (bphpVar_eq hv).2; subst hℓ
      rw [h1] at h2; exact litNeg_ne_self l h2.symm⟩

@[simp] theorem lits_bphpClause (k : ℕ) (i j : Fin (2 ^ k + 1)) (h : Fin (2 ^ k)) (hij : i ≠ j) :
    (bphpClause k i j h hij).lits =
      Finset.univ.image (bphpLit k i h) ∪ Finset.univ.image (bphpLit k j h) := by
  simp [bphpClause]

/-- The bit pigeonhole principle `BPHP_{2^k}` (Section 5.2). -/
def BPHP (k : ℕ) : CNF ℕ :=
  (Finset.univ : Finset (Fin (2 ^ k + 1) × Fin (2 ^ k + 1) × Fin (2 ^ k))).biUnion fun t =>
    if h : t.1 ≠ t.2.1 then {bphpClause k t.1 t.2.1 t.2.2 h} else ∅

theorem bphpClause_mem_BPHP (k : ℕ) (i j : Fin (2 ^ k + 1)) (h : Fin (2 ^ k)) (hij : i ≠ j) :
    bphpClause k i j h hij ∈ BPHP k := by
  refine Finset.mem_biUnion.2 ⟨(i, j, h), Finset.mem_univ _, ?_⟩
  rw [dite_eq_left hij, Finset.mem_singleton]

theorem mem_BPHP {k : ℕ} {C : Clause ℕ} :
    C ∈ BPHP k ↔ ∃ i j h, ∃ hij : i ≠ j, C = bphpClause k i j h hij := by
  simp only [BPHP, Finset.mem_biUnion, Finset.mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨i, j, h, hC⟩
    by_cases hij : i ≠ j
    · rw [dite_eq_left hij, Finset.mem_singleton] at hC
      exact ⟨i, j, h, hij, hC⟩
    · rw [dite_eq_right hij] at hC; simp at hC
  · rintro ⟨i, j, h, hij, rfl⟩
    exact ⟨i, j, h, by rw [dite_eq_left hij, Finset.mem_singleton]⟩

theorem vars_BPHP (k : ℕ) :
    (BPHP k).vars = Finset.univ.image fun p : Fin (2 ^ k + 1) × Fin k => bphpVar k p.1 p.2 := by
  ext v
  simp only [CNF.mem_vars, mem_BPHP, Clause.mem_vars, Finset.mem_image, Finset.mem_univ,
    true_and, Prod.exists]
  constructor
  · rintro ⟨_, ⟨i, j, h, hij, rfl⟩, b, hb⟩
    rw [lits_bphpClause, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hb
    rcases hb with ⟨ℓ, -, hℓ⟩ | ⟨ℓ, -, hℓ⟩
    · exact ⟨i, ℓ, congrArg Prod.fst hℓ⟩
    · exact ⟨j, ℓ, congrArg Prod.fst hℓ⟩
  · rintro ⟨i, ℓ, rfl⟩
    let j : Fin (2 ^ k + 1) := if i.1 = 0 then ⟨1, by have := Nat.two_pow_pos k; omega⟩
      else ⟨0, Nat.succ_pos _⟩
    have hij : i ≠ j := by
      intro heq
      by_cases h0 : i.1 = 0
      · have := congrArg Fin.val heq; simp [j, h0] at this
      · have := congrArg Fin.val heq; simp [j, h0] at this
    let h0 : Fin (2 ^ k) := ⟨0, Nat.two_pow_pos k⟩
    refine ⟨bphpClause k i j h0 hij, ⟨i, j, h0, hij, rfl⟩, !(Nat.testBit h0.1 ℓ.1), ?_⟩
    rw [lits_bphpClause]
    exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨ℓ, Finset.mem_univ _, rfl⟩)

theorem card_vars_BPHP (k : ℕ) : (BPHP k).vars.card = (2 ^ k + 1) * k := by
  rw [vars_BPHP, Finset.card_image_of_injective _ (bphpVar_injective k)]
  simp

private def bitsToNat : ∀ k : ℕ, (Fin k → Bool) → ℕ
  | 0, _ => 0
  | k + 1, f => bitsToNat k (fun ℓ => f ℓ.castSucc) + if f ⟨k, Nat.lt_succ_self k⟩ then 2 ^ k else 0

private theorem bitsToNat_lt : ∀ (k : ℕ) (f : Fin k → Bool), bitsToNat k f < 2 ^ k
  | 0, _ => by simp [bitsToNat]
  | k + 1, f => by
    have ih := bitsToNat_lt k (fun ℓ => f ℓ.castSucc)
    simp only [bitsToNat, pow_succ]
    split_ifs <;> omega

private theorem testBit_add_two_pow_lt {d r ℓ : ℕ} (hℓ : ℓ < d) :
    (r + 2 ^ d).testBit ℓ = r.testBit ℓ := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  have hd : 2 ^ d = 2 ^ ℓ * (2 * 2 ^ (d - ℓ - 1)) := by
    have h1 : d = ℓ + (1 + (d - ℓ - 1)) := by omega
    conv_lhs => rw [h1, pow_add, pow_add, pow_one]
  rw [hd, Nat.add_mul_div_left _ _ (Nat.two_pow_pos ℓ), Nat.add_mul_mod_self_left]

private theorem testBit_bitsToNat :
    ∀ (k : ℕ) (f : Fin k → Bool) (ℓ : Fin k), (bitsToNat k f).testBit ℓ.1 = f ℓ
  | 0, _, ℓ => Fin.elim0 ℓ
  | k + 1, f, ℓ => by
    have hlt := bitsToNat_lt k (fun i => f i.castSucc)
    simp only [bitsToNat]
    rcases Nat.lt_succ_iff_lt_or_eq.1 ℓ.2 with hlt' | heq
    · have hih := testBit_bitsToNat k (fun i => f i.castSucc) ⟨ℓ.1, hlt'⟩
      have hcast : (⟨ℓ.1, hlt'⟩ : Fin k).castSucc = ℓ := Fin.ext rfl
      rw [hcast] at hih
      split_ifs with htop
      · rw [testBit_add_two_pow_lt hlt', hih]
      · simpa using hih
    · have hℓk : ℓ = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext heq
      subst hℓk
      split_ifs with htop
      · rw [add_comm, Nat.testBit_two_pow_add_eq]
        simp [Nat.testBit_lt_two_pow hlt, htop]
      · simp [Nat.testBit_lt_two_pow hlt, htop]

/-- `BPHP k` is unsatisfiable for every `k : ℕ`. -/
theorem BPHP_not_satisfiable (k : ℕ) : ¬ CNF.Satisfiable (BPHP k) := by
  intro hsat
  obtain ⟨σ, hσ⟩ := CNF.satisfiable_iff.1 hsat
  let holeOf (i : Fin (2 ^ k + 1)) : Fin (2 ^ k) :=
    ⟨bitsToNat k (fun ℓ => σ (bphpVar k i ℓ)), bitsToNat_lt k _⟩
  have hnotinj : ¬ Function.Injective holeOf := by
    intro hinj
    have hle := Fintype.card_le_of_injective holeOf hinj
    simp at hle
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  obtain ⟨i, j, heq, hij⟩ := hnotinj
  have hsatC := totalSatisfiesCNF_iff.1 hσ _ (bphpClause_mem_BPHP k i j (holeOf i) hij)
  obtain ⟨l, hl, hsatl⟩ := totalSatisfiesClause_iff.1 hsatC
  rw [lits_bphpClause, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hl
  rcases hl with ⟨ℓ, -, rfl⟩ | ⟨ℓ, -, rfl⟩
  · have hb := testBit_bitsToNat k (fun ℓ => σ (bphpVar k i ℓ)) ℓ
    simp only [bphpLit, holeOf, hb] at hsatl
    cases h : σ (bphpVar k i ℓ) <;> simp [h] at hsatl
  · have hb := testBit_bitsToNat k (fun ℓ => σ (bphpVar k j ℓ)) ℓ
    rw [heq] at hsatl
    simp only [bphpLit, holeOf, hb] at hsatl
    cases h : σ (bphpVar k j ℓ) <;> simp [h] at hsatl

/-! ### Base Case `k = 1` (`Res` Proof of `BPHP 1`) -/

private theorem sizeER_BPHP_one_le : sizeER (BPHP 1) ≤ (7 : ℕ) := by
  let p0 : Fin (2 ^ 1 + 1) := ⟨0, by decide⟩
  let p1 : Fin (2 ^ 1 + 1) := ⟨1, by decide⟩
  let p2 : Fin (2 ^ 1 + 1) := ⟨2, by decide⟩
  let h0 : Fin (2 ^ 1) := ⟨0, by decide⟩
  let h1 : Fin (2 ^ 1) := ⟨1, by decide⟩
  have hA01 : bphpClause 1 p0 p1 h0 (by decide) ∈ BPHP 1 := bphpClause_mem_BPHP 1 _ _ _ _
  have hA02 : bphpClause 1 p0 p2 h0 (by decide) ∈ BPHP 1 := bphpClause_mem_BPHP 1 _ _ _ _
  have hA12 : bphpClause 1 p1 p2 h0 (by decide) ∈ BPHP 1 := bphpClause_mem_BPHP 1 _ _ _ _
  have hB01 : bphpClause 1 p0 p1 h1 (by decide) ∈ BPHP 1 := bphpClause_mem_BPHP 1 _ _ _ _
  have hB02 : bphpClause 1 p0 p2 h1 (by decide) ∈ BPHP 1 := bphpClause_mem_BPHP 1 _ _ _ _
  have hB12 : bphpClause 1 p1 p2 h1 (by decide) ∈ BPHP 1 := bphpClause_mem_BPHP 1 _ _ _ _
  have hlA : ∀ (i j : Fin (2 ^ 1 + 1)) (hij : i ≠ j),
      (bphpClause 1 i j h0 hij).lits = {(i.1, true), (j.1, true)} := by
    intro i j hij
    ext l
    simp only [lits_bphpClause, bphpLit, bphpVar, h0, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (⟨ℓ, rfl⟩ | ⟨ℓ, rfl⟩)
      · fin_cases ℓ; left; simp
      · fin_cases ℓ; right; simp
    · rintro (rfl | rfl)
      · exact Or.inl ⟨⟨0, by decide⟩, by simp⟩
      · exact Or.inr ⟨⟨0, by decide⟩, by simp⟩
  have hlB : ∀ (i j : Fin (2 ^ 1 + 1)) (hij : i ≠ j),
      (bphpClause 1 i j h1 hij).lits = {(i.1, false), (j.1, false)} := by
    intro i j hij
    ext l
    simp only [lits_bphpClause, bphpLit, bphpVar, h1, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (⟨ℓ, rfl⟩ | ⟨ℓ, rfl⟩)
      · fin_cases ℓ; left; simp
      · fin_cases ℓ; right; simp
    · rintro (rfl | rfl)
      · exact Or.inl ⟨⟨0, by decide⟩, by simp⟩
      · exact Or.inr ⟨⟨0, by decide⟩, by simp⟩
  let c1 : Clause ℕ := Clause.pair (1, true) (2, false) (by decide)
  let c2 : Clause ℕ := Clause.unit (1, true)
  let c3 : Clause ℕ := Clause.unit (0, false)
  let c4 : Clause ℕ := Clause.unit (2, false)
  let c5 : Clause ℕ := Clause.unit (2, true)
  have hs1 : ResStep (BPHP 1) c1 :=
    resStep_of_lit hA01 hB02 (0, true) (by rw [hlA]; simp [p0]) (by rw [hlB]; simp [p0])
      (by ext l; rw [hlA, hlB]; simp [c1, p0, p1, p2])
  let Δ1 := insert c1 (BPHP 1)
  have hs2 : ResStep Δ1 c2 :=
    resStep_of_lit (Finset.mem_insert_of_mem hA12) (Finset.mem_insert_self _ _) (2, true)
      (by rw [hlA]; simp [p2]) (by simp [c1])
      (by ext l; rw [hlA]; simp [c1, c2, p1, p2]; grind)
  let Δ2 := insert c2 Δ1
  have hs3 : ResStep Δ2 c3 :=
    resStep_of_lit (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hB01))
      (1, true) (by simp [c2]) (by rw [hlB]; simp [p1])
      (by ext l; rw [hlB]; simp [c2, c3, p0, p1]; grind)
  let Δ3 := insert c3 Δ2
  have hs4 : ResStep Δ3 c4 :=
    resStep_of_lit (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hB12)))
      (1, true) (by simp [c2]) (by rw [hlB]; simp [p1])
      (by ext l; rw [hlB]; simp [c2, c4, p1, p2])
  let Δ4 := insert c4 Δ3
  have hs5 : ResStep Δ4 c5 :=
    resStep_of_lit
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hA02))))
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      (0, true) (by rw [hlA]; simp [p0]) (by simp [c3])
      (by ext l; rw [hlA]; simp [c3, c5, p0, p2])
  let Δ5 := insert c5 Δ4
  have hs6 : ResStep Δ5 Clause.empty :=
    resStep_of_lit (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      (2, true) (by simp [c5]) (by simp [c4])
      (by ext l; simp [c4, c5])
  have hres : ResProof (BPHP 1) 7 :=
    resProof_iff.2 ⟨insert Clause.empty Δ5,
      ((((((ResDeriv.refl.step hs1).step hs2).step hs3).step hs4).step hs5).step hs6),
      Finset.mem_insert_self _ _⟩
  exact (sizeER_le_sizeRes (BPHP 1)).trans (sizeRes_le_of_resProof hres)

/-! ### Prefix-Tree Extension Reduction to `PHP_{2^k}` for `k ≥ 2` -/

/-- Fresh extension variable `treeVar k i d r` representing "the first `d` bits of pigeon `i` equal
`r`" (for `2 ≤ d ≤ k` and `r < 2 ^ d`). -/
private def treeVar (k : ℕ) (i : Fin (2 ^ k + 1)) (d : ℕ) (r : ℕ) : ℕ :=
  (2 ^ k + 1) * k + i.1 * 2 ^ (k + 1) + 2 ^ d + r

private theorem treeVar_ge (k : ℕ) (i : Fin (2 ^ k + 1)) (d r : ℕ) :
    (2 ^ k + 1) * k ≤ treeVar k i d r := by
  unfold treeVar; have := Nat.zero_le (2 ^ d); omega

private theorem treeVar_lt {k : ℕ} (i : Fin (2 ^ k + 1)) {d r : ℕ} (hd : d ≤ k) (hr : r < 2 ^ d) :
    treeVar k i d r < (2 ^ k + 1) * k + (2 ^ k + 1) * 2 ^ (k + 1) := by
  unfold treeVar
  have hpow : 2 ^ d + r < 2 ^ (k + 1) := by
    have h1 : 2 ^ d + r < 2 ^ (d + 1) := by rw [pow_succ]; omega
    have h2 : 2 ^ (d + 1) ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ hd)
    omega
  have hi : i.1 ≤ 2 ^ k := Nat.lt_succ_iff.1 i.2
  nlinarith

private theorem treeVar_eq {k : ℕ} {i₁ i₂ : Fin (2 ^ k + 1)} {d₁ d₂ r₁ r₂ : ℕ}
    (hd1 : d₁ ≤ k) (hd2 : d₂ ≤ k) (hr1 : r₁ < 2 ^ d₁) (hr2 : r₂ < 2 ^ d₂)
    (heq : treeVar k i₁ d₁ r₁ = treeVar k i₂ d₂ r₂) :
    i₁ = i₂ ∧ d₁ = d₂ ∧ r₁ = r₂ := by
  unfold treeVar at heq
  have hlt1 : 2 ^ d₁ + r₁ < 2 ^ (k + 1) := by
    have : 2 ^ d₁ + r₁ < 2 ^ (d₁ + 1) := by rw [pow_succ]; omega
    have : 2 ^ (d₁ + 1) ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ hd1)
    omega
  have hlt2 : 2 ^ d₂ + r₂ < 2 ^ (k + 1) := by
    have : 2 ^ d₂ + r₂ < 2 ^ (d₂ + 1) := by rw [pow_succ]; omega
    have : 2 ^ (d₂ + 1) ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ hd2)
    omega
  have hi : i₁.1 = i₂.1 := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have : (i₁.1 + 1) * 2 ^ (k + 1) ≤ i₂.1 * 2 ^ (k + 1) := Nat.mul_le_mul_right _ hlt
      nlinarith
    · have : (i₂.1 + 1) * 2 ^ (k + 1) ≤ i₁.1 * 2 ^ (k + 1) := Nat.mul_le_mul_right _ hgt
      nlinarith
  have hrem : 2 ^ d₁ + r₁ = 2 ^ d₂ + r₂ := by rw [hi] at heq; omega
  have hd : d₁ = d₂ := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : 2 ^ d₁ + r₁ < 2 ^ (d₁ + 1) := by rw [pow_succ]; omega
      have h2 : 2 ^ (d₁ + 1) ≤ 2 ^ d₂ := Nat.pow_le_pow_right (by decide) hlt
      omega
    · have h1 : 2 ^ d₂ + r₂ < 2 ^ (d₂ + 1) := by rw [pow_succ]; omega
      have h2 : 2 ^ (d₂ + 1) ≤ 2 ^ d₁ := Nat.pow_le_pow_right (by decide) hgt
      omega
  subst hd
  exact ⟨Fin.ext hi, rfl, by omega⟩

private theorem testBit_add_two_pow_self {d r : ℕ} (hr : r < 2 ^ d) :
    (r + 2 ^ d).testBit d = true := by
  rw [add_comm, Nat.testBit_two_pow_add_eq]
  simp [Nat.testBit_lt_two_pow hr]

/-- Single prefix-tree extension step at depth `d ≥ 2` (`d ≤ k`) for pigeon `i` and prefix
`r : Fin (2 ^ d)`. -/
private def treeStep (k : ℕ) (hk : 2 ≤ k) (d : ℕ) (hd2 : 2 ≤ d) (hdk : d ≤ k)
    (i : Fin (2 ^ k + 1)) (r : Fin (2 ^ d)) : ExtStep ℕ :=
  if h2 : d = 2 then
    { x := treeVar k i 2 r.1
      p := (bphpVar k i ⟨0, by omega⟩, Nat.testBit r.1 0)
      q := (bphpVar k i ⟨1, by omega⟩, Nat.testBit r.1 1)
      x_ne_p := fun h => by
        have := treeVar_ge k i 2 r.1; have := bphpVar_lt k i ⟨0, by omega⟩; omega
      x_ne_q := fun h => by
        have := treeVar_ge k i 2 r.1; have := bphpVar_lt k i ⟨1, by omega⟩; omega
      p_ne_neg_q := fun h => by
        have hℓ := (bphpVar_eq (by simpa using congrArg Prod.fst h)).2
        have : (0 : ℕ) = 1 := congrArg Fin.val hℓ
        omega }
  else
    { x := treeVar k i d r.1
      p := (treeVar k i (d - 1) (r.1 % 2 ^ (d - 1)), true)
      q := (bphpVar k i ⟨d - 1, by omega⟩, Nat.testBit r.1 (d - 1))
      x_ne_p := fun h => by
        have hlt := Nat.mod_lt r.1 (Nat.two_pow_pos (d - 1))
        have hd_eq := (treeVar_eq hdk (by omega) r.2 hlt h).2.1
        omega
      x_ne_q := fun h => by
        have := treeVar_ge k i d r.1; have := bphpVar_lt k i ⟨d - 1, by omega⟩; omega
      p_ne_neg_q := fun h => by
        have h1 := treeVar_ge k i (d - 1) (r.1 % 2 ^ (d - 1))
        have h2 := bphpVar_lt k i ⟨d - 1, by omega⟩
        have h3 := congrArg Prod.fst h
        simp only [litNeg_fst] at h3
        omega }

private theorem treeStep_x {k : ℕ} (hk : 2 ≤ k) {d : ℕ} (hd2 : 2 ≤ d) (hdk : d ≤ k)
    (i : Fin (2 ^ k + 1)) (r : Fin (2 ^ d)) :
    (treeStep k hk d hd2 hdk i r).x = treeVar k i d r.1 := by
  unfold treeStep
  split_ifs with h2
  · subst h2; rfl
  · rfl

private theorem treeStep_clauses_vars_lt {k : ℕ} (hk : 2 ≤ k) {d : ℕ} (hd2 : 2 ≤ d) (hdk : d ≤ k)
    (i : Fin (2 ^ k + 1)) (r : Fin (2 ^ d)) {v : ℕ}
    (hv : v ∈ (treeStep k hk d hd2 hdk i r).clauses.vars) :
    v < (2 ^ k + 1) * k ∨ ∃ (i' : Fin (2 ^ k + 1)) (d' : ℕ) (r' : ℕ),
      2 ≤ d' ∧ d' ≤ d ∧ r' < 2 ^ d' ∧ v = treeVar k i' d' r' := by
  rw [(treeStep k hk d hd2 hdk i r).vars_clauses] at hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  unfold treeStep at hv
  split_ifs at hv with h2
  · rcases hv with rfl | rfl | rfl
    · exact Or.inr ⟨i, 2, r.1, le_rfl, by omega, by simpa [h2] using r.2, rfl⟩
    · exact Or.inl (bphpVar_lt k i ⟨0, by omega⟩)
    · exact Or.inl (bphpVar_lt k i ⟨1, by omega⟩)
  · rcases hv with rfl | rfl | rfl
    · exact Or.inr ⟨i, d, r.1, hd2, le_rfl, r.2, rfl⟩
    · exact Or.inr ⟨i, d - 1, r.1 % 2 ^ (d - 1), by omega, by omega,
        Nat.mod_lt r.1 (Nat.two_pow_pos (d - 1)), rfl⟩
    · exact Or.inl (bphpVar_lt k i ⟨d - 1, by omega⟩)

/-- List of all `treeStep`s at depth `d` across all pigeons `i` and prefixes `r : Fin (2 ^ d)`. -/
private def treeLayerSeq (k : ℕ) (hk : 2 ≤ k) (d : ℕ) (hd2 : 2 ≤ d) (hdk : d ≤ k) :
    List (ExtStep ℕ) :=
  (List.finRange (2 ^ k + 1)).flatMap fun i =>
    (List.finRange (2 ^ d)).map fun r => treeStep k hk d hd2 hdk i r

private theorem treeLayerSeq_length (k : ℕ) (hk : 2 ≤ k) (d : ℕ) (hd2 : 2 ≤ d) (hdk : d ≤ k) :
    (treeLayerSeq k hk d hd2 hdk).length = (2 ^ k + 1) * 2 ^ d := by
  simp [treeLayerSeq, List.length_flatMap]

private theorem treeStep_mem_treeLayerSeq (k : ℕ) (hk : 2 ≤ k) (d : ℕ) (hd2 : 2 ≤ d) (hdk : d ≤ k)
    (i : Fin (2 ^ k + 1)) (r : Fin (2 ^ d)) :
    treeStep k hk d hd2 hdk i r ∈ treeLayerSeq k hk d hd2 hdk :=
  List.mem_flatMap.2 ⟨i, List.mem_finRange i, List.mem_map.2 ⟨r, List.mem_finRange r, rfl⟩⟩

/-- Concatenation of `treeLayerSeq` for depths `2, 3, ..., m` (`m ≤ k`). -/
private def treeSeqUpTo (k : ℕ) (hk : 2 ≤ k) : (m : ℕ) → m ≤ k → List (ExtStep ℕ)
  | 0, _ => []
  | 1, _ => []
  | m + 2, hm => treeSeqUpTo k hk (m + 1) (by omega) ++ treeLayerSeq k hk (m + 2) (by omega) hm

private theorem treeSeqUpTo_length (k : ℕ) (hk : 2 ≤ k) :
    ∀ (m : ℕ) (hm : m ≤ k), (treeSeqUpTo k hk m hm).length ≤ (2 ^ k + 1) * 2 ^ (m + 1)
  | 0, _ => by simp [treeSeqUpTo]
  | 1, _ => by simp [treeSeqUpTo]
  | m + 2, hm => by
    simp only [treeSeqUpTo, List.length_append, treeLayerSeq_length]
    have ih : (treeSeqUpTo k hk (m + 1) (by omega)).length ≤ (2 ^ k + 1) * 2 ^ (m + 2) :=
      treeSeqUpTo_length k hk (m + 1) (by omega)
    have hpow : (2 ^ k + 1) * 2 ^ (m + 2) + (2 ^ k + 1) * 2 ^ (m + 2) =
        (2 ^ k + 1) * 2 ^ (m + 3) := by rw [← mul_add, pow_succ]; ring
    change _ ≤ (2 ^ k + 1) * 2 ^ (m + 3)
    omega

private theorem treeStep_mem_treeSeqUpTo (k : ℕ) (hk : 2 ≤ k) :
    ∀ (m : ℕ) (hm : m ≤ k) (d : ℕ) (hd2 : 2 ≤ d) (hdm : d ≤ m)
      (i : Fin (2 ^ k + 1)) (r : Fin (2 ^ d)),
      treeStep k hk d hd2 (hdm.trans hm) i r ∈ treeSeqUpTo k hk m hm
  | 0, _, _, hd2, hdm, _, _ => by omega
  | 1, _, _, hd2, hdm, _, _ => by omega
  | m + 2, hm, d, hd2, hdm, i, r => by
    simp only [treeSeqUpTo, List.mem_append]
    rcases Nat.lt_or_eq_of_le hdm with hlt | rfl
    · exact Or.inl (treeStep_mem_treeSeqUpTo k hk (m + 1) (by omega) d hd2 (by omega) i r)
    · exact Or.inr (treeStep_mem_treeLayerSeq k hk (m + 2) hd2 hm i r)

private theorem treeSeqUpTo_vars_bound (k : ℕ) (hk : 2 ≤ k) :
    ∀ (m : ℕ) (hm : m ≤ k) {v : ℕ},
      v ∈ (BPHP k ∪ extCNF (treeSeqUpTo k hk m hm)).vars →
      v < (2 ^ k + 1) * k ∨ ∃ (i' : Fin (2 ^ k + 1)) (d' : ℕ) (r' : ℕ),
        2 ≤ d' ∧ d' ≤ m ∧ r' < 2 ^ d' ∧ v = treeVar k i' d' r' := by
  intro m hm v hv
  rw [CNF.vars_union, Finset.mem_union] at hv
  rcases hv with hB | hE
  · rw [vars_BPHP] at hB
    obtain ⟨⟨i, ℓ⟩, -, rfl⟩ := Finset.mem_image.1 hB
    exact Or.inl (bphpVar_lt k i ℓ)
  · have hmem : ∀ sl : List (ExtStep ℕ), v ∈ (extCNF sl).vars → ∃ s ∈ sl, v ∈ s.clauses.vars := by
      intro sl
      induction sl with
      | nil => intro h; simp at h
      | cons s rest ih =>
        intro h
        rw [extCNF_cons, CNF.vars_union, Finset.mem_union] at h
        rcases h with h1 | h2
        · exact ⟨s, List.mem_cons_self, h1⟩
        · obtain ⟨t, ht, hvt⟩ := ih h2
          exact ⟨t, List.mem_cons_of_mem s ht, hvt⟩
    obtain ⟨s, hs, hvs⟩ := hmem _ hE
    have hspec : ∀ (m' : ℕ) (hm' : m' ≤ k), s ∈ treeSeqUpTo k hk m' hm' →
        ∃ (d : ℕ) (hd2 : 2 ≤ d) (hdm : d ≤ m') (i : Fin (2 ^ k + 1)) (r : Fin (2 ^ d)),
          s = treeStep k hk d hd2 (hdm.trans hm') i r := by
      intro m'
      induction m' with
      | zero => intro _ h; simp [treeSeqUpTo] at h
      | succ m' ih =>
        cases m' with
        | zero => intro _ h; simp [treeSeqUpTo] at h
        | succ m' =>
          intro hm' hs'
          simp only [treeSeqUpTo, List.mem_append] at hs'
          rcases hs' with h1 | h2
          · obtain ⟨d, hd2, hdm, i, r, rfl⟩ := ih (by omega) h1
            exact ⟨d, hd2, by omega, i, r, rfl⟩
          · simp only [treeLayerSeq, List.mem_flatMap, List.mem_finRange, true_and,
              List.mem_map] at h2
            obtain ⟨i, r, rfl⟩ := h2
            exact ⟨m' + 2, by omega, le_rfl, i, r, rfl⟩
    obtain ⟨d, hd2, hdm, i, r, rfl⟩ := hspec m hm hs
    rcases treeStep_clauses_vars_lt hk hd2 (hdm.trans hm) i r hvs with
      hlt | ⟨i', d', r', h1, h2, h3, h4⟩
    · exact Or.inl hlt
    · exact Or.inr ⟨i', d', r', h1, h2.trans hdm, h3, h4⟩

private theorem isExtensionSeq_treeSeqUpTo (k : ℕ) (hk : 2 ≤ k) :
    ∀ (m : ℕ) (hm : m ≤ k), IsExtensionSeq (BPHP k) (treeSeqUpTo k hk m hm)
  | 0, _ => .nil _
  | 1, _ => .nil _
  | m + 2, hm => by
    have hprev := isExtensionSeq_treeSeqUpTo k hk (m + 1) (by omega)
    rw [treeSeqUpTo]
    refine hprev.append ?_
    have hHelper : ∀ (Γ : CNF ℕ) (sl : List (ExtStep ℕ)),
        (sl.map ExtStep.x).Nodup →
        (∀ s ∈ sl, s.x ∉ Γ.vars) →
        (∀ s ∈ sl, ∀ t ∈ sl, s.x ≠ t.p.1 ∧ s.x ≠ t.q.1) →
        IsExtensionSeq Γ sl := by
      intro Γ sl
      induction sl generalizing Γ with
      | nil => intro _ _ _; exact .nil Γ
      | cons s rest ih =>
        intro hnodup hfresh hnoPQ
        simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnodup
        refine .cons (hfresh s List.mem_cons_self) (ih (Γ ∪ s.clauses) hnodup.2 ?_ ?_)
        · intro t ht htmem
          rw [CNF.vars_union, s.vars_clauses, Finset.mem_union, Finset.mem_insert,
            Finset.mem_insert, Finset.mem_singleton] at htmem
          rcases htmem with hG | htx | htp | htq
          · exact hfresh t (List.mem_cons_of_mem s ht) hG
          · exact hnodup.1 ⟨t, ht, htx⟩
          · exact (hnoPQ t (List.mem_cons_of_mem s ht) s List.mem_cons_self).1 htp
          · exact (hnoPQ t (List.mem_cons_of_mem s ht) s List.mem_cons_self).2 htq
        · intro t ht u hu
          exact hnoPQ t (List.mem_cons_of_mem s ht) u (List.mem_cons_of_mem s hu)
    refine hHelper _ _ ?_ ?_ ?_
    · -- Nodup of x's in `treeLayerSeq k hk (m + 2)`
      have hmap : (treeLayerSeq k hk (m + 2) (by omega) hm).map ExtStep.x =
          ((List.finRange (2 ^ k + 1)).flatMap fun i =>
            (List.finRange (2 ^ (m + 2))).map fun r => (i, r)).map
            fun p => treeVar k p.1 (m + 2) p.2.1 := by
        simp only [treeLayerSeq, List.map_flatMap, List.map_map]
        congr 1; funext i; congr 1; funext r
        exact treeStep_x hk (by omega) hm i r
      rw [hmap]
      refine List.Nodup.map (fun ⟨i₁, r₁⟩ ⟨i₂, r₂⟩ h => ?_) ?_
      · obtain ⟨hi, -, hr⟩ := treeVar_eq hm hm r₁.2 r₂.2 h
        exact Prod.ext hi (Fin.ext hr)
      · refine List.nodup_flatMap.2 ⟨fun i _ => (List.nodup_finRange _).map (fun _ _ h =>
          congrArg Prod.snd h), ?_⟩
        exact (List.nodup_finRange _).imp fun {i₁ i₂} hne p h1 h2 => by
          simp only [List.mem_map] at h1 h2
          obtain ⟨_, -, rfl⟩ := h1; obtain ⟨_, -, heq⟩ := h2
          exact hne (congrArg Prod.fst heq).symm
    · -- Freshness w.r.t. `BPHP k ∪ extCNF (treeSeqUpTo k hk (m + 1))`
      intro s hs hmem
      simp only [treeLayerSeq, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at hs
      obtain ⟨i, r, rfl⟩ := hs
      rw [treeStep_x] at hmem
      rcases treeSeqUpTo_vars_bound k hk (m + 1) (by omega) hmem with
        hlt | ⟨i', d', r', _, hd', hr', heq⟩
      · have := treeVar_ge k i (m + 2) r.1; omega
      · have hd := (treeVar_eq hm (by omega) r.2 hr' heq).2.1
        omega
    · -- No `s.x` equals `t.p.1` or `t.q.1` within the same depth `m + 2`
      intro s hs t ht
      simp only [treeLayerSeq, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at hs ht
      obtain ⟨i, r, rfl⟩ := hs
      obtain ⟨i', r', rfl⟩ := ht
      rw [treeStep_x]
      have hge := treeVar_ge k i (m + 2) r.1
      unfold treeStep
      split_ifs with h2
      · refine ⟨fun h => ?_, fun h => ?_⟩
        · dsimp only at h; have := bphpVar_lt k i' ⟨0, by omega⟩; omega
        · dsimp only at h; have := bphpVar_lt k i' ⟨1, by omega⟩; omega
      · refine ⟨fun h => ?_, fun h => ?_⟩
        · dsimp only at h
          have hlt := Nat.mod_lt r'.1 (Nat.two_pow_pos (m + 1))
          have hd := (treeVar_eq hm (by omega) r.2 hlt h).2.1
          omega
        · dsimp only at h
          have := bphpVar_lt k i' ⟨m + 2 - 1, by omega⟩; omega

private theorem erProof_BPHP_ge_two {k : ℕ} (hk : 2 ≤ k) :
    sizeER (BPHP k) ≤ (40 * (2 ^ k) ^ 4 + 40 : ℕ) := by
  let seqTree := treeSeqUpTo k hk k le_rfl
  have hseqTree : IsExtensionSeq (BPHP k) seqTree := isExtensionSeq_treeSeqUpTo k hk k le_rfl
  have hTreeMem : ∀ (d : ℕ) (hd2 : 2 ≤ d) (hdk : d ≤ k) (i : Fin (2 ^ k + 1)) (r : Fin (2 ^ d)),
      (treeStep k hk d hd2 hdk i r).clauses ⊆ extCNF seqTree := fun d hd2 hdk i r =>
    clauses_subset_extCNF_of_mem (treeStep_mem_treeSeqUpTo k hk k le_rfl d hd2 hdk i r)
  let Γ0 := BPHP k ∪ extCNF seqTree
  -- 1. Derive `{¬treeVar k i d r, (bphpVar k i ℓ, r.testBit ℓ)}` for `2 ≤ d ≤ k`, `ℓ < d`
  let bitImp (i : Fin (2 ^ k + 1)) (d : ℕ) (r : Fin (2 ^ d)) (ℓ : Fin k) : Clause ℕ :=
    Clause.pair (treeVar k i d r.1, false) (bphpVar k i ℓ, Nat.testBit r.1 ℓ.1) fun h => by
      have h1 := treeVar_ge k i d r.1
      have h2 := bphpVar_lt k i ℓ
      have h3 := congrArg Prod.fst h
      simp only [litNeg_fst] at h3
      omega
  have hBitImp : ∀ (d : ℕ) (hd2 : 2 ≤ d) (hdk : d ≤ k)
      (i : Fin (2 ^ k + 1)) (r : Fin (2 ^ d)) (ℓ : Fin k) (hℓd : ℓ.1 < d),
      ∃ Δ N, ResDeriv Γ0 Δ N ∧ N ≤ d ∧ bitImp i d r ℓ ∈ Δ := by
    intro d
    induction d with
    | zero => intro hd2; omega
    | succ d ih =>
      intro hd2 hdk i r ℓ hℓd
      by_cases h2 : d + 1 = 2
      · -- Base depth `d + 1 = 2`: both `ℓ = 0` and `ℓ = 1` are already in `extCNF seqTree`!
        have hd1 : d = 1 := by omega
        subst d
        have hstep := hTreeMem 2 hd2 hdk i r
        rcases (by omega : ℓ.1 = 0 ∨ ℓ.1 = 1) with h0 | h1
        · have hmem : (treeStep k hk 2 hd2 hdk i r).clause1 ∈ Γ0 :=
            Finset.mem_union_right _ (hstep (ExtStep.mem_clauses.2 (Or.inl rfl)))
          have heq : (treeStep k hk 2 hd2 hdk i r).clause1 = bitImp i 2 r ℓ := by
            ext l
            have hℓ0 : ℓ = ⟨0, by omega⟩ := Fin.ext h0
            rw [hℓ0]
            simp [ExtStep.lits_clause1, treeStep, bitImp, Clause.lits_pair]
          exact ⟨Γ0, 1, .refl, by omega, heq ▸ hmem⟩
        · have hmem : (treeStep k hk 2 hd2 hdk i r).clause2 ∈ Γ0 :=
            Finset.mem_union_right _ (hstep (ExtStep.mem_clauses.2 (Or.inr (Or.inl rfl))))
          have heq : (treeStep k hk 2 hd2 hdk i r).clause2 = bitImp i 2 r ℓ := by
            ext l
            have hℓ1 : ℓ = ⟨1, by omega⟩ := Fin.ext h1
            rw [hℓ1]
            simp [ExtStep.lits_clause2, treeStep, bitImp, Clause.lits_pair]
          exact ⟨Γ0, 1, .refl, by omega, heq ▸ hmem⟩
      · -- Inductive depth `d + 1 ≥ 3`
        have hd2' : 2 ≤ d := by omega
        have hd1ne : d ≠ 1 := by omega
        have hstep := hTreeMem (d + 1) hd2 hdk i r
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hℓd) with hlt | heqℓ
        · let r' : Fin (2 ^ d) := ⟨r.1 % 2 ^ d, Nat.mod_lt r.1 (Nat.two_pow_pos d)⟩
          obtain ⟨Δ, N, hΔ, hNle, hprev⟩ := ih hd2' (by omega) i r' ℓ hlt
          have hc1 : (treeStep k hk (d + 1) hd2 hdk i r).clause1 ∈ Δ :=
            hΔ.subset (Finset.mem_union_right _ (hstep (ExtStep.mem_clauses.2 (Or.inl rfl))))
          have hc1_lits : (treeStep k hk (d + 1) hd2 hdk i r).clause1.lits =
              {(treeVar k i (d + 1) r.1, false), (treeVar k i d r'.1, true)} := by
            simp [ExtStep.lits_clause1, treeStep, hd1ne, r']
          have hbit_eq : Nat.testBit r'.1 ℓ.1 = Nat.testBit r.1 ℓ.1 := by
            simp [r', Nat.testBit_mod_two_pow, hlt]
          have hne1 : treeVar k i (d + 1) r.1 ≠ treeVar k i d r'.1 := fun h => by
            have := (treeVar_eq hdk (by omega) r.2 r'.2 h).2.1; omega
          have hne2 : bphpVar k i ℓ ≠ treeVar k i d r'.1 := fun h => by
            have := treeVar_ge k i d r'.1; have := bphpVar_lt k i ℓ; omega
          have hres : ResStep Δ (bitImp i (d + 1) r ℓ) :=
            resStep_of_lit hc1 hprev (treeVar k i d r'.1, true)
              (by rw [hc1_lits]; simp) (by simp [bitImp]) (by
                ext l
                simp only [bitImp, Clause.lits_pair, hc1_lits, litNeg_mk, Bool.not_true,
                  Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, Finset.mem_erase,
                  hbit_eq]
                have ha : (treeVar k i (d + 1) r.1, false) ≠ (treeVar k i d r'.1, true) := by simp
                have hb : (bphpVar k i ℓ, Nat.testBit r.1 ℓ.1) ≠ (treeVar k i d r'.1, false) :=
                  fun h => hne2 (congrArg Prod.fst h)
                grind)
          exact ⟨insert (bitImp i (d + 1) r ℓ) Δ, N + 1, hΔ.step hres, by omega,
            Finset.mem_insert_self _ _⟩
        · have hmem : (treeStep k hk (d + 1) hd2 hdk i r).clause2 ∈ Γ0 :=
            Finset.mem_union_right _ (hstep (ExtStep.mem_clauses.2 (Or.inr (Or.inl rfl))))
          have heq : (treeStep k hk (d + 1) hd2 hdk i r).clause2 = bitImp i (d + 1) r ℓ := by
            ext l
            simp only [ExtStep.lits_clause2, treeStep, dite_eq_right h2, bitImp, Clause.lits_pair,
              Nat.add_sub_cancel]
            have hℓd' : ℓ = ⟨d, by omega⟩ := Fin.ext heqℓ
            rw [hℓd']
          exact ⟨Γ0, 1, .refl, by omega, heq ▸ hmem⟩
  -- 2. Define the depth-`d` pigeon clause `P(i, d) = ⋁_{r : Fin (2^d)} treeVar k i d r`
  let pigClause (d : ℕ) (hdk : d ≤ k) (i : Fin (2 ^ k + 1)) : Clause ℕ :=
    ⟨Finset.univ.image fun r : Fin (2 ^ d) => (treeVar k i d r.1, true), by
      rintro ⟨l, h1, h2⟩
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
      obtain ⟨_, h1⟩ := h1; obtain ⟨_, h2⟩ := h2
      have b1 := congrArg Prod.snd h1; have b2 := congrArg Prod.snd h2
      simp only [litNeg_snd] at b2; rw [← b1] at b2; cases b2⟩
  have hDerivePig : ∀ (d : ℕ) (hd2 : 2 ≤ d) (hdk : d ≤ k) (i : Fin (2 ^ k + 1)),
      ∃ Δ N, ResDeriv Γ0 Δ N ∧ N ≤ 3 * 2 ^ d ∧ pigClause d hdk i ∈ Δ := by
    intro d
    induction d with
    | zero => intro hd2; omega
    | succ d ih =>
      intro hd2 hdk i
      by_cases h2 : d + 1 = 2
      · -- Base `d + 1 = 2`: 3 resolution steps from the 4 `clause3` axioms!
        have hd1 : d = 1 := by omega
        subst d
        let r0 : Fin (2 ^ 2) := ⟨0, by decide⟩
        let r1 : Fin (2 ^ 2) := ⟨1, by decide⟩
        let r2 : Fin (2 ^ 2) := ⟨2, by decide⟩
        let r3 : Fin (2 ^ 2) := ⟨3, by decide⟩
        have hc0 := Finset.mem_union_right (BPHP k)
          (hTreeMem 2 le_rfl hdk i r0 (ExtStep.mem_clauses.2 (Or.inr (Or.inr rfl))))
        have hc1 := Finset.mem_union_right (BPHP k)
          (hTreeMem 2 le_rfl hdk i r1 (ExtStep.mem_clauses.2 (Or.inr (Or.inr rfl))))
        have hc2 := Finset.mem_union_right (BPHP k)
          (hTreeMem 2 le_rfl hdk i r2 (ExtStep.mem_clauses.2 (Or.inr (Or.inr rfl))))
        have hc3 := Finset.mem_union_right (BPHP k)
          (hTreeMem 2 le_rfl hdk i r3 (ExtStep.mem_clauses.2 (Or.inr (Or.inr rfl))))
        have h10 : Nat.testBit 1 0 = true := by decide
        have h11 : Nat.testBit 1 1 = false := by decide
        have h20 : Nat.testBit 2 0 = false := by decide
        have h21 : Nat.testBit 2 1 = true := by decide
        have h30 : Nat.testBit 3 0 = true := by decide
        have h31 : Nat.testBit 3 1 = true := by decide
        have hl0 : (treeStep k hk 2 le_rfl hdk i r0).clause3.lits =
            {(treeVar k i 2 0, true), (bphpVar k i ⟨0, by omega⟩, true),
              (bphpVar k i ⟨1, by omega⟩, true)} := by
          simp [ExtStep.lits_clause3, treeStep, r0]
        have hl1 : (treeStep k hk 2 le_rfl hdk i r1).clause3.lits =
            {(treeVar k i 2 1, true), (bphpVar k i ⟨0, by omega⟩, false),
              (bphpVar k i ⟨1, by omega⟩, true)} := by
          simp [ExtStep.lits_clause3, treeStep, r1, h10, h11]
        have hl2 : (treeStep k hk 2 le_rfl hdk i r2).clause3.lits =
            {(treeVar k i 2 2, true), (bphpVar k i ⟨0, by omega⟩, true),
              (bphpVar k i ⟨1, by omega⟩, false)} := by
          simp [ExtStep.lits_clause3, treeStep, r2, h20, h21]
        have hl3 : (treeStep k hk 2 le_rfl hdk i r3).clause3.lits =
            {(treeVar k i 2 3, true), (bphpVar k i ⟨0, by omega⟩, false),
              (bphpVar k i ⟨1, by omega⟩, false)} := by
          simp [ExtStep.lits_clause3, treeStep, r3, h30, h31]
        have hntA : ¬ IsTautological ({(treeVar k i 2 0, true), (treeVar k i 2 1, true),
            (bphpVar k i ⟨1, by omega⟩, true)} : LitSet ℕ) := by
          rintro ⟨⟨v, b⟩, h1, h2⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, litNeg_mk, Prod.mk.injEq] at h1 h2
          rcases h1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp at h2
        let cA : Clause ℕ := ⟨{(treeVar k i 2 0, true), (treeVar k i 2 1, true),
          (bphpVar k i ⟨1, by omega⟩, true)}, hntA⟩
        have hntB : ¬ IsTautological ({(treeVar k i 2 2, true), (treeVar k i 2 3, true),
            (bphpVar k i ⟨1, by omega⟩, false)} : LitSet ℕ) := by
          rintro ⟨⟨v, b⟩, h1, h2⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, litNeg_mk, Prod.mk.injEq] at h1 h2
          have hg2 := treeVar_ge k i 2 2; have hg3 := treeVar_ge k i 2 3
          have hb1 := bphpVar_lt k i ⟨1, by omega⟩
          rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            rcases h2 with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;> simp at h' <;> omega
        let cB : Clause ℕ := ⟨{(treeVar k i 2 2, true), (treeVar k i 2 3, true),
          (bphpVar k i ⟨1, by omega⟩, false)}, hntB⟩
        have h01_ne : bphpVar k i ⟨0, by omega⟩ ≠ bphpVar k i ⟨1, by omega⟩ := fun h => by
          have : (0 : ℕ) = 1 := congrArg Fin.val (bphpVar_eq h).2; omega
        have hsA : ResStep Γ0 cA :=
          resStep_of_lit hc0 hc1 (bphpVar k i ⟨0, by omega⟩, true)
            (by rw [hl0]; simp) (by rw [hl1]; simp) (by
              ext l
              simp only [cA, hl0, hl1, litNeg_mk, Bool.not_true, Finset.mem_insert,
                Finset.mem_singleton, Finset.mem_union, Finset.mem_erase]
              have hne0 : (treeVar k i 2 0, true) ≠ (bphpVar k i ⟨0, by omega⟩, true) := fun h => by
                have := treeVar_ge k i 2 0; have := bphpVar_lt k i ⟨0, by omega⟩
                have := congrArg Prod.fst h; omega
              have hne1 : (bphpVar k i ⟨1, by omega⟩, true) ≠ (bphpVar k i ⟨0, by omega⟩, true) :=
                fun h => h01_ne (congrArg Prod.fst h).symm
              have hne2 : (bphpVar k i ⟨1, by omega⟩, true) ≠ (bphpVar k i ⟨0, by omega⟩, false) :=
                by simp
              have hne3 : (treeVar k i 2 1, true) ≠ (bphpVar k i ⟨0, by omega⟩, false) := by simp
              grind)
        let Δ1 := insert cA Γ0
        have hsB : ResStep Δ1 cB :=
          resStep_of_lit (Finset.mem_insert_of_mem hc2) (Finset.mem_insert_of_mem hc3)
            (bphpVar k i ⟨0, by omega⟩, true) (by rw [hl2]; simp) (by rw [hl3]; simp) (by
              ext l
              simp only [cB, hl2, hl3, litNeg_mk, Bool.not_true, Finset.mem_insert,
                Finset.mem_singleton, Finset.mem_union, Finset.mem_erase]
              have hne0 : (treeVar k i 2 2, true) ≠ (bphpVar k i ⟨0, by omega⟩, true) := fun h => by
                have := treeVar_ge k i 2 2; have := bphpVar_lt k i ⟨0, by omega⟩
                have := congrArg Prod.fst h; omega
              have hne1 : (bphpVar k i ⟨1, by omega⟩, false) ≠ (bphpVar k i ⟨0, by omega⟩, true) :=
                by simp
              have hne2 : (bphpVar k i ⟨1, by omega⟩, false) ≠ (bphpVar k i ⟨0, by omega⟩, false) :=
                fun h => h01_ne (congrArg Prod.fst h).symm
              have hne3 : (treeVar k i 2 3, true) ≠ (bphpVar k i ⟨0, by omega⟩, false) := by simp
              grind)
        let Δ2 := insert cB Δ1
        have hsP : ResStep Δ2 (pigClause 2 hdk i) :=
          resStep_of_lit (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
            (Finset.mem_insert_self _ _) (bphpVar k i ⟨1, by omega⟩, true)
            (by simp [cA]) (by simp [cB]) (by
              ext l
              simp only [pigClause, cA, cB, litNeg_mk, Bool.not_true, Finset.mem_image,
                Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_erase,
                Finset.mem_insert, Finset.mem_singleton]
              have htv : ∀ m : ℕ, (treeVar k i 2 m, true) ≠ (bphpVar k i ⟨1, by omega⟩, true) :=
                fun m h => by
                  have := treeVar_ge k i 2 m; have := bphpVar_lt k i ⟨1, by omega⟩
                  have := congrArg Prod.fst h; omega
              constructor
              · rintro ⟨r, rfl⟩
                fin_cases r
                · exact Or.inl ⟨htv 0, Or.inl rfl⟩
                · exact Or.inl ⟨htv 1, Or.inr (Or.inl rfl)⟩
                · exact Or.inr ⟨by simp, Or.inl rfl⟩
                · exact Or.inr ⟨by simp, Or.inr (Or.inl rfl)⟩
              · rintro (⟨hne, rfl | rfl | rfl⟩ | ⟨hne, rfl | rfl | rfl⟩)
                · exact ⟨r0, rfl⟩
                · exact ⟨r1, rfl⟩
                · exact absurd rfl hne
                · exact ⟨r2, rfl⟩
                · exact ⟨r3, rfl⟩
                · exact absurd rfl hne)
        exact ⟨insert (pigClause 2 hdk i) Δ2, 4, ((ResDeriv.refl.step hsA).step hsB).step hsP,
          by omega, Finset.mem_insert_self _ _⟩
      · -- Inductive step `d ≥ 2`: expand `P(i, d)` into `P(i, d + 1)`
        have hd2' : 2 ≤ d := by omega
        obtain ⟨Δ0, N0, hΔ0, hN0, hPigPrev⟩ := ih hd2' (by omega) i
        let child0 (r : Fin (2 ^ d)) : Fin (2 ^ (d + 1)) :=
          ⟨r.1, by have := r.2; rw [pow_succ]; omega⟩
        let child1 (r : Fin (2 ^ d)) : Fin (2 ^ (d + 1)) :=
          ⟨r.1 + 2 ^ d, by have := r.2; rw [pow_succ]; omega⟩
        let splitClause (r : Fin (2 ^ d)) : Clause ℕ :=
          ⟨{(treeVar k i d r.1, false), (treeVar k i (d + 1) (child0 r).1, true),
            (treeVar k i (d + 1) (child1 r).1, true)}, by
            rintro ⟨⟨v, b⟩, h1, h2⟩
            simp only [Finset.mem_insert, Finset.mem_singleton, litNeg_mk, Prod.mk.injEq] at h1 h2
            rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              rcases h2 with ⟨he, hb⟩ | ⟨he, hb⟩ | ⟨he, hb⟩ <;> simp at hb
            · have := (treeVar_eq (by omega) hdk r.2 (child0 r).2 he).2.1; omega
            · have := (treeVar_eq (by omega) hdk r.2 (child1 r).2 he).2.1; omega
            · have := (treeVar_eq hdk (by omega) (child0 r).2 r.2 he).2.1; omega
            · have := (treeVar_eq hdk (by omega) (child1 r).2 r.2 he).2.1; omega⟩
        have hSplitStep : ∀ r : Fin (2 ^ d), ResStep Δ0 (splitClause r) := by
          intro r
          have hd1ne : d ≠ 1 := by omega
          have hstep0 := hΔ0.subset (Finset.mem_union_right _
            (hTreeMem (d + 1) hd2 hdk i (child0 r) (ExtStep.mem_clauses.2 (Or.inr (Or.inr rfl)))))
          have hstep1 := hΔ0.subset (Finset.mem_union_right _
            (hTreeMem (d + 1) hd2 hdk i (child1 r) (ExtStep.mem_clauses.2 (Or.inr (Or.inr rfl)))))
          have hmod0 : (child0 r).1 % 2 ^ d = r.1 := Nat.mod_eq_of_lt r.2
          have hmod1 : (child1 r).1 % 2 ^ d = r.1 := by
            simp only [child1, Nat.add_mod_right, Nat.mod_eq_of_lt r.2]
          have htb0 : Nat.testBit (child0 r).1 d = false := Nat.testBit_lt_two_pow r.2
          have htb1 : Nat.testBit (child1 r).1 d = true := testBit_add_two_pow_self r.2
          have hl0 : (treeStep k hk (d + 1) hd2 hdk i (child0 r)).clause3.lits =
              {(treeVar k i (d + 1) (child0 r).1, true), (treeVar k i d r.1, false),
                (bphpVar k i ⟨d, by omega⟩, true)} := by
            simp [ExtStep.lits_clause3, treeStep, hd1ne, hmod0, htb0]
          have hl1 : (treeStep k hk (d + 1) hd2 hdk i (child1 r)).clause3.lits =
              {(treeVar k i (d + 1) (child1 r).1, true), (treeVar k i d r.1, false),
                (bphpVar k i ⟨d, by omega⟩, false)} := by
            simp [ExtStep.lits_clause3, treeStep, hd1ne, hmod1, htb1]
          refine resStep_of_lit hstep0 hstep1 (bphpVar k i ⟨d, by omega⟩, true)
            (by rw [hl0]; simp) (by rw [hl1]; simp) ?_
          ext l
          simp only [splitClause, hl0, hl1, litNeg_mk, Bool.not_true, Finset.mem_insert,
            Finset.mem_singleton, Finset.mem_union, Finset.mem_erase]
          have h1 : (treeVar k i (d + 1) (child0 r).1, true) ≠ (bphpVar k i ⟨d, by omega⟩, true) :=
            fun h => by
              have := treeVar_ge k i (d + 1) (child0 r).1; have := bphpVar_lt k i ⟨d, by omega⟩
              have := congrArg Prod.fst h; omega
          have h2' : (treeVar k i d r.1, false) ≠ (bphpVar k i ⟨d, by omega⟩, false) :=
            fun h => by
              have := treeVar_ge k i d r.1; have := bphpVar_lt k i ⟨d, by omega⟩
              have := congrArg Prod.fst h; omega
          grind
        -- Add all `2 ^ d` split clauses
        have hAddSplits : ∀ S : Finset (Fin (2 ^ d)),
            ∃ Δ N, ResDeriv Δ0 Δ N ∧ N ≤ S.card + 1 ∧ ∀ r ∈ S, splitClause r ∈ Δ := by
          intro S
          induction S using Finset.induction_on with
          | empty => exact ⟨Δ0, 1, .refl, by simp, fun _ h => absurd h (Finset.notMem_empty _)⟩
          | @insert r S hrS ihS =>
            obtain ⟨Δ, N, hΔ, hN, hmem⟩ := ihS
            refine ⟨insert (splitClause r) Δ, N + 1, hΔ.step ((hSplitStep r).mono hΔ.subset),
              by rw [Finset.card_insert_of_notMem hrS]; omega, fun u hu => ?_⟩
            rcases Finset.mem_insert.1 hu with rfl | huS
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (hmem u huS)
        obtain ⟨Δ1, N1, hΔ1, hN1, hSplits⟩ := hAddSplits Finset.univ
        -- Strip `pigClause d` using `splitClause r`
        obtain ⟨Δ2, N2, R, hΔ2, hN2, hRmem, hRsub⟩ :=
          resDeriv_strip_finset (Γ := Δ1) (pigClause (d + 1) hdk i).nontaut
            (fun r : Fin (2 ^ d) => (treeVar k i d r.1, true)) Finset.univ
            (fun r _ => by
              simp only [pigClause, Finset.mem_image, Finset.mem_univ, true_and, litNeg_mk,
                Bool.not_true]
              refine ⟨fun ⟨r', hr'⟩ => ?_, fun ⟨_, hr'⟩ => by simp at hr'⟩
              have := (treeVar_eq hdk (by omega) r'.2 r.2 (congrArg Prod.fst hr')).2.1
              omega)
            (fun r₁ _ r₂ _ hv => Fin.ext (treeVar_eq (by omega) (by omega) r₁.2 r₂.2 hv).2.2)
            (fun r _ => by
              refine ⟨splitClause r, hSplits r (Finset.mem_univ r), by simp [splitClause],
                fun l hl => ?_⟩
              obtain ⟨hne, hl⟩ := Finset.mem_erase.1 hl
              simp only [splitClause, Finset.mem_insert, Finset.mem_singleton] at hl
              rcases hl with rfl | rfl | rfl
              · exact absurd rfl hne
              · exact Finset.mem_image.2 ⟨child0 r, Finset.mem_univ _, rfl⟩
              · exact Finset.mem_image.2 ⟨child1 r, Finset.mem_univ _, rfl⟩)
            (hΔ1.subset hPigPrev)
            (by intro l hl; exact Finset.mem_union_right _ hl)
        have hweak : ResStep Δ2 (pigClause (d + 1) hdk i) :=
          resStep_iff.2 (Or.inr ⟨R, hRmem, isWeakening_iff.2 hRsub⟩)
        refine ⟨insert (pigClause (d + 1) hdk i) Δ2, N0 + N1 - 1 + N2 - 1 + 1,
          ((hΔ0.trans hΔ1).trans hΔ2).step hweak, ?_, Finset.mem_insert_self _ _⟩
        simp only [Finset.card_univ, Fintype.card_fin] at hN1 hN2
        have h1 := hΔ0.pos; have h2' := hΔ1.pos; have h3 := hΔ2.pos
        have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ]; ring
        omega
  -- 3. Define the valid literal grid `L i h := (treeVar k i k h.1, true)` for `PHP_{2^k}`
  let L : Fin (2 ^ k + 1) → Fin (2 ^ k) → Literal ℕ := fun i h => (treeVar k i k h.1, true)
  have hL : ValidLitGrid L := validLitGrid_iff.2 fun ⟨i₁, h₁⟩ ⟨i₂, h₂⟩ heq => by
    obtain ⟨hi, -, hh⟩ := treeVar_eq le_rfl le_rfl h₁.2 h₂.2 heq
    exact Prod.ext hi (Fin.ext hh)
  -- Derive all pigeon clauses of `phpOfLits L hL`
  have hAllPigs : ∀ S : Finset (Fin (2 ^ k + 1)),
      ∃ Δ N, ResDeriv Γ0 Δ N ∧ N ≤ S.card * (3 * 2 ^ k) + 1 ∧
        ∀ i ∈ S, pigeonClauseOfLits L hL i ∈ Δ := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨Γ0, 1, .refl, by simp, fun _ h => absurd h (Finset.notMem_empty _)⟩
    | @insert i S hiS ih =>
      obtain ⟨Δ, N, hΔ, hNle, hmem⟩ := ih
      obtain ⟨Δi, Ni, hΔi, hNi, hiPig⟩ := hDerivePig k hk le_rfl i
      have hEqP : pigClause k le_rfl i = pigeonClauseOfLits L hL i :=
        Clause.ext (by simp [pigClause, L])
      have hΔi' : ResDeriv Δ (Δi ∪ Δ) Ni := by
        have h1 := hΔi.mono_union Δ
        rwa [Finset.union_eq_right.2 hΔ.subset] at h1
      refine ⟨Δi ∪ Δ, N + Ni - 1, hΔ.trans hΔi', ?_, fun u hu => ?_⟩
      · rw [Finset.card_insert_of_notMem hiS, Nat.add_mul, one_mul]
        have h1 := hΔ.pos; have h2 := hΔi.pos; omega
      · rcases Finset.mem_insert.1 hu with rfl | huS
        · exact Finset.mem_union_left _ (hEqP ▸ hiPig)
        · exact Finset.mem_union_right _ (hmem u huS)
  obtain ⟨ΔP, NP, hΔP, hNP, hPmem⟩ := hAllPigs Finset.univ
  -- 4. Pre-derive all bit-implication clauses `bitImp i k h ℓ`
  have hAllBits : ∀ S : Finset (Fin (2 ^ k + 1) × Fin (2 ^ k) × Fin k),
      ∃ Δ N, ResDeriv ΔP Δ N ∧ N ≤ S.card * k + 1 ∧
        ∀ t ∈ S, bitImp t.1 k t.2.1 t.2.2 ∈ Δ := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨ΔP, 1, .refl, by simp, fun _ h => absurd h (Finset.notMem_empty _)⟩
    | @insert t S htS ih =>
      obtain ⟨Δ, N, hΔ, hNle, hmem⟩ := ih
      obtain ⟨Δt, Nt, hΔt, hNt, htmem⟩ := hBitImp k hk le_rfl t.1 t.2.1 t.2.2 t.2.2.2
      have hΔt' : ResDeriv Δ (Δt ∪ Δ) Nt := by
        have h1 := hΔt.mono_union Δ
        rwa [Finset.union_eq_right.2 (hΔP.subset.trans hΔ.subset)] at h1
      refine ⟨Δt ∪ Δ, N + Nt - 1, hΔ.trans hΔt', ?_, fun u hu => ?_⟩
      · rw [Finset.card_insert_of_notMem htS, Nat.add_mul, one_mul]
        have h1 := hΔ.pos; have h2 := hΔt.pos; omega
      · rcases Finset.mem_insert.1 hu with rfl | huS
        · exact Finset.mem_union_left _ htmem
        · exact Finset.mem_union_right _ (hmem u huS)
  obtain ⟨ΔB, NB, hΔB, hNB, hBmem⟩ := hAllBits Finset.univ
  -- 5. Derive each hole clause `holeClauseOfLits L hL i j h hij` from `bphpClause k i j h hij`
  have hDeriveHole : ∀ (i j : Fin (2 ^ k + 1)) (h : Fin (2 ^ k)) (hij : i ≠ j),
      ∃ Δ N, ResDeriv ΔB Δ N ∧ N ≤ 2 * k + 2 ∧ holeClauseOfLits L hL i j h hij ∈ Δ := by
    intro i j h hij
    let Hcl := holeClauseOfLits L hL i j h hij
    let BaseMid : LitSet ℕ := Hcl.lits ∪ Finset.univ.image (bphpLit k j h)
    have hntMid : ¬ IsTautological BaseMid := by
      rintro ⟨l, h1, h2⟩
      simp only [BaseMid, Hcl, lits_holeClauseOfLits, L, litNeg_mk, Bool.not_true,
        Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_univ, true_and] at h1 h2
      rcases h1 with (rfl | rfl) | ⟨ℓ₁, h1⟩ <;> rcases h2 with (h2 | h2) | ⟨ℓ₂, h2⟩
      · simp at h2
      · simp at h2
      · have := treeVar_ge k i k h.1; have := bphpVar_lt k j ℓ₂
        have := congrArg Prod.fst h2; simp [bphpLit] at this; omega
      · simp at h2
      · simp at h2
      · have := treeVar_ge k j k h.1; have := bphpVar_lt k j ℓ₂
        have := congrArg Prod.fst h2; simp [bphpLit] at this; omega
      · have := treeVar_ge k i k h.1; have := bphpVar_lt k j ℓ₁
        have := congrArg Prod.fst h1; have := congrArg Prod.fst h2; simp [bphpLit] at *; omega
      · have := treeVar_ge k j k h.1; have := bphpVar_lt k j ℓ₁
        have := congrArg Prod.fst h1; have := congrArg Prod.fst h2; simp [bphpLit] at *; omega
      · have hv : bphpVar k j ℓ₁ = bphpVar k j ℓ₂ := by
          have a := congrArg Prod.fst h1; have b := congrArg Prod.fst h2
          simp only [bphpLit, litNeg_fst] at a b; exact a.trans b.symm
        have hℓ := (bphpVar_eq hv).2; subst hℓ
        rw [h1] at h2; exact litNeg_ne_self l h2.symm
    obtain ⟨Δ1, M1, R1, hΔ1, hM1, hR1mem, hR1sub⟩ :=
      resDeriv_strip_finset (Γ := ΔB) hntMid (bphpLit k i h) Finset.univ
        (fun ℓ _ => by
          simp only [BaseMid, Hcl, lits_holeClauseOfLits, L, bphpLit, litNeg_mk, Bool.not_true,
            Bool.not_not, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
            Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists]
          refine ⟨⟨⟨fun h' => ?_, fun h' => ?_⟩, fun ℓ' h' => ?_⟩,
            ⟨⟨fun h' => ?_, fun h' => ?_⟩, fun ℓ' h' => ?_⟩⟩
          · have := treeVar_ge k i k h.1; have := bphpVar_lt k i ℓ
            have := congrArg Prod.fst h'; omega
          · have := treeVar_ge k j k h.1; have := bphpVar_lt k i ℓ
            have := congrArg Prod.fst h'; omega
          · exact hij (bphpVar_eq (congrArg Prod.fst h')).1.symm
          · have := treeVar_ge k i k h.1; have := bphpVar_lt k i ℓ
            have := congrArg Prod.fst h'; omega
          · have := treeVar_ge k j k h.1; have := bphpVar_lt k i ℓ
            have := congrArg Prod.fst h'; omega
          · exact hij (bphpVar_eq (congrArg Prod.fst h')).1.symm)
        (fun ℓ₁ _ ℓ₂ _ hv => (bphpVar_eq hv).2)
        (fun ℓ _ => by
          refine ⟨bitImp i k h ℓ, hBmem (i, h, ℓ) (Finset.mem_univ _),
            by simp [bitImp, bphpLit], fun l hl => ?_⟩
          obtain ⟨hne, hl⟩ := Finset.mem_erase.1 hl
          simp only [bitImp, Clause.lits_pair, Finset.mem_insert, Finset.mem_singleton] at hl
          rcases hl with rfl | rfl
          · exact Finset.mem_union_left _ (by simp [Hcl, L])
          · exact absurd (by simp [bphpLit]) hne)
        (hΔB.subset (hΔP.subset (Finset.mem_union_left _ (bphpClause_mem_BPHP k i j h hij))))
        (by
          intro l hl
          rw [lits_bphpClause, Finset.mem_union] at hl
          rcases hl with h1 | h2
          · exact Finset.mem_union_right _ h1
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ h2))
    obtain ⟨Δ2, M2, R2, hΔ2, hM2, hR2mem, hR2sub⟩ :=
      resDeriv_strip_finset (Γ := Δ1) Hcl.nontaut (bphpLit k j h) Finset.univ
        (fun ℓ _ => by
          simp only [Hcl, lits_holeClauseOfLits, L, bphpLit, litNeg_mk, Bool.not_true,
            Bool.not_not, Finset.mem_insert, Finset.mem_singleton, not_or]
          refine ⟨⟨fun h' => ?_, fun h' => ?_⟩, ⟨fun h' => ?_, fun h' => ?_⟩⟩ <;>
          · have := treeVar_ge k i k h.1; have := treeVar_ge k j k h.1
            have := bphpVar_lt k j ℓ; have := congrArg Prod.fst h'; omega)
        (fun ℓ₁ _ ℓ₂ _ hv => (bphpVar_eq hv).2)
        (fun ℓ _ => by
          refine ⟨bitImp j k h ℓ, hΔ1.subset (hBmem (j, h, ℓ) (Finset.mem_univ _)),
            by simp [bitImp, bphpLit], fun l hl => ?_⟩
          obtain ⟨hne, hl⟩ := Finset.mem_erase.1 hl
          simp only [bitImp, Clause.lits_pair, Finset.mem_insert, Finset.mem_singleton] at hl
          rcases hl with rfl | rfl
          · simp [Hcl, L]
          · exact absurd (by simp [bphpLit]) hne)
        hR1mem hR1sub
    have hweak : ResStep Δ2 Hcl := resStep_iff.2 (Or.inr ⟨R2, hR2mem, isWeakening_iff.2 hR2sub⟩)
    refine ⟨insert Hcl Δ2, M1 + M2 - 1 + 1, (hΔ1.trans hΔ2).step hweak, ?_,
      Finset.mem_insert_self _ _⟩
    simp only [Finset.card_univ, Fintype.card_fin] at hM1 hM2
    have h1 := hΔ1.pos; have h2 := hΔ2.pos; omega
  have hAllHoles : ∀ S : Finset (Fin (2 ^ k + 1) × Fin (2 ^ k + 1) × Fin (2 ^ k)),
      ∃ Δ N, ResDeriv ΔB Δ N ∧ N ≤ S.card * (2 * k + 1) + 1 ∧
        ∀ t ∈ S, ∀ hij : t.1 ≠ t.2.1, holeClauseOfLits L hL t.1 t.2.1 t.2.2 hij ∈ Δ := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨ΔB, 1, .refl, by simp, fun _ h => absurd h (Finset.notMem_empty _)⟩
    | @insert t S htS ih =>
      obtain ⟨Δ, N, hΔ, hNle, hmem⟩ := ih
      by_cases hij : t.1 ≠ t.2.1
      · obtain ⟨Δt, Nt, hΔt, hNt, htmem⟩ := hDeriveHole t.1 t.2.1 t.2.2 hij
        have hΔt' : ResDeriv Δ (Δt ∪ Δ) Nt := by
          have h1 := hΔt.mono_union Δ
          rwa [Finset.union_eq_right.2 hΔ.subset] at h1
        refine ⟨Δt ∪ Δ, N + Nt - 1, hΔ.trans hΔt', ?_, fun u hu huij => ?_⟩
        · rw [Finset.card_insert_of_notMem htS, Nat.add_mul, one_mul]
          have h1 := hΔ.pos; have h2 := hΔt.pos; omega
        · rcases Finset.mem_insert.1 hu with rfl | huS
          · exact Finset.mem_union_left _ htmem
          · exact Finset.mem_union_right _ (hmem u huS huij)
      · refine ⟨Δ, N, hΔ, ?_, fun u hu huij => ?_⟩
        · rw [Finset.card_insert_of_notMem htS, Nat.add_mul, one_mul]; omega
        · rcases Finset.mem_insert.1 hu with rfl | huS
          · exact absurd huij hij
          · exact hmem u huS huij
  obtain ⟨ΔH, NH, hΔH, hNH, hHmem⟩ := hAllHoles Finset.univ
  have hPHPsub : phpOfLits L hL ⊆ ΔH := by
    intro C hC
    rcases mem_phpOfLits.1 hC with ⟨i, rfl⟩ | ⟨i, j, h, hij, rfl⟩
    · exact hΔH.subset (hΔB.subset (hPmem i (Finset.mem_univ i)))
    · exact hHmem (i, j, h) (Finset.mem_univ _) hij
  -- 6. Invoke Cook's `erProof_phpOfLits (2 ^ k)` above `Btop`!
  let Btop := (2 ^ k + 1) * k + (2 ^ k + 1) * 2 ^ (k + 1)
  obtain ⟨seqPHP, rPHP, hseqPHP, hPHPvars, hresPHP, hboundPHP⟩ :=
    erProof_phpOfLits (2 ^ k) (Nat.two_pow_pos k) Btop L hL (fun i h => treeVar_lt i le_rfl h.2)
  have hdisj : Disjoint (extVars seqPHP) Γ0.vars := by
    refine Finset.disjoint_left.2 fun v hv1 hv2 => ?_
    have hge := hPHPvars v hv1
    rcases treeSeqUpTo_vars_bound k hk k le_rfl hv2 with hlt | ⟨i', d', r', _, hd', hr', rfl⟩
    · omega
    · have := treeVar_lt i' hd' hr'; omega
  have hseqAll : IsExtensionSeq (BPHP k) (seqTree ++ seqPHP) :=
    hseqTree.append (isExtensionSeq_of_disjoint_vars hseqPHP hdisj)
  have hPrep : ResDeriv Γ0 ΔH (NP + NB - 1 + NH - 1) := (hΔP.trans hΔB).trans hΔH
  have hPrepExt : ResDeriv (BPHP k ∪ extCNF (seqTree ++ seqPHP)) (ΔH ∪ extCNF seqPHP)
      (NP + NB - 1 + NH - 1) := by
    rw [extCNF_append, ← Finset.union_assoc]
    exact hPrep.mono_union (extCNF seqPHP)
  obtain ⟨Θ, hΘ, hemptyΘ⟩ := resProof_iff.1 hresPHP
  have hΘExt : ResDeriv (ΔH ∪ extCNF seqPHP) (Θ ∪ (ΔH ∪ extCNF seqPHP)) rPHP := by
    have h1 := hΘ.mono_union (ΔH ∪ extCNF seqPHP)
    rwa [Finset.union_eq_right.2 (Finset.union_subset_union hPHPsub Finset.Subset.rfl)] at h1
  have hResTot : ResProof (BPHP k ∪ extCNF (seqTree ++ seqPHP))
      ((NP + NB - 1 + NH - 1) + rPHP - 1) :=
    resProof_iff.2 ⟨Θ ∪ (ΔH ∪ extCNF seqPHP), hPrepExt.trans hΘExt, Finset.mem_union_left _ hemptyΘ⟩
  refine (sizeER_le_of_erProof (erProof_iff.2 ⟨extCNF (seqTree ++ seqPHP), _,
    isExtension_iff.2 ⟨seqTree ++ seqPHP, hseqAll, rfl⟩, hResTot, rfl⟩)).trans ?_
  rw [Nat.cast_le]
  have hcard_ext : ∀ sl : List (ExtStep ℕ), (extCNF sl).card ≤ 3 * sl.length := by
    intro sl
    induction sl with
    | nil => simp
    | cons s rest ih =>
      rw [extCNF_cons, List.length_cons]
      have := s.card_clauses_le; have := Finset.card_union_le s.clauses (extCNF rest); omega
  have hcTree : (extCNF seqTree).card ≤ 3 * ((2 ^ k + 1) * 2 ^ (k + 1)) :=
    (hcard_ext seqTree).trans (Nat.mul_le_mul_left 3 (treeSeqUpTo_length k hk k le_rfl))
  rw [extCNF_append]
  have hcUnion := Finset.card_union_le (extCNF seqTree) (extCNF seqPHP)
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hNP hNB hNH
  set N := 2 ^ k
  have hN4 : 4 ≤ N := by
    change 2 ^ 2 ≤ 2 ^ k; exact Nat.pow_le_pow_right (by decide) hk
  have hkN : k ≤ N := Nat.le_of_lt Nat.lt_two_pow_self
  have h2N : 2 ^ (k + 1) = 2 * N := by rw [pow_succ]; ring
  rw [h2N] at hcTree
  have hN2 : 16 ≤ N ^ 2 := by nlinarith
  have hN4eq : N ^ 4 = N ^ 2 * N ^ 2 := by ring
  have h1 : 3 * ((N + 1) * (2 * N)) ≤ 2 * N ^ 4 := by rw [hN4eq]; nlinarith
  have h2 : (N + 1) * (3 * N) ≤ N ^ 4 := by rw [hN4eq]; nlinarith
  have h3 : (N + 1) * (N * k) * k ≤ 2 * N ^ 4 := by
    have hkN2 : k * k ≤ N ^ 2 := by nlinarith
    have hNk : (N + 1) * (N * k) * k = (N * (N + 1)) * (k * k) := by ring
    rw [hNk, hN4eq]; nlinarith
  have h4 : (N + 1) * ((N + 1) * N) * (2 * k + 1) ≤ 14 * N ^ 4 := by
    have hA : (N + 1) * (N + 1) ≤ 2 * N ^ 2 := by nlinarith
    have hB : N * (2 * k + 1) ≤ 3 * N ^ 2 := by nlinarith
    have hEq : (N + 1) * ((N + 1) * N) * (2 * k + 1) = ((N + 1) * (N + 1)) * (N * (2 * k + 1)) :=
      by ring
    rw [hEq, hN4eq]; nlinarith
  have hp1 := hΔP.pos; have hp2 := hΔB.pos; have hp3 := hΔH.pos; have hp4 := hΘ.pos
  omega

/-- **Buss–Thapen [2019, Theorem 4.4]**: For every `k ≥ 1`, `BPHP_{2^k}` admits an extended
resolution proof of polynomial size `≤ 40 * (2 ^ k) ^ 4 + 40`. -/
theorem sizeER_BPHP_le {k : ℕ} (hk : 1 ≤ k) :
    sizeER (BPHP k) ≤ (40 * (2 ^ k) ^ 4 + 40 : ℕ) := by
  rcases Nat.eq_or_lt_of_le hk with rfl | hlt
  · exact sizeER_BPHP_one_le.trans (by decide)
  · exact erProof_BPHP_ge_two hlt

end Papers.lipics_itcs_2023_101
