module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothée Goubault de Brugière, Simon
   Martiel, "Shallower CNOT circuits on realistic quantum hardware", arXiv:2303.07302,
   https://arxiv.org/abs/2303.07302. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_07302.Defs
public import Papers.arxiv_2303_07302.UPLDecomposition

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Papers.arxiv_2303_07302.SortingNetwork

/-!
# Kutin et al. LNN Algorithm (Theorem 1) and All-to-All `2n + 6` Synthesis

This module formalizes:

1. **Theorem 1** (`main.tex:200-345`, Kutin–Moulton–Smithline): every invertible `n × n` binary
   matrix is synthesized on the Linear Nearest Neighbour architecture `SimpleGraph.pathGraph n`
   in depth at most `5n` (`2n` for Step 1 using Invariant 1 and `3n` for Step 2 using Invariant 2).
2. **All-to-all synthesis** (`main.tex:1137`): by maintaining virtual qubit swaps on `⊤`, both
   Steps 1 and 2 execute in depth at most `n` each (`≤ 2n`), and the residual permutation matrix
   decomposes into two involutions executed in depth `≤ 3` each (`≤ 6`), giving depth `≤ 2n + 6`
   on `⊤ : SimpleGraph (Fin n)`.

## Main definitions

- `KutinInvariant1`, `KutinInvariant2`: the two sorting-network matrix invariants (Section 2.2).
- `swapCircuit`: three-CNOT SWAP circuit along a single edge.

## Main results

- `kutin_lnn_depth`: **Theorem 1** (`main.tex:338-340`), depth `≤ 5 * n` on `pathGraph n`.
- `allToAll_synthesis_depth`: depth `≤ 2 * n + 6` on `⊤ : SimpleGraph (Fin n)` (`main.tex:1137`).
- `solvesProblem3_top`: `SolvesProblem3 (⊤ : SimpleGraph (Fin p)) (2 * p + 6)`.
-/

public section

namespace Papers.arxiv_2303_07302

/-! ## Invariants 1 and 2 (Section 2.2) -/

/-- **Invariant 1 (`main.tex:230-232`)**: `ℓ` is a bijection on `Fin n`, `M j (ℓ i) = 0` for all
`i < j`, and `M i (ℓ i) = 1` for all `i`. -/
def KutinInvariant1 {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) (ℓ : Fin n → Fin n) : Prop :=
  Function.Bijective ℓ ∧
  (∀ i j : Fin n, i < j → M j (ℓ i) = 0) ∧
  (∀ i : Fin n, M i (ℓ i) = 1)

/-- **Invariant 2 (`main.tex:291-293`)**: `ℓ` is a bijection on `Fin n`, `M j (ℓ i) = 0` for
`i < j`, `M j (ℓ i) = 0` whenever `j < i` and `ℓ j < ℓ i`, and `M i (ℓ i) = 1`. -/
def KutinInvariant2 {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) (ℓ : Fin n → Fin n) : Prop :=
  Function.Bijective ℓ ∧
  (∀ i j : Fin n, i < j → M j (ℓ i) = 0) ∧
  (∀ i j : Fin n, j < i → ℓ j < ℓ i → M j (ℓ i) = 0) ∧
  (∀ i : Fin n, M i (ℓ i) = 1)

private theorem zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

private theorem zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem kutinInvariant1_init {n : ℕ} {U : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hU : IsUnitUpperTriangular U) (π : Equiv.Perm (Fin n)) :
    KutinInvariant1 (U * permMatrix π) π := by
  rw [isUnitUpperTriangular_iff] at hU
  refine ⟨π.bijective, fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · rw [mul_permMatrix_apply, Equiv.symm_apply_apply]
    exact hU.1 j i hij
  · rw [mul_permMatrix_apply, Equiv.symm_apply_apply]
    exact hU.2 i

private theorem isUnitUpperTriangular_of_kutinInvariant1_id {n : ℕ}
    {M : Matrix (Fin n) (Fin n) (ZMod 2)} {ℓ : Fin n → Fin n}
    (hInv : KutinInvariant1 M ℓ) (hid : ∀ i, ℓ i = i) :
    IsUnitUpperTriangular M := by
  rw [isUnitUpperTriangular_iff]
  refine ⟨fun i j hji ↦ ?_, fun i ↦ ?_⟩
  · simpa [hid j] using hInv.2.1 j i hji
  · simpa [hid i] using hInv.2.2 i

private theorem kutinInvariant2_init {n : ℕ} {W : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hW : IsUnitNWTriangular W) :
    KutinInvariant2 W Fin.rev := by
  rw [isUnitNWTriangular_iff] at hW
  refine ⟨Fin.revPerm.bijective, fun i j hij ↦ ?_, fun i j hji hlt ↦ ?_, fun i ↦ hW.2 i⟩
  · apply hW.1
    rw [Fin.val_rev]
    rw [Fin.lt_def] at hij
    have := i.isLt
    omega
  · exfalso
    rw [Fin.lt_def, Fin.val_rev, Fin.val_rev] at hlt
    rw [Fin.lt_def] at hji
    have := i.isLt
    have := j.isLt
    omega

private theorem eq_one_of_kutinInvariant2_id {n : ℕ}
    {M : Matrix (Fin n) (Fin n) (ZMod 2)} {ℓ : Fin n → Fin n}
    (hInv : KutinInvariant2 M ℓ) (hid : ∀ i, ℓ i = i) :
    M = 1 := by
  ext i j
  rw [Matrix.one_apply]
  rcases lt_trichotomy j i with hji | rfl | hij
  · simp only [ne_of_gt hji, ↓reduceIte]
    simpa [hid j] using hInv.2.1 j i hji
  · simp only [↓reduceIte]
    simpa [hid j] using hInv.2.2.2 j
  · simp only [ne_of_lt hij, ↓reduceIte]
    have hlt : ℓ i < ℓ j := by simpa [hid i, hid j] using hij
    simpa [hid j] using hInv.2.2.1 j i hij hlt

/-! ## Abstract Round Preservation for Invariants 1 and 2 -/

private theorem permStep_src {n r : ℕ} (ℓ : Fin n → Fin n) (a : Fin n) :
    ∃ a' : Fin n, permStep n r ℓ a = ℓ a' ∧
      (a' = a ∨
        ∃ (i : Fin n) (hi : i.val % 2 = r % 2 ∧ i.val + 1 < n),
          (a = i ∧ a' = ⟨i.val + 1, hi.2⟩) ∨ (a = ⟨i.val + 1, hi.2⟩ ∧ a' = i)) := by
  by_cases h1 : a.val % 2 = r % 2 ∧ a.val + 1 < n
  · rw [permStep_left ℓ a h1]
    rcases min_choice (ℓ a) (ℓ ⟨a.val + 1, h1.2⟩) with h | h
    · exact ⟨a, h, Or.inl rfl⟩
    · exact ⟨⟨a.val + 1, h1.2⟩, h, Or.inr ⟨a, h1, Or.inl ⟨rfl, rfl⟩⟩⟩
  · by_cases h2 : 0 < a.val ∧ (a.val - 1) % 2 = r % 2
    · let ap : Fin n := ⟨a.val - 1, by omega⟩
      have hap : ap.val % 2 = r % 2 ∧ ap.val + 1 < n := by dsimp [ap]; omega
      have haeq : (⟨ap.val + 1, hap.2⟩ : Fin n) = a := Fin.ext (by dsimp [ap]; omega)
      have hpr := permStep_right ℓ ap hap
      rw [haeq] at hpr
      rw [hpr]
      rcases max_choice (ℓ ap) (ℓ a) with h | h
      · exact ⟨ap, h, Or.inr ⟨ap, hap, Or.inr ⟨haeq.symm, rfl⟩⟩⟩
      · exact ⟨a, h, Or.inl rfl⟩
    · exact ⟨a, permStep_fixed ℓ a h1 h2, Or.inl rfl⟩

private theorem pair_sep {n r : ℕ} (a b : Fin n) (hab : a < b) :
    (∃ (i : Fin n) (hi : i.val % 2 = r % 2 ∧ i.val + 1 < n), a = i ∧ b = ⟨i.val + 1, hi.2⟩) ∨
    (∀ a' b' : Fin n,
      (a' = a ∨ ∃ (i : Fin n) (hi : i.val % 2 = r % 2 ∧ i.val + 1 < n),
        (a = i ∧ a' = ⟨i.val + 1, hi.2⟩) ∨ (a = ⟨i.val + 1, hi.2⟩ ∧ a' = i)) →
      (b' = b ∨ ∃ (j : Fin n) (hj : j.val % 2 = r % 2 ∧ j.val + 1 < n),
        (b = j ∧ b' = ⟨j.val + 1, hj.2⟩) ∨ (b = ⟨j.val + 1, hj.2⟩ ∧ b' = j)) →
      a' < b') := by
  by_cases hsame : ∃ (i : Fin n) (hi : i.val % 2 = r % 2 ∧ i.val + 1 < n),
      a = i ∧ b = ⟨i.val + 1, hi.2⟩
  · exact Or.inl hsame
  · right
    intro a' b' ha' hb'
    rw [Fin.lt_def] at hab ⊢
    by_contra hle
    push Not at hle
    rcases ha' with rfl | ⟨i, hi, ⟨hai, ha'i⟩ | ⟨hai, ha'i⟩⟩ <;>
    rcases hb' with rfl | ⟨j, hj, ⟨hbj, hb'j⟩ | ⟨hbj, hb'j⟩⟩
    · omega
    · simp only [hbj, hb'j] at hle hab; omega
    · simp only [hbj, hb'j] at hle hab
      have hjeq : a' = j := Fin.ext (by omega)
      exact hsame ⟨j, hj, hjeq, hbj⟩
    · simp only [hai, ha'i] at hle hab
      exact hsame ⟨i, hi, hai, Fin.ext (by dsimp; omega)⟩
    · simp only [hai, ha'i, hbj, hb'j] at hle hab
      exact hsame ⟨i, hi, hai, Fin.ext (by rw [hbj]; dsimp; omega)⟩
    · simp only [hai, ha'i, hbj, hb'j] at hle hab
      exact hsame ⟨i, hi, hai, Fin.ext (by rw [hbj]; dsimp; omega)⟩
    · simp only [hai, ha'i] at hle hab; omega
    · simp only [hai, ha'i, hbj, hb'j] at hle hab; omega
    · simp only [hai, ha'i, hbj, hb'j] at hle hab; omega

private theorem kutinInvariant1_round_of_action {n r : ℕ}
    {M M' : Matrix (Fin n) (Fin n) (ZMod 2)} {ℓ : Fin n → Fin n} (hInv : KutinInvariant1 M ℓ)
    (hzero_pair : ∀ i (hi : i.val % 2 = r % 2 ∧ i.val + 1 < n) (c : Fin n),
      M i c = 0 → M ⟨i.val + 1, hi.2⟩ c = 0 →
      M' i c = 0 ∧ M' ⟨i.val + 1, hi.2⟩ c = 0)
    (hswap_pair : ∀ i (hi : i.val % 2 = r % 2 ∧ i.val + 1 < n),
      ℓ ⟨i.val + 1, hi.2⟩ < ℓ i →
      M' i (ℓ ⟨i.val + 1, hi.2⟩) = 1 ∧
      M' ⟨i.val + 1, hi.2⟩ (ℓ i) = 1 ∧
      M' ⟨i.val + 1, hi.2⟩ (ℓ ⟨i.val + 1, hi.2⟩) = 0)
    (hkeep_pair : ∀ i (hi : i.val % 2 = r % 2 ∧ i.val + 1 < n),
      ¬(ℓ ⟨i.val + 1, hi.2⟩ < ℓ i) →
      ∀ c, M' i c = M i c ∧ M' ⟨i.val + 1, hi.2⟩ c = M ⟨i.val + 1, hi.2⟩ c)
    (hout : ∀ v c,
      ¬(v.val % 2 = r % 2 ∧ v.val + 1 < n) → ¬(0 < v.val ∧ (v.val - 1) % 2 = r % 2) →
      M' v c = M v c) :
    KutinInvariant1 M' (permStep n r ℓ) := by
  have hpair_vals : ∀ i (hi : i.val % 2 = r % 2 ∧ i.val + 1 < n),
      M' i (permStep n r ℓ i) = 1 ∧
      M' ⟨i.val + 1, hi.2⟩ (permStep n r ℓ ⟨i.val + 1, hi.2⟩) = 1 ∧
      M' ⟨i.val + 1, hi.2⟩ (permStep n r ℓ i) = 0 := by
    intro i hi
    have hlt : i < ⟨i.val + 1, hi.2⟩ := by rw [Fin.lt_def]; dsimp; omega
    rw [permStep_left ℓ i hi, permStep_right ℓ i hi]
    by_cases hswap : ℓ ⟨i.val + 1, hi.2⟩ < ℓ i
    · rw [min_eq_right (le_of_lt hswap), max_eq_left (le_of_lt hswap)]
      exact hswap_pair i hi hswap
    · rw [min_eq_left (le_of_not_gt hswap), max_eq_right (le_of_not_gt hswap)]
      refine ⟨?_, ?_, ?_⟩
      · rw [(hkeep_pair i hi hswap (ℓ i)).1]; exact hInv.2.2 i
      · rw [(hkeep_pair i hi hswap (ℓ ⟨i.val + 1, hi.2⟩)).2]; exact hInv.2.2 ⟨i.val + 1, hi.2⟩
      · rw [(hkeep_pair i hi hswap (ℓ i)).2]; exact hInv.2.1 i ⟨i.val + 1, hi.2⟩ hlt
  refine ⟨permStep_bijective hInv.1, ?_, ?_⟩
  · intro a b hab
    rcases pair_sep (r := r) a b hab with ⟨i, hi, hai, hbi⟩ | hsep
    · rw [hai, hbi]; exact (hpair_vals i hi).2.2
    · obtain ⟨a', ha'_eq, ha'_rel⟩ := permStep_src (r := r) ℓ a
      rw [ha'_eq]
      by_cases h1 : b.val % 2 = r % 2 ∧ b.val + 1 < n
      · have h0 := hInv.2.1 a' b (hsep a' b ha'_rel (Or.inl rfl))
        have h1' := hInv.2.1 a' ⟨b.val + 1, h1.2⟩
          (hsep a' ⟨b.val + 1, h1.2⟩ ha'_rel (Or.inr ⟨b, h1, Or.inl ⟨rfl, rfl⟩⟩))
        exact (hzero_pair b h1 (ℓ a') h0 h1').1
      · by_cases h2 : 0 < b.val ∧ (b.val - 1) % 2 = r % 2
        · let bp : Fin n := ⟨b.val - 1, by omega⟩
          have hbp : bp.val % 2 = r % 2 ∧ bp.val + 1 < n := by dsimp [bp]; omega
          have hbeq : (⟨bp.val + 1, hbp.2⟩ : Fin n) = b := Fin.ext (by dsimp [bp]; omega)
          have h0 := hInv.2.1 a' bp
            (hsep a' bp ha'_rel (Or.inr ⟨bp, hbp, Or.inr ⟨hbeq.symm, rfl⟩⟩))
          have h1' := hInv.2.1 a' b (hsep a' b ha'_rel (Or.inl rfl))
          have hres := (hzero_pair bp hbp (ℓ a') h0 (by rwa [hbeq])).2
          rwa [hbeq] at hres
        · rw [hout b (ℓ a') h1 h2]
          exact hInv.2.1 a' b (hsep a' b ha'_rel (Or.inl rfl))
  · intro a
    by_cases h1 : a.val % 2 = r % 2 ∧ a.val + 1 < n
    · exact (hpair_vals a h1).1
    · by_cases h2 : 0 < a.val ∧ (a.val - 1) % 2 = r % 2
      · let ap : Fin n := ⟨a.val - 1, by omega⟩
        have hap : ap.val % 2 = r % 2 ∧ ap.val + 1 < n := by dsimp [ap]; omega
        have haeq : (⟨ap.val + 1, hap.2⟩ : Fin n) = a := Fin.ext (by dsimp [ap]; omega)
        have hres := (hpair_vals ap hap).2.1
        rwa [haeq] at hres
      · rw [permStep_fixed ℓ a h1 h2, hout a (ℓ a) h1 h2]
        exact hInv.2.2 a

private theorem kutinInvariant2_round_of_action {n r : ℕ}
    {M M' : Matrix (Fin n) (Fin n) (ZMod 2)} {ℓ : Fin n → Fin n} (hInv : KutinInvariant2 M ℓ)
    (hswap_act : ∀ i (hi : i.val % 2 = r % 2 ∧ i.val + 1 < n),
      ℓ ⟨i.val + 1, hi.2⟩ < ℓ i →
      (∀ c, M' i c = M ⟨i.val + 1, hi.2⟩ c ∧
        (M' ⟨i.val + 1, hi.2⟩ c = M i c ∨
         M' ⟨i.val + 1, hi.2⟩ c = M i c + M ⟨i.val + 1, hi.2⟩ c ∨
         M' ⟨i.val + 1, hi.2⟩ c = M ⟨i.val + 1, hi.2⟩ c + M i c)) ∧
      M' ⟨i.val + 1, hi.2⟩ (ℓ ⟨i.val + 1, hi.2⟩) = 0)
    (hkeep_act : ∀ i (hi : i.val % 2 = r % 2 ∧ i.val + 1 < n),
      ¬(ℓ ⟨i.val + 1, hi.2⟩ < ℓ i) →
      ∀ c, M' i c = M i c ∧ M' ⟨i.val + 1, hi.2⟩ c = M ⟨i.val + 1, hi.2⟩ c)
    (hout : ∀ v c,
      ¬(v.val % 2 = r % 2 ∧ v.val + 1 < n) → ¬(0 < v.val ∧ (v.val - 1) % 2 = r % 2) →
      M' v c = M v c) :
    KutinInvariant2 M' (permStep n r ℓ) := by
  have hpair_own : ∀ i (hi : i.val % 2 = r % 2 ∧ i.val + 1 < n),
      M' i (permStep n r ℓ i) = 1 ∧
      M' ⟨i.val + 1, hi.2⟩ (permStep n r ℓ ⟨i.val + 1, hi.2⟩) = 1 ∧
      M' ⟨i.val + 1, hi.2⟩ (permStep n r ℓ i) = 0 ∧
      M' i (permStep n r ℓ ⟨i.val + 1, hi.2⟩) = 0 := by
    intro i hi
    have hlt : i < ⟨i.val + 1, hi.2⟩ := by rw [Fin.lt_def]; dsimp; omega
    have h00 : M i (ℓ i) = 1 := hInv.2.2.2 i
    have h10 : M ⟨i.val + 1, hi.2⟩ (ℓ i) = 0 := hInv.2.1 i ⟨i.val + 1, hi.2⟩ hlt
    have h11 : M ⟨i.val + 1, hi.2⟩ (ℓ ⟨i.val + 1, hi.2⟩) = 1 := hInv.2.2.2 ⟨i.val + 1, hi.2⟩
    rw [permStep_left ℓ i hi, permStep_right ℓ i hi]
    by_cases hswap : ℓ ⟨i.val + 1, hi.2⟩ < ℓ i
    · rw [min_eq_right (le_of_lt hswap), max_eq_left (le_of_lt hswap)]
      have hs := hswap_act i hi hswap
      refine ⟨?_, ?_, hs.2, ?_⟩
      · rw [(hs.1 (ℓ ⟨i.val + 1, hi.2⟩)).1, h11]
      · rcases (hs.1 (ℓ i)).2 with h | h | h <;> simp [h, h00, h10]
      · rw [(hs.1 (ℓ i)).1, h10]
    · have hlt_lbl : ℓ i < ℓ ⟨i.val + 1, hi.2⟩ := lt_of_le_of_ne (le_of_not_gt hswap)
        (fun heq ↦ by
          have hv := congrArg Fin.val (hInv.1.1 heq); dsimp at hv; omega)
      have h01 : M i (ℓ ⟨i.val + 1, hi.2⟩) = 0 := hInv.2.2.1 ⟨i.val + 1, hi.2⟩ i hlt hlt_lbl
      rw [min_eq_left (le_of_lt hlt_lbl), max_eq_right (le_of_lt hlt_lbl)]
      exact ⟨by rw [(hkeep_act i hi hswap (ℓ i)).1, h00],
             by rw [(hkeep_act i hi hswap (ℓ ⟨i.val + 1, hi.2⟩)).2, h11],
             by rw [(hkeep_act i hi hswap (ℓ i)).2, h10],
             by rw [(hkeep_act i hi hswap (ℓ ⟨i.val + 1, hi.2⟩)).1, h01]⟩
  have hzero_pair : ∀ i (hi : i.val % 2 = r % 2 ∧ i.val + 1 < n) (c : Fin n),
      M i c = 0 → M ⟨i.val + 1, hi.2⟩ c = 0 →
      M' i c = 0 ∧ M' ⟨i.val + 1, hi.2⟩ c = 0 := by
    intro i hi c h0 h1
    by_cases hswap : ℓ ⟨i.val + 1, hi.2⟩ < ℓ i
    · have hs := (hswap_act i hi hswap).1 c
      refine ⟨by rw [hs.1, h1], ?_⟩
      rcases hs.2 with h | h | h <;> simp [h, h0, h1]
    · have hk := hkeep_act i hi hswap c
      exact ⟨by rw [hk.1, h0], by rw [hk.2, h1]⟩
  refine ⟨permStep_bijective hInv.1, ?_, ?_, ?_⟩
  · intro a b hab
    rcases pair_sep (r := r) a b hab with ⟨i, hi, hai, hbi⟩ | hsep
    · rw [hai, hbi]; exact (hpair_own i hi).2.2.1
    · obtain ⟨a', ha'_eq, ha'_rel⟩ := permStep_src (r := r) ℓ a
      rw [ha'_eq]
      by_cases h1 : b.val % 2 = r % 2 ∧ b.val + 1 < n
      · have h0 := hInv.2.1 a' b (hsep a' b ha'_rel (Or.inl rfl))
        have h1' := hInv.2.1 a' ⟨b.val + 1, h1.2⟩
          (hsep a' ⟨b.val + 1, h1.2⟩ ha'_rel (Or.inr ⟨b, h1, Or.inl ⟨rfl, rfl⟩⟩))
        exact (hzero_pair b h1 (ℓ a') h0 h1').1
      · by_cases h2 : 0 < b.val ∧ (b.val - 1) % 2 = r % 2
        · let bp : Fin n := ⟨b.val - 1, by omega⟩
          have hbp : bp.val % 2 = r % 2 ∧ bp.val + 1 < n := by dsimp [bp]; omega
          have hbeq : (⟨bp.val + 1, hbp.2⟩ : Fin n) = b := Fin.ext (by dsimp [bp]; omega)
          have h0 := hInv.2.1 a' bp
            (hsep a' bp ha'_rel (Or.inr ⟨bp, hbp, Or.inr ⟨hbeq.symm, rfl⟩⟩))
          have h1' := hInv.2.1 a' b (hsep a' b ha'_rel (Or.inl rfl))
          have hres := (hzero_pair bp hbp (ℓ a') h0 (by rwa [hbeq])).2
          rwa [hbeq] at hres
        · rw [hout b (ℓ a') h1 h2]
          exact hInv.2.1 a' b (hsep a' b ha'_rel (Or.inl rfl))
  · intro a b hba hlt
    rcases pair_sep (r := r) b a hba with ⟨i, hi, hbi, hai⟩ | hsep
    · rw [hbi, hai]; exact (hpair_own i hi).2.2.2
    · obtain ⟨a', ha'_eq, ha'_rel⟩ := permStep_src (r := r) ℓ a
      rw [ha'_eq] at hlt ⊢
      by_cases h1 : b.val % 2 = r % 2 ∧ b.val + 1 < n
      · let bp1 : Fin n := ⟨b.val + 1, h1.2⟩
        have hlt_ba' := hsep b a' (Or.inl rfl) ha'_rel
        have hlt_bp1a' := hsep bp1 a' (Or.inr ⟨b, h1, Or.inl ⟨rfl, rfl⟩⟩) ha'_rel
        rw [permStep_left ℓ b h1] at hlt
        by_cases hswap : ℓ bp1 < ℓ b
        · rw [min_eq_right (le_of_lt hswap)] at hlt
          rw [((hswap_act b h1 hswap).1 (ℓ a')).1]
          exact hInv.2.2.1 a' bp1 hlt_bp1a' hlt
        · rw [min_eq_left (le_of_not_gt hswap)] at hlt
          rw [(hkeep_act b h1 hswap (ℓ a')).1]
          exact hInv.2.2.1 a' b hlt_ba' hlt
      · by_cases h2 : 0 < b.val ∧ (b.val - 1) % 2 = r % 2
        · let bp : Fin n := ⟨b.val - 1, by omega⟩
          have hbp : bp.val % 2 = r % 2 ∧ bp.val + 1 < n := by dsimp [bp]; omega
          have hbeq : (⟨bp.val + 1, hbp.2⟩ : Fin n) = b := Fin.ext (by dsimp [bp]; omega)
          have hpr := permStep_right ℓ bp hbp
          rw [hbeq] at hpr
          rw [hpr] at hlt
          have hz1 := hInv.2.2.1 a' bp
            (hsep bp a' (Or.inr ⟨bp, hbp, Or.inr ⟨hbeq.symm, rfl⟩⟩) ha'_rel)
            (lt_of_le_of_lt (le_max_left _ _) hlt)
          have hz2 := hInv.2.2.1 a' b (hsep b a' (Or.inl rfl) ha'_rel)
            (lt_of_le_of_lt (le_max_right _ _) hlt)
          have hres := (hzero_pair bp hbp (ℓ a') hz1 (by rwa [hbeq])).2
          rwa [hbeq] at hres
        · rw [permStep_fixed ℓ b h1 h2] at hlt
          rw [hout b (ℓ a') h1 h2]
          exact hInv.2.2.1 a' b (hsep b a' (Or.inl rfl) ha'_rel) hlt
  · intro a
    by_cases h1 : a.val % 2 = r % 2 ∧ a.val + 1 < n
    · exact (hpair_own a h1).1
    · by_cases h2 : 0 < a.val ∧ (a.val - 1) % 2 = r % 2
      · let ap : Fin n := ⟨a.val - 1, by omega⟩
        have hap : ap.val % 2 = r % 2 ∧ ap.val + 1 < n := by dsimp [ap]; omega
        have haeq : (⟨ap.val + 1, hap.2⟩ : Fin n) = a := Fin.ext (by dsimp [ap]; omega)
        have hres := (hpair_own ap hap).2.1
        rwa [haeq] at hres
      · rw [permStep_fixed ℓ a h1 h2, hout a (ℓ a) h1 h2]
        exact hInv.2.2.2 a

/-! ## Elementary 2-Qubit Boxes -/

private def cnot1 {V : Type*} {G : SimpleGraph V} {u v : V} (hadj : G.Adj u v) :
    CNOTCircuit G :=
  CNOTCircuit.singleGate ⟨u, v, hadj⟩

private theorem depth_cnot1 {V : Type*} {G : SimpleGraph V} {u v : V} (hadj : G.Adj u v) :
    (cnot1 hadj).depth = 1 :=
  CNOTCircuit.depth_singleGate _

private theorem support_cnot1 {V : Type*} {G : SimpleGraph V} {u v : V} (hadj : G.Adj u v) :
    (cnot1 hadj).support = {u, v} := by
  rw [cnot1, CNOTCircuit.support_singleGate, CNOTGate.support_eq]

private theorem cnot1_mul_apply {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {α : Type*} {u v : V} (hadj : G.Adj u v) (A : Matrix V α (ZMod 2)) (r : V) (c : α) :
    ((cnot1 hadj).toMatrix * A) r c = if r = v then A v c + A u c else A r c := by
  rw [cnot1, CNOTCircuit.toMatrix_singleGate, CNOTGate.toMatrix_mul_apply]

private def box2 {V : Type*} {G : SimpleGraph V} {u v : V} (hadj : G.Adj u v) :
    CNOTCircuit G :=
  (cnot1 (G.symm.symm _ _ hadj)).append (cnot1 hadj)

private theorem depth_box2 {V : Type*} {G : SimpleGraph V} {u v : V} (hadj : G.Adj u v) :
    (box2 hadj).depth = 2 := by
  simp [box2, CNOTCircuit.depth_append, depth_cnot1]

private theorem support_box2 {V : Type*} {G : SimpleGraph V} {u v : V} (hadj : G.Adj u v) :
    (box2 hadj).support = {u, v} := by
  rw [box2, CNOTCircuit.support_append, support_cnot1, support_cnot1]
  ext x; simp [or_comm]

private theorem box2_mul_apply_u {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {α : Type*} {u v : V} (hadj : G.Adj u v) (A : Matrix V α (ZMod 2)) (c : α) :
    ((box2 hadj).toMatrix * A) u c = A u c + A v c := by
  have hne : u ≠ v := G.ne_of_adj hadj
  rw [box2, CNOTCircuit.toMatrix_append, Matrix.mul_assoc, cnot1_mul_apply,
    ite_eq_right (fun h ↦ absurd h hne), cnot1_mul_apply]
  simp

private theorem box2_mul_apply_v {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {α : Type*} {u v : V} (hadj : G.Adj u v) (A : Matrix V α (ZMod 2)) (c : α) :
    ((box2 hadj).toMatrix * A) v c = A u c := by
  have hne : v ≠ u := (G.ne_of_adj hadj).symm
  rw [box2, CNOTCircuit.toMatrix_append, Matrix.mul_assoc, cnot1_mul_apply]
  simp only [↓reduceIte]
  rw [cnot1_mul_apply, ite_eq_right (fun h ↦ absurd h hne), cnot1_mul_apply]
  simp only [↓reduceIte]
  rw [add_comm (A u c) (A v c), ← add_assoc, zmod2_add_self, zero_add]

private def box2Rev {V : Type*} {G : SimpleGraph V} {u v : V} (hadj : G.Adj u v) :
    CNOTCircuit G :=
  (cnot1 hadj).append (cnot1 (G.symm.symm _ _ hadj))

private theorem depth_box2Rev {V : Type*} {G : SimpleGraph V} {u v : V} (hadj : G.Adj u v) :
    (box2Rev hadj).depth = 2 := by
  simp [box2Rev, CNOTCircuit.depth_append, depth_cnot1]

private theorem support_box2Rev {V : Type*} {G : SimpleGraph V} {u v : V} (hadj : G.Adj u v) :
    (box2Rev hadj).support = {u, v} := by
  rw [box2Rev, CNOTCircuit.support_append, support_cnot1, support_cnot1]
  ext x; simp [or_comm]

private theorem box2Rev_mul_apply_u {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {α : Type*} {u v : V} (hadj : G.Adj u v) (A : Matrix V α (ZMod 2)) (c : α) :
    ((box2Rev hadj).toMatrix * A) u c = A v c := by
  have hne : u ≠ v := G.ne_of_adj hadj
  rw [box2Rev, CNOTCircuit.toMatrix_append, Matrix.mul_assoc, cnot1_mul_apply]
  simp only [↓reduceIte]
  rw [cnot1_mul_apply, ite_eq_right (fun h ↦ absurd h hne), cnot1_mul_apply]
  simp only [↓reduceIte]
  rw [add_comm (A v c) (A u c), ← add_assoc, zmod2_add_self, zero_add]

private theorem box2Rev_mul_apply_v {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {α : Type*} {u v : V} (hadj : G.Adj u v) (A : Matrix V α (ZMod 2)) (c : α) :
    ((box2Rev hadj).toMatrix * A) v c = A v c + A u c := by
  have hne : v ≠ u := (G.ne_of_adj hadj).symm
  rw [box2Rev, CNOTCircuit.toMatrix_append, Matrix.mul_assoc, cnot1_mul_apply,
    ite_eq_right (fun h ↦ absurd h hne), cnot1_mul_apply]
  simp

/-- Three-CNOT SWAP box `E_{u,v} * E_{v,u} * E_{u,v}`: swaps rows `u` and `v` in depth `3`. -/
def swapCircuit {V : Type*} {G : SimpleGraph V} {u v : V} (hadj : G.Adj u v) :
    CNOTCircuit G :=
  (box2Rev hadj).append (cnot1 hadj)

theorem depth_swapCircuit {V : Type*} {G : SimpleGraph V} {u v : V} (hadj : G.Adj u v) :
    (swapCircuit hadj).depth = 3 := by
  simp [swapCircuit, CNOTCircuit.depth_append, depth_box2Rev, depth_cnot1]

theorem support_swapCircuit {V : Type*} {G : SimpleGraph V} {u v : V} (hadj : G.Adj u v) :
    (swapCircuit hadj).support = {u, v} := by
  rw [swapCircuit, CNOTCircuit.support_append, support_box2Rev, support_cnot1, Set.union_self]

theorem swapCircuit_mul_apply_u {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {α : Type*} {u v : V} (hadj : G.Adj u v) (A : Matrix V α (ZMod 2)) (c : α) :
    ((swapCircuit hadj).toMatrix * A) u c = A v c := by
  have hne : u ≠ v := G.ne_of_adj hadj
  rw [swapCircuit, CNOTCircuit.toMatrix_append, Matrix.mul_assoc, cnot1_mul_apply,
    ite_eq_right (fun h ↦ absurd h hne), box2Rev_mul_apply_u]

theorem swapCircuit_mul_apply_v {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {α : Type*} {u v : V} (hadj : G.Adj u v) (A : Matrix V α (ZMod 2)) (c : α) :
    ((swapCircuit hadj).toMatrix * A) v c = A u c := by
  rw [swapCircuit, CNOTCircuit.toMatrix_append, Matrix.mul_assoc, cnot1_mul_apply]
  simp only [↓reduceIte]
  rw [box2Rev_mul_apply_v, box2Rev_mul_apply_u]
  rw [add_comm (A v c) (A u c), add_assoc, zmod2_add_self, add_zero]

/-! ## Parallel Odd-Even Round Assembly -/

private def activeIndices (n r : ℕ) : List (Fin n) :=
  (List.finRange n).filter fun i ↦ decide (i.val % 2 = r % 2 ∧ i.val + 1 < n)

private theorem mem_activeIndices {n r : ℕ} {i : Fin n} :
    i ∈ activeIndices n r ↔ i.val % 2 = r % 2 ∧ i.val + 1 < n := by
  simp [activeIndices, List.mem_finRange]

private theorem nodup_activeIndices (n r : ℕ) : (activeIndices n r).Nodup :=
  (List.nodup_finRange n).filter _

private theorem pairwise_attach_ne {α : Type*} (l : List α) (h : l.Nodup) :
    l.attach.Pairwise (fun x y ↦ x.1 ≠ y.1) := by
  have h1 : (l.attach.map fun x ↦ x.1).Pairwise (· ≠ ·) := by
    have hmap : (l.attach.map fun x ↦ x.1) = l := by simp
    rw [hmap]
    exact List.nodup_iff_pairwise_ne.mp h
  exact List.pairwise_map.mp h1

private theorem activeIndices_pair_disjoint {n r : ℕ} {i j : Fin n}
    (hi : i ∈ activeIndices n r) (hj : j ∈ activeIndices n r) (hne : i ≠ j) :
    Disjoint ({i, ⟨i.val + 1, (mem_activeIndices.mp hi).2⟩} : Set (Fin n))
             ({j, ⟨j.val + 1, (mem_activeIndices.mp hj).2⟩} : Set (Fin n)) := by
  rw [mem_activeIndices] at hi hj
  rw [Set.disjoint_left]
  intro x hx1 hx2
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx1 hx2
  have hval_ne : i.val ≠ j.val := fun h ↦ hne (Fin.ext h)
  rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;>
    have hv := congrArg Fin.val h <;> (try dsimp at hv) <;> omega

private theorem buildRoundCircuit {n r d : ℕ} {G : SimpleGraph (Fin n)}
    (box : (i : Fin n) → (i.val % 2 = r % 2 ∧ i.val + 1 < n) → CNOTCircuit G)
    (hdepth : ∀ i hi, (box i hi).depth ≤ d)
    (hsupp : ∀ i hi, (box i hi).support ⊆ ({i, ⟨i.val + 1, hi.2⟩} : Set (Fin n))) :
    ∃ C : CNOTCircuit G, C.depth ≤ d ∧
      (∀ i (hi : i.val % 2 = r % 2 ∧ i.val + 1 < n) (A : Matrix (Fin n) (Fin n) (ZMod 2))
        (v c : Fin n),
        (v = i ∨ v = ⟨i.val + 1, hi.2⟩) →
        (C.toMatrix * A) v c = ((box i hi).toMatrix * A) v c) ∧
      (∀ (A : Matrix (Fin n) (Fin n) (ZMod 2)) (v c : Fin n),
        ¬(v.val % 2 = r % 2 ∧ v.val + 1 < n) → ¬(0 < v.val ∧ (v.val - 1) % 2 = r % 2) →
        (C.toMatrix * A) v c = A v c) := by
  let items := (activeIndices n r).attach
  let Cs : List (CNOTCircuit G) := items.map fun x ↦ box x.1 (mem_activeIndices.mp x.2)
  have hpd_items : items.Pairwise (fun x y ↦
      Disjoint (box x.1 (mem_activeIndices.mp x.2)).support
               (box y.1 (mem_activeIndices.mp y.2)).support) := by
    have hnodup : items.Pairwise (fun x y ↦ x.1 ≠ y.1) :=
      pairwise_attach_ne _ (nodup_activeIndices n r)
    refine hnodup.imp_of_mem fun {x y} _ _ hne ↦ ?_
    exact (activeIndices_pair_disjoint x.2 y.2 hne).mono (hsupp x.1 _) (hsupp y.1 _)
  have hpd : Cs.Pairwise (fun C₁ C₂ ↦ Disjoint C₁.support C₂.support) := by
    simpa [Cs, List.pairwise_map] using hpd_items
  refine ⟨CNOTCircuit.parallelList Cs hpd, ?_, ?_, ?_⟩
  · refine CNOTCircuit.depth_parallelList_le Cs hpd d fun C hC ↦ ?_
    simp only [Cs, List.mem_map] at hC
    rcases hC with ⟨x, _, rfl⟩
    exact hdepth x.1 _
  · intro i hi A v c hv
    have hi_mem : i ∈ activeIndices n r := mem_activeIndices.mpr hi
    have hC0 : box i hi ∈ Cs := by
      simp only [Cs, List.mem_map]; exact ⟨⟨i, hi_mem⟩, List.mem_attach _ _, rfl⟩
    refine CNOTCircuit.toMatrix_parallelList_mul_apply_of_mem Cs hpd A hC0 c ?_
    intro C hC hne hvC
    simp only [Cs, List.mem_map] at hC
    rcases hC with ⟨⟨j, hj⟩, _, rfl⟩
    have hij : i ≠ j := fun heq ↦ hne (by subst heq; rfl)
    have hv_in_i : v ∈ ({i, ⟨i.val + 1, hi.2⟩} : Set (Fin n)) := by
      simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hv
    exact Set.disjoint_left.mp (activeIndices_pair_disjoint hi_mem hj hij) hv_in_i (hsupp j _ hvC)
  · intro A v c h1 h2
    refine CNOTCircuit.toMatrix_parallelList_mul_apply_of_not_mem Cs hpd A c ?_
    intro C hC hvC
    simp only [Cs, List.mem_map] at hC
    rcases hC with ⟨⟨i, hi⟩, _, rfl⟩
    have hv_in := hsupp i _ hvC
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv_in
    have hi' := mem_activeIndices.mp hi
    rcases hv_in with rfl | rfl
    · exact h1 hi'
    · exact h2 (by dsimp; omega)

/-! ## Theorem 1: Kutin et al. LNN Algorithm (Depth `≤ 5n`) -/

private theorem pathGraph_adj_succ {n : ℕ} {i : Fin n} (h : i.val + 1 < n) :
    (SimpleGraph.pathGraph n).Adj i ⟨i.val + 1, h⟩ := by
  rw [SimpleGraph.pathGraph_adj]; exact Or.inl rfl

private theorem kutinStep1_round {n : ℕ} (r : ℕ) (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (ℓ : Fin n → Fin n) (hInv : KutinInvariant1 M ℓ) :
    ∃ C : CNOTCircuit (SimpleGraph.pathGraph n), C.depth ≤ 2 ∧
      KutinInvariant1 (C.toMatrix * M) (permStep n r ℓ) := by
  let box : (i : Fin n) → (i.val % 2 = r % 2 ∧ i.val + 1 < n) →
      CNOTCircuit (SimpleGraph.pathGraph n) := fun i hi ↦
    if ℓ ⟨i.val + 1, hi.2⟩ < ℓ i then
      if M i (ℓ ⟨i.val + 1, hi.2⟩) = 1 then cnot1 (pathGraph_adj_succ hi.2)
      else box2 (pathGraph_adj_succ hi.2)
    else CNOTCircuit.empty
  obtain ⟨C, hd, hpair, hout⟩ := buildRoundCircuit (d := 2) box
    (fun i hi ↦ by
      dsimp only [box]
      split_ifs <;> simp only [depth_cnot1, depth_box2, CNOTCircuit.depth_empty] <;> omega)
    (fun i hi ↦ by
      dsimp only [box]
      split_ifs <;> simp [support_cnot1, support_box2, CNOTCircuit.support_empty])
  refine ⟨C, hd, kutinInvariant1_round_of_action hInv ?_ ?_ ?_ (fun v c h1 h2 ↦ hout M v c h1 h2)⟩
  · intro i hi c h0 h1
    rw [hpair i hi M i c (Or.inl rfl), hpair i hi M ⟨i.val + 1, hi.2⟩ c (Or.inr rfl)]
    dsimp only [box]
    split_ifs
    · have hne : i ≠ ⟨i.val + 1, hi.2⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      simp [cnot1_mul_apply, hne, h0, h1]
    · simp [box2_mul_apply_u, box2_mul_apply_v, h0, h1]
    · simp [CNOTCircuit.toMatrix_empty, h0, h1]
  · intro i hi hswap
    have hne : i ≠ ⟨i.val + 1, hi.2⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    have hlt : i < ⟨i.val + 1, hi.2⟩ := by rw [Fin.lt_def]; dsimp; omega
    rw [hpair i hi M i (ℓ ⟨i.val + 1, hi.2⟩) (Or.inl rfl),
        hpair i hi M ⟨i.val + 1, hi.2⟩ (ℓ i) (Or.inr rfl),
        hpair i hi M ⟨i.val + 1, hi.2⟩ (ℓ ⟨i.val + 1, hi.2⟩) (Or.inr rfl)]
    rcases zmod2_eq_zero_or_one (M i (ℓ ⟨i.val + 1, hi.2⟩)) with h01 | h01
    · have hbox : box i hi = box2 (pathGraph_adj_succ hi.2) := by
        dsimp only [box]; simp [hswap, h01]
      rw [hbox, box2_mul_apply_u, box2_mul_apply_v, box2_mul_apply_v,
          h01, hInv.2.2 ⟨i.val + 1, hi.2⟩, hInv.2.2 i, zero_add]
      exact ⟨rfl, rfl, rfl⟩
    · have hbox : box i hi = cnot1 (pathGraph_adj_succ hi.2) := by
        dsimp only [box]; simp [hswap, h01]
      rw [hbox]
      refine ⟨?_, ?_, ?_⟩
      · rw [cnot1_mul_apply, ite_eq_right (fun h ↦ absurd h hne), h01]
      · rw [cnot1_mul_apply]; simp [hInv.2.1 i ⟨i.val + 1, hi.2⟩ hlt, hInv.2.2 i]
      · rw [cnot1_mul_apply]; simp [hInv.2.2 ⟨i.val + 1, hi.2⟩, h01, zmod2_add_self]
  · intro i hi hkeep c
    have hbox : box i hi = CNOTCircuit.empty := by dsimp only [box]; simp [hkeep]
    rw [hpair i hi M i c (Or.inl rfl), hpair i hi M ⟨i.val + 1, hi.2⟩ c (Or.inr rfl), hbox]
    simp [CNOTCircuit.toMatrix_empty]

private theorem kutinStep2_round {n : ℕ} (r : ℕ) (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (ℓ : Fin n → Fin n) (hInv : KutinInvariant2 M ℓ) :
    ∃ C : CNOTCircuit (SimpleGraph.pathGraph n), C.depth ≤ 3 ∧
      KutinInvariant2 (C.toMatrix * M) (permStep n r ℓ) := by
  let box : (i : Fin n) → (i.val % 2 = r % 2 ∧ i.val + 1 < n) →
      CNOTCircuit (SimpleGraph.pathGraph n) := fun i hi ↦
    if ℓ ⟨i.val + 1, hi.2⟩ < ℓ i then
      if M i (ℓ ⟨i.val + 1, hi.2⟩) = 1 then box2Rev (pathGraph_adj_succ hi.2)
      else swapCircuit (pathGraph_adj_succ hi.2)
    else CNOTCircuit.empty
  obtain ⟨C, hd, hpair, hout⟩ := buildRoundCircuit (d := 3) box
    (fun i hi ↦ by
      dsimp only [box]
      split_ifs <;> simp only [depth_box2Rev, depth_swapCircuit, CNOTCircuit.depth_empty] <;> omega)
    (fun i hi ↦ by
      dsimp only [box]
      split_ifs <;> simp [support_box2Rev, support_swapCircuit, CNOTCircuit.support_empty])
  refine ⟨C, hd, kutinInvariant2_round_of_action hInv ?_ ?_ (fun v c h1 h2 ↦ hout M v c h1 h2)⟩
  · intro i hi hswap
    let ip1 : Fin n := ⟨i.val + 1, hi.2⟩
    rcases zmod2_eq_zero_or_one (M i (ℓ ip1)) with h01 | h01
    · have hbox : box i hi = swapCircuit (pathGraph_adj_succ hi.2) := by
        dsimp only [box]; simp [ip1, hswap, h01]
      refine ⟨fun c ↦ ?_, ?_⟩
      · rw [hpair i hi M i c (Or.inl rfl), hpair i hi M ip1 c (Or.inr rfl), hbox]
        exact ⟨swapCircuit_mul_apply_u _ M c, Or.inl (swapCircuit_mul_apply_v _ M c)⟩
      · rw [hpair i hi M ip1 (ℓ ip1) (Or.inr rfl), hbox, swapCircuit_mul_apply_v, h01]
    · have hbox : box i hi = box2Rev (pathGraph_adj_succ hi.2) := by
        dsimp only [box]; simp [ip1, hswap, h01]
      refine ⟨fun c ↦ ?_, ?_⟩
      · rw [hpair i hi M i c (Or.inl rfl), hpair i hi M ip1 c (Or.inr rfl), hbox]
        exact ⟨box2Rev_mul_apply_u _ M c, Or.inr (Or.inr (box2Rev_mul_apply_v _ M c))⟩
      · rw [hpair i hi M ip1 (ℓ ip1) (Or.inr rfl), hbox, box2Rev_mul_apply_v,
            hInv.2.2.2 ip1, h01, zmod2_add_self]
  · intro i hi hkeep c
    have hbox : box i hi = CNOTCircuit.empty := by dsimp only [box]; simp [hkeep]
    rw [hpair i hi M i c (Or.inl rfl), hpair i hi M ⟨i.val + 1, hi.2⟩ c (Or.inr rfl), hbox]
    simp [CNOTCircuit.toMatrix_empty]

private theorem kutinStep1_steps {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (ℓ : Fin n → Fin n) (hInv : KutinInvariant1 M ℓ) :
    ∀ k : ℕ, ∃ C : CNOTCircuit (SimpleGraph.pathGraph n), C.depth ≤ 2 * k ∧
      KutinInvariant1 (C.toMatrix * M) (permSortSteps n ℓ k)
  | 0 => ⟨CNOTCircuit.empty, by simp [CNOTCircuit.depth_empty],
      by rw [CNOTCircuit.toMatrix_empty, one_mul, permSortSteps_zero]; exact hInv⟩
  | k + 1 => by
    obtain ⟨C₁, hd₁, hInv₁⟩ := kutinStep1_steps M ℓ hInv k
    obtain ⟨C₂, hd₂, hInv₂⟩ := kutinStep1_round k (C₁.toMatrix * M) (permSortSteps n ℓ k) hInv₁
    refine ⟨C₁.append C₂, by rw [CNOTCircuit.depth_append]; omega, ?_⟩
    rw [CNOTCircuit.toMatrix_append, Matrix.mul_assoc, permSortSteps_succ]
    exact hInv₂

private theorem kutinStep2_steps {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (ℓ : Fin n → Fin n) (hInv : KutinInvariant2 M ℓ) :
    ∀ k : ℕ, ∃ C : CNOTCircuit (SimpleGraph.pathGraph n), C.depth ≤ 3 * k ∧
      KutinInvariant2 (C.toMatrix * M) (permSortSteps n ℓ k)
  | 0 => ⟨CNOTCircuit.empty, by simp [CNOTCircuit.depth_empty],
      by rw [CNOTCircuit.toMatrix_empty, one_mul, permSortSteps_zero]; exact hInv⟩
  | k + 1 => by
    obtain ⟨C₁, hd₁, hInv₁⟩ := kutinStep2_steps M ℓ hInv k
    obtain ⟨C₂, hd₂, hInv₂⟩ := kutinStep2_round k (C₁.toMatrix * M) (permSortSteps n ℓ k) hInv₁
    refine ⟨C₁.append C₂, by rw [CNOTCircuit.depth_append]; omega, ?_⟩
    rw [CNOTCircuit.toMatrix_append, Matrix.mul_assoc, permSortSteps_succ]
    exact hInv₂

/-- **Theorem 1 (`main.tex:338-340`, Kutin–Moulton–Smithline)**:
every invertible `n × n` binary matrix can be synthesized on the Linear Nearest Neighbour
architecture `SimpleGraph.pathGraph n` in depth at most `5 * n`. -/
theorem kutin_lnn_depth {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2)) (hA : IsUnit A) :
    Synthesizes (SimpleGraph.pathGraph n) (5 * n) A := by
  rw [synthesizes_iff_reduce]
  obtain ⟨U, W, π, hU, hW, hA_eq⟩ := exists_upw_decomposition A hA
  obtain ⟨C₁, hd₁, hInv₁⟩ :=
    kutinStep1_steps (U * permMatrix π) π (kutinInvariant1_init hU π) n
  have hU' : IsUnitUpperTriangular (C₁.toMatrix * (U * permMatrix π)) :=
    isUnitUpperTriangular_of_kutinInvariant1_id hInv₁ (fun i ↦ by
      rw [← permSort_eq]; exact permSort_eq_id π.bijective i)
  have hNW : IsUnitNWTriangular (C₁.toMatrix * A) := by
    rw [hA_eq, ← Matrix.mul_assoc]
    exact isUnitNWTriangular_mul_left hU' hW
  obtain ⟨C₂, hd₂, hInv₂⟩ :=
    kutinStep2_steps (C₁.toMatrix * A) Fin.rev (kutinInvariant2_init hNW) n
  have hid : C₂.toMatrix * (C₁.toMatrix * A) = 1 :=
    eq_one_of_kutinInvariant2_id hInv₂ (fun i ↦ by
      rw [← permSort_eq]; exact permSort_eq_id Fin.revPerm.bijective i)
  refine ⟨C₁.append C₂, by rw [CNOTCircuit.depth_append]; omega, ?_⟩
  rw [CNOTCircuit.toMatrix_append, Matrix.mul_assoc, hid]

/-! ## All-to-All Synthesis in Depth `≤ 2n + 6` (`main.tex:1137`) -/

private theorem buildTopRoundLayer {n r : ℕ} (σ : Equiv.Perm (Fin n))
    (gateOf : (i : Fin n) → (i.val % 2 = r % 2 ∧ i.val + 1 < n) →
      Option (CNOTGate (⊤ : SimpleGraph (Fin n))))
    (hsupp : ∀ i hi g, gateOf i hi = some g →
      g.ctrl ∈ ({σ i, σ ⟨i.val + 1, hi.2⟩} : Set (Fin n)) ∧
      g.tgt ∈ ({σ i, σ ⟨i.val + 1, hi.2⟩} : Set (Fin n))) :
    ∃ L : CNOTLayer (⊤ : SimpleGraph (Fin n)),
      (∀ i (hi : i.val % 2 = r % 2 ∧ i.val + 1 < n) (g : CNOTGate (⊤ : SimpleGraph (Fin n))),
        gateOf i hi = some g → g ∈ L.gates) ∧
      (∀ i (hi : i.val % 2 = r % 2 ∧ i.val + 1 < n) (v : Fin n),
        (v = σ i ∨ v = σ ⟨i.val + 1, hi.2⟩) →
        (∀ g, gateOf i hi = some g → v ≠ g.tgt) →
        ∀ g' ∈ L.gates, v ≠ g'.tgt) ∧
      (∀ v : Fin n,
        ¬(v.val % 2 = r % 2 ∧ v.val + 1 < n) → ¬(0 < v.val ∧ (v.val - 1) % 2 = r % 2) →
        ∀ g' ∈ L.gates, σ v ≠ g'.tgt) := by
  let items := (activeIndices n r).attach
  let gs : List (CNOTGate (⊤ : SimpleGraph (Fin n))) :=
    items.filterMap fun x ↦ gateOf x.1 (mem_activeIndices.mp x.2)
  have hdisj_of_ne : ∀ {x y : {i : Fin n // i ∈ activeIndices n r}} {gx gy},
      x.1 ≠ y.1 →
      gateOf x.1 (mem_activeIndices.mp x.2) = some gx →
      gateOf y.1 (mem_activeIndices.mp y.2) = some gy →
      gx.Disjoint gy := by
    intro x y gx gy hne hgx hgy
    rw [CNOTGate.disjoint_iff_support, Set.disjoint_left]
    intro v hv1 hv2
    rw [CNOTGate.support_eq] at hv1 hv2
    have hpx := hsupp x.1 _ gx hgx
    have hpy := hsupp y.1 _ gy hgy
    have hvx : v ∈ ({σ x.1, σ ⟨x.1.val + 1, (mem_activeIndices.mp x.2).2⟩} : Set (Fin n)) := by
      rcases hv1 with rfl | rfl
      · exact hpx.1
      · exact hpx.2
    have hvy : v ∈ ({σ y.1, σ ⟨y.1.val + 1, (mem_activeIndices.mp y.2).2⟩} : Set (Fin n)) := by
      rcases hv2 with rfl | rfl
      · exact hpy.1
      · exact hpy.2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hvx hvy
    have hpre_x :
        σ.symm v ∈ ({x.1, ⟨x.1.val + 1, (mem_activeIndices.mp x.2).2⟩} : Set (Fin n)) := by
      rcases hvx with h | h <;> simp [h]
    have hpre_y :
        σ.symm v ∈ ({y.1, ⟨y.1.val + 1, (mem_activeIndices.mp y.2).2⟩} : Set (Fin n)) := by
      rcases hvy with h | h <;> simp [h]
    exact Set.disjoint_left.mp (activeIndices_pair_disjoint x.2 y.2 hne) hpre_x hpre_y
  have hpd_aux : ∀ (xs : List {i : Fin n // i ∈ activeIndices n r}),
      xs.Pairwise (fun x y ↦ x.1 ≠ y.1) →
      (xs.filterMap fun x ↦ gateOf x.1 (mem_activeIndices.mp x.2)).Pairwise CNOTGate.Disjoint := by
    intro xs hnodup
    induction hnodup with
    | nil => exact List.Pairwise.nil
    | @cons x tl hhead _ ih =>
      simp only [List.filterMap_cons]
      cases hgx : gateOf x.1 (mem_activeIndices.mp x.2) with
      | none => exact ih
      | some gx =>
        rw [List.pairwise_cons]
        refine ⟨fun gy hgy ↦ ?_, ih⟩
        rw [List.mem_filterMap] at hgy
        rcases hgy with ⟨y, hy, hgy⟩
        exact hdisj_of_ne (hhead y hy) hgx hgy
  have hpd : gs.Pairwise CNOTGate.Disjoint :=
    hpd_aux items (pairwise_attach_ne _ (nodup_activeIndices n r))
  refine ⟨⟨gs, hpd⟩, ?_, ?_, ?_⟩
  · intro i hi g hg
    dsimp only [gs]
    rw [List.mem_filterMap]
    exact ⟨⟨i, mem_activeIndices.mpr hi⟩, List.mem_attach _ _, hg⟩
  · intro i hi v hv hnot g' hg' heq
    dsimp only [gs] at hg'
    rw [List.mem_filterMap] at hg'
    rcases hg' with ⟨⟨j, hj⟩, _, hgj⟩
    by_cases hij : i = j
    · subst hij; exact hnot g' hgj heq
    · have hpy := hsupp j _ g' hgj
      have hv_in_i : σ.symm v ∈ ({i, ⟨i.val + 1, hi.2⟩} : Set (Fin n)) := by
        rcases hv with rfl | rfl <;> simp
      have hv_in_j : σ.symm v ∈ ({j, ⟨j.val + 1, (mem_activeIndices.mp hj).2⟩} : Set (Fin n)) := by
        have hvj := heq ▸ hpy.2
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hvj
        rcases hvj with h | h <;> simp [h]
      exact Set.disjoint_left.mp
        (activeIndices_pair_disjoint (mem_activeIndices.mpr hi) hj hij) hv_in_i hv_in_j
  · intro v h1 h2 g' hg' heq
    dsimp only [gs] at hg'
    rw [List.mem_filterMap] at hg'
    rcases hg' with ⟨⟨j, hj⟩, _, hgj⟩
    have hpy := hsupp j _ g' hgj
    have hvj := heq ▸ hpy.2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hvj
    have hj' := mem_activeIndices.mp hj
    rcases hvj with h | h
    · exact h1 ((σ.injective h) ▸ hj')
    · have hv := congrArg Fin.val (σ.injective h)
      dsimp at hv
      exact h2 (by omega)

private def pairSwapInvolution (n r : ℕ)
    (pred : (i : Fin n) → (i.val % 2 = r % 2 ∧ i.val + 1 < n) → Bool) :
    Equiv.Perm (Fin n) :=
  let f : Fin n → Fin n := fun i ↦
    have hi_lt : i.val < n := i.isLt
    if h1 : i.val % 2 = r % 2 ∧ i.val + 1 < n then
      if pred i h1 then ⟨i.val + 1, h1.2⟩ else i
    else if h2 : 0 < i.val ∧ (i.val - 1) % 2 = r % 2 then
      if pred ⟨i.val - 1, by omega⟩ ⟨by dsimp; exact h2.2, by dsimp; omega⟩ then
        ⟨i.val - 1, by omega⟩
      else i
    else i
  have hinv : Function.Involutive f := by
    intro i
    by_cases h1 : i.val % 2 = r % 2 ∧ i.val + 1 < n
    · by_cases hp : pred i h1 = true
      · have hfi : f i = ⟨i.val + 1, h1.2⟩ := by simp [f, h1, hp]
        have h1' : ¬((⟨i.val + 1, h1.2⟩ : Fin n).val % 2 = r % 2 ∧
            (⟨i.val + 1, h1.2⟩ : Fin n).val + 1 < n) := by dsimp; omega
        have h2' : 0 < (⟨i.val + 1, h1.2⟩ : Fin n).val ∧
            ((⟨i.val + 1, h1.2⟩ : Fin n).val - 1) % 2 = r % 2 := by dsimp; omega
        have heq : (⟨(⟨i.val + 1, h1.2⟩ : Fin n).val - 1, by dsimp; omega⟩ : Fin n) = i :=
          Fin.ext (by dsimp)
        rw [hfi]
        dsimp only [f]
        rw [dite_eq_right (fun hc ↦ absurd hc h1'), dite_eq_left h2']
        simp [hp]
      · have hfi : f i = i := by simp [f, h1, hp]
        rw [hfi, hfi]
    · by_cases h2 : 0 < i.val ∧ (i.val - 1) % 2 = r % 2
      · let ip : Fin n := ⟨i.val - 1, by omega⟩
        have hip : ip.val % 2 = r % 2 ∧ ip.val + 1 < n := by
          dsimp [ip]; have := i.isLt; omega
        by_cases hp : pred ip hip = true
        · have hfi : f i = ip := by simp [f, h1, h2, ip, hp]
          have heq : (⟨ip.val + 1, hip.2⟩ : Fin n) = i := Fin.ext (by dsimp [ip]; omega)
          rw [hfi]
          dsimp only [f]
          rw [dite_eq_left hip]
          simp [hp, heq]
        · have hfi : f i = i := by simp [f, h1, h2, ip, hp]
          rw [hfi, hfi]
      · have hfi : f i = i := by simp [f, h1, h2]
        rw [hfi, hfi]
  hinv.toPerm f

private theorem pairSwapInvolution_left {n r : ℕ}
    (pred : (i : Fin n) → (i.val % 2 = r % 2 ∧ i.val + 1 < n) → Bool)
    (i : Fin n) (hi : i.val % 2 = r % 2 ∧ i.val + 1 < n) :
    pairSwapInvolution n r pred i = if pred i hi then ⟨i.val + 1, hi.2⟩ else i := by
  dsimp only [pairSwapInvolution, Function.Involutive.coe_toPerm]
  exact dite_eq_left hi

private theorem pairSwapInvolution_right {n r : ℕ}
    (pred : (i : Fin n) → (i.val % 2 = r % 2 ∧ i.val + 1 < n) → Bool)
    (i : Fin n) (hi : i.val % 2 = r % 2 ∧ i.val + 1 < n) :
    pairSwapInvolution n r pred ⟨i.val + 1, hi.2⟩ = if pred i hi then i else ⟨i.val + 1, hi.2⟩ := by
  have h1 : ¬((⟨i.val + 1, hi.2⟩ : Fin n).val % 2 = r % 2 ∧
      (⟨i.val + 1, hi.2⟩ : Fin n).val + 1 < n) := by dsimp; omega
  have h2 : 0 < (⟨i.val + 1, hi.2⟩ : Fin n).val ∧
      ((⟨i.val + 1, hi.2⟩ : Fin n).val - 1) % 2 = r % 2 := by dsimp; omega
  change (if h1' : _ then _ else if h2' : _ then _ else _) = _
  rw [dite_eq_right (fun hc ↦ absurd hc h1), dite_eq_left h2]
  rfl

private theorem pairSwapInvolution_fixed {n r : ℕ}
    (pred : (i : Fin n) → (i.val % 2 = r % 2 ∧ i.val + 1 < n) → Bool)
    (v : Fin n) (h1 : ¬(v.val % 2 = r % 2 ∧ v.val + 1 < n))
    (h2 : ¬(0 < v.val ∧ (v.val - 1) % 2 = r % 2)) :
    pairSwapInvolution n r pred v = v := by
  change (if h1' : _ then _ else if h2' : _ then _ else _) = v
  rw [dite_eq_right (fun hc ↦ absurd hc h1), dite_eq_right (fun hc ↦ absurd hc h2)]

private theorem allToAllStep1_round {n : ℕ} (r : ℕ) (A : Matrix (Fin n) (Fin n) (ZMod 2))
    (σ : Equiv.Perm (Fin n)) (ℓ : Fin n → Fin n)
    (hInv : KutinInvariant1 (permMatrix σ * A) ℓ) :
    ∃ (L : CNOTLayer (⊤ : SimpleGraph (Fin n))) (σ' : Equiv.Perm (Fin n)),
      KutinInvariant1 (permMatrix σ' * (L.toMatrix * A)) (permStep n r ℓ) := by
  let M := permMatrix σ * A
  let gateOf : (i : Fin n) → (i.val % 2 = r % 2 ∧ i.val + 1 < n) →
      Option (CNOTGate (⊤ : SimpleGraph (Fin n))) := fun i hi ↦
    if ℓ ⟨i.val + 1, hi.2⟩ < ℓ i ∧ M i (ℓ ⟨i.val + 1, hi.2⟩) = 1 then
      some ⟨σ i, σ ⟨i.val + 1, hi.2⟩, fun heq ↦ by
        have hv := congrArg Fin.val (σ.injective heq); dsimp at hv; omega⟩
    else none
  obtain ⟨L, hL_mem, hL_pair, hL_out⟩ := buildTopRoundLayer σ gateOf fun i hi g hg ↦ by
    dsimp only [gateOf] at hg
    split_ifs at hg
    injection hg with hg; subst hg; simp
  let pred : (i : Fin n) → (i.val % 2 = r % 2 ∧ i.val + 1 < n) → Bool := fun i hi ↦
    decide (ℓ ⟨i.val + 1, hi.2⟩ < ℓ i ∧ M i (ℓ ⟨i.val + 1, hi.2⟩) ≠ 1)
  let τ : Equiv.Perm (Fin n) := pairSwapInvolution n r pred
  let σ' : Equiv.Perm (Fin n) := σ * τ
  let M' := permMatrix σ' * (L.toMatrix * A)
  have hpair : ∀ i (hi : i.val % 2 = r % 2 ∧ i.val + 1 < n) (c : Fin n),
      if ℓ ⟨i.val + 1, hi.2⟩ < ℓ i then
        if M i (ℓ ⟨i.val + 1, hi.2⟩) = 1 then
          M' i c = M i c ∧ M' ⟨i.val + 1, hi.2⟩ c = M ⟨i.val + 1, hi.2⟩ c + M i c
        else
          M' i c = M ⟨i.val + 1, hi.2⟩ c ∧ M' ⟨i.val + 1, hi.2⟩ c = M i c
      else M' i c = M i c ∧ M' ⟨i.val + 1, hi.2⟩ c = M ⟨i.val + 1, hi.2⟩ c := by
    intro i hi c
    let ip1 : Fin n := ⟨i.val + 1, hi.2⟩
    have hne : σ i ≠ σ ip1 := fun heq ↦ by
      have hv := congrArg Fin.val (σ.injective heq); dsimp [ip1] at hv; omega
    split_ifs with hswap h1
    · have hp : pred i hi = false := by simp [pred, hswap, h1]
      have hτi : τ i = i := by dsimp only [τ]; rw [pairSwapInvolution_left pred i hi, hp]; rfl
      have hτip1 : τ ip1 = ip1 := by
        dsimp only [τ, ip1]; rw [pairSwapInvolution_right pred i hi, hp]; rfl
      have hg_eq : gateOf i hi = some ⟨σ i, σ ip1, hne⟩ := by simp [gateOf, ip1, hswap, h1]
      refine ⟨?_, ?_⟩
      · rw [show M' i c = (L.toMatrix * A) (σ (τ i)) c by simp [M', σ', permMatrix_mul_apply],
            show M i c = A (σ i) c by simp [M, permMatrix_mul_apply], hτi]
        exact CNOTLayer.toMatrix_mul_apply_of_not_tgt L A (σ i) c
          (hL_pair i hi (σ i) (Or.inl rfl) fun g hg ↦ by
            rw [hg_eq] at hg; injection hg with hg; subst hg; exact hne)
      · have hmem := CNOTLayer.toMatrix_mul_apply_of_mem L A (hL_mem i hi _ hg_eq) c
        dsimp at hmem
        rw [show M' ip1 c = (L.toMatrix * A) (σ (τ ip1)) c by simp [M', σ', permMatrix_mul_apply],
            hτip1, hmem]
        simp [M, ip1, permMatrix_mul_apply]
    · have hp : pred i hi = true := by simp [pred, hswap, h1]
      have hτi : τ i = ip1 := by
        dsimp only [τ, ip1]; rw [pairSwapInvolution_left pred i hi, hp]; rfl
      have hτip1 : τ ip1 = i := by
        dsimp only [τ, ip1]; rw [pairSwapInvolution_right pred i hi, hp]; rfl
      have hg_eq : gateOf i hi = none := by simp [gateOf, hswap, h1]
      refine ⟨?_, ?_⟩
      · rw [show M' i c = (L.toMatrix * A) (σ (τ i)) c by simp [M', σ', permMatrix_mul_apply],
            show M ip1 c = A (σ ip1) c by simp [M, permMatrix_mul_apply], hτi]
        exact CNOTLayer.toMatrix_mul_apply_of_not_tgt L A (σ ip1) c
          (hL_pair i hi (σ ip1) (Or.inr rfl) fun g hg ↦ by rw [hg_eq] at hg; cases hg)
      · rw [show M' ip1 c = (L.toMatrix * A) (σ (τ ip1)) c by simp [M', σ', permMatrix_mul_apply],
            show M i c = A (σ i) c by simp [M, permMatrix_mul_apply], hτip1]
        exact CNOTLayer.toMatrix_mul_apply_of_not_tgt L A (σ i) c
          (hL_pair i hi (σ i) (Or.inl rfl) fun g hg ↦ by rw [hg_eq] at hg; cases hg)
    · have hp : pred i hi = false := by simp [pred, hswap]
      have hτi : τ i = i := by dsimp only [τ]; rw [pairSwapInvolution_left pred i hi, hp]; rfl
      have hτip1 : τ ip1 = ip1 := by
        dsimp only [τ, ip1]; rw [pairSwapInvolution_right pred i hi, hp]; rfl
      have hg_eq : gateOf i hi = none := by simp [gateOf, hswap]
      refine ⟨?_, ?_⟩
      · rw [show M' i c = (L.toMatrix * A) (σ (τ i)) c by simp [M', σ', permMatrix_mul_apply],
            show M i c = A (σ i) c by simp [M, permMatrix_mul_apply], hτi]
        exact CNOTLayer.toMatrix_mul_apply_of_not_tgt L A (σ i) c
          (hL_pair i hi (σ i) (Or.inl rfl) fun g hg ↦ by rw [hg_eq] at hg; cases hg)
      · rw [show M' ip1 c = (L.toMatrix * A) (σ (τ ip1)) c by simp [M', σ', permMatrix_mul_apply],
            show M ip1 c = A (σ ip1) c by simp [M, permMatrix_mul_apply], hτip1]
        exact CNOTLayer.toMatrix_mul_apply_of_not_tgt L A (σ ip1) c
          (hL_pair i hi (σ ip1) (Or.inr rfl) fun g hg ↦ by rw [hg_eq] at hg; cases hg)
  refine ⟨L, σ', kutinInvariant1_round_of_action (M := M) (M' := M') hInv ?_ ?_ ?_ ?_⟩
  · intro i hi c h0 h1
    have hp := hpair i hi c
    split_ifs at hp <;> simp [hp, h0, h1]
  · intro i hi hswap
    have hInvM : KutinInvariant1 M ℓ := hInv
    have hlt : i < ⟨i.val + 1, hi.2⟩ := by rw [Fin.lt_def]; dsimp; omega
    have hp1 := hpair i hi (ℓ ⟨i.val + 1, hi.2⟩)
    have hp2 := hpair i hi (ℓ i)
    rcases zmod2_eq_zero_or_one (M i (ℓ ⟨i.val + 1, hi.2⟩)) with h01 | h01
    · have hne1 : M i (ℓ ⟨i.val + 1, hi.2⟩) ≠ 1 := by rw [h01]; decide
      rw [ite_eq_left hswap, ite_eq_right (fun h ↦ absurd h hne1)] at hp1 hp2
      exact ⟨by rw [hp1.1, hInvM.2.2 ⟨i.val + 1, hi.2⟩],
             by rw [hp2.2, hInvM.2.2 i], by rw [hp1.2, h01]⟩
    · rw [ite_eq_left hswap, ite_eq_left h01] at hp1 hp2
      exact ⟨by rw [hp1.1, h01],
             by rw [hp2.2, hInvM.2.1 i ⟨i.val + 1, hi.2⟩ hlt, hInvM.2.2 i, zero_add],
             by rw [hp1.2, hInvM.2.2 ⟨i.val + 1, hi.2⟩, h01, zmod2_add_self]⟩
  · intro i hi hkeep c
    have hp := hpair i hi c
    simpa [hkeep] using hp
  · intro v c h1 h2
    rw [show M' v c = (L.toMatrix * A) (σ (τ v)) c by simp [M', σ', permMatrix_mul_apply],
        show M v c = A (σ v) c by simp [M, permMatrix_mul_apply],
        pairSwapInvolution_fixed pred v h1 h2]
    exact CNOTLayer.toMatrix_mul_apply_of_not_tgt L A (σ v) c (hL_out v h1 h2)

private theorem allToAllStep2_round {n : ℕ} (r : ℕ) (A : Matrix (Fin n) (Fin n) (ZMod 2))
    (σ : Equiv.Perm (Fin n)) (ℓ : Fin n → Fin n)
    (hInv : KutinInvariant2 (permMatrix σ * A) ℓ) :
    ∃ (L : CNOTLayer (⊤ : SimpleGraph (Fin n))) (σ' : Equiv.Perm (Fin n)),
      KutinInvariant2 (permMatrix σ' * (L.toMatrix * A)) (permStep n r ℓ) := by
  let M := permMatrix σ * A
  let gateOf : (i : Fin n) → (i.val % 2 = r % 2 ∧ i.val + 1 < n) →
      Option (CNOTGate (⊤ : SimpleGraph (Fin n))) := fun i hi ↦
    if ℓ ⟨i.val + 1, hi.2⟩ < ℓ i ∧ M i (ℓ ⟨i.val + 1, hi.2⟩) = 1 then
      some ⟨σ ⟨i.val + 1, hi.2⟩, σ i, fun heq ↦ by
        have hv := congrArg Fin.val (σ.injective heq); dsimp at hv; omega⟩
    else none
  obtain ⟨L, hL_mem, hL_pair, hL_out⟩ := buildTopRoundLayer σ gateOf fun i hi g hg ↦ by
    dsimp only [gateOf] at hg
    split_ifs at hg
    injection hg with hg; subst hg; simp
  let pred : (i : Fin n) → (i.val % 2 = r % 2 ∧ i.val + 1 < n) → Bool := fun i hi ↦
    decide (ℓ ⟨i.val + 1, hi.2⟩ < ℓ i)
  let τ : Equiv.Perm (Fin n) := pairSwapInvolution n r pred
  let σ' : Equiv.Perm (Fin n) := σ * τ
  let M' := permMatrix σ' * (L.toMatrix * A)
  have hpair : ∀ i (hi : i.val % 2 = r % 2 ∧ i.val + 1 < n) (c : Fin n),
      if ℓ ⟨i.val + 1, hi.2⟩ < ℓ i then
        M' i c = M ⟨i.val + 1, hi.2⟩ c ∧
        (if M i (ℓ ⟨i.val + 1, hi.2⟩) = 1 then
          M' ⟨i.val + 1, hi.2⟩ c = M i c + M ⟨i.val + 1, hi.2⟩ c
        else M' ⟨i.val + 1, hi.2⟩ c = M i c)
      else M' i c = M i c ∧ M' ⟨i.val + 1, hi.2⟩ c = M ⟨i.val + 1, hi.2⟩ c := by
    intro i hi c
    let ip1 : Fin n := ⟨i.val + 1, hi.2⟩
    have hne : σ ip1 ≠ σ i := fun heq ↦ by
      have hv := congrArg Fin.val (σ.injective heq); dsimp [ip1] at hv; omega
    split_ifs with hswap h1
    · have hp : pred i hi = true := by simp [pred, hswap]
      have hτi : τ i = ip1 := by
        dsimp only [τ, ip1]; rw [pairSwapInvolution_left pred i hi, hp]; rfl
      have hτip1 : τ ip1 = i := by
        dsimp only [τ, ip1]; rw [pairSwapInvolution_right pred i hi, hp]; rfl
      have hg_eq : gateOf i hi = some ⟨σ ip1, σ i, hne⟩ := by simp [gateOf, ip1, hswap, h1]
      refine ⟨?_, ?_⟩
      · rw [show M' i c = (L.toMatrix * A) (σ (τ i)) c by simp [M', σ', permMatrix_mul_apply],
            show M ip1 c = A (σ ip1) c by simp [M, permMatrix_mul_apply], hτi]
        exact CNOTLayer.toMatrix_mul_apply_of_not_tgt L A (σ ip1) c
          (hL_pair i hi (σ ip1) (Or.inr rfl) fun g hg ↦ by
            rw [hg_eq] at hg; injection hg with hg; subst hg; exact hne)
      · have hmem := CNOTLayer.toMatrix_mul_apply_of_mem L A (hL_mem i hi _ hg_eq) c
        dsimp at hmem
        rw [show M' ip1 c = (L.toMatrix * A) (σ (τ ip1)) c by simp [M', σ', permMatrix_mul_apply],
            hτip1, hmem]
        simp [M, ip1, permMatrix_mul_apply]
    · have hp : pred i hi = true := by simp [pred, hswap]
      have hτi : τ i = ip1 := by
        dsimp only [τ, ip1]; rw [pairSwapInvolution_left pred i hi, hp]; rfl
      have hτip1 : τ ip1 = i := by
        dsimp only [τ, ip1]; rw [pairSwapInvolution_right pred i hi, hp]; rfl
      have hg_eq : gateOf i hi = none := by simp [gateOf, hswap, h1]
      refine ⟨?_, ?_⟩
      · rw [show M' i c = (L.toMatrix * A) (σ (τ i)) c by simp [M', σ', permMatrix_mul_apply],
            show M ip1 c = A (σ ip1) c by simp [M, permMatrix_mul_apply], hτi]
        exact CNOTLayer.toMatrix_mul_apply_of_not_tgt L A (σ ip1) c
          (hL_pair i hi (σ ip1) (Or.inr rfl) fun g hg ↦ by rw [hg_eq] at hg; cases hg)
      · rw [show M' ip1 c = (L.toMatrix * A) (σ (τ ip1)) c by simp [M', σ', permMatrix_mul_apply],
            show M i c = A (σ i) c by simp [M, permMatrix_mul_apply], hτip1]
        exact CNOTLayer.toMatrix_mul_apply_of_not_tgt L A (σ i) c
          (hL_pair i hi (σ i) (Or.inl rfl) fun g hg ↦ by rw [hg_eq] at hg; cases hg)
    · have hp : pred i hi = false := by simp [pred, hswap]
      have hτi : τ i = i := by dsimp only [τ]; rw [pairSwapInvolution_left pred i hi, hp]; rfl
      have hτip1 : τ ip1 = ip1 := by
        dsimp only [τ, ip1]; rw [pairSwapInvolution_right pred i hi, hp]; rfl
      have hg_eq : gateOf i hi = none := by simp [gateOf, hswap]
      refine ⟨?_, ?_⟩
      · rw [show M' i c = (L.toMatrix * A) (σ (τ i)) c by simp [M', σ', permMatrix_mul_apply],
            show M i c = A (σ i) c by simp [M, permMatrix_mul_apply], hτi]
        exact CNOTLayer.toMatrix_mul_apply_of_not_tgt L A (σ i) c
          (hL_pair i hi (σ i) (Or.inl rfl) fun g hg ↦ by rw [hg_eq] at hg; cases hg)
      · rw [show M' ip1 c = (L.toMatrix * A) (σ (τ ip1)) c by simp [M', σ', permMatrix_mul_apply],
            show M ip1 c = A (σ ip1) c by simp [M, permMatrix_mul_apply], hτip1]
        exact CNOTLayer.toMatrix_mul_apply_of_not_tgt L A (σ ip1) c
          (hL_pair i hi (σ ip1) (Or.inr rfl) fun g hg ↦ by rw [hg_eq] at hg; cases hg)
  refine ⟨L, σ', kutinInvariant2_round_of_action (M := M) (M' := M') hInv ?_ ?_ ?_⟩
  · intro i hi hswap
    refine ⟨fun c ↦ ?_, ?_⟩
    · have hp := hpair i hi c
      rw [ite_eq_left hswap] at hp
      refine ⟨hp.1, ?_⟩
      split_ifs at hp with h1
      · exact Or.inr (Or.inl hp.2)
      · exact Or.inl hp.2
    · have hp := hpair i hi (ℓ ⟨i.val + 1, hi.2⟩)
      rw [ite_eq_left hswap] at hp
      rcases zmod2_eq_zero_or_one (M i (ℓ ⟨i.val + 1, hi.2⟩)) with h01 | h01
      · have hne1 : M i (ℓ ⟨i.val + 1, hi.2⟩) ≠ 1 := by rw [h01]; decide
        have hp2 := hp.2
        rw [ite_eq_right (fun h ↦ absurd h hne1)] at hp2
        rw [hp2, h01]
      · have hInvM : KutinInvariant2 M ℓ := hInv
        have hp2 := hp.2
        rw [ite_eq_left h01] at hp2
        rw [hp2, h01, hInvM.2.2.2 ⟨i.val + 1, hi.2⟩, zmod2_add_self]
  · intro i hi hkeep c
    have hp := hpair i hi c
    simpa [hkeep] using hp
  · intro v c h1 h2
    rw [show M' v c = (L.toMatrix * A) (σ (τ v)) c by simp [M', σ', permMatrix_mul_apply],
        show M v c = A (σ v) c by simp [M, permMatrix_mul_apply],
        pairSwapInvolution_fixed pred v h1 h2]
    exact CNOTLayer.toMatrix_mul_apply_of_not_tgt L A (σ v) c (hL_out v h1 h2)

private theorem allToAllStep1_steps {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2))
    (σ : Equiv.Perm (Fin n)) (ℓ : Fin n → Fin n)
    (hInv : KutinInvariant1 (permMatrix σ * A) ℓ) :
    ∀ k : ℕ, ∃ (C : CNOTCircuit (⊤ : SimpleGraph (Fin n))) (σ' : Equiv.Perm (Fin n)),
      C.depth ≤ k ∧ KutinInvariant1 (permMatrix σ' * (C.toMatrix * A)) (permSortSteps n ℓ k)
  | 0 => ⟨CNOTCircuit.empty, σ, by simp [CNOTCircuit.depth_empty],
      by rw [CNOTCircuit.toMatrix_empty, one_mul, permSortSteps_zero]; exact hInv⟩
  | k + 1 => by
    obtain ⟨C₁, σ₁, hd₁, hInv₁⟩ := allToAllStep1_steps A σ ℓ hInv k
    obtain ⟨L₂, σ₂, hInv₂⟩ :=
      allToAllStep1_round k (C₁.toMatrix * A) σ₁ (permSortSteps n ℓ k) hInv₁
    refine ⟨C₁.append (CNOTCircuit.singleLayer L₂), σ₂, ?_, ?_⟩
    · rw [CNOTCircuit.depth_append, CNOTCircuit.depth_singleLayer]; omega
    · rw [CNOTCircuit.toMatrix_append, CNOTCircuit.toMatrix_singleLayer, Matrix.mul_assoc,
          permSortSteps_succ]
      exact hInv₂

private theorem allToAllStep2_steps {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2))
    (σ : Equiv.Perm (Fin n)) (ℓ : Fin n → Fin n)
    (hInv : KutinInvariant2 (permMatrix σ * A) ℓ) :
    ∀ k : ℕ, ∃ (C : CNOTCircuit (⊤ : SimpleGraph (Fin n))) (σ' : Equiv.Perm (Fin n)),
      C.depth ≤ k ∧ KutinInvariant2 (permMatrix σ' * (C.toMatrix * A)) (permSortSteps n ℓ k)
  | 0 => ⟨CNOTCircuit.empty, σ, by simp [CNOTCircuit.depth_empty],
      by rw [CNOTCircuit.toMatrix_empty, one_mul, permSortSteps_zero]; exact hInv⟩
  | k + 1 => by
    obtain ⟨C₁, σ₁, hd₁, hInv₁⟩ := allToAllStep2_steps A σ ℓ hInv k
    obtain ⟨L₂, σ₂, hInv₂⟩ :=
      allToAllStep2_round k (C₁.toMatrix * A) σ₁ (permSortSteps n ℓ k) hInv₁
    refine ⟨C₁.append (CNOTCircuit.singleLayer L₂), σ₂, ?_, ?_⟩
    · rw [CNOTCircuit.depth_append, CNOTCircuit.depth_singleLayer]; omega
    · rw [CNOTCircuit.toMatrix_append, CNOTCircuit.toMatrix_singleLayer, Matrix.mul_assoc,
          permSortSteps_succ]
      exact hInv₂

/-! ### Decomposition of Any Permutation into Two Involutions (Depth `≤ 6`) -/

private theorem exists_pow_apply_eq {n : ℕ} (τ : Equiv.Perm (Fin n)) (x : Fin n) :
    ∃ k : ℕ, 0 < k ∧ (τ ^ k) x = x := by
  have hnotinj : ¬Function.Injective (fun k : Fin (n + 1) ↦ (τ ^ k.val) x) := by
    intro hinj
    have := Fintype.card_le_of_injective _ hinj
    simp at this
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  rcases hnotinj with ⟨a, b, heq, hne⟩
  wlog hlt : a.val < b.val generalizing a b
  · exact this b a heq.symm hne.symm (lt_of_le_of_ne (not_lt.mp hlt)
      (fun h ↦ hne (Fin.ext h.symm)))
  refine ⟨b.val - a.val, by omega, ?_⟩
  have hsplit : b.val = a.val + (b.val - a.val) := by omega
  rw [hsplit, pow_add, Equiv.Perm.mul_apply] at heq
  exact (τ ^ a.val).injective heq.symm

private theorem exists_involution_mul_involution_aux {n : ℕ} :
    ∀ (m : ℕ) (τ : Equiv.Perm (Fin n)),
      (Finset.univ.filter fun x : Fin n ↦ τ x ≠ x).card ≤ m →
      ∃ α β : Equiv.Perm (Fin n),
        Function.Involutive α ∧ Function.Involutive β ∧ τ = β * α ∧
        (∀ x : Fin n, τ x = x → α x = x ∧ β x = x)
  | 0, τ, hcard => by
    have hfix : ∀ x : Fin n, τ x = x := by
      intro x; by_contra hne
      have hpos : 0 < (Finset.univ.filter fun y : Fin n ↦ τ y ≠ y).card :=
        Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
      omega
    have hτ1 : τ = 1 := Equiv.ext hfix
    exact ⟨1, 1, fun _ ↦ rfl, fun _ ↦ rfl, by rw [hτ1]; simp, fun _ _ ↦ ⟨rfl, rfl⟩⟩
  | m + 1, τ, hcard => by
    by_cases hall : ∀ x : Fin n, τ x = x
    · have hτ1 : τ = 1 := Equiv.ext hall
      exact ⟨1, 1, fun _ ↦ rfl, fun _ ↦ rfl, by rw [hτ1]; simp, fun _ _ ↦ ⟨rfl, rfl⟩⟩
    · push Not at hall
      rcases hall with ⟨x₀, hx₀⟩
      classical
      let k := Nat.find (exists_pow_apply_eq τ x₀)
      have hk_spec : 0 < k ∧ (τ ^ k) x₀ = x₀ := Nat.find_spec (exists_pow_apply_eq τ x₀)
      have hk_min : ∀ j, 0 < j → j < k → (τ ^ j) x₀ ≠ x₀ := fun j hj1 hj2 heq ↦
        Nat.find_min (exists_pow_apply_eq τ x₀) hj2 ⟨hj1, heq⟩
      let orb : Fin k → Fin n := fun j ↦ (τ ^ j.val) x₀
      have horb_inj : Function.Injective orb := by
        have hle_eq : ∀ a b : Fin k, a.val ≤ b.val → orb a = orb b → a = b := by
          intro a b hlt hab
          rcases eq_or_lt_of_le hlt with heq | hlt'
          · exact Fin.ext heq
          · exfalso
            have hsplit : b.val = a.val + (b.val - a.val) := by omega
            have hpow : (τ ^ a.val) ((τ ^ (b.val - a.val)) x₀) = (τ ^ a.val) x₀ := by
              rw [← Equiv.Perm.mul_apply, ← pow_add, ← hsplit]; exact hab.symm
            exact hk_min (b.val - a.val) (by omega) (by have := b.isLt; omega)
              ((τ ^ a.val).injective hpow)
        intro a b hab
        rcases le_total a.val b.val with h | h
        · exact hle_eq a b h hab
        · exact (hle_eq b a h hab.symm).symm
      have horb_step : ∀ j : Fin k, τ (orb j) = orb ⟨(j.val + 1) % k, Nat.mod_lt _ hk_spec.1⟩ := by
        intro j
        by_cases hlast : j.val + 1 = k
        · have hmod : (j.val + 1) % k = 0 := by rw [hlast, Nat.mod_self]
          simp only [orb, hmod, pow_zero, Equiv.Perm.one_apply]
          rw [← Equiv.Perm.mul_apply, ← pow_succ', hlast, hk_spec.2]
        · have hmod : (j.val + 1) % k = j.val + 1 := Nat.mod_eq_of_lt (by have := j.isLt; omega)
          simp only [orb, hmod, pow_succ', Equiv.Perm.mul_apply]
      have horb_closed : ∀ x : Fin n, (x ∈ Set.range orb) ↔ (τ x ∈ Set.range orb) := by
        intro x
        constructor
        · rintro ⟨j, rfl⟩
          exact ⟨⟨(j.val + 1) % k, Nat.mod_lt _ hk_spec.1⟩, (horb_step j).symm⟩
        · rintro ⟨j, hj⟩
          let jprev : Fin k := ⟨(j.val + k - 1) % k, Nat.mod_lt _ hk_spec.1⟩
          have hstep := horb_step jprev
          have hmod : ((j.val + k - 1) % k + 1) % k = j.val := by
            have hk_pos := hk_spec.1
            have hj_lt := j.isLt
            by_cases hj0 : j.val = 0
            · have hm1 : (k - 1) % k = k - 1 := Nat.mod_eq_of_lt (by omega)
              rw [hj0, zero_add, hm1, show k - 1 + 1 = k by omega, Nat.mod_self]
            · have hsub : j.val + k - 1 = k + (j.val - 1) := by omega
              have hm1 : (j.val - 1) % k = j.val - 1 := Nat.mod_eq_of_lt (by omega)
              rw [hsub, Nat.add_mod_left, hm1, show j.val - 1 + 1 = j.val by omega,
                Nat.mod_eq_of_lt hj_lt]
          have hjpeq : (⟨(jprev.val + 1) % k, Nat.mod_lt _ hk_spec.1⟩ : Fin k) = j :=
            Fin.ext hmod
          rw [hjpeq] at hstep
          exact ⟨jprev, τ.injective (hstep.trans hj)⟩
      let fA : Fin k → Fin k := fun j ↦ ⟨k - 1 - j.val, by omega⟩
      let fB : Fin k → Fin k := fun j ↦ ⟨(k - j.val) % k, Nat.mod_lt _ hk_spec.1⟩
      have hfA_inv : Function.Involutive fA := fun j ↦
        Fin.ext (by dsimp [fA]; have := j.isLt; omega)
      have hfB_inv : Function.Involutive fB := by
        intro j; apply Fin.ext; dsimp [fB]
        have hk_pos := hk_spec.1
        have hj_lt := j.isLt
        by_cases hj0 : j.val = 0
        · simp [hj0]
        · have hm1 : (k - j.val) % k = k - j.val := Nat.mod_eq_of_lt (by omega)
          rw [hm1, show k - (k - j.val) = j.val by omega, Nat.mod_eq_of_lt hj_lt]
      have hfBA : ∀ j : Fin k, fB (fA j) = ⟨(j.val + 1) % k, Nat.mod_lt _ hk_spec.1⟩ := by
        intro j; apply Fin.ext; dsimp [fA, fB]; have := j.isLt
        rw [show k - (k - 1 - j.val) = j.val + 1 by omega]
      let gA : Fin n → Fin n := fun x ↦
        if h : x ∈ Set.range orb then orb (fA (Classical.choose h)) else x
      let gB : Fin n → Fin n := fun x ↦
        if h : x ∈ Set.range orb then orb (fB (Classical.choose h)) else x
      have hgA_orb : ∀ j : Fin k, gA (orb j) = orb (fA j) := fun j ↦ by
        have hmem : orb j ∈ Set.range orb := ⟨j, rfl⟩
        dsimp only [gA]; rw [dite_eq_left hmem, horb_inj (Classical.choose_spec hmem)]
      have hgB_orb : ∀ j : Fin k, gB (orb j) = orb (fB j) := fun j ↦ by
        have hmem : orb j ∈ Set.range orb := ⟨j, rfl⟩
        dsimp only [gB]; rw [dite_eq_left hmem, horb_inj (Classical.choose_spec hmem)]
      have hgA_out : ∀ x : Fin n, x ∉ Set.range orb → gA x = x := fun x hx ↦ by
        dsimp only [gA]; exact dite_eq_right (fun hc ↦ absurd hc hx)
      have hgB_out : ∀ x : Fin n, x ∉ Set.range orb → gB x = x := fun x hx ↦ by
        dsimp only [gB]; exact dite_eq_right (fun hc ↦ absurd hc hx)
      have hgA_inv : Function.Involutive gA := fun x ↦ by
        by_cases h : x ∈ Set.range orb
        · rcases h with ⟨j, rfl⟩; rw [hgA_orb, hgA_orb, hfA_inv]
        · rw [hgA_out x h, hgA_out x h]
      have hgB_inv : Function.Involutive gB := fun x ↦ by
        by_cases h : x ∈ Set.range orb
        · rcases h with ⟨j, rfl⟩; rw [hgB_orb, hgB_orb, hfB_inv]
        · rw [hgB_out x h, hgB_out x h]
      let α₁ : Equiv.Perm (Fin n) := hgA_inv.toPerm gA
      let β₁ : Equiv.Perm (Fin n) := hgB_inv.toPerm gB
      let c : Equiv.Perm (Fin n) := β₁ * α₁
      have hc_orb : ∀ j : Fin k, c (orb j) = τ (orb j) := fun j ↦ by
        change gB (gA (orb j)) = τ (orb j); rw [hgA_orb, hgB_orb, hfBA, horb_step]
      have hc_out : ∀ x : Fin n, x ∉ Set.range orb → c x = x := fun x hx ↦ by
        change gB (gA x) = x; rw [hgA_out x hx, hgB_out x hx]
      let τ' : Equiv.Perm (Fin n) := c.symm * τ
      have hτ'_orb : ∀ x ∈ Set.range orb, τ' x = x := by
        rintro x ⟨j, rfl⟩; change c.symm (τ (orb j)) = orb j
        rw [← hc_orb j, Equiv.symm_apply_apply]
      have hτ'_out : ∀ x ∉ Set.range orb, τ' x = τ x := fun x hx ↦ by
        have hτx : τ x ∉ Set.range orb := fun h ↦ hx ((horb_closed x).mpr h)
        exact (Equiv.symm_apply_eq c).mpr (hc_out (τ x) hτx).symm
      have hsub : (Finset.univ.filter fun x : Fin n ↦ τ' x ≠ x) ⊂
          (Finset.univ.filter fun x : Fin n ↦ τ x ≠ x) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun x hx ↦ ?_, fun heq ↦ ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          by_cases hmem : x ∈ Set.range orb
          · exact absurd (hτ'_orb x hmem) hx
          · rwa [hτ'_out x hmem] at hx
        · have hx0_mem : x₀ ∈ Finset.univ.filter fun x : Fin n ↦ τ x ≠ x :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₀⟩
          rw [← heq, Finset.mem_filter] at hx0_mem
          exact hx0_mem.2 (hτ'_orb x₀ ⟨⟨0, hk_spec.1⟩, by simp [orb]⟩)
      obtain ⟨α₂, β₂, hα₂_inv, hβ₂_inv, hτ'_eq, hfix₂⟩ :=
        exists_involution_mul_involution_aux m τ' (by have := Finset.card_lt_card hsub; omega)
      have hα₁_out : ∀ x ∉ Set.range orb, α₁ x = x := fun x hx ↦ hgA_out x hx
      have hβ₁_out : ∀ x ∉ Set.range orb, β₁ x = x := fun x hx ↦ hgB_out x hx
      have hα₂_orb : ∀ x ∈ Set.range orb, α₂ x = x := fun x hx ↦ (hfix₂ x (hτ'_orb x hx)).1
      have hβ₂_orb : ∀ x ∈ Set.range orb, β₂ x = x := fun x hx ↦ (hfix₂ x (hτ'_orb x hx)).2
      have hα₁_mem : ∀ x ∈ Set.range orb, α₁ x ∈ Set.range orb := by
        rintro x ⟨j, rfl⟩; exact ⟨fA j, (hgA_orb j).symm⟩
      have hβ₁_mem : ∀ x ∈ Set.range orb, β₁ x ∈ Set.range orb := by
        rintro x ⟨j, rfl⟩; exact ⟨fB j, (hgB_orb j).symm⟩
      have hα₂_out : ∀ x ∉ Set.range orb, α₂ x ∉ Set.range orb := fun x hx hmem ↦ by
        have := hα₂_orb (α₂ x) hmem; rw [hα₂_inv x] at this; exact hx (this ▸ hmem)
      have hβ₂_out : ∀ x ∉ Set.range orb, β₂ x ∉ Set.range orb := fun x hx hmem ↦ by
        have := hβ₂_orb (β₂ x) hmem; rw [hβ₂_inv x] at this; exact hx (this ▸ hmem)
      refine ⟨α₁ * α₂, β₁ * β₂, ?_, ?_, ?_, ?_⟩
      · intro x; change α₁ (α₂ (α₁ (α₂ x))) = x
        by_cases hx : x ∈ Set.range orb
        · rw [hα₂_orb x hx, hα₂_orb (α₁ x) (hα₁_mem x hx)]; exact hgA_inv x
        · rw [hα₁_out (α₂ x) (hα₂_out x hx), hα₂_inv x, hα₁_out x hx]
      · intro x; change β₁ (β₂ (β₁ (β₂ x))) = x
        by_cases hx : x ∈ Set.range orb
        · rw [hβ₂_orb x hx, hβ₂_orb (β₁ x) (hβ₁_mem x hx)]; exact hgB_inv x
        · rw [hβ₁_out (β₂ x) (hβ₂_out x hx), hβ₂_inv x, hβ₁_out x hx]
      · apply Equiv.ext
        intro x
        by_cases hx : x ∈ Set.range orb
        · rcases hx with ⟨j, rfl⟩
          change τ (orb j) = β₁ (β₂ (α₁ (α₂ (orb j))))
          rw [hα₂_orb _ ⟨j, rfl⟩, hβ₂_orb _ (hα₁_mem _ ⟨j, rfl⟩)]
          exact (hc_orb j).symm
        · change τ x = β₁ (β₂ (α₁ (α₂ x)))
          rw [hα₁_out (α₂ x) (hα₂_out x hx), hβ₁_out (β₂ (α₂ x)) (hβ₂_out _ (hα₂_out x hx))]
          have h1 : (β₂ * α₂) x = τ' x := congrArg (fun f : Equiv.Perm (Fin n) ↦ f x) hτ'_eq.symm
          rw [← Equiv.Perm.mul_apply, h1, hτ'_out x hx]
      · intro x hfx
        have hx_not_orb : x ∉ Set.range orb := by
          rintro ⟨j, rfl⟩
          have hstep := horb_step j
          rw [hfx] at hstep
          have hv := congrArg Fin.val (horb_inj hstep)
          dsimp at hv
          have hk1 : k = 1 := by
            by_cases hlast : j.val + 1 = k
            · rw [hlast, Nat.mod_self] at hv; omega
            · rw [Nat.mod_eq_of_lt (by have := j.isLt; omega)] at hv; omega
          have hpow1 := hk_spec.2
          rw [hk1, pow_one] at hpow1
          exact hx₀ hpow1
        have h2 := hfix₂ x (by rw [hτ'_out x hx_not_orb, hfx])
        exact ⟨by change α₁ (α₂ x) = x; rw [h2.1, hα₁_out x hx_not_orb],
               by change β₁ (β₂ x) = x; rw [h2.2, hβ₁_out x hx_not_orb]⟩

/-- Every permutation of `Fin n` factors as a product of two involutions. -/
theorem exists_involution_mul_involution {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    ∃ α β : Equiv.Perm (Fin n), Function.Involutive α ∧ Function.Involutive β ∧ τ = β * α := by
  obtain ⟨α, β, hα, hβ, heq, _⟩ :=
    exists_involution_mul_involution_aux n τ (by
      calc (Finset.univ.filter fun x : Fin n ↦ τ x ≠ x).card
          ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
        _ = n := by simp)
  exact ⟨α, β, hα, hβ, heq⟩

/-- Every involution permutation matrix is synthesized on `⊤` in depth at most `3` by running
disjoint 3-CNOT SWAP circuits in parallel. -/
theorem synthesizes_permMatrix_of_involutive {n : ℕ} {α : Equiv.Perm (Fin n)}
    (hα : Function.Involutive α) :
    Synthesizes (⊤ : SimpleGraph (Fin n)) 3 (permMatrix α) := by
  let lows : List (Fin n) := (List.finRange n).filter fun u ↦ decide (u < α u)
  have hnodup : lows.Nodup := (List.nodup_finRange n).filter _
  have hmem_lows : ∀ u : Fin n, u ∈ lows ↔ u < α u := fun u ↦ by simp [lows, List.mem_finRange]
  let items := lows.attach
  let swapOf : {u : Fin n // u ∈ lows} → CNOTCircuit (⊤ : SimpleGraph (Fin n)) := fun x ↦
    swapCircuit (G := (⊤ : SimpleGraph (Fin n))) (u := x.1) (v := α x.1)
      (ne_of_lt ((hmem_lows x.1).mp x.2))
  let Cs : List (CNOTCircuit (⊤ : SimpleGraph (Fin n))) := items.map swapOf
  have hdisj : ∀ {x y : {u : Fin n // u ∈ lows}}, x.1 ≠ y.1 →
      Disjoint (swapOf x).support (swapOf y).support := by
    intro x y hne
    rw [support_swapCircuit, support_swapCircuit, Set.disjoint_left]
    intro v hvx hvy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hvx hvy
    have hxlt := (hmem_lows x.1).mp x.2
    have hylt := (hmem_lows y.1).mp y.2
    rcases hvx with rfl | rfl <;> rcases hvy with h | h
    · exact hne h
    · rw [h, hα y.1] at hxlt; exact lt_asymm hxlt hylt
    · rw [← h, hα x.1] at hylt; exact lt_asymm hxlt hylt
    · exact hne (α.injective h)
  have hpd : Cs.Pairwise (fun C₁ C₂ ↦ Disjoint C₁.support C₂.support) := by
    have hpi : items.Pairwise (fun x y ↦ x.1 ≠ y.1) := pairwise_attach_ne _ hnodup
    simpa [Cs, List.pairwise_map] using hpi.imp_of_mem fun {x y} _ _ hne ↦ hdisj hne
  rw [synthesizes_iff]
  refine ⟨CNOTCircuit.parallelList Cs hpd, ?_, ?_⟩
  · refine CNOTCircuit.depth_parallelList_le Cs hpd 3 fun C hC ↦ ?_
    simp only [Cs, List.mem_map] at hC; rcases hC with ⟨x, _, rfl⟩; rw [depth_swapCircuit]
  · ext u j
    rw [← mul_one (CNOTCircuit.parallelList Cs hpd).toMatrix, permMatrix_apply]
    rcases lt_trichotomy u (α u) with hlt | heq | hgt
    · let x : {v : Fin n // v ∈ lows} := ⟨u, (hmem_lows u).mpr hlt⟩
      have hC0 : swapOf x ∈ Cs := by
        simp only [Cs, List.mem_map]; exact ⟨x, List.mem_attach _ _, rfl⟩
      rw [CNOTCircuit.toMatrix_parallelList_mul_apply_of_mem Cs hpd 1 hC0 j]
      · rw [swapCircuit_mul_apply_u, Matrix.one_apply]
        by_cases hj : j = α u <;> simp [x, hj, eq_comm]
      · intro C hC hne huC
        simp only [Cs, List.mem_map] at hC; rcases hC with ⟨y, _, rfl⟩
        have hxy : x.1 ≠ y.1 := fun h ↦ hne (congrArg swapOf (Subtype.ext h.symm))
        exact Set.disjoint_left.mp (hdisj hxy)
          (by rw [support_swapCircuit]; exact Or.inl rfl) huC
    · rw [CNOTCircuit.toMatrix_parallelList_mul_apply_of_not_mem Cs hpd 1 j]
      · rw [Matrix.one_apply, ← heq]
        by_cases hj : j = u
        · subst hj; simp
        · simp [hj, Ne.symm hj]
      · intro C hC huC
        simp only [Cs, List.mem_map] at hC; rcases hC with ⟨y, _, rfl⟩
        rw [support_swapCircuit] at huC
        have hylt := (hmem_lows y.1).mp y.2
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at huC
        rcases huC with h | h
        · rw [← h, ← heq] at hylt; exact lt_irrefl _ hylt
        · rw [h] at heq; rw [hα y.1] at heq; rw [heq] at hylt; exact lt_irrefl _ hylt
    · let x : {v : Fin n // v ∈ lows} := ⟨α u, (hmem_lows (α u)).mpr (by rwa [hα u])⟩
      have hC0 : swapOf x ∈ Cs := by
        simp only [Cs, List.mem_map]; exact ⟨x, List.mem_attach _ _, rfl⟩
      rw [CNOTCircuit.toMatrix_parallelList_mul_apply_of_mem Cs hpd 1 hC0 j]
      · conv_lhs => rw [(hα u).symm]
        rw [swapCircuit_mul_apply_v, Matrix.one_apply]
        by_cases hj : j = α u <;> simp [x, hj, eq_comm]
      · intro C hC hne huC
        simp only [Cs, List.mem_map] at hC; rcases hC with ⟨y, _, rfl⟩
        have hxy : x.1 ≠ y.1 := fun h ↦ hne (congrArg swapOf (Subtype.ext h.symm))
        exact Set.disjoint_left.mp (hdisj hxy)
          (by rw [support_swapCircuit]; exact Or.inr (hα u).symm) huC

/-- Every permutation matrix on `Fin n` is synthesized on `⊤` in depth at most `6`. -/
theorem synthesizes_permMatrix_top {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    Synthesizes (⊤ : SimpleGraph (Fin n)) 6 (permMatrix τ) := by
  obtain ⟨α, β, hα, hβ, rfl⟩ := exists_involution_mul_involution τ
  have hmul : permMatrix (β * α) = permMatrix α * permMatrix β := by
    ext i j
    rw [permMatrix_apply, permMatrix_mul_apply, permMatrix_apply, Equiv.Perm.mul_apply]
  rw [hmul]
  exact (synthesizes_permMatrix_of_involutive hα).mul (synthesizes_permMatrix_of_involutive hβ)

/-- **All-to-all linear reversible synthesis (`main.tex:1137`)**:
every invertible `n × n` binary matrix can be synthesized on the complete graph `⊤` in depth
at most `2 * n + 6`. -/
theorem allToAll_synthesis_depth {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2)) (hA : IsUnit A) :
    Synthesizes (⊤ : SimpleGraph (Fin n)) (2 * n + 6) A := by
  rw [synthesizes_iff_reduce]
  obtain ⟨U, W, π, hU, hW, hA_eq⟩ := exists_upw_decomposition A hA
  have hInit1 : KutinInvariant1 (permMatrix (1 : Equiv.Perm (Fin n)) * (U * permMatrix π)) π := by
    have h1 : permMatrix (1 : Equiv.Perm (Fin n)) = 1 := by
      ext i j; simp [permMatrix_apply, Matrix.one_apply, eq_comm]
    rw [h1, one_mul]
    exact kutinInvariant1_init hU π
  obtain ⟨C₁, σ₁, hd₁, hInv₁⟩ := allToAllStep1_steps (U * permMatrix π) 1 π hInit1 n
  have hU' : IsUnitUpperTriangular (permMatrix σ₁ * (C₁.toMatrix * (U * permMatrix π))) :=
    isUnitUpperTriangular_of_kutinInvariant1_id hInv₁ (fun i ↦ by
      rw [← permSort_eq]; exact permSort_eq_id π.bijective i)
  have hNW : IsUnitNWTriangular (permMatrix σ₁ * (C₁.toMatrix * A)) := by
    rw [hA_eq, ← Matrix.mul_assoc C₁.toMatrix, ← Matrix.mul_assoc (permMatrix σ₁)]
    exact isUnitNWTriangular_mul_left hU' hW
  obtain ⟨C₂, σ₂, hd₂, hInv₂⟩ :=
    allToAllStep2_steps (C₁.toMatrix * A) σ₁ Fin.rev (kutinInvariant2_init hNW) n
  have hred_perm : permMatrix σ₂ * (C₂.toMatrix * (C₁.toMatrix * A)) = 1 :=
    eq_one_of_kutinInvariant2_id hInv₂ (fun i ↦ by
      rw [← permSort_eq]; exact permSort_eq_id Fin.revPerm.bijective i)
  obtain ⟨C₃, hd₃, hC₃⟩ := synthesizes_iff.mp (synthesizes_permMatrix_top σ₂)
  refine ⟨(C₁.append C₂).append C₃, ?_, ?_⟩
  · rw [CNOTCircuit.depth_append, CNOTCircuit.depth_append]; omega
  · rw [CNOTCircuit.toMatrix_append, CNOTCircuit.toMatrix_append, hC₃,
        Matrix.mul_assoc, Matrix.mul_assoc, hred_perm]

/-- **Problem 3 on complete connectivity (`main.tex:1137`)**: `d*(p) ≤ 2p + 6`. -/
theorem solvesProblem3_top (p : ℕ) : SolvesProblem3 (⊤ : SimpleGraph (Fin p)) (2 * p + 6) := by
  rw [solvesProblem3_iff]
  exact fun A hA ↦ allToAll_synthesis_depth A hA

end Papers.arxiv_2303_07302

end
