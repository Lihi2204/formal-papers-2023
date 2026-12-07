module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ce Xu, Jianqiang Zhao, "On Some Unramified
   Families of Motivic Euler Sums", arXiv:2309.06925, https://arxiv.org/abs/2309.06925. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.MultipleZeta.MotivicDescent
public import PaperLib.NumberTheory.MultipleZeta.MotivicEulerSum

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum


/-!
# Basic Coaction Cut Machinery and Shuffle-Shift Identities (`arXiv:2309.06925v3`)

This module establishes the reusable Goncharov coaction cut-cancellation API and basic Section 2
identities for Ce Xu and Jianqiang Zhao, *On some unramified families of motivic Euler sums*
(`arXiv:2309.06925v3`).

## Main declarations

- `Papers.arxiv_2309_06925.cutLeft`, `Papers.arxiv_2309_06925.cutSub`,
  `Papers.arxiv_2309_06925.cutRight`, `Papers.arxiv_2309_06925.cutQuot`,
  `Papers.arxiv_2309_06925.cutTerm`: Goncharov coaction cut-term decomposition and vanishing /
  pair-cancellation lemmas (`cutTerm_eq_zero_of_same_end`, `cutTerm_eq_zero_of_all_zero`,
  `cutTerm_eq_zero_of_antisymm`, `cutTerm_add_eq_zero_of_reverse`,
  `cutTerm_add_eq_zero_of_negate_reverse`, `sum_range_eq_sum_survivors`).
- `Papers.arxiv_2309_06925.motivicIterInt_zero_cons_zero_pair`,
  `Papers.arxiv_2309_06925.motivicMZV_one_two_eq`,
  `Papers.arxiv_2309_06925.motivicProjLie_mzv_one_two_eq`,
  `Papers.arxiv_2309_06925.motivicEulerSum_one_neg_two_eq`: weight-$3$ shuffle-shift identities.
- `Papers.arxiv_2309_06925.lem_D1`: vanishing $D_1 \zeta_a^{\mathfrak{m}}(s) = 0$ for
  $\overline{1}$-free compositions.

## Source correspondence

Corresponds to Section 2 of `main.tex` (`arXiv:2309.06925v3`):
- Equation `(2.2)`: `cutTerm`, `motivicDeriv_iterInt_eq_sum`
- Lemma 2.2: `lem_D1`

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2309_06925

open Finset MultipleZeta PaperLib.MultipleZeta TensorProduct

/-! ### Goncharov Coaction Cut Machinery -/

section CutMachinery

/-- Left boundary endpoint $a_p$ of the $p$-th Goncharov cut of length $r$ on $(a_0; w; a_1)$. -/
@[expose] def cutLeft (a₀ : LevelTwoLetter) (w : List LevelTwoLetter) (a₁ : LevelTwoLetter)
    (p : ℕ) : LevelTwoLetter :=
  (a₀ :: w ++ [a₁]).getD p .zero

/-- Subsequence $(a_{p+1}, \dots, a_{p+r})$ extracted by the $p$-th cut of length $r$. -/
@[expose] def cutSub (w : List LevelTwoLetter) (r p : ℕ) : List LevelTwoLetter :=
  (w.drop p).take r

/-- Right boundary endpoint $a_{p+r+1}$ of the $p$-th cut of length $r$ on $(a_0; w; a_1)$. -/
@[expose] def cutRight (a₀ : LevelTwoLetter) (w : List LevelTwoLetter) (a₁ : LevelTwoLetter)
    (r p : ℕ) : LevelTwoLetter :=
  (a₀ :: w ++ [a₁]).getD (p + r + 1) .zero

/-- Quotient word $(a_1, \dots, a_p, a_{p+r+1}, \dots, a_{|w|})$ remaining after deleting the
subsequence at position $p$ of length $r$. -/
@[expose] def cutQuot (w : List LevelTwoLetter) (r p : ℕ) : List LevelTwoLetter :=
  w.take p ++ w.drop (p + r)

/-- Pure tensor summand at index $p$ in Goncharov's coaction formula for
$D_r I^{\mathfrak{m}}(a_0; w; a_1)$. -/
@[expose] noncomputable def cutTerm (r : ℕ) (a₀ : LevelTwoLetter) (w : List LevelTwoLetter)
    (a₁ : LevelTwoLetter) (p : ℕ) :
    TensorProduct ℚ (motivicLiePiece r) MotivicEulerSum :=
  motivicProjLie r (motivicIterInt (cutLeft a₀ w a₁ p) (cutSub w r p) (cutRight a₀ w a₁ r p))
    ⊗ₜ[ℚ] motivicIterInt a₀ (cutQuot w r p) a₁

theorem cutLeft_def (a₀ : LevelTwoLetter) (w : List LevelTwoLetter) (a₁ : LevelTwoLetter)
    (p : ℕ) : cutLeft a₀ w a₁ p = (a₀ :: w ++ [a₁]).getD p .zero := rfl

theorem cutSub_def (w : List LevelTwoLetter) (r p : ℕ) :
    cutSub w r p = (w.drop p).take r := rfl

theorem cutRight_def (a₀ : LevelTwoLetter) (w : List LevelTwoLetter) (a₁ : LevelTwoLetter)
    (r p : ℕ) : cutRight a₀ w a₁ r p = (a₀ :: w ++ [a₁]).getD (p + r + 1) .zero := rfl

theorem cutQuot_def (w : List LevelTwoLetter) (r p : ℕ) :
    cutQuot w r p = w.take p ++ w.drop (p + r) := rfl

theorem cutTerm_def (r : ℕ) (a₀ : LevelTwoLetter) (w : List LevelTwoLetter)
    (a₁ : LevelTwoLetter) (p : ℕ) :
    cutTerm r a₀ w a₁ p =
      motivicProjLie r (motivicIterInt (cutLeft a₀ w a₁ p) (cutSub w r p) (cutRight a₀ w a₁ r p))
        ⊗ₜ[ℚ] motivicIterInt a₀ (cutQuot w r p) a₁ := rfl

/-- Explicit index evaluation for `cutLeft` at $p = 0$ and $1 \le p \le |w|$. -/
theorem cutLeft_zero (a₀ : LevelTwoLetter) (w : List LevelTwoLetter) (a₁ : LevelTwoLetter) :
    cutLeft a₀ w a₁ 0 = a₀ := rfl

theorem cutLeft_succ_of_lt {a₀ : LevelTwoLetter} {w : List LevelTwoLetter} {a₁ : LevelTwoLetter}
    {i : ℕ} (hi : i < w.length) :
    cutLeft a₀ w a₁ (i + 1) = w[i] := by
  rw [cutLeft_def, List.cons_append, List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
    List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
  rfl

theorem cutRight_of_add_eq_length {a₀ : LevelTwoLetter} {w : List LevelTwoLetter}
    {a₁ : LevelTwoLetter} {r p : ℕ} (h : p + r = w.length) :
    cutRight a₀ w a₁ r p = a₁ := by
  rw [cutRight_def, h, List.cons_append, List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
    List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
  rfl

theorem cutRight_of_add_lt_length {a₀ : LevelTwoLetter} {w : List LevelTwoLetter}
    {a₁ : LevelTwoLetter} {r p : ℕ} (h : p + r < w.length) :
    cutRight a₀ w a₁ r p = w[p + r] := by
  rw [cutRight_def, List.cons_append, List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
    List.getElem?_append_left h, List.getElem?_eq_getElem h]
  rfl

theorem length_cutSub_of_add_le {w : List LevelTwoLetter} {r p : ℕ} (hp : p + r ≤ w.length) :
    (cutSub w r p).length = r := by
  rw [cutSub_def, List.length_take, List.length_drop]
  omega

/-- Unified Goncharov derivation formula for any odd $r$ and any word $w$ (including $r > |w|$). -/
theorem motivicDeriv_iterInt_eq_sum {r : ℕ} (hr : Odd r) (a₀ : LevelTwoLetter)
    (w : List LevelTwoLetter) (a₁ : LevelTwoLetter) :
    motivicDeriv r (motivicIterInt a₀ w a₁) =
      ∑ p ∈ Finset.range (w.length + 1 - r), cutTerm r a₀ w a₁ p := by
  by_cases hle : r ≤ w.length
  · rw [motivicDeriv_iterInt hr a₀ w a₁ hle]
    rfl
  · have hlt : w.length < r := Nat.lt_of_not_ge hle
    have hsub : w.length + 1 - r = 0 := Nat.sub_eq_zero_of_le (by omega)
    rw [hsub, Finset.sum_range_zero]
    exact motivicDeriv_eq_zero_of_lt hr hlt (motivicIterInt_mem_weightPiece a₀ w a₁)

/-- For any odd $r \ge 1$ and any endpoints $a, b \in \{0, 1, -1\}$,
$I^{\mathfrak{m}}(a; 0^r; b) = 0$. -/
theorem motivicIterInt_replicate_zero_eq_zero {r : ℕ} (hr : Odd r) (a b : LevelTwoLetter) :
    motivicIterInt a (List.replicate r .zero) b = 0 := by
  have hrpos : 1 ≤ r := hr.pos
  have h01 : motivicIterInt .zero (List.replicate r .zero) .pos = 0 :=
    motivicIterInt_replicate_eq_zero hrpos LevelTwoLetter.isLevelOne_zero
  have hrev : LevelTwoLetter.negateWord (List.replicate r .zero).reverse =
      List.replicate r .zero := by
    rw [List.reverse_replicate, LevelTwoLetter.negateWord_replicate_zero]
  have hodd : Odd (List.replicate r LevelTwoLetter.zero).length := by simpa using hr
  cases a <;> cases b
  · exact motivicIterInt_self .zero (by simp [Nat.ne_of_gt hrpos])
  · exact h01
  · rw [motivicIterInt_zero_neg, LevelTwoLetter.negateWord_replicate_zero]; exact h01
  · rw [motivicIterInt_pos_zero, List.reverse_replicate, h01, smul_zero]
  · exact motivicIterInt_self .pos (by simp [Nat.ne_of_gt hrpos])
  · exact motivicIterInt_antisymm_eq_zero hodd hrev
  · rw [motivicIterInt_neg_zero, List.reverse_replicate,
      LevelTwoLetter.negateWord_replicate_zero, h01, smul_zero]
  · exact motivicIterInt_antisymm_eq_zero hodd hrev
  · exact motivicIterInt_self .neg (by simp [Nat.ne_of_gt hrpos])

/-- A cut term vanishes when $r \ge 1$ and its endpoints agree (`cutLeft = cutRight`). -/
theorem cutTerm_eq_zero_of_same_end {r : ℕ} (hr : 1 ≤ r) {a₀ : LevelTwoLetter}
    {w : List LevelTwoLetter} {a₁ : LevelTwoLetter} {p : ℕ} (hp : p + r ≤ w.length)
    (hend : cutLeft a₀ w a₁ p = cutRight a₀ w a₁ r p) :
    cutTerm r a₀ w a₁ p = 0 := by
  rw [cutTerm_def, hend]
  have hne : cutSub w r p ≠ [] := by
    intro hnil
    have hlen := length_cutSub_of_add_le hp
    rw [hnil, List.length_nil] at hlen
    omega
  rw [motivicIterInt_self _ hne, map_zero, zero_tmul]

/-- A cut term vanishes when $r$ is odd and its subsequence consists solely of
`LevelTwoLetter.zero`. -/
theorem cutTerm_eq_zero_of_all_zero {r : ℕ} (hr : Odd r) {a₀ : LevelTwoLetter}
    {w : List LevelTwoLetter} {a₁ : LevelTwoLetter} {p : ℕ} (hp : p + r ≤ w.length)
    (hz : ∀ c ∈ cutSub w r p, c = .zero) :
    cutTerm r a₀ w a₁ p = 0 := by
  have hsub : cutSub w r p = List.replicate r .zero :=
    List.eq_replicate_iff.mpr ⟨length_cutSub_of_add_le hp, hz⟩
  rw [cutTerm_def, hsub, motivicIterInt_replicate_zero_eq_zero hr, map_zero, zero_tmul]

/-- A cut term vanishes by odd-weight antisymmetry. -/
theorem cutTerm_eq_zero_of_antisymm {r : ℕ} (hr : Odd r) {a₀ : LevelTwoLetter}
    {w : List LevelTwoLetter} {a₁ : LevelTwoLetter} {p : ℕ} (hp : p + r ≤ w.length)
    (hend : cutRight a₀ w a₁ r p = (cutLeft a₀ w a₁ p).negate)
    (hsym : LevelTwoLetter.negateWord (cutSub w r p).reverse = cutSub w r p) :
    cutTerm r a₀ w a₁ p = 0 := by
  have hodd : Odd (cutSub w r p).length := by rwa [length_cutSub_of_add_le hp]
  rw [cutTerm_def, hend, motivicIterInt_antisymm_eq_zero hodd hsym, map_zero, zero_tmul]

/-- Two cut terms cancel by odd-weight path reversal. -/
theorem cutTerm_add_eq_zero_of_reverse {r : ℕ} (hr : Odd r) {a₀ : LevelTwoLetter}
    {w : List LevelTwoLetter} {a₁ : LevelTwoLetter} {p q : ℕ}
    (hp : p + r ≤ w.length) (hquot : cutQuot w r p = cutQuot w r q)
    (hl : cutLeft a₀ w a₁ q = cutRight a₀ w a₁ r p)
    (hr' : cutRight a₀ w a₁ r q = cutLeft a₀ w a₁ p)
    (hsub : cutSub w r q = (cutSub w r p).reverse) :
    cutTerm r a₀ w a₁ p + cutTerm r a₀ w a₁ q = 0 := by
  have hodd : Odd (cutSub w r p).length := by rwa [length_cutSub_of_add_le hp]
  rw [cutTerm_def, cutTerm_def, hquot, hl, hr', hsub, ← add_tmul, ← map_add,
    motivicIterInt_add_reverse_eq_zero hodd, map_zero, zero_tmul]

/-- Two cut terms cancel by odd-weight path reversal and sign negation. -/
theorem cutTerm_add_eq_zero_of_negate_reverse {r : ℕ} (hr : Odd r) {a₀ : LevelTwoLetter}
    {w : List LevelTwoLetter} {a₁ : LevelTwoLetter} {p q : ℕ}
    (hp : p + r ≤ w.length) (hquot : cutQuot w r p = cutQuot w r q)
    (hl : cutLeft a₀ w a₁ q = (cutRight a₀ w a₁ r p).negate)
    (hr' : cutRight a₀ w a₁ r q = (cutLeft a₀ w a₁ p).negate)
    (hsub : cutSub w r q = LevelTwoLetter.negateWord (cutSub w r p).reverse) :
    cutTerm r a₀ w a₁ p + cutTerm r a₀ w a₁ q = 0 := by
  have hodd : Odd (cutSub w r p).length := by rwa [length_cutSub_of_add_le hp]
  rw [cutTerm_def, cutTerm_def, hquot, hl, hr', hsub, ← add_tmul, ← map_add,
    motivicIterInt_add_negate_reverse_eq_zero hodd, map_zero, zero_tmul]

/-- Involution/survivor summation principle over `Finset.range N` in a `ℚ`-vector space:
if every non-surviving non-zero term pairs via an involution $\tau$ with $f(p) + f(\tau(p)) = 0$,
then the full sum equals the sum over the surviving subset $S$. -/
theorem sum_range_eq_sum_survivors {M : Type*} [AddCommGroup M] [Module ℚ M]
    (N : ℕ) (f : ℕ → M) (S : Finset ℕ) (hS : ∀ p ∈ S, p < N) (τ : ℕ → ℕ)
    (hpair : ∀ p ∈ Finset.range N, p ∉ S → f p = 0 ∨
      (τ p ∈ Finset.range N ∧ τ p ∉ S ∧ τ (τ p) = p ∧ f p + f (τ p) = 0)) :
    ∑ p ∈ Finset.range N, f p = ∑ p ∈ S, f p := by
  classical
  have hsub : S ⊆ Finset.range N := fun p hp ↦ Finset.mem_range.mpr (hS p hp)
  have hsplit : ∑ p ∈ Finset.range N, f p =
      ∑ p ∈ S, f p + ∑ p ∈ Finset.range N \ S, f p := by
    rw [add_comm, Finset.sum_sdiff hsub]
  rw [hsplit]
  set P := (Finset.range N \ S).filter (fun p ↦ f p ≠ 0)
  have hrem : ∑ p ∈ Finset.range N \ S, f p = ∑ p ∈ P, f p := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range N \ S) (fun p ↦ f p ≠ 0)]
    have hzero : ∑ p ∈ (Finset.range N \ S).filter (fun p ↦ ¬ f p ≠ 0), f p = 0 :=
      Finset.sum_eq_zero fun p hp ↦ by simpa using (Finset.mem_filter.mp hp).2
    rw [hzero, add_zero]
  have hP_closed : ∀ p ∈ P, τ p ∈ P ∧ τ (τ p) = p ∧ f p + f (τ p) = 0 := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp_diff, hfp_ne⟩
    rcases Finset.mem_sdiff.mp hp_diff with ⟨hp_R, hp_nS⟩
    rcases hpair p hp_R hp_nS with hf0 | ⟨hτR, hτnS, hττ, hsum⟩
    · exact (hfp_ne hf0).elim
    · have hfτ_ne : f (τ p) ≠ 0 := by
        intro h0
        rw [h0, add_zero] at hsum
        exact hfp_ne hsum
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hτR, hτnS⟩, hfτ_ne⟩, hττ, hsum⟩
  have hsum_τ : ∑ p ∈ P, f (τ p) = ∑ p ∈ P, f p := by
    refine Finset.sum_bij (fun p _ ↦ τ p)
      (fun p hp ↦ (hP_closed p hp).1)
      (fun p₁ hp₁ p₂ hp₂ h ↦ by
        have h1 := (hP_closed p₁ hp₁).2.1
        have h2 := (hP_closed p₂ hp₂).2.1
        rw [← h1, ← h2, h])
      (fun q hq ↦ ⟨τ q, (hP_closed q hq).1, (hP_closed q hq).2.1⟩)
      (fun _ _ ↦ rfl)
  have hdouble : (2 : ℚ) • ∑ p ∈ P, f p = 0 := by
    rw [two_smul]
    calc ∑ p ∈ P, f p + ∑ p ∈ P, f p
        = ∑ p ∈ P, f p + ∑ p ∈ P, f (τ p) := by nth_rw 2 [← hsum_τ]
      _ = ∑ p ∈ P, (f p + f (τ p)) := (Finset.sum_add_distrib).symm
      _ = 0 := Finset.sum_eq_zero fun p hp ↦ (hP_closed p hp).2.2
  have hP0 : ∑ p ∈ P, f p = 0 := (smul_eq_zero.mp hdouble).resolve_left (by norm_num)
  rw [hrem, hP0, add_zero]

/-- Specialization of `sum_range_eq_sum_survivors` when no cut survives ($S = \emptyset$). -/
theorem sum_range_eq_zero_of_pairing {M : Type*} [AddCommGroup M] [Module ℚ M]
    (N : ℕ) (f : ℕ → M) (τ : ℕ → ℕ)
    (hpair : ∀ p ∈ Finset.range N, f p = 0 ∨
      (τ p ∈ Finset.range N ∧ τ (τ p) = p ∧ f p + f (τ p) = 0)) :
    ∑ p ∈ Finset.range N, f p = 0 := by
  have h := sum_range_eq_sum_survivors N f ∅ (fun _ h ↦ by simp at h) τ (fun p hp _ ↦ by
    rcases hpair p hp with h0 | ⟨hR, hτ, hs⟩
    · exact Or.inl h0
    · exact Or.inr ⟨hR, by simp, hτ, hs⟩)
  simpa using h

end CutMachinery

/-! ### Shuffle-Shift Identities and Lemma 2.2 (`lem:D1`) -/

section ShuffleShiftAndD1

/-- Weight-$3$ shuffle-shift identity:
$I^{\mathfrak{m}}(0; 0, x, 0; 1) = -2\,I^{\mathfrak{m}}(0; x, 0, 0; 1)$ for every letter $x$. -/
theorem motivicIterInt_zero_cons_zero_pair (x : LevelTwoLetter) :
    motivicIterInt .zero [.zero, x, .zero] .pos =
      (-2 : ℚ) • motivicIterInt .zero [x, .zero, .zero] .pos := by
  have h0 : motivicIterInt .zero [.zero] .pos = 0 :=
    motivicIterInt_replicate_eq_zero le_rfl LevelTwoLetter.isLevelOne_zero
  have hsh := motivicIterInt_mul_eq_shuffle .zero [.zero] [x, .zero] .pos
  rw [h0, zero_mul] at hsh
  have hl : List.shuffleWords [.zero] [x, .zero] =
      [[.zero, x, .zero], [x, .zero, .zero], [x, .zero, .zero]] := by
    simp only [List.shuffleWords_cons_cons, List.shuffleWords_nil_left,
      List.shuffleWords_nil_right, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
  rw [hl] at hsh
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsh
  have heq : motivicIterInt .zero [.zero, x, .zero] .pos +
      (2 : ℚ) • motivicIterInt .zero [x, .zero, .zero] .pos = 0 := by
    rw [two_smul]
    exact hsh.symm
  exact eq_neg_of_add_eq_zero_left heq |>.trans (by simp [neg_smul])

/-- $\zeta_1^{\mathfrak{m}}(2) = -2\,\zeta^{\mathfrak{m}}(3)$ in $\mathcal{H}^2_3$. -/
theorem motivicMZV_one_two_eq (hk : ∀ c ∈ ([2] : List ℕ), 1 ≤ c) :
    motivicMZV 1 [2] hk = (-2 : ℚ) • motivicZeta 3 := by
  rw [motivicMZV_eq_eulerSum, motivicEulerSum_eq_iterInt, motivicZeta_eq_iterInt]
  have hw1 : eulerWord 1 (SignedIndex.ofPosList [2] hk) = [.zero, .pos, .zero] := by
    have hpos : SignedIndex.ofPosList [2] hk = [SignedIndex.ofPos (by omega : 1 ≤ 2)] := by
      simp only [SignedIndex.ofPosList_cons, SignedIndex.ofPosList_nil]
    rw [hpos, eulerWord_eq_replicate_append, List.replicate_one,
      ← zetaWord_eq_eulerWord (by omega), zetaWord_of_pos (by omega)]
    rfl
  have hw3 : zetaWord 3 = [.pos, .zero, .zero] := by
    rw [zetaWord_of_pos (by omega)]
    rfl
  rw [hw1, hw3]
  exact motivicIterInt_zero_cons_zero_pair .pos

/-- Lie-coalgebra consequence $\zeta_1^{\mathfrak{l}}(2) = -2\,\zeta^{\mathfrak{l}}(3)$. -/
theorem motivicProjLie_mzv_one_two_eq (hk : ∀ c ∈ ([2] : List ℕ), 1 ≤ c) :
    motivicProjLie 3 (motivicMZV 1 [2] hk) = (-2 : ℚ) • motivicProjLie 3 (motivicZeta 3) := by
  rw [motivicMZV_one_two_eq hk, map_smul]

/-- $\zeta_1^{\mathfrak{m}}(\overline{2}) = -2\,\zeta^{\mathfrak{m}}(\overline{3})$ in
$\mathcal{H}^2_3$. -/
theorem motivicEulerSum_one_neg_two_eq :
    motivicEulerSum 1 [.neg 2] = (-2 : ℚ) • motivicEulerSum 0 [.neg 3] := by
  rw [motivicEulerSum_eq_iterInt, motivicEulerSum_eq_iterInt]
  have hw1 : eulerWord 1 [.neg 2] = [.zero, .neg, .zero] := by
    rw [eulerWord_eq_replicate_append, List.replicate_one, eulerWord_zero_cons, eulerWord_zero_nil]
    simp only [eulerSignProd_cons, eulerSignProd_nil, signedIndexBool_neg, SignedIndex.neg_abs,
      List.append_nil]
    rfl
  have hw3 : eulerWord 0 [.neg 3] = [.neg, .zero, .zero] := by
    rw [eulerWord_zero_cons, eulerWord_zero_nil]
    simp only [eulerSignProd_cons, eulerSignProd_nil, signedIndexBool_neg, SignedIndex.neg_abs,
      List.append_nil]
    rfl
  rw [hw1, hw3]
  exact motivicIterInt_zero_cons_zero_pair .neg

/-- If $\overline{1}$ does not appear in $s$, then $D_1 \zeta_a^{\mathfrak{m}}(s) = 0$ for all
$a \in \mathbb{N}$. -/
theorem lem_D1 {a : ℕ} {s : List SignedIndex} (hs : SignedIndex.neg 1 ∉ s) :
    motivicDeriv 1 (motivicEulerSum a s) = 0 :=
  motivicDeriv_one_eq_zero_of_not_mem_neg_one hs

end ShuffleShiftAndD1

end Papers.arxiv_2309_06925
