module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vesna Iršič, Sandi Klavžar, Elif Tan,
   "Generalized Pell graphs", arXiv:2307.13317 (v2), https://arxiv.org/abs/2307.13317. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_13317.Distance

/-!
# Pair-Partition Witness for Odd-$k$ Centers of $\Pi_{n,k}$

This module defines `pairWitness` and `PairNormal` and proves the Case 2.2 distance lower bound
`kPellListDist_pairWitness` for **Theorem 4.2** (`arXiv:2307.13317v2`, standard Lean axioms).
-/

public section

namespace Papers.arxiv_2307_13317

open SimpleGraph Finset

/-- Pair-partition witness for odd `k ≥ 3` on lists with letters in `{(k-3)/2, (k-1)/2, (k+1)/2}`
(Case 2.2 of Theorem 4.2 for both even and odd `n`). -/
def pairWitness (k : ℕ) (hk : 3 ≤ k) : List (Fin (k + 1)) → List (Fin (k + 1))
  | [] => []
  | [x] => if x.val = (k + 1) / 2 then [⟨0, by omega⟩] else [⟨k - 1, by omega⟩]
  | x :: y :: l =>
    if x.val = (k + 1) / 2 ∧ y.val = (k + 1) / 2 then
      ⟨0, by omega⟩ :: ⟨0, by omega⟩ :: pairWitness k hk l
    else if x.val = (k + 1) / 2 then
      ⟨0, by omega⟩ :: ⟨k - 1, by omega⟩ :: pairWitness k hk l
    else if y.val = (k + 1) / 2 then
      ⟨k - 1, by omega⟩ :: ⟨0, by omega⟩ :: pairWitness k hk l
    else
      ⟨k, Nat.lt_succ_self k⟩ :: ⟨k, Nat.lt_succ_self k⟩ :: pairWitness k hk l

theorem length_pairWitness {k : ℕ} (hk : 3 ≤ k) :
    ∀ l : List (Fin (k + 1)), (pairWitness k hk l).length = l.length
  | [] => rfl
  | [_] => by unfold pairWitness; split_ifs <;> simp
  | x :: y :: t => by
    unfold pairWitness
    split_ifs <;> simp only [List.length_cons, length_pairWitness hk t]

theorem isKPellList_pairWitness {k : ℕ} (hk : 3 ≤ k) :
    ∀ l : List (Fin (k + 1)), IsKPellList k (pairWitness k hk l)
  | [] => by unfold pairWitness; simp
  | [_] => by
    unfold pairWitness
    split_ifs <;> rw [isKPellList_cons_of_lt (by dsimp only; omega)] <;> simp
  | x :: y :: t => by
    unfold pairWitness
    have hih := isKPellList_pairWitness hk t
    split_ifs
    · rw [isKPellList_cons_of_lt (by dsimp only; omega),
        isKPellList_cons_of_lt (by dsimp only; omega)]; exact hih
    · rw [isKPellList_cons_of_lt (by dsimp only; omega),
        isKPellList_cons_of_lt (by dsimp only; omega)]; exact hih
    · rw [isKPellList_cons_of_lt (by dsimp only; omega),
        isKPellList_cons_of_lt (by dsimp only; omega)]; exact hih
    · rw [isKPellList_cons_k_cons]; exact ⟨rfl, hih⟩

/-- Predicate stating that every pair `(l[2i], l[2i+1])` lies in `{(a, a), (a, b), (b, a)}`
and (if `l` has odd length) the trailing element equals `a`. -/
def PairNormal (k : ℕ) : List (Fin (k + 1)) → Prop
  | [] => True
  | [x] => x.val = (k - 1) / 2
  | x :: y :: t =>
    ((x.val = (k - 1) / 2 ∧ y.val = (k - 1) / 2) ∨
     (x.val = (k - 1) / 2 ∧ y.val = (k + 1) / 2) ∨
     (x.val = (k + 1) / 2 ∧ y.val = (k - 1) / 2)) ∧
    PairNormal k t

@[simp] theorem pairNormal_nil (k : ℕ) : PairNormal k [] ↔ True := by
  unfold PairNormal; rfl

theorem pairNormal_cons_cons (k : ℕ) (x y : Fin (k + 1)) (t : List (Fin (k + 1))) :
    PairNormal k (x :: y :: t) ↔
      ((x.val = (k - 1) / 2 ∧ y.val = (k - 1) / 2) ∨
       (x.val = (k - 1) / 2 ∧ y.val = (k + 1) / 2) ∨
       (x.val = (k + 1) / 2 ∧ y.val = (k - 1) / 2)) ∧
      PairNormal k t := by
  conv_lhs => unfold PairNormal

/-- Distance lower bound for `pairWitness`: always `≥ k * l.length / 2`, and strictly greater
(`≥ k * l.length / 2 + 1`) whenever `¬ PairNormal k l`. -/
theorem kPellListDist_pairWitness {k : ℕ} (hk : 3 ≤ k) (hko : Odd k) :
    ∀ {l : List (Fin (k + 1))},
      (∀ x ∈ l, x.val = (k - 3) / 2 ∨ x.val = (k - 1) / 2 ∨ x.val = (k + 1) / 2) →
      k * l.length / 2 ≤ kPellListDist k l (pairWitness k hk l) ∧
        (¬ PairNormal k l → k * l.length / 2 + 1 ≤ kPellListDist k l (pairWitness k hk l))
  | [], _ => by unfold pairWitness PairNormal; simp
  | [x], hl => by
    have h2a : 2 * ((k - 1) / 2) = k - 1 := by rcases hko with ⟨r, rfl⟩; omega
    have h2b : 2 * ((k + 1) / 2) = k + 1 := by rcases hko with ⟨r, rfl⟩; omega
    have h2c : 2 * ((k - 3) / 2) = k - 3 := by rcases hko with ⟨r, rfl⟩; omega
    have hx := hl x List.mem_cons_self
    unfold pairWitness PairNormal
    simp only [List.length_singleton, mul_one]
    by_cases hxb : x.val = (k + 1) / 2
    · simp only [hxb, ↓reduceIte]
      rw [kPellListDist_cons_lt_cons_lt (by omega) (by omega) (by dsimp only; omega),
        kPellListDist_nil]
      dsimp only; exact ⟨by omega, fun _ => by omega⟩
    · simp only [hxb, ↓reduceIte]
      rw [kPellListDist_cons_lt_cons_lt (by omega) (by omega) (by dsimp only; omega),
        kPellListDist_nil]
      dsimp only; exact ⟨by omega, fun _ => by omega⟩
  | x :: y :: t, hl => by
    have ⟨hih_le, hih_gt⟩ := kPellListDist_pairWitness hk hko
      (fun z hz => hl z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)))
    have hx := hl x List.mem_cons_self
    have hy := hl y (List.mem_cons_of_mem _ List.mem_cons_self)
    have hdiv : k * (t.length + 2) / 2 = k * t.length / 2 + k := by
      have h1 : k * (t.length + 2) = k * t.length + 2 * k := by ring
      rw [h1]; omega
    have hlen2 : (x :: y :: t).length = t.length + 2 := by simp
    rw [hlen2, hdiv]
    rcases hko with ⟨r, rfl⟩
    have hr1 : 1 ≤ r := by omega
    have hsub3 : (2 * r + 1 - 3) / 2 = r - 1 := by omega
    have hsub1 : (2 * r + 1 - 1) / 2 = r := by omega
    have hadd1 : (2 * r + 1 + 1) / 2 = r + 1 := by omega
    rw [hsub3, hsub1, hadd1] at hx hy
    have hxlt : x.val < 2 * r + 1 := by rcases hx with h | h | h <;> omega
    have hylt : y.val < 2 * r + 1 := by rcases hy with h | h | h <;> omega
    have hk2 : 2 ≤ 2 * r + 1 := by omega
    have h0lt : (0 : ℕ) < 2 * r + 1 := by omega
    have hkm1 : 2 * r + 1 - 1 < 2 * r + 1 := by omega
    have hstep :
        (2 * r + 1) + kPellListDist (2 * r + 1) t (pairWitness (2 * r + 1) hk t) ≤
          kPellListDist (2 * r + 1) (x :: y :: t) (pairWitness (2 * r + 1) hk (x :: y :: t)) ∧
        (¬ ((x.val = r ∧ y.val = r) ∨ (x.val = r ∧ y.val = r + 1) ∨
            (x.val = r + 1 ∧ y.val = r)) →
          (2 * r + 1) + 1 + kPellListDist (2 * r + 1) t (pairWitness (2 * r + 1) hk t) ≤
            kPellListDist (2 * r + 1) (x :: y :: t)
              (pairWitness (2 * r + 1) hk (x :: y :: t))) := by
      by_cases hxb : x.val = r + 1 <;> by_cases hyb : y.val = r + 1
      · have hw : pairWitness (2 * r + 1) hk (x :: y :: t) =
            ⟨0, by omega⟩ :: ⟨0, by omega⟩ :: pairWitness (2 * r + 1) hk t := by
          conv_lhs => unfold pairWitness; simp only [hadd1, hxb, hyb, and_self, ↓reduceIte]
        rw [hw, kPellListDist_cons_lt_cons_lt hk2 hxlt h0lt,
          kPellListDist_cons_lt_cons_lt hk2 hylt h0lt]
        dsimp only; rw [hxb, hyb]; exact ⟨by omega, fun _ => by omega⟩
      · have hw : pairWitness (2 * r + 1) hk (x :: y :: t) =
            ⟨0, by omega⟩ :: ⟨2 * r + 1 - 1, by omega⟩ :: pairWitness (2 * r + 1) hk t := by
          conv_lhs =>
            unfold pairWitness
            simp only [hadd1, hxb, hyb, and_false, ↓reduceIte]
        rw [hw, kPellListDist_cons_lt_cons_lt hk2 hxlt h0lt,
          kPellListDist_cons_lt_cons_lt hk2 hylt hkm1]
        dsimp only
        rcases hy with hy' | hy' | hy'
        · rw [hxb, hy']; exact ⟨by omega, fun _ => by omega⟩
        · rw [hxb, hy']; exact ⟨by omega, fun h => (h (Or.inr (Or.inr ⟨rfl, rfl⟩))).elim⟩
        · exact (hyb hy').elim
      · have hw : pairWitness (2 * r + 1) hk (x :: y :: t) =
            ⟨2 * r + 1 - 1, by omega⟩ :: ⟨0, by omega⟩ :: pairWitness (2 * r + 1) hk t := by
          conv_lhs =>
            unfold pairWitness
            simp only [hadd1, hxb, hyb, false_and, ↓reduceIte]
        rw [hw, kPellListDist_cons_lt_cons_lt hk2 hxlt hkm1,
          kPellListDist_cons_lt_cons_lt hk2 hylt h0lt]
        dsimp only
        rcases hx with hx' | hx' | hx'
        · rw [hx', hyb]; exact ⟨by omega, fun _ => by omega⟩
        · rw [hx', hyb]; exact ⟨by omega, fun h => (h (Or.inr (Or.inl ⟨rfl, rfl⟩))).elim⟩
        · exact (hxb hx').elim
      · have hw : pairWitness (2 * r + 1) hk (x :: y :: t) =
            ⟨2 * r + 1, Nat.lt_succ_self _⟩ :: ⟨2 * r + 1, Nat.lt_succ_self _⟩ ::
              pairWitness (2 * r + 1) hk t := by
          conv_lhs =>
            unfold pairWitness
            simp only [hadd1, hxb, hyb, and_false, ↓reduceIte]
        rw [hw, kPellListDist_cons_lt_lt_cons_kk hk2 hxlt hylt]
        rcases hx with hx' | hx' | hx'
        · rcases hy with hy' | hy' | hy'
          · rw [hx', hy']; exact ⟨by omega, fun _ => by omega⟩
          · rw [hx', hy']; exact ⟨by omega, fun _ => by omega⟩
          · exact (hyb hy').elim
        · rcases hy with hy' | hy' | hy'
          · rw [hx', hy']; exact ⟨by omega, fun _ => by omega⟩
          · rw [hx', hy']; exact ⟨by omega, fun h => (h (Or.inl ⟨rfl, rfl⟩)).elim⟩
          · exact (hyb hy').elim
        · exact (hxb hx').elim
    refine ⟨by omega, fun hnot => ?_⟩
    unfold PairNormal at hnot
    rw [hsub1, hadd1] at hnot
    by_cases hxy : (x.val = r ∧ y.val = r) ∨ (x.val = r ∧ y.val = r + 1) ∨
        (x.val = r + 1 ∧ y.val = r)
    · have := hih_gt fun h => hnot ⟨hxy, h⟩; omega
    · have := hstep.2 hxy; omega

theorem pairNormal_iff_pairs {k : ℕ} :
    ∀ {l : List (Fin (k + 1))}, Even l.length →
      (PairNormal k l ↔
        ∀ i (hi : 2 * i + 1 < l.length),
          let x := (l[2 * i]'(by omega)).val
          let y := (l[2 * i + 1]'hi).val
          (x = (k - 1) / 2 ∧ y = (k - 1) / 2) ∨
          (x = (k - 1) / 2 ∧ y = (k + 1) / 2) ∨
          (x = (k + 1) / 2 ∧ y = (k - 1) / 2))
  | [], _ => by unfold PairNormal; simp
  | [_], heven => by rcases heven with ⟨r, hr⟩; simp at hr; omega
  | x :: y :: t, heven => by
    have ht_even : Even t.length := by
      rcases heven with ⟨r, hr⟩; simp at hr; exact ⟨r - 1, by omega⟩
    unfold PairNormal
    rw [pairNormal_iff_pairs ht_even]
    constructor
    · rintro ⟨h0, ht⟩ i hi
      cases i with
      | zero => simpa using h0
      | succ j => simpa [Nat.mul_succ, Nat.add_assoc] using ht j (by simp at hi; omega)
    · intro hall
      exact ⟨by simpa using hall 0 (by simp),
        fun j hj => by simpa [Nat.mul_succ, Nat.add_assoc] using hall (j + 1) (by simp; omega)⟩

theorem pairNormal_implies_no_c {k : ℕ} (hk : 3 ≤ k) (hko : Odd k) :
    ∀ {l : List (Fin (k + 1))}, PairNormal k l → ∀ x ∈ l, x.val ≠ (k - 3) / 2
  | [], _, _, hx => by simp at hx
  | [u], hp, x, hx => by
    have h2a : 2 * ((k - 1) / 2) = k - 1 := by rcases hko with ⟨r, rfl⟩; omega
    have h2c : 2 * ((k - 3) / 2) = k - 3 := by rcases hko with ⟨r, rfl⟩; omega
    unfold PairNormal at hp; simp only [List.mem_singleton] at hx; subst hx; omega
  | u :: v :: t, hp, x, hx => by
    have h2a : 2 * ((k - 1) / 2) = k - 1 := by rcases hko with ⟨r, rfl⟩; omega
    have h2b : 2 * ((k + 1) / 2) = k + 1 := by rcases hko with ⟨r, rfl⟩; omega
    have h2c : 2 * ((k - 3) / 2) = k - 3 := by rcases hko with ⟨r, rfl⟩; omega
    unfold PairNormal at hp; simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | ht
    · rcases hp.1 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    · rcases hp.1 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    · exact pairNormal_implies_no_c hk hko hp.2 x ht



end Papers.arxiv_2307_13317
