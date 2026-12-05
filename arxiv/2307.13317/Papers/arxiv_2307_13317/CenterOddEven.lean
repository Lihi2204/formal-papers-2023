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

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2307_13317.CenterOddTools

/-!
# Center of Generalized Pell Graphs $\Pi_{n,k}$ for Odd $k$ and Even $n$

This module establishes the odd-$k$, even-$n$ case of **Theorem 4.2** (`thm:center`,
`main.tex:588-603`) from `arXiv:2307.13317v2`:
$C(\Pi_{n,k}) = \Phi_n((k - 1)/2, (k + 1)/2)$ and $|C(\Pi_{n,k})| = (n + 4) 2^{n/2 - 2}$
(stated in $\mathbb{N}$ for all even $n \ge 2$, for $n \ge 4$, and literally in $\mathbb{Q}$).

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2307_13317

open SimpleGraph Finset

/-! ### 5. Odd $k$, Even $n$: $C(\Pi_{n,k}) = \Phi_n((k-1)/2, (k+1)/2)$ and Cardinality -/

private def aaPairCount {α : Type*} [DecidableEq α] (a : α) : List α → ℕ
  | [] => 0
  | [_] => 0
  | x :: y :: t => (if x = a ∧ y = a then 1 else 0) + aaPairCount a t

private def ValidPairs {α : Type*} (a b : α) : List α → Prop
  | [] => True
  | [_] => False
  | x :: y :: t => ((x = a ∧ y = a) ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a)) ∧ ValidPairs a b t

private def NoABPairs {α : Type*} (a b : α) : List α → Prop
  | [] => True
  | [_] => False
  | x :: y :: t => ((x = a ∧ y = a) ∨ (x = b ∧ y = a)) ∧ NoABPairs a b t

private def PhiList {α : Type*} (a b : α) : List α → Prop
  | [] => True
  | [_] => False
  | x :: y :: t =>
    ((x = a ∧ y = a) ∧ PhiList a b t) ∨
    ((x = a ∧ y = b) ∧ PhiList a b t) ∨
    ((x = b ∧ y = a) ∧ NoABPairs a b t)

private theorem validPairs_of_noABPairs {α : Type*} {a b : α} :
    ∀ {l : List α}, NoABPairs a b l → ValidPairs a b l
  | [], _ => trivial
  | [_], h => False.elim h
  | _ :: _ :: t, hl => by
    unfold NoABPairs at hl; unfold ValidPairs
    exact ⟨hl.1.elim Or.inl (fun h => Or.inr (Or.inr h)), validPairs_of_noABPairs hl.2⟩

private theorem count_validPairs {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b) :
    ∀ {l : List α}, ValidPairs a b l →
      l.count a = l.length / 2 + aaPairCount a l ∧ l.count b + aaPairCount a l = l.length / 2
  | [], _ => by simp [aaPairCount]
  | [_], h => False.elim h
  | x :: y :: t, hl => by
    unfold ValidPairs at hl
    have ⟨h1, h2⟩ := count_validPairs hab hl.2
    unfold aaPairCount
    have hlen : (x :: y :: t).length / 2 = t.length / 2 + 1 := by simp; omega
    rw [hlen]
    rcases hl.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [List.count_cons_self, List.count_cons_self,
        List.count_cons_of_ne hab, List.count_cons_of_ne hab]
      simp only [and_self, ↓reduceIte]; omega
    · rw [List.count_cons_self, List.count_cons_of_ne hab.symm,
        List.count_cons_of_ne hab, List.count_cons_self]
      simp only [hab.symm, and_false, ↓reduceIte]; omega
    · rw [List.count_cons_of_ne hab.symm, List.count_cons_self,
        List.count_cons_self, List.count_cons_of_ne hab]
      simp only [hab.symm, false_and, ↓reduceIte]; omega

private theorem maxDisjoint_noABPairs {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b) :
    ∀ {l : List α}, NoABPairs a b l →
      maxDisjoint a l = aaPairCount a l ∧ maxDisjoint a (a :: l) = aaPairCount a l
  | [], _ => by simp [aaPairCount]
  | [_], h => False.elim h
  | x :: y :: t, hl => by
    unfold NoABPairs at hl
    have ⟨h1, h2⟩ := maxDisjoint_noABPairs hab hl.2
    unfold aaPairCount
    rcases hl.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [maxDisjoint_cons_cons, maxDisjoint_cons_cons]; simp only [and_self, ↓reduceIte]; omega
    · rw [maxDisjoint_cons_of_ne hab.symm, maxDisjoint_cons_cons]
      simp only [hab.symm, and_false, false_and, ↓reduceIte, maxDisjoint_cons_of_ne hab.symm]
      omega

private theorem maxDisjoint_phiList {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b) :
    ∀ {l : List α}, PhiList a b l → maxDisjoint a l = aaPairCount a l
  | [], _ => by simp [aaPairCount]
  | [_], h => False.elim h
  | x :: y :: t, hl => by
    unfold PhiList at hl; unfold aaPairCount
    rcases hl with ⟨⟨rfl, rfl⟩, ht⟩ | ⟨⟨rfl, rfl⟩, ht⟩ | ⟨⟨rfl, rfl⟩, ht⟩
    · rw [maxDisjoint_cons_cons, maxDisjoint_phiList hab ht]; simp
    · rw [maxDisjoint_cons_cons]
      simp only [hab.symm, and_false, ↓reduceIte, maxDisjoint_cons_of_ne hab.symm,
        maxDisjoint_phiList hab ht, zero_add]
    · rw [maxDisjoint_cons_of_ne hab.symm]
      simp only [hab.symm, false_and, ↓reduceIte, zero_add]
      exact (maxDisjoint_noABPairs hab ht).2

private theorem aaPairCount_le_maxDisjoint_validPairs {α : Type*} [DecidableEq α] {a b : α}
    (hab : a ≠ b) :
    ∀ {l : List α}, ValidPairs a b l →
      aaPairCount a l ≤ maxDisjoint a l ∧
        (¬ NoABPairs a b l → aaPairCount a l + 1 ≤ maxDisjoint a (a :: l))
  | [], _ => by simp [aaPairCount, NoABPairs]
  | [_], h => False.elim h
  | x :: y :: t, hl => by
    unfold ValidPairs at hl
    have ⟨h1, h2⟩ := aaPairCount_le_maxDisjoint_validPairs hab hl.2
    unfold aaPairCount
    rcases hl.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [maxDisjoint_cons_cons, maxDisjoint_cons_cons]; simp only [and_self, ↓reduceIte]
      exact ⟨by omega, fun hnot => by
        have := h2 fun h => hnot (by unfold NoABPairs; exact ⟨Or.inl ⟨rfl, rfl⟩, h⟩); omega⟩
    · rw [maxDisjoint_cons_cons, maxDisjoint_cons_cons]
      simp only [and_self, hab.symm, and_false, ↓reduceIte, maxDisjoint_cons_of_ne hab.symm]
      exact ⟨by omega, fun _ => by omega⟩
    · rw [maxDisjoint_cons_of_ne hab.symm, maxDisjoint_cons_cons]
      simp only [hab.symm, false_and, and_false, ↓reduceIte, maxDisjoint_cons_of_ne hab.symm]
      have hle := maxDisjoint_le_cons y y t
      exact ⟨by omega, fun hnot => by
        have := h2 fun h => hnot (by unfold NoABPairs; exact ⟨Or.inr ⟨rfl, rfl⟩, h⟩); omega⟩

private theorem aaPairCount_add_one_le_maxDisjoint_of_not_phiList {α : Type*} [DecidableEq α]
    {a b : α} (hab : a ≠ b) :
    ∀ {l : List α}, ValidPairs a b l → ¬ PhiList a b l → aaPairCount a l + 1 ≤ maxDisjoint a l
  | [], _, hnot => (hnot trivial).elim
  | [_], h, _ => False.elim h
  | x :: y :: t, hl, hnot => by
    unfold ValidPairs at hl; unfold aaPairCount
    rcases hl.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [maxDisjoint_cons_cons]; simp only [and_self, ↓reduceIte]
      have := aaPairCount_add_one_le_maxDisjoint_of_not_phiList hab hl.2
        fun h => hnot (by unfold PhiList; exact Or.inl ⟨⟨rfl, rfl⟩, h⟩)
      omega
    · rw [maxDisjoint_cons_cons]
      simp only [hab.symm, and_false, ↓reduceIte, maxDisjoint_cons_of_ne hab.symm]
      have := aaPairCount_add_one_le_maxDisjoint_of_not_phiList hab hl.2
        fun h => hnot (by unfold PhiList; exact Or.inr (Or.inl ⟨⟨rfl, rfl⟩, h⟩))
      omega
    · rw [maxDisjoint_cons_of_ne hab.symm]; simp only [hab.symm, false_and, ↓reduceIte, zero_add]
      exact (aaPairCount_le_maxDisjoint_validPairs hab hl.2).2
        fun h => hnot (by unfold PhiList; exact Or.inr (Or.inr ⟨⟨rfl, rfl⟩, h⟩))

private theorem validPairs_iff_pairNormal {k : ℕ} (hk : 3 ≤ k) :
    ∀ {l : List (Fin (k + 1))}, Even l.length →
      (ValidPairs (⟨(k - 1) / 2, by omega⟩ : Fin (k + 1)) ⟨(k + 1) / 2, by omega⟩ l ↔
        PairNormal k l)
  | [], _ => by simp [ValidPairs]
  | [_], heven => by rcases heven with ⟨r, hr⟩; simp at hr; omega
  | _ :: _ :: t, heven => by
    have ht_even : Even t.length := by
      rcases heven with ⟨r, hr⟩; simp at hr; exact ⟨r - 1, by omega⟩
    unfold ValidPairs
    rw [pairNormal_cons_cons, validPairs_iff_pairNormal hk ht_even]
    simp only [Fin.ext_iff]

private theorem noABPairs_iff {α : Type*} {a b : α} (hab : a ≠ b) :
    ∀ {l : List α}, ValidPairs a b l →
      (NoABPairs a b l ↔
        ∀ i (hi : 2 * i + 1 < l.length), ¬ (l[2 * i]'(by omega) = a ∧ l[2 * i + 1]'hi = b))
  | [], _ => by simp [NoABPairs]
  | [_], h => False.elim h
  | x :: y :: t, hl => by
    unfold ValidPairs at hl; unfold NoABPairs
    rw [noABPairs_iff hab hl.2]
    constructor
    · rintro ⟨h0, ht⟩ i hi
      cases i with
      | zero =>
        simp only [Nat.mul_zero, zero_add, List.getElem_cons_zero, List.getElem_cons_succ]
        rcases h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rintro ⟨_, h⟩; exact hab h
        · rintro ⟨h, _⟩; exact hab h.symm
      | succ j => simpa [Nat.mul_succ, Nat.add_assoc] using ht j (by simp at hi; omega)
    · intro hall
      refine ⟨?_, fun j hj => by
        simpa [Nat.mul_succ, Nat.add_assoc] using hall (j + 1) (by simp; omega)⟩
      have h0 := hall 0 (by simp)
      simp only [Nat.mul_zero, zero_add, List.getElem_cons_zero, List.getElem_cons_succ] at h0
      rcases hl.1 with h | h | h
      · exact Or.inl h
      · exact (h0 h).elim
      · exact Or.inr h

private theorem phiList_iff_valid_noBA {α : Type*} {a b : α} (hab : a ≠ b) :
    ∀ {l : List α}, Even l.length →
      (PhiList a b l ↔
        ValidPairs a b l ∧
        ∀ i j (hij : i < j) (hj : 2 * j + 1 < l.length),
          ¬ (l[2 * i]'(by omega) = b ∧ l[2 * i + 1]'(by omega) = a ∧
             l[2 * j]'(by omega) = a ∧ l[2 * j + 1]'hj = b))
  | [], _ => by simp [PhiList, ValidPairs]
  | [_], hev => by rcases hev with ⟨r, hr⟩; simp at hr; omega
  | x :: y :: t', hev => by
    have htev : Even t'.length := by rcases hev with ⟨r, hr⟩; simp at hr; exact ⟨r - 1, by omega⟩
    unfold PhiList ValidPairs
    rw [phiList_iff_valid_noBA hab htev]
    constructor
    · rintro (⟨⟨rfl, rfl⟩, hvp, hno⟩ | ⟨⟨rfl, rfl⟩, hvp, hno⟩ | ⟨⟨rfl, rfl⟩, hnoab⟩)
      · refine ⟨⟨Or.inl ⟨rfl, rfl⟩, hvp⟩, fun i j hij hj => ?_⟩
        cases i with
        | zero => simp only [Nat.mul_zero, List.getElem_cons_zero]; rintro ⟨h, _⟩; exact hab h
        | succ i' =>
          cases j with
          | zero => omega
          | succ j' =>
            simpa [Nat.mul_succ, Nat.add_assoc] using hno i' j' (by omega) (by simp at hj; omega)
      · refine ⟨⟨Or.inr (Or.inl ⟨rfl, rfl⟩), hvp⟩, fun i j hij hj => ?_⟩
        cases i with
        | zero => simp only [Nat.mul_zero, List.getElem_cons_zero]; rintro ⟨h, _⟩; exact hab h
        | succ i' =>
          cases j with
          | zero => omega
          | succ j' =>
            simpa [Nat.mul_succ, Nat.add_assoc] using hno i' j' (by omega) (by simp at hj; omega)
      · have hvp := validPairs_of_noABPairs hnoab
        have hnoab' := (noABPairs_iff hab hvp).mp hnoab
        refine ⟨⟨Or.inr (Or.inr ⟨rfl, rfl⟩), hvp⟩, fun i j hij hj => ?_⟩
        cases j with
        | zero => omega
        | succ j' =>
          rintro ⟨_, _, h3, h4⟩
          exact hnoab' j' (by simp at hj; omega)
            ⟨by simpa [Nat.mul_succ, Nat.add_assoc] using h3,
             by simpa [Nat.mul_succ, Nat.add_assoc] using h4⟩
    · rintro ⟨⟨hxy, hvp⟩, hno⟩
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨⟨rfl, rfl⟩, hvp, fun i j hij hj => by
          simpa [Nat.mul_succ, Nat.add_assoc] using
            hno (i + 1) (j + 1) (by omega) (by simp; omega)⟩
      · exact Or.inr (Or.inl ⟨⟨rfl, rfl⟩, hvp, fun i j hij hj => by
          simpa [Nat.mul_succ, Nat.add_assoc] using
            hno (i + 1) (j + 1) (by omega) (by simp; omega)⟩)
      · refine Or.inr (Or.inr ⟨⟨rfl, rfl⟩, (noABPairs_iff hab hvp).mpr fun j hj ⟨h1, h2⟩ => ?_⟩)
        exact hno 0 (j + 1) (by omega) (by simp; omega)
          ⟨by simp, by simp, by simpa [Nat.mul_succ, Nat.add_assoc] using h1,
           by simpa [Nat.mul_succ, Nat.add_assoc] using h2⟩

private theorem phiList_iff_mem_phiSet {n k : ℕ} (hk : 3 ≤ k) (hko : Odd k) (hne : Even n)
    (t : KPellString n k) :
    PhiList (⟨(k - 1) / 2, by omega⟩ : Fin (k + 1)) ⟨(k + 1) / 2, by omega⟩ (List.ofFn t.1) ↔
      t ∈ phiSet n k ((k - 1) / 2) ((k + 1) / 2) := by
  have hab : (⟨(k - 1) / 2, by omega⟩ : Fin (k + 1)) ≠ ⟨(k + 1) / 2, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp only at this; rcases hko with ⟨r, rfl⟩; omega
  rw [phiList_iff_valid_noBA hab (by rw [List.length_ofFn]; exact hne),
    validPairs_iff_pairNormal hk (by rw [List.length_ofFn]; exact hne),
    pairNormal_iff_pairs (by rw [List.length_ofFn]; exact hne), mem_phiSet_iff]
  simp only [List.length_ofFn, List.getElem_ofFn, Fin.ext_iff]

/-- **Theorem 4.2 (Odd $k$, even $n$, center set)** (`thm:center`, `main.tex:593`):
For even $n \ge 2$ and odd $k \ge 2$,
$C(\Pi_{n,k}) = \Phi_n((k - 1)/2, (k + 1)/2)$. -/
theorem center_kPellGraph_odd_even {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) (hko : Odd k)
    (hne : Even n) :
    (kPellGraph n k).center = phiSet n k ((k - 1) / 2) ((k + 1) / 2) := by
  have hk3 : 3 ≤ k := by rcases hko with ⟨r, rfl⟩; omega
  let aF : Fin (k + 1) := ⟨(k - 1) / 2, by omega⟩
  let bF : Fin (k + 1) := ⟨(k + 1) / 2, by omega⟩
  have hab : aF ≠ bF := by
    intro h; have := congrArg Fin.val h; dsimp [aF, bF] at this; rcases hko with ⟨r, rfl⟩; omega
  ext t
  constructor
  · intro ht
    by_contra hnot
    by_cases hkmem : ∃ i : Fin n, (t.1 i).val = k
    · exact not_mem_center_of_mem_k_odd (by omega) hk hko hkmem ht
    · push Not at hkmem
      have hnok : ∀ i : Fin n, (t.1 i).val < k := fun i => by
        have := (t.1 i).isLt; have := hkmem i; omega
      by_cases hbad : ∃ i : Fin n,
          (t.1 i).val + 2 ≤ (k - 1) / 2 ∨ (k + 1) / 2 + 1 ≤ (t.1 i).val
      · exact not_mem_center_odd_of_bad_letter (by omega) hk hko hnok hbad ht
      · push Not at hbad
        have hcab : ∀ x ∈ List.ofFn t.1,
            x.val = (k - 3) / 2 ∨ x.val = (k - 1) / 2 ∨ x.val = (k + 1) / 2 := fun x hx => by
          rw [List.mem_ofFn] at hx; rcases hx with ⟨i, rfl⟩
          have := hbad i; have := hnok i; rcases hko with ⟨r, rfl⟩; omega
        by_cases hpn : PairNormal k (List.ofFn t.1)
        · have hvp : ValidPairs aF bF (List.ofFn t.1) :=
            (validPairs_iff_pairNormal hk3 (by rw [List.length_ofFn]; exact hne)).mpr hpn
          have hnotphi : ¬ PhiList aF bF (List.ofFn t.1) := by
            rwa [phiList_iff_mem_phiSet hk3 hko hne]
          have hmd := aaPairCount_add_one_le_maxDisjoint_of_not_phiList hab hvp hnotphi
          have ⟨hcnta, _⟩ := count_validPairs hab hvp
          have hu := (isKPellWord_iff t.1).mp t.2
          let w := kPellStringOfList (oddRadiusWitness k hk (List.ofFn t.1))
            (by rw [length_oddRadiusWitness hk hu, List.length_ofFn])
            (isKPellList_oddRadiusWitness hk hko hu)
          have hid := kPellListDist_oddRadiusWitness hk hko hu
          rw [List.length_ofFn] at hid hcnta
          have hdist : (kPellGraph n k).dist t w =
              kPellListDist k (List.ofFn t.1) (oddRadiusWitness k hk (List.ofFn t.1)) := by
            rw [dist_kPellGraph_eq_kPellListDist hk, ofFn_kPellStringOfList]
          have hgt : k * n / 2 < (kPellGraph n k).dist t w := by
            rw [hdist]
            rcases hne with ⟨m, rfl⟩; rcases hko with ⟨r, rfl⟩
            have hhalf : (2 * r + 1 + 1) / 2 = r + 1 := by omega
            have hm2 : (m + m) / 2 = m := by omega
            have hkn : (2 * r + 1) * (m + m) / 2 = (2 * r + 1) * m := by
              have : (2 * r + 1) * (m + m) = 2 * ((2 * r + 1) * m) := by ring
              rw [this, Nat.mul_div_right _ (by omega)]
            have hnr : (m + m) * (r + 1) = (2 * r + 1) * m + m := by ring
            rw [hhalf, hnr] at hid; rw [hm2] at hcnta; rw [hkn]
            dsimp only [aF] at hcnta hmd; omega
          exact not_mem_center_of_exists_dist_gt (by omega) hk ⟨w, hgt⟩ ht
        · let w := kPellStringOfList (pairWitness k hk3 (List.ofFn t.1))
            (by rw [length_pairWitness hk3, List.length_ofFn])
            (isKPellList_pairWitness hk3 (List.ofFn t.1))
          have hgt := (kPellListDist_pairWitness hk3 hko hcab).2 hpn
          rw [List.length_ofFn] at hgt
          have hdist : (kPellGraph n k).dist t w =
              kPellListDist k (List.ofFn t.1) (pairWitness k hk3 (List.ofFn t.1)) := by
            rw [dist_kPellGraph_eq_kPellListDist hk, ofFn_kPellStringOfList]
          exact not_mem_center_of_exists_dist_gt (by omega) hk ⟨w, by omega⟩ ht
  · intro ht
    rw [mem_center_kPellGraph_iff (by omega) hk]
    have hphi : PhiList aF bF (List.ofFn t.1) := (phiList_iff_mem_phiSet hk3 hko hne t).mpr ht
    have hpn : PairNormal k (List.ofFn t.1) := by
      rw [pairNormal_iff_pairs (by rw [List.length_ofFn]; exact hne)]
      simpa [List.length_ofFn, List.getElem_ofFn] using ((mem_phiSet_iff).mp ht).1
    have hvp : ValidPairs aF bF (List.ofFn t.1) :=
      (validPairs_iff_pairNormal hk3 (by rw [List.length_ofFn]; exact hne)).mpr hpn
    have hmd := maxDisjoint_phiList hab hphi
    have ⟨hcnta, hcntb⟩ := count_validPairs hab hvp
    rw [List.length_ofFn] at hcnta hcntb
    have hmemab : ∀ x ∈ List.ofFn t.1, x.val = (k - 1) / 2 ∨ x.val = (k + 1) / 2 := by
      intro x hx; rw [List.mem_ofFn] at hx; rcases hx with ⟨i, rfl⟩
      have hpair := ((mem_phiSet_iff).mp ht).1 (i.val / 2) (by rcases hne with ⟨m, rfl⟩; omega)
      by_cases he : i.val % 2 = 0
      · have hi : (⟨2 * (i.val / 2), by omega⟩ : Fin n) = i := Fin.ext (by dsimp only; omega)
        rw [hi] at hpair
        rcases hpair with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · exact Or.inl h
        · exact Or.inl h
        · exact Or.inr h
      · have hi : (⟨2 * (i.val / 2) + 1, by rcases hne with ⟨m, rfl⟩; omega⟩ : Fin n) = i :=
          Fin.ext (by dsimp only; omega)
        rw [hi] at hpair
        rcases hpair with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
        · exact Or.inl h
        · exact Or.inr h
        · exact Or.inl h
    intro u
    rw [dist_kPellGraph_eq_kPellListDist hk]
    have hbd := kPellListDist_le_of_mem_ab hk hko (t := List.ofFn t.1) (u := List.ofFn u.1)
      (by simp) ((isKPellWord_iff u.1).mp u.2) hmemab
    dsimp only [aF, bF] at hmd hcnta hcntb
    rcases hne with ⟨m, rfl⟩; rcases hko with ⟨r, rfl⟩
    have hm2 : (m + m) / 2 = m := by omega
    have ha : (2 * r + 1 - 1) / 2 = r := by omega
    have hb : (2 * r + 1 + 1) / 2 = r + 1 := by omega
    have hkn : (2 * r + 1) * (m + m) / 2 = (2 * r + 1) * m := by
      have : (2 * r + 1) * (m + m) = 2 * ((2 * r + 1) * m) := by ring
      rw [this, Nat.mul_div_right _ (by omega)]
    rw [hm2] at hcnta hcntb
    set q := aaPairCount (⟨(2 * r + 1 - 1) / 2, by omega⟩ : Fin (2 * r + 1 + 1)) (List.ofFn t.1)
    set ca := (List.ofFn t.1).count (⟨(2 * r + 1 - 1) / 2, by omega⟩ : Fin (2 * r + 1 + 1))
    set cb := (List.ofFn t.1).count (⟨(2 * r + 1 + 1) / 2, by omega⟩ : Fin (2 * r + 1 + 1))
    set md := maxDisjoint (⟨(2 * r + 1 - 1) / 2, by omega⟩ : Fin (2 * r + 1 + 1)) (List.ofFn t.1)
    have hcalc : ca * ((2 * r + 1 - 1) / 2) + cb * ((2 * r + 1 + 1) / 2) + md =
        (2 * r + 1) * m := by
      rw [hmd, hcnta, ha, hb]
      calc (m + q) * r + cb * (r + 1) + q
          = (m + (cb + q)) * r + (cb + q) := by ring
        _ = (2 * r + 1) * m := by rw [hcntb]; ring
    rw [hkn, ← hcalc]; exact hbd

private def phiCodeSet (m : ℕ) : Set (Fin m → Fin 3) :=
  {f | ∀ i j : Fin m, i < j → ¬ (f i = 2 ∧ f j = 1)}

private theorem card_phiCodeSet (m : ℕ) (hm : 1 ≤ m) :
    Nat.card (phiCodeSet m) = (m + 2) * 2 ^ (m - 1) := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      have he : phiCodeSet 1 ≃ Fin 3 :=
        { toFun := fun f => f.1 0
          invFun := fun c => ⟨fun _ => c, fun i j hij => by fin_cases i; fin_cases j; omega⟩
          left_inv := fun f => Subtype.ext (funext fun i => by fin_cases i; rfl)
          right_inv := fun _ => rfl }
      rw [Nat.card_congr he, Nat.card_eq_fintype_card]; simp
    | succ m' =>
      let m := m' + 1
      let e : phiCodeSet (m + 1) ≃ (phiCodeSet m ⊕ phiCodeSet m) ⊕ (Fin m → Bool) :=
        { toFun := fun f =>
            if f.1 0 = 0 then
              Sum.inl (Sum.inl ⟨fun i => f.1 i.succ, fun i j hij =>
                f.2 i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij)⟩)
            else if f.1 0 = 1 then
              Sum.inl (Sum.inr ⟨fun i => f.1 i.succ, fun i j hij =>
                f.2 i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij)⟩)
            else Sum.inr fun i => decide (f.1 i.succ = 2)
          invFun := fun s => match s with
            | Sum.inl (Sum.inl g) =>
              ⟨Fin.cons 0 g.1, fun i j hij => by
                rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
                · simp
                · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
                  · exact (Fin.not_lt_zero _ hij).elim
                  · exact g.2 i' j' (Fin.succ_lt_succ_iff.mp hij)⟩
            | Sum.inl (Sum.inr g) =>
              ⟨Fin.cons 1 g.1, fun i j hij => by
                rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
                · simp
                · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
                  · exact (Fin.not_lt_zero _ hij).elim
                  · exact g.2 i' j' (Fin.succ_lt_succ_iff.mp hij)⟩
            | Sum.inr h =>
              ⟨Fin.cons 2 (fun i => if h i then 2 else 0), fun i j hij => by
                rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
                · exact (Fin.not_lt_zero _ hij).elim
                · simp only [Fin.cons_succ]; rintro ⟨_, hj1⟩
                  cases hj' : h j' with
                  | true =>
                    simp only [hj', ↓reduceIte] at hj1
                    exact (by decide : (2 : Fin 3) ≠ 1) hj1
                  | false =>
                    simp only [hj', Bool.false_eq_true, ↓reduceIte] at hj1
                    exact (by decide : (0 : Fin 3) ≠ 1) hj1⟩
          left_inv := fun f => by
            apply Subtype.ext; funext i
            by_cases h0 : f.1 0 = 0
            · simp only [h0, ↓reduceIte]
              rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩ <;> simp [h0]
            · by_cases h1 : f.1 0 = 1
              · simp only [h1, ↓reduceIte]
                rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩ <;> simp [h1]
              · simp only [h0, h1, ↓reduceIte]
                have h2 : f.1 0 = 2 := by
                  have hlt := (f.1 0).isLt
                  have h0' : (f.1 0).val ≠ 0 := fun h => h0 (Fin.ext h)
                  have h1' : (f.1 0).val ≠ 1 := fun h => h1 (Fin.ext h)
                  exact Fin.ext (by omega)
                rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
                · simpa using h2.symm
                · simp only [Fin.cons_succ]
                  have hne1 : f.1 j.succ ≠ 1 := fun hj1 =>
                    f.2 0 j.succ (Fin.succ_pos j) ⟨h2, hj1⟩
                  by_cases hj2 : f.1 j.succ = 2
                  · simp [hj2]
                  · simp only [hj2, decide_false, Bool.false_eq_true, ↓reduceIte]
                    have hlt := (f.1 j.succ).isLt
                    have hne1' : (f.1 j.succ).val ≠ 1 := fun h => hne1 (Fin.ext h)
                    have hne2' : (f.1 j.succ).val ≠ 2 := fun h => hj2 (Fin.ext h)
                    exact Fin.ext (by omega)
          right_inv := fun s => by
            cases s with
            | inl s' => cases s' <;> simp
            | inr h =>
              simp only [Fin.cons_zero]
              have h20 : (2 : Fin 3) ≠ 0 := by decide
              have h21 : (2 : Fin 3) ≠ 1 := by decide
              simp only [h20, h21, ↓reduceIte]
              congr 1; funext i; cases hi : h i <;> simp [hi] }
      have : Finite (phiCodeSet m) := Subtype.finite
      rw [Nat.card_congr e, Nat.card_sum, Nat.card_sum,
        Nat.card_eq_fintype_card (α := Fin m → Bool),
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ih (by omega)]
      have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
        have hm1 : m = (m - 1) + 1 := by omega
        conv_lhs => rw [hm1]; rw [pow_succ, mul_comm]
      have hsub : m + 1 - 1 = m := by omega
      rw [hsub]
      calc (m + 2) * 2 ^ (m - 1) + (m + 2) * 2 ^ (m - 1) + 2 ^ m
          = (m + 2) * (2 * 2 ^ (m - 1)) + 2 ^ m := by ring
        _ = (m + 2) * 2 ^ m + 2 ^ m := by rw [← hpow]
        _ = (m + 1 + 2) * 2 ^ m := by ring

private def phiSetEquivPhiCodeSet {n k : ℕ} (hk : 3 ≤ k) (hko : Odd k) (hne : Even n) :
    phiSet n k ((k - 1) / 2) ((k + 1) / 2) ≃ phiCodeSet (n / 2) where
  toFun t :=
    ⟨fun i =>
      if (t.1.1 ⟨2 * i.val, by rcases hne with ⟨m, rfl⟩; omega⟩).val = (k + 1) / 2 then 2
      else if (t.1.1 ⟨2 * i.val + 1, by rcases hne with ⟨m, rfl⟩; omega⟩).val = (k + 1) / 2 then 1
      else 0,
      fun i j hij ⟨hi2, hj1⟩ => by
        have hab : (k - 1) / 2 ≠ (k + 1) / 2 := by rcases hko with ⟨r, rfl⟩; omega
        have hi_lt : 2 * i.val + 1 < n := by rcases hne with ⟨m, rfl⟩; omega
        have hj_lt : 2 * j.val + 1 < n := by rcases hne with ⟨m, rfl⟩; omega
        have hpi := ((mem_phiSet_iff).mp t.2).1 i.val hi_lt
        have hpj := ((mem_phiSet_iff).mp t.2).1 j.val hj_lt
        have hix : (t.1.1 ⟨2 * i.val, by omega⟩).val = (k + 1) / 2 := by
          by_contra hne'; simp only [hne', ↓reduceIte] at hi2
          by_cases h1 : (t.1.1 ⟨2 * i.val + 1, hi_lt⟩).val = (k + 1) / 2
          · simp only [h1, ↓reduceIte] at hi2; exact (by decide : (1 : Fin 3) ≠ 2) hi2
          · simp only [h1, ↓reduceIte] at hi2; exact (by decide : (0 : Fin 3) ≠ 2) hi2
        have hiy : (t.1.1 ⟨2 * i.val + 1, hi_lt⟩).val = (k - 1) / 2 := by
          rcases hpi with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;> [omega; omega; exact h]
        have hjx_ne : (t.1.1 ⟨2 * j.val, by omega⟩).val ≠ (k + 1) / 2 := fun h => by
          simp only [h, ↓reduceIte] at hj1; exact (by decide : (2 : Fin 3) ≠ 1) hj1
        have hjy : (t.1.1 ⟨2 * j.val + 1, hj_lt⟩).val = (k + 1) / 2 := by
          by_contra hne'; simp only [hjx_ne, hne', ↓reduceIte] at hj1
          exact (by decide : (0 : Fin 3) ≠ 1) hj1
        have hjx : (t.1.1 ⟨2 * j.val, by omega⟩).val = (k - 1) / 2 := by
          rcases hpj with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> [exact h; exact h; exact (hjx_ne h).elim]
        exact ((mem_phiSet_iff).mp t.2).2 i.val j.val hij hj_lt ⟨hix, hiy, hjx, hjy⟩⟩
  invFun f :=
    ⟨⟨fun r =>
      let p := f.1 ⟨r.val / 2, by rcases hne with ⟨m, rfl⟩; omega⟩
      if r.val % 2 = 0 then
        if p = 2 then ⟨(k + 1) / 2, by omega⟩ else ⟨(k - 1) / 2, by omega⟩
      else
        if p = 1 then ⟨(k + 1) / 2, by omega⟩ else ⟨(k - 1) / 2, by omega⟩,
      (isKPellWord_iff _).mpr (isKPellList_of_forall_lt fun x hx => by
        rw [List.mem_ofFn] at hx; rcases hx with ⟨r, rfl⟩
        by_cases he : r.val % 2 = 0
        · simp only [he, ↓reduceIte]
          by_cases h2 : f.1 ⟨r.val / 2, by rcases hne with ⟨m, rfl⟩; omega⟩ = 2 <;>
            simp [h2] <;> omega
        · simp only [he, ↓reduceIte]
          by_cases h1 : f.1 ⟨r.val / 2, by rcases hne with ⟨m, rfl⟩; omega⟩ = 1 <;>
            simp [h1] <;> omega)⟩,
      (mem_phiSet_iff).mpr ⟨fun i hi => by
        have h2e : 2 * i % 2 = 0 := by omega
        have h2o : (2 * i + 1) % 2 ≠ 0 := by omega
        have hi' : i < n / 2 := by rcases hne with ⟨m, rfl⟩; omega
        have heq1 : (⟨2 * i / 2, by rcases hne with ⟨m, rfl⟩; omega⟩ : Fin (n / 2)) = ⟨i, hi'⟩ :=
          Fin.ext (by dsimp only; omega)
        have heq2 : (⟨(2 * i + 1) / 2, by rcases hne with ⟨m, rfl⟩; omega⟩ : Fin (n / 2)) =
            ⟨i, hi'⟩ := Fin.ext (by dsimp only; omega)
        dsimp only; simp only [h2e, h2o, ↓reduceIte, heq1, heq2]
        by_cases h2 : f.1 ⟨i, hi'⟩ = 2
        · have h21 : (2 : Fin 3) ≠ 1 := by decide
          simp [h2, h21]
        · by_cases h1 : f.1 ⟨i, hi'⟩ = 1 <;> simp [h1, h2],
        fun i j hij hj => by
          have hab : (k - 1) / 2 ≠ (k + 1) / 2 := by rcases hko with ⟨r, rfl⟩; omega
          have h2ie : 2 * i % 2 = 0 := by omega
          have h2jo : (2 * j + 1) % 2 ≠ 0 := by omega
          have hi' : i < n / 2 := by rcases hne with ⟨m, rfl⟩; omega
          have hj' : j < n / 2 := by rcases hne with ⟨m, rfl⟩; omega
          have heq1 : (⟨2 * i / 2, by rcases hne with ⟨m, rfl⟩; omega⟩ : Fin (n / 2)) = ⟨i, hi'⟩ :=
            Fin.ext (by dsimp only; omega)
          have heq2 : (⟨(2 * j + 1) / 2, by rcases hne with ⟨m, rfl⟩; omega⟩ : Fin (n / 2)) =
              ⟨j, hj'⟩ := Fin.ext (by dsimp only; omega)
          rintro ⟨h1, _, _, h4⟩
          simp only [h2ie, h2jo, ↓reduceIte, heq1, heq2] at h1 h4
          have hf1 : f.1 ⟨i, hi'⟩ = 2 := by
            by_contra hne2; simp only [hne2, ↓reduceIte] at h1; exact hab h1
          have hf4 : f.1 ⟨j, hj'⟩ = 1 := by
            by_contra hne1; simp only [hne1, ↓reduceIte] at h4; exact hab h4
          exact f.2 ⟨i, hi'⟩ ⟨j, hj'⟩ hij ⟨hf1, hf4⟩⟩⟩
  left_inv t := by
    have hab : (k - 1) / 2 ≠ (k + 1) / 2 := by rcases hko with ⟨r, rfl⟩; omega
    apply Subtype.ext; apply Subtype.ext; funext r; apply Fin.ext
    have hr' : 2 * (r.val / 2) + 1 < n := by rcases hne with ⟨m, rfl⟩; omega
    have hp := ((mem_phiSet_iff).mp t.2).1 (r.val / 2) hr'
    dsimp only
    by_cases he : r.val % 2 = 0
    · have hreq : (⟨2 * (r.val / 2), by omega⟩ : Fin n) = r := Fin.ext (by dsimp only; omega)
      have hrv : (t.1.1 ⟨2 * (r.val / 2), by omega⟩).val = (t.1.1 r).val :=
        congrArg (fun x => (t.1.1 x).val) hreq
      simp only [he, ↓reduceIte]
      rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp [h1, h2, hab, ← hrv]
    · have hreq : (⟨2 * (r.val / 2) + 1, hr'⟩ : Fin n) = r := Fin.ext (by dsimp only; omega)
      have hrv : (t.1.1 ⟨2 * (r.val / 2) + 1, hr'⟩).val = (t.1.1 r).val :=
        congrArg (fun x => (t.1.1 x).val) hreq
      simp only [he, ↓reduceIte]
      rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp [h1, h2, hab, ← hrv]
  right_inv f := by
    have hab : (k - 1) / 2 ≠ (k + 1) / 2 := by rcases hko with ⟨r, rfl⟩; omega
    apply Subtype.ext; funext i
    have h2e : 2 * i.val % 2 = 0 := by omega
    have h2o : (2 * i.val + 1) % 2 ≠ 0 := by omega
    have heq1 : (⟨2 * i.val / 2, by rcases hne with ⟨m, rfl⟩; omega⟩ : Fin (n / 2)) = i :=
      Fin.ext (by dsimp only; omega)
    have heq2 : (⟨(2 * i.val + 1) / 2, by rcases hne with ⟨m, rfl⟩; omega⟩ : Fin (n / 2)) = i :=
      Fin.ext (by dsimp only; omega)
    dsimp only; simp only [h2e, h2o, ↓reduceIte, heq1, heq2]
    by_cases h2 : f.1 i = 2
    · simp [h2]
    · by_cases h1 : f.1 i = 1
      · simp [h1, hab]
      · have h0 : f.1 i = 0 := by
          have hlt := (f.1 i).isLt
          have h1' : (f.1 i).val ≠ 1 := fun h => h1 (Fin.ext h)
          have h2' : (f.1 i).val ≠ 2 := fun h => h2 (Fin.ext h)
          exact Fin.ext (by omega)
        simp [h0, hab]

/-- **Theorem 4.2 (Odd $k$, even $n$, cardinality in $\mathbb{N}$ for all even $n \ge 2$)**
(`thm:center`, `main.tex:599`): $|C(\Pi_{n,k})| = (n / 2 + 2) 2^{n/2 - 1}$. -/
theorem ncard_center_kPellGraph_odd_even_nat {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) (hko : Odd k)
    (hne : Even n) :
    (kPellGraph n k).center.ncard = (n / 2 + 2) * 2 ^ (n / 2 - 1) := by
  have hk3 : 3 ≤ k := by rcases hko with ⟨r, rfl⟩; omega
  rw [center_kPellGraph_odd_even hn hk hko hne, ← Nat.card_coe_set_eq,
    Nat.card_congr (phiSetEquivPhiCodeSet hk3 hko hne), card_phiCodeSet (n / 2) (by omega)]

/-- **Theorem 4.2 (Odd $k$, even $n \ge 4$, cardinality in $\mathbb{N}$)** (`thm:center`,
`main.tex:599`): $|C(\Pi_{n,k})| = (n + 4) 2^{n/2 - 2}$. -/
theorem ncard_center_kPellGraph_odd_even {n k : ℕ} (hn : 4 ≤ n) (hk : 2 ≤ k) (hko : Odd k)
    (hne : Even n) :
    (kPellGraph n k).center.ncard = (n + 4) * 2 ^ (n / 2 - 2) := by
  rw [ncard_center_kPellGraph_odd_even_nat (by omega) hk hko hne]
  have hpow : 2 ^ (n / 2 - 1) = 2 * 2 ^ (n / 2 - 2) := by
    have h1 : n / 2 - 1 = (n / 2 - 2) + 1 := by omega
    rw [h1, pow_succ, mul_comm]
  have h2n : 2 * (n / 2 + 2) = n + 4 := by rcases hne with ⟨m, rfl⟩; omega
  rw [hpow, ← mul_assoc, mul_comm (n / 2 + 2) 2, h2n]

/-- **Theorem 4.2 (Odd $k$, even $n \ge 2$, literal formula in $\mathbb{Q}$)** (`thm:center`,
`main.tex:599`): $|C(\Pi_{n,k})| = (n + 4) 2^{n/2 - 2}$ (including $n = 2$, where
$6 \cdot 2^{-1} = 3$). -/
theorem ncard_center_kPellGraph_odd_even_rat {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) (hko : Odd k)
    (hne : Even n) :
    ((kPellGraph n k).center.ncard : ℚ) = ((n : ℚ) + 4) * (2 : ℚ) ^ ((n / 2 : ℤ) - 2) := by
  rw [ncard_center_kPellGraph_odd_even_nat hn hk hko hne]
  rcases hne with ⟨m, rfl⟩
  have hm1 : 1 ≤ m := by omega
  have hdivN : (m + m) / 2 = m := by omega
  have hdivZ : (((m + m : ℕ) : ℤ) / 2) = (m : ℤ) := by omega
  rw [hdivN, hdivZ]
  have hcast : (((m + 2) * 2 ^ (m - 1) : ℕ) : ℚ) = ((m : ℚ) + 2) * (2 : ℚ) ^ (m - 1) := by
    push_cast; ring
  have hnm : (((m + m : ℕ) : ℚ) + 4) = 2 * ((m : ℚ) + 2) := by push_cast; ring
  rw [hcast, hnm]
  have hzpow : (2 : ℚ) * (2 : ℚ) ^ ((m : ℤ) - 2) = (2 : ℚ) ^ (m - 1) := by
    have hexp : (m : ℤ) - 2 + 1 = ((m - 1 : ℕ) : ℤ) := by omega
    rw [← zpow_natCast (2 : ℚ) (m - 1), ← hexp, zpow_add_one₀ (by norm_num : (2 : ℚ) ≠ 0),
      mul_comm]
  calc ((m : ℚ) + 2) * (2 : ℚ) ^ (m - 1)
      = ((m : ℚ) + 2) * ((2 : ℚ) * (2 : ℚ) ^ ((m : ℤ) - 2)) := by rw [hzpow]
    _ = 2 * ((m : ℚ) + 2) * (2 : ℚ) ^ ((m : ℤ) - 2) := by ring


end Papers.arxiv_2307_13317
