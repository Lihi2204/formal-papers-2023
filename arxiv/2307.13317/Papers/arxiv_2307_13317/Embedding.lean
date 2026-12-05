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

public import Papers.arxiv_2307_13317.GraphDefs
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph

/-!
# Isometric Hypercube Embedding of Generalized Pell Graphs $\Pi_{n,k}$

This module constructs the canonical embedding
$\varphi' : \Pi_{n,k} \to \Gamma_{(2k-2)n} \subseteq Q_{(2k-2)n}$ and its trailing-zero-deleted
restriction $\varphi : \Pi_{n,k} \hookrightarrow \Gamma_{(2k-2)n-1}$ (`arXiv:2307.13317v2`),
proving:
- **Proposition 5.8** (`prop:subgraph-fib`, `main.tex:1014-1017`): $\Pi_{n,k}$ embeds as an induced
  subgraph into $\Gamma_{(2k-2)n - 1}$ for all $n \ge 1, k \ge 2$.
- **Exact Hamming isometry**: $d_{\Pi_{n,k}}(u, v) = d_H(\varphi'(u), \varphi'(v))$.
-/

public section

namespace Papers.arxiv_2307_13317

open SimpleGraph Finset

/-! ### 1. List-Level Hamming Distance -/

/-- Hamming distance between two lists of Booleans of equal length. -/
def listHammingDist : List Bool → List Bool → ℕ
  | [], [] => 0
  | a :: as, b :: bs => (if a ≠ b then 1 else 0) + listHammingDist as bs
  | _, _ => 0

@[simp] theorem listHammingDist_nil : listHammingDist [] [] = 0 := by unfold listHammingDist; rfl

theorem listHammingDist_cons (a b : Bool) (as bs : List Bool) :
    listHammingDist (a :: as) (b :: bs) =
      (if a ≠ b then 1 else 0) + listHammingDist as bs := by
  conv_lhs => unfold listHammingDist

theorem listHammingDist_self (l : List Bool) : listHammingDist l l = 0 := by
  induction l with
  | nil => simp
  | cons a t ih => rw [listHammingDist_cons, ih]; simp

theorem listHammingDist_comm (l₁ l₂ : List Bool) :
    listHammingDist l₁ l₂ = listHammingDist l₂ l₁ := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> simp [listHammingDist]
  | cons a t ih =>
    cases l₂ with
    | nil => simp [listHammingDist]
    | cons b s =>
      rw [listHammingDist_cons, listHammingDist_cons, ih s]
      by_cases h : a = b <;> simp [h, ne_comm]

theorem listHammingDist_append {l₁ l₂ r₁ r₂ : List Bool} (h : l₁.length = l₂.length) :
    listHammingDist (l₁ ++ r₁) (l₂ ++ r₂) =
      listHammingDist l₁ l₂ + listHammingDist r₁ r₂ := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> simp_all
  | cons a t ih =>
    cases l₂ with
    | nil => simp at h
    | cons b s =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      rw [List.cons_append, List.cons_append, listHammingDist_cons, listHammingDist_cons,
        ih h, add_assoc]

theorem listHammingDist_eq_zero_iff {l₁ l₂ : List Bool} (h : l₁.length = l₂.length) :
    listHammingDist l₁ l₂ = 0 ↔ l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> simp_all
  | cons a t ih =>
    cases l₂ with
    | nil => simp at h
    | cons b s =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      rw [listHammingDist_cons, Nat.add_eq_zero_iff, ih h, List.cons.injEq]
      by_cases hab : a = b <;> simp [hab]

theorem listHammingDist_ofFn {m : ℕ} (f g : Fin m → Bool) :
    listHammingDist (List.ofFn f) (List.ofFn g) = hammingDist f g := by
  induction m with
  | zero => simp [hammingDist]
  | succ m ih =>
    rw [List.ofFn_succ, List.ofFn_succ, listHammingDist_cons, ih]
    simp only [hammingDist, Fin.sum_univ_succ, Finset.card_filter]

/-! ### 2. Block Encoding `singleBlock`, `kkBlock`, and `phiPrimeList` -/

/-- The `(2k - 2)`-bit block encoding a single letter `a ∈ {0, ..., k - 1}`:
`(10)^(k - 1 - a) 0^(2a)`. -/
def singleBlock (k a : ℕ) : List Bool :=
  List.ofFn fun j : Fin (2 * k - 2) => decide (j.val % 2 = 0 ∧ j.val / 2 < k - 1 - a)

theorem singleBlock_def (k a : ℕ) :
    singleBlock k a =
      List.ofFn fun j : Fin (2 * k - 2) => decide (j.val % 2 = 0 ∧ j.val / 2 < k - 1 - a) := by
  unfold singleBlock; rfl

/-- The `(4k - 4)`-bit block encoding the pair `kk`: `01 0^(4k - 6)`. -/
def kkBlock (k : ℕ) : List Bool :=
  List.ofFn fun j : Fin (4 * k - 4) => decide (j.val = 1)

/-- The first half of `kkBlock k` (length `2k - 2`): `01 0^(2k - 4)`. -/
def kkBlockHead (k : ℕ) : List Bool :=
  List.ofFn fun j : Fin (2 * k - 2) => decide (j.val = 1)

theorem kkBlockHead_def (k : ℕ) :
    kkBlockHead k = List.ofFn fun j : Fin (2 * k - 2) => decide (j.val = 1) := by
  unfold kkBlockHead; rfl

@[simp] theorem length_singleBlock (k a : ℕ) : (singleBlock k a).length = 2 * k - 2 := by
  simp [singleBlock]

@[simp] theorem length_kkBlock (k : ℕ) : (kkBlock k).length = 4 * k - 4 := by
  simp [kkBlock]

@[simp] theorem length_kkBlockHead (k : ℕ) : (kkBlockHead k).length = 2 * k - 2 := by
  simp [kkBlockHead]

theorem kkBlock_eq_append {k : ℕ} (hk : 2 ≤ k) :
    kkBlock k = kkBlockHead k ++ singleBlock k (k - 1) := by
  apply List.ext_getElem
  · simp; omega
  · intro j hj₁ hj₂
    simp only [kkBlock, kkBlockHead, singleBlock, List.getElem_append, List.length_ofFn,
      List.getElem_ofFn]
    split_ifs with hlt
    · rfl
    · simp only [Nat.sub_self, Nat.not_lt_zero, and_false, decide_false, decide_eq_false_iff_not]
      omega

theorem listHammingDist_singleBlock_singleBlock {k a b : ℕ} (hk : 2 ≤ k) (ha : a < k)
    (hb : b < k) :
    listHammingDist (singleBlock k a) (singleBlock k b) = (a - b) + (b - a) := by
  unfold singleBlock
  rw [listHammingDist_ofFn]
  simp only [hammingDist, ne_eq, decide_eq_decide]
  wlog hab : a ≤ b generalizing a b
  · have hba : b ≤ a := by omega
    have hsym := this hb ha hba
    rw [add_comm] at hsym
    convert hsym using 2
    ext j
    simp [iff_comm]
  have hdist : (a - b) + (b - a) = b - a := by omega
  rw [hdist]
  have heq :
      (Finset.univ.filter fun j : Fin (2 * k - 2) =>
        ¬ ((j.val % 2 = 0 ∧ j.val / 2 < k - 1 - a) ↔
           (j.val % 2 = 0 ∧ j.val / 2 < k - 1 - b))) =
      (Finset.Ico (k - 1 - b) (k - 1 - a)).attach.image
        (fun t => (⟨2 * t.1, by have := (Finset.mem_Ico.mp t.2).2; omega⟩ : Fin (2 * k - 2))) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
      true_and]
    constructor
    · intro h
      have heven : j.val % 2 = 0 := by
        by_contra hne; apply h; simp [hne]
      have hmem : j.val / 2 ∈ Finset.Ico (k - 1 - b) (k - 1 - a) := by
        rw [Finset.mem_Ico]
        by_contra hnot
        apply h
        simp only [heven, true_and]
        omega
      exact ⟨⟨j.val / 2, hmem⟩, Fin.ext (by dsimp only; omega)⟩
    · rintro ⟨t, rfl⟩
      dsimp only
      have ⟨ht1, ht2⟩ := Finset.mem_Ico.mp t.2
      have h1 : 2 * t.1 % 2 = 0 := by omega
      have h2 : 2 * t.1 / 2 = t.1 := by omega
      simp only [h1, h2, true_and]
      omega
  rw [heq, Finset.card_image_of_injOn]
  · rw [Finset.card_attach, Nat.card_Ico]; omega
  · intro x _ y _ hxy
    have := congrArg Fin.val hxy
    dsimp only at this
    exact Subtype.ext (by omega)

theorem listHammingDist_kkBlockHead_singleBlock {k a : ℕ} (hk : 2 ≤ k) (ha : a < k) :
    listHammingDist (kkBlockHead k) (singleBlock k a) = 1 + (k - 1 - a) := by
  unfold kkBlockHead singleBlock
  rw [listHammingDist_ofFn]
  simp only [hammingDist, ne_eq, decide_eq_decide]
  let S : Finset (Fin (2 * k - 2)) :=
    (Finset.range (k - 1 - a)).attach.image fun t =>
      (⟨2 * t.1, by have := Finset.mem_range.mp t.2; omega⟩ : Fin (2 * k - 2))
  have h1 : (⟨1, by omega⟩ : Fin (2 * k - 2)) ∉ S := by
    simp only [S, Finset.mem_image, Finset.mem_attach, true_and, not_exists]
    intro t h
    have := congrArg Fin.val h
    dsimp only at this
    omega
  have heq :
      (Finset.univ.filter fun j : Fin (2 * k - 2) =>
        ¬ (j.val = 1 ↔ j.val % 2 = 0 ∧ j.val / 2 < k - 1 - a)) =
      insert (⟨1, by omega⟩ : Fin (2 * k - 2)) S := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, S,
      Finset.mem_image, Finset.mem_attach, true_and]
    constructor
    · intro h
      by_cases hj1 : j.val = 1
      · left; exact Fin.ext hj1
      · right
        have heven : j.val % 2 = 0 := by
          by_contra hne; apply h; simp [hj1, hne]
        have hlt : j.val / 2 < k - 1 - a := by
          by_contra hge; apply h; simp [hj1, heven, hge]
        exact ⟨⟨j.val / 2, Finset.mem_range.mpr hlt⟩, Fin.ext (by dsimp only; omega)⟩
    · rintro (rfl | ⟨t, rfl⟩)
      · simp
      · dsimp only
        have ht := Finset.mem_range.mp t.2
        have hne1 : 2 * t.1 ≠ 1 := by omega
        have hmod : 2 * t.1 % 2 = 0 := by omega
        have hdiv : 2 * t.1 / 2 = t.1 := by omega
        simp [hne1, hmod, hdiv, ht]
  rw [heq, Finset.card_insert_of_notMem h1]
  have hScard : S.card = k - 1 - a := by
    rw [Finset.card_image_of_injOn]
    · simp
    · intro x _ y _ hxy
      have := congrArg Fin.val hxy
      dsimp only at this
      exact Subtype.ext (by omega)
  rw [hScard, add_comm]

/-- Recursive list encoding $\varphi'$ of a generalized Pell list into
`(2k - 2) * l.length` bits. -/
def phiPrimeList (k : ℕ) : List (Fin (k + 1)) → List Bool
  | [] => []
  | a :: l =>
    if a.val < k then
      singleBlock k a.val ++ phiPrimeList k l
    else match l with
      | [] => []
      | _ :: l' => kkBlock k ++ phiPrimeList k l'

@[simp] theorem phiPrimeList_nil (k : ℕ) : phiPrimeList k [] = [] := by unfold phiPrimeList; rfl

theorem phiPrimeList_cons_of_lt {k : ℕ} {a : Fin (k + 1)} (ha : a.val < k)
    (l : List (Fin (k + 1))) :
    phiPrimeList k (a :: l) = singleBlock k a.val ++ phiPrimeList k l := by
  conv_lhs => unfold phiPrimeList
  simp [ha]

theorem phiPrimeList_cons_k_cons {k : ℕ} (b : Fin (k + 1)) (l : List (Fin (k + 1))) :
    phiPrimeList k (⟨k, Nat.lt_succ_self k⟩ :: b :: l) = kkBlock k ++ phiPrimeList k l := by
  conv_lhs => unfold phiPrimeList
  simp

theorem length_phiPrimeList {k : ℕ} (hk : 2 ≤ k) {l : List (Fin (k + 1))}
    (hl : IsKPellList k l) :
    (phiPrimeList k l).length = (2 * k - 2) * l.length := by
  generalize hn : l.length = n
  induction n using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    match l with
    | [] => simp at hn ⊢; omega
    | a :: t =>
      by_cases ha : a.val < k
      · rw [isKPellList_cons_of_lt ha] at hl
        rw [phiPrimeList_cons_of_lt ha, List.length_append, length_singleBlock,
          ih t.length (by simp at hn; omega) hl rfl]
        have hlen : n = t.length + 1 := by rw [← hn]; simp
        rw [hlen, Nat.mul_add, mul_one, add_comm]
      · have hak : a = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by have := a.isLt; dsimp only; omega)
        subst hak
        match t with
        | [] => exact (isKPellList_cons_k_nil k hl).elim
        | b :: t' =>
          rw [isKPellList_cons_k_cons] at hl
          rw [phiPrimeList_cons_k_cons, List.length_append, length_kkBlock,
            ih t'.length (by simp at hn; omega) hl.2 rfl]
          have hlen : n = t'.length + 2 := by rw [← hn]; simp
          rw [hlen, Nat.mul_add, add_comm]
          congr 1; omega

private theorem getElem_singleBlock {k a j : ℕ} (hj : j < 2 * k - 2) :
    (singleBlock k a)[j]'(by simp [hj]) = decide (j % 2 = 0 ∧ j / 2 < k - 1 - a) := by
  simp [singleBlock]

private theorem getElem_kkBlock {k j : ℕ} (hj : j < 4 * k - 4) :
    (kkBlock k)[j]'(by simp [hj]) = decide (j = 1) := by
  simp [kkBlock]

private theorem getElem_kkBlockHead {k j : ℕ} (hj : j < 2 * k - 2) :
    (kkBlockHead k)[j]'(by simp [hj]) = decide (j = 1) := by
  simp [kkBlockHead]

theorem singleBlock_inj {k a b : ℕ} (hk : 2 ≤ k) (ha : a < k) (hb : b < k)
    (h : singleBlock k a = singleBlock k b) : a = b := by
  have hd := listHammingDist_singleBlock_singleBlock hk ha hb
  rw [h, listHammingDist_self] at hd
  omega

theorem kkBlockHead_ne_singleBlock {k a : ℕ} (hk : 2 ≤ k) :
    kkBlockHead k ≠ singleBlock k a := by
  intro h
  have h1 := congrArg (fun l : List Bool => l[1]?) h
  have hlt : 1 < 2 * k - 2 := by omega
  rw [List.getElem?_eq_getElem (by simp [hlt]), List.getElem?_eq_getElem (by simp [hlt]),
    getElem_kkBlockHead hlt, getElem_singleBlock hlt] at h1
  simp at h1

theorem phiPrimeList_injective {k : ℕ} (hk : 2 ≤ k) {l₁ l₂ : List (Fin (k + 1))}
    (h₁ : IsKPellList k l₁) (h₂ : IsKPellList k l₂)
    (heq : phiPrimeList k l₁ = phiPrimeList k l₂) : l₁ = l₂ := by
  have hlen : l₁.length = l₂.length := by
    have := congrArg List.length heq
    rw [length_phiPrimeList hk h₁, length_phiPrimeList hk h₂] at this
    exact Nat.eq_of_mul_eq_mul_left (by omega) this
  generalize hn : l₁.length = n
  induction n using Nat.strong_induction_on generalizing l₁ l₂ with
  | _ n ih =>
    match l₁, l₂ with
    | [], [] => rfl
    | [], _ :: _ => simp at hlen
    | _ :: _, [] => simp at hlen
    | a :: t₁, b :: t₂ =>
      by_cases ha : a.val < k <;> by_cases hb : b.val < k
      · rw [isKPellList_cons_of_lt ha] at h₁
        rw [isKPellList_cons_of_lt hb] at h₂
        rw [phiPrimeList_cons_of_lt ha, phiPrimeList_cons_of_lt hb] at heq
        have hsplit := List.append_inj heq (by simp)
        have hab : a = b := Fin.ext (singleBlock_inj hk ha hb hsplit.1)
        subst hab
        congr 1
        exact ih t₁.length (by simp at hn; omega) h₁ h₂ hsplit.2 (by simp at hlen; omega) rfl
      · exfalso
        have hbk : b = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by have := b.isLt; dsimp only; omega)
        subst hbk
        match t₂ with
        | [] => exact isKPellList_cons_k_nil k h₂
        | c :: t₂' =>
          rw [phiPrimeList_cons_of_lt ha, phiPrimeList_cons_k_cons, kkBlock_eq_append hk,
            List.append_assoc] at heq
          exact kkBlockHead_ne_singleBlock hk (List.append_inj heq (by simp)).1.symm
      · exfalso
        have hak : a = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by have := a.isLt; dsimp only; omega)
        subst hak
        match t₁ with
        | [] => exact isKPellList_cons_k_nil k h₁
        | c :: t₁' =>
          rw [phiPrimeList_cons_k_cons, phiPrimeList_cons_of_lt hb, kkBlock_eq_append hk,
            List.append_assoc] at heq
          exact kkBlockHead_ne_singleBlock hk (List.append_inj heq (by simp)).1
      · have hak : a = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by have := a.isLt; dsimp only; omega)
        have hbk : b = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by have := b.isLt; dsimp only; omega)
        subst hak; subst hbk
        match t₁, t₂ with
        | [], _ => exact (isKPellList_cons_k_nil k h₁).elim
        | _, [] => exact (isKPellList_cons_k_nil k h₂).elim
        | c₁ :: t₁', c₂ :: t₂' =>
          rw [isKPellList_cons_k_cons] at h₁ h₂
          have hc₁ : c₁ = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext h₁.1
          have hc₂ : c₂ = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext h₂.1
          subst hc₁; subst hc₂
          rw [phiPrimeList_cons_k_cons, phiPrimeList_cons_k_cons] at heq
          have hsplit := List.append_inj heq (by simp)
          congr 2
          exact ih t₁'.length (by simp at hn; omega) h₁.2 h₂.2 hsplit.2
            (by simp at hlen; omega) rfl

/-! ### 3. Fibonacci-String Property and Trailing Zero of `phiPrimeList` -/

private def NoConsecTrue (l : List Bool) : Prop :=
  ∀ i (hi : i + 1 < l.length), ¬ (l[i]'(by omega) = true ∧ l[i + 1]'hi = true)

private theorem noConsecTrue_append {l₁ l₂ : List Bool}
    (h₁ : NoConsecTrue l₁) (h₂ : NoConsecTrue l₂)
    (hlast : ∀ hne : l₁ ≠ [], l₁.getLast hne = false) :
    NoConsecTrue (l₁ ++ l₂) := by
  intro i hi ⟨ht₁, ht₂⟩
  have hi' : i + 1 < l₁.length + l₂.length := by simpa [List.length_append] using hi
  by_cases h1 : i + 1 < l₁.length
  · rw [List.getElem_append_left (by omega)] at ht₁
    rw [List.getElem_append_left h1] at ht₂
    exact h₁ i h1 ⟨ht₁, ht₂⟩
  · by_cases h2 : i < l₁.length
    · have hne : l₁ ≠ [] := by intro h; subst h; simp at h2
      rw [List.getElem_append_left h2] at ht₁
      have hgl : l₁[i]'h2 = l₁.getLast hne := by
        rw [List.getLast_eq_getElem]; congr 1; omega
      rw [hgl, hlast hne] at ht₁
      simp at ht₁
    · rw [List.getElem_append_right (by omega)] at ht₁
      rw [List.getElem_append_right (by omega)] at ht₂
      have hidx : i + 1 - l₁.length = (i - l₁.length) + 1 := by omega
      apply h₂ (i - l₁.length) (by omega)
      refine ⟨ht₁, ?_⟩
      simpa [hidx] using ht₂

theorem noConsecTrue_phiPrimeList {k : ℕ} (hk : 2 ≤ k) {l : List (Fin (k + 1))}
    (hl : IsKPellList k l) :
    ∀ i (hi : i + 1 < (phiPrimeList k l).length),
      ¬ ((phiPrimeList k l)[i]'(by omega) = true ∧ (phiPrimeList k l)[i + 1]'hi = true) := by
  change NoConsecTrue (phiPrimeList k l)
  generalize hn : l.length = n
  induction n using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    match l with
    | [] => intro i hi; simp at hi
    | a :: t =>
      by_cases ha : a.val < k
      · rw [isKPellList_cons_of_lt ha] at hl
        rw [phiPrimeList_cons_of_lt ha]
        apply noConsecTrue_append
        · intro i hi ⟨h1, h2⟩
          rw [length_singleBlock] at hi
          rw [getElem_singleBlock (by omega)] at h1
          rw [getElem_singleBlock hi] at h2
          simp only [decide_eq_true_eq] at h1 h2
          omega
        · exact ih t.length (by simp at hn; omega) hl rfl
        · intro hne
          rw [List.getLast_eq_getElem, getElem_singleBlock (by simp; omega)]
          simp only [length_singleBlock, decide_eq_false_iff_not, not_and]
          intro hmod; omega
      · have hak : a = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by have := a.isLt; dsimp only; omega)
        subst hak
        match t with
        | [] => exact (isKPellList_cons_k_nil k hl).elim
        | b :: t' =>
          rw [isKPellList_cons_k_cons] at hl
          rw [phiPrimeList_cons_k_cons]
          apply noConsecTrue_append
          · intro i hi ⟨h1, h2⟩
            rw [length_kkBlock] at hi
            rw [getElem_kkBlock (by omega)] at h1
            rw [getElem_kkBlock hi] at h2
            simp only [decide_eq_true_eq] at h1 h2
            omega
          · exact ih t'.length (by simp at hn; omega) hl.2 rfl
          · intro hne
            rw [List.getLast_eq_getElem, getElem_kkBlock (by simp; omega)]
            simp only [length_kkBlock, decide_eq_false_iff_not]
            omega

theorem getLast_phiPrimeList {k : ℕ} (hk : 2 ≤ k) {l : List (Fin (k + 1))}
    (hl : IsKPellList k l) (hne : l ≠ []) :
    (phiPrimeList k l).getLast (by
      intro h
      have hlen := congrArg List.length h
      rw [length_phiPrimeList hk hl, List.length_nil] at hlen
      have hpos : 0 < l.length := List.length_pos_of_ne_nil hne
      have hkpos : 0 < 2 * k - 2 := by omega
      have : 0 < (2 * k - 2) * l.length := Nat.mul_pos hkpos hpos
      omega) = false := by
  generalize hn : l.length = n
  induction n using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    match l with
    | [] => exact (hne rfl).elim
    | a :: t =>
      by_cases ha : a.val < k
      · rw [isKPellList_cons_of_lt ha] at hl
        simp only [phiPrimeList_cons_of_lt ha]
        by_cases ht : t = []
        · subst ht
          simp only [phiPrimeList_nil, List.append_nil]
          rw [List.getLast_eq_getElem, getElem_singleBlock (by simp; omega)]
          simp only [length_singleBlock, decide_eq_false_iff_not, not_and]
          intro hmod; omega
        · rw [List.getLast_append_of_ne_nil]
          exact ih t.length (by simp at hn; omega) hl ht rfl
      · have hak : a = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by have := a.isLt; dsimp only; omega)
        subst hak
        match t with
        | [] => exact (isKPellList_cons_k_nil k hl).elim
        | b :: t' =>
          rw [isKPellList_cons_k_cons] at hl
          simp only [phiPrimeList_cons_k_cons]
          by_cases ht' : t' = []
          · subst ht'
            simp only [phiPrimeList_nil, List.append_nil]
            rw [List.getLast_eq_getElem, getElem_kkBlock (by simp; omega)]
            simp only [length_kkBlock, decide_eq_false_iff_not]
            omega
          · rw [List.getLast_append_of_ne_nil]
            exact ih t'.length (by simp at hn; omega) hl.2 ht' rfl

/-! ### 4. Vector Embedding `phiPrime`, `phi`, and Proposition 5.8 (`prop:subgraph-fib`) -/

/-- The isometric embedding $\varphi' : \mathcal{F}_{n,k} \to \{0,1\}^{(2k-2)n}$. -/
def phiPrime {n k : ℕ} (hk : 2 ≤ k) (u : KPellString n k) : Fin ((2 * k - 2) * n) → Bool :=
  fun i => (phiPrimeList k (List.ofFn u.1))[i.val]'(by
    rw [length_phiPrimeList hk ((isKPellWord_iff u.1).mp u.2), List.length_ofFn]
    exact i.isLt)

theorem ofFn_phiPrime {n k : ℕ} (hk : 2 ≤ k) (u : KPellString n k) :
    List.ofFn (phiPrime hk u) = phiPrimeList k (List.ofFn u.1) := by
  apply List.ext_getElem
  · rw [List.length_ofFn, length_phiPrimeList hk ((isKPellWord_iff u.1).mp u.2), List.length_ofFn]
  · intro i hi₁ hi₂
    rw [List.getElem_ofFn]
    rfl

theorem hammingDist_phiPrime_eq_listHammingDist {n k : ℕ} (hk : 2 ≤ k)
    (u v : KPellString n k) :
    hammingDist (phiPrime hk u) (phiPrime hk v) =
      listHammingDist (phiPrimeList k (List.ofFn u.1)) (phiPrimeList k (List.ofFn v.1)) := by
  rw [← listHammingDist_ofFn, ofFn_phiPrime, ofFn_phiPrime]

theorem phiPrime_injective {n k : ℕ} (hk : 2 ≤ k) :
    Function.Injective (phiPrime (n := n) hk) := by
  intro u v h
  have hl : phiPrimeList k (List.ofFn u.1) = phiPrimeList k (List.ofFn v.1) := by
    rw [← ofFn_phiPrime hk u, ← ofFn_phiPrime hk v, h]
  have hof := phiPrimeList_injective hk ((isKPellWord_iff u.1).mp u.2)
    ((isKPellWord_iff v.1).mp v.2) hl
  exact Subtype.ext (List.ofFn_injective hof)

theorem phi_last_false {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) (u : KPellString n k) :
    phiPrime hk u ⟨(2 * k - 2) * n - 1, by
      have := Nat.mul_le_mul (by omega : 2 ≤ 2 * k - 2) hn; omega⟩ = false := by
  have hne : List.ofFn u.1 ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  have hgl := getLast_phiPrimeList hk ((isKPellWord_iff u.1).mp u.2) hne
  rw [List.getLast_eq_getElem] at hgl
  have hlen : (phiPrimeList k (List.ofFn u.1)).length = (2 * k - 2) * n := by
    rw [length_phiPrimeList hk ((isKPellWord_iff u.1).mp u.2), List.length_ofFn]
  unfold phiPrime
  simpa [hlen] using hgl


/-! ### 5. Exact Adjacency Characterization and Exact Distance = Hamming Distance -/

private theorem adj_consLetter_consKK_iff_listHammingDist {n k : ℕ} (hk : 2 ≤ k)
    (a : Fin k) (u' : KPellString (n + 1) k) (v' : KPellString n k) :
    (kPellGraph (n + 2) k).Adj (consLetter a u') (consKK v') ↔
      listHammingDist (phiPrimeList k (List.ofFn (consLetter a u').1))
        (phiPrimeList k (List.ofFn (consKK v').1)) = 1 := by
  rw [consLetter_adj_consKK_iff]
  have hu' : List.ofFn (consLetter a u').1 = ⟨a.val, by omega⟩ :: List.ofFn u'.1 := by
    rw [List.ofFn_succ]; simp
  have hv' : List.ofFn (consKK v').1 =
      ⟨k, Nat.lt_succ_self k⟩ :: ⟨k, Nat.lt_succ_self k⟩ :: List.ofFn v'.1 := by
    rw [List.ofFn_succ, List.ofFn_succ]; simp
  rw [hu', hv', phiPrimeList_cons_of_lt a.isLt, phiPrimeList_cons_k_cons,
    kkBlock_eq_append hk, List.append_assoc, listHammingDist_append (by simp),
    listHammingDist_comm (singleBlock k a.val) (kkBlockHead k),
    listHammingDist_kkBlockHead_singleBlock hk a.isLt]
  have hphi_km1 : singleBlock k (k - 1) ++ phiPrimeList k (List.ofFn v'.1) =
      phiPrimeList k (List.ofFn (consLetter ⟨k - 1, by omega⟩ v').1) := by
    have : List.ofFn (consLetter ⟨k - 1, by omega⟩ v').1 =
        ⟨k - 1, by omega⟩ :: List.ofFn v'.1 := by rw [List.ofFn_succ]; simp
    rw [this, phiPrimeList_cons_of_lt (by dsimp only; omega)]
  rw [hphi_km1]
  have hlen : (phiPrimeList k (List.ofFn u'.1)).length =
      (phiPrimeList k (List.ofFn (consLetter ⟨k - 1, by omega⟩ v').1)).length := by
    rw [length_phiPrimeList hk ((isKPellWord_iff u'.1).mp u'.2),
      length_phiPrimeList hk ((isKPellWord_iff _).mp (consLetter ⟨k - 1, by omega⟩ v').2),
      List.length_ofFn, List.length_ofFn]
  have h0 : listHammingDist (phiPrimeList k (List.ofFn u'.1))
      (phiPrimeList k (List.ofFn (consLetter ⟨k - 1, by omega⟩ v').1)) = 0 ↔
      u' = consLetter ⟨k - 1, by omega⟩ v' := by
    rw [listHammingDist_eq_zero_iff hlen]
    constructor
    · intro h
      exact Subtype.ext (List.ofFn_injective (phiPrimeList_injective hk
        ((isKPellWord_iff u'.1).mp u'.2)
        ((isKPellWord_iff _).mp (consLetter ⟨k - 1, by omega⟩ v').2) h))
    · intro h; rw [h]
  constructor
  · rintro ⟨ha, rfl⟩; rw [listHammingDist_self]; omega
  · intro hsum
    have ha1 : a.val + 1 = k := by have := a.isLt; omega
    have h2 : listHammingDist (phiPrimeList k (List.ofFn u'.1))
        (phiPrimeList k (List.ofFn (consLetter ⟨k - 1, by omega⟩ v').1)) = 0 := by omega
    exact ⟨ha1, h0.mp h2⟩

/-- List-level characterization: `listHammingDist (phiPrimeList k l₁) (phiPrimeList k l₂) = 1`
iff `l₁` and `l₂` are adjacent in `kPellGraph`. -/
theorem listHammingDist_phiPrimeList_eq_one_iff {n k : ℕ} (hk : 2 ≤ k)
    (u v : KPellString n k) :
    (kPellGraph n k).Adj u v ↔
      listHammingDist (phiPrimeList k (List.ofFn u.1)) (phiPrimeList k (List.ofFn v.1)) = 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      have huv : u = v := Subtype.ext (funext fun i => Fin.elim0 i)
      subst huv
      simp
    | 1 =>
      let a := kPellStringOneEquiv k u
      let b := kPellStringOneEquiv k v
      have hu : List.ofFn u.1 = [⟨a.val, by omega⟩] := by
        rw [List.ofFn_succ, List.ofFn_zero]
        congr 1; exact Fin.ext (kPellStringOneEquiv_val u).symm
      have hv : List.ofFn v.1 = [⟨b.val, by omega⟩] := by
        rw [List.ofFn_succ, List.ofFn_zero]
        congr 1; exact Fin.ext (kPellStringOneEquiv_val v).symm
      rw [hu, hv, phiPrimeList_cons_of_lt a.isLt, phiPrimeList_cons_of_lt b.isLt,
        phiPrimeList_nil, List.append_nil, List.append_nil,
        listHammingDist_singleBlock_singleBlock hk a.isLt b.isLt]
      have hadj : (kPellGraph 1 k).Adj u v ↔ (SimpleGraph.pathGraph k).Adj a b := by
        simpa [a, b] using (kPellGraphOneIsoPathGraph k).map_rel_iff (a := u) (b := v) |>.symm
      rw [hadj, SimpleGraph.pathGraph_adj]
      omega
    | m + 2 =>
      rcases (kPellStringDecompEquiv m k).symm.surjective u with ⟨su, rfl⟩
      rcases (kPellStringDecompEquiv m k).symm.surjective v with ⟨sv, rfl⟩
      cases su with
      | inl pu =>
        rcases pu with ⟨a, u'⟩
        cases sv with
        | inl pv =>
          rcases pv with ⟨b, v'⟩
          simp only [kPellStringDecompEquiv_symm_inl]
          rw [consLetter_adj_consLetter_iff]
          have hu' : List.ofFn (consLetter a u').1 = ⟨a.val, by omega⟩ :: List.ofFn u'.1 := by
            rw [List.ofFn_succ]; simp
          have hv' : List.ofFn (consLetter b v').1 = ⟨b.val, by omega⟩ :: List.ofFn v'.1 := by
            rw [List.ofFn_succ]; simp
          rw [hu', hv', phiPrimeList_cons_of_lt a.isLt, phiPrimeList_cons_of_lt b.isLt,
            listHammingDist_append (by simp),
            listHammingDist_singleBlock_singleBlock hk a.isLt b.isLt,
            ih (m + 1) (by omega) u' v']
          have hlen : (phiPrimeList k (List.ofFn u'.1)).length =
              (phiPrimeList k (List.ofFn v'.1)).length := by
            rw [length_phiPrimeList hk ((isKPellWord_iff u'.1).mp u'.2),
              length_phiPrimeList hk ((isKPellWord_iff v'.1).mp v'.2),
              List.length_ofFn, List.length_ofFn]
          have h0 : listHammingDist (phiPrimeList k (List.ofFn u'.1))
              (phiPrimeList k (List.ofFn v'.1)) = 0 ↔ u' = v' := by
            rw [listHammingDist_eq_zero_iff hlen]
            constructor
            · intro h
              exact Subtype.ext (List.ofFn_injective (phiPrimeList_injective hk
                ((isKPellWord_iff u'.1).mp u'.2) ((isKPellWord_iff v'.1).mp v'.2) h))
            · intro h; rw [h]
          constructor
          · rintro (⟨hstep, rfl⟩ | ⟨rfl, hadj⟩)
            · rw [listHammingDist_self]; omega
            · rw [hadj]; omega
          · intro hsum
            by_cases hab : a = b
            · subst hab; right; exact ⟨rfl, by omega⟩
            · have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
              have hstep : a.val + 1 = b.val ∨ b.val + 1 = a.val := by omega
              have hd0 : listHammingDist (phiPrimeList k (List.ofFn u'.1))
                  (phiPrimeList k (List.ofFn v'.1)) = 0 := by omega
              exact Or.inl ⟨hstep, h0.mp hd0⟩
        | inr v' =>
          simp only [kPellStringDecompEquiv_symm_inl, kPellStringDecompEquiv_symm_inr]
          exact adj_consLetter_consKK_iff_listHammingDist hk a u' v'
      | inr u' =>
        cases sv with
        | inl pv =>
          rcases pv with ⟨b, v'⟩
          simp only [kPellStringDecompEquiv_symm_inl, kPellStringDecompEquiv_symm_inr]
          rw [SimpleGraph.adj_comm, listHammingDist_comm]
          exact adj_consLetter_consKK_iff_listHammingDist hk b v' u'
        | inr v' =>
          simp only [kPellStringDecompEquiv_symm_inr]
          rw [consKK_adj_consKK_iff]
          have hu' : List.ofFn (consKK u').1 =
              ⟨k, Nat.lt_succ_self k⟩ :: ⟨k, Nat.lt_succ_self k⟩ :: List.ofFn u'.1 := by
            rw [List.ofFn_succ, List.ofFn_succ]; simp
          have hv' : List.ofFn (consKK v').1 =
              ⟨k, Nat.lt_succ_self k⟩ :: ⟨k, Nat.lt_succ_self k⟩ :: List.ofFn v'.1 := by
            rw [List.ofFn_succ, List.ofFn_succ]; simp
          rw [hu', hv', phiPrimeList_cons_k_cons, phiPrimeList_cons_k_cons,
            listHammingDist_append (by simp), listHammingDist_self, zero_add]
          exact ih m (by omega) u' v'

theorem kPellGraph_adj_iff_hammingDist_phiPrime {n k : ℕ} (hk : 2 ≤ k)
    (u v : KPellString n k) :
    (kPellGraph n k).Adj u v ↔ hammingDist (phiPrime hk u) (phiPrime hk v) = 1 := by
  rw [hammingDist_phiPrime_eq_listHammingDist, listHammingDist_phiPrimeList_eq_one_iff hk]

/-- Embedding of $\Pi_{n,k}$ into the hypercube $Q_{(2k-2)n}$ via $\varphi'$. -/
def kPellGraphEmbeddingHypercube {n k : ℕ} (hk : 2 ≤ k) :
    kPellGraph n k ↪g SimpleGraph.hypercubeGraph ((2 * k - 2) * n) where
  toFun := phiPrime hk
  inj' := phiPrime_injective hk
  map_rel_iff' := by
    intro u v
    rw [SimpleGraph.hypercubeGraph_adj_iff_hammingDist_eq_one]
    change hammingDist (phiPrime hk u) (phiPrime hk v) = 1 ↔ (kPellGraph n k).Adj u v
    rw [kPellGraph_adj_iff_hammingDist_phiPrime hk u v]

private def walkLetterStep {n k : ℕ} (u : KPellString n k) (a b : Fin k) :
    {p : (kPellGraph (n + 1) k).Walk (consLetter a u) (consLetter b u) //
      p.length = (a.val - b.val) + (b.val - a.val)} := by
  generalize hd : (a.val - b.val) + (b.val - a.val) = d
  induction d generalizing a with
  | zero =>
    have hab : a = b := Fin.ext (by omega)
    subst hab
    exact ⟨.nil, rfl⟩
  | succ d ih =>
    by_cases hlt : a.val < b.val
    · let a' : Fin k := ⟨a.val + 1, by omega⟩
      have hadj : (kPellGraph (n + 1) k).Adj (consLetter a u) (consLetter a' u) :=
        (consLetter_adj_consLetter_iff a a' u u).mpr (Or.inl ⟨Or.inl rfl, rfl⟩)
      have hd' : (a'.val - b.val) + (b.val - a'.val) = d := by dsimp [a']; omega
      obtain ⟨p, hp⟩ := ih a' hd'
      exact ⟨.cons hadj p, by simp [hp]⟩
    · let a' : Fin k := ⟨a.val - 1, by omega⟩
      have hadj : (kPellGraph (n + 1) k).Adj (consLetter a u) (consLetter a' u) :=
        (consLetter_adj_consLetter_iff a a' u u).mpr (Or.inl ⟨Or.inr (by dsimp [a']; omega), rfl⟩)
      have hd' : (a'.val - b.val) + (b.val - a'.val) = d := by dsimp [a']; omega
      obtain ⟨p, hp⟩ := ih a' hd'
      exact ⟨.cons hadj p, by simp [hp]⟩

private def walkMapConsLetter {n k : ℕ} (a : Fin k) {u v : KPellString n k}
    (p : (kPellGraph n k).Walk u v) :
    (kPellGraph (n + 1) k).Walk (consLetter a u) (consLetter a v) :=
  match p with
  | .nil => .nil
  | .cons h q =>
    .cons ((consLetter_adj_consLetter_iff a a _ _).mpr (Or.inr ⟨rfl, h⟩))
      (walkMapConsLetter a q)

private theorem length_walkMapConsLetter {n k : ℕ} (a : Fin k) {u v : KPellString n k}
    (p : (kPellGraph n k).Walk u v) :
    (walkMapConsLetter a p).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [walkMapConsLetter, ih]

private def walkMapConsKK {n k : ℕ} {u v : KPellString n k}
    (p : (kPellGraph n k).Walk u v) :
    (kPellGraph (n + 2) k).Walk (consKK u) (consKK v) :=
  match p with
  | .nil => .nil
  | .cons h q =>
    .cons ((consKK_adj_consKK_iff _ _).mpr h) (walkMapConsKK q)

private theorem length_walkMapConsKK {n k : ℕ} {u v : KPellString n k}
    (p : (kPellGraph n k).Walk u v) :
    (walkMapConsKK p).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [walkMapConsKK, ih]

/-- Constructive geodesic in $\Pi_{n,k}$ whose length equals the Hamming distance under $\varphi'$.
-/
theorem exists_walk_length_eq_hammingDist {n k : ℕ} (hk : 2 ≤ k) (u v : KPellString n k) :
    ∃ p : (kPellGraph n k).Walk u v,
      p.length = hammingDist (phiPrime hk u) (phiPrime hk v) := by
  rw [hammingDist_phiPrime_eq_listHammingDist]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      have huv : u = v := Subtype.ext (funext fun i => Fin.elim0 i)
      subst huv
      exact ⟨.nil, by simp⟩
    | 1 =>
      let a := kPellStringOneEquiv k u
      let b := kPellStringOneEquiv k v
      let e0 : KPellString 0 k := (kPellStringZeroEquiv k).symm ()
      have hu : u = consLetter a e0 := Subtype.ext (funext fun i => by
        fin_cases i; exact Fin.ext (by simp [a]))
      have hv : v = consLetter b e0 := Subtype.ext (funext fun i => by
        fin_cases i; exact Fin.ext (by simp [b]))
      obtain ⟨p, hp⟩ := walkLetterStep e0 a b
      rw [hu, hv]
      refine ⟨p, ?_⟩
      have hlu : List.ofFn (consLetter a e0).1 = [⟨a.val, by omega⟩] := by
        rw [List.ofFn_succ, List.ofFn_zero]; simp
      have hlv : List.ofFn (consLetter b e0).1 = [⟨b.val, by omega⟩] := by
        rw [List.ofFn_succ, List.ofFn_zero]; simp
      rw [hlu, hlv, phiPrimeList_cons_of_lt a.isLt, phiPrimeList_cons_of_lt b.isLt,
        phiPrimeList_nil, List.append_nil, List.append_nil,
        listHammingDist_singleBlock_singleBlock hk a.isLt b.isLt, hp]
    | m + 2 =>
      rcases (kPellStringDecompEquiv m k).symm.surjective u with ⟨su, rfl⟩
      rcases (kPellStringDecompEquiv m k).symm.surjective v with ⟨sv, rfl⟩
      cases su with
      | inl pu =>
        rcases pu with ⟨a, u'⟩
        cases sv with
        | inl pv =>
          rcases pv with ⟨b, v'⟩
          rw [kPellStringDecompEquiv_symm_inl, kPellStringDecompEquiv_symm_inl]
          obtain ⟨p₁, hp₁⟩ := walkLetterStep u' a b
          obtain ⟨p₂, hp₂⟩ := ih (m + 1) (by omega) u' v'
          refine ⟨p₁.append (walkMapConsLetter b p₂), ?_⟩
          rw [SimpleGraph.Walk.length_append, length_walkMapConsLetter, hp₁, hp₂]
          have hlu : List.ofFn (consLetter a u').1 = ⟨a.val, by omega⟩ :: List.ofFn u'.1 := by
            rw [List.ofFn_succ]; simp
          have hlv : List.ofFn (consLetter b v').1 = ⟨b.val, by omega⟩ :: List.ofFn v'.1 := by
            rw [List.ofFn_succ]; simp
          rw [hlu, hlv, phiPrimeList_cons_of_lt a.isLt, phiPrimeList_cons_of_lt b.isLt,
            listHammingDist_append (by simp),
            listHammingDist_singleBlock_singleBlock hk a.isLt b.isLt]
        | inr v' =>
          rw [kPellStringDecompEquiv_symm_inl, kPellStringDecompEquiv_symm_inr]
          let km1 : Fin k := ⟨k - 1, by omega⟩
          let mid : KPellString (m + 1) k := consLetter km1 v'
          obtain ⟨p₁, hp₁⟩ := walkLetterStep u' a km1
          obtain ⟨p₂, hp₂⟩ := ih (m + 1) (by omega) u' mid
          have hadj : (kPellGraph (m + 2) k).Adj (consLetter km1 mid) (consKK v') :=
            (consLetter_adj_consKK_iff km1 mid v').mpr ⟨by dsimp [km1]; omega, rfl⟩
          refine ⟨(p₁.append (walkMapConsLetter km1 p₂)).append (.cons hadj .nil), ?_⟩
          rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_append,
            length_walkMapConsLetter, hp₁, hp₂]
          simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil, zero_add]
          have hlu : List.ofFn (consLetter a u').1 = ⟨a.val, by omega⟩ :: List.ofFn u'.1 := by
            rw [List.ofFn_succ]; simp
          have hlv : List.ofFn (consKK v').1 =
              ⟨k, Nat.lt_succ_self k⟩ :: ⟨k, Nat.lt_succ_self k⟩ :: List.ofFn v'.1 := by
            rw [List.ofFn_succ, List.ofFn_succ]; simp
          have hmid : List.ofFn mid.1 = ⟨k - 1, by omega⟩ :: List.ofFn v'.1 := by
            rw [List.ofFn_succ]; simp [mid, km1]
          rw [hlu, hlv, hmid,
            phiPrimeList_cons_of_lt (a := ⟨a.val, by omega⟩) a.isLt,
            phiPrimeList_cons_k_cons,
            phiPrimeList_cons_of_lt (a := ⟨k - 1, by omega⟩) (by dsimp only; omega),
            kkBlock_eq_append hk, List.append_assoc,
            listHammingDist_append (by simp),
            listHammingDist_comm (singleBlock k a.val) (kkBlockHead k),
            listHammingDist_kkBlockHead_singleBlock hk a.isLt]
          have := a.isLt
          dsimp only [km1]
          omega
      | inr u' =>
        cases sv with
        | inl pv =>
          rcases pv with ⟨b, v'⟩
          rw [kPellStringDecompEquiv_symm_inr, kPellStringDecompEquiv_symm_inl]
          let km1 : Fin k := ⟨k - 1, by omega⟩
          let mid : KPellString (m + 1) k := consLetter km1 u'
          have hadj : (kPellGraph (m + 2) k).Adj (consKK u') (consLetter km1 mid) :=
            ((consLetter_adj_consKK_iff km1 mid u').mpr ⟨by dsimp [km1]; omega, rfl⟩).symm
          obtain ⟨p₁, hp₁⟩ := ih (m + 1) (by omega) mid v'
          obtain ⟨p₂, hp₂⟩ := walkLetterStep v' km1 b
          refine ⟨.cons hadj ((walkMapConsLetter km1 p₁).append p₂), ?_⟩
          rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_append,
            length_walkMapConsLetter, hp₁, hp₂]
          have hlu : List.ofFn (consKK u').1 =
              ⟨k, Nat.lt_succ_self k⟩ :: ⟨k, Nat.lt_succ_self k⟩ :: List.ofFn u'.1 := by
            rw [List.ofFn_succ, List.ofFn_succ]; simp
          have hlv : List.ofFn (consLetter b v').1 = ⟨b.val, by omega⟩ :: List.ofFn v'.1 := by
            rw [List.ofFn_succ]; simp
          have hmid : List.ofFn mid.1 = ⟨k - 1, by omega⟩ :: List.ofFn u'.1 := by
            rw [List.ofFn_succ]; simp [mid, km1]
          rw [hlu, hlv, hmid, phiPrimeList_cons_k_cons,
            phiPrimeList_cons_of_lt (a := ⟨b.val, by omega⟩) b.isLt,
            phiPrimeList_cons_of_lt (a := ⟨k - 1, by omega⟩) (by dsimp only; omega),
            kkBlock_eq_append hk, List.append_assoc,
            listHammingDist_append (by simp), listHammingDist_kkBlockHead_singleBlock hk b.isLt]
          have := b.isLt
          dsimp only [km1]
          omega
        | inr v' =>
          rw [kPellStringDecompEquiv_symm_inr, kPellStringDecompEquiv_symm_inr]
          obtain ⟨p, hp⟩ := ih m (by omega) u' v'
          refine ⟨walkMapConsKK p, ?_⟩
          rw [length_walkMapConsKK, hp]
          have hlu : List.ofFn (consKK u').1 =
              ⟨k, Nat.lt_succ_self k⟩ :: ⟨k, Nat.lt_succ_self k⟩ :: List.ofFn u'.1 := by
            rw [List.ofFn_succ, List.ofFn_succ]; simp
          have hlv : List.ofFn (consKK v').1 =
              ⟨k, Nat.lt_succ_self k⟩ :: ⟨k, Nat.lt_succ_self k⟩ :: List.ofFn v'.1 := by
            rw [List.ofFn_succ, List.ofFn_succ]; simp
          rw [hlu, hlv, phiPrimeList_cons_k_cons, phiPrimeList_cons_k_cons,
            listHammingDist_append (by simp), listHammingDist_self, zero_add]

theorem connected_kPellGraph {n k : ℕ} (hk : 2 ≤ k) : (kPellGraph n k).Connected := by
  have : Nonempty (KPellString n k) := ⟨zeroKPellString n k (by omega)⟩
  refine ⟨fun u v => ?_⟩
  obtain ⟨p, _⟩ := exists_walk_length_eq_hammingDist hk u v
  exact ⟨p⟩

/-- Exact Hamming isometry: $d_{\Pi_{n,k}}(u, v) = d_H(\varphi'(u), \varphi'(v))$. -/
theorem dist_kPellGraph_eq_hammingDist_phiPrime {n k : ℕ} (hk : 2 ≤ k)
    (u v : KPellString n k) :
    (kPellGraph n k).dist u v = hammingDist (phiPrime hk u) (phiPrime hk v) := by
  apply le_antisymm
  · obtain ⟨p, hp⟩ := exists_walk_length_eq_hammingDist hk u v
    exact hp ▸ SimpleGraph.dist_le p
  · obtain ⟨p, hp⟩ := (connected_kPellGraph hk).exists_walk_length_eq_dist u v
    rw [← hp]
    let hmap := p.map (kPellGraphEmbeddingHypercube hk).toHom
    have hle : hammingDist (phiPrime hk u) (phiPrime hk v) ≤ hmap.length :=
      SimpleGraph.hammingDist_le_length_walk_piHammingGraph hmap
    rwa [SimpleGraph.Walk.length_map] at hle

theorem dist_kPellGraph_eq_listHammingDist {n k : ℕ} (hk : 2 ≤ k) (u v : KPellString n k) :
    (kPellGraph n k).dist u v =
      listHammingDist (phiPrimeList k (List.ofFn u.1)) (phiPrimeList k (List.ofFn v.1)) := by
  rw [dist_kPellGraph_eq_hammingDist_phiPrime hk, hammingDist_phiPrime_eq_listHammingDist]

theorem edist_kPellGraph_eq_hammingDist_phiPrime {n k : ℕ} (hk : 2 ≤ k)
    (u v : KPellString n k) :
    (kPellGraph n k).edist u v = (hammingDist (phiPrime hk u) (phiPrime hk v) : ℕ∞) := by
  have hne : (kPellGraph n k).edist u v ≠ ⊤ :=
    SimpleGraph.edist_ne_top_iff_reachable.mpr ((connected_kPellGraph hk) u v)
  rw [← dist_kPellGraph_eq_hammingDist_phiPrime hk u v, SimpleGraph.dist]
  exact (ENat.natCast_toNat hne).symm


end Papers.arxiv_2307_13317
