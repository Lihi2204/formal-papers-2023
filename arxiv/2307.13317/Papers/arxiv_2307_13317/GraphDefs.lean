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

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Prod

/-!
# Generalized Pell Strings, Graphs, and Fundamental Decomposition

This module defines generalized Pell strings $\mathcal{F}_{n,k}$, generalized Pell graphs
$\Pi_{n,k}$ with their fundamental decomposition, and letter/run counting functions for
`arXiv:2307.13317v2`, using only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2307_13317

open SimpleGraph Finset

/-! ### 2. Generalized Pell Strings $\mathcal{F}_{n,k}$ -/

/-- Boolean checker expressing that a list over `Fin (k + 1)` is a concatenation of letters
`< k` and pairs `k, k` (equivalently, every run of `k` has even length). -/
def isKPellListBool (k : ℕ) : List (Fin (k + 1)) → Bool
  | [] => true
  | a :: l =>
    if a.val < k then isKPellListBool k l
    else match l with
      | [] => false
      | b :: l' => decide (b.val = k) && isKPellListBool k l'

/-- Predicate expressing that a list over `Fin (k + 1)` is a $k$-Pell string. -/
def IsKPellList (k : ℕ) (l : List (Fin (k + 1))) : Prop :=
  isKPellListBool k l = true

@[simp] theorem isKPellList_nil (k : ℕ) : IsKPellList k [] ↔ True := by
  simp [IsKPellList, isKPellListBool]

theorem isKPellList_cons_of_lt {k : ℕ} {a : Fin (k + 1)} (ha : a.val < k)
    (l : List (Fin (k + 1))) :
    IsKPellList k (a :: l) ↔ IsKPellList k l := by
  unfold IsKPellList
  conv_lhs => unfold isKPellListBool
  simp [ha]

theorem isKPellList_cons_k_nil (k : ℕ) :
    ¬ IsKPellList k [⟨k, Nat.lt_succ_self k⟩] := by
  unfold IsKPellList
  intro h
  unfold isKPellListBool at h
  simp at h

theorem isKPellList_cons_k_cons {k : ℕ} (b : Fin (k + 1)) (l : List (Fin (k + 1))) :
    IsKPellList k (⟨k, Nat.lt_succ_self k⟩ :: b :: l) ↔ b.val = k ∧ IsKPellList k l := by
  unfold IsKPellList
  conv_lhs => unfold isKPellListBool
  simp

instance instDecidableIsKPellList (k : ℕ) (l : List (Fin (k + 1))) :
    Decidable (IsKPellList k l) :=
  decidable_of_iff (isKPellListBool k l = true) (by unfold IsKPellList; exact Iff.rfl)

theorem isKPellList_append {k : ℕ} {l₁ l₂ : List (Fin (k + 1))}
    (h₁ : IsKPellList k l₁) (h₂ : IsKPellList k l₂) :
    IsKPellList k (l₁ ++ l₂) := by
  generalize hn : l₁.length = n
  induction n using Nat.strong_induction_on generalizing l₁ with
  | _ n ih =>
    match l₁ with
    | [] => simpa using h₂
    | a :: t =>
      by_cases ha : a.val < k
      · rw [isKPellList_cons_of_lt ha] at h₁
        rw [List.cons_append, isKPellList_cons_of_lt ha]
        exact ih t.length (by simp at hn; omega) h₁ rfl
      · have hak : a = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by
          have := a.isLt; dsimp only; omega)
        subst hak
        match t with
        | [] => exact (isKPellList_cons_k_nil k h₁).elim
        | b :: t' =>
          rw [isKPellList_cons_k_cons] at h₁
          rw [List.cons_append, List.cons_append, isKPellList_cons_k_cons]
          exact ⟨h₁.1, ih t'.length (by simp at hn; omega) h₁.2 rfl⟩

/-- A word `w : Fin n → Fin (k + 1)` is a $k$-Pell word if its list of letters satisfies
`IsKPellList k`. -/
def IsKPellWord {n k : ℕ} (w : Fin n → Fin (k + 1)) : Prop :=
  IsKPellList k (List.ofFn w)

theorem isKPellWord_iff {n k : ℕ} (w : Fin n → Fin (k + 1)) :
    IsKPellWord w ↔ IsKPellList k (List.ofFn w) := by
  unfold IsKPellWord; exact Iff.rfl

instance instDecidableIsKPellWord {n k : ℕ} (w : Fin n → Fin (k + 1)) :
    Decidable (IsKPellWord w) :=
  decidable_of_iff (IsKPellList k (List.ofFn w)) (isKPellWord_iff w).symm

/-- The set $\mathcal{F}_{n,k}$ of $k$-Pell strings of length $n$. -/
abbrev KPellString (n k : ℕ) : Type :=
  {w : Fin n → Fin (k + 1) // IsKPellWord w}

/-- The all-zeros $k$-Pell string $0^n$ (valid for `k ≥ 1`). -/
def zeroKPellString (n k : ℕ) (hk : 1 ≤ k) : KPellString n k :=
  ⟨fun _ => ⟨0, by omega⟩, by
    rw [isKPellWord_iff]
    induction n with
    | zero => simp
    | succ m ih =>
      rw [List.ofFn_succ, isKPellList_cons_of_lt (by simp; omega)]
      exact ih⟩

@[simp] theorem zeroKPellString_val {n k : ℕ} (hk : 1 ≤ k) (i : Fin n) :
    (zeroKPellString n k hk).1 i = ⟨0, by omega⟩ := by
  unfold zeroKPellString; rfl

/-- Prepend a single letter `a < k` to a $k$-Pell string of length `n`. -/
def consLetter {n k : ℕ} (a : Fin k) (w : KPellString n k) : KPellString (n + 1) k :=
  ⟨Fin.cons ⟨a.val, by omega⟩ w.1, by
    rw [isKPellWord_iff, List.ofFn_succ, Fin.cons_zero]
    rw [isKPellList_cons_of_lt a.isLt]
    simpa [Fin.cons_succ] using (isKPellWord_iff w.1).mp w.2⟩

@[simp] theorem consLetter_val_zero {n k : ℕ} (a : Fin k) (w : KPellString n k) :
    (consLetter a w).1 0 = ⟨a.val, by omega⟩ := by
  unfold consLetter; rfl

@[simp] theorem consLetter_val_succ {n k : ℕ} (a : Fin k) (w : KPellString n k) (i : Fin n) :
    (consLetter a w).1 i.succ = w.1 i := by
  unfold consLetter; rfl

/-- Prepend `kk` to a $k$-Pell string of length `n`. -/
def consKK {n k : ℕ} (w : KPellString n k) : KPellString (n + 2) k :=
  ⟨Fin.cons ⟨k, Nat.lt_succ_self k⟩ (Fin.cons ⟨k, Nat.lt_succ_self k⟩ w.1), by
    rw [isKPellWord_iff, List.ofFn_succ, List.ofFn_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [isKPellList_cons_k_cons]
    exact ⟨rfl, (isKPellWord_iff w.1).mp w.2⟩⟩

@[simp] theorem consKK_val_zero {n k : ℕ} (w : KPellString n k) :
    (consKK w).1 0 = ⟨k, Nat.lt_succ_self k⟩ := by
  unfold consKK; rfl

@[simp] theorem consKK_val_one {n k : ℕ} (w : KPellString n k) :
    (consKK w).1 1 = ⟨k, Nat.lt_succ_self k⟩ := by
  unfold consKK; rfl

@[simp] theorem consKK_val_succ_succ {n k : ℕ} (w : KPellString n k) (i : Fin n) :
    (consKK w).1 i.succ.succ = w.1 i := by
  unfold consKK; rfl

theorem consLetter_injective {n k : ℕ} :
    Function.Injective (fun p : Fin k × KPellString n k => consLetter p.1 p.2) := by
  rintro ⟨a₁, u₁⟩ ⟨a₂, u₂⟩ h
  have h0 := congrArg (fun w : KPellString (n + 1) k => (w.1 0).val) h
  simp only [consLetter_val_zero] at h0
  have ha : a₁ = a₂ := Fin.ext h0
  have hu : u₁ = u₂ := Subtype.ext (funext fun i => by
    have := congrArg (fun w : KPellString (n + 1) k => w.1 i.succ) h
    simpa using this)
  exact Prod.ext ha hu

theorem consKK_injective {n k : ℕ} :
    Function.Injective (@consKK n k) := by
  intro u₁ u₂ h
  exact Subtype.ext (funext fun i => by
    have := congrArg (fun w : KPellString (n + 2) k => w.1 i.succ.succ) h
    simpa using this)

theorem consLetter_ne_consKK {n k : ℕ} (a : Fin k) (u : KPellString (n + 1) k)
    (v : KPellString n k) : consLetter a u ≠ consKK v := by
  intro h
  have h0 := congrArg (fun w : KPellString (n + 2) k => (w.1 0).val) h
  simp only [consLetter_val_zero, consKK_val_zero] at h0
  exact Nat.ne_of_lt a.isLt h0

/-- Equivalence $\mathcal{F}_{0,k} \simeq \text{Unit}$. -/
def kPellStringZeroEquiv (k : ℕ) : KPellString 0 k ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨Fin.elim0, by rw [isKPellWord_iff]; simp⟩
  left_inv w := Subtype.ext (funext fun i => Fin.elim0 i)
  right_inv _ := rfl

/-- Equivalence $\mathcal{F}_{1,k} \simeq \text{Fin } k$. -/
def kPellStringOneEquiv (k : ℕ) : KPellString 1 k ≃ Fin k where
  toFun w := ⟨(w.1 0).val, by
    have hw := (isKPellWord_iff w.1).mp w.2
    rw [List.ofFn_succ, List.ofFn_zero] at hw
    by_contra h
    have hkval : (w.1 0).val = k := by
      have hlt := (w.1 0).isLt
      omega
    have hk : w.1 0 = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hkval
    rw [hk] at hw
    exact isKPellList_cons_k_nil k hw⟩
  invFun a := ⟨fun _ => ⟨a.val, by omega⟩, by
    rw [isKPellWord_iff, List.ofFn_succ, List.ofFn_zero, isKPellList_cons_of_lt a.isLt]
    simp⟩
  left_inv w := Subtype.ext (funext fun i => by fin_cases i; rfl)
  right_inv a := Fin.ext rfl

@[simp] theorem kPellStringOneEquiv_val {k : ℕ} (w : KPellString 1 k) :
    (kPellStringOneEquiv k w).val = (w.1 0).val := by
  unfold kPellStringOneEquiv; rfl

@[simp] theorem kPellStringOneEquiv_symm_val {k : ℕ} (a : Fin k) (i : Fin 1) :
    ((kPellStringOneEquiv k).symm a).1 i = ⟨a.val, by omega⟩ := by
  unfold kPellStringOneEquiv; rfl

/-- Fundamental decomposition bijection
$\mathcal{F}_{n+2,k} \simeq (\text{Fin } k \times \mathcal{F}_{n+1,k}) \oplus \mathcal{F}_{n,k}$.
-/
def kPellStringDecompEquiv (n k : ℕ) :
    KPellString (n + 2) k ≃ (Fin k × KPellString (n + 1) k) ⊕ KPellString n k where
  toFun w :=
    if h0 : (w.1 0).val < k then
      Sum.inl (⟨(w.1 0).val, h0⟩, ⟨fun i => w.1 i.succ, by
        have hw := (isKPellWord_iff w.1).mp w.2
        rw [List.ofFn_succ, isKPellList_cons_of_lt h0] at hw
        exact (isKPellWord_iff _).mpr hw⟩)
    else
      Sum.inr ⟨fun i => w.1 i.succ.succ, by
        have hw := (isKPellWord_iff w.1).mp w.2
        have h0val : (w.1 0).val = k := by
          have hlt := (w.1 0).isLt
          omega
        have h0k : w.1 0 = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext h0val
        rw [List.ofFn_succ, List.ofFn_succ, h0k, isKPellList_cons_k_cons] at hw
        exact (isKPellWord_iff _).mpr hw.2⟩
  invFun s :=
    match s with
    | Sum.inl (a, u) => consLetter a u
    | Sum.inr u => consKK u
  left_inv w := by
    by_cases h0 : (w.1 0).val < k
    · simp only [h0, ↓reduceDIte]
      apply Subtype.ext
      funext i
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · exact Fin.ext (by simp)
      · simp
    · simp only [h0, ↓reduceDIte]
      have hw := (isKPellWord_iff w.1).mp w.2
      have h0val : (w.1 0).val = k := by
        have hlt := (w.1 0).isLt
        omega
      have h0k : w.1 0 = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext h0val
      rw [List.ofFn_succ, List.ofFn_succ, h0k, isKPellList_cons_k_cons] at hw
      have h1k : w.1 1 = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hw.1
      apply Subtype.ext
      funext i
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · simpa using h0k.symm
      · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨r, rfl⟩
        · simpa using h1k.symm
        · simp
  right_inv s := by
    cases s with
    | inl p =>
      rcases p with ⟨a, u⟩
      simp only [consLetter_val_zero, a.isLt, ↓reduceDIte]
      congr 1
    | inr u =>
      simp only [consKK_val_zero, lt_irrefl, ↓reduceDIte]
      congr 1

@[simp] theorem kPellStringDecompEquiv_symm_inl {n k : ℕ} (a : Fin k)
    (u : KPellString (n + 1) k) :
    (kPellStringDecompEquiv n k).symm (Sum.inl (a, u)) = consLetter a u := by
  unfold kPellStringDecompEquiv; rfl

@[simp] theorem kPellStringDecompEquiv_symm_inr {n k : ℕ} (u : KPellString n k) :
    (kPellStringDecompEquiv n k).symm (Sum.inr u) = consKK u := by
  unfold kPellStringDecompEquiv; rfl


/-! ### 3. The Generalized Pell Graph $\Pi_{n,k}$ -/

/-- Single-coordinate adjacency predicate: `u` and `v` differ at one position `i` where both
letters are `< k` and differ by `1`. -/
def KPellSingleAdj {n k : ℕ} (u v : KPellString n k) : Prop :=
  ∃ i : Fin n,
    (u.1 i).val < k ∧ (v.1 i).val < k ∧
    ((u.1 i).val + 1 = (v.1 i).val ∨ (v.1 i).val + 1 = (u.1 i).val) ∧
    ∀ j : Fin n, j ≠ i → u.1 j = v.1 j

theorem kPellSingleAdj_iff {n k : ℕ} {u v : KPellString n k} :
    KPellSingleAdj u v ↔
      ∃ i : Fin n,
        (u.1 i).val < k ∧ (v.1 i).val < k ∧
        ((u.1 i).val + 1 = (v.1 i).val ∨ (v.1 i).val + 1 = (u.1 i).val) ∧
        ∀ j : Fin n, j ≠ i → u.1 j = v.1 j := by
  unfold KPellSingleAdj; exact Iff.rfl

/-- Pair adjacency predicate: `u` and `v` differ at two consecutive positions `i, i + 1` where
one has `(k - 1, k - 1)` and the other has `(k, k)`. -/
def KPellPairAdj {n k : ℕ} (u v : KPellString n k) : Prop :=
  ∃ (i : Fin n) (hi : i.val + 1 < n),
    (((u.1 i).val + 1 = k ∧ (u.1 ⟨i.val + 1, hi⟩).val + 1 = k ∧
      (v.1 i).val = k ∧ (v.1 ⟨i.val + 1, hi⟩).val = k) ∨
     ((v.1 i).val + 1 = k ∧ (v.1 ⟨i.val + 1, hi⟩).val + 1 = k ∧
      (u.1 i).val = k ∧ (u.1 ⟨i.val + 1, hi⟩).val = k)) ∧
    ∀ j : Fin n, j ≠ i → j ≠ ⟨i.val + 1, hi⟩ → u.1 j = v.1 j

theorem kPellPairAdj_iff {n k : ℕ} {u v : KPellString n k} :
    KPellPairAdj u v ↔
      ∃ (i : Fin n) (hi : i.val + 1 < n),
        (((u.1 i).val + 1 = k ∧ (u.1 ⟨i.val + 1, hi⟩).val + 1 = k ∧
          (v.1 i).val = k ∧ (v.1 ⟨i.val + 1, hi⟩).val = k) ∨
         ((v.1 i).val + 1 = k ∧ (v.1 ⟨i.val + 1, hi⟩).val + 1 = k ∧
          (u.1 i).val = k ∧ (u.1 ⟨i.val + 1, hi⟩).val = k)) ∧
        ∀ j : Fin n, j ≠ i → j ≠ ⟨i.val + 1, hi⟩ → u.1 j = v.1 j := by
  unfold KPellPairAdj; exact Iff.rfl

/-- The $k$-Pell graph $\Pi_{n,k}$ on vertex set $\mathcal{F}_{n,k}$. -/
def kPellGraph (n k : ℕ) : SimpleGraph (KPellString n k) where
  Adj u v := KPellSingleAdj u v ∨ KPellPairAdj u v
  symm := ⟨fun u v h => by
    rcases h with h | h
    · rw [kPellSingleAdj_iff] at h
      rcases h with ⟨i, hu, hv, hstep, hrest⟩
      exact Or.inl ((kPellSingleAdj_iff).mpr
        ⟨i, hv, hu, hstep.symm, fun j hj => (hrest j hj).symm⟩)
    · rw [kPellPairAdj_iff] at h
      rcases h with ⟨i, hi, hpair, hrest⟩
      exact Or.inr ((kPellPairAdj_iff).mpr
        ⟨i, hi, hpair.symm, fun j hj₁ hj₂ => (hrest j hj₁ hj₂).symm⟩)⟩
  loopless := ⟨fun u h => by
    rcases h with h | h
    · rw [kPellSingleAdj_iff] at h
      rcases h with ⟨i, _, _, hstep, _⟩
      omega
    · rw [kPellPairAdj_iff] at h
      rcases h with ⟨i, _, hpair, _⟩
      rcases hpair with ⟨h1, _, h3, _⟩ | ⟨h1, _, h3, _⟩ <;> omega⟩

theorem kPellGraph_adj_iff {n k : ℕ} {u v : KPellString n k} :
    (kPellGraph n k).Adj u v ↔ KPellSingleAdj u v ∨ KPellPairAdj u v := by
  unfold kPellGraph; exact Iff.rfl

instance instDecidableRelKPellGraphAdj (n k : ℕ) : DecidableRel (kPellGraph n k).Adj := by
  intro u v
  have : Decidable (KPellSingleAdj u v) :=
    decidable_of_iff _ (kPellSingleAdj_iff).symm
  have : Decidable (KPellPairAdj u v) :=
    decidable_of_iff _ (kPellPairAdj_iff).symm
  exact decidable_of_iff (KPellSingleAdj u v ∨ KPellPairAdj u v) (kPellGraph_adj_iff).symm

theorem consLetter_adj_consLetter_iff {n k : ℕ} (a b : Fin k) (u v : KPellString n k) :
    (kPellGraph (n + 1) k).Adj (consLetter a u) (consLetter b v) ↔
      ((a.val + 1 = b.val ∨ b.val + 1 = a.val) ∧ u = v) ∨
      (a = b ∧ (kPellGraph n k).Adj u v) := by
  rw [kPellGraph_adj_iff, kPellGraph_adj_iff, kPellSingleAdj_iff, kPellPairAdj_iff,
    kPellSingleAdj_iff, kPellPairAdj_iff]
  constructor
  · rintro (⟨i, hu, hv, hstep, hrest⟩ | ⟨i, hi, hpair, hrest⟩)
    · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
      · left
        simp only [consLetter_val_zero] at hstep
        refine ⟨hstep, Subtype.ext (funext fun j => ?_)⟩
        simpa using hrest j.succ (Fin.succ_ne_zero j)
      · right
        have hab : a = b := Fin.ext (by
          have := congrArg Fin.val (hrest 0 (Fin.succ_ne_zero i').symm)
          simpa using this)
        refine ⟨hab, Or.inl ⟨i', by simpa using hu, by simpa using hv,
          by simpa using hstep, fun j hj => ?_⟩⟩
        have := hrest j.succ (fun h => hj (Fin.succ_injective _ h))
        simpa using this
    · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
      · exfalso
        rcases hpair with ⟨_, _, h3, _⟩ | ⟨_, _, h3, _⟩
        · simp only [consLetter_val_zero] at h3; exact Nat.ne_of_lt b.isLt h3
        · simp only [consLetter_val_zero] at h3; exact Nat.ne_of_lt a.isLt h3
      · right
        have hi' : i'.val + 1 < n := by simp at hi; omega
        have hsucc : (⟨i'.succ.val + 1, hi⟩ : Fin (n + 1)) = (⟨i'.val + 1, hi'⟩ : Fin n).succ :=
          Fin.ext (by simp)
        have hab : a = b := Fin.ext (by
          have hne2 : (0 : Fin (n + 1)) ≠ ⟨i'.succ.val + 1, hi⟩ := by
            rw [hsucc]; exact (Fin.succ_ne_zero _).symm
          have := congrArg Fin.val (hrest 0 (Fin.succ_ne_zero i').symm hne2)
          simpa using this)
        refine ⟨hab, Or.inr ⟨i', hi', ?_, fun j hj₁ hj₂ => ?_⟩⟩
        · rw [hsucc] at hpair
          simp only [consLetter_val_succ] at hpair
          exact hpair
        · have hj₂' : j.succ ≠ ⟨i'.succ.val + 1, hi⟩ := by
            rw [hsucc]; exact fun h => hj₂ (Fin.succ_injective _ h)
          have := hrest j.succ (fun h => hj₁ (Fin.succ_injective _ h)) hj₂'
          simpa using this
  · rintro (⟨hstep, rfl⟩ | ⟨rfl, hadj⟩)
    · left
      refine ⟨0, by simp, by simp, by simpa using hstep, fun j hj => ?_⟩
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · exact (hj rfl).elim
      · simp
    · rcases hadj with ⟨i, hu, hv, hstep, hrest⟩ | ⟨i, hi, hpair, hrest⟩
      · left
        refine ⟨i.succ, by simpa using hu, by simpa using hv, by simpa using hstep, fun j hj => ?_⟩
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
        · simp
        · simp [hrest j' (fun h => hj (congrArg Fin.succ h))]
      · right
        have hi' : i.succ.val + 1 < n + 1 := by simp; omega
        have hsucc : (⟨i.succ.val + 1, hi'⟩ : Fin (n + 1)) = (⟨i.val + 1, hi⟩ : Fin n).succ :=
          Fin.ext (by simp)
        refine ⟨i.succ, hi', ?_, fun j hj₁ hj₂ => ?_⟩
        · rw [hsucc]
          simp only [consLetter_val_succ]
          exact hpair
        · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
          · simp
          · rw [hsucc] at hj₂
            simp [hrest j' (fun h => hj₁ (congrArg Fin.succ h))
              (fun h => hj₂ (congrArg Fin.succ h))]

theorem consKK_adj_consKK_iff {n k : ℕ} (u v : KPellString n k) :
    (kPellGraph (n + 2) k).Adj (consKK u) (consKK v) ↔ (kPellGraph n k).Adj u v := by
  rw [kPellGraph_adj_iff, kPellGraph_adj_iff, kPellSingleAdj_iff, kPellPairAdj_iff,
    kPellSingleAdj_iff, kPellPairAdj_iff]
  constructor
  · rintro (⟨i, hu, hv, hstep, hrest⟩ | ⟨i, hi, hpair, hrest⟩)
    · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · simp at hu
      · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i', rfl⟩
        · simp at hu
        · left
          refine ⟨i', by simpa using hu, by simpa using hv, by simpa using hstep, fun r hr => ?_⟩
          have := hrest r.succ.succ (fun h => hr (Fin.succ_injective _ (Fin.succ_injective _ h)))
          simpa using this
    · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · rcases hpair with ⟨h1, _, _, _⟩ | ⟨h1, _, _, _⟩ <;> simp at h1
      · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i', rfl⟩
        · rcases hpair with ⟨h1, _, _, _⟩ | ⟨h1, _, _, _⟩ <;> simp at h1
        · have hi' : i'.val + 1 < n := by simp at hi; omega
          have hsucc : (⟨i'.succ.succ.val + 1, hi⟩ : Fin (n + 2)) =
              (⟨i'.val + 1, hi'⟩ : Fin n).succ.succ := Fin.ext (by simp)
          right
          refine ⟨i', hi', ?_, fun r hr₁ hr₂ => ?_⟩
          · rw [hsucc] at hpair
            simp only [consKK_val_succ_succ] at hpair
            exact hpair
          · have hr₂' : r.succ.succ ≠ ⟨i'.succ.succ.val + 1, hi⟩ := by
              rw [hsucc]; exact fun h => hr₂ (Fin.succ_injective _ (Fin.succ_injective _ h))
            have := hrest r.succ.succ
              (fun h => hr₁ (Fin.succ_injective _ (Fin.succ_injective _ h))) hr₂'
            simpa using this
  · rintro (⟨i, hu, hv, hstep, hrest⟩ | ⟨i, hi, hpair, hrest⟩)
    · left
      refine ⟨i.succ.succ, by simpa using hu, by simpa using hv, by simpa using hstep,
        fun j hj => ?_⟩
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · simp
      · rcases Fin.eq_zero_or_eq_succ j' with rfl | ⟨r, rfl⟩
        · simp
        · simp [hrest r (fun h => hj (by rw [h]))]
    · right
      have hi' : i.succ.succ.val + 1 < n + 2 := by simp; omega
      have hsucc : (⟨i.succ.succ.val + 1, hi'⟩ : Fin (n + 2)) =
          (⟨i.val + 1, hi⟩ : Fin n).succ.succ := Fin.ext (by simp)
      refine ⟨i.succ.succ, hi', ?_, fun j hj₁ hj₂ => ?_⟩
      · rw [hsucc]
        simp only [consKK_val_succ_succ]
        exact hpair
      · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
        · simp
        · rcases Fin.eq_zero_or_eq_succ j' with rfl | ⟨r, rfl⟩
          · simp
          · rw [hsucc] at hj₂
            simp [hrest r (fun h => hj₁ (by rw [h])) (fun h => hj₂ (by rw [h]))]

theorem consLetter_adj_consKK_iff {n k : ℕ} (a : Fin k) (u : KPellString (n + 1) k)
    (v : KPellString n k) :
    (kPellGraph (n + 2) k).Adj (consLetter a u) (consKK v) ↔
      ∃ ha : a.val + 1 = k, u = consLetter ⟨k - 1, by omega⟩ v := by
  rw [kPellGraph_adj_iff, kPellSingleAdj_iff, kPellPairAdj_iff]
  constructor
  · rintro (⟨i, _, hv, _, hrest⟩ | ⟨i, hi, hpair, hrest⟩)
    · exfalso
      have h0 : i = 0 := by
        by_contra hne
        have := congrArg Fin.val (hrest 0 (Ne.symm hne))
        simp only [consLetter_val_zero, consKK_val_zero] at this
        exact Nat.ne_of_lt a.isLt this
      subst h0
      simp at hv
    · have h0 : i = 0 := by
        by_contra hne
        have hne2 : (0 : Fin (n + 2)) ≠ ⟨i.val + 1, hi⟩ := by
          intro h; have := congrArg Fin.val h; simp at this
        have := congrArg Fin.val (hrest 0 (Ne.symm hne) hne2)
        simp only [consLetter_val_zero, consKK_val_zero] at this
        exact Nat.ne_of_lt a.isLt this
      subst h0
      rcases hpair with ⟨h1, h2, _, _⟩ | ⟨_, _, h3, _⟩
      · simp only [consLetter_val_zero] at h1
        refine ⟨h1, Subtype.ext (funext fun j => ?_)⟩
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨r, rfl⟩
        · apply Fin.ext
          have h1eq : (⟨(0 : Fin (n + 2)).val + 1, hi⟩ : Fin (n + 2)) = (0 : Fin (n + 1)).succ :=
            Fin.ext rfl
          rw [h1eq, consLetter_val_succ] at h2
          simp only [consLetter_val_zero]
          omega
        · have hr1 : r.succ.succ ≠ (0 : Fin (n + 2)) := Fin.succ_ne_zero _
          have hr2 : r.succ.succ ≠ ⟨(0 : Fin (n + 2)).val + 1, hi⟩ := by
            intro h; have := congrArg Fin.val h; simp at this
          have := hrest r.succ.succ hr1 hr2
          simpa using this
      · simp only [consLetter_val_zero] at h3
        exact (Nat.ne_of_lt a.isLt h3).elim
  · rintro ⟨ha, hu⟩
    subst hu
    right
    have hi : (0 : Fin (n + 2)).val + 1 < n + 2 := by simp
    have h1eq : (⟨(0 : Fin (n + 2)).val + 1, hi⟩ : Fin (n + 2)) = (0 : Fin (n + 1)).succ :=
      Fin.ext rfl
    refine ⟨0, hi, Or.inl ⟨by simpa using ha, ?_, by simp, ?_⟩, fun j hj₁ hj₂ => ?_⟩
    · rw [h1eq, consLetter_val_succ, consLetter_val_zero]
      dsimp only
      omega
    · rw [h1eq]; rfl
    · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · exact (hj₁ rfl).elim
      · rcases Fin.eq_zero_or_eq_succ j' with rfl | ⟨r, rfl⟩
        · exact (hj₂ h1eq.symm).elim
        · simp

/-- $\Pi_{1,k} \cong P_k$. -/
def kPellGraphOneIsoPathGraph (k : ℕ) : kPellGraph 1 k ≃g SimpleGraph.pathGraph k where
  toEquiv := kPellStringOneEquiv k
  map_rel_iff' := by
    intro u v
    rw [SimpleGraph.pathGraph_adj, kPellGraph_adj_iff, kPellSingleAdj_iff, kPellPairAdj_iff]
    have huval : (kPellStringOneEquiv k u).val = (u.1 0).val := kPellStringOneEquiv_val u
    have hvval : (kPellStringOneEquiv k v).val = (v.1 0).val := kPellStringOneEquiv_val v
    rw [huval, hvval]
    constructor
    · intro hstep
      left
      refine ⟨0, (kPellStringOneEquiv k u).isLt, (kPellStringOneEquiv k v).isLt, hstep, ?_⟩
      intro j hj; fin_cases j; exact (hj rfl).elim
    · rintro (⟨i, _, _, hstep, _⟩ | ⟨i, hi, _, _⟩)
      · fin_cases i; exact hstep
      · omega

@[simp] theorem kPellGraphOneIsoPathGraph_apply {k : ℕ} (u : KPellString 1 k) :
    kPellGraphOneIsoPathGraph k u = kPellStringOneEquiv k u := by
  unfold kPellGraphOneIsoPathGraph; rfl

/-- The non-`kk` vertices of $\Pi_{n+2,k}$ induce a subgraph isomorphic to
$P_k \square \Pi_{n+1,k}$. -/
def kPellGraphNonKKIsoBoxProd (n k : ℕ) :
    (kPellGraph (n + 2) k).induce {w : KPellString (n + 2) k | (w.1 0).val < k} ≃g
      SimpleGraph.pathGraph k □ kPellGraph (n + 1) k where
  toFun w := (⟨(w.1.1 0).val, w.2⟩, ⟨fun i => w.1.1 i.succ, by
    have hw := (isKPellWord_iff w.1.1).mp w.1.2
    rw [List.ofFn_succ, isKPellList_cons_of_lt w.2] at hw
    exact (isKPellWord_iff _).mpr hw⟩)
  invFun p := ⟨consLetter p.1 p.2, by simp⟩
  left_inv w := by
    apply Subtype.ext; apply Subtype.ext
    funext i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · exact Fin.ext (by simp)
    · simp
  right_inv p := by
    rcases p with ⟨a, u⟩
    simp
  map_rel_iff' := by
    intro w₁ w₂
    let p₁ : Fin k × KPellString (n + 1) k :=
      (⟨(w₁.1.1 0).val, w₁.2⟩, ⟨fun i => w₁.1.1 i.succ, by
        have h := (isKPellWord_iff w₁.1.1).mp w₁.1.2
        rw [List.ofFn_succ, isKPellList_cons_of_lt w₁.2] at h
        exact (isKPellWord_iff _).mpr h⟩)
    let p₂ : Fin k × KPellString (n + 1) k :=
      (⟨(w₂.1.1 0).val, w₂.2⟩, ⟨fun i => w₂.1.1 i.succ, by
        have h := (isKPellWord_iff w₂.1.1).mp w₂.1.2
        rw [List.ofFn_succ, isKPellList_cons_of_lt w₂.2] at h
        exact (isKPellWord_iff _).mpr h⟩)
    have hw₁ : w₁.1 = consLetter p₁.1 p₁.2 := by
      apply Subtype.ext; funext i
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · exact Fin.ext (by simp [p₁])
      · simp [p₁]
    have hw₂ : w₂.1 = consLetter p₂.1 p₂.2 := by
      apply Subtype.ext; funext i
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · exact Fin.ext (by simp [p₂])
      · simp [p₂]
    change (SimpleGraph.pathGraph k □ kPellGraph (n + 1) k).Adj p₁ p₂ ↔
      (kPellGraph (n + 2) k).Adj w₁.1 w₂.1
    rw [hw₁, hw₂, consLetter_adj_consLetter_iff, SimpleGraph.boxProd_adj,
      SimpleGraph.pathGraph_adj]
    tauto

/-- $\Pi_{0,k} \cong K_1$ (the edgeless graph on one vertex). -/
def kPellGraphZeroIsoBot (k : ℕ) : kPellGraph 0 k ≃g (⊥ : SimpleGraph Unit) where
  toEquiv := kPellStringZeroEquiv k
  map_rel_iff' := by
    intro u v
    have huv : u = v := (kPellStringZeroEquiv k).injective (Subsingleton.elim _ _)
    subst huv
    simp

@[simp] theorem kPellGraphZeroIsoBot_apply {k : ℕ} (u : KPellString 0 k) :
    kPellGraphZeroIsoBot k u = () := by
  unfold kPellGraphZeroIsoBot; rfl

/-- Each copy $j \Pi_{n+1,k}$ ($j \in \{0, \dots, k - 1\}$) in the fundamental decomposition of
$\Pi_{n+2,k}$ is isomorphic to $\Pi_{n+1,k}$. -/
def kPellGraphHeadLetterIso (n k : ℕ) (a : Fin k) :
    (kPellGraph (n + 2) k).induce {w : KPellString (n + 2) k | (w.1 0).val = a.val} ≃g
      kPellGraph (n + 1) k where
  toFun w := ⟨fun i => w.1.1 i.succ, by
    have hw := (isKPellWord_iff w.1.1).mp w.1.2
    have h0 : (w.1.1 0).val < k := by have hmem : (w.1.1 0).val = a.val := w.2; omega
    rw [List.ofFn_succ, isKPellList_cons_of_lt h0] at hw
    exact (isKPellWord_iff _).mpr hw⟩
  invFun u := ⟨consLetter a u, by simp⟩
  left_inv w := by
    apply Subtype.ext; apply Subtype.ext
    funext i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · exact Fin.ext (by simp only [consLetter_val_zero]; exact (w.2 : (w.1.1 0).val = a.val).symm)
    · simp
  right_inv u := by
    apply Subtype.ext
    funext i
    simp
  map_rel_iff' := by
    intro w₁ w₂
    let u₁ : KPellString (n + 1) k := ⟨fun i => w₁.1.1 i.succ, by
      have h := (isKPellWord_iff w₁.1.1).mp w₁.1.2
      have h0 : (w₁.1.1 0).val < k := by have hmem : (w₁.1.1 0).val = a.val := w₁.2; omega
      rw [List.ofFn_succ, isKPellList_cons_of_lt h0] at h
      exact (isKPellWord_iff _).mpr h⟩
    let u₂ : KPellString (n + 1) k := ⟨fun i => w₂.1.1 i.succ, by
      have h := (isKPellWord_iff w₂.1.1).mp w₂.1.2
      have h0 : (w₂.1.1 0).val < k := by have hmem : (w₂.1.1 0).val = a.val := w₂.2; omega
      rw [List.ofFn_succ, isKPellList_cons_of_lt h0] at h
      exact (isKPellWord_iff _).mpr h⟩
    have hw₁ : w₁.1 = consLetter a u₁ := by
      apply Subtype.ext; funext i
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · exact Fin.ext (by simp only [consLetter_val_zero]; exact (w₁.2 : (w₁.1.1 0).val = a.val))
      · simp [u₁]
    have hw₂ : w₂.1 = consLetter a u₂ := by
      apply Subtype.ext; funext i
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · exact Fin.ext (by simp only [consLetter_val_zero]; exact (w₂.2 : (w₂.1.1 0).val = a.val))
      · simp [u₂]
    change (kPellGraph (n + 1) k).Adj u₁ u₂ ↔ (kPellGraph (n + 2) k).Adj w₁.1 w₂.1
    rw [hw₁, hw₂, consLetter_adj_consLetter_iff]
    constructor
    · intro h; exact Or.inr ⟨rfl, h⟩
    · rintro (⟨hstep, _⟩ | ⟨_, h⟩)
      · omega
      · exact h

@[simp] theorem kPellGraphHeadLetterIso_apply_val {n k : ℕ} (a : Fin k)
    (w : {w : KPellString (n + 2) k | (w.1 0).val = a.val}) (i : Fin (n + 1)) :
    (kPellGraphHeadLetterIso n k a w).1 i = w.1.1 i.succ := by
  unfold kPellGraphHeadLetterIso; rfl

@[simp] theorem kPellGraphHeadLetterIso_symm_apply {n k : ℕ} (a : Fin k)
    (u : KPellString (n + 1) k) :
    ((kPellGraphHeadLetterIso n k a).symm u).1 = consLetter a u := by
  unfold kPellGraphHeadLetterIso; rfl

/-- The subgraph $kk\Pi_{n,k}$ induced by generalized Pell strings of length $n + 2$ starting
with $k$ (and hence with $kk$) is isomorphic to $\Pi_{n,k}$. -/
def kPellGraphHeadKKIso (n k : ℕ) :
    (kPellGraph (n + 2) k).induce {w : KPellString (n + 2) k | (w.1 0).val = k} ≃g
      kPellGraph n k where
  toFun w := ⟨fun i => w.1.1 i.succ.succ, by
    have hw := (isKPellWord_iff w.1.1).mp w.1.2
    have h0k : w.1.1 0 = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext w.2
    rw [List.ofFn_succ, List.ofFn_succ, h0k, isKPellList_cons_k_cons] at hw
    exact (isKPellWord_iff _).mpr hw.2⟩
  invFun v := ⟨consKK v, by simp⟩
  left_inv w := by
    have hw := (isKPellWord_iff w.1.1).mp w.1.2
    have h0k : w.1.1 0 = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext w.2
    rw [List.ofFn_succ, List.ofFn_succ, h0k, isKPellList_cons_k_cons] at hw
    have h1k : w.1.1 1 = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hw.1
    apply Subtype.ext; apply Subtype.ext; funext i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · simpa using h0k.symm
    · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨r, rfl⟩
      · simpa using h1k.symm
      · simp
  right_inv v := by
    apply Subtype.ext; funext i; simp
  map_rel_iff' := by
    intro w₁ w₂
    have hw₁_list := (isKPellWord_iff w₁.1.1).mp w₁.1.2
    have h10k : w₁.1.1 0 = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext w₁.2
    rw [List.ofFn_succ, List.ofFn_succ, h10k, isKPellList_cons_k_cons] at hw₁_list
    have h11k : w₁.1.1 1 = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hw₁_list.1
    have hw₂_list := (isKPellWord_iff w₂.1.1).mp w₂.1.2
    have h20k : w₂.1.1 0 = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext w₂.2
    rw [List.ofFn_succ, List.ofFn_succ, h20k, isKPellList_cons_k_cons] at hw₂_list
    have h21k : w₂.1.1 1 = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hw₂_list.1
    let v₁ : KPellString n k := ⟨fun i => w₁.1.1 i.succ.succ, (isKPellWord_iff _).mpr hw₁_list.2⟩
    let v₂ : KPellString n k := ⟨fun i => w₂.1.1 i.succ.succ, (isKPellWord_iff _).mpr hw₂_list.2⟩
    have hw₁ : w₁.1 = consKK v₁ := by
      apply Subtype.ext; funext i
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · simpa using h10k
      · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨r, rfl⟩
        · simpa using h11k
        · simp [v₁]
    have hw₂ : w₂.1 = consKK v₂ := by
      apply Subtype.ext; funext i
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · simpa using h20k
      · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨r, rfl⟩
        · simpa using h21k
        · simp [v₂]
    change (kPellGraph n k).Adj v₁ v₂ ↔ (kPellGraph (n + 2) k).Adj w₁.1 w₂.1
    rw [hw₁, hw₂, consKK_adj_consKK_iff]

@[simp] theorem kPellGraphHeadKKIso_apply_val {n k : ℕ}
    (w : {w : KPellString (n + 2) k | (w.1 0).val = k}) (i : Fin n) :
    (kPellGraphHeadKKIso n k w).1 i = w.1.1 i.succ.succ := by
  unfold kPellGraphHeadKKIso; rfl

@[simp] theorem kPellGraphHeadKKIso_symm_apply {n k : ℕ} (v : KPellString n k) :
    ((kPellGraphHeadKKIso n k).symm v).1 = consKK v := by
  unfold kPellGraphHeadKKIso; rfl

/-- Among all non-`kk` vertices `w` of $\Pi_{n+2,k}$, a vertex `consKK v` in $kk\Pi_{n,k}$ is
adjacent to `w` if and only if `w = consLetter ⟨k - 1, _⟩ (consLetter ⟨k - 1, _⟩ v)`, which lies
in $(k - 1)\Pi_{n+1,k}$. -/
theorem adj_consKK_of_head_lt_iff {n k : ℕ} (hk : 2 ≤ k) (v : KPellString n k)
    {w : KPellString (n + 2) k} (hw : (w.1 0).val < k) :
    (kPellGraph (n + 2) k).Adj (consKK v) w ↔
      w = consLetter ⟨k - 1, by omega⟩ (consLetter ⟨k - 1, by omega⟩ v) := by
  let a : Fin k := ⟨(w.1 0).val, hw⟩
  let u : KPellString (n + 1) k := ⟨fun i => w.1 i.succ, by
    have h := (isKPellWord_iff w.1).mp w.2
    rw [List.ofFn_succ, isKPellList_cons_of_lt hw] at h
    exact (isKPellWord_iff _).mpr h⟩
  have hwu : w = consLetter a u := by
    apply Subtype.ext; funext i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · exact Fin.ext (by simp [a])
    · simp [u]
  rw [hwu, (kPellGraph (n + 2) k).adj_comm, consLetter_adj_consKK_iff]
  constructor
  · rintro ⟨ha, hu⟩
    have ha_eq : a = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp only [a] at ha ⊢; omega)
    rw [ha_eq, hu]
  · intro h
    obtain ⟨ha, hu⟩ := Prod.mk.inj (@consLetter_injective (n + 1) k (a, u) _ h)
    have hval : a.val = k - 1 := congrArg Fin.val ha
    exact ⟨by omega, hu⟩

/-- Each vertex `consKK v` from $kk\Pi_{n,k}$ has a unique neighbor among the non-`kk` vertices
of $\Pi_{n+2,k}$ (namely `(k - 1)(k - 1) v` in $(k - 1)\Pi_{n+1,k}$). -/
theorem existsUnique_neighbor_consKK {n k : ℕ} (hk : 2 ≤ k) (v : KPellString n k) :
    ∃! u : {w : KPellString (n + 2) k // (w.1 0).val < k},
      (kPellGraph (n + 2) k).Adj (consKK v) u.1 := by
  let k1 : Fin k := ⟨k - 1, by omega⟩
  refine ⟨⟨consLetter k1 (consLetter k1 v), by simp⟩, ?_, ?_⟩
  · exact (adj_consKK_of_head_lt_iff hk v (by simp)).mpr rfl
  · intro u hu
    apply Subtype.ext
    exact (adj_consKK_of_head_lt_iff hk v u.2).mp hu

/-! ### 4. Letter Counts and Run Counts -/

/-- The number $|t|_a$ of occurrences of letter $a$ in a word $t : \text{Fin } n \to \alpha$. -/
def countLetter {n : ℕ} {α : Type*} [DecidableEq α] (t : Fin n → α) (a : α) : ℕ :=
  (Finset.univ.filter fun i : Fin n => t i = a).card

theorem countLetter_def {n : ℕ} {α : Type*} [DecidableEq α] (t : Fin n → α) (a : α) :
    countLetter t a = (Finset.univ.filter fun i : Fin n => t i = a).card := by
  unfold countLetter; rfl

/-- The number of runs (maximal contiguous blocks) of letter $a$ in a word $t$, equal to the
number of positions `i` where `t i = a` and either `i = 0` or `t (i - 1) ≠ a`. -/
def countRuns {n : ℕ} {α : Type*} [DecidableEq α] (t : Fin n → α) (a : α) : ℕ :=
  (Finset.univ.filter fun i : Fin n =>
    t i = a ∧ ∀ (h : 0 < i.val), t ⟨i.val - 1, by omega⟩ ≠ a).card

theorem countRuns_def {n : ℕ} {α : Type*} [DecidableEq α] (t : Fin n → α) (a : α) :
    countRuns t a = (Finset.univ.filter fun i : Fin n =>
      t i = a ∧ ∀ (h : 0 < i.val), t ⟨i.val - 1, by omega⟩ ≠ a).card := by
  unfold countRuns; rfl

theorem sum_countLetter {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α] (t : Fin n → α) :
    ∑ a : α, countLetter t a = n := by
  simp only [countLetter_def]
  rw [← Finset.card_biUnion]
  · have hunion : (Finset.univ.biUnion fun a : α =>
        Finset.univ.filter fun i : Fin n => t i = a) = Finset.univ := by
      ext i; simp
    rw [hunion, Finset.card_univ, Fintype.card_fin]
  · intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro i hi₁ hi₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    exact hab (hi₁.symm.trans hi₂)

end Papers.arxiv_2307_13317
