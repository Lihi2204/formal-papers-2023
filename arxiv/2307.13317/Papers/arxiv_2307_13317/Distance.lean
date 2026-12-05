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

public import Papers.arxiv_2307_13317.Embedding

/-!
# List-Level Distance Toolkit for Generalized Pell Graphs $\Pi_{n,k}$

This module develops a list-level distance and block decomposition toolkit for generalized Pell
graphs $\Pi_{n,k}$ via the isometric embedding $\varphi'$ (`arXiv:2307.13317v2`), and
establishes:
- **Proposition 4.1** (`prop:radius`, `main.tex:524-527`):
  $\mathrm{rad}(\Pi_{n,k}) = \lfloor kn / 2 \rfloor$ for all $n \ge 1$ and $k \ge 2$.
- **Proposition 4.3** (`prop:diameter`, `main.tex:859-862`):
  $\mathrm{diam}(\Pi_{n,k}) = nk - \lceil n / 2 \rceil$ for all $n \ge 1$ and $k \ge 2$.

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2307_13317

open SimpleGraph

/-! ### 1. List-Level Distance `kPellListDist` and Block Decomposition `blockOf` -/

/-- Construct a `KPellString n k` from a valid generalized Pell list of length `n`. -/
def kPellStringOfList {n k : ℕ} (l : List (Fin (k + 1))) (hlen : l.length = n)
    (hp : IsKPellList k l) : KPellString n k :=
  ⟨fun i => l[i.val]'(by omega), by
    rw [isKPellWord_iff]
    have hof : List.ofFn (fun i : Fin n => l[i.val]'(by omega)) = l := by
      apply List.ext_getElem
      · simp [hlen]
      · intro i hi₁ hi₂; simp
    rwa [hof]⟩

@[simp] theorem kPellStringOfList_val {n k : ℕ} (l : List (Fin (k + 1))) (hlen : l.length = n)
    (hp : IsKPellList k l) (i : Fin n) :
    (kPellStringOfList l hlen hp).1 i = l[i.val]'(by omega) := by
  unfold kPellStringOfList; rfl

@[simp] theorem ofFn_kPellStringOfList {n k : ℕ} (l : List (Fin (k + 1))) (hlen : l.length = n)
    (hp : IsKPellList k l) :
    List.ofFn (kPellStringOfList l hlen hp).1 = l := by
  apply List.ext_getElem
  · simp [hlen]
  · intro i hi₁ hi₂; simp

/-- List-level distance on generalized Pell lists induced by the isometric embedding $\varphi'$. -/
def kPellListDist (k : ℕ) (l₁ l₂ : List (Fin (k + 1))) : ℕ :=
  listHammingDist (phiPrimeList k l₁) (phiPrimeList k l₂)

theorem kPellListDist_def (k : ℕ) (l₁ l₂ : List (Fin (k + 1))) :
    kPellListDist k l₁ l₂ = listHammingDist (phiPrimeList k l₁) (phiPrimeList k l₂) := by
  unfold kPellListDist; rfl

@[simp] theorem kPellListDist_nil (k : ℕ) : kPellListDist k [] [] = 0 := by
  rw [kPellListDist_def, phiPrimeList_nil, listHammingDist_nil]

theorem kPellListDist_self (k : ℕ) (l : List (Fin (k + 1))) : kPellListDist k l l = 0 := by
  rw [kPellListDist_def, listHammingDist_self]

theorem kPellListDist_comm (k : ℕ) (l₁ l₂ : List (Fin (k + 1))) :
    kPellListDist k l₁ l₂ = kPellListDist k l₂ l₁ := by
  rw [kPellListDist_def, kPellListDist_def, listHammingDist_comm]

theorem dist_kPellGraph_eq_kPellListDist {n k : ℕ} (hk : 2 ≤ k) (u v : KPellString n k) :
    (kPellGraph n k).dist u v = kPellListDist k (List.ofFn u.1) (List.ofFn v.1) := by
  rw [kPellListDist_def, dist_kPellGraph_eq_listHammingDist hk]

theorem edist_kPellGraph_eq_kPellListDist {n k : ℕ} (hk : 2 ≤ k) (u v : KPellString n k) :
    (kPellGraph n k).edist u v = (kPellListDist k (List.ofFn u.1) (List.ofFn v.1) : ℕ∞) := by
  rw [edist_kPellGraph_eq_hammingDist_phiPrime hk, hammingDist_phiPrime_eq_listHammingDist,
    kPellListDist_def]

theorem phiPrimeList_append {k : ℕ} {l₁ l₂ : List (Fin (k + 1))} (h₁ : IsKPellList k l₁) :
    phiPrimeList k (l₁ ++ l₂) = phiPrimeList k l₁ ++ phiPrimeList k l₂ := by
  suffices ∀ n (l₁ : List (Fin (k + 1))), l₁.length = n → IsKPellList k l₁ →
      phiPrimeList k (l₁ ++ l₂) = phiPrimeList k l₁ ++ phiPrimeList k l₂ from
    this l₁.length l₁ rfl h₁
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l₁ hn h₁
    match l₁ with
    | [] => simp
    | a :: t =>
      by_cases ha : a.val < k
      · rw [isKPellList_cons_of_lt ha] at h₁
        rw [List.cons_append, phiPrimeList_cons_of_lt ha, phiPrimeList_cons_of_lt ha,
          List.append_assoc, ih t.length (by simp at hn; omega) t rfl h₁]
      · have hak : a = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by have := a.isLt; dsimp only; omega)
        subst hak
        match t with
        | [] => exact (isKPellList_cons_k_nil k h₁).elim
        | b :: t' =>
          rw [isKPellList_cons_k_cons] at h₁
          rw [List.cons_append, List.cons_append, phiPrimeList_cons_k_cons,
            phiPrimeList_cons_k_cons, List.append_assoc,
            ih t'.length (by simp at hn; omega) t' rfl h₁.2]

theorem kPellListDist_append {k : ℕ} (hk : 2 ≤ k) {l₁ l₂ r₁ r₂ : List (Fin (k + 1))}
    (h₁ : IsKPellList k l₁) (h₂ : IsKPellList k l₂) (hlen : l₁.length = l₂.length) :
    kPellListDist k (l₁ ++ r₁) (l₂ ++ r₂) =
      kPellListDist k l₁ l₂ + kPellListDist k r₁ r₂ := by
  rw [kPellListDist_def, kPellListDist_def, kPellListDist_def,
    phiPrimeList_append h₁, phiPrimeList_append h₂]
  apply listHammingDist_append
  rw [length_phiPrimeList hk h₁, length_phiPrimeList hk h₂, hlen]

theorem kPellListDist_cons_lt_cons_lt {k : ℕ} (hk : 2 ≤ k) {a b : Fin (k + 1)}
    (ha : a.val < k) (hb : b.val < k) (l₁ l₂ : List (Fin (k + 1))) :
    kPellListDist k (a :: l₁) (b :: l₂) =
      (a.val - b.val) + (b.val - a.val) + kPellListDist k l₁ l₂ := by
  rw [kPellListDist_def, kPellListDist_def, phiPrimeList_cons_of_lt ha,
    phiPrimeList_cons_of_lt hb, listHammingDist_append (by simp),
    listHammingDist_singleBlock_singleBlock hk ha hb]

theorem kPellListDist_cons_kk_cons_kk {k : ℕ} (b₁ b₂ : Fin (k + 1))
    (l₁ l₂ : List (Fin (k + 1))) :
    kPellListDist k (⟨k, Nat.lt_succ_self k⟩ :: b₁ :: l₁)
      (⟨k, Nat.lt_succ_self k⟩ :: b₂ :: l₂) = kPellListDist k l₁ l₂ := by
  rw [kPellListDist_def, kPellListDist_def, phiPrimeList_cons_k_cons, phiPrimeList_cons_k_cons,
    listHammingDist_append (by simp), listHammingDist_self, zero_add]

theorem kPellListDist_cons_lt_lt_cons_kk {k : ℕ} (hk : 2 ≤ k) {a b : Fin (k + 1)}
    (ha : a.val < k) (hb : b.val < k) (c : Fin (k + 1)) (l₁ l₂ : List (Fin (k + 1))) :
    kPellListDist k (a :: b :: l₁) (⟨k, Nat.lt_succ_self k⟩ :: c :: l₂) =
      (2 * k - 1 - a.val - b.val) + kPellListDist k l₁ l₂ := by
  rw [kPellListDist_def, kPellListDist_def, phiPrimeList_cons_of_lt ha,
    phiPrimeList_cons_of_lt hb, phiPrimeList_cons_k_cons, kkBlock_eq_append hk,
    List.append_assoc, listHammingDist_append (by simp), listHammingDist_append (by simp),
    listHammingDist_comm (singleBlock k a.val) (kkBlockHead k),
    listHammingDist_kkBlockHead_singleBlock hk ha,
    listHammingDist_singleBlock_singleBlock hk hb (by omega)]
  omega

theorem kPellListDist_cons_kk_cons_lt_lt {k : ℕ} (hk : 2 ≤ k) (c : Fin (k + 1))
    {a b : Fin (k + 1)} (ha : a.val < k) (hb : b.val < k) (l₁ l₂ : List (Fin (k + 1))) :
    kPellListDist k (⟨k, Nat.lt_succ_self k⟩ :: c :: l₁) (a :: b :: l₂) =
      (2 * k - 1 - a.val - b.val) + kPellListDist k l₁ l₂ := by
  rw [kPellListDist_comm, kPellListDist_cons_lt_lt_cons_kk hk ha hb, kPellListDist_comm]

/-- Per-coordinate `(2k - 2)`-bit block decomposition of a generalized Pell list:
each letter `a < k` maps to `singleBlock k a`, and each pair `kk` maps to
`kkBlockHead k` followed by `singleBlock k (k - 1)`. -/
def blockOf (k : ℕ) : List (Fin (k + 1)) → List (List Bool)
  | [] => []
  | a :: l =>
    if a.val < k then
      singleBlock k a.val :: blockOf k l
    else match l with
      | [] => []
      | _ :: l' => kkBlockHead k :: singleBlock k (k - 1) :: blockOf k l'

@[simp] theorem blockOf_nil (k : ℕ) : blockOf k [] = [] := by
  unfold blockOf; rfl

theorem blockOf_cons_of_lt {k : ℕ} {a : Fin (k + 1)} (ha : a.val < k)
    (l : List (Fin (k + 1))) :
    blockOf k (a :: l) = singleBlock k a.val :: blockOf k l := by
  conv_lhs => unfold blockOf
  simp [ha]

theorem blockOf_cons_k_cons {k : ℕ} (b : Fin (k + 1)) (l : List (Fin (k + 1))) :
    blockOf k (⟨k, Nat.lt_succ_self k⟩ :: b :: l) =
      kkBlockHead k :: singleBlock k (k - 1) :: blockOf k l := by
  conv_lhs => unfold blockOf
  simp

theorem length_blockOf {k : ℕ} {l : List (Fin (k + 1))} (hl : IsKPellList k l) :
    (blockOf k l).length = l.length := by
  suffices ∀ n (l : List (Fin (k + 1))), l.length = n → IsKPellList k l →
      (blockOf k l).length = l.length from this l.length l rfl hl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l hn hl
    match l with
    | [] => simp
    | a :: t =>
      by_cases ha : a.val < k
      · rw [isKPellList_cons_of_lt ha] at hl
        rw [blockOf_cons_of_lt ha, List.length_cons, List.length_cons,
          ih t.length (by simp at hn; omega) t rfl hl]
      · have hak : a = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by have := a.isLt; dsimp only; omega)
        subst hak
        match t with
        | [] => exact (isKPellList_cons_k_nil k hl).elim
        | b :: t' =>
          rw [isKPellList_cons_k_cons] at hl
          rw [blockOf_cons_k_cons, List.length_cons, List.length_cons,
            List.length_cons, List.length_cons,
            ih t'.length (by simp at hn; omega) t' rfl hl.2]

theorem flatten_blockOf {k : ℕ} (hk : 2 ≤ k) {l : List (Fin (k + 1))} (hl : IsKPellList k l) :
    (blockOf k l).flatten = phiPrimeList k l := by
  suffices ∀ n (l : List (Fin (k + 1))), l.length = n → IsKPellList k l →
      (blockOf k l).flatten = phiPrimeList k l from this l.length l rfl hl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l hn hl
    match l with
    | [] => simp
    | a :: t =>
      by_cases ha : a.val < k
      · rw [isKPellList_cons_of_lt ha] at hl
        rw [blockOf_cons_of_lt ha, List.flatten_cons, phiPrimeList_cons_of_lt ha,
          ih t.length (by simp at hn; omega) t rfl hl]
      · have hak : a = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by have := a.isLt; dsimp only; omega)
        subst hak
        match t with
        | [] => exact (isKPellList_cons_k_nil k hl).elim
        | b :: t' =>
          rw [isKPellList_cons_k_cons] at hl
          rw [blockOf_cons_k_cons, List.flatten_cons, List.flatten_cons,
            phiPrimeList_cons_k_cons, kkBlock_eq_append hk, List.append_assoc,
            ih t'.length (by simp at hn; omega) t' rfl hl.2]

theorem length_mem_blockOf {k : ℕ} {l : List (Fin (k + 1))} (hl : IsKPellList k l)
    {b : List Bool} (hb : b ∈ blockOf k l) : b.length = 2 * k - 2 := by
  suffices ∀ n (l : List (Fin (k + 1))), l.length = n → IsKPellList k l →
      b ∈ blockOf k l → b.length = 2 * k - 2 from this l.length l rfl hl hb
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l hn hl hb
    match l with
    | [] => simp at hb
    | a :: t =>
      by_cases ha : a.val < k
      · rw [isKPellList_cons_of_lt ha] at hl
        rw [blockOf_cons_of_lt ha, List.mem_cons] at hb
        rcases hb with rfl | hb
        · simp
        · exact ih t.length (by simp at hn; omega) t rfl hl hb
      · have hak : a = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by have := a.isLt; dsimp only; omega)
        subst hak
        match t with
        | [] => exact (isKPellList_cons_k_nil k hl).elim
        | c :: t' =>
          rw [isKPellList_cons_k_cons] at hl
          rw [blockOf_cons_k_cons, List.mem_cons, List.mem_cons] at hb
          rcases hb with rfl | rfl | hb
          · simp
          · simp
          · exact ih t'.length (by simp at hn; omega) t' rfl hl.2 hb

/-- Sum of per-block Hamming distances between two equal-length lists of blocks. -/
def blockListDist : List (List Bool) → List (List Bool) → ℕ
  | [], [] => 0
  | b₁ :: bs₁, b₂ :: bs₂ => listHammingDist b₁ b₂ + blockListDist bs₁ bs₂
  | _, _ => 0

@[simp] theorem blockListDist_nil : blockListDist [] [] = 0 := by
  unfold blockListDist; rfl

theorem blockListDist_cons (b₁ b₂ : List Bool) (bs₁ bs₂ : List (List Bool)) :
    blockListDist (b₁ :: bs₁) (b₂ :: bs₂) =
      listHammingDist b₁ b₂ + blockListDist bs₁ bs₂ := by
  conv_lhs => unfold blockListDist

theorem listHammingDist_flatten {m : ℕ} {bs₁ bs₂ : List (List Bool)}
    (hlen : bs₁.length = bs₂.length)
    (h₁ : ∀ b ∈ bs₁, b.length = m) (h₂ : ∀ b ∈ bs₂, b.length = m) :
    listHammingDist bs₁.flatten bs₂.flatten = blockListDist bs₁ bs₂ := by
  induction bs₁ generalizing bs₂ with
  | nil =>
    cases bs₂ with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons b₁ t₁ ih =>
    cases bs₂ with
    | nil => simp at hlen
    | cons b₂ t₂ =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      rw [List.flatten_cons, List.flatten_cons, blockListDist_cons,
        listHammingDist_append (by rw [h₁ b₁ List.mem_cons_self, h₂ b₂ List.mem_cons_self])]
      congr 1
      exact ih hlen (fun b hb => h₁ b (List.mem_cons_of_mem _ hb))
        (fun b hb => h₂ b (List.mem_cons_of_mem _ hb))

theorem kPellListDist_eq_blockListDist {k : ℕ} (hk : 2 ≤ k) {l₁ l₂ : List (Fin (k + 1))}
    (h₁ : IsKPellList k l₁) (h₂ : IsKPellList k l₂) (hlen : l₁.length = l₂.length) :
    kPellListDist k l₁ l₂ = blockListDist (blockOf k l₁) (blockOf k l₂) := by
  rw [kPellListDist_def, ← flatten_blockOf hk h₁, ← flatten_blockOf hk h₂]
  exact listHammingDist_flatten (by rw [length_blockOf h₁, length_blockOf h₂, hlen])
    (fun b hb => length_mem_blockOf h₁ hb) (fun b hb => length_mem_blockOf h₂ hb)

/-! ### 2. Pair Counts `kkCount` and `maxDisjoint` -/

/-- Number of `kk` pairs in a generalized Pell list (equals `|l|_k / 2`). -/
def kkCount (k : ℕ) : List (Fin (k + 1)) → ℕ
  | [] => 0
  | a :: l =>
    if a.val < k then kkCount k l
    else match l with
      | [] => 0
      | _ :: l' => 1 + kkCount k l'

@[simp] theorem kkCount_nil (k : ℕ) : kkCount k [] = 0 := by
  unfold kkCount; rfl

theorem kkCount_cons_of_lt {k : ℕ} {a : Fin (k + 1)} (ha : a.val < k)
    (l : List (Fin (k + 1))) : kkCount k (a :: l) = kkCount k l := by
  conv_lhs => unfold kkCount
  simp [ha]

theorem kkCount_cons_k_cons {k : ℕ} (b : Fin (k + 1)) (l : List (Fin (k + 1))) :
    kkCount k (⟨k, Nat.lt_succ_self k⟩ :: b :: l) = 1 + kkCount k l := by
  conv_lhs => unfold kkCount
  simp

theorem kkCount_pos_of_mem_k {k : ℕ} {l : List (Fin (k + 1))} (hl : IsKPellList k l)
    (hmem : ⟨k, Nat.lt_succ_self k⟩ ∈ l) : 1 ≤ kkCount k l := by
  suffices ∀ n (l : List (Fin (k + 1))), l.length = n → IsKPellList k l →
      ⟨k, Nat.lt_succ_self k⟩ ∈ l → 1 ≤ kkCount k l from this l.length l rfl hl hmem
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l hn hl hmem
    match l with
    | [] => simp at hmem
    | a :: t =>
      by_cases ha : a.val < k
      · rw [isKPellList_cons_of_lt ha] at hl
        rw [kkCount_cons_of_lt ha]
        rw [List.mem_cons] at hmem
        rcases hmem with rfl | ht
        · simp at ha
        · exact ih t.length (by simp at hn; omega) t rfl hl ht
      · have hak : a = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by have := a.isLt; dsimp only; omega)
        subst hak
        match t with
        | [] => exact (isKPellList_cons_k_nil k hl).elim
        | b :: t' =>
          rw [kkCount_cons_k_cons]; omega

/-- Greedy maximum number of disjoint adjacent occurrences of `x` in a list. -/
def maxDisjoint {α : Type*} [DecidableEq α] (x : α) : List α → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: l =>
    if a = x ∧ b = x then 1 + maxDisjoint x l else maxDisjoint x (b :: l)

@[simp] theorem maxDisjoint_nil {α : Type*} [DecidableEq α] (x : α) :
    maxDisjoint x [] = 0 := by
  unfold maxDisjoint; rfl

@[simp] theorem maxDisjoint_singleton {α : Type*} [DecidableEq α] (x a : α) :
    maxDisjoint x [a] = 0 := by
  unfold maxDisjoint; rfl

theorem maxDisjoint_cons_cons {α : Type*} [DecidableEq α] (x a b : α) (l : List α) :
    maxDisjoint x (a :: b :: l) =
      if a = x ∧ b = x then 1 + maxDisjoint x l else maxDisjoint x (b :: l) := by
  conv_lhs => unfold maxDisjoint

theorem maxDisjoint_cons_of_ne {α : Type*} [DecidableEq α] {x a : α} (ha : a ≠ x)
    (l : List α) : maxDisjoint x (a :: l) = maxDisjoint x l := by
  cases l with
  | nil => simp
  | cons b t => rw [maxDisjoint_cons_cons]; simp [ha]

theorem maxDisjoint_le_cons {α : Type*} [DecidableEq α] (x a : α) (l : List α) :
    maxDisjoint x l ≤ maxDisjoint x (a :: l) := by
  suffices ∀ n (a : α) (l : List α), l.length = n → maxDisjoint x l ≤ maxDisjoint x (a :: l) from
    this l.length a l rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a l hn
    by_cases ha : a = x
    · rw [ha]
      cases l with
      | nil => simp
      | cons b t =>
        cases t with
        | nil => simp
        | cons c t' =>
          by_cases hb : b = x
          · rw [hb, maxDisjoint_cons_cons, maxDisjoint_cons_cons]
            simp only [and_self, ↓reduceIte]
            by_cases hc : c = x
            · rw [hc]
              simp only [and_self, ↓reduceIte]
              have := ih t'.length (by simp at hn; omega) x t' rfl
              omega
            · simp only [hc, and_false, ↓reduceIte, maxDisjoint_cons_of_ne hc]
              omega
          · conv_rhs => rw [maxDisjoint_cons_cons]
            simp [hb]
    · rw [maxDisjoint_cons_of_ne ha]

theorem maxDisjoint_replicate {α : Type*} [DecidableEq α] (x : α) (n : ℕ) :
    maxDisjoint x (List.replicate n x) = n / 2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp
    | 1 => simp
    | m + 2 =>
      rw [List.replicate_succ, List.replicate_succ, maxDisjoint_cons_cons]
      simp only [and_self, ↓reduceIte]
      rw [ih m (by omega)]
      omega

/-- Fundamental greedy-pairing bound:
$2 |l|_x \le |l| + 2 \mathrm{maxDisjoint}(x, l) + (|l| \bmod 2)$,
equivalently $|l|_x \le 2 p + \lceil (|l| - 2p)/2 \rceil$. -/
theorem two_mul_count_le_length_add_two_mul_maxDisjoint {α : Type*} [DecidableEq α]
    (x : α) (l : List α) :
    2 * l.count x ≤ l.length + 2 * maxDisjoint x l + l.length % 2 := by
  suffices ∀ n (l : List α), l.length = n →
      2 * l.count x ≤ l.length + 2 * maxDisjoint x l + l.length % 2 from
    this l.length l rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l hn
    cases l with
    | nil => simp
    | cons a l' =>
      cases l' with
      | nil =>
        simp only [List.count_singleton, List.length_singleton, maxDisjoint_singleton]
        by_cases h : a = x <;> simp [h]
      | cons b t =>
        by_cases ha : a = x
        · rw [ha]
          by_cases hb : b = x
          · rw [hb, maxDisjoint_cons_cons, List.count_cons_self, List.count_cons_self]
            simp only [and_self, ↓reduceIte, List.length_cons]
            have hih := ih t.length (by simp at hn; omega) t rfl
            omega
          · rw [maxDisjoint_cons_cons, List.count_cons_self, List.count_cons_of_ne hb]
            simp only [hb, and_false, ↓reduceIte, maxDisjoint_cons_of_ne hb, List.length_cons]
            have hih := ih t.length (by simp at hn; omega) t rfl
            omega
        · rw [maxDisjoint_cons_of_ne ha, List.count_cons_of_ne ha]
          have hih := ih (b :: t).length (by simp at hn ⊢; omega) (b :: t) rfl
          simp only [List.length_cons] at hih ⊢
          omega

/-! ### 3. Universal Upper Bounds on `kPellListDist` -/

/-- Universal upper bound for words over `{a, b}` with `a = (k - 1)/2`, `b = (k + 1)/2` (`k` odd):
$d(t, u) \le |t|_a \cdot a + |t|_b \cdot b + \mathrm{maxDisjoint}(a, t)$. -/
theorem kPellListDist_le_of_mem_ab {k : ℕ} (hk : 2 ≤ k) (hko : Odd k)
    {t u : List (Fin (k + 1))} (hlen : t.length = u.length)
    (hu : IsKPellList k u)
    (ht : ∀ x ∈ t, x.val = (k - 1) / 2 ∨ x.val = (k + 1) / 2) :
    kPellListDist k t u ≤
      t.count ⟨(k - 1) / 2, by omega⟩ * ((k - 1) / 2) +
      t.count ⟨(k + 1) / 2, by omega⟩ * ((k + 1) / 2) +
      maxDisjoint ⟨(k - 1) / 2, by omega⟩ t := by
  have hk3 : 3 ≤ k := by rcases hko with ⟨r, rfl⟩; omega
  let aF : Fin (k + 1) := ⟨(k - 1) / 2, by omega⟩
  let bF : Fin (k + 1) := ⟨(k + 1) / 2, by omega⟩
  have hab_ne : aF ≠ bF := by
    intro h; have := congrArg Fin.val h; dsimp [aF, bF] at this; omega
  have h2a : 2 * ((k - 1) / 2) = k - 1 := by rcases hko with ⟨r, rfl⟩; omega
  have h2b : 2 * ((k + 1) / 2) = k + 1 := by rcases hko with ⟨r, rfl⟩; omega
  suffices ∀ n (t u : List (Fin (k + 1))), u.length = n → t.length = u.length →
      IsKPellList k u → (∀ x ∈ t, x.val = (k - 1) / 2 ∨ x.val = (k + 1) / 2) →
      kPellListDist k t u ≤
        t.count aF * ((k - 1) / 2) + t.count bF * ((k + 1) / 2) + maxDisjoint aF t from
    this u.length t u rfl hlen hu ht
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro t u hn hlen hu ht
    cases u with
    | nil =>
      cases t with
      | nil => simp
      | cons _ _ => simp at hlen
    | cons u₀ u' =>
      cases t with
      | nil => simp at hlen
      | cons t₀ t' =>
        have ht₀ := ht t₀ List.mem_cons_self
        have ht' : ∀ x ∈ t', x.val = (k - 1) / 2 ∨ x.val = (k + 1) / 2 :=
          fun x hx => ht x (List.mem_cons_of_mem _ hx)
        by_cases hu₀ : u₀.val < k
        · rw [isKPellList_cons_of_lt hu₀] at hu
          have hih := ih u'.length (by simp at hn; omega) t' u' rfl (by simp at hlen; omega) hu ht'
          have hmd := maxDisjoint_le_cons aF t₀ t'
          rw [kPellListDist_cons_lt_cons_lt hk (by omega) hu₀]
          rcases ht₀ with hta | htb
          · have ht₀eq : t₀ = aF := Fin.ext hta
            rw [ht₀eq] at hmd ⊢
            rw [List.count_cons_self, List.count_cons_of_ne hab_ne, Nat.add_mul, one_mul]
            dsimp only [aF] at *
            omega
          · have ht₀eq : t₀ = bF := Fin.ext htb
            rw [ht₀eq] at hmd ⊢
            rw [List.count_cons_of_ne hab_ne.symm, List.count_cons_self, Nat.add_mul, one_mul]
            dsimp only [bF] at *
            omega
        · have hu₀k : u₀ = ⟨k, Nat.lt_succ_self k⟩ :=
            Fin.ext (by have := u₀.isLt; dsimp only; omega)
          subst hu₀k
          cases u' with
          | nil => exact (isKPellList_cons_k_nil k hu).elim
          | cons u₁ u'' =>
            cases t' with
            | nil => simp at hlen
            | cons t₁ t'' =>
              rw [isKPellList_cons_k_cons] at hu
              have ht₁ := ht t₁ (List.mem_cons_of_mem _ List.mem_cons_self)
              have ht'' : ∀ x ∈ t'', x.val = (k - 1) / 2 ∨ x.val = (k + 1) / 2 :=
                fun x hx => ht x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
              have hih := ih u''.length (by simp at hn; omega) t'' u'' rfl
                (by simp at hlen; omega) hu.2 ht''
              have hmd2 : maxDisjoint aF t'' ≤ maxDisjoint aF (t₀ :: t₁ :: t'') :=
                (maxDisjoint_le_cons aF t₁ t'').trans (maxDisjoint_le_cons aF t₀ (t₁ :: t''))
              rw [kPellListDist_cons_lt_lt_cons_kk hk (by omega) (by omega)]
              rcases ht₀ with h0a | h0b <;> rcases ht₁ with h1a | h1b
              · have e0 : t₀ = aF := Fin.ext h0a
                have e1 : t₁ = aF := Fin.ext h1a
                rw [e0, e1, maxDisjoint_cons_cons, List.count_cons_self, List.count_cons_self,
                  List.count_cons_of_ne hab_ne, List.count_cons_of_ne hab_ne,
                  Nat.add_mul, Nat.add_mul, one_mul]
                simp only [and_self, ↓reduceIte]
                dsimp only [aF] at *
                omega
              · have e0 : t₀ = aF := Fin.ext h0a
                have e1 : t₁ = bF := Fin.ext h1b
                rw [e0, e1] at hmd2 ⊢
                rw [List.count_cons_self, List.count_cons_of_ne hab_ne.symm,
                  List.count_cons_of_ne hab_ne, List.count_cons_self,
                  Nat.add_mul, Nat.add_mul, one_mul, one_mul]
                dsimp only [aF, bF] at *
                omega
              · have e0 : t₀ = bF := Fin.ext h0b
                have e1 : t₁ = aF := Fin.ext h1a
                rw [e0, e1] at hmd2 ⊢
                rw [List.count_cons_of_ne hab_ne.symm, List.count_cons_self,
                  List.count_cons_self, List.count_cons_of_ne hab_ne,
                  Nat.add_mul, Nat.add_mul, one_mul, one_mul]
                dsimp only [aF, bF] at *
                omega
              · have e0 : t₀ = bF := Fin.ext h0b
                have e1 : t₁ = bF := Fin.ext h1b
                rw [e0, e1] at hmd2 ⊢
                rw [List.count_cons_of_ne hab_ne.symm, List.count_cons_of_ne hab_ne.symm,
                  List.count_cons_self, List.count_cons_self,
                  Nat.add_mul, Nat.add_mul, one_mul]
                dsimp only [bF] at *
                omega

/-- Upper bound for words in $\Theta_n(k)$ (even `k`): letters in `{k/2 - 1, k/2}` with no two
consecutive `k/2 - 1` have distance at most `n * (k / 2)` from every generalized Pell word. -/
theorem kPellListDist_le_of_theta {k : ℕ} (hk : 2 ≤ k) (hke : Even k)
    {t u : List (Fin (k + 1))} (hlen : t.length = u.length)
    (hu : IsKPellList k u)
    (ht : ∀ x ∈ t, x.val = k / 2 - 1 ∨ x.val = k / 2)
    (hno : ∀ i (hi : i + 1 < t.length),
      ¬ ((t[i]'(by omega)).val = k / 2 - 1 ∧ (t[i + 1]'hi).val = k / 2 - 1)) :
    kPellListDist k t u ≤ t.length * (k / 2) := by
  have h2k : 2 * (k / 2) = k := by rcases hke with ⟨r, rfl⟩; omega
  suffices ∀ n (t u : List (Fin (k + 1))), u.length = n → t.length = u.length →
      IsKPellList k u → (∀ x ∈ t, x.val = k / 2 - 1 ∨ x.val = k / 2) →
      (∀ i (hi : i + 1 < t.length),
        ¬ ((t[i]'(by omega)).val = k / 2 - 1 ∧ (t[i + 1]'hi).val = k / 2 - 1)) →
      kPellListDist k t u ≤ t.length * (k / 2) from
    this u.length t u rfl hlen hu ht hno
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro t u hn hlen hu ht hno
    cases u with
    | nil =>
      cases t with
      | nil => simp
      | cons _ _ => simp at hlen
    | cons u₀ u' =>
      cases t with
      | nil => simp at hlen
      | cons t₀ t' =>
        have ht₀ := ht t₀ List.mem_cons_self
        have ht' : ∀ x ∈ t', x.val = k / 2 - 1 ∨ x.val = k / 2 :=
          fun x hx => ht x (List.mem_cons_of_mem _ hx)
        have hno' : ∀ i (hi : i + 1 < t'.length),
            ¬ ((t'[i]'(by omega)).val = k / 2 - 1 ∧ (t'[i + 1]'hi).val = k / 2 - 1) := by
          intro i hi
          have h := hno (i + 1) (by simp; omega)
          simpa only [List.getElem_cons_succ] using h
        by_cases hu₀ : u₀.val < k
        · rw [isKPellList_cons_of_lt hu₀] at hu
          have hih := ih u'.length (by simp at hn; omega) t' u' rfl
            (by simp at hlen; omega) hu ht' hno'
          rw [kPellListDist_cons_lt_cons_lt hk (by omega) hu₀, List.length_cons]
          have hstep : (t₀.val - u₀.val) + (u₀.val - t₀.val) ≤ k / 2 := by omega
          calc (t₀.val - u₀.val) + (u₀.val - t₀.val) + kPellListDist k t' u'
              ≤ k / 2 + t'.length * (k / 2) := Nat.add_le_add hstep hih
            _ = (t'.length + 1) * (k / 2) := by ring
        · have hu₀k : u₀ = ⟨k, Nat.lt_succ_self k⟩ :=
            Fin.ext (by have := u₀.isLt; dsimp only; omega)
          subst hu₀k
          cases u' with
          | nil => exact (isKPellList_cons_k_nil k hu).elim
          | cons u₁ u'' =>
            cases t' with
            | nil => simp at hlen
            | cons t₁ t'' =>
              rw [isKPellList_cons_k_cons] at hu
              have ht₁ := ht t₁ (List.mem_cons_of_mem _ List.mem_cons_self)
              have ht'' : ∀ x ∈ t'', x.val = k / 2 - 1 ∨ x.val = k / 2 :=
                fun x hx => ht x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
              have hno'' : ∀ i (hi : i + 1 < t''.length),
                  ¬ ((t''[i]'(by omega)).val = k / 2 - 1 ∧ (t''[i + 1]'hi).val = k / 2 - 1) := by
                intro i hi
                have h := hno (i + 2) (by simp; omega)
                simpa only [List.getElem_cons_succ] using h
              have h01 : ¬ (t₀.val = k / 2 - 1 ∧ t₁.val = k / 2 - 1) := by
                have h := hno 0 (by simp)
                simpa only [List.getElem_cons_zero, List.getElem_cons_succ] using h
              have hih := ih u''.length (by simp at hn; omega) t'' u'' rfl
                (by simp at hlen; omega) hu.2 ht'' hno''
              rw [kPellListDist_cons_lt_lt_cons_kk hk (by omega) (by omega),
                List.length_cons, List.length_cons]
              have hstep : 2 * k - 1 - t₀.val - t₁.val ≤ 2 * (k / 2) := by omega
              calc (2 * k - 1 - t₀.val - t₁.val) + kPellListDist k t'' u''
                  ≤ 2 * (k / 2) + t''.length * (k / 2) := Nat.add_le_add hstep hih
                _ = (t''.length + 1 + 1) * (k / 2) := by ring


end Papers.arxiv_2307_13317
