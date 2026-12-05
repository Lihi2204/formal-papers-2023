module

public import Mathlib.Data.Fin.Embedding
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Logic.Equiv.Defs

/-!
# Lexicographic Ranking and Unranking of Fixed-Size Subsets of `Fin n`

Self-contained computable lexicographic ranking and unranking for `k`-element subsets of `Fin n`,
replacing the removed `PaperLib.Combinatorics.LexRanking.Basic` module while preserving all public
definitions and theorem signatures in `Papers.arxiv_2303_13860.CombinadicIndexing`.

## Main definitions

- `Finset.dropZero`: removes `0` from `A : Finset (Fin (n + 1))` and shifts remaining elements
  down.
- `Finset.lexRank`: computable lexicographic rank of `A : Finset (Fin n)` among `A.card`-subsets.
- `Finset.lexUnrank`: computable inverse of `Finset.lexRank`.
- `Finset.lexRankEquiv`: canonical bijection
  `{A : Finset (Fin n) // A.card = k} ≃ Fin (n.choose k)`.
- `Finset.lexLt`: lexicographic strict order on subsets of `Fin n`.
-/

@[expose] public section

namespace Finset

/-- Remove `0` from `A : Finset (Fin (n + 1))` and shift remaining elements down by `1`. -/
def dropZero {n : ℕ} (A : Finset (Fin (n + 1))) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ i.succ ∈ A

/-- Membership characterization for `Finset.dropZero`. -/
@[simp]
theorem mem_dropZero {n : ℕ} {A : Finset (Fin (n + 1))} {i : Fin n} :
    i ∈ dropZero A ↔ i.succ ∈ A := by
  simp [dropZero]

/-- `dropZero` is a left inverse to mapping by `Fin.succEmb`. -/
@[simp]
theorem dropZero_map_succEmb {n : ℕ} (S : Finset (Fin n)) :
    dropZero (S.map (Fin.succEmb n)) = S := by
  ext i
  simp

/-- `dropZero` of an inserted `0` and `Fin.succEmb`-mapped set recovers the original set. -/
@[simp]
theorem dropZero_insert_zero_map_succEmb {n : ℕ} (S : Finset (Fin n)) :
    dropZero (insert (0 : Fin (n + 1)) (S.map (Fin.succEmb n))) = S := by
  ext i
  simp [Fin.succ_ne_zero]

private lemma map_succEmb_dropZero_eq_erase_zero {n : ℕ} (A : Finset (Fin (n + 1))) :
    (dropZero A).map (Fin.succEmb n) = A.erase 0 := by
  ext x
  refine Fin.cases ?_ (fun i ↦ ?_) x
  · simp [Fin.succ_ne_zero]
  · simp [Fin.succ_ne_zero]

/-- Cardinality of `dropZero A` when `0 ∈ A`. -/
theorem card_dropZero_of_mem {n : ℕ} {A : Finset (Fin (n + 1))} (h0 : (0 : Fin (n + 1)) ∈ A) :
    (dropZero A).card = A.card - 1 := by
  rw [← Finset.card_map (Fin.succEmb n), map_succEmb_dropZero_eq_erase_zero,
    Finset.card_erase_of_mem h0]

/-- Cardinality of `dropZero A` when `0 ∉ A`. -/
theorem card_dropZero_of_notMem {n : ℕ} {A : Finset (Fin (n + 1))} (h0 : (0 : Fin (n + 1)) ∉ A) :
    (dropZero A).card = A.card := by
  rw [← Finset.card_map (Fin.succEmb n), map_succEmb_dropZero_eq_erase_zero,
    Finset.erase_eq_of_notMem h0]

/-- Reconstruct `A` from `dropZero A` when `0 ∈ A`. -/
private lemma insert_zero_map_succEmb_dropZero {n : ℕ} {A : Finset (Fin (n + 1))}
    (h0 : (0 : Fin (n + 1)) ∈ A) :
    insert (0 : Fin (n + 1)) ((dropZero A).map (Fin.succEmb n)) = A := by
  rw [map_succEmb_dropZero_eq_erase_zero, Finset.insert_erase h0]

/-- Reconstruct `A` from `dropZero A` when `0 ∉ A`. -/
private lemma map_succEmb_dropZero_of_notMem {n : ℕ} {A : Finset (Fin (n + 1))}
    (h0 : (0 : Fin (n + 1)) ∉ A) :
    (dropZero A).map (Fin.succEmb n) = A := by
  rw [map_succEmb_dropZero_eq_erase_zero, Finset.erase_eq_of_notMem h0]

/-- Computable lexicographic rank of `A : Finset (Fin n)` among subsets of `Fin n` of size
`A.card`, where subsets containing smaller elements appear earlier. -/
def lexRank : {n : ℕ} → Finset (Fin n) → ℕ
  | 0, _ => 0
  | n + 1, A =>
    if A.card = 0 then 0
    else if (0 : Fin (n + 1)) ∈ A then lexRank (dropZero A)
    else n.choose (A.card - 1) + lexRank (dropZero A)

/-- The lexicographic rank of the empty set is `0`. -/
@[simp]
theorem lexRank_empty {n : ℕ} : lexRank (∅ : Finset (Fin n)) = 0 := by
  cases n <;> simp [lexRank]

/-- Recurrence for `lexRank` when `0 ∈ A`. -/
theorem lexRank_of_mem_zero {n : ℕ} {A : Finset (Fin (n + 1))} (h0 : (0 : Fin (n + 1)) ∈ A) :
    lexRank A = lexRank (dropZero A) := by
  have hcard : A.card ≠ 0 := Finset.card_ne_zero.mpr ⟨0, h0⟩
  simp [lexRank, hcard, h0]

/-- Recurrence for `lexRank` when `0 ∉ A` and `0 < A.card`. -/
theorem lexRank_of_notMem_zero {n : ℕ} {A : Finset (Fin (n + 1))}
    (h0 : (0 : Fin (n + 1)) ∉ A) (hcard : 0 < A.card) :
    lexRank A = n.choose (A.card - 1) + lexRank (dropZero A) := by
  have hne : A.card ≠ 0 := Nat.ne_of_gt hcard
  simp [lexRank, hne, h0]

/-- Strict upper bound `lexRank A < n.choose k` whenever `A.card = k`. -/
theorem lexRank_lt_choose : ∀ {n k : ℕ} {A : Finset (Fin n)}, A.card = k → lexRank A < n.choose k
  | 0, k, A, hA => by
    have h0 : A.card = 0 := Finset.eq_empty_of_isEmpty A ▸ rfl
    subst hA
    rw [h0]
    simp [lexRank]
  | n + 1, 0, A, hA => by
    have hAe : A = ∅ := Finset.card_eq_zero.mp hA
    subst hAe
    simp
  | n + 1, k + 1, A, hA => by
    by_cases h0 : (0 : Fin (n + 1)) ∈ A
    · rw [lexRank_of_mem_zero h0]
      have hcard : (dropZero A).card = k := by
        rw [card_dropZero_of_mem h0, hA]; omega
      have ih := lexRank_lt_choose hcard
      rw [Nat.choose_succ_succ']
      omega
    · rw [lexRank_of_notMem_zero h0 (by omega), hA]
      have hcard : (dropZero A).card = k + 1 := by
        rw [card_dropZero_of_notMem h0, hA]
      have ih := lexRank_lt_choose hcard
      rw [Nat.choose_succ_succ']
      simp only [Nat.add_sub_cancel]
      omega

/-- Computable lexicographic unranking: returns the `k`-element subset of `Fin n` of rank `r`. -/
def lexUnrank : (n k r : ℕ) → Finset (Fin n)
  | 0, _, _ => ∅
  | _, 0, _ => ∅
  | n + 1, k + 1, r =>
    if r < n.choose k then
      insert (0 : Fin (n + 1)) ((lexUnrank n k r).map (Fin.succEmb n))
    else
      (lexUnrank n (k + 1) (r - n.choose k)).map (Fin.succEmb n)

/-- For `r < n.choose k`, `lexUnrank n k r` has cardinality `k`. -/
theorem card_lexUnrank : ∀ {n k r : ℕ}, r < n.choose k → (lexUnrank n k r).card = k
  | 0, 0, _, _ => rfl
  | 0, k + 1, _, hr => by simp at hr
  | n + 1, 0, _, _ => rfl
  | n + 1, k + 1, r, hr => by
    simp only [lexUnrank]
    split_ifs with hlt
    · have hnot : (0 : Fin (n + 1)) ∉ (lexUnrank n k r).map (Fin.succEmb n) := by
        simp [Fin.succ_ne_zero]
      rw [Finset.card_insert_of_notMem hnot, Finset.card_map, card_lexUnrank hlt]
    · rw [Nat.choose_succ_succ'] at hr
      rw [Finset.card_map, card_lexUnrank (by omega : r - n.choose k < n.choose (k + 1))]

/-- `lexUnrank` is a left inverse to `lexRank` on `k`-element subsets of `Fin n`. -/
theorem lexUnrank_lexRank :
    ∀ {n k : ℕ} {A : Finset (Fin n)}, A.card = k → lexUnrank n k (lexRank A) = A
  | 0, _, A, _ => (Finset.eq_empty_of_isEmpty A).symm
  | n + 1, 0, A, hA => (Finset.card_eq_zero.mp hA).symm
  | n + 1, k + 1, A, hA => by
    simp only [lexUnrank]
    by_cases h0 : (0 : Fin (n + 1)) ∈ A
    · rw [lexRank_of_mem_zero h0]
      have hcard : (dropZero A).card = k := by
        rw [card_dropZero_of_mem h0, hA]; omega
      have hlt : lexRank (dropZero A) < n.choose k := lexRank_lt_choose hcard
      split_ifs
      rw [lexUnrank_lexRank hcard, insert_zero_map_succEmb_dropZero h0]
    · rw [lexRank_of_notMem_zero h0 (by omega), hA]
      simp only [Nat.add_sub_cancel]
      split_ifs with hlt
      · omega
      · rw [Nat.add_sub_cancel_left]
        have hcard : (dropZero A).card = k + 1 := by
          rw [card_dropZero_of_notMem h0, hA]
        rw [lexUnrank_lexRank hcard, map_succEmb_dropZero_of_notMem h0]

/-- `lexUnrank` is a right inverse to `lexRank` for `r < n.choose k`. -/
theorem lexRank_lexUnrank :
    ∀ {n k r : ℕ}, r < n.choose k → lexRank (lexUnrank n k r) = r
  | 0, 0, r, hr => by simp only [Nat.choose_zero_right, Nat.lt_one_iff] at hr; simp [lexUnrank, hr]
  | 0, k + 1, _, hr => by simp at hr
  | n + 1, 0, r, hr => by
    simp only [Nat.choose_zero_right, Nat.lt_one_iff] at hr; simp [lexUnrank, hr]
  | n + 1, k + 1, r, hr => by
    simp only [lexUnrank]
    split_ifs with hlt
    · rw [lexRank_of_mem_zero (Finset.mem_insert_self _ _),
        dropZero_insert_zero_map_succEmb, lexRank_lexUnrank hlt]
    · rw [Nat.choose_succ_succ'] at hr
      have hr' : r - n.choose k < n.choose (k + 1) := by omega
      have h0 : (0 : Fin (n + 1)) ∉ (lexUnrank n (k + 1) (r - n.choose k)).map (Fin.succEmb n) := by
        simp [Fin.succ_ne_zero]
      have hcard : ((lexUnrank n (k + 1) (r - n.choose k)).map (Fin.succEmb n)).card = k + 1 := by
        rw [Finset.card_map, card_lexUnrank hr']
      rw [lexRank_of_notMem_zero h0 (by omega), hcard, dropZero_map_succEmb,
        lexRank_lexUnrank hr']
      simp only [Nat.add_sub_cancel]
      omega

/-- Canonical bijection between `k`-element subsets of `Fin n` and `Fin (n.choose k)` given by
lexicographic ranking and unranking. -/
def lexRankEquiv (n k : ℕ) : {A : Finset (Fin n) // A.card = k} ≃ Fin (n.choose k) where
  toFun A := ⟨lexRank A.1, lexRank_lt_choose A.2⟩
  invFun d := ⟨lexUnrank n k d.1, card_lexUnrank d.2⟩
  left_inv A := Subtype.ext (lexUnrank_lexRank A.2)
  right_inv d := Fin.ext (lexRank_lexUnrank d.2)

/-- Strict lexicographic order on subsets of `Fin n`: `A` precedes `B` if the smallest element in
their symmetric difference belongs to `A`. -/
def lexLt {n : ℕ} (A B : Finset (Fin n)) : Prop :=
  ∃ m : Fin n, m ∈ A ∧ m ∉ B ∧ ∀ z : Fin n, z < m → (z ∈ A ↔ z ∈ B)

/-- Explicit witness characterization of `Finset.lexLt`. -/
theorem lexLt_iff_exists_mem_notMem_forall_lt {n : ℕ} {A B : Finset (Fin n)} :
    lexLt A B ↔ ∃ m : Fin n, m ∈ A ∧ m ∉ B ∧ ∀ z : Fin n, z < m → (z ∈ A ↔ z ∈ B) :=
  Iff.rfl

private lemma lexLt_dropZero_iff {n : ℕ} {A B : Finset (Fin (n + 1))}
    (h0 : ((0 : Fin (n + 1)) ∈ A) ↔ ((0 : Fin (n + 1)) ∈ B)) :
    lexLt A B ↔ lexLt (dropZero A) (dropZero B) := by
  constructor
  · rintro ⟨m, hmA, hmB, hpre⟩
    refine Fin.cases ?_ (fun m' hmA' hmB' hpre' ↦ ?_) m hmA hmB hpre
    · exact fun hA hB _ ↦ absurd (h0.mp hA) hB
    · refine ⟨m', mem_dropZero.mpr hmA', mt mem_dropZero.mp hmB', fun z hz ↦ ?_⟩
      simpa only [mem_dropZero] using hpre' z.succ (Fin.succ_lt_succ_iff.mpr hz)
  · rintro ⟨m', hmA, hmB, hpre⟩
    refine ⟨m'.succ, mem_dropZero.mp hmA, mt mem_dropZero.mpr hmB, fun z hz ↦ ?_⟩
    refine Fin.cases (fun _ ↦ h0) (fun z' hz' ↦ ?_) z hz
    simpa only [mem_dropZero] using hpre z' (Fin.succ_lt_succ_iff.mp hz')

private lemma lexRank_lt_iff_lexLt :
    ∀ {n : ℕ} {A B : Finset (Fin n)}, A.card = B.card → (lexRank A < lexRank B ↔ lexLt A B)
  | 0, A, B, _ => by
    simp only [lexRank, lt_self_iff_false, false_iff, lexLt, not_exists]
    intro m; exact Fin.elim0 m
  | n + 1, A, B, hcard => by
    by_cases hzero : A.card = 0
    · have hAe : A = ∅ := Finset.card_eq_zero.mp hzero
      have hBe : B = ∅ := Finset.card_eq_zero.mp (hcard ▸ hzero)
      subst hAe; subst hBe
      simp [lexLt]
    · have hApos : 0 < A.card := Nat.pos_of_ne_zero hzero
      have hBpos : 0 < B.card := hcard ▸ hApos
      by_cases h0A : (0 : Fin (n + 1)) ∈ A <;> by_cases h0B : (0 : Fin (n + 1)) ∈ B
      · rw [lexRank_of_mem_zero h0A, lexRank_of_mem_zero h0B,
          lexLt_dropZero_iff (by simp [h0A, h0B])]
        exact lexRank_lt_iff_lexLt
          (by rw [card_dropZero_of_mem h0A, card_dropZero_of_mem h0B, hcard])
      · rw [lexRank_of_mem_zero h0A, lexRank_of_notMem_zero h0B hBpos]
        have hlt : lexRank (dropZero A) < n.choose (B.card - 1) :=
          lexRank_lt_choose (by rw [card_dropZero_of_mem h0A, hcard])
        have hlex : lexLt A B := ⟨0, h0A, h0B, fun z hz ↦ absurd hz (Fin.not_lt_zero z)⟩
        exact ⟨fun _ ↦ hlex, fun _ ↦ by omega⟩
      · rw [lexRank_of_notMem_zero h0A hApos, lexRank_of_mem_zero h0B]
        have hlt : lexRank (dropZero B) < n.choose (A.card - 1) :=
          lexRank_lt_choose (by rw [card_dropZero_of_mem h0B, ← hcard])
        have hnlex : ¬ lexLt A B := by
          rintro ⟨m, hmA, hmB, hpre⟩
          refine Fin.cases ?_ (fun m' _ _ hpre' ↦ ?_) m hmA hmB hpre
          · exact fun hA _ _ ↦ h0A hA
          · exact h0A ((hpre' 0 (Fin.succ_pos m')).mpr h0B)
        exact ⟨fun h ↦ by omega, fun h ↦ absurd h hnlex⟩
      · rw [lexRank_of_notMem_zero h0A hApos, lexRank_of_notMem_zero h0B hBpos, hcard,
          Nat.add_lt_add_iff_left, lexLt_dropZero_iff (by simp [h0A, h0B])]
        exact lexRank_lt_iff_lexLt
          (by rw [card_dropZero_of_notMem h0A, card_dropZero_of_notMem h0B, hcard])

/-- `Finset.lexRankEquiv` is strictly order-preserving with respect to `Finset.lexLt`. -/
theorem lexRankEquiv_lt_iff_lexLt {n k : ℕ} (A B : {S : Finset (Fin n) // S.card = k}) :
    lexRankEquiv n k A < lexRankEquiv n k B ↔ lexLt A.1 B.1 := by
  change lexRank A.1 < lexRank B.1 ↔ lexLt A.1 B.1
  exact lexRank_lt_iff_lexLt (A.2.trans B.2.symm)

end Finset
