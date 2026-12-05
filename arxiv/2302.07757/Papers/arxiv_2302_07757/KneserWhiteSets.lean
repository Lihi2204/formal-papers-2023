module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aida Abiad, Robin Simoens, Sjanne
   Zeijlemaker, "On the diameter and zero forcing number of some graph classes in the Johnson,
   Grassmann and Hamming association scheme", arXiv:2302.07757,
   https://arxiv.org/abs/2302.07757. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card

/-!
# Shared White-Set and Pivot Combinatorics for Generalized Kneser and Grassmann Graphs

Pure finite-set (`Finset (Fin n)`) constructions, cardinality formulas, pivot-uniqueness lemmas,
avoidance lemmas, and swap-path lemmas shared by the upper-bound constructions for generalized
Kneser graphs and generalized
Grassmann graphs in Section 4 of `arXiv:2302.07757`.

## Main declarations

- `Papers.arxiv_2302_07757.finPrefix`, `tailSet`, `whiteOne`, `whiteTwo`.
- `Papers.arxiv_2302_07757.card_whiteOne_union_whiteTwo`.
- `Papers.arxiv_2302_07757.pivotOne`, `pivotTwo` and their cardinality/uniqueness API.
- `Papers.arxiv_2302_07757.exists_avoid_white_union`, `exists_swap_notMem_white`.
- `Papers.arxiv_2302_07757.choose_lt_choose_of_lt`.

## Source correspondence

- `main.tex`, Subsection 4.1 (, lines
  542–559) and Subsection 4.2 (, lines 612–619).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_07757

/-! ### 1. Binomial Monotonicity and Base Index Sets -/

section IndexSets

/-- Strict monotonicity of `a.choose r` in `a` when `1 ≤ r ≤ a < b`. -/
lemma choose_lt_choose_of_lt {r a b : ℕ} (hr : 1 ≤ r) (hra : r ≤ a) (hab : a < b) :
    a.choose r < b.choose r := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have hstep : ∀ x, r'.succ ≤ x → x.choose r'.succ < (x + 1).choose r'.succ := by
    intro x hx
    rw [Nat.succ_eq_add_one]
    simp only [Nat.choose_succ_succ, Nat.succ_eq_add_one]
    have hpos : 0 < x.choose r' := Nat.choose_pos (by omega)
    omega
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
  clear hab
  induction d with
  | zero => exact hstep a hra
  | succ d ih =>
      refine lt_trans ih ?_
      simpa [Nat.add_assoc] using hstep (a + d + 1) (by omega)

/-- Initial prefix `{0, ..., m - 1}` inside `Fin n`. -/
def finPrefix (n m : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ i.1 < m

/-- Definitional unfolding of `finPrefix`. -/
lemma finPrefix_def (n m : ℕ) :
    finPrefix n m = Finset.univ.filter fun i : Fin n ↦ i.1 < m := by rfl

/-- Membership characterization for `finPrefix`. -/
@[simp, grind =]
lemma mem_finPrefix {n m : ℕ} {i : Fin n} : i ∈ finPrefix n m ↔ i.1 < m := by
  simp [finPrefix_def]

/-- Cardinality of `finPrefix n m` when `m ≤ n`. -/
lemma finPrefix_card {n m : ℕ} (hm : m ≤ n) : (finPrefix n m).card = m := by
  have hcard : (Finset.univ : Finset (Fin m)).card = m := by simp
  conv_rhs => rw [← hcard]
  refine (Finset.card_bij (fun j _ ↦ ⟨j.1, lt_of_lt_of_le j.2 hm⟩) ?_ ?_ ?_).symm
  · intro j _
    exact mem_finPrefix.mpr j.2
  · intro j₁ _ j₂ _ h
    exact Fin.ext (congrArg (Fin.val (n := n)) h)
  · intro i hi
    exact ⟨⟨i.1, mem_finPrefix.mp hi⟩, Finset.mem_univ _, Fin.ext rfl⟩

/-- Monotonicity of `finPrefix n` in `m`. -/
lemma finPrefix_mono {n : ℕ} {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    finPrefix n m₁ ⊆ finPrefix n m₂ := by
  intro i hi
  exact mem_finPrefix.mpr (lt_of_lt_of_le (mem_finPrefix.mp hi) hm)

/-- Tail block `T = {n - 2k + 2t + 1, ..., n - 1}` in `Fin n` (0-indexed). -/
def tailSet (n k t : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ n - 2 * k + 2 * t + 1 ≤ i.1

/-- Definitional unfolding of `tailSet`. -/
lemma tailSet_def (n k t : ℕ) :
    tailSet n k t = Finset.univ.filter fun i : Fin n ↦ n - 2 * k + 2 * t + 1 ≤ i.1 := by rfl

/-- Membership characterization for `tailSet`. -/
@[simp, grind =]
lemma mem_tailSet {n k t : ℕ} {i : Fin n} :
    i ∈ tailSet n k t ↔ n - 2 * k + 2 * t + 1 ≤ i.1 := by
  simp [tailSet_def]

/-- `tailSet n k t` as a complement of `finPrefix`. -/
lemma tailSet_eq_sdiff (n k t : ℕ) :
    tailSet n k t = Finset.univ \ finPrefix n (n - 2 * k + 2 * t + 1) := by
  ext i
  simp [tailSet_def, finPrefix_def]

/-- Cardinality of `tailSet n k t` when `t + 2 ≤ k` and `2 * k + 1 ≤ n`. -/
lemma tailSet_card {n k t : ℕ} (htk : t + 2 ≤ k) (hn : 2 * k + 1 ≤ n) :
    (tailSet n k t).card = 2 * k - 2 * t - 1 := by
  have hle : n - 2 * k + 2 * t + 1 ≤ n := by omega
  rw [tailSet_eq_sdiff, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin, finPrefix_card hle]
  omega

/-- Disjointness of `finPrefix n m` and `tailSet n k t` when `m ≤ n - 2k + 2t + 1`. -/
lemma disjoint_finPrefix_tailSet {n k t m : ℕ} (hm : m ≤ n - 2 * k + 2 * t + 1) :
    Disjoint (finPrefix n m) (tailSet n k t) := by
  refine Finset.disjoint_left.mpr fun i hi1 hi2 ↦ ?_
  rw [mem_finPrefix] at hi1
  rw [mem_tailSet] at hi2
  omega

/-- Excess of `tailSet` beyond `finPrefix n (2k - t)` when `n ≥ 3k - 2t + 1`. -/
lemma card_tailSet_sdiff_finPrefix_ge {n k t : ℕ} (htk : t + 2 ≤ k)
    (hn : max (3 * k - 2 * t + 1) (2 * k + 1) ≤ n) :
    k - t + 1 ≤ (tailSet n k t \ finPrefix n (2 * k - t)).card := by
  have hsub : tailSet n k t \ finPrefix n (2 * k - t) =
      Finset.univ \ finPrefix n (max (n - 2 * k + 2 * t + 1) (2 * k - t)) := by
    ext i
    simp [tailSet_def, finPrefix_def]
  have hmax : max (n - 2 * k + 2 * t + 1) (2 * k - t) ≤ n := by omega
  rw [hsub, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin, finPrefix_card hmax]
  omega

/-- Overlap of `tailSet` with `finPrefix n (2k - t)` has size at most `k - t - 1` (and at most
`k - t - 2` when `3k - 2t + 1 ≤ n`). -/
lemma card_tailSet_inter_finPrefix_le {n k t : ℕ} (htk : t + 2 ≤ k)
    (hn : 3 * k - 2 * t ≤ n) (hn2 : 2 * k + 1 ≤ n) :
    (tailSet n k t ∩ finPrefix n (2 * k - t)).card ≤ k - t - 1 := by
  have hsub : tailSet n k t ∩ finPrefix n (2 * k - t) ⊆
      finPrefix n (2 * k - t) \ finPrefix n (k + 1) := by
    intro i hi
    rw [Finset.mem_inter, mem_tailSet, mem_finPrefix] at hi
    rw [Finset.mem_sdiff, mem_finPrefix, mem_finPrefix]
    omega
  refine (Finset.card_le_card hsub).trans ?_
  rw [Finset.card_sdiff_of_subset (finPrefix_mono (by omega)), finPrefix_card (by omega),
    finPrefix_card (by omega)]
  omega

end IndexSets

/-! ### 2. White Sets `whiteOne` and `whiteTwo` -/

section WhiteSets

/-- First batch of white sets: `{X ∪ [t] | X ⊆ T, |X| = k - t}`. -/
def whiteOne (n k t : ℕ) : Finset (Finset (Fin n)) :=
  ((tailSet n k t).powersetCard (k - t)).image (· ∪ finPrefix n t)

/-- Definitional unfolding of `whiteOne`. -/
lemma whiteOne_def (n k t : ℕ) :
    whiteOne n k t = ((tailSet n k t).powersetCard (k - t)).image (· ∪ finPrefix n t) := by rfl

/-- Second batch of white sets: `{Y ∪ [t + 1] | Y ⊆ [2k - t] \ [t + 1], |Y| = k - t - 1}`. -/
def whiteTwo (n k t : ℕ) : Finset (Finset (Fin n)) :=
  ((finPrefix n (2 * k - t) \ finPrefix n (t + 1)).powersetCard (k - t - 1)).image
    (· ∪ finPrefix n (t + 1))

/-- Definitional unfolding of `whiteTwo`. -/
lemma whiteTwo_def (n k t : ℕ) :
    whiteTwo n k t =
      ((finPrefix n (2 * k - t) \ finPrefix n (t + 1)).powersetCard (k - t - 1)).image
        (· ∪ finPrefix n (t + 1)) := by rfl

/-- Characterization of `A ∈ whiteOne n k t` via `A ∩ T`. -/
lemma mem_whiteOne_iff {n k t : ℕ} (htk : t + 2 ≤ k) (hn : 2 * k + 1 ≤ n)
    {A : Finset (Fin n)} :
    A ∈ whiteOne n k t ↔
      A.card = k ∧ (A ∩ tailSet n k t).card = k - t ∧ finPrefix n t ⊆ A := by
  have hdisj : Disjoint (finPrefix n t) (tailSet n k t) :=
    disjoint_finPrefix_tailSet (by omega)
  have hdisj_eq : finPrefix n t ∩ tailSet n k t = ∅ :=
    Finset.disjoint_iff_inter_eq_empty.mp hdisj
  have hPcard : (finPrefix n t).card = t := finPrefix_card (by omega)
  constructor
  · intro hA
    rw [whiteOne_def] at hA
    rcases Finset.mem_image.mp hA with ⟨X, hX, rfl⟩
    rw [Finset.mem_powersetCard] at hX
    have hXT : Disjoint X (finPrefix n t) := hdisj.symm.mono_left hX.1
    refine ⟨?_, ?_, Finset.subset_union_right⟩
    · rw [Finset.card_union_of_disjoint hXT, hX.2, hPcard]
      omega
    · rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hX.1,
        hdisj_eq, Finset.union_empty, hX.2]
  · rintro ⟨hAc, hATc, hPA⟩
    rw [whiteOne_def]
    refine Finset.mem_image.mpr ⟨A ∩ tailSet n k t, Finset.mem_powersetCard.mpr
      ⟨Finset.inter_subset_right, hATc⟩, ?_⟩
    refine Finset.eq_of_subset_of_card_le
      (Finset.union_subset Finset.inter_subset_left hPA) ?_
    have hdisj' : Disjoint (A ∩ tailSet n k t) (finPrefix n t) :=
      hdisj.symm.mono_left Finset.inter_subset_right
    rw [Finset.card_union_of_disjoint hdisj', hATc, hPcard, hAc]
    omega

/-- Subset characterization of `A ∈ whiteOne n k t`. -/
lemma mem_whiteOne_iff_subset {n k t : ℕ} (htk : t + 2 ≤ k) (hn : 2 * k + 1 ≤ n)
    {A : Finset (Fin n)} :
    A ∈ whiteOne n k t ↔
      A.card = k ∧ finPrefix n t ⊆ A ∧ A ⊆ tailSet n k t ∪ finPrefix n t := by
  have hdisj : Disjoint (finPrefix n t) (tailSet n k t) :=
    disjoint_finPrefix_tailSet (by omega)
  have hPcard : (finPrefix n t).card = t := finPrefix_card (by omega)
  rw [mem_whiteOne_iff htk hn]
  constructor
  · rintro ⟨hAc, hATc, hPA⟩
    have hsub : A ∩ tailSet n k t ∪ finPrefix n t = A := by
      refine Finset.eq_of_subset_of_card_le (Finset.union_subset Finset.inter_subset_left hPA) ?_
      rw [Finset.card_union_of_disjoint (hdisj.symm.mono_left Finset.inter_subset_right),
        hATc, hPcard, hAc]
      omega
    refine ⟨hAc, hPA, ?_⟩
    rw [← hsub]
    exact Finset.union_subset_union_left Finset.inter_subset_right
  · rintro ⟨hAc, hPA, hAsub⟩
    refine ⟨hAc, ?_, hPA⟩
    have hsplit : A \ finPrefix n t = A ∩ tailSet n k t := by
      ext i
      simp only [Finset.mem_sdiff, Finset.mem_inter]
      constructor
      · rintro ⟨hiA, hiP⟩
        rcases Finset.mem_union.mp (hAsub hiA) with hiT | hiP'
        · exact ⟨hiA, hiT⟩
        · exact absurd hiP' hiP
      · rintro ⟨hiA, hiT⟩
        exact ⟨hiA, fun hiP ↦ (Finset.disjoint_left.mp hdisj hiP) hiT⟩
    rw [← hsplit, Finset.card_sdiff_of_subset hPA, hAc, hPcard]

/-- Characterization of `A ∈ whiteTwo n k t`. -/
lemma mem_whiteTwo_iff {n k t : ℕ} (htk : t + 2 ≤ k) (hn : 2 * k + 1 ≤ n)
    {A : Finset (Fin n)} :
    A ∈ whiteTwo n k t ↔
      A.card = k ∧ A ⊆ finPrefix n (2 * k - t) ∧ finPrefix n (t + 1) ⊆ A := by
  have hPcard : (finPrefix n (t + 1)).card = t + 1 := finPrefix_card (by omega)
  constructor
  · intro hA
    rw [whiteTwo_def] at hA
    rcases Finset.mem_image.mp hA with ⟨Y, hY, rfl⟩
    rw [Finset.mem_powersetCard] at hY
    have hdisj : Disjoint Y (finPrefix n (t + 1)) :=
      Finset.disjoint_sdiff.symm.mono_left hY.1
    refine ⟨?_, Finset.union_subset (hY.1.trans Finset.sdiff_subset)
      (finPrefix_mono (by omega)), Finset.subset_union_right⟩
    rw [Finset.card_union_of_disjoint hdisj, hY.2, hPcard]
    omega
  · rintro ⟨hAc, hAsub, hPA⟩
    rw [whiteTwo_def]
    refine Finset.mem_image.mpr ⟨A \ finPrefix n (t + 1), Finset.mem_powersetCard.mpr
      ⟨Finset.sdiff_subset_sdiff hAsub Finset.Subset.rfl, ?_⟩, Finset.sdiff_union_of_subset hPA⟩
    rw [Finset.card_sdiff_of_subset hPA, hAc, hPcard]
    omega

/-- Cardinality of `whiteOne n k t`. -/
lemma card_whiteOne {n k t : ℕ} (htk : t + 2 ≤ k) (hn : 2 * k + 1 ≤ n) :
    (whiteOne n k t).card = (2 * k - 2 * t - 1).choose (k - t) := by
  have hdisj : Disjoint (finPrefix n t) (tailSet n k t) :=
    disjoint_finPrefix_tailSet (by omega)
  have hdisj_eq : finPrefix n t ∩ tailSet n k t = ∅ :=
    Finset.disjoint_iff_inter_eq_empty.mp hdisj
  rw [whiteOne_def, Finset.card_image_of_injOn]
  · rw [Finset.card_powersetCard, tailSet_card htk hn]
  · intro X₁ hX₁ X₂ hX₂ heq
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hX₁ hX₂
    have h := congrArg (· ∩ tailSet n k t) heq
    dsimp only at h
    rwa [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hX₁.1, hdisj_eq,
      Finset.union_empty, Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hX₂.1,
      hdisj_eq, Finset.union_empty] at h

/-- Cardinality of `whiteTwo n k t`. -/
lemma card_whiteTwo {n k t : ℕ} (htk : t + 2 ≤ k) (hn : 2 * k + 1 ≤ n) :
    (whiteTwo n k t).card = (2 * k - 2 * t - 1).choose (k - t - 1) := by
  rw [whiteTwo_def, Finset.card_image_of_injOn]
  · rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (finPrefix_mono (by omega)),
      finPrefix_card (by omega), finPrefix_card (by omega)]
    congr 1
    omega
  · intro Y₁ hY₁ Y₂ hY₂ heq
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hY₁ hY₂
    have h := congrArg (· \ finPrefix n (t + 1)) heq
    dsimp only at h
    have hd₁ : Disjoint Y₁ (finPrefix n (t + 1)) :=
      Finset.disjoint_sdiff.symm.mono_left hY₁.1
    have hd₂ : Disjoint Y₂ (finPrefix n (t + 1)) :=
      Finset.disjoint_sdiff.symm.mono_left hY₂.1
    rwa [Finset.union_sdiff_cancel_right hd₁, Finset.union_sdiff_cancel_right hd₂] at h

/-- Disjointness of `whiteOne n k t` and `whiteTwo n k t`. -/
lemma disjoint_whiteOne_whiteTwo {n k t : ℕ} (htk : t + 2 ≤ k) (hn : 2 * k + 1 ≤ n) :
    Disjoint (whiteOne n k t) (whiteTwo n k t) := by
  refine Finset.disjoint_left.mpr fun A hA1 hA2 ↦ ?_
  have h1 := (mem_whiteOne_iff_subset htk hn).mp hA1
  have h2 := (mem_whiteTwo_iff htk hn).mp hA2
  let xt : Fin n := ⟨t, by omega⟩
  have hxt_val : xt.1 = t := rfl
  have hxt_in : xt ∈ A := h2.2.2 (mem_finPrefix.mpr (Nat.lt_succ_self t))
  rcases Finset.mem_union.mp (h1.2.2 hxt_in) with hxtT | hxtP
  · rw [mem_tailSet] at hxtT
    omega
  · rw [mem_finPrefix] at hxtP
    omega

/-- Total cardinality `(whiteOne n k t ∪ whiteTwo n k t).card = (2k - 2t).choose (k - t)`. -/
lemma card_whiteOne_union_whiteTwo {n k t : ℕ} (htk : t + 2 ≤ k) (hn : 2 * k + 1 ≤ n) :
    (whiteOne n k t ∪ whiteTwo n k t).card = (2 * k - 2 * t).choose (k - t) := by
  rw [Finset.card_union_of_disjoint (disjoint_whiteOne_whiteTwo htk hn),
    card_whiteOne htk hn, card_whiteTwo htk hn]
  have hm : 2 * k - 2 * t = (2 * k - 2 * t - 1) + 1 := by omega
  have hr : k - t = (k - t - 1) + 1 := by omega
  have hrs : (k - t - 1).succ = k - t := by omega
  conv_rhs => rw [hm, hr]
  rw [← Nat.succ_eq_add_one, ← Nat.succ_eq_add_one, Nat.choose_succ_succ, hrs, Nat.add_comm]

end WhiteSets

/-! ### 3. Pure Set-Level Pivot Lemmas -/

section Pivots

/-- Stage-1 pivot `(tailSet n k t \ A) ∪ finPrefix n (t + 1)` for `A ∈ whiteOne n k t`. -/
def pivotOne (n k t : ℕ) (A : Finset (Fin n)) : Finset (Fin n) :=
  (tailSet n k t \ A) ∪ finPrefix n (t + 1)

/-- Definitional unfolding of `pivotOne`. -/
lemma pivotOne_def (n k t : ℕ) (A : Finset (Fin n)) :
    pivotOne n k t A = (tailSet n k t \ A) ∪ finPrefix n (t + 1) := by rfl

/-- Cardinality of `pivotOne n k t A` for `A ∈ whiteOne n k t`. -/
lemma pivotOne_card {n k t : ℕ} (htk : t + 2 ≤ k) (hn : 2 * k + 1 ≤ n)
    {A : Finset (Fin n)} (hA : A ∈ whiteOne n k t) :
    (pivotOne n k t A).card = k := by
  rw [pivotOne_def]
  have hdisj : Disjoint (tailSet n k t \ A) (finPrefix n (t + 1)) :=
    (disjoint_finPrefix_tailSet (by omega)).symm.mono_left Finset.sdiff_subset
  have hsdiff : tailSet n k t \ A = tailSet n k t \ (A ∩ tailSet n k t) := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
  rw [Finset.card_union_of_disjoint hdisj, hsdiff,
    Finset.card_sdiff_of_subset Finset.inter_subset_right, tailSet_card htk hn,
    ((mem_whiteOne_iff htk hn).mp hA).2.1, finPrefix_card (by omega)]
  omega

/-- For `n ≥ max (3k - 2t + 1) (2k + 1)` and `A ∈ whiteOne`, `pivotOne` lies outside `W₁ ∪ W₂`. -/
lemma pivotOne_notMem_white {n k t : ℕ} (htk : t + 2 ≤ k)
    (hn : max (3 * k - 2 * t + 1) (2 * k + 1) ≤ n)
    {A : Finset (Fin n)} (hA : A ∈ whiteOne n k t) :
    pivotOne n k t A ∉ whiteOne n k t ∪ whiteTwo n k t := by
  have hn2 : 2 * k + 1 ≤ n := le_trans (le_max_right _ _) hn
  rw [Finset.mem_union]
  rintro (hC1 | hC2)
  · have hCsub := ((mem_whiteOne_iff_subset htk hn2).mp hC1).2.2
    let xt : Fin n := ⟨t, by omega⟩
    have hxt_val : xt.1 = t := rfl
    have hxt : xt ∈ pivotOne n k t A := by
      rw [pivotOne_def]
      exact Finset.mem_union_right _ (mem_finPrefix.mpr (Nat.lt_succ_self t))
    rcases Finset.mem_union.mp (hCsub hxt) with hT | hP
    · rw [mem_tailSet] at hT; omega
    · rw [mem_finPrefix] at hP; omega
  · have hCsub := ((mem_whiteTwo_iff htk hn2).mp hC2).2.1
    have htsub : tailSet n k t \ finPrefix n (2 * k - t) ⊆ A ∩ tailSet n k t := by
      intro x hx
      rw [Finset.mem_sdiff] at hx
      refine Finset.mem_inter.mpr ⟨?_, hx.1⟩
      by_contra hxA
      have hxP : x ∈ pivotOne n k t A := by
        rw [pivotOne_def]
        exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx.1, hxA⟩)
      exact hx.2 (hCsub hxP)
    have hle := (card_tailSet_sdiff_finPrefix_ge htk hn).trans (Finset.card_le_card htsub)
    have hATc := ((mem_whiteOne_iff htk hn2).mp hA).2.1
    omega

/-- `pivotOne n k t A ∩ A = finPrefix n t` for `A ∈ whiteOne n k t`. -/
lemma pivotOne_inter_self {n k t : ℕ} (htk : t + 2 ≤ k) (hn : 2 * k + 1 ≤ n)
    {A : Finset (Fin n)} (hA : A ∈ whiteOne n k t) :
    pivotOne n k t A ∩ A = finPrefix n t := by
  have hPA := ((mem_whiteOne_iff htk hn).mp hA).2.2
  have hAsub := ((mem_whiteOne_iff_subset htk hn).mp hA).2.2
  let xt : Fin n := ⟨t, by omega⟩
  have hxt_val : xt.1 = t := rfl
  have hxt_not_A : xt ∉ A := fun h ↦ by
    rcases Finset.mem_union.mp (hAsub h) with hT | hP
    · rw [mem_tailSet] at hT; omega
    · rw [mem_finPrefix] at hP; omega
  ext x
  rw [pivotOne_def]
  simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff, mem_finPrefix]
  constructor
  · rintro ⟨⟨_, hxA⟩ | hxt, hxA'⟩
    · exact absurd hxA' hxA
    · by_contra hxlt
      have hxeq : x = xt := Fin.ext (by omega)
      exact hxt_not_A (hxeq ▸ hxA')
  · intro hxt
    exact ⟨Or.inr (Nat.lt_succ_of_lt hxt), hPA (mem_finPrefix.mpr hxt)⟩

/-- Any `C ∈ whiteOne ∪ whiteTwo` intersecting `pivotOne A` in at most `t` elements equals `A`. -/
lemma eq_of_pivotOne_inter_card_le {n k t : ℕ} (htk : t + 2 ≤ k) (hn : 2 * k + 1 ≤ n)
    {A C : Finset (Fin n)} (hA : A ∈ whiteOne n k t)
    (hC : C ∈ whiteOne n k t ∪ whiteTwo n k t)
    (hle : (pivotOne n k t A ∩ C).card ≤ t) : C = A := by
  have hA_info := (mem_whiteOne_iff htk hn).mp hA
  rcases Finset.mem_union.mp hC with hC1 | hC2
  · have hC_info := (mem_whiteOne_iff htk hn).mp hC1
    have hPsub : finPrefix n t ⊆ pivotOne n k t A ∩ C := by
      rw [pivotOne_def]
      exact Finset.subset_inter
        (Finset.subset_union_right.trans' (finPrefix_mono (Nat.le_succ t))) hC_info.2.2
    have hinter_C : pivotOne n k t A ∩ C = finPrefix n t := by
      refine (Finset.eq_of_subset_of_card_le hPsub ?_).symm
      rw [finPrefix_card (by omega)]
      exact hle
    have hCT_sub : C ∩ tailSet n k t ⊆ A ∩ tailSet n k t := by
      intro x hx
      rw [Finset.mem_inter] at hx
      refine Finset.mem_inter.mpr ⟨?_, hx.2⟩
      by_contra hxA
      have hxA' : x ∈ pivotOne n k t A := by
        rw [pivotOne_def]
        exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx.2, hxA⟩)
      have hxP : x ∈ finPrefix n t := hinter_C ▸ Finset.mem_inter.mpr ⟨hxA', hx.1⟩
      exact (Finset.disjoint_left.mp (disjoint_finPrefix_tailSet (by omega)) hxP) hx.2
    have hCT_eq : C ∩ tailSet n k t = A ∩ tailSet n k t := by
      refine Finset.eq_of_subset_of_card_le hCT_sub ?_
      rw [hC_info.2.1, hA_info.2.1]
    have hC_split : C = (C ∩ tailSet n k t) ∪ finPrefix n t := by
      refine (Finset.eq_of_subset_of_card_le
        (Finset.union_subset Finset.inter_subset_left hC_info.2.2) ?_).symm
      rw [Finset.card_union_of_disjoint
        ((disjoint_finPrefix_tailSet (by omega)).symm.mono_left Finset.inter_subset_right),
        hC_info.2.1, finPrefix_card (by omega), hC_info.1]
      omega
    have hA_split : A = (A ∩ tailSet n k t) ∪ finPrefix n t := by
      refine (Finset.eq_of_subset_of_card_le
        (Finset.union_subset Finset.inter_subset_left hA_info.2.2) ?_).symm
      rw [Finset.card_union_of_disjoint
        ((disjoint_finPrefix_tailSet (by omega)).symm.mono_left Finset.inter_subset_right),
        hA_info.2.1, finPrefix_card (by omega), hA_info.1]
      omega
    rw [hC_split, hCT_eq, ← hA_split]
  · have hPsub : finPrefix n (t + 1) ⊆ pivotOne n k t A ∩ C := by
      rw [pivotOne_def]
      exact Finset.subset_inter Finset.subset_union_right ((mem_whiteTwo_iff htk hn).mp hC2).2.2
    have hcard_ge : t + 1 ≤ (pivotOne n k t A ∩ C).card := by
      rw [← finPrefix_card (n := n) (m := t + 1) (by omega)]
      exact Finset.card_le_card hPsub
    omega

/-- Stage-2 pivot `(finPrefix n (2k - t) \ A) ∪ finPrefix n t` for `A ∈ whiteTwo n k t`. -/
def pivotTwo (n k t : ℕ) (A : Finset (Fin n)) : Finset (Fin n) :=
  (finPrefix n (2 * k - t) \ A) ∪ finPrefix n t

/-- Definitional unfolding of `pivotTwo`. -/
lemma pivotTwo_def (n k t : ℕ) (A : Finset (Fin n)) :
    pivotTwo n k t A = (finPrefix n (2 * k - t) \ A) ∪ finPrefix n t := by rfl

/-- Cardinality of `pivotTwo n k t A` for `A ∈ whiteTwo n k t`. -/
lemma pivotTwo_card {n k t : ℕ} (htk : t + 2 ≤ k) (hn : 2 * k + 1 ≤ n)
    {A : Finset (Fin n)} (hA : A ∈ whiteTwo n k t) :
    (pivotTwo n k t A).card = k := by
  rw [pivotTwo_def]
  have h2 := (mem_whiteTwo_iff htk hn).mp hA
  have hdisj : Disjoint (finPrefix n (2 * k - t) \ A) (finPrefix n t) :=
    Finset.disjoint_sdiff.symm.mono_right ((finPrefix_mono (Nat.le_succ t)).trans h2.2.2)
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_sdiff_of_subset h2.2.1,
    finPrefix_card (by omega), h2.1, finPrefix_card (by omega)]
  omega

/-- `pivotTwo n k t A ∉ whiteTwo n k t` (and `∉ whiteOne n k t`) for `A ∈ whiteTwo n k t`. -/
lemma pivotTwo_notMem_whiteTwo {n k t : ℕ} (htk : t + 2 ≤ k) (hn : 2 * k + 1 ≤ n)
    {A : Finset (Fin n)} (hA : A ∈ whiteTwo n k t) :
    pivotTwo n k t A ∉ whiteTwo n k t := by
  have h2 := (mem_whiteTwo_iff htk hn).mp hA
  let xt : Fin n := ⟨t, by omega⟩
  have hxt_val : xt.1 = t := rfl
  have hxt_in_A : xt ∈ A := h2.2.2 (mem_finPrefix.mpr (Nat.lt_succ_self t))
  have hxt_not : xt ∉ pivotTwo n k t A := by
    rw [pivotTwo_def]
    simp only [Finset.mem_union, Finset.mem_sdiff, mem_finPrefix, not_or]
    refine ⟨fun h ↦ h.2 hxt_in_A, by omega⟩
  intro hC
  exact hxt_not (((mem_whiteTwo_iff htk hn).mp hC).2.2 (mem_finPrefix.mpr (Nat.lt_succ_self t)))

/-- `pivotTwo n k t A ∩ A = finPrefix n t` for `A ∈ whiteTwo n k t`. -/
lemma pivotTwo_inter_self {n k t : ℕ} (htk : t + 2 ≤ k) (hn : 2 * k + 1 ≤ n)
    {A : Finset (Fin n)} (hA : A ∈ whiteTwo n k t) :
    pivotTwo n k t A ∩ A = finPrefix n t := by
  have h2 := (mem_whiteTwo_iff htk hn).mp hA
  ext x
  rw [pivotTwo_def]
  simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff, mem_finPrefix]
  constructor
  · rintro ⟨⟨_, hxA⟩ | hxt, hxA'⟩
    · exact absurd hxA' hxA
    · exact hxt
  · intro hxt
    exact ⟨Or.inr hxt, h2.2.2 (mem_finPrefix.mpr (Nat.lt_succ_of_lt hxt))⟩

/-- Any `C ∈ whiteTwo` intersecting `pivotTwo A` in at most `t` elements equals `A`. -/
lemma eq_of_pivotTwo_inter_card_le {n k t : ℕ} (htk : t + 2 ≤ k) (hn : 2 * k + 1 ≤ n)
    {A C : Finset (Fin n)} (hA : A ∈ whiteTwo n k t) (hC : C ∈ whiteTwo n k t)
    (hle : (pivotTwo n k t A ∩ C).card ≤ t) : C = A := by
  have h2 := (mem_whiteTwo_iff htk hn).mp hA
  have hC2 := (mem_whiteTwo_iff htk hn).mp hC
  have hPsub : finPrefix n t ⊆ pivotTwo n k t A ∩ C := by
    rw [pivotTwo_def]
    exact Finset.subset_inter Finset.subset_union_right
      ((finPrefix_mono (Nat.le_succ t)).trans hC2.2.2)
  have hinter_C : pivotTwo n k t A ∩ C = finPrefix n t := by
    refine (Finset.eq_of_subset_of_card_le hPsub ?_).symm
    rw [finPrefix_card (by omega)]
    exact hle
  have hCA_sub : C ⊆ A := by
    intro x hxC
    by_contra hxA
    have hxA' : x ∈ pivotTwo n k t A := by
      rw [pivotTwo_def]
      exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hC2.2.1 hxC, hxA⟩)
    have hxP : x ∈ finPrefix n t := hinter_C ▸ Finset.mem_inter.mpr ⟨hxA', hxC⟩
    exact hxA (h2.2.2 (finPrefix_mono (Nat.le_succ t) hxP))
  exact Finset.eq_of_subset_of_card_le hCA_sub (by rw [hC2.1, h2.1])

end Pivots

/-! ### 4. Avoidance and Swap Lemmas for Connectivity of `G[B]` -/

section ConnectivityLemmas

/-- Given `I` of size `t` disjoint from `R` with `2k - 2t ≤ R.card` (and if equality holds,
some element outside `I ∪ R` lying in `tailSet n k t ∪ finPrefix n (2k - t)`), there exists a
`(k - t)`-subset `J ⊆ R` such that `I ∪ J ∉ whiteOne n k t ∪ whiteTwo n k t`. -/
lemma exists_avoid_white_union {n k t : ℕ} (htk : t + 2 ≤ k) (hn : 2 * k + 1 ≤ n)
    {I R : Finset (Fin n)} (hIc : I.card = t) (hdisj : Disjoint I R)
    (hR : 2 * k - 2 * t < R.card ∨
      (R.card = 2 * k - 2 * t ∧
        ∃ x ∉ I ∪ R, x ∈ tailSet n k t ∪ finPrefix n (2 * k - t))) :
    ∃ J ∈ R.powersetCard (k - t), I ∪ J ∉ whiteOne n k t ∪ whiteTwo n k t := by
  by_contra hAll
  push Not at hAll
  have hdisj_eq : I ∩ R = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hdisj
  have hinj : Set.InjOn (fun J : Finset (Fin n) ↦ I ∪ J) (R.powersetCard (k - t)) := by
    intro J₁ hJ₁ J₂ hJ₂ heq
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hJ₁ hJ₂
    have h := congrArg (· ∩ R) heq
    dsimp only at h
    rwa [Finset.union_inter_distrib_right, hdisj_eq, Finset.empty_union,
      Finset.inter_eq_left.mpr hJ₁.1, Finset.union_inter_distrib_right, hdisj_eq,
      Finset.empty_union, Finset.inter_eq_left.mpr hJ₂.1] at h
  have hcard_le : (R.powersetCard (k - t)).card ≤ (whiteOne n k t ∪ whiteTwo n k t).card :=
    Finset.card_le_card_of_injOn (fun J ↦ I ∪ J) (fun J hJ ↦ hAll J hJ) hinj
  rw [Finset.card_powersetCard, card_whiteOne_union_whiteTwo htk hn] at hcard_le
  rcases hR with hgt | ⟨hReq, ⟨x, hxIR, hcover⟩⟩
  · have hlt := choose_lt_choose_of_lt (r := k - t) (a := 2 * k - 2 * t) (b := R.card)
      (by omega) (by omega) hgt
    omega
  · have him_eq : (R.powersetCard (k - t)).image (fun J ↦ I ∪ J) =
        whiteOne n k t ∪ whiteTwo n k t := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro M hM
        rcases Finset.mem_image.mp hM with ⟨J, hJ, rfl⟩
        exact hAll J hJ
      · rw [Finset.card_image_of_injOn hinj, Finset.card_powersetCard, hReq,
          card_whiteOne_union_whiteTwo htk hn]
    have hex_M : ∃ M ∈ whiteOne n k t ∪ whiteTwo n k t, x ∈ M := by
      rcases Finset.mem_union.mp hcover with hxT | hxP
      · obtain ⟨X₀, hX₀_sub, hX₀_card⟩ := Finset.exists_subset_card_eq
          (s := (tailSet n k t).erase x) (n := k - t - 1) (by
            rw [Finset.card_erase_of_mem hxT, tailSet_card htk hn]; omega)
        let M := insert x X₀ ∪ finPrefix n t
        refine ⟨M, Finset.mem_union_left _ ?_, Finset.mem_union_left _ (Finset.mem_insert_self x _)⟩
        rw [whiteOne_def, Finset.mem_image]
        refine ⟨insert x X₀, Finset.mem_powersetCard.mpr ⟨Finset.insert_subset_iff.mpr
          ⟨hxT, hX₀_sub.trans (Finset.erase_subset _ _)⟩, ?_⟩, rfl⟩
        rw [Finset.card_insert_of_notMem (fun h ↦ Finset.notMem_erase x _ (hX₀_sub h)), hX₀_card]
        omega
      · by_cases hxP1 : x ∈ finPrefix n (t + 1)
        · obtain ⟨Y, hY_sub, hY_card⟩ := Finset.exists_subset_card_eq
            (s := finPrefix n (2 * k - t) \ finPrefix n (t + 1)) (n := k - t - 1) (by
              rw [Finset.card_sdiff_of_subset (finPrefix_mono (by omega)),
                finPrefix_card (by omega), finPrefix_card (by omega)]
              omega)
          let M := Y ∪ finPrefix n (t + 1)
          refine ⟨M, Finset.mem_union_right _ ?_, Finset.mem_union_right _ hxP1⟩
          rw [whiteTwo_def, Finset.mem_image]
          exact ⟨Y, Finset.mem_powersetCard.mpr ⟨hY_sub, hY_card⟩, rfl⟩
        · let S_rem := (finPrefix n (2 * k - t) \ finPrefix n (t + 1)).erase x
          have hx_rem : x ∈ finPrefix n (2 * k - t) \ finPrefix n (t + 1) :=
            Finset.mem_sdiff.mpr ⟨hxP, hxP1⟩
          obtain ⟨Y₀, hY₀_sub, hY₀_card⟩ := Finset.exists_subset_card_eq (s := S_rem)
            (n := k - t - 2) (by
              rw [Finset.card_erase_of_mem hx_rem,
                Finset.card_sdiff_of_subset (finPrefix_mono (by omega)), finPrefix_card (by omega),
                finPrefix_card (by omega)]
              omega)
          let M := insert x Y₀ ∪ finPrefix n (t + 1)
          refine ⟨M, Finset.mem_union_right _ ?_,
            Finset.mem_union_left _ (Finset.mem_insert_self x _)⟩
          rw [whiteTwo_def, Finset.mem_image]
          refine ⟨insert x Y₀, Finset.mem_powersetCard.mpr ⟨Finset.insert_subset_iff.mpr
            ⟨hx_rem, hY₀_sub.trans (Finset.erase_subset _ _)⟩, ?_⟩, rfl⟩
          rw [Finset.card_insert_of_notMem (fun h ↦ Finset.notMem_erase x _ (hY₀_sub h)), hY₀_card]
          omega
    obtain ⟨M, hM, hxM⟩ := hex_M
    rw [← him_eq, Finset.mem_image] at hM
    obtain ⟨J, hJ, rfl⟩ := hM
    rw [Finset.mem_powersetCard] at hJ
    rcases Finset.mem_union.mp hxM with hxI' | hxJ
    · exact hxIR (Finset.mem_union_left _ hxI')
    · exact hxIR (Finset.mem_union_right _ (hJ.1 hxJ))

private lemma swap_contradiction_xt_mem {n k t : ℕ} (htk : t + 2 ≤ k)
    (hn : max (3 * k - 2 * t + 1) (2 * k + 1) ≤ n)
    {A A' : Finset (Fin n)} (hAc : A.card = k) (hA_b : A ∉ whiteOne n k t ∪ whiteTwo n k t)
    {a₁ : Fin n} (ha₁ : a₁ ∈ A \ A') {b₀ b₁ : Fin n} (hb₀ : b₀ ∈ A' \ A) (hb₁ : b₁ ∈ A' \ A)
    (hbne : b₀ ≠ b₁) (xt : Fin n) (hxt_val : xt.1 = t) (hxtA : xt ∈ A)
    (ha1xt : a₁ ≠ xt)
    (h00 : insert b₀ (A.erase xt) ∈ whiteOne n k t ∪ whiteTwo n k t)
    (h01 : insert b₁ (A.erase xt) ∈ whiteOne n k t ∪ whiteTwo n k t)
    (h10 : insert b₀ (A.erase a₁) ∈ whiteOne n k t ∪ whiteTwo n k t)
    (h11 : insert b₁ (A.erase a₁) ∈ whiteOne n k t ∪ whiteTwo n k t) : False := by
  have hn2 : 2 * k + 1 ≤ n := le_trans (le_max_right _ _) hn
  have hstep_not_xt : ∀ {a b : Fin n}, a ≠ xt →
      insert b (A.erase a) ∈ whiteOne n k t ∪ whiteTwo n k t →
      insert b (A.erase a) ∈ whiteTwo n k t := by
    intro a b haxt hm
    rcases Finset.mem_union.mp hm with h1 | h2
    · exfalso
      have hsub := ((mem_whiteOne_iff_subset htk hn2).mp h1).2.2
      have hxtM : xt ∈ insert b (A.erase a) :=
        Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨haxt.symm, hxtA⟩)
      rcases Finset.mem_union.mp (hsub hxtM) with hT | hP
      · rw [mem_tailSet] at hT; omega
      · rw [mem_finPrefix] at hP; omega
    · exact h2
  have hW10 := (mem_whiteTwo_iff htk hn2).mp (hstep_not_xt ha1xt h10)
  have hW11 := (mem_whiteTwo_iff htk hn2).mp (hstep_not_xt ha1xt h11)
  have hPA : finPrefix n (t + 1) ⊆ A := by
    intro z hz
    by_contra hzA
    rcases Finset.mem_insert.mp (hW10.2.2 hz) with rfl | hz0'
    · rcases Finset.mem_insert.mp (hW11.2.2 hz) with hzb | hz1'
      · exact hbne hzb
      · exact hzA (Finset.mem_of_mem_erase hz1')
    · exact hzA (Finset.mem_of_mem_erase hz0')
  have ha1nP : a₁ ∉ finPrefix n (2 * k - t) := by
    intro haP
    have hAsubP : A ⊆ finPrefix n (2 * k - t) := by
      intro z hz
      by_cases hza : z = a₁
      · exact hza ▸ haP
      · exact hW10.2.1 (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hza, hz⟩))
    exact hA_b (Finset.mem_union_right _ ((mem_whiteTwo_iff htk hn2).mpr ⟨hAc, hAsubP, hPA⟩))
  have ha₁A : a₁ ∈ A := (Finset.mem_sdiff.mp ha₁).1
  have hb₀nA : b₀ ∉ A := (Finset.mem_sdiff.mp hb₀).2
  have hb₁nA : b₁ ∉ A := (Finset.mem_sdiff.mp hb₁).2
  have hW00 : insert b₀ (A.erase xt) ∈ whiteOne n k t := by
    rcases Finset.mem_union.mp h00 with h1 | h2
    · exact h1
    · exfalso
      exact ha1nP (((mem_whiteTwo_iff htk hn2).mp h2).2.1
        (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨ha1xt, ha₁A⟩)))
  have hW01 : insert b₁ (A.erase xt) ∈ whiteOne n k t := by
    rcases Finset.mem_union.mp h01 with h1 | h2
    · exact h1
    · exfalso
      exact ha1nP (((mem_whiteTwo_iff htk hn2).mp h2).2.1
        (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨ha1xt, ha₁A⟩)))
  have hW00_sub := ((mem_whiteOne_iff_subset htk hn2).mp hW00).2.2
  have hW01_sub := ((mem_whiteOne_iff_subset htk hn2).mp hW01).2.2
  let R := insert b₀ (insert b₁ (((A.erase xt).erase a₁) \ finPrefix n t))
  have hR_sub : R ⊆ tailSet n k t ∩ finPrefix n (2 * k - t) := by
    intro z hz
    simp only [R, Finset.mem_insert, Finset.mem_sdiff] at hz
    rcases hz with rfl | rfl | ⟨hzA, hzP⟩
    · rcases Finset.mem_union.mp (hW00_sub (Finset.mem_insert_self _ _)) with hT | hP
      · exact Finset.mem_inter.mpr ⟨hT, hW10.2.1 (Finset.mem_insert_self _ _)⟩
      · exact absurd (hPA (finPrefix_mono (Nat.le_succ t) hP)) hb₀nA
    · rcases Finset.mem_union.mp (hW01_sub (Finset.mem_insert_self _ _)) with hT | hP
      · exact Finset.mem_inter.mpr ⟨hT, hW11.2.1 (Finset.mem_insert_self _ _)⟩
      · exact absurd (hPA (finPrefix_mono (Nat.le_succ t) hP)) hb₁nA
    · have hz_er1 : z ∈ A.erase a₁ :=
        Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hzA, Finset.mem_of_mem_erase
          (Finset.mem_of_mem_erase hzA)⟩
      rcases Finset.mem_union.mp (hW00_sub (Finset.mem_insert_of_mem
          (Finset.mem_of_mem_erase hzA))) with hT | hP
      · exact Finset.mem_inter.mpr ⟨hT, hW10.2.1 (Finset.mem_insert_of_mem hz_er1)⟩
      · exact absurd hP hzP
  have hR_card : R.card = k - t := by
    have hP_sub : finPrefix n t ⊆ (A.erase xt).erase a₁ := by
      intro z hz
      have hzx : z ≠ xt := fun h ↦ by rw [mem_finPrefix] at hz; subst h; omega
      have hza1 : z ≠ a₁ := fun h ↦
        ha1nP (h ▸ finPrefix_mono (by omega : t ≤ 2 * k - t) hz)
      exact Finset.mem_erase.mpr ⟨hza1, Finset.mem_erase.mpr ⟨hzx,
        hPA (finPrefix_mono (Nat.le_succ t) hz)⟩⟩
    have her_card : ((A.erase xt).erase a₁).card = k - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ha1xt, ha₁A⟩),
        Finset.card_erase_of_mem hxtA, hAc]
      omega
    rw [Finset.card_insert_of_notMem (fun h ↦ by
      simp only [Finset.mem_insert, Finset.mem_sdiff] at h
      rcases h with h01 | ⟨hA, _⟩
      · exact hbne h01
      · exact hb₀nA (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hA))),
      Finset.card_insert_of_notMem (fun h ↦
        hb₁nA (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp h).1))),
      Finset.card_sdiff_of_subset hP_sub, her_card, finPrefix_card (by omega)]
    omega
  have hsub_le : tailSet n k t ∩ finPrefix n (2 * k - t) ⊆
      finPrefix n (2 * k - t) \ finPrefix n (k + 2) := by
    intro i hi
    rw [Finset.mem_inter, mem_tailSet, mem_finPrefix] at hi
    rw [Finset.mem_sdiff, mem_finPrefix, mem_finPrefix]
    omega
  have hle_k2 : (tailSet n k t ∩ finPrefix n (2 * k - t)).card ≤ k - t - 2 := by
    refine (Finset.card_le_card hsub_le).trans ?_
    rw [Finset.card_sdiff_of_subset (finPrefix_mono (by omega)), finPrefix_card (by omega),
      finPrefix_card (by omega)]
    omega
  have hle := (Finset.card_le_card hR_sub).trans hle_k2
  omega

/-- For `t ≤ k` and `2 * k + 1 ≤ n`, `(2 * k - 2 * t).choose (k - t) ≤ n.choose k`. -/
lemma choose_two_mul_sub_le_choose {n k t : ℕ} (htk : t ≤ k) (hn : 2 * k + 1 ≤ n) :
    (2 * k - 2 * t).choose (k - t) ≤ n.choose k := by
  let P₁ := finPrefix n (2 * k - 2 * t)
  let P₂ := finPrefix n (2 * k - t) \ P₁
  have hP₁ : P₁.card = 2 * k - 2 * t := finPrefix_card (by omega)
  have hP₂ : P₂.card = t := by
    rw [Finset.card_sdiff_of_subset (finPrefix_mono (by omega)), finPrefix_card (by omega), hP₁]
    omega
  have hdisj : Disjoint P₁ P₂ := Finset.disjoint_sdiff
  have hdisj_eq : P₂ ∩ P₁ = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hdisj.symm
  have hinj : Set.InjOn (fun A : Finset (Fin n) ↦ A ∪ P₂) (P₁.powersetCard (k - t)) := by
    intro A₁ hA₁ A₂ hA₂ heq
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hA₁ hA₂
    have h := congrArg (· ∩ P₁) heq
    dsimp only at h
    rwa [Finset.union_inter_distrib_right, hdisj_eq, Finset.union_empty,
      Finset.inter_eq_left.mpr hA₁.1, Finset.union_inter_distrib_right, hdisj_eq,
      Finset.union_empty, Finset.inter_eq_left.mpr hA₂.1] at h
  have hle := Finset.card_le_card_of_injOn (fun A ↦ A ∪ P₂) (fun A hA ↦ by
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hA ⊢
    exact ⟨Finset.subset_univ _, by
      rw [Finset.card_union_of_disjoint (hdisj.mono_left hA.1), hA.2, hP₂,
        Nat.sub_add_cancel htk]⟩) hinj
  simpa [Finset.card_powersetCard, hP₁] using hle

/-- Whenever `A ∉ whiteOne ∪ whiteTwo` and `2 ≤ (A \ A').card`, some single-element swap
`A ↦ (A \ {a}) ∪ {b}` remains outside `whiteOne ∪ whiteTwo`. -/
lemma exists_swap_notMem_white {n k t : ℕ} (htk : t + 2 ≤ k)
    (hn : max (3 * k - 2 * t + 1) (2 * k + 1) ≤ n)
    {A A' : Finset (Fin n)} (hAc : A.card = k) (hA'c : A'.card = k)
    (hA_b : A ∉ whiteOne n k t ∪ whiteTwo n k t)
    (hdiff : 2 ≤ (A \ A').card) :
    ∃ a ∈ A \ A', ∃ b ∈ A' \ A,
      insert b (A.erase a) ∉ whiteOne n k t ∪ whiteTwo n k t := by
  have hn2 : 2 * k + 1 ≤ n := le_trans (le_max_right _ _) hn
  have hdiff' : 2 ≤ (A' \ A).card := by
    have h1 := Finset.card_sdiff_add_card_inter A A'
    have h2 := Finset.card_sdiff_add_card_inter A' A
    rw [hAc, Finset.inter_comm] at h1
    rw [hA'c] at h2
    omega
  obtain ⟨a₀, ha₀, a₁, ha₁, hane⟩ := Finset.one_lt_card.mp (by omega : 1 < (A \ A').card)
  obtain ⟨b₀, hb₀, b₁, hb₁, hbne⟩ := Finset.one_lt_card.mp (by omega : 1 < (A' \ A).card)
  by_contra hAll
  push Not at hAll
  have ha₀A : a₀ ∈ A := (Finset.mem_sdiff.mp ha₀).1
  have ha₁A : a₁ ∈ A := (Finset.mem_sdiff.mp ha₁).1
  have hb₀nA : b₀ ∉ A := (Finset.mem_sdiff.mp hb₀).2
  have hb₁nA : b₁ ∉ A := (Finset.mem_sdiff.mp hb₁).2
  have hM00 := hAll a₀ ha₀ b₀ hb₀
  have hM01 := hAll a₀ ha₀ b₁ hb₁
  have hM10 := hAll a₁ ha₁ b₀ hb₀
  have hM11 := hAll a₁ ha₁ b₁ hb₁
  let xt : Fin n := ⟨t, by omega⟩
  have hxt_val : xt.1 = t := rfl
  by_cases hxtA : xt ∈ A
  · by_cases ha0xt : a₀ = xt
    · exact swap_contradiction_xt_mem htk hn hAc hA_b ha₁ hb₀ hb₁ hbne xt hxt_val hxtA
        (fun h ↦ hane (ha0xt.trans h.symm)) (ha0xt ▸ hM00) (ha0xt ▸ hM01) hM10 hM11
    · by_cases ha1xt : a₁ = xt
      · exact swap_contradiction_xt_mem htk hn hAc hA_b ha₀ hb₀ hb₁ hbne xt hxt_val hxtA
          ha0xt (ha1xt ▸ hM10) (ha1xt ▸ hM11) hM00 hM01
      · have hstep_not_xt : ∀ a ∈ A \ A', a ≠ xt →
            ∀ b ∈ A' \ A, insert b (A.erase a) ∈ whiteTwo n k t := by
          intro a ha haxt b hb
          rcases Finset.mem_union.mp (hAll a ha b hb) with h1 | h2
          · exfalso
            have hsub := ((mem_whiteOne_iff_subset htk hn2).mp h1).2.2
            have hxtM : xt ∈ insert b (A.erase a) :=
              Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨haxt.symm, hxtA⟩)
            rcases Finset.mem_union.mp (hsub hxtM) with hT | hP
            · rw [mem_tailSet] at hT; omega
            · rw [mem_finPrefix] at hP; omega
          · exact h2
        have hW00 := (mem_whiteTwo_iff htk hn2).mp (hstep_not_xt a₀ ha₀ ha0xt b₀ hb₀)
        have hW01 := (mem_whiteTwo_iff htk hn2).mp (hstep_not_xt a₀ ha₀ ha0xt b₁ hb₁)
        have hW10 := (mem_whiteTwo_iff htk hn2).mp (hstep_not_xt a₁ ha₁ ha1xt b₀ hb₀)
        have hPA : finPrefix n (t + 1) ⊆ A := by
          intro z hz
          by_contra hzA
          rcases Finset.mem_insert.mp (hW00.2.2 hz) with rfl | hz0'
          · rcases Finset.mem_insert.mp (hW01.2.2 hz) with hzb | hz1'
            · exact hbne hzb
            · exact hzA (Finset.mem_of_mem_erase hz1')
          · exact hzA (Finset.mem_of_mem_erase hz0')
        have ha0nP : a₀ ∉ finPrefix n (2 * k - t) := by
          intro haP
          have hAsubP : A ⊆ finPrefix n (2 * k - t) := by
            intro z hz
            by_cases hza : z = a₀
            · exact hza ▸ haP
            · exact hW00.2.1 (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hza, hz⟩))
          exact hA_b (Finset.mem_union_right _
            ((mem_whiteTwo_iff htk hn2).mpr ⟨hAc, hAsubP, hPA⟩))
        exact ha0nP (hW10.2.1 (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hane, ha₀A⟩)))
  · have hstep_not_xt : ∀ b ∈ A' \ A, b ≠ xt →
        ∀ a ∈ A \ A', insert b (A.erase a) ∈ whiteOne n k t := by
      intro b hb hbxt a ha
      rcases Finset.mem_union.mp (hAll a ha b hb) with h1 | h2
      · exact h1
      · exfalso
        have hxt_in_P : xt ∈ finPrefix n (t + 1) := mem_finPrefix.mpr (by omega)
        have hP := ((mem_whiteTwo_iff htk hn2).mp h2).2.2 hxt_in_P
        rcases Finset.mem_insert.mp hP with hxb | hxt'
        · exact hbxt hxb.symm
        · exact hxtA (Finset.mem_of_mem_erase hxt')
    have hcase_b : ∀ b ∈ A' \ A, b ≠ xt →
        A ⊆ tailSet n k t ∪ finPrefix n t ∧ b ∈ finPrefix n t := by
      intro b hb hbxt
      have hW0 := (mem_whiteOne_iff_subset htk hn2).mp (hstep_not_xt b hb hbxt a₀ ha₀)
      have hW1 := (mem_whiteOne_iff_subset htk hn2).mp (hstep_not_xt b hb hbxt a₁ ha₁)
      have hAsub : A ⊆ tailSet n k t ∪ finPrefix n t := by
        intro z hz
        by_cases hza : z = a₀
        · exact hW1.2.2 (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hza ▸ hane, hz⟩))
        · exact hW0.2.2 (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hza, hz⟩))
      have hbP : b ∈ finPrefix n t := by
        by_contra hbnP
        have hPA : finPrefix n t ⊆ A := fun z hz ↦ by
          rcases Finset.mem_insert.mp (hW0.2.1 hz) with rfl | hz'
          · exact absurd hz hbnP
          · exact Finset.mem_of_mem_erase hz'
        exact hA_b (Finset.mem_union_left _
          ((mem_whiteOne_iff_subset htk hn2).mpr ⟨hAc, hPA, hAsub⟩))
      exact ⟨hAsub, hbP⟩
    by_cases hb0xt : b₀ = xt
    · have hb1xt : b₁ ≠ xt := fun h ↦ hbne (hb0xt.trans h.symm)
      obtain ⟨_, hb1P⟩ := hcase_b b₁ hb₁ hb1xt
      rcases Finset.mem_union.mp (hb0xt ▸ hM00) with h1 | h2
      · have hsub1 := ((mem_whiteOne_iff_subset htk hn2).mp h1).2.1
        rcases Finset.mem_insert.mp (hsub1 hb1P) with heq | hb1A
        · have hb1P' := mem_finPrefix.mp hb1P
          rw [heq] at hb1P'
          omega
        · exact hb₁nA (Finset.mem_of_mem_erase hb1A)
      · have hsub2 := ((mem_whiteTwo_iff htk hn2).mp h2).2.2
        have hP1 := finPrefix_mono (Nat.le_succ t) hb1P
        rcases Finset.mem_insert.mp (hsub2 hP1) with heq | hb1A
        · have hb1P' := mem_finPrefix.mp hb1P
          rw [heq] at hb1P'
          omega
        · exact hb₁nA (Finset.mem_of_mem_erase hb1A)
    · obtain ⟨_, hb0P⟩ := hcase_b b₀ hb₀ hb0xt
      by_cases hb1xt : b₁ = xt
      · rcases Finset.mem_union.mp (hb1xt ▸ hM01) with h1 | h2
        · have hsub1 := ((mem_whiteOne_iff_subset htk hn2).mp h1).2.1
          rcases Finset.mem_insert.mp (hsub1 hb0P) with heq | hb0A
          · have hb0P' := mem_finPrefix.mp hb0P
            rw [heq] at hb0P'
            omega
          · exact hb₀nA (Finset.mem_of_mem_erase hb0A)
        · have hsub2 := ((mem_whiteTwo_iff htk hn2).mp h2).2.2
          rcases Finset.mem_insert.mp (hsub2 (finPrefix_mono (Nat.le_succ t) hb0P)) with
            heq | hb0A
          · have hb0P' := mem_finPrefix.mp hb0P
            rw [heq] at hb0P'
            omega
          · exact hb₀nA (Finset.mem_of_mem_erase hb0A)
      · have hW01 := (mem_whiteOne_iff_subset htk hn2).mp (hstep_not_xt b₁ hb₁ hb1xt a₀ ha₀)
        rcases Finset.mem_insert.mp (hW01.2.1 hb0P) with heq | hb0A
        · exact hbne heq
        · exact hb₀nA (Finset.mem_of_mem_erase hb0A)

end ConnectivityLemmas

end Papers.arxiv_2302_07757
