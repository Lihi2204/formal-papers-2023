module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caelan Atamanchuk, Luc Devroye, Massimo
   Vicenzo, "An Algorithm to Recover Shredded Random Matrices", arXiv:2310.16715,
   https://arxiv.org/abs/2310.16715, DOI: https://doi.org/10.1137/23m1615784. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_16715.AlgorithmDefs
public import Papers.arxiv_2310_16715.CentralBinomCantelli

/-!
# Single-Bucket Combinatorial Signature Collision Bounds

Exact combinatorial enumeration and non-asymptotic collision probability upper bounds within a
single column-weight bucket `B` of columns of Hamming weight `k`, following Section 4 (lines
551–571) of Atamanchuk, Devroye, and Vicenzo (*"An Algorithm to Recover Shredded Random Matrices"*,
`arXiv:2310.16715`).

* **Single-column entry-pair counts**: `colOfWeight n k`, `col01 n k r₁ r₂`, `col10 n k r₁ r₂`, and
  `colEq n k r₁ r₂`, establishing the exact conditional probabilities
  `k * (n - k) / (n * (n - 1))` for `(0, 1)` and `(1, 0)` mismatches and `1 - diffProb n k` for
  equal entries, together with the linear lower bound `(1 / 2) * p ≤ diffProb n k` across
  `k ∈ weightWindow n p`.
* **Bucketwise collision enumeration and bound**: `colsOnB B k` and `collOnB B k r₁ r₂`, proving
  the exact binomial-central-binomial mixture formula for
  `(collOnB B k r₁ r₂).card / (n.choose k) ^ B.card` and the upper bound
  `3 / √(B.card * diffProb n k)` whenever `16 ≤ B.card * diffProb n k`.

## Main declarations

* `Papers.arxiv_2310_16715.colOfWeight`, `Papers.arxiv_2310_16715.col01`,
  `Papers.arxiv_2310_16715.col10`, `Papers.arxiv_2310_16715.colEq`,
  `Papers.arxiv_2310_16715.card_colOfWeight`, `Papers.arxiv_2310_16715.card_col01_eq_choose`,
  `Papers.arxiv_2310_16715.card_col10_eq_card_col01`,
  `Papers.arxiv_2310_16715.card_colEq_add_two_mul_col01`.
* `Papers.arxiv_2310_16715.diffProb`, `Papers.arxiv_2310_16715.diffProb_bounds`,
  `Papers.arxiv_2310_16715.diffProb_ge_half_mul_p`,
  `Papers.arxiv_2310_16715.card_col01_div_choose_eq`.
* `Papers.arxiv_2310_16715.colsOnB`, `Papers.arxiv_2310_16715.collOnB`,
  `Papers.arxiv_2310_16715.card_colsOnB`, `Papers.arxiv_2310_16715.card_collOnB_eq`,
  `Papers.arxiv_2310_16715.card_collOnB_div_eq_sum_binomialPMF`,
  `Papers.arxiv_2310_16715.card_collOnB_div_le`.

## Source correspondence

* `main.tex` (`arXiv:2310.16715`), Section 4, proof of Theorem
  `\label{alg}` (lines 551–571): all declarations above.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_16715

open scoped Nat

/-! ### Single-column weight-`k` classes and mismatch counts -/

section SingleColumnCounts

/-- All binary length-`n` column vectors of Hamming weight `k`. -/
def colOfWeight (n k : ℕ) : Finset (Fin n → Fin 2) :=
  Finset.univ.filter fun v ↦ binaryWeight v = k

/-- Definitional unfolding of `colOfWeight`. -/
lemma colOfWeight_def (n k : ℕ) :
    colOfWeight n k = Finset.univ.filter fun v ↦ binaryWeight v = k := by rfl

/-- Membership characterization for `colOfWeight`. -/
@[simp] lemma mem_colOfWeight_iff {n k : ℕ} {v : Fin n → Fin 2} :
    v ∈ colOfWeight n k ↔ binaryWeight v = k := by
  simp [colOfWeight_def]

/-- Binary weight-`k` columns having `(0, 1)` at row pair `(r₁, r₂)`. -/
def col01 (n k : ℕ) (r₁ r₂ : Fin n) : Finset (Fin n → Fin 2) :=
  (colOfWeight n k).filter fun v ↦ v r₁ = 0 ∧ v r₂ = 1

/-- Definitional unfolding of `col01`. -/
lemma col01_def (n k : ℕ) (r₁ r₂ : Fin n) :
    col01 n k r₁ r₂ = (colOfWeight n k).filter fun v ↦ v r₁ = 0 ∧ v r₂ = 1 := by rfl

/-- Binary weight-`k` columns having `(1, 0)` at row pair `(r₁, r₂)`. -/
def col10 (n k : ℕ) (r₁ r₂ : Fin n) : Finset (Fin n → Fin 2) :=
  (colOfWeight n k).filter fun v ↦ v r₁ = 1 ∧ v r₂ = 0

/-- Definitional unfolding of `col10`. -/
lemma col10_def (n k : ℕ) (r₁ r₂ : Fin n) :
    col10 n k r₁ r₂ = (colOfWeight n k).filter fun v ↦ v r₁ = 1 ∧ v r₂ = 0 := by rfl

/-- Binary weight-`k` columns having equal entries at row pair `(r₁, r₂)`. -/
def colEq (n k : ℕ) (r₁ r₂ : Fin n) : Finset (Fin n → Fin 2) :=
  (colOfWeight n k).filter fun v ↦ v r₁ = v r₂

/-- Definitional unfolding of `colEq`. -/
lemma colEq_def (n k : ℕ) (r₁ r₂ : Fin n) :
    colEq n k r₁ r₂ = (colOfWeight n k).filter fun v ↦ v r₁ = v r₂ := by rfl

private lemma fin2_eq_zero_or_one (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

/-- The number of binary vectors in `(Fin n → Fin 2)` of Hamming weight `k` is `n.choose k`. -/
theorem card_colOfWeight (n k : ℕ) : (colOfWeight n k).card = n.choose k := by
  calc
    (colOfWeight n k).card = ((Finset.univ : Finset (Fin n)).powersetCard k).card := by
      refine Finset.card_bij (fun v _ ↦ Finset.univ.filter fun i : Fin n ↦ v i = 1) ?_ ?_ ?_
      · intro v hv
        rw [colOfWeight, Finset.mem_filter] at hv
        exact Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, by rw [← binaryWeight_eq_card_filter, hv.2]⟩
      · intro v₁ _ v₂ _ h
        funext i
        have hi : (v₁ i = 1) ↔ (v₂ i = 1) := by simpa using Finset.ext_iff.mp h i
        rcases fin2_eq_zero_or_one (v₁ i) with h1 | h1 <;>
          rcases fin2_eq_zero_or_one (v₂ i) with h2 | h2 <;> simp_all
      · intro s hs
        rw [Finset.mem_powersetCard] at hs
        have hf : (Finset.univ.filter fun i : Fin n ↦ (if i ∈ s then (1 : Fin 2) else 0) = 1) =
            s := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs <;> simp_all
        refine ⟨fun i ↦ if i ∈ s then 1 else 0, ?_, hf⟩
        rw [colOfWeight, Finset.mem_filter, binaryWeight_eq_card_filter, hf]
        exact ⟨Finset.mem_univ _, hs.2⟩
    _ = n.choose k := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- For distinct `r₁ ≠ r₂` and `k ≥ 1`, `(col01 n k r₁ r₂).card = (n - 2).choose (k - 1)`. -/
theorem card_col01_eq_choose {n k : ℕ} {r₁ r₂ : Fin n} (hne : r₁ ≠ r₂) (hk1 : 1 ≤ k) :
    (col01 n k r₁ r₂).card = (n - 2).choose (k - 1) := by
  let U : Finset (Fin n) := (Finset.univ.erase r₁).erase r₂
  have hU : U.card = n - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ r₂⟩),
      Finset.card_erase_of_mem (Finset.mem_univ r₁), Finset.card_univ, Fintype.card_fin]
    omega
  calc
    (col01 n k r₁ r₂).card = (U.powersetCard (k - 1)).card := by
      refine Finset.card_bij
        (fun v _ ↦ (Finset.univ.filter fun i : Fin n ↦ v i = 1).erase r₂) ?_ ?_ ?_
      · intro v hv
        simp only [col01, colOfWeight, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        have hr2 : r₂ ∈ Finset.univ.filter (fun i : Fin n ↦ v i = 1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv.2.2⟩
        refine Finset.mem_powersetCard.mpr ⟨fun i hi ↦ ?_, by
          rw [Finset.card_erase_of_mem hr2, ← binaryWeight_eq_card_filter, hv.1]⟩
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, U] at hi ⊢
        refine ⟨hi.1, fun hir1 ↦ ?_, trivial⟩
        subst hir1
        rw [hv.2.1] at hi
        exact absurd hi.2 (by decide)
      · intro v₁ hv₁ v₂ hv₂ h
        simp only [col01, colOfWeight, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
        funext i
        by_cases hir2 : i = r₂
        · subst hir2
          rw [hv₁.2.2, hv₂.2.2]
        · have hi : (v₁ i = 1) ↔ (v₂ i = 1) := by
            simpa [Finset.mem_erase, hir2] using Finset.ext_iff.mp h i
          rcases fin2_eq_zero_or_one (v₁ i) with h1 | h1 <;>
            rcases fin2_eq_zero_or_one (v₂ i) with h2 | h2 <;> simp_all
      · intro s hs
        rw [Finset.mem_powersetCard] at hs
        have hr1 : r₁ ∉ s := fun h ↦ by have := hs.1 h; simp [U] at this
        have hr2 : r₂ ∉ s := fun h ↦ by have := hs.1 h; simp [U] at this
        let v : Fin n → Fin 2 := fun i ↦ if i = r₂ ∨ i ∈ s then 1 else 0
        have hf : (Finset.univ.filter fun i : Fin n ↦ v i = 1) = insert r₂ s := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, v]
          split_ifs with h <;> simp_all
        refine ⟨v, ?_, by rw [hf, Finset.erase_insert hr2]⟩
        simp only [col01, colOfWeight, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, by simp [v, hne, hr1], by simp [v]⟩
        rw [binaryWeight_eq_card_filter, hf, Finset.card_insert_of_notMem hr2, hs.2]
        omega
    _ = (n - 2).choose (k - 1) := by rw [Finset.card_powersetCard, hU]

private lemma choose_two_sub_mul_eq {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) :
    n * (n - 1) * (n - 2).choose (k - 1) = k * (n - k) * n.choose k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h1 : (m + 2).choose (j + 1) * (j + 1) = (m + 2) * (m + 1).choose j :=
    (Nat.add_one_mul_choose_eq (m + 1) j).symm
  have h2 : (m + 1 - j) * (m + 1).choose j = (m + 1) * m.choose j := by
    rw [← Nat.choose_symm (by omega : j ≤ m + 1), ← Nat.choose_symm (by omega : j ≤ m),
      show m + 1 - j = (m - j) + 1 by omega, mul_comm, ← Nat.add_one_mul_choose_eq m (m - j)]
  calc
    (m + 2) * (m + 2 - 1) * (m + 2 - 2).choose (j + 1 - 1)
      = (m + 2) * ((m + 1) * m.choose j) := by
          rw [show m + 2 - 1 = m + 1 by omega, Nat.add_sub_cancel, Nat.add_sub_cancel]
          ring
    _ = (m + 1 - j) * ((m + 2) * (m + 1).choose j) := by rw [← h2]; ring
    _ = (j + 1) * (m + 2 - (j + 1)) * (m + 2).choose (j + 1) := by
          rw [← h1, show m + 2 - (j + 1) = m + 1 - j by omega]
          ring

/-- Multiplicative identity `n * (n - 1) * (col01 n k r₁ r₂).card = k * (n - k) * n.choose k`. -/
lemma card_col01_mul_eq {n k : ℕ} {r₁ r₂ : Fin n}
    (hne : r₁ ≠ r₂) (hn : 2 ≤ n) (hk : k ≤ n) :
    n * (n - 1) * (col01 n k r₁ r₂).card = k * (n - k) * n.choose k := by
  by_cases hk0 : k = 0
  · have hempty : col01 n k r₁ r₂ = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ by
        simp only [col01, colOfWeight, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        have hge : 1 ≤ binaryWeight v := by
          rw [binaryWeight_eq_card_filter]
          exact Finset.card_pos.mpr ⟨r₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv.2.2⟩⟩
        omega
    rw [hempty, hk0]
    simp
  · by_cases hkn : k = n
    · have hempty : col01 n k r₁ r₂ = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ by
          simp only [col01, colOfWeight, Finset.mem_filter, Finset.mem_univ, true_and] at hv
          have hlt : binaryWeight v < n := calc
            binaryWeight v = (Finset.univ.filter fun i : Fin n ↦ v i = 1).card :=
              binaryWeight_eq_card_filter v
            _ < (Finset.univ : Finset (Fin n)).card := Finset.card_lt_card <|
                Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq ↦ by
                  have hmem : r₁ ∈ Finset.univ.filter fun i : Fin n ↦ v i = 1 := by
                    rw [heq]; exact Finset.mem_univ r₁
                  rw [Finset.mem_filter, hv.2.1] at hmem
                  exact absurd hmem.2 (by decide)⟩
            _ = n := by rw [Finset.card_univ, Fintype.card_fin]
          omega
      rw [hempty, hkn]
      simp
    · rw [card_col01_eq_choose hne (by omega)]
      exact choose_two_sub_mul_eq (by omega) (by omega)

/-- Symmetry `(col10 n k r₁ r₂).card = (col01 n k r₁ r₂).card` obtained by swapping `r₁, r₂`. -/
theorem card_col10_eq_card_col01 (n k : ℕ) (r₁ r₂ : Fin n) :
    (col10 n k r₁ r₂).card = (col01 n k r₁ r₂).card :=
  Finset.card_bij (fun v _ ↦ v ∘ Equiv.swap r₁ r₂)
    (fun v hv ↦ by
      simp only [col10, col01, colOfWeight, Finset.mem_filter, Finset.mem_univ, true_and,
        binaryWeight_comp_perm, Function.comp_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_right] at hv ⊢
      exact ⟨hv.1, hv.2.2, hv.2.1⟩)
    (fun _ _ _ _ h ↦ funext fun i ↦ by simpa using congrFun h (Equiv.swap r₁ r₂ i))
    (fun v hv ↦ ⟨v ∘ Equiv.swap r₁ r₂, by
      simp only [col10, col01, colOfWeight, Finset.mem_filter, Finset.mem_univ, true_and,
        binaryWeight_comp_perm, Function.comp_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_right] at hv ⊢
      exact ⟨hv.1, hv.2.2, hv.2.1⟩, funext fun i ↦ by simp⟩)

/-- Partition identity `(colEq n k r₁ r₂).card + 2 * (col01 n k r₁ r₂).card = n.choose k`. -/
theorem card_colEq_add_two_mul_col01 (n k : ℕ) (r₁ r₂ : Fin n) :
    (colEq n k r₁ r₂).card + 2 * (col01 n k r₁ r₂).card = n.choose k := by
  have hd1 : Disjoint (colEq n k r₁ r₂) (col01 n k r₁ r₂) :=
    Finset.disjoint_left.mpr fun v h1 h2 ↦ by
      simp only [colEq, col01, Finset.mem_filter] at h1 h2
      rw [h2.2.1, h2.2.2] at h1
      exact absurd h1.2 (by decide)
  have hd2 : Disjoint (colEq n k r₁ r₂ ∪ col01 n k r₁ r₂) (col10 n k r₁ r₂) :=
    Finset.disjoint_left.mpr fun v h1 h2 ↦ by
      simp only [colEq, col01, col10, Finset.mem_union, Finset.mem_filter] at h1 h2
      rcases h1 with h1 | h1
      · rw [h2.2.1, h2.2.2] at h1
        exact absurd h1.2 (by decide)
      · rw [h2.2.1] at h1
        exact absurd h1.2.1 (by decide)
  have hunion : colEq n k r₁ r₂ ∪ col01 n k r₁ r₂ ∪ col10 n k r₁ r₂ = colOfWeight n k := by
    ext v
    simp only [colEq, col01, col10, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun h ↦ by rcases h with (h | h) | h <;> exact h.1, fun hv ↦ ?_⟩
    rcases fin2_eq_zero_or_one (v r₁) with h1 | h1 <;>
      rcases fin2_eq_zero_or_one (v r₂) with h2 | h2
    · exact Or.inl (Or.inl ⟨hv, by rw [h1, h2]⟩)
    · exact Or.inl (Or.inr ⟨hv, h1, h2⟩)
    · exact Or.inr ⟨hv, h1, h2⟩
    · exact Or.inl (Or.inl ⟨hv, by rw [h1, h2]⟩)
  have hcard := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
    card_col10_eq_card_col01, card_colOfWeight] at hcard
  omega

/-- Probability `p̃ = 2 * k * (n - k) / (n * (n - 1))` that a uniformly chosen weight-`k` column
disagrees at rows `r₁ ≠ r₂`. -/
noncomputable def diffProb (n k : ℕ) : ℝ :=
  2 * (k : ℝ) * ((n - k : ℕ) : ℝ) / ((n : ℝ) * ((n - 1 : ℕ) : ℝ))

/-- Definitional unfolding of `diffProb`. -/
lemma diffProb_def (n k : ℕ) :
    diffProb n k = 2 * (k : ℝ) * ((n - k : ℕ) : ℝ) / ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) := by rfl

/-- Exact fraction of weight-`k` columns having `(0, 1)` at distinct rows `r₁ ≠ r₂`. -/
theorem card_col01_div_choose_eq {n k : ℕ} {r₁ r₂ : Fin n}
    (hne : r₁ ≠ r₂) (hn : 2 ≤ n) (hk : k ≤ n) :
    ((col01 n k r₁ r₂).card : ℝ) / (n.choose k : ℝ) =
      (k : ℝ) * ((n - k : ℕ) : ℝ) / ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) := by
  have hch_pos : (0 : ℝ) < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
  have hnat : ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) * ((col01 n k r₁ r₂).card : ℝ) =
      ((k : ℝ) * ((n - k : ℕ) : ℝ)) * (n.choose k : ℝ) := by
    exact_mod_cast card_col01_mul_eq hne hn hk
  field_simp [hch_pos.ne', hn_pos.ne', hn1_pos.ne']
  linarith

/-- For `2 ≤ n` and `k ≤ n`, `diffProb n k ∈ [0, 1]`. -/
theorem diffProb_bounds {n k : ℕ} (hn : 2 ≤ n) (hk : k ≤ n) :
    0 ≤ diffProb n k ∧ diffProb n k ≤ 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
  have hn_ge : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  refine ⟨by rw [diffProb_def]; positivity, ?_⟩
  rw [diffProb_def, div_le_one (mul_pos hn_pos hn1_pos), Nat.cast_sub hk,
    Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  nlinarith [sq_nonneg (2 * (k : ℝ) - (n : ℝ))]

/-- Across the algorithm's weight window `k ∈ weightWindow n p`, whenever `p ≤ 1 / 2` and
`16 ≤ n * p`, we have `(1 / 2) * p ≤ diffProb n k` and `k < n`. -/
theorem diffProb_ge_half_mul_p {n k : ℕ} {p : ℝ}
    (hp : p ≤ 1 / 2) (hnp : 16 ≤ (n : ℝ) * p) (hk : k ∈ weightWindow n p) :
    (1 / 2 : ℝ) * p ≤ diffProb n k ∧ k < n := by
  have hp_pos : 0 < p := by
    by_contra h
    push Not at h
    linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) n) h]
  have hn2 : 2 ≤ n := by exact_mod_cast (show (2 : ℝ) ≤ (n : ℝ) by nlinarith)
  have hsqrt_le : Real.sqrt ((n : ℝ) * p) ≤ ((n : ℝ) * p) / 4 :=
    (four_le_sqrt_and_sqrt_le_div_four hnp).2
  rw [mem_weightWindow_iff] at hk
  have hfl_gt : (n : ℝ) * p - 1 < (⌊(n : ℝ) * p⌋₊ : ℝ) := by
    linarith [Nat.lt_floor_add_one ((n : ℝ) * p)]
  have hfl_le : (⌊(n : ℝ) * p⌋₊ : ℝ) ≤ (n : ℝ) * p := Nat.floor_le (by linarith)
  have hsq_le : (⌊Real.sqrt ((n : ℝ) * p)⌋₊ : ℝ) ≤ Real.sqrt ((n : ℝ) * p) :=
    Nat.floor_le (Real.sqrt_nonneg _)
  have hk_ge : (15 / 16 : ℝ) * ((n : ℝ) * p) ≤ (k : ℝ) := by
    have : (⌊(n : ℝ) * p⌋₊ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
    linarith
  have hk_le : (k : ℝ) ≤ (5 / 8 : ℝ) * (n : ℝ) := by
    have : (k : ℝ) ≤ (⌊(n : ℝ) * p⌋₊ : ℝ) + (⌊Real.sqrt ((n : ℝ) * p)⌋₊ : ℝ) := by
      exact_mod_cast hk.2
    nlinarith
  have hkn : k < n := Nat.cast_lt (α := ℝ).mp (by nlinarith)
  have hnk_ge : (3 / 8 : ℝ) * (n : ℝ) ≤ ((n - k : ℕ) : ℝ) := by
    rw [Nat.cast_sub hkn.le]
    linarith
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
  have hn1_le : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    linarith
  exact ⟨by rw [diffProb_def, le_div_iff₀ (mul_pos (by nlinarith) hn1_pos)]; nlinarith, hkn⟩

end SingleColumnCounts

/-! ### Bucketwise collision tuples and binomial mixture bound -/

section BucketCollision

/-- All assignments of weight-`k` columns to bucket `B`. -/
def colsOnB {n : ℕ} (B : Finset (Fin n)) (k : ℕ) : Finset (↥B → Fin n → Fin 2) :=
  Fintype.piFinset fun _ ↦ colOfWeight n k

/-- Definitional unfolding of `colsOnB`. -/
lemma colsOnB_def {n : ℕ} (B : Finset (Fin n)) (k : ℕ) :
    colsOnB B k = Fintype.piFinset fun _ ↦ colOfWeight n k := by rfl

/-- Weight-`k` column assignments to `B` on which rows `r₁` and `r₂` have equal sub-weights. -/
def collOnB {n : ℕ} (B : Finset (Fin n)) (k : ℕ) (r₁ r₂ : Fin n) :
    Finset (↥B → Fin n → Fin 2) :=
  (colsOnB B k).filter fun f ↦ ∑ c : ↥B, (f c r₁).val = ∑ c : ↥B, (f c r₂).val

/-- Definitional unfolding of `collOnB`. -/
lemma collOnB_def {n : ℕ} (B : Finset (Fin n)) (k : ℕ) (r₁ r₂ : Fin n) :
    collOnB B k r₁ r₂ =
      (colsOnB B k).filter fun f ↦ ∑ c : ↥B, (f c r₁).val = ∑ c : ↥B, (f c r₂).val := by rfl

/-- Total number of weight-`k` column assignments on bucket `B`: `(n.choose k) ^ B.card`. -/
theorem card_colsOnB {n : ℕ} (B : Finset (Fin n)) (k : ℕ) :
    (colsOnB B k).card = n.choose k ^ B.card := by
  simp [colsOnB, Fintype.card_piFinset, card_colOfWeight]

private lemma sum_val_eq_iff_card_filter {n : ℕ} (B : Finset (Fin n))
    (f : ↥B → Fin n → Fin 2) (r₁ r₂ : Fin n) :
    (∑ c : ↥B, (f c r₁).val = ∑ c : ↥B, (f c r₂).val) ↔
      (Finset.univ.filter fun c : ↥B ↦ f c r₁ = 0 ∧ f c r₂ = 1).card =
        (Finset.univ.filter fun c : ↥B ↦ f c r₁ = 1 ∧ f c r₂ = 0).card := by
  have hsum :
      (∑ c : ↥B, ((f c r₂).val : ℤ)) - (∑ c : ↥B, ((f c r₁).val : ℤ)) =
        (((Finset.univ.filter fun c : ↥B ↦ f c r₁ = 0 ∧ f c r₂ = 1).card : ℕ) : ℤ) -
          (((Finset.univ.filter fun c : ↥B ↦ f c r₁ = 1 ∧ f c r₂ = 0).card : ℕ) : ℤ) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_boole, ← Finset.sum_boole, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rcases fin2_eq_zero_or_one (f c r₁) with h1 | h1 <;>
      rcases fin2_eq_zero_or_one (f c r₂) with h2 | h2 <;> simp [h1, h2]
  have hcast : (∑ c : ↥B, (f c r₁).val = ∑ c : ↥B, (f c r₂).val) ↔
      (∑ c : ↥B, ((f c r₂).val : ℤ)) - (∑ c : ↥B, ((f c r₁).val : ℤ)) = 0 := by
    rw [sub_eq_zero, ← Nat.cast_sum, ← Nat.cast_sum, Nat.cast_inj, eq_comm]
  rw [hcast, hsum, sub_eq_zero, Nat.cast_inj]

/-- Exact trinomial-sum formula for `(collOnB B k r₁ r₂).card`. -/
theorem card_collOnB_eq {n k : ℕ} (B : Finset (Fin n)) (r₁ r₂ : Fin n) :
    (collOnB B k r₁ r₂).card =
      ∑ i ∈ Finset.Iic (B.card / 2),
        B.card.choose (2 * i) * (2 * i).choose i *
          (col01 n k r₁ r₂).card ^ (2 * i) * (colEq n k r₁ r₂).card ^ (B.card - 2 * i) := by
  let s01 (f : ↥B → Fin n → Fin 2) := Finset.univ.filter fun c : ↥B ↦ f c r₁ = 0 ∧ f c r₂ = 1
  let s10 (f : ↥B → Fin n → Fin 2) := Finset.univ.filter fun c : ↥B ↦ f c r₁ = 1 ∧ f c r₂ = 0
  let cell (S A : Finset ↥B) : Finset (↥B → Fin n → Fin 2) :=
    Fintype.piFinset fun c : ↥B ↦
      if c ∈ A then col01 n k r₁ r₂ else if c ∈ S then col10 n k r₁ r₂ else colEq n k r₁ r₂
  let T : Finset (Σ _i : ℕ, Σ _S : Finset ↥B, Finset ↥B) :=
    (Finset.Iic (B.card / 2)).sigma fun i ↦
      ((Finset.univ : Finset ↥B).powersetCard (2 * i)).sigma fun S ↦ S.powersetCard i
  let proj : (↥B → Fin n → Fin 2) → (Σ _i : ℕ, Σ _S : Finset ↥B, Finset ↥B) :=
    fun f ↦ ⟨(s01 f).card, ⟨s01 f ∪ s10 f, s01 f⟩⟩
  have hmaps : Set.MapsTo proj ↑(collOnB B k r₁ r₂) ↑T := fun f hf ↦ by
    simp only [Finset.mem_coe, collOnB, Finset.mem_filter, sum_val_eq_iff_card_filter] at hf
    have heq : (s01 f).card = (s10 f).card := hf.2
    have hd : Disjoint (s01 f) (s10 f) := Finset.disjoint_left.mpr fun c h1 h2 ↦ by
      simp only [s01, s10, Finset.mem_filter] at h1 h2
      rw [h1.2.1] at h2
      exact absurd h2.2.1 (by decide)
    have hSc : (s01 f ∪ s10 f).card = 2 * (s01 f).card := by
      rw [Finset.card_union_of_disjoint hd, ← heq]
      omega
    have hSle : (s01 f ∪ s10 f).card ≤ B.card := by
      simpa [Fintype.card_coe] using Finset.card_le_univ (s01 f ∪ s10 f)
    simp only [Finset.mem_coe, T, proj, Finset.mem_sigma, Finset.mem_Iic, Finset.mem_powersetCard,
      Finset.subset_univ, true_and]
    exact ⟨by omega, hSc, Finset.subset_union_left, trivial⟩
  have hfiber : ∀ i S A, S.card = 2 * i → A ⊆ S → A.card = i →
      ((collOnB B k r₁ r₂).filter fun f ↦ proj f = ⟨i, ⟨S, A⟩⟩) = cell S A := by
    intro i S A hSc hAS hAc
    ext f
    simp only [Finset.mem_filter, collOnB, colsOnB, sum_val_eq_iff_card_filter, cell,
      Fintype.mem_piFinset, proj, Sigma.mk.inj_iff, heq_eq_eq]
    constructor
    · rintro ⟨⟨hf, _⟩, _, hS, hA⟩ c
      by_cases hcA : c ∈ A
      · have hc01 : c ∈ s01 f := hA ▸ hcA
        simp only [hcA, ↓reduceIte, col01, Finset.mem_filter]
        exact ⟨hf c, (Finset.mem_filter.mp hc01).2⟩
      · by_cases hcS : c ∈ S
        · have hc10 : c ∈ s10 f :=
            (Finset.mem_union.mp (hS ▸ hcS)).resolve_left fun h ↦ hcA (hA ▸ h)
          simp only [hcA, ↓reduceIte, hcS, col10, Finset.mem_filter]
          exact ⟨hf c, (Finset.mem_filter.mp hc10).2⟩
        · simp only [hcA, ↓reduceIte, hcS, colEq, Finset.mem_filter]
          refine ⟨hf c, ?_⟩
          rcases fin2_eq_zero_or_one (f c r₁) with h1 | h1 <;>
            rcases fin2_eq_zero_or_one (f c r₂) with h2 | h2
          · rw [h1, h2]
          · exact absurd (hA ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩) hcA
          · exact absurd
              (hS ▸ Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩))
              hcS
          · rw [h1, h2]
    · intro hf
      have hs01 : s01 f = A := by
        ext c
        have hfc := hf c
        simp only [s01, Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs at hfc with hcA hcS
        · simp only [col01, Finset.mem_filter] at hfc
          exact ⟨fun _ ↦ hcA, fun _ ↦ hfc.2⟩
        · simp only [col10, Finset.mem_filter] at hfc
          exact ⟨fun h ↦ by rw [hfc.2.1] at h; exact absurd h.1 (by decide), fun h ↦ absurd h hcA⟩
        · simp only [colEq, Finset.mem_filter] at hfc
          exact ⟨fun h ↦ by rw [h.1, h.2] at hfc; exact absurd hfc.2 (by decide),
            fun h ↦ absurd h hcA⟩
      have hs10 : s10 f = S \ A := by
        ext c
        have hfc := hf c
        simp only [s10, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
        split_ifs at hfc with hcA hcS
        · simp only [col01, Finset.mem_filter] at hfc
          exact ⟨fun h ↦ by rw [hfc.2.1] at h; exact absurd h.1 (by decide), fun h ↦ absurd hcA h.2⟩
        · simp only [col10, Finset.mem_filter] at hfc
          exact ⟨fun _ ↦ ⟨hcS, hcA⟩, fun _ ↦ hfc.2⟩
        · simp only [colEq, Finset.mem_filter] at hfc
          exact ⟨fun h ↦ by rw [h.1, h.2] at hfc; exact absurd hfc.2 (by decide),
            fun h ↦ absurd h.1 hcS⟩
      refine ⟨⟨fun c ↦ ?_, ?_⟩, by rw [hs01, hAc], ?_, hs01⟩
      · have hfc := hf c
        split_ifs at hfc <;> exact (Finset.mem_filter.mp hfc).1
      · change (s01 f).card = (s10 f).card
        rw [hs01, hs10, Finset.card_sdiff, Finset.inter_eq_left.mpr hAS, hSc, hAc]
        omega
      · rw [hs01, hs10, Finset.union_sdiff_of_subset hAS]
  have hcell_card : ∀ {S A : Finset ↥B}, A ⊆ S →
      (cell S A).card =
        (col01 n k r₁ r₂).card ^ S.card * (colEq n k r₁ r₂).card ^ (B.card - S.card) := by
    intro S A hAS
    simp only [cell, Fintype.card_piFinset]
    have hcongr : ∀ c : ↥B,
        (if c ∈ A then col01 n k r₁ r₂ else if c ∈ S then col10 n k r₁ r₂ else colEq n k r₁ r₂).card
          = if c ∈ S then (col01 n k r₁ r₂).card else (colEq n k r₁ r₂).card := fun c ↦ by
      by_cases hcA : c ∈ A
      · simp [hcA, hAS hcA]
      · by_cases hcS : c ∈ S <;> simp [hcA, hcS, card_col10_eq_card_col01]
    rw [Finset.prod_congr rfl fun c _ ↦ hcongr c, Finset.prod_ite, Finset.prod_const,
      Finset.prod_const]
    have h1 : (Finset.univ.filter fun c : ↥B ↦ c ∈ S).card = S.card := by
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    have h2 : (Finset.univ.filter fun c : ↥B ↦ c ∉ S).card = B.card - S.card := by
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ↥B)) (· ∈ S)
      rw [h1, Finset.card_univ, Fintype.card_coe] at htot
      omega
    rw [h1, h2]
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  dsimp only [T]
  rw [Finset.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_sigma]
  trans ∑ S ∈ (Finset.univ : Finset ↥B).powersetCard (2 * i),
      (2 * i).choose i *
        ((col01 n k r₁ r₂).card ^ (2 * i) * (colEq n k r₁ r₂).card ^ (B.card - 2 * i))
  · refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hSc : S.card = 2 * i := (Finset.mem_powersetCard.mp hS).2
    trans ∑ _A ∈ S.powersetCard i,
        (col01 n k r₁ r₂).card ^ (2 * i) * (colEq n k r₁ r₂).card ^ (B.card - 2 * i)
    · refine Finset.sum_congr rfl fun A hA ↦ ?_
      have ⟨hAS, hAc⟩ := Finset.mem_powersetCard.mp hA
      rw [hfiber i S A hSc hAS hAc, hcell_card hAS, hSc]
    · rw [Finset.sum_const, Finset.card_powersetCard, hSc, smul_eq_mul]
  · rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_coe,
      smul_eq_mul]
    ring

/-- Exact binomial-central-binomial mixture formula for the conditional collision probability
`P(t_{1,k} = t_{2,k} | |𝒫_k| = m)` on bucket `B` (`|B| = m`). -/
theorem card_collOnB_div_eq_sum_binomialPMF {n k : ℕ} (B : Finset (Fin n))
    {r₁ r₂ : Fin n} (hne : r₁ ≠ r₂) (hn : 2 ≤ n) (hk : k ≤ n) :
    ((collOnB B k r₁ r₂).card : ℝ) / ((n.choose k : ℝ) ^ B.card) =
      ∑ i ∈ Finset.Iic (B.card / 2),
        binomialPMF B.card (diffProb n k) (2 * i) *
          (((2 * i).choose i : ℝ) * (2 : ℝ)⁻¹ ^ (2 * i)) := by
  have hch_pos : (0 : ℝ) < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
  have ha_div : ((col01 n k r₁ r₂).card : ℝ) / (n.choose k : ℝ) = diffProb n k * (2 : ℝ)⁻¹ := by
    rw [card_col01_div_choose_eq hne hn hk, diffProb_def]
    ring
  have hb_div : ((colEq n k r₁ r₂).card : ℝ) / (n.choose k : ℝ) = 1 - diffProb n k := by
    have hnat : ((colEq n k r₁ r₂).card : ℝ) + 2 * ((col01 n k r₁ r₂).card : ℝ) =
        (n.choose k : ℝ) := by exact_mod_cast card_colEq_add_two_mul_col01 n k r₁ r₂
    have hmul : ((col01 n k r₁ r₂).card : ℝ) = diffProb n k * (2 : ℝ)⁻¹ * (n.choose k : ℝ) := by
      rw [← ha_div]; field_simp [hch_pos.ne']
    field_simp [hch_pos.ne']
    linarith
  rw [card_collOnB_eq, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi2 : 2 * i ≤ B.card := by rw [Finset.mem_Iic] at hi; omega
  have hpow : (n.choose k : ℝ) ^ B.card =
      (n.choose k : ℝ) ^ (2 * i) * (n.choose k : ℝ) ^ (B.card - 2 * i) := by
    rw [← pow_add, Nat.add_sub_of_le hi2]
  push_cast
  rw [hpow, binomialPMF_def]
  have h1 : ((col01 n k r₁ r₂).card : ℝ) ^ (2 * i) / (n.choose k : ℝ) ^ (2 * i) =
      diffProb n k ^ (2 * i) * (2 : ℝ)⁻¹ ^ (2 * i) := by rw [← div_pow, ha_div, mul_pow]
  have h2 : ((colEq n k r₁ r₂).card : ℝ) ^ (B.card - 2 * i) / (n.choose k : ℝ) ^ (B.card - 2 * i) =
      (1 - diffProb n k) ^ (B.card - 2 * i) := by rw [← div_pow, hb_div]
  rw [show (B.card.choose (2 * i) : ℝ) * ((2 * i).choose i : ℝ) *
      ((col01 n k r₁ r₂).card : ℝ) ^ (2 * i) * ((colEq n k r₁ r₂).card : ℝ) ^ (B.card - 2 * i) /
      ((n.choose k : ℝ) ^ (2 * i) * (n.choose k : ℝ) ^ (B.card - 2 * i)) =
      (B.card.choose (2 * i) : ℝ) * ((2 * i).choose i : ℝ) *
      (((col01 n k r₁ r₂).card : ℝ) ^ (2 * i) / (n.choose k : ℝ) ^ (2 * i)) *
      (((colEq n k r₁ r₂).card : ℝ) ^ (B.card - 2 * i) /
        (n.choose k : ℝ) ^ (B.card - 2 * i)) by ring, h1, h2]
  ring

/-- Non-asymptotic single-bucket collision probability upper bound:
`((collOnB B k r₁ r₂).card : ℝ) / ((n.choose k : ℝ) ^ B.card) ≤ 3 / √(B.card * diffProb n k)`
whenever `r₁ ≠ r₂`, `2 ≤ n`, `k ≤ n`, and `16 ≤ B.card * diffProb n k`. -/
theorem card_collOnB_div_le {n k : ℕ} (B : Finset (Fin n))
    {r₁ r₂ : Fin n} (hne : r₁ ≠ r₂) (hn : 2 ≤ n) (hk : k ≤ n)
    (hmp : 16 ≤ (B.card : ℝ) * diffProb n k) :
    ((collOnB B k r₁ r₂).card : ℝ) / ((n.choose k : ℝ) ^ B.card) ≤
      3 / Real.sqrt ((B.card : ℝ) * diffProb n k) := by
  have ⟨hp0, hp1⟩ := diffProb_bounds hn hk
  rw [card_collOnB_div_eq_sum_binomialPMF B hne hn hk]
  have h1 :
      ∑ i ∈ Finset.Iic (B.card / 2), binomialPMF B.card (diffProb n k) (2 * i) *
          (((2 * i).choose i : ℝ) * (2 : ℝ)⁻¹ ^ (2 * i)) ≤
        ∑ i ∈ Finset.Iic (B.card / 2),
          binomialPMF B.card (diffProb n k) (2 * i) / Real.sqrt (max ((2 * i : ℕ) : ℝ) 1) :=
    Finset.sum_le_sum fun i _ ↦ by
      rw [div_eq_mul_one_div, Nat.cast_mul, Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_left (centralBinom_mul_inv_pow_le i) (binomialPMF_nonneg hp0 hp1)
  have h2 :
      ∑ i ∈ Finset.Iic (B.card / 2),
          binomialPMF B.card (diffProb n k) (2 * i) / Real.sqrt (max ((2 * i : ℕ) : ℝ) 1) ≤
        ∑ j ∈ Finset.Iic B.card,
          binomialPMF B.card (diffProb n k) j / Real.sqrt (max (j : ℝ) 1) := by
    rw [← Finset.sum_image (f := fun j ↦
        binomialPMF B.card (diffProb n k) j / Real.sqrt (max (j : ℝ) 1))
        (fun a _ b _ h ↦ by omega)]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) fun j _ _ ↦
      div_nonneg (binomialPMF_nonneg hp0 hp1) (Real.sqrt_nonneg _)
    rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
    rw [Finset.mem_Iic] at hi ⊢
    omega
  exact (h1.trans h2).trans (sum_binomialPMF_div_sqrt_max_one_le hp0 hp1 hmp)

end BucketCollision

end Papers.arxiv_2310_16715
