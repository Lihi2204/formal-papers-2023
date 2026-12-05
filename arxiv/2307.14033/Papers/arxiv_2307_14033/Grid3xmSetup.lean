module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Jaka Hedžet and Michael A. Henning, "$3$-Neighbor bootstrap percolation on grids",
   arXiv:2307.14033v1 (2023-07-26), https://arxiv.org/abs/2307.14033. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2307_14033.Prelim

/-!
# $3$-Neighbor Bootstrap Percolation in $3 \times m$ Grids: Setup and Canonical Set

Defines alternating column parity subsets, extremal minimum $3$-percolating sets, and the
canonical construction `targetSet3` in $P_3 \mathbin{\square} P_m$ (`arXiv:2307.14033v1`,
Section 3.1 `\label{S:3xm}`).

## Main declarations

- `Papers.arxiv_2307_14033.aOdd3`, `Papers.arxiv_2307_14033.bEven3`,
  `Papers.arxiv_2307_14033.cOdd3`: alternating column parity subsets.
- `Papers.arxiv_2307_14033.IsOptimalMinSet3`,
  `Papers.arxiv_2307_14033.exists_isOptimalMinSet3`: extremal minimum $3$-percolating sets.
- `Papers.arxiv_2307_14033.targetSet3`, `Papers.arxiv_2307_14033.card_targetSet3`,
  `Papers.arxiv_2307_14033.isPercolatingSet_targetSet3`: canonical $3$-percolating set.

## Source correspondence

- `main.tex` (`arXiv:2307.14033v1`, 2023-07-26):
  Section 3.1 setup.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_14033

open SimpleGraph Combinatorics.Grid PaperLib.SimpleGraph PaperLib.Combinatorics.Grid

/-! ### 1. Parity Subsets, Extremal Minimum Sets, and Canonical Solution -/

section Grid3xmSetup

/-- Alternating top-row vertices $A_{\mathrm{odd}}$ (`1`-based odd columns, i.e., even `j.val`)
in `Fin 3 × Fin m`. -/
def aOdd3 (m : ℕ) : Finset (Fin 3 × Fin m) :=
  Finset.univ.filter fun v ↦ v.1 = 0 ∧ v.2.val % 2 = 0

/-- Alternating middle-row vertices $B_{\mathrm{even}}$ (`1`-based even columns, i.e., odd
`j.val`) in `Fin 3 × Fin m`. -/
def bEven3 (m : ℕ) : Finset (Fin 3 × Fin m) :=
  Finset.univ.filter fun v ↦ v.1 = 1 ∧ v.2.val % 2 = 1

/-- Alternating bottom-row vertices $C_{\mathrm{odd}}$ (`1`-based odd columns, i.e., even `j.val`)
in `Fin 3 × Fin m`. -/
def cOdd3 (m : ℕ) : Finset (Fin 3 × Fin m) :=
  Finset.univ.filter fun v ↦ v.1 = 2 ∧ v.2.val % 2 = 0

lemma aOdd3_def (m : ℕ) :
    aOdd3 m = Finset.univ.filter fun v ↦ v.1 = 0 ∧ v.2.val % 2 = 0 := rfl

lemma bEven3_def (m : ℕ) :
    bEven3 m = Finset.univ.filter fun v ↦ v.1 = 1 ∧ v.2.val % 2 = 1 := rfl

lemma cOdd3_def (m : ℕ) :
    cOdd3 m = Finset.univ.filter fun v ↦ v.1 = 2 ∧ v.2.val % 2 = 0 := rfl

@[simp, grind =]
lemma mem_aOdd3 {m : ℕ} {v : Fin 3 × Fin m} :
    v ∈ aOdd3 m ↔ v.1 = 0 ∧ v.2.val % 2 = 0 := by
  simp [aOdd3_def]

@[simp, grind =]
lemma mem_bEven3 {m : ℕ} {v : Fin 3 × Fin m} :
    v ∈ bEven3 m ↔ v.1 = 1 ∧ v.2.val % 2 = 1 := by
  simp [bEven3_def]

@[simp, grind =]
lemma mem_cOdd3 {m : ℕ} {v : Fin 3 × Fin m} :
    v ∈ cOdd3 m ↔ v.1 = 2 ∧ v.2.val % 2 = 0 := by
  simp [cOdd3_def]

/-- A minimum $3$-percolating finset `S` of `pathGraph 3 □ pathGraph m` that satisfies
`NoThreeConsecNonCornerBoundary`, maximizes `(S ∩ bEven3 m).card` among all such sets, and subject
to that maximizes `(S ∩ (aOdd3 m ∪ cOdd3 m)).card`. -/
def IsOptimalMinSet3 {m : ℕ} (S : Finset (Fin 3 × Fin m)) : Prop :=
  IsMinPercolatingSet (pathGraph 3 □ pathGraph m) 3 (S : Set (Fin 3 × Fin m)) ∧
    NoThreeConsecNonCornerBoundary (S : Set (Fin 3 × Fin m)) ∧
    (∀ T : Finset (Fin 3 × Fin m),
      IsMinPercolatingSet (pathGraph 3 □ pathGraph m) 3 (T : Set (Fin 3 × Fin m)) →
      NoThreeConsecNonCornerBoundary (T : Set (Fin 3 × Fin m)) →
      (T ∩ bEven3 m).card ≤ (S ∩ bEven3 m).card) ∧
    (∀ T : Finset (Fin 3 × Fin m),
      IsMinPercolatingSet (pathGraph 3 □ pathGraph m) 3 (T : Set (Fin 3 × Fin m)) →
      NoThreeConsecNonCornerBoundary (T : Set (Fin 3 × Fin m)) →
      (T ∩ bEven3 m).card = (S ∩ bEven3 m).card →
      (T ∩ (aOdd3 m ∪ cOdd3 m)).card ≤ (S ∩ (aOdd3 m ∪ cOdd3 m)).card)

lemma isOptimalMinSet3_def {m : ℕ} (S : Finset (Fin 3 × Fin m)) :
    IsOptimalMinSet3 S =
      (IsMinPercolatingSet (pathGraph 3 □ pathGraph m) 3 (S : Set (Fin 3 × Fin m)) ∧
        NoThreeConsecNonCornerBoundary (S : Set (Fin 3 × Fin m)) ∧
        (∀ T : Finset (Fin 3 × Fin m),
          IsMinPercolatingSet (pathGraph 3 □ pathGraph m) 3 (T : Set (Fin 3 × Fin m)) →
          NoThreeConsecNonCornerBoundary (T : Set (Fin 3 × Fin m)) →
          (T ∩ bEven3 m).card ≤ (S ∩ bEven3 m).card) ∧
        (∀ T : Finset (Fin 3 × Fin m),
          IsMinPercolatingSet (pathGraph 3 □ pathGraph m) 3 (T : Set (Fin 3 × Fin m)) →
          NoThreeConsecNonCornerBoundary (T : Set (Fin 3 × Fin m)) →
          (T ∩ bEven3 m).card = (S ∩ bEven3 m).card →
          (T ∩ (aOdd3 m ∪ cOdd3 m)).card ≤ (S ∩ (aOdd3 m ∪ cOdd3 m)).card)) := rfl

/-- Existence of an extremal minimum $3$-percolating set satisfying `IsOptimalMinSet3` whenever
`3 ≤ m`. -/
theorem exists_isOptimalMinSet3 {m : ℕ} (hm : 3 ≤ m) :
    ∃ S : Finset (Fin 3 × Fin m), IsOptimalMinSet3 S := by
  classical
  let cands1 : Finset (Finset (Fin 3 × Fin m)) :=
    Finset.univ.filter fun T ↦
      IsMinPercolatingSet (pathGraph 3 □ pathGraph m) 3 (T : Set (Fin 3 × Fin m)) ∧
        NoThreeConsecNonCornerBoundary (T : Set (Fin 3 × Fin m))
  obtain ⟨S₀, hS₀min, hS₀no⟩ := exists_min_three_grid_no_consec_nonCorner (by decide : 3 ≤ 3) hm
  have hne1 : cands1.Nonempty := ⟨S₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS₀min, hS₀no⟩⟩
  obtain ⟨S₁, hS₁mem, hS₁max⟩ :=
    Finset.exists_max_image cands1 (fun T ↦ (T ∩ bEven3 m).card) hne1
  let cands2 : Finset (Finset (Fin 3 × Fin m)) :=
    cands1.filter fun T ↦ (T ∩ bEven3 m).card = (S₁ ∩ bEven3 m).card
  have hne2 : cands2.Nonempty := ⟨S₁, Finset.mem_filter.mpr ⟨hS₁mem, rfl⟩⟩
  obtain ⟨S, hSmem, hSmax⟩ :=
    Finset.exists_max_image cands2 (fun T ↦ (T ∩ (aOdd3 m ∪ cOdd3 m)).card) hne2
  have hS1 := (Finset.mem_filter.mp hSmem).1
  have hSbEq := (Finset.mem_filter.mp hSmem).2
  have hSbase := (Finset.mem_filter.mp hS1).2
  refine ⟨S, hSbase.1, hSbase.2, ?_, ?_⟩
  · intro T hTmin hTno
    have hTm : T ∈ cands1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTmin, hTno⟩
    simpa [hSbEq] using hS₁max T hTm
  · intro T hTmin hTno hTeq
    have hTm : T ∈ cands2 :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTmin, hTno⟩, hTeq.trans hSbEq⟩
    exact hSmax T hTm

/-- Canonical extremal $3$-percolating finset on `Fin 3 × Fin m`:
for odd `m`, `A_odd ∪ B_even ∪ C_odd`; for even `m`, `(A_odd ∪ {a_m}) ∪ (B_even \ {b_m}) ∪
(C_odd ∪ {c_m})`. -/
def targetSet3 (m : ℕ) : Finset (Fin 3 × Fin m) :=
  Finset.univ.filter fun v ↦
    if v.2.val + 1 = m then v.1 = 0 ∨ v.1 = 2
    else if v.2.val % 2 = 0 then v.1 = 0 ∨ v.1 = 2
    else v.1 = 1

lemma targetSet3_def (m : ℕ) :
    targetSet3 m = Finset.univ.filter fun v ↦
      if v.2.val + 1 = m then v.1 = 0 ∨ v.1 = 2
      else if v.2.val % 2 = 0 then v.1 = 0 ∨ v.1 = 2
      else v.1 = 1 := rfl

@[simp, grind =]
lemma mem_targetSet3_iff {m : ℕ} {v : Fin 3 × Fin m} :
    v ∈ targetSet3 m ↔
      (if v.2.val + 1 = m then v.1 = 0 ∨ v.1 = 2
      else if v.2.val % 2 = 0 then v.1 = 0 ∨ v.1 = 2
      else v.1 = 1) := by
  simp [targetSet3_def]

private lemma card_targetSet3_col {m : ℕ} {j : ℕ} (hj : j < m) :
    gridColCard (targetSet3 m) j =
      if j + 1 = m ∨ j % 2 = 0 then 2 else 1 := by
  rw [gridColCard_lt _ hj]
  have hsub : targetSet3 m ∩ gridColFinset ⟨j, hj⟩ =
      if j + 1 = m ∨ j % 2 = 0 then {(0, ⟨j, hj⟩), (2, ⟨j, hj⟩)} else {(1, ⟨j, hj⟩)} := by
    ext ⟨r, c⟩
    rw [Finset.mem_inter, mem_targetSet3_iff, mem_gridColFinset]
    dsimp only
    by_cases hc : c = ⟨j, hj⟩
    · subst hc
      by_cases hlast : j + 1 = m <;> by_cases hev : j % 2 = 0 <;>
        simp only [hlast, hev, or_true, or_false, ↓reduceIte,
          Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, and_true]
    · by_cases hcond : j + 1 = m ∨ j % 2 = 0 <;> simp [hcond, hc, Prod.ext_iff]
  rw [hsub]
  split_ifs <;> simp [Prod.ext_iff]

/-- Exact cardinality of `Papers.arxiv_2307_14033.targetSet3 m` for `3 ≤ m`. -/
theorem card_targetSet3 {m : ℕ} (hm : 3 ≤ m) :
    (targetSet3 m).card = if Odd m then 3 * ((m + 1) / 2) - 1 else 3 * (m / 2) + 1 := by
  rw [card_eq_sum_Ico_gridColCard]
  have hcongr : ∑ j ∈ Finset.Ico 0 m, gridColCard (targetSet3 m) j =
      ∑ j ∈ Finset.Ico 0 (m - 1), (if j % 2 = 0 then 2 else 1) +
        gridColCard (targetSet3 m) (m - 1) := by
    have hsplit : Finset.Ico 0 m = Finset.Ico 0 (m - 1) ∪ {m - 1} := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]; omega
    rw [hsplit, Finset.sum_union (by simp), Finset.sum_singleton]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    rw [card_targetSet3_col (by omega)]
    have hnot : ¬ j + 1 = m := by omega
    simp [hnot]
  have hlastm : m - 1 + 1 = m := by omega
  rw [hcongr, card_targetSet3_col (by omega)]
  simp only [hlastm, true_or, ↓reduceIte]
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hnot : ¬ Odd (k + k) := by
      rw [Nat.not_odd_iff_even]; exact ⟨k, rfl⟩
    simp only [hnot, ↓reduceIte]
    have hm_sub : k + k - 1 = 2 * (k - 1) + 1 := by omega
    have hIco : Finset.Ico 0 (k + k - 1) = Finset.Ico 0 (0 + 2 * (k - 1)) ∪ {2 * (k - 1)} := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]; omega
    rw [hIco, Finset.sum_union (by simp), Finset.sum_singleton, sum_Ico_pair_blocks]
    have hterm : ∀ t ∈ Finset.range (k - 1),
        ((if (0 + 2 * t) % 2 = 0 then 2 else 1) +
          (if (0 + 2 * t + 1) % 2 = 0 then 2 else 1)) = 3 := fun t _ ↦ by
      have he : (0 + 2 * t) % 2 = 0 := by omega
      have ho : (0 + 2 * t + 1) % 2 ≠ 0 := by omega
      simp only [he, ↓reduceIte, ho]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul]
    have he2 : (2 * (k - 1)) % 2 = 0 := by omega
    simp only [he2, ↓reduceIte]
    omega
  · have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
    simp only [hodd, ↓reduceIte]
    have hm_sub : 2 * k + 1 - 1 = 0 + 2 * k := by omega
    rw [hm_sub, sum_Ico_pair_blocks]
    have hterm : ∀ t ∈ Finset.range k,
        ((if (0 + 2 * t) % 2 = 0 then 2 else 1) +
          (if (0 + 2 * t + 1) % 2 = 0 then 2 else 1)) = 3 := fun t _ ↦ by
      have he : (0 + 2 * t) % 2 = 0 := by omega
      have ho : (0 + 2 * t + 1) % 2 ≠ 0 := by omega
      simp only [he, ↓reduceIte, ho]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul]
    omega

/-- `Papers.arxiv_2307_14033.targetSet3 m` is a $3$-percolating set of `rectGridGraph 3 m` for
`3 ≤ m`. -/
theorem isPercolatingSet_targetSet3 {m : ℕ} (hm : 3 ≤ m) :
    IsPercolatingSet (rectGridGraph 3 m) 3 (targetSet3 m : Set (Fin 3 × Fin m)) := by
  rw [isPercolatingSet_iff]
  refine Set.eq_univ_iff_forall.mpr fun ⟨r, j⟩ ↦ ?_
  have hmem : ∀ v ∈ targetSet3 m,
      v ∈ percolationClosure (rectGridGraph 3 m) 3 (targetSet3 m : Set _) :=
    fun v hv ↦ subset_percolationClosure (rectGridGraph 3 m) 3 _ hv
  have hcol_even : ∀ c : ℕ, (hc : c < m) → c % 2 = 0 →
      ((0, ⟨c, hc⟩) ∈ percolationClosure (rectGridGraph 3 m) 3 (targetSet3 m : Set _) ∧
        (2, ⟨c, hc⟩) ∈ percolationClosure (rectGridGraph 3 m) 3 (targetSet3 m : Set _)) :=
    fun c hc hev ↦ ⟨hmem _ (by simp [hev]), hmem _ (by simp [hev])⟩
  have hcol_last :
      (0, ⟨m - 1, by omega⟩) ∈ percolationClosure (rectGridGraph 3 m) 3 (targetSet3 m : Set _) ∧
        (2, ⟨m - 1, by omega⟩) ∈ percolationClosure (rectGridGraph 3 m) 3 (targetSet3 m : Set _) :=
    ⟨hmem _ (by simp [show m - 1 + 1 = m by omega]),
      hmem _ (by simp [show m - 1 + 1 = m by omega])⟩
  have hmid_odd : ∀ c : ℕ, (hc : c + 1 < m) → c % 2 = 1 →
      (1, ⟨c, by omega⟩) ∈ percolationClosure (rectGridGraph 3 m) 3 (targetSet3 m : Set _) :=
    fun c hc _ ↦
      hmem _ (by simp [show ¬ c + 1 = m by omega, show ¬ c % 2 = 0 by omega])
  have htop_odd : ∀ c : ℕ, (hc : c < m) → c % 2 = 1 →
      (0, ⟨c, hc⟩) ∈ percolationClosure (rectGridGraph 3 m) 3 (targetSet3 m : Set _) := by
    intro c hc hodd
    by_cases hlast : c + 1 = m
    · have hcm : (⟨c, hc⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hcm]; exact hcol_last.1
    · have hlt : c + 1 < m := by omega
      exact mem_percolationClosure_of_three_neighbors
        (w₁ := (0, ⟨c - 1, by omega⟩)) (w₂ := (0, ⟨c + 1, hlt⟩)) (w₃ := (1, ⟨c, hc⟩))
        (by intro h; have := congrArg (fun x ↦ x.2.val) h; simp at this)
        (by intro h; have := congrArg (fun x ↦ x.1.val) h; simp at this)
        (by intro h; have := congrArg (fun x ↦ x.1.val) h; simp at this)
        (rectGrid_adj_col 0 (Or.inr (by dsimp; omega)))
        (rectGrid_adj_col 0 (Or.inl rfl))
        (rectGrid_adj_row ⟨c, hc⟩ (Or.inl rfl))
        (hcol_even (c - 1) (by omega) (by omega)).1
        (hcol_even (c + 1) hlt (by omega)).1
        (hmid_odd c hlt hodd)
  have hbot_odd : ∀ c : ℕ, (hc : c < m) → c % 2 = 1 →
      (2, ⟨c, hc⟩) ∈ percolationClosure (rectGridGraph 3 m) 3 (targetSet3 m : Set _) := by
    intro c hc hodd
    by_cases hlast : c + 1 = m
    · have hcm : (⟨c, hc⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hcm]; exact hcol_last.2
    · have hlt : c + 1 < m := by omega
      exact mem_percolationClosure_of_three_neighbors
        (w₁ := (2, ⟨c - 1, by omega⟩)) (w₂ := (2, ⟨c + 1, hlt⟩)) (w₃ := (1, ⟨c, hc⟩))
        (by intro h; have := congrArg (fun x ↦ x.2.val) h; simp at this)
        (by intro h; have := congrArg (fun x ↦ x.1.val) h; simp at this)
        (by intro h; have := congrArg (fun x ↦ x.1.val) h; simp at this)
        (rectGrid_adj_col 2 (Or.inr (by dsimp; omega)))
        (rectGrid_adj_col 2 (Or.inl rfl))
        (rectGrid_adj_row ⟨c, hc⟩ (Or.inr rfl))
        (hcol_even (c - 1) (by omega) (by omega)).2
        (hcol_even (c + 1) hlt (by omega)).2
        (hmid_odd c hlt hodd)
  have hmid_even : ∀ c : ℕ, (hc : c < m) → c % 2 = 0 →
      (1, ⟨c, hc⟩) ∈ percolationClosure (rectGridGraph 3 m) 3 (targetSet3 m : Set _) := by
    intro c hc hev
    rcases Nat.eq_zero_or_pos c with rfl | hcpos
    · exact mem_percolationClosure_of_three_neighbors
        (w₁ := (0, ⟨0, hc⟩)) (w₂ := (2, ⟨0, hc⟩)) (w₃ := (1, ⟨1, by omega⟩))
        (by intro h; have := congrArg (fun x ↦ x.1.val) h; simp at this)
        (by intro h; have := congrArg (fun x ↦ x.1.val) h; simp at this)
        (by intro h; have := congrArg (fun x ↦ x.1.val) h; simp at this)
        (rectGrid_adj_row ⟨0, hc⟩ (Or.inr rfl))
        (rectGrid_adj_row ⟨0, hc⟩ (Or.inl rfl))
        (rectGrid_adj_col 1 (Or.inl rfl))
        (hcol_even 0 hc hev).1 (hcol_even 0 hc hev).2
        (hmid_odd 1 (by omega) rfl)
    · exact mem_percolationClosure_of_three_neighbors
        (w₁ := (0, ⟨c, hc⟩)) (w₂ := (2, ⟨c, hc⟩)) (w₃ := (1, ⟨c - 1, by omega⟩))
        (by intro h; have := congrArg (fun x ↦ x.1.val) h; simp at this)
        (by intro h; have := congrArg (fun x ↦ x.1.val) h; simp at this)
        (by intro h; have := congrArg (fun x ↦ x.1.val) h; simp at this)
        (rectGrid_adj_row ⟨c, hc⟩ (Or.inr rfl))
        (rectGrid_adj_row ⟨c, hc⟩ (Or.inl rfl))
        (rectGrid_adj_col 1 (Or.inr (by dsimp; omega)))
        (hcol_even c hc hev).1 (hcol_even c hc hev).2
        (hmid_odd (c - 1) (by omega) (by omega))
  have hmid_all : ∀ c : ℕ, (hc : c < m) →
      (1, ⟨c, hc⟩) ∈ percolationClosure (rectGridGraph 3 m) 3 (targetSet3 m : Set _) := by
    intro c hc
    by_cases hev : c % 2 = 0
    · exact hmid_even c hc hev
    · by_cases hlast : c + 1 = m
      · have hcm : (⟨c, hc⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hcm]
        exact mem_percolationClosure_of_three_neighbors
          (w₁ := (0, ⟨m - 1, by omega⟩)) (w₂ := (2, ⟨m - 1, by omega⟩))
          (w₃ := (1, ⟨m - 2, by omega⟩))
          (by intro h; have := congrArg (fun x ↦ x.1.val) h; simp at this)
          (by intro h; have := congrArg (fun x ↦ x.1.val) h; simp at this)
          (by intro h; have := congrArg (fun x ↦ x.1.val) h; simp at this)
          (rectGrid_adj_row ⟨m - 1, by omega⟩ (Or.inr rfl))
          (rectGrid_adj_row ⟨m - 1, by omega⟩ (Or.inl rfl))
          (rectGrid_adj_col 1 (Or.inr (by dsimp; omega)))
          hcol_last.1 hcol_last.2 (hmid_even (m - 2) (by omega) (by omega))
      · exact hmid_odd c (by omega) (by omega)
  fin_cases r
  · by_cases hev : j.val % 2 = 0
    · exact (hcol_even j.val j.isLt hev).1
    · exact htop_odd j.val j.isLt (by omega)
  · exact hmid_all j.val j.isLt
  · by_cases hev : j.val % 2 = 0
    · exact (hcol_even j.val j.isLt hev).2
    · exact hbot_odd j.val j.isLt (by omega)

end Grid3xmSetup

end Papers.arxiv_2307_14033
