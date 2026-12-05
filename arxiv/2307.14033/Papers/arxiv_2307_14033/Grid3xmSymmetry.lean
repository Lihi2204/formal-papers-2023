module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Jaka Hedžet and Michael A. Henning, "$3$-Neighbor bootstrap percolation on grids",
   arXiv:2307.14033v1 (2023-07-26), https://arxiv.org/abs/2307.14033. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2307_14033.Prelim
public import Papers.arxiv_2307_14033.Grid3xmSetup

/-!
# $3$-Neighbor Bootstrap Percolation in $3 \times m$ Grids: Structural Helpers

Symmetry, non-consecutiveness preservation, percolation swap, and triple-resolution lemmas
for extremal minimum $3$-percolating sets in $P_3 \mathbin{\square} P_m$.

## Main declarations

- `Papers.arxiv_2307_14033.isOptimalMinSet3_image_revRow`: row-reversal invariance.
- `Papers.arxiv_2307_14033.corners_mem_of_isMin`,
  `Papers.arxiv_2307_14033.b0_blast_notMem`,
  `Papers.arxiv_2307_14033.resolve_row_triple_in_swap`: swap & triple resolution helpers.

## Source correspondence

- `main.tex` (`arXiv:2307.14033v1`, 2023-07-26):
  Section 3.1 structural lemmas.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_14033

open SimpleGraph Combinatorics.Grid PaperLib.SimpleGraph PaperLib.Combinatorics.Grid

/-! ### 2. Structural Helpers, Reflection Symmetry, and Swap Lemmas -/

section Grid3xmSymmetry

lemma isMin_rectGrid {m : ℕ} {S : Finset (Fin 3 × Fin m)}
    (hS : IsMinPercolatingSet (pathGraph 3 □ pathGraph m) 3 (S : Set (Fin 3 × Fin m))) :
    IsMinPercolatingSet (rectGridGraph 3 m) 3 (S : Set (Fin 3 × Fin m)) := by
  rwa [rectGridGraph_eq_boxProd]

lemma isMin_boxProd {m : ℕ} {S : Finset (Fin 3 × Fin m)}
    (hS : IsMinPercolatingSet (rectGridGraph 3 m) 3 (S : Set (Fin 3 × Fin m))) :
    IsMinPercolatingSet (pathGraph 3 □ pathGraph m) 3 (S : Set (Fin 3 × Fin m)) := by
  rwa [← rectGridGraph_eq_boxProd]

private lemma card_image_revRow_inter_bEven3 {m : ℕ} (S : Finset (Fin 3 × Fin m)) :
    (S.image (rectGridRevRowIso 3 m) ∩ bEven3 m).card = (S ∩ bEven3 m).card := by
  have hsub : S.image (rectGridRevRowIso 3 m) ∩ bEven3 m =
      (S ∩ bEven3 m).image (rectGridRevRowIso 3 m) := by
    ext ⟨r, j⟩
    simp only [Finset.mem_inter, Finset.mem_image, mem_bEven3, rectGridRevRowIso_apply]
    constructor
    · rintro ⟨⟨⟨r', j'⟩, hmem, hprod⟩, hr1, hjodd⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hprod
      have hr' : r' = 1 := by fin_cases r' <;> simp_all
      exact ⟨(r', j'), ⟨hmem, hr', hjodd⟩, rfl⟩
    · rintro ⟨⟨r', j'⟩, ⟨hmem, hr', hjodd⟩, hprod⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hprod
      exact ⟨⟨(r', j'), hmem, rfl⟩, by fin_cases r' <;> simp_all, hjodd⟩
  rw [hsub, Finset.card_image_of_injective _ (rectGridRevRowIso 3 m).injective]

private lemma card_image_revRow_inter_aOdd_cOdd {m : ℕ} (S : Finset (Fin 3 × Fin m)) :
    (S.image (rectGridRevRowIso 3 m) ∩ (aOdd3 m ∪ cOdd3 m)).card =
      (S ∩ (aOdd3 m ∪ cOdd3 m)).card := by
  have hsub : S.image (rectGridRevRowIso 3 m) ∩ (aOdd3 m ∪ cOdd3 m) =
      (S ∩ (aOdd3 m ∪ cOdd3 m)).image (rectGridRevRowIso 3 m) := by
    ext ⟨r, j⟩
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_union, mem_aOdd3, mem_cOdd3,
      rectGridRevRowIso_apply]
    constructor
    · rintro ⟨⟨⟨r', j'⟩, hmem, hprod⟩, hrac⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hprod
      refine ⟨(r', j'), ⟨hmem, ?_⟩, rfl⟩
      fin_cases r' <;> simp_all
    · rintro ⟨⟨r', j'⟩, ⟨hmem, hrac⟩, hprod⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hprod
      refine ⟨⟨(r', j'), hmem, rfl⟩, ?_⟩
      fin_cases r' <;> simp_all
  rw [hsub, Finset.card_image_of_injective _ (rectGridRevRowIso 3 m).injective]

lemma isOptimalMinSet3_image_revRow {m : ℕ} {S : Finset (Fin 3 × Fin m)}
    (hS : IsOptimalMinSet3 S) :
    IsOptimalMinSet3 (S.image (rectGridRevRowIso 3 m)) := by
  classical
  rcases hS with ⟨hmin, hno, hmaxB, hmaxAC⟩
  have hmin' : IsMinPercolatingSet (pathGraph 3 □ pathGraph m) 3
      ((S.image (rectGridRevRowIso 3 m) : Finset (Fin 3 × Fin m)) : Set (Fin 3 × Fin m)) := by
    refine isMin_boxProd ?_
    rw [Finset.coe_image]
    exact (PaperLib.SimpleGraph.Iso.isMinPercolatingSet_image_iff
      (rectGridRevRowIso 3 m) 3 (S : Set _)).mpr
      (isMin_rectGrid hmin)
  have hno' : NoThreeConsecNonCornerBoundary
      ((S.image (rectGridRevRowIso 3 m) : Finset (Fin 3 × Fin m)) : Set (Fin 3 × Fin m)) := by
    rw [Finset.coe_image]
    exact noThreeConsecNonCornerBoundary_image_revRow hno
  refine ⟨hmin', hno', ?_, ?_⟩
  · intro T hTmin hTno
    rw [card_image_revRow_inter_bEven3]
    exact hmaxB T hTmin hTno
  · intro T hTmin hTno hTeq
    rw [card_image_revRow_inter_bEven3] at hTeq
    rw [card_image_revRow_inter_aOdd_cOdd]
    exact hmaxAC T hTmin hTno hTeq

lemma noThreeConsec_subset {m : ℕ} {S T : Finset (Fin 3 × Fin m)}
    (hST : S ⊆ T) (hT : NoThreeConsecNonCornerBoundary (T : Set (Fin 3 × Fin m))) :
    NoThreeConsecNonCornerBoundary (S : Set (Fin 3 × Fin m)) := by
  rw [noThreeConsecNonCornerBoundary_iff] at hT ⊢
  exact fun u v z huz hu hv hz huv hvz hdeg ⟨huS, hvS, hzS⟩ ↦
    hT u v z huz hu hv hz huv hvz hdeg ⟨hST huS, hST hvS, hST hzS⟩

lemma noThreeConsec_insert_mid {m : ℕ} {S : Finset (Fin 3 × Fin m)}
    (hS : NoThreeConsecNonCornerBoundary (S : Set (Fin 3 × Fin m))) {j : ℕ} (hj1 : 0 < j)
    (hj2 : j + 1 < m) :
    NoThreeConsecNonCornerBoundary
      ((insert ((1 : Fin 3), ⟨j, by omega⟩) S : Finset (Fin 3 × Fin m)) :
        Set (Fin 3 × Fin m)) := by
  rw [noThreeConsecNonCornerBoundary_iff] at hS ⊢
  intro u v z huz hu hv hz huv hvz hdeg ⟨huI, hvI, hzI⟩
  let p : Fin 3 × Fin m := (1, ⟨j, by omega⟩)
  have hnp : ¬ isGridBoundary p := by
    rw [isGridBoundary_iff]; dsimp [p]; omega
  simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at huI hvI hzI
  rcases huI with rfl | huS
  · exact hnp hu
  · rcases hvI with rfl | hvS
    · exact hnp hv
    · rcases hzI with rfl | hzS
      · exact hnp hz
      · exact hS u v z huz hu hv hz huv hvz hdeg ⟨huS, hvS, hzS⟩

lemma noThreeConsec_insert_row0_or_2 {m : ℕ} {S : Finset (Fin 3 × Fin m)}
    (hno : NoThreeConsecNonCornerBoundary (S : Set (Fin 3 × Fin m)))
    {r : Fin 3} (hr : r = 0 ∨ r = 2) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j + 1 < m)
    (hprev : (r, ⟨j - 1, by omega⟩) ∉ S)
    (hnext : ∀ hjm : j + 2 < m, ¬ ((r, ⟨j + 1, by omega⟩) ∈ S ∧ (r, ⟨j + 2, hjm⟩) ∈ S)) :
    NoThreeConsecNonCornerBoundary
      ((insert (r, ⟨j, by omega⟩) S : Finset (Fin 3 × Fin m)) : Set (Fin 3 × Fin m)) := by
  let p : Fin 3 × Fin m := (r, ⟨j, by omega⟩)
  have hnb_adj : ∀ {w : Fin 3 × Fin m}, (rectGridGraph 3 m).Adj p w → isGridBoundary w →
      w = (r, ⟨j - 1, by omega⟩) ∨ w = (r, ⟨j + 1, by omega⟩) := by
    intro w hadj hwb
    rw [rectGridGraph_adj_iff] at hadj
    rcases hadj with ⟨hw1, hw2⟩ | ⟨hw2, hw1⟩
    · rcases hw2 with hw2 | hw2
      · exact Or.inr (Prod.ext hw1.symm (Fin.ext (by dsimp [p] at hw2 ⊢; omega)))
      · exact Or.inl (Prod.ext hw1.symm (Fin.ext (by dsimp [p] at hw2 ⊢; omega)))
    · exfalso
      have hw1val : w.1.val = 1 := by dsimp [p] at hw1; rcases hr with rfl | rfl <;> omega
      have hw2val : w.2.val = j := (congrArg Fin.val hw2).symm
      have hnotb : ¬ isGridBoundary w := by rw [isGridBoundary_iff]; omega
      exact hnotb hwb
  have hcase_end : ∀ {v z : Fin 3 × Fin m}, p ≠ z → isGridBoundary v → isGridBoundary z →
      (rectGridGraph 3 m).Adj p v → (rectGridGraph 3 m).Adj v z →
      (rectGridGraph 3 m).degree v = 3 → v ∈ insert p S → z ∈ insert p S → False := by
    intro v z hpz hbv hbz hapv havz hdeg hvI hzI
    have hvS : v ∈ S := by
      rcases Finset.mem_insert.mp hvI with hvp | hvS
      · exact ((rectGridGraph 3 m).ne_of_adj hapv hvp.symm).elim
      · exact hvS
    have hzS : z ∈ S := (Finset.mem_insert.mp hzI).resolve_left (Ne.symm hpz)
    rcases hnb_adj hapv hbv with rfl | rfl
    · exact hprev hvS
    · have hjm : j + 2 < m := by
        by_contra! hge
        have hlast : j + 1 = m - 1 := by omega
        have hdeg2 : (rectGridGraph 3 m).degree (r, ⟨j + 1, by omega⟩) = 2 := by
          rw [degree_rectGridGraph]
          rcases hr with rfl | rfl <;> simp only [Fin.val_zero, Fin.val_two] <;>
            split_ifs <;> omega
        omega
      have hz_eq : z = (r, ⟨j + 2, hjm⟩) := by
        rw [rectGridGraph_adj_iff] at havz
        rcases havz with ⟨hz1, hz2⟩ | ⟨hz2, hz1⟩
        · rcases hz2 with hz2 | hz2
          · exact Prod.ext hz1.symm (Fin.ext (by dsimp at hz2 ⊢; omega))
          · exfalso; exact hpz (Prod.ext hz1 (Fin.ext (by dsimp [p] at hz2 ⊢; omega)))
        · exfalso
          have hz1val : z.1.val = 1 := by rcases hr with rfl | rfl <;> dsimp at hz1 <;> omega
          have hz2val : z.2.val = j + 1 := by simpa using (congrArg Fin.val hz2).symm
          have hnotb : ¬ isGridBoundary z := by rw [isGridBoundary_iff]; omega
          exact hnotb hbz
      exact hnext hjm ⟨hvS, hz_eq ▸ hzS⟩
  rw [noThreeConsecNonCornerBoundary_iff] at hno ⊢
  intro u v z huz hu hv hz huv hvz hdeg ⟨huI, hvI, hzI⟩
  rw [Finset.mem_coe] at huI hvI hzI
  by_cases hup : u = p
  · subst hup; exact hcase_end huz hv hz huv hvz hdeg hvI hzI
  · by_cases hzp : z = p
    · subst hzp
      exact hcase_end huz.symm hv hu hvz.symm huv.symm hdeg hvI huI
    · by_cases hvp : v = p
      · subst hvp
        have huS : u ∈ S := (Finset.mem_insert.mp huI).resolve_left hup
        have hzS : z ∈ S := (Finset.mem_insert.mp hzI).resolve_left hzp
        rcases hnb_adj huv.symm hu with rfl | rfl
        · exact hprev huS
        · rcases hnb_adj hvz hz with rfl | rfl
          · exact hprev hzS
          · exact huz rfl
      · exact hno u v z huz hu hv hz huv hvz hdeg
          ⟨(Finset.mem_insert.mp huI).resolve_left hup,
            (Finset.mem_insert.mp hvI).resolve_left hvp,
            (Finset.mem_insert.mp hzI).resolve_left hzp⟩

lemma corners_mem_of_isMin {m : ℕ} (hm : 3 ≤ m) {S : Finset (Fin 3 × Fin m)}
    (hS : IsPercolatingSet (rectGridGraph 3 m) 3 (S : Set (Fin 3 × Fin m))) :
    (0, ⟨0, by omega⟩) ∈ S ∧ (2, ⟨0, by omega⟩) ∈ S ∧
      (0, ⟨m - 1, by omega⟩) ∈ S ∧ (2, ⟨m - 1, by omega⟩) ∈ S := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    exact isGridCorner_mem_of_isPercolatingSet
      (by
        rw [isGridCorner_iff_of_two_le (by decide) (by omega)]
        simp [show m - 1 + 1 = m by omega])
      hS

lemma b0_blast_notMem {m : ℕ} (hm : 3 ≤ m) {S : Finset (Fin 3 × Fin m)}
    (hS : IsPercolatingSet (rectGridGraph 3 m) 3 (S : Set (Fin 3 × Fin m)))
    (hno : NoThreeConsecNonCornerBoundary (S : Set (Fin 3 × Fin m))) :
    (1, ⟨0, by omega⟩) ∉ S ∧ (1, ⟨m - 1, by omega⟩) ∉ S := by
  obtain ⟨ha0, hc0, ham, hcm⟩ := corners_mem_of_isMin hm hS
  have hcol := hno.noThreeConsecCollinearBoundary (by decide) hm
  rw [noThreeConsecCollinearBoundary_def] at hcol
  refine ⟨?_, ?_⟩
  · intro hb0
    exact hcol.2 ⟨0, by omega⟩ 0 (by decide) (Or.inl rfl) ⟨ha0, hb0, hc0⟩
  · intro hbm
    exact hcol.2 ⟨m - 1, by omega⟩ 0 (by decide) (Or.inr (by dsimp; omega)) ⟨ham, hbm, hcm⟩

lemma row_not_three_consec {m : ℕ} (hm : 3 ≤ m) {S : Finset (Fin 3 × Fin m)}
    (hno : NoThreeConsecNonCornerBoundary (S : Set (Fin 3 × Fin m))) {r : Fin 3}
    (hr : r = 0 ∨ r = 2) {j : ℕ} (hj : j + 2 < m) (h0 : (r, ⟨j, by omega⟩) ∈ S)
    (h1 : (r, ⟨j + 1, by omega⟩) ∈ S) : (r, ⟨j + 2, hj⟩) ∉ S := by
  intro h2
  have hcol := hno.noThreeConsecCollinearBoundary (by decide) hm
  rw [noThreeConsecCollinearBoundary_def] at hcol
  have hrow := hcol.1 r j hj
    (by rcases hr with rfl | rfl <;> simp)
  exact hrow ⟨h0, h1, h2⟩

lemma percolate_by_swap_set {m : ℕ} {S T : Finset (Fin 3 × Fin m)}
    (hS : IsMinPercolatingSet (rectGridGraph 3 m) 3 (S : Set _))
    (hcard : T.card = S.card)
    (hsub : ∀ v ∈ S, v ∈ percolationClosure (rectGridGraph 3 m) 3 (T : Set _)) :
    IsMinPercolatingSet (rectGridGraph 3 m) 3 (T : Set _) := by
  rw [isMinPercolatingSet_iff]
  refine ⟨hS.isPercolatingSet.of_subset_percolationClosure hsub, ?_⟩
  simpa [hcard] using hS.ncard_eq

lemma not_percolate_of_card_lt {m : ℕ} {S T : Finset (Fin 3 × Fin m)}
    (hS : IsMinPercolatingSet (rectGridGraph 3 m) 3 (S : Set _))
    (hcard : T.card < S.card)
    (hsub : ∀ v ∈ S, v ∈ percolationClosure (rectGridGraph 3 m) 3 (T : Set _)) : False := by
  have hperc := hS.isPercolatingSet.of_subset_percolationClosure hsub
  have hle := percolationNumber_le_of_isPercolatingSet hperc
  have hEq : S.card = percolationNumber (rectGridGraph 3 m) 3 := by simpa using hS.ncard_eq
  omega

private lemma mem_closure_of_three_in {m : ℕ} {T : Finset (Fin 3 × Fin m)}
    {v w₁ w₂ w₃ : Fin 3 × Fin m} (h12 : w₁ ≠ w₂) (h13 : w₁ ≠ w₃) (h23 : w₂ ≠ w₃)
    (ha₁ : (rectGridGraph 3 m).Adj v w₁) (ha₂ : (rectGridGraph 3 m).Adj v w₂)
    (ha₃ : (rectGridGraph 3 m).Adj v w₃) (hm₁ : w₁ ∈ T) (hm₂ : w₂ ∈ T) (hm₃ : w₃ ∈ T) :
    v ∈ percolationClosure (rectGridGraph 3 m) 3 (T : Set _) :=
  mem_percolationClosure_of_three_neighbors h12 h13 h23 ha₁ ha₂ ha₃
    (subset_percolationClosure (rectGridGraph 3 m) 3 _ hm₁)
    (subset_percolationClosure (rectGridGraph 3 m) 3 _ hm₂)
    (subset_percolationClosure (rectGridGraph 3 m) 3 _ hm₃)

lemma mem_closure_row_adj_mid {m : ℕ} {T : Finset (Fin 3 × Fin m)}
    {r : Fin 3} (hr : r = 0 ∨ r = 2) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j + 1 < m)
    (hprev : (r, ⟨j - 1, by omega⟩) ∈ T) (hnext : (r, ⟨j + 1, hj2⟩) ∈ T)
    (hmid : (1, ⟨j, by omega⟩) ∈ T) :
    (r, ⟨j, by omega⟩) ∈ percolationClosure (rectGridGraph 3 m) 3 (T : Set _) :=
  mem_closure_of_three_in
    (by intro h; have := congrArg (fun x ↦ x.2.val) h; simp at this)
    (by intro h; have := congrArg (fun x ↦ x.1.val) h; rcases hr with rfl | rfl <;> simp at this)
    (by intro h; have := congrArg (fun x ↦ x.1.val) h; rcases hr with rfl | rfl <;> simp at this)
    (rectGrid_adj_col r (Or.inr (by dsimp; omega)))
    (rectGrid_adj_col r (Or.inl rfl))
    (rectGrid_adj_row ⟨j, by omega⟩ (by rcases hr with rfl | rfl <;> simp))
    hprev hnext hmid

lemma mem_closure_mid_adj {m : ℕ} {T : Finset (Fin 3 × Fin m)}
    {j k : ℕ} (hj : j < m) (hk : k < m) (hadj : j + 1 = k ∨ k + 1 = j)
    (ha : (0, ⟨j, hj⟩) ∈ T) (hc : (2, ⟨j, hj⟩) ∈ T) (hb : (1, ⟨k, hk⟩) ∈ T) :
    (1, ⟨j, hj⟩) ∈ percolationClosure (rectGridGraph 3 m) 3 (T : Set _) :=
  mem_closure_of_three_in
    (by intro h; have := congrArg (fun x ↦ x.1.val) h; simp at this)
    (by intro h; have := congrArg (fun x ↦ x.1.val) h; simp at this)
    (by intro h; have := congrArg (fun x ↦ x.1.val) h; simp at this)
    (rectGrid_adj_row ⟨j, hj⟩ (Or.inr rfl))
    (rectGrid_adj_row ⟨j, hj⟩ (Or.inl rfl))
    (rectGrid_adj_col 1 hadj)
    ha hc hb

lemma resolve_row_triple_in_swap {m : ℕ} {S T : Finset (Fin 3 × Fin m)}
    (hTmin : IsMinPercolatingSet (rectGridGraph 3 m) 3 (T : Set _))
    (hmaxB : ∀ U : Finset (Fin 3 × Fin m),
      IsMinPercolatingSet (pathGraph 3 □ pathGraph m) 3 (U : Set _) →
      NoThreeConsecNonCornerBoundary (U : Set (Fin 3 × Fin m)) →
      (U ∩ bEven3 m).card ≤ (S ∩ bEven3 m).card)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k + 1 < m) (hk_odd : k % 2 = 1)
    {r : Fin 3} (hr : r = 0 ∨ r = 2)
    (hm_prev : (r, ⟨k - 1, by omega⟩) ∈ T) (hm_cur : (r, ⟨k, by omega⟩) ∈ T)
    (hm_next : (r, ⟨k + 1, hk2⟩) ∈ T)
    (hno_erase : NoThreeConsecNonCornerBoundary
      ((T.erase (r, ⟨k, by omega⟩) : Finset (Fin 3 × Fin m)) : Set (Fin 3 × Fin m)))
    (hleB : (S ∩ bEven3 m).card ≤ (T ∩ bEven3 m).card) : False := by
  by_cases hmid : (1, ⟨k, by omega⟩) ∈ T
  · refine not_percolate_of_card_lt hTmin (Finset.card_erase_lt_of_mem hm_cur) fun v hv ↦ ?_
    by_cases hveq : v = (r, ⟨k, by omega⟩)
    · subst hveq
      exact mem_closure_row_adj_mid hr hk1 hk2
        (Finset.mem_erase.mpr
          ⟨by intro h; have := congrArg (fun x ↦ x.2.val) h; simp at this; omega, hm_prev⟩)
        (Finset.mem_erase.mpr ⟨by intro h; have := congrArg (fun x ↦ x.2.val) h; simp at this,
          hm_next⟩)
        (Finset.mem_erase.mpr ⟨by
          intro h; have := congrArg (fun x ↦ x.1.val) h; rcases hr with rfl | rfl <;> simp at this,
          hmid⟩)
    · exact subset_percolationClosure (rectGridGraph 3 m) 3 _ (Finset.mem_erase.mpr ⟨hveq, hv⟩)
  · let T' := insert (1, ⟨k, by omega⟩) (T.erase (r, ⟨k, by omega⟩))
    have hT'card : T'.card = T.card := by
      rw [Finset.card_insert_of_notMem (by simp [hmid]), Finset.card_erase_add_one hm_cur]
    have hT'min : IsMinPercolatingSet (rectGridGraph 3 m) 3 (T' : Set _) := by
      refine percolate_by_swap_set hTmin hT'card fun v hv ↦ ?_
      by_cases hveq : v = (r, ⟨k, by omega⟩)
      · subst hveq
        exact mem_closure_row_adj_mid hr hk1 hk2
          (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨by
            intro h; have := congrArg (fun x ↦ x.2.val) h; simp at this; omega, hm_prev⟩))
          (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨by
            intro h; have := congrArg (fun x ↦ x.2.val) h; simp at this, hm_next⟩))
          (Finset.mem_insert_self _ _)
      · exact subset_percolationClosure (rectGridGraph 3 m) 3 _
          (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hveq, hv⟩))
    have hT'no : NoThreeConsecNonCornerBoundary (T' : Set (Fin 3 × Fin m)) :=
      noThreeConsec_insert_mid hno_erase hk1 hk2
    have hltB : (T ∩ bEven3 m).card < (T' ∩ bEven3 m).card := by
      have hss : T ∩ bEven3 m ⊂ T' ∩ bEven3 m := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨(1, ⟨k, by omega⟩), ?_, ?_⟩
          · simp [T', mem_bEven3, hk_odd]
          · simp [hmid]
        · intro x hx
          rw [Finset.mem_inter] at hx ⊢
          refine ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨?_, hx.1⟩), hx.2⟩
          intro heq
          have hx1 : x.1 = 1 := (mem_bEven3.mp hx.2).1
          have := congrArg (fun p ↦ p.1) heq
          rcases hr with rfl | rfl <;> simp_all
      exact Finset.card_lt_card hss
    have hmax := hmaxB T' (isMin_boxProd hT'min) hT'no
    omega

end Grid3xmSymmetry

end Papers.arxiv_2307_14033
