module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Cervantes, Mike Krebs, "An
   alternate proof of Payan's theorem on cubelike graphs", arXiv:2303.06267,
   https://arxiv.org/abs/2303.06267. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06267.CubelikeGraphs
public import Papers.arxiv_2303_06267.SokolovaTheorem

import Mathlib.Tactic.FinCases

/-!
# Payan's Theorem on Cubelike Graphs via Heuberger Matrices

This module completes the proof of Payan's theorem in Section 2 of
Jonathan Cervantes and Mike Krebs, *"An alternate proof of Payan's theorem on cubelike graphs"*
(`arXiv:2303.06267`, `2023-03-10`):

1. constructing via Heuberger matrices a graph homomorphism from an even-dimensional
   cube-with-diagonals graph $Q_m^d$ ($m > 0$ even) into every nonbipartite cubelike graph;
2. deducing from Sokolová's theorem ($\chi(Q_m^d) = 4$) that every nonbipartite cubelike graph has
   chromatic number at least $4$ and hence no cubelike graph has chromatic number $3$, across
   `Fin n → ZMod 2`, power sets `AsBoolRing (Set A)`, and general `IsCubelike` graphs;
3. providing a concrete connected incomplete non-$Q_4^d$ cubelike witness in `Fin 4 → ZMod 2` of
   exact chromatic number $4$, together with the exponent-$2$ sharpness witness on `ZMod 5` whose
   Cayley graph $C_5$ has chromatic number $3$.

## Main declarations

* `Papers.arxiv_2303_06267.exists_sacg_hom_heubergerAllOnesMatrix_of_not_isBipartite`,
  `Papers.arxiv_2303_06267.exists_even_cubeWithDiagonals_hom_addCayley_zmod_two`,
  `Papers.arxiv_2303_06267.IsCubelike.exists_even_cubeWithDiagonals_hom`: existence of a graph
  homomorphism $Q_m^d \to G$ ($m > 0$ even) into every nonbipartite cubelike graph $G$.
* `Papers.arxiv_2303_06267.IsCubelike.chromaticNumber_ne_top`,
  `Papers.arxiv_2303_06267.four_le_chromaticNumber_addCayley_zmod_two_of_not_isBipartite`,
  `Papers.arxiv_2303_06267.not_colorable_three_addCayley_zmod_two_of_not_isBipartite`,
  `Papers.arxiv_2303_06267.colorable_three_addCayley_zmod_two_iff_isBipartite`,
  `Papers.arxiv_2303_06267.chromaticNumber_addCayley_zmod_two_ne_three`,
  `Papers.arxiv_2303_06267.toNat_chromaticNumber_addCayley_zmod_two_ne_three`,
  `Papers.arxiv_2303_06267.IsCubelike.four_le_chromaticNumber_of_not_isBipartite`,
  `Papers.arxiv_2303_06267.IsCubelike.not_colorable_three_of_not_isBipartite`,
  `Papers.arxiv_2303_06267.IsCubelike.colorable_three_iff_isBipartite`,
  `Papers.arxiv_2303_06267.IsCubelike.chromaticNumber_ne_three`,
  `Papers.arxiv_2303_06267.IsCubelike.toNat_chromaticNumber_ne_three`,
  `Papers.arxiv_2303_06267.four_le_chromaticNumber_addCayley_powerset_of_not_isBipartite`,
  `Papers.arxiv_2303_06267.chromaticNumber_addCayley_powerset_ne_three`,
  `Papers.arxiv_2303_06267.toNat_chromaticNumber_addCayley_powerset_ne_three`: Payan's theorem
  across all three formulations.
* `Papers.arxiv_2303_06267.payanWitnessGenSet`, `Papers.arxiv_2303_06267.payanWitnessGraph`,
  `Papers.arxiv_2303_06267.payanWitnessGraph_spec`,
  `Papers.arxiv_2303_06267.chromaticNumber_addCayley_zmod_five_pair`,
  `Papers.arxiv_2303_06267.not_isCubelike_addCayley_zmod_five_pair`,
  `Papers.arxiv_2303_06267.exists_finite_abelian_addCayley_chromaticNumber_eq_three`: concrete
  intended-domain witness in $(\mathbb{Z}/2\mathbb{Z})^4$ and exponent-$2$ sharpness on
  $\mathbb{Z}/5\mathbb{Z}$.

## Source correspondence

* Section 2, homomorphism from an even-dimensional cube-with-diagonals (`lines 276, 301–303` of
  `chromatic-numbers-Cayley-graphs-Payan.tex`):
  `exists_sacg_hom_heubergerAllOnesMatrix_of_not_isBipartite`,
  `exists_even_cubeWithDiagonals_hom_addCayley_zmod_two`,
  `IsCubelike.exists_even_cubeWithDiagonals_hom`.
* `\label{theorem-Payan}` (`lines 270, 284, 303`):
  `four_le_chromaticNumber_addCayley_zmod_two_of_not_isBipartite`,
  `chromaticNumber_addCayley_zmod_two_ne_three`,
  `chromaticNumber_addCayley_powerset_ne_three`,
  `IsCubelike.four_le_chromaticNumber_of_not_isBipartite`,
  `IsCubelike.chromaticNumber_ne_three`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_06267

open SimpleGraph Matrix

private lemma zmod_two_eq_zero_or_one_payan (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide

private lemma zmod_two_add_self_payan (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

private lemma zmod_two_pi_add_self_payan {n : ℕ} (x : Fin n → ZMod 2) : x + x = 0 := by
  ext i
  exact zmod_two_add_self_payan (x i)

private lemma zmod_two_pi_neg_eq_self_payan {n : ℕ} (x : Fin n → ZMod 2) : -x = x :=
  neg_eq_iff_add_eq_zero.mpr (zmod_two_pi_add_self_payan x)

private def isoOfGraphEq' {V : Type*} {G₁ G₂ : SimpleGraph V} (h : G₁ = G₂) : G₁ ≃g G₂ where
  toEquiv := Equiv.refl V
  map_rel_iff' := by simp [h]

private lemma zmod_two_pi_eq_sum_cubeBasisVec' {d : ℕ} (x : Fin d → ZMod 2) :
    x = ∑ j : Fin d, (if x j = 1 then (1 : ℤ) else 0) • cubeBasisVec d j := by
  ext k
  rw [Finset.sum_apply,
    Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk.symm])
      (fun hk ↦ (hk (Finset.mem_univ k)).elim)]
  rcases zmod_two_eq_zero_or_one_payan (x k) with hxk | hxk <;> simp [hxk]

/-! ### 1. Homomorphism from an Even-Dimensional Cube-with-Diagonals -/

/-- If `A' : Matrix ι κ ℤ` has entries in `{0, 1}` and `fromCols A' (2 • 1)` is loop-free with
nonbipartite `sacg`, then there exists an odd integer `z ≥ 3` together with a graph homomorphism
`(heubergerAllOnesMatrix (Fin z)).sacg →g (fromCols A' (2 • 1)).sacg`. -/
theorem exists_sacg_hom_heubergerAllOnesMatrix_of_not_isBipartite {ι κ : Type*} [Finite ι]
    [DecidableEq ι] {A' : Matrix ι κ ℤ} (h01 : ∀ i j, A' i j = 0 ∨ A' i j = 1)
    (hloop : ¬ (fromCols A' (2 • (1 : Matrix ι ι ℤ))).HasHeubergerLoop)
    (hnb : ¬ (fromCols A' (2 • (1 : Matrix ι ι ℤ))).sacg.IsBipartite) :
    ∃ z : ℕ, 3 ≤ z ∧ Odd z ∧
      Nonempty ((heubergerAllOnesMatrix (Fin z)).sacg →g
        (fromCols A' (2 • (1 : Matrix ι ι ℤ))).sacg) := by
  cases nonempty_fintype ι
  obtain ⟨j₀, hz_odd⟩ := exists_col_odd_card_support_of_not_isBipartite h01 hloop hnb
  let supp : Finset ι := Finset.univ.filter fun i : ι ↦ A' i j₀ ≠ 0
  let z : ℕ := supp.card
  have hz_ne_one : z ≠ 1 := fun hz1 ↦
    hloop (hasHeubergerLoop_of_col_support_card_eq_one (fun i ↦ h01 i j₀) hz1)
  have hz3 : 3 ≤ z := by
    obtain ⟨m, hm⟩ := hz_odd
    have hm' : z = 2 * m + 1 := hm
    omega
  let e_supp : Fin z ≃ supp := supp.equivFin.symm
  let emb : Fin z ↪ ι := e_supp.toEmbedding.trans (Function.Embedding.subtype _)
  have hle : (extendRows emb (heubergerAllOnesMatrix (Fin z))).heubergerColSubgroup ≤
      (fromCols A' (2 • (1 : Matrix ι ι ℤ))).heubergerColSubgroup := by
    rw [heubergerColSubgroup_def, AddSubgroup.closure_le]
    rintro _ ⟨u | r, rfl⟩
    · dsimp only
      have hcol : (fun i : ι ↦ extendRows emb (heubergerAllOnesMatrix (Fin z)) i (Sum.inl u)) =
          fun i : ι ↦ fromCols A' (2 • (1 : Matrix ι ι ℤ)) i (Sum.inl j₀) := by
        ext i
        rw [fromCols_apply_inl]
        by_cases hi : i ∈ Set.range emb
        · obtain ⟨r, rfl⟩ := hi
          rw [extendRows_apply_embedding, heubergerAllOnesMatrix_apply_inl]
          have hmem : emb r ∈ supp := (e_supp r).2
          have hne : A' (emb r) j₀ ≠ 0 := (Finset.mem_filter.mp hmem).2
          rcases h01 (emb r) j₀ with h0 | h1
          · exact (hne h0).elim
          · exact h1.symm
        · have hnot : i ∉ supp := fun hs ↦ hi ⟨e_supp.symm ⟨i, hs⟩, by simp [emb]⟩
          have hz0 : A' i j₀ = 0 :=
            not_ne_iff.mp fun hne ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
          rw [extendRows_apply_of_notMem_range emb _ hi, hz0]
      rw [hcol]
      exact (fromCols A' (2 • (1 : Matrix ι ι ℤ))).col_mem_heubergerColSubgroup (Sum.inl j₀)
    · dsimp only
      have hcol : (fun i : ι ↦ extendRows emb (heubergerAllOnesMatrix (Fin z)) i (Sum.inr r)) =
          fun i : ι ↦ fromCols A' (2 • (1 : Matrix ι ι ℤ)) i (Sum.inr (emb r)) := by
        ext i
        rw [fromCols_apply_inr, Matrix.smul_apply, Matrix.one_apply]
        by_cases hi : i ∈ Set.range emb
        · obtain ⟨r', rfl⟩ := hi
          rw [extendRows_apply_embedding, heubergerAllOnesMatrix_apply_inr]
          by_cases hrr : r' = r
          · subst hrr; simp
          · have hne : emb r' ≠ emb r := fun h ↦ hrr (emb.injective h)
            simp [hrr, hne]
        · have hne : i ≠ emb r := fun h ↦ hi ⟨r, h.symm⟩
          rw [extendRows_apply_of_notMem_range emb _ hi]
          simp [hne]
      rw [hcol]
      exact (fromCols A' (2 • (1 : Matrix ι ι ℤ))).col_mem_heubergerColSubgroup (Sum.inr (emb r))
  have hloop_mid : ∀ r : Fin z,
      (extendRows emb (heubergerAllOnesMatrix (Fin z))).heubergerGen (emb r) ≠ 0 :=
    fun r hr ↦ by
      apply not_hasHeubergerLoop_iff (fromCols A' (2 • (1 : Matrix ι ι ℤ))) |>.mp hloop (emb r)
      rw [heubergerGen_eq_zero_iff] at hr ⊢
      exact hle hr
  let τ₁ := sacgHomExtendRows emb (heubergerAllOnesMatrix (Fin z)) hloop_mid
  let τ₂ := sacgHomOfColSubgroupLe hle hloop
  exact ⟨z, hz3, hz_odd, ⟨τ₂.comp τ₁⟩⟩

private lemma closure_preimage_subtype_eq_top {G : Type*} [AddGroup G] (S₀ : Set G) :
    AddSubgroup.closure (Subtype.val ⁻¹' S₀ : Set (AddSubgroup.closure S₀)) = ⊤ := by
  let H := AddSubgroup.closure S₀
  let K := AddSubgroup.closure (Subtype.val ⁻¹' S₀ : Set H)
  have hle : H ≤ K.map H.subtype := by
    rw [AddSubgroup.closure_le]
    intro x hx
    exact ⟨⟨x, AddSubgroup.subset_closure hx⟩, AddSubgroup.subset_closure hx, rfl⟩
  rw [eq_top_iff]
  intro y _
  obtain ⟨z, hzK, hzy⟩ := hle y.2
  exact Subtype.ext hzy ▸ hzK

/-- For every nonbipartite Cayley graph `SimpleGraph.addCayley S` on `Fin n → ZMod 2`, there exists
a positive even integer `d` and a graph homomorphism from `cubeWithDiagonals d` into
`SimpleGraph.addCayley S`. -/
theorem exists_even_cubeWithDiagonals_hom_addCayley_zmod_two {n : ℕ}
    {S : Set (Fin n → ZMod 2)} (hnb : ¬ (addCayley S).IsBipartite) :
    ∃ d : ℕ, 0 < d ∧ Even d ∧ Nonempty (cubeWithDiagonals d →g addCayley S) := by
  classical
  let S₀ : Set (Fin n → ZMod 2) := S \ {0}
  have hS₀_eq : addCayley S₀ = addCayley S := addCayley_erase_zero S
  have hnb₀ : ¬ (addCayley S₀).IsBipartite := by rwa [hS₀_eq]
  let H : AddSubgroup (Fin n → ZMod 2) := AddSubgroup.closure S₀
  let T : Set H := Subtype.val ⁻¹' S₀
  have hnbT : ¬ (addCayley T).IsBipartite := fun hb ↦
    hnb₀ ((isBipartite_addCayley_closure_iff S₀).mp hb)
  let eT : Fin (Fintype.card T) ≃ T := (Fintype.equivFin T).symm
  let m : ℕ := Fintype.card T
  let g : Fin m → H := fun i ↦ (eT i).1
  have hrange : Set.range g = T := by
    ext x
    simp only [Set.mem_range, g]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (eT i).2, fun hx ↦ ⟨eT.symm ⟨x, hx⟩, by simp⟩⟩
  have hclos : AddSubgroup.closure (Set.range g) = ⊤ := by
    rw [hrange]
    exact closure_preimage_subtype_eq_top S₀
  have h2 : ∀ i : Fin m, 2 • g i = 0 := fun i ↦ by
    rw [two_nsmul]
    exact Subtype.ext (zmod_two_pi_add_self_payan (g i).1)
  have hne0 : ∀ i : Fin m, g i ≠ 0 := fun i hi ↦ by
    have hmem : (g i).1 ∈ S₀ := (eT i).2
    exact hmem.2 (congrArg Subtype.val hi)
  obtain ⟨k, A, hker⟩ := exists_fromCols_two_smul_one_ker_eq g h2
  let isoA₀ := sacgIsoAddCayleyOfKerEq hclos hker
  let isoA : (fromCols A (2 • (1 : Matrix (Fin m) (Fin m) ℤ))).sacg ≃g addCayley T :=
    (addCayleyIsoOfAddEquivImage (AddEquiv.refl H) (by simp [hrange])).comp isoA₀
  have hloopA : ¬ (fromCols A (2 • (1 : Matrix (Fin m) (Fin m) ℤ))).HasHeubergerLoop := by
    rw [hasHeubergerLoop_iff_of_ker_eq hker]
    rintro ⟨i, hi⟩
    exact hne0 i hi
  let A' := modTwoMatrix A
  have hsubEq := heubergerColSubgroup_fromCols_two_smul_one_modTwoMatrix A
  have hloopA' :
      ¬ (fromCols A' (2 • (1 : Matrix (Fin m) (Fin m) ℤ))).HasHeubergerLoop :=
    fun hl ↦ hloopA ((hasHeubergerLoop_iff_of_colSubgroup_eq hsubEq).mp hl)
  let isoMod := sacgIsoFromColsModTwo A
  have hnbA' :
      ¬ (fromCols A' (2 • (1 : Matrix (Fin m) (Fin m) ℤ))).sacg.IsBipartite :=
    fun hb ↦ hnbT ((colorable_congr (isoA.comp isoMod.symm)).mp hb)
  obtain ⟨z, hz3, hz_odd, ⟨homMat⟩⟩ :=
    exists_sacg_hom_heubergerAllOnesMatrix_of_not_isBipartite
      (modTwoMatrix_apply_eq_zero_or_one A) hloopA' hnbA'
  refine ⟨z - 1, by omega, ?_, ?_⟩
  · obtain ⟨r, hr⟩ := hz_odd
    exact ⟨r, by omega⟩
  · let isoY := sacgHeubergerAllOnesIsoCubeWithDiagonals (z := z) (by omega)
    let homSub : addCayley T →g addCayley S :=
      (isoOfGraphEq' hS₀_eq).toHom.comp (addCayleySubgroupHom S₀)
    exact ⟨homSub.comp (isoA.toHom.comp (isoMod.symm.toHom.comp (homMat.comp isoY.symm.toHom)))⟩

/-- Every nonbipartite cubelike graph `G` admits a graph homomorphism from an even-dimensional
cube-with-diagonals graph `cubeWithDiagonals d` with `0 < d`. -/
theorem IsCubelike.exists_even_cubeWithDiagonals_hom {V : Type*} {G : SimpleGraph V}
    (hG : IsCubelike G) (hnb : ¬ G.IsBipartite) :
    ∃ d : ℕ, 0 < d ∧ Even d ∧ Nonempty (cubeWithDiagonals d →g G) := by
  obtain ⟨n, S, ⟨f⟩⟩ := (isCubelike_def G).mp hG
  have hnbS : ¬ (addCayley S).IsBipartite := fun hb ↦ hnb ((colorable_congr f).mpr hb)
  obtain ⟨d, hd_pos, hd_even, ⟨hom⟩⟩ := exists_even_cubeWithDiagonals_hom_addCayley_zmod_two hnbS
  exact ⟨d, hd_pos, hd_even, ⟨f.symm.toHom.comp hom⟩⟩

/-! ### 2. Payan's Theorem -/

/-- Every cubelike graph has finite chromatic number (`chromaticNumber ≠ ⊤`). -/
theorem IsCubelike.chromaticNumber_ne_top {V : Type*} {G : SimpleGraph V} (hG : IsCubelike G) :
    G.chromaticNumber ≠ ⊤ := by
  obtain ⟨n, S, ⟨f⟩⟩ := (isCubelike_def G).mp hG
  rw [chromaticNumber_congr f, chromaticNumber_ne_top_iff_exists]
  exact ⟨Fintype.card (Fin n → ZMod 2), colorable_of_fintype (addCayley S)⟩

/-- Every nonbipartite Cayley graph on `Fin n → ZMod 2` has chromatic number at least `4`. -/
theorem four_le_chromaticNumber_addCayley_zmod_two_of_not_isBipartite {n : ℕ}
    {S : Set (Fin n → ZMod 2)} (hnb : ¬ (addCayley S).IsBipartite) :
    4 ≤ (addCayley S).chromaticNumber := by
  obtain ⟨d, hd_pos, hd_even, ⟨f⟩⟩ := exists_even_cubeWithDiagonals_hom_addCayley_zmod_two hnb
  calc
    (4 : ℕ∞) = (cubeWithDiagonals d).chromaticNumber :=
      (chromaticNumber_cubeWithDiagonals_of_even hd_pos hd_even).symm
    _ ≤ (addCayley S).chromaticNumber := chromaticNumber_mono_of_hom f

/-- No nonbipartite Cayley graph on `Fin n → ZMod 2` is properly `3`-colorable. -/
theorem not_colorable_three_addCayley_zmod_two_of_not_isBipartite {n : ℕ}
    {S : Set (Fin n → ZMod 2)} (hnb : ¬ (addCayley S).IsBipartite) :
    ¬ (addCayley S).Colorable 3 := by
  intro hc
  have hle : (4 : ℕ∞) ≤ 3 :=
    (four_le_chromaticNumber_addCayley_zmod_two_of_not_isBipartite hnb).trans hc.chromaticNumber_le
  norm_cast at hle

/-- A Cayley graph on `Fin n → ZMod 2` is `3`-colorable if and only if it is bipartite. -/
theorem colorable_three_addCayley_zmod_two_iff_isBipartite (n : ℕ) (S : Set (Fin n → ZMod 2)) :
    (addCayley S).Colorable 3 ↔ (addCayley S).IsBipartite :=
  ⟨fun hc ↦ by_contra fun hnb ↦ not_colorable_three_addCayley_zmod_two_of_not_isBipartite hnb hc,
   fun hb ↦ hb.mono (by omega)⟩

/-- Payan's theorem on `Fin n → ZMod 2`: no Cayley graph on `Fin n → ZMod 2` has chromatic number
`3`. -/
theorem chromaticNumber_addCayley_zmod_two_ne_three (n : ℕ) (S : Set (Fin n → ZMod 2)) :
    (addCayley S).chromaticNumber ≠ 3 := by
  by_cases hb : (addCayley S).IsBipartite
  · intro h3
    have hle : (addCayley S).chromaticNumber ≤ 2 := chromaticNumber_le_two_iff_isBipartite.mpr hb
    rw [h3] at hle
    norm_cast at hle
  · intro h3
    have hge : 4 ≤ (addCayley S).chromaticNumber :=
      four_le_chromaticNumber_addCayley_zmod_two_of_not_isBipartite hb
    rw [h3] at hge
    norm_cast at hge

/-- `ℕ`-valued form of Payan's theorem on `Fin n → ZMod 2`: the `ENat.toNat` chromatic number of
`SimpleGraph.addCayley S` never equals `3`. -/
theorem toNat_chromaticNumber_addCayley_zmod_two_ne_three (n : ℕ) (S : Set (Fin n → ZMod 2)) :
    (addCayley S).chromaticNumber.toNat ≠ 3 := by
  have hfin := (isCubelike_addCayley_zmod_two n S).chromaticNumber_ne_top
  intro h3
  apply chromaticNumber_addCayley_zmod_two_ne_three n S
  rw [← ENat.natCast_toNat hfin, h3]
  rfl

/-- Every nonbipartite cubelike graph has chromatic number at least `4`. -/
theorem IsCubelike.four_le_chromaticNumber_of_not_isBipartite {V : Type*} {G : SimpleGraph V}
    (hG : IsCubelike G) (hnb : ¬ G.IsBipartite) : 4 ≤ G.chromaticNumber := by
  obtain ⟨n, S, ⟨f⟩⟩ := (isCubelike_def G).mp hG
  rw [chromaticNumber_congr f]
  exact four_le_chromaticNumber_addCayley_zmod_two_of_not_isBipartite fun hb ↦
    hnb ((colorable_congr f).mpr hb)

/-- No nonbipartite cubelike graph is properly `3`-colorable. -/
theorem IsCubelike.not_colorable_three_of_not_isBipartite {V : Type*} {G : SimpleGraph V}
    (hG : IsCubelike G) (hnb : ¬ G.IsBipartite) : ¬ G.Colorable 3 := by
  intro hc
  have hle : (4 : ℕ∞) ≤ 3 :=
    (hG.four_le_chromaticNumber_of_not_isBipartite hnb).trans hc.chromaticNumber_le
  norm_cast at hle

/-- A cubelike graph is `3`-colorable if and only if it is bipartite. -/
theorem IsCubelike.colorable_three_iff_isBipartite {V : Type*} {G : SimpleGraph V}
    (hG : IsCubelike G) : G.Colorable 3 ↔ G.IsBipartite :=
  ⟨fun hc ↦ by_contra fun hnb ↦ hG.not_colorable_three_of_not_isBipartite hnb hc,
   fun hb ↦ hb.mono (by omega)⟩

/-- Payan's theorem: no cubelike graph has chromatic number `3`. -/
theorem IsCubelike.chromaticNumber_ne_three {V : Type*} {G : SimpleGraph V} (hG : IsCubelike G) :
    G.chromaticNumber ≠ 3 := by
  obtain ⟨n, S, ⟨f⟩⟩ := (isCubelike_def G).mp hG
  rw [chromaticNumber_congr f]
  exact chromaticNumber_addCayley_zmod_two_ne_three n S

/-- `ℕ`-valued form of Payan's theorem for cubelike graphs: `(G.chromaticNumber).toNat ≠ 3`. -/
theorem IsCubelike.toNat_chromaticNumber_ne_three {V : Type*} {G : SimpleGraph V}
    (hG : IsCubelike G) : G.chromaticNumber.toNat ≠ 3 := by
  obtain ⟨n, S, ⟨f⟩⟩ := (isCubelike_def G).mp hG
  rw [chromaticNumber_congr f]
  exact toNat_chromaticNumber_addCayley_zmod_two_ne_three n S

/-- Every nonbipartite Cayley graph on the symmetric-difference Boolean ring `AsBoolRing (Set A)`
of a finite type `A` has chromatic number at least `4`. -/
theorem four_le_chromaticNumber_addCayley_powerset_of_not_isBipartite {A : Type*} [Finite A]
    {S : Set (AsBoolRing (Set A))} (hnb : ¬ (addCayley S).IsBipartite) :
    4 ≤ (addCayley S).chromaticNumber :=
  (isCubelike_addCayley_powerset S).four_le_chromaticNumber_of_not_isBipartite hnb

/-- Payan's theorem on power sets: for any finite type `A` and generating set `S` in
`AsBoolRing (Set A)`, the Cayley graph `SimpleGraph.addCayley S` does not have chromatic number
`3`. -/
theorem chromaticNumber_addCayley_powerset_ne_three {A : Type*} [Finite A]
    (S : Set (AsBoolRing (Set A))) : (addCayley S).chromaticNumber ≠ 3 :=
  (isCubelike_addCayley_powerset S).chromaticNumber_ne_three

/-- `ℕ`-valued form of Payan's theorem on power sets: `(addCayley S).chromaticNumber.toNat ≠ 3`
for every finite type `A` and generating set `S : Set (AsBoolRing (Set A))`. -/
theorem toNat_chromaticNumber_addCayley_powerset_ne_three {A : Type*} [Finite A]
    (S : Set (AsBoolRing (Set A))) : (addCayley S).chromaticNumber.toNat ≠ 3 :=
  (isCubelike_addCayley_powerset S).toNat_chromaticNumber_ne_three

/-! ### 3. Concrete Intended-Domain Witness and Group-Exponent Sharpness -/

/-- Generating set `{e_0, e_1, e_2, e_3, e_0 + e_1}` in `Fin 4 → ZMod 2` for a connected,
incomplete, non-`cubeWithDiagonals` nonbipartite cubelike graph of chromatic number `4`. -/
def payanWitnessGenSet : Set (Fin 4 → ZMod 2) :=
  insert (cubeBasisVec 4 0 + cubeBasisVec 4 1) (hypercubeGenSet 4)

/-- Definitional unfolding of `payanWitnessGenSet`. -/
theorem payanWitnessGenSet_def :
    payanWitnessGenSet = insert (cubeBasisVec 4 0 + cubeBasisVec 4 1) (hypercubeGenSet 4) := by
  rfl

@[simp, grind =]
theorem mem_payanWitnessGenSet {x : Fin 4 → ZMod 2} :
    x ∈ payanWitnessGenSet ↔
      x = cubeBasisVec 4 0 + cubeBasisVec 4 1 ∨ ∃ j : Fin 4, cubeBasisVec 4 j = x := by
  simp [payanWitnessGenSet_def]

/-- Concrete cubelike Cayley graph on `Fin 4 → ZMod 2` generated by `payanWitnessGenSet`. -/
def payanWitnessGraph : SimpleGraph (Fin 4 → ZMod 2) := addCayley payanWitnessGenSet

/-- Definitional unfolding of `payanWitnessGraph`. -/
theorem payanWitnessGraph_def : payanWitnessGraph = addCayley payanWitnessGenSet := by
  rfl

private lemma payanWitnessGraph_reachable_add_left (a : Fin 4 → ZMod 2) {u v : Fin 4 → ZMod 2}
    (h : payanWitnessGraph.Reachable u v) : payanWitnessGraph.Reachable (a + u) (a + v) := by
  rcases h with ⟨p⟩
  let f : payanWitnessGraph →g payanWitnessGraph :=
    { toFun := fun x ↦ a + x
      map_rel' := fun huv ↦ by
        rw [payanWitnessGraph_def] at huv ⊢; exact addCayley_adj_add_iff_right.mpr huv }
  exact (p.map f).reachable

private lemma connected_payanWitnessGraph : payanWitnessGraph.Connected := by
  let R : AddSubgroup (Fin 4 → ZMod 2) :=
    { carrier := {x | payanWitnessGraph.Reachable 0 x}
      zero_mem' := Reachable.refl 0
      add_mem' := fun {x y} hx hy ↦ by
        have hxy := payanWitnessGraph_reachable_add_left x hy; rw [add_zero] at hxy
        exact hx.trans hxy
      neg_mem' := fun {x} hx ↦ by rwa [zmod_two_pi_neg_eq_self_payan] }
  have hbasis : ∀ j : Fin 4, cubeBasisVec 4 j ∈ R := fun j ↦ by
    have hadj : payanWitnessGraph.Adj 0 (cubeBasisVec 4 j) := by
      rw [payanWitnessGraph_def, addCayley_adj]
      exact ⟨(cubeBasisVec_ne_zero j).symm, Or.inl (by simp [mem_payanWitnessGenSet])⟩
    exact hadj.reachable
  have hall : ∀ x : Fin 4 → ZMod 2, x ∈ R := fun x ↦ by
    rw [zmod_two_pi_eq_sum_cubeBasisVec' x]
    exact R.sum_mem fun j _ ↦ R.zsmul_mem (hbasis j) _
  refine ⟨fun u v ↦ ?_⟩
  have huv := payanWitnessGraph_reachable_add_left u (hall (u + v))
  have hcancel : u + (u + v) = v := by
    rw [← add_assoc, zmod_two_pi_add_self_payan, zero_add]
  rwa [add_zero, hcancel] at huv

private lemma not_adj_zero_cubeAntipode_payanWitnessGraph :
    ¬ payanWitnessGraph.Adj 0 (cubeAntipode 4) := by
  rw [payanWitnessGraph_def, addCayley_adj]
  rintro ⟨_, hmem⟩
  simp only [neg_zero, zero_add, zmod_two_pi_neg_eq_self_payan, add_zero, or_self,
    mem_payanWitnessGenSet] at hmem
  rcases hmem with heq | ⟨j, heq⟩
  · have h2 := congrFun heq 2
    simp at h2
  · fin_cases j <;>
      (have h0 := congrFun heq 0; have h1 := congrFun heq 1; simp at h0 h1)

private lemma fin_two_eq_of_ne_of_ne {a b c : Fin 2} (hab : a ≠ b) (hbc : b ≠ c) : a = c := by
  omega

private lemma not_isBipartite_payanWitnessGraph : ¬ payanWitnessGraph.IsBipartite := by
  rintro ⟨C⟩
  let u₀ : Fin 4 → ZMod 2 := 0
  let u₁ : Fin 4 → ZMod 2 := cubeBasisVec 4 0
  let u₂ : Fin 4 → ZMod 2 := cubeBasisVec 4 0 + cubeBasisVec 4 1
  have h01 : payanWitnessGraph.Adj u₀ u₁ := by
    rw [payanWitnessGraph_def, addCayley_adj]
    exact ⟨(cubeBasisVec_ne_zero 0).symm, Or.inl (by simp [u₀, u₁, mem_payanWitnessGenSet])⟩
  have h12 : payanWitnessGraph.Adj u₁ u₂ := by
    rw [payanWitnessGraph_def, addCayley_adj]
    have hne : u₁ ≠ u₂ := by
      intro h
      have hc1 := congrFun h 1
      simp [u₁, u₂] at hc1
    have hdiff : -u₁ + u₂ = cubeBasisVec 4 1 := by
      rw [zmod_two_pi_neg_eq_self_payan]
      change cubeBasisVec 4 0 + (cubeBasisVec 4 0 + cubeBasisVec 4 1) = cubeBasisVec 4 1
      rw [← add_assoc, zmod_two_pi_add_self_payan, zero_add]
    exact ⟨hne, Or.inl (by rw [hdiff]; exact mem_payanWitnessGenSet.mpr (Or.inr ⟨1, rfl⟩))⟩
  have h02 : payanWitnessGraph.Adj u₀ u₂ := by
    rw [payanWitnessGraph_def, addCayley_adj]
    have hne : u₀ ≠ u₂ := by
      intro h
      have hc0 := congrFun h 0
      simp [u₀, u₂] at hc0
    exact ⟨hne, Or.inl (by simp [u₀, u₂, mem_payanWitnessGenSet])⟩
  exact C.valid h02 (fin_two_eq_of_ne_of_ne (C.valid h01) (C.valid h12))

private lemma colorable_four_payanWitnessGraph : payanWitnessGraph.Colorable 4 := by
  let π : (Fin 4 → ZMod 2) →+ (Fin 2 → ZMod 2) :=
    { toFun := fun x ↦ ![x 0 + x 2 + x 3, x 1 + x 2 + x 3]
      map_zero' := by ext i; fin_cases i <;> simp
      map_add' := fun x y ↦ by ext i; fin_cases i <;> dsimp <;> abel }
  have hπ_gen : ∀ s ∈ payanWitnessGenSet, π s ≠ 0 := by
    intro s hs
    rw [mem_payanWitnessGenSet] at hs
    rcases hs with rfl | ⟨j, rfl⟩
    · intro h0
      have hc0 := congrFun h0 0
      simp [π] at hc0
    · fin_cases j <;>
        (intro h0; have hc0 := congrFun h0 0; have hc1 := congrFun h0 1; simp [π] at hc0 hc1)
  let col : payanWitnessGraph.Coloring (Fin 2 → ZMod 2) :=
    Coloring.mk π fun {u v} huv heq ↦ by
      rw [payanWitnessGraph_def, addCayley_adj] at huv
      have hker : π (-u + v) = 0 := by rw [map_add, map_neg, heq, neg_add_cancel]
      rcases huv.2 with h1 | h2
      · exact hπ_gen (-u + v) h1 hker
      · have hker2 : π (-v + u) = 0 := by rw [map_add, map_neg, heq, neg_add_cancel]
        exact hπ_gen (-v + u) h2 hker2
  simpa using col.colorable

/-- Joint intended-domain witness in `Fin 4 → ZMod 2`: `payanWitnessGraph` is simultaneously
cubelike, connected, nonempty (`≠ ⊥`), incomplete (`≠ ⊤`), distinct from `cubeWithDiagonals 4`,
nonbipartite, the target of a homomorphism from an even-dimensional cube-with-diagonals, and of
exact chromatic number `4`. -/
theorem payanWitnessGraph_spec :
    IsCubelike payanWitnessGraph ∧
      payanWitnessGraph.Connected ∧
      payanWitnessGraph ≠ ⊥ ∧
      payanWitnessGraph ≠ ⊤ ∧
      payanWitnessGraph ≠ cubeWithDiagonals 4 ∧
      ¬ payanWitnessGraph.IsBipartite ∧
      (∃ d : ℕ, 0 < d ∧ Even d ∧ Nonempty (cubeWithDiagonals d →g payanWitnessGraph)) ∧
      payanWitnessGraph.chromaticNumber = 4 := by
  have hcube : IsCubelike payanWitnessGraph := by
    rw [payanWitnessGraph_def]
    exact isCubelike_addCayley_zmod_two 4 payanWitnessGenSet
  have hnb : ¬ payanWitnessGraph.IsBipartite := not_isBipartite_payanWitnessGraph
  have hne_bot : payanWitnessGraph ≠ ⊥ := fun hbot ↦ hnb (hbot ▸ IsBipartite.bot _)
  have hne_top : payanWitnessGraph ≠ ⊤ := fun htop ↦
    not_adj_zero_cubeAntipode_payanWitnessGraph
      (htop ▸ (top_adj 0 (cubeAntipode 4)).mpr (cubeAntipode_ne_zero (by omega)).symm)
  have hne_q4d : payanWitnessGraph ≠ cubeWithDiagonals 4 := fun hq ↦
    not_adj_zero_cubeAntipode_payanWitnessGraph
      (hq ▸ (cubeWithDiagonals_adj_iff_of_pos (by omega) 0 (cubeAntipode 4)).mpr
        (Or.inl (zero_add _).symm))
  have hge4 : 4 ≤ payanWitnessGraph.chromaticNumber :=
    hcube.four_le_chromaticNumber_of_not_isBipartite hnb
  have hle4 : payanWitnessGraph.chromaticNumber ≤ 4 :=
    colorable_four_payanWitnessGraph.chromaticNumber_le
  exact ⟨hcube, connected_payanWitnessGraph, hne_bot, hne_top, hne_q4d, hnb,
    hcube.exists_even_cubeWithDiagonals_hom hnb, le_antisymm hle4 hge4⟩

/-- Group-exponent sharpness: on the cyclic group `ZMod 5` (where `2 • (1 : ZMod 5) ≠ 0`), the
Cayley graph `SimpleGraph.addCayley ({1, 4} : Set (ZMod 5))` ($C_5$) has chromatic number `3`. -/
theorem chromaticNumber_addCayley_zmod_five_pair :
    (addCayley ({1, 4} : Set (ZMod 5))).chromaticNumber = 3 := by
  have hc3 : (addCayley ({1, 4} : Set (ZMod 5))).Colorable 3 := by
    let c : ZMod 5 → Fin 3 := ![0, 1, 0, 1, 2] ∘ ZMod.finEquiv 5
    refine ⟨Coloring.mk c fun {u v} huv ↦ ?_⟩
    rw [addCayley_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff] at huv
    revert u v huv
    decide
  have hnc2 : ¬ (addCayley ({1, 4} : Set (ZMod 5))).Colorable 2 := by
    rintro ⟨C⟩
    have hadj : ∀ x : ZMod 5, (addCayley ({1, 4} : Set (ZMod 5))).Adj x (x + 1) := by
      intro x; rw [addCayley_adj]; revert x; decide
    have hc02 : C 0 = C 2 := fin_two_eq_of_ne_of_ne (C.valid (hadj 0)) (C.valid (hadj 1))
    have hc24 : C 2 = C 4 := fin_two_eq_of_ne_of_ne (C.valid (hadj 2)) (C.valid (hadj 3))
    exact C.valid (hadj 4) (hc02.trans hc24).symm
  have h : (addCayley ({1, 4} : Set (ZMod 5))).chromaticNumber = (2 : ℕ) + 1 :=
    chromaticNumber_eq_iff_colorable_not_colorable.mpr ⟨hc3, hnc2⟩
  exact h

/-- By Payan's theorem, the `5`-cycle Cayley graph `SimpleGraph.addCayley ({1, 4} : Set (ZMod 5))`
is not cubelike (not isomorphic to any Cayley graph on `Fin n → ZMod 2`). -/
theorem not_isCubelike_addCayley_zmod_five_pair :
    ¬ IsCubelike (addCayley ({1, 4} : Set (ZMod 5))) := fun h ↦
  h.chromaticNumber_ne_three chromaticNumber_addCayley_zmod_five_pair

/-- Sharpness of the elementary abelian `2`-group hypothesis in Payan's theorem: there exists a
finite additive abelian group (`ZMod 5`) with non-`2`-torsion elements and a Cayley graph on it
whose chromatic number equals `3`. -/
theorem exists_finite_abelian_addCayley_chromaticNumber_eq_three :
    (∃ x : ZMod 5, 2 • x ≠ 0) ∧
      (addCayley ({1, 4} : Set (ZMod 5))).chromaticNumber = 3 ∧
      ¬ IsCubelike (addCayley ({1, 4} : Set (ZMod 5))) :=
  ⟨⟨1, by decide⟩, chromaticNumber_addCayley_zmod_five_pair,
   not_isCubelike_addCayley_zmod_five_pair⟩

end Papers.arxiv_2303_06267
