module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fritz Grimpen, Anastasios Stefanou,
   "Cofiltrations of spanning trees in multiparameter persistent homology", arXiv:2312.00235,
   https://arxiv.org/abs/2312.00235v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_00235.HigherSpanningComplexes

/-!
# Counterexample to Integral Higher-Dimensional Spanning Complexes

This module formalizes the integral counterexample in Section 7 of Fritz Grimpen and
Anastasios Stefanou, *Cofiltrations of spanning trees in multiparameter persistent homology*
(`arXiv:2312.00235v2`):

* Over `k = ℤ` and in dimension `n = 2`, the `19`-vertex `2`-dimensional simplicial complex
  `X = ℝP²_6 ∪_{S¹} M_3` (`rp2MooreComplex`) admits no `2`-spanning complex
  (`not_exists_twoSpanningComplex_over_int`), showing that Theorem 7.4
  does not extend from fields to arbitrary principal ideal domains.
-/

public section

noncomputable section

open Finsupp PreAbstractSimplicialComplex

namespace Papers.arxiv_2312_00235

section CounterexampleOverInt

/-- List of `43` sorted vertex triples on `Fin 19` forming `X = ℝP²_6 ∪_{S¹} M_3`:
* `10` triangles on `{0..5}` forming `ℝP²_6` (boundary `2 γ` along `1-2-3-1`),
* `6` triangles on `{1,2,3,6,7,8}` forming an annulus `A_1` (`∂_2(A_1) = γ - δ`),
* `27` triangles on `{6..18}` forming a `3`-fold dunce cap `D_3` (`∂_2(D_3) = 3 δ`). -/
def rp2MooreTriples : List (Fin 19 × Fin 19 × Fin 19) :=
  [ (0, 1, 2), (0, 2, 3), (0, 3, 4), (1, 3, 4), (1, 2, 4),
    (0, 1, 5), (1, 3, 5), (2, 3, 5), (2, 4, 5), (0, 4, 5),
    (1, 2, 6), (2, 6, 7), (2, 3, 7), (3, 7, 8), (1, 3, 8), (1, 6, 8),
    (9, 10, 18), (10, 11, 18), (11, 12, 18), (12, 13, 18), (13, 14, 18),
    (14, 15, 18), (15, 16, 18), (16, 17, 18), (9, 17, 18),
    (6, 7, 9), (7, 9, 10), (7, 8, 10), (8, 10, 11), (6, 8, 11), (6, 11, 12),
    (6, 7, 12), (7, 12, 13), (7, 8, 13), (8, 13, 14), (6, 8, 14), (6, 14, 15),
    (6, 7, 15), (7, 15, 16), (7, 8, 16), (8, 16, 17), (6, 8, 17), (6, 9, 17) ]

/-- Underlying `3`-element vertex set of an ordered vertex triple in `Fin 19`. -/
def tripleToFinset (t : Fin 19 × Fin 19 × Fin 19) : Finset (Fin 19) :=
  {t.1, t.2.1, t.2.2}

/-- Finite set of `43` `2`-simplices generating `rp2MooreComplex`. -/
def rp2MooreTriangleSet : Finset (Finset (Fin 19)) :=
  (rp2MooreTriples.map tripleToFinset).toFinset

/-- The `19`-vertex `2`-dimensional simplicial complex `X = ℝP²_6 ∪_{S¹} M_3`. -/
def rp2MooreComplex : PreAbstractSimplicialComplex (Fin 19) where
  faces := {η : Finset (Fin 19) | η.Nonempty ∧ ∃ t ∈ rp2MooreTriangleSet, η ⊆ t}
  isRelLowerSet_faces := fun _ ⟨hne, t, ht, hsub⟩ ↦
    ⟨hne, fun _ hηρ hη_ne ↦ ⟨hη_ne, t, ht, hηρ.trans hsub⟩⟩

private lemma pair_eq_iff (a₁ b₁ a₂ b₂ : Fin 19) :
    ({a₁, b₁} : Finset (Fin 19)) = {a₂, b₂} ↔
      (a₁ = a₂ ∨ a₁ = b₂) ∧ (b₁ = a₂ ∨ b₁ = b₂) ∧
      (a₂ = a₁ ∨ a₂ = b₁) ∧ (b₂ = a₁ ∨ b₂ = b₁) := by
  rw [Finset.Subset.antisymm_iff]
  simp only [Finset.subset_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hl, hr⟩
    exact ⟨hl (Or.inl rfl), hl (Or.inr rfl), hr (Or.inl rfl), hr (Or.inr rfl)⟩
  · rintro ⟨ha1, hb1, ha2, hb2⟩
    refine ⟨?_, ?_⟩
    · rintro x (rfl | rfl) <;> assumption
    · rintro x (rfl | rfl) <;> assumption

private lemma card3_of_lt {a b c : Fin 19} (hab : a < b) (hbc : b < c) :
    ({a, b, c} : Finset (Fin 19)).card = 3 := by
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp; omega
  · simp; omega

private def mkTri (a b c : Fin 19) (hab : a < b) (hbc : b < c)
    (h : (a, b, c) ∈ rp2MooreTriples) : rp2MooreComplex.Simplex 2 :=
  ⟨{a, b, c}, ⟨⟨by simp, {a, b, c},
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨(a, b, c), h, rfl⟩), Finset.Subset.rfl⟩,
    card3_of_lt hab hbc⟩⟩

private def mkEdge (a b : Fin 19) (hab : a < b) (t : Fin 19 × Fin 19 × Fin 19)
    (ht : t ∈ rp2MooreTriples) (hsub : ({a, b} : Finset (Fin 19)) ⊆ tripleToFinset t) :
    rp2MooreComplex.Simplex 1 :=
  ⟨{a, b}, ⟨⟨by simp, tripleToFinset t, List.mem_toFinset.mpr (List.mem_map_of_mem ht), hsub⟩,
    by rw [Finset.card_insert_of_notMem, Finset.card_singleton]; simp; omega⟩⟩

private def t1 := mkTri 0 1 2 (by decide) (by decide) (by decide)
private def t2 := mkTri 0 2 3 (by decide) (by decide) (by decide)
private def t3 := mkTri 0 3 4 (by decide) (by decide) (by decide)
private def t4 := mkTri 1 3 4 (by decide) (by decide) (by decide)
private def t5 := mkTri 1 2 4 (by decide) (by decide) (by decide)
private def s1 := mkTri 0 1 5 (by decide) (by decide) (by decide)
private def s2 := mkTri 1 3 5 (by decide) (by decide) (by decide)
private def s3 := mkTri 2 3 5 (by decide) (by decide) (by decide)
private def s4 := mkTri 2 4 5 (by decide) (by decide) (by decide)
private def s5 := mkTri 0 4 5 (by decide) (by decide) (by decide)
private def a_1 := mkTri 1 2 6 (by decide) (by decide) (by decide)
private def a_2 := mkTri 2 6 7 (by decide) (by decide) (by decide)
private def a_3 := mkTri 2 3 7 (by decide) (by decide) (by decide)
private def a_4 := mkTri 3 7 8 (by decide) (by decide) (by decide)
private def a_5 := mkTri 1 3 8 (by decide) (by decide) (by decide)
private def a_6 := mkTri 1 6 8 (by decide) (by decide) (by decide)
private def c0 := mkTri 9 10 18 (by decide) (by decide) (by decide)
private def c1 := mkTri 10 11 18 (by decide) (by decide) (by decide)
private def c2 := mkTri 11 12 18 (by decide) (by decide) (by decide)
private def c3 := mkTri 12 13 18 (by decide) (by decide) (by decide)
private def c4 := mkTri 13 14 18 (by decide) (by decide) (by decide)
private def c5 := mkTri 14 15 18 (by decide) (by decide) (by decide)
private def c6 := mkTri 15 16 18 (by decide) (by decide) (by decide)
private def c7 := mkTri 16 17 18 (by decide) (by decide) (by decide)
private def c8 := mkTri 9 17 18 (by decide) (by decide) (by decide)
private def u1 := mkTri 6 7 9 (by decide) (by decide) (by decide)
private def u2 := mkTri 7 9 10 (by decide) (by decide) (by decide)
private def u3 := mkTri 7 8 10 (by decide) (by decide) (by decide)
private def u4 := mkTri 8 10 11 (by decide) (by decide) (by decide)
private def u5 := mkTri 6 8 11 (by decide) (by decide) (by decide)
private def u6 := mkTri 6 11 12 (by decide) (by decide) (by decide)
private def v1 := mkTri 6 7 12 (by decide) (by decide) (by decide)
private def v2 := mkTri 7 12 13 (by decide) (by decide) (by decide)
private def v3 := mkTri 7 8 13 (by decide) (by decide) (by decide)
private def v4 := mkTri 8 13 14 (by decide) (by decide) (by decide)
private def v5 := mkTri 6 8 14 (by decide) (by decide) (by decide)
private def v6 := mkTri 6 14 15 (by decide) (by decide) (by decide)
private def r1 := mkTri 6 7 15 (by decide) (by decide) (by decide)
private def r2 := mkTri 7 15 16 (by decide) (by decide) (by decide)
private def r3 := mkTri 7 8 16 (by decide) (by decide) (by decide)
private def r4 := mkTri 8 16 17 (by decide) (by decide) (by decide)
private def r5 := mkTri 6 8 17 (by decide) (by decide) (by decide)
private def r6 := mkTri 6 9 17 (by decide) (by decide) (by decide)

private def e01 := mkEdge 0 1 (by decide) (0, 1, 2) (by decide) (by decide)
private def e02 := mkEdge 0 2 (by decide) (0, 1, 2) (by decide) (by decide)
private def e03 := mkEdge 0 3 (by decide) (0, 2, 3) (by decide) (by decide)
private def e04 := mkEdge 0 4 (by decide) (0, 3, 4) (by decide) (by decide)
private def e05 := mkEdge 0 5 (by decide) (0, 1, 5) (by decide) (by decide)
private def e12 := mkEdge 1 2 (by decide) (0, 1, 2) (by decide) (by decide)
private def e13 := mkEdge 1 3 (by decide) (1, 3, 4) (by decide) (by decide)
private def e14 := mkEdge 1 4 (by decide) (1, 3, 4) (by decide) (by decide)
private def e15 := mkEdge 1 5 (by decide) (0, 1, 5) (by decide) (by decide)
private def e23 := mkEdge 2 3 (by decide) (0, 2, 3) (by decide) (by decide)
private def e24 := mkEdge 2 4 (by decide) (1, 2, 4) (by decide) (by decide)
private def e25 := mkEdge 2 5 (by decide) (2, 3, 5) (by decide) (by decide)
private def e34 := mkEdge 3 4 (by decide) (0, 3, 4) (by decide) (by decide)
private def e35 := mkEdge 3 5 (by decide) (1, 3, 5) (by decide) (by decide)
private def e45 := mkEdge 4 5 (by decide) (2, 4, 5) (by decide) (by decide)
private def e16 := mkEdge 1 6 (by decide) (1, 2, 6) (by decide) (by decide)
private def e18 := mkEdge 1 8 (by decide) (1, 3, 8) (by decide) (by decide)
private def e26 := mkEdge 2 6 (by decide) (1, 2, 6) (by decide) (by decide)
private def e27 := mkEdge 2 7 (by decide) (2, 6, 7) (by decide) (by decide)
private def e37 := mkEdge 3 7 (by decide) (2, 3, 7) (by decide) (by decide)
private def e38 := mkEdge 3 8 (by decide) (3, 7, 8) (by decide) (by decide)
private def e67 := mkEdge 6 7 (by decide) (2, 6, 7) (by decide) (by decide)
private def e68 := mkEdge 6 8 (by decide) (1, 6, 8) (by decide) (by decide)
private def e78 := mkEdge 7 8 (by decide) (3, 7, 8) (by decide) (by decide)
private def e9_10 := mkEdge 9 10 (by decide) (9, 10, 18) (by decide) (by decide)
private def e10_11 := mkEdge 10 11 (by decide) (10, 11, 18) (by decide) (by decide)
private def e11_12 := mkEdge 11 12 (by decide) (11, 12, 18) (by decide) (by decide)
private def e12_13 := mkEdge 12 13 (by decide) (12, 13, 18) (by decide) (by decide)
private def e13_14 := mkEdge 13 14 (by decide) (13, 14, 18) (by decide) (by decide)
private def e14_15 := mkEdge 14 15 (by decide) (14, 15, 18) (by decide) (by decide)
private def e15_16 := mkEdge 15 16 (by decide) (15, 16, 18) (by decide) (by decide)
private def e16_17 := mkEdge 16 17 (by decide) (16, 17, 18) (by decide) (by decide)
private def e9_17 := mkEdge 9 17 (by decide) (9, 17, 18) (by decide) (by decide)
private def e9_18 := mkEdge 9 18 (by decide) (9, 10, 18) (by decide) (by decide)
private def e10_18 := mkEdge 10 18 (by decide) (9, 10, 18) (by decide) (by decide)
private def e11_18 := mkEdge 11 18 (by decide) (10, 11, 18) (by decide) (by decide)
private def e12_18 := mkEdge 12 18 (by decide) (11, 12, 18) (by decide) (by decide)
private def e13_18 := mkEdge 13 18 (by decide) (12, 13, 18) (by decide) (by decide)
private def e14_18 := mkEdge 14 18 (by decide) (13, 14, 18) (by decide) (by decide)
private def e15_18 := mkEdge 15 18 (by decide) (14, 15, 18) (by decide) (by decide)
private def e16_18 := mkEdge 16 18 (by decide) (15, 16, 18) (by decide) (by decide)
private def e17_18 := mkEdge 17 18 (by decide) (16, 17, 18) (by decide) (by decide)
private def e69 := mkEdge 6 9 (by decide) (6, 7, 9) (by decide) (by decide)
private def e79 := mkEdge 7 9 (by decide) (6, 7, 9) (by decide) (by decide)
private def e7_10 := mkEdge 7 10 (by decide) (7, 9, 10) (by decide) (by decide)
private def e8_10 := mkEdge 8 10 (by decide) (7, 8, 10) (by decide) (by decide)
private def e8_11 := mkEdge 8 11 (by decide) (8, 10, 11) (by decide) (by decide)
private def e6_11 := mkEdge 6 11 (by decide) (6, 8, 11) (by decide) (by decide)
private def e6_12 := mkEdge 6 12 (by decide) (6, 11, 12) (by decide) (by decide)
private def e7_12 := mkEdge 7 12 (by decide) (6, 7, 12) (by decide) (by decide)
private def e7_13 := mkEdge 7 13 (by decide) (7, 12, 13) (by decide) (by decide)
private def e8_13 := mkEdge 8 13 (by decide) (7, 8, 13) (by decide) (by decide)
private def e8_14 := mkEdge 8 14 (by decide) (8, 13, 14) (by decide) (by decide)
private def e6_14 := mkEdge 6 14 (by decide) (6, 8, 14) (by decide) (by decide)
private def e6_15 := mkEdge 6 15 (by decide) (6, 14, 15) (by decide) (by decide)
private def e7_15 := mkEdge 7 15 (by decide) (6, 7, 15) (by decide) (by decide)
private def e7_16 := mkEdge 7 16 (by decide) (7, 15, 16) (by decide) (by decide)
private def e8_16 := mkEdge 8 16 (by decide) (7, 8, 16) (by decide) (by decide)
private def e8_17 := mkEdge 8 17 (by decide) (8, 16, 17) (by decide) (by decide)
private def e6_17 := mkEdge 6 17 (by decide) (6, 8, 17) (by decide) (by decide)

private lemma boundary_two_single (X : PreAbstractSimplicialComplex (Fin 19))
    (σ : X.Simplex 2) (a : ℤ) :
    simplicialBoundary X ℤ 1 (single σ a) =
      single (Simplex.face σ 0) a - single (Simplex.face σ 1) a + single (Simplex.face σ 2) a := by
  rw [simplicialBoundary_single, Fin.sum_univ_three]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, Fin.val_two,
    neg_one_sq]
  abel

private lemma boundary_two_single_triple (X : PreAbstractSimplicialComplex (Fin 19))
    {a b c : Fin 19} (hab : a < b) (hbc : b < c)
    (σ : X.Simplex 2) (hσ : σ.1 = {a, b, c})
    (ebc : X.Simplex 1) (hebc : ebc.1 = {b, c})
    (eac : X.Simplex 1) (heac : eac.1 = {a, c})
    (eab : X.Simplex 1) (heab : eab.1 = {a, b}) :
    simplicialBoundary X ℤ 1 (single σ 1) =
      single ebc 1 - single eac 1 + single eab 1 := by
  have hemb : Simplex.vertexEmbedding σ 0 = a ∧
      Simplex.vertexEmbedding σ 1 = b ∧ Simplex.vertexEmbedding σ 2 = c := by
    have h01 : Simplex.vertexEmbedding σ 0 < Simplex.vertexEmbedding σ 1 :=
      (Simplex.vertexEmbedding σ).strictMono (by decide)
    have h12 : Simplex.vertexEmbedding σ 1 < Simplex.vertexEmbedding σ 2 :=
      (Simplex.vertexEmbedding σ).strictMono (by decide)
    have h0m : Simplex.vertexEmbedding σ 0 ∈ ({a, b, c} : Finset (Fin 19)) :=
      hσ ▸ Simplex.vertexEmbedding_mem σ 0
    have h1m : Simplex.vertexEmbedding σ 1 ∈ ({a, b, c} : Finset (Fin 19)) :=
      hσ ▸ Simplex.vertexEmbedding_mem σ 1
    have h2m : Simplex.vertexEmbedding σ 2 ∈ ({a, b, c} : Finset (Fin 19)) :=
      hσ ▸ Simplex.vertexEmbedding_mem σ 2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h0m h1m h2m
    omega
  obtain ⟨hv0, hv1, hv2⟩ := hemb
  have hf0 : Simplex.face σ 0 = ebc := Subtype.ext (by
    change σ.1.erase (Simplex.vertexEmbedding σ 0) = ebc.1
    rw [hσ, hv0, hebc]
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; omega)
  have hf1 : Simplex.face σ 1 = eac := Subtype.ext (by
    change σ.1.erase (Simplex.vertexEmbedding σ 1) = eac.1
    rw [hσ, hv1, heac]
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; omega)
  have hf2 : Simplex.face σ 2 = eab := Subtype.ext (by
    change σ.1.erase (Simplex.vertexEmbedding σ 2) = eab.1
    rw [hσ, hv2, heab]
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; omega)
  rw [boundary_two_single, hf0, hf1, hf2]

private abbrev bd1 (σ : rp2MooreComplex.Simplex 2) (e₁ e₂ e₃ : rp2MooreComplex.Simplex 1) : Prop :=
  simplicialBoundary rp2MooreComplex ℤ 1 (single σ 1) = single e₁ 1 - single e₂ 1 + single e₃ 1

private lemma hbt1 : bd1 t1 e12 e02 e01 :=
  boundary_two_single_triple _ (by decide) (by decide) t1 rfl e12 rfl e02 rfl e01 rfl
private lemma hbt2 : bd1 t2 e23 e03 e02 :=
  boundary_two_single_triple _ (by decide) (by decide) t2 rfl e23 rfl e03 rfl e02 rfl
private lemma hbt3 : bd1 t3 e34 e04 e03 :=
  boundary_two_single_triple _ (by decide) (by decide) t3 rfl e34 rfl e04 rfl e03 rfl
private lemma hbt4 : bd1 t4 e34 e14 e13 :=
  boundary_two_single_triple _ (by decide) (by decide) t4 rfl e34 rfl e14 rfl e13 rfl
private lemma hbt5 : bd1 t5 e24 e14 e12 :=
  boundary_two_single_triple _ (by decide) (by decide) t5 rfl e24 rfl e14 rfl e12 rfl

private lemma hbs1 : bd1 s1 e15 e05 e01 :=
  boundary_two_single_triple _ (by decide) (by decide) s1 rfl e15 rfl e05 rfl e01 rfl
private lemma hbs2 : bd1 s2 e35 e15 e13 :=
  boundary_two_single_triple _ (by decide) (by decide) s2 rfl e35 rfl e15 rfl e13 rfl
private lemma hbs3 : bd1 s3 e35 e25 e23 :=
  boundary_two_single_triple _ (by decide) (by decide) s3 rfl e35 rfl e25 rfl e23 rfl
private lemma hbs4 : bd1 s4 e45 e25 e24 :=
  boundary_two_single_triple _ (by decide) (by decide) s4 rfl e45 rfl e25 rfl e24 rfl
private lemma hbs5 : bd1 s5 e45 e05 e04 :=
  boundary_two_single_triple _ (by decide) (by decide) s5 rfl e45 rfl e05 rfl e04 rfl

private lemma hba1 : bd1 a_1 e26 e16 e12 :=
  boundary_two_single_triple _ (by decide) (by decide) a_1 rfl e26 rfl e16 rfl e12 rfl
private lemma hba2 : bd1 a_2 e67 e27 e26 :=
  boundary_two_single_triple _ (by decide) (by decide) a_2 rfl e67 rfl e27 rfl e26 rfl
private lemma hba3 : bd1 a_3 e37 e27 e23 :=
  boundary_two_single_triple _ (by decide) (by decide) a_3 rfl e37 rfl e27 rfl e23 rfl
private lemma hba4 : bd1 a_4 e78 e38 e37 :=
  boundary_two_single_triple _ (by decide) (by decide) a_4 rfl e78 rfl e38 rfl e37 rfl
private lemma hba5 : bd1 a_5 e38 e18 e13 :=
  boundary_two_single_triple _ (by decide) (by decide) a_5 rfl e38 rfl e18 rfl e13 rfl
private lemma hba6 : bd1 a_6 e68 e18 e16 :=
  boundary_two_single_triple _ (by decide) (by decide) a_6 rfl e68 rfl e18 rfl e16 rfl

private lemma hbc0 : bd1 c0 e10_18 e9_18 e9_10 :=
  boundary_two_single_triple _ (by decide) (by decide) c0 rfl e10_18 rfl e9_18 rfl e9_10 rfl
private lemma hbc1 : bd1 c1 e11_18 e10_18 e10_11 :=
  boundary_two_single_triple _ (by decide) (by decide) c1 rfl e11_18 rfl e10_18 rfl e10_11 rfl
private lemma hbc2 : bd1 c2 e12_18 e11_18 e11_12 :=
  boundary_two_single_triple _ (by decide) (by decide) c2 rfl e12_18 rfl e11_18 rfl e11_12 rfl
private lemma hbc3 : bd1 c3 e13_18 e12_18 e12_13 :=
  boundary_two_single_triple _ (by decide) (by decide) c3 rfl e13_18 rfl e12_18 rfl e12_13 rfl
private lemma hbc4 : bd1 c4 e14_18 e13_18 e13_14 :=
  boundary_two_single_triple _ (by decide) (by decide) c4 rfl e14_18 rfl e13_18 rfl e13_14 rfl
private lemma hbc5 : bd1 c5 e15_18 e14_18 e14_15 :=
  boundary_two_single_triple _ (by decide) (by decide) c5 rfl e15_18 rfl e14_18 rfl e14_15 rfl
private lemma hbc6 : bd1 c6 e16_18 e15_18 e15_16 :=
  boundary_two_single_triple _ (by decide) (by decide) c6 rfl e16_18 rfl e15_18 rfl e15_16 rfl
private lemma hbc7 : bd1 c7 e17_18 e16_18 e16_17 :=
  boundary_two_single_triple _ (by decide) (by decide) c7 rfl e17_18 rfl e16_18 rfl e16_17 rfl
private lemma hbc8 : bd1 c8 e17_18 e9_18 e9_17 :=
  boundary_two_single_triple _ (by decide) (by decide) c8 rfl e17_18 rfl e9_18 rfl e9_17 rfl

private lemma hbu1 : bd1 u1 e79 e69 e67 :=
  boundary_two_single_triple _ (by decide) (by decide) u1 rfl e79 rfl e69 rfl e67 rfl
private lemma hbu2 : bd1 u2 e9_10 e7_10 e79 :=
  boundary_two_single_triple _ (by decide) (by decide) u2 rfl e9_10 rfl e7_10 rfl e79 rfl
private lemma hbu3 : bd1 u3 e8_10 e7_10 e78 :=
  boundary_two_single_triple _ (by decide) (by decide) u3 rfl e8_10 rfl e7_10 rfl e78 rfl
private lemma hbu4 : bd1 u4 e10_11 e8_11 e8_10 :=
  boundary_two_single_triple _ (by decide) (by decide) u4 rfl e10_11 rfl e8_11 rfl e8_10 rfl
private lemma hbu5 : bd1 u5 e8_11 e6_11 e68 :=
  boundary_two_single_triple _ (by decide) (by decide) u5 rfl e8_11 rfl e6_11 rfl e68 rfl
private lemma hbu6 : bd1 u6 e11_12 e6_12 e6_11 :=
  boundary_two_single_triple _ (by decide) (by decide) u6 rfl e11_12 rfl e6_12 rfl e6_11 rfl

private lemma hbv1 : bd1 v1 e7_12 e6_12 e67 :=
  boundary_two_single_triple _ (by decide) (by decide) v1 rfl e7_12 rfl e6_12 rfl e67 rfl
private lemma hbv2 : bd1 v2 e12_13 e7_13 e7_12 :=
  boundary_two_single_triple _ (by decide) (by decide) v2 rfl e12_13 rfl e7_13 rfl e7_12 rfl
private lemma hbv3 : bd1 v3 e8_13 e7_13 e78 :=
  boundary_two_single_triple _ (by decide) (by decide) v3 rfl e8_13 rfl e7_13 rfl e78 rfl
private lemma hbv4 : bd1 v4 e13_14 e8_14 e8_13 :=
  boundary_two_single_triple _ (by decide) (by decide) v4 rfl e13_14 rfl e8_14 rfl e8_13 rfl
private lemma hbv5 : bd1 v5 e8_14 e6_14 e68 :=
  boundary_two_single_triple _ (by decide) (by decide) v5 rfl e8_14 rfl e6_14 rfl e68 rfl
private lemma hbv6 : bd1 v6 e14_15 e6_15 e6_14 :=
  boundary_two_single_triple _ (by decide) (by decide) v6 rfl e14_15 rfl e6_15 rfl e6_14 rfl

private lemma hbr1 : bd1 r1 e7_15 e6_15 e67 :=
  boundary_two_single_triple _ (by decide) (by decide) r1 rfl e7_15 rfl e6_15 rfl e67 rfl
private lemma hbr2 : bd1 r2 e15_16 e7_16 e7_15 :=
  boundary_two_single_triple _ (by decide) (by decide) r2 rfl e15_16 rfl e7_16 rfl e7_15 rfl
private lemma hbr3 : bd1 r3 e8_16 e7_16 e78 :=
  boundary_two_single_triple _ (by decide) (by decide) r3 rfl e8_16 rfl e7_16 rfl e78 rfl
private lemma hbr4 : bd1 r4 e16_17 e8_17 e8_16 :=
  boundary_two_single_triple _ (by decide) (by decide) r4 rfl e16_17 rfl e8_17 rfl e8_16 rfl
private lemma hbr5 : bd1 r5 e8_17 e6_17 e68 :=
  boundary_two_single_triple _ (by decide) (by decide) r5 rfl e8_17 rfl e6_17 rfl e68 rfl
private lemma hbr6 : bd1 r6 e9_17 e6_17 e69 :=
  boundary_two_single_triple _ (by decide) (by decide) r6 rfl e9_17 rfl e6_17 rfl e69 rfl

private def wRP2 : SimplicialChain rp2MooreComplex ℤ 2 :=
  single t1 1 + single t2 1 + single t3 1 - single t4 1 + single t5 1 -
    single s1 1 - single s2 1 + single s3 1 - single s4 1 + single s5 1

private def wAnn : SimplicialChain rp2MooreComplex ℤ 2 :=
  single a_1 1 - single a_2 1 + single a_3 1 - single a_4 1 - single a_5 1 + single a_6 1

private def wDunce : SimplicialChain rp2MooreComplex ℤ 2 :=
  single c0 1 + single c1 1 + single c2 1 + single c3 1 + single c4 1 +
    single c5 1 + single c6 1 + single c7 1 - single c8 1 +
    single u1 1 - single u2 1 + single u3 1 - single u4 1 - single u5 1 - single u6 1 +
    single v1 1 - single v2 1 + single v3 1 - single v4 1 - single v5 1 - single v6 1 +
    single r1 1 - single r2 1 + single r3 1 - single r4 1 - single r5 1 + single r6 1

private def wMoore : SimplicialChain rp2MooreComplex ℤ 2 := (3 : ℤ) • wAnn + wDunce

private def z0 : SimplicialChain rp2MooreComplex ℤ 2 := (3 : ℤ) • wRP2 - (2 : ℤ) • wMoore

private lemma hbd_wRP2 : simplicialBoundary rp2MooreComplex ℤ 1 wRP2 =
    (2 : ℤ) • (single e23 1 - single e13 1 + single e12 1) := by
  simp only [wRP2, map_add, map_sub, hbt1, hbt2, hbt3, hbt4, hbt5,
    hbs1, hbs2, hbs3, hbs4, hbs5]
  abel

private lemma hbd_wAnn : simplicialBoundary rp2MooreComplex ℤ 1 wAnn =
    (single e23 1 - single e13 1 + single e12 1) -
      (single e78 1 - single e68 1 + single e67 1) := by
  simp only [wAnn, map_add, map_sub, hba1, hba2, hba3, hba4, hba5, hba6]
  abel

private lemma hbd_wDunce : simplicialBoundary rp2MooreComplex ℤ 1 wDunce =
    (3 : ℤ) • (single e78 1 - single e68 1 + single e67 1) := by
  simp only [wDunce, map_add, map_sub, hbc0, hbc1, hbc2, hbc3, hbc4, hbc5, hbc6, hbc7, hbc8,
    hbu1, hbu2, hbu3, hbu4, hbu5, hbu6, hbv1, hbv2, hbv3, hbv4, hbv5, hbv6,
    hbr1, hbr2, hbr3, hbr4, hbr5, hbr6]
  abel

private lemma hbd_wMoore : simplicialBoundary rp2MooreComplex ℤ 1 wMoore =
    (3 : ℤ) • (single e23 1 - single e13 1 + single e12 1) := by
  simp only [wMoore, map_add, map_smul, hbd_wAnn, hbd_wDunce]
  abel

private lemma hbd_z0 : simplicialBoundary rp2MooreComplex ℤ 1 z0 = 0 := by
  simp only [z0, map_sub, map_smul, hbd_wRP2, hbd_wMoore]
  abel

private def triList : List (rp2MooreComplex.Simplex 2) :=
  [t1, t2, t3, t4, t5, s1, s2, s3, s4, s5,
   a_1, a_2, a_3, a_4, a_5, a_6,
   c0, c1, c2, c3, c4, c5, c6, c7, c8,
   u1, u2, u3, u4, u5, u6,
   v1, v2, v3, v4, v5, v6,
   r1, r2, r3, r4, r5, r6]

private lemma mem_triList (τ : rp2MooreComplex.Simplex 2) : τ ∈ triList := by
  obtain ⟨η, ⟨_, t, ht, hsub⟩, hcard⟩ := τ
  have heq : η = t := by
    simp only [rp2MooreTriangleSet, List.mem_toFinset, List.mem_map] at ht
    obtain ⟨tr, htr, rfl⟩ := ht
    have hcard_tr : (tripleToFinset tr).card = 3 := by
      simp only [rp2MooreTriples, List.mem_cons, List.not_mem_nil, or_false] at htr
      rcases htr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl <;> decide
    exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard_tr, hcard])
  subst heq
  simp only [rp2MooreTriangleSet, List.mem_toFinset, List.mem_map, rp2MooreTriples,
    List.mem_cons, List.not_mem_nil, or_false] at ht
  obtain ⟨tr, htr, rfl⟩ := ht
  rcases htr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;>
    (simp only [triList, List.mem_cons, List.not_mem_nil, or_false, Subtype.ext_iff,
      t1, t2, t3, t4, t5, s1, s2, s3, s4, s5, a_1, a_2, a_3, a_4, a_5, a_6,
      c0, c1, c2, c3, c4, c5, c6, c7, c8, u1, u2, u3, u4, u5, u6,
      v1, v2, v3, v4, v5, v6, r1, r2, r3, r4, r5, r6, mkTri, tripleToFinset]
     simp only [true_or, or_true])

private lemma nodup_triList : triList.Nodup :=
  List.Nodup.of_map Subtype.val
    (by decide : (rp2MooreTriples.map tripleToFinset).Nodup)

private lemma sum_list_apply (L : List (rp2MooreComplex.Simplex 2)) (hnodup : L.Nodup)
    (c : SimplicialChain rp2MooreComplex ℤ 2) (τ : rp2MooreComplex.Simplex 2)
    (hmem : τ ∈ L) : (L.map (fun σ ↦ single σ (c σ))).sum τ = c τ := by
  induction L with
  | nil => simp at hmem
  | cons σ L ih =>
    rw [List.nodup_cons] at hnodup
    simp only [List.map_cons, List.sum_cons, Finsupp.add_apply]
    rcases List.mem_cons.mp hmem with rfl | hmemL
    · clear hmem ih
      have hzero : (L.map (fun s ↦ single s (c s))).sum τ = 0 := by
        induction L with
        | nil => simp
        | cons s L ihL =>
          rw [List.nodup_cons] at hnodup
          simp only [List.mem_cons, not_or] at hnodup
          simp only [List.map_cons, List.sum_cons, Finsupp.add_apply]
          have hne_s : s ≠ τ := Ne.symm hnodup.1.1
          rw [single_eq_of_ne hne_s.symm, zero_add]
          exact ihL ⟨hnodup.1.2, hnodup.2.2⟩
      rw [single_eq_same, hzero, add_zero]
    · have hne : σ ≠ τ := fun h ↦ hnodup.1 (h ▸ hmemL)
      rw [single_eq_of_ne hne.symm, zero_add]
      exact ih hnodup.2 hmemL

private lemma decomp2 (c : SimplicialChain rp2MooreComplex ℤ 2) :
    c = single t1 (c t1) + single t2 (c t2) + single t3 (c t3) + single t4 (c t4) +
      single t5 (c t5) + single s1 (c s1) + single s2 (c s2) + single s3 (c s3) +
      single s4 (c s4) + single s5 (c s5) + single a_1 (c a_1) + single a_2 (c a_2) +
      single a_3 (c a_3) + single a_4 (c a_4) + single a_5 (c a_5) + single a_6 (c a_6) +
      single c0 (c c0) + single c1 (c c1) + single c2 (c c2) + single c3 (c c3) +
      single c4 (c c4) + single c5 (c c5) + single c6 (c c6) + single c7 (c c7) +
      single c8 (c c8) + single u1 (c u1) + single u2 (c u2) + single u3 (c u3) +
      single u4 (c u4) + single u5 (c u5) + single u6 (c u6) + single v1 (c v1) +
      single v2 (c v2) + single v3 (c v3) + single v4 (c v4) + single v5 (c v5) +
      single v6 (c v6) + single r1 (c r1) + single r2 (c r2) + single r3 (c r3) +
      single r4 (c r4) + single r5 (c r5) + single r6 (c r6) := by
  ext τ
  have h1 := (sum_list_apply triList nodup_triList c τ (mem_triList τ)).symm
  simp only [triList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h1
  simp only [add_assoc] at h1 ⊢
  exact h1

private def ind (p q : Fin 19 × Fin 19) : ℤ := if p.1 = q.1 ∧ p.2 = q.2 then 1 else 0

private def edgeProj (q : Fin 19 × Fin 19) : SimplicialChain rp2MooreComplex ℤ 1 →ₗ[ℤ] ℤ :=
  Finsupp.lift ℤ ℤ (rp2MooreComplex.Simplex 1)
    (fun e ↦ if decide (e.1 = {q.1, q.2}) = true then 1 else 0)

private lemma edgeProj_single {a b : Fin 19} (hab : a < b) (e : rp2MooreComplex.Simplex 1)
    (he : e.1 = {a, b}) (q : Fin 19 × Fin 19) (hq : q.1 < q.2) :
    edgeProj q (single e (1 : ℤ)) = ind (a, b) q := by
  simp only [edgeProj, Finsupp.lift_apply, Finsupp.sum_single_index, zero_smul, one_smul, he, ind]
  by_cases hpq : a = q.1 ∧ b = q.2
  · rcases hpq with ⟨ha, hb⟩
    simp [ha, hb]
  · have hne : ({a, b} : Finset (Fin 19)) ≠ {q.1, q.2} := by
      intro hset
      rw [pair_eq_iff] at hset
      omega
    simp [hne, hpq]

private def triEdgeInd (a b c : Fin 19) (q : Fin 19 × Fin 19) : ℤ :=
  ind (b, c) q - ind (a, c) q + ind (a, b) q

private lemma cycle_edge_eq (z : SimplicialChain rp2MooreComplex ℤ 2)
    (hz : simplicialBoundary rp2MooreComplex ℤ 1 z = 0)
    (q : Fin 19 × Fin 19) (hq : q.1 < q.2) :
    z t1 * triEdgeInd 0 1 2 q + z t2 * triEdgeInd 0 2 3 q + z t3 * triEdgeInd 0 3 4 q +
    z t4 * triEdgeInd 1 3 4 q + z t5 * triEdgeInd 1 2 4 q + z s1 * triEdgeInd 0 1 5 q +
    z s2 * triEdgeInd 1 3 5 q + z s3 * triEdgeInd 2 3 5 q + z s4 * triEdgeInd 2 4 5 q +
    z s5 * triEdgeInd 0 4 5 q +
    z a_1 * triEdgeInd 1 2 6 q + z a_2 * triEdgeInd 2 6 7 q + z a_3 * triEdgeInd 2 3 7 q +
    z a_4 * triEdgeInd 3 7 8 q + z a_5 * triEdgeInd 1 3 8 q + z a_6 * triEdgeInd 1 6 8 q +
    z c0 * triEdgeInd 9 10 18 q + z c1 * triEdgeInd 10 11 18 q + z c2 * triEdgeInd 11 12 18 q +
    z c3 * triEdgeInd 12 13 18 q + z c4 * triEdgeInd 13 14 18 q + z c5 * triEdgeInd 14 15 18 q +
    z c6 * triEdgeInd 15 16 18 q + z c7 * triEdgeInd 16 17 18 q + z c8 * triEdgeInd 9 17 18 q +
    z u1 * triEdgeInd 6 7 9 q + z u2 * triEdgeInd 7 9 10 q + z u3 * triEdgeInd 7 8 10 q +
    z u4 * triEdgeInd 8 10 11 q + z u5 * triEdgeInd 6 8 11 q + z u6 * triEdgeInd 6 11 12 q +
    z v1 * triEdgeInd 6 7 12 q + z v2 * triEdgeInd 7 12 13 q + z v3 * triEdgeInd 7 8 13 q +
    z v4 * triEdgeInd 8 13 14 q + z v5 * triEdgeInd 6 8 14 q + z v6 * triEdgeInd 6 14 15 q +
    z r1 * triEdgeInd 6 7 15 q + z r2 * triEdgeInd 7 15 16 q + z r3 * triEdgeInd 7 8 16 q +
    z r4 * triEdgeInd 8 16 17 q + z r5 * triEdgeInd 6 8 17 q + z r6 * triEdgeInd 6 9 17 q = 0 := by
  have hz_exp := decomp2 z
  have hbd := congrArg (simplicialBoundary rp2MooreComplex ℤ 1) hz_exp
  rw [hz] at hbd
  have hsmul : ∀ (σ : rp2MooreComplex.Simplex 2),
      single σ (z σ) = z σ • single σ 1 := fun σ ↦ by
    rw [smul_single, smul_eq_mul, mul_one]
  rw [hsmul t1, hsmul t2, hsmul t3, hsmul t4, hsmul t5,
    hsmul s1, hsmul s2, hsmul s3, hsmul s4, hsmul s5,
    hsmul a_1, hsmul a_2, hsmul a_3, hsmul a_4, hsmul a_5, hsmul a_6,
    hsmul c0, hsmul c1, hsmul c2, hsmul c3, hsmul c4, hsmul c5, hsmul c6, hsmul c7, hsmul c8,
    hsmul u1, hsmul u2, hsmul u3, hsmul u4, hsmul u5, hsmul u6,
    hsmul v1, hsmul v2, hsmul v3, hsmul v4, hsmul v5, hsmul v6,
    hsmul r1, hsmul r2, hsmul r3, hsmul r4, hsmul r5, hsmul r6] at hbd
  simp only [map_add, map_smul, hbt1, hbt2, hbt3, hbt4, hbt5,
    hbs1, hbs2, hbs3, hbs4, hbs5, hba1, hba2, hba3, hba4, hba5, hba6,
    hbc0, hbc1, hbc2, hbc3, hbc4, hbc5, hbc6, hbc7, hbc8,
    hbu1, hbu2, hbu3, hbu4, hbu5, hbu6, hbv1, hbv2, hbv3, hbv4, hbv5, hbv6,
    hbr1, hbr2, hbr3, hbr4, hbr5, hbr6] at hbd
  let triBd (e₁ e₂ e₃ : rp2MooreComplex.Simplex 1) : SimplicialChain rp2MooreComplex ℤ 1 :=
    single e₁ 1 - single e₂ 1 + single e₃ 1
  let bdRP2 : SimplicialChain rp2MooreComplex ℤ 1 :=
    z t1 • triBd e12 e02 e01 + z t2 • triBd e23 e03 e02 +
    z t3 • triBd e34 e04 e03 + z t4 • triBd e34 e14 e13 +
    z t5 • triBd e24 e14 e12 + z s1 • triBd e15 e05 e01 +
    z s2 • triBd e35 e15 e13 + z s3 • triBd e35 e25 e23 +
    z s4 • triBd e45 e25 e24 + z s5 • triBd e45 e05 e04
  let bdAnn : SimplicialChain rp2MooreComplex ℤ 1 :=
    z a_1 • triBd e26 e16 e12 + z a_2 • triBd e67 e27 e26 +
    z a_3 • triBd e37 e27 e23 + z a_4 • triBd e78 e38 e37 +
    z a_5 • triBd e38 e18 e13 + z a_6 • triBd e68 e18 e16
  let bdCone : SimplicialChain rp2MooreComplex ℤ 1 :=
    z c0 • triBd e10_18 e9_18 e9_10 + z c1 • triBd e11_18 e10_18 e10_11 +
    z c2 • triBd e12_18 e11_18 e11_12 + z c3 • triBd e13_18 e12_18 e12_13 +
    z c4 • triBd e14_18 e13_18 e13_14 + z c5 • triBd e15_18 e14_18 e14_15 +
    z c6 • triBd e16_18 e15_18 e15_16 + z c7 • triBd e17_18 e16_18 e16_17 +
    z c8 • triBd e17_18 e9_18 e9_17
  let bdStripU : SimplicialChain rp2MooreComplex ℤ 1 :=
    z u1 • triBd e79 e69 e67 + z u2 • triBd e9_10 e7_10 e79 +
    z u3 • triBd e8_10 e7_10 e78 + z u4 • triBd e10_11 e8_11 e8_10 +
    z u5 • triBd e8_11 e6_11 e68 + z u6 • triBd e11_12 e6_12 e6_11
  let bdStripV : SimplicialChain rp2MooreComplex ℤ 1 :=
    z v1 • triBd e7_12 e6_12 e67 + z v2 • triBd e12_13 e7_13 e7_12 +
    z v3 • triBd e8_13 e7_13 e78 + z v4 • triBd e13_14 e8_14 e8_13 +
    z v5 • triBd e8_14 e6_14 e68 + z v6 • triBd e14_15 e6_15 e6_14
  let bdStripR : SimplicialChain rp2MooreComplex ℤ 1 :=
    z r1 • triBd e7_15 e6_15 e67 + z r2 • triBd e15_16 e7_16 e7_15 +
    z r3 • triBd e8_16 e7_16 e78 + z r4 • triBd e16_17 e8_17 e8_16 +
    z r5 • triBd e8_17 e6_17 e68 + z r6 • triBd e9_17 e6_17 e69
  have hbd_group : (0 : SimplicialChain rp2MooreComplex ℤ 1) =
      bdRP2 + bdAnn + bdCone + bdStripU + bdStripV + bdStripR := by
    dsimp only [bdRP2, bdAnn, bdCone, bdStripU, bdStripV, bdStripR, triBd]
    simp only [add_assoc] at hbd ⊢
    exact hbd
  have hproj_bdRP2 : edgeProj q bdRP2 =
      z t1 * triEdgeInd 0 1 2 q + z t2 * triEdgeInd 0 2 3 q + z t3 * triEdgeInd 0 3 4 q +
      z t4 * triEdgeInd 1 3 4 q + z t5 * triEdgeInd 1 2 4 q + z s1 * triEdgeInd 0 1 5 q +
      z s2 * triEdgeInd 1 3 5 q + z s3 * triEdgeInd 2 3 5 q + z s4 * triEdgeInd 2 4 5 q +
      z s5 * triEdgeInd 0 4 5 q := by
    simp only [bdRP2, triBd, triEdgeInd, map_add, map_sub, map_smul, smul_eq_mul,
      edgeProj_single (by decide) e01 rfl q hq, edgeProj_single (by decide) e02 rfl q hq,
      edgeProj_single (by decide) e03 rfl q hq, edgeProj_single (by decide) e04 rfl q hq,
      edgeProj_single (by decide) e05 rfl q hq, edgeProj_single (by decide) e12 rfl q hq,
      edgeProj_single (by decide) e13 rfl q hq, edgeProj_single (by decide) e14 rfl q hq,
      edgeProj_single (by decide) e15 rfl q hq, edgeProj_single (by decide) e23 rfl q hq,
      edgeProj_single (by decide) e24 rfl q hq, edgeProj_single (by decide) e25 rfl q hq,
      edgeProj_single (by decide) e34 rfl q hq, edgeProj_single (by decide) e35 rfl q hq,
      edgeProj_single (by decide) e45 rfl q hq]
  have hproj_bdAnn : edgeProj q bdAnn =
      z a_1 * triEdgeInd 1 2 6 q + z a_2 * triEdgeInd 2 6 7 q + z a_3 * triEdgeInd 2 3 7 q +
      z a_4 * triEdgeInd 3 7 8 q + z a_5 * triEdgeInd 1 3 8 q + z a_6 * triEdgeInd 1 6 8 q := by
    simp only [bdAnn, triBd, triEdgeInd, map_add, map_sub, map_smul, smul_eq_mul,
      edgeProj_single (by decide) e12 rfl q hq, edgeProj_single (by decide) e13 rfl q hq,
      edgeProj_single (by decide) e23 rfl q hq, edgeProj_single (by decide) e16 rfl q hq,
      edgeProj_single (by decide) e18 rfl q hq, edgeProj_single (by decide) e26 rfl q hq,
      edgeProj_single (by decide) e27 rfl q hq, edgeProj_single (by decide) e37 rfl q hq,
      edgeProj_single (by decide) e38 rfl q hq, edgeProj_single (by decide) e67 rfl q hq,
      edgeProj_single (by decide) e68 rfl q hq, edgeProj_single (by decide) e78 rfl q hq]
  have hproj_bdCone : edgeProj q bdCone =
      z c0 * triEdgeInd 9 10 18 q + z c1 * triEdgeInd 10 11 18 q + z c2 * triEdgeInd 11 12 18 q +
      z c3 * triEdgeInd 12 13 18 q + z c4 * triEdgeInd 13 14 18 q +
      z c5 * triEdgeInd 14 15 18 q + z c6 * triEdgeInd 15 16 18 q +
      z c7 * triEdgeInd 16 17 18 q + z c8 * triEdgeInd 9 17 18 q := by
    simp only [bdCone, triBd, triEdgeInd, map_add, map_sub, map_smul, smul_eq_mul,
      edgeProj_single (by decide) e9_10 rfl q hq, edgeProj_single (by decide) e10_11 rfl q hq,
      edgeProj_single (by decide) e11_12 rfl q hq, edgeProj_single (by decide) e12_13 rfl q hq,
      edgeProj_single (by decide) e13_14 rfl q hq, edgeProj_single (by decide) e14_15 rfl q hq,
      edgeProj_single (by decide) e15_16 rfl q hq, edgeProj_single (by decide) e16_17 rfl q hq,
      edgeProj_single (by decide) e9_17 rfl q hq, edgeProj_single (by decide) e9_18 rfl q hq,
      edgeProj_single (by decide) e10_18 rfl q hq, edgeProj_single (by decide) e11_18 rfl q hq,
      edgeProj_single (by decide) e12_18 rfl q hq, edgeProj_single (by decide) e13_18 rfl q hq,
      edgeProj_single (by decide) e14_18 rfl q hq, edgeProj_single (by decide) e15_18 rfl q hq,
      edgeProj_single (by decide) e16_18 rfl q hq, edgeProj_single (by decide) e17_18 rfl q hq]
  have hproj_bdStripU : edgeProj q bdStripU =
      z u1 * triEdgeInd 6 7 9 q + z u2 * triEdgeInd 7 9 10 q + z u3 * triEdgeInd 7 8 10 q +
      z u4 * triEdgeInd 8 10 11 q + z u5 * triEdgeInd 6 8 11 q + z u6 * triEdgeInd 6 11 12 q := by
    simp only [bdStripU, triBd, triEdgeInd, map_add, map_sub, map_smul, smul_eq_mul,
      edgeProj_single (by decide) e67 rfl q hq, edgeProj_single (by decide) e68 rfl q hq,
      edgeProj_single (by decide) e78 rfl q hq, edgeProj_single (by decide) e9_10 rfl q hq,
      edgeProj_single (by decide) e10_11 rfl q hq, edgeProj_single (by decide) e11_12 rfl q hq,
      edgeProj_single (by decide) e69 rfl q hq, edgeProj_single (by decide) e79 rfl q hq,
      edgeProj_single (by decide) e7_10 rfl q hq, edgeProj_single (by decide) e8_10 rfl q hq,
      edgeProj_single (by decide) e8_11 rfl q hq, edgeProj_single (by decide) e6_11 rfl q hq,
      edgeProj_single (by decide) e6_12 rfl q hq]
  have hproj_bdStripV : edgeProj q bdStripV =
      z v1 * triEdgeInd 6 7 12 q + z v2 * triEdgeInd 7 12 13 q + z v3 * triEdgeInd 7 8 13 q +
      z v4 * triEdgeInd 8 13 14 q + z v5 * triEdgeInd 6 8 14 q + z v6 * triEdgeInd 6 14 15 q := by
    simp only [bdStripV, triBd, triEdgeInd, map_add, map_sub, map_smul, smul_eq_mul,
      edgeProj_single (by decide) e67 rfl q hq, edgeProj_single (by decide) e68 rfl q hq,
      edgeProj_single (by decide) e78 rfl q hq, edgeProj_single (by decide) e12_13 rfl q hq,
      edgeProj_single (by decide) e13_14 rfl q hq, edgeProj_single (by decide) e14_15 rfl q hq,
      edgeProj_single (by decide) e6_12 rfl q hq, edgeProj_single (by decide) e7_12 rfl q hq,
      edgeProj_single (by decide) e7_13 rfl q hq, edgeProj_single (by decide) e8_13 rfl q hq,
      edgeProj_single (by decide) e8_14 rfl q hq, edgeProj_single (by decide) e6_14 rfl q hq,
      edgeProj_single (by decide) e6_15 rfl q hq]
  have hproj_bdStripR : edgeProj q bdStripR =
      z r1 * triEdgeInd 6 7 15 q + z r2 * triEdgeInd 7 15 16 q + z r3 * triEdgeInd 7 8 16 q +
      z r4 * triEdgeInd 8 16 17 q + z r5 * triEdgeInd 6 8 17 q + z r6 * triEdgeInd 6 9 17 q := by
    simp only [bdStripR, triBd, triEdgeInd, map_add, map_sub, map_smul, smul_eq_mul,
      edgeProj_single (by decide) e67 rfl q hq, edgeProj_single (by decide) e68 rfl q hq,
      edgeProj_single (by decide) e78 rfl q hq, edgeProj_single (by decide) e15_16 rfl q hq,
      edgeProj_single (by decide) e16_17 rfl q hq, edgeProj_single (by decide) e9_17 rfl q hq,
      edgeProj_single (by decide) e69 rfl q hq, edgeProj_single (by decide) e6_15 rfl q hq,
      edgeProj_single (by decide) e7_15 rfl q hq, edgeProj_single (by decide) e7_16 rfl q hq,
      edgeProj_single (by decide) e8_16 rfl q hq, edgeProj_single (by decide) e8_17 rfl q hq,
      edgeProj_single (by decide) e6_17 rfl q hq]
  have h := congrArg (edgeProj q) hbd_group
  simp only [map_zero, map_add, hproj_bdRP2, hproj_bdAnn, hproj_bdCone,
    hproj_bdStripU, hproj_bdStripV, hproj_bdStripR] at h
  simp only [add_assoc] at h ⊢
  exact h.symm

private lemma cycle_rel_rp2 (z : SimplicialChain rp2MooreComplex ℤ 2)
    (hz : simplicialBoundary rp2MooreComplex ℤ 1 z = 0) :
    z t2 = z t1 ∧ z t3 = z t1 ∧ z t4 = -z t1 ∧ z t5 = z t1 ∧
    z s1 = -z t1 ∧ z s2 = -z t1 ∧ z s3 = z t1 ∧ z s4 = -z t1 ∧ z s5 = z t1 := by
  have he02 := cycle_edge_eq z hz (0, 2) (by decide)
  have he03 := cycle_edge_eq z hz (0, 3) (by decide)
  have he34 := cycle_edge_eq z hz (3, 4) (by decide)
  have he14 := cycle_edge_eq z hz (1, 4) (by decide)
  have he01 := cycle_edge_eq z hz (0, 1) (by decide)
  have he05 := cycle_edge_eq z hz (0, 5) (by decide)
  have he45 := cycle_edge_eq z hz (4, 5) (by decide)
  have he25 := cycle_edge_eq z hz (2, 5) (by decide)
  have he35 := cycle_edge_eq z hz (3, 5) (by decide)
  simp only [triEdgeInd, ind] at he02 he03 he34 he14 he01 he05 he45 he25 he35
  norm_num at he02 he03 he34 he14 he01 he05 he45 he25 he35
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

private lemma cycle_rel_ann (z : SimplicialChain rp2MooreComplex ℤ 2)
    (hz : simplicialBoundary rp2MooreComplex ℤ 1 z = 0) :
    z a_2 = -z a_1 ∧ z a_3 = z a_1 ∧ z a_4 = -z a_1 ∧ z a_5 = -z a_1 ∧ z a_6 = z a_1 := by
  have he26 := cycle_edge_eq z hz (2, 6) (by decide)
  have he27 := cycle_edge_eq z hz (2, 7) (by decide)
  have he37 := cycle_edge_eq z hz (3, 7) (by decide)
  have he38 := cycle_edge_eq z hz (3, 8) (by decide)
  have he18 := cycle_edge_eq z hz (1, 8) (by decide)
  simp only [triEdgeInd, ind] at he26 he27 he37 he38 he18
  norm_num at he26 he27 he37 he38 he18
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

private lemma cycle_rel_cone (z : SimplicialChain rp2MooreComplex ℤ 2)
    (hz : simplicialBoundary rp2MooreComplex ℤ 1 z = 0) :
    z c1 = z c0 ∧ z c2 = z c0 ∧ z c3 = z c0 ∧ z c4 = z c0 ∧
    z c5 = z c0 ∧ z c6 = z c0 ∧ z c7 = z c0 ∧ z c8 = -z c0 := by
  have he10_18 := cycle_edge_eq z hz (10, 18) (by decide)
  have he11_18 := cycle_edge_eq z hz (11, 18) (by decide)
  have he12_18 := cycle_edge_eq z hz (12, 18) (by decide)
  have he13_18 := cycle_edge_eq z hz (13, 18) (by decide)
  have he14_18 := cycle_edge_eq z hz (14, 18) (by decide)
  have he15_18 := cycle_edge_eq z hz (15, 18) (by decide)
  have he16_18 := cycle_edge_eq z hz (16, 18) (by decide)
  have he17_18 := cycle_edge_eq z hz (17, 18) (by decide)
  simp only [triEdgeInd, ind] at he10_18 he11_18 he12_18 he13_18 he14_18 he15_18 he16_18 he17_18
  norm_num at he10_18 he11_18 he12_18 he13_18 he14_18 he15_18 he16_18 he17_18
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

private lemma cycle_rel_strips1 (z : SimplicialChain rp2MooreComplex ℤ 2)
    (hz : simplicialBoundary rp2MooreComplex ℤ 1 z = 0) :
    z c0 = z u1 ∧ z u2 = -z u1 ∧ z u3 = z u1 ∧ z u4 = -z u1 ∧
    z u5 = -z u1 ∧ z u6 = -z u1 ∧ z v1 = z u1 ∧ z v2 = -z u1 ∧ z v3 = z u1 := by
  have he79 := cycle_edge_eq z hz (7, 9) (by decide)
  have he7_10 := cycle_edge_eq z hz (7, 10) (by decide)
  have he8_10 := cycle_edge_eq z hz (8, 10) (by decide)
  have he8_11 := cycle_edge_eq z hz (8, 11) (by decide)
  have he6_11 := cycle_edge_eq z hz (6, 11) (by decide)
  have he6_12 := cycle_edge_eq z hz (6, 12) (by decide)
  have he7_12 := cycle_edge_eq z hz (7, 12) (by decide)
  have he7_13 := cycle_edge_eq z hz (7, 13) (by decide)
  have he9_10 := cycle_edge_eq z hz (9, 10) (by decide)
  have he11_12 := cycle_edge_eq z hz (11, 12) (by decide)
  simp only [triEdgeInd, ind]
    at he79 he7_10 he8_10 he8_11 he6_11 he6_12 he7_12 he7_13 he9_10 he11_12
  norm_num
    at he79 he7_10 he8_10 he8_11 he6_11 he6_12 he7_12 he7_13 he9_10 he11_12
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

private lemma cycle_rel_strips2 (z : SimplicialChain rp2MooreComplex ℤ 2)
    (hz : simplicialBoundary rp2MooreComplex ℤ 1 z = 0) :
    z v4 = -z u1 ∧ z v5 = -z u1 ∧ z v6 = -z u1 ∧
    z r1 = z u1 ∧ z r2 = -z u1 ∧ z r3 = z u1 ∧ z r4 = -z u1 ∧ z r5 = -z u1 ∧
    z r6 = z u1 := by
  have hc8 := (cycle_rel_cone z hz).2.2.2.2.2.2.2
  have hc0 := (cycle_rel_strips1 z hz).1
  have he8_13 := cycle_edge_eq z hz (8, 13) (by decide)
  have he8_14 := cycle_edge_eq z hz (8, 14) (by decide)
  have he6_14 := cycle_edge_eq z hz (6, 14) (by decide)
  have he6_15 := cycle_edge_eq z hz (6, 15) (by decide)
  have he7_15 := cycle_edge_eq z hz (7, 15) (by decide)
  have he7_16 := cycle_edge_eq z hz (7, 16) (by decide)
  have he8_16 := cycle_edge_eq z hz (8, 16) (by decide)
  have he8_17 := cycle_edge_eq z hz (8, 17) (by decide)
  have he6_17 := cycle_edge_eq z hz (6, 17) (by decide)
  have he14_15 := cycle_edge_eq z hz (14, 15) (by decide)
  have he9_17 := cycle_edge_eq z hz (9, 17) (by decide)
  simp only [triEdgeInd, ind]
    at he8_13 he8_14 he6_14 he6_15 he7_15 he7_16 he8_16 he8_17 he6_17 he14_15 he9_17
  norm_num
    at he8_13 he8_14 he6_14 he6_15 he7_15 he7_16 he8_16 he8_17 he6_17 he14_15 he9_17
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

private lemma cycle_rel_gluing (z : SimplicialChain rp2MooreComplex ℤ 2)
    (hz : simplicialBoundary rp2MooreComplex ℤ 1 z = 0) :
    z a_1 = 3 * z u1 ∧ 2 * z t1 + z a_1 = 0 := by
  have ht5 := (cycle_rel_rp2 z hz).2.2.2.1
  have ha2 := (cycle_rel_ann z hz).1
  have hv1 := (cycle_rel_strips1 z hz).2.2.2.2.2.2.1
  have hr1 := (cycle_rel_strips2 z hz).2.2.2.1
  have he67 := cycle_edge_eq z hz (6, 7) (by decide)
  have he12 := cycle_edge_eq z hz (1, 2) (by decide)
  simp only [triEdgeInd, ind] at he67 he12
  norm_num at he67 he12
  refine ⟨?_, ?_⟩ <;> omega

private lemma eval_wRP2_vals :
    wRP2 t1 = 1 ∧ wRP2 t2 = 1 ∧ wRP2 t3 = 1 ∧ wRP2 t4 = -1 ∧ wRP2 t5 = 1 ∧
    wRP2 s1 = -1 ∧ wRP2 s2 = -1 ∧ wRP2 s3 = 1 ∧ wRP2 s4 = -1 ∧ wRP2 s5 = 1 := by
  have hsingle_val : ∀ (σ τ : rp2MooreComplex.Simplex 2) (v : ℤ),
      single σ v τ = if σ.1 = τ.1 then v else 0 := fun σ τ v ↦ by
    simp only [single_apply, Subtype.ext_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [wRP2, Finsupp.add_apply, Finsupp.sub_apply, hsingle_val]
     dsimp only [t1, t2, t3, t4, t5, s1, s2, s3, s4, s5, mkTri]
     decide)

private lemma eval_wMoore_vals :
    (wMoore a_1 = 3 ∧ wMoore a_2 = -3 ∧ wMoore a_3 = 3 ∧
      wMoore a_4 = -3 ∧ wMoore a_5 = -3 ∧ wMoore a_6 = 3) ∧
    (wMoore c0 = 1 ∧ wMoore c1 = 1 ∧ wMoore c2 = 1 ∧ wMoore c3 = 1 ∧ wMoore c4 = 1 ∧
      wMoore c5 = 1 ∧ wMoore c6 = 1 ∧ wMoore c7 = 1 ∧ wMoore c8 = -1 ∧
      wMoore u1 = 1 ∧ wMoore u2 = -1 ∧ wMoore u3 = 1 ∧ wMoore u4 = -1 ∧ wMoore u5 = -1 ∧
      wMoore u6 = -1 ∧ wMoore v1 = 1 ∧ wMoore v2 = -1 ∧ wMoore v3 = 1 ∧ wMoore v4 = -1 ∧
      wMoore v5 = -1 ∧ wMoore v6 = -1 ∧ wMoore r1 = 1 ∧ wMoore r2 = -1 ∧ wMoore r3 = 1 ∧
      wMoore r4 = -1 ∧ wMoore r5 = -1 ∧ wMoore r6 = 1) := by
  have hsingle_val : ∀ (σ τ : rp2MooreComplex.Simplex 2) (v : ℤ),
      single σ v τ = if σ.1 = τ.1 then v else 0 := fun σ τ v ↦ by
    simp only [single_apply, Subtype.ext_iff]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    (simp only [wMoore, wAnn, wDunce, Finsupp.add_apply, Finsupp.sub_apply,
       Finsupp.smul_apply, smul_eq_mul, hsingle_val]
     dsimp only [t1, t2, t3, t4, t5, s1, s2, s3, s4, s5,
       a_1, a_2, a_3, a_4, a_5, a_6, c0, c1, c2, c3, c4, c5, c6, c7, c8,
       u1, u2, u3, u4, u5, u6, v1, v2, v3, v4, v5, v6, r1, r2, r3, r4, r5, r6, mkTri]
     decide)

private lemma mem_of_cycle_rel_rp2 (A : PreAbstractSimplicialComplex (Fin 19))
    (hle : A ≤ rp2MooreComplex) (a1 : SimplicialChain A ℤ 2)
    (hz1 : simplicialBoundary rp2MooreComplex ℤ 1 (subcomplexChainIncl hle ℤ 2 a1 - wRP2) = 0)
    (τ : rp2MooreComplex.Simplex 2)
    (htri : τ = t1 ∨ τ = t2 ∨ τ = t3 ∨ τ = t4 ∨ τ = t5 ∨
      τ = s1 ∨ τ = s2 ∨ τ = s3 ∨ τ = s4 ∨ τ = s5) : τ.1 ∈ A := by
  by_contra hnotA
  have ha1_0 := subcomplexChainIncl_apply_of_notMem hle ℤ a1 hnotA
  have hrp2 := cycle_rel_rp2 _ hz1
  have hgl := cycle_rel_gluing _ hz1
  have hv1 := eval_wRP2_vals
  rcases htri with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [Finsupp.sub_apply, ha1_0, zero_sub] at hrp2 hgl; omega)

private lemma mem_of_cycle_rel_ann (A : PreAbstractSimplicialComplex (Fin 19))
    (hle : A ≤ rp2MooreComplex) (a2 : SimplicialChain A ℤ 2)
    (hz2 : simplicialBoundary rp2MooreComplex ℤ 1 (subcomplexChainIncl hle ℤ 2 a2 - wMoore) = 0)
    (τ : rp2MooreComplex.Simplex 2)
    (htri : τ = a_1 ∨ τ = a_2 ∨ τ = a_3 ∨ τ = a_4 ∨ τ = a_5 ∨ τ = a_6) : τ.1 ∈ A := by
  by_contra hnotA
  have ha2_0 := subcomplexChainIncl_apply_of_notMem hle ℤ a2 hnotA
  have hann := cycle_rel_ann _ hz2
  have hgl := cycle_rel_gluing _ hz2
  have hv2 := eval_wMoore_vals.1
  rcases htri with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [Finsupp.sub_apply, ha2_0, zero_sub] at hann hgl; omega)

private lemma mem_of_cycle_rel_cone (A : PreAbstractSimplicialComplex (Fin 19))
    (hle : A ≤ rp2MooreComplex) (a2 : SimplicialChain A ℤ 2)
    (hz2 : simplicialBoundary rp2MooreComplex ℤ 1 (subcomplexChainIncl hle ℤ 2 a2 - wMoore) = 0)
    (τ : rp2MooreComplex.Simplex 2)
    (htri : τ = c0 ∨ τ = c1 ∨ τ = c2 ∨ τ = c3 ∨ τ = c4 ∨ τ = c5 ∨ τ = c6 ∨ τ = c7 ∨ τ = c8) :
    τ.1 ∈ A := by
  by_contra hnotA
  have ha2_0 := subcomplexChainIncl_apply_of_notMem hle ℤ a2 hnotA
  have hcone := cycle_rel_cone _ hz2
  have hs1 := (cycle_rel_strips1 _ hz2).1
  have hgl := cycle_rel_gluing _ hz2
  have hv2 := eval_wMoore_vals.2
  rcases htri with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [Finsupp.sub_apply, ha2_0, zero_sub] at hcone hs1 hgl; omega)

private lemma mem_of_cycle_rel_strips1 (A : PreAbstractSimplicialComplex (Fin 19))
    (hle : A ≤ rp2MooreComplex) (a2 : SimplicialChain A ℤ 2)
    (hz2 : simplicialBoundary rp2MooreComplex ℤ 1 (subcomplexChainIncl hle ℤ 2 a2 - wMoore) = 0)
    (τ : rp2MooreComplex.Simplex 2)
    (htri : τ = u1 ∨ τ = u2 ∨ τ = u3 ∨ τ = u4 ∨ τ = u5 ∨ τ = u6 ∨ τ = v1 ∨ τ = v2 ∨ τ = v3) :
    τ.1 ∈ A := by
  by_contra hnotA
  have ha2_0 := subcomplexChainIncl_apply_of_notMem hle ℤ a2 hnotA
  have hs1 := cycle_rel_strips1 _ hz2
  have hgl := cycle_rel_gluing _ hz2
  have hv2 := eval_wMoore_vals.2
  rcases htri with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [Finsupp.sub_apply, ha2_0, zero_sub] at hs1 hgl; omega)

private lemma mem_of_cycle_rel_strips2 (A : PreAbstractSimplicialComplex (Fin 19))
    (hle : A ≤ rp2MooreComplex) (a2 : SimplicialChain A ℤ 2)
    (hz2 : simplicialBoundary rp2MooreComplex ℤ 1 (subcomplexChainIncl hle ℤ 2 a2 - wMoore) = 0)
    (τ : rp2MooreComplex.Simplex 2)
    (htri : τ = v4 ∨ τ = v5 ∨ τ = v6 ∨ τ = r1 ∨ τ = r2 ∨ τ = r3 ∨ τ = r4 ∨ τ = r5 ∨ τ = r6) :
    τ.1 ∈ A := by
  by_contra hnotA
  have ha2_0 := subcomplexChainIncl_apply_of_notMem hle ℤ a2 hnotA
  have hs2 := cycle_rel_strips2 _ hz2
  have hgl := cycle_rel_gluing _ hz2
  have hv2 := eval_wMoore_vals.2
  rcases htri with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [Finsupp.sub_apply, ha2_0, zero_sub] at hs2 hgl; omega)

private lemma mem_of_cycle_rel (A : PreAbstractSimplicialComplex (Fin 19))
    (hle : A ≤ rp2MooreComplex) (a1 a2 : SimplicialChain A ℤ 2)
    (hz1 : simplicialBoundary rp2MooreComplex ℤ 1 (subcomplexChainIncl hle ℤ 2 a1 - wRP2) = 0)
    (hz2 : simplicialBoundary rp2MooreComplex ℤ 1 (subcomplexChainIncl hle ℤ 2 a2 - wMoore) = 0)
    (τ : rp2MooreComplex.Simplex 2) : τ.1 ∈ A := by
  have htri := mem_triList τ
  simp only [triList, List.mem_cons, List.not_mem_nil, or_false] at htri
  rcases htri with h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    solve
    | (apply mem_of_cycle_rel_rp2 A hle a1 hz1; rw [h]; decide)
    | (apply mem_of_cycle_rel_ann A hle a2 hz2; rw [h]; decide)
    | (apply mem_of_cycle_rel_cone A hle a2 hz2; rw [h]; decide)
    | (apply mem_of_cycle_rel_strips1 A hle a2 hz2; rw [h]; decide)
    | (apply mem_of_cycle_rel_strips2 A hle a2 hz2; rw [h]; decide)

/-- Counterexample to Theorem 7.4 over arbitrary PIDs:
over `k = ℤ` and in dimension `n = 2`, the `19`-vertex simplicial complex
`X = ℝP²_6 ∪_{S¹} M_3` admits no `2`-spanning complex. Its primitive integral `2`-cycle
`z₀ = 3 w_{ℝP²} - 2 w_{M_3}` has nonzero coefficients in `{±2, ±3, ±6}` (never `±1`),
so no triangle of `X` can be omitted from a `2`-spanning complex over `ℤ`. -/
theorem not_exists_twoSpanningComplex_over_int :
    ¬ ∃ A : PreAbstractSimplicialComplex (Fin 19),
      IsNSpanningComplex rp2MooreComplex ℤ 2 A := by
  rintro ⟨A, hA⟩
  have lift_bd : ∀ w : SimplicialChain rp2MooreComplex ℤ 2,
      ∃ a : SimplicialChain A ℤ 2,
        simplicialBoundary rp2MooreComplex ℤ 1 (subcomplexChainIncl hA.le ℤ 2 a) =
          simplicialBoundary rp2MooreComplex ℤ 1 w := by
    intro w
    have hmem : simplicialBoundary rp2MooreComplex ℤ 1 w ∈
        Submodule.map (subcomplexChainIncl hA.le ℤ 1) (boundarySubmodule A ℤ 1) := by
      rw [hA.boundary_pred_range_eq]
      exact ⟨w, rfl⟩
    obtain ⟨_, ⟨a, rfl⟩, ha⟩ := hmem
    have hcomm := congrFun (congrArg DFunLike.coe
      (simplicialBoundary_comp_subcomplexChainIncl hA.le ℤ 1)) a
    refine ⟨a, ?_⟩
    change (simplicialBoundary rp2MooreComplex ℤ 1 ∘ₗ subcomplexChainIncl hA.le ℤ 2) a = _
    rw [hcomm, LinearMap.comp_apply, ha]
  obtain ⟨a1, ha1⟩ := lift_bd wRP2
  obtain ⟨a2, ha2⟩ := lift_bd wMoore
  have hz1 : simplicialBoundary rp2MooreComplex ℤ 1
      (subcomplexChainIncl hA.le ℤ 2 a1 - wRP2) = 0 := by
    simp only [map_sub, ha1, sub_self]
  have hz2 : simplicialBoundary rp2MooreComplex ℤ 1
      (subcomplexChainIncl hA.le ℤ 2 a2 - wMoore) = 0 := by
    simp only [map_sub, ha2, sub_self]
  have hall_in_A : ∀ τ : rp2MooreComplex.Simplex 2, τ.1 ∈ A :=
    mem_of_cycle_rel A hA.le a1 a2 hz1 hz2
  let mkTriA : ∀ (τ : rp2MooreComplex.Simplex 2), A.Simplex 2 :=
    fun τ ↦ ⟨τ.1, ⟨hall_in_A τ, τ.2.2⟩⟩
  have hmkTriA_inj : Function.Injective mkTriA := fun _ _ h ↦
    Subtype.ext (congrArg (Subtype.val : A.Simplex 2 → Finset (Fin 19)) h)
  let zA : SimplicialChain A ℤ 2 := z0.mapDomain mkTriA
  have hincl_zA : subcomplexChainIncl hA.le ℤ 2 zA = z0 := by
    dsimp only [zA]
    rw [subcomplexChainIncl_def, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
    have hcomp : Simplex.mapOfLE hA.le ∘ mkTriA = id := funext fun _ ↦ rfl
    rw [hcomp, Finsupp.mapDomain_id]
  have hcomm_zA := congrFun (congrArg DFunLike.coe
    (simplicialBoundary_comp_subcomplexChainIncl hA.le ℤ 1)) zA
  have hbd_zA : simplicialBoundary A ℤ 1 zA = 0 := by
    apply subcomplexChainIncl_injective hA.le ℤ 1
    change (subcomplexChainIncl hA.le ℤ 1 ∘ₗ simplicialBoundary A ℤ 1) zA = _
    rw [← hcomm_zA, LinearMap.comp_apply, hincl_zA, hbd_z0, map_zero]
  have hzA_zero : zA = 0 := hA.boundary_injective (hbd_zA.trans (map_zero _).symm)
  have hcoeff_t1 := congrFun (congrArg DFunLike.coe hzA_zero) (mkTriA t1)
  have hval : z0.mapDomain mkTriA (mkTriA t1) = z0 t1 :=
    Finsupp.mapDomain_apply' Set.univ z0 (Set.subset_univ _) hmkTriA_inj.injOn (Set.mem_univ t1)
  dsimp only [zA] at hcoeff_t1
  rw [hval, Finsupp.zero_apply] at hcoeff_t1
  have hsingle_val : ∀ (σ τ : rp2MooreComplex.Simplex 2) (v : ℤ),
      single σ v τ = if σ.1 = τ.1 then v else 0 := fun σ τ v ↦ by
    simp only [single_apply, Subtype.ext_iff]
  simp only [z0, wRP2, wMoore, wAnn, wDunce, Finsupp.add_apply, Finsupp.sub_apply,
    Finsupp.smul_apply, smul_eq_mul, hsingle_val] at hcoeff_t1
  dsimp only [t1, t2, t3, t4, t5, s1, s2, s3, s4, s5,
    a_1, a_2, a_3, a_4, a_5, a_6, c0, c1, c2, c3, c4, c5, c6, c7, c8,
    u1, u2, u3, u4, u5, u6, v1, v2, v3, v4, v5, v6, r1, r2, r3, r4, r5, r6,
    mkTri] at hcoeff_t1
  revert hcoeff_t1
  decide

end CounterexampleOverInt

end Papers.arxiv_2312_00235
