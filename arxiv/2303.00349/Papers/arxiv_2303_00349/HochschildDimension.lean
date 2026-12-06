module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanbo Li, Zeren Zheng, "Derivations and
   Hochschild cohomology of zigzag algebras", arXiv:2303.00349v1,
   https://arxiv.org/abs/2303.00349. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Homological.HochschildCohomology.BimoduleCohomology
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2303_00349.DerivationCharacterization
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Derivation Dimension on Trees and First Hochschild Cohomology of Zigzag Algebras

Section 4 (derivation dimension on trees, inner derivation dimension, first Hochschild cohomology
of zigzag algebras, and type-$A_n$ benchmarks) of Yanbo Li and Zeren Zheng, *"Derivations and
Hochschild cohomology of zigzag algebras"* (`arXiv:2303.00349v1`), proved under standard Lean
axioms with zero external megatheorems.

## Main declarations

- `typeA2Adj01`, `typeA2OrderedBasis`, `derivationMatrixTypeA2`, `toMatrix_derivation_typeA2`,
  `derivationTypeA2EquivQuad`, `finrank_derivationLieAlgebra_typeA2`,
  `finrank_derivationLieAlgebra_of_card_eq_two`: $|\Gamma_0| = 2$ base case and $6 \times 6$
  matrix representation on `(e⁰, e¹, α⁰¹, α¹⁰, c⁰, c¹)`.
- `exists_leaf_of_isTree`, `isTree_induce_ne_of_degree_eq_one`, `derivation_leaf_vertexIdem`,
  `derivation_leaf_cycleGen`, `derivation_leaf_arrowGen_in`, `derivation_leaf_arrowGen_out`,
  `derivationDeleteLeafEquiv`, `finrank_derivationLieAlgebra_delete_leaf`,
  `finrank_derivationLieAlgebra_of_isTree`: leaf deletion and $\dim_K \mathrm{Der}(Z(\Gamma)) =
  3 |\Gamma_0| - 2$ for trees.
- `ker_innerDerivation_eq_center`, `innerDerivationsEquivQuotCenter`,
  `finrank_innerDerivations_eq_sub_center`, `finrank_innerDerivations_zigzagAlgebra`,
  `finrank_innerDerivations_zigzagAlgebra_edges`: $\dim_K \mathrm{IDer}(\mathcal{A}) =
  \dim_K \mathcal{A} - \dim_K C(\mathcal{A})$ and $\dim_K \mathrm{IDer}(Z(\Gamma)) =
  |Q_0| + |Q_1| - 1$.
- `card_totalArrow_of_isTree`, `finrank_derQuotIDer_zigzagAlgebra_of_isTree`,
  `finrank_hochschild_zero_zigzagAlgebra`, `finrank_hochschild_one_zigzagAlgebra`,
  `finrank_hochschild_one_boundQuiver_of_isTree`, `finrank_hochschild_zero_typeAZigzagAlgebra`,
  `finrank_hochschild_one_typeAZigzagAlgebra`, `intendedDomain_typeA3_zigzag_benchmark`:
  $\dim_K \mathrm{HH}^1(Z(\Gamma), Z(\Gamma)) = 1$ for finite trees with $|\Gamma_0| > 1$.

## Source correspondence

Section 4 of `main.tex` (`arXiv:2303.00349v1`), under standard
Lean axioms: Lemma 3.3 (`\label{3.3}`, `main.tex:269-311`) in `typeA2Adj01`–
`finrank_derivationLieAlgebra_of_isTree`; display (3.10) (`main.tex:313-316`) in
`ker_innerDerivation_eq_center`–`finrank_innerDerivations_eq_sub_center`; Lemma 3.4 (`\label{3.4}`,
`main.tex:320-322`) in `finrank_innerDerivations_zigzagAlgebra` and
`finrank_innerDerivations_zigzagAlgebra_edges`; Theorem 3.5 (`\label{3.5}`, `main.tex:326-333`) in
`card_totalArrow_of_isTree`–`finrank_hochschild_one_boundQuiver_of_isTree`; Remark (2)
(`main.tex:347-348`) in `finrank_hochschild_zero_typeAZigzagAlgebra`,
`finrank_hochschild_one_typeAZigzagAlgebra`, and `intendedDomain_typeA3_zigzag_benchmark`.

## Formalization Notes

In the proof of Lemma 3.3 (`main.tex:278-306`), minor coefficient transcription typos do not
affect the 4-parameter base dimension or 3-parameter leaf-extension dimension: (1) row 6 col 3 of
$A$ (`main.tex:285`) writes $0$ for $t^1_{21}$ (`toMatrix_derivation_typeA2`); (2) leaf-deletion
items (1), (2), (4) (`main.tex:293, 295, 299`) write $-t^n_{\cdot}$ for $t^n_{\cdot} =
-t^{n-1}_{\cdot}$, $c^{n-1}$ for $c^n$ in $\Theta(c^n)$, and swap signs on $c^{n-1}, c^n$ in
$\Theta(\alpha^{n,n-1})$.
-/

public section

namespace Papers.arxiv_2303_00349

open TauCeti PaperLib

section BaseCaseCardTwo

/-- The unique forward adjacency `0 ~ 1` in `SimpleGraph.pathGraph 2`. -/
theorem typeA2Adj01 : (SimpleGraph.pathGraph 2).Adj 0 1 := typeAAdj (n := 2) 0

private def typeA2BasisIndexEquiv :
    Fin 6 ≃ Fin 2 ⊕ (SimpleGraph.pathGraph 2).Dart ⊕ Fin 2 where
  toFun | 0 => .inl 0 | 1 => .inl 1 | 2 => .inr (.inl ⟨(1, 0), typeA2Adj01.symm⟩)
        | 3 => .inr (.inl ⟨(0, 1), typeA2Adj01⟩) | 4 => .inr (.inr 0) | 5 => .inr (.inr 1)
  invFun | .inl 0 => 0 | .inl 1 => 1 | .inr (.inl d) => if d.fst = 1 then 2 else 3
         | .inr (.inr 0) => 4 | .inr (.inr 1) => 5
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by
    rcases x with i | (⟨⟨u, v⟩, h⟩ | i)
    · fin_cases i <;> rfl
    · have hne : u ≠ v := h.ne; fin_cases u <;> fin_cases v <;> simp_all
    · fin_cases i <;> rfl

/-- Ordered $K$-basis `(e⁰, e¹, α⁰¹, α¹⁰, c⁰, c¹)` of `TypeAZigzagAlgebra K 2` on `Fin 6`. -/
noncomputable def typeA2OrderedBasis (K : Type*) [CommRing K] :
    Module.Basis (Fin 6) K (TypeAZigzagAlgebra K 2) :=
  (zigzagAlgebraBasis K (SimpleGraph.pathGraph 2)).reindex typeA2BasisIndexEquiv.symm

@[simp] theorem typeA2OrderedBasis_zero (K : Type*) [CommRing K] :
    typeA2OrderedBasis K 0 = vertexIdem K (SimpleGraph.pathGraph 2) 0 := by
  simp [typeA2OrderedBasis, typeA2BasisIndexEquiv, vertexIdem_def]
@[simp] theorem typeA2OrderedBasis_one (K : Type*) [CommRing K] :
    typeA2OrderedBasis K 1 = vertexIdem K (SimpleGraph.pathGraph 2) 1 := by
  simp [typeA2OrderedBasis, typeA2BasisIndexEquiv, vertexIdem_def]
@[simp] theorem typeA2OrderedBasis_two (K : Type*) [CommRing K] :
    typeA2OrderedBasis K 2 = arrowGen K (SimpleGraph.pathGraph 2) typeA2Adj01 := by
  simp [typeA2OrderedBasis, typeA2BasisIndexEquiv, arrowGen_def]
@[simp] theorem typeA2OrderedBasis_three (K : Type*) [CommRing K] :
    typeA2OrderedBasis K 3 = arrowGen K (SimpleGraph.pathGraph 2) typeA2Adj01.symm := by
  simp [typeA2OrderedBasis, typeA2BasisIndexEquiv, arrowGen_def]
@[simp] theorem typeA2OrderedBasis_four (K : Type*) [CommRing K] :
    typeA2OrderedBasis K 4 = cycleGen K (SimpleGraph.pathGraph 2) 0 := by
  simp [typeA2OrderedBasis, typeA2BasisIndexEquiv, cycleGen_def]
@[simp] theorem typeA2OrderedBasis_five (K : Type*) [CommRing K] :
    typeA2OrderedBasis K 5 = cycleGen K (SimpleGraph.pathGraph 2) 1 := by
  simp [typeA2OrderedBasis, typeA2BasisIndexEquiv, cycleGen_def]

/-- Explicit $6 \times 6$ matrix of a derivation of `TypeAZigzagAlgebra K 2` with respect to the
ordered basis `(e⁰, e¹, α⁰¹, α¹⁰, c⁰, c¹)` in terms of `(t12, t21, d12, d21)`. -/
def derivationMatrixTypeA2 {K : Type*} [CommRing K] (t12 t21 d12 d21 : K) :
    Matrix (Fin 6) (Fin 6) K :=
  Matrix.of
    ![![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0],
      ![t12, -t12, d12, 0, 0, 0], ![t21, -t21, 0, d21, 0, 0],
      ![0, 0, -t21, -t12, d12 + d21, 0], ![0, 0, t21, t12, 0, d12 + d21]]

private theorem repr_typeA2_fin (K : Type*) [CommRing K] (x : TypeAZigzagAlgebra K 2)
    (i : Fin 6) :
    (typeA2OrderedBasis K).repr x i =
      match i with
      | 0 => vertexCoord K (SimpleGraph.pathGraph 2) 0 x
      | 1 => vertexCoord K (SimpleGraph.pathGraph 2) 1 x
      | 2 => arrowCoord K (SimpleGraph.pathGraph 2) typeA2Adj01 x
      | 3 => arrowCoord K (SimpleGraph.pathGraph 2) typeA2Adj01.symm x
      | 4 => cycleCoord K (SimpleGraph.pathGraph 2) 0 x
      | 5 => cycleCoord K (SimpleGraph.pathGraph 2) 1 x := by
  have hx := ((typeA2OrderedBasis K).sum_repr x).symm
  rw [Fin.sum_univ_six] at hx
  have hv01 :=
    vertexCoord_vertexIdem_of_ne K (SimpleGraph.pathGraph 2) (i := 0) (j := 1) (by decide)
  have hv10 :=
    vertexCoord_vertexIdem_of_ne K (SimpleGraph.pathGraph 2) (i := 1) (j := 0) (by decide)
  have ha01 := arrowCoord_arrowGen_of_ne K (SimpleGraph.pathGraph 2) typeA2Adj01 typeA2Adj01.symm
    (Or.inl (by decide))
  have ha10 := arrowCoord_arrowGen_of_ne K (SimpleGraph.pathGraph 2) typeA2Adj01.symm typeA2Adj01
    (Or.inl (by decide))
  have hc01 :=
    cycleCoord_cycleGen_of_ne K (SimpleGraph.pathGraph 2) (i := 0) (j := 1) (by decide)
  have hc10 :=
    cycleCoord_cycleGen_of_ne K (SimpleGraph.pathGraph 2) (i := 1) (j := 0) (by decide)
  fin_cases i
  · simpa [hv01] using (congrArg (vertexCoord K (SimpleGraph.pathGraph 2) 0) hx).symm
  · simpa [hv10] using (congrArg (vertexCoord K (SimpleGraph.pathGraph 2) 1) hx).symm
  · simpa [ha01] using (congrArg (arrowCoord K (SimpleGraph.pathGraph 2) typeA2Adj01) hx).symm
  · simpa [ha10] using
      (congrArg (arrowCoord K (SimpleGraph.pathGraph 2) typeA2Adj01.symm) hx).symm
  · simpa [hc01] using (congrArg (cycleCoord K (SimpleGraph.pathGraph 2) 0) hx).symm
  · simpa [hc10] using (congrArg (cycleCoord K (SimpleGraph.pathGraph 2) 1) hx).symm

private theorem typeA2_derivation_vertexIdem (K : Type*) [CommRing K]
    (D : derivationLieAlgebra K (TypeAZigzagAlgebra K 2)) (v : Fin 2) :
    (D : Module.End K (TypeAZigzagAlgebra K 2))
      (vertexIdem K (SimpleGraph.pathGraph 2) v) =
      arrowCoord K (SimpleGraph.pathGraph 2) typeA2Adj01
        ((D : Module.End K (TypeAZigzagAlgebra K 2))
          (vertexIdem K (SimpleGraph.pathGraph 2) v)) •
        arrowGen K (SimpleGraph.pathGraph 2) typeA2Adj01 +
      arrowCoord K (SimpleGraph.pathGraph 2) typeA2Adj01.symm
        ((D : Module.End K (TypeAZigzagAlgebra K 2))
          (vertexIdem K (SimpleGraph.pathGraph 2) v)) •
        arrowGen K (SimpleGraph.pathGraph 2) typeA2Adj01.symm := by
  have ha01 := arrowCoord_arrowGen_of_ne K (SimpleGraph.pathGraph 2) typeA2Adj01 typeA2Adj01.symm
    (Or.inl (by decide))
  have ha10 := arrowCoord_arrowGen_of_ne K (SimpleGraph.pathGraph 2) typeA2Adj01.symm typeA2Adj01
    (Or.inl (by decide))
  refine ext_coords K (SimpleGraph.pathGraph 2) (fun r ↦ ?_) (fun {a b} hadj ↦ ?_) (fun r ↦ ?_)
  · simp [vertexCoord_derivation_vertexIdem K (SimpleGraph.pathGraph 2) D.2 r v]
  · have hne : a ≠ b := hadj.ne
    fin_cases a <;> fin_cases b
    · contradiction
    · simp [ha01]
    · simp [ha10]
    · contradiction
  · simp [cycleCoord_derivation_vertexIdem K (SimpleGraph.pathGraph 2) D.2 r v]

/-- Every derivation $D$ of `TypeAZigzagAlgebra K 2` has matrix `derivationMatrixTypeA2` in the
ordered basis `(e⁰, e¹, α⁰¹, α¹⁰, c⁰, c¹)`. -/
theorem toMatrix_derivation_typeA2 (K : Type*) [CommRing K]
    (D : derivationLieAlgebra K (TypeAZigzagAlgebra K 2)) :
    LinearMap.toMatrix (typeA2OrderedBasis K) (typeA2OrderedBasis K)
      (D : Module.End K (TypeAZigzagAlgebra K 2)) =
      derivationMatrixTypeA2
        (arrowCoord K (SimpleGraph.pathGraph 2) typeA2Adj01
          ((D : Module.End K (TypeAZigzagAlgebra K 2))
            (vertexIdem K (SimpleGraph.pathGraph 2) 0)))
        (arrowCoord K (SimpleGraph.pathGraph 2) typeA2Adj01.symm
          ((D : Module.End K (TypeAZigzagAlgebra K 2))
            (vertexIdem K (SimpleGraph.pathGraph 2) 0)))
        (arrowCoord K (SimpleGraph.pathGraph 2) typeA2Adj01
          ((D : Module.End K (TypeAZigzagAlgebra K 2))
            (arrowGen K (SimpleGraph.pathGraph 2) typeA2Adj01)))
        (arrowCoord K (SimpleGraph.pathGraph 2) typeA2Adj01.symm
          ((D : Module.End K (TypeAZigzagAlgebra K 2))
            (arrowGen K (SimpleGraph.pathGraph 2) typeA2Adj01.symm))) := by
  have hskew01 := arrowCoord_derivation_vertexIdem_eq_neg K (SimpleGraph.pathGraph 2) D.2
    typeA2Adj01
  have hskew10 := eq_neg_of_add_eq_zero_left
    (arrowCoord_derivation_vertexIdem_add_eq_zero K (SimpleGraph.pathGraph 2) D.2
      typeA2Adj01.symm)
  have he0 := typeA2_derivation_vertexIdem K D 0
  have he1 := typeA2_derivation_vertexIdem K D 1
  have ha01 := derivation_arrowGen_eq K (SimpleGraph.pathGraph 2) D.2 typeA2Adj01
  have ha10 := derivation_arrowGen_eq K (SimpleGraph.pathGraph 2) D.2 typeA2Adj01.symm
  have hc0 := derivation_cycleGen_eq K (SimpleGraph.pathGraph 2) D.2 typeA2Adj01
  have hc1 := derivation_cycleGen_eq K (SimpleGraph.pathGraph 2) D.2 typeA2Adj01.symm
  have hc01 := cycleCoord_cycleGen_of_ne K (SimpleGraph.pathGraph 2) (i := 0) (j := 1) (by decide)
  have hc10 := cycleCoord_cycleGen_of_ne K (SimpleGraph.pathGraph 2) (i := 1) (j := 0) (by decide)
  have ha_ne1 := arrowCoord_arrowGen_of_ne K (SimpleGraph.pathGraph 2) typeA2Adj01
    typeA2Adj01.symm (Or.inl (by decide))
  have ha_ne2 := arrowCoord_arrowGen_of_ne K (SimpleGraph.pathGraph 2) typeA2Adj01.symm
    typeA2Adj01 (Or.inl (by decide))
  ext i j
  rw [LinearMap.toMatrix_apply, repr_typeA2_fin]
  fin_cases j
  · rw [Fin.zero_eta, typeA2OrderedBasis_zero, he0]
    fin_cases i <;> simp [derivationMatrixTypeA2, ha_ne1, ha_ne2]
  · rw [Fin.mk_one, typeA2OrderedBasis_one, he1, hskew01, hskew10]
    fin_cases i <;> simp [derivationMatrixTypeA2, ha_ne1, ha_ne2]
  · rw [show (⟨2, by omega⟩ : Fin 6) = 2 from rfl, typeA2OrderedBasis_two, ha01, hskew10]
    fin_cases i <;> simp [derivationMatrixTypeA2, ha_ne2, hc01, hc10]
  · rw [show (⟨3, by omega⟩ : Fin 6) = 3 from rfl, typeA2OrderedBasis_three, ha10, hskew01]
    fin_cases i <;> simp [derivationMatrixTypeA2, ha_ne1, hc01, hc10]
  · rw [show (⟨4, by omega⟩ : Fin 6) = 4 from rfl, typeA2OrderedBasis_four, hc0]
    fin_cases i <;> simp [derivationMatrixTypeA2, hc10]
  · rw [show (⟨5, by omega⟩ : Fin 6) = 5 from rfl, typeA2OrderedBasis_five, hc1]
    fin_cases i <;> simp [derivationMatrixTypeA2, hc01]
    ring

private def boolFunLinearEquiv (K : Type*) [CommRing K] : (Bool → K) ≃ₗ[K] K × K where
  toFun f := (f true, f false)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p b := if b then p.1 else p.2
  left_inv f := funext fun b ↦ by cases b <;> rfl
  right_inv _ := rfl

/-- Explicit $K$-linear isomorphism `Der_K(Z(A_2)) ≃ₗ[K] K × K × K × K` parametrizing the
4-dimensional derivation space of `TypeAZigzagAlgebra K 2`. -/
noncomputable def derivationTypeA2EquivQuad (K : Type*) [CommRing K] :
    derivationLieAlgebra K (TypeAZigzagAlgebra K 2) ≃ₗ[K] K × K × K × K := by
  classical
  let hconn : (SimpleGraph.pathGraph 2).Connected := (isTree_pathGraph_of_one_le (by omega)).1
  let d01 : (SimpleGraph.pathGraph 2).Dart := ⟨(0, 1), typeA2Adj01⟩
  let d10 : (SimpleGraph.pathGraph 2).Dart := ⟨(1, 0), typeA2Adj01.symm⟩
  let e01 : (SimpleGraph.pathGraph 2).edgeSet :=
    ⟨s(0, 1), (SimpleGraph.pathGraph 2).mem_edgeSet.mpr typeA2Adj01⟩
  have hdartEquiv : (SimpleGraph.pathGraph 2).Dart ≃ Bool :=
    { toFun := fun d ↦ decide (d.fst = 0), invFun := fun b ↦ if b then d01 else d10
      left_inv := fun ⟨⟨u, v⟩, h⟩ ↦ by
        have hne : u ≠ v := h.ne; fin_cases u <;> fin_cases v <;> simp_all [d01, d10]
      right_inv := fun b ↦ by cases b <;> rfl }
  have : Unique (SimpleGraph.pathGraph 2).edgeSet :=
    { default := e01
      uniq := fun ⟨s, hs⟩ ↦ by
        induction s using Sym2.ind with | _ u v =>
        have hadj := (SimpleGraph.pathGraph 2).mem_edgeSet.mp hs
        have hne : u ≠ v := hadj.ne
        fin_cases u <;> fin_cases v <;> simp_all [e01, Sym2.eq_swap] }
  let eDart := (LinearEquiv.funCongrLeft K K hdartEquiv.symm).trans (boolFunLinearEquiv K)
  let eEdge := LinearEquiv.funUnique (SimpleGraph.pathGraph 2).edgeSet K K
  exact (derivationEquivParamSpace K hconn).trans
    ((eDart.prodCongr (eEdge.prodCongr (LinearEquiv.refl K K))).trans
      { toFun := fun p ↦ (p.1.1, p.1.2, p.2.1, p.2.2), map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl, invFun := fun q ↦ ((q.1, q.2.1), (q.2.2.1, q.2.2.2))
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl })

/-- Base case on `TypeAZigzagAlgebra K 2`: $\dim_K \mathrm{Der}_K(Z(A_2)) = 4$. -/
theorem finrank_derivationLieAlgebra_typeA2 (K : Type*) [CommRing K] [Nontrivial K] :
    Module.finrank K (derivationLieAlgebra K (TypeAZigzagAlgebra K 2)) = 4 := by
  let b1 : Module.Basis Unit K K := Module.Basis.singleton Unit K
  let b4 := (b1.prod (b1.prod (b1.prod b1))).map (derivationTypeA2EquivQuad K).symm
  rw [Module.finrank_eq_card_basis b4]; decide

/-- Base case for any finite tree $\Gamma$ on two vertices:
$\dim_K \mathrm{Der}_K(Z(\Gamma)) = 4$. -/
theorem finrank_derivationLieAlgebra_of_card_eq_two (K : Type*) [CommRing K] [Nontrivial K]
    {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.IsTree) (hcard : Fintype.card V = 2) :
    Module.finrank K (derivationLieAlgebra K (zigzagAlgebra K G)) = 4 := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hedge := hG.card_edgeFinset
  rw [finrank_derivationLieAlgebra_zigzagAlgebra K hG.connected]; omega

end BaseCaseCardTwo

section TreeLeafDeletion

/-- Every finite tree on at least two vertices has a leaf of degree $1$. -/
theorem exists_leaf_of_isTree {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsTree) : ∃ v : V, G.degree v = 1 :=
  hG.exists_vert_degree_one_of_nontrivial

private theorem card_induce_ne {V : Type*} [Fintype V] (v : V) [Fintype {w : V | w ≠ v}] :
    Fintype.card {w : V | w ≠ v} = Fintype.card V - 1 := by
  classical
  rw [Fintype.card_of_finset' (Finset.univ.erase v)
    (fun w ↦ by simp [Finset.mem_erase, Finset.mem_univ, and_true]),
    Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]

/-- Deleting a leaf $v$ (`G.degree v = 1`) from a finite tree on at least three vertices yields a
tree on a nontrivial vertex set with one fewer edge. -/
theorem isTree_induce_ne_of_degree_eq_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsTree) (hcard : 3 ≤ Fintype.card V) {v : V}
    [Fintype (G.induce {w : V | w ≠ v}).edgeSet] (hv : G.degree v = 1) :
    (G.induce {w : V | w ≠ v}).IsTree ∧ Nontrivial {w : V | w ≠ v} ∧
      (G.induce {w : V | w ≠ v}).edgeFinset.card + 1 = G.edgeFinset.card := by
  classical
  have hTree' : (G.induce {w : V | w ≠ v}).IsTree :=
    ⟨hG.connected.induce_compl_singleton_of_degree_eq_one hv, hG.isAcyclic.induce {v}ᶜ⟩
  have hcardSub : Fintype.card {w : V | w ≠ v} = Fintype.card V - 1 := card_induce_ne v
  have hNontriv : Nontrivial {w : V | w ≠ v} :=
    Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hedge' := hTree'.card_edgeFinset
  have hedge := hG.card_edgeFinset
  refine ⟨hTree', hNontriv, ?_⟩
  omega

/-- Action of a derivation $\Theta$ on the leaf idempotent $e^v$ when $u$ is the unique neighbor
of $v$: $\Theta(e^v) = (-t^u_{uv}) \alpha^{uv} + (-t^u_{vu}) \alpha^{vu}$. -/
theorem derivation_leaf_vertexIdem (K : Type*) [CommRing K] {V : Type*} [Finite V]
    {G : SimpleGraph V} {Θ : Module.End K (zigzagAlgebra K G)}
    (hΘ : Θ ∈ derivationLieAlgebra K (zigzagAlgebra K G)) {u v : V} (huv : G.Adj u v)
    (huniq : ∀ w : V, G.Adj v w → w = u) :
    Θ (vertexIdem K G v) =
      (-arrowCoord K G huv (Θ (vertexIdem K G u))) • arrowGen K G huv +
        (-arrowCoord K G huv.symm (Θ (vertexIdem K G u))) • arrowGen K G huv.symm := by
  refine ext_coords K G (fun r ↦ ?_) (fun {a b} hadj ↦ ?_) (fun r ↦ ?_)
  · simp [vertexCoord_derivation_vertexIdem K G hΘ r v]
  · by_cases hav : a = v
    · subst hav; obtain rfl := huniq b hadj
      simp [arrowCoord_arrowGen_of_ne K G huv.symm huv (Or.inl huv.ne.symm),
        eq_neg_of_add_eq_zero_left (arrowCoord_derivation_vertexIdem_add_eq_zero K G hΘ huv.symm)]
    · by_cases hbv : b = v
      · subst hbv; obtain rfl := huniq a hadj.symm
        simp [arrowCoord_arrowGen_of_ne K G huv huv.symm (Or.inl huv.ne),
          arrowCoord_derivation_vertexIdem_eq_neg K G hΘ huv]
      · simp [arrowCoord_derivation_vertexIdem_of_ne K G hΘ hadj hav hbv,
          arrowCoord_arrowGen_of_ne K G hadj huv (Or.inr hbv),
          arrowCoord_arrowGen_of_ne K G hadj huv.symm (Or.inl hav)]
  · simp [cycleCoord_derivation_vertexIdem K G hΘ r v]

/-- Action of a derivation $\Theta$ on the leaf cycle $c^v$ along $u \sim v$:
$\Theta(c^v) = (t^{uv}_{uv} + t^{vu}_{vu}) c^v$. -/
theorem derivation_leaf_cycleGen (K : Type*) [CommRing K] {V : Type*} [Finite V]
    {G : SimpleGraph V} {Θ : Module.End K (zigzagAlgebra K G)}
    (hΘ : Θ ∈ derivationLieAlgebra K (zigzagAlgebra K G)) {u v : V} (huv : G.Adj u v) :
    Θ (cycleGen K G v) =
      (arrowCoord K G huv (Θ (arrowGen K G huv)) +
        arrowCoord K G huv.symm (Θ (arrowGen K G huv.symm))) • cycleGen K G v := by
  rw [derivation_cycleGen_eq K G hΘ huv.symm, add_comm]

/-- Action of a derivation $\Theta$ on the incoming leaf arrow $\alpha^{uv}$:
$\Theta(\alpha^{uv}) = t^{uv}_{uv} \alpha^{uv} - t^u_{vu} c^u + t^u_{vu} c^v$. -/
theorem derivation_leaf_arrowGen_in (K : Type*) [CommRing K] {V : Type*} [Finite V]
    {G : SimpleGraph V} {Θ : Module.End K (zigzagAlgebra K G)}
    (hΘ : Θ ∈ derivationLieAlgebra K (zigzagAlgebra K G)) {u v : V} (huv : G.Adj u v) :
    Θ (arrowGen K G huv) =
      arrowCoord K G huv (Θ (arrowGen K G huv)) • arrowGen K G huv +
        (-arrowCoord K G huv.symm (Θ (vertexIdem K G u))) • cycleGen K G u +
        arrowCoord K G huv.symm (Θ (vertexIdem K G u)) • cycleGen K G v := by
  conv_lhs => rw [derivation_arrowGen_eq K G hΘ huv]
  rw [eq_neg_of_add_eq_zero_left (arrowCoord_derivation_vertexIdem_add_eq_zero K G hΘ huv.symm)]

/-- Action of a derivation $\Theta$ on the outgoing leaf arrow $\alpha^{vu}$:
$\Theta(\alpha^{vu}) = t^{vu}_{vu} \alpha^{vu} - t^u_{uv} c^u + t^u_{uv} c^v$. -/
theorem derivation_leaf_arrowGen_out (K : Type*) [CommRing K] {V : Type*} [Finite V]
    {G : SimpleGraph V} {Θ : Module.End K (zigzagAlgebra K G)}
    (hΘ : Θ ∈ derivationLieAlgebra K (zigzagAlgebra K G)) {u v : V} (huv : G.Adj u v) :
    Θ (arrowGen K G huv.symm) =
      arrowCoord K G huv.symm (Θ (arrowGen K G huv.symm)) • arrowGen K G huv.symm +
        (-arrowCoord K G huv (Θ (vertexIdem K G u))) • cycleGen K G u +
        arrowCoord K G huv (Θ (vertexIdem K G u)) • cycleGen K G v := by
  conv_lhs => rw [derivation_arrowGen_eq K G hΘ huv.symm]
  rw [arrowCoord_derivation_vertexIdem_eq_neg K G hΘ huv]; abel

private noncomputable def dartSplitLeafEquiv {V : Type*} {G : SimpleGraph V} {u v : V}
    (huv : G.Adj u v) (huniq : ∀ w : V, G.Adj v w → w = u) :
    G.Dart ≃ (G.induce {w : V | w ≠ v}).Dart ⊕ Bool := by
  classical
  refine
    { toFun := fun d ↦
        if hfst : d.fst = v then .inr false
        else if hsnd : d.snd = v then .inr true else .inl ⟨(⟨d.fst, hfst⟩, ⟨d.snd, hsnd⟩), d.adj⟩
      invFun := fun | .inl d' => ⟨(d'.fst.1, d'.snd.1), d'.adj⟩ | .inr true => ⟨(u, v), huv⟩
                    | .inr false => ⟨(v, u), huv.symm⟩
      left_inv := fun d ↦ by
        by_cases hfst : d.fst = v
        · have hsnd : d.snd = u := huniq d.snd (hfst ▸ d.adj)
          simp only [hfst, ↓reduceDIte]
          exact SimpleGraph.Dart.ext _ _ (Prod.ext hfst.symm hsnd.symm)
        · by_cases hsnd : d.snd = v
          · have hfst' : d.fst = u := huniq d.fst (hsnd ▸ d.adj.symm)
            simp only [hfst, hsnd, ↓reduceDIte]
            exact SimpleGraph.Dart.ext _ _ (Prod.ext hfst'.symm hsnd.symm)
          · simp [hfst, hsnd]
      right_inv := fun x ↦ by
        rcases x with d' | b
        · have h1 : d'.fst.1 ≠ v := d'.fst.2; have h2 : d'.snd.1 ≠ v := d'.snd.2; simp [h1, h2]
        · cases b <;> simp [huv.ne] }

private noncomputable def edgeSplitLeafEquiv {V : Type*} {G : SimpleGraph V} {u v : V}
    (huv : G.Adj u v) (huniq : ∀ w : V, G.Adj v w → w = u) :
    G.edgeSet ≃ Option (G.induce {w : V | w ≠ v}).edgeSet := by
  classical
  refine
    { toFun := fun e ↦
        if hv : v ∈ (e.1 : Sym2 V) then none
        else some ⟨Sym2.pmap (fun w hw ↦ (⟨w, hw⟩ : {w : V | w ≠ v})) e.1
          (fun w hw hEq ↦ hv (hEq ▸ hw)), by
            rcases e with ⟨s, hs⟩; induction s using Sym2.ind with | _ a b =>
            exact G.mem_edgeSet.mp hs⟩
      invFun := fun
        | none => ⟨s(u, v), G.mem_edgeSet.mpr huv⟩
        | some e' => ⟨Sym2.map Subtype.val e'.1, by
            rcases e' with ⟨s, hs⟩; induction s using Sym2.ind with | _ a b =>
            exact G.mem_edgeSet.mpr ((G.induce {w : V | w ≠ v}).mem_edgeSet.mp hs)⟩
      left_inv := fun ⟨s, hs⟩ ↦ by
        induction s using Sym2.ind with | _ a b =>
        have hadj : G.Adj a b := G.mem_edgeSet.mp hs
        by_cases hv : v ∈ (s(a, b) : Sym2 V)
        · simp only [hv]
          rcases Sym2.mem_iff.mp hv with rfl | rfl
          · obtain rfl := huniq b hadj; exact Subtype.ext Sym2.eq_swap
          · obtain rfl := huniq a hadj.symm; rfl
        · simp [hv]
      right_inv := fun x ↦ by
        rcases x with _ | ⟨s, hs⟩
        · simp
        · induction s using Sym2.ind with | _ a b =>
          have hv : v ∉ (s(a.1, b.1) : Sym2 V) := by
            rw [Sym2.mem_iff]; rintro (h1 | h2) <;> [exact a.2 h1.symm; exact b.2 h2.symm]
          dsimp only; split_ifs with h' <;> [exact False.elim (hv h'); rfl] }

/-- Leaf-deletion $K$-linear isomorphism identifying $\mathrm{Der}_K(Z(\Gamma))$ on a finite tree
($|\Gamma_0| \ge 3$) with $\mathrm{Der}_K(Z(\Gamma \setminus \{v\})) \times (K \times K \times K)$
for any leaf $v$ (`G.degree v = 1`). -/
noncomputable def derivationDeleteLeafEquiv (K : Type*) [CommRing K] {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) (hcard : 3 ≤ Fintype.card V)
    {v : V} (hv : G.degree v = 1) :
    derivationLieAlgebra K (zigzagAlgebra K G) ≃ₗ[K]
      derivationLieAlgebra K (zigzagAlgebra K (G.induce {w : V | w ≠ v})) × (K × K × K) := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hind := isTree_induce_ne_of_degree_eq_one hG hcard hv
  have hTree' : (G.induce {w : V | w ≠ v}).IsTree := hind.1
  have : Nontrivial {w : V | w ≠ v} := hind.2.1
  let hex := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hv
  let u : V := hex.choose
  have huv_symm : G.Adj v u := hex.choose_spec.1
  have huniq : ∀ w : V, G.Adj v w → w = u := hex.choose_spec.2
  let G' := G.induce {w : V | w ≠ v}
  let eDart : (G.Dart → K) ≃ₗ[K] (G'.Dart → K) × (K × K) :=
    (LinearEquiv.funCongrLeft K K (dartSplitLeafEquiv huv_symm.symm huniq).symm).trans
      ((LinearEquiv.sumArrowLequivProdArrow G'.Dart Bool K K).trans
        ((LinearEquiv.refl K (G'.Dart → K)).prodCongr (boolFunLinearEquiv K)))
  let eEdge : (G.edgeSet → K) ≃ₗ[K] (G'.edgeSet → K) × K :=
    (LinearEquiv.funCongrLeft K K (edgeSplitLeafEquiv huv_symm.symm huniq).symm).trans
      { toFun := fun f ↦ (fun e' ↦ f (some e'), f none), map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl, invFun := fun p x ↦ Option.casesOn x p.2 p.1
        left_inv := fun f ↦ funext fun x ↦ by cases x <;> rfl, right_inv := fun _ ↦ rfl }
  let eRearr :
      (((G'.Dart → K) × (K × K)) × (((G'.edgeSet → K) × K) × K)) ≃ₗ[K]
        (((G'.Dart → K) × (G'.edgeSet → K) × K) × (K × K × K)) :=
    { toFun := fun p ↦ ((p.1.1, p.2.1.1, p.2.2), (p.1.2.1, p.1.2.2, p.2.1.2))
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      invFun := fun q ↦ ((q.1.1, (q.2.1, q.2.2.1)), ((q.1.2.1, q.2.2.2), q.1.2.2))
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  exact (derivationEquivParamSpace K hG.connected).trans
    ((eDart.prodCongr (eEdge.prodCongr (LinearEquiv.refl K K))).trans
      (eRearr.trans ((derivationEquivParamSpace K hTree'.connected).symm.prodCongr
        (LinearEquiv.refl K (K × K × K)))))

/-- Deleting a leaf $v$ (`G.degree v = 1`) from a finite tree on at least three vertices reduces
the derivation space dimension by $3$:
$\dim_K \mathrm{Der}(Z(\Gamma)) = \dim_K \mathrm{Der}(Z(\Gamma \setminus \{v\})) + 3$. -/
theorem finrank_derivationLieAlgebra_delete_leaf (K : Type*) [CommRing K] [Nontrivial K]
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree)
    (hcard : 3 ≤ Fintype.card V) {v : V} (hv : G.degree v = 1) :
    Module.finrank K (derivationLieAlgebra K (zigzagAlgebra K G)) =
      Module.finrank K
        (derivationLieAlgebra K (zigzagAlgebra K (G.induce {w : V | w ≠ v}))) + 3 := by
  classical
  obtain ⟨hTree', hNontriv', _⟩ := isTree_induce_ne_of_degree_eq_one hG hcard hv
  let b0 := derivationBasis K hTree'.connected
  let b1 : Module.Basis Unit K K := Module.Basis.singleton Unit K
  let b3 := b1.prod (b1.prod b1)
  let bG := (b0.prod b3).map (derivationDeleteLeafEquiv K hG hcard hv).symm
  rw [Module.finrank_eq_card_basis bG, Module.finrank_eq_card_basis b0, Fintype.card_sum]
  have hb3 : Fintype.card (Unit ⊕ Unit ⊕ Unit) = 3 := by decide
  rw [hb3]

private theorem finrank_derivationLieAlgebra_of_isTree_aux (K : Type*) [CommRing K] [Nontrivial K]
    (n : ℕ) (hn : 2 ≤ n) :
    ∀ {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V},
      G.IsTree → Fintype.card V = n →
      Module.finrank K (derivationLieAlgebra K (zigzagAlgebra K G)) = 3 * n - 2 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ G hG hcard
    by_cases hn2 : n = 2
    · subst hn2
      exact finrank_derivationLieAlgebra_of_card_eq_two K hG hcard
    · classical
      have hcard3 : 3 ≤ Fintype.card V := by omega
      obtain ⟨v, hv⟩ := exists_leaf_of_isTree hG
      obtain ⟨hTree', hNontriv', _⟩ := isTree_induce_ne_of_degree_eq_one hG hcard3 hv
      have hcardSub : Fintype.card {w : V | w ≠ v} = n - 1 := by
        have hc : Fintype.card {w : V | w ≠ v} = Fintype.card V - 1 := card_induce_ne v
        omega
      rw [finrank_derivationLieAlgebra_delete_leaf K hG hcard3 hv,
        ih (n - 1) (by omega) (by omega) hTree' hcardSub]
      omega

/-- For any finite tree $\Gamma$ on $|\Gamma_0| > 1$ vertices over a nontrivial commutative ring
$K$, $\dim_K \mathrm{Der}_K(Z(\Gamma)) = 3 |\Gamma_0| - 2$. -/
theorem finrank_derivationLieAlgebra_of_isTree (K : Type*) [CommRing K] [Nontrivial K]
    {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V} (hG : G.IsTree) :
    Module.finrank K (derivationLieAlgebra K (zigzagAlgebra K G)) = 3 * Fintype.card V - 2 :=
  finrank_derivationLieAlgebra_of_isTree_aux K (Fintype.card V) Fintype.one_lt_card hG rfl

end TreeLeafDeletion

section InnerDerivations

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The kernel of the inner derivation map $x \mapsto [x, -]$ on an $R$-algebra $A$ equals the
center $C(A)$. -/
theorem ker_innerDerivation_eq_center (R : Type*) [CommRing R] (A : Type*) [Ring A]
    [Algebra R A] :
    LinearMap.ker (TauCeti.innerDerivation R (A := A)).toLinearMap =
      (Subalgebra.center R A).toSubmodule := by
  ext z
  rw [LinearMap.mem_ker, LieHom.coe_toLinearMap, Subtype.ext_iff, ZeroMemClass.coe_zero,
    coe_innerDerivation, LinearMap.ext_iff, Subalgebra.mem_toSubmodule,
    Subalgebra.mem_center_iff]
  simp [LieAlgebra.ad_apply, Ring.lie_def, sub_eq_zero, eq_comm]

/-- The image of `TauCeti.innerDerivation R` coincides with
`HochschildCohomology.innerDerivations R A`. -/
theorem range_innerDerivation_eq_innerDerivations (R : Type*) [CommRing R] (A : Type*) [Ring A]
    [Algebra R A] : LinearMap.range (TauCeti.innerDerivation R (A := A)).toLinearMap =
      HochschildCohomology.innerDerivations R A := by
  ext D; rw [LinearMap.mem_range, HochschildCohomology.mem_innerDerivations_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨w, rfl⟩; refine ⟨-w, fun a ↦ ?_⟩
    change ((innerDerivation R w : derivationLieAlgebra R A) : Module.End R A) a =
      a * (-w) - (-w) * a
    rw [coe_innerDerivation, LieAlgebra.ad_apply, Ring.lie_def, mul_neg, neg_mul]; abel
  · rintro ⟨z, hz⟩; refine ⟨-z, derivationLieAlgebra.ext fun a ↦ ?_⟩
    change ((innerDerivation R (-z) : derivationLieAlgebra R A) : Module.End R A) a =
      (D : Module.End R A) a
    rw [coe_innerDerivation, LieAlgebra.ad_apply, Ring.lie_def, hz a, mul_neg, neg_mul]; abel

/-- Canonical $R$-linear isomorphism `(A ⧸ C(A)) ≃ₗ[R] IDer_R(A)`. -/
noncomputable def innerDerivationsEquivQuotCenter (R : Type*) [CommRing R] (A : Type*) [Ring A]
    [Algebra R A] :
    (A ⧸ (Subalgebra.center R A).toSubmodule) ≃ₗ[R] HochschildCohomology.innerDerivations R A :=
  (Submodule.quotEquivOfEq _ _ (ker_innerDerivation_eq_center R A).symm).trans
    ((LinearMap.quotKerEquivRange (TauCeti.innerDerivation R (A := A)).toLinearMap).trans
      (LinearEquiv.ofEq _ _ (range_innerDerivation_eq_innerDerivations R A)))

/-- For any finite-dimensional $K$-algebra $A$,
$\dim_K \mathrm{IDer}(A) = \dim_K A - \dim_K C(A)$. -/
theorem finrank_innerDerivations_eq_sub_center (K : Type*) [Field K] (A : Type*) [Ring A]
    [Algebra K A] [FiniteDimensional K A] :
    Module.finrank K (HochschildCohomology.innerDerivations K A) =
      Module.finrank K A - Module.finrank K (Subalgebra.center K A) := by
  rw [← (innerDerivationsEquivQuotCenter K A).finrank_eq]
  have hadd := Submodule.finrank_quotient_add_finrank (Subalgebra.center K A).toSubmodule
  have heq := (Subalgebra.toSubmoduleEquiv (Subalgebra.center K A)).finrank_eq
  omega

/-- For any connected finite graph $\Gamma$, $\dim_K \mathrm{IDer}(Z(\Gamma)) = |Q_0|+|Q_1|-1$. -/
theorem finrank_innerDerivations_zigzagAlgebra (K : Type*) [Field K] {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) :
    Module.finrank K (HochschildCohomology.innerDerivations K (zigzagAlgebra K G)) =
      Fintype.card V + Fintype.card (DoubledQuiver.TotalArrow G) - 1 := by
  have : FiniteDimensional K (zigzagAlgebra K G) := Module.Finite.of_basis (quiverBasis K G)
  have hne : Nonempty V := hconn.nonempty
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
  rw [finrank_innerDerivations_eq_sub_center K (zigzagAlgebra K G),
    finrank_zigzagAlgebra_eq_card_quiver K G, finrank_center_zigzagAlgebra_eq K hconn]; omega

/-- Edge-count form: $\dim_K \mathrm{IDer}(Z(\Gamma)) = |\Gamma_0| + 2 |E(\Gamma)| - 1$. -/
theorem finrank_innerDerivations_zigzagAlgebra_edges (K : Type*) [Field K] {V : Type*}
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) :
    Module.finrank K (HochschildCohomology.innerDerivations K (zigzagAlgebra K G)) =
      Fintype.card V + 2 * G.edgeFinset.card - 1 := by
  rw [finrank_innerDerivations_zigzagAlgebra K hconn,
    DoubledQuiver.card_totalArrow_eq_twice_card_edges]

end InnerDerivations

section HochschildCohomologyZigzag

/-- On a finite tree $\Gamma$, the doubled quiver $Q$ has $|Q_1| = 2 (|Q_0| - 1)$ arrows. -/
theorem card_totalArrow_of_isTree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsTree) :
    Fintype.card (DoubledQuiver.TotalArrow G) = 2 * (Fintype.card V - 1) := by
  have hedge := hG.card_edgeFinset
  rw [DoubledQuiver.card_totalArrow_eq_twice_card_edges]; omega

/-- On a finite tree $\Gamma$ with $|\Gamma_0| > 1$, the outer derivation quotient
$\mathrm{Der}_K(Z(\Gamma)) \mathbin{/} \mathrm{IDer}_K(Z(\Gamma))$ has $K$-dimension $1$. -/
theorem finrank_derQuotIDer_zigzagAlgebra_of_isTree (K : Type*) [Field K] {V : Type*}
    [Finite V] [Nontrivial V] {G : SimpleGraph V} (hG : G.IsTree) :
    Module.finrank K (derivationLieAlgebra K (zigzagAlgebra K G) ⧸
      HochschildCohomology.innerDerivations K (zigzagAlgebra K G)) = 1 := by
  classical
  cases nonempty_fintype V
  have : FiniteDimensional K (derivationLieAlgebra K (zigzagAlgebra K G)) :=
    Module.Finite.of_basis (derivationBasis K hG.connected)
  have hadd := Submodule.finrank_quotient_add_finrank
    (HochschildCohomology.innerDerivations K (zigzagAlgebra K G))
  have hder := finrank_derivationLieAlgebra_of_isTree K hG
  have hider := finrank_innerDerivations_zigzagAlgebra K hG.connected
  rw [card_totalArrow_of_isTree hG] at hider
  have hcard : 1 < Fintype.card V := Fintype.one_lt_card
  omega

/-- For any connected finite graph $\Gamma$, $\dim_K \mathrm{HH}^0(Z(\Gamma), Z(\Gamma)) =
|\Gamma_0| + 1$. -/
theorem finrank_hochschild_zero_zigzagAlgebra (K : Type*) [Field K] {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) :
    Module.finrank K
      (HochschildCohomology.BimoduleCohomology K (zigzagAlgebra K G) (zigzagAlgebra K G) 0) =
      Fintype.card V + 1 := by
  rw [(HochschildCohomology.BimoduleCohomology.zeroEquiv K (zigzagAlgebra K G)).finrank_eq,
    finrank_center_zigzagAlgebra_eq K hconn]

/-- For any finite tree $\Gamma$ on $|\Gamma_0| > 1$ vertices over a field $K$, the first
Hochschild cohomology group of $Z(\Gamma)$ has dimension $1$:
$\dim_K \mathrm{HH}^1(Z(\Gamma), Z(\Gamma)) = 1$. -/
theorem finrank_hochschild_one_zigzagAlgebra (K : Type*) [Field K] {V : Type*} [Finite V]
    [Nontrivial V] {G : SimpleGraph V} (hG : G.IsTree) :
    Module.finrank K
      (HochschildCohomology.BimoduleCohomology K (zigzagAlgebra K G) (zigzagAlgebra K G) 1) =
      1 := by
  rw [(HochschildCohomology.BimoduleCohomology.oneEquivDerQuotIDer K
    (zigzagAlgebra K G)).finrank_eq, finrank_derQuotIDer_zigzagAlgebra_of_isTree K hG]

/-- Bound-quiver presentation corollary: for any finite tree $\Gamma$ on $|\Gamma_0| > 1$
vertices, $\dim_K \mathrm{HH}^1(K(Q, \rho), K(Q, \rho)) = 1$. -/
theorem finrank_hochschild_one_boundQuiver_of_isTree (K : Type*) [Field K] {V : Type*}
    [Finite V] [Nontrivial V] {G : SimpleGraph V} (hG : G.IsTree) :
    Module.finrank K (HochschildCohomology.BimoduleCohomology K
      (nonisolatedZigzagQuotient K G) (nonisolatedZigzagQuotient K G) 1) = 1 := by
  rw [← (PaperLib.AlgEquiv.bimoduleCohomologyEquiv
      (zigzagAlgebraEquivBoundQuiver K G hG.connected) 1).finrank_eq,
    finrank_hochschild_one_zigzagAlgebra K hG]

/-- General connected-graph formula: for any connected finite graph $\Gamma$ on $|\Gamma_0| > 1$
vertices, $\dim_K \mathrm{HH}^1(Z(\Gamma), Z(\Gamma)) = |E(\Gamma)| + 2 - |\Gamma_0|$. -/
theorem finrank_hochschild_one_zigzagAlgebra_of_connected (K : Type*) [Field K] {V : Type*}
    [Fintype V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) :
    Module.finrank K
      (HochschildCohomology.BimoduleCohomology K (zigzagAlgebra K G) (zigzagAlgebra K G) 1) =
      G.edgeFinset.card + 2 - Fintype.card V := by
  have : FiniteDimensional K (derivationLieAlgebra K (zigzagAlgebra K G)) :=
    Module.Finite.of_basis (derivationBasis K hconn)
  rw [(HochschildCohomology.BimoduleCohomology.oneEquivDerQuotIDer K
    (zigzagAlgebra K G)).finrank_eq]
  have hadd := Submodule.finrank_quotient_add_finrank
    (HochschildCohomology.innerDerivations K (zigzagAlgebra K G))
  have hder := finrank_derivationLieAlgebra_zigzagAlgebra K hconn
  have hider := finrank_innerDerivations_zigzagAlgebra_edges K hconn
  have hcard : 1 < Fintype.card V := Fintype.one_lt_card
  have hle : Fintype.card V ≤ G.edgeFinset.card + 1 := by
    simpa [Nat.card_eq_fintype_card, G.edgeFinset_card] using
      hconn.card_vert_le_card_edgeSet_add_one
  omega

/-- Type-$A_n$ degree-zero Hochschild cohomology dimension: for $n \ge 1$,
$\dim_K \mathrm{HH}^0(Z(A_n), Z(A_n)) = n + 1$. -/
theorem finrank_hochschild_zero_typeAZigzagAlgebra (K : Type*) [Field K] {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank K (HochschildCohomology.BimoduleCohomology K
      (TypeAZigzagAlgebra K n) (TypeAZigzagAlgebra K n) 0) = n + 1 := by
  rw [finrank_hochschild_zero_zigzagAlgebra K (isTree_pathGraph_of_one_le hn).connected,
    Fintype.card_fin]

/-- Type-$A_n$ degree-one Hochschild cohomology dimension: for $n \ge 2$,
$\dim_K \mathrm{HH}^1(Z(A_n), Z(A_n)) = 1$. -/
theorem finrank_hochschild_one_typeAZigzagAlgebra (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n) :
    Module.finrank K (HochschildCohomology.BimoduleCohomology K
      (TypeAZigzagAlgebra K n) (TypeAZigzagAlgebra K n) 1) = 1 := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  exact finrank_hochschild_one_zigzagAlgebra K (isTree_pathGraph_of_one_le (by omega))

/-- Concrete intended-domain verification on `TypeAZigzagAlgebra ℚ 3` (`SimpleGraph.pathGraph 3`):
$\dim_{\mathbb{Q}} Z(A_3) = 10$, $\dim_{\mathbb{Q}} C(Z(A_3)) = 4$,
$\dim_{\mathbb{Q}} \mathrm{Der}(Z(A_3)) = 7$, $\dim_{\mathbb{Q}} \mathrm{IDer}(Z(A_3)) = 6$,
$\dim_{\mathbb{Q}} \mathrm{HH}^0(Z(A_3)) = 4$, and $\dim_{\mathbb{Q}} \mathrm{HH}^1(Z(A_3)) = 1$. -/
theorem intendedDomain_typeA3_zigzag_benchmark :
    (SimpleGraph.pathGraph 3).IsTree ∧
      Module.finrank ℚ (TypeAZigzagAlgebra ℚ 3) = 10 ∧
      Module.finrank ℚ (Subalgebra.center ℚ (TypeAZigzagAlgebra ℚ 3)) = 4 ∧
      Module.finrank ℚ (derivationLieAlgebra ℚ (TypeAZigzagAlgebra ℚ 3)) = 7 ∧
      Module.finrank ℚ (HochschildCohomology.innerDerivations ℚ (TypeAZigzagAlgebra ℚ 3)) = 6 ∧
      Module.finrank ℚ (HochschildCohomology.BimoduleCohomology ℚ
        (TypeAZigzagAlgebra ℚ 3) (TypeAZigzagAlgebra ℚ 3) 0) = 4 ∧
      Module.finrank ℚ (HochschildCohomology.BimoduleCohomology ℚ
        (TypeAZigzagAlgebra ℚ 3) (TypeAZigzagAlgebra ℚ 3) 1) = 1 := by
  have hTree : (SimpleGraph.pathGraph 3).IsTree := isTree_pathGraph_of_one_le (by omega)
  refine ⟨hTree, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using finrank_typeAZigzagAlgebra ℚ (n := 3) (by omega)
  · simpa using finrank_center_zigzagAlgebra_eq ℚ hTree.connected
  · simpa using finrank_derivationLieAlgebra_of_isTree ℚ hTree
  · rw [finrank_innerDerivations_zigzagAlgebra_edges ℚ hTree.connected,
      Fintype.card_fin, card_edgeFinset_pathGraph]
  · exact finrank_hochschild_zero_typeAZigzagAlgebra ℚ (by omega)
  · exact finrank_hochschild_one_typeAZigzagAlgebra ℚ (by omega)

end HochschildCohomologyZigzag

end Papers.arxiv_2303_00349
