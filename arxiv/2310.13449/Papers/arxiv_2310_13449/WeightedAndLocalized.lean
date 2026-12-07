module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiquan Ren, "Differential Calculus on
   Hypergraphs and Mayer-Vietoris Sequences for the Constrained Persistent Homology",
   arXiv:2310.13449 (v1, arXiv:2310.13449v2), https://arxiv.org/abs/2310.13449. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2310_13449.ConstrainedComplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.ChainComplex

import all Papers.arxiv_2310_13449.OrientedChainMaps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Data.Finset.Sort

/-!
# Weighted and Localized Constrained (Co)Boundary Operators on Hypergraphs

Formalization of Example 4.6(1)–(5) (`\label{ex-8.111}`, lines 1664–1758), the canonical chain
isomorphism bridge to `TauCeti.orderedSimplicialChainComplex`, and Section 6.2 (`\subsection{
Localizations of persistent homology}`, lines 2258–2305) of Shiquan Ren, *Differential Calculus on
Hypergraphs and Mayer-Vietoris Sequences for the Constrained Persistent Homology*
(`arXiv:2310.13449v2`, `main.tex`). All results are proved under
standard Lean axioms.

## Main declarations

- **Degree-zero identification & linearity in exterior generators**: `constrainedDeg_zero_zero`,
  `constrainedZeroEdgeEquiv`, `constrainedZeroChainEquiv`, `constrainedChainDiff_add`,
  `constrainedChainDiff_smul`, `constrainedChainDiff_sum`, `constrainedCochainDiff_add`,
  `constrainedCochainDiff_smul`, `constrainedCochainDiff_sum`.
- **Single-vertex, localized, weighted, and usual exterior generators**: `singlePartialExtGen`,
  `eraseSimplicialEdge`, `simplicialFace`, `insertIndependenceEdge`,
  `simplicialHyperedgePartialDeriv_single`, `independenceHyperedgePartialDiff_single`,
  `constrainedZeroChainEquiv_singlePartialExtGen_chainDiff`,
  `constrainedZeroChainEquiv_singlePartialExtGen_cochainDiff`,
  `localizedBoundaryExtGen`, `weightedBoundaryExtGen`, `usualBoundaryExtGen`,
  `weightedBoundaryExtGen_const_one`.
- **Example 4.6(1)–(5) & `TauCeti` simplicial chain bridge**: `weightedSimplicialBoundaryOp`,
  `constrainedChainDiff_weightedBoundaryExtGen_eq_sum`,
  `constrainedChainDiff_usualBoundaryExtGen_eq_sum`,
  `constrainedZeroChainEquiv_weightedSimplicialBoundary`,
  `weightedSimplicialBoundaryOp_single`, `usualSimplicialBoundaryOp_single`,
  `independenceCoboundarySign`, `independenceCoboundarySign_of_mem`,
  `independenceCoboundarySign_of_between`, `independenceCoboundarySign_of_gt_last`,
  `independenceCoboundarySign_of_lt_zero`, `independenceCoboundarySign_eq`,
  `constrainedCochainDiff_weightedBoundaryExtGen_eq_sum`,
  `constrainedCochainDiff_usualBoundaryExtGen_eq_sum`,
  `constrainedZeroChainEquiv_weightedIndependenceCoboundary_single`,
  `constrainedZeroChainEquiv_usualIndependenceCoboundary_single`,
  `constrainedChainEquivOrderedSimplicial`, `constrainedUsualChainComplexIsoOrderedSimplicial`,
  `constrainedUsualHomologyIsoOrderedSimplicial`.
- **Section 6.2 localized (co)homology & partition decomposition**: `localizedSimplicialBoundary`,
  `localizedSimplicialHomology`, `localizedIndependenceCoboundary`,
  `localizedIndependenceCohomology`, `weightedBoundaryExtGen_eq_sum_localized`,
  `weightedSimplicialBoundary_eq_sum_localized`,
  `weightedIndependenceCoboundary_eq_sum_localized`,
  `usualSimplicialBoundary_eq_sum_localized`, `usualIndependenceCoboundary_eq_sum_localized`.

## Source correspondence

- Example 4.6(1), (3), (5) (`\label{eq-usual-boundary}`, lines 1668–1685, 1716–1733,
  1752–1757): `weightedBoundaryExtGen`, `usualBoundaryExtGen`, `weightedBoundaryExtGen_const_one`,
  `constrainedChainDiff_weightedBoundaryExtGen_eq_sum`, `weightedSimplicialBoundaryOp_single`,
  `usualSimplicialBoundaryOp_single`, `constrainedUsualChainComplexIsoOrderedSimplicial`,
  `constrainedUsualHomologyIsoOrderedSimplicial`.
- Example 4.6(2), (4), (5) (`\label{usual-cob}`, lines 1686–1714, 1734–1757):
  `independenceCoboundarySign`, `independenceCoboundarySign_eq`,
  `constrainedCochainDiff_weightedBoundaryExtGen_eq_sum`,
  `constrainedZeroChainEquiv_weightedIndependenceCoboundary_single`,
  `constrainedZeroChainEquiv_usualIndependenceCoboundary_single`.
- Section 6.2 (`\label{eq-6.afv897eee}`, lines 2258–2305): `localizedBoundaryExtGen`,
  `localizedSimplicialBoundary`, `localizedSimplicialHomology`,
  `localizedIndependenceCoboundary`, `localizedIndependenceCohomology`,
  `weightedBoundaryExtGen_eq_sum_localized`, `weightedSimplicialBoundary_eq_sum_localized`,
  `weightedIndependenceCoboundary_eq_sum_localized`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_13449

noncomputable section

open CategoryTheory
open scoped BigOperators DirectSum Function Hypergraph PreAbstractSimplicialComplex

/-! ### 1. Degree-Zero Identification and Linearity in Exterior Generators -/

section LinearityAndZeroDegree

/-- At `t = 0` and `m = 0`, `constrainedDeg 0 0 n` equals `(n : ℤ)`. -/
@[simp]
theorem constrainedDeg_zero_zero (n : ℕ) : constrainedDeg 0 0 n = (n : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih => rw [constrainedDeg_succ, ih]; push_cast; ring

/-- Canonical bijection between integer-graded `(constrainedDeg 0 0 n)`-hyperedges and
natural-graded `n`-hyperedges of `H`. -/
def constrainedZeroEdgeEquiv {V : Type*} (H : Hypergraph V) (n : ℕ) :
    IntDimEdge H (constrainedDeg 0 0 n) ≃ EdgeOfDim H n where
  toFun e := ⟨e.val, e.mem_edgeSet, by
    have hc := e.card_eq.trans (congrArg (· + 1) (constrainedDeg_zero_zero n))
    omega⟩
  invFun e := ⟨e.val, e.mem_finEdges, by
    refine (congrArg Nat.cast e.card_eq).trans ?_
    rw [constrainedDeg_zero_zero]
    omega⟩
  left_inv _ := IntDimEdge.ext rfl
  right_inv _ := EdgeOfDim.ext rfl

@[simp]
theorem val_constrainedZeroEdgeEquiv {V : Type*} {H : Hypergraph V} {n : ℕ}
    (e : IntDimEdge H (constrainedDeg 0 0 n)) :
    (constrainedZeroEdgeEquiv H n e).val = e.val := rfl

@[simp]
theorem val_constrainedZeroEdgeEquiv_symm {V : Type*} {H : Hypergraph V} {n : ℕ}
    (e : EdgeOfDim H n) :
    ((constrainedZeroEdgeEquiv H n).symm e).val = e.val := rfl

/-- Canonical $R$-linear equivalence identifying `IntHyperedgeChain H R (constrainedDeg 0 0 n)` with
`HyperedgeChain H R n`. -/
def constrainedZeroChainEquiv {V : Type*} (H : Hypergraph V) (R : Type*) [Semiring R] (n : ℕ) :
    IntHyperedgeChain H R (constrainedDeg 0 0 n) ≃ₗ[R] HyperedgeChain H R n :=
  Finsupp.domLCongr (constrainedZeroEdgeEquiv H n)

@[simp]
theorem constrainedZeroChainEquiv_single {V : Type*} (H : Hypergraph V) (R : Type*) [Semiring R]
    (n : ℕ) (e : IntDimEdge H (constrainedDeg 0 0 n)) (r : R) :
    constrainedZeroChainEquiv H R n (Finsupp.single e r) =
      Finsupp.single (constrainedZeroEdgeEquiv H n e) r :=
  Finsupp.domLCongr_single _ e r

@[simp]
theorem constrainedZeroChainEquiv_symm_single {V : Type*} (H : Hypergraph V) (R : Type*)
    [Semiring R] (n : ℕ) (e : EdgeOfDim H n) (r : R) :
    (constrainedZeroChainEquiv H R n).symm (Finsupp.single e r) =
      Finsupp.single ((constrainedZeroEdgeEquiv H n).symm e) r :=
  Finsupp.domLCongr_single _ e r

private lemma completeIntExtLowerAction_eq {V R : Type*} [LinearOrder V] [CommRing R]
    {d : ℕ} (ξ : ⋀[R]^d (V →₀ R)) {k l : ℤ} (hkl : k - (d : ℤ) = l) :
    completeIntExtLowerAction ξ hkl =
      if hl : 0 ≤ l then
        (intHyperedgeChainEquivOfNonneg (completeFinsetHypergraph V) R hl).symm.toLinearMap ∘ₗ
          DirectSum.component R ℕ
              (fun n ↦ HyperedgeChain (completeFinsetHypergraph V) R n) l.toNat ∘ₗ
            extLowerHyperedgeAction ξ.1 ∘ₗ
              DirectSum.lof R ℕ
                  (fun n ↦ HyperedgeChain (completeFinsetHypergraph V) R n) k.toNat ∘ₗ
                (intHyperedgeChainEquivOfNonneg (completeFinsetHypergraph V) R
                  (by omega)).toLinearMap
      else 0 := rfl

private lemma completeIntExtUpperAction_eq {V R : Type*} [LinearOrder V] [CommRing R]
    {d : ℕ} (ω : ⋀[R]^d (V →₀ R)) {k l : ℤ} (hkl : k + (d : ℤ) = l) :
    completeIntExtUpperAction ω hkl =
      if hk : 0 ≤ k then
        (intHyperedgeChainEquivOfNonneg (completeFinsetHypergraph V) R
            (by omega)).symm.toLinearMap ∘ₗ
          DirectSum.component R ℕ
              (fun n ↦ HyperedgeChain (completeFinsetHypergraph V) R n) l.toNat ∘ₗ
            extUpperHyperedgeAction ω.1 ∘ₗ
              DirectSum.lof R ℕ
                  (fun n ↦ HyperedgeChain (completeFinsetHypergraph V) R n) k.toNat ∘ₗ
                (intHyperedgeChainEquivOfNonneg (completeFinsetHypergraph V) R hk).toLinearMap
      else 0 := rfl

variable {V R : Type*} [LinearOrder V] [CommRing R]

private lemma completeIntExtLowerAction_add {d : ℕ}
    (ξ₁ ξ₂ : ⋀[R]^d (V →₀ R)) {k l : ℤ} (hkl : k - (d : ℤ) = l) :
    completeIntExtLowerAction (ξ₁ + ξ₂) hkl =
      completeIntExtLowerAction ξ₁ hkl + completeIntExtLowerAction ξ₂ hkl := by
  ext x
  rw [completeIntExtLowerAction_eq, completeIntExtLowerAction_eq, completeIntExtLowerAction_eq]
  split_ifs <;> simp [map_add]

private lemma completeIntExtLowerAction_smul {d : ℕ}
    (r : R) (ξ : ⋀[R]^d (V →₀ R)) {k l : ℤ} (hkl : k - (d : ℤ) = l) :
    completeIntExtLowerAction (r • ξ) hkl = r • completeIntExtLowerAction ξ hkl := by
  ext x
  rw [completeIntExtLowerAction_eq, completeIntExtLowerAction_eq]
  split_ifs <;> simp [map_smul]

private lemma completeIntExtUpperAction_add {d : ℕ}
    (ω₁ ω₂ : ⋀[R]^d (V →₀ R)) {k l : ℤ} (hkl : k + (d : ℤ) = l) :
    completeIntExtUpperAction (ω₁ + ω₂) hkl =
      completeIntExtUpperAction ω₁ hkl + completeIntExtUpperAction ω₂ hkl := by
  ext x
  rw [completeIntExtUpperAction_eq, completeIntExtUpperAction_eq, completeIntExtUpperAction_eq]
  split_ifs <;> simp [map_add]

private lemma completeIntExtUpperAction_smul {d : ℕ}
    (r : R) (ω : ⋀[R]^d (V →₀ R)) {k l : ℤ} (hkl : k + (d : ℤ) = l) :
    completeIntExtUpperAction (r • ω) hkl = r • completeIntExtUpperAction ω hkl := by
  ext x
  rw [completeIntExtUpperAction_eq, completeIntExtUpperAction_eq]
  split_ifs <;> simp [map_smul]

/-- Additivity of `constrainedChainDiff` in the odd-degree multivector `α`. -/
@[simp]
theorem constrainedChainDiff_add (K : PreAbstractSimplicialComplex V) {t : ℕ}
    (α₁ α₂ : ⋀[R]^(2 * t + 1) (V →₀ R)) (m : ℤ) (n : ℕ) :
    constrainedChainDiff K (α₁ + α₂) m n =
      constrainedChainDiff K α₁ m n + constrainedChainDiff K α₂ m n := by
  refine LinearMap.ext fun x ↦ ?_
  apply intHyperedgeChainEmbed_injective (simplicialToHypergraph K) R (constrainedDeg t m n)
  rw [constrainedChainDiff_def, constrainedChainDiff_def, constrainedChainDiff_def,
    LinearMap.add_apply, map_add, intHyperedgeChainEmbed_simplicialIntExtAction,
    intHyperedgeChainEmbed_simplicialIntExtAction, intHyperedgeChainEmbed_simplicialIntExtAction,
    completeIntExtLowerAction_add, LinearMap.add_apply]

/-- $R$-scalar linearity of `constrainedChainDiff` in the odd-degree multivector `α`. -/
@[simp]
theorem constrainedChainDiff_smul (K : PreAbstractSimplicialComplex V) {t : ℕ}
    (r : R) (α : ⋀[R]^(2 * t + 1) (V →₀ R)) (m : ℤ) (n : ℕ) :
    constrainedChainDiff K (r • α) m n = r • constrainedChainDiff K α m n := by
  refine LinearMap.ext fun x ↦ ?_
  apply intHyperedgeChainEmbed_injective (simplicialToHypergraph K) R (constrainedDeg t m n)
  rw [constrainedChainDiff_def, constrainedChainDiff_def, LinearMap.smul_apply, map_smul,
    intHyperedgeChainEmbed_simplicialIntExtAction, intHyperedgeChainEmbed_simplicialIntExtAction,
    completeIntExtLowerAction_smul, LinearMap.smul_apply]

/-- Finite-sum linearity of `constrainedChainDiff` in the odd-degree multivector. -/
theorem constrainedChainDiff_sum {ι : Type*} (K : PreAbstractSimplicialComplex V) {t : ℕ}
    (s : Finset ι) (f : ι → ⋀[R]^(2 * t + 1) (V →₀ R)) (m : ℤ) (n : ℕ) :
    constrainedChainDiff K (∑ i ∈ s, f i) m n =
      ∑ i ∈ s, constrainedChainDiff K (f i) m n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [constrainedChainDiff_def]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, constrainedChainDiff_add, ih, Finset.sum_insert hi]

/-- Additivity of `constrainedCochainDiff` in the odd-degree exterior form `ω`. -/
@[simp]
theorem constrainedCochainDiff_add (L : IndependenceHypergraph V) {t : ℕ}
    (ω₁ ω₂ : ⋀[R]^(2 * t + 1) (V →₀ R)) (m : ℤ) (n : ℕ) :
    constrainedCochainDiff L (ω₁ + ω₂) m n =
      constrainedCochainDiff L ω₁ m n + constrainedCochainDiff L ω₂ m n := by
  refine LinearMap.ext fun x ↦ ?_
  apply intHyperedgeChainEmbed_injective L.toHypergraph R (constrainedDeg t m (n + 1))
  rw [constrainedCochainDiff_def, constrainedCochainDiff_def, constrainedCochainDiff_def,
    LinearMap.add_apply, map_add, intHyperedgeChainEmbed_independenceIntExtAction,
    intHyperedgeChainEmbed_independenceIntExtAction,
    intHyperedgeChainEmbed_independenceIntExtAction, completeIntExtUpperAction_add,
    LinearMap.add_apply]

/-- $R$-scalar linearity of `constrainedCochainDiff` in the odd-degree exterior form `ω`. -/
@[simp]
theorem constrainedCochainDiff_smul (L : IndependenceHypergraph V) {t : ℕ}
    (r : R) (ω : ⋀[R]^(2 * t + 1) (V →₀ R)) (m : ℤ) (n : ℕ) :
    constrainedCochainDiff L (r • ω) m n = r • constrainedCochainDiff L ω m n := by
  refine LinearMap.ext fun x ↦ ?_
  apply intHyperedgeChainEmbed_injective L.toHypergraph R (constrainedDeg t m (n + 1))
  rw [constrainedCochainDiff_def, constrainedCochainDiff_def, LinearMap.smul_apply, map_smul,
    intHyperedgeChainEmbed_independenceIntExtAction,
    intHyperedgeChainEmbed_independenceIntExtAction, completeIntExtUpperAction_smul,
    LinearMap.smul_apply]

/-- Finite-sum linearity of `constrainedCochainDiff` in the odd-degree exterior form. -/
theorem constrainedCochainDiff_sum {ι : Type*} (L : IndependenceHypergraph V) {t : ℕ}
    (s : Finset ι) (f : ι → ⋀[R]^(2 * t + 1) (V →₀ R)) (m : ℤ) (n : ℕ) :
    constrainedCochainDiff L (∑ i ∈ s, f i) m n =
      ∑ i ∈ s, constrainedCochainDiff L (f i) m n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [constrainedCochainDiff_def]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, constrainedCochainDiff_add, ih, Finset.sum_insert hi]

end LinearityAndZeroDegree

/-! ### 2. Single-Vertex, Localized, Weighted, and Usual Degree-1 Exterior Generators -/

section GeneratorsAndSingleFormulas

/-- Single-vertex degree-$1$ exterior generator $v \in \bigwedge^{2 \cdot 0 + 1}_R (V \to_0 R)$
inducing $\frac{\partial}{\partial v}$ on simplicial chains and $dv$ on independence cochains. -/
def singlePartialExtGen {V : Type*} (R : Type*) [CommRing R] (v : V) :
    ⋀[R]^(2 * 0 + 1) (V →₀ R) :=
  ⟨vertexExtGen R v, vertexExtGen_mem_exteriorPower_one v⟩

@[simp]
theorem coe_singlePartialExtGen {V : Type*} (R : Type*) [CommRing R] (v : V) :
    (singlePartialExtGen R v : ExteriorAlgebra R (V →₀ R)) = vertexExtGen R v := rfl

/-- Localized degree-$1$ exterior generator $\sum_{v \in U} w(v)\, v \in \bigwedge^1_R (V \to_0 R)$
associated to a weight $w : V \to R$ and finite vertex subset $U \subseteq V$ (Section 6.2,
lines 2269, 2287). -/
def localizedBoundaryExtGen {V R : Type*} [CommRing R] (w : V → R) (U : Finset V) :
    ⋀[R]^(2 * 0 + 1) (V →₀ R) :=
  ∑ v ∈ U, w v • singlePartialExtGen R v

/-- Definitional expansion of `localizedBoundaryExtGen`. -/
theorem localizedBoundaryExtGen_def {V R : Type*} [CommRing R] (w : V → R) (U : Finset V) :
    localizedBoundaryExtGen w U = ∑ v ∈ U, w v • singlePartialExtGen R v := rfl

/-- Weighted degree-$1$ exterior generator $\sum_{v \in V} w(v)\, v \in \bigwedge^1_R (V \to_0 R)$
on a finite vertex type `V` (Example 4.6(3)–(4), lines 1728, 1746). -/
def weightedBoundaryExtGen {V R : Type*} [Fintype V] [CommRing R] (w : V → R) :
    ⋀[R]^(2 * 0 + 1) (V →₀ R) :=
  ∑ v : V, w v • singlePartialExtGen R v

/-- Definitional expansion of `weightedBoundaryExtGen`. -/
theorem weightedBoundaryExtGen_def {V R : Type*} [Fintype V] [CommRing R] (w : V → R) :
    weightedBoundaryExtGen w = ∑ v : V, w v • singlePartialExtGen R v := rfl

/-- On `Finset.univ`, `localizedBoundaryExtGen` recovers `weightedBoundaryExtGen`. -/
@[simp]
theorem localizedBoundaryExtGen_univ {V R : Type*} [Fintype V] [CommRing R] (w : V → R) :
    localizedBoundaryExtGen w Finset.univ = weightedBoundaryExtGen w := rfl

/-- Unweighted (usual) degree-$1$ exterior generator $\sum_{v \in V} v \in
\bigwedge^1_R (V \to_0 R)$ on a finite vertex type `V` (Example 4.6(1)–(2), lines 1680, 1708). -/
def usualBoundaryExtGen {V : Type*} [Fintype V] (R : Type*) [CommRing R] :
    ⋀[R]^(2 * 0 + 1) (V →₀ R) :=
  weightedBoundaryExtGen (fun _ : V ↦ (1 : R))

/-- **Example 4.6(5)** (`main.tex` lines 1753–1756): when $w(v) \equiv 1$,
`weightedBoundaryExtGen` reduces to `usualBoundaryExtGen`. -/
@[simp]
theorem weightedBoundaryExtGen_const_one {V R : Type*} [Fintype V] [CommRing R] :
    weightedBoundaryExtGen (fun _ : V ↦ (1 : R)) = usualBoundaryExtGen (V := V) R := rfl

/-- Expansion of `usualBoundaryExtGen` as $\sum_{v \in V} v$. -/
theorem usualBoundaryExtGen_eq_sum {V R : Type*} [Fintype V] [CommRing R] :
    usualBoundaryExtGen (V := V) R = ∑ v : V, singlePartialExtGen R v := by
  rw [← weightedBoundaryExtGen_const_one, weightedBoundaryExtGen_def]
  simp

variable {V R : Type*} [LinearOrder V] [CommRing R]

/-- Codimension-one face obtained by erasing a vertex `v ∈ e.val` from an `(n + 1)`-simplex of
`K`. -/
def eraseSimplicialEdge (K : PreAbstractSimplicialComplex V) {n : ℕ}
    (e : EdgeOfDim (simplicialToHypergraph K) (n + 1)) {v : V} (hv : v ∈ e.val) :
    EdgeOfDim (simplicialToHypergraph K) n :=
  ⟨e.val.erase v, coe_mem_simplicialToHypergraph_edgeSet_iff.mpr <|
      (K.isRelLowerSet_faces (coe_mem_simplicialToHypergraph_edgeSet_iff.mp e.mem_edgeSet)).2
        (Finset.erase_subset v e.val)
        (Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hv, e.card_eq]; omega)),
    by rw [Finset.card_erase_of_mem hv, e.card_eq]; omega⟩

@[simp]
theorem val_eraseSimplicialEdge (K : PreAbstractSimplicialComplex V) {n : ℕ}
    (e : EdgeOfDim (simplicialToHypergraph K) (n + 1)) {v : V} (hv : v ∈ e.val) :
    (eraseSimplicialEdge K e hv).val = e.val.erase v := rfl

/-- The `i`-th face `{v_0, ..., v̂_i, ..., v_{n+1}}` of an `(n + 1)`-simplex `e` of `K` with
increasing vertex enumeration `e.val.orderEmbOfFin e.card_eq`. -/
def simplicialFace (K : PreAbstractSimplicialComplex V) {n : ℕ}
    (e : EdgeOfDim (simplicialToHypergraph K) (n + 1)) (i : Fin (n + 2)) :
    EdgeOfDim (simplicialToHypergraph K) n :=
  eraseSimplicialEdge K e (Finset.orderEmbOfFin_mem e.val e.card_eq i)

@[simp]
theorem val_simplicialFace (K : PreAbstractSimplicialComplex V) {n : ℕ}
    (e : EdgeOfDim (simplicialToHypergraph K) (n + 1)) (i : Fin (n + 2)) :
    (simplicialFace K e i).val = e.val.erase (e.val.orderEmbOfFin e.card_eq i) := rfl

/-- `(n + 1)`-hyperedge obtained by inserting a vertex `v ∉ e.val` into an `n`-hyperedge of `L`. -/
def insertIndependenceEdge (L : IndependenceHypergraph V) {n : ℕ}
    (e : EdgeOfDim L.toHypergraph n) {v : V} (hv : v ∉ e.val) :
    EdgeOfDim L.toHypergraph (n + 1) :=
  ⟨insert v e.val, IndependenceHypergraph.coe_mem_toHypergraph_edgeSet_iff.mpr <|
      L.upper_closed
        (IndependenceHypergraph.coe_mem_toHypergraph_edgeSet_iff.mp e.mem_edgeSet)
        (Finset.subset_insert v e.val),
    by rw [Finset.card_insert_of_notMem hv, e.card_eq]⟩

@[simp]
theorem val_insertIndependenceEdge (L : IndependenceHypergraph V) {n : ℕ}
    (e : EdgeOfDim L.toHypergraph n) {v : V} (hv : v ∉ e.val) :
    (insertIndependenceEdge L e hv).val = insert v e.val := rfl

/-- Action of `simplicialHyperedgePartialDeriv K v n` on a single `(n + 1)`-simplex generator. -/
@[simp]
theorem simplicialHyperedgePartialDeriv_single (K : PreAbstractSimplicialComplex V)
    (v : V) (n : ℕ) (e : EdgeOfDim (simplicialToHypergraph K) (n + 1)) (r : R) :
    simplicialHyperedgePartialDeriv K v n (Finsupp.single e r) =
      if hv : v ∈ e.val then
        (-1 : R) ^ (e.val.filter (· < v)).card • Finsupp.single (eraseSimplicialEdge K e hv) r
      else 0 := by
  apply hyperedgeChainEmbed_injective (simplicialToHypergraph K) R n
  rw [hyperedgeChainEmbed_simplicialHyperedgePartialDeriv, hyperedgeChainEmbed_single]
  let ec : EdgeOfDim (completeFinsetHypergraph V) (n + 1) :=
    ⟨e.val, coe_mem_completeFinsetHypergraph_edgeSet_iff.mpr e.nonempty, e.card_eq⟩
  change hyperedgePartialDeriv v n (Finsupp.single ec r) = _
  rw [hyperedgePartialDeriv_single]
  split_ifs with hv
  · rw [map_smul, hyperedgeChainEmbed_single]
    exact congrArg (fun a ↦ (-1 : R) ^ (ec.val.filter (· < v)).card • Finsupp.single a r)
      (Subtype.ext (val_eraseCompleteEdge ec hv))
  · simp

/-- Action of `independenceHyperedgePartialDiff L v n` on a single `n`-hyperedge generator. -/
@[simp]
theorem independenceHyperedgePartialDiff_single (L : IndependenceHypergraph V)
    (v : V) (n : ℕ) (e : EdgeOfDim L.toHypergraph n) (r : R) :
    independenceHyperedgePartialDiff L v n (Finsupp.single e r) =
      if hv : v ∈ e.val then 0
      else (-1 : R) ^ (e.val.filter (· < v)).card •
        Finsupp.single (insertIndependenceEdge L e hv) r := by
  apply hyperedgeChainEmbed_injective L.toHypergraph R (n + 1)
  rw [hyperedgeChainEmbed_independenceHyperedgePartialDiff, hyperedgeChainEmbed_single]
  let ec : EdgeOfDim (completeFinsetHypergraph V) n :=
    ⟨e.val, coe_mem_completeFinsetHypergraph_edgeSet_iff.mpr e.nonempty, e.card_eq⟩
  change hyperedgePartialDiff v n (Finsupp.single ec r) = _
  rw [hyperedgePartialDiff_single]
  split_ifs with hv
  · simp
  · rw [map_smul, hyperedgeChainEmbed_single]
    exact congrArg (fun a ↦ (-1 : R) ^ (ec.val.filter (· < v)).card • Finsupp.single a r)
      (Subtype.ext (val_insertCompleteEdge ec hv))

private lemma completeLower_eq_embed_deriv {H : Hypergraph V} (v : V) (n : ℕ) {k l : ℤ}
    (hk : k = ((n + 1 : ℕ) : ℤ)) (hl : l = (n : ℤ))
    (hkl : k - ((2 * 0 + 1 : ℕ) : ℤ) = l)
    (fk : IntDimEdge H k ≃ EdgeOfDim H (n + 1)) (hfk : ∀ e, (fk.symm e).val = e.val)
    (fl : IntDimEdge H l ≃ EdgeOfDim H n) (hfl : ∀ d, (fl.symm d).val = d.val)
    (e : EdgeOfDim H (n + 1)) (y : HyperedgeChain H R n)
    (hy : hyperedgeChainEmbed H R n y =
      hyperedgePartialDeriv v n (hyperedgeChainEmbed H R (n + 1) (Finsupp.single e 1))) :
    completeIntExtLowerAction (singlePartialExtGen R v) hkl
        (intHyperedgeChainEmbed H R k
          (Finsupp.domLCongr (R := R) (M := R) fk.symm (Finsupp.single e 1))) =
      intHyperedgeChainEmbed H R l (Finsupp.domLCongr (R := R) (M := R) fl.symm y) := by
  subst hk; subst hl
  have hl0 : 0 ≤ (n : ℤ) := Nat.cast_nonneg n
  have hk0 : 0 ≤ ((n + 1 : ℕ) : ℤ) := Nat.cast_nonneg (n + 1)
  let ek : IntDimEdge (completeFinsetHypergraph V) ((n + 1 : ℕ) : ℤ) :=
    ⟨(fk.symm e).val, mem_finEdges_completeFinsetHypergraph_iff.mpr (fk.symm e).nonempty,
      (fk.symm e).card_eq⟩
  have heq : intDimEdgeEquivOfNonneg (completeFinsetHypergraph V) hk0 ek =
      ⟨e.val, coe_mem_completeFinsetHypergraph_edgeSet_iff.mpr e.nonempty, e.card_eq⟩ :=
    EdgeOfDim.ext (hfk e)
  rw [completeIntExtLowerAction_eq]
  simp only [hl0, ↓reduceDIte, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    Finsupp.domLCongr_single, intHyperedgeChainEmbed_single, intHyperedgeChainEquivOfNonneg_def,
    Int.toNat_natCast, coe_singlePartialExtGen, extLowerHyperedgeAction_vertexExtGen,
    gradedHyperedgePartialDeriv_lof_succ, DirectSum.component.lof_self]
  erw [Finsupp.domLCongr_single (intDimEdgeEquivOfNonneg (completeFinsetHypergraph V) hk0) ek 1]
  rw [heq, ← hyperedgeChainEmbed_single, ← hy]
  clear hy
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add y₁ y₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  | single d s =>
    simp only [Finsupp.domLCongr_single, intHyperedgeChainEmbed_single, hyperedgeChainEmbed_single,
      Finsupp.domLCongr_symm]
    erw [Finsupp.domLCongr_single]
    refine congrArg (fun a : IntDimEdge (completeFinsetHypergraph V) (n : ℤ) ↦ Finsupp.single a s)
      (Subtype.ext ?_)
    exact (hfl d).symm

private lemma completeUpper_eq_embed_diff {H : Hypergraph V} (v : V) (n : ℕ) {k l : ℤ}
    (hk : k = (n : ℤ)) (hl : l = ((n + 1 : ℕ) : ℤ))
    (hkl : k + ((2 * 0 + 1 : ℕ) : ℤ) = l)
    (fk : IntDimEdge H k ≃ EdgeOfDim H n) (hfk : ∀ e, (fk.symm e).val = e.val)
    (fl : IntDimEdge H l ≃ EdgeOfDim H (n + 1)) (hfl : ∀ d, (fl.symm d).val = d.val)
    (e : EdgeOfDim H n) (y : HyperedgeChain H R (n + 1))
    (hy : hyperedgeChainEmbed H R (n + 1) y =
      hyperedgePartialDiff v n (hyperedgeChainEmbed H R n (Finsupp.single e 1))) :
    completeIntExtUpperAction (singlePartialExtGen R v) hkl
        (intHyperedgeChainEmbed H R k
          (Finsupp.domLCongr (R := R) (M := R) fk.symm (Finsupp.single e 1))) =
      intHyperedgeChainEmbed H R l (Finsupp.domLCongr (R := R) (M := R) fl.symm y) := by
  subst hk; subst hl
  have hk0 : 0 ≤ (n : ℤ) := Nat.cast_nonneg n
  let ek : IntDimEdge (completeFinsetHypergraph V) (n : ℤ) :=
    ⟨(fk.symm e).val, mem_finEdges_completeFinsetHypergraph_iff.mpr (fk.symm e).nonempty,
      (fk.symm e).card_eq⟩
  have heq : intDimEdgeEquivOfNonneg (completeFinsetHypergraph V) hk0 ek =
      ⟨e.val, coe_mem_completeFinsetHypergraph_edgeSet_iff.mpr e.nonempty, e.card_eq⟩ :=
    EdgeOfDim.ext (hfk e)
  rw [completeIntExtUpperAction_eq]
  simp only [hk0, ↓reduceDIte, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    Finsupp.domLCongr_single, intHyperedgeChainEmbed_single, intHyperedgeChainEquivOfNonneg_def,
    Int.toNat_natCast, coe_singlePartialExtGen, extUpperHyperedgeAction_vertexExtGen,
    gradedHyperedgePartialDiff_lof, DirectSum.component.lof_self]
  erw [Finsupp.domLCongr_single (intDimEdgeEquivOfNonneg (completeFinsetHypergraph V) hk0) ek 1]
  rw [heq, ← hyperedgeChainEmbed_single, ← hy]
  clear hy
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add y₁ y₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  | single d s =>
    simp only [Finsupp.domLCongr_single, intHyperedgeChainEmbed_single, hyperedgeChainEmbed_single,
      Finsupp.domLCongr_symm]
    erw [Finsupp.domLCongr_single]
    refine congrArg
      (fun a : IntDimEdge (completeFinsetHypergraph V) ((n + 1 : ℕ) : ℤ) ↦ Finsupp.single a s)
      (Subtype.ext ?_)
    exact (hfl d).symm

/-- Under `constrainedZeroChainEquiv`, `constrainedChainDiff K (singlePartialExtGen R v) 0 n`
identifies with `simplicialHyperedgePartialDeriv K v n`. -/
theorem constrainedZeroChainEquiv_singlePartialExtGen_chainDiff
    (K : PreAbstractSimplicialComplex V) (v : V) (n : ℕ)
    (x : HyperedgeChain (simplicialToHypergraph K) R (n + 1)) :
    constrainedZeroChainEquiv (simplicialToHypergraph K) R n
        (constrainedChainDiff K (singlePartialExtGen R v) 0 n
          ((constrainedZeroChainEquiv (simplicialToHypergraph K) R (n + 1)).symm x)) =
      simplicialHyperedgePartialDeriv K v n x := by
  suffices hL :
      (constrainedZeroChainEquiv (simplicialToHypergraph K) R n).toLinearMap ∘ₗ
          constrainedChainDiff K (singlePartialExtGen R v) 0 n ∘ₗ
            (constrainedZeroChainEquiv (simplicialToHypergraph K) R (n + 1)).symm.toLinearMap =
        simplicialHyperedgePartialDeriv K v n from
    LinearMap.congr_fun hL x
  refine Finsupp.lhom_ext' fun e ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, Finsupp.lsingle_apply]
  apply (constrainedZeroChainEquiv (simplicialToHypergraph K) R n).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  apply intHyperedgeChainEmbed_injective (simplicialToHypergraph K) R (constrainedDeg 0 0 n)
  rw [constrainedChainDiff_def, intHyperedgeChainEmbed_simplicialIntExtAction]
  exact completeLower_eq_embed_deriv v n (constrainedDeg_zero_zero (n + 1))
    (constrainedDeg_zero_zero n) _
    (constrainedZeroEdgeEquiv (simplicialToHypergraph K) (n + 1)) (fun _ ↦ rfl)
    (constrainedZeroEdgeEquiv (simplicialToHypergraph K) n) (fun _ ↦ rfl) e _
    (hyperedgeChainEmbed_simplicialHyperedgePartialDeriv K v n (Finsupp.single e 1))

/-- Under `constrainedZeroChainEquiv`, `constrainedCochainDiff L (singlePartialExtGen R v) 0 n`
identifies with `independenceHyperedgePartialDiff L v n`. -/
theorem constrainedZeroChainEquiv_singlePartialExtGen_cochainDiff
    (L : IndependenceHypergraph V) (v : V) (n : ℕ)
    (x : HyperedgeChain L.toHypergraph R n) :
    constrainedZeroChainEquiv L.toHypergraph R (n + 1)
        (constrainedCochainDiff L (singlePartialExtGen R v) 0 n
          ((constrainedZeroChainEquiv L.toHypergraph R n).symm x)) =
      independenceHyperedgePartialDiff L v n x := by
  suffices hL :
      (constrainedZeroChainEquiv L.toHypergraph R (n + 1)).toLinearMap ∘ₗ
          constrainedCochainDiff L (singlePartialExtGen R v) 0 n ∘ₗ
            (constrainedZeroChainEquiv L.toHypergraph R n).symm.toLinearMap =
        independenceHyperedgePartialDiff L v n from
    LinearMap.congr_fun hL x
  refine Finsupp.lhom_ext' fun e ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, Finsupp.lsingle_apply]
  apply (constrainedZeroChainEquiv L.toHypergraph R (n + 1)).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  apply intHyperedgeChainEmbed_injective L.toHypergraph R (constrainedDeg 0 0 (n + 1))
  rw [constrainedCochainDiff_def, intHyperedgeChainEmbed_independenceIntExtAction]
  exact completeUpper_eq_embed_diff v n (constrainedDeg_zero_zero n)
    (constrainedDeg_zero_zero (n + 1)) _
    (constrainedZeroEdgeEquiv L.toHypergraph n) (fun _ ↦ rfl)
    (constrainedZeroEdgeEquiv L.toHypergraph (n + 1)) (fun _ ↦ rfl) e _
    (hyperedgeChainEmbed_independenceHyperedgePartialDiff L v n (Finsupp.single e 1))

end GeneratorsAndSingleFormulas

/-! ### 3. Example 4.6(1)–(5) and the `TauCeti` Simplicial Chain Complex Bridge -/

section Example45

/-- The $w$-weighted simplicial boundary operator $\partial_{n+1}(w) : R_{n+1}(\mathcal{K}) \to
R_n(\mathcal{K})$ defined directly on arbitrary linearly ordered vertex sets `V` without finiteness
(`main.tex` Example 4.6(3), line 1723). -/
def weightedSimplicialBoundaryOp {V R : Type*} [LinearOrder V] [CommRing R]
    (K : PreAbstractSimplicialComplex V) (w : V → R) (n : ℕ) :
    HyperedgeChain (simplicialToHypergraph K) R (n + 1) →ₗ[R]
      HyperedgeChain (simplicialToHypergraph K) R n :=
  Finsupp.linearCombination R fun e ↦
    ∑ i : Fin (n + 2), ((-1 : R) ^ (i : ℕ) * w (e.val.orderEmbOfFin e.card_eq i)) •
      Finsupp.single (simplicialFace K e i) 1

/-- **Example 4.6(3) (`\label{eq-99v1}`, line 1723)**: explicit alternating weighted face sum of
`weightedSimplicialBoundaryOp` on a single `(n + 1)`-simplex `{v_0 < ... < v_{n+1}}`. -/
@[simp]
theorem weightedSimplicialBoundaryOp_single {V R : Type*} [LinearOrder V] [CommRing R]
    (K : PreAbstractSimplicialComplex V) (w : V → R) (n : ℕ)
    (e : EdgeOfDim (simplicialToHypergraph K) (n + 1)) (r : R) :
    weightedSimplicialBoundaryOp K w n (Finsupp.single e r) =
      ∑ i : Fin (n + 2), ((-1 : R) ^ (i : ℕ) * w (e.val.orderEmbOfFin e.card_eq i)) •
        Finsupp.single (simplicialFace K e i) r := by
  rw [weightedSimplicialBoundaryOp, Finsupp.linearCombination_single, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul, Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.smul_single, smul_eq_mul,
    mul_comm]

/-- **Example 4.6(1) (`\label{eq-usual-boundary}`, line 1676)**: when $w \equiv 1$,
`weightedSimplicialBoundaryOp` reduces to the usual alternating simplicial boundary. -/
theorem usualSimplicialBoundaryOp_single {V R : Type*} [LinearOrder V] [CommRing R]
    (K : PreAbstractSimplicialComplex V) (n : ℕ)
    (e : EdgeOfDim (simplicialToHypergraph K) (n + 1)) (r : R) :
    weightedSimplicialBoundaryOp K (fun _ ↦ (1 : R)) n (Finsupp.single e r) =
      ∑ i : Fin (n + 2), (-1 : R) ^ (i : ℕ) • Finsupp.single (simplicialFace K e i) r := by
  simp [weightedSimplicialBoundaryOp_single]

/-- **Example 4.6(3) (`\label{eq-6.afv88bbb}`, line 1728)**: on a finite vertex set `V`, the
constrained differential for `weightedBoundaryExtGen w` decomposes as
$\sum_{v \in V} w(v) \frac{\partial}{\partial v}$. -/
theorem constrainedChainDiff_weightedBoundaryExtGen_eq_sum {V R : Type*}
    [LinearOrder V] [Fintype V] [CommRing R]
    (K : PreAbstractSimplicialComplex V) (w : V → R) (n : ℕ) :
    constrainedChainDiff K (weightedBoundaryExtGen w) 0 n =
      ∑ v : V, w v • constrainedChainDiff K (singlePartialExtGen R v) 0 n := by
  rw [weightedBoundaryExtGen_def, constrainedChainDiff_sum]
  exact Finset.sum_congr rfl fun v _ ↦ constrainedChainDiff_smul K (w v) _ 0 n

/-- **Example 4.6(1) (`\label{eq-6.afv1}`, line 1680)**: on a finite vertex set `V`, the usual
simplicial boundary equals $\sum_{v \in V} \frac{\partial}{\partial v}$. -/
theorem constrainedChainDiff_usualBoundaryExtGen_eq_sum {V R : Type*}
    [LinearOrder V] [Fintype V] [CommRing R]
    (K : PreAbstractSimplicialComplex V) (n : ℕ) :
    constrainedChainDiff K (usualBoundaryExtGen R) 0 n =
      ∑ v : V, constrainedChainDiff K (singlePartialExtGen R v) 0 n := by
  rw [← weightedBoundaryExtGen_const_one, constrainedChainDiff_weightedBoundaryExtGen_eq_sum]
  simp

/-- Under `constrainedZeroChainEquiv`, the constrained differential for `weightedBoundaryExtGen w`
agrees with `weightedSimplicialBoundaryOp K w n`. -/
theorem constrainedZeroChainEquiv_weightedSimplicialBoundary {V R : Type*}
    [LinearOrder V] [Fintype V] [CommRing R]
    (K : PreAbstractSimplicialComplex V) (w : V → R) (n : ℕ)
    (x : HyperedgeChain (simplicialToHypergraph K) R (n + 1)) :
    constrainedZeroChainEquiv (simplicialToHypergraph K) R n
        (constrainedChainDiff K (weightedBoundaryExtGen w) 0 n
          ((constrainedZeroChainEquiv (simplicialToHypergraph K) R (n + 1)).symm x)) =
      weightedSimplicialBoundaryOp K w n x := by
  classical
  suffices hL :
      (constrainedZeroChainEquiv (simplicialToHypergraph K) R n).toLinearMap ∘ₗ
          constrainedChainDiff K (weightedBoundaryExtGen w) 0 n ∘ₗ
            (constrainedZeroChainEquiv (simplicialToHypergraph K) R (n + 1)).symm.toLinearMap =
        weightedSimplicialBoundaryOp K w n from
    LinearMap.congr_fun hL x
  refine Finsupp.lhom_ext' fun e ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, Finsupp.lsingle_apply,
    constrainedChainDiff_weightedBoundaryExtGen_eq_sum, LinearMap.sum_apply, LinearMap.smul_apply,
    map_sum, map_smul, constrainedZeroChainEquiv_singlePartialExtGen_chainDiff,
    simplicialHyperedgePartialDeriv_single, weightedSimplicialBoundaryOp_single]
  rw [← Finset.sum_subset (Finset.subset_univ e.val) (fun v _ hv ↦ by simp [hv]),
    ← Finset.sum_attach]
  refine Finset.sum_bij (fun v _ ↦ (e.val.orderIsoOfFin e.card_eq).symm v)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ (e.val.orderIsoOfFin e.card_eq).symm.injective h)
    (fun i _ ↦ ⟨e.val.orderIsoOfFin e.card_eq i, Finset.mem_attach _ _,
      (e.val.orderIsoOfFin e.card_eq).symm_apply_apply i⟩)
    (fun ⟨v, hv⟩ _ ↦ ?_)
  set i := (e.val.orderIsoOfFin e.card_eq).symm ⟨v, hv⟩
  have hvi : e.val.orderEmbOfFin e.card_eq i = v :=
    congrArg Subtype.val ((e.val.orderIsoOfFin e.card_eq).apply_symm_apply ⟨v, hv⟩)
  have hcard : (e.val.filter (· < v)).card = (i : ℕ) := by
    rw [← hvi]; exact Finset.card_filter_lt_orderEmbOfFin e.val e.card_eq i
  have hface : eraseSimplicialEdge K e hv = simplicialFace K e i :=
    EdgeOfDim.ext (by simp [hvi])
  simp only [hv, ↓reduceDIte, hcard, hface, hvi, smul_smul, mul_comm]

/-- The 4-branch coboundary sign $\mathrm{sgn}(v) \in \mathbb{Z}$ from Example 4.6(2)
(`main.tex` lines 1698–1703) for an $n$-hyperedge $\sigma = \{v_0 \prec \cdots \prec v_n\}$. -/
def independenceCoboundarySign {V : Type*} [LinearOrder V] {n : ℕ}
    (σ : Finset V) (hcard : σ.card = n + 1) (v : V) : ℤ :=
  let u := σ.orderEmbOfFin hcard
  if v ∈ σ then 0
  else if h : ∃ i : Fin n, u i.castSucc < v ∧ v < u i.succ then
    (-1 : ℤ) ^ ((Classical.choose h).val + 1)
  else if u (Fin.last n) < v then (-1 : ℤ) ^ (n + 1)
  else 1

/-- Branch 1 of `independenceCoboundarySign` (`main.tex` line 1699): `0` when $v \in \sigma$. -/
@[simp]
theorem independenceCoboundarySign_of_mem {V : Type*} [LinearOrder V] {n : ℕ}
    {σ : Finset V} (hcard : σ.card = n + 1) {v : V} (hv : v ∈ σ) :
    independenceCoboundarySign σ hcard v = 0 := by
  simp [independenceCoboundarySign, hv]

/-- Branch 2 of `independenceCoboundarySign` (`main.tex` line 1700): $(-1)^{i+1}$ when
$v_i \prec v \prec v_{i+1}$ for `i : Fin n` (1-indexed $1 \le i + 1 \le n$). -/
theorem independenceCoboundarySign_of_between {V : Type*} [LinearOrder V] {n : ℕ}
    {σ : Finset V} (hcard : σ.card = n + 1) {v : V} (i : Fin n)
    (hlo : σ.orderEmbOfFin hcard i.castSucc < v) (hhi : v < σ.orderEmbOfFin hcard i.succ) :
    independenceCoboundarySign σ hcard v = (-1 : ℤ) ^ ((i : ℕ) + 1) := by
  rw [independenceCoboundarySign]
  set u := σ.orderEmbOfFin hcard
  have hv : v ∉ σ := fun hmem ↦ by
    obtain ⟨k, hk⟩ : ∃ k : Fin (n + 1), u k = v :=
      ⟨(σ.orderIsoOfFin hcard).symm ⟨v, hmem⟩,
        congrArg Subtype.val ((σ.orderIsoOfFin hcard).apply_symm_apply ⟨v, hmem⟩)⟩
    rcases lt_or_ge k i.succ with hlt | hle
    · have hk_le : k ≤ i.castSucc := Fin.le_castSucc_iff.mpr hlt
      exact not_lt_of_ge (u.monotone hk_le) (hk ▸ hlo)
    · exact not_lt_of_ge (u.monotone hle) (hk ▸ hhi)
  have hex : ∃ j : Fin n, u j.castSucc < v ∧ v < u j.succ := ⟨i, hlo, hhi⟩
  change (if v ∈ σ then (0 : ℤ)
    else if h : ∃ j : Fin n, u j.castSucc < v ∧ v < u j.succ then
      (-1 : ℤ) ^ ((Classical.choose h).val + 1)
    else if u (Fin.last n) < v then (-1 : ℤ) ^ (n + 1) else 1) = _
  split_ifs
  obtain ⟨hlo', hhi'⟩ := Classical.choose_spec hex
  set j := Classical.choose hex
  suffices hj : j = i by rw [hj]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : j.succ ≤ i.castSucc := hlt
    exact lt_irrefl v ((hhi'.trans_le (u.monotone hle)).trans hlo)
  · have hle : i.succ ≤ j.castSucc := hgt
    exact lt_irrefl v ((hhi.trans_le (u.monotone hle)).trans hlo')

/-- Branch 3 of `independenceCoboundarySign` (`main.tex` line 1701): $(-1)^{n+1}$ when
$v_n \prec v$. -/
theorem independenceCoboundarySign_of_gt_last {V : Type*} [LinearOrder V] {n : ℕ}
    {σ : Finset V} (hcard : σ.card = n + 1) {v : V}
    (hgt : σ.orderEmbOfFin hcard (Fin.last n) < v) :
    independenceCoboundarySign σ hcard v = (-1 : ℤ) ^ (n + 1) := by
  rw [independenceCoboundarySign]
  set u := σ.orderEmbOfFin hcard
  have hv : v ∉ σ := fun hmem ↦ by
    have hk : u ((σ.orderIsoOfFin hcard).symm ⟨v, hmem⟩) = v :=
      congrArg Subtype.val ((σ.orderIsoOfFin hcard).apply_symm_apply ⟨v, hmem⟩)
    exact not_lt_of_ge (u.monotone (Fin.le_last _)) (hk ▸ hgt)
  have hno : ¬ ∃ i : Fin n, u i.castSucc < v ∧ v < u i.succ := by
    rintro ⟨i, -, hhi⟩
    exact not_lt_of_ge (u.monotone (Fin.le_last i.succ)) (hgt.trans hhi)
  change (if v ∈ σ then (0 : ℤ)
    else if h : ∃ i : Fin n, u i.castSucc < v ∧ v < u i.succ then
      (-1 : ℤ) ^ ((Classical.choose h).val + 1)
    else if u (Fin.last n) < v then (-1 : ℤ) ^ (n + 1) else 1) = _
  split_ifs
  rfl

/-- Branch 4 of `independenceCoboundarySign` (`main.tex` line 1702): $1$ when $v \prec v_0$. -/
theorem independenceCoboundarySign_of_lt_zero {V : Type*} [LinearOrder V] {n : ℕ}
    {σ : Finset V} (hcard : σ.card = n + 1) {v : V}
    (hlt : v < σ.orderEmbOfFin hcard 0) :
    independenceCoboundarySign σ hcard v = 1 := by
  rw [independenceCoboundarySign]
  set u := σ.orderEmbOfFin hcard
  have hv : v ∉ σ := fun hmem ↦ by
    have hk : u ((σ.orderIsoOfFin hcard).symm ⟨v, hmem⟩) = v :=
      congrArg Subtype.val ((σ.orderIsoOfFin hcard).apply_symm_apply ⟨v, hmem⟩)
    exact not_lt_of_ge (u.monotone (Fin.zero_le _)) (hk ▸ hlt)
  have hno : ¬ ∃ i : Fin n, u i.castSucc < v ∧ v < u i.succ := by
    rintro ⟨i, hlo, -⟩
    exact not_lt_of_ge (u.monotone (Fin.zero_le i.castSucc)) (hlo.trans hlt)
  have hng : ¬ u (Fin.last n) < v :=
    not_lt_of_ge ((hlt.trans_le (u.monotone (Fin.zero_le (Fin.last n)))).le)
  change (if v ∈ σ then (0 : ℤ)
    else if h : ∃ i : Fin n, u i.castSucc < v ∧ v < u i.succ then
      (-1 : ℤ) ^ ((Classical.choose h).val + 1)
    else if u (Fin.last n) < v then (-1 : ℤ) ^ (n + 1) else 1) = _
  split_ifs
  rfl

/-- Equivalence of the 4-branch `independenceCoboundarySign` formula with
`if v ∈ σ then 0 else (-1 : ℤ) ^ (σ.filter (· < v)).card`. -/
theorem independenceCoboundarySign_eq {V : Type*} [LinearOrder V] {n : ℕ}
    (σ : Finset V) (hcard : σ.card = n + 1) (v : V) :
    independenceCoboundarySign σ hcard v =
      if v ∈ σ then 0 else (-1 : ℤ) ^ (σ.filter (· < v)).card := by
  set u := σ.orderEmbOfFin hcard
  by_cases hv : v ∈ σ
  · simp [hv]
  · simp only [hv, ↓reduceIte]
    by_cases hlt : v < u 0
    · rw [independenceCoboundarySign_of_lt_zero hcard hlt]
      have hemp : σ.filter (· < v) = ∅ := Finset.filter_eq_empty_iff.mpr fun w hw hwv ↦ by
        have hk : u ((σ.orderIsoOfFin hcard).symm ⟨w, hw⟩) = w :=
          congrArg Subtype.val ((σ.orderIsoOfFin hcard).apply_symm_apply ⟨w, hw⟩)
        exact not_lt_of_ge (u.monotone (Fin.zero_le _)) (hk ▸ hwv.trans hlt)
      rw [hemp, Finset.card_empty, pow_zero]
    · by_cases hgt : u (Fin.last n) < v
      · rw [independenceCoboundarySign_of_gt_last hcard hgt]
        have hall : σ.filter (· < v) = σ := Finset.filter_eq_self.mpr fun w hw ↦ by
          have hk : u ((σ.orderIsoOfFin hcard).symm ⟨w, hw⟩) = w :=
            congrArg Subtype.val ((σ.orderIsoOfFin hcard).apply_symm_apply ⟨w, hw⟩)
          exact hk ▸ (u.monotone (Fin.le_last _)).trans_lt hgt
        rw [hall, hcard]
      · have hu0 : u 0 < v := lt_of_le_of_ne (not_lt.mp hlt)
          (fun h ↦ hv (h ▸ Finset.orderEmbOfFin_mem σ hcard 0))
        have hul : v < u (Fin.last n) := lt_of_le_of_ne (not_lt.mp hgt)
          (fun h ↦ hv (h.symm ▸ Finset.orderEmbOfFin_mem σ hcard (Fin.last n)))
        let S : Finset (Fin (n + 1)) := Finset.univ.filter (fun k ↦ u k < v)
        have hSne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, hu0⟩⟩
        let m := S.max' hSne
        have hm_lt : u m < v := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
        have hm_ne : m ≠ Fin.last n := fun h ↦ by
          have hm_lt' : u (Fin.last n) < v := by simpa [h] using hm_lt
          exact lt_irrefl v (hul.trans hm_lt')
        obtain ⟨i, hi⟩ := Fin.exists_castSucc_eq.mpr hm_ne
        have hi_lt : u i.castSucc < v := by rwa [hi]
        have hisucc : v < u i.succ := by
          have hnot : i.succ ∉ S := fun hs ↦ by
            have hle : i.succ ≤ m := Finset.le_max' S i.succ hs
            rw [← hi] at hle
            exact not_lt_of_ge hle Fin.castSucc_lt_succ
          have hle : v ≤ u i.succ := not_lt.mp fun h ↦
            hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          exact lt_of_le_of_ne hle fun h ↦ hv (h.symm ▸ Finset.orderEmbOfFin_mem σ hcard i.succ)
        rw [independenceCoboundarySign_of_between hcard i hi_lt hisucc]
        have hmap : σ.filter (· < v) = (Finset.Iic i.castSucc).map u.toEmbedding := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_Iic]
          constructor
          · rintro ⟨hw, hwv⟩
            set kw := (σ.orderIsoOfFin hcard).symm ⟨w, hw⟩
            have hkw : u kw = w :=
              congrArg Subtype.val ((σ.orderIsoOfFin hcard).apply_symm_apply ⟨w, hw⟩)
            refine ⟨kw, ?_, hkw⟩
            rw [hi]
            exact Finset.le_max' S kw
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hkw]⟩)
          · rintro ⟨k, hk, rfl⟩
            exact ⟨Finset.orderEmbOfFin_mem σ hcard k, (u.monotone hk).trans_lt hi_lt⟩
        rw [hmap, Finset.card_map, Fin.card_Iic, Fin.val_castSucc]

/-- **Example 4.6(4) (`\label{eq-6.afv88aaa}`, line 1746)**: on a finite vertex set `V`, the
constrained coboundary for `weightedBoundaryExtGen w` decomposes as $\sum_{v \in V} w(v)\, dv$. -/
theorem constrainedCochainDiff_weightedBoundaryExtGen_eq_sum {V R : Type*}
    [LinearOrder V] [Fintype V] [CommRing R]
    (L : IndependenceHypergraph V) (w : V → R) (n : ℕ) :
    constrainedCochainDiff L (weightedBoundaryExtGen w) 0 n =
      ∑ v : V, w v • constrainedCochainDiff L (singlePartialExtGen R v) 0 n := by
  rw [weightedBoundaryExtGen_def, constrainedCochainDiff_sum]
  exact Finset.sum_congr rfl fun v _ ↦ constrainedCochainDiff_smul L (w v) _ 0 n

/-- **Example 4.6(2) (`\label{eq-6.afv2}`, line 1708)**: on a finite vertex set `V`, the usual
independence coboundary equals $\sum_{v \in V} dv$. -/
theorem constrainedCochainDiff_usualBoundaryExtGen_eq_sum {V R : Type*}
    [LinearOrder V] [Fintype V] [CommRing R]
    (L : IndependenceHypergraph V) (n : ℕ) :
    constrainedCochainDiff L (usualBoundaryExtGen R) 0 n =
      ∑ v : V, constrainedCochainDiff L (singlePartialExtGen R v) 0 n := by
  rw [← weightedBoundaryExtGen_const_one, constrainedCochainDiff_weightedBoundaryExtGen_eq_sum]
  simp

/-- **Example 4.6(4) (`\label{eq-99v281}`, line 1741)**: explicit action of the $w$-weighted
independence coboundary on a single $n$-hyperedge generator using `independenceCoboundarySign`. -/
theorem constrainedZeroChainEquiv_weightedIndependenceCoboundary_single {V R : Type*}
    [LinearOrder V] [Fintype V] [CommRing R]
    (L : IndependenceHypergraph V) (w : V → R) (n : ℕ)
    (e : EdgeOfDim L.toHypergraph n) (r : R) :
    constrainedZeroChainEquiv L.toHypergraph R (n + 1)
        (constrainedCochainDiff L (weightedBoundaryExtGen w) 0 n
          ((constrainedZeroChainEquiv L.toHypergraph R n).symm (Finsupp.single e r))) =
      ∑ v : V, if hv : v ∈ e.val then 0
        else (independenceCoboundarySign e.val e.card_eq v • w v) •
          Finsupp.single (insertIndependenceEdge L e hv) r := by
  rw [constrainedCochainDiff_weightedBoundaryExtGen_eq_sum, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [LinearMap.smul_apply, map_smul, constrainedZeroChainEquiv_singlePartialExtGen_cochainDiff,
    independenceHyperedgePartialDiff_single, independenceCoboundarySign_eq]
  split_ifs with hv
  · simp
  · rw [← Int.cast_smul_eq_zsmul R]
    push_cast
    rw [smul_eq_mul, mul_comm, ← smul_smul]

/-- **Example 4.6(2) (`\label{usual-cob}`, line 1694)**: explicit action of the unweighted
independence coboundary on a single $n$-hyperedge generator using `independenceCoboundarySign`. -/
theorem constrainedZeroChainEquiv_usualIndependenceCoboundary_single {V R : Type*}
    [LinearOrder V] [Fintype V] [CommRing R]
    (L : IndependenceHypergraph V) (n : ℕ)
    (e : EdgeOfDim L.toHypergraph n) (r : R) :
    constrainedZeroChainEquiv L.toHypergraph R (n + 1)
        (constrainedCochainDiff L (usualBoundaryExtGen R) 0 n
          ((constrainedZeroChainEquiv L.toHypergraph R n).symm (Finsupp.single e r))) =
      ∑ v : V, if hv : v ∈ e.val then 0
        else independenceCoboundarySign e.val e.card_eq v •
          Finsupp.single (insertIndependenceEdge L e hv) r := by
  rw [← weightedBoundaryExtGen_const_one,
    constrainedZeroChainEquiv_weightedIndependenceCoboundary_single]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  split_ifs <;> simp

section TauCetiSimplicialBridge

universe u v

/-- Canonical bijection between `EdgeOfDim (simplicialToHypergraph K.toPreAbstractSimplicialComplex)
n` and `AbstractSimplicialComplex.RealizationCell K n`. -/
def edgeOfDimEquivRealizationCell {V : Type u} (K : AbstractSimplicialComplex V) (n : ℕ) :
    EdgeOfDim (simplicialToHypergraph K.toPreAbstractSimplicialComplex) n ≃
      AbstractSimplicialComplex.RealizationCell K n where
  toFun e := ⟨⟨e.val, by
    simpa using coe_mem_simplicialToHypergraph_edgeSet_iff.mp e.mem_edgeSet⟩, e.card_eq⟩
  invFun c := ⟨c.1.1,
    coe_mem_simplicialToHypergraph_edgeSet_iff.mpr (by simp), c.2⟩
  left_inv _ := EdgeOfDim.ext rfl
  right_inv _ := AbstractSimplicialComplex.RealizationCell.ext rfl

/-- Degreewise $R$-linear isomorphism identifying the degree-`n` term of
`constrainedChainComplex K.toPreAbstractSimplicialComplex _ 0` with
`TauCeti.OrderedSimplicialChain K R n`. -/
def constrainedChainEquivOrderedSimplicial {V : Type u} (K : AbstractSimplicialComplex V)
    (R : Type v) [CommRing R] (n : ℕ) :
    IntHyperedgeChain (simplicialToHypergraph K.toPreAbstractSimplicialComplex) R
        (constrainedDeg 0 0 n) ≃ₗ[R]
      TauCeti.OrderedSimplicialChain K R n :=
  (constrainedZeroChainEquiv (simplicialToHypergraph K.toPreAbstractSimplicialComplex) R n).trans
    (Finsupp.domLCongr (edgeOfDimEquivRealizationCell K n))

private lemma constrainedChainEquivOrderedSimplicial_comm_boundary {V : Type u} {R : Type v}
    [LinearOrder V] [Fintype V] [CommRing R] (K : AbstractSimplicialComplex V) (n : ℕ) :
    (constrainedChainEquivOrderedSimplicial K R n).toLinearMap ∘ₗ
        constrainedChainDiff K.toPreAbstractSimplicialComplex (usualBoundaryExtGen R) 0 n =
      TauCeti.OrderedSimplicialChain.boundary R n ∘ₗ
        (constrainedChainEquivOrderedSimplicial K R (n + 1)).toLinearMap := by
  apply LinearMap.ext; intro z
  obtain ⟨x, rfl⟩ := (constrainedChainEquivOrderedSimplicial K R (n + 1)).symm.surjective z
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  | single c r =>
    rw [← weightedBoundaryExtGen_const_one]
    simp only [constrainedChainEquivOrderedSimplicial, LinearEquiv.symm_trans_apply,
      LinearEquiv.trans_apply, Finsupp.domLCongr_symm, Finsupp.domLCongr_single,
      constrainedZeroChainEquiv_weightedSimplicialBoundary, usualSimplicialBoundaryOp_single,
      TauCeti.OrderedSimplicialChain.boundary_single, map_sum, map_smul]
    have hvemb : ⇑c.vertexEmbedding = ⇑(c.1.1.orderEmbOfFin c.2) :=
      Finset.orderEmbOfFin_unique c.2 c.vertexEmbedding_mem c.strictMono_vertexEmbedding
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 2
    apply AbstractSimplicialComplex.RealizationCell.ext
    rw [AbstractSimplicialComplex.RealizationCell.face_val, congrFun hvemb i]
    rfl

/-- Canonical chain isomorphism in `ChainComplex (ModuleCat R) ℕ` between the unweighted
constrained chain complex `constrainedChainComplex K.toPreAbstractSimplicialComplex
(usualBoundaryExtGen R) 0` of Example 4.6(1) and `TauCeti.orderedSimplicialChainComplex K R`. -/
def constrainedUsualChainComplexIsoOrderedSimplicial {V : Type u} {R : Type v}
    [LinearOrder V] [Fintype V] [CommRing R] (K : AbstractSimplicialComplex V) :
    constrainedChainComplex K.toPreAbstractSimplicialComplex (usualBoundaryExtGen R) 0 ≅
      TauCeti.orderedSimplicialChainComplex K R :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (constrainedChainEquivOrderedSimplicial K R n).toModuleIso ≪≫
      eqToIso (TauCeti.orderedSimplicialChainComplex_X R n).symm)
    (fun i j hij ↦ by
      obtain rfl : j + 1 = i := hij
      rw [constrainedChainComplex_d, TauCeti.orderedSimplicialChainComplex_d]
      simp only [Iso.trans_hom, eqToIso.hom, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp, LinearEquiv.toModuleIso_hom]
      rw [← Category.assoc, ← ModuleCat.ofHom_comp,
        ← constrainedChainEquivOrderedSimplicial_comm_boundary K j, ModuleCat.ofHom_comp,
        Category.assoc])

/-- Induced homology isomorphism in `ModuleCat R` identifying
`constrainedHomology K.toPreAbstractSimplicialComplex (usualBoundaryExtGen R) 0 n` with
`(TauCeti.orderedSimplicialChainComplex K R).homology n` (`\label{eq-ih-a1}`, line 1684). -/
def constrainedUsualHomologyIsoOrderedSimplicial {V : Type u} {R : Type v}
    [LinearOrder V] [Fintype V] [CommRing R] (K : AbstractSimplicialComplex V) (n : ℕ) :
    constrainedHomology K.toPreAbstractSimplicialComplex (usualBoundaryExtGen R) 0 n ≅
      (TauCeti.orderedSimplicialChainComplex K R).homology n :=
  (HomologicalComplex.homologyFunctor (ModuleCat.{max u v} R) (ComplexShape.down ℕ) n).mapIso
    (constrainedUsualChainComplexIsoOrderedSimplicial K)

end TauCetiSimplicialBridge

end Example45

/-! ### 4. Section 6.2 Localized Boundary, Coboundary, and Partition Decomposition -/

section Localization

variable {V R : Type*} [LinearOrder V] [CommRing R]

/-- Localized simplicial boundary $\partial_{n+1}(w, U) : R_{n+1}(\mathcal{K}) \to
R_n(\mathcal{K})$ with respect to $w : V \to R$ and $U \subseteq V$ (Section 6.2, lines 2265–2270).
-/
def localizedSimplicialBoundary (K : PreAbstractSimplicialComplex V) (w : V → R) (U : Finset V)
    (n : ℕ) :
    IntHyperedgeChain (simplicialToHypergraph K) R (constrainedDeg 0 0 (n + 1)) →ₗ[R]
      IntHyperedgeChain (simplicialToHypergraph K) R (constrainedDeg 0 0 n) :=
  constrainedChainDiff K (localizedBoundaryExtGen w U) 0 n

/-- Definitional expansion of `localizedSimplicialBoundary`. -/
theorem localizedSimplicialBoundary_def (K : PreAbstractSimplicialComplex V) (w : V → R)
    (U : Finset V) (n : ℕ) :
    localizedSimplicialBoundary K w U n =
      constrainedChainDiff K (localizedBoundaryExtGen w U) 0 n := rfl

/-- Decomposition $\partial_{n+1}(w, U) = \sum_{v \in U} w(v) \frac{\partial}{\partial v}$
(`main.tex` line 2269). -/
theorem localizedSimplicialBoundary_eq_sum (K : PreAbstractSimplicialComplex V) (w : V → R)
    (U : Finset V) (n : ℕ) :
    localizedSimplicialBoundary K w U n =
      ∑ v ∈ U, w v • constrainedChainDiff K (singlePartialExtGen R v) 0 n := by
  rw [localizedSimplicialBoundary_def, localizedBoundaryExtGen_def, constrainedChainDiff_sum]
  exact Finset.sum_congr rfl fun v _ ↦ constrainedChainDiff_smul K (w v) _ 0 n

@[simp]
theorem localizedSimplicialBoundary_comp (K : PreAbstractSimplicialComplex V) (w : V → R)
    (U : Finset V) (n : ℕ) :
    (localizedSimplicialBoundary K w U n).comp (localizedSimplicialBoundary K w U (n + 1)) = 0 :=
  constrainedChainDiff_comp K (localizedBoundaryExtGen w U) 0 n

/-- Localized homology $H_n(\mathcal{K}, w, U; R)$ of `K` with respect to `w` and `U`
(`main.tex` Section 6.2, lines 2276–2280). -/
abbrev localizedSimplicialHomology (K : PreAbstractSimplicialComplex V) (w : V → R)
    (U : Finset V) (n : ℕ) : ModuleCat R :=
  constrainedHomology K (localizedBoundaryExtGen w U) 0 n

/-- Localized independence coboundary $\partial^n(w, U) : R_n(\mathcal{L}) \to R_{n+1}(\mathcal{L})$
with respect to $w : V \to R$ and $U \subseteq V$ (Section 6.2, lines 2283–2288). -/
def localizedIndependenceCoboundary (L : IndependenceHypergraph V) (w : V → R) (U : Finset V)
    (n : ℕ) :
    IntHyperedgeChain L.toHypergraph R (constrainedDeg 0 0 n) →ₗ[R]
      IntHyperedgeChain L.toHypergraph R (constrainedDeg 0 0 (n + 1)) :=
  constrainedCochainDiff L (localizedBoundaryExtGen w U) 0 n

/-- Definitional expansion of `localizedIndependenceCoboundary`. -/
theorem localizedIndependenceCoboundary_def (L : IndependenceHypergraph V) (w : V → R)
    (U : Finset V) (n : ℕ) :
    localizedIndependenceCoboundary L w U n =
      constrainedCochainDiff L (localizedBoundaryExtGen w U) 0 n := rfl

/-- Decomposition $\partial^n(w, U) = \sum_{v \in U} w(v)\, dv$ (`main.tex` line 2287). -/
theorem localizedIndependenceCoboundary_eq_sum (L : IndependenceHypergraph V) (w : V → R)
    (U : Finset V) (n : ℕ) :
    localizedIndependenceCoboundary L w U n =
      ∑ v ∈ U, w v • constrainedCochainDiff L (singlePartialExtGen R v) 0 n := by
  rw [localizedIndependenceCoboundary_def, localizedBoundaryExtGen_def,
    constrainedCochainDiff_sum]
  exact Finset.sum_congr rfl fun v _ ↦ constrainedCochainDiff_smul L (w v) _ 0 n

@[simp]
theorem localizedIndependenceCoboundary_comp (L : IndependenceHypergraph V) (w : V → R)
    (U : Finset V) (n : ℕ) :
    (localizedIndependenceCoboundary L w U (n + 1)).comp
      (localizedIndependenceCoboundary L w U n) = 0 :=
  constrainedCochainDiff_comp L (localizedBoundaryExtGen w U) 0 n

/-- Localized cohomology $H^n(\mathcal{L}, w, U; R)$ of `L` with respect to `w` and `U`
(`main.tex` Section 6.2, lines 2294–2298). -/
abbrev localizedIndependenceCohomology (L : IndependenceHypergraph V) (w : V → R)
    (U : Finset V) (n : ℕ) : ModuleCat R :=
  constrainedCohomology L (localizedBoundaryExtGen w U) 0 n

omit [LinearOrder V] in
/-- Across any pairwise-disjoint `Fin k`-indexed partition `P` of a finite vertex set `V`,
`weightedBoundaryExtGen w` decomposes as $\sum_{i=1}^k \mathrm{localizedBoundaryExtGen}(w, P_i)$. -/
theorem weightedBoundaryExtGen_eq_sum_localized [Fintype V] [DecidableEq V]
    (w : V → R) {k : ℕ} {P : Fin k → Finset V}
    (hdisj : Pairwise (Disjoint on P))
    (hcov : Finset.univ.biUnion P = (Finset.univ : Finset V)) :
    weightedBoundaryExtGen w = ∑ i : Fin k, localizedBoundaryExtGen w (P i) := by
  rw [weightedBoundaryExtGen_def, ← hcov,
    Finset.sum_biUnion (fun i _ j _ hij ↦ hdisj hij)]
  rfl

/-- **Section 6.2 (`\label{eq-6.afv897eee}`, line 2273)**: partition localization decomposition
$\partial_{n+1}(w) = \sum_{i=1}^k \partial_{n+1}(w, V_i)$ of the weighted simplicial boundary. -/
theorem weightedSimplicialBoundary_eq_sum_localized [Fintype V]
    (K : PreAbstractSimplicialComplex V) (w : V → R) {k : ℕ} {P : Fin k → Finset V}
    (hdisj : Pairwise (Disjoint on P))
    (hcov : Finset.univ.biUnion P = (Finset.univ : Finset V)) (n : ℕ) :
    constrainedChainDiff K (weightedBoundaryExtGen w) 0 n =
      ∑ i : Fin k, localizedSimplicialBoundary K w (P i) n := by
  rw [weightedBoundaryExtGen_eq_sum_localized w hdisj hcov, constrainedChainDiff_sum]
  rfl

/-- **Section 6.2 (`\label{eq-6.afv897fff}`, line 2291)**: partition localization decomposition
$\partial^n(w) = \sum_{i=1}^k \partial^n(w, V_i)$ of the weighted independence coboundary. -/
theorem weightedIndependenceCoboundary_eq_sum_localized [Fintype V]
    (L : IndependenceHypergraph V) (w : V → R) {k : ℕ} {P : Fin k → Finset V}
    (hdisj : Pairwise (Disjoint on P))
    (hcov : Finset.univ.biUnion P = (Finset.univ : Finset V)) (n : ℕ) :
    constrainedCochainDiff L (weightedBoundaryExtGen w) 0 n =
      ∑ i : Fin k, localizedIndependenceCoboundary L w (P i) n := by
  rw [weightedBoundaryExtGen_eq_sum_localized w hdisj hcov, constrainedCochainDiff_sum]
  rfl

/-- Specialization of `\label{eq-6.afv897eee}` to $w \equiv 1$ (`main.tex` lines 2300–2301). -/
theorem usualSimplicialBoundary_eq_sum_localized [Fintype V]
    (K : PreAbstractSimplicialComplex V) {k : ℕ} {P : Fin k → Finset V}
    (hdisj : Pairwise (Disjoint on P))
    (hcov : Finset.univ.biUnion P = (Finset.univ : Finset V)) (n : ℕ) :
    constrainedChainDiff K (usualBoundaryExtGen R) 0 n =
      ∑ i : Fin k, localizedSimplicialBoundary K (fun _ ↦ (1 : R)) (P i) n :=
  weightedSimplicialBoundary_eq_sum_localized K (fun _ ↦ (1 : R)) hdisj hcov n

/-- Specialization of `\label{eq-6.afv897fff}` to $w \equiv 1$ (`main.tex` lines 2300–2301). -/
theorem usualIndependenceCoboundary_eq_sum_localized [Fintype V]
    (L : IndependenceHypergraph V) {k : ℕ} {P : Fin k → Finset V}
    (hdisj : Pairwise (Disjoint on P))
    (hcov : Finset.univ.biUnion P = (Finset.univ : Finset V)) (n : ℕ) :
    constrainedCochainDiff L (usualBoundaryExtGen R) 0 n =
      ∑ i : Fin k, localizedIndependenceCoboundary L (fun _ ↦ (1 : R)) (P i) n :=
  weightedIndependenceCoboundary_eq_sum_localized L (fun _ ↦ (1 : R)) hdisj hcov n

end Localization

end

end Papers.arxiv_2310_13449

end
