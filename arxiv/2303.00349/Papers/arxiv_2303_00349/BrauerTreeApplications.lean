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

public import PaperLib.RepresentationTheory.BrauerConfiguration.BrauerTreeDerived
public import PaperLib.RingTheory.Morita.HochschildInvariance
public import Papers.arxiv_2303_00349.HochschildDimension

import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Applications to Multiplicity-One Brauer Tree Algebras and Derived Equivalences

This module formalizes the concluding applications and remarks of Section 4 of Yanbo Li and Zeren
Zheng, *"Derivations and Hochschild cohomology of zigzag algebras"* (`arXiv:2303.00349v1`):

1. **Single-vertex trees and path Brauer tree benchmarks under standard Lean axioms**:
   - Single-vertex zigzag algebras are canonically isomorphic to `DualNumber K`
     (`zigzagAlgebraEquivDualNumberOfSubsingleton`), extending $\dim_K \mathrm{HH}^1(Z(\Gamma)) = 1$
     to all finite trees $|\Gamma_0| \ge 1$ whenever $(2 : K) \neq 0$
     (`finrank_hochschild_one_zigzagAlgebra_of_two_ne_zero`).
   - Direct isomorphism transfers for the path Brauer tree `BrauerConfiguration.pathBrauerTree`
     (`finrank_hochschild_zero_pathBrauerTree_full`,
     `finrank_hochschild_one_pathBrauerTree_of_two_le`,
     `finrank_hochschild_one_pathBrauerTree_full_of_two_le`, and
     `intendedDomain_pathBrauerTree3_benchmark`) under standard Lean axioms.
2. **Sharpness counterexamples for degenerate single-edge Brauer trees and non-tree graphs**:
   - Over $\mathbb{F}_2$ (`ZMod 2`), the unpruned single-edge multiplicity-one Brauer tree algebra
     `allTruncatedEdgeBrauerConfig.FullBrauerAlgebra (ZMod 2)` and the rank-one zigzag algebra
     `zigzagAlgebra (ZMod 2) (⊥ : SimpleGraph (Fin 1))` both have $\dim_{\mathbb{F}_2} \mathrm{HH}^1
     = 2 \neq 1$, while the pruned single-edge `allTruncatedEdgeBrauerConfig.BrauerAlgebra K`
     collapses to $K$ and has $\dim_K \mathrm{HH}^1 = 0 \neq 1$ over every field $K$.
   - On the connected $3$-cycle `(⊤ : SimpleGraph (Fin 3))`, $\dim_K \mathrm{HH}^1 = 2 \neq 1$.
3. **Multiplicity-one Brauer tree algebras**:
   - Combining Rickard's derived Morita classification of Brauer tree algebras with Rickard–Keller
     derived invariance of Hochschild cohomology and $\dim_K \mathrm{HH}^1(Z(A_e)) = 1$ yields
     $\dim_K \mathrm{HH}^1 = 1$ for every nondegenerate multiplicity-one Brauer tree algebra (both
     pruned `BrauerAlgebra` and unpruned `FullBrauerAlgebra`, equivalently $e = |\Gamma_1| \ge 2$)
     over an arbitrary field $K$ of any characteristic, and for every unpruned multiplicity-one
     `FullBrauerAlgebra` with $e \ge 1$ whenever $(2 : K) \neq 0$.
4. **Algebras derived equivalent to a tree zigzag algebra**:
   - Every $K$-algebra derived Morita equivalent (or $D(\mathrm{Mod})$-, $D^b(\mathrm{Mod})$-, or
     $D^b_{\mathrm{fg}}(\mathrm{Mod})$-equivalent) to the zigzag algebra $Z(\Gamma)$ of a finite
     tree $\Gamma$ on $|\Gamma_0| > 1$ vertices (or $|\Gamma_0| \ge 1$ when $(2 : K) \neq 0$) has
     first Hochschild cohomology of $K$-dimension $1$.

## Main declarations

* Proved under standard Lean axioms:
  `zigzagAlgebraEquivDualNumberOfSubsingleton`,
  `finrank_hochschild_one_zigzagAlgebra_of_two_ne_zero`,
  `finrank_hochschild_zero_pathBrauerTree_full`,
  `finrank_hochschild_one_pathBrauerTree_full_of_two_le`,
  `finrank_hochschild_one_pathBrauerTree_of_two_le`,
  `intendedDomain_pathBrauerTree3_benchmark`,
  `finrank_hochschild_one_fullBrauerTree_card_one_of_two_eq_zero`,
  `finrank_hochschild_one_allTruncatedEdge_fullBrauer_zmod2`,
  `finrank_hochschild_one_allTruncatedEdge_fullBrauer_zmod2_ne_one`,
  `allTruncatedEdgeBrauerAlgEquivSelf`,
  `finrank_hochschild_one_allTruncatedEdge_brauerAlgebra`,
  `finrank_hochschild_one_allTruncatedEdge_brauerAlgebra_ne_one`,
  `finrank_hochschild_one_zigzagAlgebra_fin1_zmod2`,
  `finrank_hochschild_one_zigzagAlgebra_fin1_zmod2_ne_one`,
  `finrank_hochschild_one_zigzagAlgebra_completeGraph_fin3`,
  `isNoetherianRing_zigzagAlgebra`,
  `finrank_hochschild_zero_of_isDerivedMoritaEquivalent_zigzagAlgebra`.
* Proved from `rickard_brauerTree_isDerivedMoritaEquivalent` and
  `rickard_derivedInvariant_hochschildBimoduleCohomology`:
  `finrank_hochschild_zero_fullBrauerTree`,
  `finrank_hochschild_zero_brauerTree_of_isNondegenerate`,
  `finrank_hochschild_one_fullBrauerTree_of_two_le_card_polygon`,
  `finrank_hochschild_one_brauerTree_of_two_le_card_polygon`,
  `finrank_hochschild_one_brauerTree_of_isNondegenerate`,
  `finrank_hochschild_one_fullBrauerTree_of_isNondegenerate`,
  `finrank_hochschild_one_fullBrauerTree_of_two_ne_zero`,
  `finrank_hochschild_one_of_isDerivedMoritaEquivalent_zigzagAlgebra`,
  `finrank_hochschild_one_of_isDerivedMoritaEquivalent_zigzagAlgebra_of_two_ne_zero`,
  `finrank_hochschild_one_of_isUnboundedDerivedEquivalent_zigzagAlgebra`,
  `finrank_hochschild_one_of_isBoundedDerivedEquivalent_zigzagAlgebra`,
  `finrank_hochschild_one_of_isBoundedFgDerivedEquivalent_zigzagAlgebra`.

## Source correspondence

Section 4 of `main.tex` (`arXiv:2303.00349v1`):
- Corollary 4.4 (`main.tex:339-341`): `finrank_hochschild_one_brauerTree_of_isNondegenerate`,
  `finrank_hochschild_one_fullBrauerTree_of_isNondegenerate`,
  `finrank_hochschild_one_fullBrauerTree_of_two_le_card_polygon`,
  `finrank_hochschild_one_brauerTree_of_two_le_card_polygon`,
  `finrank_hochschild_one_fullBrauerTree_of_two_ne_zero` (with degree-zero companions
  `finrank_hochschild_zero_fullBrauerTree` and
  `finrank_hochschild_zero_brauerTree_of_isNondegenerate` and standard-axiom path-tree
  specializations `finrank_hochschild_one_pathBrauerTree_of_two_le`,
  `finrank_hochschild_one_pathBrauerTree_full_of_two_le`, and
  `intendedDomain_pathBrauerTree3_benchmark`).
- Remarks 4.5(1) (`main.tex:344-345`): `isNoetherianRing_zigzagAlgebra`,
  `finrank_hochschild_zero_of_isDerivedMoritaEquivalent_zigzagAlgebra`,
  `finrank_hochschild_one_of_isDerivedMoritaEquivalent_zigzagAlgebra`,
  `finrank_hochschild_one_of_isDerivedMoritaEquivalent_zigzagAlgebra_of_two_ne_zero`,
  `finrank_hochschild_one_of_isUnboundedDerivedEquivalent_zigzagAlgebra`,
  `finrank_hochschild_one_of_isBoundedDerivedEquivalent_zigzagAlgebra`,
  `finrank_hochschild_one_of_isBoundedFgDerivedEquivalent_zigzagAlgebra`.
- Remarks 4.5(2) (`main.tex:347-348`): path-tree transfers
  `finrank_hochschild_zero_pathBrauerTree_full`, `finrank_hochschild_one_pathBrauerTree_of_two_le`,
  and `finrank_hochschild_one_pathBrauerTree_full_of_two_le` complementing
  `finrank_hochschild_zero_typeAZigzagAlgebra` and `finrank_hochschild_one_typeAZigzagAlgebra` in
  `HochschildDimension.lean`.

## Formalization Notes

- **Corollary 4.4 (`main.tex:339-341`)**: Stated without excluding the degenerate single-edge
  multiplicity-one Brauer tree ($e = |\Gamma_1| = 1$, which corresponds under Rickard's theorem to
  the single-vertex type-$A_1$ zigzag algebra $Z(A_1) \cong K[\varepsilon]/(\varepsilon^2)$ where
  Theorem 4.3's standing hypothesis $|\Gamma_0| > 1$ fails).
  - For the unpruned single-edge multiplicity-one Brauer tree algebra
    `BrauerConfiguration.allTruncatedEdgeBrauerConfig.FullBrauerAlgebra (ZMod 2)` over
    $\mathbb{F}_2$, $\dim_{\mathbb{F}_2} \mathrm{HH}^1 = 2 \neq 1$
    (`finrank_hochschild_one_allTruncatedEdge_fullBrauer_zmod2_ne_one`).
  - For the pruned single-edge algebra
    `BrauerConfiguration.allTruncatedEdgeBrauerConfig.BrauerAlgebra K`, both leaf cycles are
    truncated so the algebra is isomorphic to $K$ (`allTruncatedEdgeBrauerAlgEquivSelf`) and
    $\dim_K \mathrm{HH}^1 = 0 \neq 1$ over every field $K$
    (`finrank_hochschild_one_allTruncatedEdge_brauerAlgebra_ne_one`).
  - Sharp repairs proved here: (a) under nondegeneracy `[Γ.IsNondegenerate]` (equivalently
    $2 \le |\Gamma_1|$), both `Γ.BrauerAlgebra K` and `Γ.FullBrauerAlgebra K` have
    $\dim_K \mathrm{HH}^1 = 1$ in all characteristics; (b) when $(2 : K) \neq 0$,
    `Γ.FullBrauerAlgebra K` has $\dim_K \mathrm{HH}^1 = 1$ for all $e \ge 1$.
- **Remarks 4.5(1) (`main.tex:344-345`)**: Implicitly carries Theorem 4.3's tree and
  $|\Gamma_0| > 1$ hypotheses on $\Gamma$: on the one-vertex tree `(⊥ : SimpleGraph (Fin 1))`
  over $\mathbb{F}_2$, $\dim_{\mathbb{F}_2} \mathrm{HH}^1 = 2 \neq 1$
  (`finrank_hochschild_one_zigzagAlgebra_fin1_zmod2_ne_one`), and on the connected $3$-cycle
  `(⊤ : SimpleGraph (Fin 3))`, $\dim_K \mathrm{HH}^1 = 2 \neq 1$
  (`finrank_hochschild_one_zigzagAlgebra_completeGraph_fin3`).
  See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2303_00349

open CategoryTheory TauCeti PaperLib PaperLib.RingTheory.Morita

section StandardAxiomBaseCases

/-- Over any commutative ring $K$, the zigzag algebra of a graph on a nonempty subsingleton vertex
type is canonically $K$-algebra isomorphic to `DualNumber K`. -/
noncomputable def zigzagAlgebraEquivDualNumberOfSubsingleton (K : Type*) [CommRing K]
    {V : Type*} [Finite V] [Nonempty V] [Subsingleton V] (G : SimpleGraph V) :
    zigzagAlgebra K G ≃ₐ[K] DualNumber K := by
  let v₀ : V := Classical.arbitrary V
  let eV : V ≃ Fin 1 :=
    { toFun := fun _ ↦ 0
      invFun := fun _ ↦ v₀
      left_inv := fun v ↦ Subsingleton.elim v₀ v
      right_inv := fun i ↦ Subsingleton.elim 0 i }
  let gIso : G ≃g (⊥ : SimpleGraph (Fin 1)) :=
    { toEquiv := eV
      map_rel_iff' := @fun u v ↦ by
        simp only [SimpleGraph.bot_adj, false_iff]
        intro hadj
        exact G.loopless.irrefl u (Subsingleton.elim v u ▸ hadj) }
  exact (zigzagAlgebraEquiv K G gIso).trans (zigzagAlgebraEquivA1 K)

/-- Over a field $K$ with $(2 : K) \neq 0$, the first Hochschild cohomology group of the zigzag
algebra $Z(\Gamma)$ of any finite tree $\Gamma$ (including single-vertex trees $|\Gamma_0| = 1$)
has $K$-dimension $1$. -/
theorem finrank_hochschild_one_zigzagAlgebra_of_two_ne_zero {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) {V : Type*} [Finite V] {G : SimpleGraph V} (hG : G.IsTree) :
    Module.finrank K
      (HochschildCohomology.BimoduleCohomology K (zigzagAlgebra K G) (zigzagAlgebra K G) 1) =
      1 := by
  by_cases hnt : Nontrivial V
  · exact finrank_hochschild_one_zigzagAlgebra K hG
  · have : Subsingleton V := not_nontrivial_iff_subsingleton.mp hnt
    have : Nonempty V := hG.connected.nonempty
    rw [(PaperLib.AlgEquiv.bimoduleCohomologyEquiv
        (zigzagAlgebraEquivDualNumberOfSubsingleton K G) 1).finrank_eq,
      HochschildCohomology.finrank_bimoduleCohomology_dualNumber_one_of_two_ne_zero h2]

/-- Over any field $K$ and any $e \ge 1$, the degree-zero Hochschild cohomology of the unpruned
linear path Brauer tree algebra `(pathBrauerTree e).FullBrauerAlgebra K` has $K$-dimension
$e + 1$. -/
theorem finrank_hochschild_zero_pathBrauerTree_full (K : Type*) [Field K] (e : ℕ) [NeZero e] :
    Module.finrank K (HochschildCohomology.BimoduleCohomology K
      ((BrauerConfiguration.pathBrauerTree e).FullBrauerAlgebra K)
      ((BrauerConfiguration.pathBrauerTree e).FullBrauerAlgebra K) 0) = e + 1 := by
  rw [(PaperLib.AlgEquiv.bimoduleCohomologyEquiv
    (BrauerConfiguration.pathBrauerTreeFullAlgEquivZigzag K e) 0).finrank_eq]
  exact finrank_hochschild_zero_typeAZigzagAlgebra K (Nat.one_le_iff_ne_zero.mpr (NeZero.ne e))

/-- Over any field $K$ and any $e \ge 2$, the first Hochschild cohomology of the unpruned linear
path Brauer tree algebra `(pathBrauerTree e).FullBrauerAlgebra K` has $K$-dimension $1$ under
standard Lean axioms. -/
theorem finrank_hochschild_one_pathBrauerTree_full_of_two_le (K : Type*) [Field K]
    {e : ℕ} [NeZero e] (he : 2 ≤ e) :
    Module.finrank K (HochschildCohomology.BimoduleCohomology K
      ((BrauerConfiguration.pathBrauerTree e).FullBrauerAlgebra K)
      ((BrauerConfiguration.pathBrauerTree e).FullBrauerAlgebra K) 1) = 1 := by
  rw [(PaperLib.AlgEquiv.bimoduleCohomologyEquiv
    (BrauerConfiguration.pathBrauerTreeFullAlgEquivZigzag K e) 1).finrank_eq]
  exact finrank_hochschild_one_typeAZigzagAlgebra K he

/-- Over any field $K$ and any $e \ge 2$, the first Hochschild cohomology of the pruned linear
path Brauer tree algebra `(pathBrauerTree e).BrauerAlgebra K` has $K$-dimension $1$ under standard
Lean axioms. -/
theorem finrank_hochschild_one_pathBrauerTree_of_two_le (K : Type*) [Field K]
    {e : ℕ} [NeZero e] (he : 2 ≤ e) :
    Module.finrank K (HochschildCohomology.BimoduleCohomology K
      ((BrauerConfiguration.pathBrauerTree e).BrauerAlgebra K)
      ((BrauerConfiguration.pathBrauerTree e).BrauerAlgebra K) 1) = 1 := by
  rw [(PaperLib.AlgEquiv.bimoduleCohomologyEquiv
    (BrauerConfiguration.pathBrauerTreeAlgEquivZigzag K e he) 1).finrank_eq]
  exact finrank_hochschild_one_typeAZigzagAlgebra K he

/-- Concrete intended-domain verification on `BrauerConfiguration.pathBrauerTree 3` over
$\mathbb{Q}$ under standard Lean axioms: `pathBrauerTree 3` is a nondegenerate multiplicity-free
Brauer tree with $3$ polygons, $\dim_{\mathbb{Q}} \mathrm{HH}^0 = 4$, and
$\dim_{\mathbb{Q}} \mathrm{HH}^1 = 1$ for both the pruned and unpruned Brauer tree algebras. -/
theorem intendedDomain_pathBrauerTree3_benchmark :
    (BrauerConfiguration.pathBrauerTree 3).IsBrauerTree ∧
      (BrauerConfiguration.pathBrauerTree 3).IsNondegenerate ∧
      (BrauerConfiguration.pathBrauerTree 3).IsMultiplicityFree ∧
      Nat.card (BrauerConfiguration.pathBrauerTree 3).Polygon = 3 ∧
      Module.finrank ℚ (HochschildCohomology.BimoduleCohomology ℚ
        ((BrauerConfiguration.pathBrauerTree 3).BrauerAlgebra ℚ)
        ((BrauerConfiguration.pathBrauerTree 3).BrauerAlgebra ℚ) 0) = 4 ∧
      Module.finrank ℚ (HochschildCohomology.BimoduleCohomology ℚ
        ((BrauerConfiguration.pathBrauerTree 3).BrauerAlgebra ℚ)
        ((BrauerConfiguration.pathBrauerTree 3).BrauerAlgebra ℚ) 1) = 1 ∧
      Module.finrank ℚ (HochschildCohomology.BimoduleCohomology ℚ
        ((BrauerConfiguration.pathBrauerTree 3).FullBrauerAlgebra ℚ)
        ((BrauerConfiguration.pathBrauerTree 3).FullBrauerAlgebra ℚ) 1) = 1 := by
  have hnd : (BrauerConfiguration.pathBrauerTree 3).IsNondegenerate :=
    BrauerConfiguration.IsBrauerTree.isNondegenerate_of_two_le_card_polygon
      (by rw [BrauerConfiguration.card_polygon_pathBrauerTree]; omega)
  refine ⟨inferInstance, hnd, inferInstance, BrauerConfiguration.card_polygon_pathBrauerTree 3,
    ?_, finrank_hochschild_one_pathBrauerTree_of_two_le ℚ (by omega),
    finrank_hochschild_one_pathBrauerTree_full_of_two_le ℚ (by omega)⟩
  rw [(PaperLib.AlgEquiv.bimoduleCohomologyEquiv
    ((BrauerConfiguration.pathBrauerTree 3).fullBrauerAlgEquiv ℚ).symm 0).finrank_eq]
  exact finrank_hochschild_zero_pathBrauerTree_full ℚ 3

end StandardAxiomBaseCases

section BoundaryCounterexamples

/-- Over any field $K$ of characteristic $2$, the unpruned full Brauer algebra of any
multiplicity-free single-edge Brauer tree (`Nat.card Γ.Polygon = 1`) has first Hochschild
cohomology of $K$-dimension $2$. -/
theorem finrank_hochschild_one_fullBrauerTree_card_one_of_two_eq_zero {K : Type*} [Field K]
    (h2 : (2 : K) = 0) {H : Type*} [Finite H] (Γ : BrauerConfiguration H)
    [Γ.IsBrauerTree] [Γ.IsMultiplicityFree] (hcard : Nat.card Γ.Polygon = 1) :
    Module.finrank K (HochschildCohomology.BimoduleCohomology K
      (Γ.FullBrauerAlgebra K) (Γ.FullBrauerAlgebra K) 1) = 2 := by
  rw [(PaperLib.AlgEquiv.bimoduleCohomologyEquiv
    (BrauerConfiguration.fullBrauerAlgEquivDualNumberOfBrauerTreeCardOne K Γ hcard) 1).finrank_eq,
    HochschildCohomology.finrank_bimoduleCohomology_dualNumber_one_of_two_eq_zero h2]

/-- Over $\mathbb{F}_2$ (`ZMod 2`), the unpruned single-edge multiplicity-one Brauer tree algebra
`allTruncatedEdgeBrauerConfig.FullBrauerAlgebra (ZMod 2)` has first Hochschild cohomology of
dimension $2$. -/
theorem finrank_hochschild_one_allTruncatedEdge_fullBrauer_zmod2 :
    Module.finrank (ZMod 2) (HochschildCohomology.BimoduleCohomology (ZMod 2)
      (BrauerConfiguration.allTruncatedEdgeBrauerConfig.FullBrauerAlgebra (ZMod 2))
      (BrauerConfiguration.allTruncatedEdgeBrauerConfig.FullBrauerAlgebra (ZMod 2)) 1) = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact finrank_hochschild_one_fullBrauerTree_card_one_of_two_eq_zero
    (by simpa using ZMod.natCast_self 2)
    BrauerConfiguration.allTruncatedEdgeBrauerConfig
    BrauerConfiguration.card_polygon_allTruncatedEdgeBrauerConfig

/-- Bundled characteristic-$2$ single-edge counterexample: `allTruncatedEdgeBrauerConfig` is a
multiplicity-free Brauer tree whose unpruned full Brauer algebra over `ZMod 2` has first
Hochschild cohomology dimension $\neq 1$. -/
theorem finrank_hochschild_one_allTruncatedEdge_fullBrauer_zmod2_ne_one :
    BrauerConfiguration.allTruncatedEdgeBrauerConfig.IsBrauerTree ∧
      BrauerConfiguration.allTruncatedEdgeBrauerConfig.IsMultiplicityFree ∧
      Module.finrank (ZMod 2) (HochschildCohomology.BimoduleCohomology (ZMod 2)
        (BrauerConfiguration.allTruncatedEdgeBrauerConfig.FullBrauerAlgebra (ZMod 2))
        (BrauerConfiguration.allTruncatedEdgeBrauerConfig.FullBrauerAlgebra (ZMod 2)) 1) ≠ 1 := by
  refine ⟨inferInstance, inferInstance, ?_⟩
  rw [finrank_hochschild_one_allTruncatedEdge_fullBrauer_zmod2]
  omega

private lemma vertexIdem_allTruncatedEdge_eq_one (K : Type*) [CommRing K]
    (U : BrauerConfiguration.allTruncatedEdgeBrauerConfig.Polygon) :
    BrauerConfiguration.allTruncatedEdgeBrauerConfig.vertexIdem K U = 1 := by
  classical
  rw [← BrauerConfiguration.allTruncatedEdgeBrauerConfig.sum_vertexIdem K]
  exact (Finset.sum_eq_single U (fun V _ hne ↦ False.elim (hne (Subsingleton.elim V U)))
    (fun hmem ↦ False.elim (hmem (Finset.mem_univ U)))).symm

/-- Over any field $K$, the pruned Brauer algebra of the single-edge all-truncated Brauer tree
`allTruncatedEdgeBrauerConfig` is canonically $K$-algebra isomorphic to $K$. -/
noncomputable def allTruncatedEdgeBrauerAlgEquivSelf (K : Type*) [Field K] :
    BrauerConfiguration.allTruncatedEdgeBrauerConfig.BrauerAlgebra K ≃ₐ[K] K := by
  refine (AlgEquiv.ofBijective
    (Algebra.ofId K (BrauerConfiguration.allTruncatedEdgeBrauerConfig.BrauerAlgebra K))
    ⟨(Algebra.ofId K _).toRingHom.injective, fun x ↦ ?_⟩).symm
  obtain ⟨f, rfl⟩ := BrauerConfiguration.allTruncatedEdgeBrauerConfig.mkQBrauerAlgebra_surjective
    K x
  induction f using TauCeti.PathAlgebra.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add f₁ f₂ hf₁ hf₂ =>
    obtain ⟨c₁, hc₁⟩ := hf₁
    obtain ⟨c₂, hc₂⟩ := hf₂
    exact ⟨c₁ + c₂, by rw [map_add, map_add, hc₁, hc₂]⟩
  | single w c =>
    rcases w with ⟨u, v, p⟩
    cases p with
    | nil =>
      refine ⟨c, ?_⟩
      rw [TauCeti.PathAlgebra.single_eq_smul_ofPath, map_smul]
      have hpath : (TauCeti.PathAlgebra.ofPath ⟨u, u, Quiver.Path.nil⟩ :
          TauCeti.pathAlgebra K BrauerConfiguration.allTruncatedEdgeBrauerConfig.QuiverVertex) =
          TauCeti.PathAlgebra.vertexIdempotent K ⟨u.polygon⟩ := by
        cases u
        rw [TauCeti.PathAlgebra.vertexIdempotent_eq_ofPath]
      rw [hpath, ← BrauerConfiguration.vertexIdem_def,
        vertexIdem_allTruncatedEdge_eq_one K u.polygon, Algebra.ofId_apply,
        Algebra.algebraMap_eq_smul_one]
    | cons _ e =>
      exact False.elim (e.not_isTruncated
        (BrauerConfiguration.isTruncated_allTruncatedEdgeBrauerConfig _))

/-- Over every field $K$, the pruned Brauer algebra of the degenerate single-edge Brauer tree
`allTruncatedEdgeBrauerConfig` has vanishing first Hochschild cohomology ($\dim_K \mathrm{HH}^1 =
0$). -/
theorem finrank_hochschild_one_allTruncatedEdge_brauerAlgebra (K : Type*) [Field K] :
    Module.finrank K (HochschildCohomology.BimoduleCohomology K
      (BrauerConfiguration.allTruncatedEdgeBrauerConfig.BrauerAlgebra K)
      (BrauerConfiguration.allTruncatedEdgeBrauerConfig.BrauerAlgebra K) 1) = 0 := by
  rw [(PaperLib.AlgEquiv.bimoduleCohomologyEquiv
      (allTruncatedEdgeBrauerAlgEquivSelf K) 1).finrank_eq,
    HochschildCohomology.finrank_bimoduleCohomology_self_one K]

/-- Bundled pruned single-edge counterexample over an arbitrary field $K$:
`allTruncatedEdgeBrauerConfig` is a multiplicity-free Brauer tree whose pruned `BrauerAlgebra K`
has first Hochschild cohomology dimension $0 \neq 1$. -/
theorem finrank_hochschild_one_allTruncatedEdge_brauerAlgebra_ne_one (K : Type*) [Field K] :
    BrauerConfiguration.allTruncatedEdgeBrauerConfig.IsBrauerTree ∧
      BrauerConfiguration.allTruncatedEdgeBrauerConfig.IsMultiplicityFree ∧
      Module.finrank K (HochschildCohomology.BimoduleCohomology K
        (BrauerConfiguration.allTruncatedEdgeBrauerConfig.BrauerAlgebra K)
        (BrauerConfiguration.allTruncatedEdgeBrauerConfig.BrauerAlgebra K) 1) ≠ 1 := by
  refine ⟨inferInstance, inferInstance, ?_⟩
  rw [finrank_hochschild_one_allTruncatedEdge_brauerAlgebra K]
  omega

/-- Over $\mathbb{F}_2$ (`ZMod 2`), the zigzag algebra of the one-vertex tree
`(⊥ : SimpleGraph (Fin 1))` has first Hochschild cohomology of dimension $2$. -/
theorem finrank_hochschild_one_zigzagAlgebra_fin1_zmod2 :
    Module.finrank (ZMod 2) (HochschildCohomology.BimoduleCohomology (ZMod 2)
      (zigzagAlgebra (ZMod 2) (⊥ : SimpleGraph (Fin 1)))
      (zigzagAlgebra (ZMod 2) (⊥ : SimpleGraph (Fin 1))) 1) = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [(PaperLib.AlgEquiv.bimoduleCohomologyEquiv
      (zigzagAlgebraEquivA1 (ZMod 2)) 1).finrank_eq,
    HochschildCohomology.finrank_bimoduleCohomology_dualNumber_one_of_two_eq_zero
      (by simpa using ZMod.natCast_self 2)]

/-- Single-vertex tree sharpness witness over `ZMod 2`: `(⊥ : SimpleGraph (Fin 1))` is a tree and
its zigzag algebra is derived Morita equivalent to itself, yet $\dim_{\mathbb{F}_2} \mathrm{HH}^1 =
2 \neq 1$. -/
theorem finrank_hochschild_one_zigzagAlgebra_fin1_zmod2_ne_one :
    (⊥ : SimpleGraph (Fin 1)).IsTree ∧
      IsDerivedMoritaEquivalent (ZMod 2)
        (zigzagAlgebra (ZMod 2) (⊥ : SimpleGraph (Fin 1)))
        (zigzagAlgebra (ZMod 2) (⊥ : SimpleGraph (Fin 1))) ∧
      Module.finrank (ZMod 2) (HochschildCohomology.BimoduleCohomology (ZMod 2)
        (zigzagAlgebra (ZMod 2) (⊥ : SimpleGraph (Fin 1)))
        (zigzagAlgebra (ZMod 2) (⊥ : SimpleGraph (Fin 1))) 1) ≠ 1 := by
  have hTree : (⊥ : SimpleGraph (Fin 1)).IsTree :=
    ⟨⟨fun u v ↦ by fin_cases u; fin_cases v; rfl⟩,
      fun _ p hp ↦ by cases p with | nil => exact hp.ne_nil rfl | cons h _ => exact False.elim h⟩
  refine ⟨hTree, IsDerivedMoritaEquivalent.refl _ _, ?_⟩
  rw [finrank_hochschild_one_zigzagAlgebra_fin1_zmod2]
  omega

/-- Non-tree connected graph sharpness witness: on the complete graph `(⊤ : SimpleGraph (Fin 3))`
($3$-cycle $C_3$), the zigzag algebra has first Hochschild cohomology of $K$-dimension $2 \neq 1$
over every field $K$. -/
theorem finrank_hochschild_one_zigzagAlgebra_completeGraph_fin3 (K : Type*) [Field K] :
    (⊤ : SimpleGraph (Fin 3)).Connected ∧
      ¬ (⊤ : SimpleGraph (Fin 3)).IsTree ∧
      Module.finrank K (HochschildCohomology.BimoduleCohomology K
        (zigzagAlgebra K (⊤ : SimpleGraph (Fin 3)))
        (zigzagAlgebra K (⊤ : SimpleGraph (Fin 3))) 1) = 2 := by
  have hconn : (⊤ : SimpleGraph (Fin 3)).Connected := SimpleGraph.connected_top
  have hedge : (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 := by decide
  refine ⟨hconn, fun hT ↦ ?_, ?_⟩
  · have hc := hT.card_edgeFinset
    rw [hedge, Fintype.card_fin] at hc
    omega
  · rw [finrank_hochschild_one_zigzagAlgebra_of_connected K hconn, hedge, Fintype.card_fin]

end BoundaryCounterexamples

section MultiplicityOneBrauerTrees

/-- Over any field $K$, the degree-zero Hochschild cohomology of the unpruned full Brauer algebra
of any multiplicity-free Brauer tree $\Gamma$ has $K$-dimension $|\Gamma_1| + 1$. -/
theorem finrank_hochschild_zero_fullBrauerTree (K : Type*) [Field K] {H : Type*} [Finite H]
    (Γ : BrauerConfiguration H) [Γ.IsBrauerTree] [Γ.IsMultiplicityFree] :
    Module.finrank K (HochschildCohomology.BimoduleCohomology K
      (Γ.FullBrauerAlgebra K) (Γ.FullBrauerAlgebra K) 0) = Nat.card Γ.Polygon + 1 := by
  have hpos : 1 ≤ Nat.card Γ.Polygon := by
    have : Nonempty Γ.Polygon := Γ.polygon_nonempty
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt Nat.card_pos)
  rw [HochschildCohomology.finrank_bimoduleCohomology_zero_eq_of_isDerivedMoritaEquivalent K
    (BrauerConfiguration.isDerivedMoritaEquivalent_fullBrauerAlgebra_zigzagAlgebra_pathGraph K Γ)]
  exact finrank_hochschild_zero_typeAZigzagAlgebra K hpos

/-- Over any field $K$, the degree-zero Hochschild cohomology of the pruned Brauer algebra of any
nondegenerate multiplicity-free Brauer tree $\Gamma$ has $K$-dimension $|\Gamma_1| + 1$. -/
theorem finrank_hochschild_zero_brauerTree_of_isNondegenerate (K : Type*) [Field K]
    {H : Type*} [Finite H] (Γ : BrauerConfiguration H)
    [Γ.IsBrauerTree] [Γ.IsNondegenerate] [Γ.IsMultiplicityFree] :
    Module.finrank K (HochschildCohomology.BimoduleCohomology K
      (Γ.BrauerAlgebra K) (Γ.BrauerAlgebra K) 0) = Nat.card Γ.Polygon + 1 := by
  rw [(PaperLib.AlgEquiv.bimoduleCohomologyEquiv (Γ.fullBrauerAlgEquiv K).symm 0).finrank_eq]
  exact finrank_hochschild_zero_fullBrauerTree K Γ

/-- Over any field $K$ of arbitrary characteristic, the unpruned full Brauer algebra of any
multiplicity-free Brauer tree $\Gamma$ with at least two polygons ($2 \le |\Gamma_1|$) has first
Hochschild cohomology of $K$-dimension $1$. -/
theorem finrank_hochschild_one_fullBrauerTree_of_two_le_card_polygon (K : Type*) [Field K]
    {H : Type*} [Finite H] (Γ : BrauerConfiguration H)
    [Γ.IsBrauerTree] [Γ.IsMultiplicityFree] (h2 : 2 ≤ Nat.card Γ.Polygon) :
    Module.finrank K (HochschildCohomology.BimoduleCohomology K
      (Γ.FullBrauerAlgebra K) (Γ.FullBrauerAlgebra K) 1) = 1 := by
  rw [HochschildCohomology.finrank_bimoduleCohomology_eq_of_isDerivedMoritaEquivalent K
    (BrauerConfiguration.isDerivedMoritaEquivalent_fullBrauerAlgebra_zigzagAlgebra_pathGraph K Γ) 1]
  exact finrank_hochschild_one_typeAZigzagAlgebra K h2

/-- Over any field $K$ of arbitrary characteristic, the pruned Brauer algebra of any
multiplicity-free Brauer tree $\Gamma$ with at least two polygons ($2 \le |\Gamma_1|$) has first
Hochschild cohomology of $K$-dimension $1$. -/
theorem finrank_hochschild_one_brauerTree_of_two_le_card_polygon (K : Type*) [Field K]
    {H : Type*} [Finite H] (Γ : BrauerConfiguration H)
    [Γ.IsBrauerTree] [Γ.IsMultiplicityFree] (h2 : 2 ≤ Nat.card Γ.Polygon) :
    Module.finrank K (HochschildCohomology.BimoduleCohomology K
      (Γ.BrauerAlgebra K) (Γ.BrauerAlgebra K) 1) = 1 := by
  rw [HochschildCohomology.finrank_bimoduleCohomology_eq_of_isDerivedMoritaEquivalent K
    (BrauerConfiguration.isDerivedMoritaEquivalent_brauerAlgebra_zigzagAlgebra_pathGraph_of_two_le
      K Γ h2) 1]
  exact finrank_hochschild_one_typeAZigzagAlgebra K h2

/-- Over any field $K$ of arbitrary characteristic, the pruned Brauer algebra of any nondegenerate
multiplicity-free Brauer tree $\Gamma$ has first Hochschild cohomology of $K$-dimension $1$. -/
theorem finrank_hochschild_one_brauerTree_of_isNondegenerate (K : Type*) [Field K]
    {H : Type*} [Finite H] (Γ : BrauerConfiguration H)
    [Γ.IsBrauerTree] [Γ.IsNondegenerate] [Γ.IsMultiplicityFree] :
    Module.finrank K (HochschildCohomology.BimoduleCohomology K
      (Γ.BrauerAlgebra K) (Γ.BrauerAlgebra K) 1) = 1 :=
  finrank_hochschild_one_brauerTree_of_two_le_card_polygon K Γ
    BrauerConfiguration.IsBrauerTree.two_le_card_polygon_of_isNondegenerate

/-- Over any field $K$ of arbitrary characteristic, the unpruned full Brauer algebra of any
nondegenerate multiplicity-free Brauer tree $\Gamma$ has first Hochschild cohomology of
$K$-dimension $1$. -/
theorem finrank_hochschild_one_fullBrauerTree_of_isNondegenerate (K : Type*) [Field K]
    {H : Type*} [Finite H] (Γ : BrauerConfiguration H)
    [Γ.IsBrauerTree] [Γ.IsNondegenerate] [Γ.IsMultiplicityFree] :
    Module.finrank K (HochschildCohomology.BimoduleCohomology K
      (Γ.FullBrauerAlgebra K) (Γ.FullBrauerAlgebra K) 1) = 1 :=
  finrank_hochschild_one_fullBrauerTree_of_two_le_card_polygon K Γ
    BrauerConfiguration.IsBrauerTree.two_le_card_polygon_of_isNondegenerate

/-- Over any field $K$ with $(2 : K) \neq 0$, the unpruned full Brauer algebra of every
multiplicity-free Brauer tree $\Gamma$ (for all polygon counts $|\Gamma_1| \ge 1$, including the
single-edge Brauer tree) has first Hochschild cohomology of $K$-dimension $1$. -/
theorem finrank_hochschild_one_fullBrauerTree_of_two_ne_zero {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) {H : Type*} [Finite H] (Γ : BrauerConfiguration H)
    [Γ.IsBrauerTree] [Γ.IsMultiplicityFree] :
    Module.finrank K (HochschildCohomology.BimoduleCohomology K
      (Γ.FullBrauerAlgebra K) (Γ.FullBrauerAlgebra K) 1) = 1 := by
  have hpos : 1 ≤ Nat.card Γ.Polygon := by
    have : Nonempty Γ.Polygon := Γ.polygon_nonempty
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt Nat.card_pos)
  by_cases hge2 : 2 ≤ Nat.card Γ.Polygon
  · exact finrank_hochschild_one_fullBrauerTree_of_two_le_card_polygon K Γ hge2
  · have hcard1 : Nat.card Γ.Polygon = 1 := by omega
    rw [(PaperLib.AlgEquiv.bimoduleCohomologyEquiv
        (BrauerConfiguration.fullBrauerAlgEquivDualNumberOfBrauerTreeCardOne K Γ hcard1)
        1).finrank_eq,
      HochschildCohomology.finrank_bimoduleCohomology_dualNumber_one_of_two_ne_zero h2]

end MultiplicityOneBrauerTrees

section DerivedEquivalentToZigzag

/-- Over any left Noetherian commutative ring $R$ (in particular any field $K$), the zigzag algebra
$Z_R(\Gamma)$ of a finite simple graph $\Gamma$ is a left Noetherian ring. -/
theorem isNoetherianRing_zigzagAlgebra (R : Type*) [CommRing R] [IsNoetherianRing R]
    {V : Type*} [Finite V] (G : SimpleGraph V) :
    IsNoetherianRing (zigzagAlgebra R G) :=
  isNoetherian_of_tower R (isNoetherian_iff.mpr inferInstance)

attribute [local instance] isNoetherianRing_zigzagAlgebra

/-- Under standard Lean axioms, any $K$-algebra $B$ derived Morita equivalent to the zigzag algebra
$Z(\Gamma)$ of a connected finite graph $\Gamma$ has degree-zero Hochschild cohomology of
$K$-dimension $|\Gamma_0| + 1$. -/
theorem finrank_hochschild_zero_of_isDerivedMoritaEquivalent_zigzagAlgebra (K : Type*) [Field K]
    {V : Type*} [Fintype V] {G : SimpleGraph V} (hconn : G.Connected)
    {B : Type*} [Ring B] [Algebra K B]
    (hEq : IsDerivedMoritaEquivalent K (zigzagAlgebra K G) B) :
    Module.finrank K (HochschildCohomology.BimoduleCohomology K B B 0) = Fintype.card V + 1 := by
  rw [← HochschildCohomology.finrank_bimoduleCohomology_zero_eq_of_isDerivedMoritaEquivalent K hEq,
    finrank_hochschild_zero_zigzagAlgebra K hconn]

/-- Any $K$-algebra $B$ derived Morita equivalent to the zigzag algebra $Z(\Gamma)$ of a finite
tree $\Gamma$ on $|\Gamma_0| > 1$ vertices has first Hochschild cohomology of $K$-dimension $1$. -/
theorem finrank_hochschild_one_of_isDerivedMoritaEquivalent_zigzagAlgebra (K : Type*) [Field K]
    {V : Type*} [Finite V] [Nontrivial V] {G : SimpleGraph V} (hG : G.IsTree)
    {B : Type*} [Ring B] [Algebra K B]
    (hEq : IsDerivedMoritaEquivalent K (zigzagAlgebra K G) B) :
    Module.finrank K (HochschildCohomology.BimoduleCohomology K B B 1) = 1 := by
  rw [← HochschildCohomology.finrank_bimoduleCohomology_eq_of_isDerivedMoritaEquivalent K hEq 1,
    finrank_hochschild_one_zigzagAlgebra K hG]

/-- Over a field $K$ with $(2 : K) \neq 0$, any $K$-algebra $B$ derived Morita equivalent to the
zigzag algebra $Z(\Gamma)$ of an arbitrary finite tree $\Gamma$ (including $|\Gamma_0| = 1$) has
first Hochschild cohomology of $K$-dimension $1$. -/
theorem finrank_hochschild_one_of_isDerivedMoritaEquivalent_zigzagAlgebra_of_two_ne_zero
    {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsTree) {B : Type*} [Ring B] [Algebra K B]
    (hEq : IsDerivedMoritaEquivalent K (zigzagAlgebra K G) B) :
    Module.finrank K (HochschildCohomology.BimoduleCohomology K B B 1) = 1 := by
  rw [← HochschildCohomology.finrank_bimoduleCohomology_eq_of_isDerivedMoritaEquivalent K hEq 1,
    finrank_hochschild_one_zigzagAlgebra_of_two_ne_zero h2 hG]

section SameUniverseDerivedCategories

universe u w₁ w₂

variable (K : Type u) [Field K] {V : Type u} [Finite V] [Nontrivial V] {G : SimpleGraph V}
  {B : Type u} [Ring B] [Algebra K B]
  [HasDerivedCategory.{w₁} (ModuleCat.{u} (zigzagAlgebra K G))]
  [HasDerivedCategory.{w₂} (ModuleCat.{u} B)]

/-- Any $K$-algebra $B$ unbounded derived equivalent ($D(\mathrm{Mod}\text{-}Z(\Gamma)) \simeq
D(\mathrm{Mod}\text{-}B)$) to the zigzag algebra of a finite tree $\Gamma$ on $|\Gamma_0| > 1$
vertices has $\dim_K \mathrm{HH}^1(B, B) = 1$. -/
theorem finrank_hochschild_one_of_isUnboundedDerivedEquivalent_zigzagAlgebra (hG : G.IsTree)
    (hEq : IsUnboundedDerivedEquivalent K (zigzagAlgebra K G) B) :
    Module.finrank K (HochschildCohomology.BimoduleCohomology K B B 1) = 1 := by
  rw [← HochschildCohomology.finrank_bimoduleCohomology_eq_of_isUnboundedDerivedEquivalent K hEq 1,
    finrank_hochschild_one_zigzagAlgebra K hG]

/-- Any $K$-algebra $B$ bounded derived equivalent ($D^b(\mathrm{Mod}\text{-}Z(\Gamma)) \simeq
D^b(\mathrm{Mod}\text{-}B)$) to the zigzag algebra of a finite tree $\Gamma$ on $|\Gamma_0| > 1$
vertices has $\dim_K \mathrm{HH}^1(B, B) = 1$. -/
theorem finrank_hochschild_one_of_isBoundedDerivedEquivalent_zigzagAlgebra (hG : G.IsTree)
    (hEq : IsBoundedDerivedEquivalent K (zigzagAlgebra K G) B) :
    Module.finrank K (HochschildCohomology.BimoduleCohomology K B B 1) = 1 := by
  rw [← HochschildCohomology.finrank_bimoduleCohomology_eq_of_isBoundedDerivedEquivalent K hEq 1,
    finrank_hochschild_one_zigzagAlgebra K hG]

/-- Any left Noetherian $K$-algebra $B$ bounded finitely generated derived equivalent
($D^b_{\mathrm{fg}}(\mathrm{Mod}\text{-}Z(\Gamma)) \simeq
D^b_{\mathrm{fg}}(\mathrm{Mod}\text{-}B)$) to the zigzag algebra of a finite tree $\Gamma$ on
$|\Gamma_0| > 1$ vertices has $\dim_K \mathrm{HH}^1(B, B) = 1$. -/
theorem finrank_hochschild_one_of_isBoundedFgDerivedEquivalent_zigzagAlgebra
    [IsNoetherianRing B] (hG : G.IsTree)
    (hEq : IsBoundedFgDerivedEquivalent K (zigzagAlgebra K G) B) :
    Module.finrank K (HochschildCohomology.BimoduleCohomology K B B 1) = 1 := by
  rw [← HochschildCohomology.finrank_bimoduleCohomology_eq_of_isBoundedFgDerivedEquivalent K hEq 1,
    finrank_hochschild_one_zigzagAlgebra K hG]

end SameUniverseDerivedCategories

end DerivedEquivalentToZigzag

end Papers.arxiv_2303_00349
