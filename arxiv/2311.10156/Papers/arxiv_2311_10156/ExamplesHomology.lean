module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriele Cesa, Arash Behboodi, "Algebraic
   Topological Networks via the Persistent Local Homology Sheaf", arXiv:2311.10156 (v1),
   https://arxiv.org/abs/2311.10156. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Papers.arxiv_2311_10156.PersistentRelativeCohomology

/-!
# Concrete Simplicial, Local Homology, and Sheaf Laplacian Witnesses

This module constructs explicit finite simplicial complexes, filtrations, local homology stalks,
and persistent sheaf Laplacians corresponding to the worked examples in Cesa and Behboodi
(`arXiv:2311.10156v1`):
1. **Figure 1 (`fig:relative_homology`, Section 2)**: a finite simplicial complex `fig1Complex`
   containing a 2-disk fan around vertex `3` (where `H_2(S, S \ st {3}; ℚ) ≠ 0`, detecting local
   dimension 2) and a 1-dimensional path neighborhood around vertex `4` (where
   `H_1(S, S \ st {4}; ℚ) ≠ 0`, detecting local dimension 1).
2. **Degree-0 Locality Counterexample on `Δ^1` (`interval_localHomology_locality_fails`)**: on the
   1-simplex `Δ^1` covered by `U = st {0}` and `W = st {1}`, `H_0(Δ^1, Δ^1 \ U; ℚ) = 0` and
   `H_0(Δ^1, Δ^1 \ W; ℚ) = 0`, whereas `H_0(Δ^1, ∅; ℚ) ≅ ℚ ≠ 0`, showing that the local
   homology presheaf satisfies gluing (`localHomologySheaf_exact`) but not the locality axiom in
   degree `0`.
3. **Figure 2 (`fig:persistent_laplacian`, Appendix A & Appendix C.2)**: a worked three-column
   persistent local homology filtration on `A_i = st v_i`, `A_j = st v_j`, and `A_{ij} = A_i ∩ A_j`,
   evaluating `timeSliceSheafLaplacian` across `t ∈ {0, 1, 2, 3}` and `lifespanWeightedLaplacian`.
-/

public section

open CategoryTheory

namespace Papers.arxiv_2311_10156

universe u v

section HomologyNontrivialityHelper

/-- A short complex `sc` over `ModuleCat.{max u v} 𝔽` has nontrivial homology whenever there
exist a cycle `z : sc.X₂` (`sc.g.hom z = 0`) and a linear functional `φ : sc.X₂ →ₗ[𝔽] 𝔽`
annihilating `sc.f` (`φ ∘ₗ sc.f.hom = 0`) with `φ z ≠ 0`. -/
private theorem nontrivial_shortComplex_homology {𝔽 : Type v} [Field 𝔽]
    (sc : ShortComplex (ModuleCat.{max u v} 𝔽))
    (z : sc.X₂) (hz : sc.g.hom z = 0)
    (φ : sc.X₂ →ₗ[𝔽] 𝔽) (hφf : φ ∘ₗ sc.f.hom = 0) (hφz : φ z ≠ 0) :
    Nontrivial sc.homology := by
  have hmem : z ∈ LinearMap.ker sc.g.hom := hz
  let zc : sc.cycles := (sc.moduleCatCyclesIso.inv).hom ⟨z, hmem⟩
  have hzc_val : sc.iCycles.hom zc = z := by
    change (sc.moduleCatCyclesIso.inv ≫ sc.iCycles).hom ⟨z, hmem⟩ = z
    rw [sc.moduleCatCyclesIso_inv_iCycles]
    rfl
  let φ' : sc.X₂ →ₗ[𝔽] ULift.{u} 𝔽 := ULift.moduleEquiv.symm.toLinearMap.comp φ
  let kMor : sc.cycles ⟶ ModuleCat.of 𝔽 (ULift.{u} 𝔽) := sc.iCycles ≫ ModuleCat.ofHom φ'
  have hk : sc.toCycles ≫ kMor = 0 := by
    change sc.toCycles ≫ (sc.iCycles ≫ ModuleCat.ofHom φ') = 0
    rw [← Category.assoc, sc.toCycles_i]
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    have hx : φ (sc.f.hom x) = 0 := LinearMap.congr_fun hφf x
    simp only [ModuleCat.hom_comp, ConcreteCategory.hom_ofHom, LinearMap.coe_comp,
      Function.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply, φ', hx]
    exact ULift.ext rfl
  let desc : sc.homology ⟶ ModuleCat.of 𝔽 (ULift.{u} 𝔽) := sc.descHomology kMor hk
  have hfac : sc.homologyπ ≫ desc = kMor := sc.π_descHomology kMor hk
  have hne : sc.homologyπ.hom zc ≠ 0 := by
    intro hzero
    have h1 := congrArg desc.hom hzero
    rw [map_zero desc.hom, ← ConcreteCategory.comp_apply, hfac] at h1
    change φ' (sc.iCycles.hom zc) = 0 at h1
    rw [hzc_val] at h1
    exact hφz (congrArg ULift.down h1)
  exact ⟨⟨sc.homologyπ.hom zc, 0, hne⟩⟩

/-- A chain complex `K` over `ModuleCat.{max u v} 𝔽` has nontrivial `(k + 1)`-th homology whenever
there exist `z : K.X (k + 1)` with `(K.d (k + 1) k).hom z = 0` and `φ : K.X (k + 1) →ₗ[𝔽] 𝔽`
with `φ ∘ₗ (K.d (k + 2) (k + 1)).hom = 0` and `φ z ≠ 0`. -/
theorem nontrivial_chainHomology_of_cycle_functional {𝔽 : Type v} [Field 𝔽]
    (K : ChainComplex (ModuleCat.{max u v} 𝔽) ℕ) (k : ℕ)
    (z : K.X (k + 1)) (hz : (K.d (k + 1) k).hom z = 0)
    (φ : K.X (k + 1) →ₗ[𝔽] 𝔽) (hφd : φ ∘ₗ (K.d (k + 2) (k + 1)).hom = 0) (hφz : φ z ≠ 0) :
    Nontrivial (K.homology (k + 1)) := by
  have hnt : Nontrivial (K.sc' (k + 2) (k + 1) k).homology :=
    nontrivial_shortComplex_homology (K.sc' (k + 2) (k + 1) k) z hz φ hφd hφz
  exact (K.homologyIsoSc' (k + 2) (k + 1) k (by simp) (by simp)).toLinearEquiv.nontrivial

/-- A cochain complex `K` over `ModuleCat.{max u v} 𝔽` has nontrivial `(k + 1)`-st cohomology
whenever there exist `z : K.X (k + 1)` with `(K.d (k + 1) (k + 2)).hom z = 0` and
`φ : K.X (k + 1) →ₗ[𝔽] 𝔽` with `φ ∘ₗ (K.d k (k + 1)).hom = 0` and `φ z ≠ 0`. -/
theorem nontrivial_cochainHomology_of_cocycle_functional {𝔽 : Type v} [Field 𝔽]
    (K : CochainComplex (ModuleCat.{max u v} 𝔽) ℕ) (k : ℕ)
    (z : K.X (k + 1)) (hz : (K.d (k + 1) (k + 2)).hom z = 0)
    (φ : K.X (k + 1) →ₗ[𝔽] 𝔽) (hφd : φ ∘ₗ (K.d k (k + 1)).hom = 0) (hφz : φ z ≠ 0) :
    Nontrivial (K.homology (k + 1)) := by
  have hnt : Nontrivial (K.sc' k (k + 1) (k + 2)).homology :=
    nontrivial_shortComplex_homology (K.sc' k (k + 1) (k + 2)) z hz φ hφd hφz
  exact (K.homologyIsoSc' k (k + 1) (k + 2) (by simp) (by simp)).toLinearEquiv.nontrivial

end HomologyNontrivialityHelper

section FiniteComplexBuilder

/-- Downward-closed simplicial complex generated by a finite family `M` of maximal simplices. -/
@[expose]
def complexOfMaximal {V : Type*} (M : Finset (Finset V))
    (hcov : ∀ v : V, ∃ τ ∈ M, v ∈ τ) : AbstractSimplicialComplex V where
  faces := {σ : Finset V | σ.Nonempty ∧ ∃ τ ∈ M, σ ⊆ τ}
  isRelLowerSet_faces {_} h := ⟨h.1, fun _ hsub hne =>
    let ⟨τ, hτM, hsubτ⟩ := h.2
    ⟨hne, τ, hτM, hsub.trans hsubτ⟩⟩
  singleton_mem v :=
    let ⟨τ, hτM, hv⟩ := hcov v
    ⟨Finset.singleton_nonempty v, τ, hτM, Finset.singleton_subset_iff.mpr hv⟩

/-- Construct a `k`-dimensional `RealizationCell` from a face `σ ∈ S` of cardinality `k + 1`. -/
@[expose]
def cellOfFace {V : Type u}
    (S : AbstractSimplicialComplex V) {k : ℕ} (σ : Finset V)
    (hσ : σ ∈ S) (hcard : σ.card = k + 1) : S.RealizationCell k where
  val := ⟨σ, hσ⟩
  property := hcard

theorem cellOfFace_ne {V : Type u}
    (S : AbstractSimplicialComplex V) {k : ℕ} {σ τ : Finset V}
    (hσ : σ ∈ S) (hcardσ : σ.card = k + 1)
    (hτ : τ ∈ S) (hcardτ : τ.card = k + 1) (hne : σ ≠ τ) :
    cellOfFace S σ hσ hcardσ ≠ cellOfFace S τ hτ hcardτ :=
  fun h => hne (congrArg (fun c : S.RealizationCell k => c.1.1) h)

/-- Boundary formula for a 1-cell `c` in `OrderedSimplicialChain K ℚ 0`. -/
theorem boundary_one_cell_eq {V : Type u} [LinearOrder V]
    (K : AbstractSimplicialComplex V) (c : K.RealizationCell 1) :
    TauCeti.OrderedSimplicialChain.boundary ℚ 0 (Finsupp.single c 1) =
      Finsupp.single (c.face 0) 1 - Finsupp.single (c.face 1) 1 := by
  rw [TauCeti.OrderedSimplicialChain.boundary_single_one,
    TauCeti.OrderedSimplicialChain.boundaryCell_def, Fin.sum_univ_two]
  simp [sub_eq_add_neg]

/-- Boundary formula for a 2-cell `c` in `OrderedSimplicialChain K ℚ 1`. -/
theorem boundary_two_cell_eq {V : Type u} [LinearOrder V]
    (K : AbstractSimplicialComplex V) (c : K.RealizationCell 2) :
    TauCeti.OrderedSimplicialChain.boundary ℚ 1 (Finsupp.single c 1) =
      Finsupp.single (c.face 0) 1 - Finsupp.single (c.face 1) 1 +
        Finsupp.single (c.face 2) 1 := by
  rw [TauCeti.OrderedSimplicialChain.boundary_single_one,
    TauCeti.OrderedSimplicialChain.boundaryCell_def, Fin.sum_univ_three]
  simp [sub_eq_add_neg, add_assoc]

end FiniteComplexBuilder

section Figure1RelativeHomologyWitness

/-- Maximal simplices for the Figure 1 (`fig:relative_homology`, Section 2) witness on `Fin 6`:
three triangles `{0, 1, 3}`, `{1, 2, 3}`, `{0, 2, 3}` forming a 2-disk neighborhood around
vertex `3` (`v_1`), and two edges `{2, 4}`, `{4, 5}` forming a 1-dimensional neighborhood
around vertex `4` (`v_2`). -/
private def fig1Maximal : Finset (Finset (Fin 6)) :=
  {{0, 1, 3}, {1, 2, 3}, {0, 2, 3}, {2, 4}, {4, 5}}

/-- Finite simplicial complex `S` on 6 vertices instantiating the local homology regimes of
Figure 1 (`fig:relative_homology`, `method.tex:27-38, 76-82`). -/
def fig1Complex : AbstractSimplicialComplex (Fin 6) :=
  complexOfMaximal fig1Maximal fun v => by
    fin_cases v
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide

private theorem fig1Complex_no_three_cells (c : fig1Complex.RealizationCell 3) : False := by
  rcases c.1.2 with ⟨_, τ, hτ, hsub⟩
  have hle : c.1.1.card ≤ τ.card := Finset.card_le_card hsub
  rw [c.2] at hle
  fin_cases hτ
  · simp at hle
  · simp at hle
  · simp at hle
  · simp at hle
  · simp at hle

private theorem fin6_pair_faces (c : fig1Complex.RealizationCell 1)
    {a b : Fin 6} (hab : a < b) (hc : c.1.1 = {a, b}) :
    (c.face 0).1.1 = {b} ∧ (c.face 1).1.1 = {a} := by
  have hlt : c.vertexEmbedding 0 < c.vertexEmbedding 1 :=
    c.strictMono_vertexEmbedding (by decide : (0 : Fin 2) < 1)
  have hm0 : c.vertexEmbedding 0 ∈ ({a, b} : Finset (Fin 6)) := hc ▸ c.vertexEmbedding_mem 0
  have hm1 : c.vertexEmbedding 1 ∈ ({a, b} : Finset (Fin 6)) := hc ▸ c.vertexEmbedding_mem 1
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm0 hm1
  have hv0 : c.vertexEmbedding 0 = a := by
    rcases hm0 with h0 | h0
    · exact h0
    · rcases hm1 with h1 | h1
      · omega
      · omega
  have hv1 : c.vertexEmbedding 1 = b := by
    rcases hm1 with h1 | h1
    · omega
    · exact h1
  rw [AbstractSimplicialComplex.RealizationCell.face_val,
    AbstractSimplicialComplex.RealizationCell.face_val, hc, hv0, hv1]
  refine ⟨?_, ?_⟩
  · ext x
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hne, rfl | rfl⟩
      · exact absurd rfl hne
      · rfl
    · rintro rfl
      exact ⟨by omega, Or.inr rfl⟩
  · ext x
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hne, rfl | rfl⟩
      · rfl
      · exact absurd rfl hne
    · rintro rfl
      exact ⟨by omega, Or.inl rfl⟩

private theorem fin6_triple_faces (c : fig1Complex.RealizationCell 2)
    {a b d : Fin 6} (hab : a < b) (hbd : b < d) (hc : c.1.1 = {a, b, d}) :
    (c.face 0).1.1 = {b, d} ∧ (c.face 1).1.1 = {a, d} ∧ (c.face 2).1.1 = {a, b} := by
  have hlt01 : c.vertexEmbedding 0 < c.vertexEmbedding 1 :=
    c.strictMono_vertexEmbedding (by decide : (0 : Fin 3) < 1)
  have hlt12 : c.vertexEmbedding 1 < c.vertexEmbedding 2 :=
    c.strictMono_vertexEmbedding (by decide : (1 : Fin 3) < 2)
  have hm0 : c.vertexEmbedding 0 ∈ ({a, b, d} : Finset (Fin 6)) := hc ▸ c.vertexEmbedding_mem 0
  have hm1 : c.vertexEmbedding 1 ∈ ({a, b, d} : Finset (Fin 6)) := hc ▸ c.vertexEmbedding_mem 1
  have hm2 : c.vertexEmbedding 2 ∈ ({a, b, d} : Finset (Fin 6)) := hc ▸ c.vertexEmbedding_mem 2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm0 hm1 hm2
  have hv0 : c.vertexEmbedding 0 = a := by
    rcases hm0 with h0 | h0 | h0
    · exact h0
    · rcases hm1 with h1 | h1 | h1
      · omega
      · omega
      · rcases hm2 with h2 | h2 | h2
        · omega
        · omega
        · omega
    · rcases hm1 with h1 | h1 | h1
      · omega
      · omega
      · omega
  have hv2 : c.vertexEmbedding 2 = d := by
    rcases hm2 with h2 | h2 | h2
    · omega
    · rcases hm1 with h1 | h1 | h1
      · omega
      · omega
      · omega
    · exact h2
  have hv1 : c.vertexEmbedding 1 = b := by
    rcases hm1 with h1 | h1 | h1
    · omega
    · exact h1
    · omega
  rw [AbstractSimplicialComplex.RealizationCell.face_val,
    AbstractSimplicialComplex.RealizationCell.face_val,
    AbstractSimplicialComplex.RealizationCell.face_val, hc, hv0, hv1, hv2]
  refine ⟨?_, ?_, ?_⟩
  · ext x
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hne, rfl | rfl | rfl⟩
      · exact absurd rfl hne
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨by omega, Or.inr (Or.inl rfl)⟩
      · exact ⟨by omega, Or.inr (Or.inr rfl)⟩
  · ext x
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hne, rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact absurd rfl hne
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨by omega, Or.inl rfl⟩
      · exact ⟨by omega, Or.inr (Or.inr rfl)⟩
  · ext x
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hne, rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd rfl hne
    · rintro (rfl | rfl)
      · exact ⟨by omega, Or.inl rfl⟩
      · exact ⟨by omega, Or.inr (Or.inl rfl)⟩

private theorem relativeChainComplex_d_inv_hom {V : Type u} [LinearOrder V]
    (S : AbstractSimplicialComplex V) {A : Set (Finset V)} (hA : IsAlexandrovClosed S A)
    (𝔽 : Type v) [Field 𝔽] (m : ℕ) (y : RelativeChain S A 𝔽 (m + 1)) :
    ((relativeChainComplex S hA 𝔽).d (m + 1) m).hom
      ((eqToIso (relativeChainComplex_X S hA 𝔽 (m + 1))).inv.hom y) =
    (eqToIso (relativeChainComplex_X S hA 𝔽 m)).inv.hom (relativeBoundary S hA 𝔽 m y) := by
  rw [relativeChainComplex_d]
  have hcancel : (eqToIso (relativeChainComplex_X S hA 𝔽 (m + 1))).inv ≫
      eqToHom (relativeChainComplex_X S hA 𝔽 (m + 1)) = 𝟙 _ :=
    (eqToIso (relativeChainComplex_X S hA 𝔽 (m + 1))).inv_hom_id
  change (((eqToIso (relativeChainComplex_X S hA 𝔽 (m + 1))).inv ≫
      eqToHom (relativeChainComplex_X S hA 𝔽 (m + 1))) ≫
      ModuleCat.ofHom (relativeBoundary S hA 𝔽 m) ≫
      eqToHom (relativeChainComplex_X S hA 𝔽 m).symm).hom y = _
  rw [hcancel, Category.id_comp]
  rfl

private theorem relativeChainComplex_hom_d {V : Type u} [LinearOrder V]
    (S : AbstractSimplicialComplex V) {A : Set (Finset V)} (hA : IsAlexandrovClosed S A)
    (𝔽 : Type v) [Field 𝔽] (m : ℕ) (w : (relativeChainComplex S hA 𝔽).X (m + 1)) :
    (eqToIso (relativeChainComplex_X S hA 𝔽 m)).hom.hom
      (((relativeChainComplex S hA 𝔽).d (m + 1) m).hom w) =
    relativeBoundary S hA 𝔽 m ((eqToIso (relativeChainComplex_X S hA 𝔽 (m + 1))).hom.hom w) := by
  rw [relativeChainComplex_d]
  have hcancel : eqToHom (relativeChainComplex_X S hA 𝔽 m).symm ≫
      (eqToIso (relativeChainComplex_X S hA 𝔽 m)).hom = 𝟙 _ :=
    (eqToIso (relativeChainComplex_X S hA 𝔽 m)).inv_hom_id
  change ((eqToHom (relativeChainComplex_X S hA 𝔽 (m + 1)) ≫
      ModuleCat.ofHom (relativeBoundary S hA 𝔽 m)) ≫
      (eqToHom (relativeChainComplex_X S hA 𝔽 m).symm ≫
      (eqToIso (relativeChainComplex_X S hA 𝔽 m)).hom)).hom w = _
  rw [hcancel, Category.comp_id]
  rfl

/-- In `fig1Complex`, the local homology `H_2(S, S \ st {3}; ℚ)` at the 2-disk interior vertex `3`
is nontrivial (Figure 1b, `fig:relative_homology_rel_2`). -/
theorem fig1_localHomology_twoDisk_nontrivial :
    Nontrivial
      (LocalHomologySpace fig1Complex (isAlexandrovOpen_simplexStar fig1Complex {3}) ℚ 2) := by
  let U := simplexStar fig1Complex {3}
  have hU : IsAlexandrovOpen fig1Complex U := isAlexandrovOpen_simplexStar fig1Complex {3}
  let hA : IsAlexandrovClosed fig1Complex (fig1Complex.faces \ U) :=
    (isAlexandrovOpen_iff_compl_closed hU.1).mp hU
  let c013 : fig1Complex.RealizationCell 2 :=
    cellOfFace fig1Complex {0, 1, 3}
      ⟨by decide, {0, 1, 3}, by decide, Finset.Subset.rfl⟩ (by decide)
  let c123 : fig1Complex.RealizationCell 2 :=
    cellOfFace fig1Complex {1, 2, 3}
      ⟨by decide, {1, 2, 3}, by decide, Finset.Subset.rfl⟩ (by decide)
  let c023 : fig1Complex.RealizationCell 2 :=
    cellOfFace fig1Complex {0, 2, 3}
      ⟨by decide, {0, 2, 3}, by decide, Finset.Subset.rfl⟩ (by decide)
  let c01 : fig1Complex.RealizationCell 1 :=
    cellOfFace fig1Complex {0, 1}
      ⟨by decide, {0, 1, 3}, by decide, by decide⟩ (by decide)
  let c12 : fig1Complex.RealizationCell 1 :=
    cellOfFace fig1Complex {1, 2}
      ⟨by decide, {1, 2, 3}, by decide, by decide⟩ (by decide)
  let c02 : fig1Complex.RealizationCell 1 :=
    cellOfFace fig1Complex {0, 2}
      ⟨by decide, {0, 2, 3}, by decide, by decide⟩ (by decide)
  let c03 : fig1Complex.RealizationCell 1 :=
    cellOfFace fig1Complex {0, 3}
      ⟨by decide, {0, 1, 3}, by decide, by decide⟩ (by decide)
  let c13 : fig1Complex.RealizationCell 1 :=
    cellOfFace fig1Complex {1, 3}
      ⟨by decide, {0, 1, 3}, by decide, by decide⟩ (by decide)
  let c23 : fig1Complex.RealizationCell 1 :=
    cellOfFace fig1Complex {2, 3}
      ⟨by decide, {1, 2, 3}, by decide, by decide⟩ (by decide)
  let β : TauCeti.OrderedSimplicialChain fig1Complex ℚ 2 :=
    Finsupp.single c013 1 + Finsupp.single c123 1 - Finsupp.single c023 1
  have h013_123 : c013 ≠ c123 := cellOfFace_ne _ _ _ _ _ (by decide)
  have h013_023 : c013 ≠ c023 := cellOfFace_ne _ _ _ _ _ (by decide)
  let e2 := eqToIso (relativeChainComplex_X fig1Complex hA ℚ (1 + 1))
  let φRaw : RelativeChain fig1Complex (fig1Complex.faces \ U) ℚ (1 + 1) →ₗ[ℚ] ℚ :=
    (faceSupportedChains fig1Complex (fig1Complex.faces \ U) ℚ 2).liftQ
      { toFun := fun x => x c013
        map_add' := fun x y => Finsupp.add_apply x y c013
        map_smul' := fun r x => Finsupp.smul_apply r x c013 }
      (fun x hx => by
        rw [LinearMap.mem_ker, LinearMap.coe_mk, AddHom.coe_mk]
        by_contra hne
        have hmem := mem_faceSupportedChains_iff.mp hx c013 (Finsupp.mem_support_iff.mpr hne)
        exact hmem.2 ⟨⟨by decide, {0, 1, 3}, by decide, Finset.Subset.rfl⟩, by decide⟩)
  refine nontrivial_chainHomology_of_cycle_functional
    (relativeChainComplex fig1Complex hA ℚ) 1
    (e2.inv.hom (Submodule.Quotient.mk β)) ?_
    (φRaw.comp e2.hom.hom) ?_ ?_
  · rw [relativeChainComplex_d_inv_hom]
    have h013_faces := fin6_triple_faces c013 (by decide : (0 : Fin 6) < 1) (by decide) rfl
    have h123_faces := fin6_triple_faces c123 (by decide : (1 : Fin 6) < 2) (by decide) rfl
    have h023_faces := fin6_triple_faces c023 (by decide : (0 : Fin 6) < 2) (by decide) rfl
    have hbβ : TauCeti.OrderedSimplicialChain.boundary ℚ 1 β =
        Finsupp.single c01 1 + Finsupp.single c12 1 - Finsupp.single c02 1 := by
      simp only [β, map_sub, map_add, boundary_two_cell_eq]
      have hf013_0 : c013.face 0 = c13 := Subtype.ext (Subtype.ext h013_faces.1)
      have hf013_1 : c013.face 1 = c03 := Subtype.ext (Subtype.ext h013_faces.2.1)
      have hf013_2 : c013.face 2 = c01 := Subtype.ext (Subtype.ext h013_faces.2.2)
      have hf123_0 : c123.face 0 = c23 := Subtype.ext (Subtype.ext h123_faces.1)
      have hf123_1 : c123.face 1 = c13 := Subtype.ext (Subtype.ext h123_faces.2.1)
      have hf123_2 : c123.face 2 = c12 := Subtype.ext (Subtype.ext h123_faces.2.2)
      have hf023_0 : c023.face 0 = c23 := Subtype.ext (Subtype.ext h023_faces.1)
      have hf023_1 : c023.face 1 = c03 := Subtype.ext (Subtype.ext h023_faces.2.1)
      have hf023_2 : c023.face 2 = c02 := Subtype.ext (Subtype.ext h023_faces.2.2)
      rw [hf013_0, hf013_1, hf013_2, hf123_0, hf123_1, hf123_2, hf023_0, hf023_1, hf023_2]
      abel
    have h0 : (Submodule.Quotient.mk
        (Finsupp.single c01 1 + Finsupp.single c12 1 - Finsupp.single c02 1) :
        RelativeChain fig1Complex (fig1Complex.faces \ U) ℚ 1) = 0 := by
      rw [Submodule.Quotient.mk_eq_zero, mem_faceSupportedChains_iff]
      intro d hd
      refine ⟨d.1.2, ?_⟩
      simp only [U, mem_simplexStar_iff, not_and]
      intro _ h3
      have hsup : d ∈ (Finsupp.single c01 (1 : ℚ) + Finsupp.single c12 1).support ∪
          (Finsupp.single c02 (1 : ℚ)).support := Finset.mem_union.mpr (by
        by_cases h : d ∈ (Finsupp.single c02 (1 : ℚ)).support
        · exact Or.inr h
        · left
          rw [Finsupp.mem_support_iff] at hd h ⊢
          rw [Finsupp.sub_apply] at hd
          push Not at h
          rw [h, sub_zero] at hd
          exact hd)
      rcases Finset.mem_union.mp hsup with h12' | h02'
      · rcases Finset.mem_union.mp (Finsupp.support_add h12') with h01' | h12''
        · have h01eq : d = c01 := Finset.mem_singleton.mp (Finsupp.support_single_subset h01')
          subst h01eq
          revert h3
          decide
        · have h12eq : d = c12 := Finset.mem_singleton.mp (Finsupp.support_single_subset h12'')
          subst h12eq
          revert h3
          decide
      · have h02eq : d = c02 := Finset.mem_singleton.mp (Finsupp.support_single_subset h02')
        subst h02eq
        revert h3
        decide
    have hb0 : relativeBoundary fig1Complex hA ℚ 1 (Submodule.Quotient.mk β) = 0 := by
      change Submodule.Quotient.mk (TauCeti.OrderedSimplicialChain.boundary ℚ 1 β) = 0
      rw [hbβ]
      exact h0
    rw [hb0, map_zero]
  · refine LinearMap.ext fun w => ?_
    simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    rw [relativeChainComplex_hom_d]
    obtain ⟨x, hx⟩ := Submodule.mkQ_surjective _
      ((eqToIso (relativeChainComplex_X fig1Complex hA ℚ (1 + 2))).hom.hom w)
    have hzero : x = 0 := by
      ext c
      exact False.elim (fig1Complex_no_three_cells c)
    subst hzero
    rw [map_zero] at hx
    rw [← hx, map_zero, map_zero]
  · simp only [LinearMap.comp_apply]
    have hcancel : e2.hom.hom (e2.inv.hom (Submodule.Quotient.mk β)) = Submodule.Quotient.mk β := by
      change (e2.inv ≫ e2.hom).hom (Submodule.Quotient.mk β) = _
      rw [e2.inv_hom_id]
      rfl
    rw [hcancel]
    change β c013 ≠ 0
    simp only [β, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_eq_same]
    rw [Finsupp.single_eq_of_ne h013_123, Finsupp.single_eq_of_ne h013_023]
    norm_num

/-- In `fig1Complex`, the local homology `H_1(S, S \ st {4}; ℚ)` at the 1-manifold vertex `4`
is nontrivial (Figure 1c, `fig:relative_homology_rel_1`). -/
theorem fig1_localHomology_oneManifold_nontrivial :
    Nontrivial
      (LocalHomologySpace fig1Complex (isAlexandrovOpen_simplexStar fig1Complex {4}) ℚ 1) := by
  let U := simplexStar fig1Complex {4}
  have hU : IsAlexandrovOpen fig1Complex U := isAlexandrovOpen_simplexStar fig1Complex {4}
  let hA : IsAlexandrovClosed fig1Complex (fig1Complex.faces \ U) :=
    (isAlexandrovOpen_iff_compl_closed hU.1).mp hU
  let c24 : fig1Complex.RealizationCell 1 :=
    cellOfFace fig1Complex {2, 4}
      ⟨by decide, {2, 4}, by decide, Finset.Subset.rfl⟩ (by decide)
  let c45 : fig1Complex.RealizationCell 1 :=
    cellOfFace fig1Complex {4, 5}
      ⟨by decide, {4, 5}, by decide, Finset.Subset.rfl⟩ (by decide)
  let c2 : fig1Complex.RealizationCell 0 :=
    cellOfFace fig1Complex {2}
      ⟨by decide, {2, 4}, by decide, by decide⟩ (by decide)
  let c4 : fig1Complex.RealizationCell 0 :=
    cellOfFace fig1Complex {4}
      ⟨by decide, {2, 4}, by decide, by decide⟩ (by decide)
  let c5 : fig1Complex.RealizationCell 0 :=
    cellOfFace fig1Complex {5}
      ⟨by decide, {4, 5}, by decide, by decide⟩ (by decide)
  let γ : TauCeti.OrderedSimplicialChain fig1Complex ℚ 1 :=
    Finsupp.single c24 1 + Finsupp.single c45 1
  have h24_45 : c24 ≠ c45 := cellOfFace_ne _ _ _ _ _ (by decide)
  let e1 := eqToIso (relativeChainComplex_X fig1Complex hA ℚ (0 + 1))
  let φRaw : RelativeChain fig1Complex (fig1Complex.faces \ U) ℚ (0 + 1) →ₗ[ℚ] ℚ :=
    (faceSupportedChains fig1Complex (fig1Complex.faces \ U) ℚ 1).liftQ
      { toFun := fun x => x c24
        map_add' := fun x y => Finsupp.add_apply x y c24
        map_smul' := fun r x => Finsupp.smul_apply r x c24 }
      (fun x hx => by
        rw [LinearMap.mem_ker, LinearMap.coe_mk, AddHom.coe_mk]
        by_contra hne
        have hmem := mem_faceSupportedChains_iff.mp hx c24 (Finsupp.mem_support_iff.mpr hne)
        exact hmem.2 ⟨⟨by decide, {2, 4}, by decide, Finset.Subset.rfl⟩, by decide⟩)
  refine nontrivial_chainHomology_of_cycle_functional
    (relativeChainComplex fig1Complex hA ℚ) 0
    (e1.inv.hom (Submodule.Quotient.mk γ)) ?_
    (φRaw.comp e1.hom.hom) ?_ ?_
  · rw [relativeChainComplex_d_inv_hom]
    have h24_faces := fin6_pair_faces c24 (by decide : (2 : Fin 6) < 4) rfl
    have h45_faces := fin6_pair_faces c45 (by decide : (4 : Fin 6) < 5) rfl
    have hbγ : TauCeti.OrderedSimplicialChain.boundary ℚ 0 γ =
        Finsupp.single c5 1 - Finsupp.single c2 1 := by
      simp only [γ, map_add, boundary_one_cell_eq]
      have hf24_0 : c24.face 0 = c4 := Subtype.ext (Subtype.ext h24_faces.1)
      have hf24_1 : c24.face 1 = c2 := Subtype.ext (Subtype.ext h24_faces.2)
      have hf45_0 : c45.face 0 = c5 := Subtype.ext (Subtype.ext h45_faces.1)
      have hf45_1 : c45.face 1 = c4 := Subtype.ext (Subtype.ext h45_faces.2)
      rw [hf24_0, hf24_1, hf45_0, hf45_1]
      abel
    have h0 : (Submodule.Quotient.mk (Finsupp.single c5 1 - Finsupp.single c2 1) :
        RelativeChain fig1Complex (fig1Complex.faces \ U) ℚ 0) = 0 := by
      rw [Submodule.Quotient.mk_eq_zero, mem_faceSupportedChains_iff]
      intro d hd
      refine ⟨d.1.2, ?_⟩
      simp only [U, mem_simplexStar_iff, not_and]
      intro _ h4
      have hsup : d ∈ (Finsupp.single c5 (1 : ℚ)).support ∪
          (Finsupp.single c2 (1 : ℚ)).support := Finset.mem_union.mpr (by
        by_cases h : d ∈ (Finsupp.single c2 (1 : ℚ)).support
        · exact Or.inr h
        · left
          rw [Finsupp.mem_support_iff] at hd h ⊢
          rw [Finsupp.sub_apply] at hd
          push Not at h
          rw [h, sub_zero] at hd
          exact hd)
      rcases Finset.mem_union.mp hsup with h5' | h2'
      · have h5eq : d = c5 := Finset.mem_singleton.mp (Finsupp.support_single_subset h5')
        subst h5eq
        revert h4
        decide
      · have h2eq : d = c2 := Finset.mem_singleton.mp (Finsupp.support_single_subset h2')
        subst h2eq
        revert h4
        decide
    have hb0 : relativeBoundary fig1Complex hA ℚ 0 (Submodule.Quotient.mk γ) = 0 := by
      change Submodule.Quotient.mk (TauCeti.OrderedSimplicialChain.boundary ℚ 0 γ) = 0
      rw [hbγ]
      exact h0
    rw [hb0, map_zero]
  · refine LinearMap.ext fun w => ?_
    simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    rw [relativeChainComplex_hom_d]
    obtain ⟨x, hx⟩ := Submodule.mkQ_surjective _
      ((eqToIso (relativeChainComplex_X fig1Complex hA ℚ (0 + 2))).hom.hom w)
    have hbd : TauCeti.OrderedSimplicialChain.boundary ℚ 1 x ∈
        faceSupportedChains fig1Complex (fig1Complex.faces \ U) ℚ 1 := by
      rw [mem_faceSupportedChains_iff]
      intro d hd
      refine ⟨d.1.2, ?_⟩
      simp only [U, mem_simplexStar_iff, not_and]
      intro _ h4
      exfalso
      have hcoeff0 : TauCeti.OrderedSimplicialChain.boundary ℚ 1 x d = 0 := by
        have hx_eq : x = ∑ c ∈ x.support, x c • Finsupp.single c 1 := by
          ext a
          simp [Finsupp.single_apply]
        rw [hx_eq, map_sum]
        have hsum_apply : ∀ (s : Finset (fig1Complex.RealizationCell 2))
            (g : fig1Complex.RealizationCell 2 → TauCeti.OrderedSimplicialChain fig1Complex ℚ 1),
            (∑ c ∈ s, g c) d = ∑ c ∈ s, g c d := fun s g => by
          induction s using Finset.cons_induction with
          | empty => simp
          | cons a s has _ => simp [has]
        rw [hsum_apply]
        refine Finset.sum_eq_zero fun c _ => ?_
        rw [map_smul, TauCeti.OrderedSimplicialChain.boundary_single_one, Finsupp.smul_apply,
          smul_eq_mul]
        suffices hcb : TauCeti.OrderedSimplicialChain.boundaryCell ℚ c d = 0 by simp [hcb]
        by_contra hne
        have hd_b : d ∈ (TauCeti.OrderedSimplicialChain.boundaryCell ℚ c).support :=
          Finsupp.mem_support_iff.mpr hne
        rw [TauCeti.OrderedSimplicialChain.support_boundaryCell, Finset.mem_image] at hd_b
        rcases hd_b with ⟨j, _, rfl⟩
        have hsub : (c.face j).1.1 ⊆ c.1.1 := by
          simpa [AbstractSimplicialComplex.RealizationCell.face_val] using
            Finset.erase_subset (c.vertexEmbedding j) c.1.1
        have h4c : ({4} : Finset (Fin 6)) ⊆ c.1.1 := h4.trans hsub
        rcases c.1.2 with ⟨_, τ, hτ, hcτ⟩
        have h4τ : ({4} : Finset (Fin 6)) ⊆ τ := h4c.trans hcτ
        have hle : c.1.1.card ≤ τ.card := Finset.card_le_card hcτ
        rw [c.2] at hle
        fin_cases hτ
        · simp at h4τ hle
        · simp at h4τ hle
        · simp at h4τ hle
        · simp at h4τ hle
        · simp at h4τ hle
      exact Finsupp.mem_support_iff.mp hd hcoeff0
    have hq0 : (Submodule.Quotient.mk (TauCeti.OrderedSimplicialChain.boundary ℚ 1 x) :
        RelativeChain fig1Complex (fig1Complex.faces \ U) ℚ 1) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr hbd
    rw [← hx]
    change φRaw (Submodule.Quotient.mk (TauCeti.OrderedSimplicialChain.boundary ℚ 1 x)) = 0
    rw [hq0, map_zero]
  · simp only [LinearMap.comp_apply]
    have hcancel : e1.hom.hom (e1.inv.hom (Submodule.Quotient.mk γ)) = Submodule.Quotient.mk γ := by
      change (e1.inv ≫ e1.hom).hom (Submodule.Quotient.mk γ) = _
      rw [e1.inv_hom_id]
      rfl
    rw [hcancel]
    change γ c24 ≠ 0
    simp only [γ, Finsupp.add_apply, Finsupp.single_eq_same]
    rw [Finsupp.single_eq_of_ne h24_45]
    norm_num

end Figure1RelativeHomologyWitness

section DegreeZeroLocalityCounterexample

/-- Closed interval simplicial complex `Δ^1` on `Fin 2` (`{{0, 1}}`). -/
def intervalComplex : AbstractSimplicialComplex (Fin 2) :=
  complexOfMaximal {{0, 1}} fun v => by
    fin_cases v
    · decide
    · decide

private theorem intervalComplex_vertex_cases (c : intervalComplex.RealizationCell 0) :
    c = cellOfFace intervalComplex {0}
          ⟨by decide, {0, 1}, by decide, by decide⟩ (by decide) ∨
    c = cellOfFace intervalComplex {1}
          ⟨by decide, {0, 1}, by decide, by decide⟩ (by decide) := by
  rcases c with ⟨⟨σ, hσ⟩, hcard⟩
  have hcases : σ = {0} ∨ σ = {1} := by
    have h1 : σ.card = 1 := hcard
    clear hσ hcard
    revert h1 σ
    decide
  rcases hcases with rfl | rfl
  · exact Or.inl (Subtype.ext (Subtype.ext rfl))
  · exact Or.inr (Subtype.ext (Subtype.ext rfl))

private theorem intervalComplex_edge_eq (c : intervalComplex.RealizationCell 1) :
    c = cellOfFace intervalComplex {0, 1}
          ⟨by decide, {0, 1}, by decide, Finset.Subset.rfl⟩ (by decide) := by
  rcases c with ⟨⟨σ, hσ⟩, hcard⟩
  have hcases : σ = {0, 1} := by
    have h2 : σ.card = 2 := hcard
    clear hσ hcard
    revert h2 σ
    decide
  subst hcases
  exact Subtype.ext (Subtype.ext rfl)

/-- On `Δ^1` covered by `U = st {0}` and `W = st {1}`, `U ∪ W = Δ^1`, `H_0(Δ^1, Δ^1 \ U; ℚ) = 0`,
and `H_0(Δ^1, Δ^1 \ W; ℚ) = 0`, while `H_0(Δ^1, ∅; ℚ) ≠ 0`, proving that the degree-`0` local
homology presheaf does not satisfy the sheaf locality axiom (`method.tex:87-88`). -/
theorem interval_localHomology_locality_fails :
    simplexStar intervalComplex {0} ∪ simplexStar intervalComplex {1} = intervalComplex.faces ∧
    Subsingleton
      (LocalHomologySpace intervalComplex (isAlexandrovOpen_simplexStar intervalComplex {0}) ℚ 0) ∧
    Subsingleton
      (LocalHomologySpace intervalComplex (isAlexandrovOpen_simplexStar intervalComplex {1}) ℚ 0) ∧
    Nontrivial
      (LocalHomologySpace intervalComplex
        ((isAlexandrovOpen_simplexStar intervalComplex {0}).union
          (isAlexandrovOpen_simplexStar intervalComplex {1})) ℚ 0) := by
  let U0 := simplexStar intervalComplex {0}
  let U1 := simplexStar intervalComplex {1}
  have hU0 : IsAlexandrovOpen intervalComplex U0 := isAlexandrovOpen_simplexStar intervalComplex {0}
  have hU1 : IsAlexandrovOpen intervalComplex U1 := isAlexandrovOpen_simplexStar intervalComplex {1}
  have hunion : U0 ∪ U1 = intervalComplex.faces := by
    ext σ
    simp only [Set.mem_union, U0, U1, mem_simplexStar_iff]
    constructor
    · rintro (⟨hσ, _⟩ | ⟨hσ, _⟩)
      · exact hσ
      · exact hσ
    · intro hσ
      rcases hσ.1 with ⟨v, hv⟩
      fin_cases v
      · exact Or.inl ⟨hσ, Finset.singleton_subset_iff.mpr hv⟩
      · exact Or.inr ⟨hσ, Finset.singleton_subset_iff.mpr hv⟩
  let c0 : intervalComplex.RealizationCell 0 :=
    cellOfFace intervalComplex {0} ⟨by decide, {0, 1}, by decide, by decide⟩ (by decide)
  let c1 : intervalComplex.RealizationCell 0 :=
    cellOfFace intervalComplex {1} ⟨by decide, {0, 1}, by decide, by decide⟩ (by decide)
  let c01 : intervalComplex.RealizationCell 1 :=
    cellOfFace intervalComplex {0, 1}
      ⟨by decide, {0, 1}, by decide, Finset.Subset.rfl⟩ (by decide)
  have hc01_faces : (c01.face 0).1.1 = {1} ∧ (c01.face 1).1.1 = {0} := by
    have hlt : c01.vertexEmbedding 0 < c01.vertexEmbedding 1 :=
      c01.strictMono_vertexEmbedding (by decide : (0 : Fin 2) < 1)
    have hm0 : c01.vertexEmbedding 0 ∈ ({0, 1} : Finset (Fin 2)) := c01.vertexEmbedding_mem 0
    have hm1 : c01.vertexEmbedding 1 ∈ ({0, 1} : Finset (Fin 2)) := c01.vertexEmbedding_mem 1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm0 hm1
    have hv0 : c01.vertexEmbedding 0 = 0 := by
      rcases hm0 with h0 | h0
      · exact h0
      · rcases hm1 with h1 | h1
        · omega
        · omega
    have hv1 : c01.vertexEmbedding 1 = 1 := by
      rcases hm1 with h1 | h1
      · omega
      · exact h1
    rw [AbstractSimplicialComplex.RealizationCell.face_val,
      AbstractSimplicialComplex.RealizationCell.face_val]
    change ({0, 1} : Finset (Fin 2)).erase (c01.vertexEmbedding 0) = {1} ∧
      ({0, 1} : Finset (Fin 2)).erase (c01.vertexEmbedding 1) = {0}
    rw [hv0, hv1]
    decide
  have hbd01 : TauCeti.OrderedSimplicialChain.boundary ℚ 0 (Finsupp.single c01 1) =
      Finsupp.single c1 1 - Finsupp.single c0 1 := by
    rw [boundary_one_cell_eq]
    have hf0 : c01.face 0 = c1 := Subtype.ext (Subtype.ext hc01_faces.1)
    have hf1 : c01.face 1 = c0 := Subtype.ext (Subtype.ext hc01_faces.2)
    rw [hf0, hf1]
  have hc0_ne_c1 : c0 ≠ c1 := cellOfFace_ne _ _ _ _ _ (by decide)
  have hsub0 : Subsingleton (LocalHomologySpace intervalComplex hU0 ℚ 0) := by
    let hA0 := (isAlexandrovOpen_iff_compl_closed hU0.1).mp hU0
    let K := relativeChainComplex intervalComplex hA0 ℚ
    let sc := K.sc' 1 0 0
    have hcyc : ∀ z : sc.cycles, sc.homologyπ.hom z = 0 := by
      intro z
      obtain ⟨x, hx⟩ := Submodule.mkQ_surjective _
        ((eqToIso (relativeChainComplex_X intervalComplex hA0 ℚ 0)).hom.hom (sc.iCycles.hom z))
      have hx_eq : x = x c0 • Finsupp.single c0 1 + x c1 • Finsupp.single c1 1 := by
        ext c
        rcases intervalComplex_vertex_cases c with rfl | rfl
        · change x c0 = (x c0 • Finsupp.single c0 (1 : ℚ) + x c1 • Finsupp.single c1 1 :
              TauCeti.OrderedSimplicialChain intervalComplex ℚ 0) c0
          simp [hc0_ne_c1]
        · change x c1 = (x c0 • Finsupp.single c0 (1 : ℚ) + x c1 • Finsupp.single c1 1 :
              TauCeti.OrderedSimplicialChain intervalComplex ℚ 0) c1
          simp [hc0_ne_c1.symm]
      have hc1_mem : Finsupp.single c1 (1 : ℚ) ∈
          faceSupportedChains intervalComplex (intervalComplex.faces \ U0) ℚ 0 := by
        rw [mem_faceSupportedChains_iff]
        intro c hc
        have hceq : c = c1 := Finset.mem_singleton.mp (Finsupp.support_single_subset hc)
        subst hceq
        refine ⟨c1.1.2, ?_⟩
        simp only [U0, mem_simplexStar_iff, not_and]
        intro _
        decide
      let α : K.X 1 := (eqToIso (relativeChainComplex_X intervalComplex hA0 ℚ 1)).inv.hom
        (Submodule.Quotient.mk (-x c0 • Finsupp.single c01 1))
      have hα_eq : sc.f.hom α = sc.iCycles.hom z := by
        apply (ConcreteCategory.bijective_of_isIso
          (eqToIso (relativeChainComplex_X intervalComplex hA0 ℚ 0)).hom).1
        rw [← hx]
        change (eqToIso (relativeChainComplex_X intervalComplex hA0 ℚ 0)).hom.hom
          (((relativeChainComplex intervalComplex hA0 ℚ).d 1 0).hom α) = Submodule.Quotient.mk x
        rw [relativeChainComplex_hom_d]
        have hcancel : (eqToIso (relativeChainComplex_X intervalComplex hA0 ℚ 1)).hom.hom α =
            Submodule.Quotient.mk (-x c0 • Finsupp.single c01 1) := by
          change ((eqToIso (relativeChainComplex_X intervalComplex hA0 ℚ 1)).inv ≫
            (eqToIso (relativeChainComplex_X intervalComplex hA0 ℚ 1)).hom).hom _ = _
          rw [(eqToIso (relativeChainComplex_X intervalComplex hA0 ℚ 1)).inv_hom_id]
          rfl
        rw [hcancel]
        change Submodule.Quotient.mk
          (TauCeti.OrderedSimplicialChain.boundary ℚ 0 (-x c0 • Finsupp.single c01 1)) =
          Submodule.Quotient.mk x
        rw [Submodule.Quotient.eq, map_smul, hbd01]
        rw (occs := .pos [2]) [hx_eq]
        have hdiff : -x c0 • (Finsupp.single c1 (1 : ℚ) - Finsupp.single c0 1) -
            (x c0 • Finsupp.single c0 1 + x c1 • Finsupp.single c1 1) =
            (-x c0 - x c1) • Finsupp.single c1 1 := by
          module
        rw [hdiff]
        exact Submodule.smul_mem _ _ hc1_mem
      have hz_eq : z = sc.toCycles.hom α := by
        apply (ModuleCat.mono_iff_injective sc.iCycles).mp inferInstance
        change sc.iCycles.hom z = (sc.toCycles ≫ sc.iCycles).hom α
        rw [ShortComplex.toCycles_i, hα_eq]
      rw [hz_eq, ← ConcreteCategory.comp_apply, ShortComplex.toCycles_comp_homologyπ]
      rfl
    have hsub_sc : Subsingleton sc.homology := by
      refine ⟨fun a b => ?_⟩
      obtain ⟨za, rfl⟩ := (ModuleCat.epi_iff_surjective sc.homologyπ).mp inferInstance a
      obtain ⟨zb, rfl⟩ := (ModuleCat.epi_iff_surjective sc.homologyπ).mp inferInstance b
      rw [hcyc za, hcyc zb]
    refine ⟨fun a b => ?_⟩
    let e := (K.homologyIsoSc' 1 0 0 (by simp) (by simp)).toLinearEquiv
    apply e.injective
    exact @Subsingleton.elim _ hsub_sc (e a) (e b)
  have hsub1 : Subsingleton (LocalHomologySpace intervalComplex hU1 ℚ 0) := by
    let hA1 := (isAlexandrovOpen_iff_compl_closed hU1.1).mp hU1
    let K := relativeChainComplex intervalComplex hA1 ℚ
    let sc := K.sc' 1 0 0
    have hcyc : ∀ z : sc.cycles, sc.homologyπ.hom z = 0 := by
      intro z
      obtain ⟨x, hx⟩ := Submodule.mkQ_surjective _
        ((eqToIso (relativeChainComplex_X intervalComplex hA1 ℚ 0)).hom.hom (sc.iCycles.hom z))
      have hx_eq : x = x c0 • Finsupp.single c0 1 + x c1 • Finsupp.single c1 1 := by
        ext c
        rcases intervalComplex_vertex_cases c with rfl | rfl
        · change x c0 = (x c0 • Finsupp.single c0 (1 : ℚ) + x c1 • Finsupp.single c1 1 :
              TauCeti.OrderedSimplicialChain intervalComplex ℚ 0) c0
          simp [hc0_ne_c1]
        · change x c1 = (x c0 • Finsupp.single c0 (1 : ℚ) + x c1 • Finsupp.single c1 1 :
              TauCeti.OrderedSimplicialChain intervalComplex ℚ 0) c1
          simp [hc0_ne_c1.symm]
      have hc0_mem : Finsupp.single c0 (1 : ℚ) ∈
          faceSupportedChains intervalComplex (intervalComplex.faces \ U1) ℚ 0 := by
        rw [mem_faceSupportedChains_iff]
        intro c hc
        have hceq : c = c0 := Finset.mem_singleton.mp (Finsupp.support_single_subset hc)
        subst hceq
        refine ⟨c0.1.2, ?_⟩
        simp only [U1, mem_simplexStar_iff, not_and]
        intro _
        decide
      let α : K.X 1 := (eqToIso (relativeChainComplex_X intervalComplex hA1 ℚ 1)).inv.hom
        (Submodule.Quotient.mk (x c1 • Finsupp.single c01 1))
      have hα_eq : sc.f.hom α = sc.iCycles.hom z := by
        apply (ConcreteCategory.bijective_of_isIso
          (eqToIso (relativeChainComplex_X intervalComplex hA1 ℚ 0)).hom).1
        rw [← hx]
        change (eqToIso (relativeChainComplex_X intervalComplex hA1 ℚ 0)).hom.hom
          (((relativeChainComplex intervalComplex hA1 ℚ).d 1 0).hom α) = Submodule.Quotient.mk x
        rw [relativeChainComplex_hom_d]
        have hcancel : (eqToIso (relativeChainComplex_X intervalComplex hA1 ℚ 1)).hom.hom α =
            Submodule.Quotient.mk (x c1 • Finsupp.single c01 1) := by
          change ((eqToIso (relativeChainComplex_X intervalComplex hA1 ℚ 1)).inv ≫
            (eqToIso (relativeChainComplex_X intervalComplex hA1 ℚ 1)).hom).hom _ = _
          rw [(eqToIso (relativeChainComplex_X intervalComplex hA1 ℚ 1)).inv_hom_id]
          rfl
        rw [hcancel]
        change Submodule.Quotient.mk
          (TauCeti.OrderedSimplicialChain.boundary ℚ 0 (x c1 • Finsupp.single c01 1)) =
          Submodule.Quotient.mk x
        rw [Submodule.Quotient.eq, map_smul, hbd01]
        rw (occs := .pos [2]) [hx_eq]
        have hdiff : x c1 • (Finsupp.single c1 (1 : ℚ) - Finsupp.single c0 1) -
            (x c0 • Finsupp.single c0 1 + x c1 • Finsupp.single c1 1) =
            (-x c1 - x c0) • Finsupp.single c0 1 := by
          module
        rw [hdiff]
        exact Submodule.smul_mem _ _ hc0_mem
      have hz_eq : z = sc.toCycles.hom α := by
        apply (ModuleCat.mono_iff_injective sc.iCycles).mp inferInstance
        change sc.iCycles.hom z = (sc.toCycles ≫ sc.iCycles).hom α
        rw [ShortComplex.toCycles_i, hα_eq]
      rw [hz_eq, ← ConcreteCategory.comp_apply, ShortComplex.toCycles_comp_homologyπ]
      rfl
    have hsub_sc : Subsingleton sc.homology := by
      refine ⟨fun a b => ?_⟩
      obtain ⟨za, rfl⟩ := (ModuleCat.epi_iff_surjective sc.homologyπ).mp inferInstance a
      obtain ⟨zb, rfl⟩ := (ModuleCat.epi_iff_surjective sc.homologyπ).mp inferInstance b
      rw [hcyc za, hcyc zb]
    refine ⟨fun a b => ?_⟩
    let e := (K.homologyIsoSc' 1 0 0 (by simp) (by simp)).toLinearEquiv
    apply e.injective
    exact @Subsingleton.elim _ hsub_sc (e a) (e b)
  have hnt_union : Nontrivial (LocalHomologySpace intervalComplex (hU0.union hU1) ℚ 0) := by
    let hA := (isAlexandrovOpen_iff_compl_closed (hU0.union hU1).1).mp (hU0.union hU1)
    let K := relativeChainComplex intervalComplex hA ℚ
    let sc := K.sc' 1 0 0
    let e0 := eqToIso (relativeChainComplex_X intervalComplex hA ℚ 0)
    let φRaw : RelativeChain intervalComplex (intervalComplex.faces \ (U0 ∪ U1)) ℚ 0 →ₗ[ℚ] ℚ :=
      (faceSupportedChains intervalComplex (intervalComplex.faces \ (U0 ∪ U1)) ℚ 0).liftQ
        { toFun := fun x => x c0 + x c1
          map_add' := fun x y => by
            simp only [Finsupp.add_apply]
            ring
          map_smul' := fun r x => by
            simp only [Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply]
            ring }
        (fun x hx => by
          rw [LinearMap.mem_ker, LinearMap.coe_mk, AddHom.coe_mk]
          have hx0 : x = 0 := by
            ext c
            by_contra hne
            have hmem := mem_faceSupportedChains_iff.mp hx c (Finsupp.mem_support_iff.mpr hne)
            have hnot := hmem.2
            rw [hunion] at hnot
            exact hnot c.1.2
          subst hx0
          simp)
    have hnt_sc : Nontrivial sc.homology := by
      refine nontrivial_shortComplex_homology sc
        (e0.inv.hom (Submodule.Quotient.mk (Finsupp.single c0 1))) rfl
        (φRaw.comp e0.hom.hom) ?_ ?_
      · refine LinearMap.ext fun w => ?_
        simp only [LinearMap.comp_apply, LinearMap.zero_apply]
        change φRaw (e0.hom.hom (((relativeChainComplex intervalComplex hA ℚ).d 1 0).hom w)) = 0
        rw [relativeChainComplex_hom_d]
        obtain ⟨x, hx⟩ := Submodule.mkQ_surjective _
          ((eqToIso (relativeChainComplex_X intervalComplex hA ℚ 1)).hom.hom w)
        have hx_eq : x = x c01 • Finsupp.single c01 1 := by
          ext c
          rw [intervalComplex_edge_eq c]
          change x c01 = (x c01 • Finsupp.single c01 (1 : ℚ)) c01
          simp
        rw [← hx]
        change φRaw (Submodule.Quotient.mk (TauCeti.OrderedSimplicialChain.boundary ℚ 0 x)) = 0
        rw [hx_eq, map_smul, hbd01]
        change (x c01 • (Finsupp.single c1 (1 : ℚ) - Finsupp.single c0 1) :
            TauCeti.OrderedSimplicialChain intervalComplex ℚ 0) c0 +
          (x c01 • (Finsupp.single c1 (1 : ℚ) - Finsupp.single c0 1) :
            TauCeti.OrderedSimplicialChain intervalComplex ℚ 0) c1 = 0
        simp only [Finsupp.smul_apply, Finsupp.sub_apply, smul_eq_mul]
        rw [Finsupp.single_eq_of_ne hc0_ne_c1.symm, Finsupp.single_eq_same,
          Finsupp.single_eq_same, Finsupp.single_eq_of_ne hc0_ne_c1]
        ring
      · simp only [LinearMap.comp_apply]
        have hcancel : e0.hom.hom (e0.inv.hom (Submodule.Quotient.mk (Finsupp.single c0 1))) =
            Submodule.Quotient.mk (Finsupp.single c0 1) := by
          change (e0.inv ≫ e0.hom).hom _ = _
          rw [e0.inv_hom_id]
          rfl
        rw [hcancel]
        change (Finsupp.single c0 (1 : ℚ)) c0 + (Finsupp.single c0 (1 : ℚ)) c1 ≠ 0
        rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hc0_ne_c1.symm]
        norm_num
    have hnt_iso := (K.homologyIsoSc' 1 0 0 (by simp) (by simp)).toLinearEquiv.nontrivial
    exact hnt_iso
  exact ⟨hunion, hsub0, hsub1, hnt_union⟩

end DegreeZeroLocalityCounterexample

section Figure2PersistentLaplacianWitness

/-- Time-slice off-diagonal sheaf Laplacian `[Δ_{ℋ^1}^t]_{A_i, A_j}` for the Figure 2
(`fig:persistent_laplacian`, Appendix A) three-column example where `γ_1` is born at `t_0 = 0`
in `A_i` and `A_{ij}`, born at `t_1 = 1` in `A_j`, and killed at `t_3 = 3` in `A_{ij}`, while
`γ_2` is born at `t_2 = 2` in `A_j` and couples with coefficient `1` for `t ≥ 2`. -/
noncomputable def fig2TimeSliceLaplacian (t : ℝ) : Matrix (Fin 1) (Fin 2) ℝ :=
  timeSliceSheafLaplacian
    (fun _ : Fin 1 => (1 : ℝ))
    (fun _ : Fin 1 => (3 : ℝ))
    (fun _ _ => ![1])
    (fun _ t' => if (2 : ℝ) ≤ t' then ![1, 1] else ![1, 0])
    t

/-- Before `t_1 = 1` and at/after `t_3 = 3`, the active Figure 2 sheaf Laplacian vanishes;
on `[1, 2)` only `γ_1` is active (`[[1, 0]]`), and on `[2, 3)` both `γ_1` and `γ_2` are active
(`[[1, 1]]`) (Figure 2, `fig:persistent_laplacian`, `main.tex:115-123`). -/
theorem fig2TimeSliceLaplacian_active_window :
    fig2TimeSliceLaplacian 0 = 0 ∧
    fig2TimeSliceLaplacian 1 = Matrix.of ![![(1 : ℝ), 0]] ∧
    fig2TimeSliceLaplacian 2 = Matrix.of ![![(1 : ℝ), 1]] ∧
    fig2TimeSliceLaplacian 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext a b
    fin_cases a
    fin_cases b
    · simp [fig2TimeSliceLaplacian, timeSliceSheafLaplacian_apply]
    · simp [fig2TimeSliceLaplacian, timeSliceSheafLaplacian_apply]
  · ext a b
    fin_cases a
    fin_cases b
    · simp [fig2TimeSliceLaplacian, timeSliceSheafLaplacian_apply]
    · simp [fig2TimeSliceLaplacian, timeSliceSheafLaplacian_apply]
  · ext a b
    fin_cases a
    fin_cases b
    · simp only [fig2TimeSliceLaplacian, timeSliceSheafLaplacian_apply]
      norm_num
    · simp only [fig2TimeSliceLaplacian, timeSliceSheafLaplacian_apply]
      norm_num
  · ext a b
    fin_cases a
    fin_cases b
    · simp [fig2TimeSliceLaplacian, timeSliceSheafLaplacian_apply]
    · simp [fig2TimeSliceLaplacian, timeSliceSheafLaplacian_apply]

/-- Lifespan-weighted persistent sheaf Laplacian block (Appendix C.2, line 109) evaluated on the
Figure 2 overlap interval `[s_i, t_i) = [1, 3)` with finite cutoff `T = 4`: the overlap length is
`3 - 1 = 2` and the output cocycle lifespan is `4 - 0 = 4`, yielding weight `2 / 4 = 1 / 2`. -/
theorem fig2LifespanWeightedLaplacian_eval :
    lifespanWeightedLaplacian 1 3 ![0] ![4] ![1, 2] ![4, 4] ![1] ![1, 0] =
      Matrix.of ![![(1 : ℝ) / 2, 0]] := by
  ext a b
  fin_cases a
  fin_cases b
  · simp only [lifespanWeightedLaplacian_apply]
    norm_num
  · simp [lifespanWeightedLaplacian_apply]

/-- Formalization-note witness for Appendix C.2 (`apx_algorithm.tex:92`): when `γ_A^i` lives on
`[0, 4)`, `γ_B^i` lives on `[1, 4)`, and the compatibility pivot occurs at `t_i = 3`, the paper's
printed bound `t_i ≤ min(s_A^i, s_B^i)` fails (`3 > min(0, 1) = 0`) and collapses `[s^i, t^i)` to
empty, whereas the death-time bound `t_i ≤ min(t_A^i, t_B^i)` holds (`3 ≤ min(4, 4) = 4`) and
yields the nontrivial active interval `[1, 3)`. -/
theorem apxAlgorithm_line92_death_bound_witness :
    let sA : ℝ := 0
    let tA : ℝ := 4
    let sB : ℝ := 1
    let tB : ℝ := 4
    let t_i : ℝ := 3
    let s_i : ℝ := max sA sB
    ¬ (t_i ≤ min sA sB) ∧ t_i ≤ min tA tB ∧ s_i < t_i := by
  dsimp only
  norm_num

end Figure2PersistentLaplacianWitness

end Papers.arxiv_2311_10156
