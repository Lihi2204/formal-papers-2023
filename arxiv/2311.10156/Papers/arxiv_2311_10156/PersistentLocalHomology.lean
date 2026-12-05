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

public import PaperLib.AlgebraicTopology.PersistentHomology.SimplicialFiltration
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2311_10156.CellularSheafLaplacian

/-!
# Persistent Local Homology Sheaf and Architecture Operators

This module formalizes Section 2, Section 3, Appendix B.3, and Appendix C.2 of Gabriele Cesa and
Arash Behboodi, *Algebraic Topological Networks via the Persistent Local Homology Sheaf*
(`arXiv:2311.10156v1`).

We formalize:
* simplicial filtrations `{S_t}_{t ∈ T}` and the Vietoris-Rips filtration of a weighted graph
  (`SimplicialFiltration`, `vietorisRipsWeight`, `vietorisRipsFiltration`, Footnote 2);
* filtrations of pairs `(S_t, A_t)` with `A_t = S_t ∩ A`, induced persistence maps
  `i_k^{t_1, t_2} : H_k(S_{t_1}, A_{t_1}) → H_k(S_{t_2}, A_{t_2})`, and persistent relative
  homology `H_k^{t_1, t_2}(S, A) = im(i_k^{t_1, t_2})` (Appendix B.3);
* the persistence module `ℋ_k^•(U) = ⨁_t H_k(S_t, S_t \ U)` (Eq. 7) with its levelwise presheaf
  restriction maps (`persistenceModuleRestriction_id`, `persistenceModuleRestriction_comp`), and
  the feature-sharing persistent local homology quotient
  `ℋ_k(U) = ℋ_k^•(U) / ⨁_{t_1 < t_2} im(i_k^{t_1, t_2})` (Eq. 8), proved linearly equivalent
  to the direct sum of newly-born cycle quotients at each filtration step;
* the embed-diffuse-project message passing operator `P ∘ Δ_{ℋ_k^•} ∘ E` (Section 3), the
  reduced-column block Laplacian `[Δ_{ℋ^k}^i]_{A', B'} = v_A^i (v_B^i)ᵀ`, the active time-slice
  Laplacian, and the lifespan-weighted Laplacian (Appendix C.2);
* the sign-equivariant layer `ψ(x) = x ⊙ ρ(|x|)` (Section 3, proved strictly equivariant under
  coordinate sign flips) and the cycle-parameterized linear map
  `W_{ij} = Ψ(k_i, s_i, t_i, k_j, s_j, t_j)`.
-/

public section

open CategoryTheory DirectSum

namespace Papers.arxiv_2311_10156

universe u v w

section FiltrationsAndVietorisRips

variable {V : Type u}

/-- A filtration `{S_t}_{t ∈ T}` of closed subcomplexes of an abstract simplicial complex `S`
indexed by a preorder `T` (Section 2 and Appendix B.3). -/
structure SimplicialFiltration (S : AbstractSimplicialComplex V) (T : Type w) [Preorder T] where
  /-- Closed subcomplex at filtration index `t`. -/
  subcomplex : T → Set (Finset V)
  closed : ∀ t : T, IsAlexandrovClosed S (subcomplex t)
  mono : ∀ ⦃t₁ t₂ : T⦄, t₁ ≤ t₂ → subcomplex t₁ ⊆ subcomplex t₂

/-- Every face-monotone filtration function `f : Finset V → P` on `S` generates a
`SimplicialFiltration S P` via sublevel sets `S_t = {σ ∈ S | f σ ≤ t}` (Appendix B.3). -/
@[expose]
def SimplicialFiltration.ofWeight (S : AbstractSimplicialComplex V) {P : Type w} [Preorder P]
    {f : Finset V → P} (hf : S.toPreAbstractSimplicialComplex.IsFaceMonotone f) :
    SimplicialFiltration S P where
  subcomplex t := (S.toPreAbstractSimplicialComplex.weightSublevel hf t).faces
  closed t := by
    refine ⟨fun _ h => h.1, ?_⟩
    rintro σ τ ⟨hσS, hσt⟩ hτne hτσ
    have hmem := (PreAbstractSimplicialComplex.isFaceMonotone_iff_sublevel_downwardClosed
      S.toPreAbstractSimplicialComplex f).mp hf t hσS hσt hτne hτσ
    exact hmem
  mono {_ _} hle _ hσ := ⟨hσ.1, hσ.2.trans hle⟩

/-- The Vietoris-Rips filtration weight of a simplex `σ` induced by non-negative pairwise edge
weights `w : V → V → ℝ`: the maximum weight over distinct pairs in `σ` (Section 3, Footnote 2). -/
@[expose]
noncomputable def vietorisRipsWeight (w : V → V → ℝ) (σ : Finset V) : ℝ :=
  σ.offDiag.fold max (0 : ℝ) fun p => max 0 (w p.1 p.2)

theorem vietorisRipsWeight_singleton (w : V → V → ℝ) (v : V) :
    vietorisRipsWeight w {v} = 0 := by
  classical
  simp [vietorisRipsWeight]

theorem vietorisRipsWeight_isFaceMonotone
    (S : AbstractSimplicialComplex V) (w : V → V → ℝ) :
    S.toPreAbstractSimplicialComplex.IsFaceMonotone (vietorisRipsWeight w) := by
  classical
  rw [PreAbstractSimplicialComplex.isFaceMonotone_iff]
  intro σ τ _ _ hτσ
  unfold vietorisRipsWeight
  have hoff : τ.offDiag ⊆ σ.offDiag := Finset.offDiag_mono hτσ
  have hle : τ.offDiag.fold max (0 : ℝ) (fun p => max 0 (w p.1 p.2)) ≤
      σ.offDiag.fold max (0 : ℝ) (fun p => max 0 (w p.1 p.2)) := by
    have h0 : (0 : ℝ) ≤ σ.offDiag.fold max (0 : ℝ) (fun p => max 0 (w p.1 p.2)) := by
      induction σ.offDiag using Finset.induction_on with
      | empty => simp
      | insert a s _ ih =>
        simp only [Finset.fold_insert_idem]
        exact le_max_of_le_right ih
    refine (Finset.fold_max_le _).mpr ⟨h0, ?_⟩
    intro p hp
    exact (Finset.le_fold_max _).mpr (Or.inr ⟨p, hoff hp, le_rfl⟩)
  exact hle

/-- The Vietoris-Rips simplicial filtration `S_t = {σ ∈ S | vietorisRipsWeight w σ ≤ t}`
induced by pairwise edge weights `w : V → V → ℝ` (Section 3, Footnote 2). -/
@[expose]
noncomputable def vietorisRipsFiltration
    (S : AbstractSimplicialComplex V) (w : V → V → ℝ) :
    SimplicialFiltration S ℝ :=
  SimplicialFiltration.ofWeight S (vietorisRipsWeight_isFaceMonotone S w)

end FiltrationsAndVietorisRips

section PersistentRelativeHomology

variable {V : Type u} [LinearOrder V]

/-- Functorial chain map `C_•(K₁, B₁; 𝔽) ⟶ C_•(K₂, B₂; 𝔽)` induced by nested inclusions
`K₁ ⊆ K₂` and `B₁ ⊆ B₂` of closed subcomplexes (`B₁ ⊆ K₁`, `B₂ ⊆ K₂`). -/
@[expose]
noncomputable def pairRelativeChainMapOfLE (S : AbstractSimplicialComplex V)
    {K₁ B₁ K₂ B₂ : Set (Finset V)}
    (hK₁ : IsAlexandrovClosed S K₁) (hB₁ : IsAlexandrovClosed S B₁)
    (hK₂ : IsAlexandrovClosed S K₂) (hB₂ : IsAlexandrovClosed S B₂)
    (hKK : K₁ ⊆ K₂) (hBB : B₁ ⊆ B₂) (𝔽 : Type v) [Field 𝔽] :
    pairRelativeChainComplex S hK₁ hB₁ 𝔽 ⟶ pairRelativeChainComplex S hK₂ hB₂ 𝔽 :=
  ChainComplex.ofHom
    (fun k => ModuleCat.ofHom (Submodule.mapQ
      ((faceSupportedChains S B₁ 𝔽 k).comap (faceSupportedChains S K₁ 𝔽 k).subtype)
      ((faceSupportedChains S B₂ 𝔽 k).comap (faceSupportedChains S K₂ 𝔽 k).subtype)
      (Submodule.inclusion (faceSupportedChains_mono hKK 𝔽 k))
      fun x hx => faceSupportedChains_mono hBB 𝔽 k hx))
    fun _ => by
      simp only [pairRelativeChainComplex_d]
      refine ModuleCat.hom_ext (LinearMap.ext fun q => ?_)
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
      rfl

/-- Persistent relative homology transition map
`i_k^{t₁, t₂} : H_k(S_{t₁}, S_{t₁} ∩ A; 𝔽) ⟶ H_k(S_{t₂}, S_{t₂} ∩ A; 𝔽)` for `t₁ ≤ t₂`
(Appendix B.3, line 174). -/
@[expose]
noncomputable def SimplicialFiltration.relativePersistenceMap
    {S : AbstractSimplicialComplex V} {T : Type w} [Preorder T]
    (ℱ : SimplicialFiltration S T) {A : Set (Finset V)} (hA : IsAlexandrovClosed S A)
    {t₁ t₂ : T} (hle : t₁ ≤ t₂) (𝔽 : Type v) [Field 𝔽] (k : ℕ) :
    PairRelativeHomology S (ℱ.closed t₁) ((ℱ.closed t₁).inter hA) 𝔽 k ⟶
      PairRelativeHomology S (ℱ.closed t₂) ((ℱ.closed t₂).inter hA) 𝔽 k :=
  HomologicalComplex.homologyMap
    (pairRelativeChainMapOfLE S
      (ℱ.closed t₁) ((ℱ.closed t₁).inter hA)
      (ℱ.closed t₂) ((ℱ.closed t₂).inter hA)
      (ℱ.mono hle) (Set.inter_subset_inter_left A (ℱ.mono hle)) 𝔽) k

theorem SimplicialFiltration.relativePersistenceMap_id
    {S : AbstractSimplicialComplex V} {T : Type w} [Preorder T]
    (ℱ : SimplicialFiltration S T) {A : Set (Finset V)} (hA : IsAlexandrovClosed S A)
    (t : T) (𝔽 : Type v) [Field 𝔽] (k : ℕ) :
    ℱ.relativePersistenceMap hA (le_refl t) 𝔽 k = 𝟙 _ := by
  have hmap : pairRelativeChainMapOfLE S
      (ℱ.closed t) ((ℱ.closed t).inter hA)
      (ℱ.closed t) ((ℱ.closed t).inter hA)
      (ℱ.mono (le_refl t)) (Set.inter_subset_inter_left A (ℱ.mono (le_refl t))) 𝔽 = 𝟙 _ := by
    refine HomologicalComplex.hom_ext _ _ fun m => ?_
    rw [HomologicalComplex.id_f]
    dsimp [pairRelativeChainMapOfLE, ChainComplex.ofHom]
    refine ModuleCat.hom_ext (LinearMap.ext fun q => ?_)
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
    rfl
  rw [SimplicialFiltration.relativePersistenceMap, hmap, HomologicalComplex.homologyMap_id]

theorem SimplicialFiltration.relativePersistenceMap_comp
    {S : AbstractSimplicialComplex V} {T : Type w} [Preorder T]
    (ℱ : SimplicialFiltration S T) {A : Set (Finset V)} (hA : IsAlexandrovClosed S A)
    {t₁ t₂ t₃ : T} (h₁₂ : t₁ ≤ t₂) (h₂₃ : t₂ ≤ t₃) (𝔽 : Type v) [Field 𝔽] (k : ℕ) :
    ℱ.relativePersistenceMap hA h₁₂ 𝔽 k ≫ ℱ.relativePersistenceMap hA h₂₃ 𝔽 k =
      ℱ.relativePersistenceMap hA (h₁₂.trans h₂₃) 𝔽 k := by
  rw [SimplicialFiltration.relativePersistenceMap, SimplicialFiltration.relativePersistenceMap,
    ← HomologicalComplex.homologyMap_comp, SimplicialFiltration.relativePersistenceMap]
  congr 2
  refine HomologicalComplex.hom_ext _ _ fun m => ?_
  rw [HomologicalComplex.comp_f]
  dsimp [pairRelativeChainMapOfLE, ChainComplex.ofHom]
  refine ModuleCat.hom_ext (LinearMap.ext fun q => ?_)
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
  rfl

/-- The `(t₁, t₂)`-persistent relative homology group `H_k^{t₁, t₂}(S, A; 𝔽) = im(i_k^{t₁, t₂})`
(Appendix B.3, line 174). -/
@[expose]
noncomputable def SimplicialFiltration.persistentRelativeHomology
    {S : AbstractSimplicialComplex V} {T : Type w} [Preorder T]
    (ℱ : SimplicialFiltration S T) {A : Set (Finset V)} (hA : IsAlexandrovClosed S A)
    {t₁ t₂ : T} (hle : t₁ ≤ t₂) (𝔽 : Type v) [Field 𝔽] (k : ℕ) :
    Submodule 𝔽 (PairRelativeHomology S (ℱ.closed t₂) ((ℱ.closed t₂).inter hA) 𝔽 k) :=
  LinearMap.range (ℱ.relativePersistenceMap hA hle 𝔽 k).hom

/-- Local relative homology stalk `H_k(S_t, S_t \ U; 𝔽)` at filtration step `t` for an
Alexandrov-open set `U ⊆ S` (Section 2 and Appendix B.3, Eq. 7). -/
noncomputable abbrev FilteredLocalHomologyAt
    {S : AbstractSimplicialComplex V} {T : Type w} [Preorder T]
    (ℱ : SimplicialFiltration S T) {U : Set (Finset V)} (hU : IsAlexandrovOpen S U)
    (𝔽 : Type v) [Field 𝔽] (k : ℕ) (t : T) : Type (max u v) :=
  PairRelativeHomology S (ℱ.closed t)
    ((ℱ.closed t).inter ((isAlexandrovOpen_iff_compl_closed hU.1).mp hU)) 𝔽 k

/-- The persistence module `ℋ_k^•(U) = ⨁_{t ∈ T} H_k(S_t, S_t \ U; 𝔽)` for an Alexandrov-open
subset `U ⊆ S` (Section 2 and Appendix B.3, Eq. 7). -/
noncomputable abbrev PersistenceModule
    {S : AbstractSimplicialComplex V} {T : Type w} [Preorder T]
    (ℱ : SimplicialFiltration S T) {U : Set (Finset V)} (hU : IsAlexandrovOpen S U)
    (𝔽 : Type v) [Field 𝔽] (k : ℕ) : Type (max u v w) :=
  ⨁ t : T, FilteredLocalHomologyAt ℱ hU 𝔽 k t

/-- Presheaf restriction map `ℋ_k^•(U ⊆ W) : ℋ_k^•(W) →ₗ[𝔽] ℋ_k^•(U)` on the persistence
module `ℋ_k^•` induced levelwise across all filtration steps `t ∈ T` (Section 3). -/
@[expose]
noncomputable def persistenceModuleRestriction
    {S : AbstractSimplicialComplex V} {T : Type w} [Preorder T] [DecidableEq T]
    (ℱ : SimplicialFiltration S T) {U W : Set (Finset V)}
    (hU : IsAlexandrovOpen S U) (hW : IsAlexandrovOpen S W)
    (hUW : U ⊆ W) (𝔽 : Type v) [Field 𝔽] (k : ℕ) :
    PersistenceModule ℱ hW 𝔽 k →ₗ[𝔽] PersistenceModule ℱ hU 𝔽 k :=
  DirectSum.toModule 𝔽 T _ fun t =>
    (DirectSum.lof 𝔽 T (FilteredLocalHomologyAt ℱ hU 𝔽 k) t).comp
      (HomologicalComplex.homologyMap
        (pairRelativeChainMapOfLE S
          (ℱ.closed t) ((ℱ.closed t).inter ((isAlexandrovOpen_iff_compl_closed hW.1).mp hW))
          (ℱ.closed t) ((ℱ.closed t).inter ((isAlexandrovOpen_iff_compl_closed hU.1).mp hU))
          (Set.Subset.refl _)
          (Set.inter_subset_inter_right _ (Set.sdiff_subset_sdiff_right hUW)) 𝔽) k).hom

/-- Identity presheaf axiom for `ℋ_k^•`: `ℋ_k^•(U ⊆ U) = id` (Section 3 and Appendix A). -/
theorem persistenceModuleRestriction_id
    {S : AbstractSimplicialComplex V} {T : Type w} [Preorder T] [DecidableEq T]
    (ℱ : SimplicialFiltration S T) {U : Set (Finset V)} (hU : IsAlexandrovOpen S U)
    (𝔽 : Type v) [Field 𝔽] (k : ℕ) :
    persistenceModuleRestriction ℱ hU hU (Set.Subset.refl U) 𝔽 k = LinearMap.id := by
  refine DirectSum.linearMap_ext 𝔽 fun t => LinearMap.ext fun x => ?_
  have hchain : pairRelativeChainMapOfLE S
      (ℱ.closed t) ((ℱ.closed t).inter ((isAlexandrovOpen_iff_compl_closed hU.1).mp hU))
      (ℱ.closed t) ((ℱ.closed t).inter ((isAlexandrovOpen_iff_compl_closed hU.1).mp hU))
      (Set.Subset.refl _)
      (Set.inter_subset_inter_right _ (Set.sdiff_subset_sdiff_right (Set.Subset.refl U))) 𝔽 =
      𝟙 _ := by
    refine HomologicalComplex.hom_ext _ _ fun m => ?_
    rw [HomologicalComplex.id_f]
    dsimp [pairRelativeChainMapOfLE, ChainComplex.ofHom]
    refine ModuleCat.hom_ext (LinearMap.ext fun q => ?_)
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q
    rfl
  simp [persistenceModuleRestriction, DirectSum.toModule_lof, hchain,
    HomologicalComplex.homologyMap_id]

/-- Contravariant composition presheaf axiom for `ℋ_k^•`:
`ℋ_k^•(U ⊆ V') ∘ ℋ_k^•(V' ⊆ W) = ℋ_k^•(U ⊆ W)` for `U ⊆ V' ⊆ W` (Section 3 and Appendix A). -/
theorem persistenceModuleRestriction_comp
    {S : AbstractSimplicialComplex V} {T : Type w} [Preorder T] [DecidableEq T]
    (ℱ : SimplicialFiltration S T) {U V' W : Set (Finset V)}
    (hU : IsAlexandrovOpen S U) (hV : IsAlexandrovOpen S V') (hW : IsAlexandrovOpen S W)
    (hUV : U ⊆ V') (hVW : V' ⊆ W) (𝔽 : Type v) [Field 𝔽] (k : ℕ) :
    (persistenceModuleRestriction ℱ hU hV hUV 𝔽 k).comp
      (persistenceModuleRestriction ℱ hV hW hVW 𝔽 k) =
    persistenceModuleRestriction ℱ hU hW (hUV.trans hVW) 𝔽 k := by
  refine DirectSum.linearMap_ext 𝔽 fun t => LinearMap.ext fun x => ?_
  have hchain : pairRelativeChainMapOfLE S
      (ℱ.closed t) ((ℱ.closed t).inter ((isAlexandrovOpen_iff_compl_closed hW.1).mp hW))
      (ℱ.closed t) ((ℱ.closed t).inter ((isAlexandrovOpen_iff_compl_closed hV.1).mp hV))
      (Set.Subset.refl _)
      (Set.inter_subset_inter_right _ (Set.sdiff_subset_sdiff_right hVW)) 𝔽 ≫
    pairRelativeChainMapOfLE S
      (ℱ.closed t) ((ℱ.closed t).inter ((isAlexandrovOpen_iff_compl_closed hV.1).mp hV))
      (ℱ.closed t) ((ℱ.closed t).inter ((isAlexandrovOpen_iff_compl_closed hU.1).mp hU))
      (Set.Subset.refl _)
      (Set.inter_subset_inter_right _ (Set.sdiff_subset_sdiff_right hUV)) 𝔽 =
    pairRelativeChainMapOfLE S
      (ℱ.closed t) ((ℱ.closed t).inter ((isAlexandrovOpen_iff_compl_closed hW.1).mp hW))
      (ℱ.closed t) ((ℱ.closed t).inter ((isAlexandrovOpen_iff_compl_closed hU.1).mp hU))
      (Set.Subset.refl _)
      (Set.inter_subset_inter_right _ (Set.sdiff_subset_sdiff_right (hUV.trans hVW))) 𝔽 := by
    refine HomologicalComplex.hom_ext _ _ fun m => ?_
    rw [HomologicalComplex.comp_f]
    dsimp [pairRelativeChainMapOfLE, ChainComplex.ofHom]
    refine ModuleCat.hom_ext (LinearMap.ext fun q => ?_)
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q
    rfl
  simp only [persistenceModuleRestriction, LinearMap.coe_comp, Function.comp_apply,
    DirectSum.toModule_lof, ← ConcreteCategory.comp_apply, ← HomologicalComplex.homologyMap_comp,
    hchain]

/-- The feature-sharing submodule `⨁_{t_1 < t_2} im(i_k^{t_1, t_2}) ≤ ℋ_k^•(U)` generated by
classes persisting from strictly earlier filtration steps (Appendix B.3, Eq. 8). -/
@[expose]
noncomputable def featureSharingSubmodule
    {S : AbstractSimplicialComplex V} {T : Type w} [Preorder T] [DecidableEq T]
    (ℱ : SimplicialFiltration S T) {U : Set (Finset V)} (hU : IsAlexandrovOpen S U)
    (𝔽 : Type v) [Field 𝔽] (k : ℕ) :
    Submodule 𝔽 (PersistenceModule ℱ hU 𝔽 k) :=
  ⨆ (t₁ : T) (t₂ : T) (hlt : t₁ < t₂),
    Submodule.map (DirectSum.lof 𝔽 T (FilteredLocalHomologyAt ℱ hU 𝔽 k) t₂)
      (ℱ.persistentRelativeHomology ((isAlexandrovOpen_iff_compl_closed hU.1).mp hU)
        (le_of_lt hlt) 𝔽 k)

/-- The persistent local homology feature space
`ℋ_k(U) = ℋ_k^•(U) / ⨁_{t_1 < t_2} im(i_k^{t_1, t_2})` (Section 2 and Appendix B.3, Eq. 8),
quotienting out repeated copies of each persistent cycle across its lifespan. -/
noncomputable abbrev PersistentLocalHomology
    {S : AbstractSimplicialComplex V} {T : Type w} [Preorder T] [DecidableEq T]
    (ℱ : SimplicialFiltration S T) {U : Set (Finset V)} (hU : IsAlexandrovOpen S U)
    (𝔽 : Type v) [Field 𝔽] (k : ℕ) : Type (max u v w) :=
  PersistenceModule ℱ hU 𝔽 k ⧸ featureSharingSubmodule ℱ hU 𝔽 k

/-- The submodule of previously-born classes at a single filtration step `t₂`:
`B_k(U, t₂) = ⨆_{t₁ < t₂} im(i_k^{t₁, t₂}) ≤ H_k(S_{t₂}, S_{t₂} \ U; 𝔽)`. -/
@[expose]
noncomputable def bornEarlierSubmodule
    {S : AbstractSimplicialComplex V} {T : Type w} [Preorder T]
    (ℱ : SimplicialFiltration S T) {U : Set (Finset V)} (hU : IsAlexandrovOpen S U)
    (𝔽 : Type v) [Field 𝔽] (k : ℕ) (t₂ : T) :
    Submodule 𝔽 (FilteredLocalHomologyAt ℱ hU 𝔽 k t₂) :=
  ⨆ (t₁ : T) (hlt : t₁ < t₂),
    ℱ.persistentRelativeHomology ((isAlexandrovOpen_iff_compl_closed hU.1).mp hU)
      (le_of_lt hlt) 𝔽 k

/-- Feature-sharing decomposition theorem (Appendix B.3, Eq. 8): `ℋ_k(U)` is canonically
linearly equivalent to the direct sum over `t ∈ T` of the newly-born cycle quotients
`H_k(S_t, S_t \ U; 𝔽) / ⨆_{t₁ < t} im(i_k^{t₁, t})`. -/
@[expose]
noncomputable def persistentLocalHomologyEquivDirectSumBirth
    {S : AbstractSimplicialComplex V} {T : Type w} [Preorder T] [DecidableEq T]
    (ℱ : SimplicialFiltration S T) {U : Set (Finset V)} (hU : IsAlexandrovOpen S U)
    (𝔽 : Type v) [Field 𝔽] (k : ℕ) :
    PersistentLocalHomology ℱ hU 𝔽 k ≃ₗ[𝔽]
      ⨁ t : T, (FilteredLocalHomologyAt ℱ hU 𝔽 k t ⧸ bornEarlierSubmodule ℱ hU 𝔽 k t) := by
  let qMap : PersistenceModule ℱ hU 𝔽 k →ₗ[𝔽]
      ⨁ t : T, (FilteredLocalHomologyAt ℱ hU 𝔽 k t ⧸ bornEarlierSubmodule ℱ hU 𝔽 k t) :=
    DirectSum.toModule 𝔽 T _ fun t =>
      (DirectSum.lof 𝔽 T (fun s => FilteredLocalHomologyAt ℱ hU 𝔽 k s ⧸
        bornEarlierSubmodule ℱ hU 𝔽 k s) t).comp (bornEarlierSubmodule ℱ hU 𝔽 k t).mkQ
  have hker : featureSharingSubmodule ℱ hU 𝔽 k ≤ LinearMap.ker qMap := by
    refine iSup_le fun t₁ => iSup_le fun t₂ => iSup_le fun hlt => ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [LinearMap.mem_ker]
    dsimp only [qMap]
    simp only [DirectSum.toModule_lof, LinearMap.coe_comp, Function.comp_apply]
    have hxBorn : x ∈ bornEarlierSubmodule ℱ hU 𝔽 k t₂ :=
      le_iSup₂ (f := fun s (hs : s < t₂) =>
        ℱ.persistentRelativeHomology ((isAlexandrovOpen_iff_compl_closed hU.1).mp hU)
          (le_of_lt hs) 𝔽 k) t₁ hlt hx
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hxBorn, map_zero]
  let fwd : PersistentLocalHomology ℱ hU 𝔽 k →ₗ[𝔽]
      ⨁ t : T, (FilteredLocalHomologyAt ℱ hU 𝔽 k t ⧸ bornEarlierSubmodule ℱ hU 𝔽 k t) :=
    Submodule.liftQ (featureSharingSubmodule ℱ hU 𝔽 k) qMap hker
  let bwd : (⨁ t : T, (FilteredLocalHomologyAt ℱ hU 𝔽 k t ⧸ bornEarlierSubmodule ℱ hU 𝔽 k t)) →ₗ[𝔽]
      PersistentLocalHomology ℱ hU 𝔽 k :=
    DirectSum.toModule 𝔽 T _ fun t =>
      Submodule.liftQ (bornEarlierSubmodule ℱ hU 𝔽 k t)
        ((featureSharingSubmodule ℱ hU 𝔽 k).mkQ.comp
          (DirectSum.lof 𝔽 T (FilteredLocalHomologyAt ℱ hU 𝔽 k) t))
        (by
          refine iSup_le fun t₁ => iSup_le fun hlt => ?_
          rintro x hx
          rw [LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply,
            Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          have hsub : Submodule.map (DirectSum.lof 𝔽 T (FilteredLocalHomologyAt ℱ hU 𝔽 k) t)
              (ℱ.persistentRelativeHomology ((isAlexandrovOpen_iff_compl_closed hU.1).mp hU)
                (le_of_lt hlt) 𝔽 k) ≤ featureSharingSubmodule ℱ hU 𝔽 k := by
            refine le_iSup_of_le t₁ ?_
            refine le_iSup_of_le t ?_
            exact le_iSup_of_le hlt le_rfl
          exact hsub (Submodule.mem_map.mpr ⟨x, hx, rfl⟩))
  refine LinearEquiv.ofLinearMap fwd bwd ?_ ?_
  · refine DirectSum.linearMap_ext 𝔽 fun t => LinearMap.ext fun q => ?_
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
    simp [fwd, bwd, qMap, DirectSum.toModule_lof]
  · refine LinearMap.ext fun q => ?_
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
    induction x using DirectSum.induction_on with
    | zero => simp
    | of t v =>
      rw [← DirectSum.lof_eq_of (R := 𝔽)]
      simp [fwd, bwd, qMap, DirectSum.toModule_lof]
    | add y z ihy ihz =>
      dsimp only [LinearMap.comp_apply, LinearMap.id_apply, Submodule.mkQ_apply] at ihy ihz ⊢
      rw [Submodule.Quotient.mk_add, map_add, map_add, ihy, ihz]

end PersistentRelativeHomology

section ArchitectureOperators

/-- Embed-diffuse-project message passing operator `P ∘ Δ_{ℋ^•} ∘ E : ℋ →ₗ[𝔽] ℋ` on persistent
local homology features (Section 3, line 118). -/
@[expose]
def embedDiffuseProject {H HMod : Type*} {𝔽 : Type v} [Field 𝔽]
    [AddCommGroup H] [Module 𝔽 H] [AddCommGroup HMod] [Module 𝔽 HMod]
    (embed : H →ₗ[𝔽] HMod) (laplacian : HMod →ₗ[𝔽] HMod) (project : HMod →ₗ[𝔽] H) :
    H →ₗ[𝔽] H :=
  project.comp (laplacian.comp embed)

theorem embedDiffuseProject_id_laplacian {H HMod : Type*} {𝔽 : Type v} [Field 𝔽]
    [AddCommGroup H] [Module 𝔽 H] [AddCommGroup HMod] [Module 𝔽 HMod]
    (embed : H →ₗ[𝔽] HMod) (project : HMod →ₗ[𝔽] H)
    (hsec : ∀ x : H, project (embed x) = x) :
    embedDiffuseProject embed LinearMap.id project = LinearMap.id := by
  ext x
  exact hsec x

/-- Reduced-column sheaf Laplacian block `[Δ_{ℋ^k}^i]_{A', B'} = v_A^i (v_B^i)ᵀ` for a pair of
persistent cocycles `(γ_A^i, γ_B^i)` active on `[s^i, t^i)` (Appendix C.2, line 95). -/
@[expose]
def reducedColumnLaplacianBlock {nA nB : ℕ} {𝔽 : Type v} [Field 𝔽]
    (vA : Fin nA → 𝔽) (vB : Fin nB → 𝔽) : Matrix (Fin nA) (Fin nB) 𝔽 :=
  Matrix.of fun a b => vA a * vB b

@[simp]
theorem reducedColumnLaplacianBlock_apply {nA nB : ℕ} {𝔽 : Type v} [Field 𝔽]
    (vA : Fin nA → 𝔽) (vB : Fin nB → 𝔽) (a : Fin nA) (b : Fin nB) :
    reducedColumnLaplacianBlock vA vB a b = vA a * vB b :=
  rfl

/-- Active time-slice sheaf Laplacian
`[Δ_{ℋ^k}^t]_{A', B'} = ∑_{i : t ∈ [s^i, t^i)} v_A^i|_t (v_B^i|_t)ᵀ` (Appendix C.2, line 105). -/
@[expose]
noncomputable def timeSliceSheafLaplacian {m nA nB : ℕ} {𝔽 : Type v} [Field 𝔽]
    (s d : Fin m → ℝ) (vA : Fin m → ℝ → Fin nA → 𝔽) (vB : Fin m → ℝ → Fin nB → 𝔽)
    (t : ℝ) : Matrix (Fin nA) (Fin nB) 𝔽 :=
  ∑ i : Fin m, by
    classical
    exact if s i ≤ t ∧ t < d i then reducedColumnLaplacianBlock (vA i t) (vB i t) else 0

@[simp]
theorem timeSliceSheafLaplacian_apply {m nA nB : ℕ} {𝔽 : Type v} [Field 𝔽]
    (s d : Fin m → ℝ) (vA : Fin m → ℝ → Fin nA → 𝔽) (vB : Fin m → ℝ → Fin nB → 𝔽)
    (t : ℝ) (a : Fin nA) (b : Fin nB) :
    timeSliceSheafLaplacian s d vA vB t a b =
      ∑ i : Fin m, by
        classical
        exact if s i ≤ t ∧ t < d i then vA i t a * vB i t b else 0 := by
  simp only [timeSliceSheafLaplacian, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  classical
  split_ifs
  · rfl
  · rfl

/-- Lifespan-weighted persistent sheaf Laplacian block (Appendix C.2, line 109), weighting
entry `(a, b)` of `[Δ_{ℋ^k}^i]_{A', B'}` by the overlap lifespan
`max 0 (min t_i (min t_a t_b) - max s_i (max s_a s_b))` divided by `t_a - s_a`. -/
@[expose]
noncomputable def lifespanWeightedLaplacian {nA nB : ℕ}
    (s_i t_i : ℝ) (sA tA : Fin nA → ℝ) (sB tB : Fin nB → ℝ)
    (vA : Fin nA → ℝ) (vB : Fin nB → ℝ) : Matrix (Fin nA) (Fin nB) ℝ :=
  Matrix.of fun a b =>
    let overlap := max 0 (min t_i (min (tA a) (tB b)) - max s_i (max (sA a) (sB b)))
    (overlap / (tA a - sA a)) * (vA a * vB b)

@[simp]
theorem lifespanWeightedLaplacian_apply {nA nB : ℕ}
    (s_i t_i : ℝ) (sA tA : Fin nA → ℝ) (sB tB : Fin nB → ℝ)
    (vA : Fin nA → ℝ) (vB : Fin nB → ℝ) (a : Fin nA) (b : Fin nB) :
    lifespanWeightedLaplacian s_i t_i sA tA sB tB vA vB a b =
      (max 0 (min t_i (min (tA a) (tB b)) - max s_i (max (sA a) (sB b))) / (tA a - sA a)) *
        (vA a * vB b) :=
  rfl

/-- Active components `v|_t` of a persistent cycle vector `v : Fin n → 𝔽` at filtration parameter
`t : ℝ` for cycle lifespans `[s c, d c)` (Appendix C.2, line 103). -/
noncomputable def activeCycleVec {n : ℕ} {𝔽 : Type v} [Field 𝔽]
    (s d : Fin n → ℝ) (v : Fin n → 𝔽) (t : ℝ) (c : Fin n) : 𝔽 :=
  (Set.Ico (s c) (d c)).indicator (fun _ => v c) t

@[simp]
theorem activeCycleVec_apply {n : ℕ} {𝔽 : Type v} [Field 𝔽]
    (s d : Fin n → ℝ) (v : Fin n → 𝔽) (t : ℝ) (c : Fin n) :
    activeCycleVec s d v t c = (Set.Ico (s c) (d c)).indicator (fun _ => v c) t := by
  rfl

/-- Submodule of coordinatewise Lebesgue-integrable time-indexed signals on a pair of persistent
local homology stalks `(Fin nA → ℝ) × (Fin nB → ℝ)` (Section 3, line 118). -/
noncomputable def timeSliceSignalSubmodule (nA nB : ℕ) :
    Submodule ℝ (ℝ → (Fin nA → ℝ) × (Fin nB → ℝ)) where
  carrier := { f |
    (∀ a : Fin nA, MeasureTheory.Integrable (fun t => (f t).1 a) MeasureTheory.volume) ∧
    (∀ b : Fin nB, MeasureTheory.Integrable (fun t => (f t).2 b) MeasureTheory.volume) }
  zero_mem' := ⟨fun _ => MeasureTheory.integrable_zero _ _ _,
    fun _ => MeasureTheory.integrable_zero _ _ _⟩
  add_mem' hf hg := ⟨fun a => (hf.1 a).add (hg.1 a), fun b => (hf.2 b).add (hg.2 b)⟩
  smul_mem' c _ hf := ⟨fun a => (hf.1 a).const_mul c, fun b => (hf.2 b).const_mul c⟩

/-- Carrier of integrable time-indexed signals on a pair of persistent local homology spaces
(Section 3, line 118). -/
abbrev TimeSliceSignal (nA nB : ℕ) : Type :=
  ↥(timeSliceSignalSubmodule nA nB)

private theorem integrable_ico_const (u w c : ℝ) :
    MeasureTheory.Integrable ((Set.Ico u w).indicator fun _ : ℝ => c) MeasureTheory.volume :=
  (MeasureTheory.integrable_indicator_iff measurableSet_Ico).mpr
    (MeasureTheory.integrableOn_const (hs := measure_Ico_lt_top.ne))

private theorem integrable_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) MeasureTheory.volume) :
    MeasureTheory.Integrable (fun t => ∑ i ∈ s, f i t) MeasureTheory.volume := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact MeasureTheory.integrable_zero _ _ _
  | insert i s his ih =>
    have hfun : (fun t => ∑ j ∈ insert i s, f j t) =
        (f i + fun t => ∑ j ∈ s, f j t) := by
      ext t
      exact Finset.sum_insert his
    rw [hfun]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private theorem setIntegral_finset_sum_real {ι : Type*} (s : Finset ι) (I : Set ℝ)
    (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) MeasureTheory.volume) :
    (∫ t in I, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in I, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    have hfun : (fun t => ∑ j ∈ insert i s, f j t) =
        fun t => f i t + ∑ j ∈ s, f j t := by
      ext t
      exact Finset.sum_insert his
    have hi_int : MeasureTheory.IntegrableOn (f i) I MeasureTheory.volume :=
      (hf i (Finset.mem_insert_self i s)).integrableOn
    have hs_int : MeasureTheory.IntegrableOn (fun t => ∑ j ∈ s, f j t) I
        MeasureTheory.volume :=
      (integrable_finset_sum_real s f fun j hj =>
        hf j (Finset.mem_insert_of_mem hj)).integrableOn
    rw [hfun, MeasureTheory.integral_add hi_int hs_int,
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj), Finset.sum_insert his]

private theorem active_entry_mul_eq_indicator
    (s_i d_i s_a t_a s_b t_b v_a v_b : ℝ) (g : ℝ → ℝ) :
    (fun t : ℝ =>
      (if s_i ≤ t ∧ t < d_i then
        (Set.Ico s_a t_a).indicator (fun _ => v_a) t *
          (Set.Ico s_b t_b).indicator (fun _ => v_b) t
      else 0) * g t) =
    (Set.Ico (max s_i (max s_a s_b)) (min d_i (min t_a t_b))).indicator
      (fun t => v_a * v_b * g t) := by
  ext t
  classical
  have hiff : (s_i ≤ t ∧ t < d_i) ∧ (s_a ≤ t ∧ t < t_a) ∧ (s_b ≤ t ∧ t < t_b) ↔
      t ∈ Set.Ico (max s_i (max s_a s_b)) (min d_i (min t_a t_b)) := by
    simp only [Set.mem_Ico, max_le_iff, lt_min_iff]
    tauto
  by_cases h : (s_i ≤ t ∧ t < d_i) ∧ (s_a ≤ t ∧ t < t_a) ∧ (s_b ≤ t ∧ t < t_b)
  · have hmem : t ∈ Set.Ico (max s_i (max s_a s_b)) (min d_i (min t_a t_b)) := hiff.mp h
    have ha : t ∈ Set.Ico s_a t_a := h.2.1
    have hb : t ∈ Set.Ico s_b t_b := h.2.2
    rcases h.1 with ⟨hsi, hdi⟩
    simp [hsi, hdi, Set.indicator_of_mem ha, Set.indicator_of_mem hb,
      Set.indicator_of_mem hmem, mul_assoc]
  · have hnmem : t ∉ Set.Ico (max s_i (max s_a s_b)) (min d_i (min t_a t_b)) :=
      fun hm => h (hiff.mpr hm)
    rw [Set.indicator_of_notMem hnmem]
    by_cases hi : s_i ≤ t ∧ t < d_i
    · by_cases ha : t ∈ Set.Ico s_a t_a
      · have hnb : t ∉ Set.Ico s_b t_b := fun hb => h ⟨hi, ha, hb⟩
        rcases hi with ⟨hsi, hdi⟩
        simp [hsi, hdi, Set.indicator_of_notMem hnb]
      · rcases hi with ⟨hsi, hdi⟩
        simp [hsi, hdi, Set.indicator_of_notMem ha]
    · simp [hi]

private theorem integrable_timeSlice_mulVec {m nA nB : ℕ}
    (s d : Fin m → ℝ) (sA tA : Fin nA → ℝ) (sB tB : Fin nB → ℝ)
    (vA : Fin m → Fin nA → ℝ) (vB : Fin m → Fin nB → ℝ)
    {g : ℝ → Fin nB → ℝ}
    (hg : ∀ b : Fin nB, MeasureTheory.Integrable (fun t => g t b) MeasureTheory.volume)
    (a : Fin nA) :
    MeasureTheory.Integrable (fun t =>
      (timeSliceSheafLaplacian s d
        (fun i t' => activeCycleVec sA tA (vA i) t')
        (fun i t' => activeCycleVec sB tB (vB i) t') t).mulVec (g t) a) MeasureTheory.volume := by
  have heq : (fun t =>
      (timeSliceSheafLaplacian s d
        (fun i t' => activeCycleVec sA tA (vA i) t')
        (fun i t' => activeCycleVec sB tB (vB i) t') t).mulVec (g t) a) =
      fun t => ∑ b : Fin nB, ∑ i : Fin m,
        (Set.Ico (max (s i) (max (sA a) (sB b))) (min (d i) (min (tA a) (tB b)))).indicator
          (fun t' => vA i a * vB i b * g t' b) t := by
    ext t
    simp only [Matrix.mulVec, dotProduct, timeSliceSheafLaplacian_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => ?_
    exact congrFun (active_entry_mul_eq_indicator
      (s i) (d i) (sA a) (tA a) (sB b) (tB b) (vA i a) (vB i b) (fun t' => g t' b)) t
  rw [heq]
  refine integrable_finset_sum_real Finset.univ _ fun b _ => ?_
  refine integrable_finset_sum_real Finset.univ _ fun i _ => ?_
  exact ((hg b).const_mul (vA i a * vB i b)).indicator measurableSet_Ico

/-- Lifespan embedding `E : (Fin nA → ℝ) × (Fin nB → ℝ) →ₗ[ℝ] TimeSliceSignal nA nB` mapping
each persistent cycle coordinate to its constant signal over its active lifespan `[s, d)`
(Section 3, line 118, and Appendix C.2, lines 103–109). -/
noncomputable def lifespanEmbed {nA nB : ℕ}
    (sA tA : Fin nA → ℝ) (sB tB : Fin nB → ℝ) :
    ((Fin nA → ℝ) × (Fin nB → ℝ)) →ₗ[ℝ] TimeSliceSignal nA nB where
  toFun x := ⟨fun t => (activeCycleVec sA tA x.1 t, activeCycleVec sB tB x.2 t),
    ⟨fun a => integrable_ico_const (sA a) (tA a) (x.1 a),
     fun b => integrable_ico_const (sB b) (tB b) (x.2 b)⟩⟩
  map_add' x y := by
    ext t a
    · classical
      simp only [Submodule.coe_add, Pi.add_apply, Prod.fst_add, activeCycleVec_apply,
        Set.indicator_apply]
      split_ifs
      · rfl
      · simp
    · classical
      simp only [Submodule.coe_add, Pi.add_apply, Prod.snd_add, activeCycleVec_apply,
        Set.indicator_apply]
      split_ifs
      · rfl
      · simp
  map_smul' c x := by
    ext t a
    · classical
      simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, Prod.smul_fst, activeCycleVec_apply,
        RingHom.id_apply, smul_eq_mul, Set.indicator_apply]
      split_ifs
      · rfl
      · simp
    · classical
      simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, Prod.smul_snd, activeCycleVec_apply,
        RingHom.id_apply, smul_eq_mul, Set.indicator_apply]
      split_ifs
      · rfl
      · simp

@[simp]
theorem lifespanEmbed_apply {nA nB : ℕ}
    (sA tA : Fin nA → ℝ) (sB tB : Fin nB → ℝ)
    (x : (Fin nA → ℝ) × (Fin nB → ℝ)) (t : ℝ) :
    (lifespanEmbed sA tA sB tB x).1 t =
      (activeCycleVec sA tA x.1 t, activeCycleVec sB tB x.2 t) := by
  rfl

/-- Active time-slice sheaf Laplacian diffusion operator `Δ_{ℋ^•}` acting levelwise across `t : ℝ`
via `timeSliceSheafLaplacian` on `TimeSliceSignal nA nB` (Section 3, line 118, and Appendix C.2,
line 105). -/
noncomputable def timeSliceDiffuseOp {m nA nB : ℕ}
    (s d : Fin m → ℝ) (sA tA : Fin nA → ℝ) (sB tB : Fin nB → ℝ)
    (vA : Fin m → Fin nA → ℝ) (vB : Fin m → Fin nB → ℝ) :
    TimeSliceSignal nA nB →ₗ[ℝ] TimeSliceSignal nA nB where
  toFun f :=
    ⟨fun t =>
      let L := timeSliceSheafLaplacian s d
        (fun i t' => activeCycleVec sA tA (vA i) t')
        (fun i t' => activeCycleVec sB tB (vB i) t') t
      (L.mulVec (f.1 t).2, L.transpose.mulVec (f.1 t).1),
     ⟨fun a => integrable_timeSlice_mulVec s d sA tA sB tB vA vB f.2.2 a,
      fun b => by
        have htr : (fun t =>
            (timeSliceSheafLaplacian s d
              (fun i t' => activeCycleVec sA tA (vA i) t')
              (fun i t' => activeCycleVec sB tB (vB i) t') t).transpose.mulVec (f.1 t).1 b) =
            fun t =>
              (timeSliceSheafLaplacian s d
                (fun i t' => activeCycleVec sB tB (vB i) t')
                (fun i t' => activeCycleVec sA tA (vA i) t') t).mulVec (f.1 t).1 b := by
          ext t
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply,
            timeSliceSheafLaplacian_apply]
          refine Finset.sum_congr rfl fun a _ => ?_
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          classical
          split_ifs
          · exact mul_comm _ _
          · rfl
        rw [htr]
        exact integrable_timeSlice_mulVec s d sB tB sA tA vB vA f.2.1 b⟩⟩
  map_add' f g := by
    ext t a
    · exact congrFun (Matrix.mulVec_add _ (f.1 t).2 (g.1 t).2) a
    · exact congrFun (Matrix.mulVec_add _ (f.1 t).1 (g.1 t).1) a
  map_smul' c f := by
    ext t a
    · exact congrFun (Matrix.mulVec_smul _ c (f.1 t).2) a
    · exact congrFun (Matrix.mulVec_smul _ c (f.1 t).1) a

@[simp]
theorem timeSliceDiffuseOp_apply {m nA nB : ℕ}
    (s d : Fin m → ℝ) (sA tA : Fin nA → ℝ) (sB tB : Fin nB → ℝ)
    (vA : Fin m → Fin nA → ℝ) (vB : Fin m → Fin nB → ℝ)
    (f : TimeSliceSignal nA nB) (t : ℝ) :
    (timeSliceDiffuseOp s d sA tA sB tB vA vB f).1 t =
      let L := timeSliceSheafLaplacian s d
        (fun i t' => activeCycleVec sA tA (vA i) t')
        (fun i t' => activeCycleVec sB tB (vB i) t') t
      (L.mulVec (f.1 t).2, L.transpose.mulVec (f.1 t).1) := by
  rfl

/-- Lifespan-averaging projection `P : TimeSliceSignal nA nB →ₗ[ℝ] (Fin nA → ℝ) × (Fin nB → ℝ)`
averaging each persistent cycle coordinate over its active interval `[s, d)` (Section 3, line 118,
and Appendix C.2, line 109). -/
noncomputable def lifespanProject {nA nB : ℕ}
    (sA tA : Fin nA → ℝ) (sB tB : Fin nB → ℝ) :
    TimeSliceSignal nA nB →ₗ[ℝ] ((Fin nA → ℝ) × (Fin nB → ℝ)) where
  toFun f :=
    (fun a => (∫ t in Set.Ico (sA a) (tA a), (f.1 t).1 a) / (tA a - sA a),
     fun b => (∫ t in Set.Ico (sB b) (tB b), (f.1 t).2 b) / (tB b - sB b))
  map_add' f g := by
    ext a
    · dsimp only [Prod.fst_add, Pi.add_apply, Submodule.coe_add]
      rw [MeasureTheory.integral_add (f.2.1 a).integrableOn (g.2.1 a).integrableOn, add_div]
    · dsimp only [Prod.snd_add, Pi.add_apply, Submodule.coe_add]
      rw [MeasureTheory.integral_add (f.2.2 a).integrableOn (g.2.2 a).integrableOn, add_div]
  map_smul' c f := by
    ext a
    · dsimp only [Prod.smul_fst, Pi.smul_apply, Submodule.coe_smul_of_tower, RingHom.id_apply,
        smul_eq_mul]
      rw [MeasureTheory.integral_const_mul, mul_div_assoc]
    · dsimp only [Prod.smul_snd, Pi.smul_apply, Submodule.coe_smul_of_tower, RingHom.id_apply,
        smul_eq_mul]
      rw [MeasureTheory.integral_const_mul, mul_div_assoc]

@[simp]
theorem lifespanProject_apply {nA nB : ℕ}
    (sA tA : Fin nA → ℝ) (sB tB : Fin nB → ℝ) (f : TimeSliceSignal nA nB) :
    lifespanProject sA tA sB tB f =
      (fun a => (∫ t in Set.Ico (sA a) (tA a), (f.1 t).1 a) / (tA a - sA a),
       fun b => (∫ t in Set.Ico (sB b) (tB b), (f.1 t).2 b) / (tB b - sB b)) := by
  rfl

private theorem mulVec_lifespanWeighted_sum_eq {m nA nB : ℕ}
    (s d : Fin m → ℝ) (sA tA : Fin nA → ℝ) (sB tB : Fin nB → ℝ)
    (vA : Fin m → Fin nA → ℝ) (vB : Fin m → Fin nB → ℝ)
    (xB : Fin nB → ℝ) (a : Fin nA) :
    (∫ t in Set.Ico (sA a) (tA a),
      (timeSliceSheafLaplacian s d
        (fun i t' => activeCycleVec sA tA (vA i) t')
        (fun i t' => activeCycleVec sB tB (vB i) t') t).mulVec
        (activeCycleVec sB tB xB t) a) / (tA a - sA a) =
    ((∑ i : Fin m, lifespanWeightedLaplacian (s i) (d i) sA tA sB tB (vA i) (vB i)).mulVec xB) a :=
  by
  have hfun : (fun t : ℝ =>
      (timeSliceSheafLaplacian s d
        (fun i t' => activeCycleVec sA tA (vA i) t')
        (fun i t' => activeCycleVec sB tB (vB i) t') t).mulVec
        (activeCycleVec sB tB xB t) a) =
      fun t : ℝ => ∑ b : Fin nB, ∑ i : Fin m,
        (Set.Ico (max (s i) (max (sA a) (sB b))) (min (d i) (min (tA a) (tB b)))).indicator
          (fun _ => vA i a * vB i b * xB b) t := by
    ext t
    simp only [Matrix.mulVec, dotProduct, timeSliceSheafLaplacian_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => ?_
    have hstep := congrFun (active_entry_mul_eq_indicator
      (s i) (d i) (sA a) (tA a) (sB b) (tB b) (vA i a) (vB i b)
      (fun t' => activeCycleVec sB tB xB t' b)) t
    rw [activeCycleVec_apply sA tA (vA i) t a, activeCycleVec_apply sB tB (vB i) t b, hstep]
    by_cases hm : t ∈ Set.Ico (max (s i) (max (sA a) (sB b))) (min (d i) (min (tA a) (tB b)))
    · have hb : t ∈ Set.Ico (sB b) (tB b) := by
        simp only [Set.mem_Ico, max_le_iff, lt_min_iff] at hm ⊢
        exact ⟨hm.1.2.2, hm.2.2.2⟩
      rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm, activeCycleVec_apply,
        Set.indicator_of_mem hb]
    · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm]
  rw [hfun, setIntegral_finset_sum_real]
  · simp only [Finset.sum_div, Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul,
      lifespanWeightedLaplacian_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [setIntegral_finset_sum_real, Finset.sum_div]
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hsub : Set.Ico (max (s i) (max (sA a) (sB b))) (min (d i) (min (tA a) (tB b))) ⊆
          Set.Ico (sA a) (tA a) := by
        intro t ht
        simp only [Set.mem_Ico, max_le_iff, lt_min_iff] at ht ⊢
        exact ⟨ht.1.2.1, ht.2.2.1⟩
      rw [MeasureTheory.setIntegral_indicator measurableSet_Ico, Set.inter_eq_right.mpr hsub,
        MeasureTheory.setIntegral_const, Real.volume_real_Ico, smul_eq_mul, max_comm]
      ring
    · intro i _
      exact integrable_ico_const _ _ _
  · intro b _
    exact integrable_finset_sum_real Finset.univ _ fun i _ => integrable_ico_const _ _ _

/-- Bridge theorem connecting `embedDiffuseProject` and `timeSliceSheafLaplacian` to
`lifespanWeightedLaplacian` (Section 3, line 118, and Appendix C.2, lines 105–109): embedding
persistent cycle features over their lifespans, diffusing levelwise via `timeSliceSheafLaplacian`,
and projecting by lifespan-averaging equals multiplication by the sum of `lifespanWeightedLaplacian`
blocks. -/
theorem embedDiffuseProject_timeSliceSheafLaplacian_eq_lifespanWeighted {m nA nB : ℕ}
    (s d : Fin m → ℝ) (sA tA : Fin nA → ℝ) (sB tB : Fin nB → ℝ)
    (vA : Fin m → Fin nA → ℝ) (vB : Fin m → Fin nB → ℝ)
    (x : (Fin nA → ℝ) × (Fin nB → ℝ)) :
    embedDiffuseProject
        (lifespanEmbed sA tA sB tB)
        (timeSliceDiffuseOp s d sA tA sB tB vA vB)
        (lifespanProject sA tA sB tB)
        x =
      ((∑ i : Fin m, lifespanWeightedLaplacian (s i) (d i) sA tA sB tB (vA i) (vB i)).mulVec x.2,
       (∑ i : Fin m, lifespanWeightedLaplacian (s i) (d i) sB tB sA tA (vB i) (vA i)).mulVec x.1) :=
  by
  refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
  · simp only [embedDiffuseProject, LinearMap.coe_comp, Function.comp_apply, lifespanProject_apply,
      timeSliceDiffuseOp_apply, lifespanEmbed_apply]
    exact mulVec_lifespanWeighted_sum_eq s d sA tA sB tB vA vB x.2 a
  · simp only [embedDiffuseProject, LinearMap.coe_comp, Function.comp_apply, lifespanProject_apply,
      timeSliceDiffuseOp_apply, lifespanEmbed_apply]
    have htr : (∫ t in Set.Ico (sB b) (tB b),
        (timeSliceSheafLaplacian s d
          (fun i t' => activeCycleVec sA tA (vA i) t')
          (fun i t' => activeCycleVec sB tB (vB i) t') t).transpose.mulVec
          (activeCycleVec sA tA x.1 t) b) =
        ∫ t in Set.Ico (sB b) (tB b),
          (timeSliceSheafLaplacian s d
            (fun i t' => activeCycleVec sB tB (vB i) t')
            (fun i t' => activeCycleVec sA tA (vA i) t') t).mulVec
            (activeCycleVec sA tA x.1 t) b := by
      congr 1
      ext t
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, timeSliceSheafLaplacian_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      classical
      split_ifs
      · exact mul_comm _ _
      · rfl
    rw [htr]
    exact mulVec_lifespanWeighted_sum_eq s d sB tB sA tA vB vA x.1 b

/-- Single-column specialization (`m = 1`) of
`embedDiffuseProject_timeSliceSheafLaplacian_eq_lifespanWeighted`: `embedDiffuseProject` on a
single active compatibility interval `[s_i, t_i)` evaluates directly to `lifespanWeightedLaplacian`
(Appendix C.2, line 109). -/
theorem embedDiffuseProject_single_timeSlice_eq_lifespanWeighted {nA nB : ℕ}
    (s_i t_i : ℝ) (sA tA : Fin nA → ℝ) (sB tB : Fin nB → ℝ)
    (vA : Fin nA → ℝ) (vB : Fin nB → ℝ) (x : (Fin nA → ℝ) × (Fin nB → ℝ)) :
    embedDiffuseProject
        (lifespanEmbed sA tA sB tB)
        (timeSliceDiffuseOp (fun _ : Fin 1 => s_i) (fun _ : Fin 1 => t_i) sA tA sB tB
          (fun _ => vA) (fun _ => vB))
        (lifespanProject sA tA sB tB)
        x =
      ((lifespanWeightedLaplacian s_i t_i sA tA sB tB vA vB).mulVec x.2,
       (lifespanWeightedLaplacian s_i t_i sB tB sA tA vB vA).mulVec x.1) := by
  rw [embedDiffuseProject_timeSliceSheafLaplacian_eq_lifespanWeighted, Finset.univ_unique,
    Finset.sum_singleton, Finset.sum_singleton]

/-- If the triple intersection `[s_i, t_i) ∩ [s_a, t_a) ∩ [s_b, t_b)` is empty, the `(a, b)` entry
of the lifespan-weighted Laplacian vanishes (Appendix C.2, line 109). -/
theorem lifespanWeightedLaplacian_eq_zero_of_disjoint {nA nB : ℕ}
    (s_i t_i : ℝ) (sA tA : Fin nA → ℝ) (sB tB : Fin nB → ℝ)
    (vA : Fin nA → ℝ) (vB : Fin nB → ℝ) (a : Fin nA) (b : Fin nB)
    (hdisj : min t_i (min (tA a) (tB b)) ≤ max s_i (max (sA a) (sB b))) :
    lifespanWeightedLaplacian s_i t_i sA tA sB tB vA vB a b = 0 := by
  have hsub : min t_i (min (tA a) (tB b)) - max s_i (max (sA a) (sB b)) ≤ 0 :=
    sub_nonpos.mpr hdisj
  simp [lifespanWeightedLaplacian_apply, max_eq_left hsub]

/-- When `[s_a, t_a) = [s_i, t_i)` with `s_i < t_i` and `[s_i, t_i) ⊆ [s_b, t_b)`, the lifespan
weight equals `1` and `lifespanWeightedLaplacian` recovers `reducedColumnLaplacianBlock`
(Appendix C.2, line 109). -/
theorem lifespanWeightedLaplacian_eq_reducedColumn_of_contained {nA nB : ℕ}
    (s_i t_i : ℝ) (sA tA : Fin nA → ℝ) (sB tB : Fin nB → ℝ)
    (vA : Fin nA → ℝ) (vB : Fin nB → ℝ) (a : Fin nA) (b : Fin nB)
    (hlt : s_i < t_i) (hsa : sA a = s_i) (hta : tA a = t_i)
    (hsb : sB b ≤ s_i) (htb : t_i ≤ tB b) :
    lifespanWeightedLaplacian s_i t_i sA tA sB tB vA vB a b =
      reducedColumnLaplacianBlock vA vB a b := by
  have hmin : min t_i (min (tA a) (tB b)) = t_i := by
    rw [hta, min_eq_left htb, min_self]
  have hmax : max s_i (max (sA a) (sB b)) = s_i := by
    rw [hsa, max_eq_left hsb, max_self]
  have hpos : 0 ≤ t_i - s_i := sub_nonneg.mpr (le_of_lt hlt)
  have hne : t_i - s_i ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
  rw [lifespanWeightedLaplacian_apply, hmin, hmax, hta, hsa, max_eq_right hpos, div_self hne,
    one_mul]
  rfl

/-- Sign-equivariant learnable layer `ψ(x) = x ⊙ ρ(|x|)` operating on persistent cycle
coordinates (Section 3, line 125). -/
@[expose]
def signEquivariantLayer {ι : Type*} (ρ : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) (i : ι) : ℝ :=
  x i * ρ (fun j => |x j|) i

/-- Exact sign-equivariance of `ψ(x) = x ⊙ ρ(|x|)` under arbitrary coordinate sign flips
`ε : ι → ℝ` with `|ε j| = 1` for all `j` (Section 3, line 125). -/
theorem signEquivariantLayer_sign_equivariant {ι : Type*} (ρ : (ι → ℝ) → (ι → ℝ))
    (ε : ι → ℝ) (hε : ∀ j : ι, |ε j| = 1) (x : ι → ℝ) :
    signEquivariantLayer ρ (fun j => ε j * x j) =
      fun j => ε j * signEquivariantLayer ρ x j := by
  ext i
  have habs : (fun j => |ε j * x j|) = (fun j => |x j|) := by
    ext j
    rw [abs_mul, hε j, one_mul]
  simp only [signEquivariantLayer, habs]
  ring

/-- Cycle-parameterized linear map on persistent cycle features with matrix entries
`W_{ij} = Ψ(k_i, s_i, t_i, k_j, s_j, t_j)` determined by cycle degree and birth/death times
(Section 3, line 129). -/
@[expose]
def cycleParameterizedLinearMap {nIn nOut : ℕ} {𝔽 : Type v} [Field 𝔽]
    (degIn : Fin nIn → ℕ) (birthIn deathIn : Fin nIn → ℝ)
    (degOut : Fin nOut → ℕ) (birthOut deathOut : Fin nOut → ℝ)
    (Ψ : ℕ → ℝ → ℝ → ℕ → ℝ → ℝ → 𝔽) :
    (Fin nIn → 𝔽) →ₗ[𝔽] (Fin nOut → 𝔽) where
  toFun x i := ∑ j : Fin nIn,
    Ψ (degOut i) (birthOut i) (deathOut i) (degIn j) (birthIn j) (deathIn j) * x j
  map_add' x y := by
    ext i
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    ext i
    simp [Finset.mul_sum, mul_left_comm]

theorem cycleParameterizedLinearMap_apply {nIn nOut : ℕ} {𝔽 : Type v} [Field 𝔽]
    (degIn : Fin nIn → ℕ) (birthIn deathIn : Fin nIn → ℝ)
    (degOut : Fin nOut → ℕ) (birthOut deathOut : Fin nOut → ℝ)
    (Ψ : ℕ → ℝ → ℝ → ℕ → ℝ → ℝ → 𝔽) (x : Fin nIn → 𝔽) (i : Fin nOut) :
    cycleParameterizedLinearMap degIn birthIn deathIn degOut birthOut deathOut Ψ x i =
      ∑ j : Fin nIn,
        Ψ (degOut i) (birthOut i) (deathOut i) (degIn j) (birthIn j) (deathIn j) * x j :=
  rfl

/-- Over `ℝ`, the Hodge Laplacian `Δ_k` is positive semi-definite and its kernel consists of
harmonic `k`-chains `ker ∂_k ∩ ker ∂_{k+1}ᵀ` (Appendix B.1, Footnote 6). -/
theorem ker_hodgeLaplacian_real {V : Type u} [LinearOrder V] (S : AbstractSimplicialComplex V)
    [∀ m, Finite (S.RealizationCell m)] :
    ∀ k : ℕ,
      (k = 0 ∧ LinearMap.ker (hodgeLaplacian S ℝ 0) = LinearMap.ker (boundaryTranspose S ℝ 0)) ∨
      (∃ m, k = m + 1 ∧
        LinearMap.ker (hodgeLaplacian S ℝ (m + 1)) =
          LinearMap.ker (TauCeti.OrderedSimplicialChain.boundary ℝ m) ⊓
            LinearMap.ker (boundaryTranspose S ℝ (m + 1))) := by
  intro k
  cases k with
  | zero =>
    let : Fintype (S.RealizationCell 0) := Fintype.ofFinite _
    let : Fintype (S.RealizationCell 1) := Fintype.ofFinite _
    refine Or.inl ⟨rfl, le_antisymm ?_ ?_⟩
    · intro x hx
      rw [LinearMap.mem_ker] at hx ⊢
      have hquad : ∑ c : S.RealizationCell 0, hodgeLaplacian S ℝ 0 x c * x c = 0 := by
        simp [hx]
      rw [hodgeLaplacian_zero_def, LinearMap.coe_comp, Function.comp_apply,
        sum_boundary_mul_eq_sum_mul_boundaryTranspose] at hquad
      have hsq : ∀ c : S.RealizationCell 1, boundaryTranspose S ℝ 0 x c = 0 := by
        have hnonneg : ∀ c ∈ (Finset.univ : Finset (S.RealizationCell 1)),
            0 ≤ boundaryTranspose S ℝ 0 x c * boundaryTranspose S ℝ 0 x c :=
          fun _ _ => mul_self_nonneg _
        intro c
        have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hquad c (Finset.mem_univ c)
        exact mul_self_eq_zero.mp h0
      ext c
      exact hsq c
    · intro x hx
      rw [LinearMap.mem_ker] at hx ⊢
      simp [hodgeLaplacian_zero_def, hx]
  | succ m =>
    let : Fintype (S.RealizationCell m) := Fintype.ofFinite _
    let : Fintype (S.RealizationCell (m + 1)) := Fintype.ofFinite _
    let : Fintype (S.RealizationCell (m + 2)) := Fintype.ofFinite _
    refine Or.inr ⟨m, rfl, le_antisymm ?_ ?_⟩
    · intro x hx
      rw [LinearMap.mem_ker] at hx
      rw [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker]
      have hquad : ∑ c : S.RealizationCell (m + 1), hodgeLaplacian S ℝ (m + 1) x c * x c = 0 := by
        simp [hx]
      simp only [hodgeLaplacian_succ_def, LinearMap.add_apply, LinearMap.coe_comp,
        Function.comp_apply, Finsupp.add_apply, add_mul, Finset.sum_add_distrib] at hquad
      conv_lhs at hquad =>
        arg 1
        arg 2
        ext c
        rw [mul_comm]
      rw [← sum_boundary_mul_eq_sum_mul_boundaryTranspose (S := S) (𝔽 := ℝ) (k := m)
          (x := x) (y := TauCeti.OrderedSimplicialChain.boundary ℝ m x),
        sum_boundary_mul_eq_sum_mul_boundaryTranspose (S := S) (𝔽 := ℝ) (k := m + 1)
          (x := boundaryTranspose S ℝ (m + 1) x) (y := x)] at hquad
      have h1_nn : 0 ≤ ∑ d : S.RealizationCell m,
          TauCeti.OrderedSimplicialChain.boundary ℝ m x d *
            TauCeti.OrderedSimplicialChain.boundary ℝ m x d :=
        Finset.sum_nonneg fun _ _ => mul_self_nonneg _
      have h2_nn : 0 ≤ ∑ c : S.RealizationCell (m + 2),
          boundaryTranspose S ℝ (m + 1) x c * boundaryTranspose S ℝ (m + 1) x c :=
        Finset.sum_nonneg fun _ _ => mul_self_nonneg _
      have h1_zero : ∑ d : S.RealizationCell m,
          TauCeti.OrderedSimplicialChain.boundary ℝ m x d *
            TauCeti.OrderedSimplicialChain.boundary ℝ m x d = 0 := by linarith
      have h2_zero : ∑ c : S.RealizationCell (m + 2),
          boundaryTranspose S ℝ (m + 1) x c * boundaryTranspose S ℝ (m + 1) x c = 0 := by linarith
      constructor
      · ext d
        have hd := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => mul_self_nonneg _).mp
          h1_zero d (Finset.mem_univ d)
        exact mul_self_eq_zero.mp hd
      · ext c
        have hc := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => mul_self_nonneg _).mp
          h2_zero c (Finset.mem_univ c)
        exact mul_self_eq_zero.mp hc
    · intro x hx
      rw [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker] at hx
      rw [LinearMap.mem_ker]
      simp [hodgeLaplacian_succ_def, hx.1, hx.2]

end ArchitectureOperators

end Papers.arxiv_2311_10156
