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

public import Papers.arxiv_2311_10156.PersistentLocalHomology
public import TauCeti.Algebra.Homology.LinearYoneda

/-!
# Persistent Relative Cohomology and Persistence Ordering Theorems

This module formalizes Appendix C.1–C.3 of Gabriele Cesa and Arash Behboodi, *Algebraic
Topological Networks via the Persistent Local Homology Sheaf* (`arXiv:2311.10156v1`).

We formalize:
* simplicial cochain complexes `C^•(K; 𝔽) = Hom_𝔽(C_•(K; 𝔽), 𝔽)` and relative cochain complexes
  `C^•(K, B; 𝔽) = Hom_𝔽(C_•(K, B; 𝔽), 𝔽)` via `TauCeti.ChainComplex.linearYonedaFunctor`;
* the long exact sequence in relative cohomology (Eq. 10) and the relative Mayer-Vietoris long
  exact sequence in cohomology (Eq. 9), including the coimage-modulo-coboundary criterion for
  compatible local cocycle restrictions;
* single-simplex degree invariance of cohomology (`cohomology_iso_of_subcomplex_eq_in_degrees`,
  used in the proofs of Theorems 1 and 2);
* **Theorem 1** (`restriction_dies_earlier`, Appendix C.3, `thm:restriction_dies_earlier`): if
  `γ = i_t^*(γ̄) ∈ H^k(S_t; 𝔽)` dies at `t + 1` (more generally, fails to lift to `H^k(S_{t'}; 𝔽)`
  for `t ≤ t'`), then `γ̄ ∈ H^k(S_t, A_t; 𝔽)` also fails to lift to `H^k(S_{t'}, A_{t'}; 𝔽)`
  (its death time is at most that of `γ`), together with the triple generalization for
  `B ⊆ A ⊆ S`;
* **Theorem 2** (`restriction_appears_earlier`, Appendix C.3, `thm:restriction_appears_earlier`):
  if `γ₂ = i_{t₂}^*(γ̄₂) ∈ H^k(S_{t₂}; 𝔽)` restricts to a nonzero cocycle `γ₁ = f_S^{t₁, t₂}(γ₂)`
  at an earlier step `t₁ ≤ t₂`, then `γ̄₁ = f_{S, A}^{t₁, t₂}(γ̄₂)` already satisfies
  `i_{t₁}^*(γ̄₁) = γ₁ ≠ 0` and hence `γ̄₁ ≠ 0` (the relative cocycle appears at the same time
  or earlier than `γ₂`), together with the triple generalization for `B ⊆ A ⊆ S`.
-/

public section

open CategoryTheory Opposite

namespace Papers.arxiv_2311_10156

universe u v w

section CochainComplexesAndCohomology

variable {V : Type u} [LinearOrder V]

/-- The simplicial cochain complex `C^•(K; 𝔽) = Hom_𝔽(C_•(K; 𝔽), 𝔽)` of a closed subcomplex
`K ⊆ S` over a field `𝔽` (Appendix C.1). -/
noncomputable abbrev subcomplexCochainComplex (S : AbstractSimplicialComplex V)
    {K : Set (Finset V)} (hK : IsAlexandrovClosed S K) (𝔽 : Type v) [Field 𝔽] :
    CochainComplex (ModuleCat.{max u v} 𝔽) ℕ :=
  (TauCeti.ChainComplex.linearYonedaFunctor 𝔽 (ModuleCat.of 𝔽 (ULift.{u} 𝔽))).obj
    (op (subcomplexChainComplex S hK 𝔽))

/-- The `k`-th simplicial cohomology space `H^k(K; 𝔽)` of a closed subcomplex `K ⊆ S`. -/
noncomputable abbrev SubcomplexCohomology (S : AbstractSimplicialComplex V)
    {K : Set (Finset V)} (hK : IsAlexandrovClosed S K) (𝔽 : Type v) [Field 𝔽] (k : ℕ) :
    ModuleCat.{max u v} 𝔽 :=
  (subcomplexCochainComplex S hK 𝔽).homology k

/-- The relative cochain complex `C^•(K, B; 𝔽) = Hom_𝔽(C_•(K, B; 𝔽), 𝔽)` of a nested pair
of closed subcomplexes `B ⊆ K ⊆ S` (Appendix C.1). -/
noncomputable abbrev pairRelativeCochainComplex (S : AbstractSimplicialComplex V)
    {K B : Set (Finset V)} (hK : IsAlexandrovClosed S K) (hB : IsAlexandrovClosed S B)
    (𝔽 : Type v) [Field 𝔽] :
    CochainComplex (ModuleCat.{max u v} 𝔽) ℕ :=
  (TauCeti.ChainComplex.linearYonedaFunctor 𝔽 (ModuleCat.of 𝔽 (ULift.{u} 𝔽))).obj
    (op (pairRelativeChainComplex S hK hB 𝔽))

/-- The `k`-th relative simplicial cohomology space `H^k(K, B; 𝔽)` of a nested pair of closed
subcomplexes `B ⊆ K ⊆ S` (Appendix C.1–C.3). -/
noncomputable abbrev PairRelativeCohomologySpace (S : AbstractSimplicialComplex V)
    {K B : Set (Finset V)} (hK : IsAlexandrovClosed S K) (hB : IsAlexandrovClosed S B)
    (𝔽 : Type v) [Field 𝔽] (k : ℕ) :
    ModuleCat.{max u v} 𝔽 :=
  (pairRelativeCochainComplex S hK hB 𝔽).homology k

/-- Inclusion chain map `C_•(K₁; 𝔽) ⟶ C_•(K₂; 𝔽)` for closed subcomplexes `K₁ ⊆ K₂`. -/
@[expose]
noncomputable def subcomplexInclChainMap (S : AbstractSimplicialComplex V)
    {K₁ K₂ : Set (Finset V)} (hK₁ : IsAlexandrovClosed S K₁) (hK₂ : IsAlexandrovClosed S K₂)
    (hKK : K₁ ⊆ K₂) (𝔽 : Type v) [Field 𝔽] :
    subcomplexChainComplex S hK₁ 𝔽 ⟶ subcomplexChainComplex S hK₂ 𝔽 :=
  ChainComplex.ofHom
    (fun m => ModuleCat.ofHom (Submodule.inclusion (faceSupportedChains_mono hKK 𝔽 m)))
    fun _ => by
      simp only [subcomplexChainComplex_d]
      rfl

/-- Quotient chain map `C_•(K; 𝔽) ⟶ C_•(K, B; 𝔽)` for nested closed subcomplexes `B ⊆ K`. -/
noncomputable def subcomplexToPairChainMap (S : AbstractSimplicialComplex V)
    {K B : Set (Finset V)} (hK : IsAlexandrovClosed S K) (hB : IsAlexandrovClosed S B)
    (𝔽 : Type v) [Field 𝔽] :
    subcomplexChainComplex S hK 𝔽 ⟶ pairRelativeChainComplex S hK hB 𝔽 :=
  ChainComplex.ofHom
    (fun m => ModuleCat.ofHom
      ((faceSupportedChains S B 𝔽 m).comap (faceSupportedChains S K 𝔽 m).subtype).mkQ)
    fun _ => by
      simp only [subcomplexChainComplex_d, pairRelativeChainComplex_d]
      refine ModuleCat.hom_ext (LinearMap.ext fun _ => ?_)
      rfl

/-- Contravariant restriction map `f_K^{K₁, K₂} : H^k(K₂; 𝔽) ⟶ H^k(K₁; 𝔽)` in cohomology
induced by an inclusion of closed subcomplexes `K₁ ⊆ K₂` (Appendix C.3). -/
@[expose]
noncomputable def subcomplexCohomologyPullback (S : AbstractSimplicialComplex V)
    {K₁ K₂ : Set (Finset V)} (hK₁ : IsAlexandrovClosed S K₁) (hK₂ : IsAlexandrovClosed S K₂)
    (hKK : K₁ ⊆ K₂) (𝔽 : Type v) [Field 𝔽] (k : ℕ) :
    SubcomplexCohomology S hK₂ 𝔽 k ⟶ SubcomplexCohomology S hK₁ 𝔽 k :=
  HomologicalComplex.homologyMap
    ((TauCeti.ChainComplex.linearYonedaFunctor 𝔽 (ModuleCat.of 𝔽 (ULift.{u} 𝔽))).map
      (subcomplexInclChainMap S hK₁ hK₂ hKK 𝔽).op) k

/-- Contravariant restriction map `f_{K, B}^{1, 2} : H^k(K₂, B₂; 𝔽) ⟶ H^k(K₁, B₁; 𝔽)` in
relative cohomology induced by nested inclusions `K₁ ⊆ K₂` and `B₁ ⊆ B₂` (Appendix C.3). -/
@[expose]
noncomputable def pairRelativeCohomologyPullback (S : AbstractSimplicialComplex V)
    {K₁ B₁ K₂ B₂ : Set (Finset V)}
    (hK₁ : IsAlexandrovClosed S K₁) (hB₁ : IsAlexandrovClosed S B₁)
    (hK₂ : IsAlexandrovClosed S K₂) (hB₂ : IsAlexandrovClosed S B₂)
    (hKK : K₁ ⊆ K₂) (hBB : B₁ ⊆ B₂) (𝔽 : Type v) [Field 𝔽] (k : ℕ) :
    PairRelativeCohomologySpace S hK₂ hB₂ 𝔽 k ⟶ PairRelativeCohomologySpace S hK₁ hB₁ 𝔽 k :=
  HomologicalComplex.homologyMap
    ((TauCeti.ChainComplex.linearYonedaFunctor 𝔽 (ModuleCat.of 𝔽 (ULift.{u} 𝔽))).map
      (pairRelativeChainMapOfLE S hK₁ hB₁ hK₂ hB₂ hKK hBB 𝔽).op) k

/-- Canonical comparison map `i^* : H^k(K, B; 𝔽) ⟶ H^k(K; 𝔽)` induced by the quotient chain
projection `C_•(K; 𝔽) ⟶ C_•(K, B; 𝔽)` (Appendix C.3, Eq. 10). -/
@[expose]
noncomputable def pairRelativeToAmbientCohomologyMap (S : AbstractSimplicialComplex V)
    {K B : Set (Finset V)} (hK : IsAlexandrovClosed S K) (hB : IsAlexandrovClosed S B)
    (𝔽 : Type v) [Field 𝔽] (k : ℕ) :
    PairRelativeCohomologySpace S hK hB 𝔽 k ⟶ SubcomplexCohomology S hK 𝔽 k :=
  HomologicalComplex.homologyMap
    ((TauCeti.ChainComplex.linearYonedaFunctor 𝔽 (ModuleCat.of 𝔽 (ULift.{u} 𝔽))).map
      (subcomplexToPairChainMap S hK hB 𝔽).op) k

/-- Canonical relative-to-relative projection map `H^k(K, A; 𝔽) ⟶ H^k(K, B; 𝔽)` for a triple
of closed subcomplexes `B ⊆ A ⊆ K` (Appendix C.3, lines 166 and 224). -/
@[expose]
noncomputable def tripleRelativeCohomologyMap (S : AbstractSimplicialComplex V)
    {K A B : Set (Finset V)}
    (hK : IsAlexandrovClosed S K) (hA : IsAlexandrovClosed S A) (hB : IsAlexandrovClosed S B)
    (hBA : B ⊆ A) (𝔽 : Type v) [Field 𝔽] (k : ℕ) :
    PairRelativeCohomologySpace S hK hA 𝔽 k ⟶ PairRelativeCohomologySpace S hK hB 𝔽 k :=
  pairRelativeCohomologyPullback S hK hB hK hA (Set.Subset.refl K) hBA 𝔽 k

/-- Naturality square of relative cohomology (Appendix C.3, Eq. 10): for nested inclusions
`K₁ ⊆ K₂` and `B₁ ⊆ B₂`, `f_{K, B}^{1, 2} ≫ i₁^* = i₂^* ≫ f_K^{1, 2}`. -/
theorem cohomology_restriction_naturality (S : AbstractSimplicialComplex V)
    {K₁ B₁ K₂ B₂ : Set (Finset V)}
    (hK₁ : IsAlexandrovClosed S K₁) (hB₁ : IsAlexandrovClosed S B₁)
    (hK₂ : IsAlexandrovClosed S K₂) (hB₂ : IsAlexandrovClosed S B₂)
    (hKK : K₁ ⊆ K₂) (hBB : B₁ ⊆ B₂) (𝔽 : Type v) [Field 𝔽] (k : ℕ) :
    pairRelativeCohomologyPullback S hK₁ hB₁ hK₂ hB₂ hKK hBB 𝔽 k ≫
      pairRelativeToAmbientCohomologyMap S hK₁ hB₁ 𝔽 k =
    pairRelativeToAmbientCohomologyMap S hK₂ hB₂ 𝔽 k ≫
      subcomplexCohomologyPullback S hK₁ hK₂ hKK 𝔽 k := by
  have hchain : subcomplexToPairChainMap S hK₁ hB₁ 𝔽 ≫
      pairRelativeChainMapOfLE S hK₁ hB₁ hK₂ hB₂ hKK hBB 𝔽 =
      subcomplexInclChainMap S hK₁ hK₂ hKK 𝔽 ≫ subcomplexToPairChainMap S hK₂ hB₂ 𝔽 := by
    refine HomologicalComplex.hom_ext _ _ fun m => ?_
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f]
    refine ModuleCat.hom_ext (LinearMap.ext fun _ => ?_)
    rfl
  simp only [pairRelativeCohomologyPullback, pairRelativeToAmbientCohomologyMap,
    subcomplexCohomologyPullback, ← HomologicalComplex.homologyMap_comp, ← Functor.map_comp,
    ← op_comp, hchain]

/-- Naturality square for triples `B₁ ⊆ A₁ ⊆ K₁` inside `B₂ ⊆ A₂ ⊆ K₂`
(Appendix C.3, lines 166 and 224). -/
theorem triple_cohomology_restriction_naturality (S : AbstractSimplicialComplex V)
    {K₁ A₁ B₁ K₂ A₂ B₂ : Set (Finset V)}
    (hK₁ : IsAlexandrovClosed S K₁) (hA₁ : IsAlexandrovClosed S A₁) (hB₁ : IsAlexandrovClosed S B₁)
    (hK₂ : IsAlexandrovClosed S K₂) (hA₂ : IsAlexandrovClosed S A₂) (hB₂ : IsAlexandrovClosed S B₂)
    (hBA₁ : B₁ ⊆ A₁) (hBA₂ : B₂ ⊆ A₂)
    (hKK : K₁ ⊆ K₂) (hAA : A₁ ⊆ A₂) (hBB : B₁ ⊆ B₂) (𝔽 : Type v) [Field 𝔽] (k : ℕ) :
    pairRelativeCohomologyPullback S hK₁ hA₁ hK₂ hA₂ hKK hAA 𝔽 k ≫
      tripleRelativeCohomologyMap S hK₁ hA₁ hB₁ hBA₁ 𝔽 k =
    tripleRelativeCohomologyMap S hK₂ hA₂ hB₂ hBA₂ 𝔽 k ≫
      pairRelativeCohomologyPullback S hK₁ hB₁ hK₂ hB₂ hKK hBB 𝔽 k := by
  have hchain : pairRelativeChainMapOfLE S hK₁ hB₁ hK₁ hA₁ (Set.Subset.refl K₁) hBA₁ 𝔽 ≫
      pairRelativeChainMapOfLE S hK₁ hA₁ hK₂ hA₂ hKK hAA 𝔽 =
      pairRelativeChainMapOfLE S hK₁ hB₁ hK₂ hB₂ hKK hBB 𝔽 ≫
        pairRelativeChainMapOfLE S hK₂ hB₂ hK₂ hA₂ (Set.Subset.refl K₂) hBA₂ 𝔽 := by
    refine HomologicalComplex.hom_ext _ _ fun m => ?_
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f]
    refine ModuleCat.hom_ext (LinearMap.ext fun q => ?_)
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
    rfl
  simp only [tripleRelativeCohomologyMap, pairRelativeCohomologyPullback,
    ← HomologicalComplex.homologyMap_comp, ← Functor.map_comp, ← op_comp, hchain]

private lemma isIso_shortComplex_homologyMap_of_isIso
    {C : Type*} [Category C] [Limits.HasZeroMorphisms C]
    {S₁ S₂ : ShortComplex C} [S₁.HasHomology] [S₂.HasHomology]
    (ψ : S₁ ⟶ S₂) [IsIso ψ.τ₁] [IsIso ψ.τ₂] [IsIso ψ.τ₃] :
    IsIso (ShortComplex.homologyMap ψ) := by
  let e : S₁ ≅ S₂ :=
    ShortComplex.isoMk (asIso ψ.τ₁) (asIso ψ.τ₂) (asIso ψ.τ₃) ψ.comm₁₂ ψ.comm₂₃
  have he : e.hom = ψ := rfl
  rw [← he]
  infer_instance

private lemma isIso_subcomplexInclCochain_f (S : AbstractSimplicialComplex V)
    {K₁ K₂ : Set (Finset V)} (hK₁ : IsAlexandrovClosed S K₁) (hK₂ : IsAlexandrovClosed S K₂)
    (hKK : K₁ ⊆ K₂) (𝔽 : Type v) [Field 𝔽] (m : ℕ)
    (hbij : Function.Bijective (Submodule.inclusion (faceSupportedChains_mono (S := S) hKK 𝔽 m))) :
    IsIso (((TauCeti.ChainComplex.linearYonedaFunctor 𝔽 (ModuleCat.of 𝔽 (ULift.{u} 𝔽))).map
      (subcomplexInclChainMap S hK₁ hK₂ hKK 𝔽).op).f m) := by
  let e : faceSupportedChains S K₁ 𝔽 m ≃ₗ[𝔽] faceSupportedChains S K₂ 𝔽 m :=
    LinearEquiv.ofBijective _ hbij
  let incl_m : (subcomplexChainComplex S hK₁ 𝔽).X m ⟶ (subcomplexChainComplex S hK₂ 𝔽).X m :=
    ModuleCat.ofHom (Submodule.inclusion (faceSupportedChains_mono (S := S) hKK 𝔽 m))
  let inv_m : (subcomplexChainComplex S hK₂ 𝔽).X m ⟶ (subcomplexChainComplex S hK₁ 𝔽).X m :=
    ModuleCat.ofHom e.symm.toLinearMap
  have h1 : incl_m ≫ inv_m = 𝟙 _ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    exact e.symm_apply_apply x
  have h2 : inv_m ≫ incl_m = 𝟙 _ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    exact e.apply_symm_apply x
  let iso_m : (subcomplexChainComplex S hK₁ 𝔽).X m ≅ (subcomplexChainComplex S hK₂ 𝔽).X m :=
    { hom := incl_m, inv := inv_m, hom_inv_id := h1, inv_hom_id := h2 }
  have hmap : ((TauCeti.ChainComplex.linearYonedaFunctor 𝔽 (ModuleCat.of 𝔽 (ULift.{u} 𝔽))).map
      (subcomplexInclChainMap S hK₁ hK₂ hKK 𝔽).op).f m =
      ((CategoryTheory.linearYoneda 𝔽 (ModuleCat.{max u v} 𝔽)).obj
        (ModuleCat.of 𝔽 (ULift.{u} 𝔽))).map iso_m.op.hom := rfl
  rw [hmap]
  exact Functor.map_isIso _ iso_m.op.hom

/-- Single-simplex degree invariance of cohomology (Appendix C.3, lines 153 and 208–209):
if `K₁ ⊆ K₂` are closed subcomplexes of `S` having the exact same faces in degrees
`d - 1`, `d`, and `d + 1` (for instance, when `K₂ = K₁ ∪ {σ}` and `dim σ ∉ {d - 1, d, d + 1}`),
then `H^d(K₂; 𝔽) ≅ H^d(K₁; 𝔽)`. -/
theorem isIso_subcomplexCohomologyPullback_of_eq_faces (S : AbstractSimplicialComplex V)
    {K₁ K₂ : Set (Finset V)} (hK₁ : IsAlexandrovClosed S K₁) (hK₂ : IsAlexandrovClosed S K₂)
    (hKK : K₁ ⊆ K₂) (𝔽 : Type v) [Field 𝔽] (d : ℕ)
    (heq : ∀ m : ℕ, (m = d - 1 ∨ m = d ∨ m = d + 1) →
      {c : S.RealizationCell m | c.1.1 ∈ K₁} = {c : S.RealizationCell m | c.1.1 ∈ K₂}) :
    IsIso (subcomplexCohomologyPullback S hK₁ hK₂ hKK 𝔽 d) := by
  have hchain : ∀ m : ℕ, (m = d - 1 ∨ m = d ∨ m = d + 1) →
      Function.Bijective (Submodule.inclusion (faceSupportedChains_mono (S := S) hKK 𝔽 m)) := by
    intro m hm
    refine ⟨Submodule.inclusion_injective _, ?_⟩
    intro ⟨x, hx₂⟩
    have hx₁ : x ∈ faceSupportedChains S K₁ 𝔽 m := by
      rw [mem_faceSupportedChains_iff] at hx₂ ⊢
      intro c hc
      have hc₂ : c ∈ {c : S.RealizationCell m | c.1.1 ∈ K₂} := hx₂ c hc
      rw [← heq m hm] at hc₂
      exact hc₂
    exact ⟨⟨x, hx₁⟩, rfl⟩
  cases d with
  | zero =>
    have h0 := isIso_subcomplexInclCochain_f S hK₁ hK₂ hKK 𝔽 0 (hchain 0 (Or.inl rfl))
    have h1 := isIso_subcomplexInclCochain_f S hK₁ hK₂ hKK 𝔽 1 (hchain 1 (Or.inr (Or.inr rfl)))
    have hτ₁ : IsIso ((HomologicalComplex.shortComplexFunctor (ModuleCat.{max u v} 𝔽)
        (ComplexShape.up ℕ) 0).map
        ((TauCeti.ChainComplex.linearYonedaFunctor 𝔽 (ModuleCat.of 𝔽 (ULift.{u} 𝔽))).map
          (subcomplexInclChainMap S hK₁ hK₂ hKK 𝔽).op)).τ₁ := by
      dsimp only [HomologicalComplex.shortComplexFunctor, HomologicalComplex.shortComplexFunctor']
      rw [ComplexShape.prev_eq_self' (ComplexShape.up ℕ) 0 (by simp)]
      exact h0
    have hτ₂ : IsIso ((HomologicalComplex.shortComplexFunctor (ModuleCat.{max u v} 𝔽)
        (ComplexShape.up ℕ) 0).map
        ((TauCeti.ChainComplex.linearYonedaFunctor 𝔽 (ModuleCat.of 𝔽 (ULift.{u} 𝔽))).map
          (subcomplexInclChainMap S hK₁ hK₂ hKK 𝔽).op)).τ₂ := h0
    have hτ₃ : IsIso ((HomologicalComplex.shortComplexFunctor (ModuleCat.{max u v} 𝔽)
        (ComplexShape.up ℕ) 0).map
        ((TauCeti.ChainComplex.linearYonedaFunctor 𝔽 (ModuleCat.of 𝔽 (ULift.{u} 𝔽))).map
          (subcomplexInclChainMap S hK₁ hK₂ hKK 𝔽).op)).τ₃ := by
      dsimp only [HomologicalComplex.shortComplexFunctor, HomologicalComplex.shortComplexFunctor']
      rw [ComplexShape.next_eq' (ComplexShape.up ℕ) (by simp : (ComplexShape.up ℕ).Rel 0 1)]
      exact h1
    exact isIso_shortComplex_homologyMap_of_isIso _
  | succ n =>
    have hn := isIso_subcomplexInclCochain_f S hK₁ hK₂ hKK 𝔽 n (hchain n (Or.inl rfl))
    have hn1 := isIso_subcomplexInclCochain_f S hK₁ hK₂ hKK 𝔽 (n + 1)
      (hchain (n + 1) (Or.inr (Or.inl rfl)))
    have hn2 := isIso_subcomplexInclCochain_f S hK₁ hK₂ hKK 𝔽 (n + 2)
      (hchain (n + 2) (Or.inr (Or.inr rfl)))
    have hτ₁ : IsIso ((HomologicalComplex.shortComplexFunctor (ModuleCat.{max u v} 𝔽)
        (ComplexShape.up ℕ) (n + 1)).map
        ((TauCeti.ChainComplex.linearYonedaFunctor 𝔽 (ModuleCat.of 𝔽 (ULift.{u} 𝔽))).map
          (subcomplexInclChainMap S hK₁ hK₂ hKK 𝔽).op)).τ₁ := by
      dsimp only [HomologicalComplex.shortComplexFunctor, HomologicalComplex.shortComplexFunctor']
      rw [ComplexShape.prev_eq' (ComplexShape.up ℕ) (by simp : (ComplexShape.up ℕ).Rel n (n + 1))]
      exact hn
    have hτ₂ : IsIso ((HomologicalComplex.shortComplexFunctor (ModuleCat.{max u v} 𝔽)
        (ComplexShape.up ℕ) (n + 1)).map
        ((TauCeti.ChainComplex.linearYonedaFunctor 𝔽 (ModuleCat.of 𝔽 (ULift.{u} 𝔽))).map
          (subcomplexInclChainMap S hK₁ hK₂ hKK 𝔽).op)).τ₂ := hn1
    have hτ₃ : IsIso ((HomologicalComplex.shortComplexFunctor (ModuleCat.{max u v} 𝔽)
        (ComplexShape.up ℕ) (n + 1)).map
        ((TauCeti.ChainComplex.linearYonedaFunctor 𝔽 (ModuleCat.of 𝔽 (ULift.{u} 𝔽))).map
          (subcomplexInclChainMap S hK₁ hK₂ hKK 𝔽).op)).τ₃ := by
      dsimp only [HomologicalComplex.shortComplexFunctor, HomologicalComplex.shortComplexFunctor']
      rw [ComplexShape.next_eq' (ComplexShape.up ℕ)
        (by simp : (ComplexShape.up ℕ).Rel (n + 1) (n + 2))]
      exact hn2
    exact isIso_shortComplex_homologyMap_of_isIso _

private lemma isSplitMono_of_mono_moduleCat {𝔽 : Type v} [Field 𝔽]
    {X Y : ModuleCat.{max u v} 𝔽} (f : X ⟶ Y) [Mono f] : IsSplitMono f := by
  have hinj : Function.Injective f.hom := (ModuleCat.mono_iff_injective f).mp inferInstance
  obtain ⟨W, hcompl⟩ := Submodule.exists_isCompl (LinearMap.range f.hom)
  let r : Y →ₗ[𝔽] X :=
    (LinearEquiv.ofInjective f.hom hinj).symm.toLinearMap.comp
      (Submodule.projectionOnto (LinearMap.range f.hom) W hcompl)
  refine IsSplitMono.mk' { retraction := ModuleCat.ofHom r, id := ?_ }
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.coe_comp, Function.comp_apply,
    ModuleCat.hom_id, LinearMap.id_apply, r]
  have hmem : f.hom x ∈ LinearMap.range f.hom := ⟨x, rfl⟩
  have hproj :
      (Submodule.projectionOnto (LinearMap.range f.hom) W hcompl) (f.hom x) = ⟨f.hom x, hmem⟩ :=
    Submodule.projectionOnto_apply_left hcompl ⟨f.hom x, hmem⟩
  rw [hproj]
  exact (LinearEquiv.ofInjective f.hom hinj).symm_apply_apply x

/-- Short exact sequence of chain complexes `0 → C_•(B; 𝔽) → C_•(K; 𝔽) → C_•(K, B; 𝔽) → 0`
for a nested pair of closed subcomplexes `B ⊆ K ⊆ S`. -/
noncomputable def pairSubcomplexChainShortComplex (S : AbstractSimplicialComplex V)
    {K B : Set (Finset V)} (hK : IsAlexandrovClosed S K) (hB : IsAlexandrovClosed S B)
    (hBK : B ⊆ K) (𝔽 : Type v) [Field 𝔽] :
    ShortComplex (ChainComplex (ModuleCat.{max u v} 𝔽) ℕ) :=
  ShortComplex.mk
    (subcomplexInclChainMap S hB hK hBK 𝔽)
    (subcomplexToPairChainMap S hK hB 𝔽)
    (by
      refine HomologicalComplex.hom_ext _ _ fun m => ?_
      rw [HomologicalComplex.comp_f, HomologicalComplex.zero_f]
      refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
      change (Submodule.Quotient.mk ⟨x.1, faceSupportedChains_mono hBK 𝔽 m x.2⟩ :
        PairRelativeChain S K B 𝔽 m) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact x.2)

theorem pairSubcomplexChain_shortExact (S : AbstractSimplicialComplex V)
    {K B : Set (Finset V)} (hK : IsAlexandrovClosed S K) (hB : IsAlexandrovClosed S B)
    (hBK : B ⊆ K) (𝔽 : Type v) [Field 𝔽] :
    (pairSubcomplexChainShortComplex S hK hB hBK 𝔽).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun m => ?_
  refine moduleCat_shortExact_of_inj_surj_exact ?_ ?_ ?_
  · intro x₁ x₂ h
    dsimp [pairSubcomplexChainShortComplex, subcomplexInclChainMap, ChainComplex.ofHom] at x₁ x₂ h
    exact Submodule.inclusion_injective _ h
  · intro q
    dsimp [pairSubcomplexChainShortComplex, subcomplexToPairChainMap, ChainComplex.ofHom] at q ⊢
    exact Submodule.mkQ_surjective _ q
  · refine Submodule.ext fun x => ?_
    dsimp [pairSubcomplexChainShortComplex, subcomplexInclChainMap, subcomplexToPairChainMap,
      ChainComplex.ofHom] at x ⊢
    change ((faceSupportedChains S B 𝔽 m).comap
        (faceSupportedChains S K 𝔽 m).subtype).mkQ x = 0 ↔
      ∃ y : faceSupportedChains S B 𝔽 m,
        Submodule.inclusion (faceSupportedChains_mono hBK 𝔽 m) y = x
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
      Submodule.coe_subtype]
    constructor
    · intro hxB
      exact ⟨⟨x.1, hxB⟩, rfl⟩
    · rintro ⟨y, rfl⟩
      exact y.2

/-- Short exact sequence of cochain complexes for a closed subcomplex pair `B ⊆ K ⊆ S`
(Appendix C.3, Eq. 10): `0 → C^•(K, B; 𝔽) → C^•(K; 𝔽) → C^•(B; 𝔽) → 0`. -/
noncomputable def pairCohomologyShortComplex (S : AbstractSimplicialComplex V)
    {K B : Set (Finset V)} (hK : IsAlexandrovClosed S K) (hB : IsAlexandrovClosed S B)
    (hBK : B ⊆ K) (𝔽 : Type v) [Field 𝔽] :
    ShortComplex (CochainComplex (ModuleCat.{max u v} 𝔽) ℕ) :=
  (pairSubcomplexChainShortComplex S hK hB hBK 𝔽).op.map
    (TauCeti.ChainComplex.linearYonedaFunctor 𝔽 (ModuleCat.of 𝔽 (ULift.{u} 𝔽)))

theorem pairCohomology_shortExact (S : AbstractSimplicialComplex V)
    {K B : Set (Finset V)} (hK : IsAlexandrovClosed S K) (hB : IsAlexandrovClosed S B)
    (hBK : B ⊆ K) (𝔽 : Type v) [Field 𝔽] :
    (pairCohomologyShortComplex S hK hB hBK 𝔽).ShortExact := by
  have hse := pairSubcomplexChain_shortExact S hK hB hBK 𝔽
  have := hse.mono_f
  let _ : ∀ i : ℕ, IsSplitMono ((pairSubcomplexChainShortComplex S hK hB hBK 𝔽).f.f i) :=
    fun i => @isSplitMono_of_mono_moduleCat 𝔽 _ _ _ _
      (Functor.map_mono (HomologicalComplex.eval (ModuleCat.{max u v} 𝔽) (ComplexShape.down ℕ) i)
        (pairSubcomplexChainShortComplex S hK hB hBK 𝔽).f)
  exact TauCeti.ChainComplex.shortExact_map_linearYonedaFunctor
    (k := 𝔽) (Y := ModuleCat.of 𝔽 (ULift.{u} 𝔽)) hse

/-- Long exact sequence in relative cohomology (Appendix C.3, Eq. 10):
`⋯ → H^{k-1}(K; 𝔽) → H^{k-1}(B; 𝔽) → H^k(K, B; 𝔽) → H^k(K; 𝔽) → H^k(B; 𝔽) → ⋯`. -/
theorem pairCohomologyLES_exact (S : AbstractSimplicialComplex V)
    {K B : Set (Finset V)} (hK : IsAlexandrovClosed S K) (hB : IsAlexandrovClosed S B)
    (hBK : B ⊆ K) (𝔽 : Type v) [Field 𝔽] (k : ℕ) :
    (ShortComplex.mk
      (HomologicalComplex.homologyMap (pairCohomologyShortComplex S hK hB hBK 𝔽).f k)
      (HomologicalComplex.homologyMap (pairCohomologyShortComplex S hK hB hBK 𝔽).g k)
      (by
        rw [← HomologicalComplex.homologyMap_comp,
          (pairCohomologyShortComplex S hK hB hBK 𝔽).zero,
          HomologicalComplex.homologyMap_zero])).Exact ∧
    (ShortComplex.mk
      (HomologicalComplex.homologyMap (pairCohomologyShortComplex S hK hB hBK 𝔽).g k)
      ((pairCohomology_shortExact S hK hB hBK 𝔽).δ k (k + 1) rfl)
      (ShortComplex.ShortExact.comp_δ (pairCohomology_shortExact S hK hB hBK 𝔽)
        k (k + 1) rfl)).Exact ∧
    (ShortComplex.mk
      ((pairCohomology_shortExact S hK hB hBK 𝔽).δ k (k + 1) rfl)
      (HomologicalComplex.homologyMap (pairCohomologyShortComplex S hK hB hBK 𝔽).f (k + 1))
      (ShortComplex.ShortExact.δ_comp (pairCohomology_shortExact S hK hB hBK 𝔽)
        k (k + 1) rfl)).Exact :=
  ⟨(pairCohomology_shortExact S hK hB hBK 𝔽).homology_exact₂ k,
   (pairCohomology_shortExact S hK hB hBK 𝔽).homology_exact₃ k (k + 1) rfl,
   (pairCohomology_shortExact S hK hB hBK 𝔽).homology_exact₁ k (k + 1) rfl⟩

/-- Relative Mayer-Vietoris short exact sequence of cochain complexes for two closed subcomplexes
`C, D ⊆ S` (Appendix C.2, Eq. 9):
`0 → C^•(S, C ∪ D; 𝔽) → C^•(S, C ⊕ D; 𝔽) → C^•(S, C ∩ D; 𝔽) → 0`. -/
noncomputable def relativeMayerVietorisCohomologyShortComplex (S : AbstractSimplicialComplex V)
    {C D : Set (Finset V)} (hC : IsAlexandrovClosed S C) (hD : IsAlexandrovClosed S D)
    (𝔽 : Type v) [Field 𝔽] :
    ShortComplex (CochainComplex (ModuleCat.{max u v} 𝔽) ℕ) :=
  (relativeMayerVietorisShortComplex S hC hD 𝔽).op.map
    (TauCeti.ChainComplex.linearYonedaFunctor 𝔽 (ModuleCat.of 𝔽 (ULift.{u} 𝔽)))

theorem relativeMayerVietorisCohomology_shortExact (S : AbstractSimplicialComplex V)
    {C D : Set (Finset V)} (hC : IsAlexandrovClosed S C) (hD : IsAlexandrovClosed S D)
    (𝔽 : Type v) [Field 𝔽] :
    (relativeMayerVietorisCohomologyShortComplex S hC hD 𝔽).ShortExact := by
  have hse := relativeMayerVietoris_shortExact S hC hD 𝔽
  have := hse.mono_f
  let _ : ∀ i : ℕ, IsSplitMono ((relativeMayerVietorisShortComplex S hC hD 𝔽).f.f i) :=
    fun i => @isSplitMono_of_mono_moduleCat 𝔽 _ _ _ _
      (Functor.map_mono (HomologicalComplex.eval (ModuleCat.{max u v} 𝔽) (ComplexShape.down ℕ) i)
        (relativeMayerVietorisShortComplex S hC hD 𝔽).f)
  exact TauCeti.ChainComplex.shortExact_map_linearYonedaFunctor
    (k := 𝔽) (Y := ModuleCat.of 𝔽 (ULift.{u} 𝔽)) hse

/-- Relative Mayer-Vietoris long exact sequence in cohomology (Appendix C.2, Eq. 9):
`⋯ → H^{k-1}(S, C ∩ D; 𝔽) → H^k(S, C ∪ D; 𝔽) → H^k(S, C ⊕ D; 𝔽) → H^k(S, C ∩ D; 𝔽) → ⋯`. -/
theorem relativeMayerVietorisCohomologyLES_exact (S : AbstractSimplicialComplex V)
    {C D : Set (Finset V)} (hC : IsAlexandrovClosed S C) (hD : IsAlexandrovClosed S D)
    (𝔽 : Type v) [Field 𝔽] (k : ℕ) :
    (ShortComplex.mk
      (HomologicalComplex.homologyMap
        (relativeMayerVietorisCohomologyShortComplex S hC hD 𝔽).f k)
      (HomologicalComplex.homologyMap
        (relativeMayerVietorisCohomologyShortComplex S hC hD 𝔽).g k)
      (by
        rw [← HomologicalComplex.homologyMap_comp,
          (relativeMayerVietorisCohomologyShortComplex S hC hD 𝔽).zero,
          HomologicalComplex.homologyMap_zero])).Exact ∧
    (ShortComplex.mk
      (HomologicalComplex.homologyMap
        (relativeMayerVietorisCohomologyShortComplex S hC hD 𝔽).g k)
      ((relativeMayerVietorisCohomology_shortExact S hC hD 𝔽).δ k (k + 1) rfl)
      (ShortComplex.ShortExact.comp_δ
        (relativeMayerVietorisCohomology_shortExact S hC hD 𝔽) k (k + 1) rfl)).Exact ∧
    (ShortComplex.mk
      ((relativeMayerVietorisCohomology_shortExact S hC hD 𝔽).δ k (k + 1) rfl)
      (HomologicalComplex.homologyMap
        (relativeMayerVietorisCohomologyShortComplex S hC hD 𝔽).f (k + 1))
      (ShortComplex.ShortExact.δ_comp
        (relativeMayerVietorisCohomology_shortExact S hC hD 𝔽) k (k + 1) rfl)).Exact :=
  ⟨(relativeMayerVietorisCohomology_shortExact S hC hD 𝔽).homology_exact₂ k,
   (relativeMayerVietorisCohomology_shortExact S hC hD 𝔽).homology_exact₃ k (k + 1) rfl,
   (relativeMayerVietorisCohomology_shortExact S hC hD 𝔽).homology_exact₁ k (k + 1) rfl⟩

end CochainComplexesAndCohomology

section PersistenceOrderingTheorems

variable {V : Type u} [LinearOrder V]

/-- **Theorem 1** (`thm:restriction_dies_earlier`, Appendix C.3): *The restriction of a cocycle
dies earlier*. Let `ℱ` be a simplicial filtration and `A ⊆ S` a closed subcomplex (`A_t = S_t ∩ A`).
Suppose `γ = i_{t₁}^*(γ̄) ∈ H^k(S_{t₁}; 𝔽)` corresponds to a relative cocycle
`γ̄ ∈ H^k(S_{t₁}, A_{t₁}; 𝔽)`. If `γ` dies at or before step `t₂ ≥ t₁` (i.e., `γ` does not lift
to `H^k(S_{t₂}; 𝔽)` under `f_S^{t₁, t₂}`), then `γ̄` cannot lift to `H^k(S_{t₂}, A_{t₂}; 𝔽)` under
`f_{S, A}^{t₁, t₂}` either; hence `γ̄` dies at or before `t₂`. -/
theorem restriction_dies_earlier
    {S : AbstractSimplicialComplex V} {T : Type w} [Preorder T]
    (ℱ : SimplicialFiltration S T) {A : Set (Finset V)} (hA : IsAlexandrovClosed S A)
    {t₁ t₂ : T} (hle : t₁ ≤ t₂) (𝔽 : Type v) [Field 𝔽] (k : ℕ)
    (γ_bar : PairRelativeCohomologySpace S (ℱ.closed t₁) ((ℱ.closed t₁).inter hA) 𝔽 k)
    (hdies : (pairRelativeToAmbientCohomologyMap S
        (ℱ.closed t₁) ((ℱ.closed t₁).inter hA) 𝔽 k).hom γ_bar ∉
      LinearMap.range (subcomplexCohomologyPullback S
        (ℱ.closed t₁) (ℱ.closed t₂) (ℱ.mono hle) 𝔽 k).hom) :
    γ_bar ∉
      LinearMap.range (pairRelativeCohomologyPullback S
        (ℱ.closed t₁) ((ℱ.closed t₁).inter hA)
        (ℱ.closed t₂) ((ℱ.closed t₂).inter hA)
        (ℱ.mono hle) (Set.inter_subset_inter_left A (ℱ.mono hle)) 𝔽 k).hom := by
  rintro ⟨γ_bar₂, rfl⟩
  apply hdies
  refine ⟨(pairRelativeToAmbientCohomologyMap S
    (ℱ.closed t₂) ((ℱ.closed t₂).inter hA) 𝔽 k).hom γ_bar₂, ?_⟩
  have hnat := congrArg (fun f => f.hom γ_bar₂)
    (cohomology_restriction_naturality S
      (ℱ.closed t₁) ((ℱ.closed t₁).inter hA)
      (ℱ.closed t₂) ((ℱ.closed t₂).inter hA)
      (ℱ.mono hle) (Set.inter_subset_inter_left A (ℱ.mono hle)) 𝔽 k)
  simpa only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] using hnat.symm

/-- Triple generalization of Theorem 1 (`apx_algorithm.tex:166`): for nested closed subcomplexes
`B ⊆ A ⊆ S`, if the projection `γ ∈ H^k(S_{t₁}, B_{t₁}; 𝔽)` of `γ̄ ∈ H^k(S_{t₁}, A_{t₁}; 𝔽)`
fails to lift to `H^k(S_{t₂}, B_{t₂}; 𝔽)`, then `γ̄` fails to lift to `H^k(S_{t₂}, A_{t₂}; 𝔽)`. -/
theorem restriction_dies_earlier_triple
    {S : AbstractSimplicialComplex V} {T : Type w} [Preorder T]
    (ℱ : SimplicialFiltration S T) {A B : Set (Finset V)}
    (hA : IsAlexandrovClosed S A) (hB : IsAlexandrovClosed S B) (hBA : B ⊆ A)
    {t₁ t₂ : T} (hle : t₁ ≤ t₂) (𝔽 : Type v) [Field 𝔽] (k : ℕ)
    (γ_bar : PairRelativeCohomologySpace S (ℱ.closed t₁) ((ℱ.closed t₁).inter hA) 𝔽 k)
    (hdies : (tripleRelativeCohomologyMap S
        (ℱ.closed t₁) ((ℱ.closed t₁).inter hA) ((ℱ.closed t₁).inter hB)
        (Set.inter_subset_inter_right _ hBA) 𝔽 k).hom γ_bar ∉
      LinearMap.range (pairRelativeCohomologyPullback S
        (ℱ.closed t₁) ((ℱ.closed t₁).inter hB)
        (ℱ.closed t₂) ((ℱ.closed t₂).inter hB)
        (ℱ.mono hle) (Set.inter_subset_inter_left B (ℱ.mono hle)) 𝔽 k).hom) :
    γ_bar ∉
      LinearMap.range (pairRelativeCohomologyPullback S
        (ℱ.closed t₁) ((ℱ.closed t₁).inter hA)
        (ℱ.closed t₂) ((ℱ.closed t₂).inter hA)
        (ℱ.mono hle) (Set.inter_subset_inter_left A (ℱ.mono hle)) 𝔽 k).hom := by
  rintro ⟨γ_bar₂, rfl⟩
  apply hdies
  refine ⟨(tripleRelativeCohomologyMap S
    (ℱ.closed t₂) ((ℱ.closed t₂).inter hA) ((ℱ.closed t₂).inter hB)
    (Set.inter_subset_inter_right _ hBA) 𝔽 k).hom γ_bar₂, ?_⟩
  have hnat := congrArg (fun f => f.hom γ_bar₂)
    (triple_cohomology_restriction_naturality S
      (ℱ.closed t₁) ((ℱ.closed t₁).inter hA) ((ℱ.closed t₁).inter hB)
      (ℱ.closed t₂) ((ℱ.closed t₂).inter hA) ((ℱ.closed t₂).inter hB)
      (Set.inter_subset_inter_right _ hBA) (Set.inter_subset_inter_right _ hBA)
      (ℱ.mono hle) (Set.inter_subset_inter_left A (ℱ.mono hle))
      (Set.inter_subset_inter_left B (ℱ.mono hle)) 𝔽 k)
  simpa only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] using hnat.symm

/-- **Theorem 2** (`thm:restriction_appears_earlier`, Appendix C.3): *The restriction of a cocycle
appears earlier*. Suppose at step `t₂` a relative cocycle `γ̄₂ ∈ H^k(S_{t₂}, A_{t₂}; 𝔽)` maps
under `i_{t₂}^*` to `γ₂ = i_{t₂}^*(γ̄₂) ∈ H^k(S_{t₂}; 𝔽)`, and `γ₂` is already alive at an
earlier step `t₁ ≤ t₂` (`f_S^{t₁, t₂}(γ₂) ≠ 0`). Then the restriction
`γ̄₁ = f_{S, A}^{t₁, t₂}(γ̄₂) ∈ H^k(S_{t₁}, A_{t₁}; 𝔽)` satisfies
`i_{t₁}^*(γ̄₁) = f_S^{t₁, t₂}(γ₂) ≠ 0`, and in particular `γ̄₁ ≠ 0`: the relative cocycle
already exists at step `t₁` (appearing at the same time or earlier than `γ₂`). -/
theorem restriction_appears_earlier
    {S : AbstractSimplicialComplex V} {T : Type w} [Preorder T]
    (ℱ : SimplicialFiltration S T) {A : Set (Finset V)} (hA : IsAlexandrovClosed S A)
    {t₁ t₂ : T} (hle : t₁ ≤ t₂) (𝔽 : Type v) [Field 𝔽] (k : ℕ)
    (γ_bar₂ : PairRelativeCohomologySpace S (ℱ.closed t₂) ((ℱ.closed t₂).inter hA) 𝔽 k)
    (halive : (subcomplexCohomologyPullback S (ℱ.closed t₁) (ℱ.closed t₂) (ℱ.mono hle) 𝔽 k).hom
      ((pairRelativeToAmbientCohomologyMap S
        (ℱ.closed t₂) ((ℱ.closed t₂).inter hA) 𝔽 k).hom γ_bar₂) ≠ 0) :
    (pairRelativeCohomologyPullback S
      (ℱ.closed t₁) ((ℱ.closed t₁).inter hA)
      (ℱ.closed t₂) ((ℱ.closed t₂).inter hA)
      (ℱ.mono hle) (Set.inter_subset_inter_left A (ℱ.mono hle)) 𝔽 k).hom γ_bar₂ ≠ 0 := by
  intro hzero
  apply halive
  have hnat := congrArg (fun f => f.hom γ_bar₂)
    (cohomology_restriction_naturality S
      (ℱ.closed t₁) ((ℱ.closed t₁).inter hA)
      (ℱ.closed t₂) ((ℱ.closed t₂).inter hA)
      (ℱ.mono hle) (Set.inter_subset_inter_left A (ℱ.mono hle)) 𝔽 k)
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at hnat
  rw [← hnat, hzero, map_zero]

/-- Triple generalization of Theorem 2 (`apx_algorithm.tex:224`): for nested closed subcomplexes
`B ⊆ A ⊆ S`, if `γ̄₂ ∈ H^k(S_{t₂}, A_{t₂}; 𝔽)` projects to a class in
`H^k(S_{t₂}, B_{t₂}; 𝔽)` that is already nonzero at `t₁ ≤ t₂`, then
`f_{S, A}^{t₁, t₂}(γ̄₂) ≠ 0` in `H^k(S_{t₁}, A_{t₁}; 𝔽)`. -/
theorem restriction_appears_earlier_triple
    {S : AbstractSimplicialComplex V} {T : Type w} [Preorder T]
    (ℱ : SimplicialFiltration S T) {A B : Set (Finset V)}
    (hA : IsAlexandrovClosed S A) (hB : IsAlexandrovClosed S B) (hBA : B ⊆ A)
    {t₁ t₂ : T} (hle : t₁ ≤ t₂) (𝔽 : Type v) [Field 𝔽] (k : ℕ)
    (γ_bar₂ : PairRelativeCohomologySpace S (ℱ.closed t₂) ((ℱ.closed t₂).inter hA) 𝔽 k)
    (halive : (pairRelativeCohomologyPullback S
        (ℱ.closed t₁) ((ℱ.closed t₁).inter hB)
        (ℱ.closed t₂) ((ℱ.closed t₂).inter hB)
        (ℱ.mono hle) (Set.inter_subset_inter_left B (ℱ.mono hle)) 𝔽 k).hom
      ((tripleRelativeCohomologyMap S
        (ℱ.closed t₂) ((ℱ.closed t₂).inter hA) ((ℱ.closed t₂).inter hB)
        (Set.inter_subset_inter_right _ hBA) 𝔽 k).hom γ_bar₂) ≠ 0) :
    (pairRelativeCohomologyPullback S
      (ℱ.closed t₁) ((ℱ.closed t₁).inter hA)
      (ℱ.closed t₂) ((ℱ.closed t₂).inter hA)
      (ℱ.mono hle) (Set.inter_subset_inter_left A (ℱ.mono hle)) 𝔽 k).hom γ_bar₂ ≠ 0 := by
  intro hzero
  apply halive
  have hnat := congrArg (fun f => f.hom γ_bar₂)
    (triple_cohomology_restriction_naturality S
      (ℱ.closed t₁) ((ℱ.closed t₁).inter hA) ((ℱ.closed t₁).inter hB)
      (ℱ.closed t₂) ((ℱ.closed t₂).inter hA) ((ℱ.closed t₂).inter hB)
      (Set.inter_subset_inter_right _ hBA) (Set.inter_subset_inter_right _ hBA)
      (ℱ.mono hle) (Set.inter_subset_inter_left A (ℱ.mono hle))
      (Set.inter_subset_inter_left B (ℱ.mono hle)) 𝔽 k)
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at hnat
  rw [← hnat, hzero, map_zero]

end PersistenceOrderingTheorems

end Papers.arxiv_2311_10156
