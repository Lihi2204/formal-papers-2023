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

public import Papers.arxiv_2311_10156.RelativeHomology

/-!
# Local Homology Sheaf and Mayer–Vietoris Exact Sequences

This module formalizes the local homology presheaf `ℋ_k`, its global sections, and the absolute,
relative, and local-homology Mayer–Vietoris exact sequences from Section 2 and Appendix B.2 of
Gabriele Cesa and Arash Behboodi, *Algebraic Topological Networks via the Persistent Local Homology
Sheaf* (`arXiv:2311.10156v1`):
* `LocalHomologySpace` (`ℋ_k(U) = H_k(S, S \ U; 𝔽)`) and its contravariant presheaf restriction
  maps `localHomologyRestriction` (`localHomologyRestriction_id`, `localHomologyRestriction_comp`);
* global sections `ℋ_k(S) ≅ H_k(S; 𝔽)` (`localHomologyGlobalIso`, Corollary 20 of Robinson 2018);
* the absolute Mayer–Vietoris short exact sequence and long exact sequence for two closed
  subcomplexes `A, B ⊆ S` (`absoluteMayerVietoris_shortExact`, `absoluteMayerVietorisLES_exact`,
  Eq. 5);
* the relative Mayer–Vietoris short exact sequence and long exact sequence
  (`relativeMayerVietoris_shortExact`, `relativeMayerVietorisLES_exact`, Eq. 6);
* the Local Homology Sheaf exact sequence (Eq. 1): exactness of
  `ℋ_k(U ∪ W) → ℋ_k(U) ⊕ ℋ_k(W) → ℋ_k(U ∩ W)` (`localHomologySheaf_exact`, establishing the
  gluing property) together with the connecting homomorphism `ℋ_{k+1}(U ∩ W) → ℋ_k(U ∪ W)`.
-/

public section

open CategoryTheory

namespace Papers.arxiv_2311_10156

universe u v

section LocalHomologyPresheaf

variable {V : Type u} [LinearOrder V]

/-- The local homology presheaf `ℋ_k(U) = H_k(S, S \ U; 𝔽)` on Alexandrov-open subsets `U`
of `S` (Section 2 and Appendix B.1–B.2). -/
noncomputable abbrev LocalHomologySpace (S : AbstractSimplicialComplex V)
    {U : Set (Finset V)} (hU : IsAlexandrovOpen S U) (𝔽 : Type v) [Field 𝔽] (k : ℕ) :
    ModuleCat.{max u v} 𝔽 :=
  RelativeSimplicialHomology S ((isAlexandrovOpen_iff_compl_closed hU.1).mp hU) 𝔽 k

/-- Restriction map `ℋ_k(U ⊆ W) : ℋ_k(W) ⟶ ℋ_k(U)` for Alexandrov-open sets `U ⊆ W`,
induced by the inclusion of closed complements `S \ W ⊆ S \ U` (Section 2). -/
@[expose]
noncomputable def localHomologyRestriction (S : AbstractSimplicialComplex V)
    {U W : Set (Finset V)} (hU : IsAlexandrovOpen S U) (hW : IsAlexandrovOpen S W)
    (hUW : U ⊆ W) (𝔽 : Type v) [Field 𝔽] (k : ℕ) :
    LocalHomologySpace S hW 𝔽 k ⟶ LocalHomologySpace S hU 𝔽 k :=
  HomologicalComplex.homologyMap
    (relativeChainMapOfSubcomplexLE S
      ((isAlexandrovOpen_iff_compl_closed hW.1).mp hW)
      ((isAlexandrovOpen_iff_compl_closed hU.1).mp hU)
      (Set.sdiff_subset_sdiff_right hUW) 𝔽) k

theorem localHomologyRestriction_id (S : AbstractSimplicialComplex V)
    {U : Set (Finset V)} (hU : IsAlexandrovOpen S U) (𝔽 : Type v) [Field 𝔽] (k : ℕ) :
    localHomologyRestriction S hU hU (Set.Subset.refl U) 𝔽 k = 𝟙 _ := by
  have hmap : relativeChainMapOfSubcomplexLE S
      ((isAlexandrovOpen_iff_compl_closed hU.1).mp hU)
      ((isAlexandrovOpen_iff_compl_closed hU.1).mp hU)
      (Set.sdiff_subset_sdiff_right (Set.Subset.refl U)) 𝔽 = 𝟙 _ := by
    refine HomologicalComplex.hom_ext _ _ fun m => ?_
    rw [HomologicalComplex.id_f]
    apply ModuleCat.hom_ext
    ext q
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
    rfl
  rw [localHomologyRestriction, hmap, HomologicalComplex.homologyMap_id]

theorem localHomologyRestriction_comp (S : AbstractSimplicialComplex V)
    {U W Z : Set (Finset V)} (hU : IsAlexandrovOpen S U) (hW : IsAlexandrovOpen S W)
    (hZ : IsAlexandrovOpen S Z) (hUW : U ⊆ W) (hWZ : W ⊆ Z) (𝔽 : Type v) [Field 𝔽] (k : ℕ) :
    localHomologyRestriction S hW hZ hWZ 𝔽 k ≫ localHomologyRestriction S hU hW hUW 𝔽 k =
      localHomologyRestriction S hU hZ (hUW.trans hWZ) 𝔽 k := by
  rw [localHomologyRestriction, localHomologyRestriction, ← HomologicalComplex.homologyMap_comp,
    localHomologyRestriction]
  congr 2
  refine HomologicalComplex.hom_ext _ _ fun m => ?_
  rw [HomologicalComplex.comp_f]
  apply ModuleCat.hom_ext
  ext q
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
  rfl

/-- Global sections of the local homology presheaf recover global homology:
`ℋ_k(S) = H_k(S, ∅; 𝔽) ≅ H_k(S; 𝔽)` (Section 2, Corollary 20 of Robinson 2018). -/
@[expose]
noncomputable def localHomologyGlobalIso (S : AbstractSimplicialComplex V)
    (𝔽 : Type v) [Field 𝔽] (k : ℕ) :
    LocalHomologySpace S (isAlexandrovOpen_faces S) 𝔽 k ≅ SimplicialHomology S 𝔽 k := by
  set hS := isAlexandrovOpen_faces S
  let hCS : IsAlexandrovClosed S (S.faces \ S.faces) :=
    (isAlexandrovOpen_iff_compl_closed hS.1).mp hS
  have hcomp : relativeChainComplex S hCS 𝔽 ≅ TauCeti.orderedSimplicialChainComplex S 𝔽 := by
    refine HomologicalComplex.Hom.isoOfComponents
      (f := fun m =>
        (eqToIso (relativeChainComplex_X S hCS 𝔽 m)) ≪≫
        ((Submodule.quotEquivOfEqBot (faceSupportedChains S (S.faces \ S.faces) 𝔽 m)
          (by rw [Set.sdiff_self, faceSupportedChains_empty])).toModuleIso) ≪≫
        (eqToIso (TauCeti.orderedSimplicialChainComplex_X 𝔽 m)).symm)
      fun i j hij => ?_
    rcases hij with rfl
    simp only [relativeChainComplex_d, TauCeti.orderedSimplicialChainComplex_d,
      Iso.trans_hom, eqToIso.hom, Iso.symm_hom, eqToIso.inv, LinearEquiv.toModuleIso_hom,
      Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    congr 1
    rw [← Category.assoc, ← Category.assoc, ← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_comp]
    refine ModuleCat.hom_ext (LinearMap.ext fun q => ?_)
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
    rfl
  exact HomologicalComplex.homologyMapIso hcomp k

end LocalHomologyPresheaf

section AbsoluteMayerVietoris

variable {V : Type u} [LinearOrder V]

/-- Middle direct-sum complex `C_•(A; 𝔽) ⊕ C_•(B; 𝔽)` in the absolute Mayer–Vietoris sequence
(Appendix B.2, Eq. 5). -/
@[expose]
noncomputable def absoluteMayerVietorisMiddleComplex (S : AbstractSimplicialComplex V)
    {A B : Set (Finset V)} (hA : IsAlexandrovClosed S A) (hB : IsAlexandrovClosed S B)
    (𝔽 : Type v) [Field 𝔽] :
    ChainComplex (ModuleCat.{max u v} 𝔽) ℕ :=
  ChainComplex.of
    (fun k => ModuleCat.of 𝔽 (faceSupportedChains S A 𝔽 k × faceSupportedChains S B 𝔽 k))
    (fun k => ModuleCat.ofHom
      (LinearMap.prodMap
        ((TauCeti.OrderedSimplicialChain.boundary 𝔽 k).restrict
          (boundary_mapsTo_faceSupportedChains hA 𝔽 k))
        ((TauCeti.OrderedSimplicialChain.boundary 𝔽 k).restrict
          (boundary_mapsTo_faceSupportedChains hB 𝔽 k))))
    fun k => by
      rw [← ModuleCat.ofHom_comp]
      refine ModuleCat.hom_ext (LinearMap.ext fun p => ?_)
      rcases p with ⟨x₁, x₂⟩
      exact Prod.ext
        (Subtype.ext (LinearMap.congr_fun
          (TauCeti.OrderedSimplicialChain.boundary_boundary 𝔽 k) x₁.1))
        (Subtype.ext (LinearMap.congr_fun
          (TauCeti.OrderedSimplicialChain.boundary_boundary 𝔽 k) x₂.1))

@[simp]
theorem absoluteMayerVietorisMiddleComplex_X (S : AbstractSimplicialComplex V)
    {A B : Set (Finset V)} (hA : IsAlexandrovClosed S A) (hB : IsAlexandrovClosed S B)
    (𝔽 : Type v) [Field 𝔽] (k : ℕ) :
    (absoluteMayerVietorisMiddleComplex S hA hB 𝔽).X k =
      ModuleCat.of 𝔽 (faceSupportedChains S A 𝔽 k × faceSupportedChains S B 𝔽 k) :=
  rfl

theorem absoluteMayerVietorisMiddleComplex_d (S : AbstractSimplicialComplex V)
    {A B : Set (Finset V)} (hA : IsAlexandrovClosed S A) (hB : IsAlexandrovClosed S B)
    (𝔽 : Type v) [Field 𝔽] (k : ℕ) :
    (absoluteMayerVietorisMiddleComplex S hA hB 𝔽).d (k + 1) k =
      eqToHom (absoluteMayerVietorisMiddleComplex_X S hA hB 𝔽 (k + 1)) ≫
        ModuleCat.ofHom
          (LinearMap.prodMap
            ((TauCeti.OrderedSimplicialChain.boundary 𝔽 k).restrict
              (boundary_mapsTo_faceSupportedChains hA 𝔽 k))
            ((TauCeti.OrderedSimplicialChain.boundary 𝔽 k).restrict
              (boundary_mapsTo_faceSupportedChains hB 𝔽 k))) ≫
        eqToHom (absoluteMayerVietorisMiddleComplex_X S hA hB 𝔽 k).symm := by
  simp only [absoluteMayerVietorisMiddleComplex, ChainComplex.of_d]
  rfl

private noncomputable def absMvF₀ (S : AbstractSimplicialComplex V)
    {A B : Set (Finset V)} (𝔽 : Type v) [Field 𝔽] (k : ℕ) :
    faceSupportedChains S (A ∩ B) 𝔽 k →ₗ[𝔽]
      faceSupportedChains S A 𝔽 k × faceSupportedChains S B 𝔽 k :=
  LinearMap.prod
    (Submodule.inclusion (faceSupportedChains_mono Set.inter_subset_left 𝔽 k))
    (Submodule.inclusion (faceSupportedChains_mono Set.inter_subset_right 𝔽 k))

private noncomputable def absMvG₀ (S : AbstractSimplicialComplex V)
    {A B : Set (Finset V)} (𝔽 : Type v) [Field 𝔽] (k : ℕ) :
    faceSupportedChains S A 𝔽 k × faceSupportedChains S B 𝔽 k →ₗ[𝔽]
      faceSupportedChains S (A ∪ B) 𝔽 k where
  toFun p := ⟨p.1.1 - p.2.1,
    faceSupportedChains_union S A B 𝔽 k ▸
      Submodule.sub_mem _ (Submodule.mem_sup_left p.1.2) (Submodule.mem_sup_right p.2.2)⟩
  map_add' p q := Subtype.ext (by
    change (p.1.1 + q.1.1) - (p.2.1 + q.2.1) = (p.1.1 - p.2.1) + (q.1.1 - q.2.1)
    exact (sub_add_sub_comm p.1.1 p.2.1 q.1.1 q.2.1).symm)
  map_smul' r p := Subtype.ext (by
    change r • p.1.1 - r • p.2.1 = r • (p.1.1 - p.2.1)
    exact (smul_sub r p.1.1 p.2.1).symm)

/-- Absolute Mayer–Vietoris short exact sequence of chain complexes for two closed subcomplexes
`A, B ⊆ S` (Appendix B.2, Eq. 5):
`0 → C_•(A ∩ B; 𝔽) → C_•(A; 𝔽) ⊕ C_•(B; 𝔽) → C_•(A ∪ B; 𝔽) → 0`. -/
noncomputable def absoluteMayerVietorisShortComplex (S : AbstractSimplicialComplex V)
    {A B : Set (Finset V)} (hA : IsAlexandrovClosed S A) (hB : IsAlexandrovClosed S B)
    (𝔽 : Type v) [Field 𝔽] :
    ShortComplex (ChainComplex (ModuleCat.{max u v} 𝔽) ℕ) :=
  ShortComplex.mk
    (X₁ := subcomplexChainComplex S (hA.inter hB) 𝔽)
    (X₂ := absoluteMayerVietorisMiddleComplex S hA hB 𝔽)
    (X₃ := subcomplexChainComplex S (hA.union hB) 𝔽)
    (ChainComplex.ofHom
      (fun k => eqToHom (subcomplexChainComplex_X S (hA.inter hB) 𝔽 k) ≫
        ModuleCat.ofHom (absMvF₀ S 𝔽 k) ≫
        eqToHom (absoluteMayerVietorisMiddleComplex_X S hA hB 𝔽 k).symm)
      fun _ => by
        simp only [subcomplexChainComplex_d, absoluteMayerVietorisMiddleComplex_d, Category.assoc,
          eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        refine ModuleCat.hom_ext (LinearMap.ext fun _ => ?_)
        rfl)
    (ChainComplex.ofHom
      (fun k => eqToHom (absoluteMayerVietorisMiddleComplex_X S hA hB 𝔽 k) ≫
        ModuleCat.ofHom (absMvG₀ S 𝔽 k) ≫
        eqToHom (subcomplexChainComplex_X S (hA.union hB) 𝔽 k).symm)
      fun x => by
        simp only [subcomplexChainComplex_d, absoluteMayerVietorisMiddleComplex_d, Category.assoc,
          eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        refine ModuleCat.hom_ext (LinearMap.ext fun p => ?_)
        obtain ⟨q, rfl⟩ := (ConcreteCategory.bijective_of_isIso
          (eqToHom (absoluteMayerVietorisMiddleComplex_X S hA hB 𝔽 (x + 1)))).2 p
        rcases q with ⟨x₁, x₂⟩
        exact Subtype.ext (map_sub (TauCeti.OrderedSimplicialChain.boundary 𝔽 x) x₁.1 x₂.1))
    (by
      refine HomologicalComplex.hom_ext _ _ fun k => ?_
      rw [HomologicalComplex.comp_f, HomologicalComplex.zero_f]
      refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
      exact Subtype.ext (sub_self x.1))

theorem absoluteMayerVietoris_shortExact (S : AbstractSimplicialComplex V)
    {A B : Set (Finset V)} (hA : IsAlexandrovClosed S A) (hB : IsAlexandrovClosed S B)
    (𝔽 : Type v) [Field 𝔽] :
    (absoluteMayerVietorisShortComplex S hA hB 𝔽).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun k => ?_
  let sc := (absoluteMayerVietorisShortComplex S hA hB 𝔽).map
    (HomologicalComplex.eval (ModuleCat.{max u v} 𝔽) (ComplexShape.down ℕ) k)
  let f₀ := absMvF₀ S (A := A) (B := B) 𝔽 k
  let g₀ := absMvG₀ S (A := A) (B := B) 𝔽 k
  refine moduleCat_shortExact_of_inj_surj_exact ?_ ?_ ?_
  · dsimp [sc, absoluteMayerVietorisShortComplex, ChainComplex.ofHom]
    intro x₁ x₂ heq
    have heq' : f₀ ((eqToHom (subcomplexChainComplex_X S (hA.inter hB) 𝔽 k)).hom x₁) =
        f₀ ((eqToHom (subcomplexChainComplex_X S (hA.inter hB) 𝔽 k)).hom x₂) := heq
    apply (ConcreteCategory.bijective_of_isIso
      (eqToHom (subcomplexChainComplex_X S (hA.inter hB) 𝔽 k))).1
    exact Subtype.ext (congrArg (fun p => p.1.1) heq')
  · dsimp [sc, absoluteMayerVietorisShortComplex, ChainComplex.ofHom]
    intro z
    let r : faceSupportedChains S (A ∪ B) 𝔽 k :=
      (eqToHom (subcomplexChainComplex_X S (hA.union hB) 𝔽 k)).hom z
    have hr : r.1 ∈ faceSupportedChains S A 𝔽 k ⊔ faceSupportedChains S B 𝔽 k := by
      rw [← faceSupportedChains_union]
      exact r.2
    rcases Submodule.mem_sup.mp hr with ⟨a, ha, b, hb, hab⟩
    refine ⟨(⟨a, ha⟩, ⟨-b, Submodule.neg_mem _ hb⟩), ?_⟩
    refine Subtype.ext ?_
    change a - (-b) = r.1
    rw [sub_neg_eq_add, hab]
  · refine Submodule.ext fun p => ?_
    dsimp [sc, absoluteMayerVietorisShortComplex, ChainComplex.ofHom] at p ⊢
    change (eqToHom (subcomplexChainComplex_X S (hA.union hB) 𝔽 k).symm).hom (g₀ p) = 0 ↔
      ∃ q, f₀ ((eqToHom (subcomplexChainComplex_X S (hA.inter hB) 𝔽 k)).hom q) = p
    have hker0 : (eqToHom (subcomplexChainComplex_X S (hA.union hB) 𝔽 k).symm).hom (g₀ p) = 0 ↔
        g₀ p = 0 :=
      (LinearEquiv.ofBijective _ (ConcreteCategory.bijective_of_isIso
        (eqToHom (subcomplexChainComplex_X S (hA.union hB) 𝔽 k).symm))).map_eq_zero_iff
    rw [hker0]
    rcases p with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    constructor
    · intro hzero
      have hab : a = b := sub_eq_zero.mp (congrArg Subtype.val hzero)
      have hab_inter : a ∈ faceSupportedChains S (A ∩ B) 𝔽 k := by
        rw [faceSupportedChains_inter]
        exact ⟨ha, hab ▸ hb⟩
      refine ⟨(eqToHom (subcomplexChainComplex_X S (hA.inter hB) 𝔽 k).symm).hom
        ⟨a, hab_inter⟩, Prod.ext ?_ ?_⟩
      · have hcancel : (eqToHom (subcomplexChainComplex_X S (hA.inter hB) 𝔽 k)).hom
            ((eqToHom (subcomplexChainComplex_X S (hA.inter hB) 𝔽 k).symm).hom
              ⟨a, hab_inter⟩) = ⟨a, hab_inter⟩ := by
          simp only [← ConcreteCategory.comp_apply, eqToHom_trans, eqToHom_refl]
          rfl
        change (Submodule.inclusion _ _) = ⟨a, ha⟩
        rw [hcancel]
        rfl
      · have hcancel : (eqToHom (subcomplexChainComplex_X S (hA.inter hB) 𝔽 k)).hom
            ((eqToHom (subcomplexChainComplex_X S (hA.inter hB) 𝔽 k).symm).hom
              ⟨a, hab_inter⟩) = ⟨a, hab_inter⟩ := by
          simp only [← ConcreteCategory.comp_apply, eqToHom_trans, eqToHom_refl]
          rfl
        change (Submodule.inclusion _ _) = ⟨b, hb⟩
        rw [hcancel]
        exact Subtype.ext hab
    · rintro ⟨q, hq⟩
      have h1 : (f₀ ((eqToHom (subcomplexChainComplex_X S (hA.inter hB) 𝔽 k)).hom q)).1.1 = a :=
        congrArg (fun x => x.1.1) hq
      have h2 : (f₀ ((eqToHom (subcomplexChainComplex_X S (hA.inter hB) 𝔽 k)).hom q)).2.1 = b :=
        congrArg (fun x => x.2.1) hq
      exact Subtype.ext (sub_eq_zero.mpr (h1.symm.trans h2))

/-- Long exact sequence of absolute Mayer–Vietoris homology (Appendix B.2, Eq. 5):
exactness at `H_k(A) ⊕ H_k(B)`, `H_k(A ∪ B)`, and `H_k(A ∩ B)`. -/
theorem absoluteMayerVietorisLES_exact (S : AbstractSimplicialComplex V)
    {A B : Set (Finset V)} (hA : IsAlexandrovClosed S A) (hB : IsAlexandrovClosed S B)
    (𝔽 : Type v) [Field 𝔽] (k : ℕ) :
    (ShortComplex.mk
      (HomologicalComplex.homologyMap (absoluteMayerVietorisShortComplex S hA hB 𝔽).f k)
      (HomologicalComplex.homologyMap (absoluteMayerVietorisShortComplex S hA hB 𝔽).g k)
      (by
        rw [← HomologicalComplex.homologyMap_comp,
          (absoluteMayerVietorisShortComplex S hA hB 𝔽).zero,
          HomologicalComplex.homologyMap_zero])).Exact ∧
    (ShortComplex.mk
      (HomologicalComplex.homologyMap (absoluteMayerVietorisShortComplex S hA hB 𝔽).g (k + 1))
      ((absoluteMayerVietoris_shortExact S hA hB 𝔽).δ (k + 1) k rfl)
      (ShortComplex.ShortExact.comp_δ (absoluteMayerVietoris_shortExact S hA hB 𝔽)
        (k + 1) k rfl)).Exact ∧
    (ShortComplex.mk
      ((absoluteMayerVietoris_shortExact S hA hB 𝔽).δ (k + 1) k rfl)
      (HomologicalComplex.homologyMap (absoluteMayerVietorisShortComplex S hA hB 𝔽).f k)
      (ShortComplex.ShortExact.δ_comp (absoluteMayerVietoris_shortExact S hA hB 𝔽)
        (k + 1) k rfl)).Exact := by
  have hS := absoluteMayerVietoris_shortExact S hA hB 𝔽
  exact ⟨hS.homology_exact₂ k, hS.homology_exact₃ (k + 1) k rfl, hS.homology_exact₁ (k + 1) k rfl⟩

end AbsoluteMayerVietoris

section LocalHomologySheafAndMayerVietoris

variable {V : Type u} [LinearOrder V]

/-- The direct-sum middle complex `C_•(S, C; 𝔽) ⊕ C_•(S, D; 𝔽)` in the relative
Mayer-Vietoris sequence (Appendix B.2, Eq. 6). -/
@[expose]
noncomputable def relativeMayerVietorisMiddleComplex (S : AbstractSimplicialComplex V)
    {C D : Set (Finset V)} (hC : IsAlexandrovClosed S C) (hD : IsAlexandrovClosed S D)
    (𝔽 : Type v) [Field 𝔽] :
    ChainComplex (ModuleCat.{max u v} 𝔽) ℕ :=
  ChainComplex.of (fun k => ModuleCat.of 𝔽 (RelativeChain S C 𝔽 k × RelativeChain S D 𝔽 k))
    (fun k => ModuleCat.ofHom
      (LinearMap.prodMap (relativeBoundary S hC 𝔽 k) (relativeBoundary S hD 𝔽 k)))
    fun k => by
      rw [← ModuleCat.ofHom_comp]
      refine ModuleCat.hom_ext (LinearMap.ext fun p => ?_)
      rcases p with ⟨q₁, q₂⟩
      exact Prod.ext
        (LinearMap.congr_fun (relativeBoundary_comp_relativeBoundary S hC 𝔽 k) q₁)
        (LinearMap.congr_fun (relativeBoundary_comp_relativeBoundary S hD 𝔽 k) q₂)

@[simp]
theorem relativeMayerVietorisMiddleComplex_X (S : AbstractSimplicialComplex V)
    {C D : Set (Finset V)} (hC : IsAlexandrovClosed S C) (hD : IsAlexandrovClosed S D)
    (𝔽 : Type v) [Field 𝔽] (k : ℕ) :
    (relativeMayerVietorisMiddleComplex S hC hD 𝔽).X k =
      ModuleCat.of 𝔽 (RelativeChain S C 𝔽 k × RelativeChain S D 𝔽 k) :=
  rfl

theorem relativeMayerVietorisMiddleComplex_d (S : AbstractSimplicialComplex V)
    {C D : Set (Finset V)} (hC : IsAlexandrovClosed S C) (hD : IsAlexandrovClosed S D)
    (𝔽 : Type v) [Field 𝔽] (k : ℕ) :
    (relativeMayerVietorisMiddleComplex S hC hD 𝔽).d (k + 1) k =
      eqToHom (relativeMayerVietorisMiddleComplex_X S hC hD 𝔽 (k + 1)) ≫
        ModuleCat.ofHom
          (LinearMap.prodMap (relativeBoundary S hC 𝔽 k) (relativeBoundary S hD 𝔽 k)) ≫
        eqToHom (relativeMayerVietorisMiddleComplex_X S hC hD 𝔽 k).symm := by
  simp only [relativeMayerVietorisMiddleComplex, ChainComplex.of_d]
  rfl

private noncomputable def mvF₀ (S : AbstractSimplicialComplex V)
    {C D : Set (Finset V)} (hC : IsAlexandrovClosed S C) (hD : IsAlexandrovClosed S D)
    (𝔽 : Type v) [Field 𝔽] (k : ℕ) :
    RelativeChain S (C ∩ D) 𝔽 k →ₗ[𝔽] RelativeChain S C 𝔽 k × RelativeChain S D 𝔽 k :=
  LinearMap.prod
    ((relativeChainMapOfSubcomplexLE S (hC.inter hD) hC Set.inter_subset_left 𝔽).f k).hom
    ((relativeChainMapOfSubcomplexLE S (hC.inter hD) hD Set.inter_subset_right 𝔽).f k).hom

private theorem mvF₀_apply (S : AbstractSimplicialComplex V)
    {C D : Set (Finset V)} (hC : IsAlexandrovClosed S C) (hD : IsAlexandrovClosed S D)
    (𝔽 : Type v) [Field 𝔽] (k : ℕ) (x : TauCeti.OrderedSimplicialChain S 𝔽 k) :
    mvF₀ S hC hD 𝔽 k (Submodule.Quotient.mk x) =
      (Submodule.Quotient.mk x, Submodule.Quotient.mk x) :=
  rfl

private noncomputable def mvG₀ (S : AbstractSimplicialComplex V)
    {C D : Set (Finset V)} (hC : IsAlexandrovClosed S C) (hD : IsAlexandrovClosed S D)
    (𝔽 : Type v) [Field 𝔽] (k : ℕ) :
    RelativeChain S C 𝔽 k × RelativeChain S D 𝔽 k →ₗ[𝔽] RelativeChain S (C ∪ D) 𝔽 k :=
  LinearMap.coprod
    ((relativeChainMapOfSubcomplexLE S hC (hC.union hD) Set.subset_union_left 𝔽).f k).hom
    (-((relativeChainMapOfSubcomplexLE S hD (hC.union hD)
      Set.subset_union_right 𝔽).f k).hom)

private theorem mvG₀_apply (S : AbstractSimplicialComplex V)
    {C D : Set (Finset V)} (hC : IsAlexandrovClosed S C) (hD : IsAlexandrovClosed S D)
    (𝔽 : Type v) [Field 𝔽] (k : ℕ)
    (x₁ x₂ : TauCeti.OrderedSimplicialChain S 𝔽 k) :
    mvG₀ S hC hD 𝔽 k (Submodule.Quotient.mk x₁, Submodule.Quotient.mk x₂) =
      Submodule.Quotient.mk (x₁ - x₂) := by
  exact (sub_eq_add_neg
    (Submodule.Quotient.mk x₁ : RelativeChain S (C ∪ D) 𝔽 k)
    (Submodule.Quotient.mk x₂)).symm

/-- Relative Mayer-Vietoris short exact sequence of chain complexes for two closed subcomplexes
`C, D ⊆ S` (Appendix B.2, Eq. 6):
`0 → C_•(S, C ∩ D) → C_•(S, C) ⊕ C_•(S, D) → C_•(S, C ∪ D) → 0`. -/
noncomputable def relativeMayerVietorisShortComplex (S : AbstractSimplicialComplex V)
    {C D : Set (Finset V)} (hC : IsAlexandrovClosed S C) (hD : IsAlexandrovClosed S D)
    (𝔽 : Type v) [Field 𝔽] :
    ShortComplex (ChainComplex (ModuleCat.{max u v} 𝔽) ℕ) :=
  ShortComplex.mk
    (X₁ := relativeChainComplex S (hC.inter hD) 𝔽)
    (X₂ := relativeMayerVietorisMiddleComplex S hC hD 𝔽)
    (X₃ := relativeChainComplex S (hC.union hD) 𝔽)
    (ChainComplex.ofHom
      (fun k => eqToHom (relativeChainComplex_X S (hC.inter hD) 𝔽 k) ≫
        ModuleCat.ofHom (mvF₀ S hC hD 𝔽 k) ≫
        eqToHom (relativeMayerVietorisMiddleComplex_X S hC hD 𝔽 k).symm)
      fun _ => by
        simp only [relativeChainComplex_d, relativeMayerVietorisMiddleComplex_d, Category.assoc,
          eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        apply ModuleCat.hom_ext
        ext q
        obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
        rfl)
    (ChainComplex.ofHom
      (fun k => eqToHom (relativeMayerVietorisMiddleComplex_X S hC hD 𝔽 k) ≫
        ModuleCat.ofHom (mvG₀ S hC hD 𝔽 k) ≫
        eqToHom (relativeChainComplex_X S (hC.union hD) 𝔽 k).symm)
      fun k => by
        simp only [relativeChainComplex_d, relativeMayerVietorisMiddleComplex_d, Category.assoc,
          eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        apply ModuleCat.hom_ext
        ext ⟨q₁, q₂⟩
        obtain ⟨x₁, rfl⟩ := Submodule.mkQ_surjective _ q₁
        obtain ⟨x₂, rfl⟩ := Submodule.mkQ_surjective _ q₂
        simp only [ModuleCat.hom_comp, LinearMap.coe_comp]
        exact congrArg Submodule.Quotient.mk (by simp [map_add, map_neg]))
    (by
      refine HomologicalComplex.hom_ext _ _ fun k => ?_
      rw [HomologicalComplex.comp_f, HomologicalComplex.zero_f]
      refine ModuleCat.hom_ext (LinearMap.ext fun q => ?_)
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (faceSupportedChains S (C ∩ D) 𝔽 k) q
      change mvG₀ S hC hD 𝔽 k (mvF₀ S hC hD 𝔽 k (Submodule.Quotient.mk x)) = 0
      rw [mvF₀_apply, mvG₀_apply, sub_self, Submodule.Quotient.mk_zero])

theorem relativeMayerVietoris_shortExact (S : AbstractSimplicialComplex V)
    {C D : Set (Finset V)} (hC : IsAlexandrovClosed S C) (hD : IsAlexandrovClosed S D)
    (𝔽 : Type v) [Field 𝔽] :
    (relativeMayerVietorisShortComplex S hC hD 𝔽).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun k => ?_
  let sc := (relativeMayerVietorisShortComplex S hC hD 𝔽).map
    (HomologicalComplex.eval (ModuleCat.{max u v} 𝔽) (ComplexShape.down ℕ) k)
  let f₀ := mvF₀ S hC hD 𝔽 k
  let g₀ := mvG₀ S hC hD 𝔽 k
  refine moduleCat_shortExact_of_inj_surj_exact ?_ ?_ ?_
  · dsimp [sc, relativeMayerVietorisShortComplex, ChainComplex.ofHom]
    intro q₁ q₂ heq
    have heq' : f₀ ((eqToHom (relativeChainComplex_X S (hC.inter hD) 𝔽 k)).hom q₁) =
        f₀ ((eqToHom (relativeChainComplex_X S (hC.inter hD) 𝔽 k)).hom q₂) := heq
    apply (ConcreteCategory.bijective_of_isIso
      (eqToHom (relativeChainComplex_X S (hC.inter hD) 𝔽 k))).1
    generalize (eqToHom (relativeChainComplex_X S (hC.inter hD) 𝔽 k)).hom q₁ = r₁ at heq' ⊢
    generalize (eqToHom (relativeChainComplex_X S (hC.inter hD) 𝔽 k)).hom q₂ = r₂ at heq' ⊢
    obtain ⟨x₁, rfl⟩ := Submodule.mkQ_surjective _ r₁
    obtain ⟨x₂, rfl⟩ := Submodule.mkQ_surjective _ r₂
    have h1 : (Submodule.Quotient.mk x₁ : RelativeChain S C 𝔽 k) = Submodule.Quotient.mk x₂ :=
      congrArg Prod.fst heq'
    have h2 : (Submodule.Quotient.mk x₁ : RelativeChain S D 𝔽 k) = Submodule.Quotient.mk x₂ :=
      congrArg Prod.snd heq'
    rw [Submodule.Quotient.eq] at h1 h2
    change (Submodule.Quotient.mk x₁ : RelativeChain S (C ∩ D) 𝔽 k) = Submodule.Quotient.mk x₂
    rw [Submodule.Quotient.eq, faceSupportedChains_inter]
    exact ⟨h1, h2⟩
  · dsimp [sc, relativeMayerVietorisShortComplex, ChainComplex.ofHom]
    intro q
    let r : RelativeChain S (C ∪ D) 𝔽 k :=
      (eqToHom (relativeChainComplex_X S (hC.union hD) 𝔽 k)).hom q
    have hr : ∃ p : RelativeChain S C 𝔽 k × RelativeChain S D 𝔽 k, g₀ p = r := by
      obtain ⟨x, hx⟩ := Submodule.mkQ_surjective _ r
      rw [← hx]
      refine ⟨(Submodule.Quotient.mk x, 0), ?_⟩
      change mvG₀ S hC hD 𝔽 k (Submodule.Quotient.mk x, Submodule.Quotient.mk 0) =
        Submodule.Quotient.mk x
      rw [mvG₀_apply, sub_zero]
    obtain ⟨p, hp⟩ := hr
    exact ⟨p, hp⟩
  · refine Submodule.ext fun p => ?_
    dsimp [sc, relativeMayerVietorisShortComplex, ChainComplex.ofHom] at p ⊢
    change (eqToHom (relativeChainComplex_X S (hC.union hD) 𝔽 k).symm).hom (g₀ p) = 0 ↔
      ∃ q, f₀ ((eqToHom (relativeChainComplex_X S (hC.inter hD) 𝔽 k)).hom q) = p
    have hker0 : (eqToHom (relativeChainComplex_X S (hC.union hD) 𝔽 k).symm).hom (g₀ p) = 0 ↔
        g₀ p = 0 :=
      (LinearEquiv.ofBijective _ (ConcreteCategory.bijective_of_isIso
        (eqToHom (relativeChainComplex_X S (hC.union hD) 𝔽 k).symm))).map_eq_zero_iff
    rw [hker0]
    rcases p with ⟨r₁, r₂⟩
    obtain ⟨x₁, rfl⟩ := Submodule.mkQ_surjective _ r₁
    obtain ⟨x₂, rfl⟩ := Submodule.mkQ_surjective _ r₂
    simp only [Submodule.mkQ_apply]
    rw [mvG₀_apply, Submodule.Quotient.mk_eq_zero]
    constructor
    · intro hdiff
      have hsub : x₁ - x₂ ∈ faceSupportedChains S C 𝔽 k ⊔ faceSupportedChains S D 𝔽 k := by
        rw [← faceSupportedChains_union]
        exact hdiff
      rcases Submodule.mem_sup.mp hsub with ⟨c, hc, d, hd, hcd⟩
      refine ⟨(eqToHom (relativeChainComplex_X S (hC.inter hD) 𝔽 k).symm).hom
        (Submodule.Quotient.mk (x₁ - c)), Prod.ext ?_ ?_⟩
      · have hcancel : (eqToHom (relativeChainComplex_X S (hC.inter hD) 𝔽 k)).hom
            ((eqToHom (relativeChainComplex_X S (hC.inter hD) 𝔽 k).symm).hom
              (Submodule.Quotient.mk (x₁ - c))) = Submodule.Quotient.mk (x₁ - c) := by
          simp only [← ConcreteCategory.comp_apply, eqToHom_trans, eqToHom_refl]
          rfl
        rw [hcancel, mvF₀_apply, Submodule.Quotient.eq]
        simpa [sub_sub_cancel] using hc
      · have hcancel : (eqToHom (relativeChainComplex_X S (hC.inter hD) 𝔽 k)).hom
            ((eqToHom (relativeChainComplex_X S (hC.inter hD) 𝔽 k).symm).hom
              (Submodule.Quotient.mk (x₁ - c))) = Submodule.Quotient.mk (x₁ - c) := by
          simp only [← ConcreteCategory.comp_apply, eqToHom_trans, eqToHom_refl]
          rfl
        rw [hcancel, mvF₀_apply, Submodule.Quotient.eq]
        have heq : x₁ - c - x₂ = d := by
          calc x₁ - c - x₂ = (x₁ - x₂) - c := by abel
            _ = (c + d) - c := by rw [← hcd]
            _ = d := by abel
        rw [heq]
        exact hd
    · rintro ⟨q, hq⟩
      have hq₁ := congrArg Prod.fst hq
      have hq₂ := congrArg Prod.snd hq
      generalize (eqToHom (relativeChainComplex_X S (hC.inter hD) 𝔽 k)).hom q = r at hq₁ hq₂
      obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ r
      dsimp only [f₀] at hq₁ hq₂
      simp only [Submodule.mkQ_apply, mvF₀_apply, Submodule.Quotient.eq] at hq₁ hq₂
      rw [faceSupportedChains_union]
      have hdecomp : x₁ - x₂ = -(z - x₁) + (z - x₂) := by abel
      rw [hdecomp]
      exact Submodule.add_mem_sup (Submodule.neg_mem _ hq₁) hq₂

/-- Long exact sequence of relative Mayer–Vietoris homology (Appendix B.2, Eq. 6):
exactness at `H_k(S, C) ⊕ H_k(S, D)`, `H_k(S, C ∪ D)`, and `H_k(S, C ∩ D)`. -/
theorem relativeMayerVietorisLES_exact (S : AbstractSimplicialComplex V)
    {C D : Set (Finset V)} (hC : IsAlexandrovClosed S C) (hD : IsAlexandrovClosed S D)
    (𝔽 : Type v) [Field 𝔽] (k : ℕ) :
    (ShortComplex.mk
      (HomologicalComplex.homologyMap (relativeMayerVietorisShortComplex S hC hD 𝔽).f k)
      (HomologicalComplex.homologyMap (relativeMayerVietorisShortComplex S hC hD 𝔽).g k)
      (by
        rw [← HomologicalComplex.homologyMap_comp,
          (relativeMayerVietorisShortComplex S hC hD 𝔽).zero,
          HomologicalComplex.homologyMap_zero])).Exact ∧
    (ShortComplex.mk
      (HomologicalComplex.homologyMap (relativeMayerVietorisShortComplex S hC hD 𝔽).g (k + 1))
      ((relativeMayerVietoris_shortExact S hC hD 𝔽).δ (k + 1) k rfl)
      (ShortComplex.ShortExact.comp_δ (relativeMayerVietoris_shortExact S hC hD 𝔽)
        (k + 1) k rfl)).Exact ∧
    (ShortComplex.mk
      ((relativeMayerVietoris_shortExact S hC hD 𝔽).δ (k + 1) k rfl)
      (HomologicalComplex.homologyMap (relativeMayerVietorisShortComplex S hC hD 𝔽).f k)
      (ShortComplex.ShortExact.δ_comp (relativeMayerVietoris_shortExact S hC hD 𝔽)
        (k + 1) k rfl)).Exact := by
  have hS := relativeMayerVietoris_shortExact S hC hD 𝔽
  exact ⟨hS.homology_exact₂ k, hS.homology_exact₃ (k + 1) k rfl, hS.homology_exact₁ (k + 1) k rfl⟩

/-- Helper chain isomorphism `C_•(S, B₁; 𝔽) ≅ C_•(S, B₂; 𝔽)` for equal closed subsets `B₁ = B₂`. -/
private noncomputable def relativeChainIsoOfEq (S : AbstractSimplicialComplex V)
    {B₁ B₂ : Set (Finset V)} (hB₁ : IsAlexandrovClosed S B₁) (hB₂ : IsAlexandrovClosed S B₂)
    (heq : B₁ = B₂) (𝔽 : Type v) [Field 𝔽] :
    relativeChainComplex S hB₁ 𝔽 ≅ relativeChainComplex S hB₂ 𝔽 := by
  subst heq
  exact Iso.refl _

private theorem relativeChainIsoOfEq_hom_f_apply (S : AbstractSimplicialComplex V)
    {B₁ B₂ : Set (Finset V)} (hB₁ : IsAlexandrovClosed S B₁) (hB₂ : IsAlexandrovClosed S B₂)
    (heq : B₁ = B₂) (𝔽 : Type v) [Field 𝔽] (m : ℕ)
    (x : TauCeti.OrderedSimplicialChain S 𝔽 m) :
    ((relativeChainIsoOfEq S hB₁ hB₂ heq 𝔽).hom.f m).hom
      (Submodule.Quotient.mk x : RelativeChain S B₁ 𝔽 m) =
    (Submodule.Quotient.mk x : RelativeChain S B₂ 𝔽 m) := by
  subst heq
  rfl

private theorem relativeChainIsoOfEq_inv_f_apply (S : AbstractSimplicialComplex V)
    {B₁ B₂ : Set (Finset V)} (hB₁ : IsAlexandrovClosed S B₁) (hB₂ : IsAlexandrovClosed S B₂)
    (heq : B₁ = B₂) (𝔽 : Type v) [Field 𝔽] (m : ℕ)
    (x : TauCeti.OrderedSimplicialChain S 𝔽 m) :
    ((relativeChainIsoOfEq S hB₁ hB₂ heq 𝔽).inv.f m).hom
      (Submodule.Quotient.mk x : RelativeChain S B₂ 𝔽 m) =
    (Submodule.Quotient.mk x : RelativeChain S B₁ 𝔽 m) := by
  subst heq
  rfl

/-- The Local Homology Sheaf Mayer-Vietoris exact sequence (Section 2, Eq. 1) for two
Alexandrov-open subsets `U, W ⊆ S`:
`ℋ_k(U ∪ W) →^{(i_*, j_*)} ℋ_k(U) ⊕ ℋ_k(W) →^{k_* - l_*} ℋ_k(U ∩ W)` is exact, proving the
gluing property of the local homology presheaf `ℋ_k` (Section 2 and Appendix B.2, Proposition 19
of Robinson 2018). -/
theorem localHomologySheaf_exact (S : AbstractSimplicialComplex V)
    {U W : Set (Finset V)} (hU : IsAlexandrovOpen S U) (hW : IsAlexandrovOpen S W)
    (𝔽 : Type v) [Field 𝔽] (k : ℕ) :
    Function.Exact
      (fun x : LocalHomologySpace S (hU.union hW) 𝔽 k =>
        (localHomologyRestriction S hU (hU.union hW) Set.subset_union_left 𝔽 k x,
         localHomologyRestriction S hW (hU.union hW) Set.subset_union_right 𝔽 k x))
      (fun p : LocalHomologySpace S hU 𝔽 k × LocalHomologySpace S hW 𝔽 k =>
        localHomologyRestriction S (hU.inter hW) hU Set.inter_subset_left 𝔽 k p.1 -
          localHomologyRestriction S (hU.inter hW) hW Set.inter_subset_right 𝔽 k p.2) := by
  let hC : IsAlexandrovClosed S (S.faces \ U) := (isAlexandrovOpen_iff_compl_closed hU.1).mp hU
  let hD : IsAlexandrovClosed S (S.faces \ W) := (isAlexandrovOpen_iff_compl_closed hW.1).mp hW
  let hCUW : IsAlexandrovClosed S (S.faces \ (U ∪ W)) :=
    (isAlexandrovOpen_iff_compl_closed (hU.union hW).1).mp (hU.union hW)
  let hCUIW : IsAlexandrovClosed S (S.faces \ (U ∩ W)) :=
    (isAlexandrovOpen_iff_compl_closed (hU.inter hW).1).mp (hU.inter hW)
  have hhex := (relativeMayerVietoris_shortExact S hC hD 𝔽).homology_exact₂ k
  rw [ShortComplex.moduleCat_exact_iff] at hhex
  dsimp [relativeMayerVietorisShortComplex] at hhex
  let eInter : RelativeSimplicialHomology S hCUW 𝔽 k ≅
      RelativeSimplicialHomology S (hC.inter hD) 𝔽 k :=
    HomologicalComplex.homologyMapIso
      (relativeChainIsoOfEq S hCUW (hC.inter hD) (faces_diff_union S U W) 𝔽) k
  let eUnion : RelativeSimplicialHomology S (hC.union hD) 𝔽 k ≅
      RelativeSimplicialHomology S hCUIW 𝔽 k :=
    HomologicalComplex.homologyMapIso
      (relativeChainIsoOfEq S (hC.union hD) hCUIW Set.sdiff_inter.symm 𝔽) k
  let mvF : relativeChainComplex S (hC.inter hD) 𝔽 ⟶ relativeMayerVietorisMiddleComplex S hC hD 𝔽 :=
    (relativeMayerVietorisShortComplex S hC hD 𝔽).f
  let mvG : relativeMayerVietorisMiddleComplex S hC hD 𝔽 ⟶ relativeChainComplex S (hC.union hD) 𝔽 :=
    (relativeMayerVietorisShortComplex S hC hD 𝔽).g
  have hhexMid :
      ∀ m : ↑(HomologicalComplex.homology (relativeMayerVietorisMiddleComplex S hC hD 𝔽) k),
      (HomologicalComplex.homologyMap mvG k) m = 0 →
      ∃ z : RelativeSimplicialHomology S (hC.inter hD) 𝔽 k,
        (HomologicalComplex.homologyMap mvF k) z = m :=
    fun m hm => hhex m hm
  let inlChain : relativeChainComplex S hC 𝔽 ⟶ relativeMayerVietorisMiddleComplex S hC hD 𝔽 :=
    ChainComplex.ofHom
      (fun m => eqToHom (relativeChainComplex_X S hC 𝔽 m) ≫
        ModuleCat.ofHom (LinearMap.inl 𝔽 (RelativeChain S (S.faces \ U) 𝔽 m)
          (RelativeChain S (S.faces \ W) 𝔽 m)) ≫
        eqToHom (relativeMayerVietorisMiddleComplex_X S hC hD 𝔽 m).symm)
      fun _ => by
        simp only [relativeChainComplex_d, relativeMayerVietorisMiddleComplex_d, Category.assoc,
          eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        rw [← Category.assoc (ModuleCat.ofHom _), ← ModuleCat.ofHom_comp,
          ← Category.assoc (ModuleCat.ofHom _), ← ModuleCat.ofHom_comp]
        congr 2
        refine congrArg ModuleCat.ofHom (LinearMap.ext fun q => ?_)
        obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
        simp [LinearMap.prodMap_apply]
  let inrChain : relativeChainComplex S hD 𝔽 ⟶ relativeMayerVietorisMiddleComplex S hC hD 𝔽 :=
    ChainComplex.ofHom
      (fun m => eqToHom (relativeChainComplex_X S hD 𝔽 m) ≫
        ModuleCat.ofHom (LinearMap.inr 𝔽 (RelativeChain S (S.faces \ U) 𝔽 m)
          (RelativeChain S (S.faces \ W) 𝔽 m)) ≫
        eqToHom (relativeMayerVietorisMiddleComplex_X S hC hD 𝔽 m).symm)
      fun _ => by
        simp only [relativeChainComplex_d, relativeMayerVietorisMiddleComplex_d, Category.assoc,
          eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        rw [← Category.assoc (ModuleCat.ofHom _), ← ModuleCat.ofHom_comp,
          ← Category.assoc (ModuleCat.ofHom _), ← ModuleCat.ofHom_comp]
        congr 2
        refine congrArg ModuleCat.ofHom (LinearMap.ext fun q => ?_)
        obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
        simp [LinearMap.prodMap_apply]
  let fstChain : relativeMayerVietorisMiddleComplex S hC hD 𝔽 ⟶ relativeChainComplex S hC 𝔽 :=
    ChainComplex.ofHom
      (fun m => eqToHom (relativeMayerVietorisMiddleComplex_X S hC hD 𝔽 m) ≫
        ModuleCat.ofHom (LinearMap.fst 𝔽 (RelativeChain S (S.faces \ U) 𝔽 m)
          (RelativeChain S (S.faces \ W) 𝔽 m)) ≫
        eqToHom (relativeChainComplex_X S hC 𝔽 m).symm)
      fun _ => by
        simp only [relativeChainComplex_d, relativeMayerVietorisMiddleComplex_d, Category.assoc,
          eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        refine ModuleCat.hom_ext (LinearMap.ext fun ⟨q₁, q₂⟩ => ?_)
        obtain ⟨x₁, rfl⟩ := Submodule.mkQ_surjective _ q₁
        obtain ⟨x₂, rfl⟩ := Submodule.mkQ_surjective _ q₂
        rfl
  let sndChain : relativeMayerVietorisMiddleComplex S hC hD 𝔽 ⟶ relativeChainComplex S hD 𝔽 :=
    ChainComplex.ofHom
      (fun m => eqToHom (relativeMayerVietorisMiddleComplex_X S hC hD 𝔽 m) ≫
        ModuleCat.ofHom (LinearMap.snd 𝔽 (RelativeChain S (S.faces \ U) 𝔽 m)
          (RelativeChain S (S.faces \ W) 𝔽 m)) ≫
        eqToHom (relativeChainComplex_X S hD 𝔽 m).symm)
      fun _ => by
        simp only [relativeChainComplex_d, relativeMayerVietorisMiddleComplex_d, Category.assoc,
          eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        refine ModuleCat.hom_ext (LinearMap.ext fun ⟨q₁, q₂⟩ => ?_)
        obtain ⟨x₁, rfl⟩ := Submodule.mkQ_surjective _ q₁
        obtain ⟨x₂, rfl⟩ := Submodule.mkQ_surjective _ q₂
        rfl
  intro ⟨y₁, y₂⟩
  constructor
  · intro hzero
    have hker : (HomologicalComplex.homologyMap mvG k)
        ((HomologicalComplex.homologyMap inlChain k) y₁ +
         (HomologicalComplex.homologyMap inrChain k) y₂) = 0 := by
      apply (ConcreteCategory.bijective_of_isIso eUnion.hom).1
      rw [map_zero, map_add, map_add]
      have hchain1 : inlChain ≫ mvG ≫
          (relativeChainIsoOfEq S (hC.union hD) hCUIW Set.sdiff_inter.symm 𝔽).hom =
          relativeChainMapOfSubcomplexLE S hC hCUIW
            (Set.sdiff_subset_sdiff_right Set.inter_subset_left) 𝔽 := by
        refine HomologicalComplex.hom_ext _ _ fun m => ?_
        refine ModuleCat.hom_ext (LinearMap.ext fun q => ?_)
        obtain ⟨x, hx⟩ := Submodule.mkQ_surjective _
          ((eqToHom (relativeChainComplex_X S hC 𝔽 m)).hom q)
        have hq : q = (eqToHom (relativeChainComplex_X S hC 𝔽 m).symm).hom
            (Submodule.Quotient.mk x) := by
          apply (ConcreteCategory.bijective_of_isIso
            (eqToHom (relativeChainComplex_X S hC 𝔽 m))).1
          rw [← hx]
          simp only [← ConcreteCategory.comp_apply, eqToHom_trans, eqToHom_refl]
          rfl
        rw [hq, ← Category.assoc inlChain mvG, HomologicalComplex.comp_f]
        simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply]
        have hinner : ((inlChain ≫ mvG).f m).hom
            ((eqToHom (relativeChainComplex_X S hC 𝔽 m).symm).hom (Submodule.Quotient.mk x)) =
            (Submodule.Quotient.mk x : RelativeChain S ((S.faces \ U) ∪ (S.faces \ W)) 𝔽 m) := by
          simp only [HomologicalComplex.comp_f, mvG, relativeMayerVietorisShortComplex, inlChain,
            ChainComplex.ofHom, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
            Category.id_comp, ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply,
            ModuleCat.hom_ofHom]
          change mvG₀ S hC hD 𝔽 m (Submodule.Quotient.mk x, Submodule.Quotient.mk 0) =
            Submodule.Quotient.mk x
          rw [mvG₀_apply, sub_zero]
        rw [hinner]
        exact congrArg (eqToHom (relativeChainComplex_X S hCUIW 𝔽 m).symm).hom
          (relativeChainIsoOfEq_hom_f_apply S (hC.union hD) hCUIW Set.sdiff_inter.symm 𝔽 m x)
      have hid1 : eUnion.hom ((HomologicalComplex.homologyMap mvG k)
          ((HomologicalComplex.homologyMap inlChain k) y₁)) =
          localHomologyRestriction S (hU.inter hW) hU Set.inter_subset_left 𝔽 k y₁ := by
        simp only [localHomologyRestriction, eUnion, HomologicalComplex.homologyMapIso_hom,
          ← ConcreteCategory.comp_apply, Category.assoc, ← HomologicalComplex.homologyMap_comp,
          hchain1]
      have hchain2 : inrChain ≫ mvG ≫
          (relativeChainIsoOfEq S (hC.union hD) hCUIW Set.sdiff_inter.symm 𝔽).hom =
          -relativeChainMapOfSubcomplexLE S hD hCUIW
            (Set.sdiff_subset_sdiff_right Set.inter_subset_right) 𝔽 := by
        refine HomologicalComplex.hom_ext _ _ fun m => ?_
        refine ModuleCat.hom_ext (LinearMap.ext fun q => ?_)
        obtain ⟨x, hx⟩ := Submodule.mkQ_surjective _
          ((eqToHom (relativeChainComplex_X S hD 𝔽 m)).hom q)
        have hq : q = (eqToHom (relativeChainComplex_X S hD 𝔽 m).symm).hom
            (Submodule.Quotient.mk x) := by
          apply (ConcreteCategory.bijective_of_isIso
            (eqToHom (relativeChainComplex_X S hD 𝔽 m))).1
          rw [← hx]
          simp only [← ConcreteCategory.comp_apply, eqToHom_trans, eqToHom_refl]
          rfl
        rw [hq, ← Category.assoc inrChain mvG, HomologicalComplex.comp_f]
        simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply]
        have hinner : ((inrChain ≫ mvG).f m).hom
            ((eqToHom (relativeChainComplex_X S hD 𝔽 m).symm).hom (Submodule.Quotient.mk x)) =
            (eqToHom (relativeChainComplex_X S (hC.union hD) 𝔽 m).symm).hom
              (-Submodule.Quotient.mk x) := by
          simp only [HomologicalComplex.comp_f, mvG, relativeMayerVietorisShortComplex, inrChain,
            ChainComplex.ofHom, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
            Category.id_comp, ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply,
            ModuleCat.hom_ofHom, LinearMap.inr_apply]
          have harg : (eqToHom (relativeChainComplex_X S hD 𝔽 m)).hom
              ((eqToHom (relativeChainComplex_X S hD 𝔽 m).symm).hom (Submodule.Quotient.mk x)) =
              Submodule.Quotient.mk x := by
            simp only [← ConcreteCategory.comp_apply, eqToHom_trans, eqToHom_refl]
            rfl
          rw [harg, ← Submodule.Quotient.mk_zero (faceSupportedChains S (S.faces \ U) 𝔽 m),
            mvG₀_apply, zero_sub, Submodule.Quotient.mk_neg]
        rw [hinner, HomologicalComplex.neg_f_apply, ModuleCat.hom_neg, LinearMap.neg_apply,
          map_neg, map_neg]
        congr 1
        exact relativeChainIsoOfEq_hom_f_apply S (hC.union hD) hCUIW Set.sdiff_inter.symm 𝔽 m x
      have hid2 : eUnion.hom ((HomologicalComplex.homologyMap mvG k)
          ((HomologicalComplex.homologyMap inrChain k) y₂)) =
          -localHomologyRestriction S (hU.inter hW) hW Set.inter_subset_right 𝔽 k y₂ := by
        simp only [localHomologyRestriction, eUnion, HomologicalComplex.homologyMapIso_hom,
          ← ConcreteCategory.comp_apply, Category.assoc, ← HomologicalComplex.homologyMap_comp,
          hchain2, HomologicalComplex.homologyMap_neg]
        rfl
      rw [hid1, hid2, ← sub_eq_add_neg]
      exact hzero
    obtain ⟨z, hz⟩ := hhexMid _ hker
    refine ⟨eInter.inv z, Prod.ext ?_ ?_⟩
    · have hf1 := congrArg (HomologicalComplex.homologyMap fstChain k) hz
      have hfst_id : HomologicalComplex.homologyMap fstChain k
          ((HomologicalComplex.homologyMap inlChain k) y₁ +
           (HomologicalComplex.homologyMap inrChain k) y₂) = y₁ := by
        rw [map_add, ← ConcreteCategory.comp_apply, ← HomologicalComplex.homologyMap_comp,
          ← ConcreteCategory.comp_apply, ← HomologicalComplex.homologyMap_comp]
        have hc1 : inlChain ≫ fstChain = 𝟙 _ := by
          refine HomologicalComplex.hom_ext _ _ fun m => ?_
          rw [HomologicalComplex.comp_f, HomologicalComplex.id_f]
          refine ModuleCat.hom_ext (LinearMap.ext fun q => ?_)
          obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
          rfl
        have hc2 : inrChain ≫ fstChain = 0 := by
          refine HomologicalComplex.hom_ext _ _ fun m => ?_
          rw [HomologicalComplex.comp_f, HomologicalComplex.zero_f]
          refine ModuleCat.hom_ext (LinearMap.ext fun q => ?_)
          obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
          rfl
        rw [hc1, HomologicalComplex.homologyMap_id, hc2, HomologicalComplex.homologyMap_zero]
        simp
      rw [hfst_id] at hf1
      have hchain3 : (relativeChainIsoOfEq S hCUW (hC.inter hD) (faces_diff_union S U W) 𝔽).inv ≫
          relativeChainMapOfSubcomplexLE S hCUW hC
            (Set.sdiff_subset_sdiff_right Set.subset_union_left) 𝔽 =
          mvF ≫ fstChain := by
        refine HomologicalComplex.hom_ext _ _ fun m => ?_
        refine ModuleCat.hom_ext (LinearMap.ext fun q => ?_)
        obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
        simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.coe_comp]
        dsimp only [Function.comp_apply, mvF, relativeMayerVietorisShortComplex, fstChain,
          ChainComplex.ofHom]
        change (Submodule.mapQ _ _ LinearMap.id
            (faceSupportedChains_mono (Set.sdiff_subset_sdiff_right Set.subset_union_left) 𝔽 m))
            (((relativeChainIsoOfEq S hCUW (hC.inter hD) (faces_diff_union S U W) 𝔽).inv.f m).hom
              (Submodule.Quotient.mk x)) =
          (Submodule.Quotient.mk x : RelativeChain S (S.faces \ U) 𝔽 m)
        rw [relativeChainIsoOfEq_inv_f_apply]
        rfl
      simp only [localHomologyRestriction, eInter, HomologicalComplex.homologyMapIso_inv,
        ← ConcreteCategory.comp_apply, ← HomologicalComplex.homologyMap_comp,
        hchain3] at hf1 ⊢
      exact hf1
    · have hf2 := congrArg (HomologicalComplex.homologyMap sndChain k) hz
      have hsnd_id : HomologicalComplex.homologyMap sndChain k
          ((HomologicalComplex.homologyMap inlChain k) y₁ +
           (HomologicalComplex.homologyMap inrChain k) y₂) = y₂ := by
        rw [map_add, ← ConcreteCategory.comp_apply, ← HomologicalComplex.homologyMap_comp,
          ← ConcreteCategory.comp_apply, ← HomologicalComplex.homologyMap_comp]
        have hc1 : inlChain ≫ sndChain = 0 := by
          refine HomologicalComplex.hom_ext _ _ fun m => ?_
          rw [HomologicalComplex.comp_f, HomologicalComplex.zero_f]
          refine ModuleCat.hom_ext (LinearMap.ext fun q => ?_)
          obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
          rfl
        have hc2 : inrChain ≫ sndChain = 𝟙 _ := by
          refine HomologicalComplex.hom_ext _ _ fun m => ?_
          rw [HomologicalComplex.comp_f, HomologicalComplex.id_f]
          refine ModuleCat.hom_ext (LinearMap.ext fun q => ?_)
          obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
          rfl
        rw [hc1, HomologicalComplex.homologyMap_zero, hc2, HomologicalComplex.homologyMap_id]
        simp
      rw [hsnd_id] at hf2
      have hchain4 : (relativeChainIsoOfEq S hCUW (hC.inter hD) (faces_diff_union S U W) 𝔽).inv ≫
          relativeChainMapOfSubcomplexLE S hCUW hD
            (Set.sdiff_subset_sdiff_right Set.subset_union_right) 𝔽 =
          mvF ≫ sndChain := by
        refine HomologicalComplex.hom_ext _ _ fun m => ?_
        refine ModuleCat.hom_ext (LinearMap.ext fun q => ?_)
        obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
        simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.coe_comp]
        dsimp only [Function.comp_apply, mvF, relativeMayerVietorisShortComplex, sndChain,
          ChainComplex.ofHom]
        change (Submodule.mapQ _ _ LinearMap.id
            (faceSupportedChains_mono (Set.sdiff_subset_sdiff_right Set.subset_union_right) 𝔽 m))
            (((relativeChainIsoOfEq S hCUW (hC.inter hD) (faces_diff_union S U W) 𝔽).inv.f m).hom
              (Submodule.Quotient.mk x)) =
          (Submodule.Quotient.mk x : RelativeChain S (S.faces \ W) 𝔽 m)
        rw [relativeChainIsoOfEq_inv_f_apply]
        rfl
      simp only [localHomologyRestriction, eInter, HomologicalComplex.homologyMapIso_inv,
        ← ConcreteCategory.comp_apply, ← HomologicalComplex.homologyMap_comp,
        hchain4] at hf2 ⊢
      exact hf2
  · rintro ⟨x, rfl, rfl⟩
    have h1 := congrArg (fun f => f x) (localHomologyRestriction_comp S
      (hU.inter hW) hU (hU.union hW) Set.inter_subset_left Set.subset_union_left 𝔽 k)
    have h2 := congrArg (fun f => f x) (localHomologyRestriction_comp S
      (hU.inter hW) hW (hU.union hW) Set.inter_subset_right Set.subset_union_right 𝔽 k)
    simp only [ConcreteCategory.comp_apply] at h1 h2
    dsimp only
    rw [h1, h2, sub_self]

end LocalHomologySheafAndMayerVietoris

end Papers.arxiv_2311_10156
