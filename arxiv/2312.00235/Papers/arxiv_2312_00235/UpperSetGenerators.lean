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

public import Papers.arxiv_2312_00235.Cofiltrations
public import Papers.arxiv_2312_00235.UpperSetCharacterization

/-!
# Upper-Set Generators of 1-Dimensional Persistent Homology

This module formalizes Section 6 (`\label{sect:gen-h1}`, lines 999–1061) and Theorem 1.3
(lines 135–138) of Fritz Grimpen and Anastasios Stefanou, *Cofiltrations of spanning trees in
multiparameter persistent homology* (`arXiv:2312.00235v2`,
<https://arxiv.org/abs/2312.00235v2>).

## Main declarations

- **Fundamental cycles and representative persistent sets (`Definition 6.1`)**:
  - `Papers.arxiv_2312_00235.fundamentalCycle`: the unique `1`-cycle
    `j_q⁻¹(σ + C_1(T^q)) ∈ Z_1(X^q; k)` corresponding to an edge `σ ∈ X^q \ T^q`.
  - `Papers.arxiv_2312_00235.CofiltrationEdge`: subtype of `1`-simplices belonging to
    `⋃_{q ∈ Q} (X^q ⊟_1 T^q)`.
  - `Papers.arxiv_2312_00235.RepresentativeCycle`,
    `Papers.arxiv_2312_00235.representativePersistentSet`: the persistent set
    `ℬ_σ : Q ⥤ Type u` whose value at `q` consists of the forward images in `Z_1(X^q; k)` of
    fundamental cycles of `σ` born at indices `q' ≤ q` with `σ ∈ X^{q'} \ T^{q'}`.
  - `Papers.arxiv_2312_00235.isUpperSetDecomposable_free_representativePersistentSet`:
    upper-set decomposability of `k_Q(ℬ_σ)` via the injective cocone into `1`-chains on `⨆ q, X^q`.
- **Associated upper-set precover (`Definition 6.3`, `Remark 6.4`, `Theorem 6.5` /
  `\label{thm:gen-h1}`)**:
  - `Papers.arxiv_2312_00235.associatedUpperSetPrecover`,
    `Papers.arxiv_2312_00235.associatedUpperSetPrecoverIsoFreeSigma`: the persistence module
    `u_T(X) = ∐_{σ} k_Q(ℬ_σ) : Q ⥤ ModuleCat.{u} k` and its natural isomorphism with
    `k_Q(∐_{σ} ℬ_σ)`.
  - `Papers.arxiv_2312_00235.isUpperSetDecomposable_associatedUpperSetPrecover`:
    `u_T(X)` is upper-set decomposable.
  - `Papers.arxiv_2312_00235.associatedUpperSetPrecoverToCycles`,
    `Papers.arxiv_2312_00235.surjective_associatedUpperSetPrecoverToCycles_app`,
    `Papers.arxiv_2312_00235.epi_associatedUpperSetPrecoverToCycles`: canonical pointwise
    surjective epimorphism `u_T(X) ↠ Z_1(X; k)`.
  - `Papers.arxiv_2312_00235.associatedUpperSetPrecoverToHomology`,
    `Papers.arxiv_2312_00235.surjective_associatedUpperSetPrecoverToHomology_app`,
    `Papers.arxiv_2312_00235.epi_associatedUpperSetPrecoverToHomology`: canonical pointwise
    surjective epimorphism `u_T(X) ↠ H_1(X; k)`.
  - `Papers.arxiv_2312_00235.exists_upperSetDecomposable_epi_cyclePersistenceModule`,
    `Papers.arxiv_2312_00235.exists_upperSetDecomposable_epi_persistentHomologyModule`,
    `Papers.arxiv_2312_00235.exists_upperSetDecomposable_epi_cyclePersistenceModule_of_finite`:
    existence of an upper-set decomposable precover for any filtration of finite simplicial
    complexes over an ordered simplicial complex (or automatically with graded colex order) and an
    integral domain `k`.

## Source correspondence

* `arXiv:2312.00235v2` (`stp.tex`, Section 6 `\label{sect:gen-h1}`,
  lines 999–1061, and Section 1.5, lines 135–138):
  - Lines 1002–1007: `isUpperSetDecomposable_cyclePersistenceModule_of_filtration`.
  - Definition 6.1 & Remark 6.2 (lines 1022–1031): `fundamentalCycle`, `CofiltrationEdge`,
    `RepresentativeCycle`, `representativePersistentSet`.
  - Definition 6.3 & Remark 6.4 (lines 1033–1041): `associatedUpperSetPrecover`,
    `associatedUpperSetPrecoverIsoFreeSigma`.
  - Theorem 6.5 (`\label{thm:gen-h1}`, lines 1043–1061) & Theorem 1.3 (lines 135–138):
    `isUpperSetDecomposable_associatedUpperSetPrecover`,
    `epi_associatedUpperSetPrecoverToCycles`, `epi_associatedUpperSetPrecoverToHomology`,
    `exists_upperSetDecomposable_epi_cyclePersistenceModule`,
    `exists_upperSetDecomposable_epi_persistentHomologyModule`,
    `exists_upperSetDecomposable_epi_cyclePersistenceModule_of_finite`.

## Formalization Notes

None (Remark 6.4, line 1040, cites Lemma 5.1 with the typographical turnstile `U_Q ⊢ k_Q`; the
coproduct-preservation isomorphism `u_T(X) ≅ k_Q(∐_σ ℬ_σ)` holds via the left-adjoint property of
`k_Q` in `freePersistenceModuleAdjunction`).
-/

public section

noncomputable section

namespace Papers.arxiv_2312_00235

open CategoryTheory Limits Finsupp PreAbstractSimplicialComplex

universe u v

section FundamentalCycles

variable {V : Type u} [LinearOrder V]

/-- For a homological spanning tree `T` of `X` over `k` and a `1`-simplex `σ` of `X`,
`fundamentalCycle hT σ` is the unique `1`-cycle `j⁻¹(σ + C_1(T)) ∈ Z_1(X; k)` whose relative
class modulo `C_1(T)` is `σ + C_1(T)`. -/
@[expose] def fundamentalCycle {X T : PreAbstractSimplicialComplex V} {k : Type v} [Ring k]
    (hT : IsHomologicalSpanningTree X k T) (σ : X.Simplex 1) : cycleSubmodule X k 1 :=
  (spanningTreeCycleIso hT).symm (Submodule.Quotient.mk (single σ 1))

/-- Definitional unfolding of `fundamentalCycle`. -/
lemma fundamentalCycle_def {X T : PreAbstractSimplicialComplex V} {k : Type v} [Ring k]
    (hT : IsHomologicalSpanningTree X k T) (σ : X.Simplex 1) :
    fundamentalCycle hT σ = (spanningTreeCycleIso hT).symm (Submodule.Quotient.mk (single σ 1)) :=
  rfl

/-- Applying `spanningTreeCycleIso hT` to `fundamentalCycle hT σ` recovers `σ + C_1(T)`. -/
lemma spanningTreeCycleIso_fundamentalCycle {X T : PreAbstractSimplicialComplex V}
    {k : Type v} [Ring k] (hT : IsHomologicalSpanningTree X k T) (σ : X.Simplex 1) :
    spanningTreeCycleIso hT (fundamentalCycle hT σ) = Submodule.Quotient.mk (single σ 1) :=
  (spanningTreeCycleIso hT).apply_symm_apply _

/-- Every `1`-cycle `z ∈ Z_1(X; k)` lies in the `k`-linear span of the fundamental cycles
`fundamentalCycle hT σ` as `σ` ranges over `1`-simplices of `X` outside `T`. -/
theorem mem_span_fundamentalCycle {X T : PreAbstractSimplicialComplex V} {k : Type v} [Ring k]
    (hT : IsHomologicalSpanningTree X k T) (z : cycleSubmodule X k 1) :
    z ∈ Submodule.span k
      {w : cycleSubmodule X k 1 | ∃ (σ : X.Simplex 1), σ.1 ∉ T ∧ w = fundamentalCycle hT σ} := by
  classical
  have hq : spanningTreeCycleIso hT z ∈ Submodule.span k
      {q : SimplicialChain X k 1 ⧸ subcomplexChainSubmodule hT.le k 1 |
        ∃ (σ : X.Simplex 1), σ.1 ∉ T ∧ q = Submodule.Quotient.mk (single σ 1)} := by
    change Submodule.mkQ (subcomplexChainSubmodule hT.le k 1) z.1 ∈ _
    have hz_sum : z.1 = ∑ σ ∈ z.1.support, z.1 σ • single σ 1 := by
      conv_lhs => rw [← Finsupp.sum_single z.1]
      rw [Finsupp.sum]
      exact Finset.sum_congr rfl fun σ _ ↦ by simp [smul_single]
    rw [hz_sum, map_sum]
    refine Submodule.sum_mem _ fun σ _ ↦ ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    change Submodule.Quotient.mk (single σ 1) ∈ _
    by_cases hσT : σ.1 ∈ T
    · have hzero : (Submodule.Quotient.mk (single σ 1) :
          SimplicialChain X k 1 ⧸ subcomplexChainSubmodule hT.le k 1) = 0 := by
        rw [Submodule.Quotient.mk_eq_zero]
        exact ⟨single ⟨σ.1, ⟨hσT, σ.2.2⟩⟩ 1, subcomplexChainIncl_single hT.le k _ 1⟩
      rw [hzero]
      exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨σ, hσT, rfl⟩
  have hpre := Submodule.apply_mem_span_image_of_mem_span
    (spanningTreeCycleIso hT).symm.toLinearMap hq
  simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply] at hpre
  refine Submodule.span_mono ?_ hpre
  rintro _ ⟨q, ⟨σ, hσT, rfl⟩, rfl⟩
  exact ⟨σ, hσT, rfl⟩

end FundamentalCycles

section FiltrationCase

variable {Q : Type u} [Preorder Q] {V : Type u} [LinearOrder V]

private abbrev FiltrationBasisEdge {X T : SimplicialFiltration Q V} {k : Type u} [Ring k]
    (_ : IsFiltrationOfSpanningTrees X k T) (q : Q) : Type u :=
  {σ : (X q).Simplex 1 // σ.1 ∉ T q}

/-- When `T` is a filtration of spanning trees of `X`, `Z_1(X; k)` is upper-set decomposable
over any preorder `Q` and any ring `k`. -/
theorem isUpperSetDecomposable_cyclePersistenceModule_of_filtration
    {X T : SimplicialFiltration Q V} {k : Type u} [Ring k]
    (hT : IsFiltrationOfSpanningTrees X k T) :
    IsUpperSetDecomposable (cyclePersistenceModule X k 1) := by
  by_cases hk : Nontrivial k
  · refine (isUpperSetDecomposable_congr_iso (filtrationSpanningTreeIso hT)).mpr ?_
    let B : Q ⥤ Type u :=
      { obj := FiltrationBasisEdge hT
        map := fun {q q'} f ↦ ↾fun (σ : FiltrationBasisEdge hT q) ↦
          ⟨Simplex.mapOfLE (X.monotone (leOfHom f)) σ.1, fun hTq' ↦ by
            have hker :
                relativeChainMap hT (leOfHom f) (Submodule.Quotient.mk (single σ.1 1)) = 0 := by
              change Submodule.Quotient.mk (subcomplexChainIncl (X.monotone (leOfHom f)) k 1
                (single σ.1 1)) = 0
              rw [subcomplexChainIncl_single, Submodule.Quotient.mk_eq_zero]
              exact ⟨single ⟨σ.1.1, ⟨hTq', σ.1.2.2⟩⟩ 1,
                subcomplexChainIncl_single (hT q').le k _ 1⟩
            have hzero : (Submodule.Quotient.mk (single σ.1 1) :
                SimplicialChain (X q) k 1 ⧸ subcomplexChainSubmodule (hT q).le k 1) = 0 :=
              relativeChainMap_injective hT (leOfHom f) (hker.trans (map_zero _).symm)
            rw [Submodule.Quotient.mk_eq_zero, mem_subcomplexChainSubmodule_iff] at hzero
            exact σ.2 (hzero σ.1 (by simp))⟩
        map_id := fun _ ↦ rfl
        map_comp := fun {_ _ _} _ _ ↦ rfl }
    have hB_bij : ∀ q : Q, Function.Bijective
        (Finsupp.linearCombination k fun (σ : FiltrationBasisEdge hT q) ↦
          (Submodule.Quotient.mk (single σ.1 1) :
            SimplicialChain (X q) k 1 ⧸ subcomplexChainSubmodule (hT q).le k 1)) := by
      intro q
      refine ⟨?_, ?_⟩
      · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro c hc
        rw [LinearMap.mem_ker, Finsupp.linearCombination_apply] at hc
        have hmk_sum :
            (c.sum fun (τ : FiltrationBasisEdge hT q) (a : k) ↦
              a • (Submodule.Quotient.mk (single τ.1 1) :
                SimplicialChain (X q) k 1 ⧸ subcomplexChainSubmodule (hT q).le k 1)) =
              Submodule.Quotient.mk (c.sum fun (τ : FiltrationBasisEdge hT q) (a : k) ↦
                a • single τ.1 1) := by
          simp only [Finsupp.sum]
          change (∑ x ∈ c.support,
              c x • Submodule.mkQ (subcomplexChainSubmodule (hT q).le k 1) (single x.1 1)) =
            Submodule.mkQ (subcomplexChainSubmodule (hT q).le k 1)
              (∑ x ∈ c.support, c x • single x.1 1)
          rw [map_sum]
          exact Finset.sum_congr rfl fun x _ ↦ (map_smul _ _ _).symm
        rw [hmk_sum, Submodule.Quotient.mk_eq_zero, mem_subcomplexChainSubmodule_iff] at hc
        ext ⟨σ, hσT⟩
        by_contra hne
        have hcoeff :
            (c.sum fun (τ : FiltrationBasisEdge hT q) (a : k) ↦
              a • (single τ.1 (1 : k) : SimplicialChain (X q) k 1)) σ ≠ 0 := by
          rw [Finsupp.sum_apply, Finsupp.sum, Finset.sum_eq_single ⟨σ, hσT⟩]
          · simpa using hne
          · intro τ _ hτ_ne
            have hσ_ne : τ.1 ≠ σ := fun h ↦ hτ_ne (Subtype.ext h)
            rw [Finsupp.smul_apply, single_eq_of_ne hσ_ne.symm, smul_zero]
          · intro hnot
            exact (hne (Finsupp.notMem_support_iff.mp hnot)).elim
        exact hσT (hc σ hcoeff)
      · intro y
        induction y using Submodule.Quotient.induction_on with
        | H c =>
          classical
          let b : FiltrationBasisEdge hT q →₀ k :=
            c.comapDomain (Subtype.val : FiltrationBasisEdge hT q → (X q).Simplex 1)
              Subtype.val_injective.injOn
          refine ⟨b, ?_⟩
          rw [Finsupp.linearCombination_apply]
          have hmk_b :
              (b.sum fun (τ : FiltrationBasisEdge hT q) (a : k) ↦
                a • (Submodule.Quotient.mk (single τ.1 1) :
                  SimplicialChain (X q) k 1 ⧸ subcomplexChainSubmodule (hT q).le k 1)) =
                Submodule.Quotient.mk (b.sum fun (τ : FiltrationBasisEdge hT q) (a : k) ↦
                  a • single τ.1 1) := by
            simp only [Finsupp.sum]
            change (∑ x ∈ b.support,
                b x • Submodule.mkQ (subcomplexChainSubmodule (hT q).le k 1) (single x.1 1)) =
              Submodule.mkQ (subcomplexChainSubmodule (hT q).le k 1)
                (∑ x ∈ b.support, b x • single x.1 1)
            rw [map_sum]
            exact Finset.sum_congr rfl fun x _ ↦ (map_smul _ _ _).symm
          rw [hmk_b, Submodule.Quotient.eq, mem_subcomplexChainSubmodule_iff]
          intro τ hτ
          by_contra hτT
          have hsum_apply :
              (b.sum fun (σ : FiltrationBasisEdge hT q) (a : k) ↦
                a • (single σ.1 (1 : k) : SimplicialChain (X q) k 1)) τ =
                b ⟨τ, hτT⟩ := by
            rw [Finsupp.sum_apply, Finsupp.sum]
            by_cases hmem : (⟨τ, hτT⟩ : FiltrationBasisEdge hT q) ∈ b.support
            · rw [Finset.sum_eq_single ⟨τ, hτT⟩]
              · simp
              · intro σ _ hne
                have hval : σ.1 ≠ τ := fun h ↦ hne (Subtype.ext h)
                rw [Finsupp.smul_apply, single_eq_of_ne hval.symm, smul_zero]
              · intro hnot; exact (hnot hmem).elim
            · rw [Finset.sum_eq_zero]
              · exact (Finsupp.notMem_support_iff.mp hmem).symm
              · intro σ hσ
                have hval : σ.1 ≠ τ := fun h ↦
                  hmem (by convert hσ using 1; exact Subtype.ext h.symm)
                rw [Finsupp.smul_apply, single_eq_of_ne hval.symm, smul_zero]
          rw [Finsupp.sub_apply, hsum_apply] at hτ
          simp only [b, Finsupp.comapDomain_apply, sub_self] at hτ
          exact hτ rfl
    let eqv : ∀ q : Q, (FiltrationBasisEdge hT q →₀ k) ≃ₗ[k]
        (SimplicialChain (X q) k 1 ⧸ subcomplexChainSubmodule (hT q).le k 1) :=
      fun q ↦ LinearEquiv.ofBijective _ (hB_bij q)
    have hfree_iso : (freePersistenceModuleFunctor Q k).obj B ≅
        relativeChainPersistenceModule hT := by
      refine NatIso.ofComponents (fun q ↦ (eqv q).toModuleIso) fun {q q'} f ↦ ?_
      apply ModuleCat.hom_ext
      refine lhom_ext' fun (σ : FiltrationBasisEdge hT q) ↦ LinearMap.ext_ring ?_
      have hlhs :
          (((freePersistenceModuleFunctor Q k).obj B).map f ≫
              (eqv q').toModuleIso.hom) (ModuleCat.freeMk σ) =
            Submodule.Quotient.mk (single (Simplex.mapOfLE (X.monotone (leOfHom f)) σ.1) 1) := by
        change eqv q' (((ModuleCat.free k).map (B.map f)) (ModuleCat.freeMk σ)) = _
        rw [ModuleCat.free_map_apply]
        change Finsupp.linearCombination k _ (single (B.map f σ) 1) = _
        rw [Finsupp.linearCombination_single, one_smul]
        rfl
      have hrhs :
          ((eqv q).toModuleIso.hom ≫ (relativeChainPersistenceModule hT).map f)
            (ModuleCat.freeMk σ) =
            Submodule.Quotient.mk (single (Simplex.mapOfLE (X.monotone (leOfHom f)) σ.1) 1) := by
        change relativeChainMap hT (leOfHom f)
          (Finsupp.linearCombination k _ (single σ 1)) = _
        rw [Finsupp.linearCombination_single, one_smul]
        change Submodule.Quotient.mk
          (subcomplexChainIncl (X.monotone (leOfHom f)) k 1 (single σ.1 1)) = _
        rw [subcomplexChainIncl_single]
      exact hlhs.trans hrhs.symm
    have husd : IsUpperSetDecomposable ((freePersistenceModuleFunctor Q k).obj B) := by
      refine isUpperSetDecomposable_free_of_cocone_injective k {σ : Finset V // σ.card = 2}
        (fun q (σ : FiltrationBasisEdge hT q) ↦ (⟨σ.1.1, σ.1.2.2⟩ : {σ : Finset V // σ.card = 2}))
        (fun {_ _} _ _ ↦ rfl)
        fun q σ₁ σ₂ h ↦ Subtype.ext (Subtype.ext
          (congrArg (Subtype.val : {σ : Finset V // σ.card = 2} → Finset V) h))
    exact husd.of_iso hfree_iso
  · have : Subsingleton k := not_nontrivial_iff_subsingleton.mp hk
    refine ⟨PEmpty.{u + 1}, fun _ ↦ ∅, fun _ ↦ isUpperSet_empty,
      ⟨NatIso.ofComponents (fun q ↦ ?_) ?_⟩⟩
    · refine LinearEquiv.toModuleIso
        { toFun := 0
          invFun := 0
          left_inv := fun _ ↦ @Subsingleton.elim _ (Module.subsingleton k _) _ _
          right_inv := fun _ ↦ @Subsingleton.elim _ (Module.subsingleton k _) _ _
          map_add' := fun _ _ ↦ @Subsingleton.elim _ (Module.subsingleton k _) _ _
          map_smul' := fun _ _ ↦ @Subsingleton.elim _ (Module.subsingleton k _) _ _ }
    · intro q q' f
      apply ModuleCat.hom_ext
      exact LinearMap.ext fun _ ↦ @Subsingleton.elim _ (Module.subsingleton k _) _ _

end FiltrationCase

section UpperSetGenerators

variable {Q : Type u} [Preorder Q] {V : Type u} [LinearOrder V]

/-- Subtype of edges `σ` belonging to `⋃_{q ∈ Q} (X^q ⊟_1 T^q)`. -/
abbrev CofiltrationEdge {X : SimplicialFiltration Q V} {k : Type u} [Ring k]
    {T : Q → PreAbstractSimplicialComplex V} (_ : IsCofiltrationOfSpanningTrees X k T) : Type u :=
  {σ : Finset V // σ.card = 2 ∧ ∃ q : Q, σ ∈ X q ∧ σ ∉ T q}

/-- Elements of the representative persistent set `ℬ_σ` at filtration index `q`: forward images in
`Z_1(X^q; k)` of fundamental cycles `j_{q'}⁻¹(σ + C_1(T^{q'}))` born at indices `q' ≤ q` with
`σ ∈ X^{q'} \ T^{q'}`. -/
abbrev RepresentativeCycle {X : SimplicialFiltration Q V} {k : Type u} [Ring k]
    {T : Q → PreAbstractSimplicialComplex V} (hT : IsCofiltrationOfSpanningTrees X k T)
    (σ : Finset V) (hσ2 : σ.card = 2) (q : Q) : Type u :=
  {z : cycleSubmodule (X q) k 1 //
    ∃ (q' : Q) (hq'q : q' ≤ q) (hσX : σ ∈ X q') (_ : σ ∉ T q'),
      z = subcomplexCycleIncl (X.monotone hq'q) k 1
        (fundamentalCycle (hT.1 q') ⟨σ, ⟨hσX, hσ2⟩⟩)}

/-- For an edge `σ` with `σ.card = 2`, the representative persistent set `ℬ_σ : Q ⥤ Type u` has
value `RepresentativeCycle hT σ hσ2 q` at `q`, with structure maps induced by subcomplex cycle
inclusions. -/
@[expose] def representativePersistentSet {X : SimplicialFiltration Q V} {k : Type u} [Ring k]
    {T : Q → PreAbstractSimplicialComplex V} (hT : IsCofiltrationOfSpanningTrees X k T)
    (σ : Finset V) (hσ2 : σ.card = 2) : Q ⥤ Type u where
  obj := RepresentativeCycle hT σ hσ2
  map {q₁ q₂} f := ↾fun (z : RepresentativeCycle hT σ hσ2 q₁) ↦
    ⟨subcomplexCycleIncl (X.monotone (leOfHom f)) k 1 z.1, by
      obtain ⟨q', hq'q₁, hσX, hσT, hz⟩ := z.2
      refine ⟨q', hq'q₁.trans (leOfHom f), hσX, hσT, ?_⟩
      rw [hz]
      exact congrFun (congrArg DFunLike.coe
        (subcomplexCycleIncl_trans (X.monotone hq'q₁) (X.monotone (leOfHom f)) k 1)) _⟩
  map_id q := ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext
    (congrFun (congrArg DFunLike.coe (subcomplexCycleIncl_refl (X q) k 1)) z.1)
  map_comp {q₁ q₂ q₃} f g := ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext
    (congrFun (congrArg DFunLike.coe
      (subcomplexCycleIncl_trans (X.monotone (leOfHom f)) (X.monotone (leOfHom g)) k 1)) z.1).symm

/-- Object evaluation of `representativePersistentSet`. -/
@[simp]
lemma representativePersistentSet_obj {X : SimplicialFiltration Q V} {k : Type u} [Ring k]
    {T : Q → PreAbstractSimplicialComplex V} (hT : IsCofiltrationOfSpanningTrees X k T)
    (σ : Finset V) (hσ2 : σ.card = 2) (q : Q) :
    (representativePersistentSet hT σ hσ2).obj q = RepresentativeCycle hT σ hσ2 q :=
  rfl

/-- Underlying cycle of a mapped element in `representativePersistentSet`. -/
lemma representativePersistentSet_map_coe {X : SimplicialFiltration Q V} {k : Type u} [Ring k]
    {T : Q → PreAbstractSimplicialComplex V} (hT : IsCofiltrationOfSpanningTrees X k T)
    (σ : Finset V) (hσ2 : σ.card = 2) {q₁ q₂ : Q} (f : q₁ ⟶ q₂)
    (z : RepresentativeCycle hT σ hσ2 q₁) :
    ((representativePersistentSet hT σ hσ2).map f z).1 =
      subcomplexCycleIncl (X.monotone (leOfHom f)) k 1 z.1 :=
  rfl

/-- Every representative persistent set `ℬ_σ` admits an injective cocone into `1`-chains on the
total complex `⨆ r, X r`, hence `k_Q(ℬ_σ)` is upper-set decomposable over any preorder `Q`. -/
theorem isUpperSetDecomposable_free_representativePersistentSet
    {X : SimplicialFiltration Q V} {k : Type u} [Ring k]
    {T : Q → PreAbstractSimplicialComplex V} (hT : IsCofiltrationOfSpanningTrees X k T)
    (σ : Finset V) (hσ2 : σ.card = 2) :
    IsUpperSetDecomposable
      ((freePersistenceModuleFunctor Q k).obj (representativePersistentSet hT σ hσ2)) := by
  let Xtot : PreAbstractSimplicialComplex V := ⨆ r : Q, X r
  refine isUpperSetDecomposable_free_of_cocone_injective k
    (B := representativePersistentSet hT σ hσ2)
    (SimplicialChain Xtot k 1)
    (fun q (z : RepresentativeCycle hT σ hσ2 q) ↦ subcomplexChainIncl (le_iSup X q) k 1 z.1.1)
    (fun {q q'} f (z : RepresentativeCycle hT σ hσ2 q) ↦ ?_)
    (fun q (z₁ : RepresentativeCycle hT σ hσ2 q) (z₂ : RepresentativeCycle hT σ hσ2 q) h ↦ ?_)
  · exact congrFun (congrArg DFunLike.coe
      (subcomplexChainIncl_trans (X.monotone (leOfHom f)) (le_iSup X q') k 1)) z.1.1
  · exact Subtype.ext (Subtype.ext (subcomplexChainIncl_injective (le_iSup X q) k 1 h))

/-- The associated upper-set precover `u_T(X) = ∐_{σ} k_Q(ℬ_σ) : Q ⥤ ModuleCat.{u} k` of a
filtration `X` with respect to a cofiltration of spanning trees `T`. -/
@[expose] def associatedUpperSetPrecover {X : SimplicialFiltration Q V} {k : Type u} [Ring k]
    {T : Q → PreAbstractSimplicialComplex V} (hT : IsCofiltrationOfSpanningTrees X k T) :
    Q ⥤ ModuleCat.{u} k :=
  ∐ fun σ : CofiltrationEdge hT ↦
    (freePersistenceModuleFunctor Q k).obj (representativePersistentSet hT σ.1 σ.2.1)

/-- Definitional unfolding of `associatedUpperSetPrecover`. -/
lemma associatedUpperSetPrecover_def {X : SimplicialFiltration Q V} {k : Type u} [Ring k]
    {T : Q → PreAbstractSimplicialComplex V} (hT : IsCofiltrationOfSpanningTrees X k T) :
    associatedUpperSetPrecover hT =
      ∐ fun σ : CofiltrationEdge hT ↦
        (freePersistenceModuleFunctor Q k).obj (representativePersistentSet hT σ.1 σ.2.1) :=
  rfl

/-- Because `freePersistenceModuleFunctor Q k` is a left adjoint, the associated upper-set precover
`u_T(X) = ∐_σ k_Q(ℬ_σ)` is naturally isomorphic to `k_Q(∐_σ ℬ_σ)`. -/
def associatedUpperSetPrecoverIsoFreeSigma {X : SimplicialFiltration Q V} {k : Type u} [Ring k]
    {T : Q → PreAbstractSimplicialComplex V} (hT : IsCofiltrationOfSpanningTrees X k T) :
    associatedUpperSetPrecover hT ≅
      (freePersistenceModuleFunctor Q k).obj
        (∐ fun σ : CofiltrationEdge hT ↦ representativePersistentSet hT σ.1 σ.2.1) :=
  (freePersistenceModuleFunctorSigmaIso k
    fun σ : CofiltrationEdge hT ↦ representativePersistentSet hT σ.1 σ.2.1).symm

/-- The associated upper-set precover `u_T(X)` is upper-set decomposable. -/
theorem isUpperSetDecomposable_associatedUpperSetPrecover
    {X : SimplicialFiltration Q V} {k : Type u} [Ring k]
    {T : Q → PreAbstractSimplicialComplex V} (hT : IsCofiltrationOfSpanningTrees X k T) :
    IsUpperSetDecomposable (associatedUpperSetPrecover hT) :=
  isUpperSetDecomposable_sigma _ fun σ ↦
    isUpperSetDecomposable_free_representativePersistentSet hT σ.1 σ.2.1

/-- Canonical morphism `k_Q(ℬ_σ) ⟶ Z_1(X; k)` evaluating each representative cycle generator at
its underlying `1`-cycle. -/
@[expose] def representativeToCycles
    {X : SimplicialFiltration Q V} {k : Type u} [Ring k]
    {T : Q → PreAbstractSimplicialComplex V} (hT : IsCofiltrationOfSpanningTrees X k T)
    (σ : CofiltrationEdge hT) :
    (freePersistenceModuleFunctor Q k).obj (representativePersistentSet hT σ.1 σ.2.1) ⟶
      cyclePersistenceModule X k 1 where
  app q := ModuleCat.ofHom
    (Finsupp.linearCombination k
      (fun (z : (representativePersistentSet hT σ.1 σ.2.1).obj q) ↦ Subtype.val z))
  naturality {q q'} f := by
    apply ModuleCat.hom_ext
    refine lhom_ext' fun (z : (representativePersistentSet hT σ.1 σ.2.1).obj q) ↦
      LinearMap.ext_ring ?_
    have hlhs :
        (((freePersistenceModuleFunctor Q k).obj (representativePersistentSet hT σ.1 σ.2.1)).map f ≫
            ModuleCat.ofHom (Finsupp.linearCombination k
              (fun (y : (representativePersistentSet hT σ.1 σ.2.1).obj q') ↦ Subtype.val y)))
          (ModuleCat.freeMk z) =
          subcomplexCycleIncl (X.monotone (leOfHom f)) k 1 z.1 := by
      change Finsupp.linearCombination k
        (fun (y : (representativePersistentSet hT σ.1 σ.2.1).obj q') ↦ Subtype.val y)
        (((ModuleCat.free k).map ((representativePersistentSet hT σ.1 σ.2.1).map f))
          (ModuleCat.freeMk z)) = _
      rw [ModuleCat.free_map_apply]
      change Finsupp.linearCombination k _
        (single ((representativePersistentSet hT σ.1 σ.2.1).map f z) 1) = _
      rw [Finsupp.linearCombination_single, one_smul]
      rfl
    have hrhs :
        (ModuleCat.ofHom (Finsupp.linearCombination k
            (fun (y : (representativePersistentSet hT σ.1 σ.2.1).obj q) ↦ Subtype.val y)) ≫
          (cyclePersistenceModule X k 1).map f) (ModuleCat.freeMk z) =
          subcomplexCycleIncl (X.monotone (leOfHom f)) k 1 z.1 := by
      have hlin : Finsupp.linearCombination k
          (fun (y : (representativePersistentSet hT σ.1 σ.2.1).obj q) ↦ Subtype.val y)
          (single z 1) = z.1 := by
        rw [Finsupp.linearCombination_single, one_smul]
      exact congrArg (subcomplexCycleIncl (X.monotone (leOfHom f)) k 1) hlin
    exact hlhs.trans hrhs.symm

/-- Canonical morphism `u_T(X) ⟶ Z_1(X; k)` induced by sending each generator `(σ, z) ∈ ℬ_σ^q`
to its underlying `1`-cycle `z ∈ Z_1(X^q; k)`. -/
@[expose] def associatedUpperSetPrecoverToCycles
    {X : SimplicialFiltration Q V} {k : Type u} [Ring k]
    {T : Q → PreAbstractSimplicialComplex V} (hT : IsCofiltrationOfSpanningTrees X k T) :
    associatedUpperSetPrecover hT ⟶ cyclePersistenceModule X k 1 :=
  Sigma.desc (representativeToCycles hT)

/-- At every degree `q : Q`, the linear map
`(associatedUpperSetPrecoverToCycles hT).app q : (u_T(X))(q) →ₗ[k] Z_1(X^q; k)` is surjective. -/
theorem surjective_associatedUpperSetPrecoverToCycles_app
    {X : SimplicialFiltration Q V} {k : Type u} [Ring k]
    {T : Q → PreAbstractSimplicialComplex V} (hT : IsCofiltrationOfSpanningTrees X k T) (q : Q) :
    Function.Surjective ((associatedUpperSetPrecoverToCycles hT).app q).hom := by
  rw [← LinearMap.range_eq_top, eq_top_iff]
  intro z _
  refine Submodule.span_induction (fun w hw ↦ ?_) (Submodule.zero_mem _)
    (fun _ _ _ _ ha hb ↦ Submodule.add_mem _ ha hb)
    (fun a _ _ hb ↦ Submodule.smul_mem _ a hb) (mem_span_fundamentalCycle (hT.1 q) z)
  obtain ⟨τ, hτT, rfl⟩ := hw
  let σ : CofiltrationEdge hT := ⟨τ.1, ⟨τ.2.2, q, τ.2.1, hτT⟩⟩
  let b : (representativePersistentSet hT σ.1 σ.2.1).obj q :=
    ⟨fundamentalCycle (hT.1 q) τ, ⟨q, le_rfl, τ.2.1, hτT,
      (congrFun (congrArg DFunLike.coe (subcomplexCycleIncl_refl (X q) k 1)) _).symm⟩⟩
  let ι : (freePersistenceModuleFunctor Q k).obj (representativePersistentSet hT σ.1 σ.2.1) ⟶
      associatedUpperSetPrecover hT :=
    Sigma.ι (fun s : CofiltrationEdge hT ↦
      (freePersistenceModuleFunctor Q k).obj (representativePersistentSet hT s.1 s.2.1)) σ
  refine ⟨(ι.app q) (Finsupp.single b 1), ?_⟩
  have hcomp : ι.app q ≫ (associatedUpperSetPrecoverToCycles hT).app q =
      (representativeToCycles hT σ).app q := by
    change (ι ≫ associatedUpperSetPrecoverToCycles hT).app q = _
    exact congrArg (fun η ↦ η.app q) (Sigma.ι_comp_desc (representativeToCycles hT) σ)
  have happ : ((associatedUpperSetPrecoverToCycles hT).app q) ((ι.app q) (Finsupp.single b 1)) =
      ((representativeToCycles hT σ).app q) (Finsupp.single b 1) :=
    congrArg (fun m ↦ m (Finsupp.single b 1)) hcomp
  rw [happ]
  change Finsupp.linearCombination k
    (fun (y : (representativePersistentSet hT σ.1 σ.2.1).obj q) ↦ Subtype.val y)
    (Finsupp.single b 1) = _
  rw [Finsupp.linearCombination_single, one_smul]

/-- The morphism `associatedUpperSetPrecoverToCycles hT` is an epimorphism in the category
`Q ⥤ ModuleCat.{u} k` of persistence modules. -/
theorem epi_associatedUpperSetPrecoverToCycles
    {X : SimplicialFiltration Q V} {k : Type u} [Ring k]
    {T : Q → PreAbstractSimplicialComplex V} (hT : IsCofiltrationOfSpanningTrees X k T) :
    Epi (associatedUpperSetPrecoverToCycles hT) := by
  have happ : ∀ q : Q, Epi ((associatedUpperSetPrecoverToCycles hT).app q) :=
    fun q ↦ (ModuleCat.epi_iff_surjective _).mpr
      (surjective_associatedUpperSetPrecoverToCycles_app hT q)
  exact NatTrans.epi_of_epi_app _

/-- Canonical morphism `u_T(X) ⟶ H_1(X; k)` obtained by composing `u_T(X) ⟶ Z_1(X; k)` with the
quotient projection `Z_1(X; k) ⟶ H_1(X; k)`. -/
@[expose] def associatedUpperSetPrecoverToHomology
    {X : SimplicialFiltration Q V} {k : Type u} [Ring k]
    {T : Q → PreAbstractSimplicialComplex V} (hT : IsCofiltrationOfSpanningTrees X k T) :
    associatedUpperSetPrecover hT ⟶ persistentHomologyModule X k 1 :=
  associatedUpperSetPrecoverToCycles hT ≫ cycleToPersistentHomology X k 1

/-- Definitional unfolding of `associatedUpperSetPrecoverToHomology`. -/
lemma associatedUpperSetPrecoverToHomology_def
    {X : SimplicialFiltration Q V} {k : Type u} [Ring k]
    {T : Q → PreAbstractSimplicialComplex V} (hT : IsCofiltrationOfSpanningTrees X k T) :
    associatedUpperSetPrecoverToHomology hT =
      associatedUpperSetPrecoverToCycles hT ≫ cycleToPersistentHomology X k 1 :=
  rfl

/-- At every degree `q : Q`, `(associatedUpperSetPrecoverToHomology hT).app q` is surjective onto
`H_1(X^q; k)`. -/
theorem surjective_associatedUpperSetPrecoverToHomology_app
    {X : SimplicialFiltration Q V} {k : Type u} [Ring k]
    {T : Q → PreAbstractSimplicialComplex V} (hT : IsCofiltrationOfSpanningTrees X k T) (q : Q) :
    Function.Surjective ((associatedUpperSetPrecoverToHomology hT).app q).hom := by
  rw [associatedUpperSetPrecoverToHomology_def, NatTrans.comp_app, ModuleCat.hom_comp]
  exact (Submodule.mkQ_surjective _).comp
    (surjective_associatedUpperSetPrecoverToCycles_app hT q)

/-- The morphism `associatedUpperSetPrecoverToHomology hT : u_T(X) ⟶ H_1(X; k)` is an epimorphism
from an upper-set decomposable persistence module onto `1`-dimensional persistent homology. -/
theorem epi_associatedUpperSetPrecoverToHomology
    {X : SimplicialFiltration Q V} {k : Type u} [Ring k]
    {T : Q → PreAbstractSimplicialComplex V} (hT : IsCofiltrationOfSpanningTrees X k T) :
    Epi (associatedUpperSetPrecoverToHomology hT) := by
  rw [associatedUpperSetPrecoverToHomology_def]
  have _ := epi_associatedUpperSetPrecoverToCycles hT
  have _ := epi_cycleToPersistentHomology X k 1
  exact epi_comp _ _

end UpperSetGenerators

section OrderMinimalPrecoverExistence

variable {Q : Type u} [Preorder Q] {V : Type u}

/-- For any filtration `X` of finite simplicial complexes over an ordered simplicial complex
`(V, ord)` with `IsSimplicialWellOrder V ord` and any integral domain `k`, there exist an
upper-set decomposable persistence module `M : Q ⥤ ModuleCat.{u} k` and epimorphisms
`M ⟶ Z_1(X; k)` and `M ⟶ H_1(X; k)` constructed from the cofiltration of order-minimal spanning
trees. -/
theorem exists_upperSetDecomposable_epi_cyclePersistenceModule
    {ord : LinearOrder (Finset V)} (hwo : IsSimplicialWellOrder V ord)
    (X : SimplicialFiltration Q V) (hXfin : ∀ q : Q, (X q).faces.Finite)
    (k : Type u) [Ring k] [IsDomain k] :
    let _ := vertexLinearOrderOfSimplexOrder ord
    ∃ (M : Q ⥤ ModuleCat.{u} k) (pZ : M ⟶ cyclePersistenceModule X k 1)
      (pH : M ⟶ persistentHomologyModule X k 1),
      IsUpperSetDecomposable M ∧ Epi pZ ∧ Epi pH := by
  let _ := vertexLinearOrderOfSimplexOrder ord
  have hT := isCofiltrationOfSpanningTrees_orderMinimal hwo X hXfin k
  exact ⟨associatedUpperSetPrecover hT,
    associatedUpperSetPrecoverToCycles hT,
    associatedUpperSetPrecoverToHomology hT,
    isUpperSetDecomposable_associatedUpperSetPrecover hT,
    epi_associatedUpperSetPrecoverToCycles hT,
    epi_associatedUpperSetPrecoverToHomology hT⟩

/-- For any filtration `X` of finite simplicial complexes over an ordered simplicial complex
`(V, ord)` with `IsSimplicialWellOrder V ord` and any integral domain `k`, there exist an
upper-set decomposable persistence module `M : Q ⥤ ModuleCat.{u} k` and an epimorphism
`M ⟶ H_1(X; k)`. -/
theorem exists_upperSetDecomposable_epi_persistentHomologyModule
    {ord : LinearOrder (Finset V)} (hwo : IsSimplicialWellOrder V ord)
    (X : SimplicialFiltration Q V) (hXfin : ∀ q : Q, (X q).faces.Finite)
    (k : Type u) [Ring k] [IsDomain k] :
    let _ := vertexLinearOrderOfSimplexOrder ord
    ∃ (M : Q ⥤ ModuleCat.{u} k) (pH : M ⟶ persistentHomologyModule X k 1),
      IsUpperSetDecomposable M ∧ Epi pH := by
  let _ := vertexLinearOrderOfSimplexOrder ord
  obtain ⟨M, _, pH, hM, _, hpH⟩ :=
    exists_upperSetDecomposable_epi_cyclePersistenceModule hwo X hXfin k
  exact ⟨M, pH, hM, hpH⟩

/-- Theorem 1.3 (lines 135–138) / Theorem 6.5: For any `Q`-indexed
filtration `X` of finite simplicial complexes over a vertex-ordered vertex set `[LinearOrder V]`
and any integral domain `k`, there exist an upper-set decomposable persistence module
`M : Q ⥤ ModuleCat.{u} k` and epimorphisms `M ⟶ Z_1(X; k)` and `M ⟶ H_1(X; k)` for the
given vertex order on `V`. -/
theorem exists_upperSetDecomposable_epi_cyclePersistenceModule_of_finite [LinearOrder V]
    (X : SimplicialFiltration Q V) (hXfin : ∀ q : Q, (X q).faces.Finite)
    (k : Type u) [Ring k] [IsDomain k] :
    ∃ (M : Q ⥤ ModuleCat.{u} k)
      (pZ : M ⟶ cyclePersistenceModule X k 1)
      (pH : M ⟶ persistentHomologyModule X k 1),
      IsUpperSetDecomposable M ∧ Epi pZ ∧ Epi pH := by
  obtain ⟨T, hT⟩ := exists_cofiltrationOfSpanningTrees_of_finite X hXfin k
  exact ⟨associatedUpperSetPrecover hT,
    associatedUpperSetPrecoverToCycles hT,
    associatedUpperSetPrecoverToHomology hT,
    isUpperSetDecomposable_associatedUpperSetPrecover hT,
    epi_associatedUpperSetPrecoverToCycles hT,
    epi_associatedUpperSetPrecoverToHomology hT⟩

end OrderMinimalPrecoverExistence

end Papers.arxiv_2312_00235
