module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiquan Ren, "Differential Calculus on
   Hypergraphs and Mayer-Vietoris Sequences for the Constrained Persistent Homology",
   arXiv:2310.13449 (v1, arXiv:2310.13449v1), https://arxiv.org/abs/2310.13449. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Papers.arxiv_2310_13449.ConstrainedComplex
public import TauCeti.Algebra.Homology.HomologySequenceBiprod
public import TauCeti.Algebra.Homology.ModuleCat.Biprod

/-!
# Mayer–Vietoris Sequences for Constrained Simplicial and Independence (Co)Homology

Formalization of the constrained Mayer–Vietoris long exact sequences, morphisms of
Mayer–Vietoris sequences, and vertex-bijection functoriality
(Proposition 4.1) from Section 4.1 (`\label{s4}`, lines 1087–1268) of Shiquan
Ren, *Differential Calculus on Hypergraphs and Mayer-Vietoris Sequences for the Constrained
Persistent Homology* (`arXiv:2310.13449v1`). All results are proved under standard Lean axioms.

## Main declarations

- `simplicialMapInf`, `simplicialMapSup`, `independenceHomInf`, `independenceHomSup`.
- `MVShortExactSeq`, `MVSeqMorphism`, `simplicialMVShortComplex_shortExact`,
  `simplicialMVConnecting`, `simplicialMV_exact_at_inter`, `simplicialMV_exact_at_biprod`,
  `simplicialMV_exact_at_union`, `independenceMVShortComplex_shortExact`,
  `independenceMVConnecting`, `independenceMV_exact_at_inter`, `independenceMV_exact_at_biprod`,
  `independenceMV_exact_at_union`.
- `SimplicialMVMorphism`, `IndependenceMVMorphism`, `constrainedSimplicialHomologyMap`,
  `constrainedSimplicialHomologyMap_comp_evenHomologyMap`, `simplicialBijectionMVMorphism`,
  `constrainedIndependenceCohomologyMap`,
  `constrainedIndependenceCohomologyMap_comp_evenCohomologyMap`, `independenceBijectionMVMorphism`.
-/

@[expose] public section

namespace Papers.arxiv_2310_13449
noncomputable section

open CategoryTheory Limits
open PreAbstractSimplicialComplex (SimplicialMap)
open scoped Hypergraph PreAbstractSimplicialComplex

/-! ### 1. Pairwise Intersection and Union Morphisms -/

section LatticeMaps
variable {V V' : Type*}

private lemma mem_simplicial_sup {K₁ K₂ : PreAbstractSimplicialComplex V} {σ : Finset V} :
    σ ∈ K₁ ⊔ K₂ ↔ σ ∈ K₁ ∨ σ ∈ K₂ := Iff.rfl

section SimplicialLattice
variable [DecidableEq V'] {K₁ K₂ : PreAbstractSimplicialComplex V}
  {K₁' K₂' : PreAbstractSimplicialComplex V'}
/-- Induced simplicial map $\varphi_1 \cap \varphi_2$ for shared vertex maps (line 1130). -/
def simplicialMapInf (φ₁ : SimplicialMap K₁ K₁') (φ₂ : SimplicialMap K₂ K₂') (hφ : ⇑φ₁ = ⇑φ₂) :
    SimplicialMap (K₁ ⊓ K₂) (K₁' ⊓ K₂') :=
  ⟨φ₁, fun _ hσ ↦ PreAbstractSimplicialComplex.mem_inf.mpr
    ⟨φ₁.map_face hσ.1, hφ ▸ φ₂.map_face hσ.2⟩⟩
@[simp] theorem coe_simplicialMapInf (φ₁ : SimplicialMap K₁ K₁') (φ₂ : SimplicialMap K₂ K₂')
    (hφ : ⇑φ₁ = ⇑φ₂) : ⇑(simplicialMapInf φ₁ φ₂ hφ) = ⇑φ₁ := by rfl
/-- Induced simplicial map $\varphi_1 \cup \varphi_2$ for shared vertex maps (line 1131). -/
def simplicialMapSup (φ₁ : SimplicialMap K₁ K₁') (φ₂ : SimplicialMap K₂ K₂') (hφ : ⇑φ₁ = ⇑φ₂) :
    SimplicialMap (K₁ ⊔ K₂) (K₁' ⊔ K₂') :=
  ⟨φ₁, fun _ hσ ↦ by
    exact (mem_simplicial_sup.mp hσ).elim (fun h₁ ↦ mem_simplicial_sup.mpr (.inl (φ₁.map_face h₁)))
      (fun h₂ ↦ mem_simplicial_sup.mpr (.inr (hφ ▸ φ₂.map_face h₂)))⟩
@[simp] theorem coe_simplicialMapSup (φ₁ : SimplicialMap K₁ K₁') (φ₂ : SimplicialMap K₂ K₂')
    (hφ : ⇑φ₁ = ⇑φ₂) : ⇑(simplicialMapSup φ₁ φ₂ hφ) = ⇑φ₁ := by rfl
end SimplicialLattice

section IndependenceLattice
variable {L₁ L₂ : IndependenceHypergraph V} {L₁' L₂' : IndependenceHypergraph V'}
/-- Induced independence morphism $\varphi_1 \cap \varphi_2$ for shared vertex maps (line 1183). -/
def independenceHomInf (φ₁ : IndependenceHypergraph.Hom L₁ L₁')
    (φ₂ : IndependenceHypergraph.Hom L₂ L₂') (hφ : ⇑φ₁ = ⇑φ₂) :
    IndependenceHypergraph.Hom (L₁ ⊓ L₂) (L₁' ⊓ L₂') :=
  ⟨φ₁, fun σ hσ ↦ by
    obtain ⟨τ₁, hτ₁, hEq₁⟩ := φ₁.map_face_coe' hσ.1
    obtain ⟨τ₂, hτ₂, hEq₂⟩ := φ₂.map_face_coe' hσ.2
    exact ⟨τ₁, ⟨hτ₁, Finset.coe_injective
      (hEq₁.trans ((congrArg (· '' (σ : Set V)) hφ).trans hEq₂.symm)) ▸ hτ₂⟩, hEq₁⟩⟩
@[simp] theorem coe_independenceHomInf (φ₁ : IndependenceHypergraph.Hom L₁ L₁')
    (φ₂ : IndependenceHypergraph.Hom L₂ L₂') (hφ : ⇑φ₁ = ⇑φ₂) :
    ⇑(independenceHomInf φ₁ φ₂ hφ) = ⇑φ₁ := by rfl
/-- Induced independence morphism $\varphi_1 \cup \varphi_2$ for shared vertex maps (line 1184). -/
def independenceHomSup (φ₁ : IndependenceHypergraph.Hom L₁ L₁')
    (φ₂ : IndependenceHypergraph.Hom L₂ L₂') (hφ : ⇑φ₁ = ⇑φ₂) :
    IndependenceHypergraph.Hom (L₁ ⊔ L₂) (L₁' ⊔ L₂') :=
  ⟨φ₁, fun σ hσ ↦ (IndependenceHypergraph.mem_sup.mp hσ).elim
    (fun h₁ ↦ let ⟨τ, hτ, hEq⟩ := φ₁.map_face_coe' h₁
      ⟨τ, IndependenceHypergraph.mem_sup.mpr (.inl hτ), hEq⟩)
    (fun h₂ ↦ let ⟨τ, hτ, hEq⟩ := φ₂.map_face_coe' h₂
      ⟨τ, IndependenceHypergraph.mem_sup.mpr (.inr hτ),
        hEq.trans (congrArg (· '' (σ : Set V)) hφ.symm)⟩)⟩
@[simp] theorem coe_independenceHomSup (φ₁ : IndependenceHypergraph.Hom L₁ L₁')
    (φ₂ : IndependenceHypergraph.Hom L₂ L₂') (hφ : ⇑φ₁ = ⇑φ₂) :
    ⇑(independenceHomSup φ₁ φ₂ hφ) = ⇑φ₁ := by rfl
end IndependenceLattice
end LatticeMaps

/-! ### 2. Abstract Mayer–Vietoris Short Exact Sequences and Sequence Morphisms -/

section AbstractMV
universe v

/-- Short-exact Mayer–Vietoris sequence `C₀ ⟶ C₁ ⊞ C₂ ⟶ C₃` in `HomologicalComplex (ModuleCat R) c`.
-/
structure MVShortExactSeq {R : Type v} [CommRing R] {c : ComplexShape ℕ}
    (C₀ C₁ C₂ C₃ : HomologicalComplex (ModuleCat R) c) where
  /-- Left intersection-to-summand inclusion `C₀ ⟶ C₁`. -/
  i₁ : C₀ ⟶ C₁
  /-- Right intersection-to-summand inclusion `C₀ ⟶ C₂`. -/
  i₂ : C₀ ⟶ C₂
  /-- Left summand-to-union inclusion `C₁ ⟶ C₃`. -/
  j₁ : C₁ ⟶ C₃
  /-- Right summand-to-union inclusion `C₂ ⟶ C₃`. -/
  j₂ : C₂ ⟶ C₃
  /-- Zero-composition identity `(i₁, -i₂) ≫ (j₁ + j₂) = 0`. -/
  comp_zero : biprod.lift i₁ (-i₂) ≫ biprod.desc j₁ j₂ = 0
  /-- Short exactness of `ShortComplex.mk (biprod.lift i₁ (-i₂)) (biprod.desc j₁ j₂) comp_zero`. -/
  shortExact : (ShortComplex.mk (biprod.lift i₁ (-i₂)) (biprod.desc j₁ j₂) comp_zero).ShortExact

namespace MVShortExactSeq
variable {R : Type v} [CommRing R] {c : ComplexShape ℕ}
  {C₀ C₁ C₂ C₃ : HomologicalComplex (ModuleCat R) c} (D : MVShortExactSeq C₀ C₁ C₂ C₃)
/-- Homology lift `H_n(C₀) ⟶ H_n(C₁) ⊞ H_n(C₂)` induced by `(i₁, -i₂)`. -/
def homologyLift (n : ℕ) : C₀.homology n ⟶ C₁.homology n ⊞ C₂.homology n :=
  biprod.lift (HomologicalComplex.homologyMap D.i₁ n) (-HomologicalComplex.homologyMap D.i₂ n)
/-- Homology descender `H_n(C₁) ⊞ H_n(C₂) ⟶ H_n(C₃)` induced by `j₁ + j₂`. -/
def homologyDesc (n : ℕ) : C₁.homology n ⊞ C₂.homology n ⟶ C₃.homology n :=
  biprod.desc (HomologicalComplex.homologyMap D.j₁ n) (HomologicalComplex.homologyMap D.j₂ n)
/-- Connecting homomorphism `δ : H_i(C₃) ⟶ H_j(C₀)` along `hij : c.Rel i j`. -/
def connecting (i j : ℕ) (hij : c.Rel i j) : C₃.homology i ⟶ C₀.homology j :=
  D.shortExact.δ i j hij
@[reassoc (attr := simp)] theorem connecting_comp_lift (i j : ℕ) (hij : c.Rel i j) :
    D.connecting i j hij ≫ D.homologyLift j = 0 := by
  simpa [connecting, homologyLift] using D.shortExact.δ_comp_biprod_lift_homologyMap i j hij
@[reassoc (attr := simp)] theorem lift_comp_desc (n : ℕ) :
    D.homologyLift n ≫ D.homologyDesc n = 0 := by
  simpa [homologyLift, homologyDesc] using
    HomologicalComplex.biprod_lift_homologyMap_comp_desc_homologyMap D.comp_zero n
@[reassoc (attr := simp)] theorem desc_comp_connecting (i j : ℕ) (hij : c.Rel i j) :
    D.homologyDesc i ≫ D.connecting i j hij = 0 :=
  D.shortExact.biprod_desc_homologyMap_comp_δ i j hij
/-- Exactness of the Mayer–Vietoris sequence at `H_j(C₀)`. -/
theorem exact_at_inter (i j : ℕ) (hij : c.Rel i j) :
    (ShortComplex.mk _ _ (D.connecting_comp_lift i j hij)).Exact := by
  refine (ShortComplex.exact_iff_of_iso ?_).2 (D.shortExact.biprod_homology_exact₁ i j hij)
  exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp [connecting]) (by simp [homologyLift])
/-- Exactness of the Mayer–Vietoris sequence at `H_n(C₁) ⊞ H_n(C₂)`. -/
theorem exact_at_biprod (n : ℕ) : (ShortComplex.mk _ _ (D.lift_comp_desc n)).Exact := by
  refine (ShortComplex.exact_iff_of_iso ?_).2 (D.shortExact.biprod_homology_exact₂ n)
  exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp [homologyLift]) (by simp [homologyDesc])
/-- Exactness of the Mayer–Vietoris sequence at `H_i(C₃)`. -/
theorem exact_at_union (i j : ℕ) (hij : c.Rel i j) :
    (ShortComplex.mk _ _ (D.desc_comp_connecting i j hij)).Exact :=
  D.shortExact.biprod_homology_exact₃ i j hij
end MVShortExactSeq

/-- Morphism of Mayer–Vietoris long exact sequences (`main.tex` lines 1227–1268). -/
@[ext] structure MVSeqMorphism {R : Type v} [CommRing R] {c : ComplexShape ℕ}
    {C₀ C₁ C₂ C₃ C₀' C₁' C₂' C₃' : HomologicalComplex (ModuleCat R) c}
    (D : MVShortExactSeq C₀ C₁ C₂ C₃) (D' : MVShortExactSeq C₀' C₁' C₂' C₃') where
  /-- Component on `H_n(C₀) ⟶ H_n(C₀')`. -/
  onInter : ∀ n : ℕ, C₀.homology n ⟶ C₀'.homology n
  /-- Component on `H_n(C₁) ⊞ H_n(C₂) ⟶ H_n(C₁') ⊞ H_n(C₂')`. -/
  onBiprod : ∀ n : ℕ, C₁.homology n ⊞ C₂.homology n ⟶ C₁'.homology n ⊞ C₂'.homology n
  /-- Component on `H_n(C₃) ⟶ H_n(C₃')`. -/
  onUnion : ∀ n : ℕ, C₃.homology n ⟶ C₃'.homology n
  /-- Commutativity of the left square at degree `n`. -/
  comm_lift : ∀ n : ℕ, D.homologyLift n ≫ onBiprod n = onInter n ≫ D'.homologyLift n
  /-- Commutativity of the middle square at degree `n`. -/
  comm_desc : ∀ n : ℕ, D.homologyDesc n ≫ onUnion n = onBiprod n ≫ D'.homologyDesc n
  /-- Commutativity of the connecting-homomorphism square along `hij : c.Rel i j`. -/
  comm_connecting : ∀ (i j : ℕ) (hij : c.Rel i j),
    D.connecting i j hij ≫ onInter j = onUnion i ≫ D'.connecting i j hij

namespace MVSeqMorphism
variable {R : Type v} [CommRing R] {c : ComplexShape ℕ}
  {A₀ A₁ A₂ A₃ B₀ B₁ B₂ B₃ C₀ C₁ C₂ C₃ E₀ E₁ E₂ E₃ : HomologicalComplex (ModuleCat R) c}
  {DA : MVShortExactSeq A₀ A₁ A₂ A₃} {DB : MVShortExactSeq B₀ B₁ B₂ B₃}
  {DC : MVShortExactSeq C₀ C₁ C₂ C₃} {DE : MVShortExactSeq E₀ E₁ E₂ E₃}
/-- Identity morphism on a Mayer–Vietoris long exact sequence. -/
def id (D : MVShortExactSeq A₀ A₁ A₂ A₃) : MVSeqMorphism D D :=
  ⟨fun _ ↦ 𝟙 _, fun _ ↦ 𝟙 _, fun _ ↦ 𝟙 _, fun _ ↦ by simp, fun _ ↦ by simp, fun _ _ _ ↦ by simp⟩
@[simp] theorem id_onInter (n : ℕ) : (id DA).onInter n = 𝟙 _ := by rfl
@[simp] theorem id_onBiprod (n : ℕ) : (id DA).onBiprod n = 𝟙 _ := by rfl
@[simp] theorem id_onUnion (n : ℕ) : (id DA).onUnion n = 𝟙 _ := by rfl
/-- Composition `Ψ.comp Φ` (`Ψ ∘ Φ`) of Mayer–Vietoris sequence morphisms. -/
def comp (Ψ : MVSeqMorphism DB DC) (Φ : MVSeqMorphism DA DB) : MVSeqMorphism DA DC :=
  ⟨fun n ↦ Φ.onInter n ≫ Ψ.onInter n, fun n ↦ Φ.onBiprod n ≫ Ψ.onBiprod n,
    fun n ↦ Φ.onUnion n ≫ Ψ.onUnion n,
    fun _ ↦ by rw [← Category.assoc, Φ.comm_lift, Category.assoc, Ψ.comm_lift, Category.assoc],
    fun _ ↦ by rw [← Category.assoc, Φ.comm_desc, Category.assoc, Ψ.comm_desc, Category.assoc],
    fun _ _ _ ↦ by
      rw [← Category.assoc, Φ.comm_connecting, Category.assoc, Ψ.comm_connecting, Category.assoc]⟩
@[simp] theorem comp_onInter (Ψ : MVSeqMorphism DB DC) (Φ : MVSeqMorphism DA DB) (n : ℕ) :
    (Ψ.comp Φ).onInter n = Φ.onInter n ≫ Ψ.onInter n := by rfl
@[simp] theorem comp_onBiprod (Ψ : MVSeqMorphism DB DC) (Φ : MVSeqMorphism DA DB) (n : ℕ) :
    (Ψ.comp Φ).onBiprod n = Φ.onBiprod n ≫ Ψ.onBiprod n := by rfl
@[simp] theorem comp_onUnion (Ψ : MVSeqMorphism DB DC) (Φ : MVSeqMorphism DA DB) (n : ℕ) :
    (Ψ.comp Φ).onUnion n = Φ.onUnion n ≫ Ψ.onUnion n := by rfl
@[simp] theorem comp_id (Φ : MVSeqMorphism DA DB) : Φ.comp (id DA) = Φ :=
  MVSeqMorphism.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp) (funext fun _ ↦ by simp)
@[simp] theorem id_comp (Φ : MVSeqMorphism DA DB) : (id DB).comp Φ = Φ :=
  MVSeqMorphism.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp) (funext fun _ ↦ by simp)
@[simp] theorem comp_assoc (Χ : MVSeqMorphism DC DE) (Ψ : MVSeqMorphism DB DC)
    (Φ : MVSeqMorphism DA DB) : (Χ.comp Ψ).comp Φ = Χ.comp (Ψ.comp Φ) :=
  MVSeqMorphism.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp) (funext fun _ ↦ by simp)
/-- Construct an `MVSeqMorphism` from four complex morphisms commuting with `(i₁, i₂, j₁, j₂)`. -/
def ofComplexMaps (f₀ : A₀ ⟶ B₀) (f₁ : A₁ ⟶ B₁) (f₂ : A₂ ⟶ B₂) (f₃ : A₃ ⟶ B₃)
    (h₀₁ : DA.i₁ ≫ f₁ = f₀ ≫ DB.i₁) (h₀₂ : DA.i₂ ≫ f₂ = f₀ ≫ DB.i₂)
    (h₁₃ : DA.j₁ ≫ f₃ = f₁ ≫ DB.j₁) (h₂₃ : DA.j₂ ≫ f₃ = f₂ ≫ DB.j₂) : MVSeqMorphism DA DB where
  onInter n := HomologicalComplex.homologyMap f₀ n
  onBiprod n :=
    biprod.map (HomologicalComplex.homologyMap f₁ n) (HomologicalComplex.homologyMap f₂ n)
  onUnion n := HomologicalComplex.homologyMap f₃ n
  comm_lift _ := by
    apply biprod.hom_ext <;>
      simp [MVShortExactSeq.homologyLift, ← HomologicalComplex.homologyMap_comp, h₀₁, h₀₂]
  comm_desc _ := by
    apply biprod.hom_ext' <;>
      simp [MVShortExactSeq.homologyDesc, ← HomologicalComplex.homologyMap_comp, h₁₃, h₂₃]
  comm_connecting i j hij :=
    let Φc : ShortComplex.mk _ _ DA.comp_zero ⟶ ShortComplex.mk _ _ DB.comp_zero :=
      { τ₁ := f₀, τ₂ := biprod.map f₁ f₂, τ₃ := f₃,
        comm₁₂ := by apply biprod.hom_ext <;> simp [h₀₁, h₀₂],
        comm₂₃ := by apply biprod.hom_ext' <;> simp [h₁₃, h₂₃] }
    HomologicalComplex.HomologySequence.δ_naturality Φc DA.shortExact DB.shortExact i j hij
@[simp] theorem ofComplexMaps_onInter {f₀ f₁ f₂ f₃ h₀₁ h₀₂ h₁₃ h₂₃} (n : ℕ) :
    (ofComplexMaps (DA := DA) (DB := DB) f₀ f₁ f₂ f₃ h₀₁ h₀₂ h₁₃ h₂₃).onInter n =
      HomologicalComplex.homologyMap f₀ n := by rfl
@[simp] theorem ofComplexMaps_onBiprod {f₀ f₁ f₂ f₃ h₀₁ h₀₂ h₁₃ h₂₃} (n : ℕ) :
    (ofComplexMaps (DA := DA) (DB := DB) f₀ f₁ f₂ f₃ h₀₁ h₀₂ h₁₃ h₂₃).onBiprod n =
      biprod.map (HomologicalComplex.homologyMap f₁ n) (HomologicalComplex.homologyMap f₂ n) := by
  rfl
@[simp] theorem ofComplexMaps_onUnion {f₀ f₁ f₂ f₃ h₀₁ h₀₂ h₁₃ h₂₃} (n : ℕ) :
    (ofComplexMaps (DA := DA) (DB := DB) f₀ f₁ f₂ f₃ h₀₁ h₀₂ h₁₃ h₂₃).onUnion n =
      HomologicalComplex.homologyMap f₃ n := by rfl
/-- Congruence of `ofComplexMaps` under equality of the four underlying complex morphisms. -/
theorem ofComplexMaps_congr {f₀ g₀ : A₀ ⟶ B₀} {f₁ g₁ : A₁ ⟶ B₁} {f₂ g₂ : A₂ ⟶ B₂}
    {f₃ g₃ : A₃ ⟶ B₃} {hf₀₁ hf₀₂ hf₁₃ hf₂₃ hg₀₁ hg₀₂ hg₁₃ hg₂₃}
    (h₀ : f₀ = g₀) (h₁ : f₁ = g₁) (h₂ : f₂ = g₂) (h₃ : f₃ = g₃) :
    ofComplexMaps (DA := DA) (DB := DB) f₀ f₁ f₂ f₃ hf₀₁ hf₀₂ hf₁₃ hf₂₃ =
      ofComplexMaps (DA := DA) (DB := DB) g₀ g₁ g₂ g₃ hg₀₁ hg₀₂ hg₁₃ hg₂₃ := by
  subst h₀ h₁ h₂ h₃; rfl
/-- `ofComplexMaps` of four identity morphisms equals `MVSeqMorphism.id`. -/
theorem ofComplexMaps_eq_id {f₀ : A₀ ⟶ A₀} {f₁ : A₁ ⟶ A₁} {f₂ : A₂ ⟶ A₂} {f₃ : A₃ ⟶ A₃}
    {h₀₁ h₀₂ h₁₃ h₂₃} (h₀ : f₀ = 𝟙 _) (h₁ : f₁ = 𝟙 _) (h₂ : f₂ = 𝟙 _) (h₃ : f₃ = 𝟙 _) :
    ofComplexMaps (DA := DA) (DB := DA) f₀ f₁ f₂ f₃ h₀₁ h₀₂ h₁₃ h₂₃ = id DA := by
  subst h₀ h₁ h₂ h₃
  exact MVSeqMorphism.ext (funext fun _ ↦ by simp)
    (funext fun _ ↦ by apply biprod.hom_ext <;> simp) (funext fun _ ↦ by simp)
/-- Functoriality of `ofComplexMaps` under composition of complex morphisms. -/
theorem ofComplexMaps_comp {g₀ : B₀ ⟶ C₀} {g₁ : B₁ ⟶ C₁} {g₂ : B₂ ⟶ C₂} {g₃ : B₃ ⟶ C₃}
    (hg₀₁) (hg₀₂) (hg₁₃) (hg₂₃) {f₀ : A₀ ⟶ B₀} {f₁ : A₁ ⟶ B₁} {f₂ : A₂ ⟶ B₂} {f₃ : A₃ ⟶ B₃}
    (hf₀₁) (hf₀₂) (hf₁₃) (hf₂₃) :
    (ofComplexMaps (DA := DB) (DB := DC) g₀ g₁ g₂ g₃ hg₀₁ hg₀₂ hg₁₃ hg₂₃).comp
      (ofComplexMaps (DA := DA) (DB := DB) f₀ f₁ f₂ f₃ hf₀₁ hf₀₂ hf₁₃ hf₂₃) =
      ofComplexMaps (DA := DA) (DB := DC) (f₀ ≫ g₀) (f₁ ≫ g₁) (f₂ ≫ g₂) (f₃ ≫ g₃)
        (by rw [← Category.assoc, hf₀₁, Category.assoc, hg₀₁, Category.assoc])
        (by rw [← Category.assoc, hf₀₂, Category.assoc, hg₀₂, Category.assoc])
        (by rw [← Category.assoc, hf₁₃, Category.assoc, hg₁₃, Category.assoc])
        (by rw [← Category.assoc, hf₂₃, Category.assoc, hg₂₃, Category.assoc]) :=
  MVSeqMorphism.ext (funext fun _ ↦ by simp [HomologicalComplex.homologyMap_comp])
    (funext fun _ ↦ by apply biprod.hom_ext <;> simp [HomologicalComplex.homologyMap_comp])
    (funext fun _ ↦ by simp [HomologicalComplex.homologyMap_comp])
end MVSeqMorphism
end AbstractMV

/-! ### 3. Constrained Simplicial and Independence Mayer–Vietoris Sequences -/

section MayerVietorisSequences
universe u v

private lemma mv_degreewise_exact_inj_surj {V : Type u} {R : Type v} [CommRing R]
    {H₀ H₁ H₂ H₃ : Hypergraph V} {k : ℤ}
    {i₁ : IntHyperedgeChain H₀ R k →ₗ[R] IntHyperedgeChain H₁ R k}
    {i₂ : IntHyperedgeChain H₀ R k →ₗ[R] IntHyperedgeChain H₂ R k}
    {j₁ : IntHyperedgeChain H₁ R k →ₗ[R] IntHyperedgeChain H₃ R k}
    {j₂ : IntHyperedgeChain H₂ R k →ₗ[R] IntHyperedgeChain H₃ R k}
    (hi₁ : ∀ x, intHyperedgeChainEmbed H₁ R k (i₁ x) = intHyperedgeChainEmbed H₀ R k x)
    (hi₂ : ∀ x, intHyperedgeChainEmbed H₂ R k (i₂ x) = intHyperedgeChainEmbed H₀ R k x)
    (hj₁ : ∀ y, intHyperedgeChainEmbed H₃ R k (j₁ y) = intHyperedgeChainEmbed H₁ R k y)
    (hj₂ : ∀ z, intHyperedgeChainEmbed H₃ R k (j₂ z) = intHyperedgeChainEmbed H₂ R k z)
    (hinter : finEdges H₀ = finEdges H₁ ∩ finEdges H₂)
    (hunion : finEdges H₃ = finEdges H₁ ∪ finEdges H₂) :
    Function.Exact (i₁.prod (-i₂)) (j₁.coprod j₂) ∧
      Function.Injective (i₁.prod (-i₂)) ∧ Function.Surjective (j₁.coprod j₂) := by
  refine ⟨?_, fun x₁ x₂ hx ↦ intHyperedgeChainEmbed_injective H₀ R k
    ((hi₁ x₁).symm.trans ((congrArg _ (congrArg Prod.fst hx)).trans (hi₁ x₂))), fun u ↦ ?_⟩
  · rintro ⟨y, z⟩; change j₁ y + j₂ z = 0 ↔ ∃ x, (i₁ x, -i₂ x) = (y, z)
    refine ⟨fun hsum ↦ ?_, fun ⟨x, hxy⟩ ↦ ?_⟩
    · have hyz := eq_neg_of_add_eq_zero_left (by rw [← hj₁, ← hj₂, ← map_add, hsum, map_zero] :
        intHyperedgeChainEmbed H₁ R k y + intHyperedgeChainEmbed H₂ R k z = 0)
      have hmem₁ : intHyperedgeChainEmbed H₁ R k y ∈ intHyperedgeSubmodule H₁ R k := by
        rw [← range_intHyperedgeChainEmbed]; exact LinearMap.mem_range_self _ y
      have hmem₂ : intHyperedgeChainEmbed H₁ R k y ∈ intHyperedgeSubmodule H₂ R k := by
        rw [hyz]; refine neg_mem ?_
        rw [← range_intHyperedgeChainEmbed]; exact LinearMap.mem_range_self _ z
      obtain ⟨x, hx⟩ : intHyperedgeChainEmbed H₁ R k y ∈
          LinearMap.range (intHyperedgeChainEmbed H₀ R k) := by
        rw [range_intHyperedgeChainEmbed, intHyperedgeSubmodule_def, Finsupp.mem_supported']
        intro e he; change ¬ e.1 ∈ finEdges H₀ at he
        rw [hinter, Set.mem_inter_iff, not_and_or] at he
        exact he.elim
          ((Finsupp.mem_supported' R _).mp (intHyperedgeSubmodule_def H₁ R k ▸ hmem₁) e)
          ((Finsupp.mem_supported' R _).mp (intHyperedgeSubmodule_def H₂ R k ▸ hmem₂) e)
      refine ⟨x, Prod.ext (intHyperedgeChainEmbed_injective H₁ R k ((hi₁ x).trans hx)) ?_⟩
      apply intHyperedgeChainEmbed_injective H₂ R k; rw [map_neg, hi₂, hx, hyz, neg_neg]
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy; apply intHyperedgeChainEmbed_injective H₃ R k
      rw [map_add, hj₁, map_neg, map_neg, hj₂, hi₁, hi₂, add_neg_cancel, map_zero]
  · classical
    let w := intHyperedgeChainEmbed H₃ R k u
    let p : IntDimEdge (completeFinsetHypergraph V) k → Prop := fun e ↦ e.1 ∈ finEdges H₁
    have hw₃ : w ∈ intHyperedgeSubmodule H₃ R k := by
      rw [← range_intHyperedgeChainEmbed]; exact LinearMap.mem_range_self _ u
    obtain ⟨y, hy⟩ : Finsupp.filter p w ∈ LinearMap.range (intHyperedgeChainEmbed H₁ R k) := by
      rw [range_intHyperedgeChainEmbed, intHyperedgeSubmodule_def, Finsupp.mem_supported']
      exact fun e he ↦ Finsupp.filter_apply_neg p w he
    obtain ⟨z, hz⟩ : Finsupp.filter (fun e ↦ ¬ p e) w ∈
        LinearMap.range (intHyperedgeChainEmbed H₂ R k) := by
      rw [range_intHyperedgeChainEmbed, intHyperedgeSubmodule_def, Finsupp.mem_supported']
      intro e he; by_cases hp : p e
      · exact Finsupp.filter_apply_neg (fun a ↦ ¬ p a) w (not_not.mpr hp)
      · rw [Finsupp.filter_apply_pos (fun a ↦ ¬ p a) w hp]
        refine (Finsupp.mem_supported' R w).mp (intHyperedgeSubmodule_def H₃ R k ▸ hw₃) e ?_
        change ¬ e.1 ∈ finEdges H₃; rw [hunion]; exact fun h ↦ h.elim hp he
    refine ⟨(y, z), intHyperedgeChainEmbed_injective H₃ R k ?_⟩
    rw [LinearMap.coprod_apply, map_add, hj₁, hj₂, hy, hz]; ext e
    simp only [Finsupp.coe_add, Pi.add_apply]; by_cases hp : p e
    · rw [Finsupp.filter_apply_pos p w hp,
        Finsupp.filter_apply_neg (fun a ↦ ¬ p a) w (not_not.mpr hp), add_zero]
    · rw [Finsupp.filter_apply_neg p w hp, Finsupp.filter_apply_pos (fun a ↦ ¬ p a) w hp, zero_add]

variable {V : Type u} {R : Type v} [LinearOrder V] [CommRing R]

private lemma embed_orientedIntChainMap_of_id {H₁ H₂ : Hypergraph V} (f : HypergraphHom H₁ H₂)
    (hf : ∀ x, f x = x) (hbij : Function.Bijective f) (k : ℤ) (x : IntHyperedgeChain H₁ R k) :
    intHyperedgeChainEmbed H₂ R k (orientedIntChainMap (R := R) f hbij k x) =
      intHyperedgeChainEmbed H₁ R k x := by
  have heq : Equiv.ofBijective ⇑f hbij = Equiv.refl V := by ext a; exact hf a
  rw [intHyperedgeChainEmbed_orientedIntChainMap, heq, orientedCompleteIntChainEquiv_refl]; rfl

section SimplicialMV
variable (K₁ K₂ : PreAbstractSimplicialComplex V) {t : ℕ} (α : ⋀[R]^(2 * t + 1) (V →₀ R)) (m : ℤ)
/-- Zero-composition identity for the chain-level Mayer–Vietoris sequence on `K₁, K₂`. -/
theorem simplicialMV_comp_eq_zero :
    biprod.lift (constrainedInclusionChainMap inf_le_left α m)
        (-constrainedInclusionChainMap inf_le_right α m) ≫
      biprod.desc (constrainedInclusionChainMap (K₂ := K₁ ⊔ K₂) le_sup_left α m)
        (constrainedInclusionChainMap (K₂ := K₁ ⊔ K₂) le_sup_right α m) = 0 := by
  rw [biprod.lift_desc, Preadditive.neg_comp, ← constrainedInclusionChainMap_trans,
    ← constrainedInclusionChainMap_trans, add_neg_cancel]
/-- Mayer–Vietoris short complex for `K₁, K₂` (`main.tex` lines 1087–1097). -/
abbrev simplicialMVShortComplex : ShortComplex (ChainComplex (ModuleCat R) ℕ) :=
  ShortComplex.mk (biprod.lift (constrainedInclusionChainMap inf_le_left α m)
    (-constrainedInclusionChainMap inf_le_right α m))
    (biprod.desc (constrainedInclusionChainMap le_sup_left α m)
      (constrainedInclusionChainMap le_sup_right α m)) (simplicialMV_comp_eq_zero K₁ K₂ α m)
/-- Short exactness of `simplicialMVShortComplex` in `ChainComplex (ModuleCat R) ℕ`. -/
theorem simplicialMVShortComplex_shortExact : (simplicialMVShortComplex K₁ K₂ α m).ShortExact := by
  have hid {A B : PreAbstractSimplicialComplex V} (h : A ≤ B) (k : ℤ) :=
    embed_orientedIntChainMap_of_id (R := R)
      (simplicialMapEquivHypergraphHom A B (SimplicialMap.inclusion h)) (fun _ ↦ by simp)
      ((coe_simplicialMapEquivHypergraphHom (SimplicialMap.inclusion h)).symm ▸
        bijective_simplicialMap_inclusion h) k
  have hlin := fun n ↦ mv_degreewise_exact_inj_surj (hid (A := K₁ ⊓ K₂) inf_le_left _)
    (hid (A := K₁ ⊓ K₂) inf_le_right _) (hid (B := K₁ ⊔ K₂) le_sup_left _)
    (hid (B := K₁ ⊔ K₂) le_sup_right (constrainedDeg t m n))
    (by simp only [finEdges_simplicialToHypergraph]; rfl)
    (by simp only [finEdges_simplicialToHypergraph]; rfl)
  exact HomologicalComplex.moduleCat_shortExact_biprod (simplicialMV_comp_eq_zero K₁ K₂ α m)
    (fun _ ↦ Iso.refl _) (fun _ ↦ Iso.refl _) (fun _ ↦ Iso.refl _) (fun _ ↦ Iso.refl _) _ _ _ _
    (fun _ ↦ by simp [constrainedInclusionChainMap_def])
    (fun _ ↦ by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp,
      HomologicalComplex.neg_f_apply, constrainedInclusionChainMap_def,
      constrainedSimplicialChainMap_f]; ext; rfl)
    (fun _ ↦ by simp [constrainedInclusionChainMap_def])
    (fun _ ↦ by simp [constrainedInclusionChainMap_def])
    (fun n ↦ (hlin n).1) (fun n ↦ (hlin n).2.1) (fun n ↦ (hlin n).2.2)
/-- Short-exact Mayer–Vietoris sequence for a pair of simplicial complexes `K₁, K₂`. -/
abbrev simplicialMVSeq :
    MVShortExactSeq (constrainedChainComplex (K₁ ⊓ K₂) α m) (constrainedChainComplex K₁ α m)
      (constrainedChainComplex K₂ α m) (constrainedChainComplex (K₁ ⊔ K₂) α m) :=
  ⟨constrainedInclusionChainMap inf_le_left α m, constrainedInclusionChainMap inf_le_right α m,
    constrainedInclusionChainMap le_sup_left α m, constrainedInclusionChainMap le_sup_right α m,
    simplicialMV_comp_eq_zero K₁ K₂ α m, simplicialMVShortComplex_shortExact K₁ K₂ α m⟩
/-- First homomorphism in `(\ref{eq-lex1a})`. -/
abbrev simplicialMVHomologyLift (n : ℕ) := (simplicialMVSeq K₁ K₂ α m).homologyLift n
/-- Second homomorphism in `(\ref{eq-lex1a})`. -/
abbrev simplicialMVHomologyDesc (n : ℕ) := (simplicialMVSeq K₁ K₂ α m).homologyDesc n
/-- Connecting homomorphism $\delta_n$ of `(\ref{eq-lex1a})` (lines 1092–1096). -/
abbrev simplicialMVConnecting (n : ℕ) := (simplicialMVSeq K₁ K₂ α m).connecting (n + 1) n rfl
/-- Exactness of `(\ref{eq-lex1a})` at $H_n(\mathcal{K}_1 \cap \mathcal{K}_2, \alpha, m)$. -/
theorem simplicialMV_exact_at_inter (n : ℕ) :
    (ShortComplex.mk _ _
      ((simplicialMVSeq K₁ K₂ α m).connecting_comp_lift (n + 1) n rfl)).Exact :=
  (simplicialMVSeq K₁ K₂ α m).exact_at_inter (n + 1) n rfl
/-- Exactness of `(\ref{eq-lex1a})` at $H_n(\mathcal{K}_1) \oplus H_n(\mathcal{K}_2)$. -/
theorem simplicialMV_exact_at_biprod (n : ℕ) :
    (ShortComplex.mk _ _ ((simplicialMVSeq K₁ K₂ α m).lift_comp_desc n)).Exact :=
  (simplicialMVSeq K₁ K₂ α m).exact_at_biprod n
/-- Exactness of `(\ref{eq-lex1a})` at $H_{n+1}(\mathcal{K}_1 \cup \mathcal{K}_2, \alpha, m)$. -/
theorem simplicialMV_exact_at_union (n : ℕ) :
    (ShortComplex.mk _ _
      ((simplicialMVSeq K₁ K₂ α m).desc_comp_connecting (n + 1) n rfl)).Exact :=
  (simplicialMVSeq K₁ K₂ α m).exact_at_union (n + 1) n rfl
end SimplicialMV

section IndependenceMV
variable (L₁ L₂ : IndependenceHypergraph V) {t : ℕ} (ω : ⋀[R]^(2 * t + 1) (V →₀ R)) (m : ℤ)
/-- Zero-composition identity for the cochain-level Mayer–Vietoris sequence on `L₁, L₂`. -/
theorem independenceMV_comp_eq_zero :
    biprod.lift (constrainedInclusionCochainMap inf_le_left ω m)
        (-constrainedInclusionCochainMap inf_le_right ω m) ≫
      biprod.desc (constrainedInclusionCochainMap (L₂ := L₁ ⊔ L₂) le_sup_left ω m)
        (constrainedInclusionCochainMap (L₂ := L₁ ⊔ L₂) le_sup_right ω m) = 0 := by
  rw [biprod.lift_desc, Preadditive.neg_comp, ← constrainedInclusionCochainMap_trans,
    ← constrainedInclusionCochainMap_trans, add_neg_cancel]
/-- Mayer–Vietoris short complex for `L₁, L₂` (`main.tex` lines 1099–1105). -/
abbrev independenceMVShortComplex : ShortComplex (CochainComplex (ModuleCat R) ℕ) :=
  ShortComplex.mk (biprod.lift (constrainedInclusionCochainMap inf_le_left ω m)
    (-constrainedInclusionCochainMap inf_le_right ω m))
    (biprod.desc (constrainedInclusionCochainMap le_sup_left ω m)
      (constrainedInclusionCochainMap le_sup_right ω m)) (independenceMV_comp_eq_zero L₁ L₂ ω m)
/-- Short exactness of `independenceMVShortComplex` in `CochainComplex (ModuleCat R) ℕ`. -/
theorem independenceMVShortComplex_shortExact :
    (independenceMVShortComplex L₁ L₂ ω m).ShortExact := by
  have hid {A B : IndependenceHypergraph V} (h : A ≤ B) (k : ℤ) :=
    embed_orientedIntChainMap_of_id (R := R)
      (IndependenceHypergraph.Hom.equivHypergraphHom A B (IndependenceHypergraph.Hom.inclusion h))
      (fun _ ↦ by simp) ((IndependenceHypergraph.Hom.coe_equivHypergraphHom
        (IndependenceHypergraph.Hom.inclusion h)).symm ▸ bijective_independenceHom_inclusion h) k
  have hlin := fun n ↦ mv_degreewise_exact_inj_surj (hid (A := L₁ ⊓ L₂) inf_le_left _)
    (hid (A := L₁ ⊓ L₂) inf_le_right _) (hid (B := L₁ ⊔ L₂) le_sup_left _)
    (hid (B := L₁ ⊔ L₂) le_sup_right (constrainedDeg t m n))
    (by simp only [IndependenceHypergraph.finEdges_toHypergraph]; rfl)
    (by simp only [IndependenceHypergraph.finEdges_toHypergraph]; rfl)
  exact HomologicalComplex.moduleCat_shortExact_biprod (independenceMV_comp_eq_zero L₁ L₂ ω m)
    (fun _ ↦ Iso.refl _) (fun _ ↦ Iso.refl _) (fun _ ↦ Iso.refl _) (fun _ ↦ Iso.refl _) _ _ _ _
    (fun _ ↦ by simp [constrainedInclusionCochainMap_def])
    (fun _ ↦ by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp,
      HomologicalComplex.neg_f_apply, constrainedInclusionCochainMap_def,
      constrainedIndependenceCochainMap_f]; ext; rfl)
    (fun _ ↦ by simp [constrainedInclusionCochainMap_def])
    (fun _ ↦ by simp [constrainedInclusionCochainMap_def])
    (fun n ↦ (hlin n).1) (fun n ↦ (hlin n).2.1) (fun n ↦ (hlin n).2.2)
/-- Short-exact Mayer–Vietoris sequence for a pair of independence hypergraphs `L₁, L₂`. -/
abbrev independenceMVSeq :
    MVShortExactSeq (constrainedCochainComplex (L₁ ⊓ L₂) ω m) (constrainedCochainComplex L₁ ω m)
      (constrainedCochainComplex L₂ ω m) (constrainedCochainComplex (L₁ ⊔ L₂) ω m) :=
  ⟨constrainedInclusionCochainMap inf_le_left ω m, constrainedInclusionCochainMap inf_le_right ω m,
    constrainedInclusionCochainMap le_sup_left ω m, constrainedInclusionCochainMap le_sup_right ω m,
    independenceMV_comp_eq_zero L₁ L₂ ω m, independenceMVShortComplex_shortExact L₁ L₂ ω m⟩
/-- First homomorphism in `(\ref{eq-lex2b})`. -/
abbrev independenceMVHomologyLift (n : ℕ) := (independenceMVSeq L₁ L₂ ω m).homologyLift n
/-- Second homomorphism in `(\ref{eq-lex2b})`. -/
abbrev independenceMVHomologyDesc (n : ℕ) := (independenceMVSeq L₁ L₂ ω m).homologyDesc n
/-- Connecting homomorphism $\delta^n$ of `(\ref{eq-lex2b})` (lines 1100–1105). -/
abbrev independenceMVConnecting (n : ℕ) :=
  (independenceMVSeq L₁ L₂ ω m).connecting n (n + 1) rfl
/-- Exactness of `(\ref{eq-lex2b})` at $H^{n+1}(\mathcal{L}_1 \cap \mathcal{L}_2, \omega, m)$. -/
theorem independenceMV_exact_at_inter (n : ℕ) :
    (ShortComplex.mk _ _
      ((independenceMVSeq L₁ L₂ ω m).connecting_comp_lift n (n + 1) rfl)).Exact :=
  (independenceMVSeq L₁ L₂ ω m).exact_at_inter n (n + 1) rfl
/-- Exactness of `(\ref{eq-lex2b})` at $H^n(\mathcal{L}_1) \oplus H^n(\mathcal{L}_2)$. -/
theorem independenceMV_exact_at_biprod (n : ℕ) :
    (ShortComplex.mk _ _ ((independenceMVSeq L₁ L₂ ω m).lift_comp_desc n)).Exact :=
  (independenceMVSeq L₁ L₂ ω m).exact_at_biprod n
/-- Exactness of `(\ref{eq-lex2b})` at $H^n(\mathcal{L}_1 \cup \mathcal{L}_2, \omega, m)$. -/
theorem independenceMV_exact_at_union (n : ℕ) :
    (ShortComplex.mk _ _
      ((independenceMVSeq L₁ L₂ ω m).desc_comp_connecting n (n + 1) rfl)).Exact :=
  (independenceMVSeq L₁ L₂ ω m).exact_at_union n (n + 1) rfl
end IndependenceMV

/-- Morphism $\Phi_* : \mathbf{MV}_*(\mathcal{K}_1, \mathcal{K}_2, \alpha, m) \to
\mathbf{MV}_*(\mathcal{K}'_1, \mathcal{K}'_2, \alpha', m')$ (`main.tex` lines 1227–1247). -/
abbrev SimplicialMVMorphism {V' : Type u} [LinearOrder V']
    (K₁ K₂ : PreAbstractSimplicialComplex V) {t : ℕ} (α : ⋀[R]^(2 * t + 1) (V →₀ R)) (m : ℤ)
    (K₁' K₂' : PreAbstractSimplicialComplex V') {t' : ℕ} (α' : ⋀[R]^(2 * t' + 1) (V' →₀ R))
    (m' : ℤ) :=
  MVSeqMorphism (simplicialMVSeq K₁ K₂ α m) (simplicialMVSeq K₁' K₂' α' m')
/-- Morphism $\Phi^* : \mathbf{MV}^*(\mathcal{L}_1, \mathcal{L}_2, \omega, m) \to
\mathbf{MV}^*(\mathcal{L}'_1, \mathcal{L}'_2, \omega', m')$ (`main.tex` lines 1248–1268). -/
abbrev IndependenceMVMorphism {V' : Type u} [LinearOrder V']
    (L₁ L₂ : IndependenceHypergraph V) {t : ℕ} (ω : ⋀[R]^(2 * t + 1) (V →₀ R)) (m : ℤ)
    (L₁' L₂' : IndependenceHypergraph V') {t' : ℕ} (ω' : ⋀[R]^(2 * t' + 1) (V' →₀ R)) (m' : ℤ) :=
  MVSeqMorphism (independenceMVSeq L₁ L₂ ω m) (independenceMVSeq L₁' L₂' ω' m')
end MayerVietorisSequences

/-! ### 4. Proposition 4.1: Vertex-Bijection Functoriality on Mayer–Vietoris Sequences -/

section Proposition41
universe u v

/-- Congruence of `extPowerEquivOfEquiv R (Equiv.ofBijective f hf)` under equality of functions. -/
theorem extPowerEquivOfBijective_congr {V V' : Type u} {R : Type v} [CommRing R] {f g : V → V'}
    (hf : Function.Bijective f) (hg : Function.Bijective g) (hfg : f = g) (k : ℕ)
    (x : ⋀[R]^k (V →₀ R)) :
    extPowerEquivOfEquiv R (Equiv.ofBijective f hf) k x =
      extPowerEquivOfEquiv R (Equiv.ofBijective g hg) k x := by congr 2; ext v; exact congrFun hfg v

open IndependenceHypergraph (Hom)
variable {V V' : Type u} {R : Type v} [LinearOrder V] [LinearOrder V'] [CommRing R]

private lemma simplicialChainMap_congr {A : PreAbstractSimplicialComplex V}
    {A' : PreAbstractSimplicialComplex V'} {φ φ' : SimplicialMap A A'} (h : φ = φ')
    {hbij : Function.Bijective φ} {hbij' : Function.Bijective φ'} {t : ℕ}
    {α : ⋀[R]^(2 * t + 1) (V →₀ R)} {α' : ⋀[R]^(2 * t + 1) (V' →₀ R)}
    {hα : extPowerEquivOfEquiv R (Equiv.ofBijective φ hbij) (2 * t + 1) α = α'}
    {hα' : extPowerEquivOfEquiv R (Equiv.ofBijective φ' hbij') (2 * t + 1) α = α'} (m : ℤ) :
    constrainedSimplicialChainMap φ hbij hα m = constrainedSimplicialChainMap φ' hbij' hα' m := by
  subst h; rfl
private lemma independenceCochainMap_congr {A : IndependenceHypergraph V}
    {A' : IndependenceHypergraph V'} {φ φ' : Hom A A'} (h : φ = φ')
    {hbij : Function.Bijective φ} {hbij' : Function.Bijective φ'} {t : ℕ}
    {ω : ⋀[R]^(2 * t + 1) (V →₀ R)} {ω' : ⋀[R]^(2 * t + 1) (V' →₀ R)}
    {hω : extPowerEquivOfEquiv R (Equiv.ofBijective φ hbij) (2 * t + 1) ω = ω'}
    {hω' : extPowerEquivOfEquiv R (Equiv.ofBijective φ' hbij') (2 * t + 1) ω = ω'} (m : ℤ) :
    constrainedIndependenceCochainMap φ hbij hω m =
      constrainedIndependenceCochainMap φ' hbij' hω' m := by subst h; rfl
private lemma simplicialChainMap_comp_eq {V'' : Type u} [LinearOrder V'']
    {A : PreAbstractSimplicialComplex V} {B : PreAbstractSimplicialComplex V'}
    {C : PreAbstractSimplicialComplex V''} (ψ : SimplicialMap B C) (hψ : Function.Bijective ψ)
    (φ : SimplicialMap A B) (hφ : Function.Bijective φ) (χ : SimplicialMap A C)
    (hχ : Function.Bijective χ) (hEq : ψ.comp φ = χ) {t : ℕ} {α : ⋀[R]^(2 * t + 1) (V →₀ R)}
    {α' : ⋀[R]^(2 * t + 1) (V' →₀ R)} {α'' : ⋀[R]^(2 * t + 1) (V'' →₀ R)}
    (hα : extPowerEquivOfEquiv R (Equiv.ofBijective φ hφ) (2 * t + 1) α = α')
    (hα' : extPowerEquivOfEquiv R (Equiv.ofBijective ψ hψ) (2 * t + 1) α' = α'')
    (hα'' : extPowerEquivOfEquiv R (Equiv.ofBijective χ hχ) (2 * t + 1) α = α'') (m : ℤ) :
    constrainedSimplicialChainMap φ hφ hα m ≫ constrainedSimplicialChainMap ψ hψ hα' m =
      constrainedSimplicialChainMap χ hχ hα'' m :=
  (constrainedSimplicialChainMap_comp ψ hψ φ hφ (hEq ▸ hχ) hα hα'
    ((extPowerEquivOfBijective_congr _ _ (congrArg DFunLike.coe hEq) _ α).trans hα'') m).symm.trans
    (simplicialChainMap_congr hEq m)
private lemma independenceCochainMap_comp_eq {V'' : Type u} [LinearOrder V'']
    {A : IndependenceHypergraph V} {B : IndependenceHypergraph V'} {C : IndependenceHypergraph V''}
    (ψ : Hom B C) (hψ : Function.Bijective ψ) (φ : Hom A B) (hφ : Function.Bijective φ)
    (χ : Hom A C) (hχ : Function.Bijective χ) (hEq : ψ.comp φ = χ) {t : ℕ}
    {ω : ⋀[R]^(2 * t + 1) (V →₀ R)} {ω' : ⋀[R]^(2 * t + 1) (V' →₀ R)}
    {ω'' : ⋀[R]^(2 * t + 1) (V'' →₀ R)}
    (hω : extPowerEquivOfEquiv R (Equiv.ofBijective φ hφ) (2 * t + 1) ω = ω')
    (hω' : extPowerEquivOfEquiv R (Equiv.ofBijective ψ hψ) (2 * t + 1) ω' = ω'')
    (hω'' : extPowerEquivOfEquiv R (Equiv.ofBijective χ hχ) (2 * t + 1) ω = ω'') (m : ℤ) :
    constrainedIndependenceCochainMap φ hφ hω m ≫ constrainedIndependenceCochainMap ψ hψ hω' m =
      constrainedIndependenceCochainMap χ hχ hω'' m :=
  (constrainedIndependenceCochainMap_comp ψ hψ φ hφ (hEq ▸ hχ) hω hω'
    ((extPowerEquivOfBijective_congr _ _ (congrArg DFunLike.coe hEq) _ ω).trans hω'') m).symm.trans
    (independenceCochainMap_congr hEq m)
/-- Naturality of `constrainedInclusionChainMap` with respect to `constrainedSimplicialChainMap`. -/
theorem inclusion_comp_simplicialChainMap {A B : PreAbstractSimplicialComplex V}
    {A' B' : PreAbstractSimplicialComplex V'} (hAB : A ≤ B) (hA'B' : A' ≤ B')
    (φA : SimplicialMap A A') (hbijA : Function.Bijective φA) (φB : SimplicialMap B B')
    (hbijB : Function.Bijective φB) (hφ : ⇑φA = ⇑φB) {t : ℕ} {α : ⋀[R]^(2 * t + 1) (V →₀ R)}
    {α' : ⋀[R]^(2 * t + 1) (V' →₀ R)}
    (hαA : extPowerEquivOfEquiv R (Equiv.ofBijective φA hbijA) (2 * t + 1) α = α')
    (hαB : extPowerEquivOfEquiv R (Equiv.ofBijective φB hbijB) (2 * t + 1) α = α') (m : ℤ) :
    constrainedInclusionChainMap hAB α m ≫ constrainedSimplicialChainMap φB hbijB hαB m =
      constrainedSimplicialChainMap φA hbijA hαA m ≫ constrainedInclusionChainMap hA'B' α' m := by
  have hbijR : Function.Bijective ((SimplicialMap.inclusion hA'B').comp φA) := by
    rw [SimplicialMap.coe_comp]; exact (bijective_simplicialMap_inclusion hA'B').comp hbijA
  have hαR := (extPowerEquivOfBijective_congr hbijR hbijA (by ext v; simp) _ α).trans hαA
  rw [constrainedInclusionChainMap_def, constrainedInclusionChainMap_def]
  exact (simplicialChainMap_comp_eq φB hbijB _ _ _ hbijR
    (by apply DFunLike.coe_injective; ext v; simp [congrFun hφ]) _ hαB hαR m).trans
    (simplicialChainMap_comp_eq _ _ φA hbijA _ hbijR rfl hαA _ hαR m).symm
/-- Naturality of `constrainedInclusionCochainMap` with `constrainedIndependenceCochainMap`. -/
theorem inclusion_comp_independenceCochainMap {A B : IndependenceHypergraph V}
    {A' B' : IndependenceHypergraph V'} (hAB : A ≤ B) (hA'B' : A' ≤ B') (φA : Hom A A')
    (hbijA : Function.Bijective φA) (φB : Hom B B') (hbijB : Function.Bijective φB)
    (hφ : ⇑φA = ⇑φB) {t : ℕ} {ω : ⋀[R]^(2 * t + 1) (V →₀ R)} {ω' : ⋀[R]^(2 * t + 1) (V' →₀ R)}
    (hωA : extPowerEquivOfEquiv R (Equiv.ofBijective φA hbijA) (2 * t + 1) ω = ω')
    (hωB : extPowerEquivOfEquiv R (Equiv.ofBijective φB hbijB) (2 * t + 1) ω = ω') (m : ℤ) :
    constrainedInclusionCochainMap hAB ω m ≫ constrainedIndependenceCochainMap φB hbijB hωB m =
      constrainedIndependenceCochainMap φA hbijA hωA m ≫
        constrainedInclusionCochainMap hA'B' ω' m := by
  have hbijR : Function.Bijective ((Hom.inclusion hA'B').comp φA) := by
    rw [Hom.coe_comp]; exact (bijective_independenceHom_inclusion hA'B').comp hbijA
  have hωR := (extPowerEquivOfBijective_congr hbijR hbijA (by ext v; simp) _ ω).trans hωA
  rw [constrainedInclusionCochainMap_def, constrainedInclusionCochainMap_def]
  exact (independenceCochainMap_comp_eq φB hbijB _ _ _ hbijR
    (by apply DFunLike.coe_injective; ext v; simp [congrFun hφ]) _ hωB hωR m).trans
    (independenceCochainMap_comp_eq _ _ φA hbijA _ hbijR rfl hωA _ hωR m).symm

/-- Homology map $\varphi_*$ for a vertex-bijective simplicial map (Proposition 4.1(1)). -/
def constrainedSimplicialHomologyMap {K : PreAbstractSimplicialComplex V}
    {K' : PreAbstractSimplicialComplex V'} (φ : SimplicialMap K K') (hbij : Function.Bijective φ)
    {t : ℕ} {α : ⋀[R]^(2 * t + 1) (V →₀ R)} {α' : ⋀[R]^(2 * t + 1) (V' →₀ R)}
    (hα : extPowerEquivOfEquiv R (Equiv.ofBijective φ hbij) (2 * t + 1) α = α') (m : ℤ) (n : ℕ) :
    constrainedHomology K α m n ⟶ constrainedHomology K' α' m n :=
  HomologicalComplex.homologyMap (constrainedSimplicialChainMap φ hbij hα m) n
/-- **Proposition 4.1(1)** (`\label{pr-5.a1}`, lines 1152–1175): functoriality of
`(\ref{eq-diag-k})` under vertex-bijective simplicial maps. -/
theorem constrainedSimplicialHomologyMap_comp_evenHomologyMap {K : PreAbstractSimplicialComplex V}
    {K' : PreAbstractSimplicialComplex V'} (φ : SimplicialMap K K') (hbij : Function.Bijective φ)
    {t s : ℕ} {α : ⋀[R]^(2 * t + 1) (V →₀ R)} {α' : ⋀[R]^(2 * t + 1) (V' →₀ R)}
    (hα : extPowerEquivOfEquiv R (Equiv.ofBijective φ hbij) (2 * t + 1) α = α')
    {β : ⋀[R]^(2 * s) (V →₀ R)} {β' : ⋀[R]^(2 * s) (V' →₀ R)}
    (hβ : extPowerEquivOfEquiv R (Equiv.ofBijective φ hbij) (2 * s) β = β')
    {m m' : ℤ} (hm : m - 2 * (s : ℤ) = m') (n : ℕ) :
    constrainedEvenHomologyMap K α β hm n ≫ constrainedSimplicialHomologyMap φ hbij hα m' n =
      constrainedSimplicialHomologyMap φ hbij hα m n ≫
        constrainedEvenHomologyMap K' α' β' hm n := by
  rw [constrainedSimplicialHomologyMap, constrainedSimplicialHomologyMap,
    constrainedEvenHomologyMap_def, constrainedEvenHomologyMap_def,
    ← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
    constrainedSimplicialChainMap_comp_evenChainMap φ hbij hα hβ hm]

/-- **Proposition 4.1(1)** (`\label{pr-5.a1}`, lines 1124–1151): morphism of Mayer–Vietoris
sequences `(\ref{eq-lex1a})` induced by simplicial maps sharing a bijective vertex map. -/
abbrev simplicialBijectionMVMorphism {K₁ K₂ : PreAbstractSimplicialComplex V}
    {K₁' K₂' : PreAbstractSimplicialComplex V'} (φ₁ : SimplicialMap K₁ K₁')
    (φ₂ : SimplicialMap K₂ K₂') (hφ : ⇑φ₁ = ⇑φ₂) (hbij : Function.Bijective φ₁) {t : ℕ}
    {α : ⋀[R]^(2 * t + 1) (V →₀ R)} {α' : ⋀[R]^(2 * t + 1) (V' →₀ R)}
    (hα : extPowerEquivOfEquiv R (Equiv.ofBijective φ₁ hbij) (2 * t + 1) α = α') (m : ℤ) :
    SimplicialMVMorphism K₁ K₂ α m K₁' K₂' α' m :=
  let hbij₀ : Function.Bijective (simplicialMapInf φ₁ φ₂ hφ) :=
    (coe_simplicialMapInf φ₁ φ₂ hφ).symm ▸ hbij
  let hbij₂ : Function.Bijective φ₂ := hφ ▸ hbij
  let hbij₃ : Function.Bijective (simplicialMapSup φ₁ φ₂ hφ) :=
    (coe_simplicialMapSup φ₁ φ₂ hφ).symm ▸ hbij
  have hα₀ :=
    (extPowerEquivOfBijective_congr hbij₀ hbij (coe_simplicialMapInf φ₁ φ₂ hφ) _ α).trans hα
  have hα₂ := (extPowerEquivOfBijective_congr hbij₂ hbij hφ.symm _ α).trans hα
  have hα₃ :=
    (extPowerEquivOfBijective_congr hbij₃ hbij (coe_simplicialMapSup φ₁ φ₂ hφ) _ α).trans hα
  MVSeqMorphism.ofComplexMaps
    (constrainedSimplicialChainMap (simplicialMapInf φ₁ φ₂ hφ) hbij₀ hα₀ m)
    (constrainedSimplicialChainMap φ₁ hbij hα m) (constrainedSimplicialChainMap φ₂ hbij₂ hα₂ m)
    (constrainedSimplicialChainMap (simplicialMapSup φ₁ φ₂ hφ) hbij₃ hα₃ m)
    (by exact inclusion_comp_simplicialChainMap inf_le_left inf_le_left _ hbij₀ φ₁ hbij
          (coe_simplicialMapInf _ _ _) hα₀ hα m)
    (by exact inclusion_comp_simplicialChainMap inf_le_right inf_le_right _ hbij₀ φ₂ hbij₂
          ((coe_simplicialMapInf _ _ _).trans hφ) hα₀ hα₂ m)
    (by exact inclusion_comp_simplicialChainMap le_sup_left le_sup_left φ₁ hbij _ hbij₃
          (coe_simplicialMapSup _ _ _).symm hα hα₃ m)
    (by exact inclusion_comp_simplicialChainMap le_sup_right le_sup_right φ₂ hbij₂ _ hbij₃
          (hφ.symm.trans (coe_simplicialMapSup _ _ _).symm) hα₂ hα₃ m)
@[simp] theorem simplicialBijectionMVMorphism_id (K₁ K₂ : PreAbstractSimplicialComplex V)
    (hφ : ⇑(SimplicialMap.id K₁) = ⇑(SimplicialMap.id K₂))
    (hbij : Function.Bijective (SimplicialMap.id K₁)) {t : ℕ} (α : ⋀[R]^(2 * t + 1) (V →₀ R))
    (hα : extPowerEquivOfEquiv R (Equiv.ofBijective _ hbij) (2 * t + 1) α = α) (m : ℤ) :
    simplicialBijectionMVMorphism (.id K₁) (.id K₂) hφ hbij hα m =
      MVSeqMorphism.id (simplicialMVSeq K₁ K₂ α m) := by
  have h₀ : simplicialMapInf (.id K₁) (.id K₂) hφ = .id (K₁ ⊓ K₂) :=
    DFunLike.coe_injective (by simp)
  have h₃ : simplicialMapSup (.id K₁) (.id K₂) hφ = .id (K₁ ⊔ K₂) :=
    DFunLike.coe_injective (by simp)
  dsimp only [simplicialBijectionMVMorphism]
  refine MVSeqMorphism.ofComplexMaps_eq_id ?_ (constrainedSimplicialChainMap_id K₁ _ α _ m)
    (constrainedSimplicialChainMap_id K₂ _ α _ m) ?_
  · exact (simplicialChainMap_congr h₀
      (hbij' := by rw [SimplicialMap.coe_id]; exact Function.bijective_id)
      (hα' := extPowerEquivOfEquiv_of_eq_refl R (fun _ ↦ by simp [SimplicialMap.id_apply]) _ _ α)
      m).trans (constrainedSimplicialChainMap_id _ _ α _ m)
  · exact (simplicialChainMap_congr h₃
      (hbij' := by rw [SimplicialMap.coe_id]; exact Function.bijective_id)
      (hα' := extPowerEquivOfEquiv_of_eq_refl R (fun _ ↦ by simp [SimplicialMap.id_apply]) _ _ α)
      m).trans (constrainedSimplicialChainMap_id _ _ α _ m)
/-- Composition functoriality of `simplicialBijectionMVMorphism` (Proposition 4.1(1)). -/
theorem simplicialBijectionMVMorphism_comp {V'' : Type u} [LinearOrder V'']
    {K₁ K₂ : PreAbstractSimplicialComplex V} {K₁' K₂' : PreAbstractSimplicialComplex V'}
    {K₁'' K₂'' : PreAbstractSimplicialComplex V''}
    (ψ₁ : SimplicialMap K₁' K₁'') (ψ₂ : SimplicialMap K₂' K₂'') (hψ : ⇑ψ₁ = ⇑ψ₂)
    (hbijψ : Function.Bijective ψ₁) (φ₁ : SimplicialMap K₁ K₁') (φ₂ : SimplicialMap K₂ K₂')
    (hφ : ⇑φ₁ = ⇑φ₂) (hbijφ : Function.Bijective φ₁) {t : ℕ} {α : ⋀[R]^(2 * t + 1) (V →₀ R)}
    {α' : ⋀[R]^(2 * t + 1) (V' →₀ R)} {α'' : ⋀[R]^(2 * t + 1) (V'' →₀ R)}
    (hα : extPowerEquivOfEquiv R (Equiv.ofBijective φ₁ hbijφ) (2 * t + 1) α = α')
    (hα' : extPowerEquivOfEquiv R (Equiv.ofBijective ψ₁ hbijψ) (2 * t + 1) α' = α'')
    (hα'' : extPowerEquivOfEquiv R (Equiv.ofBijective (ψ₁.comp φ₁)
      (by rw [SimplicialMap.coe_comp]; exact hbijψ.comp hbijφ)) (2 * t + 1) α = α'') (m : ℤ) :
    (simplicialBijectionMVMorphism ψ₁ ψ₂ hψ hbijψ hα' m).comp
        (simplicialBijectionMVMorphism φ₁ φ₂ hφ hbijφ hα m) =
      simplicialBijectionMVMorphism (ψ₁.comp φ₁) (ψ₂.comp φ₂)
        (by ext v; simp [congrFun hψ, congrFun hφ]) _ hα'' m := by
  dsimp only [simplicialBijectionMVMorphism]; rw [MVSeqMorphism.ofComplexMaps_comp]
  exact MVSeqMorphism.ofComplexMaps_congr
    (simplicialChainMap_comp_eq _ _ _ _ _ _ (DFunLike.coe_injective (by simp)) _ _ _ m)
    (simplicialChainMap_comp_eq ψ₁ hbijψ φ₁ hbijφ _ _ rfl hα hα' hα'' m)
    (simplicialChainMap_comp_eq ψ₂ _ φ₂ _ _ _ rfl _ _ _ m)
    (simplicialChainMap_comp_eq _ _ _ _ _ _ (DFunLike.coe_injective (by simp)) _ _ _ m)

/-- Cohomology map $\varphi^*$ for a vertex-bijective independence morphism (Proposition 4.1(2)). -/
def constrainedIndependenceCohomologyMap {L : IndependenceHypergraph V}
    {L' : IndependenceHypergraph V'} (φ : Hom L L') (hbij : Function.Bijective φ) {t : ℕ}
    {ω : ⋀[R]^(2 * t + 1) (V →₀ R)} {ω' : ⋀[R]^(2 * t + 1) (V' →₀ R)}
    (hω : extPowerEquivOfEquiv R (Equiv.ofBijective φ hbij) (2 * t + 1) ω = ω') (m : ℤ) (n : ℕ) :
    constrainedCohomology L ω m n ⟶ constrainedCohomology L' ω' m n :=
  HomologicalComplex.homologyMap (constrainedIndependenceCochainMap φ hbij hω m) n
/-- **Proposition 4.1(2)** (`\label{pr-5.a1}`, lines 1200–1224): functoriality of
`(\ref{eq-diag-l})` under vertex-bijective independence-hypergraph morphisms. -/
theorem constrainedIndependenceCohomologyMap_comp_evenCohomologyMap {L : IndependenceHypergraph V}
    {L' : IndependenceHypergraph V'} (φ : Hom L L') (hbij : Function.Bijective φ) {t s : ℕ}
    {ω : ⋀[R]^(2 * t + 1) (V →₀ R)} {ω' : ⋀[R]^(2 * t + 1) (V' →₀ R)}
    (hω : extPowerEquivOfEquiv R (Equiv.ofBijective φ hbij) (2 * t + 1) ω = ω')
    {μ : ⋀[R]^(2 * s) (V →₀ R)} {μ' : ⋀[R]^(2 * s) (V' →₀ R)}
    (hμ : extPowerEquivOfEquiv R (Equiv.ofBijective φ hbij) (2 * s) μ = μ')
    {m m' : ℤ} (hm : m + 2 * (s : ℤ) = m') (n : ℕ) :
    constrainedEvenCohomologyMap L ω μ hm n ≫ constrainedIndependenceCohomologyMap φ hbij hω m' n =
      constrainedIndependenceCohomologyMap φ hbij hω m n ≫
        constrainedEvenCohomologyMap L' ω' μ' hm n := by
  rw [constrainedIndependenceCohomologyMap, constrainedIndependenceCohomologyMap,
    constrainedEvenCohomologyMap_def, constrainedEvenCohomologyMap_def,
    ← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
    constrainedIndependenceCochainMap_comp_evenCochainMap φ hbij hω hμ hm]

/-- **Proposition 4.1(2)** (`\label{pr-5.a1}`, lines 1178–1199): morphism of Mayer–Vietoris
sequences `(\ref{eq-lex2b})` induced by independence morphisms sharing a bijective vertex map. -/
abbrev independenceBijectionMVMorphism {L₁ L₂ : IndependenceHypergraph V}
    {L₁' L₂' : IndependenceHypergraph V'} (φ₁ : Hom L₁ L₁') (φ₂ : Hom L₂ L₂') (hφ : ⇑φ₁ = ⇑φ₂)
    (hbij : Function.Bijective φ₁) {t : ℕ} {ω : ⋀[R]^(2 * t + 1) (V →₀ R)}
    {ω' : ⋀[R]^(2 * t + 1) (V' →₀ R)}
    (hω : extPowerEquivOfEquiv R (Equiv.ofBijective φ₁ hbij) (2 * t + 1) ω = ω') (m : ℤ) :
    IndependenceMVMorphism L₁ L₂ ω m L₁' L₂' ω' m :=
  let hbij₀ : Function.Bijective (independenceHomInf φ₁ φ₂ hφ) :=
    (coe_independenceHomInf φ₁ φ₂ hφ).symm ▸ hbij
  let hbij₂ : Function.Bijective φ₂ := hφ ▸ hbij
  let hbij₃ : Function.Bijective (independenceHomSup φ₁ φ₂ hφ) :=
    (coe_independenceHomSup φ₁ φ₂ hφ).symm ▸ hbij
  have hω₀ :=
    (extPowerEquivOfBijective_congr hbij₀ hbij (coe_independenceHomInf φ₁ φ₂ hφ) _ ω).trans hω
  have hω₂ := (extPowerEquivOfBijective_congr hbij₂ hbij hφ.symm _ ω).trans hω
  have hω₃ :=
    (extPowerEquivOfBijective_congr hbij₃ hbij (coe_independenceHomSup φ₁ φ₂ hφ) _ ω).trans hω
  MVSeqMorphism.ofComplexMaps
    (constrainedIndependenceCochainMap (independenceHomInf φ₁ φ₂ hφ) hbij₀ hω₀ m)
    (constrainedIndependenceCochainMap φ₁ hbij hω m)
    (constrainedIndependenceCochainMap φ₂ hbij₂ hω₂ m)
    (constrainedIndependenceCochainMap (independenceHomSup φ₁ φ₂ hφ) hbij₃ hω₃ m)
    (by exact inclusion_comp_independenceCochainMap inf_le_left inf_le_left _ hbij₀ φ₁ hbij
          (coe_independenceHomInf _ _ _) hω₀ hω m)
    (by exact inclusion_comp_independenceCochainMap inf_le_right inf_le_right _ hbij₀ φ₂ hbij₂
          ((coe_independenceHomInf _ _ _).trans hφ) hω₀ hω₂ m)
    (by exact inclusion_comp_independenceCochainMap le_sup_left le_sup_left φ₁ hbij _ hbij₃
          (coe_independenceHomSup _ _ _).symm hω hω₃ m)
    (by exact inclusion_comp_independenceCochainMap le_sup_right le_sup_right φ₂ hbij₂ _ hbij₃
          (hφ.symm.trans (coe_independenceHomSup _ _ _).symm) hω₂ hω₃ m)
@[simp] theorem independenceBijectionMVMorphism_id (L₁ L₂ : IndependenceHypergraph V)
    (hφ : ⇑(Hom.id L₁) = ⇑(Hom.id L₂)) (hbij : Function.Bijective (Hom.id L₁)) {t : ℕ}
    (ω : ⋀[R]^(2 * t + 1) (V →₀ R))
    (hω : extPowerEquivOfEquiv R (Equiv.ofBijective _ hbij) (2 * t + 1) ω = ω) (m : ℤ) :
    independenceBijectionMVMorphism (.id L₁) (.id L₂) hφ hbij hω m =
      MVSeqMorphism.id (independenceMVSeq L₁ L₂ ω m) := by
  have h₀ : independenceHomInf (.id L₁) (.id L₂) hφ = .id (L₁ ⊓ L₂) := by ext v; rfl
  have h₃ : independenceHomSup (.id L₁) (.id L₂) hφ = .id (L₁ ⊔ L₂) := by ext v; rfl
  dsimp only [independenceBijectionMVMorphism]
  refine MVSeqMorphism.ofComplexMaps_eq_id ?_ (constrainedIndependenceCochainMap_id L₁ _ ω _ m)
    (constrainedIndependenceCochainMap_id L₂ _ ω _ m) ?_
  · exact (independenceCochainMap_congr h₀ (hbij' := Hom.coe_id L₁ ▸ Function.bijective_id)
      (hω' := extPowerEquivOfEquiv_of_eq_refl R (fun _ ↦ by simp [Hom.id_apply]) _ _ ω) m).trans
      (constrainedIndependenceCochainMap_id _ _ ω _ m)
  · exact (independenceCochainMap_congr h₃ (hbij' := Hom.coe_id L₁ ▸ Function.bijective_id)
      (hω' := extPowerEquivOfEquiv_of_eq_refl R (fun _ ↦ by simp [Hom.id_apply]) _ _ ω) m).trans
      (constrainedIndependenceCochainMap_id _ _ ω _ m)
/-- Composition functoriality of `independenceBijectionMVMorphism` (Proposition 4.1(2)). -/
theorem independenceBijectionMVMorphism_comp {V'' : Type u} [LinearOrder V'']
    {L₁ L₂ : IndependenceHypergraph V} {L₁' L₂' : IndependenceHypergraph V'}
    {L₁'' L₂'' : IndependenceHypergraph V''} (ψ₁ : Hom L₁' L₁'') (ψ₂ : Hom L₂' L₂'')
    (hψ : ⇑ψ₁ = ⇑ψ₂) (hbijψ : Function.Bijective ψ₁) (φ₁ : Hom L₁ L₁') (φ₂ : Hom L₂ L₂')
    (hφ : ⇑φ₁ = ⇑φ₂) (hbijφ : Function.Bijective φ₁) {t : ℕ} {ω : ⋀[R]^(2 * t + 1) (V →₀ R)}
    {ω' : ⋀[R]^(2 * t + 1) (V' →₀ R)} {ω'' : ⋀[R]^(2 * t + 1) (V'' →₀ R)}
    (hω : extPowerEquivOfEquiv R (Equiv.ofBijective φ₁ hbijφ) (2 * t + 1) ω = ω')
    (hω' : extPowerEquivOfEquiv R (Equiv.ofBijective ψ₁ hbijψ) (2 * t + 1) ω' = ω'')
    (hω'' : extPowerEquivOfEquiv R (Equiv.ofBijective (ψ₁.comp φ₁)
      (Hom.coe_comp ψ₁ φ₁ ▸ hbijψ.comp hbijφ)) (2 * t + 1) ω = ω'') (m : ℤ) :
    (independenceBijectionMVMorphism ψ₁ ψ₂ hψ hbijψ hω' m).comp
        (independenceBijectionMVMorphism φ₁ φ₂ hφ hbijφ hω m) =
      independenceBijectionMVMorphism (ψ₁.comp φ₁) (ψ₂.comp φ₂)
        (by ext v; simp [congrFun hψ, congrFun hφ]) _ hω'' m := by
  dsimp only [independenceBijectionMVMorphism]; rw [MVSeqMorphism.ofComplexMaps_comp]
  exact MVSeqMorphism.ofComplexMaps_congr
    (independenceCochainMap_comp_eq _ _ _ _ _ _ (by ext v; rfl) _ _ _ m)
    (independenceCochainMap_comp_eq ψ₁ hbijψ φ₁ hbijφ _ _ rfl hω hω' hω'' m)
    (independenceCochainMap_comp_eq ψ₂ _ φ₂ _ _ _ rfl _ _ _ m)
    (independenceCochainMap_comp_eq _ _ _ _ _ _ (by ext v; rfl) _ _ _ m)
end Proposition41
end
end Papers.arxiv_2310_13449
end
