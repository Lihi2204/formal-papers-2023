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

public import Mathlib.Basic.Real.Basic
public import Mathlib.CategoryTheory.Category.Preorder
public import Papers.arxiv_2310_13449.HypergraphMayerVietoris

/-!
# Persistent Mayer–Vietoris Sequences and Persistent Localized (Co)Homology

Formalization of Section 5 (`\label{s88908}`, lines 1974–2151) and Section 6.3 (`\label{s5}`,
lines 2307–2370) of Shiquan Ren, *Differential Calculus on Hypergraphs and Mayer-Vietoris
Sequences for the Constrained Persistent Homology* (`arXiv:2310.13449v1`). All results are proved
under standard Lean axioms.

## Main declarations

- `PersistentModule`, `SimplicialFiltration`, `IndependenceFiltration`, `HypergraphFiltration`,
  `constrainedPersistentHomology`, `constrainedPersistentCohomology`,
  `lowerToUpperPersistentHomology`, `lowerToUpperPersistentCohomology`.
- `simplicialPersistentMVLift`, `simplicialPersistentMVDesc`, `simplicialPersistentMVConnecting`,
  `independencePersistentMVLift`, `independencePersistentMVDesc`,
  `independencePersistentMVConnecting`, `persistentHypergraphMVTransition`,
  `persistentHypergraphCohomologyMVTransition`, `PersistentMVMorphism`,
  `PersistentCohomologyMVMorphism`.
- `persistentEvenMVMorphism`, `persistentEvenMVMorphism_comp`, `persistentEvenMVMorphism_comm`,
  `persistentEvenCohomologyMVMorphism`, `persistentEvenCohomologyMVMorphism_comp`,
  `persistentEvenCohomologyMVMorphism_comm` (Theorem 5.1, Main Result III).
- `localizedExtGen`, `persistentLocalizedLowerHomology`, `persistentLocalizedUpperHomology`,
  `persistentLocalizedLowerToUpperHomology`, `persistentLocalizedLowerCohomology`,
  `persistentLocalizedUpperCohomology`, `persistentLocalizedLowerToUpperCohomology` (Section 6.3).
-/

@[expose] public section

namespace Papers.arxiv_2310_13449
noncomputable section

open CategoryTheory Limits
open scoped Hypergraph PreAbstractSimplicialComplex

/-! ### 1. Filtrations and Constrained Persistent (Co)Homology Modules -/

section Filtrations
universe w u v

/-- A persistent $R$-module is a functor $(\mathbb{R}, \le) \to \mathbf{Mod}_R$ (`main.tex`
lines 1986–1989). -/
abbrev PersistentModule (R : Type v) [CommRing R] := ℝ ⥤ ModuleCat.{w} R

/-- Filtration of simplicial complexes on `V` indexed by $(\mathbb{R}, \le)$ (lines 1990–1995). -/
@[ext] structure SimplicialFiltration (V : Type u) where
  /-- Simplicial complex at filtration scale `x : ℝ`. -/
  K : ℝ → PreAbstractSimplicialComplex V
  /-- Monotonicity `x ≤ y → K x ≤ K y`. -/
  mono : Monotone K

namespace SimplicialFiltration
variable {V : Type u}
/-- Levelwise intersection filtration `x ↦ F₁.K x ⊓ F₂.K x`. -/
def inf (F₁ F₂ : SimplicialFiltration V) : SimplicialFiltration V :=
  ⟨fun x ↦ F₁.K x ⊓ F₂.K x, fun _ _ hxy ↦ inf_le_inf (F₁.mono hxy) (F₂.mono hxy)⟩
/-- Levelwise union filtration `x ↦ F₁.K x ⊔ F₂.K x`. -/
def sup (F₁ F₂ : SimplicialFiltration V) : SimplicialFiltration V :=
  ⟨fun x ↦ F₁.K x ⊔ F₂.K x, fun _ _ hxy ↦ sup_le_sup (F₁.mono hxy) (F₂.mono hxy)⟩
end SimplicialFiltration

/-- Filtration of independence hypergraphs on `V` indexed by $(\mathbb{R}, \le)$
(lines 1996–2001). -/
@[ext] structure IndependenceFiltration (V : Type u) where
  /-- Independence hypergraph at filtration scale `x : ℝ`. -/
  L : ℝ → IndependenceHypergraph V
  /-- Monotonicity `x ≤ y → L x ≤ L y`. -/
  mono : Monotone L

namespace IndependenceFiltration
variable {V : Type u}
/-- Levelwise intersection filtration `x ↦ G₁.L x ⊓ G₂.L x`. -/
def inf (G₁ G₂ : IndependenceFiltration V) : IndependenceFiltration V :=
  ⟨fun x ↦ G₁.L x ⊓ G₂.L x, fun _ _ hxy ↦ inf_le_inf (G₁.mono hxy) (G₂.mono hxy)⟩
/-- Levelwise union filtration `x ↦ G₁.L x ⊔ G₂.L x`. -/
def sup (G₁ G₂ : IndependenceFiltration V) : IndependenceFiltration V :=
  ⟨fun x ↦ G₁.L x ⊔ G₂.L x, fun _ _ hxy ↦ sup_le_sup (G₁.mono hxy) (G₂.mono hxy)⟩
end IndependenceFiltration

/-- Filtration of hypergraphs on `V` indexed by $(\mathbb{R}, \le)$ (`main.tex` lines 1979–1985). -/
@[ext] structure HypergraphFiltration (V : Type u) where
  /-- Hypergraph at filtration scale `x : ℝ`. -/
  H : ℝ → Hypergraph V
  /-- Inclusion of hyperedge sets `E(H x) ⊆ E(H y)` whenever `x ≤ y`. -/
  edgeSet_mono : ∀ ⦃x y : ℝ⦄, x ≤ y → E(H x) ⊆ E(H y)

namespace HypergraphFiltration
variable {V : Type u} (F : HypergraphFiltration V)
/-- Monotonicity of `finEdges (F.H x)` with respect to `x ≤ y`. -/
theorem finEdges_mono {x y : ℝ} (hxy : x ≤ y) : finEdges (F.H x) ⊆ finEdges (F.H y) :=
  fun _ ⟨hne, he⟩ ↦ ⟨hne, F.edgeSet_mono hxy he⟩
/-- Canonical inclusion morphism `F.H x → F.H y` for `x ≤ y`. -/
def homOfLE {x y : ℝ} (hxy : x ≤ y) : HypergraphHom (F.H x) (F.H y) :=
  HypergraphHom.ofLE (F.edgeSet_mono hxy)
/-- Associated lower-simplicial filtration `x ↦ δ(F.H x)` (lines 1990–1995). -/
abbrev lowerSimplicial : SimplicialFiltration V :=
  ⟨fun x ↦ Papers.arxiv_2310_13449.lowerSimplicial (F.H x),
    fun _ _ hxy ↦ lowerSimplicial_mono (F.finEdges_mono hxy)⟩
/-- Associated upper-simplicial filtration `x ↦ Δ(F.H x)` (lines 1990–1995). -/
abbrev upperSimplicial : SimplicialFiltration V :=
  ⟨fun x ↦ Papers.arxiv_2310_13449.upperSimplicial (F.H x),
    fun _ _ hxy ↦ upperSimplicial_mono (F.finEdges_mono hxy)⟩
/-- Associated lower-independence filtration `x ↦ δ̄(F.H x)` (lines 1996–2001). -/
abbrev lowerIndependence : IndependenceFiltration V :=
  ⟨fun x ↦ Papers.arxiv_2310_13449.lowerIndependence (F.H x),
    fun _ _ hxy ↦ lowerIndependence_mono (F.finEdges_mono hxy)⟩
/-- Associated upper-independence filtration `x ↦ Δ̄(F.H x)` (lines 1996–2001). -/
abbrev upperIndependence : IndependenceFiltration V :=
  ⟨fun x ↦ Papers.arxiv_2310_13449.upperIndependence (F.H x),
    fun _ _ hxy ↦ upperIndependence_mono (F.finEdges_mono hxy)⟩
end HypergraphFiltration

section PersistentFunctors
variable {V : Type u} {R : Type v} [LinearOrder V] [CommRing R]

/-- Constrained persistent homology module $PH_n(\mathcal{K}_x, \alpha, m)$ as a functor
`ℝ ⥤ ModuleCat R` (`main.tex` lines 2002–2011). -/
def constrainedPersistentHomology (F : SimplicialFiltration V) {t : ℕ}
    (α : ⋀[R]^(2 * t + 1) (V →₀ R)) (m : ℤ) (n : ℕ) : PersistentModule.{max u v, v} R where
  obj x := constrainedHomology (F.K x) α m n
  map f := HomologicalComplex.homologyMap (constrainedInclusionChainMap (F.mono (leOfHom f)) α m) n
  map_id _ := by rw [constrainedInclusionChainMap_rfl, HomologicalComplex.homologyMap_id]
  map_comp _ _ := by rw [constrainedInclusionChainMap_trans, HomologicalComplex.homologyMap_comp]

/-- Constrained persistent cohomology module $PH^n(\mathcal{L}_x, \omega, m)$ as a functor
`ℝ ⥤ ModuleCat R` (`main.tex` lines 2012–2019). -/
def constrainedPersistentCohomology (G : IndependenceFiltration V) {t : ℕ}
    (ω : ⋀[R]^(2 * t + 1) (V →₀ R)) (m : ℤ) (n : ℕ) : PersistentModule.{max u v, v} R where
  obj x := constrainedCohomology (G.L x) ω m n
  map f :=
    HomologicalComplex.homologyMap (constrainedInclusionCochainMap (G.mono (leOfHom f)) ω m) n
  map_id _ := by rw [constrainedInclusionCochainMap_rfl, HomologicalComplex.homologyMap_id]
  map_comp _ _ := by rw [constrainedInclusionCochainMap_trans, HomologicalComplex.homologyMap_comp]

/-- Constrained persistent lower homology $PH_n(\delta\mathcal{H}_x, \alpha, m)$ (line 2006). -/
abbrev hypergraphPersistentLowerHomology (F : HypergraphFiltration V) {t : ℕ}
    (α : ⋀[R]^(2 * t + 1) (V →₀ R)) (m : ℤ) (n : ℕ) : PersistentModule.{max u v, v} R :=
  constrainedPersistentHomology F.lowerSimplicial α m n

/-- Constrained persistent upper homology $PH_n(\Delta\mathcal{H}_x, \alpha, m)$ (line 2007). -/
abbrev hypergraphPersistentUpperHomology (F : HypergraphFiltration V) {t : ℕ}
    (α : ⋀[R]^(2 * t + 1) (V →₀ R)) (m : ℤ) (n : ℕ) : PersistentModule.{max u v, v} R :=
  constrainedPersistentHomology F.upperSimplicial α m n

/-- Canonical persistent-module morphism $PH_n(\delta\mathcal{H}_x, \alpha, m) \to
PH_n(\Delta\mathcal{H}_x, \alpha, m)$ induced by Lemma 4.3(1) (lines 2008–2011). -/
def lowerToUpperPersistentHomology (F : HypergraphFiltration V) {t : ℕ}
    (α : ⋀[R]^(2 * t + 1) (V →₀ R)) (m : ℤ) (n : ℕ) :
    hypergraphPersistentLowerHomology F α m n ⟶ hypergraphPersistentUpperHomology F α m n where
  app x := HomologicalComplex.homologyMap (lowerToUpperSimplicialChainMap (F.H x) α m) n
  naturality _ _ _ := by
    change HomologicalComplex.homologyMap _ n ≫ _ = _ ≫ HomologicalComplex.homologyMap _ n
    rw [lowerToUpperSimplicialChainMap_def, lowerToUpperSimplicialChainMap_def,
      ← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
      ← constrainedInclusionChainMap_trans, ← constrainedInclusionChainMap_trans]

/-- Constrained persistent lower cohomology $PH^n(\bar\delta\mathcal{H}_x, \omega, m)$
(line 2014). -/
abbrev hypergraphPersistentLowerCohomology (F : HypergraphFiltration V) {t : ℕ}
    (ω : ⋀[R]^(2 * t + 1) (V →₀ R)) (m : ℤ) (n : ℕ) : PersistentModule.{max u v, v} R :=
  constrainedPersistentCohomology F.lowerIndependence ω m n

/-- Constrained persistent upper cohomology $PH^n(\bar\Delta\mathcal{H}_x, \omega, m)$
(line 2015). -/
abbrev hypergraphPersistentUpperCohomology (F : HypergraphFiltration V) {t : ℕ}
    (ω : ⋀[R]^(2 * t + 1) (V →₀ R)) (m : ℤ) (n : ℕ) : PersistentModule.{max u v, v} R :=
  constrainedPersistentCohomology F.upperIndependence ω m n

/-- Canonical persistent-module morphism $PH^n(\bar\delta\mathcal{H}_x, \omega, m) \to
PH^n(\bar\Delta\mathcal{H}_x, \omega, m)$ induced by Lemma 4.3(2) (lines 2016–2019). -/
def lowerToUpperPersistentCohomology (F : HypergraphFiltration V) {t : ℕ}
    (ω : ⋀[R]^(2 * t + 1) (V →₀ R)) (m : ℤ) (n : ℕ) :
    hypergraphPersistentLowerCohomology F ω m n ⟶ hypergraphPersistentUpperCohomology F ω m n where
  app x := HomologicalComplex.homologyMap (lowerToUpperIndependenceCochainMap (F.H x) ω m) n
  naturality _ _ _ := by
    change HomologicalComplex.homologyMap _ n ≫ _ = _ ≫ HomologicalComplex.homologyMap _ n
    rw [lowerToUpperIndependenceCochainMap_def, lowerToUpperIndependenceCochainMap_def,
      ← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
      ← constrainedInclusionCochainMap_trans, ← constrainedInclusionCochainMap_trans]
end PersistentFunctors
end Filtrations

/-! ### 2. Persistent Mayer–Vietoris Sequences $\mathbf{PMV}_*$ and $\mathbf{PMV}^*$ -/

section PersistentMV
universe u v
variable {V V' V'' V''' : Type u} {R : Type v}
  [LinearOrder V] [LinearOrder V'] [LinearOrder V''] [LinearOrder V'''] [CommRing R]

/-- Direct-sum persistent module $PH_n(\mathcal{K}_{1,x}, \alpha, m) \oplus
PH_n(\mathcal{K}_{2,x}, \alpha, m)$ in `(\ref{eofm1})` (`main.tex` lines 2030–2035). -/
def simplicialPersistentBiprod (F₁ F₂ : SimplicialFiltration V) {t : ℕ}
    (α : ⋀[R]^(2 * t + 1) (V →₀ R)) (m : ℤ) (n : ℕ) : PersistentModule.{max u v, v} R where
  obj x := constrainedHomology (F₁.K x) α m n ⊞ constrainedHomology (F₂.K x) α m n
  map f := biprod.map
    (HomologicalComplex.homologyMap (constrainedInclusionChainMap (F₁.mono (leOfHom f)) α m) n)
    (HomologicalComplex.homologyMap (constrainedInclusionChainMap (F₂.mono (leOfHom f)) α m) n)
  map_id _ := by
    rw [constrainedInclusionChainMap_rfl, constrainedInclusionChainMap_rfl,
      HomologicalComplex.homologyMap_id, HomologicalComplex.homologyMap_id]
    apply biprod.hom_ext <;> simp
  map_comp f g := by
    rw [constrainedInclusionChainMap_trans (F₁.mono (leOfHom f)) (F₁.mono (leOfHom g)),
      constrainedInclusionChainMap_trans (F₂.mono (leOfHom f)) (F₂.mono (leOfHom g)),
      HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp]
    apply biprod.hom_ext <;> simp

/-- First natural transformation in the persistent Mayer–Vietoris sequence `(\ref{eofm1})`. -/
def simplicialPersistentMVLift (F₁ F₂ : SimplicialFiltration V) {t : ℕ}
    (α : ⋀[R]^(2 * t + 1) (V →₀ R)) (m : ℤ) (n : ℕ) :
    constrainedPersistentHomology (F₁.inf F₂) α m n ⟶ simplicialPersistentBiprod F₁ F₂ α m n where
  app x := simplicialMVHomologyLift (F₁.K x) (F₂.K x) α m n
  naturality _ _ f :=
    ((simplicialInclusionMVMorphism (F₁.mono (leOfHom f)) (F₂.mono (leOfHom f)) α m).comm_lift
      n).symm

/-- Second natural transformation in the persistent Mayer–Vietoris sequence `(\ref{eofm1})`. -/
def simplicialPersistentMVDesc (F₁ F₂ : SimplicialFiltration V) {t : ℕ}
    (α : ⋀[R]^(2 * t + 1) (V →₀ R)) (m : ℤ) (n : ℕ) :
    simplicialPersistentBiprod F₁ F₂ α m n ⟶ constrainedPersistentHomology (F₁.sup F₂) α m n where
  app x := simplicialMVHomologyDesc (F₁.K x) (F₂.K x) α m n
  naturality _ _ f :=
    ((simplicialInclusionMVMorphism (F₁.mono (leOfHom f)) (F₂.mono (leOfHom f)) α m).comm_desc
      n).symm

/-- Connecting natural transformation $\delta_n$ of `(\ref{eofm1})` (lines 2030–2035). -/
def simplicialPersistentMVConnecting (F₁ F₂ : SimplicialFiltration V) {t : ℕ}
    (α : ⋀[R]^(2 * t + 1) (V →₀ R)) (m : ℤ) (n : ℕ) :
    constrainedPersistentHomology (F₁.sup F₂) α m (n + 1) ⟶
      constrainedPersistentHomology (F₁.inf F₂) α m n where
  app x := simplicialMVConnecting (F₁.K x) (F₂.K x) α m n
  naturality _ _ f := ((simplicialInclusionMVMorphism (F₁.mono (leOfHom f)) (F₂.mono (leOfHom f))
    α m).comm_connecting (n + 1) n rfl).symm

/-- Direct-sum persistent module $PH^n(\mathcal{L}_{1,x}, \omega, m) \oplus
PH^n(\mathcal{L}_{2,x}, \omega, m)$ in `(\ref{eofm2})` (`main.tex` lines 2059–2064). -/
def independencePersistentBiprod (G₁ G₂ : IndependenceFiltration V) {t : ℕ}
    (ω : ⋀[R]^(2 * t + 1) (V →₀ R)) (m : ℤ) (n : ℕ) : PersistentModule.{max u v, v} R where
  obj x := constrainedCohomology (G₁.L x) ω m n ⊞ constrainedCohomology (G₂.L x) ω m n
  map f := biprod.map
    (HomologicalComplex.homologyMap (constrainedInclusionCochainMap (G₁.mono (leOfHom f)) ω m) n)
    (HomologicalComplex.homologyMap (constrainedInclusionCochainMap (G₂.mono (leOfHom f)) ω m) n)
  map_id _ := by
    rw [constrainedInclusionCochainMap_rfl, constrainedInclusionCochainMap_rfl,
      HomologicalComplex.homologyMap_id, HomologicalComplex.homologyMap_id]
    apply biprod.hom_ext <;> simp
  map_comp f g := by
    rw [constrainedInclusionCochainMap_trans (G₁.mono (leOfHom f)) (G₁.mono (leOfHom g)),
      constrainedInclusionCochainMap_trans (G₂.mono (leOfHom f)) (G₂.mono (leOfHom g)),
      HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp]
    apply biprod.hom_ext <;> simp

/-- First natural transformation in the persistent cohomology Mayer–Vietoris sequence
`(\ref{eofm2})`. -/
def independencePersistentMVLift (G₁ G₂ : IndependenceFiltration V) {t : ℕ}
    (ω : ⋀[R]^(2 * t + 1) (V →₀ R)) (m : ℤ) (n : ℕ) :
    constrainedPersistentCohomology (G₁.inf G₂) ω m n ⟶
      independencePersistentBiprod G₁ G₂ ω m n where
  app x := independenceMVHomologyLift (G₁.L x) (G₂.L x) ω m n
  naturality _ _ f :=
    ((independenceInclusionMVMorphism (G₁.mono (leOfHom f)) (G₂.mono (leOfHom f)) ω m).comm_lift
      n).symm

/-- Second natural transformation in the persistent cohomology Mayer–Vietoris sequence
`(\ref{eofm2})`. -/
def independencePersistentMVDesc (G₁ G₂ : IndependenceFiltration V) {t : ℕ}
    (ω : ⋀[R]^(2 * t + 1) (V →₀ R)) (m : ℤ) (n : ℕ) :
    independencePersistentBiprod G₁ G₂ ω m n ⟶
      constrainedPersistentCohomology (G₁.sup G₂) ω m n where
  app x := independenceMVHomologyDesc (G₁.L x) (G₂.L x) ω m n
  naturality _ _ f :=
    ((independenceInclusionMVMorphism (G₁.mono (leOfHom f)) (G₂.mono (leOfHom f)) ω m).comm_desc
      n).symm

/-- Connecting natural transformation $\delta^n$ of `(\ref{eofm2})` (lines 2059–2064). -/
def independencePersistentMVConnecting (G₁ G₂ : IndependenceFiltration V) {t : ℕ}
    (ω : ⋀[R]^(2 * t + 1) (V →₀ R)) (m : ℤ) (n : ℕ) :
    constrainedPersistentCohomology (G₁.sup G₂) ω m n ⟶
      constrainedPersistentCohomology (G₁.inf G₂) ω m (n + 1) where
  app x := independenceMVConnecting (G₁.L x) (G₂.L x) ω m n
  naturality _ _ f := ((independenceInclusionMVMorphism (G₁.mono (leOfHom f)) (G₂.mono (leOfHom f))
    ω m).comm_connecting n (n + 1) rfl).symm

/-- `HypergraphMVMorphism` from `finEdges` inclusions (`main.tex` lines 2036–2048). -/
def hypergraphInclusionMVMorphism {H₁ H₂ H₁' H₂' : Hypergraph V}
    (h₁ : finEdges H₁ ⊆ finEdges H₁') (h₂ : finEdges H₂ ⊆ finEdges H₂') {t : ℕ}
    (α : ⋀[R]^(2 * t + 1) (V →₀ R)) (m : ℤ) : HypergraphMVMorphism H₁ H₂ α m H₁' H₂' α m :=
  ⟨simplicialInclusionMVMorphism (lowerSimplicial_mono h₁) (lowerSimplicial_mono h₂) α m,
    simplicialInclusionMVMorphism (upperSimplicial_mono h₁) (upperSimplicial_mono h₂) α m, by
    rw [← simplicialInclusionMVMorphism_trans, ← simplicialInclusionMVMorphism_trans]⟩
@[simp] theorem hypergraphInclusionMVMorphism_rfl (H₁ H₂ : Hypergraph V) {t : ℕ}
    (α : ⋀[R]^(2 * t + 1) (V →₀ R)) (m : ℤ) :
    hypergraphInclusionMVMorphism (Set.Subset.refl (finEdges H₁))
      (Set.Subset.refl (finEdges H₂)) α m = HypergraphMVMorphism.id H₁ H₂ α m := by
  ext : 1 <;> exact simplicialInclusionMVMorphism_rfl _ _ α m
/-- Transitivity of `hypergraphInclusionMVMorphism`. -/
theorem hypergraphInclusionMVMorphism_trans {H₁ H₂ H₁' H₂' H₁'' H₂'' : Hypergraph V}
    (h₁ : finEdges H₁ ⊆ finEdges H₁') (h₂ : finEdges H₂ ⊆ finEdges H₂')
    (h₁' : finEdges H₁' ⊆ finEdges H₁'') (h₂' : finEdges H₂' ⊆ finEdges H₂'') {t : ℕ}
    (α : ⋀[R]^(2 * t + 1) (V →₀ R)) (m : ℤ) :
    hypergraphInclusionMVMorphism (h₁.trans h₁') (h₂.trans h₂') α m =
      (hypergraphInclusionMVMorphism h₁' h₂' α m).comp
        (hypergraphInclusionMVMorphism h₁ h₂ α m) := by
  ext : 1 <;> exact simplicialInclusionMVMorphism_trans _ _ _ _ α m
/-- Naturality of `hypergraphEvenMVMorphism` with `hypergraphInclusionMVMorphism`. -/
theorem hypergraphInclusionMVMorphism_comp_evenMVMorphism {H₁ H₂ H₁' H₂' : Hypergraph V}
    (h₁ : finEdges H₁ ⊆ finEdges H₁') (h₂ : finEdges H₂ ⊆ finEdges H₂') {t s : ℕ}
    (α : ⋀[R]^(2 * t + 1) (V →₀ R)) (β : ⋀[R]^(2 * s) (V →₀ R)) {m m' : ℤ}
    (hm : m - 2 * (s : ℤ) = m') :
    (hypergraphInclusionMVMorphism h₁ h₂ α m').comp (hypergraphEvenMVMorphism H₁ H₂ α β hm) =
      (hypergraphEvenMVMorphism H₁' H₂' α β hm).comp
        (hypergraphInclusionMVMorphism h₁ h₂ α m) := by
  ext : 1 <;> exact simplicialInclusionMVMorphism_comp_evenMVMorphism _ _ α β hm

/-- `HypergraphCohomologyMVMorphism` from `finEdges` inclusions (`main.tex` lines 2065–2076). -/
def hypergraphInclusionCohomologyMVMorphism {H₁ H₂ H₁' H₂' : Hypergraph V}
    (h₁ : finEdges H₁ ⊆ finEdges H₁') (h₂ : finEdges H₂ ⊆ finEdges H₂') {t : ℕ}
    (ω : ⋀[R]^(2 * t + 1) (V →₀ R)) (m : ℤ) :
    HypergraphCohomologyMVMorphism H₁ H₂ ω m H₁' H₂' ω m :=
  ⟨independenceInclusionMVMorphism (lowerIndependence_mono h₁) (lowerIndependence_mono h₂) ω m,
    independenceInclusionMVMorphism (upperIndependence_mono h₁) (upperIndependence_mono h₂) ω m, by
    rw [← independenceInclusionMVMorphism_trans, ← independenceInclusionMVMorphism_trans]⟩
@[simp] theorem hypergraphInclusionCohomologyMVMorphism_rfl (H₁ H₂ : Hypergraph V) {t : ℕ}
    (ω : ⋀[R]^(2 * t + 1) (V →₀ R)) (m : ℤ) :
    hypergraphInclusionCohomologyMVMorphism (Set.Subset.refl (finEdges H₁))
      (Set.Subset.refl (finEdges H₂)) ω m = HypergraphCohomologyMVMorphism.id H₁ H₂ ω m := by
  ext : 1 <;> exact independenceInclusionMVMorphism_rfl _ _ ω m
/-- Transitivity of `hypergraphInclusionCohomologyMVMorphism`. -/
theorem hypergraphInclusionCohomologyMVMorphism_trans {H₁ H₂ H₁' H₂' H₁'' H₂'' : Hypergraph V}
    (h₁ : finEdges H₁ ⊆ finEdges H₁') (h₂ : finEdges H₂ ⊆ finEdges H₂')
    (h₁' : finEdges H₁' ⊆ finEdges H₁'') (h₂' : finEdges H₂' ⊆ finEdges H₂'') {t : ℕ}
    (ω : ⋀[R]^(2 * t + 1) (V →₀ R)) (m : ℤ) :
    hypergraphInclusionCohomologyMVMorphism (h₁.trans h₁') (h₂.trans h₂') ω m =
      (hypergraphInclusionCohomologyMVMorphism h₁' h₂' ω m).comp
        (hypergraphInclusionCohomologyMVMorphism h₁ h₂ ω m) := by
  ext : 1 <;> exact independenceInclusionMVMorphism_trans _ _ _ _ ω m
/-- Naturality of `hypergraphEvenCohomologyMVMorphism` with
`hypergraphInclusionCohomologyMVMorphism`. -/
theorem hypergraphInclusionCohomologyMVMorphism_comp_evenMVMorphism
    {H₁ H₂ H₁' H₂' : Hypergraph V} (h₁ : finEdges H₁ ⊆ finEdges H₁')
    (h₂ : finEdges H₂ ⊆ finEdges H₂') {t s : ℕ} (ω : ⋀[R]^(2 * t + 1) (V →₀ R))
    (μ : ⋀[R]^(2 * s) (V →₀ R)) {m m' : ℤ} (hm : m + 2 * (s : ℤ) = m') :
    (hypergraphInclusionCohomologyMVMorphism h₁ h₂ ω m').comp
        (hypergraphEvenCohomologyMVMorphism H₁ H₂ ω μ hm) =
      (hypergraphEvenCohomologyMVMorphism H₁' H₂' ω μ hm).comp
        (hypergraphInclusionCohomologyMVMorphism h₁ h₂ ω m) := by
  ext : 1 <;> exact independenceInclusionMVMorphism_comp_evenMVMorphism _ _ ω μ hm

/-- Transition `HypergraphMVMorphism` for `x ≤ y` in $\mathbf{PMV}_*(\mathcal{H}_1, \mathcal{H}_2,
\alpha, m)$ (`\label{eq-1oiu9801}`, lines 2036–2050). -/
def persistentHypergraphMVTransition (F₁ F₂ : HypergraphFiltration V) {t : ℕ}
    (α : ⋀[R]^(2 * t + 1) (V →₀ R)) (m : ℤ) {x y : ℝ} (hxy : x ≤ y) :
    HypergraphMVMorphism (F₁.H x) (F₂.H x) α m (F₁.H y) (F₂.H y) α m :=
  hypergraphInclusionMVMorphism (F₁.finEdges_mono hxy) (F₂.finEdges_mono hxy) α m

@[simp] theorem persistentHypergraphMVTransition_rfl (F₁ F₂ : HypergraphFiltration V) {t : ℕ}
    (α : ⋀[R]^(2 * t + 1) (V →₀ R)) (m : ℤ) (x : ℝ) :
    persistentHypergraphMVTransition F₁ F₂ α m (le_refl x) =
      HypergraphMVMorphism.id (F₁.H x) (F₂.H x) α m :=
  hypergraphInclusionMVMorphism_rfl (F₁.H x) (F₂.H x) α m

/-- Transitivity of `persistentHypergraphMVTransition` for `x ≤ y ≤ z`. -/
theorem persistentHypergraphMVTransition_trans (F₁ F₂ : HypergraphFiltration V) {t : ℕ}
    (α : ⋀[R]^(2 * t + 1) (V →₀ R)) (m : ℤ) {x y z : ℝ} (hxy : x ≤ y) (hyz : y ≤ z) :
    persistentHypergraphMVTransition F₁ F₂ α m (hxy.trans hyz) =
      (persistentHypergraphMVTransition F₁ F₂ α m hyz).comp
        (persistentHypergraphMVTransition F₁ F₂ α m hxy) :=
  hypergraphInclusionMVMorphism_trans _ _ _ _ α m

/-- Transition `HypergraphCohomologyMVMorphism` for `x ≤ y` in $\mathbf{PMV}^*(\mathcal{H}_1,
\mathcal{H}_2, \omega, m)$ (`\label{eq-1oiu9805}`, lines 2065–2078). -/
def persistentHypergraphCohomologyMVTransition (F₁ F₂ : HypergraphFiltration V) {t : ℕ}
    (ω : ⋀[R]^(2 * t + 1) (V →₀ R)) (m : ℤ) {x y : ℝ} (hxy : x ≤ y) :
    HypergraphCohomologyMVMorphism (F₁.H x) (F₂.H x) ω m (F₁.H y) (F₂.H y) ω m :=
  hypergraphInclusionCohomologyMVMorphism (F₁.finEdges_mono hxy) (F₂.finEdges_mono hxy) ω m

@[simp] theorem persistentHypergraphCohomologyMVTransition_rfl (F₁ F₂ : HypergraphFiltration V)
    {t : ℕ} (ω : ⋀[R]^(2 * t + 1) (V →₀ R)) (m : ℤ) (x : ℝ) :
    persistentHypergraphCohomologyMVTransition F₁ F₂ ω m (le_refl x) =
      HypergraphCohomologyMVMorphism.id (F₁.H x) (F₂.H x) ω m :=
  hypergraphInclusionCohomologyMVMorphism_rfl (F₁.H x) (F₂.H x) ω m

/-- Transitivity of `persistentHypergraphCohomologyMVTransition` for `x ≤ y ≤ z`. -/
theorem persistentHypergraphCohomologyMVTransition_trans (F₁ F₂ : HypergraphFiltration V) {t : ℕ}
    (ω : ⋀[R]^(2 * t + 1) (V →₀ R)) (m : ℤ) {x y z : ℝ} (hxy : x ≤ y) (hyz : y ≤ z) :
    persistentHypergraphCohomologyMVTransition F₁ F₂ ω m (hxy.trans hyz) =
      (persistentHypergraphCohomologyMVTransition F₁ F₂ ω m hyz).comp
        (persistentHypergraphCohomologyMVTransition F₁ F₂ ω m hxy) :=
  hypergraphInclusionCohomologyMVMorphism_trans _ _ _ _ ω m

/-- A morphism of persistent hypergraph Mayer–Vietoris homology sequences (`main.tex`
lines 2085–2095): a scale-indexed family of `HypergraphMVMorphism`s commuting with all filtration
transitions `x ≤ y`. -/
@[ext] structure PersistentMVMorphism
    (F₁ F₂ : HypergraphFiltration V) {t : ℕ} (α : ⋀[R]^(2 * t + 1) (V →₀ R)) (m : ℤ)
    (F₁' F₂' : HypergraphFiltration V') {t' : ℕ} (α' : ⋀[R]^(2 * t' + 1) (V' →₀ R)) (m' : ℤ) where
  /-- Component `HypergraphMVMorphism` at filtration scale `x : ℝ`. -/
  app : ∀ x : ℝ, HypergraphMVMorphism (F₁.H x) (F₂.H x) α m (F₁'.H x) (F₂'.H x) α' m'
  /-- Naturality with respect to filtration transitions `x ≤ y`. -/
  naturality : ∀ ⦃x y : ℝ⦄ (hxy : x ≤ y),
    (persistentHypergraphMVTransition F₁' F₂' α' m' hxy).comp (app x) =
      (app y).comp (persistentHypergraphMVTransition F₁ F₂ α m hxy)

namespace PersistentMVMorphism
/-- Identity morphism on a persistent Mayer–Vietoris homology sequence. -/
def id (F₁ F₂ : HypergraphFiltration V) {t : ℕ} (α : ⋀[R]^(2 * t + 1) (V →₀ R)) (m : ℤ) :
    PersistentMVMorphism F₁ F₂ α m F₁ F₂ α m :=
  ⟨fun x ↦ HypergraphMVMorphism.id (F₁.H x) (F₂.H x) α m, fun _ _ _ ↦ by
    rw [HypergraphMVMorphism.comp_id, HypergraphMVMorphism.id_comp]⟩
/-- Composition of `PersistentMVMorphism`s. -/
def comp {F₁ F₂ : HypergraphFiltration V} {F₁' F₂' : HypergraphFiltration V'}
    {F₁'' F₂'' : HypergraphFiltration V''} {t t' t'' : ℕ} {α : ⋀[R]^(2 * t + 1) (V →₀ R)}
    {α' : ⋀[R]^(2 * t' + 1) (V' →₀ R)} {α'' : ⋀[R]^(2 * t'' + 1) (V'' →₀ R)} {m m' m'' : ℤ}
    (Ψ : PersistentMVMorphism F₁' F₂' α' m' F₁'' F₂'' α'' m'')
    (Φ : PersistentMVMorphism F₁ F₂ α m F₁' F₂' α' m') :
    PersistentMVMorphism F₁ F₂ α m F₁'' F₂'' α'' m'' :=
  ⟨fun x ↦ (Ψ.app x).comp (Φ.app x), fun _ _ hxy ↦ by
    rw [← HypergraphMVMorphism.comp_assoc, Ψ.naturality hxy, HypergraphMVMorphism.comp_assoc,
      Φ.naturality hxy, ← HypergraphMVMorphism.comp_assoc]⟩
@[simp] theorem comp_id {F₁ F₂ : HypergraphFiltration V} {F₁' F₂' : HypergraphFiltration V'}
    {t t' : ℕ} {α : ⋀[R]^(2 * t + 1) (V →₀ R)} {α' : ⋀[R]^(2 * t' + 1) (V' →₀ R)} {m m' : ℤ}
    (Φ : PersistentMVMorphism F₁ F₂ α m F₁' F₂' α' m') :
    Φ.comp (PersistentMVMorphism.id F₁ F₂ α m) = Φ := by ext x : 2; simp [comp, id]
@[simp] theorem id_comp {F₁ F₂ : HypergraphFiltration V} {F₁' F₂' : HypergraphFiltration V'}
    {t t' : ℕ} {α : ⋀[R]^(2 * t + 1) (V →₀ R)} {α' : ⋀[R]^(2 * t' + 1) (V' →₀ R)} {m m' : ℤ}
    (Φ : PersistentMVMorphism F₁ F₂ α m F₁' F₂' α' m') :
    (PersistentMVMorphism.id F₁' F₂' α' m').comp Φ = Φ := by ext x : 2; simp [comp, id]
/-- Associativity of `PersistentMVMorphism.comp`. -/
theorem comp_assoc {F₁ F₂ : HypergraphFiltration V} {F₁' F₂' : HypergraphFiltration V'}
    {F₁'' F₂'' : HypergraphFiltration V''} {F₁''' F₂''' : HypergraphFiltration V'''}
    {t t' t'' t''' : ℕ} {α : ⋀[R]^(2 * t + 1) (V →₀ R)} {α' : ⋀[R]^(2 * t' + 1) (V' →₀ R)}
    {α'' : ⋀[R]^(2 * t'' + 1) (V'' →₀ R)} {α''' : ⋀[R]^(2 * t''' + 1) (V''' →₀ R)}
    {m m' m'' m''' : ℤ}
    (Χ : PersistentMVMorphism F₁'' F₂'' α'' m'' F₁''' F₂''' α''' m''')
    (Ψ : PersistentMVMorphism F₁' F₂' α' m' F₁'' F₂'' α'' m'')
    (Φ : PersistentMVMorphism F₁ F₂ α m F₁' F₂' α' m') :
    (Χ.comp Ψ).comp Φ = Χ.comp (Ψ.comp Φ) := by
  ext x : 2; exact HypergraphMVMorphism.comp_assoc _ _ _
end PersistentMVMorphism

/-- A morphism of persistent hypergraph Mayer–Vietoris cohomology sequences (`main.tex`
lines 2085–2095): a scale-indexed family of `HypergraphCohomologyMVMorphism`s commuting with all
filtration transitions `x ≤ y`. -/
@[ext] structure PersistentCohomologyMVMorphism
    (F₁ F₂ : HypergraphFiltration V) {t : ℕ} (ω : ⋀[R]^(2 * t + 1) (V →₀ R)) (m : ℤ)
    (F₁' F₂' : HypergraphFiltration V') {t' : ℕ} (ω' : ⋀[R]^(2 * t' + 1) (V' →₀ R)) (m' : ℤ) where
  /-- Component `HypergraphCohomologyMVMorphism` at filtration scale `x : ℝ`. -/
  app : ∀ x : ℝ, HypergraphCohomologyMVMorphism (F₁.H x) (F₂.H x) ω m (F₁'.H x) (F₂'.H x) ω' m'
  /-- Naturality with respect to filtration transitions `x ≤ y`. -/
  naturality : ∀ ⦃x y : ℝ⦄ (hxy : x ≤ y),
    (persistentHypergraphCohomologyMVTransition F₁' F₂' ω' m' hxy).comp (app x) =
      (app y).comp (persistentHypergraphCohomologyMVTransition F₁ F₂ ω m hxy)

namespace PersistentCohomologyMVMorphism
/-- Identity morphism on a persistent Mayer–Vietoris cohomology sequence. -/
def id (F₁ F₂ : HypergraphFiltration V) {t : ℕ} (ω : ⋀[R]^(2 * t + 1) (V →₀ R)) (m : ℤ) :
    PersistentCohomologyMVMorphism F₁ F₂ ω m F₁ F₂ ω m :=
  ⟨fun x ↦ HypergraphCohomologyMVMorphism.id (F₁.H x) (F₂.H x) ω m, fun _ _ _ ↦ by
    rw [HypergraphCohomologyMVMorphism.comp_id, HypergraphCohomologyMVMorphism.id_comp]⟩
/-- Composition of `PersistentCohomologyMVMorphism`s. -/
def comp {F₁ F₂ : HypergraphFiltration V} {F₁' F₂' : HypergraphFiltration V'}
    {F₁'' F₂'' : HypergraphFiltration V''} {t t' t'' : ℕ} {ω : ⋀[R]^(2 * t + 1) (V →₀ R)}
    {ω' : ⋀[R]^(2 * t' + 1) (V' →₀ R)} {ω'' : ⋀[R]^(2 * t'' + 1) (V'' →₀ R)} {m m' m'' : ℤ}
    (Ψ : PersistentCohomologyMVMorphism F₁' F₂' ω' m' F₁'' F₂'' ω'' m'')
    (Φ : PersistentCohomologyMVMorphism F₁ F₂ ω m F₁' F₂' ω' m') :
    PersistentCohomologyMVMorphism F₁ F₂ ω m F₁'' F₂'' ω'' m'' :=
  ⟨fun x ↦ (Ψ.app x).comp (Φ.app x), fun _ _ hxy ↦ by
    rw [← HypergraphCohomologyMVMorphism.comp_assoc, Ψ.naturality hxy,
      HypergraphCohomologyMVMorphism.comp_assoc, Φ.naturality hxy,
      ← HypergraphCohomologyMVMorphism.comp_assoc]⟩
@[simp] theorem comp_id {F₁ F₂ : HypergraphFiltration V} {F₁' F₂' : HypergraphFiltration V'}
    {t t' : ℕ} {ω : ⋀[R]^(2 * t + 1) (V →₀ R)} {ω' : ⋀[R]^(2 * t' + 1) (V' →₀ R)} {m m' : ℤ}
    (Φ : PersistentCohomologyMVMorphism F₁ F₂ ω m F₁' F₂' ω' m') :
    Φ.comp (PersistentCohomologyMVMorphism.id F₁ F₂ ω m) = Φ := by ext x : 2; simp [comp, id]
@[simp] theorem id_comp {F₁ F₂ : HypergraphFiltration V} {F₁' F₂' : HypergraphFiltration V'}
    {t t' : ℕ} {ω : ⋀[R]^(2 * t + 1) (V →₀ R)} {ω' : ⋀[R]^(2 * t' + 1) (V' →₀ R)} {m m' : ℤ}
    (Φ : PersistentCohomologyMVMorphism F₁ F₂ ω m F₁' F₂' ω' m') :
    (PersistentCohomologyMVMorphism.id F₁' F₂' ω' m').comp Φ = Φ := by ext x : 2; simp [comp, id]
/-- Associativity of `PersistentCohomologyMVMorphism.comp`. -/
theorem comp_assoc {F₁ F₂ : HypergraphFiltration V} {F₁' F₂' : HypergraphFiltration V'}
    {F₁'' F₂'' : HypergraphFiltration V''} {F₁''' F₂''' : HypergraphFiltration V'''}
    {t t' t'' t''' : ℕ} {ω : ⋀[R]^(2 * t + 1) (V →₀ R)} {ω' : ⋀[R]^(2 * t' + 1) (V' →₀ R)}
    {ω'' : ⋀[R]^(2 * t'' + 1) (V'' →₀ R)} {ω''' : ⋀[R]^(2 * t''' + 1) (V''' →₀ R)}
    {m m' m'' m''' : ℤ}
    (Χ : PersistentCohomologyMVMorphism F₁'' F₂'' ω'' m'' F₁''' F₂''' ω''' m''')
    (Ψ : PersistentCohomologyMVMorphism F₁' F₂' ω' m' F₁'' F₂'' ω'' m'')
    (Φ : PersistentCohomologyMVMorphism F₁ F₂ ω m F₁' F₂' ω' m') :
    (Χ.comp Ψ).comp Φ = Χ.comp (Ψ.comp Φ) := by
  ext x : 2; exact HypergraphCohomologyMVMorphism.comp_assoc _ _ _
end PersistentCohomologyMVMorphism
end PersistentMV

/-! ### 3. Theorem 5.1 (Main Result III): Persistent Even-Degree Mayer–Vietoris Morphisms -/

section Theorem51
universe u v
variable {V : Type u} {R : Type v} [LinearOrder V] [CommRing R]

/-- **Theorem 5.1(1)** (`\label{th-091286}`, lines 2100–2108 & 2120–2141):
morphism $\beta_* : \mathbf{PMV}_*(\mathcal{H}_1, \mathcal{H}_2, \alpha, m) \to
\mathbf{PMV}_*(\mathcal{H}_1, \mathcal{H}_2, \alpha, m - 2s)$ induced by an even exterior element
$\beta \in \Lambda^{2s}(R(V))$. -/
def persistentEvenMVMorphism (F₁ F₂ : HypergraphFiltration V) {t s : ℕ}
    (α : ⋀[R]^(2 * t + 1) (V →₀ R)) (β : ⋀[R]^(2 * s) (V →₀ R)) {m m' : ℤ}
    (hm : m - 2 * (s : ℤ) = m') : PersistentMVMorphism F₁ F₂ α m F₁ F₂ α m' where
  app x := hypergraphEvenMVMorphism (F₁.H x) (F₂.H x) α β hm
  naturality _ _ hxy :=
    hypergraphInclusionMVMorphism_comp_evenMVMorphism (F₁.finEdges_mono hxy)
      (F₂.finEdges_mono hxy) α β hm

@[simp] theorem persistentEvenMVMorphism_one (F₁ F₂ : HypergraphFiltration V) {t : ℕ}
    (α : ⋀[R]^(2 * t + 1) (V →₀ R)) (m : ℤ) (hm : m - 2 * ((0 : ℕ) : ℤ) = m) :
    persistentEvenMVMorphism F₁ F₂ α (evenExtOne R (V →₀ R)) hm =
      PersistentMVMorphism.id F₁ F₂ α m := by
  ext x : 2; simp [persistentEvenMVMorphism, PersistentMVMorphism.id]

/-- **Theorem 5.1(1)** (`\label{eq-5.2vlb1ppp}`, lines 2104–2108): $(\beta_2)_* \circ
(\beta_1)_* = (\beta_1 \wedge \beta_2)_*$ on `PersistentMVMorphism`. -/
theorem persistentEvenMVMorphism_comp (F₁ F₂ : HypergraphFiltration V) {t s₁ s₂ : ℕ}
    (α : ⋀[R]^(2 * t + 1) (V →₀ R)) (β₁ : ⋀[R]^(2 * s₁) (V →₀ R)) (β₂ : ⋀[R]^(2 * s₂) (V →₀ R))
    {m m₁ m₂ : ℤ} (hm₁ : m - 2 * (s₁ : ℤ) = m₁) (hm₂ : m₁ - 2 * (s₂ : ℤ) = m₂)
    (hm₁₂ : m - 2 * ((s₁ + s₂ : ℕ) : ℤ) = m₂) :
    (persistentEvenMVMorphism F₁ F₂ α β₂ hm₂).comp (persistentEvenMVMorphism F₁ F₂ α β₁ hm₁) =
      persistentEvenMVMorphism F₁ F₂ α (evenExtMul β₁ β₂) hm₁₂ := by
  apply PersistentMVMorphism.ext; funext x
  exact hypergraphEvenMVMorphism_comp (F₁.H x) (F₂.H x) α β₁ β₂ hm₁ hm₂ hm₁₂

/-- **Theorem 5.1(1)** (`\label{eq-5.2vlb1ppp}`, lines 2104–2108): $(\beta_1)_* \circ
(\beta_2)_* = (\beta_1 \wedge \beta_2)_*$ on `PersistentMVMorphism`. -/
theorem persistentEvenMVMorphism_comp_swap (F₁ F₂ : HypergraphFiltration V) {t s₁ s₂ : ℕ}
    (α : ⋀[R]^(2 * t + 1) (V →₀ R)) (β₁ : ⋀[R]^(2 * s₁) (V →₀ R)) (β₂ : ⋀[R]^(2 * s₂) (V →₀ R))
    {m m₁ m₂ : ℤ} (hm₂ : m - 2 * (s₂ : ℤ) = m₁) (hm₁ : m₁ - 2 * (s₁ : ℤ) = m₂)
    (hm₁₂ : m - 2 * ((s₁ + s₂ : ℕ) : ℤ) = m₂) :
    (persistentEvenMVMorphism F₁ F₂ α β₁ hm₁).comp (persistentEvenMVMorphism F₁ F₂ α β₂ hm₂) =
      persistentEvenMVMorphism F₁ F₂ α (evenExtMul β₁ β₂) hm₁₂ := by
  apply PersistentMVMorphism.ext; funext x
  exact hypergraphEvenMVMorphism_comp_swap (F₁.H x) (F₂.H x) α β₁ β₂ hm₂ hm₁ hm₁₂

/-- **Theorem 5.1(1)** (`\label{eq-5.2vlb1ppp}`, lines 2104–2108): $(\beta_2)_* \circ
(\beta_1)_* = (\beta_1)_* \circ (\beta_2)_*$ on `PersistentMVMorphism`. -/
theorem persistentEvenMVMorphism_comm (F₁ F₂ : HypergraphFiltration V) {t s₁ s₂ : ℕ}
    (α : ⋀[R]^(2 * t + 1) (V →₀ R)) (β₁ : ⋀[R]^(2 * s₁) (V →₀ R)) (β₂ : ⋀[R]^(2 * s₂) (V →₀ R))
    {m m₁ m₂ m' : ℤ} (hm₁ : m - 2 * (s₁ : ℤ) = m₁) (hm₂ : m₁ - 2 * (s₂ : ℤ) = m')
    (hm₂' : m - 2 * (s₂ : ℤ) = m₂) (hm₁' : m₂ - 2 * (s₁ : ℤ) = m') :
    (persistentEvenMVMorphism F₁ F₂ α β₂ hm₂).comp (persistentEvenMVMorphism F₁ F₂ α β₁ hm₁) =
      (persistentEvenMVMorphism F₁ F₂ α β₁ hm₁').comp
        (persistentEvenMVMorphism F₁ F₂ α β₂ hm₂') := by
  apply PersistentMVMorphism.ext; funext x
  exact hypergraphEvenMVMorphism_comm (F₁.H x) (F₂.H x) α β₁ β₂ hm₁ hm₂ hm₂' hm₁'

/-- **Theorem 5.1(2)** (`\label{th-091286}`, lines 2109–2117 & 2142–2150):
morphism $\mu_* : \mathbf{PMV}^*(\mathcal{H}_1, \mathcal{H}_2, \omega, m) \to
\mathbf{PMV}^*(\mathcal{H}_1, \mathcal{H}_2, \omega, m + 2s)$ induced by an even exterior element
$\mu \in \Lambda^{2s}(R(V))$. -/
def persistentEvenCohomologyMVMorphism (F₁ F₂ : HypergraphFiltration V) {t s : ℕ}
    (ω : ⋀[R]^(2 * t + 1) (V →₀ R)) (μ : ⋀[R]^(2 * s) (V →₀ R)) {m m' : ℤ}
    (hm : m + 2 * (s : ℤ) = m') : PersistentCohomologyMVMorphism F₁ F₂ ω m F₁ F₂ ω m' where
  app x := hypergraphEvenCohomologyMVMorphism (F₁.H x) (F₂.H x) ω μ hm
  naturality _ _ hxy :=
    hypergraphInclusionCohomologyMVMorphism_comp_evenMVMorphism (F₁.finEdges_mono hxy)
      (F₂.finEdges_mono hxy) ω μ hm

@[simp] theorem persistentEvenCohomologyMVMorphism_one (F₁ F₂ : HypergraphFiltration V) {t : ℕ}
    (ω : ⋀[R]^(2 * t + 1) (V →₀ R)) (m : ℤ) (hm : m + 2 * ((0 : ℕ) : ℤ) = m) :
    persistentEvenCohomologyMVMorphism F₁ F₂ ω (evenExtOne R (V →₀ R)) hm =
      PersistentCohomologyMVMorphism.id F₁ F₂ ω m := by
  ext x : 2; simp [persistentEvenCohomologyMVMorphism, PersistentCohomologyMVMorphism.id]

/-- **Theorem 5.1(2)** (`\label{eq-5.2vlb2ppp}`, lines 2113–2117): $(\mu_2)_* \circ
(\mu_1)_* = (\mu_1 \wedge \mu_2)_*$ on `PersistentCohomologyMVMorphism`. -/
theorem persistentEvenCohomologyMVMorphism_comp (F₁ F₂ : HypergraphFiltration V) {t s₁ s₂ : ℕ}
    (ω : ⋀[R]^(2 * t + 1) (V →₀ R)) (μ₁ : ⋀[R]^(2 * s₁) (V →₀ R)) (μ₂ : ⋀[R]^(2 * s₂) (V →₀ R))
    {m m₁ m₂ : ℤ} (hm₁ : m + 2 * (s₁ : ℤ) = m₁) (hm₂ : m₁ + 2 * (s₂ : ℤ) = m₂)
    (hm₁₂ : m + 2 * ((s₁ + s₂ : ℕ) : ℤ) = m₂) :
    (persistentEvenCohomologyMVMorphism F₁ F₂ ω μ₂ hm₂).comp
        (persistentEvenCohomologyMVMorphism F₁ F₂ ω μ₁ hm₁) =
      persistentEvenCohomologyMVMorphism F₁ F₂ ω (evenExtMul μ₁ μ₂) hm₁₂ := by
  apply PersistentCohomologyMVMorphism.ext; funext x
  exact hypergraphEvenCohomologyMVMorphism_comp (F₁.H x) (F₂.H x) ω μ₁ μ₂ hm₁ hm₂ hm₁₂

/-- **Theorem 5.1(2)** (`\label{eq-5.2vlb2ppp}`, lines 2113–2117): $(\mu_1)_* \circ
(\mu_2)_* = (\mu_1 \wedge \mu_2)_*$ on `PersistentCohomologyMVMorphism`. -/
theorem persistentEvenCohomologyMVMorphism_comp_swap (F₁ F₂ : HypergraphFiltration V) {t s₁ s₂ : ℕ}
    (ω : ⋀[R]^(2 * t + 1) (V →₀ R)) (μ₁ : ⋀[R]^(2 * s₁) (V →₀ R)) (μ₂ : ⋀[R]^(2 * s₂) (V →₀ R))
    {m m₁ m₂ : ℤ} (hm₂ : m + 2 * (s₂ : ℤ) = m₁) (hm₁ : m₁ + 2 * (s₁ : ℤ) = m₂)
    (hm₁₂ : m + 2 * ((s₁ + s₂ : ℕ) : ℤ) = m₂) :
    (persistentEvenCohomologyMVMorphism F₁ F₂ ω μ₁ hm₁).comp
        (persistentEvenCohomologyMVMorphism F₁ F₂ ω μ₂ hm₂) =
      persistentEvenCohomologyMVMorphism F₁ F₂ ω (evenExtMul μ₁ μ₂) hm₁₂ := by
  apply PersistentCohomologyMVMorphism.ext; funext x
  exact hypergraphEvenCohomologyMVMorphism_comp_swap (F₁.H x) (F₂.H x) ω μ₁ μ₂ hm₂ hm₁ hm₁₂

/-- **Theorem 5.1(2)** (`\label{eq-5.2vlb2ppp}`, lines 2113–2117): $(\mu_2)_* \circ
(\mu_1)_* = (\mu_1)_* \circ (\mu_2)_*$ on `PersistentCohomologyMVMorphism`. -/
theorem persistentEvenCohomologyMVMorphism_comm (F₁ F₂ : HypergraphFiltration V) {t s₁ s₂ : ℕ}
    (ω : ⋀[R]^(2 * t + 1) (V →₀ R)) (μ₁ : ⋀[R]^(2 * s₁) (V →₀ R)) (μ₂ : ⋀[R]^(2 * s₂) (V →₀ R))
    {m m₁ m₂ m' : ℤ} (hm₁ : m + 2 * (s₁ : ℤ) = m₁) (hm₂ : m₁ + 2 * (s₂ : ℤ) = m')
    (hm₂' : m + 2 * (s₂ : ℤ) = m₂) (hm₁' : m₂ + 2 * (s₁ : ℤ) = m') :
    (persistentEvenCohomologyMVMorphism F₁ F₂ ω μ₂ hm₂).comp
        (persistentEvenCohomologyMVMorphism F₁ F₂ ω μ₁ hm₁) =
      (persistentEvenCohomologyMVMorphism F₁ F₂ ω μ₁ hm₁').comp
        (persistentEvenCohomologyMVMorphism F₁ F₂ ω μ₂ hm₂') := by
  apply PersistentCohomologyMVMorphism.ext; funext x
  exact hypergraphEvenCohomologyMVMorphism_comm (F₁.H x) (F₂.H x) ω μ₁ μ₂ hm₁ hm₂ hm₂' hm₁'
end Theorem51

/-! ### 4. Section 6.3: Persistent Localized Homology and Cohomology -/

section PersistentLocalized
universe u v

/-- Localized degree-$1$ exterior element $\sum_{v \in U} w(v) e_v \in \Lambda^1(R(V))$ associated
to a vertex weight `w : V → R` and finite subset `U : Finset V` (Section 6.3, lines 2310–2370). -/
def localizedExtGen {V : Type u} (R : Type v) [CommRing R] (w : V → R) (U : Finset V) :
    ⋀[R]^(2 * 0 + 1) (V →₀ R) :=
  ∑ v ∈ U, w v • ⟨vertexExtGen R v, vertexExtGen_mem_exteriorPower_one v⟩

/-- Definitional expansion of `localizedExtGen`. -/
theorem localizedExtGen_def {V : Type u} {R : Type v} [CommRing R] (w : V → R) (U : Finset V) :
    localizedExtGen R w U =
      ∑ v ∈ U, w v • ⟨vertexExtGen R v, vertexExtGen_mem_exteriorPower_one v⟩ := rfl

variable {V : Type u} {R : Type v} [LinearOrder V] [CommRing R]

/-- Persistent localized lower homology $PH_n(\delta\mathcal{H}_x, w, U; R)$ (`\label{eq-8.bvcx81}`,
lines 2315–2320) as a functor `ℝ ⥤ ModuleCat R`. -/
def persistentLocalizedLowerHomology (F : HypergraphFiltration V) (w : V → R) (U : Finset V)
    (n : ℕ) : PersistentModule.{max u v, v} R :=
  hypergraphPersistentLowerHomology F (localizedExtGen R w U) 0 n

/-- Persistent localized upper homology $PH_n(\Delta\mathcal{H}_x, w, U; R)$ (`\label{eq-8.bvcx82}`,
lines 2321–2326) as a functor `ℝ ⥤ ModuleCat R`. -/
def persistentLocalizedUpperHomology (F : HypergraphFiltration V) (w : V → R) (U : Finset V)
    (n : ℕ) : PersistentModule.{max u v, v} R :=
  hypergraphPersistentUpperHomology F (localizedExtGen R w U) 0 n

/-- Canonical persistent-module morphism $PH_n(\delta\mathcal{H}_x, w, U) \to
PH_n(\Delta\mathcal{H}_x, w, U)$ induced by Lemma 4.3(1) (lines 2327–2336). -/
def persistentLocalizedLowerToUpperHomology (F : HypergraphFiltration V) (w : V → R) (U : Finset V)
    (n : ℕ) :
    persistentLocalizedLowerHomology F w U n ⟶ persistentLocalizedUpperHomology F w U n :=
  lowerToUpperPersistentHomology F (localizedExtGen R w U) 0 n

/-- Identification of `persistentLocalizedLowerHomology` with constrained persistent homology at
`t = 0`, `m = 0` (`main.tex` line 2337). -/
theorem persistentLocalizedLowerHomology_eq_constrained (F : HypergraphFiltration V) (w : V → R)
    (U : Finset V) (n : ℕ) :
    persistentLocalizedLowerHomology F w U n =
      constrainedPersistentHomology F.lowerSimplicial (localizedExtGen R w U) 0 n := rfl

/-- Identification of `persistentLocalizedUpperHomology` with constrained persistent homology at
`t = 0`, `m = 0` (`main.tex` line 2337). -/
theorem persistentLocalizedUpperHomology_eq_constrained (F : HypergraphFiltration V) (w : V → R)
    (U : Finset V) (n : ℕ) :
    persistentLocalizedUpperHomology F w U n =
      constrainedPersistentHomology F.upperSimplicial (localizedExtGen R w U) 0 n := rfl

/-- Persistent Mayer–Vietoris transition for localized homology on `F₁, F₂` (`x ≤ y`,
Section 6.3, lines 2337–2339). -/
def persistentLocalizedMVTransition (F₁ F₂ : HypergraphFiltration V) (w : V → R) (U : Finset V)
    {x y : ℝ} (hxy : x ≤ y) :
    HypergraphMVMorphism (F₁.H x) (F₂.H x) (localizedExtGen R w U) 0
      (F₁.H y) (F₂.H y) (localizedExtGen R w U) 0 :=
  persistentHypergraphMVTransition F₁ F₂ (localizedExtGen R w U) 0 hxy

/-- Persistent localized lower cohomology $PH^n(\bar\delta\mathcal{H}_x, w, U; R)$
(`\label{eq-0vsvjr1}`, lines 2346–2351) as a functor `ℝ ⥤ ModuleCat R`. -/
def persistentLocalizedLowerCohomology (F : HypergraphFiltration V) (w : V → R) (U : Finset V)
    (n : ℕ) : PersistentModule.{max u v, v} R :=
  hypergraphPersistentLowerCohomology F (localizedExtGen R w U) 0 n

/-- Persistent localized upper cohomology $PH^n(\bar\Delta\mathcal{H}_x, w, U; R)$
(`\label{eq-0vsvjr2}`, lines 2352–2357) as a functor `ℝ ⥤ ModuleCat R`. -/
def persistentLocalizedUpperCohomology (F : HypergraphFiltration V) (w : V → R) (U : Finset V)
    (n : ℕ) : PersistentModule.{max u v, v} R :=
  hypergraphPersistentUpperCohomology F (localizedExtGen R w U) 0 n

/-- Canonical persistent-module morphism $PH^n(\bar\delta\mathcal{H}_x, w, U) \to
PH^n(\bar\Delta\mathcal{H}_x, w, U)$ induced by Lemma 4.3(2) (lines 2358–2367). -/
def persistentLocalizedLowerToUpperCohomology (F : HypergraphFiltration V) (w : V → R)
    (U : Finset V) (n : ℕ) :
    persistentLocalizedLowerCohomology F w U n ⟶ persistentLocalizedUpperCohomology F w U n :=
  lowerToUpperPersistentCohomology F (localizedExtGen R w U) 0 n

/-- Identification of `persistentLocalizedLowerCohomology` with constrained persistent cohomology
at `t = 0`, `m = 0` (`main.tex` line 2368). -/
theorem persistentLocalizedLowerCohomology_eq_constrained (F : HypergraphFiltration V) (w : V → R)
    (U : Finset V) (n : ℕ) :
    persistentLocalizedLowerCohomology F w U n =
      constrainedPersistentCohomology F.lowerIndependence (localizedExtGen R w U) 0 n := rfl

/-- Identification of `persistentLocalizedUpperCohomology` with constrained persistent cohomology
at `t = 0`, `m = 0` (`main.tex` line 2368). -/
theorem persistentLocalizedUpperCohomology_eq_constrained (F : HypergraphFiltration V) (w : V → R)
    (U : Finset V) (n : ℕ) :
    persistentLocalizedUpperCohomology F w U n =
      constrainedPersistentCohomology F.upperIndependence (localizedExtGen R w U) 0 n := rfl

/-- Persistent Mayer–Vietoris transition for localized cohomology on `F₁, F₂` (`x ≤ y`,
Section 6.3, lines 2368–2370). -/
def persistentLocalizedCohomologyMVTransition (F₁ F₂ : HypergraphFiltration V) (w : V → R)
    (U : Finset V) {x y : ℝ} (hxy : x ≤ y) :
    HypergraphCohomologyMVMorphism (F₁.H x) (F₂.H x) (localizedExtGen R w U) 0
      (F₁.H y) (F₂.H y) (localizedExtGen R w U) 0 :=
  persistentHypergraphCohomologyMVTransition F₁ F₂ (localizedExtGen R w U) 0 hxy
end PersistentLocalized

end
end Papers.arxiv_2310_13449
end
