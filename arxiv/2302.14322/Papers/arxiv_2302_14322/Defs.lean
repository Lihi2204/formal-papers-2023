module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ankit Pal, Kiran Kumari, "Euler-type
   integrals for the generalized hypergeometric matrix function", arXiv:2302.14322,
   https://arxiv.org/abs/2302.14322. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.TransientGrowth.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Normed.Algebra.HolomorphicFunctionalCalculus.Basic

import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.Normed.Algebra.HolomorphicFunctionalCalculus.Composition
import TauCeti.Analysis.Normed.Algebra.HolomorphicFunctionalCalculus.PowerSeries
import TauCeti.Analysis.Normed.Algebra.HolomorphicFunctionalCalculus.Spectrum

/-!
# Definitions and Basic API for Generalized Hypergeometric Matrix Functions

This module establishes the foundational definitions and basic algebraic/spectral API for Pal and
Kumari's paper *"Euler-type integrals for the generalized hypergeometric matrix function"*
(`arXiv:2302.14322`, Section 1 and Section 2):

* Positive stability (`IsPositiveStable`) and spectral lower abscissa (`spectralMinRe`).
* Matrix powers (`matrixPow`), matrix Pochhammer symbols (`matrixPochhammer`), and generalized
  matrix binomial coefficients (`matrixChoose`).
* Reciprocal Gamma (`matrixRecipGamma`), Gamma (`matrixGamma`), and Beta (`matrixBeta`) matrix
  functions via `Matrix.analyticCalc` and Bochner integration.
* Generalized hypergeometric matrix series (`genHypergeomTerm`, `genHypergeomMatrix`) and its
  `${}_2F_1` and `${}_3F_2` specializations (`hypergeomMatrix2F1`, `hypergeomMatrix3F2`).

## Main declarations

* `IsPositiveStable`, `spectralMinRe`, `isPositiveStable_iff_spectralMinRe_pos`.
* `matrixPow`, `matrixPochhammer`, `matrixChoose`, `matrixRecipGamma`, `matrixGamma`,
  `matrixBeta`, `genHypergeomTerm`, `genHypergeomMatrix`, `hypergeomMatrix2F1`,
  `hypergeomMatrix3F2`, `paramDivList`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2302.14322`), Section 1
(lines 72–134) and Section 2 equation (140).

## Formalization Notes

In `main.tex:76`, the prose refers to a positive stable matrix as Hermitian before stating
spectral stability `\Re(\lambda) > 0` for all `\lambda \in \sigma(P)`; Section 2 Theorems 1–7
do not require Hermitianity and Section 1 uses general complex Schur bounds. We formalize
`IsPositiveStable` by the spectral condition `∀ z ∈ spectrum ℂ P, 0 < z.re`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Polynomial Set Topology
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2302_14322

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma spectrum_toEuclideanCLM (M : _root_.Matrix n n ℂ) :
    spectrum ℂ (_root_.Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) M) = spectrum ℂ M :=
  AlgEquiv.spectrum_eq (_root_.Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).toAlgEquiv M

/-- Holomorphic functional calculus `f(M)` on an open neighborhood `U` of `spectrum ℂ M`,
defined via `TauCeti.holomorphicCalculusOn` on `EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n`. -/
def holoCalc (U : Set ℂ) (f : ℂ → ℂ) (M : _root_.Matrix n n ℂ) : _root_.Matrix n n ℂ :=
  open scoped Classical in
  if h : IsOpen U ∧ spectrum ℂ M ⊆ U ∧ DifferentiableOn ℂ f U then
    (_root_.Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).symm
      (TauCeti.holomorphicCalculusOn (_root_.Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) M)
        ⟨U, h.1⟩ (by rw [spectrum_toEuclideanCLM]; exact h.2.1)
        (TauCeti.HolomorphicFunctions.of ⟨U, h.1⟩ f h.2.2))
  else 0

/-- Analytic functional calculus `f(M)` evaluated on the open locus of points where `f` is
complex-analytic. -/
def analyticCalc (f : ℂ → ℂ) (M : _root_.Matrix n n ℂ) : _root_.Matrix n n ℂ :=
  holoCalc {z : ℂ | AnalyticAt ℂ f z} f M

/-- Definitional unfolding of `analyticCalc`. -/
theorem analyticCalc_def (f : ℂ → ℂ) (M : _root_.Matrix n n ℂ) :
    analyticCalc f M = holoCalc {z : ℂ | AnalyticAt ℂ f z} f M := by rfl

/-- Transport of `holoCalc` to `EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n`. -/
theorem toEuclideanCLM_holoCalc_eq {U : Set ℂ} {f : ℂ → ℂ} {M : _root_.Matrix n n ℂ}
    (hU : IsOpen U) (hMU : spectrum ℂ M ⊆ U) (hf : DifferentiableOn ℂ f U) :
    _root_.Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (holoCalc U f M) =
      TauCeti.holomorphicCalculusOn (_root_.Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) M)
        ⟨U, hU⟩ (by rw [spectrum_toEuclideanCLM]; exact hMU)
        (TauCeti.HolomorphicFunctions.of ⟨U, hU⟩ f hf) := by
  have h : IsOpen U ∧ spectrum ℂ M ⊆ U ∧ DifferentiableOn ℂ f U := ⟨hU, hMU, hf⟩
  simp [holoCalc, h]

/-- `holoCalc` agrees on open neighborhoods of `spectrum ℂ M` where `f` is holomorphic. -/
theorem holoCalc_eq_of_subset {U V : Set ℂ} {f : ℂ → ℂ} {M : _root_.Matrix n n ℂ}
    (hU : IsOpen U) (hV : IsOpen V) (hMU : spectrum ℂ M ⊆ U) (hUV : U ⊆ V)
    (hf : DifferentiableOn ℂ f V) :
    holoCalc U f M = holoCalc V f M := by
  have hMV : spectrum ℂ M ⊆ V := hMU.trans hUV
  have hfU : DifferentiableOn ℂ f U := hf.mono hUV
  have hle : (⟨U, hU⟩ : TopologicalSpace.Opens ℂ) ≤ ⟨V, hV⟩ := hUV
  apply EquivLike.injective (_root_.Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ))
  rw [toEuclideanCLM_holoCalc_eq hU hMU hfU, toEuclideanCLM_holoCalc_eq hV hMV hf,
    ← TauCeti.HolomorphicFunctions.restrict_of hle f hf,
    TauCeti.holomorphicCalculusOn_restrict]

/-- `analyticCalc f M` agrees with `holoCalc U f M` on any open neighborhood `U` of `spectrum ℂ M`
where `f` is differentiable. -/
theorem analyticCalc_eq_holoCalc {U : Set ℂ} {f : ℂ → ℂ} {M : _root_.Matrix n n ℂ}
    (hU : IsOpen U) (hMU : spectrum ℂ M ⊆ U) (hf : DifferentiableOn ℂ f U) :
    analyticCalc f M = holoCalc U f M := by
  have hsub : U ⊆ {z : ℂ | AnalyticAt ℂ f z} := fun z hz ↦ hf.analyticAt (hU.mem_nhds hz)
  have hdiffA : DifferentiableOn ℂ f {z : ℂ | AnalyticAt ℂ f z} :=
    fun _ hz ↦ hz.differentiableAt.differentiableWithinAt
  exact (holoCalc_eq_of_subset hU (isOpen_analyticAt ℂ f) hMU hsub hdiffA).symm

/-- Congruence of `holoCalc` for functions agreeing on `U`. -/
theorem holoCalc_congr {U : Set ℂ} {f g : ℂ → ℂ} {M : _root_.Matrix n n ℂ}
    (hU : IsOpen U) (hMU : spectrum ℂ M ⊆ U) (hfg : Set.EqOn f g U) :
    holoCalc U f M = holoCalc U g M := by
  by_cases hf : DifferentiableOn ℂ f U
  · have hg : DifferentiableOn ℂ g U := hf.congr fun z hz ↦ (hfg hz).symm
    apply EquivLike.injective (_root_.Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ))
    rw [toEuclideanCLM_holoCalc_eq hU hMU hf, toEuclideanCLM_holoCalc_eq hU hMU hg]
    congr 1
    apply Subtype.ext; ext ⟨z, hz⟩
    simp [hfg hz]
  · have hg : ¬ DifferentiableOn ℂ g U := fun hg ↦ hf (hg.congr hfg)
    have h1 : ¬ (IsOpen U ∧ spectrum ℂ M ⊆ U ∧ DifferentiableOn ℂ f U) := fun h ↦ hf h.2.2
    have h2 : ¬ (IsOpen U ∧ spectrum ℂ M ⊆ U ∧ DifferentiableOn ℂ g U) := fun h ↦ hg h.2.2
    simp only [holoCalc, h1, h2, ↓reduceDIte]

/-- Congruence of `analyticCalc` for functions agreeing on an open neighborhood of
`spectrum ℂ M`. -/
theorem analyticCalc_congr {U : Set ℂ} {f g : ℂ → ℂ} {M : _root_.Matrix n n ℂ}
    (hU : IsOpen U) (hMU : spectrum ℂ M ⊆ U) (hf : DifferentiableOn ℂ f U)
    (hfg : Set.EqOn f g U) :
    analyticCalc f M = analyticCalc g M := by
  have hg : DifferentiableOn ℂ g U := hf.congr fun z hz ↦ (hfg hz).symm
  rw [analyticCalc_eq_holoCalc hU hMU hf, analyticCalc_eq_holoCalc hU hMU hg]
  exact holoCalc_congr hU hMU hfg

/-- `holoCalc` sends polynomials to `Polynomial.aeval`. -/
theorem holoCalc_polynomial {U : Set ℂ} {M : _root_.Matrix n n ℂ}
    (hU : IsOpen U) (hMU : spectrum ℂ M ⊆ U) (p : Polynomial ℂ) :
    holoCalc U (fun z ↦ p.eval z) M = Polynomial.aeval M p := by
  apply EquivLike.injective (_root_.Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ))
  rw [toEuclideanCLM_holoCalc_eq hU hMU p.differentiable.differentiableOn,
    TauCeti.holomorphicCalculusOn_polynomial]
  exact Polynomial.aeval_algHom_apply
    (_root_.Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).toAlgEquiv.toAlgHom M p

/-- `analyticCalc` sends polynomials to `Polynomial.aeval`. -/
theorem analyticCalc_polynomial (p : Polynomial ℂ) (M : _root_.Matrix n n ℂ) :
    analyticCalc (fun z ↦ p.eval z) M = Polynomial.aeval M p := by
  rw [analyticCalc_eq_holoCalc isOpen_univ (Set.subset_univ _) p.differentiable.differentiableOn,
    holoCalc_polynomial isOpen_univ (Set.subset_univ _) p]

/-- `holoCalc` sends `id` to `M`. -/
theorem holoCalc_id {U : Set ℂ} {M : _root_.Matrix n n ℂ}
    (hU : IsOpen U) (hMU : spectrum ℂ M ⊆ U) :
    holoCalc U id M = M := by
  have h : (id : ℂ → ℂ) = fun z ↦ (Polynomial.X : Polynomial ℂ).eval z := by ext z; simp
  rw [h, holoCalc_polynomial hU hMU, Polynomial.aeval_X]

/-- `analyticCalc` sends `id` to `M`. -/
theorem analyticCalc_id (M : _root_.Matrix n n ℂ) : analyticCalc id M = M := by
  rw [analyticCalc_eq_holoCalc isOpen_univ (Set.subset_univ _) differentiableOn_id,
    holoCalc_id isOpen_univ (Set.subset_univ _)]

/-- `holoCalc` sends a constant `c` to `c • 1`. -/
theorem holoCalc_const (c : ℂ) {U : Set ℂ} {M : _root_.Matrix n n ℂ}
    (hU : IsOpen U) (hMU : spectrum ℂ M ⊆ U) :
    holoCalc U (fun _ ↦ c) M = c • (1 : _root_.Matrix n n ℂ) := by
  have h : (fun _ : ℂ ↦ c) = fun z ↦ (Polynomial.C c).eval z := by ext z; simp
  rw [h, holoCalc_polynomial hU hMU, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]

/-- `holoCalc` sends `1` to `1`. -/
theorem holoCalc_one {U : Set ℂ} {M : _root_.Matrix n n ℂ}
    (hU : IsOpen U) (hMU : spectrum ℂ M ⊆ U) :
    holoCalc U (fun _ ↦ (1 : ℂ)) M = 1 := by
  rw [holoCalc_const 1 hU hMU, one_smul]

/-- Scalar multiplication law for `holoCalc`. -/
theorem holoCalc_smul {U : Set ℂ} {c : ℂ} {f : ℂ → ℂ} {M : _root_.Matrix n n ℂ} :
    holoCalc U (fun z ↦ c * f z) M = c • holoCalc U f M := by
  by_cases hc : c = 0
  · subst hc
    simp only [zero_mul, zero_smul]
    by_cases h : IsOpen U ∧ spectrum ℂ M ⊆ U
    · rw [holoCalc_const 0 h.1 h.2, zero_smul]
    · have h' : ¬ (IsOpen U ∧ spectrum ℂ M ⊆ U ∧ DifferentiableOn ℂ (fun _ : ℂ ↦ (0 : ℂ)) U) :=
        fun ⟨h1, h2, _⟩ ↦ h ⟨h1, h2⟩
      simp only [holoCalc, h', ↓reduceDIte]
  · by_cases h : IsOpen U ∧ spectrum ℂ M ⊆ U ∧ DifferentiableOn ℂ f U
    · have hcf : DifferentiableOn ℂ (fun z ↦ c * f z) U := h.2.2.const_mul c
      apply EquivLike.injective (_root_.Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ))
      rw [map_smul, toEuclideanCLM_holoCalc_eq h.1 h.2.1 hcf,
        toEuclideanCLM_holoCalc_eq h.1 h.2.1 h.2.2, ← map_smul]
      congr 1
      apply Subtype.ext; ext ⟨z, hz⟩; simp
    · have hcf : ¬ (IsOpen U ∧ spectrum ℂ M ⊆ U ∧ DifferentiableOn ℂ (fun z ↦ c * f z) U) := by
        rintro ⟨h1, h2, h3⟩
        apply h
        refine ⟨h1, h2, ?_⟩
        have heq : f = fun z ↦ c⁻¹ * (c * f z) := by ext z; simp [hc]
        rw [heq]
        exact h3.const_mul c⁻¹
      simp only [holoCalc, h, hcf, ↓reduceDIte, smul_zero]

/-- Additivity of `holoCalc`. -/
theorem holoCalc_add {U : Set ℂ} {f g : ℂ → ℂ} {M : _root_.Matrix n n ℂ}
    (hU : IsOpen U) (hMU : spectrum ℂ M ⊆ U)
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U) :
    holoCalc U (fun z ↦ f z + g z) M = holoCalc U f M + holoCalc U g M := by
  have hfg : DifferentiableOn ℂ (fun z ↦ f z + g z) U := fun z hz ↦ (hf z hz).add (hg z hz)
  apply EquivLike.injective (_root_.Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ))
  rw [map_add, toEuclideanCLM_holoCalc_eq hU hMU hfg,
    toEuclideanCLM_holoCalc_eq hU hMU hf, toEuclideanCLM_holoCalc_eq hU hMU hg, ← map_add]
  congr 1
  apply Subtype.ext; ext ⟨z, hz⟩; simp

/-- Multiplicativity of `holoCalc`. -/
theorem holoCalc_mul {U : Set ℂ} {f g : ℂ → ℂ} {M : _root_.Matrix n n ℂ}
    (hU : IsOpen U) (hMU : spectrum ℂ M ⊆ U)
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U) :
    holoCalc U (fun z ↦ f z * g z) M = holoCalc U f M * holoCalc U g M := by
  have hfg : DifferentiableOn ℂ (fun z ↦ f z * g z) U := fun z hz ↦ (hf z hz).mul (hg z hz)
  apply EquivLike.injective (_root_.Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ))
  rw [map_mul, toEuclideanCLM_holoCalc_eq hU hMU hfg,
    toEuclideanCLM_holoCalc_eq hU hMU hf, toEuclideanCLM_holoCalc_eq hU hMU hg, ← map_mul]
  congr 1
  apply Subtype.ext; ext ⟨z, hz⟩; simp

/-- Multiplicativity of `analyticCalc`. -/
theorem analyticCalc_mul {f g : ℂ → ℂ} {M : _root_.Matrix n n ℂ}
    (hf : ∀ z ∈ spectrum ℂ M, AnalyticAt ℂ f z)
    (hg : ∀ z ∈ spectrum ℂ M, AnalyticAt ℂ g z) :
    analyticCalc (fun z ↦ f z * g z) M = analyticCalc f M * analyticCalc g M := by
  let U := {z : ℂ | AnalyticAt ℂ f z} ∩ {z : ℂ | AnalyticAt ℂ g z}
  have hU : IsOpen U := (isOpen_analyticAt ℂ f).inter (isOpen_analyticAt ℂ g)
  have hMU : spectrum ℂ M ⊆ U := fun z hz ↦ ⟨hf z hz, hg z hz⟩
  have hfU : DifferentiableOn ℂ f U := fun _ hz ↦ hz.1.differentiableAt.differentiableWithinAt
  have hgU : DifferentiableOn ℂ g U := fun _ hz ↦ hz.2.differentiableAt.differentiableWithinAt
  have hfgU : DifferentiableOn ℂ (fun z ↦ f z * g z) U := fun z hz ↦ (hfU z hz).mul (hgU z hz)
  rw [analyticCalc_eq_holoCalc hU hMU hfgU, analyticCalc_eq_holoCalc hU hMU hfU,
    analyticCalc_eq_holoCalc hU hMU hgU, holoCalc_mul hU hMU hfU hgU]

/-- Commutation of `holoCalc` with matrices commuting with `M`. -/
theorem holoCalc_comm {U : Set ℂ} {f : ℂ → ℂ} {A M : _root_.Matrix n n ℂ}
    (hU : IsOpen U) (hMU : spectrum ℂ M ⊆ U) (hf : DifferentiableOn ℂ f U)
    (hAM : A * M = M * A) :
    Commute A (holoCalc U f M) := by
  have hcommT : Commute (_root_.Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A)
      (_root_.Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) M) := by
    change _root_.Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A *
      _root_.Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) M =
      _root_.Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) M *
      _root_.Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A
    rw [← map_mul, ← map_mul, hAM]
  have hMU' : spectrum ℂ (_root_.Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) M) ⊆ U := by
    rwa [spectrum_toEuclideanCLM]
  have hres := hcommT.holomorphicCalculusOn_right ⟨U, hU⟩ hMU'
    (TauCeti.HolomorphicFunctions.of ⟨U, hU⟩ f hf)
  rw [← toEuclideanCLM_holoCalc_eq hU hMU hf] at hres
  change A * holoCalc U f M = holoCalc U f M * A
  apply EquivLike.injective (_root_.Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ))
  simpa only [map_mul] using hres.eq

/-- Composition law and spectral inclusion for `holoCalc`. -/
theorem holoCalc_comp {U V : Set ℂ} {φ ψ : ℂ → ℂ} {M : _root_.Matrix n n ℂ}
    (hU : IsOpen U) (hV : IsOpen V) (hMU : spectrum ℂ M ⊆ U)
    (hψ : DifferentiableOn ℂ ψ U) (hmaps : Set.MapsTo ψ U V)
    (hφ : DifferentiableOn ℂ φ V) :
    spectrum ℂ (holoCalc U ψ M) ⊆ V ∧
      holoCalc U (φ ∘ ψ) M = holoCalc V φ (holoCalc U ψ M) := by
  have hMU' : spectrum ℂ (_root_.Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) M) ⊆ U := by
    rwa [spectrum_toEuclideanCLM]
  have hspec_eq := TauCeti.spectrum_holomorphicCalculusOn_of
    (_root_.Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) M) ⟨U, hU⟩ hMU' ψ hψ
  have hspecV : spectrum ℂ (holoCalc U ψ M) ⊆ V := by
    rw [← spectrum_toEuclideanCLM, toEuclideanCLM_holoCalc_eq hU hMU hψ, hspec_eq]
    rintro _ ⟨z, hz, rfl⟩
    exact hmaps (hMU' hz)
  refine ⟨hspecV, ?_⟩
  apply EquivLike.injective (_root_.Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ))
  rw [toEuclideanCLM_holoCalc_eq hU hMU (hφ.comp hψ hmaps),
    toEuclideanCLM_holoCalc_eq hV hspecV hφ]
  have hspecT : spectrum ℂ
      (TauCeti.holomorphicCalculusOn (_root_.Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) M)
        ⟨U, hU⟩ hMU' (TauCeti.HolomorphicFunctions.of ⟨U, hU⟩ ψ hψ)) ⊆ V := by
    rw [← toEuclideanCLM_holoCalc_eq hU hMU hψ, spectrum_toEuclideanCLM]
    exact hspecV
  have hcomp := TauCeti.holomorphicCalculusOn_of_comp
    (_root_.Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) M) (U := ⟨U, hU⟩) (V := ⟨V, hV⟩)
    hMU' ψ hψ hmaps hspecT φ hφ
  simpa only [toEuclideanCLM_holoCalc_eq hU hMU hψ] using hcomp.symm

/-- Composition law for `analyticCalc`. -/
theorem analyticCalc_comp {φ ψ : ℂ → ℂ} {M : _root_.Matrix n n ℂ}
    (hψ : ∀ z ∈ spectrum ℂ M, AnalyticAt ℂ ψ z)
    (hφ : ∀ z ∈ spectrum ℂ M, AnalyticAt ℂ φ (ψ z)) :
    analyticCalc (φ ∘ ψ) M = analyticCalc φ (analyticCalc ψ M) := by
  let V := {w : ℂ | AnalyticAt ℂ φ w}
  have hV : IsOpen V := isOpen_analyticAt ℂ φ
  let U₀ := {z : ℂ | AnalyticAt ℂ ψ z}
  have hU₀ : IsOpen U₀ := isOpen_analyticAt ℂ ψ
  have hψ_cont : ContinuousOn ψ U₀ := fun _ hz ↦ hz.continuousAt.continuousWithinAt
  have hU : IsOpen (U₀ ∩ ψ ⁻¹' V) := hψ_cont.isOpen_inter_preimage hU₀ hV
  let U := U₀ ∩ ψ ⁻¹' V
  have hMU : spectrum ℂ M ⊆ U := fun z hz ↦ ⟨hψ z hz, hφ z hz⟩
  have hψU : DifferentiableOn ℂ ψ U := fun _ hz ↦ hz.1.differentiableAt.differentiableWithinAt
  have hφV : DifferentiableOn ℂ φ V := fun _ hw ↦ hw.differentiableAt.differentiableWithinAt
  have hmaps : Set.MapsTo ψ U V := fun _ hz ↦ hz.2
  have hcomp := holoCalc_comp hU hV hMU hψU hmaps hφV
  rw [analyticCalc_eq_holoCalc hU hMU (hφV.comp hψU hmaps),
    analyticCalc_eq_holoCalc hU hMU hψU,
    analyticCalc_eq_holoCalc hV hcomp.1 hφV]
  exact hcomp.2

/-- Continuity of `holoCalc` under uniform convergence on compact subsets. -/
theorem tendsto_holoCalc_of_tendstoUniformlyOn {U : Set ℂ} {Φ : ℕ → ℂ → ℂ} {φ : ℂ → ℂ}
    {M : _root_.Matrix n n ℂ}
    (hU : IsOpen U) (hMU : spectrum ℂ M ⊆ U)
    (hΦ : ∀ᶠ k in atTop, DifferentiableOn ℂ (Φ k) U)
    (hφ : DifferentiableOn ℂ φ U)
    (hconv : ∀ K ⊆ U, IsCompact K → TendstoUniformlyOn Φ φ atTop K) :
    Tendsto (fun k ↦ holoCalc U (Φ k) M) atTop (𝓝 (holoCalc U φ M)) := by
  let U' : TopologicalSpace.Opens ℂ := ⟨U, hU⟩
  let T := _root_.Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) M
  have hTU : spectrum ℂ T ⊆ U' := by rwa [spectrum_toEuclideanCLM]
  let f₀ : TauCeti.holomorphicFunctions U' := TauCeti.HolomorphicFunctions.of U' φ hφ
  let F : ℕ → TauCeti.holomorphicFunctions U' := fun k ↦
    open scoped Classical in
    if hk : DifferentiableOn ℂ (Φ k) U then TauCeti.HolomorphicFunctions.of U' (Φ k) hk else f₀
  have hF_tend : Tendsto F atTop (𝓝 f₀) := by
    rw [TauCeti.HolomorphicFunctions.tendsto_iff_tendstoLocallyUniformlyOn]
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact U'.isOpen]
    intro K hKU hK u hu
    filter_upwards [hconv K hKU hK u hu, hΦ] with k hk hdiff_k z hz
    have h1 : TauCeti.HolomorphicFunctions.extend f₀ z = φ z := by
      rw [TauCeti.HolomorphicFunctions.extend_apply f₀ ⟨z, hKU hz⟩,
        TauCeti.HolomorphicFunctions.of_apply]
    have h2 : TauCeti.HolomorphicFunctions.extend (F k) z = Φ k z := by
      simp only [F, hdiff_k, ↓reduceDIte]
      rw [TauCeti.HolomorphicFunctions.extend_apply _ ⟨z, hKU hz⟩,
        TauCeti.HolomorphicFunctions.of_apply]
    rw [h1, h2]
    exact hk z hz
  have hT_tend : Tendsto (fun k ↦ TauCeti.holomorphicCalculusOn T U' hTU (F k)) atTop
      (𝓝 (TauCeti.holomorphicCalculusOn T U' hTU f₀)) :=
    ((TauCeti.continuous_holomorphicCalculusOn T U' hTU).tendsto f₀).comp hF_tend
  have hM_tend := ((_root_.Matrix.continuous_toEuclideanCLM_symm (ι := n) (𝕜 := ℂ)).tendsto _).comp
    hT_tend
  have hlim : (_root_.Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).symm
      (TauCeti.holomorphicCalculusOn T U' hTU f₀) = holoCalc U φ M := by
    apply EquivLike.injective (_root_.Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ))
    rw [StarAlgEquiv.apply_symm_apply]
    exact (toEuclideanCLM_holoCalc_eq hU hMU hφ).symm
  rw [hlim] at hM_tend
  refine hM_tend.congr' ?_
  filter_upwards [hΦ] with k hk
  dsimp only [Function.comp_apply, F]
  simp only [hk, ↓reduceDIte]
  apply EquivLike.injective (_root_.Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ))
  rw [StarAlgEquiv.apply_symm_apply]
  exact (toEuclideanCLM_holoCalc_eq hU hMU hk).symm

/-- `analyticCalc` on a diagonal matrix acts entrywise on the diagonal. -/
theorem analyticCalc_diagonal {f : ℂ → ℂ} {d : n → ℂ}
    (hf : ∀ i, AnalyticAt ℂ f (d i)) :
    analyticCalc f (_root_.Matrix.diagonal d) = _root_.Matrix.diagonal (fun i ↦ f (d i)) := by
  let U : TopologicalSpace.Opens ℂ := ⟨{z : ℂ | AnalyticAt ℂ f z}, isOpen_analyticAt ℂ f⟩
  have hdiag_spec : spectrum ℂ (_root_.Matrix.diagonal d) ⊆ U := by
    intro z hz
    have hsub : algebraMap ℂ (_root_.Matrix n n ℂ) z - _root_.Matrix.diagonal d =
        _root_.Matrix.diagonal (fun i ↦ z - d i) := by
      ext i j
      by_cases hij : i = j <;> simp [Algebra.algebraMap_eq_smul_one, hij]
    rw [spectrum.mem_iff, hsub, _root_.Matrix.isUnit_diagonal] at hz
    simp only [Pi.isUnit_iff, isUnit_iff_ne_zero, sub_eq_zero, not_forall, not_not] at hz
    obtain ⟨i, rfl⟩ := hz
    exact hf i
  have hd_spec : spectrum ℂ d ⊆ U := by
    intro z hz
    rw [spectrum.mem_iff, Pi.isUnit_iff] at hz
    simp only [Pi.sub_apply, Algebra.algebraMap_eq_smul_one, Pi.smul_apply, Pi.one_apply,
      smul_eq_mul, mul_one, isUnit_iff_ne_zero, sub_eq_zero, not_forall, not_not] at hz
    obtain ⟨i, rfl⟩ := hz
    exact hf i
  have hfU : DifferentiableOn ℂ f U := fun _ hz ↦ hz.differentiableAt.differentiableWithinAt
  let φ : (n → ℂ) →ₐ[ℂ] (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) :=
    (_root_.Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).toAlgEquiv.toAlgHom.comp
      { toFun := _root_.Matrix.diagonal
        map_one' := _root_.Matrix.diagonal_one
        map_mul' := fun d₁ d₂ ↦ (_root_.Matrix.diagonal_mul_diagonal d₁ d₂).symm
        map_zero' := _root_.Matrix.diagonal_zero
        map_add' := fun d₁ d₂ ↦ (_root_.Matrix.diagonal_add d₁ d₂).symm
        commutes' := fun c ↦ by
          ext i j; by_cases hij : i = j <;> simp [Algebra.algebraMap_eq_smul_one, hij] }
  have hφ_cont : Continuous φ := LinearMap.continuous_of_finiteDimensional φ.toLinearMap
  let F := TauCeti.HolomorphicFunctions.of U f hfU
  have hmap := AlgHom.map_holomorphicCalculusOn φ hφ_cont d U hd_spec F
  have hcoord : TauCeti.holomorphicCalculusOn d U hd_spec F = fun i ↦ f (d i) := by
    ext i
    let ev := Pi.evalAlgHom ℂ (fun _ : n ↦ ℂ) i
    have hev_cont : Continuous ev := continuous_apply i
    have hev := AlgHom.map_holomorphicCalculusOn ev hev_cont d U hd_spec F
    simpa [ev, F] using hev
  rw [hcoord] at hmap
  apply EquivLike.injective (_root_.Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ))
  rw [analyticCalc_def]
  change _root_.Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)
      (holoCalc (U : Set ℂ) f (_root_.Matrix.diagonal d)) = _
  rw [toEuclideanCLM_holoCalc_eq U.isOpen hdiag_spec hfU]
  exact hmap.symm

/-- Power-series expansion for `analyticCalc` on an open disk around `0`. -/
theorem analyticCalc_hasSum_pow {c : ℕ → ℂ} {f : ℂ → ℂ} {r : ℝ} {M : _root_.Matrix n n ℂ}
    (hR : spectrum ℂ M ⊆ Metric.ball (0 : ℂ) r)
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) r, HasSum (fun k : ℕ ↦ c k * z ^ k) (f z)) :
    HasSum (fun k : ℕ ↦ c k • M ^ k) (analyticCalc f M) := by
  rcases isEmpty_or_nonempty n with _ | _
  · rw [HasSum]
    exact tendsto_const_nhds.congr fun _ ↦ Subsingleton.elim _ _
  have hspec_ne : (spectrum ℂ M).Nonempty := by
    have hT : (spectrum ℂ (_root_.Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) M)).Nonempty :=
      spectrum.nonempty _
    rwa [spectrum_toEuclideanCLM] at hT
  obtain ⟨z₀, hz₀⟩ := hspec_ne
  have hr_pos : 0 < r := by
    have hlt := hR hz₀
    rw [Metric.mem_ball, dist_zero_right] at hlt
    exact (norm_nonneg z₀).trans_lt hlt
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c
  have hp_apply : ∀ k (z : ℂ), p k (fun _ ↦ z) = c k * z ^ k := fun k z ↦ by
    simp [p, FormalMultilinearSeries.ofScalars, smul_eq_mul]
  have hp_rad : ENNReal.ofReal r ≤ p.radius := by
    refine le_of_forall_lt_imp_le_of_dense fun ρ hρ ↦ ?_
    have hρ_ne_top : ρ ≠ ⊤ := ne_top_of_lt hρ
    lift ρ to NNReal using hρ_ne_top
    have hρ_lt_r : (ρ : ℝ) < r := by
      rw [← ENNReal.ofReal_coe_nnreal] at hρ
      exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mp hρ
    have hmem : Complex.ofReal (ρ : ℝ) ∈ Metric.ball (0 : ℂ) r := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real,
        Real.norm_of_nonneg (NNReal.coe_nonneg ρ)]
      exact hρ_lt_r
    have htend : Tendsto (fun k : ℕ ↦ c k * (Complex.ofReal (ρ : ℝ)) ^ k) atTop (𝓝 0) :=
      (hsum _ hmem).summable.tendsto_atTop_zero
    obtain ⟨C, hC⟩ := htend.norm.bddAbove_range
    refine p.le_radius_of_bound (max C 0) fun k ↦ ?_
    have hnorm_p : ‖p k‖ ≤ ‖c k‖ := by
      rw [ContinuousMultilinearMap.opNorm_le_iff (norm_nonneg _)]
      intro m
      change ‖c k * (List.ofFn m).prod‖ ≤ ‖c k‖ * ∏ i : Fin k, ‖m i‖
      rw [norm_mul, List.prod_ofFn, norm_prod]
    have hck : ‖c k‖ * (ρ : ℝ) ^ k ≤ max C 0 := by
      have h1 : ‖c k * (Complex.ofReal (ρ : ℝ)) ^ k‖ ≤ C := hC ⟨k, rfl⟩
      rw [norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (NNReal.coe_nonneg ρ)] at h1
      exact h1.trans (le_max_left _ _)
    exact (mul_le_mul_of_nonneg_right hnorm_p (pow_nonneg ρ.2 k)).trans hck
  have hfp : HasFPowerSeriesOnBall f p 0 (ENNReal.ofReal r) :=
    { r_le := hp_rad
      r_pos := ENNReal.ofReal_pos.mpr hr_pos
      hasSum := fun {y} hy ↦ by
        rw [zero_add]
        have hy' : y ∈ Metric.ball (0 : ℂ) r := by
          simpa [Metric.mem_eball, Metric.mem_ball, edist_dist, ENNReal.ofReal_lt_ofReal_iff hr_pos]
            using hy
        simpa only [hp_apply] using hsum y hy' }
  have hT_sub : spectrum ℂ (_root_.Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) M) ⊆
      Metric.eball (0 : ℂ) (ENNReal.ofReal r) := by
    rw [spectrum_toEuclideanCLM]
    intro z hz
    have hlt := hR hz
    rw [Metric.mem_ball, dist_zero_right] at hlt
    rw [Metric.mem_eball, edist_dist, dist_zero_right]
    exact ENNReal.ofReal_lt_ofReal_iff hr_pos |>.mpr hlt
  have hhas := TauCeti.hasSum_holomorphicCalculusOn_of_hasFPowerSeriesOnBall
    (_root_.Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) M) hfp hT_sub
  have hmapped := hhas.map
    (_root_.Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).symm.toAddMonoidHom
    (_root_.Matrix.continuous_toEuclideanCLM_symm (ι := n) (𝕜 := ℂ))
  have hball_eq : Metric.eball (0 : ℂ) (ENNReal.ofReal r) = Metric.ball (0 : ℂ) r := by
    ext z
    simp [Metric.mem_ball]
  have hdiff : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) r) := by
    simpa only [hball_eq] using hfp.differentiableOn
  have hval : (_root_.Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).symm
      (TauCeti.holomorphicCalculusOn (_root_.Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) M)
        ⟨Metric.eball 0 (ENNReal.ofReal r), Metric.isOpen_eball⟩ hT_sub
        (TauCeti.HolomorphicFunctions.of ⟨Metric.eball 0 (ENNReal.ofReal r), Metric.isOpen_eball⟩
          f hfp.differentiableOn)) = analyticCalc f M := by
    rw [analyticCalc_eq_holoCalc Metric.isOpen_ball hR hdiff]
    apply EquivLike.injective (_root_.Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ))
    rw [StarAlgEquiv.apply_symm_apply, toEuclideanCLM_holoCalc_eq Metric.isOpen_ball hR hdiff]
    have hle : (⟨Metric.eball (0 : ℂ) (ENNReal.ofReal r), Metric.isOpen_eball⟩ :
        TopologicalSpace.Opens ℂ) ≤ ⟨Metric.ball (0 : ℂ) r, Metric.isOpen_ball⟩ :=
      fun _ hz ↦ hball_eq.subset hz
    rw [← TauCeti.HolomorphicFunctions.restrict_of hle f hdiff,
      TauCeti.holomorphicCalculusOn_restrict]
  change HasSum _ ((_root_.Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).symm _) at hmapped
  rw [hval] at hmapped
  refine hmapped.congr_fun fun k ↦ ?_
  dsimp only [Function.comp_apply]
  have hcoeff : p.coeff k = c k := FormalMultilinearSeries.coeff_ofScalars
  rw [hcoeff, map_zero, sub_zero, ← map_pow, ← map_smul]
  exact ((_root_.Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).symm_apply_apply _).symm

end Matrix

section SpectralBounds

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma spectrum_diagonal_eq_range (d : n → ℂ) :
    spectrum ℂ (Matrix.diagonal d) = Set.range d := by
  ext z
  have hsub : algebraMap ℂ (Matrix n n ℂ) z - Matrix.diagonal d =
      Matrix.diagonal (fun i ↦ z - d i) := by
    ext i j
    by_cases hij : i = j <;> simp [Algebra.algebraMap_eq_smul_one, hij]
  rw [spectrum.mem_iff, hsub, Matrix.isUnit_diagonal]
  simp [Pi.isUnit_iff, sub_eq_zero, eq_comm]

/-- A square complex matrix `P` is **positive stable** if every eigenvalue in `spectrum ℂ P` has
strictly positive real part. -/
def IsPositiveStable (P : Matrix n n ℂ) : Prop :=
  ∀ z ∈ spectrum ℂ P, 0 < z.re

/-- Unfolding lemma for `IsPositiveStable`. -/
theorem isPositiveStable_def (P : Matrix n n ℂ) :
    IsPositiveStable P = ∀ z ∈ spectrum ℂ P, 0 < z.re := by rw [IsPositiveStable]

/-- Minimum real part of eigenvalues of `P` (equal to `-a(-P)` where `a` is the spectral
abscissa). -/
def spectralMinRe (P : Matrix n n ℂ) : ℝ :=
  -Matrix.spectralAbscissa (-P)

/-- Unfolding lemma for `spectralMinRe`. -/
theorem spectralMinRe_def (P : Matrix n n ℂ) :
    spectralMinRe P = -Matrix.spectralAbscissa (-P) := by rw [spectralMinRe]

/-- For any `z ∈ spectrum ℂ P`, `-z ∈ spectrum ℂ (-P)`. -/
theorem neg_mem_spectrum_neg_iff (P : Matrix n n ℂ) (z : ℂ) :
    -z ∈ spectrum ℂ (-P) ↔ z ∈ spectrum ℂ P := by
  have h1 : algebraMap ℂ (Matrix n n ℂ) (-z) - (-P) = -(algebraMap ℂ (Matrix n n ℂ) z - P) := by
    rw [map_neg]; abel
  rw [spectrum.mem_iff, spectrum.mem_iff, h1, IsUnit.neg_iff]

/-- Every eigenvalue `z ∈ spectrum ℂ P` satisfies `spectralMinRe P ≤ z.re`. -/
theorem spectralMinRe_le_re {P : Matrix n n ℂ} {z : ℂ} (hz : z ∈ spectrum ℂ P) :
    spectralMinRe P ≤ z.re := by
  rw [spectralMinRe_def, neg_le]
  have hz' : -z ∈ spectrum ℂ (-P).toComplex := by
    rw [Matrix.toComplex_complex]
    exact (neg_mem_spectrum_neg_iff P z).mpr hz
  have hneg : (-z).re ≤ Matrix.spectralAbscissa (-P) :=
    Matrix.re_le_spectralAbscissa hz'
  simpa only [Complex.neg_re] using hneg

/-- For a nonempty index type, `IsPositiveStable P ↔ 0 < spectralMinRe P`. -/
theorem isPositiveStable_iff_spectralMinRe_pos [Nonempty n] (P : Matrix n n ℂ) :
    IsPositiveStable P ↔ 0 < spectralMinRe P := by
  rw [isPositiveStable_def]
  constructor
  · intro h
    obtain ⟨w, hw, hre⟩ := Matrix.exists_mem_spectrum_re_eq_spectralAbscissa (-P)
    rw [Matrix.toComplex_complex] at hw
    have hwP : -w ∈ spectrum ℂ P := (neg_mem_spectrum_neg_iff P (-w)).mp (by simpa using hw)
    have hpos := h (-w) hwP
    rw [Complex.neg_re, hre] at hpos
    simpa only [spectralMinRe_def] using hpos
  · intro h z hz
    exact lt_of_lt_of_le h (spectralMinRe_le_re hz)

/-- Adding a real scalar multiple of the identity shifts `spectralMinRe`. -/
theorem spectralMinRe_add_ofReal_smul_one [Nonempty n] (P : Matrix n n ℂ) (r : ℝ) :
    spectralMinRe (P + (r : ℂ) • (1 : Matrix n n ℂ)) = spectralMinRe P + r := by
  rw [spectralMinRe_def, spectralMinRe_def]
  have hneg : -(P + (r : ℂ) • (1 : Matrix n n ℂ)) =
      -P + ((-r : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
    ext i j; simp; ring
  have hshift := Matrix.spectralAbscissa_add_ofReal_smul_one (-P) (-r)
  rw [hneg]
  erw [hshift]
  ring

/-- `P + c • 1` is invertible iff `-c ∉ spectrum ℂ P`. -/
theorem isUnit_add_smul_one_iff (P : Matrix n n ℂ) (c : ℂ) :
    IsUnit (P + c • (1 : Matrix n n ℂ)) ↔ -c ∉ spectrum ℂ P := by
  have heq : algebraMap ℂ (Matrix n n ℂ) (-c) - P = -(P + c • (1 : Matrix n n ℂ)) := by
    rw [Algebra.algebraMap_eq_smul_one, neg_smul]; abel
  rw [spectrum.mem_iff, heq, IsUnit.neg_iff, not_not]

/-- Every positive stable matrix `P` has `P + c • 1` invertible whenever `0 ≤ c.re`. -/
theorem isUnit_add_smul_one_of_isPositiveStable {P : Matrix n n ℂ}
    (hP : IsPositiveStable P) {c : ℂ} (hc : 0 ≤ c.re) :
    IsUnit (P + c • (1 : Matrix n n ℂ)) := by
  rw [isUnit_add_smul_one_iff]
  intro hmem
  have hpos := hP (-c) hmem
  rw [Complex.neg_re] at hpos
  linarith

/-- In particular, `IsPositiveStable P` implies `IsUnit (P + m • 1)` for every `m : ℕ`. -/
theorem isUnit_add_nat_smul_one_of_isPositiveStable {P : Matrix n n ℂ}
    (hP : IsPositiveStable P) (m : ℕ) :
    IsUnit (P + (m : ℂ) • (1 : Matrix n n ℂ)) :=
  isUnit_add_smul_one_of_isPositiveStable hP (by simp)

/-- In particular, `IsPositiveStable P` implies `P` itself is invertible. -/
theorem isUnit_of_isPositiveStable {P : Matrix n n ℂ} (hP : IsPositiveStable P) : IsUnit P := by
  simpa using isUnit_add_nat_smul_one_of_isPositiveStable hP 0

/-- `IsPositiveStable P` implies `IsPositiveStable (P + c • 1)` whenever `0 ≤ c.re`. -/
theorem isPositiveStable_add_smul_one {P : Matrix n n ℂ} (hP : IsPositiveStable P)
    {c : ℂ} (hc : 0 ≤ c.re) : IsPositiveStable (P + c • (1 : Matrix n n ℂ)) := by
  intro z hz
  have hsub : z - c ∈ spectrum ℂ P := by
    have heq : algebraMap ℂ (Matrix n n ℂ) (z - c) - P =
        algebraMap ℂ (Matrix n n ℂ) z - (P + c • (1 : Matrix n n ℂ)) := by
      simp only [Algebra.algebraMap_eq_smul_one, sub_smul]; abel
    rwa [spectrum.mem_iff, heq, ← spectrum.mem_iff]
  have hpos := hP (z - c) hsub
  rw [Complex.sub_re] at hpos
  linarith

/-- Positive real scaling preserves `IsPositiveStable`. -/
theorem isPositiveStable_smul_ofReal {P : Matrix n n ℂ} (hP : IsPositiveStable P)
    {r : ℝ} (hr : 0 < r) : IsPositiveStable ((r : ℂ) • P) := by
  intro z hz
  have hz' : ((r⁻¹ : ℝ) : ℂ) * z ∈ spectrum ℂ P := by
    have hmul : algebraMap ℂ (Matrix n n ℂ) (((r⁻¹ : ℝ) : ℂ) * z) - P =
        ((r⁻¹ : ℝ) : ℂ) • (algebraMap ℂ (Matrix n n ℂ) z - (r : ℂ) • P) := by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_sub, smul_smul,
        smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hr.ne', Complex.ofReal_one, one_smul]
    rw [spectrum.mem_iff, hmul]
    rw [spectrum.mem_iff] at hz
    intro hunit
    apply hz
    let u : ℂˣ := Units.mk0 (r : ℂ) (Complex.ofReal_ne_zero.mpr hr.ne')
    have hunit2 : IsUnit (algebraMap ℂ (Matrix n n ℂ) (u : ℂ) *
        (((r⁻¹ : ℝ) : ℂ) • (algebraMap ℂ (Matrix n n ℂ) z - (r : ℂ) • P))) :=
      (u.isUnit.map (algebraMap ℂ (Matrix n n ℂ))).mul hunit
    have heq : algebraMap ℂ (Matrix n n ℂ) (u : ℂ) *
        (((r⁻¹ : ℝ) : ℂ) • (algebraMap ℂ (Matrix n n ℂ) z - (r : ℂ) • P)) =
        algebraMap ℂ (Matrix n n ℂ) z - (r : ℂ) • P := by
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_smul,
        show (u : ℂ) * ((r⁻¹ : ℝ) : ℂ) = 1 from by
          change (r : ℂ) * ((r⁻¹ : ℝ) : ℂ) = 1
          rw [← Complex.ofReal_mul, mul_inv_cancel₀ hr.ne', Complex.ofReal_one], one_smul]
    rwa [heq] at hunit2
  have hpos := hP (((r⁻¹ : ℝ) : ℂ) * z) hz'
  rw [Complex.re_ofReal_mul] at hpos
  exact (mul_pos_iff_of_pos_left (inv_pos.mpr hr)).mp hpos

/-- For positive real `r > 0`, `(r : ℂ) • 1` is positive stable. -/
theorem isPositiveStable_ofReal_smul_one {r : ℝ} (hr : 0 < r) :
    IsPositiveStable ((r : ℂ) • (1 : Matrix n n ℂ)) := by
  intro z hz
  have hdiag : ((r : ℂ) • (1 : Matrix n n ℂ)) = Matrix.diagonal (fun _ : n ↦ (r : ℂ)) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hdiag, spectrum_diagonal_eq_range] at hz
  obtain ⟨_, rfl⟩ := hz
  simpa using hr

@[simp]
theorem isPositiveStable_one : IsPositiveStable (1 : Matrix n n ℂ) := by
  simpa using isPositiveStable_ofReal_smul_one (n := n) zero_lt_one

/-- Similarity preserves `IsPositiveStable`. -/
theorem isPositiveStable_conj {P S : Matrix n n ℂ} (hS : IsUnit S.det)
    (hP : IsPositiveStable P) : IsPositiveStable (S * P * S⁻¹) := by
  intro z hz
  refine hP z ?_
  have hSu : IsUnit S := (Matrix.isUnit_iff_isUnit_det S).mpr hS
  let u := hSu.unit
  have heq :
      S * P * S⁻¹ = (u : Matrix n n ℂ) * P * ((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) := by
    congr 1
    exact (Matrix.coe_units_inv u).symm
  have hspec : spectrum ℂ (S * P * S⁻¹) = spectrum ℂ P := by
    rw [heq]
    ext w
    have hmul : algebraMap ℂ (Matrix n n ℂ) w -
        (u : Matrix n n ℂ) * P * ((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) =
        (u : Matrix n n ℂ) * (algebraMap ℂ (Matrix n n ℂ) w - P) *
          ((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) := by
      simp [Algebra.algebraMap_eq_smul_one, mul_sub, sub_mul, mul_assoc]
    rw [spectrum.mem_iff, spectrum.mem_iff, hmul]
    simp [IsUnit.mul_iff, Units.isUnit]
  rwa [hspec] at hz

/-- Any `1 × 1` complex matrix `Matrix.of ![![c]]` with `0 < c.re` is positive stable. -/
theorem isPositiveStable_fin_one {c : ℂ} (hc : 0 < c.re) :
    IsPositiveStable (Matrix.of ![![c]] : Matrix (Fin 1) (Fin 1) ℂ) := by
  intro z hz
  have hdiag : (Matrix.of ![![c]] : Matrix (Fin 1) (Fin 1) ℂ) = Matrix.diagonal (fun _ ↦ c) := by
    ext i j; fin_cases i; fin_cases j; simp
  rw [hdiag, spectrum_diagonal_eq_range] at hz
  obtain ⟨_, rfl⟩ := hz
  exact hc

end SpectralBounds

section MatrixPowersAndGamma

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Matrix power `c ^ P` defined via the matrix exponential `NormedSpace.exp (Complex.log c • P)`
for `c : ℂ` and `P : Matrix n n ℂ` (matching `\exp(P \ln c)` in `main.tex:125`). -/
def matrixPow (c : ℂ) (P : Matrix n n ℂ) : Matrix n n ℂ :=
  NormedSpace.exp (Complex.log c • P)

/-- Unfolding lemma for `matrixPow`. -/
theorem matrixPow_def (c : ℂ) (P : Matrix n n ℂ) :
    matrixPow c P = NormedSpace.exp (Complex.log c • P) := by rw [matrixPow]

@[simp]
theorem matrixPow_one_base (P : Matrix n n ℂ) : matrixPow 1 P = 1 := by
  simp [matrixPow]

@[simp]
theorem matrixPow_zero_exp (c : ℂ) : matrixPow c (0 : Matrix n n ℂ) = 1 := by
  simp [matrixPow]

/-- Exponential addition law `c ^ (P + Q) = c ^ P * c ^ Q` for commuting matrices. -/
theorem matrixPow_add_of_commute (c : ℂ) {P Q : Matrix n n ℂ} (hPQ : Commute P Q) :
    matrixPow c (P + Q) = matrixPow c P * matrixPow c Q := by
  rw [matrixPow_def, matrixPow_def, matrixPow_def, smul_add]
  exact Matrix.exp_add_of_commute _ _ ((hPQ.smul_left _).smul_right _)

/-- Negative matrix exponent `(c ^ P)⁻¹ = c ^ (-P)` and `c ^ (-P) * c ^ P = 1`. -/
theorem matrixPow_neg (c : ℂ) (P : Matrix n n ℂ) :
    matrixPow c (-P) = (matrixPow c P)⁻¹ := by
  rw [matrixPow_def, matrixPow_def, smul_neg]
  exact Matrix.exp_neg _

/-- Any matrix commuting with `P` commutes with `matrixPow c P`. -/
theorem matrixPow_comm {c : ℂ} {A P : Matrix n n ℂ} (hAP : Commute A P) :
    Commute A (matrixPow c P) := by
  have h1 : Commute A (Complex.log c • P) := hAP.smul_right _
  have hpow : ∀ k : ℕ, A * (Complex.log c • P) ^ k = (Complex.log c • P) ^ k * A :=
    fun k ↦ (h1.pow_right k).eq
  have hsum : HasSum (fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹) • (Complex.log c • P) ^ k)
      (matrixPow c P) := by
    rw [matrixPow_def]
    simpa [smul_eq_mul] using NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (Complex.log c • P)
  have hL : HasSum (fun k : ℕ ↦ A * (((k.factorial : ℂ)⁻¹) • (Complex.log c • P) ^ k))
      (A * matrixPow c P) := by
    simpa [Function.comp_def] using
      hsum.map (AddMonoidHom.mulLeft A) (continuous_const.mul continuous_id)
  have hR : HasSum (fun k : ℕ ↦ (((k.factorial : ℂ)⁻¹) • (Complex.log c • P) ^ k) * A)
      (matrixPow c P * A) := by
    simpa [Function.comp_def] using
      hsum.map (AddMonoidHom.mulRight A) (continuous_id.mul continuous_const)
  refine hL.unique (hR.congr_fun fun k ↦ ?_)
  rw [mul_smul_comm, smul_mul_assoc, hpow k]

/-- If `P` and `Q` commute, then `matrixPow c₁ P` and `matrixPow c₂ Q` commute. -/
theorem matrixPow_comm_matrixPow {c₁ c₂ : ℂ} {P Q : Matrix n n ℂ} (hPQ : Commute P Q) :
    Commute (matrixPow c₁ P) (matrixPow c₂ Q) :=
  matrixPow_comm (matrixPow_comm hPQ.symm).symm

/-- Multiplication in positive real base `(x * y) ^ P = x ^ P * y ^ P`. -/
theorem matrixPow_ofReal_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (P : Matrix n n ℂ) :
    matrixPow ((x * y : ℝ) : ℂ) P = matrixPow (x : ℂ) P * matrixPow (y : ℂ) P := by
  rw [matrixPow_def, matrixPow_def, matrixPow_def]
  have hlog : Complex.log ((x * y : ℝ) : ℂ) = Complex.log (x : ℂ) + Complex.log (y : ℂ) := by
    rw [← Complex.ofReal_log (mul_pos hx hy).le, ← Complex.ofReal_log hx.le,
      ← Complex.ofReal_log hy.le, Real.log_mul hx.ne' hy.ne', Complex.ofReal_add]
  rw [hlog, add_smul]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl P).smul_left _).smul_right _)

/-- Power in positive real base `(x ^ q) ^ P = x ^ (q • P)` for `x > 0` and `q : ℕ`. -/
theorem matrixPow_ofReal_pow {x : ℝ} (hx : 0 < x) (q : ℕ) (P : Matrix n n ℂ) :
    matrixPow ((x ^ q : ℝ) : ℂ) P = matrixPow (x : ℂ) ((q : ℂ) • P) := by
  rw [matrixPow_def, matrixPow_def]
  have hlog : Complex.log ((x ^ q : ℝ) : ℂ) = (q : ℂ) * Complex.log (x : ℂ) := by
    rw [← Complex.ofReal_log (pow_pos hx q).le, ← Complex.ofReal_log hx.le, Real.log_pow,
      Complex.ofReal_mul, Complex.ofReal_natCast]
  rw [hlog, mul_comm (q : ℂ), smul_smul]

/-- `matrixPow` on a scalar matrix `a • 1` for `c ≠ 0` is `c ^ a • 1`. -/
theorem matrixPow_smul_one {c : ℂ} (hc : c ≠ 0) (a : ℂ) :
    matrixPow c (a • (1 : Matrix n n ℂ)) = (c ^ a) • (1 : Matrix n n ℂ) := by
  rw [matrixPow_def, smul_smul, Complex.cpow_def_of_ne_zero hc]
  have h := (NormedSpace.algebraMap_exp_comm (𝕂 := ℂ) (𝔸 := Matrix n n ℂ)
    (Complex.log c * a)).symm
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one] at h
  simpa [Complex.exp_eq_exp_ℂ] using h

/-- `matrixPow` on `k • 1` (`k : ℕ`) equals `c ^ k • 1` for `c ≠ 0`. -/
theorem matrixPow_nat_smul_one {c : ℂ} (hc : c ≠ 0) (k : ℕ) :
    matrixPow c ((k : ℂ) • (1 : Matrix n n ℂ)) = (c ^ k) • (1 : Matrix n n ℂ) := by
  rw [matrixPow_smul_one hc, Complex.cpow_natCast]

/-- `matrixPow` agrees with `Matrix.analyticCalc (fun z ↦ c ^ z) P` when `c ≠ 0`. -/
theorem matrixPow_eq_analyticCalc {c : ℂ} (hc : c ≠ 0) (P : Matrix n n ℂ) :
    matrixPow c P = Matrix.analyticCalc (fun z : ℂ ↦ c ^ z) P := by
  have hcongr : Matrix.analyticCalc (fun z : ℂ ↦ c ^ z) P =
      Matrix.analyticCalc (fun z : ℂ ↦ Complex.exp (Complex.log c * z)) P := by
    refine (Matrix.analyticCalc_congr isOpen_univ (Set.subset_univ _) ?_ fun z _ ↦ ?_).symm
    · exact (Complex.differentiable_exp.comp
        ((differentiable_id (𝕜 := ℂ)).const_mul (Complex.log c))).differentiableOn
    · exact (Complex.cpow_def_of_ne_zero hc z).symm
  rw [hcongr, matrixPow_def]
  have hR : spectrum ℂ P ⊆ Metric.ball (0 : ℂ) (‖Matrix.toEuclideanCLM (𝕜 := ℂ) P‖ + 1) := by
    intro z hz
    have hz' : z ∈ spectrum ℂ (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) P) := by
      change z ∈ spectrum ℂ ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).toAlgEquiv P)
      rwa [AlgEquiv.spectrum_eq]
    have hle := (_root_.spectrum.norm_le_norm_mul_of_mem hz').trans
      (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le)
    simpa [Metric.mem_ball, dist_zero_right] using hle.trans_lt (lt_add_one _)
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) (‖Matrix.toEuclideanCLM (𝕜 := ℂ) P‖ + 1),
      HasSum (fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹ * Complex.log c ^ k) * z ^ k)
        (Complex.exp (Complex.log c * z)) := by
    intro z _
    have hs := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (Complex.log c * z)
    rw [← Complex.exp_eq_exp_ℂ] at hs
    refine hs.congr_fun fun k ↦ ?_
    rw [smul_eq_mul, mul_pow]
    ring
  have hcalc := Matrix.analyticCalc_hasSum_pow hR hsum
  have hexp : HasSum (fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹ * Complex.log c ^ k) • P ^ k)
      (NormedSpace.exp (Complex.log c • P)) := by
    have hs := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (Complex.log c • P)
    refine hs.congr_fun fun k ↦ ?_
    rw [smul_pow, smul_smul]
  exact hexp.unique hcalc

/-- Matrix Pochhammer symbol `(P)_m = P (P + I) \cdots (P + (m - 1)I)` (`main.tex:110`),
defined via `Polynomial.aeval P (ascPochhammer ℂ m)`. -/
def matrixPochhammer (P : Matrix n n ℂ) (m : ℕ) : Matrix n n ℂ :=
  Polynomial.aeval P (ascPochhammer ℂ m)

/-- Unfolding lemma for `matrixPochhammer`. -/
theorem matrixPochhammer_def (P : Matrix n n ℂ) (m : ℕ) :
    matrixPochhammer P m = Polynomial.aeval P (ascPochhammer ℂ m) := by
  rw [matrixPochhammer]

@[simp]
theorem matrixPochhammer_zero (P : Matrix n n ℂ) : matrixPochhammer P 0 = 1 := by
  simp [matrixPochhammer]

@[simp]
theorem matrixPochhammer_one (P : Matrix n n ℂ) : matrixPochhammer P 1 = P := by
  simp [matrixPochhammer]

/-- Recurrence `(P)_{m+1} = (P)_m * (P + m • 1)`. -/
theorem matrixPochhammer_succ (P : Matrix n n ℂ) (m : ℕ) :
    matrixPochhammer P (m + 1) = matrixPochhammer P m * (P + (m : ℂ) • (1 : Matrix n n ℂ)) := by
  rw [matrixPochhammer_def, ascPochhammer_succ_right, map_mul, map_add, Polynomial.aeval_X,
    ← Polynomial.C_eq_natCast, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
  rfl

/-- Addition formula `(P)_{m + k} = (P)_m * (P + m • 1)_k`. -/
theorem matrixPochhammer_add (P : Matrix n n ℂ) (m k : ℕ) :
    matrixPochhammer P (m + k) =
      matrixPochhammer P m * matrixPochhammer (P + (m : ℂ) • (1 : Matrix n n ℂ)) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, matrixPochhammer_succ, ih, matrixPochhammer_succ, mul_assoc]
    congr 2
    rw [add_assoc, ← add_smul, Nat.cast_add]

/-- List-product representation `(P)_m = ((List.range m).map (fun i ↦ P + i • 1)).prod`. -/
theorem matrixPochhammer_eq_listProd (P : Matrix n n ℂ) (m : ℕ) :
    matrixPochhammer P m = ((List.range m).map fun i ↦ P + (i : ℂ) • (1 : Matrix n n ℂ)).prod := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [matrixPochhammer_succ, ih, List.range_succ]
    simp

/-- `matrixPochhammer` on a scalar matrix `a • 1`. -/
@[simp]
theorem matrixPochhammer_smul_one (a : ℂ) (m : ℕ) :
    matrixPochhammer (a • (1 : Matrix n n ℂ)) m =
      ((ascPochhammer ℂ m).eval a) • (1 : Matrix n n ℂ) := by
  rw [matrixPochhammer_def, ← Algebra.algebraMap_eq_smul_one, Polynomial.aeval_algebraMap_apply,
    Algebra.algebraMap_eq_smul_one]
  rfl

/-- When `k < m`, `matrixPochhammer (-(k : ℂ) • 1) m = 0`. -/
theorem matrixPochhammer_neg_nat_eq_zero {k m : ℕ} (hkm : k < m) :
    matrixPochhammer (-(k : ℂ) • (1 : Matrix n n ℂ)) m = 0 := by
  rw [matrixPochhammer_smul_one, ascPochhammer_eval_neg_natCast_of_lt hkm, zero_smul]

/-- Any matrix commuting with `P` commutes with `matrixPochhammer P m`. -/
theorem matrixPochhammer_comm {A P : Matrix n n ℂ} (hAP : Commute A P) (m : ℕ) :
    Commute A (matrixPochhammer P m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [matrixPochhammer_succ]
    exact ih.mul_right (hAP.add_right ((Commute.one_right A).smul_right _))

/-- `matrixPochhammer P m` is invertible whenever `P + i • 1` is invertible for all `i : ℕ`. -/
theorem isUnit_matrixPochhammer {P : Matrix n n ℂ}
    (hP : ∀ i : ℕ, IsUnit (P + (i : ℂ) • (1 : Matrix n n ℂ))) (m : ℕ) :
    IsUnit (matrixPochhammer P m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [matrixPochhammer_succ]
    exact ih.mul (hP m)

/-- Positive stability of `P` implies `matrixPochhammer P m` is invertible for all `m : ℕ`. -/
theorem isUnit_matrixPochhammer_of_isPositiveStable {P : Matrix n n ℂ}
    (hP : IsPositiveStable P) (m : ℕ) : IsUnit (matrixPochhammer P m) :=
  isUnit_matrixPochhammer (isUnit_add_nat_smul_one_of_isPositiveStable hP) m

/-- Generalized matrix binomial coefficient `binom(P, m) = (1/m!) * P(P-I)...(P-(m-1)I)`
matching `{-P \choose m}` and `{R-Q-I \choose m}` in `main.tex`. -/
def matrixChoose (P : Matrix n n ℂ) (m : ℕ) : Matrix n n ℂ :=
  ((m.factorial : ℂ)⁻¹) • Polynomial.aeval P (descPochhammer ℂ m)

/-- Unfolding lemma for `matrixChoose`. -/
theorem matrixChoose_def (P : Matrix n n ℂ) (m : ℕ) :
    matrixChoose P m = ((m.factorial : ℂ)⁻¹) • Polynomial.aeval P (descPochhammer ℂ m) := by
  rw [matrixChoose]

@[simp]
theorem matrixChoose_zero (P : Matrix n n ℂ) : matrixChoose P 0 = 1 := by
  simp [matrixChoose_def]

/-- Relation `binom(-P, m) = ((-1)^m / m!) • (P)_m` (`main.tex:189-191`). -/
theorem matrixChoose_neg (P : Matrix n n ℂ) (m : ℕ) :
    matrixChoose (-P) m = ((-1 : ℂ) ^ m / (m.factorial : ℂ)) • matrixPochhammer P m := by
  rw [matrixChoose_def, matrixPochhammer_def]
  have hpoly :
      (descPochhammer ℂ m).comp (-X) = Polynomial.C ((-1 : ℂ) ^ m) * ascPochhammer ℂ m := by
    apply Polynomial.funext
    intro z
    simp only [Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X,
      Polynomial.eval_mul, Polynomial.eval_C]
    have h := ascPochhammer_eval_neg_eq_descPochhammer ℂ (-z) m
    rw [neg_neg] at h
    rw [h, ← mul_assoc, ← mul_pow]
    norm_num
  have haeval : Polynomial.aeval (-P) (descPochhammer ℂ m) =
      ((-1 : ℂ) ^ m) • Polynomial.aeval P (ascPochhammer ℂ m) := by
    have hcomp : Polynomial.aeval (-P) (descPochhammer ℂ m) =
        Polynomial.aeval P ((descPochhammer ℂ m).comp (-X)) := by
      rw [Polynomial.aeval_comp, map_neg, Polynomial.aeval_X]
    rw [hcomp, hpoly, map_mul, Polynomial.aeval_C, Algebra.smul_def]
  rw [haeval, smul_smul, div_eq_inv_mul]

/-- `matrixChoose` on a scalar matrix `a • 1`. -/
theorem matrixChoose_smul_one (a : ℂ) (m : ℕ) :
    matrixChoose (a • (1 : Matrix n n ℂ)) m =
      (((descPochhammer ℂ m).eval a) / (m.factorial : ℂ)) • (1 : Matrix n n ℂ) := by
  rw [matrixChoose_def, ← Algebra.algebraMap_eq_smul_one, Polynomial.aeval_algebraMap_apply,
    Algebra.algebraMap_eq_smul_one, smul_smul, div_eq_inv_mul]
  rfl

/-- `matrixChoose` on a natural scalar matrix `(k : ℂ) • 1`. -/
@[simp]
theorem matrixChoose_nat_smul_one (k m : ℕ) :
    matrixChoose ((k : ℂ) • (1 : Matrix n n ℂ)) m = (k.choose m : ℂ) • (1 : Matrix n n ℂ) := by
  rw [matrixChoose_smul_one, ← Nat.cast_choose_eq_descPochhammer_div ℂ k m]

/-- Any matrix commuting with `P` commutes with `matrixChoose P m`. -/
theorem matrixChoose_comm {A P : Matrix n n ℂ} (hAP : Commute A P) (m : ℕ) :
    Commute A (matrixChoose P m) := by
  rw [matrixChoose_def]
  refine Commute.smul_right ?_ _
  induction m with
  | zero => simp
  | succ m ih =>
    rw [descPochhammer_succ_right, map_mul, map_sub, Polynomial.aeval_X]
    have hlin : Commute A (P - Polynomial.aeval P (m : ℂ[X])) := by
      rw [← Polynomial.C_eq_natCast, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
      exact hAP.sub_right ((Commute.one_right A).smul_right _)
    exact ih.mul_right hlin

/-- Reciprocal Gamma matrix function `\Gamma^{-1}(P)` (`main.tex:104`), entire in `P` via
`Matrix.analyticCalc (fun z ↦ (Complex.Gamma z)⁻¹) P`. -/
def matrixRecipGamma (P : Matrix n n ℂ) : Matrix n n ℂ :=
  Matrix.analyticCalc (fun z : ℂ ↦ (Complex.Gamma z)⁻¹) P

/-- Unfolding lemma for `matrixRecipGamma`. -/
theorem matrixRecipGamma_def (P : Matrix n n ℂ) :
    matrixRecipGamma P = Matrix.analyticCalc (fun z : ℂ ↦ (Complex.Gamma z)⁻¹) P := by
  rw [matrixRecipGamma]

/-- Gamma matrix function `\Gamma(P)` via `Matrix.analyticCalc Complex.Gamma P`. When `P + m • 1`
is invertible for all `m : ℕ`, this agrees with `(matrixRecipGamma P)⁻¹`, and when `P` is
positive stable, with `\int_0^\infty e^{-t} t^{P-I} dt`. -/
def matrixGamma (P : Matrix n n ℂ) : Matrix n n ℂ :=
  Matrix.analyticCalc Complex.Gamma P

/-- Unfolding lemma for `matrixGamma`. -/
theorem matrixGamma_def (P : Matrix n n ℂ) :
    matrixGamma P = Matrix.analyticCalc Complex.Gamma P := by rw [matrixGamma]

/-- Any matrix commuting with `P` commutes with `matrixRecipGamma P`. -/
theorem matrixRecipGamma_comm {A P : Matrix n n ℂ} (hAP : Commute A P) :
    Commute A (matrixRecipGamma P) := by
  rw [matrixRecipGamma_def, Matrix.analyticCalc_def]
  exact Matrix.holoCalc_comm (isOpen_analyticAt ℂ _)
    (fun z _ ↦ Complex.differentiable_one_div_Gamma.analyticAt z)
    (fun z _ ↦ (Complex.differentiable_one_div_Gamma z).differentiableWithinAt) hAP.eq

/-- Complex `Gamma` is analytic at every `z` outside `-ℕ`. -/
theorem analyticAt_complexGamma_of_ne_neg_nat {z : ℂ} (hz : ∀ m : ℕ, z ≠ -(m : ℂ)) :
    AnalyticAt ℂ Complex.Gamma z := by
  obtain ⟨N, hN⟩ := exists_nat_gt ‖z‖
  let U : Set ℂ := Metric.ball (0 : ℂ) N ∩ ⋂ m : Fin N, ({-((m : ℕ) : ℂ)}ᶜ : Set ℂ)
  have hU_open : IsOpen U :=
    Metric.isOpen_ball.inter (isOpen_iInter_of_finite fun _ ↦ isClosed_singleton.isOpen_compl)
  have hzU : z ∈ U := ⟨by simpa [Metric.mem_ball, dist_zero_right] using hN,
    Set.mem_iInter.mpr fun m ↦ hz m⟩
  have hdiff : DifferentiableOn ℂ Complex.Gamma U := fun w hw ↦ by
    refine (Complex.differentiableAt_Gamma w fun m heq ↦ ?_).differentiableWithinAt
    by_cases hm : m < N
    · exact Set.mem_iInter.mp hw.2 ⟨m, hm⟩ heq
    · have hwball : ‖w‖ < N := by simpa [Metric.mem_ball, dist_zero_right] using hw.1
      have hge : (N : ℝ) ≤ ‖w‖ := by
        rw [heq, norm_neg, Complex.norm_natCast]
        exact Nat.cast_le.mpr (le_of_not_gt hm)
      linarith
  exact hdiff.analyticAt (hU_open.mem_nhds hzU)

/-- Any matrix commuting with `P` commutes with `matrixGamma P` whenever `P + m • 1` is
invertible for all `m : ℕ`. -/
theorem matrixGamma_comm {A P : Matrix n n ℂ} (hAP : Commute A P)
    (hP : ∀ m : ℕ, IsUnit (P + (m : ℂ) • (1 : Matrix n n ℂ))) :
    Commute A (matrixGamma P) := by
  have hana : ∀ z ∈ spectrum ℂ P, AnalyticAt ℂ Complex.Gamma z := fun z hz ↦
    analyticAt_complexGamma_of_ne_neg_nat fun m heq ↦
      (isUnit_add_smul_one_iff P (m : ℂ)).mp (hP m) (heq ▸ hz)
  rw [matrixGamma_def, Matrix.analyticCalc_eq_holoCalc (isOpen_analyticAt ℂ _) hana
    fun _ hz ↦ hz.differentiableAt.differentiableWithinAt]
  exact Matrix.holoCalc_comm (isOpen_analyticAt ℂ _) hana
    (fun _ hz ↦ hz.differentiableAt.differentiableWithinAt) hAP.eq

/-- Beta matrix function `B(P, Q) = \int_0^1 t^{P-I} (1-t)^{Q-I} dt` (`main.tex:129`). -/
def matrixBeta (P Q : Matrix n n ℂ) : Matrix n n ℂ :=
  ∫ t in Set.Ioo (0 : ℝ) 1, matrixPow (t : ℂ) (P - 1) * matrixPow ((1 - t : ℝ) : ℂ) (Q - 1)

/-- Unfolding lemma for `matrixBeta`. -/
theorem matrixBeta_def (P Q : Matrix n n ℂ) :
    matrixBeta P Q =
      ∫ t in Set.Ioo (0 : ℝ) 1,
        matrixPow (t : ℂ) (P - 1) * matrixPow ((1 - t : ℝ) : ℂ) (Q - 1) := by
  rw [matrixBeta]

end MatrixPowersAndGamma

section HypergeometricDefinitions

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The `m`-th term of the generalized hypergeometric matrix series `${}_pF_q(ps; qs; z)`. -/
def genHypergeomTerm (ps qs : List (Matrix n n ℂ)) (z : ℂ) (m : ℕ) : Matrix n n ℂ :=
  ((m.factorial : ℂ)⁻¹ * z ^ m) •
    ((ps.map (matrixPochhammer · m)).prod * (qs.map (fun Q ↦ (matrixPochhammer Q m)⁻¹)).prod)

/-- Unfolding lemma for `genHypergeomTerm`. -/
theorem genHypergeomTerm_def (ps qs : List (Matrix n n ℂ)) (z : ℂ) (m : ℕ) :
    genHypergeomTerm ps qs z m =
      ((m.factorial : ℂ)⁻¹ * z ^ m) •
        ((ps.map (matrixPochhammer · m)).prod * (qs.map (fun Q ↦ (matrixPochhammer Q m)⁻¹)).prod) :=
  by rw [genHypergeomTerm]

/-- Generalized hypergeometric matrix function `${}_pF_q(ps; qs; z)` (`main.tex:140`). -/
def genHypergeomMatrix (ps qs : List (Matrix n n ℂ)) (z : ℂ) : Matrix n n ℂ :=
  ∑' m : ℕ, genHypergeomTerm ps qs z m

/-- Unfolding lemma for `genHypergeomMatrix`. -/
theorem genHypergeomMatrix_def (ps qs : List (Matrix n n ℂ)) (z : ℂ) :
    genHypergeomMatrix ps qs z = ∑' m : ℕ, genHypergeomTerm ps qs z m := by
  rw [genHypergeomMatrix]

@[simp]
theorem genHypergeomTerm_zero (ps qs : List (Matrix n n ℂ)) (z : ℂ) :
    genHypergeomTerm ps qs z 0 = 1 := by
  simp [genHypergeomTerm_def]

@[simp]
theorem genHypergeomMatrix_zero_arg (ps qs : List (Matrix n n ℂ)) :
    genHypergeomMatrix ps qs 0 = 1 := by
  rw [genHypergeomMatrix_def]
  have hsingle : ∀ m : ℕ, genHypergeomTerm ps qs 0 m = if m = 0 then 1 else 0 := by
    intro m
    cases m with
    | zero => simp
    | succ m => simp [genHypergeomTerm_def]
  simp_rw [hsingle]
  exact tsum_ite_eq 0 1

/-- Gauss `${}_2F_1(P_1, P_2; Q_1; z)` matrix function. -/
def hypergeomMatrix2F1 (P₁ P₂ Q₁ : Matrix n n ℂ) (z : ℂ) : Matrix n n ℂ :=
  genHypergeomMatrix [P₁, P₂] [Q₁] z

/-- Unfolding lemma for `hypergeomMatrix2F1`. -/
theorem hypergeomMatrix2F1_def (P₁ P₂ Q₁ : Matrix n n ℂ) (z : ℂ) :
    hypergeomMatrix2F1 P₁ P₂ Q₁ z = genHypergeomMatrix [P₁, P₂] [Q₁] z := by
  rw [hypergeomMatrix2F1]

/-- Clausen `${}_3F_2(P_1, P_2, P_3; Q_1, Q_2; z)` matrix function. -/
def hypergeomMatrix3F2 (P₁ P₂ P₃ Q₁ Q₂ : Matrix n n ℂ) (z : ℂ) : Matrix n n ℂ :=
  genHypergeomMatrix [P₁, P₂, P₃] [Q₁, Q₂] z

/-- Unfolding lemma for `hypergeomMatrix3F2`. -/
theorem hypergeomMatrix3F2_def (P₁ P₂ P₃ Q₁ Q₂ : Matrix n n ℂ) (z : ℂ) :
    hypergeomMatrix3F2 P₁ P₂ P₃ Q₁ Q₂ z = genHypergeomMatrix [P₁, P₂, P₃] [Q₁, Q₂] z := by
  rw [hypergeomMatrix3F2]

end HypergeometricDefinitions

section ParamList

variable {n : Type*} [DecidableEq n]

/-- Parameter list `[A / q, (A + I) / q, ..., (A + (q - 1)I) / q]` used in Theorems 4 and 7. -/
def paramDivList (A : Matrix n n ℂ) (q : ℕ) : List (Matrix n n ℂ) :=
  (List.range q).map fun j ↦ ((q : ℂ)⁻¹) • (A + (j : ℂ) • (1 : Matrix n n ℂ))

/-- Unfolding lemma for `paramDivList`. -/
theorem paramDivList_def (A : Matrix n n ℂ) (q : ℕ) :
    paramDivList A q =
      (List.range q).map fun j ↦ ((q : ℂ)⁻¹) • (A + (j : ℂ) • (1 : Matrix n n ℂ)) := by
  rw [paramDivList]

/-- Specialization of `paramDivList A 2` to `[A / 2, (A + I) / 2]`. -/
theorem paramDivList_two (A : Matrix n n ℂ) :
    paramDivList A 2 = [(2⁻¹ : ℂ) • A, (2⁻¹ : ℂ) • (A + 1)] := by
  simp [paramDivList_def, List.range_succ]

/-- Specialization of `paramDivList A 3` to `[A / 3, (A + I) / 3, (A + 2I) / 3]`. -/
theorem paramDivList_three (A : Matrix n n ℂ) :
    paramDivList A 3 = [(3⁻¹ : ℂ) • A, (3⁻¹ : ℂ) • (A + 1), (3⁻¹ : ℂ) • (A + (2 : ℂ) • 1)] := by
  simp [paramDivList_def, List.range_succ]

end ParamList

end Papers.arxiv_2302_14322
