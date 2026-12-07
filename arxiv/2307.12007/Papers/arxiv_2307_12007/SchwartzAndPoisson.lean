module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subham De, "Meromorphic Continuation Of
   Global Zeta Function For Number Fields", arXiv:2307.12007 (v3),
   https://arxiv.org/abs/2307.12007v3, DOI: https://doi.org/10.51483/IJPAMR.4.1.2024.109-125.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Adeles.AdditiveFundamentalDomain
public import PaperLib.NumberTheory.AdelicTheta.Sec2_2_3
public import PaperLib.NumberTheory.AdelicTheta.Sec2_2_4P2.PolarHyperplanes
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.Quotient
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
public import TauCeti.MeasureTheory.Function.Lp.LocallyCompact
public import TauCeti.MeasureTheory.Function.Lp.Product

import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import TauCeti.MeasureTheory.Function.AEEqOfIntegralContinuous
import TauCeti.NumberTheory.LFunctions.Theta.Inversion

/-!
# Adelic Schwartz–Bruhat Space, Fourier Transform, and Plancherel Isometry

This module formalizes Section 1.6 of Subham De,
*Meromorphic Continuation Of Global Zeta Function For Number Fields* (`arXiv:2307.12007v3`), in Lean
with standard Lean axioms. Section 3 (Poisson summation and Tate's adelic Riemann–Roch theorem) is
formalized in `Papers.arxiv_2307_12007.PoissonAndRiemannRoch` (`PoissonAndRiemannRoch.lean`).

## Main declarations

* `Papers.arxiv_2307_12007.infiniteSelfDualHaar`,
  `Papers.arxiv_2307_12007.globalAdeleHaar`: self-dual additive Haar measures on
  $\mathbb{A}_{K,\infty}$ and $\mathbb{A}_K$.
* `Papers.arxiv_2307_12007.infiniteAddChar`,
  `Papers.arxiv_2307_12007.globalAddChar`,
  `Papers.arxiv_2307_12007.forall_globalAddChar_algebraMap_mul_eq_one_iff`: standard continuous
  unitary additive character $\psi_K$ on $\mathbb{A}_K$, its triviality on $K$, and self-duality
  of $K$ in $\mathbb{A}_K$.
* `Papers.arxiv_2307_12007.adelicFourierIntegral`,
  `Papers.arxiv_2307_12007.adelicFourierIntegral_eq_adelicFourierFun`: global adelic Fourier
  transform $\hat{f}(y) = \int_{\mathbb{A}_K} f(x)\psi_K(xy)\,dx$ and its equivalence with the
  restricted-product transform on $\mathcal{S}(\mathbb{A}_K)$.
* `Papers.arxiv_2307_12007.adelicSchwartzToL2`,
  `Papers.arxiv_2307_12007.denseRange_adelicSchwartzToL2`: canonical $L^2$-embedding of the
  adelic Schwartz–Bruhat space $\mathcal{S}(\mathbb{A}_K)$ and proof of its density in
  $L^2(\mathbb{A}_K)$.
* `Papers.arxiv_2307_12007.adelicFourierEquiv`,
  `Papers.arxiv_2307_12007.adelicFourierPlancherel`,
  `Papers.arxiv_2307_12007.adelicFourierL2Isometry`,
  `Papers.arxiv_2307_12007.adelicFourierL2Isometry_apply_adelicSchwartzToL2`: the global adelic
  Fourier transform as a $\mathbb{C}$-linear automorphism of $\mathcal{S}(\mathbb{A}_K)$, the
  Plancherel inner-product identity on $\mathcal{S}(\mathbb{A}_K)$, and its unique extension to a
  linear isometric equivalence on $L^2(\mathbb{A}_K)$.

## Source correspondence

* Section 1.6 (`arXiv:2307.12007v3`, lines 450–476):
  - Remark 1.6.1: `denseRange_adelicSchwartzToL2`.
  - Definition 1.6.1: `adelicFourierIntegral`, `adelicFourierIntegral_eq_adelicFourierFun`.
  - Remark 1.6.2: `adelicFourierEquiv`, `adelicFourierPlancherel`,
    `adelicFourierL2Isometry`, `adelicFourierL2Isometry_apply_adelicSchwartzToL2`.
-/

public section

noncomputable section

open Complex Filter IsDedekindDomain IsDedekindDomain.FiniteAdeleRing MeasureTheory Module
  NumberField NumberField.AdelicTheta NumberField.InfinitePlace NumberField.mixedEmbedding Set
  TauCeti TauCeti.GlobalNumberFields TauCeti.NumberField.mixedEmbedding Topology
open scoped BigOperators ENNReal FourierTransform InnerProductSpace NNReal NumberField
  NumberField.AdeleRing Pointwise Real SchwartzMap nonZeroDivisors

namespace Papers.arxiv_2307_12007

attribute [local instance] Classical.propDecidable

/-! ### Part 1: Self-Dual Global Haar Measure, Additive Character, and Fourier Integral -/

section GlobalMeasureAndChar

variable (K : Type*) [Field K] [NumberField K]

/-- Borel measurable space on `InfiniteAdeleRing K` (scoped to this paper's namespace). -/
@[nolint defsWithUnderscore]
local instance instMeasurableSpaceInfiniteAdele : MeasurableSpace (InfiniteAdeleRing K) :=
  borel (InfiniteAdeleRing K)

local instance instBorelSpaceInfiniteAdele : BorelSpace (InfiniteAdeleRing K) := ⟨rfl⟩

/-- Borel measurable space on `𝔸ᶠ[K]` (scoped to this paper's namespace). -/
@[nolint defsWithUnderscore]
local instance instMeasurableSpaceFiniteAdele : MeasurableSpace 𝔸ᶠ[K] :=
  borel 𝔸ᶠ[K]

local instance instBorelSpaceFiniteAdele : BorelSpace 𝔸ᶠ[K] := ⟨rfl⟩

/-- Borel measurable space on `𝔸[K]`, matching the product Borel measurable space on
`InfiniteAdeleRing K × 𝔸ᶠ[K]`. -/
@[nolint defsWithUnderscore]
local instance instMeasurableSpaceAdele : MeasurableSpace 𝔸[K] :=
  borel 𝔸[K]

local instance instBorelSpaceAdele : BorelSpace 𝔸[K] := ⟨rfl⟩

private lemma borelSpace_prod_adele : BorelSpace (InfiniteAdeleRing K × 𝔸ᶠ[K]) := by
  have _ : SecondCountableTopology (InfiniteAdeleRing K) :=
    secondCountableTopology_infiniteAdeleRing K
  have _ : SecondCountableTopology 𝔸ᶠ[K] :=
    secondCountableTopology_finiteAdeleRing K
  exact Prod.borelSpace

private lemma secondCountable_adele : SecondCountableTopology 𝔸[K] := by
  have _ : SecondCountableTopology (InfiniteAdeleRing K) :=
    secondCountableTopology_infiniteAdeleRing K
  have _ : SecondCountableTopology 𝔸ᶠ[K] :=
    secondCountableTopology_finiteAdeleRing K
  have _ : SecondCountableTopology (InfiniteAdeleRing K × 𝔸ᶠ[K]) := inferInstance
  exact (adeleProdHomeomorph K).secondCountableTopology

/-- Self-dual additive Haar measure on `InfiniteAdeleRing K`, transported from
`archSelfDualHaar K = 2^{r₂} • volume` on `mixedSpace K`. -/
@[nolint defsWithUnderscore]
def infiniteSelfDualHaar : Measure (InfiniteAdeleRing K) :=
  Measure.map (InfiniteAdeleRing.homeomorphMixedSpace K).symm (archSelfDualHaar K)

theorem infiniteSelfDualHaar_def :
    infiniteSelfDualHaar K =
      Measure.map (InfiniteAdeleRing.homeomorphMixedSpace K).symm (archSelfDualHaar K) := by
  unfold infiniteSelfDualHaar
  rfl

/-- Self-dual global additive Haar measure on `𝔸[K] = InfiniteAdeleRing K × 𝔸ᶠ[K]`, defined as the
product of `infiniteSelfDualHaar K` and `finiteAdelicHaar K`. -/
@[nolint defsWithUnderscore]
def globalAdeleHaar : Measure 𝔸[K] :=
  Measure.map (adeleProdHomeomorph K).symm
    ((infiniteSelfDualHaar K).prod (finiteAdelicHaar K))

theorem globalAdeleHaar_def :
    globalAdeleHaar K =
      Measure.map (adeleProdHomeomorph K).symm
        ((infiniteSelfDualHaar K).prod (finiteAdelicHaar K)) := by
  unfold globalAdeleHaar
  rfl

private lemma sigmaFinite_infiniteSelfDualHaar : SigmaFinite (infiniteSelfDualHaar K) := by
  rw [infiniteSelfDualHaar_def]
  exact (InfiniteAdeleRing.homeomorphMixedSpace K).symm.measurableEmbedding.sigmaFinite_map

private lemma sigmaFinite_finiteAdelicHaar : SigmaFinite (finiteAdelicHaar K) := by
  have _ : SecondCountableTopology 𝔸ᶠ[K] := secondCountableTopology_finiteAdeleRing K
  have _ : (finiteAdelicHaar K).IsAddHaarMeasure := isAddHaarMeasure_finiteAdelicHaar K
  infer_instance

private lemma sigmaFinite_globalAdeleHaar : SigmaFinite (globalAdeleHaar K) := by
  have _ : BorelSpace (InfiniteAdeleRing K × 𝔸ᶠ[K]) := borelSpace_prod_adele K
  have _ : SigmaFinite (infiniteSelfDualHaar K) := sigmaFinite_infiniteSelfDualHaar K
  have _ : SigmaFinite (finiteAdelicHaar K) := sigmaFinite_finiteAdelicHaar K
  rw [globalAdeleHaar_def]
  exact (adeleProdHomeomorph K).symm.measurableEmbedding.sigmaFinite_map

private lemma isAddHaarMeasure_map_homeomorph {G H : Type*}
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [MeasurableSpace G] [BorelSpace G] [AddCommGroup H] [TopologicalSpace H]
    [IsTopologicalAddGroup H] [T2Space H] [MeasurableSpace H] [BorelSpace H]
    (e : G ≃ₜ H) (he_add : ∀ x y : G, e (x + y) = e x + e y)
    (μ : Measure G) [μ.IsAddHaarMeasure] : (Measure.map e μ).IsAddHaarMeasure := by
  let hom : G →+ H := AddMonoidHom.mk' e he_add
  have hcont : Continuous ⇑e := e.continuous
  have _ : (Measure.map e μ).IsAddLeftInvariant :=
    MeasureTheory.isAddLeftInvariant_map hom.toAddHom hcont.measurable e.surjective
  have _ : (Measure.map e μ).IsOpenPosMeasure := ⟨fun U hU hne ↦ by
    rw [Measure.map_apply hcont.measurable hU.measurableSet]
    exact (hU.preimage hcont).measure_ne_zero μ (hne.preimage e.surjective)⟩
  have _ : IsFiniteMeasureOnCompacts (Measure.map e μ) := ⟨fun C hC ↦ by
    rw [Measure.map_apply hcont.measurable hC.isClosed.measurableSet]
    exact (e.isCompact_preimage.mpr hC).measure_lt_top⟩
  exact ⟨⟩

private lemma isAddHaarMeasure_infiniteSelfDualHaar :
    (infiniteSelfDualHaar K).IsAddHaarMeasure := by
  rw [infiniteSelfDualHaar_def]
  refine isAddHaarMeasure_map_homeomorph (InfiniteAdeleRing.homeomorphMixedSpace K).symm
    (fun x y ↦ ?_) (archSelfDualHaar K)
  apply (InfiniteAdeleRing.homeomorphMixedSpace K).injective
  rw [Homeomorph.apply_symm_apply, InfiniteAdeleRing.homeomorphMixedSpace_apply, map_add,
    ← InfiniteAdeleRing.homeomorphMixedSpace_apply,
    ← InfiniteAdeleRing.homeomorphMixedSpace_apply,
    Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]

/-- `globalAdeleHaar K` is an additive Haar measure on `𝔸[K]`. -/
theorem isAddHaarMeasure_globalAdeleHaar : (globalAdeleHaar K).IsAddHaarMeasure := by
  have _ : SecondCountableTopology (InfiniteAdeleRing K) :=
    secondCountableTopology_infiniteAdeleRing K
  have _ : SecondCountableTopology 𝔸ᶠ[K] :=
    secondCountableTopology_finiteAdeleRing K
  have _ : BorelSpace (InfiniteAdeleRing K × 𝔸ᶠ[K]) := Prod.borelSpace
  have _ : (infiniteSelfDualHaar K).IsAddHaarMeasure := isAddHaarMeasure_infiniteSelfDualHaar K
  have _ : (finiteAdelicHaar K).IsAddHaarMeasure := isAddHaarMeasure_finiteAdelicHaar K
  have _ : SigmaFinite (finiteAdelicHaar K) := sigmaFinite_finiteAdelicHaar K
  rw [globalAdeleHaar_def]
  refine isAddHaarMeasure_map_homeomorph (adeleProdHomeomorph K).symm (fun x y ↦ ?_)
    ((infiniteSelfDualHaar K).prod (finiteAdelicHaar K))
  apply (adeleProdHomeomorph K).injective
  rw [Homeomorph.apply_symm_apply, adeleProdHomeomorph_apply]
  have h1 : ((adeleProdHomeomorph K).symm x + (adeleProdHomeomorph K).symm y).1 = x.1 + y.1 := by
    change ((adeleProdHomeomorph K).symm x).1 + ((adeleProdHomeomorph K).symm y).1 = x.1 + y.1
    rw [adeleProdHomeomorph_symm_apply, adeleProdHomeomorph_symm_apply]
  have h2 : ((adeleProdHomeomorph K).symm x + (adeleProdHomeomorph K).symm y).2 = x.2 + y.2 := by
    change ((adeleProdHomeomorph K).symm x).2 + ((adeleProdHomeomorph K).symm y).2 = x.2 + y.2
    rw [adeleProdHomeomorph_symm_apply, adeleProdHomeomorph_symm_apply]
  exact Prod.ext h1.symm h2.symm

private lemma regular_infiniteSelfDualHaar : (infiniteSelfDualHaar K).Regular := by
  have _ : SecondCountableTopology (InfiniteAdeleRing K) :=
    secondCountableTopology_infiniteAdeleRing K
  have _ : (infiniteSelfDualHaar K).IsAddHaarMeasure := isAddHaarMeasure_infiniteSelfDualHaar K
  infer_instance

private lemma regular_finiteAdelicHaar : (finiteAdelicHaar K).Regular := by
  have _ : SecondCountableTopology 𝔸ᶠ[K] := secondCountableTopology_finiteAdeleRing K
  have _ : (finiteAdelicHaar K).IsAddHaarMeasure := isAddHaarMeasure_finiteAdelicHaar K
  infer_instance

private lemma regular_globalAdeleHaar : (globalAdeleHaar K).Regular := by
  have _ : SecondCountableTopology 𝔸[K] := secondCountable_adele K
  have _ : (globalAdeleHaar K).IsAddHaarMeasure := isAddHaarMeasure_globalAdeleHaar K
  infer_instance

/-- Standard continuous archimedean additive character `x_∞ ↦ 𝐞(-Tr(x_∞))` on
`InfiniteAdeleRing K`. -/
@[nolint defsWithUnderscore]
def infiniteAddChar : AddChar (InfiniteAdeleRing K) ℂ where
  toFun x :=
    (𝐞 (-mixedInner K (InfiniteAdeleRing.ringEquiv_mixedSpace K x) (traceToEuclidean K 1)) : ℂ)
  map_zero_eq_one' := by
    rw [map_zero (InfiniteAdeleRing.ringEquiv_mixedSpace K), ← mixedInnerBilin_apply,
      map_zero, LinearMap.zero_apply, neg_zero, AddChar.map_zero_eq_one, Circle.coe_one]
  map_add_eq_mul' x y := by
    have hlin : mixedInner K (InfiniteAdeleRing.ringEquiv_mixedSpace K (x + y))
        (traceToEuclidean K 1) =
        mixedInner K (InfiniteAdeleRing.ringEquiv_mixedSpace K x) (traceToEuclidean K 1) +
        mixedInner K (InfiniteAdeleRing.ringEquiv_mixedSpace K y) (traceToEuclidean K 1) := by
      rw [map_add (InfiniteAdeleRing.ringEquiv_mixedSpace K), ← mixedInnerBilin_apply,
        ← mixedInnerBilin_apply, ← mixedInnerBilin_apply, map_add, LinearMap.add_apply]
    rw [hlin, neg_add, AddChar.map_add_eq_mul, Circle.coe_mul]

theorem infiniteAddChar_mul (x y : InfiniteAdeleRing K) :
    infiniteAddChar K (x * y) =
      (𝐞 (-mixedInner K (InfiniteAdeleRing.ringEquiv_mixedSpace K x)
        (traceToEuclidean K (InfiniteAdeleRing.ringEquiv_mixedSpace K y))) : ℂ) := by
  change (𝐞 (-mixedInner K (InfiniteAdeleRing.ringEquiv_mixedSpace K (x * y))
      (traceToEuclidean K 1)) : ℂ) = _
  rw [map_mul, mul_comm (InfiniteAdeleRing.ringEquiv_mixedSpace K x),
    mixedInner_mul_left_traceToEuclidean, mul_one]

theorem continuous_infiniteAddChar : Continuous (infiniteAddChar K) := by
  have hlin : Continuous fun u : mixedSpace K ↦ mixedInner K u (traceToEuclidean K 1) := by
    have h : (fun u : mixedSpace K ↦ mixedInner K u (traceToEuclidean K 1)) =
        ⇑((mixedInnerBilin K).flip (traceToEuclidean K 1)) := by
      ext u; simp
    rw [h]
    exact LinearMap.continuous_of_finiteDimensional _
  exact continuous_subtype_val.comp (Real.continuous_fourierChar.comp
    (continuous_neg.comp (hlin.comp (InfiniteAdeleRing.continuous_ringEquiv_mixedSpace K))))

/-- Standard global unitary additive character `ψ_K(a) = ψ_∞(a_∞) · ψ_f(a_f)` on `𝔸[K]`, trivial
on the diagonal copy of `K`. -/
@[nolint defsWithUnderscore]
def globalAddChar : AddChar 𝔸[K] ℂ where
  toFun a := infiniteAddChar K a.1 * finiteAddChar K a.2
  map_zero_eq_one' := by
    have h1 : (0 : 𝔸[K]).1 = 0 := rfl
    have h2 : (0 : 𝔸[K]).2 = 0 := rfl
    rw [h1, h2, AddChar.map_zero_eq_one, AddChar.map_zero_eq_one, mul_one]
  map_add_eq_mul' a b := by
    have h1 : (a + b).1 = a.1 + b.1 := rfl
    have h2 : (a + b).2 = a.2 + b.2 := rfl
    rw [h1, h2, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
    ring

theorem globalAddChar_apply (a : 𝔸[K]) :
    globalAddChar K a = infiniteAddChar K a.1 * finiteAddChar K a.2 := by
  unfold globalAddChar
  rfl

@[simp, grind =]
theorem norm_globalAddChar (a : 𝔸[K]) : ‖globalAddChar K a‖ = 1 := by
  rw [globalAddChar_apply, norm_mul, norm_finiteAddChar, mul_one]
  exact Circle.norm_coe _

theorem globalAddChar_neg (a : 𝔸[K]) :
    globalAddChar K (-a) = star (globalAddChar K a) := by
  have hmul : globalAddChar K (-a) * globalAddChar K a = 1 := by
    rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
  have hstar : star (globalAddChar K a) * globalAddChar K a = 1 := by
    rw [RCLike.star_def, Complex.conj_mul', norm_globalAddChar]; simp
  have hne : globalAddChar K a ≠ 0 := by
    intro h0
    have hn := norm_globalAddChar K a
    rw [h0, norm_zero] at hn
    exact zero_ne_one hn
  exact mul_right_cancel₀ hne (hmul.trans hstar.symm)

theorem continuous_globalAddChar : Continuous (globalAddChar K) :=
  ((continuous_infiniteAddChar K).comp continuous_fst).mul
    ((continuous_finiteAddChar K).comp continuous_snd)

theorem globalAddChar_nontrivial : ∃ a : 𝔸[K], globalAddChar K a ≠ 1 := by
  let c : ℝ := (2 * (Module.finrank ℚ K : ℝ))⁻¹
  let x_inf : mixedSpace K := c • (1 : mixedSpace K)
  let a : 𝔸[K] := ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm x_inf, 0)
  refine ⟨a, ?_⟩
  rw [globalAddChar_apply]
  have ha2 : a.2 = 0 := rfl
  have ha1 : InfiniteAdeleRing.ringEquiv_mixedSpace K a.1 = x_inf :=
    (InfiniteAdeleRing.ringEquiv_mixedSpace K).apply_symm_apply x_inf
  rw [ha2, AddChar.map_zero_eq_one, mul_one]
  change (𝐞 (-mixedInner K (InfiniteAdeleRing.ringEquiv_mixedSpace K a.1)
    (traceToEuclidean K 1)) : ℂ) ≠ 1
  rw [ha1]
  have htr1 :
      mixedInner K (1 : mixedSpace K) (traceToEuclidean K 1) = (Module.finrank ℚ K : ℝ) := by
    have h1 := mixedInner_mixedEmbedding_traceToEuclidean (K := K) 1 1
    rw [map_one, mul_one] at h1
    have htr_alg : Algebra.trace ℚ K 1 = (Module.finrank ℚ K : ℚ) := by
      have hmap := Algebra.trace_algebraMap (S := K) (1 : ℚ)
      simpa using hmap
    rw [htr_alg, Rat.cast_natCast] at h1
    exact h1
  have hval : mixedInner K x_inf (traceToEuclidean K 1) = 2⁻¹ := by
    have hd : (Module.finrank ℚ K : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℚ) (M := K)).ne'
    have hbil : mixedInner K (c • (1 : mixedSpace K)) (traceToEuclidean K 1) =
        c * mixedInner K (1 : mixedSpace K) (traceToEuclidean K 1) := by
      rw [← mixedInnerBilin_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        mixedInnerBilin_apply]
    change mixedInner K (c • (1 : mixedSpace K)) (traceToEuclidean K 1) = 2⁻¹
    rw [hbil, htr1]
    dsimp only [c]
    field_simp [hd]
  rw [hval, Real.fourierChar_apply]
  intro h1
  rw [Complex.exp_eq_one_iff] at h1
  obtain ⟨n, hn⟩ := h1
  have hpi : (2 * Real.pi : ℂ) * Complex.I ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have h2 : ((-2⁻¹ : ℝ) : ℂ) * ((2 * Real.pi : ℂ) * Complex.I) =
      (n : ℂ) * ((2 * Real.pi : ℂ) * Complex.I) := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using hn
  have h3 : (-2⁻¹ : ℝ) = (n : ℝ) := by exact_mod_cast mul_right_cancel₀ hpi h2
  have h4 : (-1 : ℤ) = 2 * n := by
    have : (-1 : ℝ) = ((2 * n : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  omega

/-- `globalAddChar K` is trivial on the diagonal copy of `K` in `𝔸[K]`. -/
@[simp, grind =]
theorem globalAddChar_algebraMap (ξ : K) :
    globalAddChar K (algebraMap K 𝔸[K] ξ) = 1 := by
  rw [globalAddChar_apply, AdeleRing.algebraMap_snd_def, finiteAddChar_algebraMap]
  change (𝐞 (-mixedInner K (InfiniteAdeleRing.ringEquiv_mixedSpace K (algebraMap K 𝔸[K] ξ).1)
    (traceToEuclidean K 1)) : ℂ) * _ = 1
  have h1 : InfiniteAdeleRing.ringEquiv_mixedSpace K (algebraMap K 𝔸[K] ξ).1 =
      mixedEmbedding K ξ := by
    rw [AdeleRing.algebraMap_fst_def, InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp]
  have htr : mixedInner K (mixedEmbedding K ξ) (traceToEuclidean K 1) =
      ((Algebra.trace ℚ K ξ : ℚ) : ℝ) := by
    have h := mixedInner_mixedEmbedding_traceToEuclidean (K := K) ξ 1
    simpa using h
  rw [h1, htr, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, neg_add_cancel,
    AddChar.map_zero_eq_one, Circle.coe_one]

/-- Self-annihilation of `K` in `𝔸[K]` under `(a, b) ↦ globalAddChar K (a * b)`. -/
theorem forall_globalAddChar_algebraMap_mul_eq_one_iff (x : 𝔸[K]) :
    (∀ ξ : K, globalAddChar K (algebraMap K 𝔸[K] ξ * x) = 1) ↔
      x ∈ AdeleRing.principalSubgroup (𝓞 K) K := by
  refine ⟨?_, fun ⟨η, hη⟩ ξ ↦ by
    rw [← hη, ← map_mul]
    exact globalAddChar_algebraMap K (ξ * η)⟩
  intro hx
  obtain ⟨α, hα⟩ := exists_algebraMap_sub_mem_finiteIdealHat (1 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) x.2
  set y : 𝔸[K] := x - algebraMap K 𝔸[K] α
  have hy_triv : ∀ ξ : K, globalAddChar K (algebraMap K 𝔸[K] ξ * y) = 1 := fun ξ ↦ by
    have hsplit : algebraMap K 𝔸[K] ξ * y =
        algebraMap K 𝔸[K] ξ * x - algebraMap K 𝔸[K] (ξ * α) := by
      rw [map_mul]; ring
    rw [hsplit, sub_eq_add_neg, AddChar.map_add_eq_mul, hx ξ, one_mul, ← map_neg,
      globalAddChar_algebraMap]
  have hy_fin_mem : y.2 ∈ finiteIdealHat K 1 := by
    have hsnd : y.2 = x.2 - algebraMap K 𝔸ᶠ[K] α := by
      change x.2 - (algebraMap K 𝔸[K] α).2 = _
      rw [AdeleRing.algebraMap_snd_def]
    rwa [hsnd]
  have hdual : traceToEuclidean K (InfiniteAdeleRing.ringEquiv_mixedSpace K y.1) ∈
      mixedDual K (idealLattice K (inverseDifferent K)) := by
    rw [mem_mixedDual]
    rintro u hu
    rw [mem_idealLattice] at hu
    rcases hu with ⟨b, hb, rfl⟩
    have hb_hat : algebraMap K 𝔸ᶠ[K] b ∈ finiteIdealHat K (inverseDifferent K) :=
      (algebraMap_mem_finiteIdealHat_iff (inverseDifferent K) b).mpr hb
    have hby_hat : algebraMap K 𝔸ᶠ[K] b * y.2 ∈ finiteIdealHat K (inverseDifferent K) := by
      rw [mem_finiteIdealHat_iff]
      intro v
      rw [FiniteAdeleRing.mul_apply, map_mul]
      have h1 := mul_le_mul' ((mem_finiteIdealHat_iff.mp hb_hat) v)
        ((mem_finiteIdealHat_iff.mp hy_fin_mem) v)
      rw [← WithZero.exp_add] at h1
      refine h1.trans_eq ?_
      congr 1
      simp [Units.val_one, FractionalIdeal.count_one]
    have h1 := hy_triv b
    rw [globalAddChar_apply] at h1
    have hfst : (algebraMap K 𝔸[K] b * y).1 = (algebraMap K 𝔸[K] b).1 * y.1 := rfl
    have hsnd : (algebraMap K 𝔸[K] b * y).2 = algebraMap K 𝔸ᶠ[K] b * y.2 := rfl
    have hb_inf : InfiniteAdeleRing.ringEquiv_mixedSpace K (algebraMap K 𝔸[K] b).1 =
        mixedEmbedding K b := by
      rw [AdeleRing.algebraMap_fst_def, InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp]
    rw [hfst, hsnd, infiniteAddChar_mul, hb_inf,
      finiteAddChar_eq_one_of_mem_inverseDifferent K hby_hat, mul_one,
      Real.fourierChar_apply, Complex.exp_eq_one_iff] at h1
    obtain ⟨n, hn⟩ := h1
    have hpi : (2 * Real.pi : ℂ) * Complex.I ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have h2 : ((-mixedInner K (mixedEmbedding K b)
        (traceToEuclidean K (InfiniteAdeleRing.ringEquiv_mixedSpace K y.1)) : ℝ) : ℂ) *
        ((2 * Real.pi : ℂ) * Complex.I) = (n : ℂ) * ((2 * Real.pi : ℂ) * Complex.I) := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using hn
    have h3 : -mixedInner K (mixedEmbedding K b)
        (traceToEuclidean K (InfiniteAdeleRing.ringEquiv_mixedSpace K y.1)) = (n : ℝ) := by
      exact_mod_cast mul_right_cancel₀ hpi h2
    exact ⟨-n, by push_cast; linarith⟩
  have hinv_dual : ((1 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.dual ℤ ℚ (inverseDifferent K : FractionalIdeal (𝓞 K)⁰ K) := by
    have h0 : inverseDifferent K = traceDualIdeal K 1 := by
      apply Units.ext
      rw [coe_traceDualIdeal, Units.val_one, ← coe_inverseDifferent]
    have h1 : traceDualIdeal K (inverseDifferent K) = 1 := by
      rw [h0, traceDualIdeal_traceDualIdeal]
    have h := coe_traceDualIdeal K (inverseDifferent K)
    rwa [h1] at h
  have hlat_eq := comap_mixedDual_idealLattice (K := K) hinv_dual
  have hy_lat : InfiniteAdeleRing.ringEquiv_mixedSpace K y.1 ∈ idealLattice K 1 := by
    have hcomap : InfiniteAdeleRing.ringEquiv_mixedSpace K y.1 ∈
        ZLattice.comap ℝ (mixedDual K (idealLattice K (inverseDifferent K)))
          (traceToEuclidean K).toLinearMap := by
      rw [ZLattice.mem_comap]
      exact hdual
    rwa [hlat_eq] at hcomap
  rw [mem_idealLattice] at hy_lat
  obtain ⟨m, -, hm_eq⟩ := hy_lat
  have hy1 : y.1 = (algebraMap K 𝔸[K] m).1 := by
    apply (InfiniteAdeleRing.ringEquiv_mixedSpace K).injective
    rw [AdeleRing.algebraMap_fst_def, ← hm_eq,
      InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp]
  set z : 𝔸[K] := y - algebraMap K 𝔸[K] m
  have hz1 : z.1 = 0 := by change y.1 - (algebraMap K 𝔸[K] m).1 = 0; rw [hy1, sub_self]
  have hz_triv : ∀ ξ : K, finiteAddChar K (algebraMap K 𝔸ᶠ[K] ξ * z.2) = 1 := fun ξ ↦ by
    have hz_gl : globalAddChar K (algebraMap K 𝔸[K] ξ * z) = 1 := by
      have hsplit : algebraMap K 𝔸[K] ξ * z =
          algebraMap K 𝔸[K] ξ * y - algebraMap K 𝔸[K] (ξ * m) := by
        rw [map_mul]; ring
      rw [hsplit, sub_eq_add_neg, AddChar.map_add_eq_mul, hy_triv ξ, one_mul, ← map_neg,
        globalAddChar_algebraMap]
    rw [globalAddChar_apply] at hz_gl
    have hfst : (algebraMap K 𝔸[K] ξ * z).1 = 0 := by
      change (algebraMap K 𝔸[K] ξ).1 * z.1 = 0; rw [hz1, mul_zero]
    have hsnd : (algebraMap K 𝔸[K] ξ * z).2 = algebraMap K 𝔸ᶠ[K] ξ * z.2 := rfl
    simpa [hfst, hsnd] using hz_gl
  have hd : DenseRange (algebraMap K 𝔸ᶠ[K]) := by
    intro a
    rw [mem_closure_iff_nhds]
    intro U hU
    obtain ⟨α', hα', -⟩ := exists_algebraMap_mem_and_sub_mem_integralAdeles a hU
    exact ⟨algebraMap K 𝔸ᶠ[K] α', hα', ⟨α', rfl⟩⟩
  have hz_all : ∀ a : 𝔸ᶠ[K], finiteAddChar K (a * z.2) = 1 := fun a ↦ by
    have hcont1 : Continuous fun b : 𝔸ᶠ[K] ↦ finiteAddChar K (b * z.2) :=
      (continuous_finiteAddChar K).comp (continuous_id.mul continuous_const)
    exact congrFun (hd.equalizer hcont1 continuous_const (funext hz_triv)) a
  have hz_mem : ∀ I : (FractionalIdeal (𝓞 K)⁰ K)ˣ,
      z.2 ∈ finiteIdealHat K (traceDualIdeal K I) := fun I ↦
    (forall_finiteAddChar_mul_eq_one_iff K I z.2).mp fun a _ ↦ hz_all a
  have hz2 : z.2 = 0 := by
    refine FiniteAdeleRing.ext K fun v ↦ ?_
    change z.2 v = 0
    by_contra hv0
    have hne : Valued.v (z.2 v) ≠ 0 := Valued.v.ne_zero_iff.mpr hv0
    set k : ℤ := WithZero.log (Valued.v (z.2 v))
    have hvk : Valued.v (z.2 v) = WithZero.exp k := (WithZero.exp_log hne).symm
    let Pv : (FractionalIdeal (𝓞 K)⁰ K)ˣ := v.unitOfPrime K
    let J : (FractionalIdeal (𝓞 K)⁰ K)ˣ := Pv ^ (-k + 1)
    have hmemJ : z.2 ∈ finiteIdealHat K J := by
      simpa [traceDualIdeal_traceDualIdeal] using hz_mem (traceDualIdeal K J)
    have hvalJ := (mem_finiteIdealHat_iff.mp hmemJ) v
    have hcntPv : FractionalIdeal.count K v (Pv : FractionalIdeal (𝓞 K)⁰ K) = 1 := by
      rw [HeightOneSpectrum.coe_unitOfPrime]
      exact FractionalIdeal.count_self (K := K) (v := v)
    have hcntJ : FractionalIdeal.count K v (J : FractionalIdeal (𝓞 K)⁰ K) = -k + 1 := by
      dsimp only [J]
      rw [Units.val_zpow_eq_zpow_val,
        FractionalIdeal.count_zpow (K := K) (v := v) (-k + 1) (Pv : FractionalIdeal (𝓞 K)⁰ K),
        hcntPv, mul_one]
    rw [hvk, hcntJ, WithZero.exp_le_exp] at hvalJ
    omega
  have hz0 : z = 0 := Prod.ext hz1 hz2
  have hx_eq : x = algebraMap K 𝔸[K] (α + m) := by
    rw [map_add]
    have hsub : x - (algebraMap K 𝔸[K] α + algebraMap K 𝔸[K] m) = 0 := by
      calc x - (algebraMap K 𝔸[K] α + algebraMap K 𝔸[K] m)
          = x - algebraMap K 𝔸[K] α - algebraMap K 𝔸[K] m := sub_add_eq_sub_sub _ _ _
        _ = z := rfl
        _ = 0 := hz0
    exact eq_of_sub_eq_zero hsub
  exact ⟨α + m, hx_eq.symm⟩

/-- Global adelic Fourier transform defined directly as a Bochner integral over `𝔸[K]` with respect
to `globalAdeleHaar K` and `globalAddChar K` (Definition 14). -/
@[nolint defsWithUnderscore]
def adelicFourierIntegral (f : 𝔸[K] → ℂ) (y : 𝔸[K]) : ℂ :=
  ∫ x, f x * globalAddChar K (x * y) ∂(globalAdeleHaar K)

theorem adelicFourierIntegral_def (f : 𝔸[K] → ℂ) (y : 𝔸[K]) :
    adelicFourierIntegral K f y = ∫ x, f x * globalAddChar K (x * y) ∂(globalAdeleHaar K) := by
  unfold adelicFourierIntegral
  rfl

/-- Measure-preserving property of `homeomorphMixedSpace` between `infiniteSelfDualHaar K` and
`archSelfDualHaar K`. -/
private lemma measurePreserving_homeomorphMixedSpace :
    MeasurePreserving (InfiniteAdeleRing.homeomorphMixedSpace K)
      (infiniteSelfDualHaar K) (archSelfDualHaar K) := by
  refine ⟨(InfiniteAdeleRing.homeomorphMixedSpace K).continuous.measurable, ?_⟩
  rw [infiniteSelfDualHaar_def, Measure.map_map
    (InfiniteAdeleRing.homeomorphMixedSpace K).continuous.measurable
    (InfiniteAdeleRing.homeomorphMixedSpace K).symm.continuous.measurable]
  have hid : (InfiniteAdeleRing.homeomorphMixedSpace K) ∘
      (InfiniteAdeleRing.homeomorphMixedSpace K).symm = id :=
    funext (InfiniteAdeleRing.homeomorphMixedSpace K).apply_symm_apply
  rw [hid, Measure.map_id]

/-- Measure-preserving property of `adeleProdHomeomorph` between `globalAdeleHaar K` and the
product measure `(infiniteSelfDualHaar K).prod (finiteAdelicHaar K)`. -/
private lemma measurePreserving_adeleProdHomeomorph :
    MeasurePreserving (adeleProdHomeomorph K) (globalAdeleHaar K)
      ((infiniteSelfDualHaar K).prod (finiteAdelicHaar K)) := by
  have _ : BorelSpace (InfiniteAdeleRing K × 𝔸ᶠ[K]) := borelSpace_prod_adele K
  refine ⟨(adeleProdHomeomorph K).continuous.measurable, ?_⟩
  rw [globalAdeleHaar_def, Measure.map_map
    (adeleProdHomeomorph K).continuous.measurable
    (adeleProdHomeomorph K).symm.continuous.measurable]
  have hid : (adeleProdHomeomorph K) ∘ (adeleProdHomeomorph K).symm = id :=
    funext (adeleProdHomeomorph K).apply_symm_apply
  rw [hid, Measure.map_id]

/-- Combined homeomorphism `𝔸[K] ≃ₜ mixedSpace K × 𝔸ᶠ[K]` preserving `(globalAdeleHaar K)` and
`(archSelfDualHaar K).prod (finiteAdelicHaar K)`. -/
private def adeleMixedProdHomeomorph : 𝔸[K] ≃ₜ mixedSpace K × 𝔸ᶠ[K] :=
  (adeleProdHomeomorph K).trans
    (Homeomorph.prodCongr (InfiniteAdeleRing.homeomorphMixedSpace K) (Homeomorph.refl _))

private lemma adeleMixedProdHomeomorph_apply (a : 𝔸[K]) :
    adeleMixedProdHomeomorph K a = (InfiniteAdeleRing.ringEquiv_mixedSpace K a.1, a.2) := by
  change (InfiniteAdeleRing.homeomorphMixedSpace K (adeleProdHomeomorph K a).1,
    (adeleProdHomeomorph K a).2) = _
  rw [adeleProdHomeomorph_apply, InfiniteAdeleRing.homeomorphMixedSpace_apply]

private lemma adeleMixedProdHomeomorph_symm_fst (p : mixedSpace K × 𝔸ᶠ[K]) :
    InfiniteAdeleRing.ringEquiv_mixedSpace K ((adeleMixedProdHomeomorph K).symm p).1 = p.1 := by
  have h := congrArg Prod.fst ((adeleMixedProdHomeomorph K).apply_symm_apply p)
  rwa [adeleMixedProdHomeomorph_apply] at h

private lemma adeleMixedProdHomeomorph_symm_snd (p : mixedSpace K × 𝔸ᶠ[K]) :
    ((adeleMixedProdHomeomorph K).symm p).2 = p.2 := by
  have h := congrArg Prod.snd ((adeleMixedProdHomeomorph K).apply_symm_apply p)
  rwa [adeleMixedProdHomeomorph_apply] at h

private lemma measurePreserving_adeleMixedProdHomeomorph :
    MeasurePreserving (adeleMixedProdHomeomorph K) (globalAdeleHaar K)
      ((archSelfDualHaar K).prod (finiteAdelicHaar K)) := by
  have _ : BorelSpace (InfiniteAdeleRing K × 𝔸ᶠ[K]) := borelSpace_prod_adele K
  have _ : SecondCountableTopology 𝔸ᶠ[K] := secondCountableTopology_finiteAdeleRing K
  have _ : SigmaFinite (infiniteSelfDualHaar K) := sigmaFinite_infiniteSelfDualHaar K
  have _ : SigmaFinite (finiteAdelicHaar K) := sigmaFinite_finiteAdelicHaar K
  exact ((measurePreserving_homeomorphMixedSpace K).prod
    (MeasurePreserving.id (finiteAdelicHaar K))).comp (measurePreserving_adeleProdHomeomorph K)

private lemma measurePreserving_adeleMixedProdHomeomorph_symm :
    MeasurePreserving (adeleMixedProdHomeomorph K).symm
      ((archSelfDualHaar K).prod (finiteAdelicHaar K)) (globalAdeleHaar K) := by
  have _ : SecondCountableTopology 𝔸ᶠ[K] := secondCountableTopology_finiteAdeleRing K
  have _ : BorelSpace (mixedSpace K × 𝔸ᶠ[K]) := Prod.borelSpace
  have h := (measurePreserving_adeleMixedProdHomeomorph K).symm
    (adeleMixedProdHomeomorph K).toMeasurableEquiv
  rwa [Homeomorph.toMeasurableEquiv_symm_coe] at h

/-- Every Schwartz function on `mixedSpace K` is integrable and in `L^2` with respect to
`archSelfDualHaar K`. -/
private lemma integrable_and_memLp_archSelfDualHaar (f_inf : 𝓢(mixedSpace K, ℂ)) :
    Integrable f_inf (archSelfDualHaar K) ∧ MemLp f_inf 2 (archSelfDualHaar K) :=
  ⟨f_inf.integrable (μ := archSelfDualHaar K), f_inf.memLp 2 (archSelfDualHaar K)⟩

/-- Every pure tensor `adelicPureTensor K f_inf f_fin` (`f_fin ∈ localSchwartz 𝔸ᶠ[K]`) is integrable
and square-integrable with respect to `globalAdeleHaar K`. -/
private lemma integrable_and_memLp_pureTensor (f_inf : 𝓢(mixedSpace K, ℂ))
    {f_fin : 𝔸ᶠ[K] → ℂ} (hf_fin : f_fin ∈ TauCeti.localSchwartz 𝔸ᶠ[K]) :
    Integrable (adelicPureTensor K f_inf f_fin) (globalAdeleHaar K) ∧
      MemLp (adelicPureTensor K f_inf f_fin) 2 (globalAdeleHaar K) := by
  have _ : SecondCountableTopology 𝔸ᶠ[K] := secondCountableTopology_finiteAdeleRing K
  have _ : BorelSpace (mixedSpace K × 𝔸ᶠ[K]) := Prod.borelSpace
  have _ : (finiteAdelicHaar K).IsAddHaarMeasure := isAddHaarMeasure_finiteAdelicHaar K
  obtain ⟨hint_mixed, hmem2_mixed⟩ := integrable_and_memLp_archSelfDualHaar K f_inf
  have hint_ffin : Integrable f_fin (finiteAdelicHaar K) :=
    TauCeti.localSchwartz_integrable (finiteAdelicHaar K) hf_fin
  have hmem2_ffin : MemLp f_fin (2 : ℝ≥0∞) (finiteAdelicHaar K) :=
    TauCeti.localSchwartz_memLp (finiteAdelicHaar K) hf_fin
  have hint_prod : Integrable (fun p : mixedSpace K × 𝔸ᶠ[K] ↦ f_inf p.1 * f_fin p.2)
      ((archSelfDualHaar K).prod (finiteAdelicHaar K)) :=
    hint_mixed.mul_prod hint_ffin
  have hmem2_prod : MemLp (fun p : mixedSpace K × 𝔸ᶠ[K] ↦ f_inf p.1 * f_fin p.2) 2
      ((archSelfDualHaar K).prod (finiteAdelicHaar K)) :=
    hmem2_mixed.mul_prod hmem2_ffin
  have hmp := measurePreserving_adeleMixedProdHomeomorph K
  have hcomp_eq : adelicPureTensor K f_inf f_fin =
      (fun p : mixedSpace K × 𝔸ᶠ[K] ↦ f_inf p.1 * f_fin p.2) ∘ (adeleMixedProdHomeomorph K) := by
    ext a
    rw [adelicPureTensor_apply, Function.comp_apply, adeleMixedProdHomeomorph_apply]
  rw [hcomp_eq]
  exact ⟨hmp.integrable_comp_of_integrable hint_prod, hmem2_prod.comp_measurePreserving hmp⟩

/-- Every `f ∈ adelicSchwartz K` is integrable on `𝔸[K]` with respect to `globalAdeleHaar K`. -/
theorem integrable_of_mem_adelicSchwartz {f : 𝔸[K] → ℂ} (hf : f ∈ adelicSchwartz K) :
    Integrable f (globalAdeleHaar K) := by
  obtain ⟨n, fi, ff, hff, rfl⟩ := exists_finset_pureTensor_of_mem_adelicSchwartz K hf
  have hfn : (∑ i : Fin n, adelicPureTensor K (fi i) (ff i)) =
      fun a ↦ ∑ i : Fin n, adelicPureTensor K (fi i) (ff i) a := by
    ext a; simp
  rw [hfn]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    (integrable_and_memLp_pureTensor K (fi i) (hff i)).1

/-- Every `f ∈ adelicSchwartz K` belongs to `L^2(𝔸[K], globalAdeleHaar K)`. -/
theorem memLp_two_of_mem_adelicSchwartz {f : 𝔸[K] → ℂ} (hf : f ∈ adelicSchwartz K) :
    MemLp f 2 (globalAdeleHaar K) := by
  obtain ⟨n, fi, ff, hff, rfl⟩ := exists_finset_pureTensor_of_mem_adelicSchwartz K hf
  exact memLp_finsetSum' Finset.univ fun i _ ↦
    (integrable_and_memLp_pureTensor K (fi i) (hff i)).2

/-- Fubini formula for a factorized integrand on `𝔸[K]` with respect to `globalAdeleHaar K`. -/
theorem integral_globalAdeleHaar_prod_mul (g_inf : mixedSpace K → ℂ) (g_fin : 𝔸ᶠ[K] → ℂ) :
    ∫ a : 𝔸[K], g_inf (InfiniteAdeleRing.ringEquiv_mixedSpace K a.1) * g_fin a.2
        ∂(globalAdeleHaar K) =
      (∫ u : mixedSpace K, g_inf u ∂(archSelfDualHaar K)) *
        (∫ v : 𝔸ᶠ[K], g_fin v ∂(finiteAdelicHaar K)) := by
  have _ : SecondCountableTopology 𝔸ᶠ[K] := secondCountableTopology_finiteAdeleRing K
  have _ : BorelSpace (mixedSpace K × 𝔸ᶠ[K]) := Prod.borelSpace
  have _ : SigmaFinite (finiteAdelicHaar K) := sigmaFinite_finiteAdelicHaar K
  have hmp := measurePreserving_adeleMixedProdHomeomorph_symm K
  rw [← hmp.integral_comp (adeleMixedProdHomeomorph K).symm.measurableEmbedding]
  have hrew : (fun p : mixedSpace K × 𝔸ᶠ[K] ↦
      g_inf (InfiniteAdeleRing.ringEquiv_mixedSpace K ((adeleMixedProdHomeomorph K).symm p).1) *
        g_fin ((adeleMixedProdHomeomorph K).symm p).2) =
      fun p ↦ g_inf p.1 * g_fin p.2 := by
    ext p
    rw [adeleMixedProdHomeomorph_symm_fst, adeleMixedProdHomeomorph_symm_snd]
  rw [hrew]
  exact integral_prod_mul g_inf g_fin

/-- For every `f ∈ adelicSchwartz K`, the global Bochner integral `adelicFourierIntegral K f`
coincides pointwise with `NumberField.AdelicTheta.adelicFourierFun K f`. -/
theorem adelicFourierIntegral_eq_adelicFourierFun {f : 𝔸[K] → ℂ} (hf : f ∈ adelicSchwartz K)
    (y : 𝔸[K]) :
    adelicFourierIntegral K f y = adelicFourierFun K f y := by
  have hchar_meas : AEStronglyMeasurable (fun x : 𝔸[K] ↦ globalAddChar K (x * y))
      (globalAdeleHaar K) :=
    ((continuous_globalAddChar K).comp (continuous_id.mul continuous_const)).aestronglyMeasurable
  obtain ⟨n, fi, ff, hff, rfl⟩ := exists_finset_pureTensor_of_mem_adelicSchwartz K hf
  have hpure : ∀ (f_inf : 𝓢(mixedSpace K, ℂ)) (f_fin : 𝔸ᶠ[K] → ℂ),
      f_fin ∈ TauCeti.localSchwartz 𝔸ᶠ[K] →
      adelicFourierIntegral K (adelicPureTensor K f_inf f_fin) y =
        adelicFourierFun K (adelicPureTensor K f_inf f_fin) y := by
    intro f_inf f_fin _
    rw [adelicFourierFun_pureTensor, adelicPureTensor_apply, adelicFourierIntegral_def]
    have hrew : (fun x : 𝔸[K] ↦ adelicPureTensor K f_inf f_fin x * globalAddChar K (x * y)) =
        fun x : 𝔸[K] ↦
          (fun u : mixedSpace K ↦
            𝐞 (-mixedInner K u
              (traceToEuclidean K (InfiniteAdeleRing.ringEquiv_mixedSpace K y.1))) • f_inf u)
            (InfiniteAdeleRing.ringEquiv_mixedSpace K x.1) *
          (finiteAddChar K (x.2 * y.2) * f_fin x.2) := by
      ext x
      have hx1 : (x * y).1 = x.1 * y.1 := rfl
      have hx2 : (x * y).2 = x.2 * y.2 := rfl
      rw [adelicPureTensor_apply, globalAddChar_apply, hx1, hx2, infiniteAddChar_mul]
      dsimp only [Circle.smul_def, smul_eq_mul]
      ring
    rw [hrew, integral_globalAdeleHaar_prod_mul K
      (fun u : mixedSpace K ↦
        𝐞 (-mixedInner K u
          (traceToEuclidean K (InfiniteAdeleRing.ringEquiv_mixedSpace K y.1))) • f_inf u)
      (fun v : 𝔸ᶠ[K] ↦ finiteAddChar K (v * y.2) * f_fin v),
      ← archTraceFourier_eq_integral, ← finiteAdelicFourier_apply]
  have hsum_int : ∀ s : Finset (Fin n),
      adelicFourierIntegral K (∑ i ∈ s, adelicPureTensor K (fi i) (ff i)) y =
        adelicFourierFun K (∑ i ∈ s, adelicPureTensor K (fi i) (ff i)) y := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      have h0 : adelicFourierFun K 0 y = 0 := by
        have hsm := congrFun (adelicFourierFun_smul K (0 : ℂ) 0) y
        simpa using hsm
      rw [h0]
      simp [adelicFourierIntegral_def]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have ha_mem : adelicPureTensor K (fi a) (ff a) ∈ adelicSchwartz K :=
        adelicPureTensor_mem_adelicSchwartz K (fi a) (hff a)
      have hs_mem : (∑ i ∈ s, adelicPureTensor K (fi i) (ff i)) ∈ adelicSchwartz K :=
        Submodule.sum_mem _ fun i _ ↦ adelicPureTensor_mem_adelicSchwartz K (fi i) (hff i)
      rw [adelicFourierFun_add K ha_mem hs_mem, Pi.add_apply, ← hpure (fi a) (ff a) (hff a), ← ih,
        adelicFourierIntegral_def, adelicFourierIntegral_def, adelicFourierIntegral_def]
      simp only [Pi.add_apply, add_mul]
      have hint1 : Integrable
          (fun x ↦ adelicPureTensor K (fi a) (ff a) x * globalAddChar K (x * y))
          (globalAdeleHaar K) := by
        simpa only [mul_comm] using
          (integrable_of_mem_adelicSchwartz K ha_mem).bdd_mul hchar_meas
            (Filter.Eventually.of_forall fun x ↦ by rw [norm_globalAddChar])
      have hint2 : Integrable
          (fun x ↦ (∑ i ∈ s, adelicPureTensor K (fi i) (ff i)) x * globalAddChar K (x * y))
          (globalAdeleHaar K) := by
        simpa only [mul_comm] using
          (integrable_of_mem_adelicSchwartz K hs_mem).bdd_mul hchar_meas
            (Filter.Eventually.of_forall fun x ↦ by rw [norm_globalAddChar])
      exact integral_add hint1 hint2
  exact hsum_int Finset.univ

/-! ### Part 2: `L^2`-Density of `𝒮(𝔸_K)`, Plancherel Isometry, and `L^2` Extension -/

/-- Canonical `ℂ`-linear embedding of `adelicSchwartz K` into `L^2(𝔸[K], globalAdeleHaar K)`. -/
@[nolint defsWithUnderscore]
def adelicSchwartzToL2 : adelicSchwartz K →ₗ[ℂ] Lp ℂ 2 (globalAdeleHaar K) where
  toFun f := (memLp_two_of_mem_adelicSchwartz K f.2).toLp f.1
  map_add' f g := MemLp.toLp_add (memLp_two_of_mem_adelicSchwartz K f.2)
    (memLp_two_of_mem_adelicSchwartz K g.2)
  map_smul' c f := by
    rw [RingHom.id_apply]
    exact MemLp.toLp_const_smul c (memLp_two_of_mem_adelicSchwartz K f.2)

@[simp, grind =]
theorem adelicSchwartzToL2_apply (f : adelicSchwartz K) :
    adelicSchwartzToL2 K f = (memLp_two_of_mem_adelicSchwartz K f.2).toLp f.1 := by
  unfold adelicSchwartzToL2
  rfl

/-- Pointwise inner product of two `MemLp _ 2` functions is integrable. -/
private lemma integrable_star_mul_of_memLp_two {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x ↦ starRingEnd ℂ (f x) * g x) μ := by
  have h1 := L2.integrable_inner (𝕜 := ℂ) (hf.toLp f) (hg.toLp g)
  refine h1.congr ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
  rw [hfx, hgx, RCLike.inner_apply']

/-- An `L^1`-function on `𝔸ᶠ[K]` whose integral against every `f_fin ∈ localSchwartz 𝔸ᶠ[K]`
vanishes is zero almost everywhere with respect to `finiteAdelicHaar K`. -/
private lemma ae_eq_zero_of_forall_integral_localSchwartz_eq_zero_of_integrable
    {h : 𝔸ᶠ[K] → ℂ} (hh : Integrable h (finiteAdelicHaar K))
    (horth : ∀ (f_fin : 𝔸ᶠ[K] → ℂ), f_fin ∈ TauCeti.localSchwartz 𝔸ᶠ[K] →
      ∫ y, f_fin y * h y ∂(finiteAdelicHaar K) = 0) :
    h =ᵐ[finiteAdelicHaar K] 0 := by
  have _ : SecondCountableTopology 𝔸ᶠ[K] := secondCountableTopology_finiteAdeleRing K
  have _ : (finiteAdelicHaar K).IsAddHaarMeasure := isAddHaarMeasure_finiteAdelicHaar K
  have _ : (finiteAdelicHaar K).Regular := regular_finiteAdelicHaar K
  refine hh.ae_eq_zero_of_forall_integral_hasCompactSupport_smul_eq_zero fun φ hφ_cont hφ_supp ↦ ?_
  refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  rw [zero_add]
  set nh : ℝ := ∫ y, ‖h y‖ ∂(finiteAdelicHaar K)
  have hnh_nonneg : 0 ≤ nh := integral_nonneg fun _ ↦ norm_nonneg _
  set η : ℝ := ε / (nh + 1)
  have hη_pos : 0 < η := div_pos hε (by linarith)
  let U0 : Set 𝔸ᶠ[K] := (integralAdeles (𝓞 K) K : Set 𝔸ᶠ[K])
  have hU0_compact : IsCompact U0 := isCompact_integralAdeles
  have hU0_open : IsOpen U0 := isOpen_integralAdeles (𝓞 K) K
  obtain ⟨tU, htU⟩ := hφ_supp.elim_finite_subcover
    (fun y : 𝔸ᶠ[K] ↦ (y + ·) '' U0)
    (fun y ↦ (Homeomorph.addLeft y).isOpenMap _ hU0_open)
    (fun y _ ↦ Set.mem_iUnion.mpr ⟨y, 0, zero_mem _, by simp⟩)
  let V : Set 𝔸ᶠ[K] := ⋃ y ∈ tU, (y + ·) '' U0
  have hV_compact : IsCompact V :=
    tU.isCompact_biUnion fun y _ ↦ hU0_compact.image (continuous_const.add continuous_id)
  have hsupp_sub_V : tsupport φ ⊆ V := htU
  have hloc_φ : ∀ y ∈ V, ∃ Iy : (FractionalIdeal (𝓞 K)⁰ K)ˣ,
      (Iy : FractionalIdeal (𝓞 K)⁰ K) ≤ 1 ∧
      ∀ u ∈ finiteIdealHat K Iy, |φ (y + u) - φ y| < η / 2 := by
    intro y _
    have hopen : φ ⁻¹' Metric.ball (φ y) (η / 2) ∈ 𝓝 y :=
      hφ_cont.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ (half_pos hη_pos))
    have h0 : (y + ·) ⁻¹' (φ ⁻¹' Metric.ball (φ y) (η / 2)) ∈ 𝓝 (0 : 𝔸ᶠ[K]) :=
      (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds (by simpa using hopen)
    obtain ⟨Iy, hIy_le, hIy_sub⟩ := exists_finiteIdealHat_subset_of_mem_nhds_zero h0
    refine ⟨Iy, hIy_le, fun u hu ↦ ?_⟩
    simpa [Metric.mem_ball, Real.dist_eq] using hIy_sub hu
  choose Iy hIy_le hIy_lt using fun (y : V) ↦ hloc_φ y.1 y.2
  obtain ⟨t, ht⟩ := hV_compact.elim_finite_subcover
    (fun y : V ↦ (y.1 + ·) '' (finiteIdealHat K (Iy y) : Set 𝔸ᶠ[K]))
    (fun y ↦ (Homeomorph.addLeft y.1).isOpenMap _ (isOpen_finiteIdealHat (Iy y)))
    (fun z hz ↦ Set.mem_iUnion.mpr ⟨⟨z, hz⟩, 0, zero_mem _, by simp⟩)
  let I : (FractionalIdeal (𝓞 K)⁰ K)ˣ := ∏ y ∈ t, Iy y
  have hprod_le : ∀ s : Finset V,
      ((∏ y ∈ s, Iy y : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) ≤ 1 := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert b s hbs ih =>
      rw [Finset.prod_insert hbs, Units.val_mul]
      exact (mul_le_mul' (hIy_le b) ih).trans_eq (one_mul 1)
  have hI_le_one : (I : FractionalIdeal (𝓞 K)⁰ K) ≤ 1 := hprod_le t
  have hI_le : ∀ y ∈ t, (I : FractionalIdeal (𝓞 K)⁰ K) ≤ Iy y := by
    intro y hy
    have hsplit : I = Iy y * ∏ z ∈ t.erase y, Iy z := (Finset.mul_prod_erase t Iy hy).symm
    rw [hsplit, Units.val_mul]
    exact mul_le_of_le_one_right' (hprod_le (t.erase y))
  have hunif : ∀ z ∈ V, ∀ u ∈ finiteIdealHat K I, |φ (z + u) - φ z| < η := by
    intro z hz u hu
    obtain ⟨y, hyt, w, hw, rfl⟩ := Set.mem_iUnion₂.mp (ht hz)
    dsimp only at *
    have hu_y : u ∈ finiteIdealHat K (Iy y) := finiteIdealHat_mono (hI_le y hyt) hu
    have hw_u : w + u ∈ finiteIdealHat K (Iy y) := add_mem hw hu_y
    have hsub_eq : φ (y.1 + w + u) - φ (y.1 + w) =
        (φ (y.1 + (w + u)) - φ y.1) - (φ (y.1 + w) - φ y.1) := by
      rw [add_assoc]
      ring
    rw [hsub_eq]
    calc |(φ (y.1 + (w + u)) - φ y.1) - (φ (y.1 + w) - φ y.1)|
        ≤ |φ (y.1 + (w + u)) - φ y.1| + |φ (y.1 + w) - φ y.1| := abs_sub _ _
      _ < η / 2 + η / 2 := add_lt_add (hIy_lt y (w + u) hw_u) (hIy_lt y w hw)
      _ = η := add_halves η
  obtain ⟨t', ht'⟩ := hV_compact.elim_finite_subcover
    (fun z : V ↦ (z.1 + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K]))
    (fun z ↦ (Homeomorph.addLeft z.1).isOpenMap _ (isOpen_finiteIdealHat I))
    (fun z hz ↦ Set.mem_iUnion.mpr ⟨⟨z, hz⟩, 0, zero_mem _, by simp⟩)
  let Q := 𝔸ᶠ[K] ⧸ finiteIdealHat K I
  let qs : Finset Q := t'.image fun z : V ↦ (QuotientAddGroup.mk z.1 : Q)
  have hrep_ex : ∀ q ∈ qs, ∃ z : V, (QuotientAddGroup.mk z.1 : Q) = q := by
    intro q hq
    obtain ⟨z, _, hzq⟩ := Finset.mem_image.mp hq
    exact ⟨z, hzq⟩
  let rep : ∀ q : Q, q ∈ qs → V := fun q hq ↦ (hrep_ex q hq).choose
  have hrep_eq : ∀ (q : Q) (hq : q ∈ qs), (QuotientAddGroup.mk (rep q hq).1 : Q) = q :=
    fun q hq ↦ (hrep_ex q hq).choose_spec
  have hcoset_sub_V : ∀ (q : Q) (hq : q ∈ qs),
      ((rep q hq).1 + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K]) ⊆ V := by
    intro q hq x hx
    rcases hx with ⟨u, hu, rfl⟩
    obtain ⟨y₀, hy₀, w₀, hw₀, hyw⟩ := Set.mem_iUnion₂.mp (rep q hq).2
    have hu0 : u ∈ U0 := by
      rw [show U0 = (finiteIdealHat K 1 : Set 𝔸ᶠ[K]) from finiteIdealHat_one.symm]
      exact finiteIdealHat_mono hI_le_one hu
    refine Set.mem_iUnion₂.mpr ⟨y₀, hy₀, w₀ + u, (integralAdeles (𝓞 K) K).add_mem hw₀ hu0, ?_⟩
    dsimp only at hyw ⊢
    rw [← hyw, add_assoc]
  have hV_eq_union : ∀ z ∈ V, ∃! q : {q // q ∈ qs},
      z ∈ ((rep q.1 q.2).1 + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K]) := by
    intro z hz
    obtain ⟨w, hwt', u, hu, rfl⟩ := Set.mem_iUnion₂.mp (ht' hz)
    dsimp only at *
    set q₀ : Q := QuotientAddGroup.mk (w.1 + u)
    have hq₀_mem : q₀ ∈ qs := by
      refine Finset.mem_image.mpr ⟨w, hwt', ?_⟩
      symm
      rw [QuotientAddGroup.eq]
      simpa using hu
    refine ⟨⟨q₀, hq₀_mem⟩, ?_, ?_⟩
    · have hdiff : -(rep q₀ hq₀_mem).1 + (w.1 + u) ∈ finiteIdealHat K I := by
        rw [← QuotientAddGroup.eq, hrep_eq q₀ hq₀_mem]
      exact ⟨-(rep q₀ hq₀_mem).1 + (w.1 + u), hdiff, by abel_nf⟩
    · rintro ⟨q₁, hq₁⟩ ⟨v, hv, hv_eq⟩
      dsimp only at hv_eq
      apply Subtype.ext
      change q₁ = q₀
      have hq1_mk : (QuotientAddGroup.mk (rep q₁ hq₁).1 : Q) = q₁ := hrep_eq q₁ hq₁
      rw [← hq1_mk, show q₀ = QuotientAddGroup.mk (w.1 + u) from rfl, ← hv_eq,
        QuotientAddGroup.eq]
      simpa using neg_mem hv
  let ψ_step : 𝔸ᶠ[K] → ℂ :=
    ∑ q : {q // q ∈ qs}, (φ (rep q.1 q.2).1 : ℂ) •
      (((rep q.1 q.2).1 + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K])).indicator (fun _ ↦ (1 : ℂ))
  have hψ_mem : ψ_step ∈ TauCeti.localSchwartz 𝔸ᶠ[K] := by
    refine Submodule.sum_mem _ fun q _ ↦ Submodule.smul_mem _ _ ?_
    exact TauCeti.localSchwartz_indicator_isCompact_isOpen
      ((isCompact_finiteIdealHat I).image (continuous_const.add continuous_id))
      ((Homeomorph.addLeft _).isOpenMap _ (isOpen_finiteIdealHat I)) 1
  have hψ_approx : ∀ z : 𝔸ᶠ[K], ‖(φ z : ℂ) - ψ_step z‖ ≤ η := by
    intro z
    by_cases hz : z ∈ V
    · obtain ⟨q₀, hq₀_mem, hq₀_uniq⟩ := hV_eq_union z hz
      have hψ_val : ψ_step z = (φ (rep q₀.1 q₀.2).1 : ℂ) := by
        simp only [ψ_step, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single q₀]
        · rw [Set.indicator_of_mem hq₀_mem, mul_one]
        · intro q _ hne
          have hnot : z ∉ ((rep q.1 q.2).1 + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K]) :=
            fun hm ↦ hne (hq₀_uniq q hm)
          rw [Set.indicator_of_notMem hnot, mul_zero]
        · intro habs; exact (habs (Finset.mem_univ q₀)).elim
      rw [hψ_val, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      rcases hq₀_mem with ⟨u, hu, rfl⟩
      exact (hunif (rep q₀.1 q₀.2).1 (rep q₀.1 q₀.2).2 u hu).le
    · have hφ0 : φ z = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hz (hsupp_sub_V hm)
      have hψ0 : ψ_step z = 0 := by
        simp only [ψ_step, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_eq_zero fun q _ ↦ ?_
        have hnot : z ∉ ((rep q.1 q.2).1 + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K]) :=
          fun hm ↦ hz (hcoset_sub_V q.1 q.2 hm)
        rw [Set.indicator_of_notMem hnot, mul_zero]
      rw [hφ0, hψ0, Complex.ofReal_zero, sub_zero, norm_zero]
      exact hη_pos.le
  obtain ⟨Cφ, hCφ⟩ := hφ_cont.bounded_above_of_compact_support hφ_supp
  have hint_φh : Integrable (fun y ↦ (φ y : ℂ) * h y) (finiteAdelicHaar K) := by
    have hmeas : AEStronglyMeasurable (fun y : 𝔸ᶠ[K] ↦ (φ y : ℂ)) (finiteAdelicHaar K) :=
      (Complex.continuous_ofReal.comp hφ_cont).aestronglyMeasurable
    exact hh.bdd_mul hmeas
      (Filter.Eventually.of_forall fun y ↦ by rw [Complex.norm_real]; exact hCφ y)
  obtain ⟨Cψ, hCψ⟩ := hψ_mem.1.continuous.bounded_above_of_compact_support hψ_mem.2
  have hint_ψh : Integrable (fun y ↦ ψ_step y * h y) (finiteAdelicHaar K) :=
    hh.bdd_mul hψ_mem.1.continuous.aestronglyMeasurable (Filter.Eventually.of_forall hCψ)
  have horth_ψ : ∫ y, ψ_step y * h y ∂(finiteAdelicHaar K) = 0 := horth ψ_step hψ_mem
  have hsmul_eq : (fun y ↦ φ y • h y) = fun y ↦ (φ y : ℂ) * h y :=
    funext fun _ ↦ Complex.real_smul
  rw [hsmul_eq, ← sub_zero (∫ y, (φ y : ℂ) * h y ∂(finiteAdelicHaar K)), ← horth_ψ,
    ← integral_sub hint_φh hint_ψh]
  calc ‖∫ y, ((φ y : ℂ) * h y - ψ_step y * h y) ∂(finiteAdelicHaar K)‖
      ≤ ∫ y, ‖(φ y : ℂ) * h y - ψ_step y * h y‖ ∂(finiteAdelicHaar K) :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ y, η * ‖h y‖ ∂(finiteAdelicHaar K) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          (hh.norm.const_mul η) (Filter.Eventually.of_forall fun y ↦ ?_)
        dsimp only
        rw [← sub_mul, norm_mul]
        exact mul_le_mul_of_nonneg_right (hψ_approx y) (norm_nonneg _)
    _ = η * nh := integral_const_mul η _
    _ ≤ ε := by
        dsimp only [η]
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
        nlinarith [hε.le, hnh_nonneg]

/-- **Remark 11**: The adelic Schwartz–Bruhat space `adelicSchwartz K` is dense in
`L^2(𝔸[K], globalAdeleHaar K)`. -/
theorem denseRange_adelicSchwartzToL2 : DenseRange (adelicSchwartzToL2 K) := by
  have _ : SecondCountableTopology 𝔸ᶠ[K] := secondCountableTopology_finiteAdeleRing K
  have _ : BorelSpace (mixedSpace K × 𝔸ᶠ[K]) := Prod.borelSpace
  have _ : SigmaFinite (finiteAdelicHaar K) := sigmaFinite_finiteAdelicHaar K
  have _ : (finiteAdelicHaar K).IsAddHaarMeasure := isAddHaarMeasure_finiteAdelicHaar K
  let S : Submodule ℂ (Lp ℂ 2 (globalAdeleHaar K)) := LinearMap.range (adelicSchwartzToL2 K)
  have htop : S.topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, eq_bot_iff]
    intro G hG
    rw [Submodule.mem_bot]
    have horth_S : ∀ f : adelicSchwartz K,
        ⟪adelicSchwartzToL2 K f, G⟫_ℂ = 0 := fun f ↦ by
      have h0 : ⟪G, adelicSchwartzToL2 K f⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal' S G).mp hG _ ⟨f, rfl⟩
      rw [← inner_conj_symm, h0, map_zero]
    let eTot : 𝔸[K] ≃ₜ mixedSpace K × 𝔸ᶠ[K] := adeleMixedProdHomeomorph K
    have hmp_tot := measurePreserving_adeleMixedProdHomeomorph K
    have hsymm_mp := measurePreserving_adeleMixedProdHomeomorph_symm K
    let g_raw : mixedSpace K × 𝔸ᶠ[K] → ℂ := (G : 𝔸[K] → ℂ) ∘ eTot.symm
    have hg_mem2 : MemLp g_raw 2 ((archSelfDualHaar K).prod (finiteAdelicHaar K)) :=
      (Lp.memLp G).comp_measurePreserving hsymm_mp
    have horth_prod : ∀ (f_inf : 𝓢(mixedSpace K, ℂ)) (f_fin : 𝔸ᶠ[K] → ℂ),
        f_fin ∈ TauCeti.localSchwartz 𝔸ᶠ[K] →
        ∫ p : mixedSpace K × 𝔸ᶠ[K],
          starRingEnd ℂ (f_inf p.1 * f_fin p.2) * g_raw p
            ∂((archSelfDualHaar K).prod (finiteAdelicHaar K)) = 0 := by
      intro f_inf f_fin hf_fin
      let f_ad : adelicSchwartz K :=
        ⟨adelicPureTensor K f_inf f_fin, adelicPureTensor_mem_adelicSchwartz K f_inf hf_fin⟩
      have h0 := horth_S f_ad
      rw [L2.inner_def] at h0
      have hae_f : (adelicSchwartzToL2 K f_ad : 𝔸[K] → ℂ) =ᵐ[globalAdeleHaar K] f_ad.1 :=
        (memLp_two_of_mem_adelicSchwartz K f_ad.2).coeFn_toLp
      have hint_eq : ∫ a : 𝔸[K], ⟪(adelicSchwartzToL2 K f_ad) a, G a⟫_ℂ ∂(globalAdeleHaar K) =
          ∫ a : 𝔸[K], starRingEnd ℂ (f_ad.1 a) * (G : 𝔸[K] → ℂ) a ∂(globalAdeleHaar K) := by
        refine integral_congr_ae ?_
        filter_upwards [hae_f] with a ha
        rw [ha, RCLike.inner_apply']
      rw [hint_eq, ← hsymm_mp.integral_comp eTot.symm.measurableEmbedding] at h0
      rw [← h0]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
      dsimp only [Function.comp_apply, g_raw, f_ad]
      congr 2
      rw [adelicPureTensor_apply, adeleMixedProdHomeomorph_symm_fst,
        adeleMixedProdHomeomorph_symm_snd]
    have hslice_zero : ∀ f_inf : 𝓢(mixedSpace K, ℂ),
        (fun y : 𝔸ᶠ[K] ↦ ∫ x : mixedSpace K,
          starRingEnd ℂ (f_inf x) * g_raw (x, y) ∂(archSelfDualHaar K))
            =ᵐ[finiteAdelicHaar K] 0 := by
      intro f_inf
      let H : 𝔸ᶠ[K] → ℂ := fun y ↦
        ∫ x : mixedSpace K, starRingEnd ℂ (f_inf x) * g_raw (x, y) ∂(archSelfDualHaar K)
      have hHW_int : ∀ {W : Set 𝔸ᶠ[K]}, IsCompact W → IsOpen W →
          Integrable (W.indicator H) (finiteAdelicHaar K) ∧
          ∀ (f_fin : 𝔸ᶠ[K] → ℂ), f_fin ∈ TauCeti.localSchwartz 𝔸ᶠ[K] →
            ∫ y, f_fin y * W.indicator H y ∂(finiteAdelicHaar K) = 0 := by
        intro W hWc hWo
        have hindW : W.indicator (fun _ ↦ (1 : ℂ)) ∈ TauCeti.localSchwartz 𝔸ᶠ[K] :=
          TauCeti.localSchwartz_indicator_isCompact_isOpen hWc hWo 1
        have hmem2_fW : MemLp (fun p : mixedSpace K × 𝔸ᶠ[K] ↦
            f_inf p.1 * W.indicator (fun _ ↦ (1 : ℂ)) p.2) 2
            ((archSelfDualHaar K).prod (finiteAdelicHaar K)) :=
          (f_inf.memLp 2 (archSelfDualHaar K)).mul_prod
            (TauCeti.localSchwartz_memLp (finiteAdelicHaar K) hindW)
        have hint_jointW : Integrable (fun p : mixedSpace K × 𝔸ᶠ[K] ↦
            starRingEnd ℂ (f_inf p.1 * W.indicator (fun _ ↦ (1 : ℂ)) p.2) * g_raw p)
            ((archSelfDualHaar K).prod (finiteAdelicHaar K)) :=
          integrable_star_mul_of_memLp_two hmem2_fW hg_mem2
        have hint_WH : Integrable (W.indicator H) (finiteAdelicHaar K) := by
          have heq_WH : W.indicator H = fun y ↦
              ∫ x : mixedSpace K,
                starRingEnd ℂ (f_inf x * W.indicator (fun _ ↦ (1 : ℂ)) y) * g_raw (x, y)
                  ∂(archSelfDualHaar K) := by
            ext y
            by_cases hy : y ∈ W <;> simp [H, hy]
          rw [heq_WH]
          exact hint_jointW.integral_prod_right
        refine ⟨hint_WH, fun f_fin hf_fin ↦ ?_⟩
        let f_finW : 𝔸ᶠ[K] → ℂ := fun y ↦
          starRingEnd ℂ (f_fin y) * W.indicator (fun _ ↦ (1 : ℂ)) y
        have hf_finW_mem : f_finW ∈ TauCeti.localSchwartz 𝔸ᶠ[K] :=
          ⟨(IsLocallyConstant.comp hf_fin.1 _).mul hindW.1, hindW.2.mul_left⟩
        have hmem2_ffW : MemLp (fun p : mixedSpace K × 𝔸ᶠ[K] ↦ f_inf p.1 * f_finW p.2) 2
            ((archSelfDualHaar K).prod (finiteAdelicHaar K)) :=
          (f_inf.memLp 2 (archSelfDualHaar K)).mul_prod
            (TauCeti.localSchwartz_memLp (finiteAdelicHaar K) hf_finW_mem)
        have hint_joint_ffW : Integrable (fun p : mixedSpace K × 𝔸ᶠ[K] ↦
            starRingEnd ℂ (f_inf p.1 * f_finW p.2) * g_raw p)
            ((archSelfDualHaar K).prod (finiteAdelicHaar K)) :=
          integrable_star_mul_of_memLp_two hmem2_ffW hg_mem2
        have hfub := integral_prod_symm _ hint_joint_ffW
        rw [horth_prod f_inf f_finW hf_finW_mem] at hfub
        rw [← hfub.symm]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        by_cases hy : y ∈ W
        · simp only [Set.indicator_of_mem hy, f_finW, mul_one, map_mul,
            RingHomCompTriple.comp_apply, RingHom.id_apply]
          dsimp only [H]
          rw [← integral_const_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
        · simp [f_finW, hy]
      let U0 : Set 𝔸ᶠ[K] := (integralAdeles (𝓞 K) K : Set 𝔸ᶠ[K])
      have hU0_c : IsCompact U0 := isCompact_integralAdeles
      have hU0_o : IsOpen U0 := isOpen_integralAdeles (𝓞 K) K
      have hH_loc : ∀ a : 𝔸ᶠ[K],
          ((a + ·) '' U0).indicator H =ᵐ[finiteAdelicHaar K] 0 := by
        intro a
        have hWc : IsCompact ((a + ·) '' U0) := hU0_c.image (continuous_const.add continuous_id)
        have hWo : IsOpen ((a + ·) '' U0) := (Homeomorph.addLeft a).isOpenMap _ hU0_o
        obtain ⟨h1, h2⟩ := hHW_int hWc hWo
        exact ae_eq_zero_of_forall_integral_localSchwartz_eq_zero_of_integrable K h1 h2
      rw [Filter.EventuallyEq, ae_iff]
      let S_H : Set 𝔸ᶠ[K] := {y | H y ≠ 0}
      have hcov : ∀ a : 𝔸ᶠ[K], ∃ U, a ∈ U ∧ IsOpen U ∧ (finiteAdelicHaar K) (S_H ∩ U) = 0 := by
        intro a
        let U : Set 𝔸ᶠ[K] := (a + ·) '' U0
        have hUo : IsOpen U := (Homeomorph.addLeft a).isOpenMap _ hU0_o
        have haU : a ∈ U := ⟨0, zero_mem _, add_zero a⟩
        have hae := hH_loc a
        rw [Filter.EventuallyEq, ae_iff] at hae
        have heq : {y : 𝔸ᶠ[K] | ¬U.indicator H y = (0 : 𝔸ᶠ[K] → ℂ) y} = S_H ∩ U := by
          ext y
          by_cases hy : y ∈ U <;> simp [S_H, hy]
        exact ⟨U, haU, hUo, heq ▸ hae⟩
      choose U haU hUo hUnull using hcov
      obtain ⟨cnt, hcnt, hsub⟩ := TopologicalSpace.isOpen_iUnion_countable U hUo
      have hSH_sub : S_H ⊆ ⋃ a ∈ cnt, S_H ∩ U a := by
        intro z hz
        have hz_mem : z ∈ ⋃ a, U a := mem_iUnion.mpr ⟨z, haU z⟩
        rw [← hsub] at hz_mem
        obtain ⟨a, hac, hza⟩ := mem_iUnion₂.mp hz_mem
        exact mem_iUnion₂.mpr ⟨a, hac, hz, hza⟩
      exact measure_mono_null hSH_sub ((measure_biUnion_null_iff hcnt).mpr fun a _ ↦ hUnull a)
    have _ : SFinite (archSelfDualHaar K) := inferInstance
    have _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
    have _ : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
    have _ : SecondCountableTopology (Lp ℂ 2 (archSelfDualHaar K)) := inferInstance
    have hsep_rng : TopologicalSpace.IsSeparable
        (Set.range (SchwartzMap.toLpCLM ℝ ℂ 2 (archSelfDualHaar K))) :=
      TopologicalSpace.IsSeparable.of_separableSpace _
    obtain ⟨D_lp, hD_sub, hD_cnt, hD_dense⟩ := hsep_rng.exists_countable_dense_subset
    choose f_of hf_of using fun (u : D_lp) ↦ hD_sub u.2
    have _ : Countable D_lp := hD_cnt.to_subtype
    have hg_slice_mem2 : ∀ᵐ y ∂(finiteAdelicHaar K),
        MemLp (fun x ↦ g_raw (x, y)) 2 (archSelfDualHaar K) := by
      have hint_sq : Integrable (fun p : mixedSpace K × 𝔸ᶠ[K] ↦ ‖g_raw p‖ ^ 2)
          ((archSelfDualHaar K).prod (finiteAdelicHaar K)) := hg_mem2.norm.integrable_sq
      have haesm_y : ∀ᵐ y ∂(finiteAdelicHaar K),
          AEStronglyMeasurable (fun x ↦ g_raw (x, y)) (archSelfDualHaar K) :=
        hg_mem2.aestronglyMeasurable.prodMk_right
      filter_upwards [haesm_y, hint_sq.prod_left_ae] with y haesm hint_y
      exact (memLp_two_iff_integrable_sq_norm haesm).mpr hint_y
    have hae_all_D : ∀ᵐ y ∂(finiteAdelicHaar K), ∀ u : D_lp,
        ∫ x : mixedSpace K, starRingEnd ℂ (f_of u x) * g_raw (x, y) ∂(archSelfDualHaar K) = 0 :=
      ae_all_iff.mpr fun u ↦ hslice_zero (f_of u)
    have hae_slice_eq_zero : ∀ᵐ y ∂(finiteAdelicHaar K),
        (fun x ↦ g_raw (x, y)) =ᵐ[archSelfDualHaar K] 0 := by
      filter_upwards [hg_slice_mem2, hae_all_D] with y hgy horth_y
      set Gy : Lp ℂ 2 (archSelfDualHaar K) := hgy.toLp (fun x ↦ g_raw (x, y))
      have hGy_zero : Gy = 0 := by
        have hdense_schwartz : DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (archSelfDualHaar K)) :=
          SchwartzMap.denseRange_toLpCLM (p := 2) (by norm_num)
        have hinner_D : ∀ v ∈ D_lp, ⟪v, Gy⟫_ℂ = 0 := by
          intro v hv
          let u : D_lp := ⟨v, hv⟩
          have hv_eq : v = (f_of u).toLp 2 (archSelfDualHaar K) := by
            simpa using (hf_of u).symm
          rw [hv_eq, L2.inner_def]
          have hae1 := (f_of u).coeFn_toLp 2 (archSelfDualHaar K)
          have hae2 := hgy.coeFn_toLp
          have hint_eq : ∫ x, ⟪((f_of u).toLp 2 (archSelfDualHaar K)) x, Gy x⟫_ℂ
              ∂(archSelfDualHaar K) =
              ∫ x, starRingEnd ℂ (f_of u x) * g_raw (x, y) ∂(archSelfDualHaar K) := by
            refine integral_congr_ae ?_
            filter_upwards [hae1, hae2] with x hx1 hx2
            rw [hx1, hx2, RCLike.inner_apply']
          rw [hint_eq]
          exact horth_y u
        have hinner_all : ∀ v : Lp ℂ 2 (archSelfDualHaar K), ⟪v, Gy⟫_ℂ = 0 := by
          have hcont : Continuous fun v : Lp ℂ 2 (archSelfDualHaar K) ↦ ⟪v, Gy⟫_ℂ :=
            continuous_id.inner continuous_const
          intro v
          have hv_cl : v ∈ closure D_lp := by
            have hv1 : v ∈ closure (Set.range (SchwartzMap.toLpCLM ℝ ℂ 2 (archSelfDualHaar K))) :=
              hdense_schwartz v
            have hv2 : v ∈ closure (closure D_lp) := closure_mono hD_dense hv1
            rwa [closure_closure] at hv2
          exact (isClosed_eq hcont continuous_const).closure_subset_iff.mpr hinner_D hv_cl
        exact inner_self_eq_zero.mp (hinner_all Gy)
      have hae2 : (Gy : mixedSpace K → ℂ) =ᵐ[archSelfDualHaar K] fun x ↦ g_raw (x, y) :=
        hgy.coeFn_toLp
      rw [hGy_zero] at hae2
      exact hae2.symm.trans (Lp.coeFn_zero ℂ 2 (archSelfDualHaar K))
    have hg_raw_ae0 : g_raw =ᵐ[(archSelfDualHaar K).prod (finiteAdelicHaar K)] 0 := by
      have hm : AEMeasurable (fun p : mixedSpace K × 𝔸ᶠ[K] ↦ ‖g_raw p‖ₑ)
          ((archSelfDualHaar K).prod (finiteAdelicHaar K)) := hg_mem2.aestronglyMeasurable.eNorm
      rw [Filter.EventuallyEq, ae_iff]
      have hset : {p : mixedSpace K × 𝔸ᶠ[K] | ¬g_raw p = (0 : mixedSpace K × 𝔸ᶠ[K] → ℂ) p} =
          {p | ‖g_raw p‖ₑ ≠ 0} := by
        ext p; simp
      rw [hset, ← ae_iff]
      change (fun p ↦ ‖g_raw p‖ₑ) =ᵐ[(archSelfDualHaar K).prod (finiteAdelicHaar K)] 0
      rw [← lintegral_eq_zero_iff' hm, lintegral_prod_symm _ hm]
      refine (lintegral_eq_zero_iff' hm.lintegral_prod_left').mpr ?_
      filter_upwards [hae_slice_eq_zero] with y hy
      have hy0 : (fun x ↦ ‖g_raw (x, y)‖ₑ) =ᵐ[archSelfDualHaar K] 0 := by
        filter_upwards [hy] with x hx
        simp [hx]
      rw [lintegral_congr_ae hy0]
      simp
    have hG_ae0 : (G : 𝔸[K] → ℂ) =ᵐ[globalAdeleHaar K] 0 := by
      have hcomp : (G : 𝔸[K] → ℂ) = g_raw ∘ eTot := by
        ext a; simp [g_raw, eTot]
      rw [hcomp]
      exact hmp_tot.quasiMeasurePreserving.ae_eq_comp hg_raw_ae0
    exact Lp.ext_iff.mpr (hG_ae0.trans (Lp.coeFn_zero ℂ 2 (globalAdeleHaar K)).symm)
  intro v
  have hv : v ∈ (S.topologicalClosure : Set (Lp ℂ 2 (globalAdeleHaar K))) := by
    rw [htop]; trivial
  rwa [Submodule.topologicalClosure_coe] at hv

private lemma adelicFourier_four (f : adelicSchwartz K) :
    AdelicTheta.adelicFourier K (AdelicTheta.adelicFourier K
      (AdelicTheta.adelicFourier K (AdelicTheta.adelicFourier K f))) = f := by
  apply Subtype.ext
  ext x
  rw [coe_adelicFourier, coe_adelicFourier, coe_adelicFourier, coe_adelicFourier,
    adelicFourierFun_adelicFourierFun K
      (adelicFourierFun_mem_adelicSchwartz K (adelicFourierFun_mem_adelicSchwartz K f.2)) x,
    adelicFourierFun_adelicFourierFun K f.2 (-x), neg_neg]

/-- **Remark 12 (automorphism part)**: The global adelic Fourier transform defines a `ℂ`-linear
automorphism `adelicFourierEquiv K : adelicSchwartz K ≃ₗ[ℂ] adelicSchwartz K`, with two-sided
inverse given by its threefold iterate `f ↦ (AdelicTheta.adelicFourier K)^3 f`. -/
@[nolint defsWithUnderscore]
def adelicFourierEquiv : adelicSchwartz K ≃ₗ[ℂ] adelicSchwartz K where
  toFun := AdelicTheta.adelicFourier K
  map_add' := (AdelicTheta.adelicFourier K).map_add
  map_smul' := (AdelicTheta.adelicFourier K).map_smul
  invFun f :=
    AdelicTheta.adelicFourier K (AdelicTheta.adelicFourier K (AdelicTheta.adelicFourier K f))
  left_inv f := adelicFourier_four K f
  right_inv f := adelicFourier_four K f

@[simp, grind =]
theorem adelicFourierEquiv_apply (f : adelicSchwartz K) :
    adelicFourierEquiv K f = AdelicTheta.adelicFourier K f := by
  unfold adelicFourierEquiv
  rfl

theorem adelicFourierEquiv_symm_apply (f : adelicSchwartz K) :
    (adelicFourierEquiv K).symm f =
      AdelicTheta.adelicFourier K
        (AdelicTheta.adelicFourier K (AdelicTheta.adelicFourier K f)) := by
  unfold adelicFourierEquiv
  rfl

private lemma inner_adelicSchwartzToL2 (u v : adelicSchwartz K) :
    ⟪adelicSchwartzToL2 K u, adelicSchwartzToL2 K v⟫_ℂ =
      ∫ y : 𝔸[K], starRingEnd ℂ (u.1 y) * v.1 y ∂(globalAdeleHaar K) := by
  rw [L2.inner_def]
  have hu := (memLp_two_of_mem_adelicSchwartz K u.2).coeFn_toLp
  have hv := (memLp_two_of_mem_adelicSchwartz K v.2).coeFn_toLp
  refine integral_congr_ae ?_
  filter_upwards [hu, hv] with y hyu hyv
  rw [adelicSchwartzToL2_apply, adelicSchwartzToL2_apply, hyu, hyv, RCLike.inner_apply']

/-- **Plancherel inner-product identity on `𝒮(𝔸_K)`**: the global adelic Fourier transform preserves
the `L^2(𝔸[K], globalAdeleHaar K)` inner product on `adelicSchwartz K`. -/
theorem adelicFourierPlancherel (f g : adelicSchwartz K) :
    ⟪adelicSchwartzToL2 K (AdelicTheta.adelicFourier K f),
        adelicSchwartzToL2 K (AdelicTheta.adelicFourier K g)⟫_ℂ =
      ⟪adelicSchwartzToL2 K f, adelicSchwartzToL2 K g⟫_ℂ := by
  have _ : SecondCountableTopology 𝔸[K] := secondCountable_adele K
  have _ : BorelSpace (𝔸[K] × 𝔸[K]) := Prod.borelSpace
  have _ : SigmaFinite (globalAdeleHaar K) := sigmaFinite_globalAdeleHaar K
  rw [inner_adelicSchwartzToL2, inner_adelicSchwartzToL2]
  have houter : (fun y : 𝔸[K] ↦
      starRingEnd ℂ ((AdelicTheta.adelicFourier K f).1 y) *
        (AdelicTheta.adelicFourier K g).1 y) =
      fun y : 𝔸[K] ↦ ∫ x : 𝔸[K],
        starRingEnd ℂ (f.1 x) *
          ((AdelicTheta.adelicFourier K g).1 y * globalAddChar K (y * (-x)))
          ∂(globalAdeleHaar K) := by
    ext y
    have hFy : (AdelicTheta.adelicFourier K f).1 y =
        ∫ x : 𝔸[K], f.1 x * globalAddChar K (x * y) ∂(globalAdeleHaar K) := by
      rw [coe_adelicFourier, ← adelicFourierIntegral_eq_adelicFourierFun K f.2 y,
        adelicFourierIntegral_def]
    have hconj : starRingEnd ℂ ((AdelicTheta.adelicFourier K f).1 y) =
        ∫ x : 𝔸[K], starRingEnd ℂ (f.1 x) * globalAddChar K (y * (-x)) ∂(globalAdeleHaar K) := by
      rw [hFy, ← integral_conj]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      have hstar : starRingEnd ℂ (globalAddChar K (x * y)) = star (globalAddChar K (x * y)) := rfl
      rw [map_mul, hstar, ← globalAddChar_neg, show -(x * y) = y * (-x) by ring]
    rw [hconj, ← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
  rw [houter]
  let F : 𝔸[K] × 𝔸[K] → ℂ := fun p ↦
    starRingEnd ℂ (f.1 p.2) *
      ((AdelicTheta.adelicFourier K g).1 p.1 * globalAddChar K (p.1 * (-p.2)))
  have hF_meas : AEStronglyMeasurable F ((globalAdeleHaar K).prod (globalAdeleHaar K)) := by
    have hf_snd : AEStronglyMeasurable (fun p : 𝔸[K] × 𝔸[K] ↦ starRingEnd ℂ (f.1 p.2))
        ((globalAdeleHaar K).prod (globalAdeleHaar K)) :=
      Complex.continuous_conj.comp_aestronglyMeasurable
        ((integrable_of_mem_adelicSchwartz K f.2).1.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd)
    have hFg_fst : AEStronglyMeasurable
        (fun p : 𝔸[K] × 𝔸[K] ↦ (AdelicTheta.adelicFourier K g).1 p.1)
        ((globalAdeleHaar K).prod (globalAdeleHaar K)) :=
      (integrable_of_mem_adelicSchwartz K
        (AdelicTheta.adelicFourier K g).2).1.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst
    have hc_m : Continuous fun p : 𝔸[K] × 𝔸[K] ↦ globalAddChar K (p.1 * (-p.2)) :=
      (continuous_globalAddChar K).comp (continuous_fst.mul continuous_snd.neg)
    exact hf_snd.mul (hFg_fst.mul hc_m.aestronglyMeasurable)
  have hF_int : Integrable F ((globalAdeleHaar K).prod (globalAdeleHaar K)) := by
    have hdom : Integrable (fun p : 𝔸[K] × 𝔸[K] ↦
        ‖(AdelicTheta.adelicFourier K g).1 p.1‖ * ‖f.1 p.2‖)
        ((globalAdeleHaar K).prod (globalAdeleHaar K)) :=
      (integrable_of_mem_adelicSchwartz K (AdelicTheta.adelicFourier K g).2).norm.mul_prod
        (integrable_of_mem_adelicSchwartz K f.2).norm
    refine hdom.mono' hF_meas (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only [F]
    rw [norm_mul, norm_mul, Complex.norm_conj, norm_globalAddChar, mul_one, mul_comm]
  change ∫ y : 𝔸[K], (∫ x : 𝔸[K], F (y, x) ∂(globalAdeleHaar K)) ∂(globalAdeleHaar K) = _
  rw [integral_integral_swap hF_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only [F]
  rw [integral_const_mul]
  congr 1
  have hFg_int : (∫ y : 𝔸[K], (AdelicTheta.adelicFourier K g).1 y * globalAddChar K (y * (-x))
      ∂(globalAdeleHaar K)) = adelicFourierIntegral K (AdelicTheta.adelicFourier K g).1 (-x) := rfl
  rw [hFg_int, adelicFourierIntegral_eq_adelicFourierFun K (AdelicTheta.adelicFourier K g).2 (-x),
    coe_adelicFourier, adelicFourierFun_adelicFourierFun K g.2 (-x), neg_neg]

private lemma norm_adelicSchwartzToL2_adelicFourierEquiv (f : adelicSchwartz K) :
    ‖adelicSchwartzToL2 K (adelicFourierEquiv K f)‖ = ‖adelicSchwartzToL2 K f‖ := by
  have h := adelicFourierPlancherel K f f
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have hsq : ‖adelicSchwartzToL2 K (AdelicTheta.adelicFourier K f)‖ ^ 2 =
      ‖adelicSchwartzToL2 K f‖ ^ 2 := by
    exact_mod_cast h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- **Remark 12 (Plancherel–Parseval unitary extension)**: Unique extension of the global adelic
Fourier transform `adelicFourierEquiv K` from the dense subspace `adelicSchwartz K` to a
`ℂ`-linear isometric equivalence on `L^2(𝔸[K], globalAdeleHaar K)`. -/
@[nolint defsWithUnderscore]
def adelicFourierL2Isometry :
    Lp ℂ 2 (globalAdeleHaar K) ≃ₗᵢ[ℂ] Lp ℂ 2 (globalAdeleHaar K) :=
  (adelicFourierEquiv K).extendOfIsometry
    (adelicSchwartzToL2 K) (adelicSchwartzToL2 K)
    (denseRange_adelicSchwartzToL2 K) (denseRange_adelicSchwartzToL2 K)
    (norm_adelicSchwartzToL2_adelicFourierEquiv K)

@[grind =]
theorem adelicFourierL2Isometry_apply_adelicSchwartzToL2 (f : adelicSchwartz K) :
    adelicFourierL2Isometry K (adelicSchwartzToL2 K f) =
      adelicSchwartzToL2 K (AdelicTheta.adelicFourier K f) :=
  LinearEquiv.extendOfIsometry_eq (adelicFourierEquiv K)
    (adelicSchwartzToL2 K) (adelicSchwartzToL2 K)
    (denseRange_adelicSchwartzToL2 K) (denseRange_adelicSchwartzToL2 K)
    (norm_adelicSchwartzToL2_adelicFourierEquiv K) f

@[grind =]
theorem adelicFourierL2Isometry_symm_apply_adelicSchwartzToL2 (f : adelicSchwartz K) :
    (adelicFourierL2Isometry K).symm (adelicSchwartzToL2 K f) =
      adelicSchwartzToL2 K ((adelicFourierEquiv K).symm f) :=
  LinearEquiv.extendOfIsometry_symm_eq (adelicFourierEquiv K)
    (adelicSchwartzToL2 K) (adelicSchwartzToL2 K)
    (denseRange_adelicSchwartzToL2 K) (denseRange_adelicSchwartzToL2 K)
    (norm_adelicSchwartzToL2_adelicFourierEquiv K) f

end GlobalMeasureAndChar

end Papers.arxiv_2307_12007
