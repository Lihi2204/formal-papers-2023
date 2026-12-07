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
public import PaperLib.NumberTheory.AdelicTheta.Sec2_2_3.ThetaOperator
public import Mathlib.MeasureTheory.Measure.Haar.Quotient
public import Papers.arxiv_2307_12007.SchwartzAndPoisson

import PaperLib.NumberTheory.AdelicAnalysis.SecA_5_3.Measurability
import Mathlib.Topology.Algebra.Group.Quotient
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.NumberTheory.LFunctions.Theta.Inversion
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.IdealLattice
import TauCeti.NumberTheory.NumberField.Global.Adeles.CompactQuotient
import TauCeti.NumberTheory.NumberField.Global.Adeles.LocallyCompact

/-!
# Adelic Poisson Summation Formula and Adelic Riemann–Roch Theorem

This module formalizes Section 3 of Subham De, *Meromorphic Continuation Of Global Zeta Function
For Number Fields* (`arXiv:2307.12007v3`), in Lean with standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_12007.quotientAdeleHaar`,
  `Papers.arxiv_2307_12007.quotientAdeleHaar_univ`,
  `Papers.arxiv_2307_12007.integral_globalAdeleHaar_eq_integral_quotient`: the probability
  additive Haar measure on the compact adele class group $\mathbb{A}_K / K$ induced from the
  self-dual global Haar measure on $\mathbb{A}_K$ via the canonical fundamental domain $D_K$,
  together with the quotient integral unfolding identity.
* `Papers.arxiv_2307_12007.adelicPeriodize`,
  `Papers.arxiv_2307_12007.adelicPeriodizeQuotient`,
  `Papers.arxiv_2307_12007.quotientAddChar`,
  `Papers.arxiv_2307_12007.quotientFourierCoeff`: $K$-periodization
  $\tilde{f}(x) = \sum_{\gamma \in K} f(\gamma + x)$, its continuous descent to $\mathbb{A}_K / K$,
  the induced unitary characters $\psi_{K,\gamma}$ on $\mathbb{A}_K / K$, and Fourier coefficients
  on $\mathbb{A}_K / K$.
* `Papers.arxiv_2307_12007.quotientFourierCoeff_periodize_eq_adelicFourier`,
  `Papers.arxiv_2307_12007.periodize_eq_tsum_quotientFourierCoeff`,
  `Papers.arxiv_2307_12007.periodize_eq_tsum_quotientFourierCoeff_adele`: unfolding identity
  $\widehat{\tilde{f}}|_K = \hat{f}|_K$ and Fourier series expansion of $\tilde{f}$ on $K$ and
  $\mathbb{A}_K$.
* `Papers.arxiv_2307_12007.adelicPoissonSummation_diag`,
  `Papers.arxiv_2307_12007.adelicPoissonSummation_shifted`,
  `Papers.arxiv_2307_12007.exists_adelicSchwartz_shifted_poisson_unphased_ne`: unshifted and
  phase-twisted shifted Poisson summation on $\mathbb{A}_K$, together with a concrete Gaussian
  counterexample over $\mathbb{Q}$ showing that the unphased shifted formula fails at
  $x = (1/2, 0)$.
* `Papers.arxiv_2307_12007.ideleAverage`,
  `Papers.arxiv_2307_12007.adelicRiemannRoch_ideleAverage`: idelic average
  $\sum_{\gamma \in K} f(\gamma g)$ and Tate's Adelic Riemann–Roch identity
  $\sum_{\gamma \in K} f(\gamma g) =
  |g|_{\mathbb{A}_K}^{-1} \sum_{\gamma \in K} \hat{f}(\gamma g^{-1})$.

## Source correspondence

* Section 3 (`arXiv:2307.12007v3`, lines 503–637):
  - Theorem 3.0.1: `adelicPoissonSummation_diag`, `adelicPoissonSummation_shifted`,
    `exists_adelicSchwartz_shifted_poisson_unphased_ne`.
  - Lemma 3.0.2: `quotientFourierCoeff_periodize_eq_adelicFourier`.
  - Lemma 3.0.3: `periodize_eq_tsum_quotientFourierCoeff`,
    `periodize_eq_tsum_quotientFourierCoeff_adele`.
  - Remark 3.0.4: `ideleAverage`.
  - Unlabelled Theorem 3.0.5 (Riemann–Roch Theorem, `main.tex:601–612`, eq. (3.2)):
    `adelicRiemannRoch_ideleAverage`.

## Formalization notes

* In Section 3 (Theorem 3.0.1, eq. (3.1), lines 519 and 590 of `arXiv:2307.12007v3`),
  after proving unshifted Poisson summation
  $\sum_{\gamma \in K} f(\gamma) = \sum_{\gamma \in K} \hat{f}(\gamma)$
  at $x = 0$, the proof deduces $\sum_{\gamma \in K} f(\gamma + x) =
  \sum_{\gamma \in K} \hat{f}(\gamma + x)$ for all $x \in \mathbb{A}_K$ by claiming "$f$ is
  $K$-invariant on $\mathbb{A}_K$". Nonzero functions $f \in \mathcal{S}(\mathbb{A}_K) \subseteq
  L^1(\mathbb{A}_K)$ are not $K$-invariant, and translating $f$ by $x$ multiplies $\hat{f}(\gamma)$
  by $\overline{\psi_K(\gamma x)} = \psi_K(-\gamma x)$ rather than shifting its argument by $x$.
  This discrepancy is demonstrated on $K = \mathbb{Q}$ at $x = (1/2, 0) \in \mathbb{A}_{\mathbb{Q}}$
  with a dilated Gaussian pure tensor (`exists_adelicSchwartz_shifted_poisson_unphased_ne`), and
  the exact phase-twisted shifted identity $\sum_{\gamma \in K} f(\gamma + x) =
  \sum_{\gamma \in K} \hat{f}(\gamma)\,\psi_K(-\gamma x)$ is proved in
  `adelicPoissonSummation_shifted`.
-/

public section

noncomputable section

open Complex Filter IsDedekindDomain IsDedekindDomain.FiniteAdeleRing MeasureTheory Module
  NumberField NumberField.AdelicTheta NumberField.InfinitePlace NumberField.mixedEmbedding Set
  TauCeti TauCeti.GlobalNumberFields TauCeti.LFunctions TauCeti.NumberField.mixedEmbedding
  Topology
open scoped BigOperators ENNReal FourierTransform NNReal NumberField NumberField.AdeleRing
  Pointwise Real SchwartzMap nonZeroDivisors

namespace Papers.arxiv_2307_12007

attribute [local instance] Classical.propDecidable

/-! ### Part 1: Probability Haar Measure on `𝔸_K / K` and Quotient Unfolding -/

section QuotientHaarAndPeriodization

variable (K : Type*) [Field K] [NumberField K]

/-- Local Borel measurable structure on the infinite adele ring. -/
@[nolint defsWithUnderscore]
local instance instMeasurableSpaceInfiniteAdelePRR : MeasurableSpace (InfiniteAdeleRing K) :=
  borel (InfiniteAdeleRing K)

local instance instBorelSpaceInfiniteAdelePRR : BorelSpace (InfiniteAdeleRing K) := ⟨rfl⟩

/-- Local Borel measurable structure on the finite adele ring. -/
@[nolint defsWithUnderscore]
local instance instMeasurableSpaceFiniteAdelePRR : MeasurableSpace 𝔸ᶠ[K] :=
  borel 𝔸ᶠ[K]

local instance instBorelSpaceFiniteAdelePRR : BorelSpace 𝔸ᶠ[K] := ⟨rfl⟩

/-- Local Borel measurable structure on the full adele ring. -/
@[nolint defsWithUnderscore]
local instance instMeasurableSpaceAdelePRR : MeasurableSpace 𝔸[K] :=
  borel 𝔸[K]

local instance instBorelSpaceAdelePRR : BorelSpace 𝔸[K] := ⟨rfl⟩

private lemma polishSpace_adelePRR : PolishSpace 𝔸[K] := by
  have _ : SecondCountableTopology (InfiniteAdeleRing K) :=
    secondCountableTopology_infiniteAdeleRing K
  have _ : SecondCountableTopology 𝔸ᶠ[K] := secondCountableTopology_finiteAdeleRing K
  have _ : SecondCountableTopology 𝔸[K] :=
    (adeleProdHomeomorph K).isEmbedding.secondCountableTopology
  have _ : T2Space (Multiplicative 𝔸[K]) := inferInstanceAs (T2Space 𝔸[K])
  have _ : SecondCountableTopology (Multiplicative 𝔸[K]) :=
    inferInstanceAs (SecondCountableTopology 𝔸[K])
  let _ : PolishSpace (Multiplicative 𝔸[K]) := polishSpace_of_locallyCompact_secondCountable_group
  exact ‹PolishSpace (Multiplicative 𝔸[K])›

private lemma borelSpace_quotientAdelePRR :
    BorelSpace (𝔸[K] ⧸ AdeleRing.principalSubgroup (𝓞 K) K) := by
  have _ : PolishSpace 𝔸[K] := polishSpace_adelePRR K
  have _ : IsClosed (AdeleRing.principalSubgroup (𝓞 K) K : Set 𝔸[K]) :=
    TauCeti.GlobalNumberFields.isClosed_principalSubgroup K
  exact QuotientAddGroup.borelSpace

/-- Probability additive Haar measure on the compact adele class group
`𝔸[K] ⧸ NumberField.AdeleRing.principalSubgroup (𝓞 K) K`, induced from `globalAdeleHaar K` via
the canonical fundamental domain `NumberField.AdeleRing.fundamentalDomain K`. -/
@[nolint defsWithUnderscore]
def quotientAdeleHaar : Measure (𝔸[K] ⧸ AdeleRing.principalSubgroup (𝓞 K) K) :=
  Measure.map (QuotientAddGroup.mk : 𝔸[K] → 𝔸[K] ⧸ AdeleRing.principalSubgroup (𝓞 K) K)
    ((globalAdeleHaar K).restrict (AdeleRing.fundamentalDomain K))

theorem quotientAdeleHaar_def :
    quotientAdeleHaar K =
      Measure.map (QuotientAddGroup.mk : 𝔸[K] → 𝔸[K] ⧸ AdeleRing.principalSubgroup (𝓞 K) K)
        ((globalAdeleHaar K).restrict (AdeleRing.fundamentalDomain K)) := by
  unfold quotientAdeleHaar
  rfl

/-- Under `globalAdeleHaar K`, the canonical fundamental domain `AdeleRing.fundamentalDomain K`
has exact measure `1`. -/
theorem globalAdeleHaar_fundamentalDomain :
    globalAdeleHaar K (AdeleRing.fundamentalDomain K) = 1 := by
  have _ : SecondCountableTopology (InfiniteAdeleRing K) :=
    secondCountableTopology_infiniteAdeleRing K
  have _ : SecondCountableTopology 𝔸ᶠ[K] := secondCountableTopology_finiteAdeleRing K
  have _ : BorelSpace (InfiniteAdeleRing K × 𝔸ᶠ[K]) := Prod.borelSpace
  have _ : (finiteAdelicHaar K).IsAddHaarMeasure := isAddHaarMeasure_finiteAdelicHaar K
  have hpre_prod :
      (adeleProdHomeomorph K).symm ⁻¹' AdeleRing.fundamentalDomain K =
        InfiniteAdeleRing.fundamentalDomain K ×ˢ (integralAdeles (𝓞 K) K : Set 𝔸ᶠ[K]) := by
    ext a
    rw [Set.mem_preimage, adeleProdHomeomorph_symm_apply, Set.mem_prod,
      AdeleRing.mem_fundamentalDomain_iff]
    rfl
  rw [globalAdeleHaar_def,
    Measure.map_apply (adeleProdHomeomorph K).symm.measurable
      (AdeleRing.measurableSet_fundamentalDomain K),
    hpre_prod, Measure.prod_prod]
  have hinf_eq : infiniteSelfDualHaar K (InfiniteAdeleRing.fundamentalDomain K) =
      archSelfDualHaar K (ZSpan.fundamentalDomain (mixedEmbedding.latticeBasis K)) := by
    have hpre_mixed :
        (InfiniteAdeleRing.homeomorphMixedSpace K).symm ⁻¹'
          InfiniteAdeleRing.fundamentalDomain K =
          ZSpan.fundamentalDomain (mixedEmbedding.latticeBasis K) := by
      ext x
      rw [Set.mem_preimage, InfiniteAdeleRing.mem_fundamentalDomain_iff,
        ZSpan.mem_fundamentalDomain, ← mixedEmbedding.mixedSpaceBasis_ringOfIntegers_basis]
      have hcancel :
          InfiniteAdeleRing.ringEquiv_mixedSpace K
            ((InfiniteAdeleRing.homeomorphMixedSpace K).symm x) = x := by
        simpa [InfiniteAdeleRing.homeomorphMixedSpace_apply] using
          (InfiniteAdeleRing.homeomorphMixedSpace K).apply_symm_apply x
      rw [hcancel]
    have hmeas_inf : MeasurableSet (InfiniteAdeleRing.fundamentalDomain K) := by
      rw [InfiniteAdeleRing.fundamentalDomain_def]
      exact InfiniteAdeleRing.measurableSet_fundamentalDomainOfBasis K (RingOfIntegers.basis K)
    rw [infiniteSelfDualHaar_def,
      Measure.map_apply (InfiniteAdeleRing.homeomorphMixedSpace K).symm.measurable hmeas_inf,
      hpre_mixed]
  rw [hinf_eq, archSelfDualHaar_fundamentalDomain_mul_finiteAdelicHaar_integralAdeles]

/-- Total measure `quotientAdeleHaar K Set.univ = 1`. -/
@[simp]
theorem quotientAdeleHaar_univ : quotientAdeleHaar K Set.univ = 1 := by
  have _ : BorelSpace (𝔸[K] ⧸ AdeleRing.principalSubgroup (𝓞 K) K) :=
    borelSpace_quotientAdelePRR K
  rw [quotientAdeleHaar_def,
    Measure.map_apply QuotientAddGroup.continuous_mk.measurable MeasurableSet.univ,
    Set.preimage_univ, Measure.restrict_apply_univ, globalAdeleHaar_fundamentalDomain]

/-- `quotientAdeleHaar K` is a probability measure on `𝔸[K] ⧸ K`. -/
theorem isProbabilityMeasure_quotientAdeleHaar :
    IsProbabilityMeasure (quotientAdeleHaar K) :=
  ⟨quotientAdeleHaar_univ K⟩

/-- `quotientAdeleHaar K` is an additive Haar measure on `𝔸[K] ⧸ K`. -/
theorem isAddHaarMeasure_quotientAdeleHaar :
    (quotientAdeleHaar K).IsAddHaarMeasure := by
  have _ : SecondCountableTopology (InfiniteAdeleRing K) :=
    secondCountableTopology_infiniteAdeleRing K
  have _ : SecondCountableTopology 𝔸ᶠ[K] := secondCountableTopology_finiteAdeleRing K
  have _ : PolishSpace 𝔸[K] := polishSpace_adelePRR K
  have _ : (globalAdeleHaar K).IsAddHaarMeasure := isAddHaarMeasure_globalAdeleHaar K
  have _ : Countable (AdeleRing.principalSubgroup (𝓞 K) K) :=
    AdeleRing.countable_principalSubgroup K
  have _ : BorelSpace (𝔸[K] ⧸ AdeleRing.principalSubgroup (𝓞 K) K) :=
    borelSpace_quotientAdelePRR K
  have hfd := AdeleRing.isAddFundamentalDomain_fundamentalDomain K (globalAdeleHaar K)
  have hfd_op :
      IsAddFundamentalDomain (AdeleRing.principalSubgroup (𝓞 K) K).op
        (AdeleRing.fundamentalDomain K) (globalAdeleHaar K) := by
    refine IsAddFundamentalDomain.mk'
      (AdeleRing.measurableSet_fundamentalDomain K).nullMeasurableSet fun a ↦ ?_
    obtain ⟨ξ, hξ, hξ_uniq⟩ := AdeleRing.existsUnique_sub_algebraMap_mem_fundamentalDomain K a
    refine ⟨⟨AddOpposite.op (algebraMap K 𝔸[K] (-ξ)), ⟨-ξ, rfl⟩⟩, ?_, ?_⟩
    · change a + algebraMap K 𝔸[K] (-ξ) ∈ AdeleRing.fundamentalDomain K
      rwa [map_neg, ← sub_eq_add_neg]
    · rintro ⟨u, ⟨η, hη⟩⟩ hu
      have hu' : a - algebraMap K 𝔸[K] (-η) ∈ AdeleRing.fundamentalDomain K := by
        change a + u.unop ∈ AdeleRing.fundamentalDomain K at hu
        rw [← hη] at hu
        rwa [map_neg, sub_neg_eq_add]
      have hneg_eq : -η = ξ := hξ_uniq (-η) hu'
      have hη_eq : η = -ξ := neg_eq_iff_eq_neg.mp hneg_eq
      apply Subtype.ext
      apply AddOpposite.unop_injective
      rw [AddOpposite.unop_op, ← hη, hη_eq]
  have _ : HasAddFundamentalDomain (AdeleRing.principalSubgroup (𝓞 K) K).op 𝔸[K]
      (globalAdeleHaar K) := ⟨⟨AdeleRing.fundamentalDomain K, hfd_op⟩⟩
  have _ : AddQuotientMeasureEqMeasurePreimage (globalAdeleHaar K) (quotientAdeleHaar K) :=
    hfd_op.addQuotientMeasureEqMeasurePreimage (quotientAdeleHaar_def K)
  have _ : IsProbabilityMeasure (quotientAdeleHaar K) := isProbabilityMeasure_quotientAdeleHaar K
  exact MeasureTheory.AddQuotientMeasureEqMeasurePreimage.addHaarMeasure_quotient
    (globalAdeleHaar K)

/-- `K`-periodization `\tilde{f}(x) = \sum_{\gamma \in K} f(\gamma + x)` on `𝔸[K]`. -/
@[nolint defsWithUnderscore]
def adelicPeriodize (f : 𝔸[K] → ℂ) (x : 𝔸[K]) : ℂ :=
  ∑' γ : K, f (algebraMap K 𝔸[K] γ + x)

theorem adelicPeriodize_def (f : 𝔸[K] → ℂ) (x : 𝔸[K]) :
    adelicPeriodize K f x = ∑' γ : K, f (algebraMap K 𝔸[K] γ + x) := by
  unfold adelicPeriodize
  rfl

/-- `adelicPeriodize K f` is invariant under addition of diagonal elements
`algebraMap K 𝔸[K] γ₀`. -/
theorem adelicPeriodize_add_algebraMap (f : 𝔸[K] → ℂ) (x : 𝔸[K]) (γ₀ : K) :
    adelicPeriodize K f (x + algebraMap K 𝔸[K] γ₀) = adelicPeriodize K f x := by
  rw [adelicPeriodize_def, adelicPeriodize_def]
  let e : K ≃ K := Equiv.subRight γ₀
  rw [← e.tsum_eq]
  refine tsum_congr fun γ ↦ ?_
  have he : e γ = γ - γ₀ := rfl
  rw [he, map_sub]
  congr 1
  abel

/-- Summability of the shifted lattice inverse-polynomial majorant used in periodization. -/
private lemma summable_bound_periodize
    (J₀ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (β : K) (k : ℕ) (hk : finrank ℤ (idealLattice K J₀) < k)
    (c₀ : ℝ) :
    Summable fun γ : K ↦
      if γ - β ∈ (J₀ : FractionalIdeal (𝓞 K)⁰ K) then
        c₀ * ((1 + ‖mixedEmbedding K (γ - β)‖) ^ k)⁻¹
      else 0 := by
  have hlat_sum : Summable fun ℓ : idealLattice K J₀ ↦
      c₀ * ((1 + ‖(ℓ : mixedSpace K)‖) ^ k)⁻¹ :=
    (ZLattice.summable_one_add_norm_pow_inv (idealLattice K J₀) (r := k) hk).mul_left c₀
  let eShift : K ≃ K := Equiv.addRight β
  rw [← eShift.summable_iff]
  have hK : Summable fun η : K ↦
      (J₀ : Set K).indicator
        (fun η ↦ c₀ * ((1 + ‖mixedEmbedding K η‖) ^ k)⁻¹) η := by
    rw [← summable_subtype_iff_indicator (s := (J₀ : Set K))
      (f := fun η ↦ c₀ * ((1 + ‖mixedEmbedding K η‖) ^ k)⁻¹)]
    have hcomp := hlat_sum.comp_injective (idealEquivIdealLattice K J₀).injective
    refine hcomp.congr fun x ↦ ?_
    dsimp only [Function.comp_apply]
    rw [coe_idealEquivIdealLattice]
  refine hK.congr fun η ↦ ?_
  have heη : eShift η = η + β := rfl
  dsimp only [Function.comp_apply]
  rw [heη, add_sub_cancel_right]
  by_cases hη : η ∈ (J₀ : FractionalIdeal (𝓞 K)⁰ K)
  · have hη' : η ∈ (J₀ : Set K) := hη
    rw [Set.indicator_of_mem hη']
    split_ifs
    rfl
  · have hη' : η ∉ (J₀ : Set K) := hη
    rw [Set.indicator_of_notMem hη']
    split_ifs
    rfl

/-- Pointwise norm bound on a neighborhood `U` for the summands of `adelicPeriodize` of a pure
tensor `f_∞ ⊗ 1_{a + Î}`. -/
private lemma norm_pureTensor_indicator_coset_le
    (f_inf : 𝓢(mixedSpace K, ℂ)) (I J₀ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (a β : K)
    (x₀ : 𝔸[K]) (k : ℕ) (C c₀ : ℝ)
    (hC : ∀ y : mixedSpace K, (1 + ‖y‖) ^ k * ‖f_inf y‖ ≤ C)
    (hc₀ : c₀ = C * (2 : ℝ) ^ k *
      (1 + ‖mixedEmbedding K β + InfiniteAdeleRing.ringEquiv_mixedSpace K x₀.1‖) ^ k)
    {U : Set 𝔸[K]}
    (hU_inf : ∀ x ∈ U, ‖InfiniteAdeleRing.ringEquiv_mixedSpace K (x.1 - x₀.1)‖ < 1)
    (hmem_J₀ : ∀ x ∈ U, ∀ γ : K,
      algebraMap K 𝔸ᶠ[K] γ + x.2 ∈
        (algebraMap K 𝔸ᶠ[K] a + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K]) →
      γ - β ∈ (J₀ : FractionalIdeal (𝓞 K)⁰ K))
    (γ : K) {x : 𝔸[K]} (hx : x ∈ U) :
    ‖adelicPureTensor K f_inf
      (((algebraMap K 𝔸ᶠ[K] a + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K])).indicator
        (fun _ ↦ (1 : ℂ))) (algebraMap K 𝔸[K] γ + x)‖ ≤
      if γ - β ∈ (J₀ : FractionalIdeal (𝓞 K)⁰ K) then
        c₀ * ((1 + ‖mixedEmbedding K (γ - β)‖) ^ k)⁻¹
      else 0 := by
  let e_inf : InfiniteAdeleRing K → mixedSpace K := InfiniteAdeleRing.ringEquiv_mixedSpace K
  let v₀ : mixedSpace K := mixedEmbedding K β + e_inf x₀.1
  by_cases hfin : algebraMap K 𝔸ᶠ[K] γ + x.2 ∈
      (algebraMap K 𝔸ᶠ[K] a + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K])
  · have hγJ₀ : γ - β ∈ (J₀ : FractionalIdeal (𝓞 K)⁰ K) := hmem_J₀ x hx γ hfin
    have harg : InfiniteAdeleRing.ringEquiv_mixedSpace K (algebraMap K 𝔸[K] γ + x).1 =
        mixedEmbedding K γ + InfiniteAdeleRing.ringEquiv_mixedSpace K x.1 := by
      have h1 : (algebraMap K 𝔸[K] γ + x).1 = (algebraMap K 𝔸[K] γ).1 + x.1 := rfl
      rw [h1, map_add (InfiniteAdeleRing.ringEquiv_mixedSpace K),
        AdeleRing.algebraMap_fst_def, InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp]
    have hval_eq : ‖adelicPureTensor K f_inf
        (((algebraMap K 𝔸ᶠ[K] a + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K])).indicator
          (fun _ ↦ (1 : ℂ))) (algebraMap K 𝔸[K] γ + x)‖ =
        ‖f_inf (mixedEmbedding K γ + e_inf x.1)‖ := by
      have hsnd : (algebraMap K 𝔸[K] γ + x).2 = algebraMap K 𝔸ᶠ[K] γ + x.2 := rfl
      rw [adelicPureTensor_apply, harg, hsnd, Set.indicator_of_mem hfin, mul_one]
    have hdiff_norm :
        ‖(mixedEmbedding K (γ - β) + v₀) - (mixedEmbedding K γ + e_inf x.1)‖ ≤ 1 := by
      have heq_v : (mixedEmbedding K (γ - β) + v₀) - (mixedEmbedding K γ + e_inf x.1) =
          -InfiniteAdeleRing.ringEquiv_mixedSpace K (x.1 - x₀.1) := by
        dsimp only [v₀, e_inf]
        rw [map_sub (mixedEmbedding K), map_sub (InfiniteAdeleRing.ringEquiv_mixedSpace K)]
        abel
      rw [heq_v, norm_neg]
      exact le_of_lt (hU_inf x hx)
    have h1add₁ : 1 + ‖mixedEmbedding K (γ - β) + v₀‖ ≤
        2 * (1 + ‖mixedEmbedding K γ + e_inf x.1‖) := by
      have htri : ‖mixedEmbedding K (γ - β) + v₀‖ ≤
          ‖(mixedEmbedding K (γ - β) + v₀) - (mixedEmbedding K γ + e_inf x.1)‖ +
            ‖mixedEmbedding K γ + e_inf x.1‖ := by
        calc ‖mixedEmbedding K (γ - β) + v₀‖
            = ‖((mixedEmbedding K (γ - β) + v₀) - (mixedEmbedding K γ + e_inf x.1)) +
                (mixedEmbedding K γ + e_inf x.1)‖ := by abel_nf
          _ ≤ ‖(mixedEmbedding K (γ - β) + v₀) - (mixedEmbedding K γ + e_inf x.1)‖ +
                ‖mixedEmbedding K γ + e_inf x.1‖ := norm_add_le _ _
      linarith [norm_nonneg (mixedEmbedding K γ + e_inf x.1)]
    have h1add₂ : 1 + ‖mixedEmbedding K (γ - β)‖ ≤
        (1 + ‖v₀‖) * (1 + ‖mixedEmbedding K (γ - β) + v₀‖) := by
      have htri : ‖mixedEmbedding K (γ - β)‖ ≤
          ‖mixedEmbedding K (γ - β) + v₀‖ + ‖v₀‖ := norm_le_add_norm_add _ _
      nlinarith [norm_nonneg (mixedEmbedding K (γ - β) + v₀), norm_nonneg v₀]
    have h1add : 1 + ‖mixedEmbedding K (γ - β)‖ ≤
        2 * (1 + ‖v₀‖) * (1 + ‖mixedEmbedding K γ + e_inf x.1‖) := by
      nlinarith [norm_nonneg v₀]
    rw [hval_eq]
    split_ifs
    have hpos : 0 < (1 + ‖mixedEmbedding K (γ - β)‖) ^ k := by positivity
    rw [← div_eq_mul_inv, le_div_iff₀ hpos]
    calc ‖f_inf (mixedEmbedding K γ + e_inf x.1)‖ *
          (1 + ‖mixedEmbedding K (γ - β)‖) ^ k
        ≤ ‖f_inf (mixedEmbedding K γ + e_inf x.1)‖ *
            ((2 * (1 + ‖v₀‖)) ^ k * (1 + ‖mixedEmbedding K γ + e_inf x.1‖) ^ k) := by
          rw [← mul_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1add k)
            (norm_nonneg _)
      _ = (2 * (1 + ‖v₀‖)) ^ k * ((1 + ‖mixedEmbedding K γ + e_inf x.1‖) ^ k *
            ‖f_inf (mixedEmbedding K γ + e_inf x.1)‖) := by ring
      _ ≤ (2 * (1 + ‖v₀‖)) ^ k * C := mul_le_mul_of_nonneg_left (hC _) (by positivity)
      _ = c₀ := by rw [hc₀]; dsimp only [v₀, e_inf]; rw [mul_pow]; ring
  · have hsnd : (algebraMap K 𝔸[K] γ + x).2 = algebraMap K 𝔸ᶠ[K] γ + x.2 := rfl
    rw [adelicPureTensor_apply, hsnd, Set.indicator_of_notMem hfin, mul_zero, norm_zero]
    split_ifs
    · have hC0 : 0 ≤ C := le_trans (by positivity) (hC 0)
      rw [hc₀]
      positivity
    · exact le_rfl

/-- Local uniform bound and continuity for the `K`-periodization of a pure tensor
`f_∞ ⊗ 1_{a + Î}`. -/
private lemma continuous_adelicPeriodize_pureTensor_indicator_coset
    (f_inf : 𝓢(mixedSpace K, ℂ)) (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (a : K) :
    Continuous (adelicPeriodize K (adelicPureTensor K f_inf
      (((algebraMap K 𝔸ᶠ[K] a + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K])).indicator
        (fun _ ↦ (1 : ℂ))))) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  let Uf : Set 𝔸ᶠ[K] := (x₀.2 + ·) '' (finiteIdealHat K 1 : Set 𝔸ᶠ[K])
  have hUf_open : IsOpen Uf :=
    (Homeomorph.addLeft x₀.2).isOpenMap _ (isOpen_finiteIdealHat 1)
  have hx₀_Uf : x₀.2 ∈ Uf := ⟨0, zero_mem _, add_zero x₀.2⟩
  let e_inf : InfiniteAdeleRing K → mixedSpace K := InfiniteAdeleRing.ringEquiv_mixedSpace K
  have he_inf_cont : Continuous e_inf := InfiniteAdeleRing.continuous_ringEquiv_mixedSpace K
  let Uinf : Set (InfiniteAdeleRing K) := {u | ‖e_inf (u - x₀.1)‖ < 1}
  have hUinf_open : IsOpen Uinf :=
    isOpen_lt (continuous_norm.comp (he_inf_cont.comp (continuous_id.sub continuous_const)))
      continuous_const
  have hx₀_Uinf : x₀.1 ∈ Uinf := by
    change ‖InfiniteAdeleRing.ringEquiv_mixedSpace K (x₀.1 - x₀.1)‖ < 1
    rw [sub_self, map_zero, norm_zero]
    exact zero_lt_one
  let U : Set 𝔸[K] := {x : 𝔸[K] | x.1 ∈ Uinf ∧ x.2 ∈ Uf}
  have hU_open : IsOpen U :=
    (hUinf_open.preimage continuous_fst).inter (hUf_open.preimage continuous_snd)
  have hx₀_U : x₀ ∈ U := ⟨hx₀_Uinf, hx₀_Uf⟩
  obtain ⟨dI, aI, hdI, haI⟩ :=
    FractionalIdeal.exists_eq_spanSingleton_mul (I : FractionalIdeal (𝓞 K)⁰ K)
  have hdI_ne : algebraMap (𝓞 K) K dI ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hdI)
  let J₀ : (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
    toPrincipalIdeal (𝓞 K) K (Units.mk0 (algebraMap (𝓞 K) K dI)⁻¹ (inv_ne_zero hdI_ne))
  have hJ₀_coe : (J₀ : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K dI)⁻¹ :=
    coe_toPrincipalIdeal _
  have h1_le_J₀ : (1 : FractionalIdeal (𝓞 K)⁰ K) ≤ J₀ := by
    rw [hJ₀_coe, FractionalIdeal.one_le, FractionalIdeal.mem_spanSingleton]
    exact ⟨dI, by rw [Algebra.smul_def, mul_inv_cancel₀ hdI_ne]⟩
  have hI_le_J₀ : (I : FractionalIdeal (𝓞 K)⁰ K) ≤ J₀ := by
    rw [haI, hJ₀_coe]
    calc FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K dI)⁻¹ *
          (aI : FractionalIdeal (𝓞 K)⁰ K)
        ≤ FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K dI)⁻¹ * 1 :=
          mul_le_mul' le_rfl FractionalIdeal.coeIdeal_le_one
      _ = FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K dI)⁻¹ := mul_one _
  obtain ⟨β, hβ⟩ := exists_algebraMap_sub_mem_finiteIdealHat J₀ (algebraMap K 𝔸ᶠ[K] a - x₀.2)
  have hmem_J₀ : ∀ x ∈ U, ∀ γ : K,
      algebraMap K 𝔸ᶠ[K] γ + x.2 ∈
        (algebraMap K 𝔸ᶠ[K] a + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K]) →
      γ - β ∈ (J₀ : FractionalIdeal (𝓞 K)⁰ K) := by
    intro x hx γ hγ
    rcases hγ with ⟨u, huI, hu_eq⟩
    rcases hx.2 with ⟨w, hw1, hw_eq⟩
    dsimp only at hu_eq hw_eq
    have huJ₀ : u ∈ finiteIdealHat K J₀ := finiteIdealHat_mono hI_le_J₀ huI
    have hwJ₀ : w ∈ finiteIdealHat K J₀ := finiteIdealHat_mono h1_le_J₀ hw1
    have hdiff : algebraMap K 𝔸ᶠ[K] (γ - β) =
        u - w + (algebraMap K 𝔸ᶠ[K] a - x₀.2 - algebraMap K 𝔸ᶠ[K] β) := by
      have h1 : algebraMap K 𝔸ᶠ[K] γ + (x₀.2 + w) = algebraMap K 𝔸ᶠ[K] a + u := by
        rw [hw_eq, hu_eq]
      rw [map_sub]
      calc algebraMap K 𝔸ᶠ[K] γ - algebraMap K 𝔸ᶠ[K] β
          = (algebraMap K 𝔸ᶠ[K] γ + (x₀.2 + w)) - x₀.2 - w - algebraMap K 𝔸ᶠ[K] β := by abel
        _ = (algebraMap K 𝔸ᶠ[K] a + u) - x₀.2 - w - algebraMap K 𝔸ᶠ[K] β := by rw [h1]
        _ = u - w + (algebraMap K 𝔸ᶠ[K] a - x₀.2 - algebraMap K 𝔸ᶠ[K] β) := by abel
    rw [← algebraMap_mem_finiteIdealHat_iff J₀ (γ - β), hdiff]
    exact add_mem (sub_mem huJ₀ hwJ₀) hβ
  set k : ℕ := finrank ℤ (idealLattice K J₀) + 1
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ y : mixedSpace K, (1 + ‖y‖) ^ k * ‖f_inf y‖ ≤ C :=
    ⟨_, fun y ↦ by
      simpa using f_inf.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k, 0)) (k := k) (n := 0)
        le_rfl le_rfl y⟩
  let c₀ : ℝ := C * (2 : ℝ) ^ k * (1 + ‖mixedEmbedding K β + e_inf x₀.1‖) ^ k
  have hcont_term : ∀ γ : K, ContinuousOn
      (fun x : 𝔸[K] ↦ adelicPureTensor K f_inf
        (((algebraMap K 𝔸ᶠ[K] a + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K])).indicator
          (fun _ ↦ (1 : ℂ))) (algebraMap K 𝔸[K] γ + x)) U := by
    intro γ
    have hind_mem : (((algebraMap K 𝔸ᶠ[K] a + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K])).indicator
        (fun _ ↦ (1 : ℂ))) ∈ TauCeti.localSchwartz 𝔸ᶠ[K] :=
      TauCeti.localSchwartz_indicator_isCompact_isOpen
        ((isCompact_finiteIdealHat I).image (continuous_const.add continuous_id))
        ((Homeomorph.addLeft _).isOpenMap _ (isOpen_finiteIdealHat I)) 1
    have hcont_f : Continuous (adelicPureTensor K f_inf
        (((algebraMap K 𝔸ᶠ[K] a + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K])).indicator
          (fun _ ↦ (1 : ℂ)))) :=
      continuous_of_mem_adelicSchwartz K (adelicPureTensor_mem_adelicSchwartz K f_inf hind_mem)
    exact (hcont_f.comp (continuous_const.add continuous_id)).continuousOn
  have hcontOn : ContinuousOn
      (fun x : 𝔸[K] ↦ ∑' γ : K, adelicPureTensor K f_inf
        (((algebraMap K 𝔸ᶠ[K] a + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K])).indicator
          (fun _ ↦ (1 : ℂ))) (algebraMap K 𝔸[K] γ + x)) U :=
    continuousOn_tsum hcont_term (summable_bound_periodize K J₀ β k (by omega) c₀)
      (fun γ x hx ↦ norm_pureTensor_indicator_coset_le K f_inf I J₀ a β x₀ k C c₀
        hC rfl (fun y hy ↦ (hy : y.1 ∈ Uinf ∧ y.2 ∈ Uf).1) hmem_J₀ γ hx)
  change ContinuousAt
    (fun x : 𝔸[K] ↦ ∑' γ : K, adelicPureTensor K f_inf
      (((algebraMap K 𝔸ᶠ[K] a + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K])).indicator
        (fun _ ↦ (1 : ℂ))) (algebraMap K 𝔸[K] γ + x)) x₀
  exact hcontOn.continuousAt (hU_open.mem_nhds hx₀_U)

/-- For every `f ∈ adelicSchwartz K`, its `K`-periodization `adelicPeriodize K f` is continuous
on `𝔸[K]`. -/
theorem continuous_adelicPeriodize {f : 𝔸[K] → ℂ} (hf : f ∈ adelicSchwartz K) :
    Continuous (adelicPeriodize K f) := by
  obtain ⟨n, fi, ff, hff, rfl⟩ := exists_finset_pureTensor_of_mem_adelicSchwartz K hf
  have hsplit : adelicPeriodize K (∑ i : Fin n, adelicPureTensor K (fi i) (ff i)) =
      fun x ↦ ∑ i : Fin n, adelicPeriodize K (adelicPureTensor K (fi i) (ff i)) x := by
    ext x
    rw [adelicPeriodize_def]
    have hsum : ∀ i : Fin n, Summable fun γ : K ↦
        adelicPureTensor K (fi i) (ff i) (algebraMap K 𝔸[K] γ + x) := fun i ↦ by
      simpa using summable_adelicSchwartz_mul_add K
        (adelicPureTensor_mem_adelicSchwartz K (fi i) (hff i)) 1 x
    simp_rw [Finset.sum_apply]
    rw [Summable.tsum_finsetSum fun i _ ↦ hsum i]
    refine Finset.sum_congr rfl fun i _ ↦ (adelicPeriodize_def K _ x).symm
  rw [hsplit]
  refine continuous_finsetSum _ fun i _ ↦ ?_
  obtain ⟨I, s, c, _, hdecomp⟩ := exists_coset_indicator_decomp_of_mem_localSchwartz (hff i)
  have hpure : adelicPeriodize K (adelicPureTensor K (fi i) (ff i)) =
      fun x : 𝔸[K] ↦ ∑ y ∈ s, c y * adelicPeriodize K
        (adelicPureTensor K (fi i)
          (((algebraMap K 𝔸ᶠ[K] y + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K])).indicator
            (fun _ ↦ (1 : ℂ)))) x := by
    ext x
    rw [adelicPeriodize_def]
    have hterm : ∀ γ : K,
        adelicPureTensor K (fi i) (ff i) (algebraMap K 𝔸[K] γ + x) =
        ∑ y ∈ s, c y * adelicPureTensor K (fi i)
          (((algebraMap K 𝔸ᶠ[K] y + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K])).indicator
            (fun _ ↦ (1 : ℂ))) (algebraMap K 𝔸[K] γ + x) := by
      intro γ
      simp only [adelicPureTensor_apply, hdecomp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ by ring
    simp_rw [hterm]
    have hsy : ∀ y ∈ s, Summable fun γ : K ↦ c y * adelicPureTensor K (fi i)
        (((algebraMap K 𝔸ᶠ[K] y + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K])).indicator
          (fun _ ↦ (1 : ℂ))) (algebraMap K 𝔸[K] γ + x) := fun y _ ↦ by
      have hind_mem : (((algebraMap K 𝔸ᶠ[K] y + ·) '' (finiteIdealHat K I : Set 𝔸ᶠ[K])).indicator
          (fun _ ↦ (1 : ℂ))) ∈ TauCeti.localSchwartz 𝔸ᶠ[K] :=
        TauCeti.localSchwartz_indicator_isCompact_isOpen
          ((isCompact_finiteIdealHat I).image (continuous_const.add continuous_id))
          ((Homeomorph.addLeft _).isOpenMap _ (isOpen_finiteIdealHat I)) 1
      have h1 := summable_adelicSchwartz_mul_add K
        (adelicPureTensor_mem_adelicSchwartz K (fi i) hind_mem) 1 x
      simpa using h1.mul_left (c y)
    rw [Summable.tsum_finsetSum hsy]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [tsum_mul_left, adelicPeriodize_def]
  rw [hpure]
  refine continuous_finsetSum _ fun y _ ↦ continuous_const.mul ?_
  exact continuous_adelicPeriodize_pureTensor_indicator_coset K (fi i) I y

/-- Continuous descent of `adelicPeriodize K f` to a continuous function on the compact adele
class group `𝔸[K] ⧸ NumberField.AdeleRing.principalSubgroup (𝓞 K) K`. -/
@[nolint defsWithUnderscore]
def adelicPeriodizeQuotient (f : adelicSchwartz K) :
    C(𝔸[K] ⧸ AdeleRing.principalSubgroup (𝓞 K) K, ℂ) where
  toFun := Quotient.lift (adelicPeriodize K f.1) fun x₁ x₂ hrel ↦ by
    have hmem : -x₁ + x₂ ∈ AdeleRing.principalSubgroup (𝓞 K) K :=
      (QuotientAddGroup.leftRel_apply).mp hrel
    obtain ⟨γ₀, hγ₀⟩ := hmem
    have hx₂ : x₂ = x₁ + algebraMap K 𝔸[K] γ₀ := by
      rw [hγ₀]
      abel
    rw [hx₂, adelicPeriodize_add_algebraMap]
  continuous_toFun := by
    refine (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr ?_
    exact continuous_adelicPeriodize K f.2

/-- Evaluation of `adelicPeriodizeQuotient K f` on the quotient class of an adele `x : 𝔸[K]`. -/
@[simp, grind =]
theorem adelicPeriodizeQuotient_mk (f : adelicSchwartz K) (x : 𝔸[K]) :
    adelicPeriodizeQuotient K f (QuotientAddGroup.mk x) = adelicPeriodize K f.1 x := by
  unfold adelicPeriodizeQuotient
  rfl

/-- **Quotient Integral Unfolding Formula**: for any `g : 𝔸[K] → ℂ` integrable with respect to
`globalAdeleHaar K` whose `K`-periodization descends to an a.e.-measurable function `φ` on
`𝔸[K] ⧸ K`, `∫ x, g x dμ = ∫ q, φ q dμ̄`. -/
theorem integral_globalAdeleHaar_eq_integral_quotient {g : 𝔸[K] → ℂ}
    (hg : Integrable g (globalAdeleHaar K))
    {φ : (𝔸[K] ⧸ AdeleRing.principalSubgroup (𝓞 K) K) → ℂ}
    (hφ_meas : AEStronglyMeasurable φ (quotientAdeleHaar K))
    (hφ_eq : ∀ x : 𝔸[K], φ (QuotientAddGroup.mk x) = adelicPeriodize K g x) :
    ∫ x : 𝔸[K], g x ∂(globalAdeleHaar K) =
      ∫ q : 𝔸[K] ⧸ AdeleRing.principalSubgroup (𝓞 K) K, φ q ∂(quotientAdeleHaar K) := by
  have _ : (globalAdeleHaar K).IsAddHaarMeasure := isAddHaarMeasure_globalAdeleHaar K
  have _ : Countable (AdeleRing.principalSubgroup (𝓞 K) K) :=
    AdeleRing.countable_principalSubgroup K
  have hfd := AdeleRing.isAddFundamentalDomain_fundamentalDomain K (globalAdeleHaar K)
  let eK : K ≃ AdeleRing.principalSubgroup (𝓞 K) K :=
    { toFun := fun γ ↦ ⟨algebraMap K 𝔸[K] γ, ⟨γ, rfl⟩⟩
      invFun := fun u ↦ u.2.choose
      left_inv := fun γ ↦ AdeleRing.algebraMap_injective (𝓞 K) K
        (⟨algebraMap K 𝔸[K] γ, ⟨γ, rfl⟩⟩ : AdeleRing.principalSubgroup (𝓞 K) K).2.choose_spec
      right_inv := fun u ↦ Subtype.ext u.2.choose_spec }
  have hsum_eq : ∀ x : 𝔸[K],
      (∑' u : AdeleRing.principalSubgroup (𝓞 K) K, g (u +ᵥ x)) =
        φ (QuotientAddGroup.mk x) := fun x ↦ by
    rw [hφ_eq x, adelicPeriodize_def, ← eK.tsum_eq]
    rfl
  calc ∫ x : 𝔸[K], g x ∂(globalAdeleHaar K)
      = ∑' u : AdeleRing.principalSubgroup (𝓞 K) K,
          ∫ x in AdeleRing.fundamentalDomain K, g (u +ᵥ x) ∂(globalAdeleHaar K) :=
        hfd.integral_eq_tsum'' g hg
    _ = ∫ x in AdeleRing.fundamentalDomain K,
          (∑' u : AdeleRing.principalSubgroup (𝓞 K) K, g (u +ᵥ x)) ∂(globalAdeleHaar K) := by
        rw [integral_tsum]
        · exact fun u ↦ (hg.1.comp_quasiMeasurePreserving
            (measurePreserving_vadd u (globalAdeleHaar K)).quasiMeasurePreserving).restrict
        · rw [← hfd.lintegral_eq_tsum'' (‖g ·‖ₑ)]
          exact ne_of_lt hg.2
    _ = ∫ x in AdeleRing.fundamentalDomain K,
          φ (QuotientAddGroup.mk x) ∂(globalAdeleHaar K) :=
        setIntegral_congr_fun (AdeleRing.measurableSet_fundamentalDomain K) fun x _ ↦ hsum_eq x
    _ = ∫ q : 𝔸[K] ⧸ AdeleRing.principalSubgroup (𝓞 K) K, φ q ∂(quotientAdeleHaar K) := by
        have _ : BorelSpace (𝔸[K] ⧸ AdeleRing.principalSubgroup (𝓞 K) K) :=
          borelSpace_quotientAdelePRR K
        rw [quotientAdeleHaar_def]
        exact (integral_map QuotientAddGroup.continuous_mk.measurable.aemeasurable hφ_meas).symm

/-- Quotient integral unfolding specialized to `f ∈ adelicSchwartz K`:
`∫ x, f x dμ = ∫ q, adelicPeriodizeQuotient K f q dμ̄`. -/
theorem integral_globalAdeleHaar_eq_integral_adelicPeriodizeQuotient (f : adelicSchwartz K) :
    ∫ x : 𝔸[K], f.1 x ∂(globalAdeleHaar K) =
      ∫ q : 𝔸[K] ⧸ AdeleRing.principalSubgroup (𝓞 K) K,
        adelicPeriodizeQuotient K f q ∂(quotientAdeleHaar K) := by
  have _ : BorelSpace (𝔸[K] ⧸ AdeleRing.principalSubgroup (𝓞 K) K) :=
    borelSpace_quotientAdelePRR K
  exact integral_globalAdeleHaar_eq_integral_quotient K (integrable_of_mem_adelicSchwartz K f.2)
    (adelicPeriodizeQuotient K f).continuous.aestronglyMeasurable
    (adelicPeriodizeQuotient_mk K f)

end QuotientHaarAndPeriodization

/-! ### Part 2: Quotient Characters, Fourier Coefficients, and Lemmas 3 & 4 -/

section QuotientFourierAndPoisson

variable (K : Type*) [Field K] [NumberField K]

/-- Local Borel measurable structure on the full adele ring for quotient Fourier analysis. -/
@[nolint defsWithUnderscore]
local instance instMeasurableSpaceAdeleQFP : MeasurableSpace 𝔸[K] :=
  borel 𝔸[K]

local instance instBorelSpaceAdeleQFP : BorelSpace 𝔸[K] := ⟨rfl⟩

/-- Continuous unitary character on `𝔸[K] ⧸ K` induced by `x ↦ globalAddChar K (x * γ)`
for `γ : K`. -/
@[nolint defsWithUnderscore]
def quotientAddChar (γ : K) : AddChar (𝔸[K] ⧸ AdeleRing.principalSubgroup (𝓞 K) K) ℂ where
  toFun := Quotient.lift (fun x : 𝔸[K] ↦ globalAddChar K (x * algebraMap K 𝔸[K] γ))
    fun x₁ x₂ hrel ↦ by
      have hmem : -x₁ + x₂ ∈ AdeleRing.principalSubgroup (𝓞 K) K :=
        (QuotientAddGroup.leftRel_apply).mp hrel
      obtain ⟨η, hη⟩ := hmem
      have hx₂ : x₂ = x₁ + algebraMap K 𝔸[K] η := by
        rw [hη]
        abel
      rw [hx₂, add_mul, ← map_mul, AddChar.map_add_eq_mul, globalAddChar_algebraMap, mul_one]
  map_zero_eq_one' := by
    change globalAddChar K ((0 : 𝔸[K]) * algebraMap K 𝔸[K] γ) = 1
    rw [zero_mul, AddChar.map_zero_eq_one]
  map_add_eq_mul' q₁ q₂ := by
    obtain ⟨x₁, rfl⟩ := QuotientAddGroup.mk_surjective q₁
    obtain ⟨x₂, rfl⟩ := QuotientAddGroup.mk_surjective q₂
    change globalAddChar K ((x₁ + x₂) * algebraMap K 𝔸[K] γ) =
      globalAddChar K (x₁ * algebraMap K 𝔸[K] γ) * globalAddChar K (x₂ * algebraMap K 𝔸[K] γ)
    rw [add_mul, AddChar.map_add_eq_mul]

@[simp, grind =]
theorem quotientAddChar_mk (γ : K) (x : 𝔸[K]) :
    quotientAddChar K γ (QuotientAddGroup.mk x) =
      globalAddChar K (x * algebraMap K 𝔸[K] γ) := by
  unfold quotientAddChar
  rfl

theorem continuous_quotientAddChar (γ : K) : Continuous (quotientAddChar K γ) :=
  (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr
    ((continuous_globalAddChar K).comp (continuous_id.mul continuous_const))

@[simp, grind =]
theorem norm_quotientAddChar (γ : K) (q : 𝔸[K] ⧸ AdeleRing.principalSubgroup (𝓞 K) K) :
    ‖quotientAddChar K γ q‖ = 1 := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
  rw [quotientAddChar_mk, norm_globalAddChar]

/-- Fourier coefficient of `φ : 𝔸[K] ⧸ K → ℂ` at frequency `γ : K`:
`\hat{φ}(γ) = \int_{\mathbb{A}_K / K} φ(t) ψ_K(t γ) d\bar{t}`. -/
@[nolint defsWithUnderscore]
def quotientFourierCoeff (φ : (𝔸[K] ⧸ AdeleRing.principalSubgroup (𝓞 K) K) → ℂ) (γ : K) : ℂ :=
  ∫ q, φ q * quotientAddChar K γ q ∂(quotientAdeleHaar K)

theorem quotientFourierCoeff_def (φ : (𝔸[K] ⧸ AdeleRing.principalSubgroup (𝓞 K) K) → ℂ) (γ : K) :
    quotientFourierCoeff K φ γ =
      ∫ q, φ q * quotientAddChar K γ q ∂(quotientAdeleHaar K) := by
  unfold quotientFourierCoeff
  rfl

/-- **Lemma 3**: For every `f ∈ adelicSchwartz K` and every `γ : K`, the `γ`-th Fourier
coefficient of the periodized function `\tilde{f}` on `𝔸[K] / K` equals `\hat{f}(γ)`. -/
theorem quotientFourierCoeff_periodize_eq_adelicFourier (f : adelicSchwartz K) (γ : K) :
    quotientFourierCoeff K (adelicPeriodizeQuotient K f) γ =
      adelicFourierFun K f.1 (algebraMap K 𝔸[K] γ) := by
  have _ : BorelSpace (𝔸[K] ⧸ AdeleRing.principalSubgroup (𝓞 K) K) :=
    borelSpace_quotientAdelePRR K
  rw [quotientFourierCoeff_def, ← adelicFourierIntegral_eq_adelicFourierFun K f.2,
    adelicFourierIntegral_def]
  have hchar_meas : AEStronglyMeasurable (fun x : 𝔸[K] ↦ globalAddChar K (x * algebraMap K 𝔸[K] γ))
      (globalAdeleHaar K) :=
    ((continuous_globalAddChar K).comp (continuous_id.mul continuous_const)).aestronglyMeasurable
  have hint_g : Integrable (fun x : 𝔸[K] ↦ f.1 x * globalAddChar K (x * algebraMap K 𝔸[K] γ))
      (globalAdeleHaar K) := by
    simpa only [mul_comm] using
      (integrable_of_mem_adelicSchwartz K f.2).bdd_mul hchar_meas
        (Filter.Eventually.of_forall fun x ↦ by rw [norm_globalAddChar])
  have hcont_φ : Continuous fun q : 𝔸[K] ⧸ AdeleRing.principalSubgroup (𝓞 K) K ↦
      adelicPeriodizeQuotient K f q * quotientAddChar K γ q :=
    (adelicPeriodizeQuotient K f).continuous.mul (continuous_quotientAddChar K γ)
  refine (integral_globalAdeleHaar_eq_integral_quotient K hint_g hcont_φ.aestronglyMeasurable
    fun x ↦ ?_).symm
  rw [adelicPeriodizeQuotient_mk, quotientAddChar_mk, adelicPeriodize_def, adelicPeriodize_def,
    ← tsum_mul_right]
  refine tsum_congr fun η ↦ ?_
  have hmul : (algebraMap K 𝔸[K] η + x) * algebraMap K 𝔸[K] γ =
      algebraMap K 𝔸[K] (η * γ) + x * algebraMap K 𝔸[K] γ := by
    rw [map_mul]
    ring
  rw [hmul, AddChar.map_add_eq_mul, globalAddChar_algebraMap, one_mul]

/-- Fourier transform of an additive translate `y ↦ f (y + x)` of `f ∈ adelicSchwartz K`:
`adelicFourierFun K (fun y ↦ f (y + x)) y =
  adelicFourierFun K f y * starRingEnd ℂ (globalAddChar K (y * x))`. -/
theorem adelicFourierFun_translate {f : 𝔸[K] → ℂ} (hf : f ∈ adelicSchwartz K) (x y : 𝔸[K]) :
    adelicFourierFun K (fun u : 𝔸[K] ↦ f (u + x)) y =
      adelicFourierFun K f y * starRingEnd ℂ (globalAddChar K (y * x)) := by
  have _ : (globalAdeleHaar K).IsAddHaarMeasure := isAddHaarMeasure_globalAdeleHaar K
  have hf_trans : (fun u : 𝔸[K] ↦ f (u + x)) ∈ adelicSchwartz K :=
    translate_mem_adelicSchwartz K hf x
  rw [← adelicFourierIntegral_eq_adelicFourierFun K hf_trans,
    ← adelicFourierIntegral_eq_adelicFourierFun K hf,
    adelicFourierIntegral_def, adelicFourierIntegral_def]
  have hshift : ∫ u : 𝔸[K], f (u + x) * globalAddChar K (u * y) ∂(globalAdeleHaar K) =
      ∫ w : 𝔸[K], f w * globalAddChar K ((w - x) * y) ∂(globalAdeleHaar K) := by
    rw [← MeasureTheory.integral_add_right_eq_self
      (fun w : 𝔸[K] ↦ f w * globalAddChar K ((w - x) * y)) x]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    simp [add_sub_cancel_right]
  rw [hshift, ← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
  have hsub : (w - x) * y = w * y + -(y * x) := by ring
  simp only [hsub, AddChar.map_add_eq_mul, globalAddChar_neg, RCLike.star_def]
  ring

/-- **Shifted Adelic Poisson Summation Formula**: for every `f ∈ adelicSchwartz K` and every
`x ∈ 𝔸[K]`,
`\sum_{\gamma \in K} f(\gamma + x) =
  \sum_{\gamma \in K} \hat{f}(\gamma)\,\overline{\psi_K(\gamma x)}`. -/
theorem adelicPoissonSummation_shifted {f : 𝔸[K] → ℂ} (hf : f ∈ adelicSchwartz K) (x : 𝔸[K]) :
    ∑' γ : K, f (algebraMap K 𝔸[K] γ + x) =
      ∑' γ : K, adelicFourierFun K f (algebraMap K 𝔸[K] γ) *
        starRingEnd ℂ (globalAddChar K (algebraMap K 𝔸[K] γ * x)) := by
  have hpois := adelicPoissonSummation K (translate_mem_adelicSchwartz K hf x)
  rw [hpois]
  refine tsum_congr fun γ ↦ ?_
  exact adelicFourierFun_translate K hf x (algebraMap K 𝔸[K] γ)

/-- **Unshifted Adelic Poisson Summation Formula** (Theorem 3.0.1, $x = 0$): for every
`f ∈ adelicSchwartz K`,
`\sum_{\gamma \in K} f(\gamma) = \sum_{\gamma \in K} \hat{f}(\gamma)`. -/
theorem adelicPoissonSummation_diag {f : 𝔸[K] → ℂ} (hf : f ∈ adelicSchwartz K) :
    ∑' γ : K, f (algebraMap K 𝔸[K] γ) =
      ∑' γ : K, adelicFourierFun K f (algebraMap K 𝔸[K] γ) := by
  have h := adelicPoissonSummation_shifted K hf 0
  simpa only [add_zero, mul_zero, AddChar.map_zero_eq_one, map_one, mul_one] using h

/-- **Fourier Series Expansion on `𝔸[K] / K` (Adele Form)**: for every `f ∈ adelicSchwartz K` and
every `x ∈ 𝔸[K]`,
`\tilde{f}(x) = \sum_{\gamma \in K} \widehat{\tilde{f}}(\gamma)\,\overline{\psi_K(\gamma x)}`. -/
theorem periodize_eq_tsum_quotientFourierCoeff_adele (f : adelicSchwartz K) (x : 𝔸[K]) :
    adelicPeriodize K f.1 x =
      ∑' γ : K, quotientFourierCoeff K (adelicPeriodizeQuotient K f) γ *
        starRingEnd ℂ (globalAddChar K (algebraMap K 𝔸[K] γ * x)) := by
  rw [adelicPeriodize_def, adelicPoissonSummation_shifted K f.2 x]
  refine tsum_congr fun γ ↦ ?_
  rw [quotientFourierCoeff_periodize_eq_adelicFourier]

/-- **Lemma 4**: for every `f ∈ adelicSchwartz K` and every `z ∈ K`,
`\tilde{f}(z) = \sum_{\gamma \in K} \widehat{\tilde{f}}(\gamma)\,\overline{\psi_K(\gamma z)}`. -/
theorem periodize_eq_tsum_quotientFourierCoeff (f : adelicSchwartz K) (z : K) :
    adelicPeriodize K f.1 (algebraMap K 𝔸[K] z) =
      ∑' γ : K, quotientFourierCoeff K (adelicPeriodizeQuotient K f) γ *
        starRingEnd ℂ (globalAddChar K (algebraMap K 𝔸[K] γ * algebraMap K 𝔸[K] z)) :=
  periodize_eq_tsum_quotientFourierCoeff_adele K f (algebraMap K 𝔸[K] z)

end QuotientFourierAndPoisson

/-! ### Part 3: Counterexample to Unphased Shifted Poisson Summation on `ℚ` -/

section ShiftedPoissonCounterexample

/-- Helper: for `K = ℚ`, the inverse different fractional ideal `inverseDifferent ℚ` equals `1`. -/
private lemma inverseDifferent_rat_eq_one : inverseDifferent ℚ = 1 := by
  apply Units.ext
  rw [coe_inverseDifferent, Units.val_one]
  ext a
  rw [FractionalIdeal.mem_dual one_ne_zero]
  constructor
  · intro ha
    obtain ⟨n, hn⟩ := ha 1 (FractionalIdeal.one_mem_one (𝓞 ℚ)⁰)
    simp only [Algebra.traceForm_apply, mul_one, Algebra.trace_self, LinearMap.id_coe, id_eq] at hn
    rw [FractionalIdeal.mem_one_iff]
    refine ⟨Rat.ringOfIntegersEquiv.symm n, ?_⟩
    simp [← hn]
  · intro ha b hb
    rw [FractionalIdeal.mem_one_iff] at ha hb
    rcases ha with ⟨m, rfl⟩
    rcases hb with ⟨n, rfl⟩
    simp only [Algebra.traceForm_apply, Algebra.trace_self, LinearMap.id_coe, id_eq, ← map_mul]
    exact ⟨Rat.ringOfIntegersEquiv (m * n), by simp⟩

private lemma traceDualIdeal_rat_eq_one : traceDualIdeal ℚ 1 = 1 := by
  apply Units.ext
  rw [coe_traceDualIdeal, Units.val_one, ← coe_inverseDifferent, ← Units.val_one,
    ← inverseDifferent_rat_eq_one]

/-- Helper: for `K = ℚ`, `traceToEuclidean ℚ u = u` on `mixedSpace ℚ`. -/
private lemma traceToEuclidean_rat_eq_self (u : mixedSpace ℚ) :
    traceToEuclidean ℚ u = u := by
  refine Prod.ext (funext fun w ↦ ?_) (funext fun w ↦ ?_)
  · simp [traceToEuclidean_apply_isReal]
  · exact absurd w.2 (InfinitePlace.not_isComplex_iff_isReal.mpr
      (Subsingleton.elim Rat.infinitePlace w.1 ▸ Rat.isReal_infinitePlace))

/-- Helper: evaluation of `archGaussian (fun _ ↦ t)` at `c • (1 : mixedSpace ℚ)` on `ℚ`. -/
private lemma archGaussian_rat_smul_one (t c : ℝ) :
    archGaussian (K := ℚ) (fun _ ↦ t) (c • (1 : mixedSpace ℚ)) =
      (Real.exp (-Real.pi * (t * c ^ 2)) : ℂ) := by
  rw [archGaussian_const]
  have h11 : mixedInner ℚ (1 : mixedSpace ℚ) (1 : mixedSpace ℚ) = 1 := by
    have h := mixedInner_mixedEmbedding_traceToEuclidean (K := ℚ) 1 1
    rw [map_one, mul_one, traceToEuclidean_rat_eq_self] at h
    simpa [Algebra.trace_self] using h
  have hbil : mixedInner ℚ (c • (1 : mixedSpace ℚ)) (c • (1 : mixedSpace ℚ)) = c ^ 2 := by
    rw [← mixedInnerBilin_apply]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, mixedInnerBilin_apply, h11]
    ring
  rw [hbil]

/-- Helper: explicit global Fourier transform of the dilated Gaussian pure tensor
`f_2 = exp(-2π ‖x‖²) ⊗ 1_{ℤ̂}` on `𝔸[ℚ]`. -/
private lemma adelicFourierFun_rat_dilatedGaussian (y : 𝔸[ℚ]) :
    adelicFourierFun ℚ
        (adelicPureTensor ℚ (archGaussianSchwartz (K := ℚ) (fun _ ↦ 2) (fun _ ↦ by norm_num))
          ((integralAdeles (𝓞 ℚ) ℚ : Set 𝔸ᶠ[ℚ]).indicator (fun _ ↦ (1 : ℂ)))) y =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        adelicPureTensor ℚ
          (archGaussianSchwartz (K := ℚ) (fun _ ↦ (2⁻¹ : ℝ)) (fun _ ↦ by norm_num))
          ((integralAdeles (𝓞 ℚ) ℚ : Set 𝔸ᶠ[ℚ]).indicator (fun _ ↦ (1 : ℂ))) y := by
  have hind_eq : ((integralAdeles (𝓞 ℚ) ℚ : Set 𝔸ᶠ[ℚ]).indicator (fun _ ↦ (1 : ℂ))) =
      ((0 + ·) '' (finiteIdealHat ℚ 1 : Set 𝔸ᶠ[ℚ])).indicator (fun _ ↦ (1 : ℂ)) := by
    ext v
    have hset : ((0 + ·) '' (finiteIdealHat ℚ 1 : Set 𝔸ᶠ[ℚ])) =
        (integralAdeles (𝓞 ℚ) ℚ : Set 𝔸ᶠ[ℚ]) := by
      ext z
      simp [finiteIdealHat_one]
    rw [hset]
  rw [adelicFourierFun_pureTensor, adelicPureTensor_apply, adelicPureTensor_apply, hind_eq,
    finiteAdelicFourier_indicator_coset ℚ 1 0 y.2]
  have hd_rat : (discr ℚ).natAbs = 1 := by
    have hd : discr ℚ = 1 := NumberField.discr_rat
    rw [hd]
    rfl
  rw [Units.val_one, FractionalIdeal.absNorm_one, Rat.cast_one, hd_rat, Nat.cast_one,
    Real.sqrt_one, inv_one, mul_one, zero_mul, AddChar.map_zero_eq_one,
    mul_one, traceDualIdeal_rat_eq_one, finiteIdealHat_one]
  rw [archTraceFourier_apply, traceToEuclidean_rat_eq_self]
  have hrc : nrComplexPlaces ℚ = 0 := by simp [nrComplexPlaces]
  rw [hrc, pow_zero, Complex.ofReal_one, one_mul]
  have hF : mixedFourier ℚ
      (archGaussianSchwartz (K := ℚ) (fun _ ↦ 2) (fun _ ↦ by norm_num))
      (InfiniteAdeleRing.ringEquiv_mixedSpace ℚ y.1) =
      mixedFourier ℚ (archGaussian (K := ℚ) (fun _ ↦ 2))
        (InfiniteAdeleRing.ringEquiv_mixedSpace ℚ y.1) := by
    have hfun : (archGaussianSchwartz (K := ℚ) (fun _ ↦ 2) (fun _ ↦ by norm_num) :
        mixedSpace ℚ → ℂ) = archGaussian (K := ℚ) (fun _ ↦ 2) :=
      funext (archGaussianSchwartz_apply _ _)
    rw [hfun]
  rw [hF, mixedFourier_archGaussian (fun _ ↦ (2 : ℝ)) (fun _ ↦ by norm_num),
    archGaussianSchwartz_apply]
  have hnorm : archNorm (fun _ : InfinitePlace ℚ ↦ (2 : ℝ)) = 2 := by
    rw [archNorm_apply, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
    have hdeg : Module.finrank ℚ ℚ = 1 := Module.finrank_self ℚ
    rw [hdeg, pow_one]
  rw [hnorm]
  have himg : ((0 + ·) '' (integralAdeles (𝓞 ℚ) ℚ : Set 𝔸ᶠ[ℚ])) =
      (integralAdeles (𝓞 ℚ) ℚ : Set 𝔸ᶠ[ℚ]) := by
    ext z
    simp
  have hfn : (fun _ : InfinitePlace ℚ ↦ (2 : ℝ))⁻¹ =
      (fun _ : InfinitePlace ℚ ↦ (2 : ℝ)⁻¹) := rfl
  rw [himg, hfn, mul_assoc, mul_comm (archGaussian _ _), one_mul]
  ring

/-- **Counterexample to unphased shifted Poisson summation (eq. (3.1) of `arXiv:2307.12007v3`)**:
Over `K = ℚ`, for the Gaussian pure tensor `f = exp(-2π x²) ⊗ 1_{ℤ̂} ∈ adelicSchwartz ℚ` and
`x = (1/2, 0) ∈ 𝔸[ℚ]`, the left-hand side `∑' γ : ℚ, f (γ + x)` and the right-hand side
`∑' γ : ℚ, (𝓕 f)(γ + x)` of the paper's eq. (3.1) are strictly unequal (`LHS < 4/5 < RHS`). -/
theorem exists_adelicSchwartz_shifted_poisson_unphased_ne :
    ∃ (f : adelicSchwartz ℚ) (x : 𝔸[ℚ]),
      ∑' γ : ℚ, f.1 (algebraMap ℚ 𝔸[ℚ] γ + x) ≠
        ∑' γ : ℚ, adelicFourierFun ℚ f.1 (algebraMap ℚ 𝔸[ℚ] γ + x) := by
  classical
  let ind : 𝔸ᶠ[ℚ] → ℂ := (integralAdeles (𝓞 ℚ) ℚ : Set 𝔸ᶠ[ℚ]).indicator (fun _ ↦ (1 : ℂ))
  have hind : ind ∈ TauCeti.localSchwartz 𝔸ᶠ[ℚ] :=
    TauCeti.localSchwartz_indicator_isCompact_isOpen
      (by have h := isCompact_finiteIdealHat (K := ℚ) 1; rwa [finiteIdealHat_one] at h)
      (by have h := isOpen_finiteIdealHat (K := ℚ) 1; rwa [finiteIdealHat_one] at h) 1
  let f : adelicSchwartz ℚ :=
    ⟨adelicPureTensor ℚ (archGaussianSchwartz (K := ℚ) (fun _ ↦ 2) (fun _ ↦ by norm_num)) ind,
      adelicPureTensor_mem_adelicSchwartz ℚ _ hind⟩
  let x : 𝔸[ℚ] :=
    ((InfiniteAdeleRing.ringEquiv_mixedSpace ℚ).symm ((1 / 2 : ℝ) • (1 : mixedSpace ℚ)), 0)
  refine ⟨f, x, ?_⟩
  have hterm_eval : ∀ (t : ℝ) (ht : 0 < t) (γ : ℚ),
      adelicPureTensor ℚ (archGaussianSchwartz (K := ℚ) (fun _ ↦ t) (fun _ ↦ ht)) ind
        (algebraMap ℚ 𝔸[ℚ] γ + x) =
      if h : ∃ n : ℤ, γ = (n : ℚ) then
        (Real.exp (-Real.pi * (t * ((h.choose : ℝ) + 1 / 2) ^ 2)) : ℂ)
      else 0 := by
    intro t ht γ
    have hx1 : (algebraMap ℚ 𝔸[ℚ] γ + x).1 = (algebraMap ℚ 𝔸[ℚ] γ).1 + x.1 := rfl
    have hx2 : (algebraMap ℚ 𝔸[ℚ] γ + x).2 = algebraMap ℚ 𝔸ᶠ[ℚ] γ := by
      change (algebraMap ℚ 𝔸[ℚ] γ).2 + 0 = algebraMap ℚ 𝔸ᶠ[ℚ] γ
      rw [add_zero, AdeleRing.algebraMap_snd_def]
    have hinf_eq : InfiniteAdeleRing.ringEquiv_mixedSpace ℚ (algebraMap ℚ 𝔸[ℚ] γ + x).1 =
        ((γ : ℝ) + 1 / 2) • (1 : mixedSpace ℚ) := by
      rw [hx1, map_add (InfiniteAdeleRing.ringEquiv_mixedSpace ℚ)]
      have hx_inf : InfiniteAdeleRing.ringEquiv_mixedSpace ℚ x.1 =
          (1 / 2 : ℝ) • (1 : mixedSpace ℚ) :=
        (InfiniteAdeleRing.ringEquiv_mixedSpace ℚ).apply_symm_apply _
      have hγ_inf : InfiniteAdeleRing.ringEquiv_mixedSpace ℚ (algebraMap ℚ 𝔸[ℚ] γ).1 =
          (γ : ℝ) • (1 : mixedSpace ℚ) := by
        let φ : ℚ →+* mixedSpace ℚ :=
          (InfiniteAdeleRing.ringEquiv_mixedSpace ℚ).toRingHom.comp
            (algebraMap ℚ (InfiniteAdeleRing ℚ))
        have hφ : φ = algebraMap ℚ (mixedSpace ℚ) := Subsingleton.elim _ _
        have hval : InfiniteAdeleRing.ringEquiv_mixedSpace ℚ (algebraMap ℚ 𝔸[ℚ] γ).1 = φ γ := rfl
        rw [hval, hφ, IsScalarTower.algebraMap_apply ℚ ℝ (mixedSpace ℚ),
          Algebra.algebraMap_eq_smul_one]
        rfl
      rw [hx_inf, hγ_inf, add_smul]
    rw [adelicPureTensor_apply, archGaussianSchwartz_apply, hinf_eq,
      archGaussian_rat_smul_one, hx2]
    have hmem_iff : algebraMap ℚ 𝔸ᶠ[ℚ] γ ∈ (integralAdeles (𝓞 ℚ) ℚ : Set 𝔸ᶠ[ℚ]) ↔
        ∃ n : ℤ, γ = (n : ℚ) := by
      rw [← finiteIdealHat_one, SetLike.mem_coe, algebraMap_mem_finiteIdealHat_iff 1 γ,
        Units.val_one, FractionalIdeal.mem_one_iff]
      constructor
      · rintro ⟨m, rfl⟩
        exact ⟨Rat.ringOfIntegersEquiv m, by simp⟩
      · rintro ⟨n, rfl⟩
        exact ⟨Rat.ringOfIntegersEquiv.symm n, Rat.ringOfIntegersEquiv_symm_apply_coe n⟩
    dsimp only [ind]
    by_cases hγ : ∃ n : ℤ, γ = (n : ℚ)
    · split_ifs
      rw [Set.indicator_of_mem (hmem_iff.mpr hγ), mul_one]
      have hγ_eq : (γ : ℝ) = (hγ.choose : ℝ) := by exact_mod_cast hγ.choose_spec
      rw [hγ_eq]
    · split_ifs
      rw [Set.indicator_of_notMem (mt hmem_iff.mp hγ), mul_zero]
  have htsum_Z : ∀ (t : ℝ) (ht : 0 < t),
      (∑' γ : ℚ, adelicPureTensor ℚ (archGaussianSchwartz (K := ℚ) (fun _ ↦ t) (fun _ ↦ ht)) ind
        (algebraMap ℚ 𝔸[ℚ] γ + x)) =
      ∑' n : ℤ, (Real.exp (-Real.pi * (t * ((n : ℝ) + 1 / 2) ^ 2)) : ℂ) := by
    intro t ht
    simp_rw [hterm_eval t ht]
    have hsupp : Function.support (fun γ : ℚ ↦
        if h : ∃ n : ℤ, γ = (n : ℚ) then
          (Real.exp (-Real.pi * (t * ((h.choose : ℝ) + 1 / 2) ^ 2)) : ℂ)
        else 0) ⊆ Set.range (Int.cast : ℤ → ℚ) := by
      intro γ hγ
      simp only [Function.mem_support, ne_eq] at hγ
      by_contra hnot
      have hne : ¬ ∃ n : ℤ, γ = (n : ℚ) := by
        rintro ⟨n, rfl⟩
        exact hnot ⟨n, rfl⟩
      exact hγ (by split_ifs; rfl)
    rw [← tsum_subtype_eq_of_support_subset hsupp]
    let eZ : ℤ ≃ Set.range (Int.cast : ℤ → ℚ) :=
      Equiv.ofInjective (Int.cast : ℤ → ℚ) Int.cast_injective
    rw [← eZ.tsum_eq]
    refine tsum_congr fun n ↦ ?_
    have hn_mem : ∃ m : ℤ, (eZ n : ℚ) = (m : ℚ) := ⟨n, rfl⟩
    split_ifs
    have hEq : hn_mem.choose = n := Int.cast_injective hn_mem.choose_spec.symm
    rw [hEq]
  have hlhs_re : (∑' γ : ℚ, f.1 (algebraMap ℚ 𝔸[ℚ] γ + x)).re =
      ∑' n : ℤ, Real.exp (-Real.pi * (2 * ((n : ℝ) + 1 / 2) ^ 2)) := by
    have h1 : (∑' γ : ℚ, f.1 (algebraMap ℚ 𝔸[ℚ] γ + x)) =
        ∑' n : ℤ, (Real.exp (-Real.pi * (2 * ((n : ℝ) + 1 / 2) ^ 2)) : ℂ) :=
      htsum_Z 2 (by norm_num)
    rw [h1, ← Complex.ofReal_tsum, Complex.ofReal_re]
  have hrhs_re : (∑' γ : ℚ, adelicFourierFun ℚ f.1 (algebraMap ℚ 𝔸[ℚ] γ + x)).re =
      (Real.sqrt 2)⁻¹ *
        ∑' n : ℤ, Real.exp (-Real.pi * (2⁻¹ * ((n : ℝ) + 1 / 2) ^ 2)) := by
    have hrew : (fun γ : ℚ ↦ adelicFourierFun ℚ f.1 (algebraMap ℚ 𝔸[ℚ] γ + x)) =
        fun γ : ℚ ↦ (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          adelicPureTensor ℚ
            (archGaussianSchwartz (K := ℚ) (fun _ ↦ (2⁻¹ : ℝ)) (fun _ ↦ by norm_num))
            ind (algebraMap ℚ 𝔸[ℚ] γ + x) :=
      funext fun γ ↦ adelicFourierFun_rat_dilatedGaussian (algebraMap ℚ 𝔸[ℚ] γ + x)
    have h1 : (∑' γ : ℚ, adelicFourierFun ℚ f.1 (algebraMap ℚ 𝔸[ℚ] γ + x)) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          ∑' n : ℤ, (Real.exp (-Real.pi * (2⁻¹ * ((n : ℝ) + 1 / 2) ^ 2)) : ℂ) := by
      rw [hrew, tsum_mul_left, htsum_Z (2⁻¹) (by norm_num)]
    rw [h1, ← Complex.ofReal_tsum, ← Complex.ofReal_mul, Complex.ofReal_re]
  let a : ℝ → ℤ → ℝ := fun t n ↦ Real.exp (-Real.pi * (t * ((n : ℝ) + 1 / 2) ^ 2))
  have hsum_Z_pos : ∀ (t : ℝ), 0 < t → Summable (a t) := by
    intro t ht
    have hnat : Summable fun m : ℕ ↦ a t (m : ℤ) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ Real.exp_nonneg _) (fun m ↦ ?_)
        (summable_geometric_of_lt_one (Real.exp_nonneg _)
          (Real.exp_lt_one_iff.mpr (show -Real.pi * t < 0 by nlinarith [Real.pi_pos, ht])))
      dsimp only [a]
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.mpr ?_
      push_cast
      have hm_sq : (m : ℝ) ≤ ((m : ℝ) + 1 / 2) ^ 2 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) m]
      have h1 : (m : ℝ) * (-Real.pi * t) = -Real.pi * (t * (m : ℝ)) := by ring
      have hpit : 0 < Real.pi * t := mul_pos Real.pi_pos ht
      rw [h1]
      nlinarith
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨hnat, ?_⟩
    have hneg_eq : (fun m : ℕ ↦ a t (-(m : ℤ))) =
        fun m : ℕ ↦ if m = 0 then a t 0 else a t ((m - 1 : ℕ) : ℤ) := by
      ext m
      cases m with
      | zero => simp [a]
      | succ k =>
        simp only [a, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Int.cast_neg,
          Int.cast_natCast, Nat.cast_add, Nat.cast_one]
        congr 3
        push_cast
        ring
    rw [hneg_eq]
    have hshift : Summable fun m : ℕ ↦ a t ((m - 1 : ℕ) : ℤ) := by
      rw [← summable_nat_add_iff 1]
      simpa using hnat
    exact hshift.congr_atTop (Filter.eventually_atTop.mpr ⟨1, fun m hm ↦ by
      simp [Nat.ne_of_gt (Nat.lt_of_lt_of_le zero_lt_one hm)]⟩)
  have htsum_symm : ∀ (t : ℝ), 0 < t →
      (∑' n : ℤ, a t n) = 2 * ∑' m : ℕ, a t (m : ℤ) := by
    intro t ht
    let eSum : ℕ ⊕ ℕ ≃ ℤ :=
      { toFun := Sum.elim (fun m : ℕ ↦ (m : ℤ)) (fun m : ℕ ↦ -(m : ℤ) - 1)
        invFun := fun n : ℤ ↦ if 0 ≤ n then Sum.inl n.toNat else Sum.inr (-n - 1).toNat
        left_inv := fun s ↦ by
          rcases s with m | m
          · simp
          · dsimp only [Sum.elim_inr]
            have hm0 : (0 : ℤ) ≤ (m : ℤ) := Nat.cast_nonneg m
            have hneg : ¬ (0 : ℤ) ≤ -(m : ℤ) - 1 := by omega
            rw [ite_eq_right_iff.mpr fun h ↦ (hneg h).elim]
            congr 1
            omega
        right_inv := fun n ↦ by
          by_cases hn : 0 ≤ n
          · simp only [ite_eq_left_iff.mpr fun h ↦ (h hn).elim, Sum.elim_inl]
            omega
          · simp only [ite_eq_right_iff.mpr fun h ↦ (hn h).elim, Sum.elim_inr]
            omega }
    have hs_sum : Summable (fun c : ℕ ⊕ ℕ ↦ a t (eSum c)) :=
      eSum.summable_iff.mpr (hsum_Z_pos t ht)
    rw [← eSum.tsum_eq, Summable.tsum_sum (f := fun c : ℕ ⊕ ℕ ↦ a t (eSum c))
      (hs_sum.comp_injective Sum.inl_injective) (hs_sum.comp_injective Sum.inr_injective)]
    have hneg_term : ∀ m : ℕ, a t (eSum (Sum.inr m)) = a t (m : ℤ) := fun m ↦ by
      simp only [eSum, Equiv.coe_fn_mk, Sum.elim_inr, a, Int.cast_sub, Int.cast_neg,
        Int.cast_natCast, Int.cast_one]
      congr 3
      ring
    simp_rw [hneg_term]
    change (∑' m : ℕ, a t (m : ℤ)) + (∑' m : ℕ, a t (m : ℤ)) = _
    ring
  have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_lt : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hlhs_lt : (∑' n : ℤ, a 2 n) < 4 / 5 := by
    rw [htsum_symm 2 (by norm_num)]
    set r : ℝ := Real.exp (-2 * Real.pi)
    have hr_nonneg : 0 ≤ r := Real.exp_nonneg _
    have hr_lt_fifth : r < 1 / 5 := by
      have hexp_gt : (5 : ℝ) < Real.exp (2 * Real.pi) := by
        have h1 := Real.add_one_le_exp (2 * Real.pi)
        linarith
      have hpos : (0 : ℝ) < Real.exp (2 * Real.pi) := Real.exp_pos _
      have hinv : r = (Real.exp (2 * Real.pi))⁻¹ := by
        dsimp only [r]
        rw [← Real.exp_neg]
        congr 1
        ring
      rw [hinv, inv_lt_comm₀ hpos (by norm_num)]
      linarith
    have hgeom_sum : Summable fun m : ℕ ↦ Real.exp (-Real.pi / 2) * r ^ m :=
      (summable_geometric_of_lt_one hr_nonneg (by linarith)).mul_left _
    have hnat_le : (∑' m : ℕ, a 2 (m : ℤ)) ≤
        ∑' m : ℕ, Real.exp (-Real.pi / 2) * r ^ m := by
      refine ((summable_int_iff_summable_nat_and_neg.mp
        (hsum_Z_pos 2 (by norm_num))).1).tsum_le_tsum (fun m ↦ ?_) hgeom_sum
      dsimp only [a, r]
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      push_cast
      have hm_sq : (m : ℝ) ≤ ((m : ℝ) + 1 / 2) ^ 2 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) m]
      have h1 : -Real.pi / 2 + (m : ℝ) * (-2 * Real.pi) =
          -Real.pi * (2 * ((m : ℝ) + 1 / 4)) := by ring
      have hle : 2 * ((m : ℝ) + 1 / 4) ≤ 2 * ((m : ℝ) + 1 / 2) ^ 2 := by
        nlinarith [sq_nonneg (m : ℝ)]
      rw [h1]
      nlinarith [Real.pi_pos]
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr_nonneg (by linarith)] at hnat_le
    have hexp_half_lt : Real.exp (-Real.pi / 2) < 1 / 4 := by
      have hq : (78 / 100 : ℝ) < Real.pi / 4 := by linarith
      have hexp_q : (2 : ℝ) < Real.exp (Real.pi / 4) := by
        have hsum :=
          Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ Real.pi / 4) 3
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one,
          Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
          div_one, zero_add] at hsum
        nlinarith
      have hsq : Real.exp (Real.pi / 2) = (Real.exp (Real.pi / 4)) ^ 2 := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      have hhalf_gt : (4 : ℝ) < Real.exp (Real.pi / 2) := by
        rw [hsq]
        nlinarith
      have hpos : (0 : ℝ) < Real.exp (Real.pi / 2) := Real.exp_pos _
      have hinv : Real.exp (-Real.pi / 2) = (Real.exp (Real.pi / 2))⁻¹ := by
        rw [← Real.exp_neg]
        congr 1
        ring
      rw [hinv, inv_lt_comm₀ hpos (by norm_num)]
      linarith
    have hden_pos : (0 : ℝ) < 1 - r := by linarith
    have hdiv_lt : Real.exp (-Real.pi / 2) * (1 - r)⁻¹ < 2 / 5 := by
      rw [← div_eq_mul_inv, div_lt_iff₀ hden_pos]
      have h1 : Real.exp (-Real.pi / 2) < (1 / 4 : ℝ) := hexp_half_lt
      have h2 : (8 / 25 : ℝ) < 2 / 5 * (1 - r) := by linarith
      linarith
    linarith
  have hrhs_gt : (4 / 5 : ℝ) < (Real.sqrt 2)⁻¹ * ∑' n : ℤ, a (2⁻¹) n := by
    rw [htsum_symm (2⁻¹) (by norm_num)]
    have hnat_ge : a (2⁻¹) (0 : ℕ) ≤ ∑' m : ℕ, a (2⁻¹) (m : ℤ) :=
      ((summable_int_iff_summable_nat_and_neg.mp (hsum_Z_pos (2⁻¹) (by norm_num))).1).le_tsum
        0 fun _ _ ↦ Real.exp_nonneg _
    have ha0 : a (2⁻¹) (0 : ℕ) = Real.exp (-Real.pi / 8) := by
      dsimp only [a]
      congr 1
      norm_num
      ring
    have hexp_eighth_gt : (3 / 5 : ℝ) < Real.exp (-Real.pi / 8) := by
      have h1 := Real.add_one_le_exp (-Real.pi / 8)
      linarith
    have hsqrt2_lt : Real.sqrt 2 < 3 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hinv_sqrt2_gt : (2 / 3 : ℝ) < (Real.sqrt 2)⁻¹ := by
      rw [lt_inv_comm₀ (by norm_num) (Real.sqrt_pos.mpr (by norm_num))]
      linarith
    have hsum_gt : (6 / 5 : ℝ) < 2 * ∑' m : ℕ, a (2⁻¹) (m : ℤ) := by
      linarith [ha0 ▸ hnat_ge]
    nlinarith
  intro heq
  have hre := congrArg Complex.re heq
  rw [hlhs_re, hrhs_re] at hre
  change (∑' n : ℤ, a 2 n) = (Real.sqrt 2)⁻¹ * ∑' n : ℤ, a (2⁻¹) n at hre
  linarith

end ShiftedPoissonCounterexample

/-! ### Part 4: Idelic Average and Adelic Riemann–Roch Theorem -/

section IdelicAverageAndRiemannRoch

variable (K : Type*) [Field K] [NumberField K]

/-- **Idelic Average**: for `f : 𝔸[K] → ℂ` and an idele `g : IdeleGroup (𝓞 K) K`,
the sum `\sum_{\gamma \in K} f(\gamma g)`. -/
@[nolint defsWithUnderscore]
def ideleAverage (f : 𝔸[K] → ℂ) (g : IdeleGroup (𝓞 K) K) : ℂ :=
  ∑' γ : K, f (algebraMap K 𝔸[K] γ * (g : 𝔸[K]))

theorem ideleAverage_def (f : 𝔸[K] → ℂ) (g : IdeleGroup (𝓞 K) K) :
    ideleAverage K f g = ∑' γ : K, f (algebraMap K 𝔸[K] γ * (g : 𝔸[K])) := by
  unfold ideleAverage
  rfl

/-- **Adelic Riemann–Roch Theorem** (Section 3, unlabelled Theorem 3.4 / 3.0.5,
main.tex:601–612, eq. (3.2)): for every `f ∈ adelicSchwartz K` and every idele
`g : IdeleGroup (𝓞 K) K`,
`\sum_{\gamma \in K} f(\gamma g) =
  |g|_{\mathbb{A}_K}^{-1} \sum_{\gamma \in K} \hat{f}(\gamma g^{-1})`. -/
theorem adelicRiemannRoch_ideleAverage (f : adelicSchwartz K) (g : IdeleGroup (𝓞 K) K) :
    ideleAverage K f g =
      (((ideleNorm g : ℝ≥0) : ℝ)⁻¹ : ℂ) * ideleAverage K (adelicFourier K f) g⁻¹ := by
  have h := adelicRiemannRoch_full K f (g : IdeleClassGroup (𝓞 K) K)
  rw [← QuotientGroup.mk_inv, adelicThetaFull_mk, adelicThetaFull_mk, ideleClassNorm_mk] at h
  exact h

end IdelicAverageAndRiemannRoch

end Papers.arxiv_2307_12007
