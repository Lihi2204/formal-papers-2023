module

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Domingos Djinja, Sergei Silvestrov, and Alex Behakanira Tumwesigye, "Convergence of commutator of
linear integral operators with separable kernel representing monomial covariance type commutation
relations in L_p", arXiv:2305.09851 (v1), https://arxiv.org/abs/2305.09851. Original
paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv-2305.09851/README.md.
-/

public import PaperLib.Analysis.IntegralOperator.RegularKernel
public import Mathlib.MeasureTheory.Integral.IntegrableOn

import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Function.Lp.Duality

/-!
# Preliminaries for Separable-Kernel Integral Operators

Foundational definitions and lemmas for the formalization of Djinja, Silvestrov, and Tumwesigye
(`arXiv:2305.09851v1`):

1. The restricted integral pairing `Papers.«arxiv-2305.09851».integralPairing`, together with its
   algebraic properties, Hölder integrability, and norm bound.
2. Uniqueness of integral pairings on arbitrary measurable domains
   (`integralPairing_eq_iff_restrict` and `integralPairing_eq_iff`), proved via
   `MeasureTheory.Lp.toDual`.
3. Bounded finite-rank separable-kernel integral operators
   `Papers.«arxiv-2305.09851».separableKernelCLM` on `Lp ℝ p μ` (`1 ≤ p ≤ ∞`), built from
   `MeasureTheory.rankOneKernelCLM`, with composition formula, operator-norm bound, and exact a.e.
   product-measure equality characterizations.

## Main declarations

- `Papers.«arxiv-2305.09851».integralPairing`,
  `Papers.«arxiv-2305.09851».integralPairing_def`,
  `Papers.«arxiv-2305.09851».integralPairing_comm`,
  `Papers.«arxiv-2305.09851».integralPairing_add_left`,
  `Papers.«arxiv-2305.09851».integralPairing_add_right`,
  `Papers.«arxiv-2305.09851».integralPairing_smul_left`,
  `Papers.«arxiv-2305.09851».integralPairing_smul_right`,
  `Papers.«arxiv-2305.09851».integralPairing_zero_left`,
  `Papers.«arxiv-2305.09851».integralPairing_zero_right`,
  `Papers.«arxiv-2305.09851».integralPairing_congr_ae`,
  `Papers.«arxiv-2305.09851».integralPairing_eq_integral_indicator`,
  `Papers.«arxiv-2305.09851».integrableOn_mul_of_memLp`,
  `Papers.«arxiv-2305.09851».norm_integralPairing_le`.
- `Papers.«arxiv-2305.09851».integralPairing_eq_iff_restrict`,
  `Papers.«arxiv-2305.09851».integralPairing_eq_iff`.
- `Papers.«arxiv-2305.09851».separableKernelCLM`,
  `Papers.«arxiv-2305.09851».separableKernelCLM_def`,
  `Papers.«arxiv-2305.09851».separableKernelCLM_apply`,
  `Papers.«arxiv-2305.09851».coeFn_separableKernelCLM`,
  `Papers.«arxiv-2305.09851».norm_separableKernelCLM_le`,
  `Papers.«arxiv-2305.09851».separableKernelCLM_mul_apply`,
  `Papers.«arxiv-2305.09851».separableKernelCLM_eq_zero_iff_ae_prod`,
  `Papers.«arxiv-2305.09851».separableKernelCLM_eq_separableKernelCLM_iff_ae_prod`.

## Source correspondence

- `\eqref{QGpairingDefinition}` (`main.tex:227-230`): `integralPairing`.
- `\label{LemmaAllowInfSetsEqLp}` (`main.tex:233-249`): `integralPairing_eq_iff`, generalized by
  `integralPairing_eq_iff_restrict`.
- `\eqref{OpeqnsSKthmGenSeparedKnlsAB}` (`main.tex:255-288`): `separableKernelCLM`,
  `separableKernelCLM_apply`, `coeFn_separableKernelCLM`, `norm_separableKernelCLM_le`,
  `separableKernelCLM_mul_apply`, `separableKernelCLM_eq_zero_iff_ae_prod`,
  `separableKernelCLM_eq_separableKernelCLM_iff_ae_prod`.
-/

public section

namespace Papers.arxiv_2305_09851

open Filter MeasureTheory
open scoped ENNReal Topology

/-! ### Section 1: Restricted integral pairing -/

section IntegralPairing

variable {X : Type*} [MeasurableSpace X]

/-- Integral pairing `Q_Λ(u, v) = ∫ t in Λ, u t * v t ∂μ` of real-valued functions over a subset
`Λ ⊆ X`. -/
@[expose]
noncomputable def integralPairing (μ : Measure X) (Λ : Set X) (u v : X → ℝ) : ℝ :=
  ∫ t in Λ, u t * v t ∂μ

theorem integralPairing_def (μ : Measure X) (Λ : Set X) (u v : X → ℝ) :
    integralPairing μ Λ u v = ∫ t in Λ, u t * v t ∂μ := rfl

theorem integralPairing_comm (μ : Measure X) (Λ : Set X) (u v : X → ℝ) :
    integralPairing μ Λ u v = integralPairing μ Λ v u := by
  simp only [integralPairing, mul_comm]

theorem integralPairing_add_left {μ : Measure X} {Λ : Set X} {u₁ u₂ v : X → ℝ}
    (h₁ : IntegrableOn (fun t ↦ u₁ t * v t) Λ μ)
    (h₂ : IntegrableOn (fun t ↦ u₂ t * v t) Λ μ) :
    integralPairing μ Λ (fun t ↦ u₁ t + u₂ t) v =
      integralPairing μ Λ u₁ v + integralPairing μ Λ u₂ v := by
  simp only [integralPairing, add_mul]
  exact integral_add h₁ h₂

theorem integralPairing_add_right {μ : Measure X} {Λ : Set X} {u v₁ v₂ : X → ℝ}
    (h₁ : IntegrableOn (fun t ↦ u t * v₁ t) Λ μ)
    (h₂ : IntegrableOn (fun t ↦ u t * v₂ t) Λ μ) :
    integralPairing μ Λ u (fun t ↦ v₁ t + v₂ t) =
      integralPairing μ Λ u v₁ + integralPairing μ Λ u v₂ := by
  simp only [integralPairing, mul_add]
  exact integral_add h₁ h₂

theorem integralPairing_smul_left (μ : Measure X) (Λ : Set X) (r : ℝ) (u v : X → ℝ) :
    integralPairing μ Λ (fun t ↦ r * u t) v = r * integralPairing μ Λ u v := by
  simp only [integralPairing, mul_assoc, integral_const_mul]

theorem integralPairing_smul_right (μ : Measure X) (Λ : Set X) (r : ℝ) (u v : X → ℝ) :
    integralPairing μ Λ u (fun t ↦ r * v t) = r * integralPairing μ Λ u v := by
  rw [integralPairing_comm, integralPairing_smul_left, integralPairing_comm]

@[simp]
theorem integralPairing_zero_left (μ : Measure X) (Λ : Set X) (v : X → ℝ) :
    integralPairing μ Λ (fun _ ↦ 0) v = 0 := by
  simp [integralPairing]

@[simp]
theorem integralPairing_zero_right (μ : Measure X) (Λ : Set X) (u : X → ℝ) :
    integralPairing μ Λ u (fun _ ↦ 0) = 0 := by
  simp [integralPairing]

theorem integralPairing_congr_ae {μ : Measure X} {Λ : Set X} {u₁ u₂ v₁ v₂ : X → ℝ}
    (hu : u₁ =ᵐ[μ.restrict Λ] u₂) (hv : v₁ =ᵐ[μ.restrict Λ] v₂) :
    integralPairing μ Λ u₁ v₁ = integralPairing μ Λ u₂ v₂ := by
  refine integral_congr_ae ?_
  filter_upwards [hu, hv] with t htu htv
  rw [htu, htv]

theorem integralPairing_eq_integral_indicator {μ : Measure X} {Λ : Set X} (hΛ : MeasurableSet Λ)
    (u v : X → ℝ) :
    integralPairing μ Λ u v = ∫ t, Λ.indicator u t * v t ∂μ := by
  rw [integralPairing, ← integral_indicator hΛ]
  congr 1
  ext t
  by_cases ht : t ∈ Λ <;> simp [ht]

/-- Hölder integrability on `Λ`: for conjugate exponents `1 ≤ p, q ≤ ∞`, if `u ∈ L^q(μ|_Λ)` and
`v ∈ L^p(μ)`, then `t ↦ u t * v t` is integrable on `Λ`. -/
theorem integrableOn_mul_of_memLp {μ : Measure X} {Λ : Set X} {p q : ℝ≥0∞}
    [p.HolderConjugate q] {u v : X → ℝ} (hu : MemLp u q (μ.restrict Λ)) (hv : MemLp v p μ) :
    IntegrableOn (fun t ↦ u t * v t) Λ μ := by
  have hv' : MemLp v p (μ.restrict Λ) := hv.restrict Λ
  exact memLp_one_iff_integrable.1 (hu.fun_mul hv')

/-- Hölder norm estimate for `integralPairing`. -/
theorem norm_integralPairing_le {μ : Measure X} {Λ : Set X} {p q : ℝ≥0∞}
    [p.HolderConjugate q] {u v : X → ℝ} (hu : MemLp u q (μ.restrict Λ)) (hv : MemLp v p μ) :
    ‖integralPairing μ Λ u v‖ ≤ (eLpNorm u q (μ.restrict Λ) * eLpNorm v p μ).toReal := by
  have hle : ‖integralPairing μ Λ u v‖ₑ ≤ eLpNorm u q (μ.restrict Λ) * eLpNorm v p μ := by
    calc ‖integralPairing μ Λ u v‖ₑ
        ≤ eLpNorm u q (μ.restrict Λ) * eLpNorm v p (μ.restrict Λ) :=
          TauCeti.enorm_integral_mul_le
      _ ≤ eLpNorm u q (μ.restrict Λ) * eLpNorm v p μ :=
          mul_le_mul_right (eLpNorm_mono_measure _ Measure.restrict_le_self) _
  rw [← ENNReal.toReal_ofReal (norm_nonneg _), ofReal_norm]
  exact ENNReal.toReal_mono (ENNReal.mul_lt_top hu.eLpNorm_lt_top hv.eLpNorm_lt_top).ne hle

end IntegralPairing

/-! ### Section 2: Uniqueness of integral pairings on measurable sets -/

section PairingUniqueness

variable {X : Type*} [MeasurableSpace X]

/-- Two functions `f ∈ L^q(μ|_{G₁})` and `g ∈ L^q(μ|_{G₂})` define the same integral pairing
against every `x ∈ L^p(μ)` (with `1 ≤ p, q ≤ ∞` Hölder conjugate and `μ` σ-finite) if and only if
`f = g` a.e. on `G₁ ∩ G₂`, `f = 0` a.e. on `G₁ \ (G₁ ∩ G₂)`, and `g = 0` a.e. on
`G₂ \ (G₁ ∩ G₂)`. -/
theorem integralPairing_eq_iff_restrict {μ : Measure X} [SigmaFinite μ] {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [hpq : p.HolderConjugate q] {G₁ G₂ : Set X} (hG₁ : MeasurableSet G₁)
    (hG₂ : MeasurableSet G₂) {f g : X → ℝ} (hf : MemLp f q (μ.restrict G₁))
    (hg : MemLp g q (μ.restrict G₂)) :
    (∀ x : Lp ℝ p μ, integralPairing μ G₁ f x = integralPairing μ G₂ g x) ↔
      (∀ᵐ t ∂μ.restrict (G₁ ∩ G₂), f t = g t) ∧
        (∀ᵐ t ∂μ.restrict (G₁ \ (G₁ ∩ G₂)), f t = 0) ∧
        (∀ᵐ t ∂μ.restrict (G₂ \ (G₁ ∩ G₂)), g t = 0) := by
  have : Fact (1 ≤ q) := ⟨hpq.symm.one_le⟩
  have hf_ind : MemLp (G₁.indicator f) q μ :=
    (memLp_indicator_iff_restrict hG₁.nullMeasurableSet).2 hf
  have hg_ind : MemLp (G₂.indicator g) q μ :=
    (memLp_indicator_iff_restrict hG₂.nullMeasurableSet).2 hg
  have hpair : (∀ x : Lp ℝ p μ, integralPairing μ G₁ f x = integralPairing μ G₂ g x) ↔
      G₁.indicator f =ᵐ[μ] G₂.indicator g := by
    have htoDual : ∀ x : Lp ℝ p μ,
        Lp.toDual ℝ μ q p (hf_ind.toLp (G₁.indicator f)) x = integralPairing μ G₁ f x := fun x ↦ by
      rw [Lp.toDual_apply, integralPairing_eq_integral_indicator hG₁]
      refine integral_congr_ae ?_
      filter_upwards [hf_ind.coeFn_toLp] with t ht
      rw [ht]
    have htoDual' : ∀ x : Lp ℝ p μ,
        Lp.toDual ℝ μ q p (hg_ind.toLp (G₂.indicator g)) x = integralPairing μ G₂ g x := fun x ↦ by
      rw [Lp.toDual_apply, integralPairing_eq_integral_indicator hG₂]
      refine integral_congr_ae ?_
      filter_upwards [hg_ind.coeFn_toLp] with t ht
      rw [ht]
    constructor
    · intro h
      have hEq : hf_ind.toLp (G₁.indicator f) = hg_ind.toLp (G₂.indicator g) :=
        (Lp.toDual ℝ μ q p).injective (ContinuousLinearMap.ext fun x ↦ by
          rw [htoDual x, htoDual' x, h x])
      exact (hf_ind.coeFn_toLp.symm.trans (by rw [hEq])).trans hg_ind.coeFn_toLp
    · intro h x
      rw [integralPairing_eq_integral_indicator hG₁, integralPairing_eq_integral_indicator hG₂]
      refine integral_congr_ae ?_
      filter_upwards [h] with t ht
      rw [ht]
  rw [hpair]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · rw [ae_restrict_iff' (hG₁.inter hG₂)]
      filter_upwards [h] with t ht ⟨ht₁, ht₂⟩
      simpa only [Set.indicator_of_mem ht₁, Set.indicator_of_mem ht₂] using ht
    · rw [ae_restrict_iff' (hG₁.diff (hG₁.inter hG₂))]
      filter_upwards [h] with t ht ⟨ht₁, ht₁₂⟩
      have ht₂ : t ∉ G₂ := fun h2 ↦ ht₁₂ ⟨ht₁, h2⟩
      simpa only [Set.indicator_of_mem ht₁, Set.indicator_of_notMem ht₂] using ht
    · rw [ae_restrict_iff' (hG₂.diff (hG₁.inter hG₂))]
      filter_upwards [h] with t ht ⟨ht₂, ht₁₂⟩
      have ht₁ : t ∉ G₁ := fun h1 ↦ ht₁₂ ⟨h1, ht₂⟩
      simpa only [Set.indicator_of_notMem ht₁, Set.indicator_of_mem ht₂] using ht.symm
  · rintro ⟨h12, h1, h2⟩
    rw [ae_restrict_iff' (hG₁.inter hG₂)] at h12
    rw [ae_restrict_iff' (hG₁.diff (hG₁.inter hG₂))] at h1
    rw [ae_restrict_iff' (hG₂.diff (hG₁.inter hG₂))] at h2
    filter_upwards [h12, h1, h2] with t ht12 ht1 ht2
    by_cases hG₁t : t ∈ G₁ <;> by_cases hG₂t : t ∈ G₂
    · simp only [Set.indicator_of_mem hG₁t, Set.indicator_of_mem hG₂t]
      exact ht12 ⟨hG₁t, hG₂t⟩
    · simp only [Set.indicator_of_mem hG₁t, Set.indicator_of_notMem hG₂t]
      exact ht1 ⟨hG₁t, fun h ↦ hG₂t h.2⟩
    · simp only [Set.indicator_of_notMem hG₁t, Set.indicator_of_mem hG₂t]
      exact (ht2 ⟨hG₂t, fun h ↦ hG₁t h.1⟩).symm
    · simp only [Set.indicator_of_notMem hG₁t, Set.indicator_of_notMem hG₂t]

/-- Characterization of equal integral pairings `Q_{G₁}(f, x) = Q_{G₂}(g, x)` for all
`x ∈ L^p(μ)` when `f, g ∈ L^q(μ)` on a σ-finite measure space. -/
theorem integralPairing_eq_iff {μ : Measure X} [SigmaFinite μ] {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [p.HolderConjugate q] {G₁ G₂ : Set X} (hG₁ : MeasurableSet G₁)
    (hG₂ : MeasurableSet G₂) {f g : X → ℝ} (hf : MemLp f q μ) (hg : MemLp g q μ) :
    (∀ x : Lp ℝ p μ, integralPairing μ G₁ f x = integralPairing μ G₂ g x) ↔
      (∀ᵐ t ∂μ.restrict (G₁ ∩ G₂), f t = g t) ∧
        (∀ᵐ t ∂μ.restrict (G₁ \ (G₁ ∩ G₂)), f t = 0) ∧
        (∀ᵐ t ∂μ.restrict (G₂ \ (G₁ ∩ G₂)), g t = 0) :=
  integralPairing_eq_iff_restrict hG₁ hG₂ (hf.restrict G₁) (hg.restrict G₂)

end PairingUniqueness

/-! ### Section 3: Finite-rank separable-kernel integral operators -/

section SeparableKernel

variable {X : Type*} [MeasurableSpace X]

/-- Bounded finite-rank integral operator on `Lp ℝ p μ` (`1 ≤ p ≤ ∞`) with separable kernel
`(t, s) ↦ ∑ i, a i t * c i s` integrated over a measurable domain `G ⊆ X`. -/
@[expose]
noncomputable def separableKernelCLM {μ : Measure X} {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [p.HolderConjugate q] {ι : Type*} [Fintype ι] {G : Set X} (hG : MeasurableSet G)
    {a c : ι → X → ℝ} (ha : ∀ i, MemLp (a i) p μ) (hc : ∀ i, MemLp (c i) q (μ.restrict G)) :
    Lp ℝ p μ →L[ℝ] Lp ℝ p μ :=
  ∑ i, rankOneKernelCLM (ha i) ((memLp_indicator_iff_restrict hG.nullMeasurableSet).2 (hc i))

theorem separableKernelCLM_def {μ : Measure X} {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [p.HolderConjugate q] {ι : Type*} [Fintype ι] {G : Set X} (hG : MeasurableSet G)
    {a c : ι → X → ℝ} (ha : ∀ i, MemLp (a i) p μ) (hc : ∀ i, MemLp (c i) q (μ.restrict G)) :
    separableKernelCLM hG ha hc =
      ∑ i, rankOneKernelCLM (ha i) ((memLp_indicator_iff_restrict hG.nullMeasurableSet).2 (hc i)) :=
  rfl

@[simp]
theorem separableKernelCLM_apply {μ : Measure X} {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [p.HolderConjugate q] {ι : Type*} [Fintype ι] {G : Set X} (hG : MeasurableSet G)
    {a c : ι → X → ℝ} (ha : ∀ i, MemLp (a i) p μ) (hc : ∀ i, MemLp (c i) q (μ.restrict G))
    (x : Lp ℝ p μ) :
    separableKernelCLM hG ha hc x = ∑ i, integralPairing μ G (c i) x • (ha i).toLp (a i) := by
  rw [separableKernelCLM_def, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [rankOneKernelCLM_apply, integralPairing_eq_integral_indicator hG]

/-- `separableKernelCLM` acts almost everywhere as the integral operator with separable kernel
`(t, s) ↦ ∑ i, a i t * c i s` over `G`. -/
theorem coeFn_separableKernelCLM {μ : Measure X} {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [p.HolderConjugate q] {ι : Type*} [Fintype ι] {G : Set X} (hG : MeasurableSet G)
    {a c : ι → X → ℝ} (ha : ∀ i, MemLp (a i) p μ) (hc : ∀ i, MemLp (c i) q (μ.restrict G))
    (x : Lp ℝ p μ) :
    separableKernelCLM hG ha hc x =ᵐ[μ] fun t ↦ ∫ s in G, (∑ i, a i t * c i s) * x s ∂μ := by
  have hsum : separableKernelCLM hG ha hc x =ᵐ[μ]
      fun t ↦ ∑ i, (integralPairing μ G (c i) x • (ha i).toLp (a i)) t := by
    rw [separableKernelCLM_apply]
    filter_upwards [Lp.coeFn_finsetSum Finset.univ
      (fun i : ι ↦ integralPairing μ G (c i) x • (ha i).toLp (a i))] with t ht
    simpa only [Finset.sum_apply] using ht
  have hterms : ∀ i : ι, ∀ᵐ t ∂μ,
      (integralPairing μ G (c i) x • (ha i).toLp (a i)) t =
        ∫ s in G, (a i t * c i s) * x s ∂μ := fun i ↦ by
    filter_upwards [Lp.coeFn_smul (integralPairing μ G (c i) x) ((ha i).toLp (a i)),
      (ha i).coeFn_toLp] with t hsmul ha_eq
    rw [hsmul, Pi.smul_apply, ha_eq, smul_eq_mul, integralPairing_def, mul_comm,
      ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun _ ↦ (mul_assoc _ _ _).symm)
  filter_upwards [hsum, ae_all_iff.2 hterms] with t ht hall
  rw [ht]
  have hrewrite : (fun s ↦ (∑ i, a i t * c i s) * x s) =
      fun s ↦ ∑ i, (a i t * c i s) * x s := funext fun _ ↦ Finset.sum_mul ..
  rw [hrewrite, integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ ↦ hall i
  · intro i _
    have hint := integrableOn_mul_of_memLp (hc i) (Lp.memLp x)
    simpa only [mul_assoc] using hint.const_mul (a i t)

/-- Operator-norm bound for `separableKernelCLM`. -/
theorem norm_separableKernelCLM_le {μ : Measure X} {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [p.HolderConjugate q] {ι : Type*} [Fintype ι] {G : Set X} (hG : MeasurableSet G)
    {a c : ι → X → ℝ} (ha : ∀ i, MemLp (a i) p μ) (hc : ∀ i, MemLp (c i) q (μ.restrict G)) :
    ‖separableKernelCLM hG ha hc‖ ≤
      ∑ i, (eLpNorm (a i) p μ * eLpNorm (c i) q (μ.restrict G)).toReal := by
  rw [separableKernelCLM_def]
  refine (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  refine (norm_rankOneKernelCLM_le (ha i)
    ((memLp_indicator_iff_restrict hG.nullMeasurableSet).2 (hc i))).trans_eq ?_
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hG.nullMeasurableSet]

private theorem coeFn_finsetSum_smul_lp {μ : Measure X} {p : ℝ≥0∞} {ι : Type*} [Fintype ι]
    (r : ι → ℝ) (v : ι → Lp ℝ p μ) :
    (∑ i : ι, r i • v i : Lp ℝ p μ) =ᵐ[μ] fun t ↦ ∑ i : ι, r i * v i t := by
  have hsmul : ∀ i : ι, ∀ᵐ t ∂μ, (r i • v i) t = r i * v i t := fun i ↦ by
    filter_upwards [Lp.coeFn_smul (r i) (v i)] with t ht
    rw [ht, Pi.smul_apply, smul_eq_mul]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i : ι ↦ r i • v i),
    ae_all_iff.2 hsmul] with t ht hall
  rw [ht, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ hall i

private theorem ae_prod_zero_iff_ae_ae_swap {μ ν : Measure X} [SFinite μ] [SFinite ν]
    {K : X × X → ℝ} (hK : AEStronglyMeasurable K (μ.prod ν)) :
    (∀ᵐ z ∂μ.prod ν, K z = 0) ↔ ∀ᵐ s ∂ν, ∀ᵐ t ∂μ, K (t, s) = 0 := by
  let K' : X × X → ℝ := hK.mk K
  have hKK' : K =ᵐ[μ.prod ν] K' := hK.ae_eq_mk
  have hset : MeasurableSet {z : X × X | K' z = 0} :=
    hK.stronglyMeasurable_mk.measurable (measurableSet_singleton 0)
  have hswap : ∀ᵐ s ∂ν, ∀ᵐ t ∂μ, K (t, s) = K' (t, s) :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hKK')
  calc (∀ᵐ z ∂μ.prod ν, K z = 0)
      ↔ ∀ᵐ z ∂μ.prod ν, K' z = 0 :=
        ⟨fun h ↦ h.mp (hKK'.mono fun _ h1 h2 ↦ h1.symm.trans h2),
         fun h ↦ h.mp (hKK'.mono fun _ h1 h2 ↦ h1.trans h2)⟩
    _ ↔ ∀ᵐ s ∂ν, ∀ᵐ t ∂μ, K' (t, s) = 0 :=
        (Measure.ae_prod_iff_ae_ae hset).trans (Measure.ae_ae_comm hset)
    _ ↔ ∀ᵐ s ∂ν, ∀ᵐ t ∂μ, K (t, s) = 0 := by
        constructor <;> intro h <;>
        · filter_upwards [h, hswap] with s hs hts
          filter_upwards [hs, hts] with t ht heq
          first | exact heq.trans ht | exact heq.symm.trans ht

/-- Composition formula for two finite-rank separable-kernel integral operators. -/
theorem separableKernelCLM_mul_apply {μ : Measure X} {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [p.HolderConjugate q] {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {G₁ G₂ : Set X} (hG₁ : MeasurableSet G₁) (hG₂ : MeasurableSet G₂)
    {a c : ι₁ → X → ℝ} (ha : ∀ i, MemLp (a i) p μ) (hc : ∀ i, MemLp (c i) q (μ.restrict G₁))
    {b e : ι₂ → X → ℝ} (hb : ∀ j, MemLp (b j) p μ) (he : ∀ j, MemLp (e j) q (μ.restrict G₂))
    (x : Lp ℝ p μ) :
    (separableKernelCLM hG₁ ha hc * separableKernelCLM hG₂ hb he) x =
      ∑ i, ∑ j, (integralPairing μ G₁ (c i) (b j) * integralPairing μ G₂ (e j) x) •
        (ha i).toLp (a i) := by
  rw [mul_apply_eq_comp, separableKernelCLM_apply, separableKernelCLM_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_smul]
  congr 1
  have hsum : (∑ j, integralPairing μ G₂ (e j) x • (hb j).toLp (b j) : Lp ℝ p μ) =ᵐ[μ]
      fun t ↦ ∑ j, integralPairing μ G₂ (e j) x * b j t := by
    filter_upwards [coeFn_finsetSum_smul_lp (fun j ↦ integralPairing μ G₂ (e j) x)
      (fun j ↦ (hb j).toLp (b j)), ae_all_iff.2 (fun j ↦ (hb j).coeFn_toLp)] with t ht hbeq
    rw [ht]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hbeq j]
  rw [integralPairing_congr_ae .rfl (ae_restrict_of_ae hsum), integralPairing_def]
  have hmul : (fun t ↦ c i t * ∑ j, integralPairing μ G₂ (e j) x * b j t) =
      fun t ↦ ∑ j, integralPairing μ G₂ (e j) x * (c i t * b j t) := by
    ext t
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hmul, integral_finsetSum]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, mul_comm, integralPairing_def]
    rfl
  · intro j _
    exact (integrableOn_mul_of_memLp (hc i) (hb j)).const_mul _

/-- A finite-rank separable-kernel operator on a σ-finite measure space vanishes if and only if
its kernel `(t, s) ↦ ∑ i, a i t * c i s` vanishes almost everywhere with respect to
`μ.prod (μ.restrict G)`. -/
theorem separableKernelCLM_eq_zero_iff_ae_prod {μ : Measure X} [SigmaFinite μ] {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [p.HolderConjugate q] {ι : Type*} [Fintype ι] {G : Set X}
    (hG : MeasurableSet G) {a c : ι → X → ℝ} (ha : ∀ i, MemLp (a i) p μ)
    (hc : ∀ i, MemLp (c i) q (μ.restrict G)) :
    separableKernelCLM hG ha hc = 0 ↔
      ∀ᵐ z : X × X ∂(μ.prod (μ.restrict G)), ∑ i, a i z.1 * c i z.2 = 0 := by
  classical
  -- Choose a finite basis `B` of the finite-dimensional span of `{a_i}` in `Lp ℝ p μ`.
  let V : Submodule ℝ (Lp ℝ p μ) := Submodule.span ℝ (Set.range fun i ↦ (ha i).toLp (a i))
  have : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  let n : ℕ := Module.finrank ℝ V
  let B : Module.Basis (Fin n) ℝ V := Module.finBasis ℝ V
  let M : ι → Fin n → ℝ := fun i α ↦ B.repr ⟨(ha i).toLp (a i), Submodule.subset_span ⟨i, rfl⟩⟩ α
  let w : Fin n → Lp ℝ p μ := fun α ↦ (B α : Lp ℝ p μ)
  have ha_expand : ∀ i : ι, (ha i).toLp (a i) = ∑ α : Fin n, M i α • w α := fun i ↦ by
    have hval := congrArg Subtype.val
      (B.sum_repr ⟨(ha i).toLp (a i), Submodule.subset_span ⟨i, rfl⟩⟩).symm
    simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, w] using hval
  let η : Fin n → X → ℝ := fun α s ↦ ∑ i : ι, M i α * c i s
  have hη_mem : ∀ α : Fin n, MemLp (η α) q (μ.restrict G) := fun α ↦ by
    simpa only [η, Finset.sum_apply] using
      memLp_finsetSum (Finset.univ : Finset ι) fun i _ ↦ (hc i).const_mul (M i α)
  have hop_eq : ∀ x : Lp ℝ p μ,
      separableKernelCLM hG ha hc x = ∑ α : Fin n, integralPairing μ G (η α) x • w α := fun x ↦ by
    rw [separableKernelCLM_apply]
    have h1 : (∑ i : ι, integralPairing μ G (c i) x • (ha i).toLp (a i)) =
        ∑ i : ι, ∑ α : Fin n, (M i α * integralPairing μ G (c i) x) • w α :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [ha_expand i, Finset.smul_sum]
        exact Finset.sum_congr rfl fun α _ ↦ by rw [smul_smul, mul_comm]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [← Finset.sum_smul]
    congr 1
    rw [integralPairing_def]
    have hmul : (fun s ↦ η α s * x s) = fun s ↦ ∑ i : ι, M i α * (c i s * x s) := by
      ext s; simp only [η, Finset.sum_mul, mul_assoc]
    rw [hmul, integral_finsetSum]
    · exact Finset.sum_congr rfl fun i _ ↦ by rw [integral_const_mul, integralPairing_def]
    · exact fun i _ ↦ (integrableOn_mul_of_memLp (hc i) (Lp.memLp x)).const_mul _
  have hw_li : LinearIndependent ℝ w := by
    rw [Fintype.linearIndependent_iff]
    intro f hf
    exact (Fintype.linearIndependent_iff.1 B.linearIndependent) f <| Subtype.ext <| by
      simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, ZeroMemClass.coe_zero,
        w] using hf
  have hop_zero : separableKernelCLM hG ha hc = 0 ↔
      ∀ α : Fin n, ∀ᵐ s ∂μ.restrict G, η α s = 0 := by
    constructor
    · intro h α
      have hpair : ∀ x : Lp ℝ p μ, integralPairing μ G (η α) x = 0 := fun x ↦
        (Fintype.linearIndependent_iff.1 hw_li) (fun β ↦ integralPairing μ G (η β) x)
          (by rw [← hop_eq x, h, zero_apply]) α
      have hiff := (integralPairing_eq_iff_restrict (μ := μ) (p := p) (q := q) hG hG
        (hη_mem α) MemLp.zero').1 (fun x ↦ by rw [hpair x, integralPairing_zero_left])
      simpa only [Set.inter_self] using hiff.1
    · intro hη0
      refine ContinuousLinearMap.ext fun x ↦ ?_
      rw [zero_apply, hop_eq x]
      exact Finset.sum_eq_zero fun α _ ↦ by
        rw [integralPairing_congr_ae (hη0 α) .rfl, integralPairing_zero_left, zero_smul]
  have ha_ae : ∀ i : ι, a i =ᵐ[μ] fun t ↦ ∑ α : Fin n, M i α * w α t := fun i ↦ by
    filter_upwards [(ha i).coeFn_toLp, coeFn_finsetSum_smul_lp (M i) w] with t hta htsum
    rw [← hta, ha_expand i, htsum]
  have hkern_ae_t : ∀ᵐ t ∂μ, ∀ s : X,
      ∑ i : ι, a i t * c i s = ∑ α : Fin n, w α t * η α s := by
    filter_upwards [ae_all_iff.2 ha_ae] with t ht s
    calc ∑ i : ι, a i t * c i s
        = ∑ i : ι, (∑ α : Fin n, M i α * w α t) * c i s :=
          Finset.sum_congr rfl fun i _ ↦ by rw [ht i]
      _ = ∑ i : ι, ∑ α : Fin n, w α t * (M i α * c i s) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun α _ ↦ by ring
      _ = ∑ α : Fin n, ∑ i : ι, w α t * (M i α * c i s) := Finset.sum_comm
      _ = ∑ α : Fin n, w α t * η α s :=
          Finset.sum_congr rfl fun α _ ↦ by rw [← Finset.mul_sum]
  have hK_meas : AEStronglyMeasurable (fun z : X × X ↦ ∑ i : ι, a i z.1 * c i z.2)
      (μ.prod (μ.restrict G)) := by
    have hK_eq : (fun z : X × X ↦ ∑ i : ι, a i z.1 * c i z.2) =
        ∑ i : ι, fun z : X × X ↦ a i z.1 * c i z.2 := by ext z; simp
    rw [hK_eq]
    exact Finset.aestronglyMeasurable_sum Finset.univ fun i _ ↦
      ((ha i).aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst).mul
      ((hc i).aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd)
  rw [hop_zero, ae_prod_zero_iff_ae_ae_swap hK_meas]
  constructor
  · intro hη0
    filter_upwards [ae_all_iff.2 hη0] with s hs
    filter_upwards [hkern_ae_t] with t ht
    rw [ht s]
    exact Finset.sum_eq_zero fun α _ ↦ by rw [hs α, mul_zero]
  · intro hK0
    have hη_all : ∀ᵐ s ∂μ.restrict G, ∀ α : Fin n, η α s = 0 := by
      filter_upwards [hK0] with s hs
      have hlin_ae : (∑ α : Fin n, η α s • w α : Lp ℝ p μ) =ᵐ[μ] (0 : Lp ℝ p μ) := by
        filter_upwards [coeFn_finsetSum_smul_lp (fun α ↦ η α s) w, Lp.coeFn_zero ℝ p μ,
          hs, hkern_ae_t] with t htsum ht0 hKs hkt
        rw [htsum, ht0, Pi.zero_apply]
        have heq : ∑ α : Fin n, η α s * w α t = ∑ α : Fin n, w α t * η α s :=
          Finset.sum_congr rfl fun α _ ↦ mul_comm _ _
        rw [heq, ← hkt s]
        exact hKs
      exact (Fintype.linearIndependent_iff.1 hw_li) (fun α ↦ η α s) (Lp.ext hlin_ae)
    intro α
    filter_upwards [hη_all] with s hs
    exact hs α

/-- Two finite-rank separable-kernel operators on a σ-finite measure space are equal if and only
if their kernels agree a.e. on `μ × μ|_{G₁ ∩ G₂}` and vanish a.e. on `μ × μ|_{G₁ \ (G₁ ∩ G₂)}`
and `μ × μ|_{G₂ \ (G₁ ∩ G₂)}`, respectively. -/
theorem separableKernelCLM_eq_separableKernelCLM_iff_ae_prod {μ : Measure X} [SigmaFinite μ]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [p.HolderConjugate q] {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {G₁ G₂ : Set X} (hG₁ : MeasurableSet G₁) (hG₂ : MeasurableSet G₂)
    {a₁ c₁ : ι₁ → X → ℝ} (ha₁ : ∀ i, MemLp (a₁ i) p μ) (hc₁ : ∀ i, MemLp (c₁ i) q (μ.restrict G₁))
    {a₂ c₂ : ι₂ → X → ℝ} (ha₂ : ∀ j, MemLp (a₂ j) p μ) (hc₂ : ∀ j, MemLp (c₂ j) q (μ.restrict G₂)) :
    separableKernelCLM hG₁ ha₁ hc₁ = separableKernelCLM hG₂ ha₂ hc₂ ↔
      (∀ᵐ z : X × X ∂(μ.prod (μ.restrict (G₁ ∩ G₂))),
        ∑ i, a₁ i z.1 * c₁ i z.2 = ∑ j, a₂ j z.1 * c₂ j z.2) ∧
      (∀ᵐ z : X × X ∂(μ.prod (μ.restrict (G₁ \ (G₁ ∩ G₂)))),
        ∑ i, a₁ i z.1 * c₁ i z.2 = 0) ∧
      (∀ᵐ z : X × X ∂(μ.prod (μ.restrict (G₂ \ (G₁ ∩ G₂)))),
        ∑ j, a₂ j z.1 * c₂ j z.2 = 0) := by
  let a : ι₁ ⊕ ι₂ → X → ℝ := Sum.elim a₁ a₂
  let c : ι₁ ⊕ ι₂ → X → ℝ := Sum.elim (fun i ↦ G₁.indicator (c₁ i)) (fun j ↦ -G₂.indicator (c₂ j))
  have ha : ∀ k, MemLp (a k) p μ := Sum.rec ha₁ ha₂
  have hc : ∀ k, MemLp (c k) q (μ.restrict (G₁ ∪ G₂)) := by
    rintro (i | j)
    · exact ((memLp_indicator_iff_restrict hG₁.nullMeasurableSet).2 (hc₁ i)).restrict _
    · exact ((memLp_indicator_iff_restrict hG₂.nullMeasurableSet).2 (hc₂ j)).neg.restrict _
  have hsub : separableKernelCLM hG₁ ha₁ hc₁ - separableKernelCLM hG₂ ha₂ hc₂ =
      separableKernelCLM (hG₁.union hG₂) ha hc := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    rw [sub_apply, separableKernelCLM_apply, separableKernelCLM_apply,
      separableKernelCLM_apply, Fintype.sum_sum_type, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      rw [integralPairing_eq_integral_indicator (hG₁.union hG₂),
        integralPairing_eq_integral_indicator hG₁]
      congr 1; ext s; by_cases hs : s ∈ G₁ <;> simp [c, hs]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← neg_smul]
      congr 1
      rw [integralPairing_eq_integral_indicator (hG₁.union hG₂),
        integralPairing_eq_integral_indicator hG₂, ← integral_neg]
      congr 1; ext s; by_cases hs : s ∈ G₂ <;> simp [c, hs]
  rw [← sub_eq_zero, hsub, separableKernelCLM_eq_zero_iff_ae_prod (hG₁.union hG₂) ha hc]
  have hprod_restrict : ∀ {S : Set X}, S ⊆ G₁ ∪ G₂ →
      μ.prod (μ.restrict S) =
        (μ.prod (μ.restrict (G₁ ∪ G₂))).restrict ((Set.univ : Set X) ×ˢ S) := fun hsubS ↦ by
    rw [← Measure.prod_restrict, Measure.restrict_univ, Measure.restrict_restrict_of_subset hsubS]
  have hS12 : MeasurableSet ((Set.univ : Set X) ×ˢ (G₁ ∩ G₂)) :=
    MeasurableSet.univ.prod (hG₁.inter hG₂)
  have hS1 : MeasurableSet ((Set.univ : Set X) ×ˢ (G₁ \ (G₁ ∩ G₂))) :=
    MeasurableSet.univ.prod (hG₁.diff (hG₁.inter hG₂))
  have hS2 : MeasurableSet ((Set.univ : Set X) ×ˢ (G₂ \ (G₁ ∩ G₂))) :=
    MeasurableSet.univ.prod (hG₂.diff (hG₁.inter hG₂))
  have hsum_eval : ∀ z : X × X,
      ∑ k : ι₁ ⊕ ι₂, a k z.1 * c k z.2 =
        (∑ i : ι₁, a₁ i z.1 * G₁.indicator (c₁ i) z.2) -
          ∑ j : ι₂, a₂ j z.1 * G₂.indicator (c₂ j) z.2 := fun z ↦ by
    rw [Fintype.sum_sum_type, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by simp [a, c]
  have h1_mem : ∀ {z : X × X}, z.2 ∈ G₁ →
      ∑ i : ι₁, a₁ i z.1 * G₁.indicator (c₁ i) z.2 = ∑ i : ι₁, a₁ i z.1 * c₁ i z.2 :=
    fun hz ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [Set.indicator_of_mem hz]
  have h1_notMem : ∀ {z : X × X}, z.2 ∉ G₁ →
      ∑ i : ι₁, a₁ i z.1 * G₁.indicator (c₁ i) z.2 = 0 :=
    fun hz ↦ Finset.sum_eq_zero fun _ _ ↦ by rw [Set.indicator_of_notMem hz, mul_zero]
  have h2_mem : ∀ {z : X × X}, z.2 ∈ G₂ →
      ∑ j : ι₂, a₂ j z.1 * G₂.indicator (c₂ j) z.2 = ∑ j : ι₂, a₂ j z.1 * c₂ j z.2 :=
    fun hz ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [Set.indicator_of_mem hz]
  have h2_notMem : ∀ {z : X × X}, z.2 ∉ G₂ →
      ∑ j : ι₂, a₂ j z.1 * G₂.indicator (c₂ j) z.2 = 0 :=
    fun hz ↦ Finset.sum_eq_zero fun _ _ ↦ by rw [Set.indicator_of_notMem hz, mul_zero]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · rw [hprod_restrict (Set.inter_subset_left.trans Set.subset_union_left), ae_restrict_iff' hS12]
      filter_upwards [h] with z hz ⟨_, hz1, hz2⟩
      rw [hsum_eval, h1_mem hz1, h2_mem hz2, sub_eq_zero] at hz
      exact hz
    · rw [hprod_restrict (Set.sdiff_subset.trans Set.subset_union_left), ae_restrict_iff' hS1]
      filter_upwards [h] with z hz ⟨_, hz1, hz12⟩
      have hz2 : z.2 ∉ G₂ := fun h2 ↦ hz12 ⟨hz1, h2⟩
      rw [hsum_eval, h1_mem hz1, h2_notMem hz2, sub_zero] at hz
      exact hz
    · rw [hprod_restrict (Set.sdiff_subset.trans Set.subset_union_right), ae_restrict_iff' hS2]
      filter_upwards [h] with z hz ⟨_, hz2, hz12⟩
      have hz1 : z.2 ∉ G₁ := fun h1 ↦ hz12 ⟨h1, hz2⟩
      rw [hsum_eval, h1_notMem hz1, h2_mem hz2, zero_sub, neg_eq_zero] at hz
      exact hz
  · rintro ⟨h12, h1, h2⟩
    rw [hprod_restrict (Set.inter_subset_left.trans Set.subset_union_left),
      ae_restrict_iff' hS12] at h12
    rw [hprod_restrict (Set.sdiff_subset.trans Set.subset_union_left), ae_restrict_iff' hS1] at h1
    rw [hprod_restrict (Set.sdiff_subset.trans Set.subset_union_right), ae_restrict_iff' hS2] at h2
    filter_upwards [h12, h1, h2] with z hz12 hz1 hz2
    rw [hsum_eval]
    by_cases hG₁z : z.2 ∈ G₁ <;> by_cases hG₂z : z.2 ∈ G₂
    · rw [h1_mem hG₁z, h2_mem hG₂z, sub_eq_zero]
      exact hz12 ⟨trivial, hG₁z, hG₂z⟩
    · rw [h1_mem hG₁z, h2_notMem hG₂z, sub_zero]
      exact hz1 ⟨trivial, hG₁z, fun h ↦ hG₂z h.2⟩
    · rw [h1_notMem hG₁z, h2_mem hG₂z, zero_sub, neg_eq_zero]
      exact hz2 ⟨trivial, hG₂z, fun h ↦ hG₁z h.1⟩
    · rw [h1_notMem hG₁z, h2_notMem hG₂z, sub_zero]

end SeparableKernel

end Papers.arxiv_2305_09851
