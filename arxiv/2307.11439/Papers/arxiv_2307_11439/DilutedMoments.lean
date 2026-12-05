module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Stéphane Dartois, Camille Male, and Ion Nechita, "The S_k-circular limit of random tensor
flattenings", arXiv:2307.11439 (v1), https://arxiv.org/abs/2307.11439. Original paper copyright
(c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2307_11439.QuantumStateInternal
public import TauCeti.Probability.Distributions.MarchenkoPastur.Moments
public import TauCeti.Probability.Distributions.Semicircle.Moments

import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.NoncrossingPartition.Catalan

/-!
# Diluted Target Measures and Limiting Catalan Moments

Definitions, compact support properties, and exact moment formulas for the diluted
Marchenko–Pastur and semicircle distributions, together with the Catalan-number moments of
`limitSym1`, `limitAlt2`, and `limitHermSym3` in `limitSkProbSpace`.

## Main declarations

- `dilutedMPMeasure`, `dilutedMPMeasure_compl_Icc_eq_zero`, `integral_pow_dilutedMPMeasure`:
  $(1 - k!^{-1})\delta_0 + k!^{-1}\mathrm{MP}_1$ and its moments.
- `dilutedSCMeasure`, `dilutedSCMeasure_compl_Icc_eq_zero`, `integral_pow_zero_dilutedSCMeasure`,
  `integral_pow_two_mul_dilutedSCMeasure`, `integral_pow_two_mul_add_one_dilutedSCMeasure`:
  $(1 - k!^{-1})\delta_0 + k!^{-1}\mathrm{SC}_{0,1}$ and its moments.
- `canonicalState_limitSym1_mul_star_pow`, `canonicalState_limitAlt2_mul_star_pow`,
  `canonicalState_limitHermSym3_pow_even`, `canonicalState_limitHermSym3_pow_odd`: Catalan moment
  formulas in `limitSkProbSpace`.

## Source correspondence

Supports Corollary `\label{MainAppl}` of `arXiv:2307.11439v1`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped ComplexConjugate ENNReal NNReal

namespace Papers.arxiv_2307_11439

local notation3 "SkAlg " k:arg => MonoidAlgebra ℂ (Equiv.Perm (Fin k))
local notation3 "NCFin " n:arg => NoncrossingPartition (univ : Finset (Fin n))

section DilutedLawsAndCatalanMoments

open scoped SkGroupAlgStar

private lemma inv_factorial_le_one_nnreal (k : ℕ) : ((Nat.factorial k : ℝ≥0))⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos k)

private lemma diluted_mass_univ (k : ℕ) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure
      (((1 - ((Nat.factorial k : ℝ≥0))⁻¹ : ℝ≥0) : ℝ≥0∞) • Measure.dirac (0 : ℝ) +
        ((((Nat.factorial k : ℝ≥0))⁻¹ : ℝ≥0) : ℝ≥0∞) • ν) := by
  refine ⟨?_⟩
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
    smul_eq_mul, mul_one, ← ENNReal.coe_add]
  rw [tsub_add_cancel_of_le (inv_factorial_le_one_nnreal k), ENNReal.coe_one]

/-- Diluted Marchenko–Pastur distribution $(1 - k!^{-1})\delta_0 + k!^{-1}\mathrm{MP}_1$. -/
noncomputable def dilutedMPMeasure (k : ℕ) : ProbabilityMeasure ℝ :=
  ⟨((1 - ((Nat.factorial k : ℝ≥0))⁻¹ : ℝ≥0) : ℝ≥0∞) • Measure.dirac (0 : ℝ) +
      ((((Nat.factorial k : ℝ≥0))⁻¹ : ℝ≥0) : ℝ≥0∞) • marchenkoPastur 1,
    diluted_mass_univ k (marchenkoPastur 1)⟩

theorem dilutedMPMeasure_def (k : ℕ) :
    (dilutedMPMeasure k : Measure ℝ) =
      ((1 - ((Nat.factorial k : ℝ≥0))⁻¹ : ℝ≥0) : ℝ≥0∞) • Measure.dirac (0 : ℝ) +
        ((((Nat.factorial k : ℝ≥0))⁻¹ : ℝ≥0) : ℝ≥0∞) • marchenkoPastur 1 :=
  ProbabilityMeasure.coe_mk _ _

/-- `dilutedMPMeasure k` is supported in the compact interval `[0, 4]`. -/
theorem dilutedMPMeasure_compl_Icc_eq_zero (k : ℕ) :
    (dilutedMPMeasure k : Measure ℝ) (Set.Icc (0 : ℝ) 4)ᶜ = 0 := by
  rw [dilutedMPMeasure_def, FunLike.coe_add, FunLike.coe_smul, FunLike.coe_smul, Pi.add_apply,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  have h0 : Measure.dirac (0 : ℝ) (Set.Icc (0 : ℝ) 4)ᶜ = 0 := by
    rw [Measure.dirac_apply' _ measurableSet_Icc.compl]
    simp
  have hmp : marchenkoPastur 1 (Set.Icc (0 : ℝ) 4)ᶜ = 0 := ae_iff.1 (by
    filter_upwards [ae_mem_Icc_zero_marchenkoPastur 1] with x hx
    norm_num at hx
    exact hx)
  rw [h0, hmp, mul_zero, mul_zero, add_zero]

/-- Moments of `dilutedMPMeasure k`: `1` at `m = 0` and `(k!)⁻¹ * catalan m` for `m ≥ 1`. -/
theorem integral_pow_dilutedMPMeasure (k m : ℕ) :
    ∫ x, x ^ m ∂(dilutedMPMeasure k : Measure ℝ) =
      if m = 0 then 1 else (Nat.factorial k : ℝ)⁻¹ * (catalan m : ℝ) := by
  rw [dilutedMPMeasure_def]
  have hi1 : Integrable (fun x : ℝ ↦ x ^ m)
      (((1 - ((Nat.factorial k : ℝ≥0))⁻¹ : ℝ≥0) : ℝ≥0∞) • Measure.dirac (0 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top
  have hi2 : Integrable (fun x : ℝ ↦ x ^ m)
      (((((Nat.factorial k : ℝ≥0))⁻¹ : ℝ≥0) : ℝ≥0∞) • marchenkoPastur 1) :=
    (integrable_pow_marchenkoPastur 1 m).smul_measure ENNReal.coe_ne_top
  rw [integral_add_measure hi1 hi2, integral_smul_measure, integral_smul_measure,
    ENNReal.coe_toReal, ENNReal.coe_toReal, NNReal.coe_sub (inv_factorial_le_one_nnreal k),
    NNReal.coe_one, NNReal.coe_inv, NNReal.coe_natCast, integral_dirac, smul_eq_mul, smul_eq_mul,
    integral_pow_marchenkoPastur_one]
  rcases m with _ | m
  · simp [catalan_zero]
  · simp [zero_pow (Nat.succ_ne_zero m)]

/-- Diluted semicircle distribution $(1 - k!^{-1})\delta_0 + k!^{-1}\mathrm{SC}_{0,1}$. -/
noncomputable def dilutedSCMeasure (k : ℕ) : ProbabilityMeasure ℝ :=
  ⟨((1 - ((Nat.factorial k : ℝ≥0))⁻¹ : ℝ≥0) : ℝ≥0∞) • Measure.dirac (0 : ℝ) +
      ((((Nat.factorial k : ℝ≥0))⁻¹ : ℝ≥0) : ℝ≥0∞) • semicircleReal 0 1,
    diluted_mass_univ k (semicircleReal 0 1)⟩

theorem dilutedSCMeasure_def (k : ℕ) :
    (dilutedSCMeasure k : Measure ℝ) =
      ((1 - ((Nat.factorial k : ℝ≥0))⁻¹ : ℝ≥0) : ℝ≥0∞) • Measure.dirac (0 : ℝ) +
        ((((Nat.factorial k : ℝ≥0))⁻¹ : ℝ≥0) : ℝ≥0∞) • semicircleReal 0 1 :=
  ProbabilityMeasure.coe_mk _ _

/-- `dilutedSCMeasure k` is supported in the compact interval `[-2, 2]`. -/
theorem dilutedSCMeasure_compl_Icc_eq_zero (k : ℕ) :
    (dilutedSCMeasure k : Measure ℝ) (Set.Icc (-2 : ℝ) 2)ᶜ = 0 := by
  rw [dilutedSCMeasure_def, FunLike.coe_add, FunLike.coe_smul, FunLike.coe_smul, Pi.add_apply,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  have h0 : Measure.dirac (0 : ℝ) (Set.Icc (-2 : ℝ) 2)ᶜ = 0 := by
    rw [Measure.dirac_apply' _ measurableSet_Icc.compl]
    simp
  have hsc : semicircleReal 0 1 (Set.Icc (-2 : ℝ) 2)ᶜ = 0 := ae_iff.1 (by
    filter_upwards [ae_mem_Icc_semicircleReal 0 1] with x hx
    norm_num at hx
    exact hx)
  rw [h0, hsc, mul_zero, mul_zero, add_zero]

private lemma integral_pow_dilutedSCMeasure_aux (k m : ℕ) :
    ∫ x, x ^ m ∂(dilutedSCMeasure k : Measure ℝ) =
      (1 - (Nat.factorial k : ℝ)⁻¹) * (0 : ℝ) ^ m +
        (Nat.factorial k : ℝ)⁻¹ * ∫ x, x ^ m ∂semicircleReal 0 1 := by
  rw [dilutedSCMeasure_def]
  have hi1 : Integrable (fun x : ℝ ↦ x ^ m)
      (((1 - ((Nat.factorial k : ℝ≥0))⁻¹ : ℝ≥0) : ℝ≥0∞) • Measure.dirac (0 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top
  have hi2 : Integrable (fun x : ℝ ↦ x ^ m)
      (((((Nat.factorial k : ℝ≥0))⁻¹ : ℝ≥0) : ℝ≥0∞) • semicircleReal 0 1) :=
    (integrable_pow_semicircleReal 0 1 m).smul_measure ENNReal.coe_ne_top
  rw [integral_add_measure hi1 hi2, integral_smul_measure, integral_smul_measure,
    ENNReal.coe_toReal, ENNReal.coe_toReal, NNReal.coe_sub (inv_factorial_le_one_nnreal k),
    NNReal.coe_one, NNReal.coe_inv, NNReal.coe_natCast, integral_dirac, smul_eq_mul, smul_eq_mul]

/-- Zeroth moment of `dilutedSCMeasure k` equals `1`. -/
theorem integral_pow_zero_dilutedSCMeasure (k : ℕ) :
    ∫ x, x ^ 0 ∂(dilutedSCMeasure k : Measure ℝ) = 1 := by
  rw [integral_pow_dilutedSCMeasure_aux]
  simp

/-- Even moments (`n ≥ 1`) of `dilutedSCMeasure k` equal `(k!)⁻¹ * catalan n`. -/
theorem integral_pow_two_mul_dilutedSCMeasure (k n : ℕ) (hn : 1 ≤ n) :
    ∫ x, x ^ (2 * n) ∂(dilutedSCMeasure k : Measure ℝ) =
      (Nat.factorial k : ℝ)⁻¹ * (catalan n : ℝ) := by
  rw [integral_pow_dilutedSCMeasure_aux, zero_pow (by omega), mul_zero, zero_add,
    integral_pow_two_mul_semicircleReal_zero, NNReal.coe_one, one_pow, one_mul]

/-- Odd moments of `dilutedSCMeasure k` vanish. -/
theorem integral_pow_two_mul_add_one_dilutedSCMeasure (k n : ℕ) :
    ∫ x, x ^ (2 * n + 1) ∂(dilutedSCMeasure k : Measure ℝ) = 0 := by
  rw [integral_pow_dilutedSCMeasure_aux, zero_pow (by omega), mul_zero, zero_add,
    integral_pow_two_mul_add_one_semicircleReal_zero, mul_zero]

private lemma opValCumulant_genSpan_eq_zero {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {μ : ∀ N, Measure (Ω N)} {k : ℕ} (hk : 1 ≤ k)
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c') {L : ℕ} (hL : 3 ≤ L) :
    let S := limitSkProbSpace hk hM
    let genSpan : Submodule ℂ (LimitAlg k) := Submodule.span ℂ
      {a | ∃ q : Equiv.Perm (Fin (2 * k)) × Bool, a = StarPolynomial.withStar (limitGen k) q}
    ∀ (p : ℕ) (f : Fin L → LimitAlg k) (b : Fin L → SkAlg k),
      (∀ ℓ : Fin L, ℓ.1 < p → f ℓ ∈ genSpan) →
      (∀ ℓ : Fin L, p ≤ ℓ.1 → ∃ q, f ℓ = StarPolynomial.withStar (limitGen k) q) →
      opValCumulant S L (fun ℓ ↦ f ℓ * S.incl (b ℓ)) = 0 := by
  intro S genSpan p
  have hML : IsBimoduleMultilinear S.incl (opValCumulant S L) :=
    (isBimoduleMultilinear_all S L (by omega)).1
  induction p with
  | zero =>
    intro f b _ hq
    choose q hqf using fun ℓ ↦ hq ℓ (Nat.zero_le ℓ.1)
    have hfn : (fun ℓ ↦ f ℓ * S.incl (b ℓ)) =
        fun ℓ ↦ StarPolynomial.withStar (limitGen k) (q ℓ) * S.incl (b ℓ) :=
      funext fun ℓ ↦ by rw [hqf ℓ]
    rw [hfn]
    exact (isSkCircular_iff _ _).1 (isSkCircular_limitGen hk hM) L hL q b
  | succ p ih =>
    intro f b hspan hq
    by_cases hpL : p < L
    · let ℓ₀ : Fin L := ⟨p, hpL⟩
      have hmem : f ℓ₀ ∈ genSpan := hspan ℓ₀ (by simp [ℓ₀])
      have hind : ∀ x ∈ genSpan,
          opValCumulant S L (Function.update (fun ℓ ↦ f ℓ * S.incl (b ℓ)) ℓ₀
            (x * S.incl (b ℓ₀))) = 0 := by
        intro x hx
        induction hx using Submodule.span_induction with
        | mem u hu =>
          obtain ⟨q₀, rfl⟩ := hu
          let f' : Fin L → LimitAlg k :=
            Function.update f ℓ₀ (StarPolynomial.withStar (limitGen k) q₀)
          have hf' : Function.update (fun ℓ ↦ f ℓ * S.incl (b ℓ)) ℓ₀
              (StarPolynomial.withStar (limitGen k) q₀ * S.incl (b ℓ₀)) =
              fun ℓ ↦ f' ℓ * S.incl (b ℓ) := funext fun ℓ ↦ by
            by_cases hℓ : ℓ = ℓ₀
            · subst hℓ; simp [f']
            · simp [f', hℓ]
          rw [hf']
          refine ih f' b (fun ℓ hℓ ↦ ?_) (fun ℓ hℓ ↦ ?_)
          · have hne : ℓ ≠ ℓ₀ := fun h ↦ by subst h; simp [ℓ₀] at hℓ
            simpa [f', hne] using hspan ℓ (by omega)
          · by_cases hℓ' : ℓ = ℓ₀
            · subst hℓ'; exact ⟨q₀, by simp [f']⟩
            · have hp1 : p + 1 ≤ ℓ.1 := by
                have hne : ℓ.1 ≠ p := fun h ↦ hℓ' (Fin.ext h)
                omega
              simpa [f', hℓ'] using hq ℓ hp1
        | zero =>
          rw [zero_mul, ← zero_smul ℂ (0 : LimitAlg k), hML.2.1, zero_smul]
        | add u v _ _ hu hv =>
          rw [add_mul, hML.1, hu, hv, add_zero]
        | smul r u _ hu =>
          rw [smul_mul_assoc, hML.2.1, hu, smul_zero]
      have hself : Function.update (fun ℓ ↦ f ℓ * S.incl (b ℓ)) ℓ₀ (f ℓ₀ * S.incl (b ℓ₀)) =
          fun ℓ ↦ f ℓ * S.incl (b ℓ) := Function.update_eq_self _ _
      rw [← hself]
      exact hind (f ℓ₀) hmem
    · refine ih f b (fun ℓ _ ↦ hspan ℓ (by omega)) (fun ℓ hℓ ↦ by omega)

private lemma isSkCircular_of_genSpan {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {μ : ∀ N, Measure (Ω N)} {k : ℕ} (hk : 1 ≤ k)
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c') (s : LimitAlg k)
    (hs : s ∈ Submodule.span ℂ
      {a | ∃ q : Equiv.Perm (Fin (2 * k)) × Bool, a = StarPolynomial.withStar (limitGen k) q})
    (hss : star s ∈ Submodule.span ℂ
      {a | ∃ q : Equiv.Perm (Fin (2 * k)) × Bool, a = StarPolynomial.withStar (limitGen k) q}) :
    IsSkCircular (limitSkProbSpace hk hM) (fun _ : Unit ↦ s) := by
  rw [isSkCircular_iff]
  intro L hL x b
  refine opValCumulant_genSpan_eq_zero hk hM hL L
    (fun ℓ ↦ StarPolynomial.withStar (fun _ : Unit ↦ s) (x ℓ)) b (fun ℓ _ ↦ ?_) (fun ℓ hℓ ↦ by
      omega)
  rcases x ℓ with ⟨⟨⟩, _ | _⟩
  · simpa using hs
  · simpa using hss

private lemma limitSym1_mem_genSpan (k : ℕ) (c : ℝ) :
    limitSym1 k c ∈ Submodule.span ℂ
      {a | ∃ q : Equiv.Perm (Fin (2 * k)) × Bool, a = StarPolynomial.withStar (limitGen k) q} := by
  rw [limitSym1_def]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun σ _ ↦ ?_)
  exact Submodule.subset_span ⟨(σ, false), by simp [StarPolynomial.withStar_mk_false]⟩

private lemma star_limitSym1_mem_genSpan (k : ℕ) (c : ℝ) :
    star (limitSym1 k c) ∈ Submodule.span ℂ
      {a | ∃ q : Equiv.Perm (Fin (2 * k)) × Bool, a = StarPolynomial.withStar (limitGen k) q} := by
  rw [limitSym1_def, star_smul, star_sum]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun σ _ ↦ ?_)
  exact Submodule.subset_span ⟨(σ, true), by simp [StarPolynomial.withStar_mk_true]⟩

private lemma limitAlt2_mem_genSpan (k : ℕ) (c : ℝ) :
    limitAlt2 k c ∈ Submodule.span ℂ
      {a | ∃ q : Equiv.Perm (Fin (2 * k)) × Bool, a = StarPolynomial.withStar (limitGen k) q} := by
  rw [limitAlt2_def]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun σ _ ↦ Submodule.smul_mem _ _ ?_)
  exact Submodule.subset_span ⟨(σ, false), by simp [StarPolynomial.withStar_mk_false]⟩

private lemma star_limitAlt2_mem_genSpan (k : ℕ) (c : ℝ) :
    star (limitAlt2 k c) ∈ Submodule.span ℂ
      {a | ∃ q : Equiv.Perm (Fin (2 * k)) × Bool, a = StarPolynomial.withStar (limitGen k) q} := by
  rw [limitAlt2_def, star_smul, star_sum]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun σ _ ↦ ?_)
  rw [star_smul]
  exact Submodule.smul_mem _ _
    (Submodule.subset_span ⟨(σ, true), by simp [StarPolynomial.withStar_mk_true]⟩)

private lemma limitHermSym3_mem_genSpan (k : ℕ) (c : ℝ) (c' : ℂ) :
    limitHermSym3 k c c' ∈ Submodule.span ℂ
      {a | ∃ q : Equiv.Perm (Fin (2 * k)) × Bool, a = StarPolynomial.withStar (limitGen k) q} := by
  rw [limitHermSym3_def]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun σ _ ↦ Submodule.add_mem _ ?_ ?_)
  · exact Submodule.subset_span ⟨(σ, false), by simp [StarPolynomial.withStar_mk_false]⟩
  · exact Submodule.subset_span ⟨(σ, true), by simp [StarPolynomial.withStar_mk_true]⟩

private lemma isSkCentered_limitSym1 {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {μ : ∀ N, Measure (Ω N)} {k : ℕ} (hk : 1 ≤ k)
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c') :
    IsSkCentered (limitSkProbSpace hk hM) (fun _ : Unit ↦ limitSym1 k c) := by
  rw [isSkCentered_iff]; intro _
  rw [limitSym1_def, map_smul, map_sum]
  refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun σ _ ↦ ?_)
  simpa [StarPolynomial.withStar_mk_false] using
    (isSkCentered_limitGen hk hM).condExp_withStar_eq_zero (σ, false) 1 1

private lemma isSkCentered_limitAlt2 {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {μ : ∀ N, Measure (Ω N)} {k : ℕ} (hk : 1 ≤ k)
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c') :
    IsSkCentered (limitSkProbSpace hk hM) (fun _ : Unit ↦ limitAlt2 k c) := by
  rw [isSkCentered_iff]; intro _
  rw [limitAlt2_def, map_smul, map_sum]
  refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun σ _ ↦ ?_)
  rw [map_smul]
  have h0 : (limitSkProbSpace hk hM).condExp (limitGen k σ) = 0 := by
    simpa [StarPolynomial.withStar_mk_false] using
      (isSkCentered_limitGen hk hM).condExp_withStar_eq_zero (σ, false) 1 1
  rw [h0, smul_zero]

private lemma isSkCentered_limitHermSym3 {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {μ : ∀ N, Measure (Ω N)} {k : ℕ} (hk : 1 ≤ k)
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c') :
    IsSkCentered (limitSkProbSpace hk hM) (fun _ : Unit ↦ limitHermSym3 k c c') := by
  rw [isSkCentered_iff]; intro _
  rw [limitHermSym3_def, map_smul, map_sum]
  simp only [map_add]
  have h1 : ∀ σ, (limitSkProbSpace hk hM).condExp (limitGen k σ) = 0 := fun σ ↦ by
    simpa [StarPolynomial.withStar_mk_false] using
      (isSkCentered_limitGen hk hM).condExp_withStar_eq_zero (σ, false) 1 1
  have h2 : ∀ σ, (limitSkProbSpace hk hM).condExp (star (limitGen k σ)) = 0 := fun σ ↦ by
    simpa [StarPolynomial.withStar_mk_true] using
      (isSkCentered_limitGen hk hM).condExp_withStar_eq_zero (σ, true) 1 1
  refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun σ _ ↦ ?_)
  rw [h1 σ, h2 σ, add_zero]

private lemma ncExtension_alternating_eq {k : ℕ} (S : SkProbSpace k (LimitAlg k))
    (x y : LimitAlg k) (p : SkAlg k)
    (hx0 : S.condExp x = 0) (hy0 : S.condExp y = 0)
    (hxy : S.condExp (x * y) = p) (hyx : S.condExp (y * x) = p)
    (hxR : x * S.incl p = x) (hyR : y * S.incl p = y)
    (hxL : S.incl p * x = x) (hyL : S.incl p * y = y) :
    ∀ (n : ℕ), 1 ≤ n → ∀ (ξ : NCFin (2 * n)), ξ.1.IsPairing →
      ncExtension S.incl (opValCumulant S) ξ (fun ℓ : Fin (2 * n) ↦ if Odd ℓ.1 then y else x) =
        p := by
  intro n
  induction n using Nat.strong_induction_on with | _ n ih =>
  intro hn ξ hpair
  rcases n with _ | n
  · omega
  rcases n with _ | m
  · have htop : ξ = ⊤ := by
      apply Subtype.ext
      have hB : ξ.1.part 0 ∈ ξ.1.parts := ξ.1.part_mem.2 (mem_univ (0 : Fin 2))
      have hB2 : (ξ.1.part 0).card = 2 := Finpartition.isPairing_iff.1 hpair _ hB
      have hBu : ξ.1.part 0 = Finset.univ := Finset.eq_univ_of_card _ (by simpa using hB2)
      rw [hBu] at hB
      exact Finpartition.eq_top_of_mem_parts hB
    subst htop
    rw [ncExtension_top (by omega), opValCumulant_two]
    simp only [Fin.val_zero, Fin.val_one, Nat.not_odd_zero, ↓reduceIte, odd_one, hx0, zero_mul,
      sub_zero, hxy]
  · have hstep := exists_min_adjacent_pair_and_ncExtension_isPairing S.incl (opValCumulant S)
      (m := 2 * m) hpair
    obtain ⟨i, hi, ξ', -, -, hξ'_pair, -, hrec⟩ := hstep
    let a : Fin (2 * m + 4) → LimitAlg k := fun ℓ ↦ if Odd ℓ.1 then y else x
    have hbVal : opValCumulant S 2 ![a ⟨i, by omega⟩, a ⟨i + 1, hi⟩] = p := by
      rw [opValCumulant_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, a]
      by_cases hodd : Odd i
      · have heven : ¬ Odd (i + 1) := by
          obtain ⟨t, rfl⟩ := hodd
          rw [show 2 * t + 1 + 1 = 2 * (t + 1) by ring]
          exact Nat.not_odd_iff_even.mpr (even_two_mul _)
        simp only [hodd, ↓reduceIte, heven, hy0, zero_mul, sub_zero, hyx]
      · have hodd1 : Odd (i + 1) := by
          rw [Nat.odd_iff] at hodd ⊢; omega
        simp only [hodd, ↓reduceIte, hodd1, hx0, zero_mul, sub_zero, hxy]
    have hrec_a := hrec a
    dsimp only at hrec_a
    rw [hbVal] at hrec_a
    have hpar : ∀ r : Fin (2 * m + 2),
        (a ∘ fun r : Fin (2 * m + 2) ↦
          if r.val < i then (⟨r.val, by omega⟩ : Fin (2 * m + 4)) else ⟨r.val + 2, by omega⟩) r =
          if Odd r.1 then y else x := fun r ↦ by
      simp only [Function.comp_apply, a]
      by_cases hr : r.val < i
      · simp only [hr, ↓reduceIte]
      · simp only [hr, ↓reduceIte, Fin.val_mk]
        have hodd : Odd (r.val + 2) ↔ Odd r.val := by
          rw [Nat.odd_iff, Nat.odd_iff]; simp
        simp only [hodd]
    have hupd_eq :
        (if 0 < i then
            Function.update (a ∘ fun r : Fin (2 * m + 2) ↦
              if r.val < i then ⟨r.val, by omega⟩ else ⟨r.val + 2, by omega⟩)
              ⟨i - 1, by omega⟩ (a ⟨i - 1, by omega⟩ * S.incl p)
          else
            Function.update (a ∘ fun r : Fin (2 * m + 2) ↦
              if r.val < i then ⟨r.val, by omega⟩ else ⟨r.val + 2, by omega⟩)
              ⟨0, by omega⟩ (S.incl p * a ⟨2, by omega⟩)) =
          fun ℓ : Fin (2 * (m + 1)) ↦ if Odd ℓ.1 then y else x := by
      funext ℓ
      by_cases hi0 : 0 < i
      · simp only [hi0, ↓reduceIte]
        by_cases hℓ : ℓ = ⟨i - 1, by omega⟩
        · subst hℓ
          rw [Function.update_self]
          have ha_mul : a ⟨i - 1, by omega⟩ * S.incl p = a ⟨i - 1, by omega⟩ := by
            dsimp only [a]; split_ifs <;> assumption
          rw [ha_mul]
        · rw [Function.update_of_ne hℓ]
          exact hpar ℓ
      · simp only [hi0, ↓reduceIte]
        by_cases hℓ : ℓ = ⟨0, by omega⟩
        · subst hℓ
          rw [Function.update_self]
          have ha_mul : S.incl p * a ⟨2, by omega⟩ = a ⟨2, by omega⟩ := by
            dsimp only [a]; split_ifs <;> assumption
          rw [ha_mul]
          simp [a]
        · rw [Function.update_of_ne hℓ]
          exact hpar ℓ
    have hih := ih (m + 1) (by omega) (by omega) ξ' hξ'_pair
    change ncExtension S.incl (opValCumulant S) ξ a = p
    rw [hrec_a, hupd_eq, hih]

private lemma list_ofFn_alternating_prod {A : Type*} [Monoid A] (x y : A) (n : ℕ) :
    (List.ofFn fun ℓ : Fin (2 * n) ↦ if Odd ℓ.1 then y else x).prod = (x * y) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have heq : (List.ofFn fun ℓ : Fin (2 * (n + 1)) ↦ if Odd ℓ.1 then y else x) =
        x :: y :: List.ofFn fun j : Fin (2 * n) ↦ if Odd j.1 then y else x := by
      rw [List.ofFn_succ, List.ofFn_succ]
      simp only [Fin.val_zero, Nat.not_odd_zero, ↓reduceIte, Fin.val_succ, zero_add, odd_one]
      congr 2
      rw [List.ofFn_inj]; funext j
      simp [Nat.odd_iff, Nat.add_assoc]
    rw [heq]
    simp only [List.prod_cons, ih, ← mul_assoc, pow_succ']

/-- Moment of $(s_1 s_1^*)^n$ ($n \ge 1$) in `limitSkProbSpace hk hM`: $(k!)^{-1} C_n$. -/
theorem canonicalState_limitSym1_mul_star_pow {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {μ : ∀ N, Measure (Ω N)} {k : ℕ} (hk : 1 ≤ k)
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c') {n : ℕ} (hn : 1 ≤ n) :
    (limitSkProbSpace hk hM).canonicalState ((limitSym1 k c * star (limitSym1 k c)) ^ n) =
      (Nat.factorial k : ℂ)⁻¹ * (catalan n : ℂ) := by
  let S := limitSkProbSpace hk hM
  have hcirc := isSkCircular_of_genSpan hk hM (limitSym1 k c)
    (limitSym1_mem_genSpan k c) (star_limitSym1_mem_genSpan k c)
  have hcent := isSkCentered_limitSym1 hk hM
  have hprod : (limitSym1 k c * star (limitSym1 k c)) ^ n =
      (List.ofFn fun ℓ : Fin (2 * n) ↦
        StarPolynomial.withStar (fun _ : Unit ↦ limitSym1 k c)
          ((), decide (Odd ℓ.1)) * S.incl 1).prod := by
    rw [← list_ofFn_alternating_prod (limitSym1 k c) (star (limitSym1 k c)) n]
    congr 1; rw [List.ofFn_inj]; funext ℓ
    rw [map_one, mul_one]
    by_cases hodd : Odd ℓ.1 <;> simp [hodd]
  have hx0 : S.condExp (limitSym1 k c) = 0 := by
    simpa [S, StarPolynomial.withStar_mk_false] using
      hcent.condExp_withStar_eq_zero ((), false) 1 1
  have hy0 : S.condExp (star (limitSym1 k c)) = 0 := by
    rw [S.condExp_star, hx0, star_zero]
  have hxy : S.condExp (limitSym1 k c * star (limitSym1 k c)) = symProjAlg k := by
    have h := limitCondExp_limitSym1_mul_unit hk hM 1
    simpa [groupAlgBasis_one, map_one, mul_one, ← symProjAlg_def, S] using h
  have hyx : S.condExp (star (limitSym1 k c) * limitSym1 k c) = symProjAlg k := by
    have h := limitCondExp_star_limitSym1_mul_unit hk hM 1
    simpa [groupAlgBasis_one, map_one, mul_one, ← symProjAlg_def, S] using h
  have hcond := hcirc.condExp_prod_eq_sum_isPairing hcent (by omega : 0 < 2 * n)
    (fun ℓ ↦ ((), decide (Odd ℓ.1))) (fun _ ↦ 1)
  rw [← hprod] at hcond
  have hsum : (∑ ξ ∈ (univ : Finset (NCFin (2 * n))).filter (fun ξ ↦ ξ.1.IsPairing),
      ncExtension S.incl (opValCumulant S) ξ
        (fun ℓ ↦ StarPolynomial.withStar (fun _ : Unit ↦ limitSym1 k c)
          ((), decide (Odd ℓ.1)) * S.incl 1)) =
      (catalan n : ℂ) • symProjAlg k := by
    have hterm : ∀ ξ ∈ (univ : Finset (NCFin (2 * n))).filter (fun ξ ↦ ξ.1.IsPairing),
        ncExtension S.incl (opValCumulant S) ξ
          (fun ℓ ↦ StarPolynomial.withStar (fun _ : Unit ↦ limitSym1 k c)
            ((), decide (Odd ℓ.1)) * S.incl 1) = symProjAlg k := fun ξ hξ ↦ by
      have hfn : (fun ℓ : Fin (2 * n) ↦
          StarPolynomial.withStar (fun _ : Unit ↦ limitSym1 k c)
            ((), decide (Odd ℓ.1)) * S.incl 1) =
          fun ℓ ↦ if Odd ℓ.1 then star (limitSym1 k c) else limitSym1 k c := funext fun ℓ ↦ by
        rw [map_one, mul_one]; by_cases hodd : Odd ℓ.1 <;> simp [hodd]
      rw [hfn]
      exact ncExtension_alternating_eq S (limitSym1 k c) (star (limitSym1 k c)) (symProjAlg k)
        hx0 hy0 hxy hyx (by rw [limitSkProbSpace_incl hk hM]; exact limitSym1_mul_symProjAlg k c)
        (by rw [limitSkProbSpace_incl hk hM]; exact star_limitSym1_mul_symProjAlg k c)
        (by rw [limitSkProbSpace_incl hk hM]; exact symProjAlg_mul_limitSym1 k c)
        (by rw [limitSkProbSpace_incl hk hM]; exact symProjAlg_mul_star_limitSym1 k c)
        n hn ξ (Finset.mem_filter.1 hξ).2
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, ← Fintype.card_subtype,
      NoncrossingPartition.card_isPairing_fin_eq_catalan, ← Nat.cast_smul_eq_nsmul ℂ]
  rw [SkProbSpace.canonicalState_def, hcond, hsum, map_smul, unitCoeff_symProjAlg, smul_eq_mul,
    mul_comm]

/-- Moment of $(s_2 s_2^*)^n$ ($n \ge 1$) in `limitSkProbSpace hk hM`: $(k!)^{-1} C_n$. -/
theorem canonicalState_limitAlt2_mul_star_pow {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {μ : ∀ N, Measure (Ω N)} {k : ℕ} (hk : 1 ≤ k)
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c') {n : ℕ} (hn : 1 ≤ n) :
    (limitSkProbSpace hk hM).canonicalState ((limitAlt2 k c * star (limitAlt2 k c)) ^ n) =
      (Nat.factorial k : ℂ)⁻¹ * (catalan n : ℂ) := by
  let S := limitSkProbSpace hk hM
  have hcirc := isSkCircular_of_genSpan hk hM (limitAlt2 k c)
    (limitAlt2_mem_genSpan k c) (star_limitAlt2_mem_genSpan k c)
  have hcent := isSkCentered_limitAlt2 hk hM
  have hprod : (limitAlt2 k c * star (limitAlt2 k c)) ^ n =
      (List.ofFn fun ℓ : Fin (2 * n) ↦
        StarPolynomial.withStar (fun _ : Unit ↦ limitAlt2 k c)
          ((), decide (Odd ℓ.1)) * S.incl 1).prod := by
    rw [← list_ofFn_alternating_prod (limitAlt2 k c) (star (limitAlt2 k c)) n]
    congr 1; rw [List.ofFn_inj]; funext ℓ
    rw [map_one, mul_one]
    by_cases hodd : Odd ℓ.1 <;> simp [hodd]
  have hx0 : S.condExp (limitAlt2 k c) = 0 := by
    simpa [S, StarPolynomial.withStar_mk_false] using
      hcent.condExp_withStar_eq_zero ((), false) 1 1
  have hy0 : S.condExp (star (limitAlt2 k c)) = 0 := by
    rw [S.condExp_star, hx0, star_zero]
  have hxy : S.condExp (limitAlt2 k c * star (limitAlt2 k c)) = altProjAlg k := by
    have h := limitCondExp_limitAlt2_mul_unit hk hM 1
    simpa [groupAlgBasis_one, map_one, mul_one, ← altProjAlg_def, S] using h
  have hyx : S.condExp (star (limitAlt2 k c) * limitAlt2 k c) = altProjAlg k := by
    have h := limitCondExp_star_limitAlt2_mul_unit hk hM 1
    simpa [groupAlgBasis_one, map_one, mul_one, ← altProjAlg_def, S] using h
  have hcond := hcirc.condExp_prod_eq_sum_isPairing hcent (by omega : 0 < 2 * n)
    (fun ℓ ↦ ((), decide (Odd ℓ.1))) (fun _ ↦ 1)
  rw [← hprod] at hcond
  have hsum : (∑ ξ ∈ (univ : Finset (NCFin (2 * n))).filter (fun ξ ↦ ξ.1.IsPairing),
      ncExtension S.incl (opValCumulant S) ξ
        (fun ℓ ↦ StarPolynomial.withStar (fun _ : Unit ↦ limitAlt2 k c)
          ((), decide (Odd ℓ.1)) * S.incl 1)) =
      (catalan n : ℂ) • altProjAlg k := by
    have hterm : ∀ ξ ∈ (univ : Finset (NCFin (2 * n))).filter (fun ξ ↦ ξ.1.IsPairing),
        ncExtension S.incl (opValCumulant S) ξ
          (fun ℓ ↦ StarPolynomial.withStar (fun _ : Unit ↦ limitAlt2 k c)
            ((), decide (Odd ℓ.1)) * S.incl 1) = altProjAlg k := fun ξ hξ ↦ by
      have hfn : (fun ℓ : Fin (2 * n) ↦
          StarPolynomial.withStar (fun _ : Unit ↦ limitAlt2 k c)
            ((), decide (Odd ℓ.1)) * S.incl 1) =
          fun ℓ ↦ if Odd ℓ.1 then star (limitAlt2 k c) else limitAlt2 k c := funext fun ℓ ↦ by
        rw [map_one, mul_one]; by_cases hodd : Odd ℓ.1 <;> simp [hodd]
      rw [hfn]
      exact ncExtension_alternating_eq S (limitAlt2 k c) (star (limitAlt2 k c)) (altProjAlg k)
        hx0 hy0 hxy hyx (by rw [limitSkProbSpace_incl hk hM]; exact limitAlt2_mul_altProjAlg k c)
        (by rw [limitSkProbSpace_incl hk hM]; exact star_limitAlt2_mul_altProjAlg k c)
        (by rw [limitSkProbSpace_incl hk hM]; exact altProjAlg_mul_limitAlt2 k c)
        (by rw [limitSkProbSpace_incl hk hM]; exact altProjAlg_mul_star_limitAlt2 k c)
        n hn ξ (Finset.mem_filter.1 hξ).2
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, ← Fintype.card_subtype,
      NoncrossingPartition.card_isPairing_fin_eq_catalan, ← Nat.cast_smul_eq_nsmul ℂ]
  rw [SkProbSpace.canonicalState_def, hcond, hsum, map_smul, unitCoeff_altProjAlg, smul_eq_mul,
    mul_comm]

/-- Even moment ($n \ge 1$) of $s_3$ in `limitSkProbSpace hk hM`: $(k!)^{-1} C_n$. -/
theorem canonicalState_limitHermSym3_pow_even {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {μ : ∀ N, Measure (Ω N)} {k : ℕ} (hk : 1 ≤ k)
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c') (hre : 0 < c + c'.re) {n : ℕ} (hn : 1 ≤ n) :
    (limitSkProbSpace hk hM).canonicalState (limitHermSym3 k c c' ^ (2 * n)) =
      (Nat.factorial k : ℂ)⁻¹ * (catalan n : ℂ) := by
  let S := limitSkProbSpace hk hM
  have hmem := limitHermSym3_mem_genSpan k c c'
  have hmem_s : star (limitHermSym3 k c c') ∈ Submodule.span ℂ
      {a | ∃ q : Equiv.Perm (Fin (2 * k)) × Bool, a = StarPolynomial.withStar (limitGen k) q} := by
    rwa [star_limitHermSym3]
  have hcirc := isSkCircular_of_genSpan hk hM (limitHermSym3 k c c') hmem hmem_s
  have hcent := isSkCentered_limitHermSym3 hk hM
  have hprod : limitHermSym3 k c c' ^ (2 * n) =
      (List.ofFn fun _ : Fin (2 * n) ↦
        StarPolynomial.withStar (fun _ : Unit ↦ limitHermSym3 k c c')
          ((), false) * S.incl 1).prod := by
    rw [show limitHermSym3 k c c' ^ (2 * n) = (limitHermSym3 k c c' * limitHermSym3 k c c') ^ n
        by rw [← sq, ← pow_mul],
      ← list_ofFn_alternating_prod (limitHermSym3 k c c') (limitHermSym3 k c c') n]
    congr 1; rw [List.ofFn_inj]; funext ℓ; simp [map_one, mul_one]
  have hx0 : S.condExp (limitHermSym3 k c c') = 0 := by
    simpa [S, StarPolynomial.withStar_mk_false] using
      hcent.condExp_withStar_eq_zero ((), false) 1 1
  have hxy : S.condExp (limitHermSym3 k c c' * limitHermSym3 k c c') = symProjAlg k := by
    have h := limitCondExp_limitHermSym3_mul_unit hk hM hre 1
    simpa [groupAlgBasis_one, map_one, mul_one, ← symProjAlg_def, S] using h
  have hcond := hcirc.condExp_prod_eq_sum_isPairing hcent (by omega : 0 < 2 * n)
    (fun _ ↦ ((), false)) (fun _ ↦ 1)
  rw [← hprod] at hcond
  have hsum : (∑ ξ ∈ (univ : Finset (NCFin (2 * n))).filter (fun ξ ↦ ξ.1.IsPairing),
      ncExtension S.incl (opValCumulant S) ξ
        (fun _ ↦ StarPolynomial.withStar (fun _ : Unit ↦ limitHermSym3 k c c')
          ((), false) * S.incl 1)) =
      (catalan n : ℂ) • symProjAlg k := by
    have hterm : ∀ ξ ∈ (univ : Finset (NCFin (2 * n))).filter (fun ξ ↦ ξ.1.IsPairing),
        ncExtension S.incl (opValCumulant S) ξ
          (fun _ ↦ StarPolynomial.withStar (fun _ : Unit ↦ limitHermSym3 k c c')
            ((), false) * S.incl 1) = symProjAlg k := fun ξ hξ ↦ by
      have hfn : (fun _ : Fin (2 * n) ↦
          StarPolynomial.withStar (fun _ : Unit ↦ limitHermSym3 k c c')
            ((), false) * S.incl 1) =
          fun ℓ : Fin (2 * n) ↦
            if Odd ℓ.1 then limitHermSym3 k c c' else limitHermSym3 k c c' := funext fun ℓ ↦ by
        simp [map_one, mul_one]
      rw [hfn]
      exact ncExtension_alternating_eq S (limitHermSym3 k c c') (limitHermSym3 k c c')
        (symProjAlg k) hx0 hx0 hxy hxy
        (by rw [limitSkProbSpace_incl hk hM]; exact limitHermSym3_mul_symProjAlg k c c')
        (by rw [limitSkProbSpace_incl hk hM]; exact limitHermSym3_mul_symProjAlg k c c')
        (by rw [limitSkProbSpace_incl hk hM]; exact symProjAlg_mul_limitHermSym3 k c c')
        (by rw [limitSkProbSpace_incl hk hM]; exact symProjAlg_mul_limitHermSym3 k c c')
        n hn ξ (Finset.mem_filter.1 hξ).2
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, ← Fintype.card_subtype,
      NoncrossingPartition.card_isPairing_fin_eq_catalan, ← Nat.cast_smul_eq_nsmul ℂ]
  rw [SkProbSpace.canonicalState_def, hcond, hsum, map_smul, unitCoeff_symProjAlg, smul_eq_mul,
    mul_comm]

/-- Odd moments of $s_3$ vanish in `limitSkProbSpace hk hM`. -/
theorem canonicalState_limitHermSym3_pow_odd {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {μ : ∀ N, Measure (Ω N)} {k : ℕ} (hk : 1 ≤ k)
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c') (n : ℕ) :
    (limitSkProbSpace hk hM).canonicalState (limitHermSym3 k c c' ^ (2 * n + 1)) = 0 := by
  let S := limitSkProbSpace hk hM
  have hmem := limitHermSym3_mem_genSpan k c c'
  have hmem_s : star (limitHermSym3 k c c') ∈ Submodule.span ℂ
      {a | ∃ q : Equiv.Perm (Fin (2 * k)) × Bool, a = StarPolynomial.withStar (limitGen k) q} := by
    rwa [star_limitHermSym3]
  have hcirc := isSkCircular_of_genSpan hk hM (limitHermSym3 k c c') hmem hmem_s
  have hcent := isSkCentered_limitHermSym3 hk hM
  have hprod : limitHermSym3 k c c' ^ (2 * n + 1) =
      (List.ofFn fun _ : Fin (2 * n + 1) ↦
        StarPolynomial.withStar (fun _ : Unit ↦ limitHermSym3 k c c')
          ((), false) * S.incl 1).prod := by
    have hconst : ∀ (m : ℕ) (a : LimitAlg k),
        (List.ofFn fun _ : Fin m ↦ a).prod = a ^ m := fun m a ↦ by
      induction m with
      | zero => simp
      | succ m ih => rw [List.ofFn_succ, List.prod_cons, ih, pow_succ']
    simp only [StarPolynomial.withStar_mk_false, map_one, mul_one, hconst]
  have hcond := hcirc.condExp_prod_eq_sum_isPairing hcent (by omega : 0 < 2 * n + 1)
    (fun _ ↦ ((), false)) (fun _ ↦ 1)
  have hemp : (univ : Finset (NCFin (2 * n + 1))).filter (fun ξ ↦ ξ.1.IsPairing) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro ξ _ hpair
    have hev := hpair.even_card
    simp only [Finset.card_univ, Fintype.card_fin] at hev
    exact Nat.not_odd_iff_even.mpr hev (by exact ⟨n, rfl⟩)
  rw [← hprod] at hcond
  rw [SkProbSpace.canonicalState_def, hcond, hemp, Finset.sum_empty, map_zero]

end DilutedLawsAndCatalanMoments

end Papers.arxiv_2307_11439
