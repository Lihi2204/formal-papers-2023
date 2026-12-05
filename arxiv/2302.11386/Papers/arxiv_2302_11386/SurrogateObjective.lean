module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xiaohe Luo, Warren B. Powell, "Entropy Minimization for Optimization of Expensive, Unimodal
Functions", arXiv:2302.11386, https://arxiv.org/abs/2302.11386. Original paper copyright (c) 2023
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.InformationTheory.Entropy.Differential
public import Mathlib.Probability.CDF
public import Papers.arxiv_2302_11386.PosteriorUpdate

import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# Analytical Surrogate Objective and Base-2 Differential Entropy Reduction

Base-2 differential entropy and Kullback-Leibler divergence on probability densities over subsets of
`ℝ`, bridge lemmas to `InformationTheory.diffEntropy`, telescoping multi-step relative entropy
increments, exact closed-form derivation of the one-step Sampled Belief Entropy Search (SBES)
surrogate objective `\nu^n(h, z)`, and nonpositivity / strict negativity of expected posterior
entropy change for Xiaohe Luo and Warren B. Powell (`arXiv:2302.11386v1`).

## Main declarations

* **Base-2 differential entropy and relative entropy (Section A)**:
  `diffEntropy_withDensity_eq_mul_log_two`, `diffEntropyBase2_eq_div_log_two_diffEntropy`,
  `klDivDensityBase2_uniform_eq`, `klDivDensityBase2_uniform_sub_eq`,
  `telescoping_klDivDensityBase2_uniform`.
* **Analytical SBES surrogate objective and entropy reduction (Section B)**:
  `sbesSurrogateObj_symm`, `integrableOn_sbesPosteriorDensityOne_mul_logb`,
  `integrableOn_sbesPosteriorDensityZero_mul_logb`, `sbesSurrogateObj_eq_expected_entropy_change`,
  `sbesSurrogateObj_nonpos`, `sbesSurrogateObj_neg`.

## Source correspondence

Formalizes Section 3.3.1 and the introductory entropy-reduction
inequality of Section 4 (`\label{theory}`, line 415) of `main.tex`
(`arXiv:2302.11386v1`):
* Base-2 differential entropy `H(p)` and relative entropy `D_{KL}(p ‖ q)` (lines 346–360).
* Telescoping value function `\tilde{V}_n(S^n)` (`\eqref{eq:30}`) and one-step lookahead
  equivalence (`\eqref{eq:31}`): `telescoping_klDivDensityBase2_uniform`,
  `klDivDensityBase2_uniform_sub_eq`.
* Closed-form surrogate objective `\nu^n(h, z)` (`\eqref{eq:sbes}`):
  `sbesSurrogateObj_eq_expected_entropy_change`.
* Nonpositivity and strict negativity of expected entropy change (Section 4, line 415):
  `sbesSurrogateObj_nonpos`, `sbesSurrogateObj_neg`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2302_11386

/-! ### Section A: Base-2 Differential Entropy and Relative Entropy on Densities -/

/-- Exact bridge in `EReal` between `InformationTheory.diffEntropy` of
`(volume.restrict X).withDensity (fun x ↦ ENNReal.ofReal (p x))` and `diffEntropyBase2 X p`. -/
theorem diffEntropy_withDensity_eq_mul_log_two {X : Set ℝ} {p : ℝ → ℝ}
    (hX : MeasurableSet X) (hp_nn : ∀ x ∈ X, 0 ≤ p x)
    (hp_int : IntegrableOn p X volume)
    (hent_int : IntegrableOn (fun x ↦ p x * Real.logb 2 (p x)) X volume) :
    InformationTheory.diffEntropy
        ((volume.restrict X).withDensity (fun x ↦ ENNReal.ofReal (p x))) =
      ((Real.log 2 * diffEntropyBase2 X p : ℝ) : EReal) := by
  let fNN : ℝ → ℝ≥0 := fun x ↦ (X.indicator p x).toNNReal
  have hwd : (volume.restrict X).withDensity (fun x ↦ ENNReal.ofReal (p x)) =
      volume.withDensity (fun x ↦ (fNN x : ℝ≥0∞)) := by
    rw [← withDensity_indicator hX]
    refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ X <;> simp [fNN, hx, ENNReal.ofReal]
  have hf_meas : AEMeasurable fNN volume :=
    measurable_real_toNNReal.comp_aemeasurable
      ((aemeasurable_indicator_iff hX).mpr hp_int.1.aemeasurable)
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hmul_log : ∀ x : ℝ, p x * Real.log (p x) = Real.log 2 * (p x * Real.logb 2 (p x)) := by
    intro x
    rw [← Real.log_div_log]
    field_simp [hlog2]
  have hfun : (fun x : ℝ ↦ (fNN x : ℝ) * Real.log (fNN x)) =
      X.indicator (fun x ↦ p x * Real.log (p x)) := by
    ext x
    by_cases hx : x ∈ X
    · simp [fNN, hx, Real.coe_toNNReal (p x) (hp_nn x hx)]
    · simp [fNN, hx]
  have hint_ind : Integrable (X.indicator (fun x ↦ p x * Real.log (p x))) volume := by
    refine (integrable_indicator_iff hX).mpr ?_
    rw [funext hmul_log]
    exact hent_int.const_mul (Real.log 2)
  rw [InformationTheory.diffEntropy_def, InformationTheory.relDiffEntropy_def, hwd,
    TauCeti.boltzmannEntropy_withDensity hf_meas, hfun,
    TauCeti.potentialEnergy_of_integrable hint_ind, integral_indicator hX]
  simp_rw [hmul_log]
  rw [integral_const_mul, ← EReal.coe_neg, diffEntropyBase2_def, mul_neg]

/-- Base-2 differential entropy `diffEntropyBase2 X p` equals the natural-base differential entropy
`InformationTheory.diffEntropy` divided by `Real.log 2`. -/
theorem diffEntropyBase2_eq_div_log_two_diffEntropy {X : Set ℝ} {p : ℝ → ℝ}
    (hX : MeasurableSet X) (hp_nn : ∀ x ∈ X, 0 ≤ p x)
    (hp_int : IntegrableOn p X volume)
    (hent_int : IntegrableOn (fun x ↦ p x * Real.logb 2 (p x)) X volume) :
    diffEntropyBase2 X p =
      (InformationTheory.diffEntropy
        ((volume.restrict X).withDensity (fun x ↦ ENNReal.ofReal (p x)))).toReal /
        Real.log 2 := by
  rw [diffEntropy_withDensity_eq_mul_log_two hX hp_nn hp_int hent_int, EReal.toReal_coe,
    mul_div_cancel_left₀ _ (Real.log_pos one_lt_two).ne']

/-- Relative entropy of a probability density `p` on `X` with respect to the uniform reference
density `(volume.real X)⁻¹` equals `log_2 (volume.real X) - diffEntropyBase2 X p`. -/
theorem klDivDensityBase2_uniform_eq {X : Set ℝ} {p : ℝ → ℝ}
    (hvol : 0 < volume.real X) (hp_int : IntegrableOn p X volume)
    (hp_one : ∫ x in X, p x = 1)
    (hent_int : IntegrableOn (fun x ↦ p x * Real.logb 2 (p x)) X volume) :
    klDivDensityBase2 X p (fun _ ↦ (volume.real X)⁻¹) =
      Real.logb 2 (volume.real X) - diffEntropyBase2 X p := by
  have hpoint : (fun x : ℝ ↦ p x * Real.logb 2 (p x / (volume.real X)⁻¹)) =
      fun x ↦ p x * Real.logb 2 (p x) + p x * Real.logb 2 (volume.real X) := by
    ext x
    by_cases hpx : p x = 0
    · simp [hpx]
    · rw [div_inv_eq_mul, Real.logb_mul hpx hvol.ne']
      ring
  rw [klDivDensityBase2_def, hpoint, integral_add hent_int (hp_int.mul_const _),
    integral_mul_const, hp_one, one_mul, diffEntropyBase2_def]
  ring

/-- The increment in relative entropy to the uniform density on `X` equals the negated increment in
base-2 differential entropy, establishing the equivalence between maximizing relative-entropy gain
and minimizing expected differential entropy. -/
theorem klDivDensityBase2_uniform_sub_eq {X : Set ℝ} {p₁ p₂ : ℝ → ℝ}
    (hvol : 0 < volume.real X)
    (hp₁_int : IntegrableOn p₁ X volume) (hp₁_one : ∫ x in X, p₁ x = 1)
    (hent₁_int : IntegrableOn (fun x ↦ p₁ x * Real.logb 2 (p₁ x)) X volume)
    (hp₂_int : IntegrableOn p₂ X volume) (hp₂_one : ∫ x in X, p₂ x = 1)
    (hent₂_int : IntegrableOn (fun x ↦ p₂ x * Real.logb 2 (p₂ x)) X volume) :
    klDivDensityBase2 X p₂ (fun _ ↦ (volume.real X)⁻¹) -
        klDivDensityBase2 X p₁ (fun _ ↦ (volume.real X)⁻¹) =
      -(diffEntropyBase2 X p₂ - diffEntropyBase2 X p₁) := by
  rw [klDivDensityBase2_uniform_eq hvol hp₂_int hp₂_one hent₂_int,
    klDivDensityBase2_uniform_eq hvol hp₁_int hp₁_one hent₁_int]
  ring

/-- Telescoping sum identity for multi-step relative entropy increments along a sequence of
densities `p : ℕ → ℝ → ℝ`: summing `D_{KL}(p (i + 1) ‖ U_X) - D_{KL}(p i ‖ U_X)` over
`i ∈ Finset.Ico n N` equals `D_{KL}(p N ‖ U_X) - D_{KL}(p n ‖ U_X)` when `n ≤ N`. -/
theorem telescoping_klDivDensityBase2_uniform (X : Set ℝ) (p : ℕ → ℝ → ℝ) {n N : ℕ}
    (hnN : n ≤ N) :
    (∑ i ∈ Finset.Ico n N,
        (klDivDensityBase2 X (p (i + 1)) (fun _ ↦ (volume.real X)⁻¹) -
          klDivDensityBase2 X (p i) (fun _ ↦ (volume.real X)⁻¹))) =
      klDivDensityBase2 X (p N) (fun _ ↦ (volume.real X)⁻¹) -
        klDivDensityBase2 X (p n) (fun _ ↦ (volume.real X)⁻¹) :=
  Finset.sum_Ico_sub
    (fun i ↦ klDivDensityBase2 X (p i) (fun _ ↦ (volume.real X)⁻¹)) hnN

/-! ### Section B: Analytical SBES Surrogate Objective and Entropy Reduction -/

/-- Symmetry `sbesSurrogateObj g gBar F h z = sbesSurrogateObj g gBar F z h`. -/
theorem sbesSurrogateObj_symm (g gBar : ℝ) (F : ℝ → ℝ) (h z : ℝ) :
    sbesSurrogateObj g gBar F h z = sbesSurrogateObj g gBar F z h := by
  simp only [sbesSurrogateObj_def, min_comm, max_comm]

private lemma integrable_piecewise_three {μ : Measure ℝ} {f₁ f₂ f₃ : ℝ → ℝ}
    (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ) (xL xR : ℝ) :
    Integrable ((Set.Iic xL).piecewise f₁ ((Set.Ioo xL xR).piecewise f₂ f₃)) μ := by
  rw [← Set.indicator_add_compl_eq_piecewise, ← Set.indicator_add_compl_eq_piecewise]
  have h23 : Integrable ((Set.Ioo xL xR).indicator f₂ + (Set.Ioo xL xR)ᶜ.indicator f₃) μ :=
    ((integrable_indicator_iff measurableSet_Ioo).mpr h₂.integrableOn).add
      ((integrable_indicator_iff measurableSet_Ioo.compl).mpr h₃.integrableOn)
  exact ((integrable_indicator_iff measurableSet_Iic).mpr h₁.integrableOn).add
    ((integrable_indicator_iff measurableSet_Iic.compl).mpr h23.integrableOn)

private lemma setIntegral_three_regions {X : Set ℝ} {φ : ℝ → ℝ} (hX : MeasurableSet X)
    (hφ : IntegrableOn φ X volume) {xL xR : ℝ} (hLR : xL < xR) :
    ∫ x in X, φ x =
      (∫ x in X ∩ Set.Iic xL, φ x) + (∫ x in X ∩ Set.Ioo xL xR, φ x) +
        (∫ x in X ∩ Set.Ici xR, φ x) := by
  let A₁ := X ∩ Set.Iic xL
  let A₂ := X ∩ Set.Ioo xL xR
  let A₃ := X ∩ Set.Ici xR
  have hd12 : Disjoint A₁ A₂ := Set.disjoint_iff.mpr fun x ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ ↦
    not_lt_of_ge h1 h2.1
  have hd12_3 : Disjoint (A₁ ∪ A₂) A₃ := Set.disjoint_iff.mpr fun x ⟨h12, ⟨_, h3⟩⟩ ↦ by
    rcases h12 with ⟨_, h1⟩ | ⟨_, h2⟩
    · exact not_lt_of_ge (h3.trans h1) hLR
    · exact not_lt_of_ge h3 h2.2
  have hunion : (A₁ ∪ A₂) ∪ A₃ = X := by
    ext x
    simp only [A₁, A₂, A₃, Set.mem_union, Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo, Set.mem_Ici]
    refine ⟨?_, fun hx ↦ ?_⟩
    · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
    · rcases le_or_gt x xL with h1 | h1
      · exact Or.inl (Or.inl ⟨hx, h1⟩)
      · rcases lt_or_ge x xR with h2 | h2
        · exact Or.inl (Or.inr ⟨hx, h1, h2⟩)
        · exact Or.inr ⟨hx, h2⟩
  conv_lhs => rw [← hunion]
  rw [setIntegral_union hd12_3 (hX.inter measurableSet_Ici)
      ((hφ.mono_set Set.inter_subset_left).union (hφ.mono_set Set.inter_subset_left))
      (hφ.mono_set Set.inter_subset_left),
    setIntegral_union hd12 (hX.inter measurableSet_Ioo)
      (hφ.mono_set Set.inter_subset_left) (hφ.mono_set Set.inter_subset_left)]

private lemma mul_logb_const_mul {r : ℝ} (hr : r ≠ 0) (t : ℝ) :
    (r * t) * Real.logb 2 (r * t) = r * (t * Real.logb 2 t) + (r * Real.logb 2 r) * t := by
  by_cases ht : t = 0
  · simp [ht]
  · rw [Real.logb_mul hr ht]
    ring

private lemma mul_logb_const_mul_zero_or (r t : ℝ) :
    (r * t) * Real.logb 2 (r * t) = r * (t * Real.logb 2 t) + (r * Real.logb 2 r) * t := by
  by_cases hr : r = 0
  · simp [hr]
  · exact mul_logb_const_mul hr t

/-- Integrability of `q ↦ q x * log_2 (q x)` for `q = sbesPosteriorDensityOne` whenever `p` and
`p * log_2 p` are integrable on `X`. -/
theorem integrableOn_sbesPosteriorDensityOne_mul_logb {X : Set ℝ} {p : ℝ → ℝ}
    (hp_int : IntegrableOn p X volume)
    (hent_int : IntegrableOn (fun x ↦ p x * Real.logb 2 (p x)) X volume)
    (F : ℝ → ℝ) (g gBar xL xR : ℝ) :
    IntegrableOn (fun x ↦ sbesPosteriorDensityOne p F g gBar xL xR x *
      Real.logb 2 (sbesPosteriorDensityOne p F g gBar xL xR x)) X volume := by
  let u₁ := sbesNormOne g gBar F xL xR
  have hpiece : (fun x ↦ sbesPosteriorDensityOne p F g gBar xL xR x *
      Real.logb 2 (sbesPosteriorDensityOne p F g gBar xL xR x)) =
      (Set.Iic xL).piecewise
        (fun x ↦ (1 - g) / u₁ * (p x * Real.logb 2 (p x)) +
          ((1 - g) / u₁ * Real.logb 2 ((1 - g) / u₁)) * p x)
        ((Set.Ioo xL xR).piecewise
          (fun x ↦ (1 - gBar) / u₁ * (p x * Real.logb 2 (p x)) +
            ((1 - gBar) / u₁ * Real.logb 2 ((1 - gBar) / u₁)) * p x)
          (fun x ↦ g / u₁ * (p x * Real.logb 2 (p x)) +
            (g / u₁ * Real.logb 2 (g / u₁)) * p x)) := by
    ext x
    simp only [sbesPosteriorDensityOne_def, Set.piecewise, Set.mem_Iic, Set.mem_Ioo, u₁]
    split_ifs <;> exact mul_logb_const_mul_zero_or _ (p x)
  rw [hpiece]
  exact integrable_piecewise_three
    ((hent_int.const_mul _).add (hp_int.const_mul _))
    ((hent_int.const_mul _).add (hp_int.const_mul _))
    ((hent_int.const_mul _).add (hp_int.const_mul _)) xL xR

/-- Integrability of `q ↦ q x * log_2 (q x)` for `q = sbesPosteriorDensityZero` whenever `p` and
`p * log_2 p` are integrable on `X`. -/
theorem integrableOn_sbesPosteriorDensityZero_mul_logb {X : Set ℝ} {p : ℝ → ℝ}
    (hp_int : IntegrableOn p X volume)
    (hent_int : IntegrableOn (fun x ↦ p x * Real.logb 2 (p x)) X volume)
    (F : ℝ → ℝ) (g gBar xL xR : ℝ) :
    IntegrableOn (fun x ↦ sbesPosteriorDensityZero p F g gBar xL xR x *
      Real.logb 2 (sbesPosteriorDensityZero p F g gBar xL xR x)) X volume := by
  have heq : (fun x ↦ sbesPosteriorDensityZero p F g gBar xL xR x *
      Real.logb 2 (sbesPosteriorDensityZero p F g gBar xL xR x)) =
      fun x ↦ sbesPosteriorDensityOne p F (1 - g) (1 - gBar) xL xR x *
        Real.logb 2 (sbesPosteriorDensityOne p F (1 - g) (1 - gBar) xL xR x) := by
    ext x
    rw [sbesPosteriorDensityZero_def, sbesPosteriorDensityOne_def,
      sbesNormZero_def, sbesNormOne_def]
    split_ifs <;> ring_nf
  rw [heq]
  exact integrableOn_sbesPosteriorDensityOne_mul_logb hp_int hent_int F (1 - g) (1 - gBar) xL xR

private lemma normOne_mul_diffEntropyBase2_posteriorOne {X : Set ℝ} {p : ℝ → ℝ}
    (hX : MeasurableSet X) (hp_nn : ∀ x ∈ X, 0 ≤ p x)
    (hp_int : IntegrableOn p X volume) (hp_one : ∫ x in X, p x = 1)
    (hent_int : IntegrableOn (fun x ↦ p x * Real.logb 2 (p x)) X volume)
    {g gBar xL xR : ℝ} (hg : g ∈ Set.Ioo 0 1) (hgBar : gBar ∈ Set.Ioo 0 1)
    (hLR : xL < xR) :
    let F : ℝ → ℝ :=
      cdf ((volume.restrict X).withDensity (fun x ↦ ENNReal.ofReal (p x)))
    let u₁ := sbesNormOne g gBar F xL xR
    u₁ * diffEntropyBase2 X (sbesPosteriorDensityOne p F g gBar xL xR) =
      -(1 - g) * (∫ x in X ∩ Set.Iic xL, p x * Real.logb 2 (p x)) -
        (1 - gBar) * (∫ x in X ∩ Set.Ioo xL xR, p x * Real.logb 2 (p x)) -
        g * (∫ x in X ∩ Set.Ici xR, p x * Real.logb 2 (p x)) -
        (1 - g) * Real.logb 2 (1 - g) * F xL -
        (1 - gBar) * Real.logb 2 (1 - gBar) * (F xR - F xL) -
        g * Real.logb 2 g * (1 - F xR) +
        u₁ * Real.logb 2 u₁ := by
  let μ := (volume.restrict X).withDensity (fun x ↦ ENNReal.ofReal (p x))
  let F : ℝ → ℝ := cdf μ
  let u₁ := sbesNormOne g gBar F xL xR
  have hu : u₁ ∈ Set.Ioo 0 1 := sbesNormOne_mem_Ioo hg hgBar
    (cdf_nonneg μ xL) (monotone_cdf μ hLR.le) (cdf_le_one μ xR)
  have hu_ne : u₁ ≠ 0 := hu.1.ne'
  have hg1_ne : 1 - g ≠ 0 := (sub_pos.mpr hg.2).ne'
  have hgb1_ne : 1 - gBar ≠ 0 := (sub_pos.mpr hgBar.2).ne'
  have hg_ne : g ≠ 0 := hg.1.ne'
  dsimp only
  rw [diffEntropyBase2_def, setIntegral_three_regions hX
    (integrableOn_sbesPosteriorDensityOne_mul_logb hp_int hent_int F g gBar xL xR) hLR]
  have hreg1 : ∫ x in X ∩ Set.Iic xL, sbesPosteriorDensityOne p F g gBar xL xR x *
      Real.logb 2 (sbesPosteriorDensityOne p F g gBar xL xR x) =
      (1 - g) / u₁ * (∫ x in X ∩ Set.Iic xL, p x * Real.logb 2 (p x)) +
        ((1 - g) / u₁ * (Real.logb 2 (1 - g) - Real.logb 2 u₁)) * F xL := by
    have hcongr : Set.EqOn
        (fun x ↦ sbesPosteriorDensityOne p F g gBar xL xR x *
          Real.logb 2 (sbesPosteriorDensityOne p F g gBar xL xR x))
        (fun x ↦ (1 - g) / u₁ * (p x * Real.logb 2 (p x)) +
          ((1 - g) / u₁ * (Real.logb 2 (1 - g) - Real.logb 2 u₁)) * p x)
        (X ∩ Set.Iic xL) := fun x hx ↦ by
      dsimp only
      rw [sbesPosteriorDensityOne_of_le p F g gBar xL xR hx.2,
        mul_logb_const_mul (div_ne_zero hg1_ne hu_ne) (p x), Real.logb_div hg1_ne hu_ne]
    rw [setIntegral_congr_fun (hX.inter measurableSet_Iic) hcongr,
      integral_add ((hent_int.mono_set Set.inter_subset_left).const_mul _)
        ((hp_int.mono_set Set.inter_subset_left).const_mul _),
      integral_const_mul, integral_const_mul, setIntegral_Iic_eq_cdf hX hp_nn hp_int hp_one xL]
  have hreg2 : ∫ x in X ∩ Set.Ioo xL xR, sbesPosteriorDensityOne p F g gBar xL xR x *
      Real.logb 2 (sbesPosteriorDensityOne p F g gBar xL xR x) =
      (1 - gBar) / u₁ * (∫ x in X ∩ Set.Ioo xL xR, p x * Real.logb 2 (p x)) +
        ((1 - gBar) / u₁ * (Real.logb 2 (1 - gBar) - Real.logb 2 u₁)) * (F xR - F xL) := by
    have hcongr : Set.EqOn
        (fun x ↦ sbesPosteriorDensityOne p F g gBar xL xR x *
          Real.logb 2 (sbesPosteriorDensityOne p F g gBar xL xR x))
        (fun x ↦ (1 - gBar) / u₁ * (p x * Real.logb 2 (p x)) +
          ((1 - gBar) / u₁ * (Real.logb 2 (1 - gBar) - Real.logb 2 u₁)) * p x)
        (X ∩ Set.Ioo xL xR) := fun x hx ↦ by
      dsimp only
      rw [sbesPosteriorDensityOne_of_lt_of_lt p F g gBar xL xR hx.2.1 hx.2.2,
        mul_logb_const_mul (div_ne_zero hgb1_ne hu_ne) (p x), Real.logb_div hgb1_ne hu_ne]
    rw [setIntegral_congr_fun (hX.inter measurableSet_Ioo) hcongr,
      integral_add ((hent_int.mono_set Set.inter_subset_left).const_mul _)
        ((hp_int.mono_set Set.inter_subset_left).const_mul _),
      integral_const_mul, integral_const_mul,
      setIntegral_Ioo_eq_cdf_sub hX hp_nn hp_int hp_one hLR.le]
  have hreg3 : ∫ x in X ∩ Set.Ici xR, sbesPosteriorDensityOne p F g gBar xL xR x *
      Real.logb 2 (sbesPosteriorDensityOne p F g gBar xL xR x) =
      g / u₁ * (∫ x in X ∩ Set.Ici xR, p x * Real.logb 2 (p x)) +
        (g / u₁ * (Real.logb 2 g - Real.logb 2 u₁)) * (1 - F xR) := by
    have hcongr : Set.EqOn
        (fun x ↦ sbesPosteriorDensityOne p F g gBar xL xR x *
          Real.logb 2 (sbesPosteriorDensityOne p F g gBar xL xR x))
        (fun x ↦ g / u₁ * (p x * Real.logb 2 (p x)) +
          (g / u₁ * (Real.logb 2 g - Real.logb 2 u₁)) * p x)
        (X ∩ Set.Ici xR) := fun x hx ↦ by
      dsimp only
      rw [sbesPosteriorDensityOne_of_ge p F g gBar hLR hx.2,
        mul_logb_const_mul (div_ne_zero hg_ne hu_ne) (p x), Real.logb_div hg_ne hu_ne]
    rw [setIntegral_congr_fun (hX.inter measurableSet_Ici) hcongr,
      integral_add ((hent_int.mono_set Set.inter_subset_left).const_mul _)
        ((hp_int.mono_set Set.inter_subset_left).const_mul _),
      integral_const_mul, integral_const_mul,
      setIntegral_Ici_eq_one_sub_cdf hX hp_nn hp_int hp_one xR]
  change u₁ * -(_ + _ + _) = _
  rw [hreg1, hreg2, hreg3]
  have hu_def : (1 - g) * F xL + (1 - gBar) * (F xR - F xL) + g * (1 - F xR) = u₁ :=
    (sbesNormOne_def g gBar F xL xR).symm
  field_simp [hu_ne]
  linear_combination Real.logb 2 u₁ * hu_def

/-- Exact analytical formula for the one-step expected change in base-2 differential entropy: for
`h ≠ z` and `g, gBar ∈ (0, 1)`, the expected posterior differential entropy minus the prior
differential entropy equals `sbesSurrogateObj g gBar F h z`. -/
theorem sbesSurrogateObj_eq_expected_entropy_change {X : Set ℝ} {p : ℝ → ℝ}
    (hX : MeasurableSet X) (hp_nn : ∀ x ∈ X, 0 ≤ p x)
    (hp_int : IntegrableOn p X volume) (hp_one : ∫ x in X, p x = 1)
    (hent_int : IntegrableOn (fun x ↦ p x * Real.logb 2 (p x)) X volume)
    {g gBar h z : ℝ} (hg : g ∈ Set.Ioo 0 1) (hgBar : gBar ∈ Set.Ioo 0 1)
    (hne : h ≠ z) :
    let F : ℝ → ℝ :=
      cdf ((volume.restrict X).withDensity (fun x ↦ ENNReal.ofReal (p x)))
    let xL := min h z
    let xR := max h z
    sbesNormOne g gBar F xL xR *
        diffEntropyBase2 X (sbesPosteriorDensityOne p F g gBar xL xR) +
      sbesNormZero g gBar F xL xR *
        diffEntropyBase2 X (sbesPosteriorDensityZero p F g gBar xL xR) -
      diffEntropyBase2 X p =
    sbesSurrogateObj g gBar F h z := by
  dsimp only
  let F : ℝ → ℝ := cdf ((volume.restrict X).withDensity (fun x ↦ ENNReal.ofReal (p x)))
  let xL := min h z
  let xR := max h z
  have hLR : xL < xR := min_lt_max.mpr hne
  have h1 := normOne_mul_diffEntropyBase2_posteriorOne hX hp_nn hp_int hp_one hent_int
    hg hgBar hLR
  have h0 := normOne_mul_diffEntropyBase2_posteriorOne hX hp_nn hp_int hp_one hent_int
    (g := 1 - g) (gBar := 1 - gBar)
    ⟨by linarith [hg.2], by linarith [hg.1]⟩
    ⟨by linarith [hgBar.2], by linarith [hgBar.1]⟩ hLR
  dsimp only at h1 h0
  have hnorm0 : sbesNormOne (1 - g) (1 - gBar) F xL xR = sbesNormZero g gBar F xL xR := by
    rw [sbesNormOne_def, sbesNormZero_def]; ring
  have hdens0 : sbesPosteriorDensityOne p F (1 - g) (1 - gBar) xL xR =
      sbesPosteriorDensityZero p F g gBar xL xR := by
    ext x
    rw [sbesPosteriorDensityOne_def, sbesPosteriorDensityZero_def,
      sbesNormOne_def, sbesNormZero_def]
    split_ifs <;> ring_nf
  rw [hnorm0, hdens0] at h0
  have h1g : (1 - (1 - g)) = g := by ring
  have h1gb : (1 - (1 - gBar)) = gBar := by ring
  rw [h1g, h1gb] at h0
  have hent_split : diffEntropyBase2 X p =
      -((∫ x in X ∩ Set.Iic xL, p x * Real.logb 2 (p x)) +
        (∫ x in X ∩ Set.Ioo xL xR, p x * Real.logb 2 (p x)) +
        (∫ x in X ∩ Set.Ici xR, p x * Real.logb 2 (p x))) := by
    rw [diffEntropyBase2_def, setIntegral_three_regions hX hent_int hLR]
  change sbesNormOne g gBar F xL xR *
      diffEntropyBase2 X (sbesPosteriorDensityOne p F g gBar xL xR) +
    sbesNormZero g gBar F xL xR *
      diffEntropyBase2 X (sbesPosteriorDensityZero p F g gBar xL xR) -
    diffEntropyBase2 X p = sbesSurrogateObj g gBar F h z
  rw [h1, h0, hent_split, sbesSurrogateObj_def]
  dsimp only
  ring

private lemma add_mul_logb_one_sub_eq_neg_binEntropy_div (t : ℝ) :
    t * Real.logb 2 t + (1 - t) * Real.logb 2 (1 - t) =
      -Real.binEntropy t / Real.log 2 := by
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog,
    ← Real.log_div_log, ← Real.log_div_log]
  ring

private lemma sbesSurrogateObj_eq_binEntropy_div (g gBar : ℝ) (F : ℝ → ℝ) (h z : ℝ) :
    sbesSurrogateObj g gBar F h z =
      let xL := min h z
      let xR := max h z
      let u₁ := sbesNormOne g gBar F xL xR
      ((1 - (F xR - F xL)) * Real.binEntropy g + (F xR - F xL) * Real.binEntropy gBar -
        Real.binEntropy u₁) / Real.log 2 := by
  let xL := min h z
  let xR := max h z
  let u₁ := sbesNormOne g gBar F xL xR
  have hu₀ : sbesNormZero g gBar F xL xR = 1 - u₁ := by
    linarith [sbesNormOne_add_sbesNormZero g gBar F xL xR]
  rw [sbesSurrogateObj_def]
  dsimp only
  change (g * Real.logb 2 g + (1 - g) * Real.logb 2 (1 - g)) * (F xR - F xL - 1) -
      (gBar * Real.logb 2 gBar + (1 - gBar) * Real.logb 2 (1 - gBar)) * (F xR - F xL) +
      (u₁ * Real.logb 2 u₁ + sbesNormZero g gBar F xL xR *
        Real.logb 2 (sbesNormZero g gBar F xL xR)) =
    ((1 - (F xR - F xL)) * Real.binEntropy g + (F xR - F xL) * Real.binEntropy gBar -
      Real.binEntropy u₁) / Real.log 2
  rw [hu₀, add_mul_logb_one_sub_eq_neg_binEntropy_div g,
    add_mul_logb_one_sub_eq_neg_binEntropy_div gBar,
    add_mul_logb_one_sub_eq_neg_binEntropy_div u₁]
  ring

/-- Nonpositivity of the SBES surrogate objective: for `g, gBar ∈ [0, 1]` and
`0 ≤ F(min h z) ≤ F(max h z) ≤ 1`, the expected one-step differential entropy change satisfies
`sbesSurrogateObj g gBar F h z ≤ 0`. -/
theorem sbesSurrogateObj_nonpos {g gBar : ℝ} {F : ℝ → ℝ} {h z : ℝ}
    (hg : g ∈ Set.Icc 0 1) (hgBar : gBar ∈ Set.Icc 0 1)
    (hFL : 0 ≤ F (min h z)) (hFLR : F (min h z) ≤ F (max h z)) (hFR : F (max h z) ≤ 1) :
    sbesSurrogateObj g gBar F h z ≤ 0 := by
  let xL := min h z
  let xR := max h z
  let a := F xL
  let b := F xR - F xL
  let c := 1 - F xR
  have ha : 0 ≤ a := hFL
  have hb : 0 ≤ b := sub_nonneg.mpr hFLR
  have hc : 0 ≤ c := sub_nonneg.mpr hFR
  have hg1 : 1 - g ∈ Set.Icc 0 1 := ⟨sub_nonneg.mpr hg.2, by linarith [hg.1]⟩
  have hgb1 : 1 - gBar ∈ Set.Icc 0 1 := ⟨sub_nonneg.mpr hgBar.2, by linarith [hgBar.1]⟩
  have hconc := Real.strictConcave_binEntropy.concaveOn
  rw [sbesSurrogateObj_eq_binEntropy_div]
  dsimp only
  refine div_nonpos_of_nonpos_of_nonneg ?_ (Real.log_pos one_lt_two).le
  rcases (add_nonneg ha hc).eq_or_lt with hzero | hs_pos
  · have ha0 : a = 0 := by linarith
    have hc0 : c = 0 := by linarith
    have hb1 : b = 1 := by dsimp only [a, b, c] at ha0 hc0 ⊢; linarith
    have hu : sbesNormOne g gBar F xL xR = 1 - gBar := by
      rw [sbesNormOne_def]
      change (1 - g) * a + (1 - gBar) * b + g * c = 1 - gBar
      rw [ha0, hc0, hb1]
      ring
    change (1 - b) * Real.binEntropy g + b * Real.binEntropy gBar -
      Real.binEntropy (sbesNormOne g gBar F xL xR) ≤ 0
    rw [hb1, hu, Real.binEntropy_one_sub]
    ring_nf
    exact le_rfl
  · let s := a + c
    have hs_nn : 0 ≤ s := hs_pos.le
    have hsb : s + b = 1 := by dsimp only [s, a, b, c]; ring
    have hw_sum : a / s + c / s = 1 := by rw [← add_div, div_self hs_pos.ne']
    let y := a / s * (1 - g) + c / s * g
    have hy_mem : y ∈ Set.Icc 0 1 :=
      (convex_Icc 0 1) hg1 hg (div_nonneg ha hs_nn) (div_nonneg hc hs_nn) hw_sum
    have hstep1 := hconc.2 hg1 hg (div_nonneg ha hs_nn) (div_nonneg hc hs_nn) hw_sum
    rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, Real.binEntropy_one_sub] at hstep1
    have hstep1' : s * Real.binEntropy g ≤ s * Real.binEntropy y := by
      have hm := mul_le_mul_of_nonneg_left hstep1 hs_nn
      have hlhs : s * (a / s * Real.binEntropy g + c / s * Real.binEntropy g) =
          s * Real.binEntropy g := by
        calc s * (a / s * Real.binEntropy g + c / s * Real.binEntropy g)
            = s * ((a / s + c / s) * Real.binEntropy g) := by ring
          _ = s * Real.binEntropy g := by rw [hw_sum, one_mul]
      rwa [hlhs] at hm
    have hstep2 := hconc.2 hy_mem hgb1 hs_nn hb hsb
    rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, Real.binEntropy_one_sub] at hstep2
    have hu_eq : s * y + b * (1 - gBar) = sbesNormOne g gBar F xL xR := by
      have hs_ne : s ≠ 0 := hs_pos.ne'
      rw [sbesNormOne_def]
      calc s * y + b * (1 - gBar)
          = s / s * ((1 - g) * a + g * c) + b * (1 - gBar) := by dsimp only [y]; ring
        _ = 1 * ((1 - g) * a + g * c) + b * (1 - gBar) := by rw [div_self hs_ne]
        _ = (1 - g) * F xL + (1 - gBar) * (F xR - F xL) + g * (1 - F xR) := by
            dsimp only [a, b, c]; ring
    rw [hu_eq] at hstep2
    change (1 - b) * Real.binEntropy g + b * Real.binEntropy gBar -
      Real.binEntropy (sbesNormOne g gBar F xL xR) ≤ 0
    have h1b : 1 - b = s := by linarith
    linarith

/-- Strict negativity of `sbesSurrogateObj` whenever `g, gBar ∈ [0, 1]`, `g ≠ 1 / 2`, and the prior
CDF places strictly positive mass on both outer intervals (`0 < F(min h z)` and
`F(max h z) < 1`). -/
theorem sbesSurrogateObj_neg {g gBar : ℝ} {F : ℝ → ℝ} {h z : ℝ}
    (hg : g ∈ Set.Icc 0 1) (hgBar : gBar ∈ Set.Icc 0 1) (hg_ne : g ≠ 1 / 2)
    (hFL : 0 < F (min h z)) (hFLR : F (min h z) ≤ F (max h z)) (hFR : F (max h z) < 1) :
    sbesSurrogateObj g gBar F h z < 0 := by
  let xL := min h z
  let xR := max h z
  let a := F xL
  let b := F xR - F xL
  let c := 1 - F xR
  have hb : 0 ≤ b := sub_nonneg.mpr hFLR
  have hc : 0 < c := sub_pos.mpr hFR
  let s := a + c
  have hs_pos : 0 < s := add_pos hFL hc
  have hsb : s + b = 1 := by dsimp only [s, a, b, c]; ring
  have hw_sum : a / s + c / s = 1 := by rw [← add_div, div_self hs_pos.ne']
  have hg1 : 1 - g ∈ Set.Icc 0 1 := ⟨sub_nonneg.mpr hg.2, by linarith [hg.1]⟩
  have hgb1 : 1 - gBar ∈ Set.Icc 0 1 := ⟨sub_nonneg.mpr hgBar.2, by linarith [hgBar.1]⟩
  have hne1g : 1 - g ≠ g := fun heq ↦ hg_ne (by linarith)
  let y := a / s * (1 - g) + c / s * g
  have hy_mem : y ∈ Set.Icc 0 1 :=
    (convex_Icc 0 1) hg1 hg (div_pos hFL hs_pos).le (div_pos hc hs_pos).le hw_sum
  have hstep1 := Real.strictConcave_binEntropy.2 hg1 hg hne1g
    (div_pos hFL hs_pos) (div_pos hc hs_pos) hw_sum
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, Real.binEntropy_one_sub] at hstep1
  have hstep1' : s * Real.binEntropy g < s * Real.binEntropy y := by
    have hm := mul_lt_mul_of_pos_left hstep1 hs_pos
    have hlhs : s * (a / s * Real.binEntropy g + c / s * Real.binEntropy g) =
        s * Real.binEntropy g := by
      calc s * (a / s * Real.binEntropy g + c / s * Real.binEntropy g)
          = s * ((a / s + c / s) * Real.binEntropy g) := by ring
        _ = s * Real.binEntropy g := by rw [hw_sum, one_mul]
    rwa [hlhs] at hm
  have hstep2 := Real.strictConcave_binEntropy.concaveOn.2 hy_mem hgb1 hs_pos.le hb hsb
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, Real.binEntropy_one_sub] at hstep2
  have hu_eq : s * y + b * (1 - gBar) = sbesNormOne g gBar F xL xR := by
    have hs_ne : s ≠ 0 := hs_pos.ne'
    rw [sbesNormOne_def]
    calc s * y + b * (1 - gBar)
        = s / s * ((1 - g) * a + g * c) + b * (1 - gBar) := by dsimp only [y]; ring
      _ = 1 * ((1 - g) * a + g * c) + b * (1 - gBar) := by rw [div_self hs_ne]
      _ = (1 - g) * F xL + (1 - gBar) * (F xR - F xL) + g * (1 - F xR) := by
          dsimp only [a, b, c]; ring
  rw [hu_eq] at hstep2
  rw [sbesSurrogateObj_eq_binEntropy_div]
  dsimp only
  refine div_neg_of_neg_of_pos ?_ (Real.log_pos one_lt_two)
  change (1 - b) * Real.binEntropy g + b * Real.binEntropy gBar -
    Real.binEntropy (sbesNormOne g gBar F xL xR) < 0
  have h1b : 1 - b = s := by linarith
  linarith

end Papers.arxiv_2302_11386
