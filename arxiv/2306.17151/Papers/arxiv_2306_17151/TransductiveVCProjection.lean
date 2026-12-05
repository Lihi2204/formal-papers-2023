module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaouad Mourtada, Tomas Vaškevičius, Nikita
   Zhivotovskiy, "Local Risk Bounds for Statistical Aggregation", arXiv:2306.17151v1,
   https://arxiv.org/abs/2306.17151. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_17151.StarNumber
public import Papers.arxiv_2306_17151.Transductive

import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Probability.Independence.Integration

/-!
# Transductive VC Projection Priors and Binary-Vector $Q$-Aggregation Equivalence

This module develops the sample-projection prior, sample-vector predictor, equivariant binary
projection set `projBin ℱ X₂ₙ ⊆ Fin (2 * n) → Bool`, and exact $Q$-aggregation equivalence
between `uniformSampleProjectionPrior ℱ X₂ₙ` on `Fin (2 * n) → ℝ` and `projBoolPrior ℱ X₂ₙ` on
`Fin (2 * n) → Bool` for Proposition 4 of *"Local Risk
Bounds for Statistical Aggregation"* (`arXiv:2306.17151v1`) without any countability restriction on
$\mathcal{F}$:

1. **Sample projection prior and sample-vector predictor**: `splitCovariates`,
   `coordSwapEquiv`, `sampleVecPredictor`, and `uniformSampleProjectionPrior`.
2. **Equivariant binary projection space and $Q$-aggregation equivalence**: `boolVecToReal`,
   `realVecToBool`, `swapVec`, `projBin`, `projPredictor`, `projBoolPrior`,
   `measurableSet_sampleProjection_of_countable`, `projBoolPrior_coordSwap`, and
   `empiricalRisk_qAggEstimator_sampleProjection_eq_projBoolPrior` via
   `InformationTheory.klDiv_map_le` and strict uniqueness of `qAggPosterior`.

## Main declarations

- `Papers.arxiv_2306_17151.splitCovariates`,
  `Papers.arxiv_2306_17151.coordSwapEquiv`,
  `Papers.arxiv_2306_17151.sampleVecPredictor`,
  `Papers.arxiv_2306_17151.uniformSampleProjectionPrior`.
- `Papers.arxiv_2306_17151.boolVecToReal`,
  `Papers.arxiv_2306_17151.realVecToBool`,
  `Papers.arxiv_2306_17151.swapVec`,
  `Papers.arxiv_2306_17151.projBin`,
  `Papers.arxiv_2306_17151.projPredictor`,
  `Papers.arxiv_2306_17151.projBoolPrior`,
  `Papers.arxiv_2306_17151.measurableSet_sampleProjection_of_countable`,
  `Papers.arxiv_2306_17151.projBoolPrior_coordSwap`,
  `Papers.arxiv_2306_17151.empiricalRisk_qAggEstimator_sampleProjection_eq_projBoolPrior`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2306.17151v1`):
- Section 3.4 (`\label{sec:transductive}`, lines 1050–1067) and Appendix A.7 (lines 2902–2952).

## Formalization Notes

None for the projection-prior equivalence and binary-vector construction in this module.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2306_17151

/-! ### 1. Split Covariates, Sample-Vector Predictors, and Uniform Projection Prior -/

section ProjectionPrior

variable {𝒳 : Type*}

/-- Combine the covariates from a split $2n$-sample $p = (S_1, S_2)$ into a single vector
$X_{2n} : \mathrm{Fin}(2n) \to \mathcal{X}$. -/
def splitCovariates {n : ℕ} (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) : Fin (2 * n) → 𝒳 :=
  fun j ↦ if h : j.1 < n then (p.1 ⟨j.1, h⟩).1 else (p.2 ⟨j.1 - n, by omega⟩).1

/-- Defining formula for `splitCovariates`. -/
theorem splitCovariates_def {n : ℕ} (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) :
    splitCovariates p =
      fun j ↦ if h : j.1 < n then (p.1 ⟨j.1, h⟩).1 else (p.2 ⟨j.1 - n, by omega⟩).1 := by rfl

@[simp, grind =]
theorem splitCovariates_castAdd {n : ℕ} (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) (i : Fin n) :
    splitCovariates p ⟨i.1, by omega⟩ = (p.1 i).1 := by
  simp [splitCovariates, i.isLt]

@[simp, grind =]
theorem splitCovariates_natAdd {n : ℕ} (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) (i : Fin n) :
    splitCovariates p ⟨n + i.1, by omega⟩ = (p.2 i).1 := by
  have hnot : ¬ n + i.1 < n := by omega
  simp [splitCovariates, hnot]

/-- Coordinatewise sample swap on $p$ induces an equivalence on `Fin (2 * n)` permuting
`splitCovariates`. -/
def coordSwapEquiv {n : ℕ} (ε : Fin n → Bool) : Fin (2 * n) ≃ Fin (2 * n) where
  toFun j :=
    if hj : j.1 < n then
      if ε ⟨j.1, hj⟩ then j else ⟨n + j.1, by omega⟩
    else
      if ε ⟨j.1 - n, by omega⟩ then j else ⟨j.1 - n, by omega⟩
  invFun j :=
    if hj : j.1 < n then
      if ε ⟨j.1, hj⟩ then j else ⟨n + j.1, by omega⟩
    else
      if ε ⟨j.1 - n, by omega⟩ then j else ⟨j.1 - n, by omega⟩
  left_inv j := by
    by_cases hj : j.1 < n
    · cases hc : ε ⟨j.1, hj⟩
      · have hnot : ¬ n + j.1 < n := by omega
        have hsub : n + j.1 - n = j.1 := by omega
        simp [hj, hc, hnot, hsub]
      · simp [hj, hc]
    · have hlt : j.1 - n < n := by omega
      cases hc : ε ⟨j.1 - n, hlt⟩
      · have hsub : n + (j.1 - n) = j.1 := by omega
        simp [hj, hlt, hc, hsub]
      · simp [hj, hc]
  right_inv j := by
    by_cases hj : j.1 < n
    · cases hc : ε ⟨j.1, hj⟩
      · have hnot : ¬ n + j.1 < n := by omega
        have hsub : n + j.1 - n = j.1 := by omega
        simp [hj, hc, hnot, hsub]
      · simp [hj, hc]
    · have hlt : j.1 - n < n := by omega
      cases hc : ε ⟨j.1 - n, hlt⟩
      · have hsub : n + (j.1 - n) = j.1 := by omega
        simp [hj, hlt, hc, hsub]
      · simp [hj, hc]

@[simp, grind =]
theorem splitCovariates_coordSwap {n : ℕ} (ε : Fin n → Bool)
    (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) (j : Fin (2 * n)) :
    splitCovariates (coordSwap ε p) j = splitCovariates p (coordSwapEquiv ε j) := by
  by_cases hj : j.1 < n
  · cases hc : ε ⟨j.1, hj⟩
    · have hnot : ¬ n + j.1 < n := by omega
      have hsub : n + j.1 - n = j.1 := by omega
      simp [splitCovariates, coordSwapEquiv, hj, hc, coordSwap_def, hnot, hsub]
    · simp [splitCovariates, coordSwapEquiv, hj, hc, coordSwap_def]
  · have hlt : j.1 - n < n := by omega
    cases hc : ε ⟨j.1 - n, hlt⟩
    · simp [splitCovariates, coordSwapEquiv, hj, hc, coordSwap_def, hlt]
    · simp [splitCovariates, coordSwapEquiv, hj, hc, coordSwap_def]

/-- Predictor $\mathcal{X} \to \mathbb{R}$ associated with a projection vector
$v \in \mathbb{R}^{2n}$ along covariates $X_{2n}$: returns $v_j$ at $x = X_{2n}(j)$ and $0$ off
the sample. -/
noncomputable def sampleVecPredictor {n : ℕ} (X₂ₙ : Fin (2 * n) → 𝒳) (v : Fin (2 * n) → ℝ)
    (x : 𝒳) : ℝ :=
  let _ := Classical.propDecidable
  if h : ∃ j : Fin (2 * n), X₂ₙ j = x then v h.choose else 0

/-- Defining formula for `sampleVecPredictor`. -/
theorem sampleVecPredictor_def {n : ℕ} (X₂ₙ : Fin (2 * n) → 𝒳) (v : Fin (2 * n) → ℝ) (x : 𝒳) :
    sampleVecPredictor X₂ₙ v x =
      (let _ := Classical.propDecidable
       if h : ∃ j : Fin (2 * n), X₂ₙ j = x then v h.choose else 0) := by rfl

/-- On any vector $v \in \mathcal{F}|_{X_{2n}}$, `sampleVecPredictor X₂ₙ v` reproduces $v$
coordinatewise along $X_{2n}$. -/
theorem sampleVecPredictor_eval_eq {n : ℕ} {ℱ : Set (𝒳 → ℝ)} {X₂ₙ : Fin (2 * n) → 𝒳}
    {v : Fin (2 * n) → ℝ} (hv : v ∈ sampleProjection ℱ X₂ₙ) (j : Fin (2 * n)) :
    sampleVecPredictor X₂ₙ v (X₂ₙ j) = v j := by
  obtain ⟨f, _, hf_eq⟩ := exists_mem_of_mem_sampleProjection hv
  rw [sampleVecPredictor_def]
  dsimp only
  have hex : ∃ k : Fin (2 * n), X₂ₙ k = X₂ₙ j := ⟨j, rfl⟩
  rw [dite_eq_left hex]
  rw [← hf_eq hex.choose, hex.choose_spec, hf_eq j]

/-- For fixed $X_{2n}$ and $x$, evaluation $v \mapsto \mathrm{sampleVecPredictor}\;X_{2n}\;v\;x$
is measurable on $\mathbb{R}^{2n}$. -/
theorem measurable_sampleVecPredictor_eval {n : ℕ} (X₂ₙ : Fin (2 * n) → 𝒳) (x : 𝒳) :
    Measurable (fun v : Fin (2 * n) → ℝ ↦ sampleVecPredictor X₂ₙ v x) := by
  classical
  simp only [sampleVecPredictor_def]
  split_ifs with h
  · exact measurable_pi_apply h.choose
  · exact measurable_const

/-- Uniform probability distribution $\pi_{S_{2n}}$ on the sample projection class
$\mathcal{F}|_{X_{2n}} \subseteq \mathbb{R}^{2n}$. -/
noncomputable def uniformSampleProjectionPrior {n : ℕ} (ℱ : Set (𝒳 → ℝ))
    (X₂ₙ : Fin (2 * n) → 𝒳) : Measure (Fin (2 * n) → ℝ) :=
  ((sampleProjection ℱ X₂ₙ).card : ℝ≥0∞)⁻¹ •
    ∑ v ∈ sampleProjection ℱ X₂ₙ, Measure.dirac v

/-- Defining formula for `uniformSampleProjectionPrior`. -/
theorem uniformSampleProjectionPrior_def {n : ℕ} (ℱ : Set (𝒳 → ℝ)) (X₂ₙ : Fin (2 * n) → 𝒳) :
    uniformSampleProjectionPrior ℱ X₂ₙ =
      ((sampleProjection ℱ X₂ₙ).card : ℝ≥0∞)⁻¹ •
        ∑ v ∈ sampleProjection ℱ X₂ₙ, Measure.dirac v := by rfl

private lemma measure_finsetSum_apply {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (ν : ι → Measure α) (A : Set α) : (∑ i ∈ s, ν i) A = ∑ i ∈ s, ν i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

private lemma lintegral_finsetSum_measure {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (ν : ι → Measure α) (g : α → ℝ≥0∞) :
    ∫⁻ x, g x ∂(∑ i ∈ s, ν i) = ∑ i ∈ s, ∫⁻ x, g x ∂(ν i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, lintegral_add_measure, ih]

private lemma integrable_finsetSum_measure {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (ν : ι → Measure α) {g : α → ℝ} (hg : ∀ i ∈ s, Integrable g (ν i)) :
    Integrable g (∑ i ∈ s, ν i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add_measure
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma integral_finsetSum_measure {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (ν : ι → Measure α) {g : α → ℝ} (hg : ∀ i ∈ s, Integrable g (ν i)) :
    ∫ x, g x ∂(∑ i ∈ s, ν i) = ∑ i ∈ s, ∫ x, g x ∂(ν i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_int : Integrable g (ν a) := hg a (Finset.mem_insert_self a s)
    have hs_int : Integrable g (∑ i ∈ s, ν i) :=
      integrable_finsetSum_measure s ν fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, integral_add_measure ha_int hs_int,
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

private lemma map_finsetSum_measure {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (s : Finset ι) (ν : ι → Measure α) {f : α → β} (hf : Measurable f) :
    (∑ i ∈ s, ν i).map f = ∑ i ∈ s, (ν i).map f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Measure.map_add _ _ hf, ih]

/-- `uniformSampleProjectionPrior ℱ X₂ₙ` is a probability measure whenever $\mathcal{F}$ is a
nonempty binary class. -/
theorem isProbabilityMeasure_uniformSampleProjectionPrior {n : ℕ} {ℱ : Set (𝒳 → ℝ)}
    (hℱ : IsBinaryClass ℱ) (hℱ_ne : ℱ.Nonempty) (X₂ₙ : Fin (2 * n) → 𝒳) :
    IsProbabilityMeasure (uniformSampleProjectionPrior ℱ X₂ₙ) := ⟨by
  have hne : (sampleProjection ℱ X₂ₙ).Nonempty :=
    (sampleProjection_nonempty_iff hℱ).mpr hℱ_ne
  have hpos : (sampleProjection ℱ X₂ₙ).card ≠ 0 := hne.card_pos.ne'
  rw [uniformSampleProjectionPrior_def, smul_apply, measure_finsetSum_apply]
  simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    Finset.sum_const, nsmul_eq_mul, mul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hpos)
    (ENNReal.natCast_ne_top (sampleProjection ℱ X₂ₙ).card)⟩

end ProjectionPrior

/-! ### 2. Equivariant Binary-Vector Projections and $Q$-Aggregation Equivalence -/

section BoolProjection

variable {𝒳 : Type*}

/-- Embed a Boolean vector `Fin (2 * n) → Bool` into `Fin (2 * n) → ℝ` via `0` and `1`. -/
def boolVecToReal {n : ℕ} (v : Fin (2 * n) → Bool) : Fin (2 * n) → ℝ :=
  fun j ↦ if v j then 1 else 0

/-- Defining formula for `boolVecToReal`. -/
theorem boolVecToReal_def {n : ℕ} (v : Fin (2 * n) → Bool) :
    boolVecToReal v = fun j ↦ if v j then 1 else 0 := by rfl

@[simp, grind =]
theorem boolVecToReal_apply {n : ℕ} (v : Fin (2 * n) → Bool) (j : Fin (2 * n)) :
    boolVecToReal v j = if v j then 1 else 0 := by rfl

/-- `boolVecToReal` is injective. -/
theorem boolVecToReal_injective {n : ℕ} :
    Function.Injective (boolVecToReal (n := n)) := by
  intro u v h
  ext j
  have hj := congrFun h j
  cases hu : u j <;> cases hv : v j <;> simp_all [boolVecToReal]

/-- Recover a Boolean vector `Fin (2 * n) → Bool` from a `{0, 1}`-valued real vector. -/
noncomputable def realVecToBool {n : ℕ} (w : Fin (2 * n) → ℝ) : Fin (2 * n) → Bool :=
  let _ := Classical.propDecidable
  fun j ↦ decide (w j = 1)

/-- `realVecToBool` is left inverse to `boolVecToReal`. -/
@[simp]
theorem realVecToBool_boolVecToReal {n : ℕ} (v : Fin (2 * n) → Bool) :
    realVecToBool (boolVecToReal v) = v := by
  classical
  ext j
  cases hv : v j <;> simp [realVecToBool, boolVecToReal, hv]

/-- `boolVecToReal (realVecToBool w) = w` whenever `w` is `{0, 1}`-valued. -/
theorem boolVecToReal_realVecToBool_eq {n : ℕ} {w : Fin (2 * n) → ℝ}
    (hw : ∀ j, w j = 0 ∨ w j = 1) :
    boolVecToReal (realVecToBool w) = w := by
  classical
  ext j
  rcases hw j with h | h <;> simp [realVecToBool, boolVecToReal, h]

/-- Coordinatewise sample swap equivalence on Boolean projection vectors `Fin (2 * n) → Bool`. -/
def swapVec {n : ℕ} (ε : Fin n → Bool) :
    (Fin (2 * n) → Bool) ≃ (Fin (2 * n) → Bool) where
  toFun v j := v (coordSwapEquiv ε j)
  invFun v j := v (coordSwapEquiv ε j)
  left_inv v := by
    ext j
    have hinv : coordSwapEquiv ε (coordSwapEquiv ε j) = j :=
      (coordSwapEquiv ε).right_inv j
    dsimp only
    rw [hinv]
  right_inv v := by
    ext j
    have hinv : coordSwapEquiv ε (coordSwapEquiv ε j) = j :=
      (coordSwapEquiv ε).right_inv j
    dsimp only
    rw [hinv]

/-- Defining evaluation formula for `swapVec`. -/
@[simp, grind =]
theorem swapVec_apply {n : ℕ} (ε : Fin n → Bool) (v : Fin (2 * n) → Bool)
    (j : Fin (2 * n)) :
    swapVec ε v j = v (coordSwapEquiv ε j) := by rfl

/-- `swapVec ε` is an involution. -/
@[simp]
theorem swapVec_involutive {n : ℕ} (ε : Fin n → Bool) (v : Fin (2 * n) → Bool) :
    swapVec ε (swapVec ε v) = v :=
  (swapVec ε).left_inv v

/-- `swapVec ε` is measurable under the canonical product σ-algebra on `Fin (2 * n) → Bool`. -/
theorem measurable_swapVec {n : ℕ} (ε : Fin n → Bool) : Measurable (swapVec ε) :=
  measurable_of_countable _

/-- `boolVecToReal` intertwines `swapVec ε` with precomposition by `coordSwapEquiv ε`. -/
theorem boolVecToReal_swapVec_apply {n : ℕ} (ε : Fin n → Bool) (v : Fin (2 * n) → Bool)
    (j : Fin (2 * n)) :
    boolVecToReal (swapVec ε v) j = boolVecToReal v (coordSwapEquiv ε j) := by rfl

/-- Binary-vector finite projection class inside `Fin (2 * n) → Bool` representing
$\mathcal{F}|_{X_{2n}}$ without needing countability of $\mathcal{F}$. -/
noncomputable def projBin {n : ℕ} (ℱ : Set (𝒳 → ℝ)) (X₂ₙ : Fin (2 * n) → 𝒳) :
    Finset (Fin (2 * n) → Bool) :=
  let _ := Classical.propDecidable
  Finset.univ.filter fun v ↦ boolVecToReal v ∈ sampleProjection ℱ X₂ₙ

/-- Membership characterization for `projBin`. -/
theorem mem_projBin_iff {n : ℕ} {ℱ : Set (𝒳 → ℝ)} {X₂ₙ : Fin (2 * n) → 𝒳}
    {v : Fin (2 * n) → Bool} :
    v ∈ projBin ℱ X₂ₙ ↔ boolVecToReal v ∈ sampleProjection ℱ X₂ₙ := by
  classical
  dsimp only [projBin]
  simp

/-- `projBin` is nonempty whenever $\mathcal{F}$ is a nonempty binary class. -/
theorem projBin_nonempty {n : ℕ} {ℱ : Set (𝒳 → ℝ)} (hℱ : IsBinaryClass ℱ)
    (hℱ_ne : ℱ.Nonempty) (X₂ₙ : Fin (2 * n) → 𝒳) :
    (projBin ℱ X₂ₙ).Nonempty := by
  obtain ⟨f, hf⟩ := hℱ_ne
  refine ⟨realVecToBool (fun j ↦ f (X₂ₙ j)), mem_projBin_iff.mpr ?_⟩
  rw [boolVecToReal_realVecToBool_eq (fun j ↦ hℱ f hf (X₂ₙ j))]
  exact eval_mem_sampleProjection hℱ hf X₂ₙ

/-- Every `f ∈ ℱ` matches `boolVecToReal v` along `X₂ₙ` for some `v ∈ projBin ℱ X₂ₙ`. -/
theorem exists_mem_projBin_eq {n : ℕ} {ℱ : Set (𝒳 → ℝ)} (hℱ : IsBinaryClass ℱ)
    (X₂ₙ : Fin (2 * n) → 𝒳) {f : 𝒳 → ℝ} (hf : f ∈ ℱ) :
    ∃ v ∈ projBin ℱ X₂ₙ, ∀ j : Fin (2 * n), boolVecToReal v j = f (X₂ₙ j) := by
  let v := realVecToBool (fun j ↦ f (X₂ₙ j))
  have hv_eq : boolVecToReal v = fun j ↦ f (X₂ₙ j) :=
    boolVecToReal_realVecToBool_eq fun j ↦ hℱ f hf (X₂ₙ j)
  refine ⟨v, mem_projBin_iff.mpr ?_, fun j ↦ congrFun hv_eq j⟩
  rw [hv_eq]
  exact eval_mem_sampleProjection hℱ hf X₂ₙ

/-- Image of `projBin ℱ X₂ₙ` under `boolVecToReal` equals `sampleProjection ℱ X₂ₙ`. -/
theorem image_projBin_eq_sampleProjection {n : ℕ} {ℱ : Set (𝒳 → ℝ)} (hℱ : IsBinaryClass ℱ)
    (X₂ₙ : Fin (2 * n) → 𝒳) :
    (projBin ℱ X₂ₙ).image boolVecToReal = sampleProjection ℱ X₂ₙ := by
  ext w
  simp only [Finset.mem_image, mem_projBin_iff]
  constructor
  · rintro ⟨v, hv, rfl⟩; exact hv
  · intro hw
    obtain ⟨f, hf, hf_eq⟩ := exists_mem_of_mem_sampleProjection hw
    have hw01 : ∀ j, w j = 0 ∨ w j = 1 := fun j ↦ by
      rw [← hf_eq j]; exact hℱ f hf (X₂ₙ j)
    refine ⟨realVecToBool w, ?_, boolVecToReal_realVecToBool_eq hw01⟩
    rw [boolVecToReal_realVecToBool_eq hw01]
    exact hw

/-- Cardinality of `projBin ℱ X₂ₙ` equals `(sampleProjection ℱ X₂ₙ).card`. -/
theorem card_projBin {n : ℕ} {ℱ : Set (𝒳 → ℝ)} (hℱ : IsBinaryClass ℱ)
    (X₂ₙ : Fin (2 * n) → 𝒳) :
    (projBin ℱ X₂ₙ).card = (sampleProjection ℱ X₂ₙ).card := by
  rw [← image_projBin_eq_sampleProjection hℱ X₂ₙ]
  exact (Finset.card_image_of_injective _ boolVecToReal_injective).symm

private lemma coordSwapEquiv_self {n : ℕ} (ε : Fin n → Bool) (j : Fin (2 * n)) :
    coordSwapEquiv ε (coordSwapEquiv ε j) = j :=
  (coordSwapEquiv ε).right_inv j

/-- Equivariance of `projBin` under coordinate swaps `coordSwap`. -/
theorem mem_projBin_coordSwap {n : ℕ} {ℱ : Set (𝒳 → ℝ)} (hℱ : IsBinaryClass ℱ)
    (ε : Fin n → Bool) (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) (v : Fin (2 * n) → Bool) :
    v ∈ projBin ℱ (splitCovariates (coordSwap ε p)) ↔
      swapVec ε v ∈ projBin ℱ (splitCovariates p) := by
  simp only [mem_projBin_iff, mem_sampleProjection_iff hℱ]
  constructor
  · rintro ⟨f, hf, hfeq⟩
    refine ⟨f, hf, funext fun k ↦ ?_⟩
    have h1 := congrFun hfeq (coordSwapEquiv ε k)
    rw [splitCovariates_coordSwap, coordSwapEquiv_self] at h1
    exact h1
  · rintro ⟨f, hf, hfeq⟩
    refine ⟨f, hf, funext fun j ↦ ?_⟩
    have h1 := congrFun hfeq (coordSwapEquiv ε j)
    rw [boolVecToReal_swapVec_apply, coordSwapEquiv_self] at h1
    rw [splitCovariates_coordSwap]
    exact h1

/-- Any countable class of measurable binary functions satisfies finite-projection measurability. -/
theorem measurableSet_sampleProjection_of_countable [MeasurableSpace 𝒳] {n : ℕ}
    {ℱ : Set (𝒳 → ℝ)} (hℱ : IsBinaryClass ℱ) (hcnt : ℱ.Countable)
    (hf_meas : ∀ f ∈ ℱ, Measurable f) (v : Fin (2 * n) → Bool) :
    MeasurableSet {X₂ₙ : Fin (2 * n) → 𝒳 | boolVecToReal v ∈ sampleProjection ℱ X₂ₙ} := by
  have : Countable ↥ℱ := hcnt.to_subtype
  have h_eq : {X₂ₙ : Fin (2 * n) → 𝒳 | boolVecToReal v ∈ sampleProjection ℱ X₂ₙ} =
      ⋃ θ : ↥ℱ, ⋂ j : Fin (2 * n),
        {X₂ₙ : Fin (2 * n) → 𝒳 | θ.1 (X₂ₙ j) = boolVecToReal v j} := by
    ext X₂ₙ
    simp only [Set.mem_ofPred, mem_sampleProjection_iff hℱ, Set.mem_iUnion, Set.mem_iInter,
      Subtype.exists]
    constructor
    · rintro ⟨f, hf, hfeq⟩
      exact ⟨f, hf, fun j ↦ congrFun hfeq j⟩
    · rintro ⟨f, hf, hfeq⟩
      exact ⟨f, hf, funext hfeq⟩
  rw [h_eq]
  exact MeasurableSet.iUnion fun θ ↦ MeasurableSet.iInter fun j ↦
    (measurableSet_singleton (boolVecToReal v j)).preimage
      ((hf_meas θ.1 θ.2).comp (measurable_pi_apply j))

/-- Measurability of `splitCovariates` from `(Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)` to
`Fin (2 * n) → 𝒳`. -/
theorem measurable_splitCovariates [MeasurableSpace 𝒳] {n : ℕ} :
    Measurable (splitCovariates (𝒳 := 𝒳) (n := n)) := by
  rw [measurable_pi_iff]
  intro j
  by_cases hj : j.1 < n
  · have h_eq : (fun p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ) ↦ splitCovariates p j) =
        fun p ↦ (p.1 ⟨j.1, hj⟩).1 := funext fun p ↦ by simp [splitCovariates, hj]
    rw [h_eq]
    exact measurable_fst.comp ((measurable_pi_apply (⟨j.1, hj⟩ : Fin n)).comp measurable_fst)
  · have h_eq : (fun p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ) ↦ splitCovariates p j) =
        fun p ↦ (p.2 ⟨j.1 - n, by omega⟩).1 := funext fun p ↦ by simp [splitCovariates, hj]
    rw [h_eq]
    exact measurable_fst.comp
      ((measurable_pi_apply (⟨j.1 - n, by omega⟩ : Fin n)).comp measurable_snd)

/-- Measurability of `{p | v ∈ projBin ℱ (splitCovariates p)}` from finite-projection
measurability of $\mathcal{F}$. -/
theorem measurableSet_mem_projBin [MeasurableSpace 𝒳] {n : ℕ} {ℱ : Set (𝒳 → ℝ)}
    (hf_proj_meas : ∀ v : Fin (2 * n) → Bool,
      MeasurableSet {X₂ₙ : Fin (2 * n) → 𝒳 | boolVecToReal v ∈ sampleProjection ℱ X₂ₙ})
    (v : Fin (2 * n) → Bool) :
    MeasurableSet {p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ) |
      v ∈ projBin ℱ (splitCovariates p)} := by
  have h_eq : {p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ) | v ∈ projBin ℱ (splitCovariates p)} =
      splitCovariates ⁻¹' {X₂ₙ : Fin (2 * n) → 𝒳 | boolVecToReal v ∈ sampleProjection ℱ X₂ₙ} := by
    ext p; simp [mem_projBin_iff]
  rw [h_eq]
  exact (hf_proj_meas v).preimage measurable_splitCovariates

/-- Binary-vector sample predictor `𝒳 → ℝ` associated with `v : Fin (2 * n) → Bool` along
`X₂ₙ : Fin (2 * n) → 𝒳`. -/
noncomputable def projPredictor {n : ℕ} (X₂ₙ : Fin (2 * n) → 𝒳) (v : Fin (2 * n) → Bool)
    (x : 𝒳) : ℝ :=
  sampleVecPredictor X₂ₙ (boolVecToReal v) x

/-- Defining formula for `projPredictor`. -/
theorem projPredictor_def {n : ℕ} (X₂ₙ : Fin (2 * n) → 𝒳) (v : Fin (2 * n) → Bool) (x : 𝒳) :
    projPredictor X₂ₙ v x = sampleVecPredictor X₂ₙ (boolVecToReal v) x := by rfl

/-- Universal `[-1, 1]` bound on `projPredictor`. -/
theorem abs_projPredictor_le_one {n : ℕ} (X₂ₙ : Fin (2 * n) → 𝒳) (v : Fin (2 * n) → Bool)
    (x : 𝒳) : |projPredictor X₂ₙ v x| ≤ 1 := by
  rw [projPredictor_def, sampleVecPredictor_def]
  dsimp only
  split_ifs with h
  · cases hval : v h.choose <;> simp [boolVecToReal, hval]
  · norm_num

/-- On any `v ∈ projBin ℱ X₂ₙ`, `projPredictor X₂ₙ v` reproduces `boolVecToReal v` along `X₂ₙ`. -/
theorem projPredictor_eval_eq {n : ℕ} {ℱ : Set (𝒳 → ℝ)} {X₂ₙ : Fin (2 * n) → 𝒳}
    {v : Fin (2 * n) → Bool} (hv : v ∈ projBin ℱ X₂ₙ) (j : Fin (2 * n)) :
    projPredictor X₂ₙ v (X₂ₙ j) = boolVecToReal v j :=
  sampleVecPredictor_eval_eq (mem_projBin_iff.mp hv) j

/-- First-half evaluation of `projPredictor (splitCovariates p) v` on
`v ∈ projBin ℱ (splitCovariates p)`. -/
theorem projPredictor_fst_apply {n : ℕ} {ℱ : Set (𝒳 → ℝ)}
    {p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)} {v : Fin (2 * n) → Bool}
    (hv : v ∈ projBin ℱ (splitCovariates p)) (i : Fin n) :
    projPredictor (splitCovariates p) v (p.1 i).1 = boolVecToReal v ⟨i.1, by omega⟩ := by
  have h1 := projPredictor_eval_eq hv ⟨i.1, by omega⟩
  rwa [splitCovariates_castAdd] at h1

/-- Second-half evaluation of `projPredictor (splitCovariates p) v` on
`v ∈ projBin ℱ (splitCovariates p)`. -/
theorem projPredictor_snd_apply {n : ℕ} {ℱ : Set (𝒳 → ℝ)}
    {p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)} {v : Fin (2 * n) → Bool}
    (hv : v ∈ projBin ℱ (splitCovariates p)) (i : Fin n) :
    projPredictor (splitCovariates p) v (p.2 i).1 = boolVecToReal v ⟨n + i.1, by omega⟩ := by
  have h1 := projPredictor_eval_eq hv ⟨n + i.1, by omega⟩
  rwa [splitCovariates_natAdd] at h1

/-- Exact function equality of `projPredictor` under simultaneous `(coordSwap ε, swapVec ε)` on
`projBin ℱ (splitCovariates p)`. -/
theorem projPredictor_coordSwap {n : ℕ} {ℱ : Set (𝒳 → ℝ)}
    (ε : Fin n → Bool) {p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)} {v : Fin (2 * n) → Bool}
    (hv : v ∈ projBin ℱ (splitCovariates p)) :
    projPredictor (splitCovariates (coordSwap ε p)) (swapVec ε v) =
      projPredictor (splitCovariates p) v := by
  classical
  obtain ⟨f, _, hfeq⟩ := exists_mem_of_mem_sampleProjection (mem_projBin_iff.mp hv)
  ext x
  rw [projPredictor_def, projPredictor_def, sampleVecPredictor_def, sampleVecPredictor_def]
  dsimp only
  have hex_iff : (∃ j : Fin (2 * n), splitCovariates (coordSwap ε p) j = x) ↔
      ∃ k : Fin (2 * n), splitCovariates p k = x := by
    constructor
    · rintro ⟨j, hj⟩
      rw [splitCovariates_coordSwap] at hj
      exact ⟨coordSwapEquiv ε j, hj⟩
    · rintro ⟨k, hk⟩
      refine ⟨coordSwapEquiv ε k, ?_⟩
      rw [splitCovariates_coordSwap, coordSwapEquiv_self]
      exact hk
  by_cases hx : ∃ k : Fin (2 * n), splitCovariates p k = x
  · have hx' : ∃ j : Fin (2 * n), splitCovariates (coordSwap ε p) j = x := hex_iff.mpr hx
    rw [dite_eq_left hx', dite_eq_left hx]
    have hj0 := hx'.choose_spec
    have hk0 := hx.choose_spec
    rw [splitCovariates_coordSwap] at hj0
    rw [boolVecToReal_swapVec_apply, ← hfeq (coordSwapEquiv ε hx'.choose),
      ← hfeq hx.choose, hj0, hk0]
  · have hx' : ¬ ∃ j : Fin (2 * n), splitCovariates (coordSwap ε p) j = x :=
      mt hex_iff.mp hx
    rw [dite_eq_right hx', dite_eq_right hx]

/-- Uniform probability prior on `projBin ℱ X₂ₙ ⊆ Fin (2 * n) → Bool`. -/
noncomputable def projBoolPrior {n : ℕ} (ℱ : Set (𝒳 → ℝ)) (X₂ₙ : Fin (2 * n) → 𝒳) :
    Measure (Fin (2 * n) → Bool) :=
  ((projBin ℱ X₂ₙ).card : ℝ≥0∞)⁻¹ • ∑ v ∈ projBin ℱ X₂ₙ, Measure.dirac v

/-- Defining formula for `projBoolPrior`. -/
theorem projBoolPrior_def {n : ℕ} (ℱ : Set (𝒳 → ℝ)) (X₂ₙ : Fin (2 * n) → 𝒳) :
    projBoolPrior ℱ X₂ₙ =
      ((projBin ℱ X₂ₙ).card : ℝ≥0∞)⁻¹ • ∑ v ∈ projBin ℱ X₂ₙ, Measure.dirac v := by rfl

/-- `projBoolPrior ℱ X₂ₙ` is a probability measure whenever $\mathcal{F}$ is a nonempty binary
class. -/
theorem isProbabilityMeasure_projBoolPrior {n : ℕ} {ℱ : Set (𝒳 → ℝ)} (hℱ : IsBinaryClass ℱ)
    (hℱ_ne : ℱ.Nonempty) (X₂ₙ : Fin (2 * n) → 𝒳) :
    IsProbabilityMeasure (projBoolPrior ℱ X₂ₙ) := by
  have hne : (projBin ℱ X₂ₙ).Nonempty := projBin_nonempty hℱ hℱ_ne X₂ₙ
  have hpos : (projBin ℱ X₂ₙ).card ≠ 0 := hne.card_pos.ne'
  refine ⟨?_⟩
  rw [projBoolPrior_def, smul_apply, measure_finsetSum_apply]
  simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    Finset.sum_const, nsmul_eq_mul, mul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hpos)
    (ENNReal.natCast_ne_top (projBin ℱ X₂ₙ).card)

/-- Almost everywhere under `projBoolPrior ℱ X₂ₙ`, vectors lie in `projBin ℱ X₂ₙ`. -/
theorem ae_mem_projBoolPrior {n : ℕ} (ℱ : Set (𝒳 → ℝ)) (X₂ₙ : Fin (2 * n) → 𝒳) :
    ∀ᵐ v ∂(projBoolPrior ℱ X₂ₙ), v ∈ projBin ℱ X₂ₙ := by
  classical
  rw [ae_iff, projBoolPrior_def, smul_apply, measure_finsetSum_apply]
  have hsum0 : (∑ v ∈ projBin ℱ X₂ₙ,
      (Measure.dirac v) (projBin ℱ X₂ₙ : Set (Fin (2 * n) → Bool))ᶜ) = 0 := by
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    rw [Measure.dirac_apply' _ (Finset.finite_toSet _).measurableSet.compl]
    simp [hv]
  change ((projBin ℱ X₂ₙ).card : ℝ≥0∞)⁻¹ •
      ∑ v ∈ projBin ℱ X₂ₙ, (Measure.dirac v) (projBin ℱ X₂ₙ : Set (Fin (2 * n) → Bool))ᶜ = 0
  rw [hsum0, smul_eq_mul, mul_zero]

/-- Equivariant transformation law of `projBoolPrior` under `coordSwap`:
`projBoolPrior ℱ (splitCovariates (coordSwap ε p)) =
  (projBoolPrior ℱ (splitCovariates p)).map (swapVec ε)`. -/
theorem projBoolPrior_coordSwap {n : ℕ} {ℱ : Set (𝒳 → ℝ)} (hℱ : IsBinaryClass ℱ)
    (ε : Fin n → Bool) (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) :
    projBoolPrior ℱ (splitCovariates (coordSwap ε p)) =
      (projBoolPrior ℱ (splitCovariates p)).map (swapVec ε) := by
  have hmeas : Measurable (swapVec ε) := measurable_swapVec ε
  have hcard : (projBin ℱ (splitCovariates (coordSwap ε p))).card =
      (projBin ℱ (splitCovariates p)).card := by
    refine Finset.card_bij (fun v _ ↦ swapVec ε v)
      (fun v hv ↦ (mem_projBin_coordSwap hℱ ε p v).mp hv)
      (fun _ _ _ _ h ↦ (swapVec ε).injective h)
      (fun u hu ↦ ⟨swapVec ε u, (mem_projBin_coordSwap hℱ ε p _).mpr
        (by simpa only [swapVec_involutive] using hu), swapVec_involutive ε u⟩)
  rw [projBoolPrior_def, projBoolPrior_def, hcard, Measure.map_smul,
    map_finsetSum_measure _ _ hmeas]
  · congr 1
    simp_rw [Measure.map_dirac' hmeas]
    refine Finset.sum_bij (fun v _ ↦ swapVec ε v)
      (fun v hv ↦ (mem_projBin_coordSwap hℱ ε p v).mp hv)
      (fun _ _ _ _ h ↦ (swapVec ε).injective h)
      (fun u hu ↦ ⟨swapVec ε u, (mem_projBin_coordSwap hℱ ε p _).mpr
        (by simpa only [swapVec_involutive] using hu), swapVec_involutive ε u⟩)
      (fun v _ ↦ by rw [swapVec_involutive])
  · exact hmeas.aemeasurable

/-- Evaluation risk equivalence: the $Q$-aggregation estimator under
`uniformSampleProjectionPrior ℱ (splitCovariates p)` with `sampleVecPredictor` achieves the exact
same second-half empirical risk as the $Q$-aggregation estimator under `projBoolPrior` on
`Fin (2 * n) → Bool`. -/
theorem empiricalRisk_qAggEstimator_sampleProjection_eq_projBoolPrior {n : ℕ}
    {ℱ : Set (𝒳 → ℝ)} (hℱ : IsBinaryClass ℱ) (hℱ_ne : ℱ.Nonempty) {β : ℝ} (hβ : 0 < β)
    (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) :
    let X₁ := fun i ↦ (p.1 i).1; let Y₁ := fun i ↦ (p.1 i).2
    let X₂ := fun i ↦ (p.2 i).1; let Y₂ := fun i ↦ (p.2 i).2
    let X₂ₙ := splitCovariates p
    empiricalRisk X₂ Y₂
        (qAggEstimator β (uniformSampleProjectionPrior ℱ X₂ₙ) X₁ Y₁ (sampleVecPredictor X₂ₙ)) =
      empiricalRisk X₂ Y₂
        (qAggEstimator β (projBoolPrior ℱ X₂ₙ) X₁ Y₁ (projPredictor X₂ₙ)) := by
  classical
  dsimp only
  set X₁ := fun i ↦ (p.1 i).1; set Y₁ := fun i ↦ (p.1 i).2
  set X₂ := fun i ↦ (p.2 i).1; set Y₂ := fun i ↦ (p.2 i).2
  set X₂ₙ := splitCovariates p
  let f_proj : (Fin (2 * n) → ℝ) → 𝒳 → ℝ := sampleVecPredictor X₂ₙ
  let f_bool : (Fin (2 * n) → Bool) → 𝒳 → ℝ := projPredictor X₂ₙ
  let π_proj := uniformSampleProjectionPrior ℱ X₂ₙ
  let π_bool := projBoolPrior ℱ X₂ₙ
  have hπ_proj_prob : IsProbabilityMeasure π_proj :=
    isProbabilityMeasure_uniformSampleProjectionPrior hℱ hℱ_ne X₂ₙ
  have hπ_bool_prob : IsProbabilityMeasure π_bool :=
    isProbabilityMeasure_projBoolPrior hℱ hℱ_ne X₂ₙ
  have hf_proj_meas : ∀ i : Fin n, Measurable (fun v ↦ f_proj v (X₁ i)) :=
    fun i ↦ measurable_sampleVecPredictor_eval X₂ₙ (X₁ i)
  have hf_bool_meas : ∀ i : Fin n, Measurable (fun v ↦ f_bool v (X₁ i)) :=
    fun _ ↦ measurable_of_countable _
  let Φ : (Fin (2 * n) → Bool) → (Fin (2 * n) → ℝ) := boolVecToReal
  let Ψ : (Fin (2 * n) → ℝ) → (Fin (2 * n) → Bool) := realVecToBool
  have hΦ_meas : Measurable Φ := measurable_of_countable _
  have hΨ_meas : Measurable Ψ := by
    rw [measurable_pi_iff]
    intro j
    have h_eq_fn : (fun w : Fin (2 * n) → ℝ ↦ Ψ w j) =
        fun w ↦ if w j = 1 then true else false := by
      ext w
      change @decide (w j = 1) (Classical.propDecidable _) = _
      by_cases h : w j = 1 <;> simp [h]
    rw [h_eq_fn]
    exact Measurable.ite ((measurableSet_singleton (1 : ℝ)).preimage (measurable_pi_apply j))
      measurable_const measurable_const
  have h_map_π_bool : π_bool.map Φ = π_proj := by
    rw [show π_bool = projBoolPrior ℱ X₂ₙ from rfl, projBoolPrior_def,
      show π_proj = uniformSampleProjectionPrior ℱ X₂ₙ from rfl, uniformSampleProjectionPrior_def,
      Measure.map_smul, map_finsetSum_measure _ _ hΦ_meas, card_projBin hℱ X₂ₙ]
    · congr 1
      simp_rw [Measure.map_dirac' hΦ_meas]
      rw [← image_projBin_eq_sampleProjection hℱ X₂ₙ,
        Finset.sum_image (fun u _ v _ h ↦ boolVecToReal_injective h)]
    · exact hΦ_meas.aemeasurable
  have h_map_π_proj : π_proj.map Ψ = π_bool := by
    rw [show π_proj = uniformSampleProjectionPrior ℱ X₂ₙ from rfl, uniformSampleProjectionPrior_def,
      show π_bool = projBoolPrior ℱ X₂ₙ from rfl, projBoolPrior_def,
      Measure.map_smul, map_finsetSum_measure _ _ hΨ_meas, card_projBin hℱ X₂ₙ]
    · congr 1
      simp_rw [Measure.map_dirac' hΨ_meas]
      rw [← image_projBin_eq_sampleProjection hℱ X₂ₙ,
        Finset.sum_image (fun u _ v _ h ↦ boolVecToReal_injective h)]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [show Ψ (Φ v) = v from realVecToBool_boolVecToReal v]
    · exact hΨ_meas.aemeasurable
  let ρHat_bool := qAggPosterior β π_bool X₁ Y₁ f_bool
  let σHat_proj := qAggPosterior β π_proj X₁ Y₁ f_proj
  have hρ_prob : IsProbabilityMeasure ρHat_bool :=
    isProbabilityMeasure_qAggPosterior hβ π_bool Y₁ hf_bool_meas
  have hσ_prob : IsProbabilityMeasure σHat_proj :=
    isProbabilityMeasure_qAggPosterior hβ π_proj Y₁ hf_proj_meas
  have hρ_kl : klDiv ρHat_bool π_bool ≠ ⊤ := klDiv_qAggPosterior_ne_top hβ π_bool Y₁ hf_bool_meas
  have hσ_kl : klDiv σHat_proj π_proj ≠ ⊤ := klDiv_qAggPosterior_ne_top hβ π_proj Y₁ hf_proj_meas
  have hρ_ac : ρHat_bool ≪ π_bool := (klDiv_ne_top_iff.mp hρ_kl).1
  have hσ_ac : σHat_proj ≪ π_proj := (klDiv_ne_top_iff.mp hσ_kl).1
  have hσ_supp : ∀ᵐ w ∂σHat_proj, w ∈ sampleProjection ℱ X₂ₙ := by
    refine hσ_ac.ae_le (ae_iff.mpr ?_)
    rw [show π_proj = uniformSampleProjectionPrior ℱ X₂ₙ from rfl, uniformSampleProjectionPrior_def,
      smul_apply, measure_finsetSum_apply]
    have hsum0 : (∑ w ∈ sampleProjection ℱ X₂ₙ,
        Measure.dirac w {w₁ | w₁ ∉ sampleProjection ℱ X₂ₙ}) = 0 := by
      refine Finset.sum_eq_zero fun w hw ↦ ?_
      rw [show {w₁ | w₁ ∉ sampleProjection ℱ X₂ₙ} =
          (sampleProjection ℱ X₂ₙ : Set (Fin (2 * n) → ℝ))ᶜ from rfl,
        Measure.dirac_apply' _ (Finset.finite_toSet _).measurableSet.compl]
      simp [hw]
    rw [hsum0, smul_eq_mul, mul_zero]
  have h_bool_eval (v : Fin (2 * n) → Bool) : f_proj (Φ v) = f_bool v := rfl
  have h_proj_eval {w : Fin (2 * n) → ℝ} (hw : w ∈ sampleProjection ℱ X₂ₙ) :
      f_bool (Ψ w) = f_proj w := by
    obtain ⟨f, hf, hf_eq⟩ := exists_mem_of_mem_sampleProjection hw
    have hw01 : ∀ j, w j = 0 ∨ w j = 1 := fun j ↦ by
      rw [← hf_eq j]; exact hℱ f hf (X₂ₙ j)
    ext x
    dsimp only [f_bool, projPredictor, f_proj, Φ, Ψ]
    rw [boolVecToReal_realVecToBool_eq hw01]
  have h_mix_Φ (x : 𝒳) :
      mixturePredictor f_proj (ρHat_bool.map Φ) x = mixturePredictor f_bool ρHat_bool x := by
    rw [mixturePredictor_apply, mixturePredictor_apply, integral_map hΦ_meas.aemeasurable
      (measurable_sampleVecPredictor_eval X₂ₙ x).aestronglyMeasurable]
    rfl
  have h_mix_Ψ (x : 𝒳) :
      mixturePredictor f_bool (σHat_proj.map Ψ) x = mixturePredictor f_proj σHat_proj x := by
    have hmeas : Measurable (fun v : Fin (2 * n) → Bool ↦ f_bool v x) := measurable_of_countable _
    rw [mixturePredictor_apply, mixturePredictor_apply,
      integral_map hΨ_meas.aemeasurable hmeas.aestronglyMeasurable]
    refine integral_congr_ae ?_
    filter_upwards [hσ_supp] with w hw
    exact congrFun (h_proj_eval hw) x
  have h_R1_Φ : empiricalRisk X₁ Y₁ (mixturePredictor f_proj (ρHat_bool.map Φ)) =
      empiricalRisk X₁ Y₁ (mixturePredictor f_bool ρHat_bool) := by
    simp only [empiricalRisk_def]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [h_mix_Φ (X₁ i)]
  have h_R1_Ψ : empiricalRisk X₁ Y₁ (mixturePredictor f_bool (σHat_proj.map Ψ)) =
      empiricalRisk X₁ Y₁ (mixturePredictor f_proj σHat_proj) := by
    simp only [empiricalRisk_def]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [h_mix_Ψ (X₁ i)]
  have h_intR1_Φ : ∫ w, empiricalRisk X₁ Y₁ (f_proj w) ∂(ρHat_bool.map Φ) =
      ∫ v, empiricalRisk X₁ Y₁ (f_bool v) ∂ρHat_bool := by
    rw [integral_map hΦ_meas.aemeasurable
      (measurable_empiricalRisk Y₁ hf_proj_meas).aestronglyMeasurable]
    rfl
  have h_intR1_Ψ : ∫ v, empiricalRisk X₁ Y₁ (f_bool v) ∂(σHat_proj.map Ψ) =
      ∫ w, empiricalRisk X₁ Y₁ (f_proj w) ∂σHat_proj := by
    rw [integral_map hΨ_meas.aemeasurable
      (measurable_empiricalRisk Y₁ hf_bool_meas).aestronglyMeasurable]
    refine integral_congr_ae ?_
    filter_upwards [hσ_supp] with w hw
    rw [h_proj_eval hw]
  have h_kl_Φ : klDiv (ρHat_bool.map Φ) π_proj ≤ klDiv ρHat_bool π_bool := by
    rw [← h_map_π_bool]
    exact InformationTheory.klDiv_map_le ρHat_bool π_bool hΦ_meas
  have h_kl_Ψ : klDiv (σHat_proj.map Ψ) π_bool ≤ klDiv σHat_proj π_proj := by
    rw [← h_map_π_proj]
    exact InformationTheory.klDiv_map_le σHat_proj π_proj hΨ_meas
  have h_kl_Φ_ne : klDiv (ρHat_bool.map Φ) π_proj ≠ ⊤ := ne_top_of_le_ne_top hρ_kl h_kl_Φ
  have h_kl_Ψ_ne : klDiv (σHat_proj.map Ψ) π_bool ≠ ⊤ := ne_top_of_le_ne_top hσ_kl h_kl_Ψ
  have h_kl_Φ_real : (klDiv (ρHat_bool.map Φ) π_proj).toReal ≤
      (klDiv ρHat_bool π_bool).toReal :=
    ENNReal.toReal_mono hρ_kl h_kl_Φ
  have h_kl_Ψ_real : (klDiv (σHat_proj.map Ψ) π_bool).toReal ≤
      (klDiv σHat_proj π_proj).toReal :=
    ENNReal.toReal_mono hσ_kl h_kl_Ψ
  have h_J_Φ : qAggObjective β π_proj X₁ Y₁ f_proj (ρHat_bool.map Φ) ≤
      qAggObjective β π_bool X₁ Y₁ f_bool ρHat_bool := by
    simp only [qAggObjective_def, qAggObjectiveAlpha_def, h_R1_Φ, h_intR1_Φ]
    gcongr
  have h_J_Ψ : qAggObjective β π_bool X₁ Y₁ f_bool (σHat_proj.map Ψ) ≤
      qAggObjective β π_proj X₁ Y₁ f_proj σHat_proj := by
    simp only [qAggObjective_def, qAggObjectiveAlpha_def, h_R1_Ψ, h_intR1_Ψ]
    gcongr
  have hR_Φ_int : Integrable (fun w ↦ empiricalRisk X₁ Y₁ (f_proj w)) (ρHat_bool.map Φ) := by
    refine Integrable.of_bound
      (measurable_empiricalRisk Y₁ hf_proj_meas).aestronglyMeasurable
      ((∑ i : Fin n, (1 + |Y₁ i|) ^ 2) / (n : ℝ)) ?_
    have h_ae_proj : ∀ᵐ w ∂(ρHat_bool.map Φ), w ∈ sampleProjection ℱ X₂ₙ := by
      have h_ac : ρHat_bool.map Φ ≪ π_proj := h_map_π_bool ▸ hρ_ac.map hΦ_meas
      refine h_ac.ae_le (ae_iff.mpr ?_)
      rw [show π_proj = uniformSampleProjectionPrior ℱ X₂ₙ from rfl,
        uniformSampleProjectionPrior_def, smul_apply, measure_finsetSum_apply]
      have hsum0 : (∑ w ∈ sampleProjection ℱ X₂ₙ,
          Measure.dirac w {w₁ | w₁ ∉ sampleProjection ℱ X₂ₙ}) = 0 := by
        refine Finset.sum_eq_zero fun w hw ↦ ?_
        rw [show {w₁ | w₁ ∉ sampleProjection ℱ X₂ₙ} =
            (sampleProjection ℱ X₂ₙ : Set (Fin (2 * n) → ℝ))ᶜ from rfl,
          Measure.dirac_apply' _ (Finset.finite_toSet _).measurableSet.compl]
        simp [hw]
      rw [hsum0, smul_eq_mul, mul_zero]
    filter_upwards [h_ae_proj] with w hw
    rw [Real.norm_of_nonneg (empiricalRisk_nonneg X₁ Y₁ (f_proj w)), empiricalRisk_def]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ ?_) (Nat.cast_nonneg n)
    have hwi := sampleVecPredictor_eval_eq hw ⟨i.1, by omega⟩
    dsimp only [X₂ₙ] at hwi
    rw [splitCovariates_castAdd] at hwi
    have hwb : |f_proj w (X₁ i)| ≤ 1 := by
      change |sampleVecPredictor X₂ₙ w (X₁ i)| ≤ 1
      dsimp only [X₂ₙ]
      rw [hwi]
      obtain ⟨f, hf, hEq⟩ := exists_mem_of_mem_sampleProjection hw
      rw [← hEq]
      exact hℱ.abs_le_one hf _
    have h1 : |f_proj w (X₁ i) - Y₁ i| ≤ 1 + |Y₁ i| := by
      have := abs_sub_le (f_proj w (X₁ i)) 0 (Y₁ i)
      simp only [sub_zero, zero_sub, abs_neg] at this; linarith
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hR_Ψ_int : Integrable (fun v ↦ empiricalRisk X₁ Y₁ (f_bool v)) (σHat_proj.map Ψ) := by
    refine Integrable.of_bound
      (measurable_empiricalRisk Y₁ hf_bool_meas).aestronglyMeasurable
      ((∑ i : Fin n, (1 + |Y₁ i|) ^ 2) / (n : ℝ)) (ae_of_all _ fun v ↦ ?_)
    rw [Real.norm_of_nonneg (empiricalRisk_nonneg X₁ Y₁ (f_bool v)), empiricalRisk_def]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ ?_) (Nat.cast_nonneg n)
    have h1 : |f_bool v (X₁ i) - Y₁ i| ≤ 1 + |Y₁ i| := by
      have := abs_sub_le (f_bool v (X₁ i)) 0 (Y₁ i)
      simp only [sub_zero, zero_sub, abs_neg] at this
      linarith [abs_projPredictor_le_one X₂ₙ v (X₁ i)]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hleast_bool := (isLeast_qAggObjective hβ Y₁ hf_bool_meas (π := π_bool)).2
    ⟨σHat_proj.map Ψ, ⟨inferInstance, hR_Ψ_int, h_kl_Ψ_ne⟩, rfl⟩
  have hleast_proj := (isLeast_qAggObjective hβ Y₁ hf_proj_meas (π := π_proj)).2
    ⟨ρHat_bool.map Φ, ⟨inferInstance, hR_Φ_int, h_kl_Φ_ne⟩, rfl⟩
  have h_Φ_eq : ρHat_bool.map Φ = σHat_proj := by
    change ρHat_bool.map Φ = qAggPosteriorAlpha (1 / 2) β π_proj X₁ Y₁ f_proj
    rw [eq_qAggPosteriorAlpha_iff_qAggObjectiveAlpha_le (by norm_num) (by norm_num) hβ
      Y₁ hf_proj_meas hR_Φ_int h_kl_Φ_ne]
    rw [← qAggObjective_def, ← qAggObjective_def, ← qAggPosterior_def]
    linarith
  simp only [empiricalRisk_def, qAggEstimator_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmix := h_mix_Φ (X₂ i)
  change (mixturePredictor f_proj σHat_proj (X₂ i) - Y₂ i) ^ 2 =
    (mixturePredictor f_bool ρHat_bool (X₂ i) - Y₂ i) ^ 2
  rw [← h_Φ_eq, hmix]

end BoolProjection

end Papers.arxiv_2306_17151
