module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Coppens, Panagiotis Patrinos,
   "Ordered Risk Minimization: Learning More from Less Data", arXiv:2303.09196,
   https://arxiv.org/abs/2303.09196. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09196.Cones
public import PaperLib.InformationTheory.FDivergence.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Barycenter
public import Mathlib.InformationTheory.KullbackLeibler.KLFun
public import TauCeti.Analysis.Convex.FenchelMoreau

import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Discrete $\phi$-Divergences, Ambiguity Sets, and Convex Conjugates

Finite-dimensional $\phi$-divergence ambiguity sets centered at the uniform empirical distribution,
bridges to `Convexity.StdSimplex.barycenter`, `ProbabilityTheory.IsProbDist.toPMF.toMeasure`,
`InformationTheory.fDiv`, `MeasureTheory.tvDist`, and `InformationTheory.klDiv`, topological
compactness and convexity properties (including total-variation and Kullback–Leibler generator
regularity), and closed-form nonnegative-domain conjugates for total-variation and
Kullback–Leibler divergences.

## Source correspondence

- `content/intro.tex`, Section `\label{sec:problem}` (lines 91–103), `\label{eq:ambiguity-phi-div}`:
  `barycenter`, `barycenter_succ_eq_stdSimplex`, `simplexMeasure`,
  `simplexMeasure_eq_toPMF_toMeasure`, `centeredPhiDiv`, `centeredPhiDiv_eq_fDiv`,
  `centeredPhiDiv_abs_sub_one_eq_tvDist`, `centeredPhiDiv_klFun_eq_klDiv`,
  `phiDivergenceAmbiguity`, `convexOn_abs_sub_one`, `lowerSemicontinuousOn_abs_sub_one`,
  `convexOn_klFun`, `lowerSemicontinuousOn_klFun`, `phiDivConjugate`,
  `phiDivConjugate_abs_sub_one`, `phiDivConjugate_klFun`.
-/

@[expose] public section

noncomputable section

open Filter Finset Function InformationTheory MeasureTheory Real Set Topology
open scoped ENNReal Pointwise

namespace Papers.arxiv_2303_09196

/-! ### Uniform barycenter, discrete $\phi$-divergence, and ambiguity sets -/

section DiscretePhiDivergence

/-- The uniform barycenter $\frac{1}{n}\mathbf{1}_n$ in `Fin n → ℝ`, bridged to
`Convexity.StdSimplex.barycenter` on `Fin (m + 1)`. -/
def barycenter (n : ℕ) : Fin n → ℝ :=
  match n with
  | 0 => Fin.elim0
  | m + 1 => (Convexity.StdSimplex.barycenter (K := ℝ) (M := Fin (m + 1))).weights

/-- On `Fin (m + 1)`, `barycenter (m + 1)` agrees definitionally with the weights of
`Convexity.StdSimplex.barycenter`. -/
lemma barycenter_succ_eq_stdSimplex (m : ℕ) :
    barycenter (m + 1) = (Convexity.StdSimplex.barycenter (K := ℝ) (M := Fin (m + 1))).weights :=
  rfl

/-- Coordinatewise evaluation of `barycenter`. -/
@[simp]
lemma barycenter_apply (n : ℕ) (i : Fin n) : barycenter n i = (n : ℝ)⁻¹ := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    simp [barycenter_succ_eq_stdSimplex, Convexity.StdSimplex.weights_barycenter_apply]

/-- Definitional unfolding of `barycenter`. -/
lemma barycenter_def (n : ℕ) : barycenter n = fun _ : Fin n ↦ (n : ℝ)⁻¹ := by
  ext i
  exact barycenter_apply n i

/-- For `n = m + 1`, `barycenter (m + 1)` belongs to `simplex (m + 1)`. -/
theorem barycenter_succ_mem_simplex (m : ℕ) : barycenter (m + 1) ∈ simplex (m + 1) :=
  ⟨Convexity.StdSimplex.barycenter (K := ℝ) (M := Fin (m + 1)), rfl⟩

/-- Discrete measure on `Fin n` with point masses `(ENNReal.ofReal (μ i))` at `i`. -/
def simplexMeasure {n : ℕ} (μ : Fin n → ℝ) : Measure (Fin n) :=
  Measure.count.withDensity fun i ↦ ENNReal.ofReal (μ i)

/-- Definitional unfolding of `simplexMeasure`. -/
lemma simplexMeasure_def {n : ℕ} (μ : Fin n → ℝ) :
    simplexMeasure μ = Measure.count.withDensity fun i ↦ ENNReal.ofReal (μ i) := rfl

/-- Singleton mass of `simplexMeasure μ` at `i`. -/
@[simp]
lemma simplexMeasure_singleton {n : ℕ} (μ : Fin n → ℝ) (i : Fin n) :
    simplexMeasure μ {i} = ENNReal.ofReal (μ i) := by
  rw [simplexMeasure_def, withDensity_apply _ (measurableSet_singleton i), lintegral_singleton]
  simp

/-- Real singleton mass of `simplexMeasure μ` at `i` when `0 ≤ μ i`. -/
lemma simplexMeasure_real_singleton {n : ℕ} {μ : Fin n → ℝ} (i : Fin n) (hμ : 0 ≤ μ i) :
    (simplexMeasure μ).real {i} = μ i := by
  rw [Measure.real, simplexMeasure_singleton, ENNReal.toReal_ofReal hμ]

/-- For `μ ∈ simplex n`, `simplexMeasure μ` is a probability measure on `Fin n`. -/
theorem isProbabilityMeasure_simplexMeasure {n : ℕ} {μ : Fin n → ℝ} (hμ : μ ∈ simplex n) :
    IsProbabilityMeasure (simplexMeasure μ) := by
  rw [mem_simplex_iff] at hμ
  refine ⟨?_⟩
  rw [simplexMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    lintegral_count, tsum_eq_sum (s := Finset.univ) fun i hi ↦ (hi (Finset.mem_univ i)).elim]
  have hsum : ∑ i : Fin n, ENNReal.ofReal (μ i) = ENNReal.ofReal (∑ i : Fin n, μ i) :=
    (ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hμ.1 i)).symm
  rw [hsum, hμ.2, ENNReal.ofReal_one]

/-- Bridge between `simplexMeasure μ` and `(mem_simplex_iff_isProbDist.mp hμ).toPMF.toMeasure`. -/
theorem simplexMeasure_eq_toPMF_toMeasure {n : ℕ} {μ : Fin n → ℝ} (hμ : μ ∈ simplex n) :
    simplexMeasure μ = (mem_simplex_iff_isProbDist.mp hμ).toPMF.toMeasure := by
  ext s hs
  rw [simplexMeasure_def, withDensity_apply _ hs, ← lintegral_indicator hs,
    PMF.toMeasure_apply (mem_simplex_iff_isProbDist.mp hμ).toPMF hs, lintegral_count]
  refine tsum_congr fun i ↦ ?_
  by_cases hi : i ∈ s
  · simp [hi, ProbabilityTheory.IsProbDist.toPMF_apply]
  · simp [hi]

/-- The centered $\phi$-divergence $I_\phi(\mu, \frac{1}{n}\mathbf{1}_n) =
\sum_{i=1}^n \frac{\phi(n\mu_i)}{n}$ (`eq:ambiguity-phi-div`). -/
def centeredPhiDiv (φ : ℝ → ℝ) {n : ℕ} (μ : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, φ ((n : ℝ) * μ i) / n

/-- Definitional unfolding of `centeredPhiDiv`. -/
lemma centeredPhiDiv_def (φ : ℝ → ℝ) {n : ℕ} (μ : Fin n → ℝ) :
    centeredPhiDiv φ μ = ∑ i : Fin n, φ ((n : ℝ) * μ i) / n := rfl

/-- At `barycenter (m + 1)`, if `φ 1 = 0` then `centeredPhiDiv φ (barycenter (m + 1)) = 0`. -/
@[simp]
lemma centeredPhiDiv_barycenter_succ {φ : ℝ → ℝ} (hφ1 : φ 1 = 0) (m : ℕ) :
    centeredPhiDiv φ (barycenter (m + 1)) = 0 := by
  have hm : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [centeredPhiDiv_def, barycenter_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [show ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ)⁻¹) = 1 from mul_inv_cancel₀ hm, hφ1, zero_div]

/-- Convexity and lower semicontinuity on `[0, ∞)` imply right-continuity at `0`. -/
lemma tendsto_nhdsGT_zero_of_convexOn_lowerSemicontinuousOn {φ : ℝ → ℝ}
    (hcvx : ConvexOn ℝ (Set.Ici (0 : ℝ)) φ) (hlsc : LowerSemicontinuousOn φ (Set.Ici (0 : ℝ))) :
    Tendsto φ (𝓝[>] (0 : ℝ)) (𝓝 (φ 0)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hlsc0 : ∀ᶠ t in 𝓝[Set.Ici (0 : ℝ)] (0 : ℝ), φ 0 - ε < φ t :=
    hlsc 0 le_rfl (φ 0 - ε) (sub_lt_self _ hε)
  rw [eventually_nhdsWithin_iff] at hlsc0
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.mem_nhds_iff.mp hlsc0
  let M : ℝ := max 1 (φ 1 - φ 0)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let δ := min δ₁ (min (1 / 2) (ε / (2 * M)))
  refine ⟨δ, lt_min hδ₁_pos (lt_min (by norm_num) (div_pos hε (by positivity))), ?_⟩
  intro t ht hdist
  have ht_pos : 0 < t := ht
  have ht_lt_δ : t < δ := by
    rwa [Real.dist_eq, sub_zero, abs_of_pos ht_pos] at hdist
  have ht_lt1 : t ≤ 1 := by
    have h1 : t < 1 / 2 := ht_lt_δ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hball : t ∈ Metric.ball (0 : ℝ) δ₁ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact ht_lt_δ.trans_le (min_le_left _ _)
  have hlow : φ 0 - ε < φ t := hδ₁ hball ht_pos.le
  have hconv_le : φ t ≤ (1 - t) * φ 0 + t * φ 1 := by
    have hcomb : (1 - t) • (0 : ℝ) + t • (1 : ℝ) = t := by simp
    have h := hcvx.2 le_rfl (zero_le_one : (1 : ℝ) ∈ Set.Ici 0)
      (sub_nonneg.mpr ht_lt1) ht_pos.le (by ring)
    simpa [smul_eq_mul, hcomb] using h
  have hup : φ t < φ 0 + ε := by
    have ht_lt_eps : t < ε / (2 * M) :=
      ht_lt_δ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hmul : t * M < ε / 2 := by
      have := (lt_div_iff₀ (by positivity)).mp ht_lt_eps
      linarith
    have hdiff : φ 1 - φ 0 ≤ M := le_max_right _ _
    calc φ t ≤ φ 0 + t * (φ 1 - φ 0) := by linarith
      _ ≤ φ 0 + t * M := add_le_add_right (mul_le_mul_of_nonneg_left hdiff ht_pos.le) _
      _ < φ 0 + ε / 2 := by linarith
      _ < φ 0 + ε := by linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- **Bridge to `InformationTheory.fDiv`**: for any `μ ∈ simplex (m + 1)` and any convex,
lower-semicontinuous generator `φ` on `[0, ∞)` with `φ 1 = 0`, `ENNReal.ofReal (centeredPhiDiv φ μ)`
equals `InformationTheory.fDiv φ (simplexMeasure μ) (simplexMeasure (barycenter (m + 1)))`. -/
theorem centeredPhiDiv_eq_fDiv {m : ℕ} {φ : ℝ → ℝ} (hcvx : ConvexOn ℝ (Set.Ici (0 : ℝ)) φ)
    (hlsc : LowerSemicontinuousOn φ (Set.Ici (0 : ℝ))) (hφ1 : φ 1 = 0)
    {μ : Fin (m + 1) → ℝ} (hμ : μ ∈ simplex (m + 1)) :
    ENNReal.ofReal (centeredPhiDiv φ μ) =
      InformationTheory.fDiv φ (simplexMeasure μ) (simplexMeasure (barycenter (m + 1))) := by
  let ν : Fin (m + 1) → ℝ := barycenter (m + 1)
  let P := simplexMeasure μ
  let Q := simplexMeasure ν
  have hP_prob : IsProbabilityMeasure P := isProbabilityMeasure_simplexMeasure hμ
  have hQ_prob : IsProbabilityMeasure Q :=
    isProbabilityMeasure_simplexMeasure (barycenter_succ_mem_simplex m)
  have hbar := mem_simplex_iff.mp (barycenter_succ_mem_simplex m)
  rw [mem_simplex_iff] at hμ
  have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hQ_pos : ∀ i : Fin (m + 1), Q {i} ≠ 0 := fun i ↦ by
    simp only [Q, simplexMeasure_singleton, ν, barycenter_apply, ne_eq, ENNReal.ofReal_eq_zero,
      not_le]
    exact inv_pos.mpr hm_pos
  have hPQ : P ≪ Q := TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero hQ_pos
  have hcvx_Ioi : ConvexOn ℝ (Set.Ioi (0 : ℝ)) φ :=
    hcvx.subset Set.Ioi_subset_Ici_self (convex_Ioi 0)
  let a : ℝ := InformationTheory.fDivSubgrad φ
  have ha : ∀ t > 0, a * (t - 1) ≤ φ t := fun t ht ↦
    InformationTheory.fDivSubgrad_spec hcvx_Ioi hφ1 ht
  have htend : Tendsto φ (𝓝[>] (0 : ℝ)) (𝓝 (φ 0)) :=
    tendsto_nhdsGT_zero_of_convexOn_lowerSemicontinuousOn hcvx hlsc
  have hnonneg0 : 0 ≤ φ 0 - a * ((0 : ℝ) - 1) := by
    have ht0 : Tendsto (fun t : ℝ ↦ φ t - a * (t - 1)) (𝓝[>] 0) (𝓝 (φ 0 - a * (0 - 1))) :=
      htend.sub
        ((continuous_const.mul (continuous_id.sub continuous_const)).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds)
    refine ge_of_tendsto ht0 ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact sub_nonneg.mpr (ha t ht)
  have hsh0 : InformationTheory.fDivShifted φ a 0 = ENNReal.ofReal (φ 0 - a * (0 - 1)) := by
    rw [InformationTheory.fDivShifted_of_nonpos φ a le_rfl]
    apply le_antisymm
    · refine iSup_le fun s ↦ ENNReal.ofReal_le_ofReal ?_
      have hs0 : (0 : ℝ) < s.1 := s.2.1
      have hs1 : s.1 ≤ 1 := s.2.2.le
      have hcomb : (1 - s.1) • (0 : ℝ) + s.1 • (1 : ℝ) = s.1 := by simp
      have hc := hcvx.2 le_rfl (zero_le_one : (1 : ℝ) ∈ Set.Ici 0)
        (sub_nonneg.mpr hs1) hs0.le (by ring)
      simp only [smul_eq_mul, mul_zero, zero_add, mul_one, add_zero, hφ1] at hc
      have hle : (1 - s.1) * (φ 0 - a * ((0 : ℝ) - 1)) ≤ φ 0 - a * ((0 : ℝ) - 1) :=
        mul_le_of_le_one_left hnonneg0 (by linarith)
      linarith
    · have hten : Tendsto (fun t : ℝ ↦ ENNReal.ofReal (φ t - a * (t - 1))) (𝓝[>] 0)
          (𝓝 (ENNReal.ofReal (φ 0 - a * (0 - 1)))) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (htend.sub ((continuous_const.mul
            (continuous_id.sub continuous_const)).continuousAt.tendsto.mono_left
            nhdsWithin_le_nhds))
      refine le_of_tendsto hten ?_
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
      exact le_iSup (fun s : Set.Ioo (0 : ℝ) 1 ↦
        ENNReal.ofReal (φ s - a * (s - 1))) ⟨t, ht⟩
  have hrn : ∀ i : Fin (m + 1), (P.rnDeriv Q i).toReal = ((m + 1 : ℕ) : ℝ) * μ i := fun i ↦ by
    rw [Measure.rnDeriv_eq_measure_singleton_div (hQ_pos i) (measure_ne_top Q {i}),
      ENNReal.toReal_div]
    change P.real {i} / Q.real {i} = ((m + 1 : ℕ) : ℝ) * μ i
    rw [simplexMeasure_real_singleton i (hμ.1 i),
      simplexMeasure_real_singleton i (hbar.1 i),
      barycenter_apply, div_inv_eq_mul, mul_comm]
  rw [InformationTheory.fDiv_eq_lintegral_of_subgrad hcvx_Ioi hφ1 ha hPQ, lintegral_fintype]
  simp_rw [mul_comm _ (Q {_})]
  have hsum_terms : (∑ i : Fin (m + 1), Q {i} *
      InformationTheory.fDivShifted φ a (P.rnDeriv Q i).toReal) =
      ENNReal.ofReal (∑ i : Fin (m + 1),
        (φ (((m + 1 : ℕ) : ℝ) * μ i) - a * (((m + 1 : ℕ) : ℝ) * μ i - 1)) /
          ((m + 1 : ℕ) : ℝ)) := by
    have hterm_eq : ∀ i : Fin (m + 1),
        Q {i} * InformationTheory.fDivShifted φ a (P.rnDeriv Q i).toReal =
        ENNReal.ofReal
          ((φ (((m + 1 : ℕ) : ℝ) * μ i) - a * (((m + 1 : ℕ) : ℝ) * μ i - 1)) /
            ((m + 1 : ℕ) : ℝ)) := fun i ↦ by
      rw [hrn i]
      have hQi : Q {i} = ENNReal.ofReal (((m + 1 : ℕ) : ℝ)⁻¹) := by
        simp [Q, simplexMeasure_singleton, ν, barycenter_apply]
      rw [hQi]
      have harg_nn : 0 ≤ ((m + 1 : ℕ) : ℝ) * μ i := mul_nonneg hm_pos.le (hμ.1 i)
      rcases eq_or_lt_of_le harg_nn with h0 | hpos
      · rw [← h0, hsh0, ← ENNReal.ofReal_mul (inv_nonneg.mpr hm_pos.le), inv_mul_eq_div]
      · rw [InformationTheory.fDivShifted_of_pos φ a hpos,
          ← ENNReal.ofReal_mul (inv_nonneg.mpr hm_pos.le), inv_mul_eq_div]
    simp_rw [hterm_eq]
    rw [← ENNReal.ofReal_sum_of_nonneg]
    intro i _
    have harg_nn : 0 ≤ ((m + 1 : ℕ) : ℝ) * μ i := mul_nonneg hm_pos.le (hμ.1 i)
    rcases eq_or_lt_of_le harg_nn with h0 | hpos
    · rw [← h0]
      exact div_nonneg hnonneg0 hm_pos.le
    · exact div_nonneg (sub_nonneg.mpr (ha _ hpos)) hm_pos.le
  rw [hsum_terms]
  congr 1
  have halg : ∑ i : Fin (m + 1),
      (φ (((m + 1 : ℕ) : ℝ) * μ i) - a * (((m + 1 : ℕ) : ℝ) * μ i - 1)) / ((m + 1 : ℕ) : ℝ) =
      centeredPhiDiv φ μ - a * (∑ i : Fin (m + 1), μ i - 1) := by
    rw [centeredPhiDiv_def]
    have hsplit : ∀ i : Fin (m + 1),
        (φ (((m + 1 : ℕ) : ℝ) * μ i) - a * (((m + 1 : ℕ) : ℝ) * μ i - 1)) / ((m + 1 : ℕ) : ℝ) =
          φ (((m + 1 : ℕ) : ℝ) * μ i) / ((m + 1 : ℕ) : ℝ) -
            a * (μ i - (((m + 1 : ℕ) : ℝ))⁻¹) := fun i ↦ by
      have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := hm_pos.ne'
      field_simp [hm_ne]
    rw [Finset.sum_congr rfl fun i _ ↦ hsplit i, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [mul_inv_cancel₀ hm_pos.ne']
  rw [halg, hμ.2, sub_self, mul_zero, sub_zero]

/-- **Total-variation bridge (`intro.tex`, line 101)**: for `μ ∈ simplex (m + 1)`,
`ENNReal.ofReal (centeredPhiDiv (fun t ↦ |t - 1|) μ) =
  ENNReal.ofReal (tvDist (simplexMeasure μ) (simplexMeasure (barycenter (m + 1))))`. -/
theorem centeredPhiDiv_abs_sub_one_eq_tvDist {m : ℕ} {μ : Fin (m + 1) → ℝ}
    (hμ : μ ∈ simplex (m + 1)) :
    ENNReal.ofReal (centeredPhiDiv (fun t ↦ |t - 1|) μ) =
      ENNReal.ofReal (tvDist (simplexMeasure μ) (simplexMeasure (barycenter (m + 1)))) := by
  let P := simplexMeasure μ
  let Q := simplexMeasure (barycenter (m + 1))
  have hP : IsProbabilityMeasure P := isProbabilityMeasure_simplexMeasure hμ
  have hQ : IsProbabilityMeasure Q :=
    isProbabilityMeasure_simplexMeasure (barycenter_succ_mem_simplex m)
  have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hQ_pos : ∀ i : Fin (m + 1), Q {i} ≠ 0 := fun i ↦ by
    simp only [Q, simplexMeasure_singleton, barycenter_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact inv_pos.mpr hm_pos
  have hPQ : P ≪ Q := TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero hQ_pos
  have hcvx2 : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ ↦ |t - 1| / 2) := by
    refine ⟨convex_Ici 0, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have htri : |a * x + b * y - 1| ≤ a * |x - 1| + b * |y - 1| := by
      rw [show a * x + b * y - 1 = a * (x - 1) + b * (y - 1) by linear_combination hab]
      exact (abs_add_le _ _).trans_eq (by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    linarith
  have hlsc2 : LowerSemicontinuousOn (fun t : ℝ ↦ |t - 1| / 2) (Set.Ici (0 : ℝ)) :=
    (by fun_prop : Continuous fun t : ℝ ↦ |t - 1| / 2).lowerSemicontinuous.lowerSemicontinuousOn _
  have hfdiv := centeredPhiDiv_eq_fDiv hcvx2 hlsc2 (by simp) hμ
  have hbridge := InformationTheory.fDiv_abs_sub_one_div_two hPQ
  have heq : ENNReal.ofReal (centeredPhiDiv (fun t ↦ |t - 1|) μ / 2) =
      ENNReal.ofReal (tvDist P Q / 2) := by
    have h2 : centeredPhiDiv (fun t ↦ |t - 1| / 2) μ = centeredPhiDiv (fun t ↦ |t - 1|) μ / 2 := by
      simp only [centeredPhiDiv_def, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [← h2, hfdiv, hbridge]
  have hnonneg1 : 0 ≤ centeredPhiDiv (fun t ↦ |t - 1|) μ :=
    Finset.sum_nonneg fun i _ ↦ div_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
  have hnonneg2 : 0 ≤ tvDist P Q := by rw [tvDist]; exact ENNReal.toReal_nonneg
  have hreal := (ENNReal.ofReal_eq_ofReal_iff (div_nonneg hnonneg1 zero_le_two)
    (div_nonneg hnonneg2 zero_le_two)).mp heq
  rw [show centeredPhiDiv (fun t ↦ |t - 1|) μ = tvDist P Q by linarith]

/-- **Kullback–Leibler bridge (`intro.tex`, line 102)**: for `μ ∈ simplex (m + 1)`,
`ENNReal.ofReal (centeredPhiDiv InformationTheory.klFun μ) =
  InformationTheory.klDiv (simplexMeasure μ) (simplexMeasure (barycenter (m + 1)))`. -/
theorem centeredPhiDiv_klFun_eq_klDiv {m : ℕ} {μ : Fin (m + 1) → ℝ}
    (hμ : μ ∈ simplex (m + 1)) :
    ENNReal.ofReal (centeredPhiDiv InformationTheory.klFun μ) =
      InformationTheory.klDiv (simplexMeasure μ) (simplexMeasure (barycenter (m + 1))) := by
  let P := simplexMeasure μ
  let Q := simplexMeasure (barycenter (m + 1))
  have hP : IsProbabilityMeasure P := isProbabilityMeasure_simplexMeasure hμ
  have hQ : IsProbabilityMeasure Q :=
    isProbabilityMeasure_simplexMeasure (barycenter_succ_mem_simplex m)
  have hbar := mem_simplex_iff.mp (barycenter_succ_mem_simplex m)
  rw [mem_simplex_iff] at hμ
  have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hQ_pos : ∀ i : Fin (m + 1), Q {i} ≠ 0 := fun i ↦ by
    simp only [Q, simplexMeasure_singleton, barycenter_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact inv_pos.mpr hm_pos
  rw [TauCeti.klDiv_eq_sum_klFun_singleton hQ_pos, centeredPhiDiv_def]
  have hterm : ∀ i : Fin (m + 1),
      ENNReal.ofReal (InformationTheory.klFun ((P {i} / Q {i}).toReal)) * Q {i} =
        ENNReal.ofReal (InformationTheory.klFun (((m + 1 : ℕ) : ℝ) * μ i) /
          ((m + 1 : ℕ) : ℝ)) := fun i ↦ by
    have hratio : (P {i} / Q {i}).toReal = ((m + 1 : ℕ) : ℝ) * μ i := by
      rw [ENNReal.toReal_div]
      change P.real {i} / Q.real {i} = ((m + 1 : ℕ) : ℝ) * μ i
      rw [simplexMeasure_real_singleton i (hμ.1 i),
        simplexMeasure_real_singleton i (hbar.1 i),
        barycenter_apply, div_inv_eq_mul, mul_comm]
    rw [hratio, show Q {i} = ENNReal.ofReal (((m + 1 : ℕ) : ℝ)⁻¹) by
      simp [Q, simplexMeasure_singleton, barycenter_apply],
      ← ENNReal.ofReal_mul (InformationTheory.klFun_nonneg (mul_nonneg hm_pos.le (hμ.1 i))),
      ← div_eq_mul_inv]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← ENNReal.ofReal_sum_of_nonneg]
  intro i _
  exact div_nonneg (InformationTheory.klFun_nonneg (mul_nonneg hm_pos.le (hμ.1 i))) hm_pos.le

/-- The centered $\phi$-divergence ambiguity set (`eq:ambiguity-phi-div`):
$\mathcal{A}_\alpha = \{\mu \in \Delta^n : I_\phi(\mu, \mathbf{1}_n/n) \le \alpha\}$. -/
def phiDivergenceAmbiguity {n : ℕ} (φ : ℝ → ℝ) (α : ℝ) : Set (Fin n → ℝ) :=
  {μ ∈ simplex n | centeredPhiDiv φ μ ≤ α}

/-- Definitional unfolding of `phiDivergenceAmbiguity`. -/
lemma phiDivergenceAmbiguity_def {n : ℕ} (φ : ℝ → ℝ) (α : ℝ) :
    phiDivergenceAmbiguity φ α = {μ ∈ simplex n | centeredPhiDiv φ μ ≤ α} := rfl

/-- Membership characterization of `phiDivergenceAmbiguity`. -/
@[simp]
lemma mem_phiDivergenceAmbiguity_iff {n : ℕ} {φ : ℝ → ℝ} {α : ℝ} {μ : Fin n → ℝ} :
    μ ∈ phiDivergenceAmbiguity φ α ↔ μ ∈ simplex n ∧ centeredPhiDiv φ μ ≤ α := Iff.rfl

/-- `phiDivergenceAmbiguity φ α` is always permutation invariant. -/
theorem isPermInvariant_phiDivergenceAmbiguity {n : ℕ} (φ : ℝ → ℝ) (α : ℝ) :
    Convex.IsPermInvariant (phiDivergenceAmbiguity (n := n) φ α) := by
  rw [Convex.isPermInvariant_def]
  intro μ hμ σ
  refine ⟨(isPermInvariant_simplex n).comp_perm hμ.1 σ, ?_⟩
  have hsum : centeredPhiDiv φ (μ ∘ σ) = centeredPhiDiv φ μ := by
    simp only [centeredPhiDiv_def, Function.comp_apply]
    exact Fintype.sum_equiv σ (fun i ↦ φ ((n : ℝ) * μ (σ i)) / n)
      (fun j ↦ φ ((n : ℝ) * μ j) / n) fun _ ↦ rfl
  exact hsum.le.trans hμ.2

/-- Convexity of the total-variation divergence generator `t ↦ |t - 1|` on `[0, ∞)`. -/
theorem convexOn_abs_sub_one : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ ↦ |t - 1|) := by
  refine ⟨convex_Ici 0, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rw [show a * x + b * y - 1 = a * (x - 1) + b * (y - 1) by linear_combination hab]
  exact (abs_add_le _ _).trans_eq (by
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])

/-- Lower semicontinuity of the total-variation divergence generator `t ↦ |t - 1|` on `[0, ∞)`. -/
theorem lowerSemicontinuousOn_abs_sub_one :
    LowerSemicontinuousOn (fun t : ℝ ↦ |t - 1|) (Set.Ici (0 : ℝ)) :=
  (by fun_prop : Continuous fun t : ℝ ↦ |t - 1|).lowerSemicontinuous.lowerSemicontinuousOn _

/-- Convexity of the Kullback–Leibler divergence generator `InformationTheory.klFun` on
`[0, ∞)`. -/
theorem convexOn_klFun : ConvexOn ℝ (Set.Ici (0 : ℝ)) InformationTheory.klFun := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hmul := Real.convexOn_mul_log.2 hx hy ha hb hab
  simp only [InformationTheory.klFun_apply, smul_eq_mul] at hmul ⊢
  linarith [show a * (x * Real.log x + 1 - x) + b * (y * Real.log y + 1 - y) =
      (a * (x * Real.log x) + b * (y * Real.log y)) + (a + b) - (a * x + b * y) by ring]

/-- Lower semicontinuity of the Kullback–Leibler divergence generator `InformationTheory.klFun`
on `[0, ∞)`. -/
theorem lowerSemicontinuousOn_klFun :
    LowerSemicontinuousOn InformationTheory.klFun (Set.Ici (0 : ℝ)) := by
  have hcont : Continuous InformationTheory.klFun := by
    have heq : InformationTheory.klFun = fun x : ℝ ↦ x * Real.log x + 1 - x :=
      funext InformationTheory.klFun_apply
    rw [heq]
    exact (Real.continuous_mul_log.add continuous_const).sub continuous_id
  exact hcont.lowerSemicontinuous.lowerSemicontinuousOn _

/-- When `φ` is convex on `[0, ∞)`, `phiDivergenceAmbiguity φ α` is convex. -/
theorem convex_phiDivergenceAmbiguity {n : ℕ} {φ : ℝ → ℝ} (hcvx : ConvexOn ℝ (Set.Ici (0 : ℝ)) φ)
    (α : ℝ) : Convex ℝ (phiDivergenceAmbiguity (n := n) φ α) := by
  intro μ hμ ν hν a b ha hb hab
  refine ⟨convex_simplex n hμ.1 hν.1 ha hb hab, ?_⟩
  have hμ1 := mem_simplex_iff.mp hμ.1
  have hν1 := mem_simplex_iff.mp hν.1
  have hle : centeredPhiDiv φ (a • μ + b • ν) ≤
      a * centeredPhiDiv φ μ + b * centeredPhiDiv φ ν := by
    simp only [centeredPhiDiv_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have harg : (n : ℝ) * (a * μ i + b * ν i) = a • ((n : ℝ) * μ i) + b • ((n : ℝ) * ν i) := by
      simp only [smul_eq_mul]; ring
    have hterm := hcvx.2 (mul_nonneg (Nat.cast_nonneg n) (hμ1.1 i))
      (mul_nonneg (Nat.cast_nonneg n) (hν1.1 i)) ha hb hab
    rw [← harg] at hterm
    simp only [smul_eq_mul] at hterm
    have hdiv := div_le_div_of_nonneg_right hterm (Nat.cast_nonneg n)
    linarith [show (a * φ ((n : ℝ) * μ i) + b * φ ((n : ℝ) * ν i)) / (n : ℝ) =
      a * (φ ((n : ℝ) * μ i) / n) + b * (φ ((n : ℝ) * ν i) / n) by ring]
  calc centeredPhiDiv φ (a • μ + b • ν)
      ≤ a * centeredPhiDiv φ μ + b * centeredPhiDiv φ ν := hle
    _ ≤ a * α + b * α := add_le_add (mul_le_mul_of_nonneg_left hμ.2 ha)
          (mul_le_mul_of_nonneg_left hν.2 hb)
    _ = α := by linear_combination α * hab

private lemma lowerSemicontinuousOn_add {E : Type*} [TopologicalSpace E] {s : Set E}
    {f g : E → ℝ} (hf : LowerSemicontinuousOn f s) (hg : LowerSemicontinuousOn g s) :
    LowerSemicontinuousOn (fun x ↦ f x + g x) s := fun x hx b hb ↦ by
  let ε : ℝ := (f x + g x - b) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have h1 := hf x hx (f x - ε) (sub_lt_self _ hε)
  have h2 := hg x hx (g x - ε) (sub_lt_self _ hε)
  filter_upwards [h1, h2] with y hy1 hy2
  dsimp [ε] at hy1 hy2 ⊢
  linarith

private lemma lowerSemicontinuousOn_finset_sum {E ι : Type*} [TopologicalSpace E] {s : Set E}
    {t : Finset ι} {f : ι → E → ℝ} (hf : ∀ i ∈ t, LowerSemicontinuousOn (f i) s) :
    LowerSemicontinuousOn (fun x ↦ ∑ i ∈ t, f i x) s := by
  classical
  induction t using Finset.induction with
  | empty =>
    simpa using
      (continuousOn_const : ContinuousOn (fun _ : E ↦ (0 : ℝ)) s).lowerSemicontinuousOn
  | @insert a u hau ih =>
    have hadd := lowerSemicontinuousOn_add (hf a (Finset.mem_insert_self a u))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    simpa only [Finset.sum_insert hau] using hadd

/-- Lower semicontinuity of `centeredPhiDiv φ` on the nonnegative orthant. -/
lemma lowerSemicontinuousOn_centeredPhiDiv {n : ℕ} {φ : ℝ → ℝ}
    (hlsc : LowerSemicontinuousOn φ (Set.Ici (0 : ℝ))) :
    LowerSemicontinuousOn (centeredPhiDiv (n := n) φ) {μ : Fin n → ℝ | ∀ i, 0 ≤ μ i} := by
  refine lowerSemicontinuousOn_finset_sum fun i _ ↦ ?_
  intro μ hμ b hb
  rcases eq_or_lt_of_le (Nat.cast_nonneg n : (0 : ℝ) ≤ n) with hn0 | hn_pos
  · have hn0' : n = 0 := by exact_mod_cast hn0.symm
    subst hn0'
    exact Fin.elim0 i
  · have hb' : (n : ℝ) * b < φ ((n : ℝ) * μ i) := by
      have hb0 : b < φ ((n : ℝ) * μ i) / (n : ℝ) := hb
      rw [mul_comm]
      exact (lt_div_iff₀ hn_pos).mp hb0
    have hl := hlsc ((n : ℝ) * μ i) (mul_nonneg (Nat.cast_nonneg n) (hμ i)) ((n : ℝ) * b) hb'
    have hmaps : Tendsto (fun ν : Fin n → ℝ ↦ (n : ℝ) * ν i)
        (𝓝[{μ : Fin n → ℝ | ∀ j, 0 ≤ μ j}] μ) (𝓝[Set.Ici 0] ((n : ℝ) * μ i)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_const.mul (continuous_apply i)).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with ν hν
      exact mul_nonneg (Nat.cast_nonneg n) (hν i)
    filter_upwards [hl.filter_mono hmaps] with ν hν
    change b < φ ((n : ℝ) * ν i) / (n : ℝ)
    rw [lt_div_iff₀ hn_pos, mul_comm]
    exact hν

/-- When `φ` is lower semicontinuous on `[0, ∞)`, `phiDivergenceAmbiguity φ α` is closed and hence
compact. -/
theorem isCompact_phiDivergenceAmbiguity {n : ℕ} {φ : ℝ → ℝ}
    (hlsc : LowerSemicontinuousOn φ (Set.Ici (0 : ℝ))) (α : ℝ) :
    IsCompact (phiDivergenceAmbiguity (n := n) φ α) := by
  have hlsc_div := lowerSemicontinuousOn_centeredPhiDiv (n := n) hlsc
  rw [lowerSemicontinuousOn_iff_preimage_Iic] at hlsc_div
  obtain ⟨v, hv_closed, hv_eq⟩ := hlsc_div α
  have hsub : phiDivergenceAmbiguity (n := n) φ α = simplex n ∩ v := by
    ext μ
    have h1 : μ ∈ ({μ : Fin n → ℝ | ∀ i, 0 ≤ μ i} ∩ centeredPhiDiv φ ⁻¹' Set.Iic α) ↔
        μ ∈ ({μ : Fin n → ℝ | ∀ i, 0 ≤ μ i} ∩ v) :=
      Set.ext_iff.mp hv_eq μ
    constructor
    · intro hμ
      exact ⟨hμ.1, (h1.mp ⟨(mem_simplex_iff.mp hμ.1).1, hμ.2⟩).2⟩
    · intro ⟨hμs, hμv⟩
      exact ⟨hμs, (h1.mpr ⟨(mem_simplex_iff.mp hμs).1, hμv⟩).2⟩
  rw [hsub]
  exact (isCompact_simplex n).inter_right hv_closed

/-- For `m : ℕ`, `φ 1 = 0`, and `0 ≤ α`, `barycenter (m + 1) ∈ phiDivergenceAmbiguity φ α`. -/
theorem barycenter_mem_phiDivergenceAmbiguity {m : ℕ} {φ : ℝ → ℝ} (hφ1 : φ 1 = 0) {α : ℝ}
    (hα : 0 ≤ α) : barycenter (m + 1) ∈ phiDivergenceAmbiguity φ α :=
  ⟨barycenter_succ_mem_simplex m, by rw [centeredPhiDiv_barycenter_succ hφ1 m]; exact hα⟩

end DiscretePhiDivergence

/-! ### Nonnegative-domain convex conjugates -/

section PhiDivConjugate

/-- Extended-real nonnegative restriction of `φ` (`φ t` for `t ≥ 0` and `⊤` for `t < 0`). -/
def phiExt (φ : ℝ → ℝ) (t : ℝ) : EReal :=
  if 0 ≤ t then (φ t : EReal) else ⊤

/-- Nonnegative-domain convex conjugate $\phi^*(s) = \sup_{t \ge 0} \{t s - \phi(t)\}$. -/
def phiDivConjugate (φ : ℝ → ℝ) (s : ℝ) : EReal :=
  ⨆ t ∈ Set.Ici (0 : ℝ), ((t * s - φ t : ℝ) : EReal)

/-- Definitional unfolding of `phiDivConjugate`. -/
lemma phiDivConjugate_def (φ : ℝ → ℝ) (s : ℝ) :
    phiDivConjugate φ s = ⨆ t ∈ Set.Ici (0 : ℝ), ((t * s - φ t : ℝ) : EReal) := rfl

/-- `phiDivConjugate` coincides with `TauCeti.fenchelConjugate` of `phiExt φ` under
multiplication. -/
theorem phiDivConjugate_eq_fenchelConjugate (φ : ℝ → ℝ) (s : ℝ) :
    phiDivConjugate φ s = TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (phiExt φ) s := by
  rw [phiDivConjugate_def, TauCeti.fenchelConjugate_apply]
  apply le_antisymm
  · refine iSup₂_le fun t ht ↦ le_iSup_of_le t ?_
    have ht0 : 0 ≤ t := ht
    simp [phiExt, ht0, EReal.coe_sub]
  · refine iSup_le fun t ↦ ?_
    by_cases ht : 0 ≤ t
    · refine le_iSup₂_of_le t ht ?_
      simp [phiExt, ht, EReal.coe_sub]
    · simp [phiExt, ht]

/-- Explicit lower bound `(t * s - φ t : EReal) ≤ phiDivConjugate φ s` for `0 ≤ t`. -/
lemma coe_sub_le_phiDivConjugate (φ : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) (s : ℝ) :
    ((t * s - φ t : ℝ) : EReal) ≤ phiDivConjugate φ s :=
  le_iSup₂_of_le t ht le_rfl

/-- `phiDivConjugate φ s` is never `⊥` (`≥ s - φ 1`). -/
lemma phiDivConjugate_ne_bot (φ : ℝ → ℝ) (s : ℝ) : phiDivConjugate φ s ≠ ⊥ := by
  have hle : ((s - φ 1 : ℝ) : EReal) ≤ phiDivConjugate φ s := by
    simpa using coe_sub_le_phiDivConjugate φ zero_le_one s
  exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hle

/-- Exact conjugate of the total-variation generator `t ↦ |t - 1|` (`intro.tex`, line 101):
equals `max (-1) s` for `s ≤ 1` and `⊤` for `1 < s`. -/
theorem phiDivConjugate_abs_sub_one (s : ℝ) :
    phiDivConjugate (fun t ↦ |t - 1|) s = if s ≤ 1 then ((max (-1 : ℝ) s : ℝ) : EReal) else ⊤ := by
  by_cases hs : s ≤ 1
  · rw [ite_eq_left hs]
    apply le_antisymm
    · refine iSup₂_le fun t ht ↦ EReal.coe_le_coe_iff.mpr ?_
      change t * s - |t - 1| ≤ max (-1) s
      by_cases ht1 : t ≤ 1
      · rw [abs_of_nonpos (sub_nonpos.mpr ht1)]
        have hlin : t * s - -(t - 1) = (1 - t) * (-1) + t * s := by ring
        rw [hlin]
        calc (1 - t) * (-1) + t * s
            ≤ (1 - t) * max (-1) s + t * max (-1) s :=
              add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr ht1))
                (mul_le_mul_of_nonneg_left (le_max_right _ _) ht)
          _ = max (-1) s := by ring
      · rw [abs_of_nonneg (sub_nonneg.mpr (not_le.mp ht1).le)]
        have hprod : (t - 1) * (s - 1) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (not_le.mp ht1).le) (sub_nonpos.mpr hs)
        have hmax : s ≤ max (-1) s := le_max_right _ _
        linarith
    · have h1 : ((-1 : ℝ) : EReal) ≤ phiDivConjugate (fun t ↦ |t - 1|) s :=
        (by simp : ((-1 : ℝ) : EReal) = ((0 * s - |(0 : ℝ) - 1| : ℝ) : EReal)).trans_le
          (coe_sub_le_phiDivConjugate (fun t ↦ |t - 1|) le_rfl s)
      have h2 : (s : EReal) ≤ phiDivConjugate (fun t ↦ |t - 1|) s :=
        (by simp : (s : EReal) = ((1 * s - |(1 : ℝ) - 1| : ℝ) : EReal)).trans_le
          (coe_sub_le_phiDivConjugate (fun t ↦ |t - 1|) zero_le_one s)
      rcases le_total (-1 : ℝ) s with hle | hle
      · simpa [max_eq_right hle] using h2
      · simpa [max_eq_left hle] using h1
  · rw [ite_eq_right hs]
    cases h : phiDivConjugate (fun t ↦ |t - 1|) s with
    | bot => exact absurd h (phiDivConjugate_ne_bot _ s)
    | top => rfl
    | coe r =>
      have hs1 : 0 < s - 1 := sub_pos.mpr (not_le.mp hs)
      let t : ℝ := max 1 ((r + 2) / (s - 1))
      have ht1 : 1 ≤ t := le_max_left _ _
      have ht_nonneg : 0 ≤ t := zero_le_one.trans ht1
      have hr_lt : r < t * s - |t - 1| := by
        rw [abs_of_nonneg (sub_nonneg.mpr ht1)]
        have hm : (r + 2) / (s - 1) ≤ t := le_max_right _ _
        have hmul := (div_le_iff₀ hs1).mp hm
        linarith
      have hle : ((t * s - |t - 1| : ℝ) : EReal) ≤ (r : EReal) :=
        (coe_sub_le_phiDivConjugate (fun u ↦ |u - 1|) ht_nonneg s).trans_eq h
      exact absurd (EReal.coe_le_coe_iff.mp hle) (not_le_of_gt hr_lt)

/-- Exact conjugate of the Kullback–Leibler generator `InformationTheory.klFun` (`intro.tex`,
line 102): equals `Real.exp s - 1` for all `s : ℝ`. -/
theorem phiDivConjugate_klFun (s : ℝ) :
    phiDivConjugate InformationTheory.klFun s = ((Real.exp s - 1 : ℝ) : EReal) := by
  apply le_antisymm
  · refine iSup₂_le fun t ht ↦ EReal.coe_le_coe_iff.mpr ?_
    rw [InformationTheory.klFun_apply]
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp only [zero_mul, log_zero, mul_zero, sub_zero, zero_sub]
      linarith [Real.exp_pos s]
    · have hlog : s - Real.log t ≤ Real.exp s / t - 1 := by
        have h := Real.add_one_le_exp (s - Real.log t)
        rw [Real.exp_sub, Real.exp_log ht_pos] at h
        linarith
      have hmul : t * (s - Real.log t) ≤ t * (Real.exp s / t - 1) :=
        mul_le_mul_of_nonneg_left hlog ht_pos.le
      have hleft : t * (s - Real.log t) = t * s - t * Real.log t := by ring
      have hright : t * (Real.exp s / t - 1) = Real.exp s - t := by field_simp [ht_pos.ne']
      linarith
  · have hexp_nonneg : 0 ≤ Real.exp s := (Real.exp_pos s).le
    refine (le_of_eq ?_).trans (coe_sub_le_phiDivConjugate InformationTheory.klFun hexp_nonneg s)
    congr 1
    rw [InformationTheory.klFun_apply, Real.log_exp]
    ring

end PhiDivConjugate

end Papers.arxiv_2303_09196
