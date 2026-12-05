module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salar Fattahi, Andres Gomez, "Solution Path
   of Time-varying Markov Random Fields with Discrete Regularization", arXiv:2307.13750,
   https://arxiv.org/abs/2307.13750. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2307_13750.StatisticalFoundation

import PaperLib.Probability.Concentration.BoundedMomentsMGF
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Probability.Moments.SubGaussian

/-!
# Discrete Markov Random Fields and Tree-Reweighted Backward Mapping

Formalizes the discrete Markov random field exponential family (`dmrf`, Section 2) and Section
6.2 of Salar Fattahi and Andrés Gómez, *"Solution Path of Time-varying Markov Random Fields with
Discrete Regularization"* (`arXiv:2307.13750v1`).

## Main declarations

- `DMRFEdge`, `DMRFIndex`, `dmrfStat`, `dmrfLogPartition`, `sum_expFamilyDensity_dmrf`,
  `dmrfPMF`, `dmrfMeasure`, `meanParam_dmrfStat_eq`: DMRF exponential-family carrier and marginal
  moments.
- `dmrf_empiricalMean_tail_bound`, `dmrf_hasExpTailBound`: Hoeffding exponential tail bound
  (Lemma 11).
- `dmrfTRWBackward`, `HasDMRFMarginalLowerBound`, `dmrfTRWBackward_isLocallyLipschitz`,
  `dmrf_backward_mapping_deviation`: tree-reweighted backward mapping and deviation bound
  (Assumption 3, Lemmas 12–13).
- `dmrfRadius`, `dmrf_sample_complexity_error`, `dmrf_sample_complexity_smooth`,
  `dmrf_sample_complexity_sparse`, `uniformDMRFParam`, `dmrf_sample_complexity_nonvacuous`:
  Theorem 4 sample complexity and uniform DMRF witness on `Fin 2` and `Bool` ($p = 12$).

## Source correspondence

- Equation `dmrf` (`main_arXiv.tex:305`) -> `dmrfStat`, `dmrfLogPartition`, `dmrfMeasure`.
- Lemma 11 (`main_arXiv.tex:906-908`) -> `dmrf_empiricalMean_tail_bound`, `dmrf_hasExpTailBound`.
- Equation `eq_tre`, Assumption `asp_lb`, Lemma `lem_dmrf_lip` (`main_arXiv.tex:915-938`) ->
  `dmrfTRWBackward`, `HasDMRFMarginalLowerBound`, `dmrfTRWBackward_isLocallyLipschitz`.
- Lemma `lem_dmrf_backward_dev` (`main_arXiv.tex:966-971`) -> `dmrf_backward_mapping_deviation`.
- Theorem `thm_dmrf_sample` (`main_arXiv.tex:986-1005`) -> `dmrf_sample_complexity_error`,
  `dmrf_sample_complexity_smooth`, `dmrf_sample_complexity_sparse`.
-/

@[expose] public section

namespace Papers.arxiv_2307_13750

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal ENNReal

/-! ### Section 2: Discrete MRF exponential family carrier (`\eqref{dmrf}`) -/

/-- Ordered pairs of distinct nodes $(i, j)$ with $i \ne j$ in a discrete Markov random field. -/
abbrev DMRFEdge (V : Type*) := {e : V × V // e.1 ≠ e.2}

/-- Canonical parameter and sufficient-statistic index type for `\eqref{dmrf}`. -/
abbrev DMRFIndex (V K_set : Type*) := (V × K_set) ⊕ (DMRFEdge V × K_set × K_set)

section Carrier
variable {V K_set : Type*}

/-- Configuration-space event associated with a DMRF sufficient-statistic index. -/
def dmrfEvent : DMRFIndex V K_set → Set (V → K_set)
  | Sum.inl (i, k) => {x | x i = k}
  | Sum.inr (e, k, l) => {x | x e.1.1 = k ∧ x e.1.2 = l}
@[simp] lemma dmrfEvent_inl (i : V) (k : K_set) :
    dmrfEvent (Sum.inl (i, k) : DMRFIndex V K_set) = {x | x i = k} := rfl
@[simp] lemma dmrfEvent_inr (e : DMRFEdge V) (k l : K_set) :
    dmrfEvent (Sum.inr (e, k, l) : DMRFIndex V K_set) = {x | x e.1.1 = k ∧ x e.1.2 = l} := rfl

/-- Indicator sufficient statistics $\phi(x)$ for `\eqref{dmrf}` (`main_arXiv.tex:305`). -/
noncomputable def dmrfStat (x : V → K_set) (ϕ : DMRFIndex V K_set) : ℝ :=
  (dmrfEvent ϕ).indicator 1 x
lemma dmrfStat_def (x : V → K_set) (ϕ : DMRFIndex V K_set) :
    dmrfStat x ϕ = (dmrfEvent ϕ).indicator 1 x := rfl
lemma dmrfStat_mem_Icc (x : V → K_set) (ϕ : DMRFIndex V K_set) :
    dmrfStat x ϕ ∈ Set.Icc (0 : ℝ) 1 := by by_cases hx : x ∈ dmrfEvent ϕ <;> simp [dmrfStat, hx]

/-- Discrete log-partition $A(\theta) = \log \sum_x \exp(\langle \theta, \phi(x)\rangle)$. -/
noncomputable def dmrfLogPartition [Fintype V] [DecidableEq V] [Fintype K_set]
    (θ : DMRFIndex V K_set → ℝ) : ℝ :=
  Real.log (∑ x : V → K_set, Real.exp (∑ ϕ : DMRFIndex V K_set, θ ϕ * dmrfStat x ϕ))
lemma dmrfLogPartition_def [Fintype V] [DecidableEq V] [Fintype K_set]
    (θ : DMRFIndex V K_set → ℝ) : dmrfLogPartition θ =
      Real.log (∑ x : V → K_set, Real.exp (∑ ϕ : DMRFIndex V K_set, θ ϕ * dmrfStat x ϕ)) := rfl

section FiniteGibbs
variable [Fintype V] [DecidableEq V] [Fintype K_set] [Nonempty K_set]

/-- The discrete MRF Gibbs density sums to $1$ over $V \to K_{\mathrm{set}}$. -/
theorem sum_expFamilyDensity_dmrf (θ : DMRFIndex V K_set → ℝ) :
    (∑ x : V → K_set, expFamilyDensity dmrfStat dmrfLogPartition θ x) = 1 := by
  set Z : ℝ := ∑ x : V → K_set, Real.exp (∑ ϕ : DMRFIndex V K_set, θ ϕ * dmrfStat x ϕ)
  have hZ : 0 < Z := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have ht : ∀ x, expFamilyDensity dmrfStat dmrfLogPartition θ x =
      Real.exp (∑ ϕ, θ ϕ * dmrfStat x ϕ) / Z := fun x ↦ by
    rw [expFamilyDensity_def, Real.exp_sub, dmrfLogPartition, Real.exp_log hZ]
  simp_rw [ht, ← Finset.sum_div]; exact div_self hZ.ne'

/-- Gibbs probability mass function of a discrete MRF (`\eqref{dmrf}`). -/
noncomputable def dmrfPMF (θ : DMRFIndex V K_set → ℝ) : PMF (V → K_set) :=
  PMF.ofFintype (fun x ↦ ENNReal.ofReal (expFamilyDensity dmrfStat dmrfLogPartition θ x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ expFamilyDensity_nonneg _ _ θ x,
      sum_expFamilyDensity_dmrf θ, ENNReal.ofReal_one])
@[simp] lemma dmrfPMF_apply (θ : DMRFIndex V K_set → ℝ) (x : V → K_set) :
    dmrfPMF θ x = ENNReal.ofReal (expFamilyDensity dmrfStat dmrfLogPartition θ x) :=
  PMF.ofFintype_apply _ x

/-- Probability measure on $V \to K_{\mathrm{set}}$ induced by `dmrfPMF θ` (`\eqref{dmrf}`). -/
noncomputable def dmrfMeasure [MeasurableSpace (V → K_set)] (θ : DMRFIndex V K_set → ℝ) :
    Measure (V → K_set) := (dmrfPMF θ).toMeasure
lemma dmrfMeasure_def [MeasurableSpace (V → K_set)] (θ : DMRFIndex V K_set → ℝ) :
    dmrfMeasure θ = (dmrfPMF θ).toMeasure := rfl
instance isProbabilityMeasure_dmrfMeasure [MeasurableSpace (V → K_set)]
    (θ : DMRFIndex V K_set → ℝ) : IsProbabilityMeasure (dmrfMeasure θ) :=
  PMF.toMeasure.isProbabilityMeasure (dmrfPMF θ)
@[simp] theorem dmrfMeasure_real_singleton [MeasurableSpace (V → K_set)]
    [MeasurableSingletonClass (V → K_set)] (θ : DMRFIndex V K_set → ℝ) (x : V → K_set) :
    (dmrfMeasure θ).real {x} = expFamilyDensity dmrfStat dmrfLogPartition θ x := by
  rw [measureReal_def, dmrfMeasure, (dmrfPMF θ).toMeasure_apply_singleton x
    (measurableSet_singleton x), dmrfPMF_apply,
    ENNReal.toReal_ofReal (expFamilyDensity_nonneg _ _ θ x)]
end FiniteGibbs

section Marginals
variable [Finite V] [Finite K_set] [MeasurableSpace (V → K_set)]
  [MeasurableSingletonClass (V → K_set)] (P : Measure (V → K_set))

/-- Population mean parameter of `dmrfStat` equals event probability `P.real (dmrfEvent ϕ)`. -/
theorem meanParam_dmrfStat_eq (ϕ : DMRFIndex V K_set) :
    meanParam P dmrfStat ϕ = P.real (dmrfEvent ϕ) := by
  rw [meanParam_apply]; exact integral_indicator_one (dmrfEvent ϕ).toFinite.measurableSet
theorem meanParam_dmrfStat_inl (i : V) (k : K_set) :
    meanParam P dmrfStat (Sum.inl (i, k)) = P.real {x | x i = k} :=
  meanParam_dmrfStat_eq P (Sum.inl (i, k))
theorem meanParam_dmrfStat_inr (e : DMRFEdge V) (k l : K_set) :
    meanParam P dmrfStat (Sum.inr (e, k, l)) = P.real {x | x e.1.1 = k ∧ x e.1.2 = l} :=
  meanParam_dmrfStat_eq P (Sum.inr (e, k, l))
end Marginals
end Carrier

/-! ### Section 6.2, Lemma 11: Hoeffding concentration for empirical DMRF marginals -/

section Hoeffding
variable {Ω V K_set : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Finite V] [Finite K_set]
  [MeasurableSpace (V → K_set)] [MeasurableSingletonClass (V → K_set)]

lemma aemeasurable_empiricalMean_dmrfStat {N : ℕ} {X : Fin N → Ω → (V → K_set)}
    (hX : ∀ s, AEMeasurable (X s) P) (ϕ : DMRFIndex V K_set) :
    AEMeasurable (fun ω ↦ empiricalMean dmrfStat (fun s ↦ X s ω) ϕ) P := by
  simp_rw [empiricalMean_apply]; exact (Finset.aemeasurable_fun_sum Finset.univ fun s _ ↦
    (measurable_of_finite (dmrfStat · ϕ)).comp_aemeasurable (hX s)).const_mul _

/-- Lemma 11(a) (`main_arXiv.tex:906-911`): Hoeffding tail bound for empirical DMRF marginals. -/
theorem dmrf_empiricalMean_tail_bound [IsProbabilityMeasure P] {μ : Measure (V → K_set)}
    {N : ℕ} (hN : 1 ≤ N) {X : Fin N → Ω → (V → K_set)}
    (hIndep : iIndepFun X P) (hLaw : ∀ s, HasLaw (X s) μ P) (ϕ : DMRFIndex V K_set)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    P.real {ω | δ ≤ |empiricalMean dmrfStat (fun s ↦ X s ω) ϕ - meanParam μ dmrfStat ϕ|} ≤
      2 * Real.exp (-2 * (N : ℝ) * δ ^ 2) := by
  let f : (V → K_set) → ℝ := (dmrfStat · ϕ)
  let g : (V → K_set) → ℝ := fun x ↦ f x - meanParam μ dmrfStat ϕ
  have hf : Measurable f := measurable_of_finite f
  have hc : ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) = (1 / 4 : ℝ≥0) := by ext; norm_num
  have hsub : ∀ s, HasSubgaussianMGF (fun ω ↦ g (X s ω)) (1 / 4 : ℝ≥0) P := fun s ↦ by
    have hm : ∫ ω, f (X s ω) ∂P = meanParam μ dmrfStat ϕ := by
      simpa [f, meanParam_apply, Function.comp_def] using
        (hLaw s).integral_comp hf.aestronglyMeasurable
    simpa only [Function.comp_apply, hm, hc] using hasSubgaussianMGF_of_mem_Icc (μ := P) (a := 0)
      (b := 1) (hf.comp_aemeasurable (hLaw s).aemeasurable)
      (ae_of_all P fun ω ↦ dmrfStat_mem_Icc (X s ω) ϕ)
  have havg := (HasSubgaussianMGF.sum_of_iIndepFun (s := Finset.univ)
    (hIndep.comp (fun _ ↦ g) fun _ ↦ hf.sub measurable_const) fun s _ ↦ hsub s).const_mul (N : ℝ)⁻¹
  have hN0 : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hfn : (fun ω ↦ (N : ℝ)⁻¹ * ∑ s : Fin N, (g ∘ X s) ω) =
      fun ω ↦ empiricalMean dmrfStat (fun s ↦ X s ω) ϕ - meanParam μ dmrfStat ϕ := by
    ext ω; simp only [Function.comp_apply, g, f, empiricalMean_apply, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hN0.ne']
  rw [hfn] at havg
  refine (havg.measureReal_abs_ge_le_two_mul_exp hδ).trans_eq ?_
  congr 2
  change -δ ^ 2 / (2 * (((N : ℝ)⁻¹) ^ 2 * ((∑ _s : Fin N, (1 / 4 : ℝ≥0) : ℝ≥0) : ℝ))) =
    -2 * (N : ℝ) * δ ^ 2
  push_cast; field_simp [hN0.ne']; simp; ring

/-- Lemma 11(b) (`main_arXiv.tex:906-911`): Assumption 1 holds with $c = 2$, $c' = 2$, any $v>0$. -/
theorem dmrf_hasExpTailBound [IsProbabilityMeasure P] {μ : Measure (V → K_set)}
    {N : ℕ} (hN : 1 ≤ N) {X : Fin N → Ω → (V → K_set)}
    (hIndep : iIndepFun X P) (hLaw : ∀ s, HasLaw (X s) μ P) {v : ℝ} (hv : 0 < v) :
    HasExpTailBound P N (fun ω ↦ empiricalMean dmrfStat (fun s ↦ X s ω))
      (meanParam μ dmrfStat) 2 2 v :=
  hasExpTailBound_iff.mpr ⟨two_pos, two_pos, hv, fun ϕ _ hδ _ ↦ by
    simpa using dmrf_empiricalMean_tail_bound hN hIndep hLaw ϕ hδ.le⟩
end Hoeffding

/-! ### Tree-reweighted backward mapping, Assumption 3, and Lemma 12 -/

/-- Tree-reweighted entropy backward mapping (`\eqref{eq_tre}`, `main_arXiv.tex:915-921`). -/
noncomputable def dmrfTRWBackward {V K_set : Type*} (ρ : DMRFEdge V → ℝ)
    (μ : DMRFIndex V K_set → ℝ) : DMRFIndex V K_set → ℝ
  | Sum.inl (i, k) => Real.log (μ (Sum.inl (i, k)))
  | Sum.inr (e, k, l) =>
      ρ e * Real.log (μ (Sum.inr (e, k, l)) / (μ (Sum.inl (e.1.1, k)) * μ (Sum.inl (e.1.2, l))))
@[simp] lemma dmrfTRWBackward_inl {V K_set : Type*} (ρ : DMRFEdge V → ℝ)
    (μ : DMRFIndex V K_set → ℝ) (i : V) (k : K_set) :
    dmrfTRWBackward ρ μ (Sum.inl (i, k)) = Real.log (μ (Sum.inl (i, k))) := rfl
@[simp] lemma dmrfTRWBackward_inr {V K_set : Type*} (ρ : DMRFEdge V → ℝ)
    (μ : DMRFIndex V K_set → ℝ) (e : DMRFEdge V) (k l : K_set) :
    dmrfTRWBackward ρ μ (Sum.inr (e, k, l)) = ρ e * Real.log
      (μ (Sum.inr (e, k, l)) / (μ (Sum.inl (e.1.1, k)) * μ (Sum.inl (e.1.2, l)))) := rfl

/-- Assumption 3 (`asp_lb`, `main_arXiv.tex:928-934`): uniform marginal lower bound $\mu_{\min}$. -/
def HasDMRFMarginalLowerBound {V K_set : Type*} (μMin : ℝ) (μStar : DMRFIndex V K_set → ℝ) : Prop :=
  0 < μMin ∧ ∀ ϕ, μMin ≤ μStar ϕ
@[simp] lemma hasDMRFMarginalLowerBound_iff {V K_set : Type*} {μMin : ℝ}
    {μStar : DMRFIndex V K_set → ℝ} :
    HasDMRFMarginalLowerBound μMin μStar ↔ 0 < μMin ∧ ∀ ϕ, μMin ≤ μStar ϕ := Iff.rfl

/-- Every $\mu$ within $\mu_{\min}/2$ of $\mu^\star$ satisfies $0 < \mu_{\min}/2 \le \mu_\phi$. -/
lemma dmrf_half_le_of_norm_sub_le {V K_set : Type*} [Fintype V] [DecidableEq V] [Fintype K_set]
    {μMin : ℝ} {μStar μ : DMRFIndex V K_set → ℝ} (hLB : HasDMRFMarginalLowerBound μMin μStar)
    (hμ : ‖μ - μStar‖ ≤ μMin / 2) (ϕ : DMRFIndex V K_set) : 0 < μMin / 2 ∧ μMin / 2 ≤ μ ϕ := by
  have hc : |μ ϕ - μStar ϕ| ≤ μMin / 2 := (norm_le_pi_norm (μ - μStar) ϕ).trans hμ
  exact ⟨half_pos hLB.1, by linarith [(abs_le.mp hc).1, hLB.2 ϕ]⟩

private lemma abs_log_sub_log_le {m a b : ℝ} (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b) :
    |Real.log a - Real.log b| ≤ (1 / m) * |a - b| := by
  have aux {x y} (hx : m ≤ x) (hy : m ≤ y) (hyx : y ≤ x) :
      |Real.log x - Real.log y| ≤ (1 / m) * |x - y| := by
    have hy0 : 0 < y := lt_of_lt_of_le hm hy
    have hx0 : 0 < x := lt_of_lt_of_le hm hx
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hy0 hyx)),
      abs_of_nonneg (sub_nonneg.mpr hyx), ← Real.log_div hx0.ne' hy0.ne']
    exact (Real.log_le_sub_one_of_pos (div_pos hx0 hy0)).trans
      ((by field_simp [hy0.ne'] : x / y - 1 = (x - y) / y).trans_le
        ((div_le_div_of_nonneg_left (sub_nonneg.mpr hyx) hm hy).trans_eq (by ring)))
  rcases le_total b a with hba | hab
  · exact aux ha hb hba
  · rw [abs_sub_comm (Real.log a), abs_sub_comm a]; exact aux hb ha hab

private lemma abs_sub_three_le {a₁ a₂ a₃ b₁ b₂ b₃ B : ℝ}
    (h₁ : |a₁ - b₁| ≤ B) (h₂ : |a₂ - b₂| ≤ B) (h₃ : |a₃ - b₃| ≤ B) :
    |(a₁ - a₂ - a₃) - (b₁ - b₂ - b₃)| ≤ 3 * B := by
  rw [show (a₁ - a₂ - a₃) - (b₁ - b₂ - b₃) = (a₁ - b₁) - (a₂ - b₂) - (a₃ - b₃) by ring]
  linarith [abs_sub (a₁ - b₁) (a₂ - b₂), abs_sub ((a₁ - b₁) - (a₂ - b₂)) (a₃ - b₃)]

private lemma dmrfTRWBackward_sub_le_of_log_bound {V K_set : Type*} {ρ : DMRFEdge V → ℝ}
    (hρ : ∀ e, 0 ≤ ρ e ∧ ρ e ≤ 1) {μ μ' : DMRFIndex V K_set → ℝ} (hμ : ∀ ϕ, 0 < μ ϕ)
    (hμ' : ∀ ϕ, 0 < μ' ϕ) {B : ℝ} (hB : 0 ≤ B)
    (hlog : ∀ ϕ, |Real.log (μ ϕ) - Real.log (μ' ϕ)| ≤ B) (ϕ : DMRFIndex V K_set) :
    |dmrfTRWBackward ρ μ ϕ - dmrfTRWBackward ρ μ' ϕ| ≤ 3 * B := by
  rcases ϕ with ⟨i, k⟩ | ⟨e, k, l⟩
  · simpa using (hlog (Sum.inl (i, k))).trans (by linarith)
  · simp only [dmrfTRWBackward_inr]
    have hsp (ν : DMRFIndex V K_set → ℝ) (hν : ∀ ψ, 0 < ν ψ) :
        Real.log (ν (Sum.inr (e, k, l)) / (ν (Sum.inl (e.1.1, k)) * ν (Sum.inl (e.1.2, l)))) =
          Real.log (ν (Sum.inr (e, k, l))) - Real.log (ν (Sum.inl (e.1.1, k))) -
            Real.log (ν (Sum.inl (e.1.2, l))) := by
      rw [Real.log_div (hν _).ne' (mul_pos (hν _) (hν _)).ne',
        Real.log_mul (hν _).ne' (hν _).ne']; ring
    rw [hsp μ hμ, hsp μ' hμ', ← mul_sub, abs_mul, abs_of_nonneg (hρ e).1]
    nlinarith [(hρ e).2, abs_nonneg ((Real.log (μ (Sum.inr (e, k, l))) -
        Real.log (μ (Sum.inl (e.1.1, k))) - Real.log (μ (Sum.inl (e.1.2, l)))) -
      (Real.log (μ' (Sum.inr (e, k, l))) - Real.log (μ' (Sum.inl (e.1.1, k))) -
        Real.log (μ' (Sum.inl (e.1.2, l))))), abs_sub_three_le (hlog (Sum.inr (e, k, l)))
      (hlog (Sum.inl (e.1.1, k))) (hlog (Sum.inl (e.1.2, l)))]

/-- Lemma 12 (`lem_dmrf_lip`, `main_arXiv.tex:936-963`): under Assumption 3, `dmrfTRWBackward ρ`
is $(6 / \mu_{\min}, \mu_{\min} / 2)$-locally Lipschitz around $\mu^\star$. -/
theorem dmrfTRWBackward_isLocallyLipschitz {V K_set : Type*} [Fintype V] [DecidableEq V]
    [Fintype K_set] {μMin : ℝ} {μStar : DMRFIndex V K_set → ℝ} {ρ : DMRFEdge V → ℝ}
    (hLB : HasDMRFMarginalLowerBound μMin μStar) (hρ : ∀ e, 0 ≤ ρ e ∧ ρ e ≤ 1) :
    IsLocallyLipschitzBackMap Set.univ μStar (6 / μMin) (μMin / 2) (dmrfTRWBackward ρ) := by
  have hm : 0 < μMin := hLB.1
  refine isLocallyLipschitzBackMap_iff.mpr ⟨div_pos (by norm_num) hm, half_pos hm,
    fun μ _ hμ μ' _ hμ' ↦ (pi_norm_le_iff_of_nonneg
      (mul_nonneg (div_nonneg (by norm_num) hm.le) (norm_nonneg _))).mpr fun ϕ ↦ ?_⟩
  have hlog (ψ) : |Real.log (μ ψ) - Real.log (μ' ψ)| ≤ (2 / μMin) * ‖μ - μ'‖ :=
    (abs_log_sub_log_le (half_pos hm) (dmrf_half_le_of_norm_sub_le hLB hμ ψ).2
      (dmrf_half_le_of_norm_sub_le hLB hμ' ψ).2).trans
      ((by ring : (1 / (μMin / 2)) * |μ ψ - μ' ψ| = (2 / μMin) * |μ ψ - μ' ψ|).trans_le
        (mul_le_mul_of_nonneg_left (norm_le_pi_norm (μ - μ') ψ) (div_nonneg (by norm_num) hm.le)))
  have h3 := dmrfTRWBackward_sub_le_of_log_bound hρ
    (fun ψ ↦ lt_of_lt_of_le (half_pos hm) (dmrf_half_le_of_norm_sub_le hLB hμ ψ).2)
    (fun ψ ↦ lt_of_lt_of_le (half_pos hm) (dmrf_half_le_of_norm_sub_le hLB hμ' ψ).2)
    (mul_nonneg (div_nonneg (by norm_num) hm.le) (norm_nonneg _)) hlog ϕ
  rw [Pi.sub_apply, Real.norm_eq_abs]; exact h3.trans_eq (by ring)

/-! ### Lemma 13: Exact non-asymptotic DMRF backward-mapping deviation -/

private lemma five_halves_le_exp_one : (5 / 2 : ℝ) ≤ Real.exp 1 := by
  have h := pow_le_pow_left₀ (by norm_num) (Real.add_one_le_exp (1 / 6 : ℝ)) 6
  rw [← Real.exp_nat_mul] at h; norm_num at h; linarith

private lemma abs_log_one_add_le {x : ℝ} (hx : |x| ≤ 3 / 5) :
    |Real.log (1 + x)| ≤ (5 / 3) * |x| := by
  have hx_b := abs_le.mp hx
  rcases le_or_gt 0 x with hx_nn | hx_neg
  · rw [abs_of_nonneg (Real.log_nonneg (by linarith)), abs_of_nonneg hx_nn]
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + x)]
  · set s : ℝ := -x
    have h1ms : 0 < 1 - s := by linarith
    rw [show 1 + x = 1 - s by ring, abs_of_nonpos (Real.log_nonpos h1ms.le (by linarith)),
      abs_of_neg hx_neg]
    have hp : Real.exp (-1 : ℝ) * Real.exp 1 = 1 := by rw [← Real.exp_add]; norm_num
    have hexp_m1 : Real.exp (-1 : ℝ) ≤ 2 / 5 := by
      nlinarith [five_halves_le_exp_one, Real.exp_pos (-1 : ℝ)]
    have hc := convexOn_exp.2 (Set.mem_univ (-1 : ℝ)) (Set.mem_univ (0 : ℝ))
      (show 0 ≤ (5 / 3) * s by linarith) (show 0 ≤ 1 - (5 / 3) * s by linarith) (by ring)
    simp only [smul_eq_mul, mul_neg, mul_one, mul_zero, add_zero, Real.exp_zero] at hc
    linarith [(Real.le_log_iff_exp_le h1ms).mpr (by nlinarith : Real.exp (-(5 / 3 * s)) ≤ 1 - s)]

private lemma measureReal_compl_ge_of_union_le {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype ι] {bad : ι → Set Ω} {target : Set Ω} {b : ℝ}
    (hmeas : ∀ i, NullMeasurableSet (bad i) P) (hb : ∀ i, P.real (bad i) ≤ b)
    (hsub : (⋃ i, bad i)ᶜ ⊆ target) : 1 - (Fintype.card ι : ℝ) * b ≤ P.real target := by
  have hu : P.real (⋃ i, bad i) ≤ (Fintype.card ι : ℝ) * b := by
    rw [measureReal_def]
    exact ((ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top P _)
      (measure_iUnion_fintype_le P bad)).trans_eq
        (ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P _)).trans
      ((Finset.sum_le_sum fun i _ ↦ hb i).trans_eq (by simp))
  have hc : P.real (⋃ i, bad i)ᶜ = 1 - P.real (⋃ i, bad i) := by
    rw [measureReal_def, measure_compl₀ (NullMeasurableSet.iUnion hmeas) (measure_ne_top P _),
      measure_univ, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one,
      ← measureReal_def]
  linarith [measureReal_mono hsub (measure_ne_top P _)]

section Deviation
variable {Ω V K_set : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Fintype V] [DecidableEq V] [Fintype K_set] [MeasurableSpace (V → K_set)]
  [MeasurableSingletonClass (V → K_set)] {μ : Measure (V → K_set)}
  {N : ℕ} {X : Fin N → Ω → (V → K_set)} {θStar : DMRFIndex V K_set → ℝ}
  {ρ : DMRFEdge V → ℝ} {μMin : ℝ}

private lemma dmrf_coord_bad_event (hp : 2 ≤ Fintype.card (DMRFIndex V K_set))
    (hIndep : iIndepFun X P) (hLaw : ∀ s, HasLaw (X s) μ P)
    (hLB : HasDMRFMarginalLowerBound μMin (meanParam μ dmrfStat)) (hρ : ∀ e, 0 ≤ ρ e ∧ ρ e ≤ 1)
    (hN : (16 / μMin ^ 2) * Real.log (Fintype.card (DMRFIndex V K_set)) ≤ (N : ℝ)) :
    ∃ bad : DMRFIndex V K_set → Set Ω, (∀ ϕ, NullMeasurableSet (bad ϕ) P) ∧
      (∀ ϕ, P.real (bad ϕ) ≤ 2 * (Fintype.card (DMRFIndex V K_set) : ℝ) ^ (-9 : ℝ)) ∧
      (⋃ ϕ, bad ϕ)ᶜ ⊆ {ω | (∀ ϕ, 0 < empiricalMean dmrfStat (fun s ↦ X s ω) ϕ) ∧
        ‖θStar - dmrfTRWBackward ρ (empiricalMean dmrfStat (fun s ↦ X s ω))‖ ≤
          backwardApproxBias θStar (dmrfTRWBackward ρ) (meanParam μ dmrfStat) +
            (12 / μMin) * Real.sqrt (Real.log (Fintype.card (DMRFIndex V K_set)) / (N : ℝ))} := by
  set p : ℝ := (Fintype.card (DMRFIndex V K_set) : ℝ)
  set μStar := meanParam μ dmrfStat
  let μHat : Ω → DMRFIndex V K_set → ℝ := fun ω ↦ empiricalMean dmrfStat (fun s ↦ X s ω)
  have hm : 0 < μMin := hLB.1
  have hp2 : (2 : ℝ) ≤ p := Nat.ofNat_le_cast.mpr hp
  have hlog : 0 < Real.log p := Real.log_pos (by linarith)
  have hN0 : 0 < (N : ℝ) :=
    lt_of_lt_of_le (mul_pos (div_pos (by norm_num) (sq_pos_of_pos hm)) hlog) hN
  set u : ℝ := (12 / (5 * μMin)) * Real.sqrt (Real.log p / (N : ℝ))
  have hu0 : 0 < u :=
    mul_pos (div_pos (by norm_num) (by positivity)) (Real.sqrt_pos.mpr (div_pos hlog hN0))
  have hu_le : u ≤ 3 / 5 := by
    have hdiv : Real.log p / (N : ℝ) ≤ (μMin / 4) ^ 2 := by
      rw [div_le_iff₀ hN0]; linarith [mul_le_mul_of_nonneg_left hN (sq_nonneg (μMin / 4)),
        show (μMin / 4) ^ 2 * ((16 / μMin ^ 2) * Real.log p) = Real.log p by
          field_simp [hm.ne']; ring]
    exact (mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hdiv).trans_eq
      (Real.sqrt_sq (by positivity))) (by positivity)).trans_eq (by field_simp [hm.ne']; ring)
  refine ⟨fun ϕ ↦ {ω | u * μStar ϕ ≤ |μHat ω ϕ - μStar ϕ|}, fun ϕ ↦
    ((aemeasurable_empiricalMean_dmrfStat (fun s ↦ (hLaw s).aemeasurable) ϕ).sub_const
      (μStar ϕ)).norm.nullMeasurable measurableSet_Ici, fun ϕ ↦ ?_, fun ω hω ↦ ?_⟩
  · have hsq : 2 * (N : ℝ) * (u * μMin) ^ 2 = (288 / 25) * Real.log p := by
      have : (u * μMin) ^ 2 = (12 / 5) ^ 2 * (Real.log p / N) := by
        dsimp [u]; rw [mul_right_comm, div_mul_eq_mul_div, mul_pow,
          Real.sq_sqrt (div_pos hlog hN0).le]; field_simp [hm.ne']
      rw [this]; field_simp [hN0.ne']; ring
    have huμ : (u * μMin) ^ 2 ≤ (u * μStar ϕ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (hLB.2 ϕ) hu0.le) 2
    refine (dmrf_empiricalMean_tail_bound (Nat.cast_pos.mp hN0) hIndep hLaw ϕ
      (mul_nonneg hu0.le (hm.le.trans (hLB.2 ϕ)))).trans ?_
    rw [Real.rpow_def_of_pos (by linarith), show Real.log p * -9 = -9 * Real.log p by ring]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) zero_le_two
  · simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists, Set.mem_ofPred_eq, not_le] at hω
    have hμS (ϕ) : 0 < μStar ϕ := lt_of_lt_of_le hm (hLB.2 ϕ)
    have hμH (ϕ) : 0 < μHat ω ϕ := by nlinarith [(abs_le.mp (hω ϕ).le).1, hμS ϕ, hu_le]
    have hlg (ϕ) : |Real.log (μHat ω ϕ) - Real.log (μStar ϕ)| ≤ (5 / 3) * u := by
      set x : ℝ := μHat ω ϕ / μStar ϕ - 1
      have hx : |x| ≤ u := by
        rw [show x = (μHat ω ϕ - μStar ϕ) / μStar ϕ by dsimp [x]; field_simp [(hμS ϕ).ne'],
          abs_div, abs_of_pos (hμS ϕ), div_le_iff₀ (hμS ϕ)]; exact (hω ϕ).le
      rw [← Real.log_div (hμH ϕ).ne' (hμS ϕ).ne', show μHat ω ϕ / μStar ϕ = 1 + x by ring]
      exact (abs_log_one_add_le (hx.trans hu_le)).trans (by gcongr)
    have hbk : ‖dmrfTRWBackward ρ (μHat ω) - dmrfTRWBackward ρ μStar‖ ≤ 5 * u :=
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun ϕ ↦ by
        have h3 := dmrfTRWBackward_sub_le_of_log_bound hρ hμH hμS (by positivity) hlg ϕ
        rw [Pi.sub_apply, Real.norm_eq_abs]; linarith
    have h5u : 5 * u = (12 / μMin) * Real.sqrt (Real.log p / (N : ℝ)) := by
      dsimp [u]; field_simp [hm.ne']
    have htri := norm_add_le (θStar - dmrfTRWBackward ρ μStar)
      (dmrfTRWBackward ρ μStar - dmrfTRWBackward ρ (μHat ω))
    rw [sub_add_sub_cancel, norm_sub_rev (dmrfTRWBackward ρ μStar)] at htri
    exact ⟨hμH, by rw [backwardApproxBias_def]; linarith⟩

/-- Lemma 13 (`lem_dmrf_backward_dev`, `main_arXiv.tex:966-971`): under Assumption 3 and
$N \ge (16 / \mu_{\min}^2) \log p$, with probability $\ge 1 - 2 p^{-8}$, all empirical marginals
are positive and $\|\theta^\star - \widetilde{F}^*_{\mathrm{trw}}(\widehat{\mu})\|_\infty \le
\Delta + (12 / \mu_{\min}) \sqrt{\log p / N}$. -/
theorem dmrf_backward_mapping_deviation (hp : 2 ≤ Fintype.card (DMRFIndex V K_set))
    (hIndep : iIndepFun X P) (hLaw : ∀ s, HasLaw (X s) μ P)
    (hLB : HasDMRFMarginalLowerBound μMin (meanParam μ dmrfStat)) (hρ : ∀ e, 0 ≤ ρ e ∧ ρ e ≤ 1)
    (hN : (16 / μMin ^ 2) * Real.log (Fintype.card (DMRFIndex V K_set)) ≤ (N : ℝ)) :
    1 - 2 * (Fintype.card (DMRFIndex V K_set) : ℝ) ^ (-8 : ℝ) ≤
      P.real {ω | (∀ ϕ, 0 < empiricalMean dmrfStat (fun s ↦ X s ω) ϕ) ∧
        ‖θStar - dmrfTRWBackward ρ (empiricalMean dmrfStat (fun s ↦ X s ω))‖ ≤
          backwardApproxBias θStar (dmrfTRWBackward ρ) (meanParam μ dmrfStat) +
            (12 / μMin) * Real.sqrt (Real.log (Fintype.card (DMRFIndex V K_set)) / (N : ℝ))} := by
  obtain ⟨bad, hmeas, hle, hsub⟩ := dmrf_coord_bad_event (θStar := θStar) hp hIndep hLaw hLB hρ hN
  have hp0 : (0 : ℝ) < Fintype.card (DMRFIndex V K_set) := Nat.cast_pos.mpr (by omega)
  refine (?_ : 1 - 2 * (Fintype.card (DMRFIndex V K_set) : ℝ) ^ (-8 : ℝ) =
    1 - (Fintype.card (DMRFIndex V K_set) : ℝ) *
      (2 * (Fintype.card (DMRFIndex V K_set) : ℝ) ^ (-9 : ℝ))).trans_le
    (measureReal_compl_ge_of_union_le hmeas hle hsub)
  rw [← mul_left_comm, ← Real.rpow_one_add' hp0.le (by norm_num)]; norm_num
end Deviation

/-! ### Section 6.2, Theorem 4: Sample complexity of time-varying DMRFs -/

private lemma minNonzeroMag_pos {ι : Type*} [Finite ι] (v : ι → ℝ) : 0 < minNonzeroMag v := by
  rw [← ENNReal.ofReal_zero, ofReal_lt_minNonzeroMag_iff]; exact fun _ hi ↦ abs_pos.mpr hi

private lemma minSparsistencySignal_pos {T : ℕ} {ι : Type*} [Finite ι]
    (θStar : Fin (T + 1) → ι → ℝ) (t : Fin (T + 1)) : 0 < minSparsistencySignal θStar t := by
  have h {f : Fin T → Fin (T + 1)} (hf : Function.Injective f) :
      0 < ⨅ (s : Fin T) (_ : f s = t), minNonzeroMag (θStar s.succ - θStar s.castSucc) / 2 := by
    by_cases hex : ∃ s, f s = t
    · obtain ⟨s₀, rfl⟩ := hex
      exact lt_of_lt_of_le (ENNReal.div_pos (b := 2)
        (minNonzeroMag_pos (θStar s₀.succ - θStar s₀.castSucc)).ne' ENNReal.ofNat_ne_top)
        (le_iInf₂ fun s hs ↦ by rw [hf hs])
    · push Not at hex; simp [hex]
  rw [minSparsistencySignal_def, lt_min_iff, lt_min_iff]
  exact ⟨minNonzeroMag_pos _, h (Fin.succ_injective T), h (Fin.castSucc_injective T)⟩

section Radius
variable {V K_set : Type*} [Fintype V] [DecidableEq V] [Fintype K_set] [Nonempty K_set]
  [MeasurableSpace (V → K_set)]

/-- Box radius $\lambda_t = \Delta_t + \frac{12}{\mu_{\min}} \sqrt{\frac{\log p}{N_t}}$ for
`(ProxGL)` on discrete MRFs (`main_arXiv.tex:969, 987`). -/
noncomputable def dmrfRadius (θStar : DMRFIndex V K_set → ℝ) (ρ : DMRFEdge V → ℝ)
    (μMin : ℝ) (N : ℕ) : ℝ :=
  backwardApproxBias θStar (dmrfTRWBackward ρ) (meanParam (dmrfMeasure θStar) dmrfStat) +
    (12 / μMin) * Real.sqrt (Real.log (Fintype.card (DMRFIndex V K_set)) / (N : ℝ))
lemma dmrfRadius_def (θStar : DMRFIndex V K_set → ℝ) (ρ : DMRFEdge V → ℝ)
    (μMin : ℝ) (N : ℕ) : dmrfRadius θStar ρ μMin N =
      backwardApproxBias θStar (dmrfTRWBackward ρ) (meanParam (dmrfMeasure θStar) dmrfStat) +
        (12 / μMin) * Real.sqrt (Real.log (Fintype.card (DMRFIndex V K_set)) / (N : ℝ)) := rfl

lemma dmrfRadius_nonneg (θStar : DMRFIndex V K_set → ℝ) (ρ : DMRFEdge V → ℝ)
    {μMin : ℝ} (hμMin : 0 < μMin) (N : ℕ) : 0 ≤ dmrfRadius θStar ρ μMin N :=
  add_nonneg (backwardApproxBias_nonneg _ _ _)
    (mul_nonneg (div_nonneg (by norm_num) hμMin.le) (Real.sqrt_nonneg _))

private lemma ofReal_two_mul_dmrfRadius_lt (hp : 2 ≤ Fintype.card (DMRFIndex V K_set))
    {θStar : DMRFIndex V K_set → ℝ} {ρ : DMRFEdge V → ℝ} {μMin : ℝ} (hm : 0 < μMin) {N : ℕ}
    (hNb : (16 / μMin ^ 2) * Real.log (Fintype.card (DMRFIndex V K_set)) ≤ (N : ℝ))
    {m : ENNReal} (hm_pos : 0 < m)
    (hΔ : ENNReal.ofReal (backwardApproxBias θStar (dmrfTRWBackward ρ)
      (meanParam (dmrfMeasure θStar) dmrfStat)) ≤ m / 4)
    (hNs : (2304 * (m⁻¹.toReal / μMin) ^ 2) *
      Real.log (Fintype.card (DMRFIndex V K_set)) < (N : ℝ)) :
    ENNReal.ofReal (2 * dmrfRadius θStar ρ μMin N) < m := by
  rcases eq_or_ne m ⊤ with rfl | hm_top; · exact ENNReal.ofReal_lt_top
  set p : ℝ := (Fintype.card (DMRFIndex V K_set) : ℝ)
  have hp2 : (2 : ℝ) ≤ p := Nat.ofNat_le_cast.mpr hp
  have hlog : 0 < Real.log p := Real.log_pos (by linarith)
  have hN : 0 < (N : ℝ) :=
    lt_of_lt_of_le (mul_pos (div_pos (by norm_num) (sq_pos_of_pos hm)) hlog) hNb
  have hmr : 0 < m.toReal := ENNReal.toReal_pos hm_pos.ne' hm_top
  have hm_eq : ENNReal.ofReal m.toReal = m := ENNReal.ofReal_toReal hm_top
  have hΔ' : backwardApproxBias θStar (dmrfTRWBackward ρ)
      (meanParam (dmrfMeasure θStar) dmrfStat) ≤ m.toReal / 4 := by
    rw [← hm_eq, ← ENNReal.ofReal_ofNat 4,
      ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4)] at hΔ
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hΔ
  rw [ENNReal.toReal_inv] at hNs
  have hsq : ((12 / μMin) * Real.sqrt (Real.log p / N)) ^ 2 < (m.toReal / 4) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hmul := mul_lt_mul_of_pos_right hNs (show 0 < m.toReal ^ 2 / (16 * N) by positivity)
    linarith [show (2304 * ((m.toReal)⁻¹ / μMin) ^ 2) * Real.log p * (m.toReal ^ 2 / (16 * N)) =
        (12 / μMin) ^ 2 * (Real.log p / N) by field_simp [hm.ne', hmr.ne', hN.ne']; ring,
      show (N : ℝ) * (m.toReal ^ 2 / (16 * N)) = (m.toReal / 4) ^ 2 by field_simp [hN.ne']; ring]
  have hdev : (12 / μMin) * Real.sqrt (Real.log p / N) < m.toReal / 4 := by
    nlinarith [show 0 ≤ (12 / μMin) * Real.sqrt (Real.log p / N) by positivity]
  exact hm_eq ▸ (ENNReal.ofReal_lt_ofReal_iff hmr).mpr (by dsimp [dmrfRadius]; linarith)
end Radius

section SampleComplexity
variable {T : ℕ} {Ω V K_set : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Fintype V] [DecidableEq V] [Fintype K_set] [Nonempty K_set] [MeasurableSpace (V → K_set)]
  [MeasurableSingletonClass (V → K_set)] {N : Fin (T + 1) → ℕ}
  {X : (t : Fin (T + 1)) → Fin (N t) → Ω → (V → K_set)}
  {θStar : Fin (T + 1) → DMRFIndex V K_set → ℝ} {ρ : Fin (T + 1) → DMRFEdge V → ℝ} {μMin : ℝ}

private lemma dmrf_multi_step_deviation (hp : 2 ≤ Fintype.card (DMRFIndex V K_set))
    (hIndep : ∀ t, iIndepFun (X t) P) (hLaw : ∀ t s, HasLaw (X t s) (dmrfMeasure (θStar t)) P)
    (hLB : ∀ t, HasDMRFMarginalLowerBound μMin (meanParam (dmrfMeasure (θStar t)) dmrfStat))
    (hρ : ∀ t e, 0 ≤ ρ t e ∧ ρ t e ≤ 1)
    (hN : ∀ t, (16 / μMin ^ 2) * Real.log (Fintype.card (DMRFIndex V K_set)) ≤ (N t : ℝ)) :
    1 - 2 * ((T + 1 : ℕ) : ℝ) * (Fintype.card (DMRFIndex V K_set) : ℝ) ^ (-8 : ℝ) ≤
      P.real {ω | (∀ t ϕ, 0 < empiricalMean dmrfStat (fun s ↦ X t s ω) ϕ) ∧
        IsProxGLFeasible (fun t ↦ dmrfTRWBackward (ρ t) (empiricalMean dmrfStat (fun s ↦ X t s ω)))
          (fun t ↦ dmrfRadius (θStar t) (ρ t) μMin (N t)) θStar} := by
  choose bad hmeas hle hsub using fun t : Fin (T + 1) ↦
    dmrf_coord_bad_event (θStar := θStar t) hp (hIndep t) (hLaw t) (hLB t) (hρ t) (hN t)
  set p : ℝ := (Fintype.card (DMRFIndex V K_set) : ℝ)
  have hp0 : 0 < p := Nat.cast_pos.mpr (by omega)
  have hp8 : p * p ^ (-9 : ℝ) = p ^ (-8 : ℝ) := by
    rw [← Real.rpow_one_add' hp0.le (by norm_num)]; norm_num
  refine (?_ : 1 - 2 * ((T + 1 : ℕ) : ℝ) * p ^ (-8 : ℝ) =
    1 - (Fintype.card (Fin (T + 1) × DMRFIndex V K_set) : ℝ) * (2 * p ^ (-9 : ℝ))).trans_le
    (measureReal_compl_ge_of_union_le (ι := Fin (T + 1) × DMRFIndex V K_set)
      (bad := fun tp ↦ bad tp.1 tp.2) (fun tp ↦ hmeas tp.1 tp.2) (fun tp ↦ hle tp.1 tp.2)
      fun ω hω ↦ ?_)
  · simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, ← hp8]; ring
  · have hω' (t) : ω ∈ (⋃ ϕ, bad t ϕ)ᶜ := by
      simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists] at hω ⊢; exact fun ϕ ↦ hω (t, ϕ)
    exact ⟨fun t ϕ ↦ (hsub t (hω' t)).1 ϕ, isProxGLFeasible_iff.mpr fun t ↦ (hsub t (hω' t)).2⟩

/-- Theorem 4, part 1 (`thm_dmrf_sample`, `main_arXiv.tex:989-992`): high-probability $\ell_\infty$
estimation error bound for `(ProxGL)` on time-varying discrete MRFs across $t = 0, \dots, T$. -/
theorem dmrf_sample_complexity_error {γ q : ℝ} (hp : 2 ≤ Fintype.card (DMRFIndex V K_set))
    (hIndep : ∀ t, iIndepFun (X t) P) (hLaw : ∀ t s, HasLaw (X t s) (dmrfMeasure (θStar t)) P)
    (hLB : ∀ t, HasDMRFMarginalLowerBound μMin (meanParam (dmrfMeasure (θStar t)) dmrfStat))
    (hρ : ∀ t e, 0 ≤ ρ t e ∧ ρ t e ≤ 1)
    (hN : ∀ t, (16 / μMin ^ 2) * Real.log (Fintype.card (DMRFIndex V K_set)) ≤ (N t : ℝ))
    {θHat : Ω → Fin (T + 1) → DMRFIndex V K_set → ℝ}
    (hOpt : ∀ ω, IsProxGLOptimal γ q
      (fun t ↦ dmrfTRWBackward (ρ t) (empiricalMean dmrfStat (fun s ↦ X t s ω)))
      (fun t ↦ dmrfRadius (θStar t) (ρ t) μMin (N t)) (θHat ω)) :
    1 - 2 * ((T + 1 : ℕ) : ℝ) * (Fintype.card (DMRFIndex V K_set) : ℝ) ^ (-8 : ℝ) ≤
      P.real {ω | ∀ t, ‖θHat ω t - θStar t‖ ≤ 2 * dmrfRadius (θStar t) (ρ t) μMin (N t)} :=
  (dmrf_multi_step_deviation hp hIndep hLaw hLB hρ hN).trans
    (measureReal_mono (fun ω hω t ↦ estimation_error_of_proxGLOptimal hω.2 (hOpt ω) t)
      (measure_ne_top P _))

/-- Theorem 4, part 2 (`thm_dmrf_sample`, `eq_dmrf_lq`, `main_arXiv.tex:993-996`, repaired):
exact support recovery for $(q, D)$-smoothly-changing DMRFs ($q \ge 1$) under
$D / (1 + D) < \gamma \le 1$ and $\Delta_t \le \bar\theta_t / 4$. -/
theorem dmrf_sample_complexity_smooth {γ q D : ℝ} (hp : 2 ≤ Fintype.card (DMRFIndex V K_set))
    (hIndep : ∀ t, iIndepFun (X t) P) (hLaw : ∀ t s, HasLaw (X t s) (dmrfMeasure (θStar t)) P)
    (hLB : ∀ t, HasDMRFMarginalLowerBound μMin (meanParam (dmrfMeasure (θStar t)) dmrfStat))
    (hρ : ∀ t e, 0 ≤ ρ t e ∧ ρ t e ≤ 1) (hSmooth : IsSmoothlyChanging q D θStar)
    (hq : 1 ≤ q) (hγ_lo : D / (1 + D) < γ) (hγ_hi : γ ≤ 1)
    (hΔ : ∀ t, ENNReal.ofReal (backwardApproxBias (θStar t) (dmrfTRWBackward (ρ t))
      (meanParam (dmrfMeasure (θStar t)) dmrfStat)) ≤ minNonzeroMag (θStar t) / 4)
    (hN_base : ∀ t, (16 / μMin ^ 2) * Real.log (Fintype.card (DMRFIndex V K_set)) ≤ (N t : ℝ))
    (hN_sig : ∀ t, (2304 * ((minNonzeroMag (θStar t))⁻¹.toReal / μMin) ^ 2) *
      Real.log (Fintype.card (DMRFIndex V K_set)) < (N t : ℝ))
    {θHat : Ω → Fin (T + 1) → DMRFIndex V K_set → ℝ}
    (hOpt : ∀ ω, IsProxGLOptimal γ q
      (fun t ↦ dmrfTRWBackward (ρ t) (empiricalMean dmrfStat (fun s ↦ X t s ω)))
      (fun t ↦ dmrfRadius (θStar t) (ρ t) μMin (N t)) (θHat ω)) :
    1 - 2 * ((T + 1 : ℕ) : ℝ) * (Fintype.card (DMRFIndex V K_set) : ℝ) ^ (-8 : ℝ) ≤
      P.real {ω | ∀ t, Function.support (θHat ω t) = Function.support (θStar t)} :=
  (dmrf_multi_step_deviation hp hIndep hLaw hLB hρ hN_base).trans
    (measureReal_mono (fun ω hω ↦ sparsistency_smooth_of_proxGLOptimal hω.2 (hOpt ω) hSmooth hq
      hγ_lo hγ_hi fun t ↦ ofReal_lt_minNonzeroMag_iff.mp (ofReal_two_mul_dmrfRadius_lt hp
        (hLB t).1 (hN_base t) (minNonzeroMag_pos (θStar t)) (hΔ t) (hN_sig t)))
      (measure_ne_top P _))

/-- Theorem 4, part 3 (`thm_dmrf_sample`, `eq_dmrf_l0`, `main_arXiv.tex:997-1004`, repaired and
generalized to omit the unused $D_0$ bound): simultaneous exact support and temporal-difference
support recovery for $q = 0$ and $0 < \gamma < 1$ under $\Delta_t \le \theta^{\min}_t / 4$. -/
theorem dmrf_sample_complexity_sparse {γ : ℝ} (hp : 2 ≤ Fintype.card (DMRFIndex V K_set))
    (hIndep : ∀ t, iIndepFun (X t) P) (hLaw : ∀ t s, HasLaw (X t s) (dmrfMeasure (θStar t)) P)
    (hLB : ∀ t, HasDMRFMarginalLowerBound μMin (meanParam (dmrfMeasure (θStar t)) dmrfStat))
    (hρ : ∀ t e, 0 ≤ ρ t e ∧ ρ t e ≤ 1) (hγ_lo : 0 < γ) (hγ_hi : γ < 1)
    (hΔ : ∀ t, ENNReal.ofReal (backwardApproxBias (θStar t) (dmrfTRWBackward (ρ t))
      (meanParam (dmrfMeasure (θStar t)) dmrfStat)) ≤ minSparsistencySignal θStar t / 4)
    (hN_base : ∀ t, (16 / μMin ^ 2) * Real.log (Fintype.card (DMRFIndex V K_set)) ≤ (N t : ℝ))
    (hN_sig : ∀ t, (2304 * ((minSparsistencySignal θStar t)⁻¹.toReal / μMin) ^ 2) *
      Real.log (Fintype.card (DMRFIndex V K_set)) < (N t : ℝ))
    {θHat : Ω → Fin (T + 1) → DMRFIndex V K_set → ℝ}
    (hOpt : ∀ ω, IsProxGLOptimal γ 0
      (fun t ↦ dmrfTRWBackward (ρ t) (empiricalMean dmrfStat (fun s ↦ X t s ω)))
      (fun t ↦ dmrfRadius (θStar t) (ρ t) μMin (N t)) (θHat ω)) :
    1 - 2 * ((T + 1 : ℕ) : ℝ) * (Fintype.card (DMRFIndex V K_set) : ℝ) ^ (-8 : ℝ) ≤
      P.real {ω | (∀ t, Function.support (θHat ω t) = Function.support (θStar t)) ∧
        ∀ s : Fin T, Function.support (θHat ω s.succ - θHat ω s.castSucc) =
          Function.support (θStar s.succ - θStar s.castSucc)} := by
  obtain ⟨hsig, hdiff_sig⟩ := signal_bounds_of_lt_minSparsistencySignal fun t ↦
    ofReal_two_mul_dmrfRadius_lt hp (hLB t).1 (hN_base t) (minSparsistencySignal_pos θStar t)
      (hΔ t) (hN_sig t)
  exact (dmrf_multi_step_deviation hp hIndep hLaw hLB hρ hN_base).trans
    (measureReal_mono (fun ω hω ↦ sparsistency_sparse_of_proxGLOptimal hω.2 (hOpt ω) hγ_lo hγ_hi
      hsig hdiff_sig) (measure_ne_top P _))
end SampleComplexity

/-! ### Concrete intended-domain non-vacuity witness on `Fin 2` and `Bool` ($p = 12$) -/

private lemma exists_isProxGLOptimal_zero {T : ℕ} {ι : Type*} [Fintype ι] (γ : ℝ)
    (center : Fin (T + 1) → ι → ℝ) {lam : Fin (T + 1) → ℝ} (hlam : ∀ t, 0 ≤ lam t) :
    ∃ θHat : Fin (T + 1) → ι → ℝ, IsProxGLOptimal γ 0 center lam θHat := by
  classical
  have hp0 (x : ℝ) : temporalPenalty 0 x = if x ≠ 0 then 1 else 0 := by
    by_cases hx : x = 0 <;> simp [hx, temporalPenalty_zero_left_of_ne_zero]
  let f := fun p : Finset (Fin (T + 1)) × Finset (Fin T) ↦
    γ * (p.1.card : ℝ) + (1 - γ) * (p.2.card : ℝ)
  have hcoord (i : ι) : ∃ θCoord, IsCoordProxGLOptimal γ 0 (fun t ↦ center t i) lam θCoord := by
    let B : Set (Fin (T + 1) → ℝ) := {θ | IsCoordProxGLFeasible (fun t ↦ center t i) lam θ}
    have hfin : (coordProxGLObjective γ 0 '' B).Finite := (Set.finite_range f).subset (by
      rintro _ ⟨θ, -, rfl⟩; refine ⟨(Finset.univ.filter (θ · ≠ 0),
        Finset.univ.filter fun s : Fin T ↦ θ s.succ - θ s.castSucc ≠ 0), ?_⟩
      rw [coordProxGLObjective_def]; simp_rw [hp0, Finset.sum_boole]; rfl)
    obtain ⟨_, hy_mem, hy_min⟩ := Finset.exists_min_image hfin.toFinset id
      ⟨_, hfin.mem_toFinset.mpr ⟨fun t ↦ center t i, by simp [B, hlam], rfl⟩⟩
    obtain ⟨θ₀, hθ₀, rfl⟩ := hfin.mem_toFinset.mp hy_mem
    exact ⟨θ₀, isCoordProxGLOptimal_iff.mpr
      ⟨hθ₀, fun θ hθ ↦ hy_min _ (hfin.mem_toFinset.mpr ⟨θ, hθ, rfl⟩)⟩⟩
  choose θHat hθHat using hcoord
  exact ⟨fun t i ↦ θHat i t, (isProxGLOptimal_iff_forall_coord hlam).mpr hθHat⟩

private lemma exists_isProxGLOptimal_gamma_one {T : ℕ} {ι : Type*} [Fintype ι] (q : ℝ)
    (center : Fin (T + 1) → ι → ℝ) {lam : Fin (T + 1) → ℝ} (hlam : ∀ t, 0 ≤ lam t) :
    ∃ θHat : Fin (T + 1) → ι → ℝ, IsProxGLOptimal 1 q center lam θHat := by
  classical
  let θHat : Fin (T + 1) → ι → ℝ := fun t i ↦ if |center t i| ≤ lam t then 0 else center t i
  refine ⟨θHat, (isProxGLOptimal_iff_forall_coord hlam).mpr fun i ↦
    isCoordProxGLOptimal_iff.mpr ⟨fun t ↦ ?_, fun θ hθ ↦ ?_⟩⟩
  · dsimp [θHat]; split_ifs with h <;> [simpa using h; simp [hlam t]]
  · simp only [coordProxGLObjective_def, one_mul, sub_self, zero_mul, add_zero]
    refine Finset.sum_le_sum fun t _ ↦ ?_; dsimp [θHat]; split_ifs with h
    · rw [temporalPenalty_zero_right le_rfl]; exact temporalPenalty_nonneg le_rfl _
    · rw [temporalPenalty_zero_left_of_ne_zero (fun h0 ↦ h (by simp [h0, hlam t])),
        temporalPenalty_zero_left_of_ne_zero (fun h0 ↦ h (by simpa [h0] using hθ t))]

lemma card_dmrfIndex_fin2_bool : Fintype.card (DMRFIndex (Fin 2) Bool) = 12 := by decide

/-- Canonical parameter generating the uniform discrete MRF on `Fin 2` and `Bool`. -/
noncomputable def uniformDMRFParam : DMRFIndex (Fin 2) Bool → ℝ
  | Sum.inl _ => Real.log (1 / 2)
  | Sum.inr _ => 0
@[simp] lemma uniformDMRFParam_inl (p : Fin 2 × Bool) :
    uniformDMRFParam (Sum.inl p) = Real.log (1 / 2) := rfl
@[simp] lemma uniformDMRFParam_inr (p : DMRFEdge (Fin 2) × Bool × Bool) :
    uniformDMRFParam (Sum.inr p) = 0 := rfl

private lemma sum_uniformDMRFParam_stat (x : Fin 2 → Bool) :
    (∑ ϕ : DMRFIndex (Fin 2) Bool, uniformDMRFParam ϕ * dmrfStat x ϕ) = Real.log (1 / 4) := by
  have hinr : (∑ ekl : DMRFEdge (Fin 2) × Bool × Bool,
      uniformDMRFParam (Sum.inr ekl) * dmrfStat x (Sum.inr ekl)) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ by simp
  rw [Fintype.sum_sum_type, hinr, add_zero, Fintype.sum_prod_type]
  have hnode (i : Fin 2) : (∑ k : Bool,
      uniformDMRFParam (Sum.inl (i, k)) * dmrfStat x (Sum.inl (i, k))) = Real.log (1 / 2) := by
    rw [Fintype.sum_bool]; cases hxi : x i <;> simp [dmrfStat, hxi]
  simp_rw [hnode, Fin.sum_univ_two]; rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num

lemma dmrfLogPartition_uniformDMRFParam : dmrfLogPartition uniformDMRFParam = 0 := by
  rw [dmrfLogPartition]
  simp_rw [sum_uniformDMRFParam_stat, Real.exp_log (by norm_num : (0 : ℝ) < 1 / 4)]
  have hcard : Fintype.card (Fin 2 → Bool) = 4 := by decide
  norm_num [Finset.sum_const, hcard]

lemma uniformDMRFParam_marginals :
    (∀ i k, meanParam (dmrfMeasure uniformDMRFParam) dmrfStat (Sum.inl (i, k)) = 1 / 2) ∧
    (∀ e k l, meanParam (dmrfMeasure uniformDMRFParam) dmrfStat (Sum.inr (e, k, l)) = 1 / 4) := by
  have hsing (x) : (dmrfMeasure uniformDMRFParam).real {x} = 1 / 4 := by
    rw [dmrfMeasure_real_singleton, expFamilyDensity_def, sum_uniformDMRFParam_stat,
      dmrfLogPartition_uniformDMRFParam, sub_zero, Real.exp_log (by norm_num)]
  have hset (p : (Fin 2 → Bool) → Prop) [DecidablePred p] :
      (dmrfMeasure uniformDMRFParam).real {x | p x} =
        ((Finset.univ.filter p).card : ℝ) * (1 / 4) := by
    rw [← Finset.coe_filter_univ, ← sum_measureReal_singleton]; simp [hsing]
  refine ⟨fun i k ↦ ?_, fun ⟨⟨i, j⟩, hij⟩ k l ↦ ?_⟩
  · rw [meanParam_dmrfStat_inl, hset, show (Finset.univ.filter fun x : Fin 2 → Bool ↦
      x i = k).card = 2 by fin_cases i <;> cases k <;> decide]; norm_num
  · rw [meanParam_dmrfStat_inr, hset]
    change (((Finset.univ.filter fun x : Fin 2 → Bool ↦ x i = k ∧ x j = l).card : ℝ) * (1 / 4)) = _
    rw [show (Finset.univ.filter fun x : Fin 2 → Bool ↦ x i = k ∧ x j = l).card = 1 by
      fin_cases i <;> fin_cases j <;>
        first | exact absurd rfl hij | (cases k <;> cases l <;> decide)]; norm_num

/-- Intended-domain non-vacuity witness on `Fin 2` and `Bool` ($p = 12$): `uniformDMRFParam`
generates the uniform DMRF ($\mu^\star_{ik} = 1/2$, $\mu^\star_{ijkl} = 1/4$, $\mu_{\min} = 1/4$)
with nonempty support, zero TRW bias for $\rho \equiv 1$, positive probability lower bound, and
joint satisfiability of all hypotheses of Theorem 4. -/
theorem dmrf_sample_complexity_nonvacuous :
    let p := Fintype.card (DMRFIndex (Fin 2) Bool)
    let θStar : Fin 2 → DMRFIndex (Fin 2) Bool → ℝ := fun _ ↦ uniformDMRFParam
    let ρ : Fin 2 → DMRFEdge (Fin 2) → ℝ := fun _ _ ↦ 1
    ∃ (N₀ : ℕ) (P : Measure ((Fin 2 × Fin N₀) → (Fin 2 → Bool)))
      (θHatSmooth θHatSparse :
        ((Fin 2 × Fin N₀) → (Fin 2 → Bool)) → Fin 2 → DMRFIndex (Fin 2) Bool → ℝ),
      let X : Fin 2 → Fin N₀ → ((Fin 2 × Fin N₀) → (Fin 2 → Bool)) → (Fin 2 → Bool) :=
        fun t s ω ↦ ω (t, s)
      let center := fun ω t ↦ dmrfTRWBackward (ρ t) (empiricalMean dmrfStat (fun s ↦ X t s ω))
      let lam := fun t ↦ dmrfRadius (θStar t) (ρ t) (1 / 4) N₀
      IsProbabilityMeasure P ∧ 2 ≤ p ∧ (∀ t, (Function.support (θStar t)).Nonempty) ∧
      (∀ t, HasDMRFMarginalLowerBound (1 / 4) (meanParam (dmrfMeasure (θStar t)) dmrfStat)) ∧
      (∀ t, backwardApproxBias (θStar t) (dmrfTRWBackward (ρ t))
        (meanParam (dmrfMeasure (θStar t)) dmrfStat) = 0) ∧
      IsSmoothlyChanging 2 0 θStar ∧ IsSparselyChanging 0 θStar ∧
      (∀ t, iIndepFun (X t) P) ∧ (∀ t s, HasLaw (X t s) (dmrfMeasure (θStar t)) P) ∧
      (16 / (1 / 4 : ℝ) ^ 2) * Real.log p ≤ (N₀ : ℝ) ∧
      (∀ t, (2304 * ((minSparsistencySignal θStar t)⁻¹.toReal / (1 / 4 : ℝ)) ^ 2) *
        Real.log p < (N₀ : ℝ)) ∧
      (∀ ω, IsProxGLOptimal 1 2 (center ω) lam (θHatSmooth ω)) ∧
      (∀ ω, IsProxGLOptimal (1 / 2) 0 (center ω) lam (θHatSparse ω)) ∧
      0 < 1 - 2 * ((1 + 1 : ℕ) : ℝ) * (p : ℝ) ^ (-8 : ℝ) := by
  intro p θStar ρ
  let B₀ : ℝ := max ((16 / (1 / 4 : ℝ) ^ 2) * Real.log 12)
    ((2304 * ((minSparsistencySignal θStar 0)⁻¹.toReal / (1 / 4 : ℝ)) ^ 2) * Real.log 12)
  let N₀ : ℕ := Nat.ceil B₀ + 1
  let Ω : Type := (Fin 2 × Fin N₀) → (Fin 2 → Bool)
  let P : Measure Ω := Measure.pi fun _ : Fin 2 × Fin N₀ ↦ dmrfMeasure uniformDMRFParam
  let X : Fin 2 → Fin N₀ → Ω → (Fin 2 → Bool) := fun t s ω ↦ ω (t, s)
  have hlam (t : Fin 2) : 0 ≤ dmrfRadius (θStar t) (ρ t) (1 / 4) N₀ :=
    dmrfRadius_nonneg (θStar t) (ρ t) (by norm_num) N₀
  choose θHatSmooth hSmoothOpt using fun ω : Ω ↦ exists_isProxGLOptimal_gamma_one 2
    (fun t ↦ dmrfTRWBackward (ρ t) (empiricalMean dmrfStat (fun s ↦ X t s ω))) hlam
  choose θHatSparse hSparseOpt using fun ω : Ω ↦ exists_isProxGLOptimal_zero (1 / 2)
    (fun t ↦ dmrfTRWBackward (ρ t) (empiricalMean dmrfStat (fun s ↦ X t s ω))) hlam
  have hN₀ : B₀ < (N₀ : ℝ) := by
    change B₀ < ((Nat.ceil B₀ + 1 : ℕ) : ℝ); push_cast; linarith [Nat.le_ceil B₀]
  refine ⟨N₀, P, θHatSmooth, θHatSparse, inferInstance,
    by dsimp [p]; rw [card_dmrfIndex_fin2_bool]; decide,
    fun _ ↦ ⟨Sum.inl (0, true), (Real.log_neg (by norm_num) (by norm_num)).ne⟩, ?_, ?_,
    isSmoothlyChanging_iff.mpr ⟨le_rfl, fun _ ↦ by simp [θStar]⟩,
    isSparselyChanging_iff.mpr ⟨le_rfl, fun _ ↦ by simp [θStar]⟩, ?_, ?_, ?_, ?_,
    hSmoothOpt, hSparseOpt, ?_⟩
  · intro t; refine hasDMRFMarginalLowerBound_iff.mpr ⟨by norm_num, fun ϕ ↦ ?_⟩
    rcases ϕ with ⟨i, k⟩ | ⟨e, k, l⟩
    · rw [uniformDMRFParam_marginals.1 i k]; norm_num
    · rw [uniformDMRFParam_marginals.2 e k l]
  · intro t
    have hb : dmrfTRWBackward (ρ t) (meanParam (dmrfMeasure (θStar t)) dmrfStat) = θStar t := by
      ext ϕ; rcases ϕ with ⟨i, k⟩ | ⟨e, k, l⟩
      · rw [dmrfTRWBackward_inl, uniformDMRFParam_marginals.1 i k]; rfl
      · rw [dmrfTRWBackward_inr, uniformDMRFParam_marginals.2 e k l,
          uniformDMRFParam_marginals.1 e.1.1 k, uniformDMRFParam_marginals.1 e.1.2 l]
        norm_num [ρ, θStar]
    rw [backwardApproxBias_def, hb, sub_self, norm_zero]
  · exact fun t ↦ (iIndepFun_pi (μ := fun _ : Fin 2 × Fin N₀ ↦ dmrfMeasure uniformDMRFParam)
      (X := fun _ ↦ id) (fun _ ↦ measurable_id.aemeasurable)).precomp fun _ _ h ↦ (Prod.mk.inj h).2
  · exact fun t s ↦ (measurePreserving_eval
      (fun _ : Fin 2 × Fin N₀ ↦ dmrfMeasure uniformDMRFParam) (t, s)).hasLaw
  · dsimp [p]; rw [card_dmrfIndex_fin2_bool]; push_cast; exact (le_max_left _ _).trans hN₀.le
  · intro t; dsimp [p]; rw [card_dmrfIndex_fin2_bool]
    have hs : minSparsistencySignal θStar t = minSparsistencySignal θStar 0 := by
      fin_cases t <;> simp [minSparsistencySignal_def, θStar]
    rw [hs]; push_cast; exact lt_of_le_of_lt (le_max_right _ _) hN₀
  · dsimp [p]; rw [card_dmrfIndex_fin2_bool]; push_cast
    rw [show (-8 : ℝ) = -(8 : ℕ) by norm_num, Real.rpow_neg (by norm_num), Real.rpow_natCast]
    norm_num

end Papers.arxiv_2307_13750
