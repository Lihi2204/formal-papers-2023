module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Grabchak, Xingnan Zhang,
   "Representation and Simulation of Multivariate Dickman Distributions and Vervaat
   Perpetuities", arXiv:2305.18634, https://arxiv.org/abs/2305.18634. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2305_18634.Defs
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Moments.Basic

/-!
# Shot Noise Series Definitions and Almost-Sure Uniform Convergence

Definitions of Lévy processes on `[0, T]`, the shot noise series for $L^*_\alpha$ (parameterized
by exponent scaling $\beta > 0$ so that $\beta = 1$ captures the literal series and
$\beta = \alpha$ the repaired scaling), the $\alpha = 1$ product-of-uniforms series, almost-sure
uniform convergence via Chernoff bounds and Borel–Cantelli, sample-path càdlàg regularity,
stochastic continuity, and the $\mathrm{Exp}(1) \leftrightarrow U(0, 1)$ transformation lemmas.

## Main declarations

- `Papers.«arxiv-2305.18634».IsLevyProcessOn`: càdlàg Lévy process on `[0, T]`.
- `Papers.«arxiv-2305.18634».partialSumSeq`, `Papers.«arxiv-2305.18634».shotNoiseTerm`,
  `Papers.«arxiv-2305.18634».shotNoiseSeries`,
  `Papers.«arxiv-2305.18634».prodUniformShotNoiseSeries`: shot noise series definitions.
- `Papers.«arxiv-2305.18634».ae_summable_norm_shotNoiseTerm`,
  `Papers.«arxiv-2305.18634».ae_tendstoUniformlyOn_shotNoiseSeries`: almost-sure absolute
  summability and uniform convergence on `[0, T]`.
- `Papers.«arxiv-2305.18634».ae_cadlagOn_shotNoiseSeries`,
  `Papers.«arxiv-2305.18634».tendsto_measure_norm_sub_shotNoiseSeries`: sample-path regularity
  and stochastic continuity on `[0, T]`.
- `Papers.«arxiv-2305.18634».hasLaw_exp_neg_of_hasLaw_expMeasure`,
  `Papers.«arxiv-2305.18634».hasLaw_neg_log_of_hasLaw_uniformMeasure`: exponential–uniform
  logarithmic duality.

## Source correspondence

- `GrabchakZhangArXiv.tex` lines 172–192 (`thrm: series rep gen Vervaat`,
  `eq: shot noise for Levy meas`, `eq: shot noise for Levy meas alpha=1`, atom-at-zero remark).
- `GrabchakZhangArXiv.tex` lines 424–453 (Proof of Theorem 2).
-/

open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace Papers.arxiv_2305_18634

public section

/-! ### 1. Lévy processes on `[0, T]` and shot noise series definitions -/

/-- A stochastic process `X : ℝ → Ω → E` is a **càdlàg Lévy process on `[0, T]`** under `P` if
`P` is a probability measure, `X t` is measurable for `t ∈ [0, T]`, `X 0 = 0` almost surely, `X`
has independent and stationary increments on `[0, T]`, `X` is stochastically continuous on
`[0, T]`, and almost every path is right-continuous on `[0, T)` with left limits on `(0, T]`. -/
def IsLevyProcessOn {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [MeasurableSpace E] (P : Measure Ω) (T : ℝ) (X : ℝ → Ω → E) : Prop :=
  IsProbabilityMeasure P ∧
    (∀ t ∈ Icc 0 T, Measurable (X t)) ∧
    (∀ᵐ ω ∂P, X 0 ω = 0) ∧
    (∀ (n : ℕ) (t : Fin (n + 1) → ℝ), Monotone t → (∀ i, t i ∈ Icc 0 T) →
      iIndepFun (fun i : Fin n ↦ fun ω ↦ X (t i.succ) ω - X (t i.castSucc) ω) P) ∧
    (∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
      Measure.map (fun ω ↦ X t ω - X s ω) P = Measure.map (X (t - s)) P) ∧
    (∀ t ∈ Icc 0 T, ∀ ε > 0,
      Tendsto (fun s ↦ P {ω | ε < ‖X s ω - X t ω‖}) (𝓝[Icc 0 T] t) (𝓝 0)) ∧
    (∀ᵐ ω ∂P, ∀ t ∈ Ico 0 T, Tendsto (fun s ↦ X s ω) (𝓝[>] t) (𝓝 (X t ω))) ∧
    (∀ᵐ ω ∂P, ∀ t ∈ Ioc 0 T, ∃ l, Tendsto (fun s ↦ X s ω) (𝓝[<] t) (𝓝 l))

/-- Definitional characterization of `IsLevyProcessOn`. -/
@[simp, grind =]
theorem isLevyProcessOn_iff {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [MeasurableSpace E] {P : Measure Ω} {T : ℝ} {X : ℝ → Ω → E} :
    IsLevyProcessOn P T X ↔
      IsProbabilityMeasure P ∧
        (∀ t ∈ Icc 0 T, Measurable (X t)) ∧
        (∀ᵐ ω ∂P, X 0 ω = 0) ∧
        (∀ (n : ℕ) (t : Fin (n + 1) → ℝ), Monotone t → (∀ i, t i ∈ Icc 0 T) →
          iIndepFun (fun i : Fin n ↦ fun ω ↦ X (t i.succ) ω - X (t i.castSucc) ω) P) ∧
        (∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
          Measure.map (fun ω ↦ X t ω - X s ω) P = Measure.map (X (t - s)) P) ∧
        (∀ t ∈ Icc 0 T, ∀ ε > 0,
          Tendsto (fun s ↦ P {ω | ε < ‖X s ω - X t ω‖}) (𝓝[Icc 0 T] t) (𝓝 0)) ∧
        (∀ᵐ ω ∂P, ∀ t ∈ Ico 0 T, Tendsto (fun s ↦ X s ω) (𝓝[>] t) (𝓝 (X t ω))) ∧
        (∀ᵐ ω ∂P, ∀ t ∈ Ioc 0 T, ∃ l, Tendsto (fun s ↦ X s ω) (𝓝[<] t) (𝓝 l)) :=
  Iff.rfl

/-- Indistinguishable measurable processes on `[0, T]` share `IsLevyProcessOn`. -/
theorem IsLevyProcessOn.congr_ae {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [MeasurableSpace E] {P : Measure Ω} {T : ℝ} {X X' : ℝ → Ω → E}
    (hX : IsLevyProcessOn P T X) (hmeas : ∀ t ∈ Icc 0 T, Measurable (X' t))
    (hae : ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, X t ω = X' t ω) (hT : 0 ≤ T) :
    IsLevyProcessOn P T X' := by
  rw [isLevyProcessOn_iff] at hX ⊢
  obtain ⟨hP, _, h0, hindep, hstat, hcont, hrc, hll⟩ := hX
  have hae_t : ∀ t ∈ Icc 0 T, X t =ᵐ[P] X' t := fun t ht ↦ hae.mono fun ω hω ↦ hω t ht
  refine ⟨hP, hmeas, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [h0, hae] with ω hω0 hω
    rw [← hω 0 ⟨le_rfl, hT⟩, hω0]
  · intro n t hmono ht
    refine (hindep n t hmono ht).congr fun i ↦ ?_
    filter_upwards [hae] with ω hω
    rw [hω (t i.succ) (ht i.succ), hω (t i.castSucc) (ht i.castSucc)]
  · intro s t hs hst htT
    have hs_mem : s ∈ Icc 0 T := ⟨hs, hst.trans htT⟩
    have ht_mem : t ∈ Icc 0 T := ⟨hs.trans hst, htT⟩
    have hts_mem : t - s ∈ Icc 0 T := ⟨sub_nonneg.mpr hst, by linarith⟩
    have hm1 : (fun ω ↦ X t ω - X s ω) =ᵐ[P] fun ω ↦ X' t ω - X' s ω := by
      filter_upwards [hae] with ω hω
      rw [hω t ht_mem, hω s hs_mem]
    rw [← Measure.map_congr hm1, hstat s t hs hst htT, Measure.map_congr (hae_t (t - s) hts_mem)]
  · intro t ht ε hε
    refine (hcont t ht ε hε).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    refine measure_congr ?_
    filter_upwards [hae] with ω hω
    simp only [hω s hs, hω t ht]
  · filter_upwards [hrc, hae] with ω hω_rc hω t ht
    have hlim : Tendsto (fun s ↦ X s ω) (𝓝[>] t) (𝓝 (X' t ω)) := by
      rw [← hω t (Ico_subset_Icc_self ht)]
      exact hω_rc t ht
    refine hlim.congr' ?_
    have hmem : Ioc t T ∈ 𝓝[>] t :=
      inter_mem_nhdsWithin (Ioi t) (Iic_mem_nhds ht.2)
    filter_upwards [hmem] with s hs
    exact hω s ⟨ht.1.trans hs.1.le, hs.2⟩
  · filter_upwards [hll, hae] with ω hω_ll hω t ht
    obtain ⟨l, hl⟩ := hω_ll t ht
    refine ⟨l, hl.congr' ?_⟩
    have hmem : Ico 0 t ∈ 𝓝[<] t := by
      rw [← Ici_inter_Iio]
      exact inter_mem (nhdsWithin_le_nhds (Ici_mem_nhds ht.1)) self_mem_nhdsWithin
    filter_upwards [hmem] with s hs
    exact hω s ⟨hs.1, hs.2.le.trans ht.2⟩

/-- Running partial sum $\Gamma_i = \sum_{k=0}^i E_k$ (matching 1-indexed $E_1 + \cdots + E_i$). -/
def partialSumSeq {Ω : Type*} (E : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range (i + 1), E k ω

/-- Definitional unfolding of `partialSumSeq`. -/
theorem partialSumSeq_def {Ω : Type*} (E : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) :
    partialSumSeq E i ω = ∑ k ∈ Finset.range (i + 1), E k ω := (rfl)

/-- Measurability of `partialSumSeq E i`. -/
@[fun_prop]
theorem measurable_partialSumSeq {Ω : Type*} [MeasurableSpace Ω] {E : ℕ → Ω → ℝ}
    (hE : ∀ k, Measurable (E k)) (i : ℕ) : Measurable (partialSumSeq E i) :=
  Finset.measurable_sum _ fun k _ ↦ hE k

/-- Single summand of the shot noise series at index `i` and time `t`:
$$\exp(-(\beta \max(0, \Gamma_i) / (T\theta))^{1/\alpha}) Y_i \mathbf{1}_{[0, t/T]}(V_i).$$ -/
noncomputable def shotNoiseTerm {d : ℕ} {Ω : Type*} (α β T θ : ℝ)
    (Γ : ℕ → Ω → ℝ) (V : ℕ → Ω → ℝ) (Y : ℕ → Ω → Vec d) (t : ℝ) (i : ℕ) (ω : Ω) : Vec d :=
  if V i ω ∈ Icc (0 : ℝ) (t / T) then
    (Real.exp (-((β * max 0 (Γ i ω) / (T * θ)) ^ α⁻¹))) • Y i ω
  else 0

/-- Definitional unfolding of `shotNoiseTerm`. -/
theorem shotNoiseTerm_def {d : ℕ} {Ω : Type*} (α β T θ : ℝ)
    (Γ : ℕ → Ω → ℝ) (V : ℕ → Ω → ℝ) (Y : ℕ → Ω → Vec d) (t : ℝ) (i : ℕ) (ω : Ω) :
    shotNoiseTerm α β T θ Γ V Y t i ω =
      if V i ω ∈ Icc (0 : ℝ) (t / T) then
        (Real.exp (-((β * max 0 (Γ i ω) / (T * θ)) ^ α⁻¹))) • Y i ω
      else 0 := (rfl)

/-- Measurability of `shotNoiseTerm α β T θ Γ V Y t i` in `ω`. -/
@[fun_prop]
theorem measurable_shotNoiseTerm {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (α β T θ : ℝ) {Γ V : ℕ → Ω → ℝ} {Y : ℕ → Ω → Vec d}
    (hΓ : ∀ i, Measurable (Γ i)) (hV : ∀ i, Measurable (V i)) (hY : ∀ i, Measurable (Y i))
    (t : ℝ) (i : ℕ) : Measurable (shotNoiseTerm α β T θ Γ V Y t i) := by
  have hwt : Measurable (fun ω ↦ Real.exp (-((β * max 0 (Γ i ω) / (T * θ)) ^ α⁻¹))) :=
    ((((measurable_const.max (hΓ i)).const_mul β).div_const (T * θ)).pow_const α⁻¹).neg.exp
  exact Measurable.ite ((hV i) measurableSet_Icc) (hwt.smul (hY i)) measurable_const

/-- Shot noise series with drift `t • γ` and exponent scale parameter `β > 0`
(`β = 1` for literal `GrabchakZhangArXiv.tex` equation `eq: shot noise for Levy meas`,
`β = α` for the repaired scaling):
$$X_t = t\gamma + \sum_{i=0}^\infty e^{-(\beta \max(0, \Gamma_i) / (T\theta))^{1/\alpha}} Y_i
\mathbf{1}_{[0, t/T]}(V_i).$$ -/
noncomputable def shotNoiseSeries {d : ℕ} {Ω : Type*} (α β T θ : ℝ) (γ : Vec d)
    (Γ : ℕ → Ω → ℝ) (V : ℕ → Ω → ℝ) (Y : ℕ → Ω → Vec d) (t : ℝ) (ω : Ω) : Vec d :=
  t • γ + ∑' i : ℕ, shotNoiseTerm α β T θ Γ V Y t i ω

/-- Definitional unfolding of `shotNoiseSeries`. -/
theorem shotNoiseSeries_def {d : ℕ} {Ω : Type*} (α β T θ : ℝ) (γ : Vec d)
    (Γ : ℕ → Ω → ℝ) (V : ℕ → Ω → ℝ) (Y : ℕ → Ω → Vec d) (t : ℝ) (ω : Ω) :
    shotNoiseSeries α β T θ γ Γ V Y t ω =
      t • γ + ∑' i : ℕ, shotNoiseTerm α β T θ Γ V Y t i ω := (rfl)

/-- Measurability of `shotNoiseSeries α β T θ γ Γ V Y t` in `ω`. -/
@[fun_prop]
theorem measurable_shotNoiseSeries {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (α β T θ : ℝ) (γ : Vec d) {Γ V : ℕ → Ω → ℝ} {Y : ℕ → Ω → Vec d}
    (hΓ : ∀ i, Measurable (Γ i)) (hV : ∀ i, Measurable (V i)) (hY : ∀ i, Measurable (Y i))
    (t : ℝ) : Measurable (shotNoiseSeries α β T θ γ Γ V Y t) :=
  measurable_const.add
    (Measurable.tsum fun i ↦ measurable_shotNoiseTerm α β T θ hΓ hV hY t i)

/-- Product-of-uniforms shot noise series for $\alpha = 1$
(`GrabchakZhangArXiv.tex` equation `eq: shot noise for Levy meas alpha=1`):
$$X_t = t\gamma + \sum_{i=0}^\infty \left(\prod_{k=0}^i \max(0, U_k)\right)^{1/(T\theta)} Y_i
\mathbf{1}_{[0, t/T]}(V_i).$$ -/
noncomputable def prodUniformShotNoiseSeries {d : ℕ} {Ω : Type*} (T θ : ℝ) (γ : Vec d)
    (U V : ℕ → Ω → ℝ) (Y : ℕ → Ω → Vec d) (t : ℝ) (ω : Ω) : Vec d :=
  t • γ + ∑' i : ℕ,
    if V i ω ∈ Icc (0 : ℝ) (t / T) then
      ((∏ k ∈ Finset.range (i + 1), max 0 (U k ω)) ^ (T * θ)⁻¹) • Y i ω
    else 0

/-- Definitional unfolding of `prodUniformShotNoiseSeries`. -/
theorem prodUniformShotNoiseSeries_def {d : ℕ} {Ω : Type*} (T θ : ℝ) (γ : Vec d)
    (U V : ℕ → Ω → ℝ) (Y : ℕ → Ω → Vec d) (t : ℝ) (ω : Ω) :
    prodUniformShotNoiseSeries T θ γ U V Y t ω =
      t • γ + ∑' i : ℕ,
        if V i ω ∈ Icc (0 : ℝ) (t / T) then
          ((∏ k ∈ Finset.range (i + 1), max 0 (U k ω)) ^ (T * θ)⁻¹) • Y i ω
        else 0 := (rfl)

/-- Measurability of `prodUniformShotNoiseSeries T θ γ U V Y t` in `ω`. -/
@[fun_prop]
theorem measurable_prodUniformShotNoiseSeries {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (T θ : ℝ) (γ : Vec d) {U V : ℕ → Ω → ℝ} {Y : ℕ → Ω → Vec d}
    (hU : ∀ i, Measurable (U i)) (hV : ∀ i, Measurable (V i)) (hY : ∀ i, Measurable (Y i))
    (t : ℝ) : Measurable (prodUniformShotNoiseSeries T θ γ U V Y t) := by
  refine measurable_const.add (Measurable.tsum fun i ↦ ?_)
  have hprod : Measurable fun ω ↦
      ((∏ k ∈ Finset.range (i + 1), max 0 (U k ω)) ^ (T * θ)⁻¹) :=
    (Finset.measurable_prod _ fun k _ ↦ measurable_const.max (hU k)).pow_const (T * θ)⁻¹
  exact Measurable.ite ((hV i) measurableSet_Icc) (hprod.smul (hY i)) measurable_const

/-! ### 2. Chernoff bound, Borel–Cantelli tail estimates, and a.s. uniform convergence -/

/-- Chernoff lower-tail bound for independent $\mathrm{Exp}(1)$ partial sums:
$\mathbb{P}(\Gamma_i \le (i + 1)/2) \le (e^{1/2} / 2)^{i + 1}$. -/
theorem chernoff_partialSumSeq_exp_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : ℕ → Ω → ℝ} (hE_meas : ∀ k, Measurable (E k)) (hE_indep : iIndepFun E P)
    (hE_law : ∀ k, HasLaw (E k) (expMeasure 1) P) (i : ℕ) :
    P.real {ω | partialSumSeq E i ω ≤ ((i : ℝ) + 1) / 2} ≤
      (Real.exp (1 / 2) / 2) ^ (i + 1) := by
  have hP := hE_indep.isProbabilityMeasure
  have hint_k : ∀ k ∈ Finset.range (i + 1), Integrable (fun ω ↦ Real.exp ((-1) * E k ω)) P := by
    intro k _
    have hint1 : Integrable (fun x : ℝ ↦ Real.exp ((-1) * x)) (expMeasure 1) :=
      (TauCeti.Probability.integrable_exp_mul_expMeasure_iff zero_lt_one).mpr (by norm_num)
    exact (hE_law k).integrable_comp hint1
  have hint_sum : Integrable (fun ω ↦ Real.exp ((-1) * partialSumSeq E i ω)) P := by
    simpa only [partialSumSeq, Finset.sum_apply] using
      hE_indep.integrable_exp_mul_sum hE_meas hint_k
  have hmgf_k : ∀ k : ℕ, mgf (E k) P (-1) = 1 / 2 := by
    intro k
    have hid : IdentDistrib (E k) id P (expMeasure 1) :=
      ⟨(hE_meas k).aemeasurable, measurable_id.aemeasurable,
        by rw [(hE_law k).map_eq, Measure.map_id]⟩
    rw [mgf_congr_of_identDistrib (E k) id hid (-1),
      TauCeti.Probability.mgf_id_expMeasure zero_lt_one (by norm_num)]
    norm_num
  have hmgf_sum : mgf (partialSumSeq E i) P (-1) = (1 / 2 : ℝ) ^ (i + 1) := by
    have hsum_fn : partialSumSeq E i = ∑ k ∈ Finset.range (i + 1), E k := by
      ext ω; simp [partialSumSeq_def]
    rw [hsum_fn, hE_indep.mgf_sum hE_meas (Finset.range (i + 1)) (t := -1)]
    calc ∏ k ∈ Finset.range (i + 1), mgf (E k) P (-1)
        = ∏ _k ∈ Finset.range (i + 1), (1 / 2 : ℝ) := Finset.prod_congr rfl fun k _ ↦ hmgf_k k
      _ = (1 / 2 : ℝ) ^ (i + 1) := by simp
  have hcher := measure_le_le_exp_mul_mgf (μ := P) (X := partialSumSeq E i)
    (((i : ℝ) + 1) / 2) (by norm_num : (-1 : ℝ) ≤ 0) hint_sum
  rw [hmgf_sum] at hcher
  refine hcher.trans_eq ?_
  have hexp_pow : Real.exp (-(-1 : ℝ) * (((i : ℝ) + 1) / 2)) = (Real.exp (1 / 2)) ^ (i + 1) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hexp_pow, ← mul_pow]
  congr 1
  ring

private lemma exp_half_div_two_lt_one : Real.exp (1 / 2) / 2 < 1 := by
  have he4 : Real.exp 1 < 4 := Real.exp_one_lt_d9.trans (by norm_num)
  have hsq : Real.exp (1 / 2) * Real.exp (1 / 2) < 2 * 2 := by
    rw [← Real.exp_add]; norm_num; exact he4
  nlinarith [Real.exp_pos (1 / 2)]

/-- Almost surely, $\Gamma_i > (i + 1) / 2$ for all sufficiently large $i$. -/
theorem ae_eventually_half_lt_partialSumSeq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : ℕ → Ω → ℝ} (hE_meas : ∀ k, Measurable (E k)) (hE_indep : iIndepFun E P)
    (hE_law : ∀ k, HasLaw (E k) (expMeasure 1) P) :
    ∀ᵐ ω ∂P, ∀ᶠ i : ℕ in atTop, ((i : ℝ) + 1) / 2 < partialSumSeq E i ω := by
  have hP := hE_indep.isProbabilityMeasure
  let s : ℕ → Set Ω := fun i ↦ {ω | partialSumSeq E i ω ≤ ((i : ℝ) + 1) / 2}
  let q : ℝ := Real.exp (1 / 2) / 2
  have hsum_real : Summable (fun i : ℕ ↦ P.real (s i)) :=
    Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
      (fun i ↦ chernoff_partialSumSeq_exp_le hE_meas hE_indep hE_law i)
      (by simpa [q, pow_succ'] using
        (summable_geometric_of_lt_one (by positivity) exp_half_div_two_lt_one).mul_left q)
  have hsum_enn : (∑' i : ℕ, P (s i)) ≠ ∞ := by
    have heq : (fun i : ℕ ↦ P (s i)) = fun i ↦ ENNReal.ofReal (P.real (s i)) := funext fun i ↦ by
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
    rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsum_real]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hsum_enn] with ω hω
  exact hω.mono fun i hi ↦ not_le.mp (show ¬ partialSumSeq E i ω ≤ ((i : ℝ) + 1) / 2 from hi)

private lemma sum_nat_add_one_le_ofReal {r : ℝ} (hr : 0 ≤ r) :
    (∑' i : ℕ, if ((i : ℝ) + 1) ≤ r then (1 : ℝ≥0∞) else 0) ≤ ENNReal.ofReal r := by
  let N : ℕ := Nat.floor r
  have hsum : (∑' i : ℕ, if ((i : ℝ) + 1) ≤ r then (1 : ℝ≥0∞) else 0) = (N : ℝ≥0∞) := by
    rw [tsum_eq_sum (s := Finset.range N)]
    · have hcongr : (∑ i ∈ Finset.range N, if ((i : ℝ) + 1) ≤ r then (1 : ℝ≥0∞) else 0) =
          ∑ _i ∈ Finset.range N, (1 : ℝ≥0∞) :=
        Finset.sum_congr rfl fun i hi ↦ ite_eq_left_iff.mpr fun h ↦
          absurd ((show (i : ℝ) + 1 ≤ N from by exact_mod_cast Finset.mem_range.mp hi).trans
            (Nat.floor_le hr)) h
      rw [hcongr]; simp
    · intro i hi
      have hgt : r < ((i : ℝ) + 1) := (Nat.lt_floor_add_one r).trans_le (by
        have : N ≤ i := not_lt.mp (Finset.mem_range.not.mp hi)
        gcongr)
      simp [not_le.mpr hgt]
  rw [hsum, ← ENNReal.ofReal_natCast N]
  exact ENNReal.ofReal_le_ofReal (Nat.floor_le hr)

/-- Borel–Cantelli tail bound on i.i.d. marks $Y_i \sim \nu_1'$ with
$\int_{\|y\| > 2} (\log \|y\|)^\alpha\,\nu_1'(\mathrm{d}y) < \infty$:
for any $c > 0$, almost surely eventually $\|Y_i\| \le 2$ or $(\log \|Y_i\|)^\alpha < c (i + 1)$. -/
theorem ae_eventually_log_norm_rpow_lt {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α c : ℝ} (hc : 0 < c) {ν₁ : Measure (Vec d)}
    (hfin : (∫⁻ y in {y : Vec d | 2 < ‖y‖}, ENNReal.ofReal ((Real.log ‖y‖) ^ α) ∂ν₁) < ∞)
    {Y : ℕ → Ω → Vec d} (hY_law : ∀ i, HasLaw (Y i) ν₁ P) :
    ∀ᵐ ω ∂P, ∀ᶠ i in atTop,
      ‖Y i ω‖ ≤ 2 ∨ (Real.log ‖Y i ω‖) ^ α < c * ((i : ℝ) + 1) := by
  let g : Vec d → ℝ := fun y ↦ if 2 < ‖y‖ then (Real.log ‖y‖) ^ α / c else 0
  have hg_meas : Measurable g :=
    Measurable.ite (measurableSet_lt measurable_const measurable_norm)
      (((Real.measurable_log.comp measurable_norm).pow_const α).div_const c) measurable_const
  have hg_nn : ∀ y, 0 ≤ g y := by
    intro y
    dsimp [g]
    split_ifs with hy
    · have hlog : 0 ≤ Real.log ‖y‖ := Real.log_nonneg (by linarith)
      exact div_nonneg (Real.rpow_nonneg hlog α) hc.le
    · exact le_rfl
  have hg_int : (∫⁻ y, ENNReal.ofReal (g y) ∂ν₁) < ∞ := by
    have hm2 : MeasurableSet {y : Vec d | 2 < ‖y‖} :=
      measurableSet_lt measurable_const measurable_norm
    have hsplit : (∫⁻ y, ENNReal.ofReal (g y) ∂ν₁) =
        ENNReal.ofReal c⁻¹ *
          ∫⁻ y in {y : Vec d | 2 < ‖y‖}, ENNReal.ofReal ((Real.log ‖y‖) ^ α) ∂ν₁ := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator hm2]
      refine lintegral_congr fun y ↦ ?_
      by_cases hy : 2 < ‖y‖
      · have hlog : 0 ≤ Real.log ‖y‖ := Real.log_nonneg (by linarith)
        rw [Set.indicator_of_mem hy, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le)]
        simp [g, hy, div_eq_inv_mul]
      · simp [g, hy]
    rw [hsplit]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
  let A : ℕ → Set Ω := fun i ↦ {ω | 2 < ‖Y i ω‖ ∧ c * ((i : ℝ) + 1) ≤ (Real.log ‖Y i ω‖) ^ α}
  have hA_sum : (∑' i : ℕ, P (A i)) ≠ ∞ := by
    have hB_meas : ∀ i : ℕ, MeasurableSet {y : Vec d | 2 < ‖y‖ ∧ c * ((i : ℝ) + 1) ≤
        (Real.log ‖y‖) ^ α} := fun i ↦
      (measurableSet_lt measurable_const measurable_norm).inter
        (measurableSet_le measurable_const
          ((Real.measurable_log.comp measurable_norm).pow_const α))
    have hPA : ∀ i : ℕ, P (A i) = ν₁ {y : Vec d | (i : ℝ) + 1 ≤ g y} := by
      intro i
      have hset : {y : Vec d | 2 < ‖y‖ ∧ c * ((i : ℝ) + 1) ≤ (Real.log ‖y‖) ^ α} =
          {y : Vec d | (i : ℝ) + 1 ≤ g y} := by
        ext y
        simp only [mem_ofPred_eq]
        by_cases hy : 2 < ‖y‖
        · simp [g, hy, le_div_iff₀ hc, mul_comm]
        · have hi_pos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
          simp only [g, hy, ↓reduceIte, false_and, false_iff, not_le]
          exact hi_pos
      rw [← hset]
      exact (hY_law i).measure_eq (hB_meas i)
    simp_rw [hPA]
    have hm_ind : ∀ i : ℕ, Measurable ({y : Vec d | (i : ℝ) + 1 ≤ g y}.indicator
        (fun _ ↦ (1 : ℝ≥0∞))) := fun i ↦
      measurable_const.indicator (measurableSet_le measurable_const hg_meas)
    have htsum_eq : (∑' i : ℕ, ν₁ {y : Vec d | (i : ℝ) + 1 ≤ g y}) =
        ∫⁻ y, (∑' i : ℕ, if (i : ℝ) + 1 ≤ g y then (1 : ℝ≥0∞) else 0) ∂ν₁ := by
      have h1 : (fun i : ℕ ↦ ν₁ {y : Vec d | (i : ℝ) + 1 ≤ g y}) =
          fun i : ℕ ↦ ∫⁻ y, {y : Vec d | (i : ℝ) + 1 ≤ g y}.indicator
            (fun _ ↦ (1 : ℝ≥0∞)) y ∂ν₁ :=
        funext fun i ↦ (lintegral_indicator_one (measurableSet_le measurable_const hg_meas)).symm
      rw [h1, ← lintegral_tsum fun i ↦ (hm_ind i).aemeasurable]
      refine lintegral_congr fun y ↦ tsum_congr fun i ↦ ?_
      by_cases hi : (i : ℝ) + 1 ≤ g y <;> simp [hi]
    rw [htsum_eq]
    have hle : (∫⁻ y, (∑' i : ℕ, if (i : ℝ) + 1 ≤ g y then (1 : ℝ≥0∞) else 0) ∂ν₁) ≤
        ∫⁻ y, ENNReal.ofReal (g y) ∂ν₁ :=
      lintegral_mono fun y ↦ sum_nat_add_one_le_ofReal (hg_nn y)
    exact ne_top_of_le_ne_top hg_int.ne hle
  filter_upwards [ae_eventually_notMem hA_sum] with ω hω
  refine hω.mono fun i hi ↦ ?_
  dsimp [A] at hi
  rw [not_and_or, not_lt, not_le] at hi
  exact hi

/-- Summability of $\exp(-d_0 (i + 1)^{1/\alpha})$ for any $d_0 > 0$ and $\alpha > 0$. -/
theorem summable_exp_neg_rpow_nat {α d₀ : ℝ} (hα : 0 < α) (hd₀ : 0 < d₀) :
    Summable fun i : ℕ ↦ Real.exp (-(d₀ * ((i : ℝ) + 1) ^ α⁻¹)) := by
  let k : ℕ := Nat.ceil (2 * α) + 1
  have hk_pos : 0 < k := Nat.succ_pos _
  have hk_ge : 2 ≤ (k : ℝ) * α⁻¹ := by
    have hceil : 2 * α ≤ (Nat.ceil (2 * α) : ℝ) := Nat.le_ceil _
    have hk1 : 2 * α ≤ (k : ℝ) := hceil.trans (by exact_mod_cast Nat.le_succ _)
    rw [← div_eq_mul_inv, le_div_iff₀ hα]
    exact hk1
  have hbase : Summable fun i : ℕ ↦ ((k.factorial : ℝ) / d₀ ^ k) * (1 / ((i : ℝ) + 1) ^ 2) := by
    have hnat : Summable fun n : ℕ ↦ 1 / (n : ℝ) ^ 2 :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    have hshift : Summable fun i : ℕ ↦ 1 / ((i : ℝ) + 1) ^ 2 := by
      simpa using (summable_nat_add_iff 1).mpr hnat
    exact hshift.mul_left ((k.factorial : ℝ) / d₀ ^ k)
  refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun i ↦ ?_) hbase
  let y : ℝ := d₀ * ((i : ℝ) + 1) ^ α⁻¹
  have hy_nn : 0 ≤ y := by positivity
  have hy_pos : 0 < y := by positivity
  have hpow_le : y ^ k / (k.factorial : ℝ) ≤ Real.exp y :=
    Real.pow_div_factorial_le_exp y hy_nn k
  have hfac_pos : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hinv_le : Real.exp (-y) ≤ (k.factorial : ℝ) / y ^ k := by
    rw [Real.exp_neg]
    calc (Real.exp y)⁻¹ ≤ (y ^ k / (k.factorial : ℝ))⁻¹ :=
          inv_anti₀ (div_pos (pow_pos hy_pos k) hfac_pos) hpow_le
      _ = (k.factorial : ℝ) / y ^ k := by rw [inv_div]
  have hi1 : (1 : ℝ) ≤ (i : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) i]
  have hrpow_ge : ((i : ℝ) + 1) ^ (2 : ℝ) ≤ ((i : ℝ) + 1) ^ ((k : ℝ) * α⁻¹) :=
    Real.rpow_le_rpow_of_exponent_le hi1 hk_ge
  have hy_pow : y ^ k = d₀ ^ k * ((i : ℝ) + 1) ^ ((k : ℝ) * α⁻¹) := by
    dsimp [y]
    rw [mul_pow, ← Real.rpow_natCast (((i : ℝ) + 1) ^ α⁻¹) k, ← Real.rpow_mul (by positivity)]
    congr 2
    ring
  refine hinv_le.trans ?_
  rw [hy_pow]
  have hden : d₀ ^ k * ((i : ℝ) + 1) ^ (2 : ℝ) ≤ d₀ ^ k * ((i : ℝ) + 1) ^ ((k : ℝ) * α⁻¹) :=
    mul_le_mul_of_nonneg_left hrpow_ge (pow_nonneg hd₀.le k)
  calc (k.factorial : ℝ) / (d₀ ^ k * ((i : ℝ) + 1) ^ ((k : ℝ) * α⁻¹))
      ≤ (k.factorial : ℝ) / (d₀ ^ k * ((i : ℝ) + 1) ^ (2 : ℝ)) :=
        div_le_div_of_nonneg_left hfac_pos.le (by positivity) hden
    _ = ((k.factorial : ℝ) / d₀ ^ k) * (1 / ((i : ℝ) + 1) ^ 2) := by
        rw [show ((i : ℝ) + 1) ^ (2 : ℝ) = ((i : ℝ) + 1) ^ (2 : ℕ) by norm_cast]
        rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv, div_eq_mul_inv]
        ring

/-- Almost-sure absolute summability of the shot noise terms:
$\sum_{i=0}^\infty \exp(-(\beta \max(0, \Gamma_i) / (T\theta))^{1/\alpha}) \|Y_i\| < \infty$ a.s. -/
theorem ae_summable_norm_shotNoiseTerm {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α β T θ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hT : 0 < T) (hθ : 0 < θ)
    {ν₁ : Measure (Vec d)}
    (hfin : (∫⁻ y in {y : Vec d | 2 < ‖y‖}, ENNReal.ofReal ((Real.log ‖y‖) ^ α) ∂ν₁) < ∞)
    {E : ℕ → Ω → ℝ} (hE_meas : ∀ k, Measurable (E k)) (hE_indep : iIndepFun E P)
    (hE_law : ∀ k, HasLaw (E k) (expMeasure 1) P)
    {Y : ℕ → Ω → Vec d} (hY_law : ∀ i, HasLaw (Y i) ν₁ P) :
    ∀ᵐ ω ∂P, Summable fun i : ℕ ↦
      Real.exp (-((β * max 0 (partialSumSeq E i ω) / (T * θ)) ^ α⁻¹)) * ‖Y i ω‖ := by
  have hP := hE_indep.isProbabilityMeasure
  let c₀ : ℝ := β / (2 * T * θ)
  have hc₀ : 0 < c₀ := by positivity
  let c : ℝ := c₀ / (2 : ℝ) ^ α
  have hc : 0 < c := by positivity
  let d₀ : ℝ := (1 / 2 : ℝ) * c₀ ^ α⁻¹
  have hd₀ : 0 < d₀ := by positivity
  have hsum_maj : Summable fun i : ℕ ↦ 2 * Real.exp (-(d₀ * ((i : ℝ) + 1) ^ α⁻¹)) :=
    (summable_exp_neg_rpow_nat hα hd₀).mul_left 2
  filter_upwards [ae_eventually_half_lt_partialSumSeq hE_meas hE_indep hE_law,
    ae_eventually_log_norm_rpow_lt hc hfin hY_law] with ω hΓ hY
  rw [eventually_atTop] at hΓ hY
  obtain ⟨N₁, hN₁⟩ := hΓ
  obtain ⟨N₂, hN₂⟩ := hY
  let N : ℕ := max N₁ N₂
  rw [← summable_nat_add_iff N]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ ?_)
    ((summable_nat_add_iff N).mpr hsum_maj)
  let i : ℕ := j + N
  have hΓi : ((i : ℝ) + 1) / 2 < partialSumSeq E i ω :=
    hN₁ i (le_trans (le_max_left _ _) (Nat.le_add_left N j))
  have hYi : ‖Y i ω‖ ≤ 2 ∨ (Real.log ‖Y i ω‖) ^ α < c * ((i : ℝ) + 1) :=
    hN₂ i (le_trans (le_max_right _ _) (Nat.le_add_left N j))
  have hi_pos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have hΓ_pos : 0 < partialSumSeq E i ω := lt_trans (by positivity) hΓi
  have harg : c₀ * ((i : ℝ) + 1) ≤ β * max 0 (partialSumSeq E i ω) / (T * θ) := by
    rw [max_eq_right hΓ_pos.le]
    calc c₀ * ((i : ℝ) + 1) = (β * (((i : ℝ) + 1) / 2)) / (T * θ) := by dsimp [c₀]; ring
      _ ≤ (β * partialSumSeq E i ω) / (T * θ) := by gcongr
  have hexp_le :
      Real.exp (-((β * max 0 (partialSumSeq E i ω) / (T * θ)) ^ α⁻¹)) ≤
        Real.exp (-((c₀ * ((i : ℝ) + 1)) ^ α⁻¹)) :=
    Real.exp_le_exp.mpr (neg_le_neg (Real.rpow_le_rpow (by positivity) harg (inv_pos.mpr hα).le))
  have hc_pow : (c * ((i : ℝ) + 1)) ^ α⁻¹ = d₀ * ((i : ℝ) + 1) ^ α⁻¹ := by
    have h2 : ((2 : ℝ) ^ α) ^ α⁻¹ = 2 := by
      rw [← Real.rpow_mul zero_le_two, mul_inv_cancel₀ hα.ne', Real.rpow_one]
    have hc_eq : c ^ α⁻¹ = d₀ := by
      dsimp [c, d₀]; rw [Real.div_rpow hc₀.le (Real.rpow_nonneg zero_le_two _), h2]; ring
    rw [Real.mul_rpow hc.le hi_pos.le, hc_eq]
  have hbase_pow : (c₀ * ((i : ℝ) + 1)) ^ α⁻¹ = 2 * (d₀ * ((i : ℝ) + 1) ^ α⁻¹) := by
    rw [Real.mul_rpow hc₀.le hi_pos.le]; dsimp [d₀]; ring
  by_cases hY_le2 : ‖Y i ω‖ ≤ 2
  · calc Real.exp (-((β * max 0 (partialSumSeq E i ω) / (T * θ)) ^ α⁻¹)) * ‖Y i ω‖
        ≤ Real.exp (-((c₀ * ((i : ℝ) + 1)) ^ α⁻¹)) * 2 :=
          mul_le_mul hexp_le hY_le2 (norm_nonneg _) (Real.exp_pos _).le
      _ ≤ Real.exp (-(d₀ * ((i : ℝ) + 1) ^ α⁻¹)) * 2 := by
          gcongr; nlinarith [Real.rpow_pos_of_pos (mul_pos hc₀ hi_pos) α⁻¹]
      _ = 2 * Real.exp (-(d₀ * ((i : ℝ) + 1) ^ α⁻¹)) := mul_comm _ _
  · push Not at hY_le2
    have hY_log : (Real.log ‖Y i ω‖) ^ α < c * ((i : ℝ) + 1) := hYi.resolve_left hY_le2.not_ge
    have hlog_pos : 0 < Real.log ‖Y i ω‖ := Real.log_pos (by linarith)
    have hlog_lt : Real.log ‖Y i ω‖ < d₀ * ((i : ℝ) + 1) ^ α⁻¹ := by
      have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg hlog_pos.le α) hY_log (inv_pos.mpr hα)
      rw [← Real.rpow_mul hlog_pos.le, mul_inv_cancel₀ hα.ne', Real.rpow_one, hc_pow] at h1
      exact h1
    have hY_le_exp : ‖Y i ω‖ ≤ Real.exp (d₀ * ((i : ℝ) + 1) ^ α⁻¹) := by
      calc ‖Y i ω‖ = Real.exp (Real.log ‖Y i ω‖) := (Real.exp_log (by linarith)).symm
        _ ≤ Real.exp (d₀ * ((i : ℝ) + 1) ^ α⁻¹) := Real.exp_le_exp.mpr hlog_lt.le
    calc Real.exp (-((β * max 0 (partialSumSeq E i ω) / (T * θ)) ^ α⁻¹)) * ‖Y i ω‖
        ≤ Real.exp (-((c₀ * ((i : ℝ) + 1)) ^ α⁻¹)) * Real.exp (d₀ * ((i : ℝ) + 1) ^ α⁻¹) :=
          mul_le_mul hexp_le hY_le_exp (norm_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (-(d₀ * ((i : ℝ) + 1) ^ α⁻¹)) := by
          rw [hbase_pow, ← Real.exp_add]; congr 1; ring
      _ ≤ 2 * Real.exp (-(d₀ * ((i : ℝ) + 1) ^ α⁻¹)) := by
          linarith [Real.exp_pos (-(d₀ * ((i : ℝ) + 1) ^ α⁻¹))]

/-- **Almost-sure uniform convergence** of `shotNoiseSeries` on $[0, T]$ (and in fact on all of
$\mathbb{R}$): partial sums converge uniformly on `Icc 0 T` almost surely. -/
theorem ae_tendstoUniformlyOn_shotNoiseSeries {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α β T θ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hT : 0 < T) (hθ : 0 < θ)
    (γ : Vec d) {ν₁ : Measure (Vec d)}
    (hfin : (∫⁻ y in {y : Vec d | 2 < ‖y‖}, ENNReal.ofReal ((Real.log ‖y‖) ^ α) ∂ν₁) < ∞)
    {E V : ℕ → Ω → ℝ} {Y : ℕ → Ω → Vec d}
    (hE_meas : ∀ k, Measurable (E k)) (hE_indep : iIndepFun E P)
    (hE_law : ∀ k, HasLaw (E k) (expMeasure 1) P) (hY_law : ∀ i, HasLaw (Y i) ν₁ P) :
    ∀ᵐ ω ∂P, TendstoUniformlyOn
      (fun N t ↦ t • γ + ∑ i ∈ Finset.range N,
        shotNoiseTerm α β T θ (partialSumSeq E) V Y t i ω)
      (fun t ↦ shotNoiseSeries α β T θ γ (partialSumSeq E) V Y t ω)
      atTop (Icc 0 T) := by
  filter_upwards [ae_summable_norm_shotNoiseTerm hα hβ hT hθ hfin hE_meas hE_indep hE_law hY_law]
    with ω hsum
  have hseries := tendstoUniformlyOn_tsum_nat hsum (s := Icc 0 T)
    (f := fun i t ↦ shotNoiseTerm α β T θ (partialSumSeq E) V Y t i ω) fun i t _ ↦ by
      dsimp only [shotNoiseTerm]; split_ifs
      · rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      · simp [mul_nonneg (Real.exp_pos _).le (norm_nonneg _)]
  rw [Metric.tendstoUniformlyOn_iff] at hseries ⊢
  intro ε hε
  filter_upwards [hseries ε hε] with N hN t ht
  simpa [shotNoiseSeries_def, dist_eq_norm] using hN t ht

/-! ### 3. Sample-path càdlàg regularity, zero at `0`, and stochastic continuity -/

private lemma tendsto_finset_sum' {α ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] {l : Filter α} (s : Finset ι) {f : ι → α → E} {a : ι → E}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma isRightContinuous_shotNoiseTerm {d : ℕ} {Ω : Type*} {α β T θ : ℝ} (hT : 0 < T)
    (Γ V : ℕ → Ω → ℝ) (Y : ℕ → Ω → Vec d) (i : ℕ) (ω : Ω) (t : ℝ) :
    Tendsto (fun s ↦ shotNoiseTerm α β T θ Γ V Y s i ω) (𝓝[>] t)
      (𝓝 (shotNoiseTerm α β T θ Γ V Y t i ω)) := by
  dsimp only [shotNoiseTerm]
  by_cases hv : V i ω ∈ Icc (0 : ℝ) (t / T)
  · simp only [hv, ↓reduceIte]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
    have hmem : V i ω ∈ Icc (0 : ℝ) (s / T) :=
      ⟨hv.1, hv.2.trans (div_le_div_of_nonneg_right hs.le hT.le)⟩
    simp [hmem]
  · simp only [hv, ↓reduceIte]
    rw [mem_Icc, not_and_or, not_le, not_le] at hv
    rcases hv with hv0 | hvt
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s _
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 (not_le.mpr hv0)]
    · have ht_lt : t < V i ω * T := (div_lt_iff₀ hT).mp hvt
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT ht_lt] with s hs
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 (not_le.mpr ((div_lt_iff₀ hT).mpr hs.2))]

private lemma exists_nhdsLT_shotNoiseTerm {d : ℕ} {Ω : Type*} {α β T θ : ℝ} (hT : 0 < T)
    (Γ V : ℕ → Ω → ℝ) (Y : ℕ → Ω → Vec d) (i : ℕ) (ω : Ω) (t : ℝ) :
    ∃ l, Tendsto (fun s ↦ shotNoiseTerm α β T θ Γ V Y s i ω) (𝓝[<] t) (𝓝 l) := by
  dsimp only [shotNoiseTerm]
  by_cases hv : 0 ≤ V i ω ∧ V i ω < t / T
  · refine ⟨(Real.exp (-((β * max 0 (Γ i ω) / (T * θ)) ^ α⁻¹))) • Y i ω,
      tendsto_const_nhds.congr' ?_⟩
    filter_upwards [Ioo_mem_nhdsLT ((lt_div_iff₀ hT).mp hv.2)] with s hs
    have hmem : V i ω ∈ Icc (0 : ℝ) (s / T) := ⟨hv.1, (le_div_iff₀ hT).mpr hs.1.le⟩
    simp [hmem]
  · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
    rw [not_and_or, not_le, not_lt] at hv
    filter_upwards [self_mem_nhdsWithin] with s (hs : s < t)
    rcases hv with hv0 | htv
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 (not_le.mpr hv0)]
    · rw [ite_eq_right_iff.mpr fun h ↦
        absurd h.2 (not_le.mpr ((div_lt_div_of_pos_right hs hT).trans_le htv))]

private lemma tendsto_nhdsGT_of_tendstoUniformlyOn {E : Type*} [NormedAddCommGroup E]
    {F : ℕ → ℝ → E} {f : ℝ → E} {T t : ℝ} (ht : t ∈ Ico 0 T)
    (hunif : TendstoUniformlyOn F f atTop (Icc 0 T))
    (hF : ∀ N, Tendsto (F N) (𝓝[>] t) (𝓝 (F N t))) :
    Tendsto f (𝓝[>] t) (𝓝 (f t)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (Metric.tendstoUniformlyOn_iff.mp hunif (ε / 3) (by positivity))
  have hFN := (Metric.tendsto_nhds.mp (hF N)) (ε / 3) (by positivity)
  have hIoc : Ioc t T ∈ 𝓝[>] t := inter_mem_nhdsWithin (Ioi t) (Iic_mem_nhds ht.2)
  filter_upwards [hFN, hIoc] with s hs_FN hs_Ioc
  have h1 : dist (f s) (F N s) < ε / 3 := hN N le_rfl s ⟨ht.1.trans hs_Ioc.1.le, hs_Ioc.2⟩
  have h3 : dist (F N t) (f t) < ε / 3 :=
    dist_comm (f t) (F N t) ▸ hN N le_rfl t (Ico_subset_Icc_self ht)
  linarith [dist_triangle4 (f s) (F N s) (F N t) (f t), hs_FN]

private lemma exists_nhdsLT_of_tendstoUniformlyOn {E : Type*} [NormedAddCommGroup E]
    [CompleteSpace E] {F : ℕ → ℝ → E} {f : ℝ → E} {T t : ℝ} (ht : t ∈ Ioc 0 T)
    (hunif : TendstoUniformlyOn F f atTop (Icc 0 T))
    (hF : ∀ N, ∃ l, Tendsto (F N) (𝓝[<] t) (𝓝 l)) :
    ∃ l, Tendsto f (𝓝[<] t) (𝓝 l) := by
  have hcauchy : Cauchy (Filter.map f (𝓝[<] t)) := by
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp hunif (ε / 3) (by positivity))
    obtain ⟨l, hl⟩ := hF N
    have hl_ev := (Metric.tendsto_nhds.mp hl) (ε / 6) (by positivity)
    have hIco : Ico 0 t ∈ 𝓝[<] t := by
      rw [← Ici_inter_Iio]
      exact inter_mem (nhdsWithin_le_nhds (Ici_mem_nhds ht.1)) self_mem_nhdsWithin
    refine ⟨f '' (Ico 0 t ∩ {s | dist (F N s) l < ε / 6}),
      Filter.mem_map.mpr (Filter.mem_of_superset (inter_mem hIco hl_ev)
        fun s hs ↦ ⟨s, hs, rfl⟩), ?_⟩
    rintro x ⟨s₁, ⟨hs₁_Ico, hs₁_F⟩, rfl⟩ y ⟨s₂, ⟨hs₂_Ico, hs₂_F⟩, rfl⟩
    have h1 : dist (f s₁) (F N s₁) < ε / 3 :=
      hN N le_rfl s₁ ⟨hs₁_Ico.1, hs₁_Ico.2.le.trans ht.2⟩
    have h2 : dist (F N s₁) (F N s₂) < ε / 3 :=
      (dist_triangle (F N s₁) l (F N s₂)).trans_lt (by
        have h2a : dist (F N s₁) l < ε / 6 := hs₁_F
        have h2b : dist l (F N s₂) < ε / 6 := dist_comm (F N s₂) l ▸ hs₂_F
        linarith)
    have h3 : dist (F N s₂) (f s₂) < ε / 3 :=
      dist_comm (f s₂) (F N s₂) ▸ hN N le_rfl s₂ ⟨hs₂_Ico.1, hs₂_Ico.2.le.trans ht.2⟩
    linarith [dist_triangle4 (f s₁) (F N s₁) (F N s₂) (f s₂)]
  exact CompleteSpace.complete hcauchy

private lemma continuousAt_of_tendstoUniformly {E : Type*} [NormedAddCommGroup E]
    {F : ℕ → ℝ → E} {f : ℝ → E} {t : ℝ} (hunif : TendstoUniformly F f atTop)
    (hF : ∀ N, ContinuousAt (F N) t) : ContinuousAt f t := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (Metric.tendstoUniformly_iff.mp hunif (ε / 3) (by positivity))
  obtain ⟨δ, hδ, hFδ⟩ := Metric.continuousAt_iff.mp (hF N) (ε / 3) (by positivity)
  refine ⟨δ, hδ, fun {s} hs ↦ ?_⟩
  have h1 : dist (f s) (F N s) < ε / 3 := hN N le_rfl s
  have h2 : dist (F N s) (F N t) < ε / 3 := hFδ hs
  have h3 : dist (F N t) (f t) < ε / 3 := dist_comm (f t) (F N t) ▸ hN N le_rfl t
  linarith [dist_triangle4 (f s) (F N s) (F N t) (f t)]

/-- Almost surely, `shotNoiseSeries` vanishes at $t = 0$. -/
theorem ae_shotNoiseSeries_zero {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α β T θ : ℝ} (γ : Vec d) (Γ : ℕ → Ω → ℝ)
    {V : ℕ → Ω → ℝ} {Y : ℕ → Ω → Vec d}
    (hV_law : ∀ i, HasLaw (V i) (TauCeti.Probability.uniformMeasure 0 1) P) :
    ∀ᵐ ω ∂P, shotNoiseSeries α β T θ γ Γ V Y 0 ω = 0 := by
  have hV_pos : ∀ᵐ ω ∂P, ∀ i : ℕ, 0 < V i ω := by
    rw [ae_all_iff]
    intro i
    filter_upwards [(hV_law i).ae_iff measurableSet_Ioc.mem |>.mpr
      TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with ω hω
    exact hω.1
  filter_upwards [hV_pos] with ω hω
  simp only [shotNoiseSeries_def, zero_smul, zero_add]
  have hterm : ∀ i : ℕ, shotNoiseTerm α β T θ Γ V Y 0 i ω = 0 := fun i ↦ by
    dsimp [shotNoiseTerm]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd (zero_div T ▸ h.2) (hω i).not_ge]
  simp [hterm]

/-- Almost every sample path of `shotNoiseSeries` is right-continuous on $[0, T)$ and has left
limits on $(0, T]$. -/
theorem ae_cadlagOn_shotNoiseSeries {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α β T θ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hT : 0 < T) (hθ : 0 < θ) (γ : Vec d)
    {ν₁ : Measure (Vec d)}
    (hfin : (∫⁻ y in {y : Vec d | 2 < ‖y‖}, ENNReal.ofReal ((Real.log ‖y‖) ^ α) ∂ν₁) < ∞)
    {E V : ℕ → Ω → ℝ} {Y : ℕ → Ω → Vec d}
    (hE_meas : ∀ k, Measurable (E k)) (hE_indep : iIndepFun E P)
    (hE_law : ∀ k, HasLaw (E k) (expMeasure 1) P) (hY_law : ∀ i, HasLaw (Y i) ν₁ P) :
    (∀ᵐ ω ∂P, ∀ t ∈ Ico 0 T,
      Tendsto (fun s ↦ shotNoiseSeries α β T θ γ (partialSumSeq E) V Y s ω) (𝓝[>] t)
        (𝓝 (shotNoiseSeries α β T θ γ (partialSumSeq E) V Y t ω))) ∧
    (∀ᵐ ω ∂P, ∀ t ∈ Ioc 0 T,
      ∃ l, Tendsto (fun s ↦ shotNoiseSeries α β T θ γ (partialSumSeq E) V Y s ω) (𝓝[<] t)
        (𝓝 l)) := by
  have hunif := ae_tendstoUniformlyOn_shotNoiseSeries (V := V) hα hβ hT hθ γ hfin hE_meas hE_indep
    hE_law hY_law
  refine ⟨hunif.mono fun ω hω t ht ↦ ?_, hunif.mono fun ω hω t ht ↦ ?_⟩
  · refine tendsto_nhdsGT_of_tendstoUniformlyOn ht hω fun N ↦ ?_
    refine ((continuous_id.smul continuous_const).tendsto t).mono_left nhdsWithin_le_nhds |>.add ?_
    exact tendsto_finset_sum' _ fun i _ ↦ isRightContinuous_shotNoiseTerm hT _ V Y i ω t
  · refine exists_nhdsLT_of_tendstoUniformlyOn ht hω fun N ↦ ?_
    have hsum_ll : ∃ l : Vec d, Tendsto
        (fun s ↦ ∑ i ∈ Finset.range N, shotNoiseTerm α β T θ (partialSumSeq E) V Y s i ω)
        (𝓝[<] t) (𝓝 l) := by
      have hterm_ll : ∀ i, ∃ l, Tendsto
          (fun s ↦ shotNoiseTerm α β T θ (partialSumSeq E) V Y s i ω) (𝓝[<] t) (𝓝 l) :=
        fun i ↦ exists_nhdsLT_shotNoiseTerm hT _ V Y i ω t
      choose l hl using hterm_ll
      exact ⟨∑ i ∈ Finset.range N, l i, tendsto_finset_sum' _ fun i _ ↦ hl i⟩
    obtain ⟨l, hl⟩ := hsum_ll
    exact ⟨t • γ + l,
      (((continuous_id.smul continuous_const).tendsto t).mono_left nhdsWithin_le_nhds).add hl⟩

/-- Almost surely, `shotNoiseSeries` is continuous at any fixed $t \in [0, T]$. -/
theorem ae_continuousAt_shotNoiseSeries {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α β T θ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hT : 0 < T) (hθ : 0 < θ) (γ : Vec d)
    {ν₁ : Measure (Vec d)}
    (hfin : (∫⁻ y in {y : Vec d | 2 < ‖y‖}, ENNReal.ofReal ((Real.log ‖y‖) ^ α) ∂ν₁) < ∞)
    {E V : ℕ → Ω → ℝ} {Y : ℕ → Ω → Vec d}
    (hE_meas : ∀ k, Measurable (E k)) (hE_indep : iIndepFun E P)
    (hE_law : ∀ k, HasLaw (E k) (expMeasure 1) P)
    (hV_law : ∀ i, HasLaw (V i) (TauCeti.Probability.uniformMeasure 0 1) P)
    (hY_law : ∀ i, HasLaw (Y i) ν₁ P) (t : ℝ) :
    ∀ᵐ ω ∂P, ContinuousAt (fun s ↦ shotNoiseSeries α β T θ γ (partialSumSeq E) V Y s ω) t := by
  have hP := hE_indep.isProbabilityMeasure
  have hV_ne : ∀ᵐ ω ∂P, ∀ i : ℕ, V i ω ≠ t / T := by
    rw [ae_all_iff]; intro i; rw [ae_iff]
    have hvol : volume ({x : ℝ | x = t / T} ∩ Ioc 0 1) = 0 :=
      measure_mono_null Set.inter_subset_left (by simp)
    simpa [not_not] using
      (hV_law i).measure_eq (measurableSet_singleton (t / T)) |>.trans (by
        rw [TauCeti.Probability.uniformMeasure_apply, hvol, mul_zero])
  filter_upwards [ae_summable_norm_shotNoiseTerm hα hβ hT hθ hfin hE_meas hE_indep hE_law hY_law,
    hV_ne] with ω hsum hne
  let F : ℕ → ℝ → Vec d := fun N s ↦
    s • γ + ∑ i ∈ Finset.range N, shotNoiseTerm α β T θ (partialSumSeq E) V Y s i ω
  have hunif : TendstoUniformly F
      (fun s ↦ shotNoiseSeries α β T θ γ (partialSumSeq E) V Y s ω) atTop := by
    have hseries := tendstoUniformly_tsum_nat hsum
      (f := fun i s ↦ shotNoiseTerm α β T θ (partialSumSeq E) V Y s i ω) fun i s ↦ by
        dsimp only [shotNoiseTerm]; split_ifs
        · rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        · simp [mul_nonneg (Real.exp_pos _).le (norm_nonneg _)]
    rw [Metric.tendstoUniformly_iff] at hseries ⊢
    intro ε hε
    filter_upwards [hseries ε hε] with N hN s
    simpa [F, shotNoiseSeries_def, dist_eq_norm] using hN s
  refine continuousAt_of_tendstoUniformly hunif fun N ↦ ?_
  refine ((continuous_id.smul continuous_const).continuousAt).add
    (tendsto_finset_sum' _ fun i _ ↦ ?_)
  dsimp only [shotNoiseTerm]
  by_cases hv : V i ω ∈ Icc (0 : ℝ) (t / T)
  · have hvT_lt : V i ω * T < t := (lt_div_iff₀ hT).mp (lt_of_le_of_ne hv.2 (hne i))
    simp only [hv, ↓reduceIte]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioi_mem_nhds hvT_lt] with s hs
    have hmem : V i ω ∈ Icc (0 : ℝ) (s / T) := ⟨hv.1, (le_div_iff₀ hT).mpr hs.le⟩
    simp [hmem]
  · rw [mem_Icc, not_and_or, not_le, not_le] at hv
    rcases hv with hv0 | hvt
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 (not_le.mpr hv0)]
      refine tendsto_const_nhds.congr' (Eventually.of_forall fun s ↦ ?_)
      dsimp only
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 (not_le.mpr hv0)]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 (not_le.mpr hvt)]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Iio_mem_nhds ((div_lt_iff₀ hT).mp hvt)] with s hs
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 (not_le.mpr ((div_lt_iff₀ hT).mpr hs))]

/-- Stochastic continuity of `shotNoiseSeries` on `[0, T]`. -/
theorem tendsto_measure_norm_sub_shotNoiseSeries {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α β T θ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hT : 0 < T) (hθ : 0 < θ)
    (γ : Vec d) {ν₁ : Measure (Vec d)}
    (hfin : (∫⁻ y in {y : Vec d | 2 < ‖y‖}, ENNReal.ofReal ((Real.log ‖y‖) ^ α) ∂ν₁) < ∞)
    {E V : ℕ → Ω → ℝ} {Y : ℕ → Ω → Vec d}
    (hE_meas : ∀ k, Measurable (E k)) (hE_indep : iIndepFun E P)
    (hE_law : ∀ k, HasLaw (E k) (expMeasure 1) P)
    (hV_meas : ∀ i, Measurable (V i))
    (hV_law : ∀ i, HasLaw (V i) (TauCeti.Probability.uniformMeasure 0 1) P)
    (hY_meas : ∀ i, Measurable (Y i)) (hY_law : ∀ i, HasLaw (Y i) ν₁ P)
    (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun s ↦ P {ω | ε <
        ‖shotNoiseSeries α β T θ γ (partialSumSeq E) V Y s ω -
          shotNoiseSeries α β T θ γ (partialSumSeq E) V Y t ω‖})
      (𝓝[Icc 0 T] t) (𝓝 0) := by
  have hP := hE_indep.isProbabilityMeasure
  let X := shotNoiseSeries α β T θ γ (partialSumSeq E) V Y
  have hX_meas : ∀ s, Measurable (X s) := fun s ↦
    measurable_shotNoiseSeries α β T θ γ (measurable_partialSumSeq hE_meas) hV_meas hY_meas s
  refine tendsto_iff_seq_tendsto.mpr fun s hs_lim ↦ ?_
  let f : ℕ → Ω → ℝ := fun n ω ↦ {ω | ε < ‖X (s n) ω - X t ω‖}.indicator 1 ω
  have hf_meas : ∀ n, AEStronglyMeasurable (f n) P := fun n ↦
    (measurable_const.indicator (measurableSet_lt measurable_const
      ((hX_meas (s n)).sub (hX_meas t)).norm)).aestronglyMeasurable
  have hf_ae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ f n ω) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [ae_continuousAt_shotNoiseSeries hα hβ hT hθ γ hfin hE_meas hE_indep
      hE_law hV_law hY_law t] with ω hcont
    have hsub : Tendsto (fun n ↦ X (s n) ω - X t ω) atTop (𝓝 0) := by
      simpa [X] using (hcont.tendsto.comp (hs_lim.mono_right nhdsWithin_le_nhds)).sub
        (tendsto_const_nhds (x := X t ω))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hsub.norm.eventually (gt_mem_nhds (by simpa using hε))] with n hn
    simp [f, not_lt.mpr hn.le]
  have hint_tend : Tendsto (fun n ↦ ∫ ω, f n ω ∂P) atTop (𝓝 (0 : ℝ)) := by
    simpa using tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) hf_meas
      (integrable_const 1) (fun n ↦ ae_of_all _ fun ω ↦ by
        simp only [f, Set.indicator_apply, Pi.one_apply]; split_ifs <;> norm_num) hf_ae
  have hreal_tend : Tendsto (fun n ↦ P.real {ω | ε < ‖X (s n) ω - X t ω‖}) atTop (𝓝 0) :=
    hint_tend.congr fun n ↦ integral_indicator_one
      (measurableSet_lt measurable_const ((hX_meas (s n)).sub (hX_meas t)).norm)
  have henn : Tendsto (fun n ↦ ENNReal.ofReal (P.real {ω | ε < ‖X (s n) ω - X t ω‖}))
      atTop (𝓝 0) := by simpa using ENNReal.tendsto_ofReal hreal_tend
  refine henn.congr fun n ↦ ?_
  rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]; rfl

end

end Papers.arxiv_2305_18634
