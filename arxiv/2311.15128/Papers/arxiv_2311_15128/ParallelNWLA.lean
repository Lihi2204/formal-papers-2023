module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Liang, Venugopal V. Veeravalli,
   "Quickest Change Detection With Post-Change Density Estimation", arXiv:2311.15128,
   https://arxiv.org/abs/2311.15128, DOI: https://doi.org/10.1109/tit.2024.3418379. Original
   paper copyright (c) 2024 Yuchen Liang, Venugopal V. Veeravalli, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Papers.arxiv_2311_15128.NGLR
public import Papers.arxiv_2311_15128.NWLA

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2311_15128.ClassicalBenchmarks
import Papers.arxiv_2311_15128.NGLRRiskBridge
import Papers.arxiv_2311_15128.NWLADelayHelpers

/-!
# NGLR Product-Moment Transfer and Parallel NWLA-CuSum Optimality

Formalization under standard Lean axioms of Section V.A (`nglrMaxProdMoment`,
`lintegral_nglrProd_eq_nglrMaxProdMoment`, `satisfiesNGLRProdMoment_of_nglrMaxProdMoment_le`,
`exists_nglr_prodMoment_cubic_boundary_counterexample`) and Section V.C (`parallelNWLAStat`,
`parallelNWLAStoppingTime`, `parallelNWLA_lintegral_ge_div`,
`parallelNWLAStoppingTime_mem_falseAlarmClass`, `essSup_parallelNWLA_postChangeDelay_le`,
`wadd_parallelNWLA_eq_lintegral`, `parallelNWLA_asymptotic_optimality`,
`parallelNWLA_asymptotic_optimality_rpow`) from Liang and Veeravalli (2024),
`main.tex`, without pre-change positivity or second-moment `M₂`
hypotheses.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2311_15128

local notation "ObsSpace " d:arg => EuclideanSpace ℝ (Fin d)
local notation "TrajSpace " d:arg => ℕ → EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

section SectionVA

/-- Maximal product likelihood-ratio moment `Q(m)` starting at `k = 1` over `n ∈ [2, m]`. -/
noncomputable def nglrMaxProdMoment (μ : Measure (ObsSpace d)) (p₀ : ObsSpace d → ℝ)
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ) (m : ℕ) : ℝ≥0∞ :=
  ∫⁻ ω, (Finset.Icc 2 m).sup (fun n ↦ ∏ i ∈ Finset.Icc 1 n,
    ENNReal.ofReal (looEstimate T 1 n i ω (seqObs d i ω) / p₀ (seqObs d i ω)))
    ∂iidSeqMeasure μ p₀

theorem nglrMaxProdMoment_def (μ : Measure (ObsSpace d)) (p₀ : ObsSpace d → ℝ)
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ) (m : ℕ) :
    nglrMaxProdMoment μ p₀ T m = ∫⁻ ω, (Finset.Icc 2 m).sup (fun n ↦ ∏ i ∈ Finset.Icc 1 n,
      ENNReal.ofReal (looEstimate T 1 n i ω (seqObs d i ω) / p₀ (seqObs d i ω)))
      ∂iidSeqMeasure μ p₀ := by rfl

/-- Monotonicity of `nglrMaxProdMoment` in the horizon `m`. -/
theorem nglrMaxProdMoment_mono {μ : Measure (ObsSpace d)} {p₀ : ObsSpace d → ℝ}
    {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ} {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    nglrMaxProdMoment μ p₀ T m₁ ≤ nglrMaxProdMoment μ p₀ T m₂ :=
  lintegral_mono fun _ ↦ Finset.sup_mono (Finset.Icc_subset_Icc_right hm)

private lemma looEstimate_seqShift_eq (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ)
    {k n i : ℕ} (hk : 1 ≤ k) (hki : k ≤ i) (hin : i ≤ n) (ω : TrajSpace d) :
    looEstimate T k n i ω (seqObs d i ω) = looEstimate T 1 (n - k + 1) (i - k + 1)
      (seqShift (k - 1) ω) (seqObs d (i - k + 1) (seqShift (k - 1) ω)) := by
  have hobs : seqObs d (i - k + 1) (seqShift (k - 1) ω) = seqObs d i ω := by
    change ω (k - 1 + (i - k + 1 - 1)) = ω (i - 1); congr 1; omega
  rw [hobs, looEstimate_apply, looEstimate_apply]
  refine estimator_congr (fun m s ↦ T m s (seqObs d i ω)) (by omega) fun j hj1 hj2 ↦ ?_
  rw [looSample_def, looSample_def]
  change (if k + j < i then ω (k - 1 + j) else ω (k + j)) =
    if 1 + j < i - k + 1 then (seqShift (k - 1) ω) (1 - 1 + j) else (seqShift (k - 1) ω) (1 + j)
  rw [seqShift_apply, seqShift_apply]; split_ifs <;> first | omega | (congr 1; omega)

/-- Shift invariance of the NGLR product-moment supremum under `iidSeqMeasure μ p₀`. -/
theorem lintegral_nglrProd_eq_nglrMaxProdMoment {μ : Measure (ObsSpace d)} {p₀ : ObsSpace d → ℝ}
    {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ} (hp₀ : IsProbDensity μ p₀)
    (hT : IsLOODensityEstimator μ T) {k m : ℕ} (hk : 1 ≤ k) (_hm : 1 ≤ m) :
    ∫⁻ ω, (Finset.Icc (k + 1) (k + m)).sup (fun n ↦ ∏ i ∈ Finset.Icc k n,
        ENNReal.ofReal (looEstimate T k n i ω (seqObs d i ω) / p₀ (seqObs d i ω)))
      ∂iidSeqMeasure μ p₀ = nglrMaxProdMoment μ p₀ T (m + 1) := by
  let g (k₀ n : ℕ) (ω : TrajSpace d) : ℝ≥0∞ := ∏ i ∈ Finset.Icc k₀ n,
    ENNReal.ofReal (looEstimate T k₀ n i ω (seqObs d i ω) / p₀ (seqObs d i ω))
  let F : TrajSpace d → ℝ≥0∞ := fun ω ↦ (Finset.Icc 2 (m + 1)).sup (fun n ↦ g 1 n ω)
  have hprod_eq (n : ℕ) (hn1 : k + 1 ≤ n) (ω : TrajSpace d) :
      g k n ω = g 1 (n - k + 1) (seqShift (k - 1) ω) := by
    refine Finset.prod_bij (fun i _ ↦ i - k + 1)
      (fun i hi ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_Icc.mp hi; omega⟩)
      (fun _ hi₁ _ hi₂ h ↦ by
        have := Finset.mem_Icc.mp hi₁; have := Finset.mem_Icc.mp hi₂; omega)
      (fun i' hi' ↦ ⟨i' + k - 1, Finset.mem_Icc.mpr ⟨by have := Finset.mem_Icc.mp hi'; omega,
        by have := Finset.mem_Icc.mp hi'; omega⟩, by have := Finset.mem_Icc.mp hi'; omega⟩)
      fun i hi ↦ ?_
    obtain ⟨hki, hin⟩ := Finset.mem_Icc.mp hi
    have hobs : seqObs d (i - k + 1) (seqShift (k - 1) ω) = seqObs d i ω := by
      change ω (k - 1 + (i - k + 1 - 1)) = ω (i - 1); congr 1; omega
    rw [hobs, looEstimate_seqShift_eq T hk hki hin ω, hobs]
  have hsup_eq (ω : TrajSpace d) :
      (Finset.Icc (k + 1) (k + m)).sup (fun n ↦ g k n ω) = F (seqShift (k - 1) ω) := by
    refine le_antisymm (Finset.sup_le fun n hn ↦ ?_) (Finset.sup_le fun n' hn' ↦ ?_)
    · obtain ⟨hn1, hnm⟩ := Finset.mem_Icc.mp hn; rw [hprod_eq n hn1 ω]
      exact Finset.le_sup (f := fun n' ↦ g 1 n' (seqShift (k - 1) ω))
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    · obtain ⟨hn1, hnm⟩ := Finset.mem_Icc.mp hn'
      have hmem : n' + k - 1 ∈ Finset.Icc (k + 1) (k + m) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      exact (Finset.le_sup (f := fun n ↦ g k n ω) hmem).trans_eq'
        (by rw [hprod_eq (n' + k - 1) (by omega) ω, show n' + k - 1 - k + 1 = n' by omega])
  have hF_meas : Measurable F := by
    have hsup_meas (s : Finset ℕ) (hs : ∀ n ∈ s, Measurable (g 1 n)) :
        Measurable fun ω ↦ s.sup (fun n ↦ g 1 n ω) := by
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sup_empty]; exact measurable_const
      | @insert a s _ ih =>
        simp only [Finset.sup_insert]
        exact (hs a (Finset.mem_insert_self a s)).sup
          (ih fun n hn ↦ hs n (Finset.mem_insert_of_mem hn))
    exact hsup_meas _ fun n hn ↦ Finset.measurable_prod _ fun i _ ↦
      (((hT.measurable_looEstimate (Finset.mem_Icc.mp hn).1 i).comp
        (measurable_id.prodMk (measurable_seqObs d i))).div
        (hp₀.measurable.comp (measurable_seqObs d i))).ennreal_ofReal
  change ∫⁻ ω, (Finset.Icc (k + 1) (k + m)).sup (fun n ↦ g k n ω) ∂iidSeqMeasure μ p₀ = _
  simp_rw [hsup_eq]
  rw [← lintegral_map hF_meas (measurable_seqShift (k - 1)),
    map_seqShift_iidSeqMeasure hp₀ (k - 1), nglrMaxProdMoment_def]

/-- Stationarity transfer from `Q(m) ≤ m^3` and `m(b) ≤ b^ϑ (1 + r(b))` to
`SatisfiesNGLRProdMoment μ p₀ T m ς` for any `ς > 3 * ϑ` (`ϑ > 1`). -/
theorem satisfiesNGLRProdMoment_of_nglrMaxProdMoment_le {μ : Measure (ObsSpace d)}
    {p₀ : ObsSpace d → ℝ} {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ}
    (hp₀ : IsProbDensity μ p₀) (hT : IsLOODensityEstimator μ T)
    {m : ℝ → ℕ} {ϑ ς : ℝ} (hm_ev : ∀ᶠ b in atTop, 1 ≤ m b)
    (hQ : ∀ᶠ n : ℕ in atTop, nglrMaxProdMoment μ p₀ T n ≤ ENNReal.ofReal ((n : ℝ) ^ 3))
    (hmg : ∃ r : ℝ → ℝ, Tendsto r atTop (𝓝 0) ∧ ∀ᶠ b in atTop, (m b : ℝ) ≤ b ^ ϑ * (1 + r b))
    (hϑ : 1 < ϑ) (hς : 3 * ϑ < ς) : SatisfiesNGLRProdMoment μ p₀ T m ς := by
  have hϑ0 : 0 < ϑ := zero_lt_one.trans hϑ
  rw [satisfiesNGLRProdMoment_iff]; refine ⟨by linarith, ?_⟩
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hQ; obtain ⟨r, hr_lim, hr_bd⟩ := hmg
  have h_inv : Tendsto (fun b : ℝ ↦ b ^ (-ϑ)) atTop (𝓝 0) := tendsto_rpow_neg_atTop hϑ0
  have h_M : Tendsto (fun b : ℝ ↦ (M₀ : ℝ) * b ^ (-ϑ)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (M₀ : ℝ))).mul h_inv
  filter_upwards [eventually_gt_atTop (0 : ℝ), hm_ev, hr_bd,
    hr_lim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    h_inv.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    h_M.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 2)),
    (tendsto_rpow_atTop (sub_pos.mpr hς)).eventually_ge_atTop (8 : ℝ)] with
    b hb0 hm1 hmb hr_lt hinv_lt hM_lt hpow_ge
  refine ⟨hm1, fun k hk ↦ ?_⟩
  rw [lintegral_nglrProd_eq_nglrMaxProdMoment hp₀ hT hk hm1]
  let N := max (m b + 1) M₀; have hbϑ : 0 < b ^ ϑ := Real.rpow_pos_of_pos hb0 ϑ
  have h_m1 : (m b : ℝ) + 1 ≤ 2 * b ^ ϑ := by
    have h1 : (1 : ℝ) = b ^ ϑ * b ^ (-ϑ) := by
      rw [← Real.rpow_add hb0, add_neg_cancel, Real.rpow_zero]
    nlinarith [mul_le_mul_of_nonneg_left (by linarith : 1 + r b + b ^ (-ϑ) ≤ 2) hbϑ.le]
  have h_M0 : (M₀ : ℝ) ≤ 2 * b ^ ϑ :=
    (show (M₀ : ℝ) = ((M₀ : ℝ) * b ^ (-ϑ)) * b ^ ϑ by
      rw [mul_assoc, ← Real.rpow_add hb0, neg_add_cancel, Real.rpow_zero, mul_one]).symm ▸
      mul_le_mul_of_nonneg_right hM_lt.le hbϑ.le
  have hN_le : (N : ℝ) ≤ 2 * b ^ ϑ :=
    (show (N : ℝ) = max ((m b : ℝ) + 1) (M₀ : ℝ) by push_cast [N]; rfl) ▸ max_le h_m1 h_M0
  have hcube : (N : ℝ) ^ 3 ≤ b ^ ς := by
    calc (N : ℝ) ^ 3 ≤ (2 * b ^ ϑ) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg N) hN_le 3
      _ = 8 * b ^ (3 * ϑ) := by
          rw [mul_pow, ← Real.rpow_natCast (b ^ ϑ) 3, ← Real.rpow_mul hb0.le]; norm_num; ring_nf
      _ ≤ b ^ (ς - 3 * ϑ) * b ^ (3 * ϑ) :=
          mul_le_mul_of_nonneg_right hpow_ge (Real.rpow_nonneg hb0.le _)
      _ = b ^ ς := by rw [← Real.rpow_add hb0]; ring_nf
  exact (nglrMaxProdMoment_mono (le_max_left (m b + 1) M₀)).trans
    ((hM₀ N (le_max_right _ _)).trans (ENNReal.ofReal_le_ofReal hcube))

/-- Boundary counterexample at `ς = 3 ϑ`: `Q(m) ≤ m^3` and `m(b) ≤ b^ϑ (1 + r(b))` with
`r(b) → 0` do NOT force `Q(m(b)) ≤ b^{3ϑ}` eventually. -/
theorem exists_nglr_prodMoment_cubic_boundary_counterexample {ϑ : ℝ} (hϑ : 1 < ϑ) :
    ∃ (m : ℝ → ℕ) (r : ℝ → ℝ) (Q : ℕ → ℝ),
      Tendsto r atTop (𝓝 0) ∧ Tendsto m atTop atTop ∧ (∀ k : ℕ, 2 ≤ k → Q k ≤ (k : ℝ) ^ 3) ∧
      (∀ᶠ b in atTop, (m b : ℝ) ≤ b ^ ϑ * (1 + r b)) ∧
      ∀ᶠ b in atTop, b ^ (3 * ϑ) < Q (m b) := by
  let r : ℝ → ℝ := fun b ↦ b ^ (-(1 / 2 : ℝ))
  let m : ℝ → ℕ := fun b ↦ Nat.floor (b ^ ϑ * (1 + r b))
  refine ⟨m, r, fun k ↦ (k : ℝ) ^ 3, tendsto_rpow_neg_atTop (by norm_num), ?_,
    fun _ _ ↦ le_rfl, ?_, ?_⟩
  · exact tendsto_nat_floor_atTop.comp (tendsto_atTop_mono' _ ((eventually_gt_atTop (0 : ℝ)).mono
      fun b hb0 ↦ le_mul_of_one_le_right (Real.rpow_nonneg hb0.le _)
        (by linarith [Real.rpow_nonneg hb0.le (-(1 / 2 : ℝ))])) (tendsto_rpow_atTop (by linarith)))
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb0
    exact Nat.floor_le (mul_nonneg (Real.rpow_nonneg hb0.le _)
      (by linarith [Real.rpow_nonneg hb0.le (-(1 / 2 : ℝ))]))
  · filter_upwards [eventually_gt_atTop (0 : ℝ),
      (tendsto_rpow_atTop (by linarith : 0 < ϑ - 1 / 2)).eventually_gt_atTop 1] with b hb0 hd1
    have hsplit : b ^ ϑ * (1 + r b) = b ^ ϑ + b ^ (ϑ - 1 / 2) := by
      dsimp only [r]; rw [mul_add, mul_one, ← Real.rpow_add hb0, sub_eq_add_neg]
    have hlt : b ^ ϑ < (m b : ℝ) := by linarith [Nat.sub_one_lt_floor (b ^ ϑ * (1 + r b))]
    calc b ^ (3 * ϑ) = (b ^ ϑ) ^ 3 := by
          rw [← Real.rpow_natCast (b ^ ϑ) 3, ← Real.rpow_mul hb0.le]; congr 1; push_cast; ring
      _ < (m b : ℝ) ^ 3 := pow_lt_pow_left₀ hlt (Real.rpow_nonneg hb0.le ϑ) (by norm_num)

end SectionVA

section SectionVC

variable {μ : Measure (ObsSpace d)}

/-- Parallel NWLA-CuSum statistic `max_{1 ≤ w ≤ W_max} W̄^w(n)` in `EReal`
(`0` when `W_max = 0`). -/
noncomputable def parallelNWLAStat (p₀ : ObsSpace d → ℝ)
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ) (W_max n : ℕ)
    (ω : TrajSpace d) : EReal :=
  if h : 1 ≤ W_max then
    (Finset.Icc 1 W_max).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, h⟩⟩ fun w ↦ nwlaStat p₀ T w n ω
  else 0

theorem parallelNWLAStat_def (p₀ : ObsSpace d → ℝ)
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ) (W_max n : ℕ) (ω : TrajSpace d) :
    parallelNWLAStat p₀ T W_max n ω = if h : 1 ≤ W_max then
      (Finset.Icc 1 W_max).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, h⟩⟩ fun w ↦ nwlaStat p₀ T w n ω
    else 0 := by rfl

/-- Pointwise dominance `nwlaStat p₀ T w n ω ≤ parallelNWLAStat p₀ T W_max n ω`. -/
theorem le_parallelNWLAStat_of_mem {p₀ : ObsSpace d → ℝ}
    {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ} {w W_max n : ℕ}
    (hw : w ∈ Finset.Icc 1 W_max) (ω : TrajSpace d) :
    nwlaStat p₀ T w n ω ≤ parallelNWLAStat p₀ T W_max n ω := by
  have hW : 1 ≤ W_max := (Finset.mem_Icc.mp hw).1.trans (Finset.mem_Icc.mp hw).2
  rw [parallelNWLAStat_def]; split_ifs; exact Finset.le_sup' (fun w ↦ nwlaStat p₀ T w n ω) hw

private lemma nwlaErealIncrement_seqShift' (p₀ : ObsSpace d → ℝ)
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ)
    {w n : ℕ} (hwn : w < n) (s : ℕ) (ω : TrajSpace d) :
    nwlaErealIncrement p₀ T w n (seqShift s ω) = nwlaErealIncrement p₀ T w (s + n) ω := by
  have hwin : windowEstimate T w n (seqShift s ω) = windowEstimate T w (s + n) ω := by
    ext x; rw [windowEstimate_apply, windowEstimate_apply]
    refine congrArg (fun u ↦ T w u x) (funext fun j : Fin w ↦ ?_)
    change (seqShift s ω) (n - w + j.1 - 1) = ω (s + n - w + j.1 - 1)
    rw [seqShift_apply]; congr 1; omega
  have hobs : seqObs d n (seqShift s ω) = seqObs d (s + n) ω := by
    change (seqShift s ω) (n - 1) = ω (s + n - 1); rw [seqShift_apply]; congr 1; omega
  rw [nwlaErealIncrement_apply, nwlaErealIncrement_apply, hwin, hobs]

private lemma measurable_nwlaErealIncrement_obsFiltration' {p₀ : ObsSpace d → ℝ}
    (hp₀ : Measurable p₀) {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ}
    (hT : IsLOODensityEstimator μ T) {w n : ℕ} (hw : 1 ≤ w) (hwn : w < n) :
    Measurable[obsFiltration d n] (nwlaErealIncrement p₀ T w n) :=
  measurable_erealLogRatio.comp (((hT.measurable_uncurry hw).comp
    ((@Measurable.of_eval _ _ _ (obsFiltration d n) _ _ fun j : Fin w ↦
      measurable_seqObs_obsFiltration (by omega) (by omega)).prodMk
      (measurable_seqObs_obsFiltration (by omega) le_rfl))).prodMk
    (hp₀.comp (measurable_seqObs_obsFiltration (by omega) le_rfl)))

private lemma measurable_nwlaStat_obsFiltration' {p₀ : ObsSpace d → ℝ} (hp₀ : Measurable p₀)
    {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ} (hT : IsLOODensityEstimator μ T)
    {w : ℕ} (hw : 1 ≤ w) (n : ℕ) : Measurable[obsFiltration d n] (nwlaStat p₀ T w n) := by
  induction n with
  | zero => exact @measurable_const EReal (TrajSpace d) _ (obsFiltration d 0) 0
  | succ k ih =>
    by_cases hkw : k + 1 ≤ w
    · rw [show nwlaStat p₀ T w (k + 1) = fun _ ↦ 0 from funext (nwlaStat_of_le p₀ T hkw)]
      exact @measurable_const EReal (TrajSpace d) _ (obsFiltration d (k + 1)) 0
    · rw [show nwlaStat p₀ T w (k + 1) = fun ω ↦ max (nwlaStat p₀ T w k ω) 0 +
          nwlaErealIncrement p₀ T w (k + 1) ω from
        funext (nwlaStat_succ_of_gt p₀ T (not_le.mp hkw))]
      exact ((ih.mono ((obsFiltration d).mono (Nat.le_succ k)) le_rfl).max
        (@measurable_const EReal (TrajSpace d) _ (obsFiltration d (k + 1)) 0)).add
        (measurable_nwlaErealIncrement_obsFiltration' hp₀ hT hw (not_le.mp hkw))

/-- `parallelNWLAStat p₀ T W_max n` is measurable with respect to `obsFiltration d n`. -/
theorem measurable_parallelNWLAStat {p₀ : ObsSpace d → ℝ} (hp₀ : Measurable p₀)
    {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ} (hT : IsLOODensityEstimator μ T)
    (W_max n : ℕ) : Measurable[obsFiltration d n] (parallelNWLAStat p₀ T W_max n) := by
  change Measurable[obsFiltration d n] (fun ω ↦ if h : 1 ≤ W_max then
    (Finset.Icc 1 W_max).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, h⟩⟩ fun w ↦ nwlaStat p₀ T w n ω
    else 0)
  split_ifs with h
  · let hs : (Finset.Icc 1 W_max).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, h⟩⟩
    rw [show (fun ω : TrajSpace d ↦ (Finset.Icc 1 W_max).sup' hs fun w ↦ nwlaStat p₀ T w n ω) =
        (Finset.Icc 1 W_max).sup' hs (fun w ω ↦ nwlaStat p₀ T w n ω) from
      funext fun ω ↦ (Finset.sup'_apply (C := fun _ : TrajSpace d ↦ EReal) hs _ ω).symm]
    exact Finset.sup'_induction hs _
      (p := fun g : TrajSpace d → EReal ↦ Measurable[obsFiltration d n] g)
      (fun _ hf _ hg ↦ Measurable.sup hf hg) fun w hw ↦
      measurable_nwlaStat_obsFiltration' hp₀ hT (Finset.mem_Icc.mp hw).1 n
  · exact @measurable_const EReal (TrajSpace d) _ (obsFiltration d n) 0

/-- Parallel NWLA-CuSum stopping rule
`τ̄_par(b) = inf {n > 1 : 1 ≤ W_max ∧ (b : EReal) ≤ parallelNWLAStat p₀ T W_max n}`. -/
noncomputable def parallelNWLAStoppingTime (p₀ : ObsSpace d → ℝ)
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ) (W_max : ℕ) (b : ℝ)
    (ω : TrajSpace d) : WithTop ℕ :=
  sInf ((Nat.cast : ℕ → WithTop ℕ) ''
    {n : ℕ | 1 < n ∧ 1 ≤ W_max ∧ (b : EReal) ≤ parallelNWLAStat p₀ T W_max n ω})

theorem parallelNWLAStoppingTime_def (p₀ : ObsSpace d → ℝ)
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ) (W_max : ℕ) (b : ℝ)
    (ω : TrajSpace d) :
    parallelNWLAStoppingTime p₀ T W_max b ω = sInf ((Nat.cast : ℕ → WithTop ℕ) ''
      {n : ℕ | 1 < n ∧ 1 ≤ W_max ∧ (b : EReal) ≤ parallelNWLAStat p₀ T W_max n ω}) := by rfl

/-- Characterization `parallelNWLAStoppingTime p₀ T W_max b ω ≤ n`. -/
theorem parallelNWLAStoppingTime_le_iff {p₀ : ObsSpace d → ℝ}
    {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ} {W_max n : ℕ} {b : ℝ}
    {ω : TrajSpace d} : parallelNWLAStoppingTime p₀ T W_max b ω ≤ (n : WithTop ℕ) ↔
      ∃ k ≤ n, 1 < k ∧ 1 ≤ W_max ∧ (b : EReal) ≤ parallelNWLAStat p₀ T W_max k ω :=
  sInf_natCast_le_iff

/-- Every realization satisfies `2 ≤ parallelNWLAStoppingTime p₀ T W_max b ω`. -/
theorem two_le_parallelNWLAStoppingTime (p₀ : ObsSpace d → ℝ)
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ) (W_max : ℕ) (b : ℝ)
    (ω : TrajSpace d) : (2 : WithTop ℕ) ≤ parallelNWLAStoppingTime p₀ T W_max b ω := by
  refine le_sInf ?_; rintro _ ⟨n, ⟨hn1, _, _⟩, rfl⟩
  rw [← Nat.cast_two]; exact Nat.cast_le.mpr (by omega)

/-- `parallelNWLAStoppingTime p₀ T W_max b` is an `obsFiltration d`-stopping time. -/
theorem isStoppingTime_parallelNWLAStoppingTime {p₀ : ObsSpace d → ℝ} (hp₀ : Measurable p₀)
    {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ}
    (hT : IsLOODensityEstimator μ T) (W_max : ℕ) (b : ℝ) :
    IsStoppingTime (obsFiltration d) (parallelNWLAStoppingTime p₀ T W_max b) := fun n ↦ by
  have heq : {ω : TrajSpace d | parallelNWLAStoppingTime p₀ T W_max b ω ≤ (n : WithTop ℕ)} =
      ⋃ k ∈ Finset.Ioc 1 n, {ω | 1 ≤ W_max ∧ (b : EReal) ≤ parallelNWLAStat p₀ T W_max k ω} := by
    ext ω; simp only [mem_ofPred_eq, parallelNWLAStoppingTime_le_iff, mem_iUnion, Finset.mem_Ioc]
    exact ⟨fun ⟨k, hkn, hk1, h⟩ ↦ ⟨k, ⟨hk1, hkn⟩, h⟩, fun ⟨k, ⟨hk1, hkn⟩, h⟩ ↦ ⟨k, hkn, hk1, h⟩⟩
  change MeasurableSet[obsFiltration d n]
    {ω : TrajSpace d | parallelNWLAStoppingTime p₀ T W_max b ω ≤ (n : WithTop ℕ)}; rw [heq]
  exact Finset.measurableSet_biUnion _ fun k hk ↦ ((obsFiltration d).mono
    (Finset.mem_Ioc.mp hk).2) _ ((@MeasurableSet.const (TrajSpace d) (obsFiltration d k)
      (1 ≤ W_max)).inter (measurableSet_le
      (@measurable_const EReal (TrajSpace d) _ (obsFiltration d k) b)
      (measurable_parallelNWLAStat hp₀ hT W_max k)))

/-- Pathwise stopping-time dominance `τ̄_par(b) ≤ τ̄^w(b)` for any `w ∈ Finset.Icc 1 W_max`. -/
theorem parallelNWLAStoppingTime_le_nwlaStoppingTime {p₀ : ObsSpace d → ℝ}
    {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ} {w W_max : ℕ}
    (hw : w ∈ Finset.Icc 1 W_max) (b : ℝ) (ω : TrajSpace d) :
    parallelNWLAStoppingTime p₀ T W_max b ω ≤ nwlaStoppingTime p₀ T w b ω := by
  refine le_sInf ?_; rintro _ ⟨n, ⟨hwn, hbn⟩, rfl⟩
  have hw1 := (Finset.mem_Icc.mp hw).1; have hwW := (Finset.mem_Icc.mp hw).2
  exact sInf_le ⟨n, ⟨by omega, hw1.trans hwW, hbn.trans (le_parallelNWLAStat_of_mem hw ω)⟩, rfl⟩

private lemma measurable_comp_nat_traj {α : Type*} [MeasurableSpace α]
    {f : ℕ → TrajSpace d → α} (hf : ∀ k, Measurable (f k))
    {g : TrajSpace d → ℕ} (hg : Measurable g) : Measurable fun ω ↦ f (g ω) ω := fun s hs ↦ by
  rw [show (fun ω ↦ f (g ω) ω) ⁻¹' s = ⋃ k : ℕ, (g ⁻¹' {k}) ∩ (f k ⁻¹' s) by ext ω; simp]
  exact MeasurableSet.iUnion fun k ↦ (hg (measurableSet_singleton k)).inter (hf k hs)

/-- **Pre-change ARL lower bound for Parallel NWLA-CuSum**: for `1 ≤ W_max` and `0 < b`,
`E_∞[τ̄_par(b)] ≥ exp(b) / W_max`, without any estimator positivity assumption. -/
theorem parallelNWLA_lintegral_ge_div {p₀ : ObsSpace d → ℝ} (hp₀ : IsProbDensity μ p₀)
    {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ}
    (hT : IsLOODensityEstimator μ T) {W_max : ℕ} (hW : 1 ≤ W_max) {b : ℝ} (hb : 0 < b) :
    ENNReal.ofReal (Real.exp b / (W_max : ℝ)) ≤
      ∫⁻ ω, ENat.toENNReal (parallelNWLAStoppingTime p₀ T W_max b ω) ∂iidSeqMeasure μ p₀ := by
  let P₀ := iidSeqMeasure μ p₀; let _ := hp₀.isProbabilityMeasure_iidSeqMeasure
  let τ := parallelNWLAStoppingTime p₀ T W_max b
  have hτ_st := isStoppingTime_parallelNWLAStoppingTime hp₀.measurable hT W_max b
  have hτ_meas : Measurable τ := measurable_of_isStoppingTime hτ_st
  let S : ℕ → TrajSpace d → ℝ≥0∞ := fun n ω ↦ ∑ w ∈ Finset.Icc 1 W_max, nwlaSRENN p₀ T w n ω
  have hPhi_w (w : ℕ) (hw : w ∈ Finset.Icc 1 W_max) (N : ℕ) :
      ∫⁻ ω, nwlaSRENN p₀ T w (min N ((τ ω).untopD N)) ω ∂P₀ ≤
        ∑ n ∈ Finset.range N, P₀ {ω | ((n + 1 : ℕ) : WithTop ℕ) ≤ τ ω} := by
    induction N with
    | zero => simp [nwlaSRENN_def]
    | succ N ih =>
      let A_N : Set (TrajSpace d) := {ω | ((N + 1 : ℕ) : WithTop ℕ) ≤ τ ω}
      have hA_filt : MeasurableSet[obsFiltration d N] A_N := by
        have heq : A_N = {ω | τ ω ≤ (N : WithTop ℕ)}ᶜ := by
          ext ω; simp only [A_N, mem_compl_iff, mem_ofPred_eq, not_le]
          cases τ ω with
          | top => simp
          | coe k =>
            change ((N + 1 : ℕ) : WithTop ℕ) ≤ (k : WithTop ℕ) ↔ (N : WithTop ℕ) < (k : WithTop ℕ)
            rw [Nat.cast_le, Nat.cast_lt]; omega
        rw [heq]; exact (hτ_st N).compl
      have hA_meas : MeasurableSet A_N := (obsFiltration d).le N _ hA_filt
      have hmin_A {ω} (hω : ω ∈ A_N) (M : ℕ) (hM : M ≤ N + 1) : min M ((τ ω).untopD M) = M := by
        cases hτw : τ ω with
        | top => simp [WithTop.untopD]
        | coe k =>
          have hNk : N + 1 ≤ k := Nat.cast_le.mp (by simpa [A_N, hτw] using hω)
          change min M k = M; omega
      have hA_eq : ∫⁻ ω in A_N, nwlaSRENN p₀ T w (min (N + 1) ((τ ω).untopD (N + 1))) ω ∂P₀ =
          ∫⁻ ω in A_N, nwlaSRENN p₀ T w (N + 1) ω ∂P₀ :=
        setLIntegral_congr_fun hA_meas fun ω hω ↦
          congrArg (nwlaSRENN p₀ T w · ω) (hmin_A hω _ le_rfl)
      have hA_eq' : ∫⁻ ω in A_N, nwlaSRENN p₀ T w N ω ∂P₀ =
          ∫⁻ ω in A_N, nwlaSRENN p₀ T w (min N ((τ ω).untopD N)) ω ∂P₀ :=
        setLIntegral_congr_fun hA_meas fun ω hω ↦
          congrArg (nwlaSRENN p₀ T w · ω) (hmin_A hω N (Nat.le_succ N)).symm
      have hcompl_eq :
          ∫⁻ ω in A_Nᶜ, nwlaSRENN p₀ T w (min (N + 1) ((τ ω).untopD (N + 1))) ω ∂P₀ =
          ∫⁻ ω in A_Nᶜ, nwlaSRENN p₀ T w (min N ((τ ω).untopD N)) ω ∂P₀ :=
        setLIntegral_congr_fun hA_meas.compl fun ω hω ↦ by
          have hlt : τ ω < ((N + 1 : ℕ) : WithTop ℕ) := not_le.mp hω
          obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hlt.ne_top
          have hkN : k ≤ N := by rw [← hk] at hlt; have := Nat.cast_lt.mp hlt; omega
          rw [← hk]; congr 1; change min (N + 1) k = min N k; omega
      have hw1 := (Finset.mem_Icc.mp hw).1
      calc ∫⁻ ω, nwlaSRENN p₀ T w (min (N + 1) ((τ ω).untopD (N + 1))) ω ∂P₀
          = ∫⁻ ω in A_N, nwlaSRENN p₀ T w (min (N + 1) ((τ ω).untopD (N + 1))) ω ∂P₀ +
              ∫⁻ ω in A_Nᶜ, nwlaSRENN p₀ T w (min (N + 1) ((τ ω).untopD (N + 1))) ω ∂P₀ :=
            (lintegral_add_compl _ hA_meas).symm
        _ ≤ (P₀ A_N + ∫⁻ ω in A_N, nwlaSRENN p₀ T w N ω ∂P₀) +
              ∫⁻ ω in A_Nᶜ, nwlaSRENN p₀ T w (min N ((τ ω).untopD N)) ω ∂P₀ := by
            rw [hA_eq, hcompl_eq]; gcongr
            exact setLIntegral_nwlaSRENN_succ_le hp₀ hT hw1 hA_filt
        _ = P₀ A_N + ∫⁻ ω, nwlaSRENN p₀ T w (min N ((τ ω).untopD N)) ω ∂P₀ := by
            rw [hA_eq', add_assoc, lintegral_add_compl _ hA_meas]
        _ ≤ ∑ n ∈ Finset.range (N + 1), P₀ {ω | ((n + 1 : ℕ) : WithTop ℕ) ≤ τ ω} := by
            rw [Finset.sum_range_succ, add_comm]; exact add_le_add_left ih _
  have hPhi (N : ℕ) : ∫⁻ ω, S (min N ((τ ω).untopD N)) ω ∂P₀ ≤
      (W_max : ℝ≥0∞) * ∑ n ∈ Finset.range N, P₀ {ω | ((n + 1 : ℕ) : WithTop ℕ) ≤ τ ω} := by
    have hsum_int : ∀ s : Finset ℕ, (∀ w ∈ s, Measurable fun ω ↦ nwlaSRENN p₀ T w
        (min N ((τ ω).untopD N)) ω) →
        ∫⁻ ω, ∑ w ∈ s, nwlaSRENN p₀ T w (min N ((τ ω).untopD N)) ω ∂P₀ =
          ∑ w ∈ s, ∫⁻ ω, nwlaSRENN p₀ T w (min N ((τ ω).untopD N)) ω ∂P₀ := by
      intro s hs; induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        rw [lintegral_add_left (hs a (Finset.mem_insert_self a s)),
          ih fun w hw ↦ hs w (Finset.mem_insert_of_mem hw)]
    have hm_stop (w : ℕ) (hw : w ∈ Finset.Icc 1 W_max) :
        Measurable fun ω ↦ nwlaSRENN p₀ T w (min N ((τ ω).untopD N)) ω :=
      measurable_comp_nat_traj (fun n ↦ (measurable_nwlaSRENN hp₀.measurable hT
        (Finset.mem_Icc.mp hw).1 n).mono ((obsFiltration d).le n) le_rfl)
        ((measurable_of_countable fun t : WithTop ℕ ↦ min N (t.untopD N)).comp hτ_meas)
    change ∫⁻ ω, ∑ w ∈ Finset.Icc 1 W_max, nwlaSRENN p₀ T w (min N ((τ ω).untopD N)) ω ∂P₀ ≤ _
    rw [hsum_int _ hm_stop]
    refine (Finset.sum_le_sum fun w hw ↦ hPhi_w w hw N).trans_eq ?_
    rw [Finset.sum_const, Nat.card_Icc, show W_max + 1 - 1 = W_max by omega, nsmul_eq_mul]
  have hN_bound (N : ℕ) : ENNReal.ofReal (Real.exp b) * P₀ {ω | τ ω ≤ (N : WithTop ℕ)} ≤
      (W_max : ℝ≥0∞) * ∫⁻ ω, ENat.toENNReal (τ ω) ∂P₀ := by
    let B_N : Set (TrajSpace d) := {ω | τ ω ≤ (N : WithTop ℕ)}
    have hB_le : ENNReal.ofReal (Real.exp b) * P₀ B_N ≤
        ∫⁻ ω in B_N, S (min N ((τ ω).untopD N)) ω ∂P₀ := by
      rw [← setLIntegral_const]
      refine setLIntegral_mono' ((obsFiltration d).le N _ (hτ_st N)) fun ω hω ↦ ?_
      have hω' : τ ω ≤ (N : WithTop ℕ) := hω
      have hne_top : τ ω ≠ ⊤ := fun ht ↦ by simp [ht] at hω'
      obtain ⟨k₀, hk₀⟩ := WithTop.ne_top_iff_exists.mp hne_top
      have hk₀_le : k₀ ≤ N := Nat.cast_le.mp (hk₀ ▸ hω')
      have hk₀_le_τ : τ ω ≤ (k₀ : WithTop ℕ) := hk₀ ▸ le_rfl
      obtain ⟨j, hjk₀, hj1, hjW, hj_stat⟩ := parallelNWLAStoppingTime_le_iff.mp hk₀_le_τ
      have hτ_le_j : τ ω ≤ (j : WithTop ℕ) := by
        dsimp only [τ]; rw [parallelNWLAStoppingTime_def]
        exact sInf_le ⟨j, ⟨hj1, hjW, hj_stat⟩, rfl⟩
      obtain rfl : k₀ = j := le_antisymm (Nat.cast_le.mp (hk₀ ▸ hτ_le_j)) hjk₀
      rw [show min N ((τ ω).untopD N) = k₀ by rw [← hk₀]; change min N k₀ = k₀; omega]
      rw [parallelNWLAStat_def] at hj_stat; split_ifs at hj_stat
      obtain ⟨w, hw_mem, hw_stat⟩ := (Finset.le_sup'_iff _).mp hj_stat
      have hwk₀ : w < k₀ := by
        by_contra hkw; rw [nwlaStat_of_le p₀ T (not_lt.mp hkw)] at hw_stat
        exact not_le_of_gt (EReal.coe_lt_coe_iff.mpr hb) hw_stat
      rw [← EReal.exp_coe b]
      exact (EReal.exp_monotone hw_stat).trans
        ((exp_nwlaStat_le_nwlaSRENN p₀ T hwk₀ ω).trans
          (Finset.single_le_sum (f := fun w ↦ nwlaSRENN p₀ T w k₀ ω) (fun _ _ ↦ zero_le) hw_mem))
    calc ENNReal.ofReal (Real.exp b) * P₀ B_N
        ≤ ∫⁻ ω, S (min N ((τ ω).untopD N)) ω ∂P₀ := hB_le.trans (setLIntegral_le_lintegral _ _)
      _ ≤ (W_max : ℝ≥0∞) * ∑' n : ℕ, P₀ {ω | ((n + 1 : ℕ) : WithTop ℕ) ≤ τ ω} :=
          (hPhi N).trans (mul_le_mul_of_nonneg_left (sum_le_tsum _) zero_le)
      _ = (W_max : ℝ≥0∞) * ∫⁻ ω, ENat.toENNReal (τ ω) ∂P₀ := by
          rw [lintegral_toENNReal_eq_tsum hτ_meas]
  by_cases htop : P₀ {ω | τ ω = ⊤} = 0
  · have huniv : P₀ {ω | τ ω < ⊤} = 1 := by
      have hcompl : {ω | τ ω < ⊤} = (τ ⁻¹' {⊤})ᶜ := by ext ω; simp [lt_top_iff_ne_top]
      rw [hcompl, measure_compl (hτ_meas (measurableSet_singleton ⊤)) (measure_ne_top P₀ _),
        measure_univ, show P₀ (τ ⁻¹' {⊤}) = 0 from htop, tsub_zero]
    have hsup : ⨆ N : ℕ, P₀ {ω | τ ω ≤ (N : WithTop ℕ)} = 1 := by
      rw [← huniv, show {ω | τ ω < ⊤} = ⋃ N : ℕ, {ω | τ ω ≤ (N : WithTop ℕ)} by
        ext ω; simp only [mem_iUnion, mem_ofPred_eq, lt_top_iff_ne_top]
        exact ⟨fun h ↦ let ⟨N, hN⟩ := WithTop.ne_top_iff_exists.mp h; ⟨N, hN ▸ le_rfl⟩,
          fun ⟨N, hN⟩ ht ↦ by simp [ht] at hN⟩]
      exact (Monotone.measure_iUnion (μ := P₀) (s := fun N : ℕ ↦ {ω | τ ω ≤ (N : WithTop ℕ)})
        fun _ _ h ω (hω : τ ω ≤ _) ↦ hω.trans (Nat.cast_le.mpr h)).symm
    have hmul_le : ENNReal.ofReal (Real.exp b) ≤ (W_max : ℝ≥0∞) * ∫⁻ ω, ENat.toENNReal (τ ω) ∂P₀ :=
      calc ENNReal.ofReal (Real.exp b) = ⨆ N : ℕ, ENNReal.ofReal (Real.exp b) *
            P₀ {ω | τ ω ≤ (N : WithTop ℕ)} := by rw [← ENNReal.mul_iSup, hsup, mul_one]
        _ ≤ (W_max : ℝ≥0∞) * ∫⁻ ω, ENat.toENNReal (τ ω) ∂P₀ := iSup_le hN_bound
    rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hW), ENNReal.ofReal_natCast]
    exact ENNReal.div_le_of_le_mul' hmul_le
  · have htop_int : ∫⁻ ω, ENat.toENNReal (τ ω) ∂P₀ = ⊤ := top_unique <| by
      calc ⊤ = ∫⁻ _ in {ω | τ ω = ⊤}, (⊤ : ℝ≥0∞) ∂P₀ :=
            by rw [setLIntegral_const, ENNReal.top_mul htop]
        _ = ∫⁻ ω in {ω | τ ω = ⊤}, ENat.toENNReal (τ ω) ∂P₀ := setLIntegral_congr_fun
            (hτ_meas (measurableSet_singleton ⊤)) fun ω hω ↦ by
              simp only [mem_ofPred_eq] at hω; rw [hω]; rfl
        _ ≤ ∫⁻ ω, ENat.toENNReal (τ ω) ∂P₀ := setLIntegral_le_lintegral _ _
    rw [htop_int]; exact le_top

/-- **False alarm membership for Parallel NWLA-CuSum**: for `1 ≤ W_max` and `0 < α ≤ 1`,
`τ̄_par(|log α| + log W_max) ∈ 𝒞_α`, without any estimator positivity assumption. -/
theorem parallelNWLAStoppingTime_mem_falseAlarmClass {p₀ : ObsSpace d → ℝ}
    (hp₀ : IsProbDensity μ p₀) {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ}
    (hT : IsLOODensityEstimator μ T) {W_max : ℕ} (hW : 1 ≤ W_max) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) :
    parallelNWLAStoppingTime p₀ T W_max (|Real.log α| + Real.log (W_max : ℝ)) ∈
      falseAlarmClass μ p₀ α := by
  let _ := hp₀.isProbabilityMeasure_iidSeqMeasure
  refine ⟨isStoppingTime_parallelNWLAStoppingTime hp₀.measurable hT W_max _, ?_⟩
  rw [falseAlarmRate_le_iff, ← ENNReal.ofReal_inv_of_pos hα0]
  rcases eq_or_lt_of_le hα1 with rfl | hlt
  · rw [inv_one, ENNReal.ofReal_one, ← show ∫⁻ _, (1 : ℝ≥0∞) ∂iidSeqMeasure μ p₀ = 1 by simp]
    exact lintegral_mono fun ω ↦ ENat.toENNReal_one.symm.trans_le (ENat.toENNReal_mono
      ((by norm_cast : (1 : WithTop ℕ) ≤ 2).trans (two_le_parallelNWLAStoppingTime p₀ T W_max _ ω)))
  · have hlog_neg := Real.log_neg hα0 hlt
    have hW_pos : (0 : ℝ) < (W_max : ℝ) := Nat.cast_pos.mpr hW
    have hb : 0 < |Real.log α| + Real.log (W_max : ℝ) :=
      add_pos_of_pos_of_nonneg (abs_pos.mpr hlog_neg.ne) (Real.log_nonneg (by exact_mod_cast hW))
    have hexp : Real.exp (|Real.log α| + Real.log (W_max : ℝ)) / (W_max : ℝ) = α⁻¹ := by
      rw [Real.exp_add, abs_of_neg hlog_neg, Real.exp_neg, Real.exp_log hα0,
        Real.exp_log hW_pos, mul_div_cancel_right₀ _ hW_pos.ne']
    simpa only [hexp] using parallelNWLA_lintegral_ge_div hp₀ hT hW hb

private lemma nwlaStat_seqShift_add_le (p₀ : ObsSpace d → ℝ)
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ)
    {w k : ℕ} (s : ℕ) (hk : w + 1 ≤ k) (ω : TrajSpace d) :
    nwlaStat p₀ T w k (seqShift s ω) ≤ nwlaStat p₀ T w (s + k) ω := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction m with
  | zero =>
    rw [add_zero, nwlaStat_succ_of_gt p₀ T (Nat.lt_succ_self w), nwlaStat_of_le p₀ T le_rfl,
      max_self, zero_add, nwlaErealIncrement_seqShift' p₀ T (Nat.lt_succ_self w),
      show s + (w + 1) = (s + w) + 1 by omega, nwlaStat_succ_of_gt p₀ T (by omega),
      show s + w + 1 = s + (w + 1) by omega]
    exact (zero_add _).symm.trans_le (add_le_add (le_max_right _ (0 : EReal)) le_rfl)
  | succ m ih =>
    simp only [show w + 1 + (m + 1) = (w + 1 + m) + 1 by omega,
      show s + ((w + 1 + m) + 1) = (s + (w + 1 + m)) + 1 by omega]
    rw [nwlaStat_succ_of_gt p₀ T (by omega), nwlaErealIncrement_seqShift' p₀ T (by omega),
      nwlaStat_succ_of_gt p₀ T (by omega),
      show s + (w + 1 + m) + 1 = s + (w + 1 + m + 1) by omega]
    exact add_le_add (max_le_max (ih (by omega)) le_rfl) le_rfl

private lemma parallelNWLAStoppingTime_le_add_seqShift (p₀ : ObsSpace d → ℝ)
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ)
    (W_max ν : ℕ) {b : ℝ} (hb : 0 < b) (ω : TrajSpace d) :
    parallelNWLAStoppingTime p₀ T W_max b ω ≤
      ((ν - 1 : ℕ) : WithTop ℕ) + parallelNWLAStoppingTime p₀ T W_max b (seqShift (ν - 1) ω) := by
  cases hτ : parallelNWLAStoppingTime p₀ T W_max b (seqShift (ν - 1) ω) with
  | top => simp
  | coe k =>
    obtain ⟨j, hjk, hj1, hW, hbj⟩ := parallelNWLAStoppingTime_le_iff.mp hτ.le
    rw [parallelNWLAStat_def] at hbj; split_ifs at hbj
    obtain ⟨w, hw_mem, hbw⟩ := (Finset.le_sup'_iff _).mp hbj
    have hwj : w < j := by
      by_contra hjw; rw [nwlaStat_of_le p₀ T (not_lt.mp hjw)] at hbw
      exact not_le_of_gt (EReal.coe_lt_coe_iff.mpr hb) hbw
    change parallelNWLAStoppingTime p₀ T W_max b ω ≤ ((ν - 1 : ℕ) : WithTop ℕ) + (k : WithTop ℕ)
    rw [← Nat.cast_add]
    exact parallelNWLAStoppingTime_le_iff.mpr ⟨ν - 1 + j, Nat.add_le_add_left hjk _, by omega, hW,
      (hbw.trans (nwlaStat_seqShift_add_le p₀ T (ν - 1) hwj ω)).trans
        (le_parallelNWLAStat_of_mem hw_mem ω)⟩

/-- Conditional post-change delay bound for Parallel NWLA-CuSum when `ν ≥ 1` and `0 < b`. -/
theorem essSup_parallelNWLA_postChangeDelay_le {p₀ p₁ : ObsSpace d → ℝ}
    (hp₀ : IsProbDensity μ p₀) (hp₁ : IsProbDensity μ p₁)
    {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ}
    (hT : IsLOODensityEstimator μ T) (W_max : ℕ) {ν : ℕ} (hν : 1 ≤ ν) {b : ℝ} (hb : 0 < b) :
    essSup (condExpENNReal (changePointMeasure μ p₀ p₁ ν) (obsFiltration d (ν - 1))
        (postChangeDelay (parallelNWLAStoppingTime p₀ T W_max b) ν))
      (changePointMeasure μ p₀ p₁ ν) ≤
      ∫⁻ ω, ENat.toENNReal (parallelNWLAStoppingTime p₀ T W_max b ω) ∂iidSeqMeasure μ p₁ := by
  let Pν := changePointMeasure μ p₀ p₁ ν; let _ := isProbabilityMeasure_changePointMeasure hp₀ hp₁ ν
  have hτ_meas : Measurable (parallelNWLAStoppingTime p₀ T W_max b) :=
    measurable_of_isStoppingTime (isStoppingTime_parallelNWLAStoppingTime hp₀.measurable hT W_max b)
  let Y : TrajSpace d → ℝ≥0∞ :=
    fun ω ↦ ENat.toENNReal (parallelNWLAStoppingTime p₀ T W_max b (seqShift (ν - 1) ω))
  have hY_comap : Measurable[MeasurableSpace.comap (seqShift (ν - 1)) inferInstance] Y :=
    ((measurable_of_countable (fun t : WithTop ℕ ↦ ENat.toENNReal t)).comp hτ_meas).comp
      (comap_measurable (seqShift (ν - 1)))
  have hY_meas : Measurable Y := hY_comap.mono (measurable_seqShift (ν - 1)).comap_le le_rfl
  have hdom : postChangeDelay (parallelNWLAStoppingTime p₀ T W_max b) ν ≤ᵐ[Pν] Y :=
    Eventually.of_forall fun ω ↦ (postChangeDelay_mono
      (τ₂ := fun ω' ↦ ((ν - 1 : ℕ) : WithTop ℕ) +
        parallelNWLAStoppingTime p₀ T W_max b (seqShift (ν - 1) ω'))
      (parallelNWLAStoppingTime_le_add_seqShift p₀ T W_max ν hb ω) ν).trans_eq <| by
        dsimp only [Y]; rw [postChangeDelay_def]
        cases hτ' : parallelNWLAStoppingTime p₀ T W_max b (seqShift (ν - 1) ω) with
        | top => rfl
        | coe k =>
          exact congrArg (fun x : WithTop ℕ ↦ ENat.toENNReal x) (by
            change WithTop.some (ν - 1 + k + 1 - ν) = WithTop.some k
            exact congrArg WithTop.some (by omega))
  calc essSup (condExpENNReal Pν (obsFiltration d (ν - 1))
          (postChangeDelay (parallelNWLAStoppingTime p₀ T W_max b) ν)) Pν
      ≤ essSup (condExpENNReal Pν (obsFiltration d (ν - 1)) Y) Pν :=
        essSup_condExpENNReal_mono_ae (measurable_postChangeDelay hτ_meas ν) hY_meas hdom
    _ = ∫⁻ ω, Y ω ∂Pν := essSup_condExpENNReal_of_indep ((obsFiltration d).le (ν - 1)) hY_meas
        (indep_of_indep_of_le_right
          (indep_obsFiltration_seqShift_changePointMeasure hp₀ hp₁ ν ν) hY_comap.comap_le)
    _ = ∫⁻ ω, ENat.toENNReal (parallelNWLAStoppingTime p₀ T W_max b ω) ∂iidSeqMeasure μ p₁ := by
        let φ : TrajSpace d → ℝ≥0∞ :=
          fun ω' ↦ ENat.toENNReal (parallelNWLAStoppingTime p₀ T W_max b ω')
        have hφ : Measurable φ :=
          (measurable_of_countable (fun t : WithTop ℕ ↦ ENat.toENNReal t)).comp hτ_meas
        have hmap_int := lintegral_map (μ := Pν) hφ (measurable_seqShift (ν - 1))
        rw [map_seqShift_changePointMeasure hp₀ hp₁ le_rfl] at hmap_int; exact hmap_int.symm

/-- Worst-case delay equality `WADD(τ̄_par(b)) = E_1[τ̄_par(b)]` for `0 < b`. -/
theorem wadd_parallelNWLA_eq_lintegral {p₀ p₁ : ObsSpace d → ℝ}
    (hp₀ : IsProbDensity μ p₀) (hp₁ : IsProbDensity μ p₁)
    {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ}
    (hT : IsLOODensityEstimator μ T) (W_max : ℕ) {b : ℝ} (hb : 0 < b) :
    wadd μ p₀ p₁ (parallelNWLAStoppingTime p₀ T W_max b) =
      ∫⁻ ω, ENat.toENNReal (parallelNWLAStoppingTime p₀ T W_max b ω) ∂iidSeqMeasure μ p₁ :=
  le_antisymm
    (wadd_le_iff.mpr fun _ hν ↦ essSup_parallelNWLA_postChangeDelay_le hp₀ hp₁ hT W_max hν hb)
    (lintegral_le_wadd hp₀ hp₁ (measurable_of_isStoppingTime
      (isStoppingTime_parallelNWLAStoppingTime hp₀.measurable hT W_max b)))

private lemma sum_nwlaErealIncrement_le_nwlaStat (p₀ : ObsSpace d → ℝ)
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ) (w L : ℕ) (ω : TrajSpace d) :
    ∑ i ∈ Finset.Icc (w + 1) (w + L), nwlaErealIncrement p₀ T w i ω ≤
      nwlaStat p₀ T w (w + L) ω := by
  induction L with
  | zero => simp [nwlaStat_of_le p₀ T le_rfl]
  | succ L ih =>
    rw [show w + (L + 1) = (w + L) + 1 by omega,
      Finset.sum_Icc_succ_top (by omega : w + 1 ≤ w + L + 1),
      nwlaStat_succ_of_gt p₀ T (by omega)]
    exact add_le_add (ih.trans (le_max_left _ 0)) le_rfl

private lemma nwlaStoppingTime_lintegral_le_of_block_prob {p₀ p₁ : ObsSpace d → ℝ}
    (hp₀ : IsProbDensity μ p₀) (hp₁ : IsProbDensity μ p₁)
    {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ} (hT : IsLOODensityEstimator μ T)
    {w L : ℕ} (hw : 1 ≤ w) (hL : 1 ≤ L) (b : ℝ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    (hblock : (iidSeqMeasure μ p₁).real {ω | nwlaStat p₀ T w (w + L) ω < (b : EReal)} ≤ p) :
    ∫⁻ ω, ENat.toENNReal (nwlaStoppingTime p₀ T w b ω) ∂iidSeqMeasure μ p₁ ≤
      ENNReal.ofReal (((w + L : ℕ) : ℝ) / (1 - p)) := by
  let P₁ := iidSeqMeasure μ p₁; let _ := hp₁.isProbabilityMeasure_iidSeqMeasure
  let M := w + L; have hM : 1 ≤ M := by omega
  let τ := nwlaStoppingTime p₀ T w b
  have hτ_st := isStoppingTime_nwlaStoppingTime hp₀.measurable hT hw b
  have hτ_m := hτ_st.measurable'
  let B₀ : Set (TrajSpace d) := {ω | nwlaStat p₀ T w M ω < (b : EReal)}
  have hB₀_m : MeasurableSet B₀ := measurableSet_lt
    ((measurable_nwlaStat_obsFiltration' hp₀.measurable hT hw M).mono
      ((obsFiltration d).le M) le_rfl) measurable_const
  let A (k : ℕ) : Set (TrajSpace d) := {ω | ((k * M : ℕ) : WithTop ℕ) < τ ω}
  have hAk_filt (k : ℕ) : MeasurableSet[obsFiltration d (k * M)] (A k) := by
    have heq : A k = {ω | τ ω ≤ ((k * M : ℕ) : WithTop ℕ)}ᶜ := by
      ext ω; simp only [A, mem_compl_iff, mem_ofPred_eq, not_le]
    rw [heq]; exact (hτ_st (k * M)).compl
  have hA_sub (k : ℕ) : A (k + 1) ⊆ A k ∩ seqShift (k * M) ⁻¹' B₀ := by
    intro ω hω; simp only [A, mem_inter_iff, mem_preimage, mem_ofPred_eq] at hω ⊢
    refine ⟨lt_of_le_of_lt (Nat.cast_le.mpr (Nat.mul_le_mul_right M (Nat.le_succ k))) hω, ?_⟩
    have hnot : ¬ τ ω ≤ (((k + 1) * M : ℕ) : WithTop ℕ) := not_le_of_gt hω
    have hlt_stat : nwlaStat p₀ T w (k * M + M) ω < (b : EReal) := by
      by_contra! hge
      exact hnot (nwlaStoppingTime_le_iff.mpr
        ⟨k * M + M, le_of_eq (by ring), Nat.lt_of_lt_of_le (by dsimp only [M]; omega)
          (Nat.le_add_left M (k * M)), hge⟩)
    exact (nwlaStat_seqShift_add_le p₀ T (k * M) (by omega : w + 1 ≤ M) ω).trans_lt hlt_stat
  have hB₀_prob : P₁ B₀ ≤ ENNReal.ofReal p := by
    rw [← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal hblock
  have hPA (k : ℕ) : P₁ (A k) ≤ ENNReal.ofReal p ^ k := by
    induction k with
    | zero => rw [pow_zero]; exact prob_le_one
    | succ k ih =>
      have hind :=
        (indep_obsFiltration_seqShift_iidSeqMeasure hp₁ (k * M)).indepSet_of_measurableSet
          (hAk_filt k) (MeasurableSpace.measurableSet_comap.mpr ⟨B₀, hB₀_m, rfl⟩)
      have hshift : P₁ (seqShift (k * M) ⁻¹' B₀) = P₁ B₀ := by
        rw [← Measure.map_apply (measurable_seqShift (k * M)) hB₀_m,
          map_seqShift_iidSeqMeasure hp₁ (k * M)]
      calc P₁ (A (k + 1))
          ≤ P₁ (A k ∩ seqShift (k * M) ⁻¹' B₀) := measure_mono (hA_sub k)
        _ = P₁ (A k) * P₁ B₀ := by rw [hind.measure_inter_eq_mul, hshift]
        _ ≤ ENNReal.ofReal p ^ k * ENNReal.ofReal p := mul_le_mul' ih hB₀_prob
        _ = ENNReal.ofReal p ^ (k + 1) := by rw [pow_succ]
  let e : ℕ × Fin M ≃ ℕ :=
    { toFun := fun q ↦ q.1 * M + q.2.1
      invFun := fun j ↦ (j / M, ⟨j % M, Nat.mod_lt j hM⟩)
      left_inv := fun ⟨q, ⟨r, hr⟩⟩ ↦ Prod.ext
        (by dsimp only; rw [mul_comm, Nat.mul_add_div hM, Nat.div_eq_of_lt hr, add_zero])
        (Fin.ext (by dsimp only; rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]))
      right_inv := fun j ↦ by dsimp only; rw [mul_comm, Nat.div_add_mod] }
  have htail (j : ℕ) : P₁ {ω | ((j + 1 : ℕ) : WithTop ℕ) ≤ τ ω} ≤ ENNReal.ofReal p ^ (j / M) :=
    (measure_mono (show {ω | ((j + 1 : ℕ) : WithTop ℕ) ≤ τ ω} ⊆ A (j / M) from
      fun _ (hω : ((j + 1 : ℕ) : WithTop ℕ) ≤ τ _) ↦
        lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_of_le (Nat.div_mul_le_self j M))) hω)).trans
      (hPA (j / M))
  have hsub_one : 1 - ENNReal.ofReal p = ENNReal.ofReal (1 - p) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hp0]
  calc ∫⁻ ω, ENat.toENNReal (τ ω) ∂P₁
      = ∑' j : ℕ, P₁ {ω | ((j + 1 : ℕ) : WithTop ℕ) ≤ τ ω} := lintegral_toENNReal_eq_tsum hτ_m
    _ ≤ ∑' j : ℕ, ENNReal.ofReal p ^ (j / M) := tsum_le_tsum htail
    _ = ∑' q : ℕ × Fin M, ENNReal.ofReal p ^ (e q / M) := (e.tsum_eq _).symm
    _ = ∑' k : ℕ, ∑' _r : Fin M, ENNReal.ofReal p ^ k := by
        rw [tsum_prod']; refine tsum_congr fun k ↦ tsum_congr fun r ↦ ?_
        have hdiv : e (k, r) / M = k := by
          change (k * M + r.1) / M = k
          rw [mul_comm, Nat.mul_add_div hM, Nat.div_eq_of_lt r.2, add_zero]
        rw [hdiv]
    _ = (M : ℝ≥0∞) * ∑' k : ℕ, ENNReal.ofReal p ^ k := by
        simp_rw [tsum_fintype, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
          ENNReal.tsum_mul_left]
    _ = ENNReal.ofReal ((M : ℝ) / (1 - p)) := by
        rw [ENNReal.tsum_geometric, hsub_one, (ENNReal.ofReal_inv_of_pos (sub_pos.mpr hp1)).symm,
          ← ENNReal.ofReal_natCast M, ← ENNReal.ofReal_mul (Nat.cast_nonneg M), div_eq_mul_inv]

private lemma laiLower_block_prob_le_real {p₀ p₁ : ObsSpace d → ℝ}
    (hp₀ : IsProbDensity μ p₀) (hp₁ : IsProbDensity μ p₁)
    (hI_pos : 0 < (densityKLDiv μ p₁ p₀).toReal) (hI_fin : densityKLDiv μ p₁ p₀ ≠ ⊤)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    ∀ᶠ L : ℕ in atTop, (iidSeqMeasure μ p₁).real
      {ω | ∑ i ∈ Finset.Icc 1 L, Real.log (p₁ (seqObs d i ω) / p₀ (seqObs d i ω)) ≤
        (1 - δ) * (L : ℝ) * (densityKLDiv μ p₁ p₀).toReal} ≤ δ := by
  let _ := hp₁.isProbabilityMeasure_iidSeqMeasure
  have hlower := satisfiesLaiLowerLLR_of_kl_pos hp₀ hp₁ hI_pos hI_fin
  have hδ' : δ / 2 ∈ Ioo (0 : ℝ) 1 := ⟨half_pos hδ₀, by linarith⟩
  have hlim := ((satisfiesLaiLowerLLR_iff.mp hlower (δ / 2) hδ').comp
    (tendsto_sub_atTop_nat 1)).eventually (Iio_mem_nhds hδ₀)
  filter_upwards [hlim, eventually_ge_atTop (Nat.ceil (2 / δ) + 1)] with L hL_lt hL_ge
  let I := (densityKLDiv μ p₁ p₀).toReal
  have hL1 : 1 ≤ L := by omega
  have hmul : 2 ≤ (L : ℝ) * δ := (div_le_iff₀ hδ₀).mp
    ((Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (2 / δ) ≤ L)))
  have hcoef : (1 - δ) * (L : ℝ) ≤ (1 - δ / 2) * ((L - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hL1, Nat.cast_one]; nlinarith
  let f ν t := (changePointMeasure μ p₀ p₁ ν).real
    {ω | ∑ i ∈ Finset.Icc t (t + (L - 1)), Real.log (p₁ (seqObs d i ω) / p₀ (seqObs d i ω)) ≤
      (1 - δ / 2) * ((L - 1 : ℕ) : ℝ) * I}
  have hf ν t : f ν t ≤ 1 := by
    let _ := isProbabilityMeasure_changePointMeasure hp₀ hp₁ ν; exact probReal_le_one' _
  have hb₁ ν : BddAbove (range fun t ↦ ⨆ (_ : ν ≤ t), f ν t) :=
    ⟨1, forall_mem_range.mpr fun t ↦ Real.iSup_le (fun _ ↦ hf ν t) zero_le_one⟩
  have hb₀ : BddAbove (range fun ν ↦ ⨆ (_ : 1 ≤ ν) (t : ℕ) (_ : ν ≤ t), f ν t) :=
    ⟨1, forall_mem_range.mpr fun ν ↦ Real.iSup_le (fun _ ↦ ciSup_le fun t ↦
      Real.iSup_le (fun _ ↦ hf ν t) zero_le_one) zero_le_one⟩
  have hsup_le : f 1 1 ≤ ⨆ (ν : ℕ) (_ : 1 ≤ ν) (t : ℕ) (_ : ν ≤ t), f ν t :=
    ((@ciSup_const _ _ _ ⟨le_rfl⟩ _).symm.trans_le (le_ciSup (hb₁ 1) 1)).trans
      ((@ciSup_const _ _ _ ⟨le_rfl⟩ _).symm.trans_le (le_ciSup hb₀ 1))
  have hmono : (iidSeqMeasure μ p₁).real
      {ω | ∑ i ∈ Finset.Icc 1 L, Real.log (p₁ (seqObs d i ω) / p₀ (seqObs d i ω)) ≤
        (1 - δ) * (L : ℝ) * I} ≤ f 1 1 := by
    dsimp only [f]; rw [changePointMeasure_one, show 1 + (L - 1) = L by omega]
    exact measureReal_mono (fun ω hω ↦ hω.trans (mul_le_mul_of_nonneg_right hcoef hI_pos.le))
      (measure_ne_top _ _)
  exact (hmono.trans hsup_le).trans hL_lt.le

private lemma nwla_block_prob_le_of_kl_m2 [SigmaFinite μ] {p₀ p₁ : ObsSpace d → ℝ}
    (hp₀ : IsProbDensity μ p₀) (hp₁ : IsProbDensity μ p₁)
    (hI_pos : 0 < (densityKLDiv μ p₁ p₀).toReal) (hI_fin : densityKLDiv μ p₁ p₀ ≠ ⊤)
    {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ} (hT : IsLOODensityEstimator μ T)
    {δ b c₂ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) (1 / 4)) (hc₂ : 0 ≤ c₂) {w L : ℕ} (hw : 1 ≤ w) (hL : 1 ≤ L)
    (hb_le : b ≤ (1 - 2 * δ) * (L : ℝ) * (densityKLDiv μ p₁ p₀).toReal)
    (hkl_ne_top : klLoss μ p₁ T w (w + 1) ≠ ⊤)
    (hkl_small : (klLoss μ p₁ T w (w + 1)).toReal ≤ (δ / 2) * (densityKLDiv μ p₁ p₀).toReal)
    (hpos_w : ∀ᵐ ω ∂iidSeqMeasure μ p₁, 0 < windowEstimate T w (w + 1) ω (seqObs d (w + 1) ω))
    (hm2_w : ∫⁻ ω, ENNReal.ofReal ((Real.log (p₁ (seqObs d (w + 1) ω) /
      windowEstimate T w (w + 1) ω (seqObs d (w + 1) ω))) ^ 2) ∂iidSeqMeasure μ p₁ ≤
      ENNReal.ofReal c₂)
    (hm2_small : Real.sqrt c₂ / ((δ / 2) * (densityKLDiv μ p₁ p₀).toReal) ≤ δ)
    (htrue_le : (iidSeqMeasure μ p₁).real
      {ω | ∑ i ∈ Finset.Icc 1 L, Real.log (p₁ (seqObs d i ω) / p₀ (seqObs d i ω)) ≤
        (1 - δ) * (L : ℝ) * (densityKLDiv μ p₁ p₀).toReal} ≤ δ) :
    (iidSeqMeasure μ p₁).real {ω | nwlaStat p₀ T w (w + L) ω < (b : EReal)} ≤ 2 * δ := by
  let P₁ := iidSeqMeasure μ p₁; let _ := hp₁.isProbabilityMeasure_iidSeqMeasure
  let I := (densityKLDiv μ p₁ p₀).toReal
  let err : ℕ → TrajSpace d → ℝ := fun i ω ↦
    Real.log (p₁ (seqObs d i ω) / windowEstimate T w i ω (seqObs d i ω))
  let m_est : ℝ := (klLoss μ p₁ T w (w + 1)).toReal
  have hL_meas (i : ℕ) : Measurable (err i) :=
    Real.measurable_log.comp ((hp₁.measurable.comp (measurable_seqObs d i)).div
      ((hT.measurable_windowEstimate hw i).comp (measurable_id.prodMk (measurable_seqObs d i))))
  have hbase_props : Integrable (err (w + 1)) P₁ ∧ ∫ ω, err (w + 1) ω ∂P₁ = m_est := by
    have hwin_eq : err (w + 1) = fun ω ↦
        Real.log (p₁ (seqObs d (w + 1) ω) / looEstimate T 1 (w + 1) (w + 1) ω
          (seqObs d (w + 1) ω)) := by
      ext ω; simp only [err, windowEstimate_eq_looEstimate T (Nat.lt_succ_self w),
        show w + 1 - w = 1 by omega]
    have hloo_fin : looKLLoss μ p₁ T 1 (w + 1) (w + 1) ≠ ⊤ := by
      rwa [looKLLoss_eq_klLoss hp₁ T le_rfl (by omega) le_rfl, show w + 1 - 1 = w by omega]
    have hloo := integral_log_div_looEstimate_eq_toReal_looKLLoss hp₁ hT le_rfl
      (by omega : 1 ≤ w + 1) le_rfl (by omega : 1 < w + 1) hloo_fin
    rwa [← hwin_eq, looKLLoss_eq_klLoss hp₁ T le_rfl (by omega) le_rfl,
      show w + 1 - 1 = w by omega] at hloo
  obtain ⟨_, hbase_sq_le, _⟩ := integrable_sq_and_self_of_lintegral_ofReal_le (P := P₁)
    (hL_meas (w + 1)) hc₂ hm2_w
  have hi_abs_le (i : ℕ) (hi : i ∈ Finset.Icc (w + 1) (w + L)) :
      Integrable (fun ω ↦ |err i ω - m_est|) P₁ ∧
      ∫ ω, |err i ω - m_est| ∂P₁ ≤ Real.sqrt c₂ := by
    have hwi : w < i := (Finset.mem_Icc.mp hi).1
    have hshift : err i = fun ω ↦ err (w + 1) (seqShift (i - w - 1) ω) := by
      ext ω; dsimp only [err]
      rw [windowEstimate_seqShift_of_gt T hwi ω,
        show seqObs d i ω = seqObs d (w + 1) (seqShift (i - w - 1) ω) by
          simp only [seqObs_def, seqShift_apply]; congr 1; omega]
    have hsq_mom : ∫⁻ ω, ENNReal.ofReal ((err i ω) ^ 2) ∂P₁ ≤ ENNReal.ofReal c₂ := by
      rw [hshift, ← lintegral_map ((hL_meas (w + 1)).pow_const 2).ennreal_ofReal
        (measurable_seqShift (i - w - 1)), map_seqShift_iidSeqMeasure hp₁ _]
      exact hm2_w
    obtain ⟨hsq_int, hsq_le, hi_int⟩ :=
      integrable_sq_and_self_of_lintegral_ofReal_le (P := P₁) (hL_meas i) hc₂ hsq_mom
    have hi_mean : ∫ ω, err i ω ∂P₁ = m_est := by
      rw [hshift, ← integral_map (measurable_seqShift (i - w - 1)).aemeasurable
        (hL_meas (w + 1)).aestronglyMeasurable, map_seqShift_iidSeqMeasure hp₁ _]
      exact hbase_props.2
    have hdom_eq : (fun ω ↦ (err i ω - m_est) ^ 2) =
        fun ω ↦ (err i ω) ^ 2 - 2 * m_est * err i ω + m_est ^ 2 := funext fun ω ↦ by ring
    have hdom_int : Integrable (fun ω ↦ (err i ω - m_est) ^ 2) P₁ := by
      rw [hdom_eq]; exact (hsq_int.sub (hi_int.const_mul (2 * m_est))).add (integrable_const _)
    have hdom_le : ∫ ω, (err i ω - m_est) ^ 2 ∂P₁ ≤ c₂ := by
      have hvar_id : ∫ ω, (err i ω - m_est) ^ 2 ∂P₁ = ∫ ω, (err i ω) ^ 2 ∂P₁ - m_est ^ 2 := by
        rw [hdom_eq, integral_add (f := fun ω ↦ (err i ω) ^ 2 - 2 * m_est * err i ω)
            (g := fun _ ↦ m_est ^ 2) (hsq_int.sub (hi_int.const_mul _)) (integrable_const _),
          integral_sub (f := fun ω ↦ (err i ω) ^ 2) (g := fun ω ↦ 2 * m_est * err i ω)
            hsq_int (hi_int.const_mul _),
          integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul, hi_mean]
        ring
      linarith [sq_nonneg m_est]
    exact integral_le_sqrt_of_sq_le_dom
      (continuous_abs.measurable.comp ((hL_meas i).sub_const m_est)) hdom_int
      (Eventually.of_forall fun ω ↦ by dsimp only [Function.comp_apply]; rw [sq_abs]) hdom_le
  let R_est : TrajSpace d → ℝ := fun ω ↦ ∑ i ∈ Finset.Icc (w + 1) (w + L), err i ω
  let S₁ : Set (TrajSpace d) :=
    {ω | ∑ i ∈ Finset.Icc (w + 1) (w + L), Real.log (p₁ (seqObs d i ω) / p₀ (seqObs d i ω)) ≤
      (1 - δ) * (L : ℝ) * I}
  let S₂ : Set (TrajSpace d) := {ω | (δ / 2) * (L : ℝ) * I ≤ |R_est ω - (L : ℝ) * m_est|}
  let N₀ : Set (TrajSpace d) := {ω | ¬ ∀ i ∈ Finset.Icc (w + 1) (w + L),
    0 < p₁ (seqObs d i ω) ∧ 0 < p₀ (seqObs d i ω) ∧ 0 < windowEstimate T w i ω (seqObs d i ω)}
  have hS₁_prob : P₁.real S₁ ≤ δ := by
    let S₁' : Set (TrajSpace d) :=
      {ω | ∑ i ∈ Finset.Icc 1 L, Real.log (p₁ (seqObs d i ω) / p₀ (seqObs d i ω)) ≤
        (1 - δ) * (L : ℝ) * I}
    have hS₁'_m : MeasurableSet S₁' := measurableSet_le (Finset.measurable_sum _ fun i _ ↦
      (Real.measurable_log.comp (hp₁.measurable.div hp₀.measurable)).comp (measurable_seqObs d i))
      measurable_const
    have hS₁_eq : S₁ = seqShift w ⁻¹' S₁' := by
      ext ω; simp only [S₁, S₁', mem_preimage, mem_ofPred_eq]
      have hsum : ∑ i ∈ Finset.Icc (w + 1) (w + L),
            Real.log (p₁ (seqObs d i ω) / p₀ (seqObs d i ω)) =
          ∑ j ∈ Finset.Icc 1 L,
            Real.log (p₁ (seqObs d j (seqShift w ω)) / p₀ (seqObs d j (seqShift w ω))) :=
        Finset.sum_bij (fun i _ ↦ i - w)
          (fun i hi ↦ let ⟨_, _⟩ := Finset.mem_Icc.mp hi; Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          (fun i₁ hi₁ i₂ hi₂ h ↦ by
            have := Finset.mem_Icc.mp hi₁; have := Finset.mem_Icc.mp hi₂; omega)
          (fun j hj ↦ let ⟨_, _⟩ := Finset.mem_Icc.mp hj
            ⟨w + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
          fun i hi ↦ by
            have hwi := (Finset.mem_Icc.mp hi).1
            have hobs : seqObs d (i - w) (seqShift w ω) = seqObs d i ω := by
              change ω (w + (i - w - 1)) = ω (i - 1); congr 1; omega
            rw [hobs]
      rw [hsum]
    have hmap : P₁ (seqShift w ⁻¹' S₁') = P₁ S₁' := by
      rw [← Measure.map_apply (measurable_seqShift w) hS₁'_m, map_seqShift_iidSeqMeasure hp₁ w]
    simpa only [Measure.real_def, hS₁_eq, hmap] using htrue_le
  have hS₂_prob : P₁.real S₂ ≤ δ := by
    let G : TrajSpace d → ℝ := fun ω ↦ |R_est ω - (L : ℝ) * m_est|
    have hcard : ((Finset.Icc (w + 1) (w + L)).card : ℝ) = (L : ℝ) := by
      rw [Nat.card_Icc]; exact_mod_cast (by omega : w + L + 1 - (w + 1) = L)
    have hdiff_eq (ω : TrajSpace d) : R_est ω - (L : ℝ) * m_est =
        ∑ i ∈ Finset.Icc (w + 1) (w + L), (err i ω - m_est) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
    have hG_meas : Measurable G :=
      continuous_abs.measurable.comp ((Finset.measurable_sum _ fun i _ ↦ hL_meas i).sub_const _)
    have hdom_int : Integrable (fun ω ↦ ∑ i ∈ Finset.Icc (w + 1) (w + L), |err i ω - m_est|) P₁ :=
      integrable_finsetSum _ fun i hi ↦ (hi_abs_le i hi).1
    have hG_int : Integrable G P₁ := hdom_int.mono' hG_meas.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (abs_nonneg _)]
        rw [hdiff_eq ω]; exact Finset.abs_sum_le_sum_abs _ _)
    have hG_exp : ∫ ω, G ω ∂P₁ ≤ (L : ℝ) * Real.sqrt c₂ := by
      calc ∫ ω, G ω ∂P₁
          ≤ ∫ ω, ∑ i ∈ Finset.Icc (w + 1) (w + L), |err i ω - m_est| ∂P₁ :=
            integral_mono hG_int hdom_int fun ω ↦ by
              dsimp only [G]; rw [hdiff_eq ω]; exact Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i ∈ Finset.Icc (w + 1) (w + L), ∫ ω, |err i ω - m_est| ∂P₁ :=
            integral_finsetSum _ fun i hi ↦ (hi_abs_le i hi).1
        _ ≤ ∑ _i ∈ Finset.Icc (w + 1) (w + L), Real.sqrt c₂ :=
            Finset.sum_le_sum fun i hi ↦ (hi_abs_le i hi).2
        _ = (L : ℝ) * Real.sqrt c₂ := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
    have hden_pos : 0 < (δ / 2) * (L : ℝ) * I :=
      mul_pos (mul_pos (half_pos hδ.1) (Nat.cast_pos.mpr hL)) hI_pos
    have hmk := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun ω ↦ abs_nonneg (R_est ω - (L : ℝ) * m_est)) hG_int
      ((δ / 2) * (L : ℝ) * I)
    have h1 : (L : ℝ) * Real.sqrt c₂ / ((δ / 2) * (L : ℝ) * I) =
        Real.sqrt c₂ / ((δ / 2) * I) := by
      have hL_ne : (L : ℝ) ≠ 0 := (Nat.cast_pos.mpr hL).ne'
      field_simp [hL_ne, hI_pos.ne', hδ.1.ne']
    exact ((le_div_iff₀ hden_pos).mpr (mul_comm (P₁.real S₂) _ ▸ hmk.trans hG_exp)).trans
      (h1.le.trans hm2_small)
  have hN₀_zero : P₁.real N₀ = 0 := by
    have hae : ∀ᵐ ω ∂P₁, ∀ i ∈ Finset.Icc (w + 1) (w + L),
        0 < p₁ (seqObs d i ω) ∧ 0 < p₀ (seqObs d i ω) ∧
          0 < windowEstimate T w i ω (seqObs d i ω) := by
      simpa only [Finset.mem_coe] using (ae_ball_iff (Finset.countable_toSet
        (Finset.Icc (w + 1) (w + L)))).mpr fun i hi ↦
          (ae_pos_seqObs_iid hp₁ hp₁.measurable (ae_pos_of_isProbDensity hp₁) i).and
            ((ae_pos_seqObs_iid hp₁ hp₀.measurable
              (ae_pos_right_of_densityKLDiv_ne_top hp₀ hI_fin) i).and
              (ae_pos_windowEstimate_of_base hp₁ hT hw hpos_w i (Finset.mem_Icc.mp hi).1))
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mpr (ae_iff.mp hae)
  have hB_sub : {ω | nwlaStat p₀ T w (w + L) ω < (b : EReal)} ⊆ S₁ ∪ S₂ ∪ N₀ := by
    intro ω hω
    by_cases hn0 : ω ∈ N₀; · exact Or.inr hn0
    by_cases hs1 : ω ∈ S₁; · exact Or.inl (Or.inl hs1)
    refine Or.inl (Or.inr ?_)
    have hpos_i : ∀ i ∈ Finset.Icc (w + 1) (w + L),
        0 < p₁ (seqObs d i ω) ∧ 0 < p₀ (seqObs d i ω) ∧
          0 < windowEstimate T w i ω (seqObs d i ω) := by simpa [N₀] using hn0
    let φ : ℝ →+ EReal := ⟨⟨fun x : ℝ ↦ (x : EReal), EReal.coe_zero⟩, EReal.coe_add⟩
    have hsum_eq : ∑ i ∈ Finset.Icc (w + 1) (w + L), nwlaErealIncrement p₀ T w i ω =
        ((∑ i ∈ Finset.Icc (w + 1) (w + L), Real.log (p₁ (seqObs d i ω) / p₀ (seqObs d i ω)) -
          R_est ω : ℝ) : EReal) := by
      have hterm : ∀ i ∈ Finset.Icc (w + 1) (w + L), nwlaErealIncrement p₀ T w i ω =
          φ (Real.log (p₁ (seqObs d i ω) / p₀ (seqObs d i ω)) - err i ω) := fun i hi ↦ by
        obtain ⟨h1, h0, hw_p⟩ := hpos_i i hi
        rw [nwlaErealIncrement_apply, erealLogRatio_of_pos hw_p h0]; dsimp only [φ, err]
        congr 1; rw [Real.log_div hw_p.ne' h0.ne', Real.log_div h1.ne' h0.ne',
          Real.log_div h1.ne' hw_p.ne']; ring
      rw [Finset.sum_congr rfl hterm, ← map_sum φ]
      change ((∑ i ∈ Finset.Icc (w + 1) (w + L), _ : ℝ) : EReal) = _
      rw [Finset.sum_sub_distrib]
    have hlt_real :
        (∑ i ∈ Finset.Icc (w + 1) (w + L), Real.log (p₁ (seqObs d i ω) / p₀ (seqObs d i ω))) -
          R_est ω < b := by
      rw [← EReal.coe_lt_coe_iff, ← hsum_eq]
      exact (sum_nwlaErealIncrement_le_nwlaStat p₀ T w L ω).trans_lt hω
    have hS1_gt : (1 - δ) * (L : ℝ) * I <
        ∑ i ∈ Finset.Icc (w + 1) (w + L), Real.log (p₁ (seqObs d i ω) / p₀ (seqObs d i ω)) := by
      simpa [S₁] using hs1
    have hL_m : (L : ℝ) * m_est ≤ (δ / 2) * (L : ℝ) * I := by
      nlinarith [mul_le_mul_of_nonneg_left hkl_small (Nat.cast_nonneg L)]
    exact (by linarith : (δ / 2) * (L : ℝ) * I ≤ R_est ω - (L : ℝ) * m_est).trans (le_abs_self _)
  calc P₁.real {ω | nwlaStat p₀ T w (w + L) ω < (b : EReal)}
      ≤ P₁.real (S₁ ∪ S₂ ∪ N₀) := measureReal_mono hB_sub (measure_ne_top _ _)
    _ ≤ P₁.real (S₁ ∪ S₂) + P₁.real N₀ := measureReal_union_le _ _
    _ ≤ (P₁.real S₁ + P₁.real S₂) + P₁.real N₀ := add_le_add (measureReal_union_le _ _) le_rfl
    _ ≤ 2 * δ := by linarith

/-- **First-order asymptotic optimality of Parallel NWLA-CuSum**: for any window schedule
`1 ≤ w α ≤ W_max α` with `w α → ∞`, `w α = o(|log α|)`, and `log(W_max α) = o(|log α|)`,
with threshold `b_α = |log α| + log(W_max α)`, `τ̄_par(b_α) ∈ 𝒞_α` eventually and achieves
Lorden's minimax first-order optimum `~ |log α| / I`, without pre-change positivity or `M₂`. -/
theorem parallelNWLA_asymptotic_optimality [SigmaFinite μ] {p₀ p₁ : ObsSpace d → ℝ}
    (hp₀ : IsProbDensity μ p₀) (hp₁ : IsProbDensity μ p₁)
    (hI_pos : 0 < (densityKLDiv μ p₁ p₀).toReal) (hI_fin : densityKLDiv μ p₁ p₀ ≠ ⊤)
    {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ} (hT : IsLOODensityEstimator μ T)
    {C₁ β₁ C₂ β₂ : ℝ} (hC₁ : 0 ≤ C₁) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hkl : SatisfiesWindowKLBound μ p₁ T C₁ β₁)
    (hm2 : SatisfiesWindowMomentTwoBound μ p₁ T C₂ β₂)
    {w W_max : ℝ → ℕ} (hw_le : ∀ᶠ α in 𝓝[>] (0 : ℝ), 1 ≤ w α ∧ w α ≤ W_max α)
    (hw_top : Tendsto w (𝓝[>] 0) atTop)
    (hw_sublin : Tendsto (fun α : ℝ ↦ (w α : ℝ) / |Real.log α|) (𝓝[>] 0) (𝓝 0))
    (hW_subexp : Tendsto (fun α : ℝ ↦ Real.log (W_max α : ℝ) / |Real.log α|) (𝓝[>] 0) (𝓝 0)) :
    let b := fun α : ℝ ↦ |Real.log α| + Real.log (W_max α : ℝ)
    let I := (densityKLDiv μ p₁ p₀).toReal
    (∀ᶠ α in 𝓝[>] (0 : ℝ),
      parallelNWLAStoppingTime p₀ T (W_max α) (b α) ∈ falseAlarmClass μ p₀ α) ∧
    Asymptotics.IsEquivalent (𝓝[>] 0) (fun α ↦ (minimaxWADD μ p₀ p₁ α).toReal)
      (fun α ↦ |Real.log α| / I) ∧
    Asymptotics.IsEquivalent (𝓝[>] 0)
      (fun α ↦ (wadd μ p₀ p₁ (parallelNWLAStoppingTime p₀ T (W_max α) (b α))).toReal)
      (fun α ↦ |Real.log α| / I) := by
  let P₁ := iidSeqMeasure μ p₁; let _ := hp₁.isProbabilityMeasure_iidSeqMeasure
  let I := (densityKLDiv μ p₁ p₀).toReal
  let b : ℝ → ℝ := fun α ↦ |Real.log α| + Real.log (W_max α : ℝ)
  let den : ℝ → ℝ := fun α ↦ |Real.log α| / I
  have ht_log := tendsto_abs_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have hfa : ∀ᶠ α in 𝓝[>] (0 : ℝ),
      parallelNWLAStoppingTime p₀ T (W_max α) (b α) ∈ falseAlarmClass μ p₀ α := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ), hw_le] with α hα ⟨hw1, hwW⟩
    exact parallelNWLAStoppingTime_mem_falseAlarmClass hp₀ hT (hw1.trans hwW) hα.1 hα.2.le
  let C₂' := max C₂ 0
  have hc_lim {C β : ℝ} (hβ : 0 < β) : Tendsto (fun α : ℝ ↦ C / (w α : ℝ) ^ β) (𝓝[>] 0) (𝓝 0) :=
    (by simpa [div_eq_mul_inv, Real.rpow_neg (Nat.cast_nonneg _)] using (tendsto_const_nhds
      (x := C)).mul ((tendsto_rpow_neg_atTop hβ).comp tendsto_natCast_atTop_atTop) :
      Tendsto (fun n : ℕ ↦ C / (n : ℝ) ^ β) atTop (𝓝 0)).comp hw_top
  have hb_div_lim : Tendsto (fun α : ℝ ↦ b α / |Real.log α|) (𝓝[>] 0) (𝓝 1) := by
    have h1 : Tendsto (fun α : ℝ ↦ 1 + Real.log (W_max α : ℝ) / |Real.log α|)
        (𝓝[>] 0) (𝓝 1) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hW_subexp
    refine h1.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with α hα
    have hlog : |Real.log α| ≠ 0 := abs_ne_zero.mpr (Real.log_neg hα.1 hα.2).ne
    dsimp only [b]; field_simp [hlog]
  have hb_top : Tendsto b (𝓝[>] 0) atTop := by
    refine tendsto_atTop_mono' _ ?_ ht_log
    filter_upwards [hw_le] with α ⟨hw1, hwW⟩
    have hW1 : (1 : ℝ) ≤ (W_max α : ℝ) := by exact_mod_cast hw1.trans hwW
    dsimp only [b, Function.comp_apply]; linarith [Real.log_nonneg hW1]
  have hden_pos : ∀ᶠ α in 𝓝[>] (0 : ℝ), 0 < den α := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with α hα
    exact div_pos (abs_pos.mpr (Real.log_neg hα.1 hα.2).ne) hI_pos
  have hden_ne : ∀ᶠ α in 𝓝[>] (0 : ℝ), den α ≠ 0 := hden_pos.mono fun _ h ↦ h.ne'
  have hboth_eps : ∀ ε > (0 : ℝ), ∀ᶠ α in 𝓝[>] (0 : ℝ),
      |(minimaxWADD μ p₀ p₁ α).toReal / den α - 1| < ε ∧
      |(wadd μ p₀ p₁ (parallelNWLAStoppingTime p₀ T (W_max α) (b α))).toReal / den α - 1| < ε := by
    intro ε hε
    have hcont : ContinuousAt (fun t : ℝ ↦ (1 - 2 * t)⁻¹ * (1 - 2 * t)⁻¹) 0 := by
      refine ContinuousAt.mul ?_ ?_ <;> exact ContinuousAt.inv₀ (by fun_prop) (by norm_num)
    have hnear0 : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        t ∈ Ioo (0 : ℝ) (1 / 4) ∧ (1 - 2 * t)⁻¹ * (1 - 2 * t)⁻¹ < 1 + ε / 2 := by
      have hIoo : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo (0 : ℝ) (1 / 4) :=
        Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)
      have hlt : (1 - 2 * (0 : ℝ))⁻¹ * (1 - 2 * (0 : ℝ))⁻¹ < 1 + ε / 2 := by norm_num; linarith
      exact hIoo.and ((hcont.tendsto.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds hlt))
    obtain ⟨δ_r, hδr_mem, hδr_lt⟩ := hnear0.exists
    let δ : ℝ := min δ_r (ε / 2)
    have hδ_pos : 0 < δ := lt_min hδr_mem.1 (half_pos hε)
    have hδ_lt14 : δ < 1 / 4 := (min_le_left _ _).trans_lt hδr_mem.2
    have hδ_lt_eps : δ < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
    have hδ_sq_lt : (1 - 2 * δ)⁻¹ * (1 - 2 * δ)⁻¹ < 1 + ε / 2 := by
      have h1 : 0 < 1 - 2 * δ_r := by linarith [hδr_mem.2]
      have h2 : 1 - 2 * δ_r ≤ 1 - 2 * δ := by linarith [min_le_left δ_r (ε / 2)]
      exact (mul_le_mul (inv_anti₀ h1 h2) (inv_anti₀ h1 h2) (inv_nonneg.mpr (by linarith))
        (inv_nonneg.mpr h1.le)).trans_lt hδr_lt
    let L : ℝ → ℕ := fun α ↦ Nat.ceil (b α / ((1 - 2 * δ) * I)) + 2
    have hL_top : Tendsto L (𝓝[>] 0) atTop := by
      refine tendsto_atTop_mono (fun α ↦ Nat.le_add_right _ 2)
        (tendsto_nat_ceil_atTop.comp ?_)
      have hden_L : 0 < (1 - 2 * δ) * I := mul_pos (by linarith) hI_pos
      simpa [div_eq_mul_inv] using hb_top.atTop_mul_const (inv_pos.mpr hden_L)
    have h_ub_lim : Tendsto
        (fun α : ℝ ↦ (((w α + L α : ℕ) : ℝ) / (1 - 2 * δ)) / den α)
        (𝓝[>] 0) (𝓝 ((1 - 2 * δ)⁻¹ * (1 - 2 * δ)⁻¹)) := by
      have hL_div_lim : Tendsto (fun α : ℝ ↦ (L α : ℝ) / den α)
          (𝓝[>] 0) (𝓝 (1 - 2 * δ)⁻¹) := by
        have hlo : Tendsto (fun α : ℝ ↦ (b α / ((1 - 2 * δ) * I)) / den α)
            (𝓝[>] 0) (𝓝 (1 - 2 * δ)⁻¹) := by
          have h1 : Tendsto (fun α : ℝ ↦ (b α / |Real.log α|) * (1 - 2 * δ)⁻¹)
              (𝓝[>] 0) (𝓝 (1 - 2 * δ)⁻¹) := by
            simpa only [one_mul] using hb_div_lim.mul_const (1 - 2 * δ)⁻¹
          refine h1.congr' ?_
          filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with α hα
          have hlog : |Real.log α| ≠ 0 := abs_ne_zero.mpr (Real.log_neg hα.1 hα.2).ne
          dsimp only [den]
          field_simp [hlog, hI_pos.ne', (by linarith : 1 - 2 * δ ≠ 0)]
          ring_nf; rw [mul_inv_cancel_right₀ hI_pos.ne']
        have hhi : Tendsto (fun α : ℝ ↦ (b α / ((1 - 2 * δ) * I) + 3) / den α)
            (𝓝[>] 0) (𝓝 (1 - 2 * δ)⁻¹) := by
          have h3 : Tendsto (fun α : ℝ ↦ 3 / den α) (𝓝[>] 0) (𝓝 0) :=
            (tendsto_const_nhds (x := (3 : ℝ))).div_atTop (ht_log.atTop_div_const hI_pos)
          simpa only [add_div, add_zero] using hlo.add h3
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
        · filter_upwards [hden_pos] with α hden
          refine div_le_div_of_nonneg_right ?_ hden.le
          have hceil := Nat.le_ceil (b α / ((1 - 2 * δ) * I))
          dsimp only [L]; push_cast; linarith
        · filter_upwards [hden_pos, hb_top.eventually_ge_atTop 0] with α hden hb0
          refine div_le_div_of_nonneg_right ?_ hden.le
          have hlt := Nat.ceil_lt_add_one (show 0 ≤ b α / ((1 - 2 * δ) * I) from
            div_nonneg hb0 (mul_nonneg (by linarith) hI_pos.le))
          dsimp only [L]; push_cast; linarith
      have hw_den_lim : Tendsto (fun α : ℝ ↦ (w α : ℝ) / den α) (𝓝[>] 0) (𝓝 0) := by
        have h1 : Tendsto (fun α : ℝ ↦ ((w α : ℝ) / |Real.log α|) * I) (𝓝[>] 0) (𝓝 0) := by
          simpa only [zero_mul] using hw_sublin.mul_const I
        exact h1.congr fun α ↦ by
          dsimp only [den]; simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring
      have htot := (hw_den_lim.add hL_div_lim).mul_const (1 - 2 * δ)⁻¹
      rw [zero_add] at htot
      refine htot.congr' ?_
      filter_upwards with α
      rw [Nat.cast_add (w α) (L α)]; ring
    have hsqrt_lim : Tendsto (fun α : ℝ ↦
        Real.sqrt (C₂' / (w α : ℝ) ^ β₂) / ((δ / 2) * I)) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun α : ℝ ↦ Real.sqrt (C₂' / (w α : ℝ) ^ β₂)) (𝓝[>] 0) (𝓝 0) := by
        have h' := (Real.continuous_sqrt.tendsto 0).comp (hc_lim (C := C₂') hβ₂)
        rw [Real.sqrt_zero] at h'; exact h'
      simpa only [zero_div] using h0.div_const ((δ / 2) * I)
    filter_upwards [hden_pos, Ioo_mem_nhdsGT (zero_lt_one' ℝ), hfa, hw_le,
      hw_top.eventually (satisfiesWindowKLBound_iff.mp hkl),
      hw_top.eventually (satisfiesWindowMomentTwoBound_iff.mp hm2),
      (hc_lim (C := C₁) hβ₁).eventually (Iic_mem_nhds (mul_pos (half_pos hδ_pos) hI_pos)),
      hsqrt_lim.eventually (Iic_mem_nhds hδ_pos),
      hL_top.eventually (laiLower_block_prob_le_real hp₀ hp₁ hI_pos hI_fin hδ_pos
        (by linarith : δ < 1)),
      hb_top.eventually_gt_atTop 0,
      liminf_minimaxWADD_div_ge_of_kl_pos hp₀ hp₁ hI_pos hI_fin
        ⟨hδ_pos, (by linarith : δ < 1)⟩,
      h_ub_lim.eventually (Iio_mem_nhds hδ_sq_lt)] with
      α hden hα hfa_α ⟨hw1, hwW⟩ hkl_α hm2_α hkl_small hm2_small htrue_le hb_pos hmin_lb hub_lt
    have hw_pos : 0 < (w α : ℝ) := by exact_mod_cast hw1
    obtain ⟨hpos_w, hmom_w⟩ := hm2_α (w α + 1) (Nat.lt_succ_self _)
    let c₂ : ℝ := C₂' / (w α : ℝ) ^ β₂
    have hc₂_nn : 0 ≤ c₂ := div_nonneg (le_max_right _ _) (Real.rpow_nonneg hw_pos.le _)
    have hmom_L2 : ∫⁻ ω, ENNReal.ofReal ((Real.log (p₁ (seqObs d (w α + 1) ω) /
        windowEstimate T (w α) (w α + 1) ω (seqObs d (w α + 1) ω))) ^ 2) ∂P₁ ≤
        ENNReal.ofReal c₂ :=
      hmom_w.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg hw_pos.le _)))
    have hkl_le := hkl_α (w α + 1) (Nat.lt_succ_self _)
    have hkl_ne_top : klLoss μ p₁ T (w α) (w α + 1) ≠ ⊤ :=
      (hkl_le.trans_lt ENNReal.ofReal_lt_top).ne
    have hkl_real_le : (klLoss μ p₁ T (w α) (w α + 1)).toReal ≤ (δ / 2) * I := by
      have hC_nn : 0 ≤ C₁ / (w α : ℝ) ^ β₁ := div_nonneg hC₁ (Real.rpow_nonneg hw_pos.le _)
      exact ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hkl_le).trans_eq
        (ENNReal.toReal_ofReal hC_nn)).trans hkl_small
    have hbL_le : b α ≤ (1 - 2 * δ) * (L α : ℝ) * I := by
      have hden_L : 0 < (1 - 2 * δ) * I := mul_pos (by linarith) hI_pos
      have hceil : b α / ((1 - 2 * δ) * I) ≤ (L α : ℝ) :=
        (Nat.le_ceil _).trans (by dsimp only [L]; push_cast; linarith)
      exact ((div_le_iff₀ hden_L).mp hceil).trans_eq (by ring)
    have hblock : P₁.real {ω | nwlaStat p₀ T (w α) (w α + L α) ω < (b α : EReal)} ≤ 2 * δ :=
      nwla_block_prob_le_of_kl_m2 hp₀ hp₁ hI_pos hI_fin hT ⟨hδ_pos, hδ_lt14⟩ hc₂_nn hw1
        (by dsimp only [L]; omega) hbL_le hkl_ne_top hkl_real_le hpos_w hmom_L2 hm2_small htrue_le
    have hnwla_ub : ∫⁻ ω, ENat.toENNReal (nwlaStoppingTime p₀ T (w α) (b α) ω) ∂P₁ ≤
        ENNReal.ofReal (((w α + L α : ℕ) : ℝ) / (1 - 2 * δ)) :=
      nwlaStoppingTime_lintegral_le_of_block_prob hp₀ hp₁ hT hw1 (by dsimp only [L]; omega)
        (b α) (by linarith) (by linarith) hblock
    have hpar_ub : wadd μ p₀ p₁ (parallelNWLAStoppingTime p₀ T (W_max α) (b α)) ≤
        ENNReal.ofReal (((w α + L α : ℕ) : ℝ) / (1 - 2 * δ)) := by
      rw [wadd_parallelNWLA_eq_lintegral hp₀ hp₁ hT (W_max α) hb_pos]
      exact (lintegral_mono fun ω ↦ ENat.toENNReal_mono
        (parallelNWLAStoppingTime_le_nwlaStoppingTime
          (Finset.mem_Icc.mpr ⟨hw1, hwW⟩) (b α) ω)).trans hnwla_ub
    have hne_top : wadd μ p₀ p₁ (parallelNWLAStoppingTime p₀ T (W_max α) (b α)) ≠ ⊤ :=
      (hpar_ub.trans_lt ENNReal.ofReal_lt_top).ne
    have hwadd_real_le :
        (wadd μ p₀ p₁ (parallelNWLAStoppingTime p₀ T (W_max α) (b α))).toReal ≤
          ((w α + L α : ℕ) : ℝ) / (1 - 2 * δ) :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hpar_ub).trans_eq
        (ENNReal.toReal_ofReal (div_nonneg (Nat.cast_nonneg _) (by linarith)))
    have hmid := div_le_div_of_nonneg_right
      (ENNReal.toReal_mono hne_top (minimaxWADD_le_of_mem hfa_α)) hden.le
    have hlow : 1 - δ ≤ (minimaxWADD μ p₀ p₁ α).toReal / den α := by
      rw [le_div_iff₀ hden]; simpa [den, mul_div_assoc'] using hmin_lb
    have hup : (wadd μ p₀ p₁ (parallelNWLAStoppingTime p₀ T (W_max α) (b α))).toReal / den α <
        1 + ε :=
      (div_le_div_of_nonneg_right hwadd_real_le hden.le).trans_lt (hub_lt.trans (by linarith))
    exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  refine ⟨hfa,
    (Asymptotics.isEquivalent_iff_tendsto_one hden_ne).mpr (Metric.tendsto_nhds.mpr fun ε hε ↦
      (hboth_eps ε hε).mono fun _ h ↦ h.1),
    (Asymptotics.isEquivalent_iff_tendsto_one hden_ne).mpr (Metric.tendsto_nhds.mpr fun ε hε ↦
      (hboth_eps ε hε).mono fun _ h ↦ h.2)⟩

/-- Specialization of `parallelNWLA_asymptotic_optimality` to `w_α = ⌊|log α| ^ κ⌋` for
`κ ∈ (0, 1)`. -/
theorem parallelNWLA_asymptotic_optimality_rpow [SigmaFinite μ] {p₀ p₁ : ObsSpace d → ℝ}
    (hp₀ : IsProbDensity μ p₀) (hp₁ : IsProbDensity μ p₁)
    (hI_pos : 0 < (densityKLDiv μ p₁ p₀).toReal) (hI_fin : densityKLDiv μ p₁ p₀ ≠ ⊤)
    {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ} (hT : IsLOODensityEstimator μ T)
    {κ C₁ β₁ C₂ β₂ : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) 1) (hC₁ : 0 ≤ C₁) (hβ₁ : 0 < β₁)
    (hβ₂ : 0 < β₂) (hkl : SatisfiesWindowKLBound μ p₁ T C₁ β₁)
    (hm2 : SatisfiesWindowMomentTwoBound μ p₁ T C₂ β₂)
    {W_max : ℝ → ℕ}
    (hW_ge : ∀ᶠ α in 𝓝[>] (0 : ℝ), Nat.floor (|Real.log α| ^ κ) ≤ W_max α)
    (hW_subexp : Tendsto (fun α : ℝ ↦ Real.log (W_max α : ℝ) / |Real.log α|) (𝓝[>] 0) (𝓝 0)) :
    let b := fun α : ℝ ↦ |Real.log α| + Real.log (W_max α : ℝ)
    let I := (densityKLDiv μ p₁ p₀).toReal
    (∀ᶠ α in 𝓝[>] (0 : ℝ),
      parallelNWLAStoppingTime p₀ T (W_max α) (b α) ∈ falseAlarmClass μ p₀ α) ∧
    Asymptotics.IsEquivalent (𝓝[>] 0) (fun α ↦ (minimaxWADD μ p₀ p₁ α).toReal)
      (fun α ↦ |Real.log α| / I) ∧
    Asymptotics.IsEquivalent (𝓝[>] 0)
      (fun α ↦ (wadd μ p₀ p₁ (parallelNWLAStoppingTime p₀ T (W_max α) (b α))).toReal)
      (fun α ↦ |Real.log α| / I) := by
  let w : ℝ → ℕ := fun α ↦ Nat.floor (|Real.log α| ^ κ)
  have ht_log := tendsto_abs_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have hw_top : Tendsto w (𝓝[>] 0) atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop hκ.1).comp ht_log)
  have hw_sublin : Tendsto (fun α : ℝ ↦ (w α : ℝ) / |Real.log α|) (𝓝[>] 0) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_rpow_neg_atTop (sub_pos.mpr hκ.2)).comp ht_log)
      (Eventually.of_forall fun _ ↦ div_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
      ((ht_log.eventually_gt_atTop 0).mono fun α (hlog : 0 < |Real.log α|) ↦ by
        calc (w α : ℝ) / |Real.log α| ≤ |Real.log α| ^ κ / |Real.log α| :=
              div_le_div_of_nonneg_right (Nat.floor_le (Real.rpow_nonneg hlog.le κ)) hlog.le
          _ = |Real.log α| ^ (-(1 - κ)) := by
              nth_rw 2 [← Real.rpow_one |Real.log α|]; rw [← Real.rpow_sub hlog]; congr 1; ring)
  exact parallelNWLA_asymptotic_optimality hp₀ hp₁ hI_pos hI_fin hT hC₁ hβ₁ hβ₂ hkl hm2
    ((hw_top.eventually_ge_atTop 1).and hW_ge) hw_top hw_sublin hW_subexp

end SectionVC

end Papers.arxiv_2311_15128

end
