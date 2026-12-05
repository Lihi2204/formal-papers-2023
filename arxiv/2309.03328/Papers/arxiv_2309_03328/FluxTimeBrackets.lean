module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Humberto C. F. Lemos, Emmanuel Pereira,
   "Heat Current Properties of a Rotor Chain Type Model with Next-Nearest-Neighbor
   Interactions", arXiv:2309.03328 (v1), https://arxiv.org/abs/2309.03328. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_03328.Model
public import Papers.arxiv_2309_03328.OrnsteinUhlenbeck
public import Papers.arxiv_2309_03328.OrnsteinUhlenbeckCovariance
public import Papers.arxiv_2309_03328.FluxComputation
import Papers.arxiv_2309_03328.FluxStationaryLimit
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Shared Two-Time OU Integral Brackets and Stationary Limits

Shared finite-`t` time-integral covariance formulas, `t → ∞` dominated convergence limits for
`sinPairCovBracket`, and improper `(0, ∞)` `stationaryLagCov` integral evaluations via
`sylvesterSiteSol`, supporting the `W₁`, `W₂`, and `W₃` Girsanov evaluations in
`arXiv:2309.03328v1` Section 2 (Eqs. (31)–(34)).
-/

namespace Papers.arxiv_2309_03328

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology Matrix

public section

noncomputable section

section SharedTimeIntegralBrackets

/-- Convert a nonnegative-time `nnvolume` integral on `(0, t]` into a real interval integral
on `0..t`. -/
theorem setIntegral_Ioc_coe_nnvolume_eq {f : ℝ≥0 → ℝ} (hf : Continuous f) (t : ℝ≥0) :
    ∫ s in Set.Ioc 0 t, f s ∂nnvolume = ∫ s in (0 : ℝ)..(t : ℝ), f s.toNNReal := by
  have h1 : ∫ r in Set.Ioc (0 : ℝ) (t : ℝ), f r.toNNReal =
      ∫ r in Set.Ioc (0 : ℝ) (t : ℝ), f r.toNNReal ∂(nnvolume.map ((↑) : ℝ≥0 → ℝ)) := by
    rw [map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr fun (r : ℝ) (hr : r ∈ Set.Ioc (0 : ℝ) (t : ℝ)) ↦ hr.1.le]
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc (0 : ℝ) (t : ℝ) = Set.Ioc 0 t := by
    ext s; simp [Set.mem_Ioc]
  have h2 : ∫ r in Set.Ioc (0 : ℝ) (t : ℝ), f r.toNNReal =
      ∫ s in Set.Ioc 0 t, f s ∂nnvolume := by
    rw [h1, setIntegral_map measurableSet_Ioc
      (hf.comp continuous_real_toNNReal).aestronglyMeasurable
      NNReal.continuous_coe.aemeasurable (f := fun r : ℝ ↦ f r.toNNReal), hpre]
    exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by simp [Real.toNNReal_coe]
  rw [← h2, ← intervalIntegral.integral_of_le t.coe_nonneg]

/-- Continuity in real time `r ↦ ouSameTimeCov m M ζ T r.toNNReal x y`. -/
theorem continuous_ouSameTimeCov_entry_any {N : ℕ} (m M ζ T : Fin N → ℝ)
    (x y : Fin N ⊕ Fin N) :
    Continuous fun r : ℝ ↦ ouSameTimeCov m M ζ T r.toNNReal x y := by
  simp_rw [ouSameTimeCov_apply, Matrix.matrixIntervalIntegral_apply]
  have hf : Continuous fun u : ℝ ↦ (NormedSpace.exp (-u • driftMatrix m M ζ) *
      (diffusionMatrix m ζ T * (diffusionMatrix m ζ T)ᵀ) *
      NormedSpace.exp (-u • (driftMatrix m M ζ)ᵀ)) x y :=
    (continuous_apply y).comp ((continuous_apply x).comp
      (((Matrix.continuous_exp_smul _).comp continuous_neg |>.matrix_mul continuous_const)
        |>.matrix_mul ((Matrix.continuous_exp_smul _).comp continuous_neg)))
  exact (intervalIntegral.continuous_primitive (fun a b ↦ hf.intervalIntegrable a b) 0).comp
    (NNReal.continuous_coe.comp continuous_real_toNNReal)

/-- Continuity of the OU backward transition kernel `(exp(-(t - s) A) * C(s)) x y` in `s`. -/
theorem continuous_ouKernel_entry {N : ℕ} (m M ζ T : Fin N → ℝ) (t : ℝ≥0)
    (x y : Fin N ⊕ Fin N) :
    Continuous fun s : ℝ ↦
      (NormedSpace.exp (-((t : ℝ) - (s.toNNReal : ℝ)) • driftMatrix m M ζ) *
        ouSameTimeCov m M ζ T s.toNNReal) x y := by
  have hc_coe : Continuous fun s : ℝ ↦ (s.toNNReal : ℝ) :=
    NNReal.continuous_coe.comp continuous_real_toNNReal
  have hc_exp : Continuous fun s : ℝ ↦
      NormedSpace.exp (-((t : ℝ) - (s.toNNReal : ℝ)) • driftMatrix m M ζ) :=
    (Matrix.continuous_exp_smul _).comp (continuous_const.sub hc_coe).neg
  have hc_cov : Continuous fun s : ℝ ↦ ouSameTimeCov m M ζ T s.toNNReal :=
    continuous_pi fun a ↦ continuous_pi fun b ↦ continuous_ouSameTimeCov_entry_any m M ζ T a b
  exact (continuous_apply y).comp ((continuous_apply x).comp (hc_exp.matrix_mul hc_cov))

/-- Continuity of `sinPairCovBracket` under continuous matrix entries. -/
theorem continuous_sinPairCovBracket_of_cts {N : ℕ} {α : Type*} [TopologicalSpace α]
    (m : Fin N → ℝ) (κ : ℝ)
    {Ftt Fss Fts : α → Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ}
    (htt : ∀ x y, Continuous fun a ↦ Ftt a x y)
    (hss : ∀ x y, Continuous fun a ↦ Fss a x y)
    (hts : ∀ x y, Continuous fun a ↦ Fts a x y)
    (α β j l : Fin N) (xV : Fin N ⊕ Fin N) :
    Continuous fun r ↦ sinPairCovBracket m κ (Ftt r) (Fss r) (Fts r) α β j l xV := by
  rw [continuous_iff_continuousAt]
  intro r
  exact tendsto_sinPairCovBracket m κ (fun x y ↦ (htt x y).continuousAt)
    (fun x y ↦ (hss x y).continuousAt) (fun x y ↦ (hts x y).continuousAt) α β j l xV

/-- Linear-times-sine pair observable `∑_{j, l ≠ j} coeff j l * φ_{xV j} * sin(κ(q_j - q_l))`
capturing both `girsanovW1` and `girsanovW2`. -/
def pairSinLinearObs {N : ℕ} (coeff : Fin N → Fin N → ℝ) (κ : ℝ)
    (xV : Fin N → Fin N ⊕ Fin N) (φ : PhaseSpace N) : ℝ :=
  ∑ j : Fin N, ∑ l ∈ Finset.univ.erase j,
    coeff j l * φ.ofLp (xV j) * Real.sin (κ * (posCoord φ j - posCoord φ l))

theorem pairSinLinearObs_def {N : ℕ} : (@pairSinLinearObs N) = fun coeff κ xV φ ↦
    ∑ j : Fin N, ∑ l ∈ Finset.univ.erase j,
      coeff j l * φ.ofLp (xV j) * Real.sin (κ * (posCoord φ j - posCoord φ l)) := by rfl

@[simp] theorem pairSinLinearObs_apply {N : ℕ} (coeff : Fin N → Fin N → ℝ) (κ : ℝ)
    (xV : Fin N → Fin N ⊕ Fin N) (φ : PhaseSpace N) :
    pairSinLinearObs coeff κ xV φ =
      ∑ j : Fin N, ∑ l ∈ Finset.univ.erase j,
        coeff j l * φ.ofLp (xV j) * Real.sin (κ * (posCoord φ j - posCoord φ l)) := by rfl

/-- Continuity of `pairSinLinearObs` on `PhaseSpace N`. -/
theorem continuous_pairSinLinearObs {N : ℕ} (coeff : Fin N → Fin N → ℝ) (κ : ℝ)
    (xV : Fin N → Fin N ⊕ Fin N) : Continuous (pairSinLinearObs coeff κ xV) := by
  simp only [pairSinLinearObs_def]
  refine continuous_finsetSum _ fun j _ ↦ continuous_finsetSum _ fun l _ ↦ ?_
  have hc1 : Continuous fun v : PhaseSpace N ↦ v.ofLp (xV j) :=
    (continuous_apply (xV j)).comp (PiLp.continuous_ofLp 2 _)
  have hqj : Continuous fun v : PhaseSpace N ↦ posCoord v j := by
    simp only [posCoord_def]; exact (continuous_apply (Sum.inl j)).comp (PiLp.continuous_ofLp 2 _)
  have hql : Continuous fun v : PhaseSpace N ↦ posCoord v l := by
    simp only [posCoord_def]; exact (continuous_apply (Sum.inl l)).comp (PiLp.continuous_ofLp 2 _)
  exact (continuous_const.mul hc1).mul
    (Real.continuous_sin.comp (continuous_const.mul (hqj.sub hql)))

private lemma abs_pairSinLinearObs_le {N : ℕ} (coeff : Fin N → Fin N → ℝ) (κ : ℝ)
    (xV : Fin N → Fin N ⊕ Fin N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : PhaseSpace N,
      |pairSinLinearObs coeff κ xV v| ≤ C * (1 + ∑ x : Fin N ⊕ Fin N, |v.ofLp x| ^ 2) := by
  let C : ℝ := ∑ j : Fin N, ∑ l ∈ Finset.univ.erase j, |coeff j l|
  refine ⟨C, Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun v ↦ ?_⟩
  simp only [pairSinLinearObs_apply, C]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun l _ ↦ ?_
  have h1 : |v.ofLp (xV j)| ≤ 1 + ∑ x : Fin N ⊕ Fin N, |v.ofLp x| ^ 2 :=
    (by nlinarith [sq_nonneg (|v.ofLp (xV j)| - 1), abs_nonneg (v.ofLp (xV j))] :
      |v.ofLp (xV j)| ≤ 1 + |v.ofLp (xV j)| ^ 2).trans (add_le_add le_rfl
      (Finset.single_le_sum (fun x _ ↦ sq_nonneg |v.ofLp x|) (Finset.mem_univ (xV j))))
  rw [abs_mul, abs_mul]
  calc |coeff j l| * |v.ofLp (xV j)| * |Real.sin (κ * (posCoord v j - posCoord v l))|
      ≤ |coeff j l| * |v.ofLp (xV j)| * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)
    _ = |coeff j l| * |v.ofLp (xV j)| := mul_one _
    _ ≤ |coeff j l| * (1 + ∑ x, |v.ofLp x| ^ 2) :=
        mul_le_mul_of_nonneg_left h1 (abs_nonneg _)

/-- Finite sum of interval-integrable real-valued functions on `a..b`. -/
theorem intervalIntegrable_sum_fn {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume a b := by
  have h : (∑ i ∈ s, f i) = fun x ↦ ∑ i ∈ s, f i x := funext fun x ↦ Finset.sum_apply x s f
  rw [← h]
  exact IntervalIntegrable.sum s hf

private lemma intervalIntegrable_sinPairCovBracket {N : ℕ} (m M ζ T : Fin N → ℝ) (κ : ℝ)
    (α β j l : Fin N) (xV : Fin N ⊕ Fin N) (t : ℝ≥0) :
    IntervalIntegrable (fun s : ℝ ↦
      sinPairCovBracket m κ (ouSameTimeCov m M ζ T t) (ouSameTimeCov m M ζ T s.toNNReal)
        (ouTwoTimeCov m M ζ T t s.toNNReal) α β j l xV) volume 0 (t : ℝ) := by
  let Fker : ℝ → Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ := fun s ↦
    NormedSpace.exp (-((t : ℝ) - (s.toNNReal : ℝ)) • driftMatrix m M ζ) *
      ouSameTimeCov m M ζ T s.toNNReal
  have hcont : Continuous fun s : ℝ ↦
      sinPairCovBracket m κ (ouSameTimeCov m M ζ T t) (ouSameTimeCov m M ζ T s.toNNReal)
        (Fker s) α β j l xV :=
    continuous_sinPairCovBracket_of_cts m κ
      (Ftt := fun _ ↦ ouSameTimeCov m M ζ T t) (fun _ _ ↦ continuous_const)
      (continuous_ouSameTimeCov_entry_any m M ζ T) (continuous_ouKernel_entry m M ζ T t)
      α β j l xV
  exact (hcont.intervalIntegrable 0 (t : ℝ)).congr fun s hs ↦ by
    rw [Set.uIoc_of_le t.coe_nonneg] at hs
    have hst : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hs.2
    rw [ouTwoTimeCov_apply, ite_eq_left_iff.mpr fun h ↦ absurd hst h]

/-- Exact finite-`t` covariance of `bulkObservableOmega` against the time integral of
`pairSinLinearObs`. -/
theorem cov_bulkObservableOmega_integral_pairSinLinearObs {N : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} (m M ζ T : Fin N → ℝ)
    {W : Fin N → ℝ≥0 → Ω → ℝ} (hW : ∀ j, IsBrownianReal (W j) P)
    (hind : iIndepFun (fun j ω t ↦ W j t ω) P)
    (lam coeff : Fin N → Fin N → ℝ) (κ : ℝ) (xV : Fin N → Fin N ⊕ Fin N)
    (α : Fin N) (t : ℝ≥0) :
    let φ := ouDuhamelProcess m M ζ T W 0
    cov[fun ω ↦ bulkObservableOmega m lam κ α (φ t ω),
        fun ω ↦ ∫ s in (0 : ℝ)..(t : ℝ), pairSinLinearObs coeff κ xV (φ s.toNNReal ω); P] =
      ∑ β ∈ Finset.univ.filter (α < ·), ∑ j : Fin N, ∑ l ∈ Finset.univ.erase j,
        (lam α β * κ / 2) * coeff j l *
          ∫ s in (0 : ℝ)..(t : ℝ),
            sinPairCovBracket m κ (ouSameTimeCov m M ζ T t)
              (ouSameTimeCov m M ζ T s.toNNReal) (ouTwoTimeCov m M ζ T t s.toNNReal)
              α β j l (xV j) := by
  have := hind.isProbabilityMeasure
  intro φ
  obtain ⟨AΩ, hAΩ0, hAΩ⟩ := abs_bulkObservableOmega_le m lam κ α
  obtain ⟨AW, hAW0, hAW⟩ := abs_pairSinLinearObs_le coeff κ xV
  have hOm_mem : MemLp (fun ω ↦ bulkObservableOmega m lam κ α (φ t ω)) 2 P :=
    memLp_two_ou_of_bound m M ζ T hW hind (continuous_bulkObservableOmega m lam κ α)
      ⟨AΩ, hAΩ⟩ t
  have hY_mem (r : ℝ≥0) : MemLp (fun ω ↦ pairSinLinearObs coeff κ xV (φ r ω)) 2 P :=
    memLp_two_ou_of_bound m M ζ T hW hind (continuous_pairSinLinearObs coeff κ xV)
      ⟨AW, hAW⟩ r
  have hY_cont : ∀ᵐ ω ∂P, Continuous fun r : ℝ≥0 ↦ pairSinLinearObs coeff κ xV (φ r ω) := by
    filter_upwards [ae_all_iff.mpr fun j ↦ (hW j).cont] with ω hWc
    exact (continuous_pairSinLinearObs coeff κ xV).comp (continuous_ouDuhamelProcess m M ζ T 0 hWc)
  have hY_sq : Integrable (fun q : ℝ × Ω ↦ (pairSinLinearObs coeff κ xV (φ q.1.toNNReal q.2)) ^ 2)
      ((volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ))).prod P) :=
    integrable_ou_sq_of_quad_bound m M ζ T hW hind t (continuous_pairSinLinearObs coeff κ xV)
      ⟨AW, hAW0, hAW⟩
  have hXY_int : Integrable (fun q : ℝ × Ω ↦
      bulkObservableOmega m lam κ α (φ t q.2) * pairSinLinearObs coeff κ xV (φ q.1.toNNReal q.2))
      ((volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ))).prod P) :=
    integrable_ou_quad_prod m M ζ T hW hind t (continuous_bulkObservableOmega m lam κ α)
      (continuous_pairSinLinearObs coeff κ xV) ⟨AΩ, hAΩ0, hAΩ⟩ ⟨AW, hAW0, hAW⟩
  rw [cov_intervalIntegral_right hOm_mem hY_mem hY_cont hY_sq hXY_int]
  have hOm_eq : (fun ω ↦ bulkObservableOmega m lam κ α (φ t ω)) = fun ω ↦
      ∑ β ∈ Finset.univ.filter (α < ·), (lam α β * κ / 2) *
        (((m α)⁻¹ * (φ t ω).ofLp (Sum.inr α) + (m β)⁻¹ * (φ t ω).ofLp (Sum.inr β)) *
          Real.sin (κ * ((φ t ω).ofLp (Sum.inl α) - (φ t ω).ofLp (Sum.inl β)))) := by
    ext ω
    simp only [bulkObservableOmega_apply, rightHeatFlux_apply, pairForce_apply, posCoord_apply,
      momCoord_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun β _ ↦ by ring
  have hObs_eq (s : ℝ) : (fun ω ↦ pairSinLinearObs coeff κ xV (φ s.toNNReal ω)) = fun ω ↦
      ∑ j : Fin N, ∑ l ∈ Finset.univ.erase j, coeff j l *
        ((1 * (φ s.toNNReal ω).ofLp (xV j) + 0 * (φ s.toNNReal ω).ofLp (xV j)) *
          Real.sin (κ * ((φ s.toNNReal ω).ofLp (Sum.inl j) -
            (φ s.toNNReal ω).ofLp (Sum.inl l)))) := by
    ext ω; simp only [pairSinLinearObs_apply, posCoord_apply]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  have hM_Om (β : Fin N) := (memLp_ou_lin2_mul_bounded m M ζ T hW hind (m α)⁻¹ (m β)⁻¹ t t
    (Sum.inr α) (Sum.inr β) (Sum.inl α) (Sum.inl β) κ Real.continuous_sin
    Real.abs_sin_le_one).const_mul (lam α β * κ / 2)
  have hM_Obs (s : ℝ) (j l : Fin N) := (memLp_ou_lin2_mul_bounded m M ζ T hW hind 1 0
    s.toNNReal s.toNNReal (xV j) (xV j) (Sum.inl j) (Sum.inl l) κ Real.continuous_sin
    Real.abs_sin_le_one).const_mul (coeff j l)
  have hcov_s (s : ℝ) : cov[fun ω ↦ bulkObservableOmega m lam κ α (φ t ω),
      fun ω ↦ pairSinLinearObs coeff κ xV (φ s.toNNReal ω); P] =
      ∑ β ∈ Finset.univ.filter (α < ·), ∑ j : Fin N, ∑ l ∈ Finset.univ.erase j,
        (lam α β * κ / 2) * coeff j l *
          sinPairCovBracket m κ (ouSameTimeCov m M ζ T t) (ouSameTimeCov m M ζ T s.toNNReal)
            (ouTwoTimeCov m M ζ T t s.toNNReal) α β j l (xV j) := by
    rw [hOm_eq, hObs_eq, covariance_fun_sum_fun_sum' (fun β _ ↦ hM_Om β)
      (fun j _ ↦ memLp_finset_sum_fn _ _ fun l _ ↦ hM_Obs s j l)]
    refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [covariance_fun_sum_right' (fun l _ ↦ hM_Obs s j l) (hM_Om β)]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [covariance_const_mul_left, covariance_const_mul_right, mul_assoc]
    have h1 : (fun ω ↦ ((m α)⁻¹ * (φ t ω).ofLp (Sum.inr α) +
          (m β)⁻¹ * (φ t ω).ofLp (Sum.inr β)) *
        Real.sin (κ * ((φ t ω).ofLp (Sum.inl α) - (φ t ω).ofLp (Sum.inl β)))) =
        fun ω ↦ ((φ t ω).ofLp (Sum.inr α) / m α + (φ t ω).ofLp (Sum.inr β) / m β) *
          Real.sin (κ * ((φ t ω).ofLp (Sum.inl α) - (φ t ω).ofLp (Sum.inl β))) := by ext ω; ring
    have h2 : (fun ω ↦ (1 * (φ s.toNNReal ω).ofLp (xV j) + 0 * (φ s.toNNReal ω).ofLp (xV j)) *
        Real.sin (κ * ((φ s.toNNReal ω).ofLp (Sum.inl j) -
          (φ s.toNNReal ω).ofLp (Sum.inl l)))) =
        fun ω ↦ (φ s.toNNReal ω).ofLp (xV j) *
          Real.sin (κ * ((φ s.toNNReal ω).ofLp (Sum.inl j) -
            (φ s.toNNReal ω).ofLp (Sum.inl l))) := by ext ω; ring
    rw [h1, h2, cov_sin_pair_twoTime m M ζ T hW hind κ t s.toNNReal α β j l (xV j)]
  simp_rw [hcov_s]
  have hint_t (β j l : Fin N) : IntervalIntegrable (fun s : ℝ ↦
      (lam α β * κ / 2) * coeff j l *
        sinPairCovBracket m κ (ouSameTimeCov m M ζ T t) (ouSameTimeCov m M ζ T s.toNNReal)
          (ouTwoTimeCov m M ζ T t s.toNNReal) α β j l (xV j)) volume 0 (t : ℝ) :=
    (intervalIntegrable_sinPairCovBracket m M ζ T κ α β j l (xV j) t).const_mul _
  rw [intervalIntegral.integral_finsetSum fun β _ ↦
    intervalIntegrable_sum_fn _ fun j _ ↦ intervalIntegrable_sum_fn _ fun l _ ↦ hint_t β j l]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum fun j _ ↦
    intervalIntegrable_sum_fn _ fun l _ ↦ hint_t β j l]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum fun l _ ↦ hint_t β j l]
  refine Finset.sum_congr rfl fun l _ ↦ intervalIntegral.integral_const_mul _ _

private def sinPairBracketZeroUX {N : ℕ} (m : Fin N → ℝ) (κ : ℝ)
    (Ctt Css Cts : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ)
    (α β j l : Fin N) (xV : Fin N ⊕ Fin N) : ℝ :=
  sinProdCovBracket (Cts (Sum.inr α) xV / m α + Cts (Sum.inr β) xV / m β) 0
    (κ * ((Cts (Sum.inr α) (Sum.inl j) - Cts (Sum.inr α) (Sum.inl l)) / m α +
      (Cts (Sum.inr β) (Sum.inl j) - Cts (Sum.inr β) (Sum.inl l)) / m β))
    (κ * (Cts (Sum.inl α) xV - Cts (Sum.inl β) xV))
    (κ * (Css xV (Sum.inl j) - Css xV (Sum.inl l)))
    (κ ^ 2 * (Ctt (Sum.inl α) (Sum.inl α) - 2 * Ctt (Sum.inl α) (Sum.inl β) +
      Ctt (Sum.inl β) (Sum.inl β)))
    (κ ^ 2 * (Css (Sum.inl j) (Sum.inl j) - 2 * Css (Sum.inl j) (Sum.inl l) +
      Css (Sum.inl l) (Sum.inl l)))
    (κ ^ 2 * (Cts (Sum.inl α) (Sum.inl j) - Cts (Sum.inl α) (Sum.inl l) -
      Cts (Sum.inl β) (Sum.inl j) + Cts (Sum.inl β) (Sum.inl l)))

private lemma abs_sinProdCovBracket_sub_zero_cUX_le
    {cUV cUX cUY cVX cVY vX vY cXY : ℝ}
    (hvX : 0 ≤ vX) (hvY : 0 ≤ vY) (hm : 0 ≤ vX - 2 * cXY + vY) (hp : 0 ≤ vX + 2 * cXY + vY) :
    |sinProdCovBracket cUV cUX cUY cVX cVY vX vY cXY -
        sinProdCovBracket cUV 0 cUY cVX cVY vX vY cXY| ≤
      |cUX| * (|cVX| + 2 * |cVY|) := by
  have hdiff : sinProdCovBracket cUV cUX cUY cVX cVY vX vY cXY -
      sinProdCovBracket cUV 0 cUY cVX cVY vX vY cXY =
      cUX * (-(1 / 2 : ℝ) * (cVX - cVY) * Real.exp (-(vX - 2 * cXY + vY) / 2) +
        (1 / 2 : ℝ) * (cVX + cVY) * Real.exp (-(vX + 2 * cXY + vY) / 2) -
        Real.exp (-vX / 2) * cVY * Real.exp (-vY / 2)) := by
    simp only [sinProdCovBracket_apply]; ring
  have he1 : Real.exp (-(vX - 2 * cXY + vY) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have he2 : Real.exp (-(vX + 2 * cXY + vY) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have he3 : Real.exp (-vX / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have he4 : Real.exp (-vY / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hsub : |cVX - cVY| ≤ |cVX| + |cVY| := by
    rw [sub_eq_add_neg]; exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
  have h1 : |-(1 / 2 : ℝ) * (cVX - cVY) * Real.exp (-(vX - 2 * cXY + vY) / 2)| ≤
      (1 / 2 : ℝ) * (|cVX| + |cVY|) := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hsub (by norm_num)) he1 (by positivity)
      (by positivity)).trans_eq (mul_one _)
  have h2 : |(1 / 2 : ℝ) * (cVX + cVY) * Real.exp (-(vX + 2 * cXY + vY) / 2)| ≤
      (1 / 2 : ℝ) * (|cVX| + |cVY|) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)) he2
      (by positivity) (by positivity)).trans_eq (mul_one _)
  have h3 : |Real.exp (-vX / 2) * cVY * Real.exp (-vY / 2)| ≤ |cVY| := by
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
    calc _ ≤ 1 * |cVY| * 1 := mul_le_mul (mul_le_mul_of_nonneg_right he3 (abs_nonneg _)) he4
          (Real.exp_pos _).le (by positivity)
      _ = |cVY| := by ring
  rw [hdiff, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  linarith [abs_sub (-(1 / 2 : ℝ) * (cVX - cVY) * Real.exp (-(vX - 2 * cXY + vY) / 2) +
      (1 / 2 : ℝ) * (cVX + cVY) * Real.exp (-(vX + 2 * cXY + vY) / 2))
      (Real.exp (-vX / 2) * cVY * Real.exp (-vY / 2)),
    abs_add_le (-(1 / 2 : ℝ) * (cVX - cVY) * Real.exp (-(vX - 2 * cXY + vY) / 2))
      ((1 / 2 : ℝ) * (cVX + cVY) * Real.exp (-(vX + 2 * cXY + vY) / 2))]

private lemma continuous_sinPairBracketZeroUX_of_cts {N : ℕ} {α : Type*} [TopologicalSpace α]
    (m : Fin N → ℝ) (κ : ℝ)
    {Ftt Fss Fts : α → Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ}
    (htt : ∀ x y, Continuous fun a ↦ Ftt a x y)
    (hss : ∀ x y, Continuous fun a ↦ Fss a x y)
    (hts : ∀ x y, Continuous fun a ↦ Fts a x y)
    (α β j l : Fin N) (xV : Fin N ⊕ Fin N) :
    Continuous fun r ↦ sinPairBracketZeroUX m κ (Ftt r) (Fss r) (Fts r) α β j l xV := by
  rw [continuous_iff_continuousAt]
  intro r
  dsimp only [sinPairBracketZeroUX]
  exact tendsto_sinProdCovBracket
    ((((hts _ _).continuousAt).div_const _).add (((hts _ _).continuousAt).div_const _))
    tendsto_const_nhds
    (((((hts _ _).continuousAt.sub (hts _ _).continuousAt).div_const _).add
      (((hts _ _).continuousAt.sub (hts _ _).continuousAt).div_const _)).const_mul κ)
    (((hts _ _).continuousAt.sub (hts _ _).continuousAt).const_mul κ)
    (((hss _ _).continuousAt.sub (hss _ _).continuousAt).const_mul κ)
    ((((htt _ _).continuousAt.sub ((htt _ _).continuousAt.const_mul 2)).add
      (htt _ _).continuousAt).const_mul (κ ^ 2))
    ((((hss _ _).continuousAt.sub ((hss _ _).continuousAt.const_mul 2)).add
      (hss _ _).continuousAt).const_mul (κ ^ 2))
    (((((hts _ _).continuousAt.sub (hts _ _).continuousAt).sub
      (hts _ _).continuousAt).add (hts _ _).continuousAt).const_mul (κ ^ 2))

/-- Stationary `t → ∞` convergence of `∫₀ᵗ sinPairCovBracket` to the improper `(0, ∞)`
stationary-lag bracket integral. -/
theorem tendsto_integral_sinPairCovBracket {N : ℕ} {m M ζ T : Fin N → ℝ}
    (hm : ∀ j, 0 < m j) (hM : ∀ j, 0 < M j) (hζ : ∀ j, 0 < ζ j) (hT : ∀ j, 0 ≤ T j)
    (κ : ℝ) (α β j l : Fin N) (xV : Fin N ⊕ Fin N) :
    Tendsto (fun t : ℝ≥0 ↦ ∫ s in (0 : ℝ)..(t : ℝ),
        sinPairCovBracket m κ (ouSameTimeCov m M ζ T t) (ouSameTimeCov m M ζ T s.toNNReal)
          (ouTwoTimeCov m M ζ T t s.toNNReal) α β j l xV)
      atTop (𝓝 (∫ u in Set.Ioi (0 : ℝ),
        sinPairCovBracket m κ (stationaryCov m M T) (stationaryCov m M T)
          (stationaryLagCov m M ζ T u) α β j l xV)) := by
  obtain ⟨K, δ, hK_pos, hδ_pos, hbd_two, hbd_same, hbd_lag, hbd_off⟩ :=
    exists_ou_decay_bounds hm hM hζ hT
  let g (t u : ℝ) : ℝ :=
    sinPairBracketZeroUX m κ (ouSameTimeCov m M ζ T t.toNNReal)
      (ouSameTimeCov m M ζ T (t - u).toNNReal)
      (NormedSpace.exp (-u • driftMatrix m M ζ) * ouSameTimeCov m M ζ T (t - u).toNNReal)
      α β j l xV
  let g_lim (u : ℝ) : ℝ :=
    sinPairCovBracket m κ (stationaryCov m M T) (stationaryCov m M T)
      (stationaryLagCov m M ζ T u) α β j l xV
  let minv : ℝ := |(m α)⁻¹| + |(m β)⁻¹|
  let B₀ : ℝ := minv * (4 * κ ^ 2 * K ^ 2) + (2 * |κ| * minv * K) * (4 * |κ| * K)
  have hB₀ : 0 ≤ B₀ := by positivity
  let bound (u : ℝ) : ℝ := B₀ * Real.exp (-δ * u)
  have hbound_int : IntegrableOn bound (Set.Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hδ_pos) 0).const_mul B₀
  have hg_cont (t : ℝ) : Continuous (g t) := by
    have hc_cov (x y : Fin N ⊕ Fin N) :
        Continuous fun u : ℝ ↦ ouSameTimeCov m M ζ T (t - u).toNNReal x y :=
      (continuous_ouSameTimeCov_entry_any m M ζ T x y).comp (continuous_const.sub continuous_id)
    have hc_covM : Continuous fun u : ℝ ↦ ouSameTimeCov m M ζ T (t - u).toNNReal :=
      continuous_pi fun a ↦ continuous_pi fun b ↦ hc_cov a b
    have hc_ker (x y : Fin N ⊕ Fin N) : Continuous fun u : ℝ ↦
        (NormedSpace.exp (-u • driftMatrix m M ζ) *
          ouSameTimeCov m M ζ T (t - u).toNNReal) x y :=
      (continuous_apply y).comp ((continuous_apply x).comp
        (((Matrix.continuous_exp_smul _).comp continuous_neg).matrix_mul hc_covM))
    exact continuous_sinPairBracketZeroUX_of_cts m κ
      (Ftt := fun _ ↦ ouSameTimeCov m M ζ T t.toNNReal) (fun _ _ ↦ continuous_const)
      hc_cov hc_ker α β j l xV
  have hg_meas (t : ℝ) (_ : 0 ≤ t) :
      AEStronglyMeasurable (g t) (volume.restrict (Set.Ioc 0 t)) :=
    (hg_cont t).aestronglyMeasurable.restrict
  have hg_bound (t : ℝ) (ht : 0 ≤ t) (u : ℝ) (hu : u ∈ Set.Ioc (0 : ℝ) t) :
      |g t u| ≤ bound u := by
    let t' : ℝ≥0 := t.toNNReal
    let s' : ℝ≥0 := (t - u).toNNReal
    have ht' : (t' : ℝ) = t := Real.coe_toNNReal t ht
    have hs' : (s' : ℝ) = t - u := Real.coe_toNNReal (t - u) (sub_nonneg.mpr hu.2)
    have hst : s' ≤ t' := NNReal.coe_le_coe.mp (by rw [ht', hs']; linarith [hu.1])
    have htwo : NormedSpace.exp (-u • driftMatrix m M ζ) * ouSameTimeCov m M ζ T s' =
        ouTwoTimeCov m M ζ T t' s' := by
      rw [ouTwoTimeCov_apply, ite_eq_left_iff.mpr fun h ↦ absurd hst h, ht', hs',
        show t - (t - u) = u by ring]
    have hge := ou_pair_sin_cov_nonneg m M ζ T t' s' α β j l
    have hκ2 : 0 ≤ κ ^ 2 := sq_nonneg κ
    dsimp only [g, sinPairBracketZeroUX]
    rw [htwo]
    have hbd0 := abs_sinProdCovBracket_le
      (cUV := ouTwoTimeCov m M ζ T t' s' (Sum.inr α) xV / m α +
        ouTwoTimeCov m M ζ T t' s' (Sum.inr β) xV / m β)
      (cUX := 0)
      (cUY := κ * ((ouTwoTimeCov m M ζ T t' s' (Sum.inr α) (Sum.inl j) -
          ouTwoTimeCov m M ζ T t' s' (Sum.inr α) (Sum.inl l)) / m α +
        (ouTwoTimeCov m M ζ T t' s' (Sum.inr β) (Sum.inl j) -
          ouTwoTimeCov m M ζ T t' s' (Sum.inr β) (Sum.inl l)) / m β))
      (cVX := κ * (ouTwoTimeCov m M ζ T t' s' (Sum.inl α) xV -
        ouTwoTimeCov m M ζ T t' s' (Sum.inl β) xV))
      (cVY := κ * (ouSameTimeCov m M ζ T s' xV (Sum.inl j) -
        ouSameTimeCov m M ζ T s' xV (Sum.inl l)))
      (vX := κ ^ 2 * (ouSameTimeCov m M ζ T t' (Sum.inl α) (Sum.inl α) -
        2 * ouSameTimeCov m M ζ T t' (Sum.inl α) (Sum.inl β) +
        ouSameTimeCov m M ζ T t' (Sum.inl β) (Sum.inl β)))
      (vY := κ ^ 2 * (ouSameTimeCov m M ζ T s' (Sum.inl j) (Sum.inl j) -
        2 * ouSameTimeCov m M ζ T s' (Sum.inl j) (Sum.inl l) +
        ouSameTimeCov m M ζ T s' (Sum.inl l) (Sum.inl l)))
      (cXY := κ ^ 2 * (ouTwoTimeCov m M ζ T t' s' (Sum.inl α) (Sum.inl j) -
        ouTwoTimeCov m M ζ T t' s' (Sum.inl α) (Sum.inl l) -
        ouTwoTimeCov m M ζ T t' s' (Sum.inl β) (Sum.inl j) +
        ouTwoTimeCov m M ζ T t' s' (Sum.inl β) (Sum.inl l)))
      (mul_nonneg hκ2 hge.1) (mul_nonneg hκ2 hge.2.1)
      (by nlinarith [hge.2.2.1, hκ2]) (by nlinarith [hge.2.2.2, hκ2])
    have heu : Real.exp (-δ * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hu.1, hδ_pos])
    have he2u : Real.exp (-δ * u) * Real.exp (-δ * u) ≤ Real.exp (-δ * u) :=
      mul_le_of_le_one_right (Real.exp_pos _).le heu
    have hts_eq : (t' : ℝ) - (s' : ℝ) = u := by rw [ht', hs']; ring
    have htwo_bd (x y : Fin N ⊕ Fin N) :
        |ouTwoTimeCov m M ζ T t' s' x y| ≤ K * Real.exp (-δ * u) := by
      simpa only [hts_eq] using hbd_two t' s' hst x y
    have hUV : |ouTwoTimeCov m M ζ T t' s' (Sum.inr α) xV / m α +
        ouTwoTimeCov m M ζ T t' s' (Sum.inr β) xV / m β| ≤ minv * (K * Real.exp (-δ * u)) := by
      simp only [div_eq_mul_inv, minv]
      calc |ouTwoTimeCov m M ζ T t' s' (Sum.inr α) xV * (m α)⁻¹ +
            ouTwoTimeCov m M ζ T t' s' (Sum.inr β) xV * (m β)⁻¹|
          ≤ |ouTwoTimeCov m M ζ T t' s' (Sum.inr α) xV| * |(m α)⁻¹| +
            |ouTwoTimeCov m M ζ T t' s' (Sum.inr β) xV| * |(m β)⁻¹| :=
            (abs_add_le _ _).trans_eq (by simp only [abs_mul])
        _ ≤ (K * Real.exp (-δ * u)) * |(m α)⁻¹| + (K * Real.exp (-δ * u)) * |(m β)⁻¹| := by
            gcongr; exacts [htwo_bd _ _, htwo_bd _ _]
        _ = _ := by ring
    have hXY : |κ ^ 2 * (ouTwoTimeCov m M ζ T t' s' (Sum.inl α) (Sum.inl j) -
        ouTwoTimeCov m M ζ T t' s' (Sum.inl α) (Sum.inl l) -
        ouTwoTimeCov m M ζ T t' s' (Sum.inl β) (Sum.inl j) +
        ouTwoTimeCov m M ζ T t' s' (Sum.inl β) (Sum.inl l))| ≤
        4 * κ ^ 2 * (K * Real.exp (-δ * u)) := by
      rw [abs_mul, abs_of_nonneg hκ2]
      have h4 : |ouTwoTimeCov m M ζ T t' s' (Sum.inl α) (Sum.inl j) -
          ouTwoTimeCov m M ζ T t' s' (Sum.inl α) (Sum.inl l) -
          ouTwoTimeCov m M ζ T t' s' (Sum.inl β) (Sum.inl j) +
          ouTwoTimeCov m M ζ T t' s' (Sum.inl β) (Sum.inl l)| ≤
          4 * (K * Real.exp (-δ * u)) := by
        have h1 := abs_sub (ouTwoTimeCov m M ζ T t' s' (Sum.inl α) (Sum.inl j))
          (ouTwoTimeCov m M ζ T t' s' (Sum.inl α) (Sum.inl l))
        have h2 := abs_add_le (ouTwoTimeCov m M ζ T t' s' (Sum.inl α) (Sum.inl j) -
          ouTwoTimeCov m M ζ T t' s' (Sum.inl α) (Sum.inl l) -
          ouTwoTimeCov m M ζ T t' s' (Sum.inl β) (Sum.inl j))
          (ouTwoTimeCov m M ζ T t' s' (Sum.inl β) (Sum.inl l))
        have h3 := abs_sub (ouTwoTimeCov m M ζ T t' s' (Sum.inl α) (Sum.inl j) -
          ouTwoTimeCov m M ζ T t' s' (Sum.inl α) (Sum.inl l))
          (ouTwoTimeCov m M ζ T t' s' (Sum.inl β) (Sum.inl j))
        linarith [htwo_bd (Sum.inl α) (Sum.inl j), htwo_bd (Sum.inl α) (Sum.inl l),
          htwo_bd (Sum.inl β) (Sum.inl j), htwo_bd (Sum.inl β) (Sum.inl l)]
      calc κ ^ 2 * |_| ≤ κ ^ 2 * (4 * (K * Real.exp (-δ * u))) := mul_le_mul_of_nonneg_left h4 hκ2
        _ = _ := by ring
    have hUY : |κ * ((ouTwoTimeCov m M ζ T t' s' (Sum.inr α) (Sum.inl j) -
          ouTwoTimeCov m M ζ T t' s' (Sum.inr α) (Sum.inl l)) / m α +
        (ouTwoTimeCov m M ζ T t' s' (Sum.inr β) (Sum.inl j) -
          ouTwoTimeCov m M ζ T t' s' (Sum.inr β) (Sum.inl l)) / m β)| ≤
        2 * |κ| * minv * (K * Real.exp (-δ * u)) := by
      rw [abs_mul]
      have ha : |(ouTwoTimeCov m M ζ T t' s' (Sum.inr α) (Sum.inl j) -
          ouTwoTimeCov m M ζ T t' s' (Sum.inr α) (Sum.inl l)) / m α| ≤
          |(m α)⁻¹| * (2 * (K * Real.exp (-δ * u))) := by
        rw [div_eq_mul_inv, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by
          linarith [htwo_bd (Sum.inr α) (Sum.inl j), htwo_bd (Sum.inr α) (Sum.inl l)]))
          (abs_nonneg _)
      have hb : |(ouTwoTimeCov m M ζ T t' s' (Sum.inr β) (Sum.inl j) -
          ouTwoTimeCov m M ζ T t' s' (Sum.inr β) (Sum.inl l)) / m β| ≤
          |(m β)⁻¹| * (2 * (K * Real.exp (-δ * u))) := by
        rw [div_eq_mul_inv, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by
          linarith [htwo_bd (Sum.inr β) (Sum.inl j), htwo_bd (Sum.inr β) (Sum.inl l)]))
          (abs_nonneg _)
      calc |κ| * |_ + _| ≤ |κ| * (|_| + |_|) := mul_le_mul_of_nonneg_left (abs_add_le _ _)
            (abs_nonneg _)
        _ ≤ |κ| * (|(m α)⁻¹| * (2 * (K * Real.exp (-δ * u))) +
              |(m β)⁻¹| * (2 * (K * Real.exp (-δ * u)))) := by gcongr
        _ = 2 * |κ| * minv * (K * Real.exp (-δ * u)) := by dsimp [minv]; ring
    have hVX : |κ * (ouTwoTimeCov m M ζ T t' s' (Sum.inl α) xV -
        ouTwoTimeCov m M ζ T t' s' (Sum.inl β) xV)| ≤ 2 * |κ| * K := by
      rw [abs_mul]
      have h1 : |ouTwoTimeCov m M ζ T t' s' (Sum.inl α) xV -
          ouTwoTimeCov m M ζ T t' s' (Sum.inl β) xV| ≤ 2 * K := by
        have h2 := abs_sub (ouTwoTimeCov m M ζ T t' s' (Sum.inl α) xV)
          (ouTwoTimeCov m M ζ T t' s' (Sum.inl β) xV)
        have ha := (htwo_bd (Sum.inl α) xV).trans (mul_le_of_le_one_right hK_pos.le heu)
        have hb := (htwo_bd (Sum.inl β) xV).trans (mul_le_of_le_one_right hK_pos.le heu)
        linarith
      calc |κ| * |_ - _| ≤ |κ| * (2 * K) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ = 2 * |κ| * K := by ring
    have hVY : |κ * (ouSameTimeCov m M ζ T s' xV (Sum.inl j) -
        ouSameTimeCov m M ζ T s' xV (Sum.inl l))| ≤ 2 * |κ| * K := by
      rw [abs_mul]
      have h1 : |ouSameTimeCov m M ζ T s' xV (Sum.inl j) -
          ouSameTimeCov m M ζ T s' xV (Sum.inl l)| ≤ 2 * K := by
        have h2 := abs_sub (ouSameTimeCov m M ζ T s' xV (Sum.inl j))
          (ouSameTimeCov m M ζ T s' xV (Sum.inl l))
        linarith [hbd_same s' xV (Sum.inl j), hbd_same s' xV (Sum.inl l)]
      calc |κ| * |_ - _| ≤ |κ| * (2 * K) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ = 2 * |κ| * K := by ring
    simp only [abs_zero, zero_add, zero_mul, add_zero] at hbd0
    have hbd1 :
        |sinProdCovBracket
            (ouTwoTimeCov m M ζ T t' s' (Sum.inr α) xV / m α +
              ouTwoTimeCov m M ζ T t' s' (Sum.inr β) xV / m β)
            0
            (κ * ((ouTwoTimeCov m M ζ T t' s' (Sum.inr α) (Sum.inl j) -
                ouTwoTimeCov m M ζ T t' s' (Sum.inr α) (Sum.inl l)) / m α +
              (ouTwoTimeCov m M ζ T t' s' (Sum.inr β) (Sum.inl j) -
                ouTwoTimeCov m M ζ T t' s' (Sum.inr β) (Sum.inl l)) / m β))
            (κ * (ouTwoTimeCov m M ζ T t' s' (Sum.inl α) xV -
              ouTwoTimeCov m M ζ T t' s' (Sum.inl β) xV))
            (κ * (ouSameTimeCov m M ζ T s' xV (Sum.inl j) -
              ouSameTimeCov m M ζ T s' xV (Sum.inl l)))
            (κ ^ 2 * (ouSameTimeCov m M ζ T t' (Sum.inl α) (Sum.inl α) -
              2 * ouSameTimeCov m M ζ T t' (Sum.inl α) (Sum.inl β) +
              ouSameTimeCov m M ζ T t' (Sum.inl β) (Sum.inl β)))
            (κ ^ 2 * (ouSameTimeCov m M ζ T s' (Sum.inl j) (Sum.inl j) -
              2 * ouSameTimeCov m M ζ T s' (Sum.inl j) (Sum.inl l) +
              ouSameTimeCov m M ζ T s' (Sum.inl l) (Sum.inl l)))
            (κ ^ 2 * (ouTwoTimeCov m M ζ T t' s' (Sum.inl α) (Sum.inl j) -
              ouTwoTimeCov m M ζ T t' s' (Sum.inl α) (Sum.inl l) -
              ouTwoTimeCov m M ζ T t' s' (Sum.inl β) (Sum.inl j) +
              ouTwoTimeCov m M ζ T t' s' (Sum.inl β) (Sum.inl l)))| ≤
          (minv * (K * Real.exp (-δ * u))) * (4 * κ ^ 2 * (K * Real.exp (-δ * u))) +
            (2 * |κ| * minv * (K * Real.exp (-δ * u))) * (2 * |κ| * K + 2 * |κ| * K) :=
      hbd0.trans (add_le_add (mul_le_mul hUV hXY (abs_nonneg _) (by positivity))
        (mul_le_mul hUY (add_le_add hVX hVY) (by positivity) (by positivity)))
    have hbd2 : (minv * (4 * κ ^ 2 * K ^ 2)) * (Real.exp (-δ * u) * Real.exp (-δ * u)) +
        (2 * |κ| * minv * K) * (4 * |κ| * K) * Real.exp (-δ * u) ≤ bound u := by
      calc (minv * (4 * κ ^ 2 * K ^ 2)) * (Real.exp (-δ * u) * Real.exp (-δ * u)) +
            (2 * |κ| * minv * K) * (4 * |κ| * K) * Real.exp (-δ * u)
          ≤ (minv * (4 * κ ^ 2 * K ^ 2)) * Real.exp (-δ * u) +
            (2 * |κ| * minv * K) * (4 * |κ| * K) * Real.exp (-δ * u) := by gcongr
        _ = bound u := by dsimp [bound, B₀]; ring
    exact (hbd1.trans_eq (by ring)).trans hbd2
  have hg_lim (u : ℝ) (_ : 0 < u) : Tendsto (fun t : ℝ ↦ g t u) atTop (𝓝 (g_lim u)) := by
    have ht_nn : Tendsto (fun t : ℝ ↦ t.toNNReal) atTop atTop :=
      NNReal.tendsto_coe_atTop.mp (tendsto_atTop_mono (fun t ↦ le_max_left t 0) tendsto_id)
    have htu_nn : Tendsto (fun t : ℝ ↦ (t - u).toNNReal) atTop atTop :=
      NNReal.tendsto_coe_atTop.mp (tendsto_atTop_atTop.mpr fun b ↦
        ⟨b + u, fun t ht ↦ (by linarith : b ≤ t - u).trans (le_max_left _ _)⟩)
    have htt (x y : Fin N ⊕ Fin N) :
        Tendsto (fun t : ℝ ↦ ouSameTimeCov m M ζ T t.toNNReal x y) atTop
          (𝓝 (stationaryCov m M T x y)) :=
      ((continuous_apply_apply x y).continuousAt.tendsto.comp
        (tendsto_ouSameTimeCov_atTop hm hM hζ hT)).comp ht_nn
    have hss (x y : Fin N ⊕ Fin N) :
        Tendsto (fun t : ℝ ↦ ouSameTimeCov m M ζ T (t - u).toNNReal x y) atTop
          (𝓝 (stationaryCov m M T x y)) :=
      ((continuous_apply_apply x y).continuousAt.tendsto.comp
        (tendsto_ouSameTimeCov_atTop hm hM hζ hT)).comp htu_nn
    have hts (x y : Fin N ⊕ Fin N) :
        Tendsto (fun t : ℝ ↦ (NormedSpace.exp (-u • driftMatrix m M ζ) *
            ouSameTimeCov m M ζ T (t - u).toNNReal) x y)
          atTop (𝓝 (stationaryLagCov m M ζ T u x y)) := by
      rw [stationaryLagCov_apply]
      exact (continuous_apply y).continuousAt.tendsto.comp
        ((continuous_apply x).continuousAt.tendsto.comp
          ((continuous_const.matrix_mul continuous_id).continuousAt.tendsto.comp
            ((tendsto_ouSameTimeCov_atTop hm hM hζ hT).comp htu_nn)))
    have h0 : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) atTop (𝓝 (κ *
        ((stationaryCov m M T (Sum.inr α) (Sum.inl α) -
            stationaryCov m M T (Sum.inr α) (Sum.inl β)) / m α +
          (stationaryCov m M T (Sum.inr β) (Sum.inl α) -
            stationaryCov m M T (Sum.inr β) (Sum.inl β)) / m β))) := by
      simp [stationaryCov_apply]
    have hg_eq : g_lim u = sinProdCovBracket
        (stationaryLagCov m M ζ T u (Sum.inr α) xV / m α +
          stationaryLagCov m M ζ T u (Sum.inr β) xV / m β)
        (κ * ((stationaryCov m M T (Sum.inr α) (Sum.inl α) -
            stationaryCov m M T (Sum.inr α) (Sum.inl β)) / m α +
          (stationaryCov m M T (Sum.inr β) (Sum.inl α) -
            stationaryCov m M T (Sum.inr β) (Sum.inl β)) / m β))
        (κ * ((stationaryLagCov m M ζ T u (Sum.inr α) (Sum.inl j) -
            stationaryLagCov m M ζ T u (Sum.inr α) (Sum.inl l)) / m α +
          (stationaryLagCov m M ζ T u (Sum.inr β) (Sum.inl j) -
            stationaryLagCov m M ζ T u (Sum.inr β) (Sum.inl l)) / m β))
        (κ * (stationaryLagCov m M ζ T u (Sum.inl α) xV -
          stationaryLagCov m M ζ T u (Sum.inl β) xV))
        (κ * (stationaryCov m M T xV (Sum.inl j) - stationaryCov m M T xV (Sum.inl l)))
        (κ ^ 2 * (stationaryCov m M T (Sum.inl α) (Sum.inl α) -
          2 * stationaryCov m M T (Sum.inl α) (Sum.inl β) +
          stationaryCov m M T (Sum.inl β) (Sum.inl β)))
        (κ ^ 2 * (stationaryCov m M T (Sum.inl j) (Sum.inl j) -
          2 * stationaryCov m M T (Sum.inl j) (Sum.inl l) +
          stationaryCov m M T (Sum.inl l) (Sum.inl l)))
        (κ ^ 2 * (stationaryLagCov m M ζ T u (Sum.inl α) (Sum.inl j) -
          stationaryLagCov m M ζ T u (Sum.inl α) (Sum.inl l) -
          stationaryLagCov m M ζ T u (Sum.inl β) (Sum.inl j) +
          stationaryLagCov m M ζ T u (Sum.inl β) (Sum.inl l))) :=
      sinPairCovBracket_apply _ _ _ _ _ _ _ _ _ _
    rw [hg_eq]
    dsimp only [g, sinPairBracketZeroUX]
    exact tendsto_sinProdCovBracket (((hts _ _).div_const _).add ((hts _ _).div_const _)) h0
      (((((hts _ _).sub (hts _ _)).div_const _).add
        (((hts _ _).sub (hts _ _)).div_const _)).const_mul κ)
      (((hts _ _).sub (hts _ _)).const_mul κ) (((hss _ _).sub (hss _ _)).const_mul κ)
      ((((htt _ _).sub ((htt _ _).const_mul 2)).add (htt _ _)).const_mul (κ ^ 2))
      ((((hss _ _).sub ((hss _ _).const_mul 2)).add (hss _ _)).const_mul (κ ^ 2))
      (((((hts _ _).sub (hts _ _)).sub (hts _ _)).add (hts _ _)).const_mul (κ ^ 2))
  have hmain := tendsto_integral_Ioc_sub_left_of_dominated hbound_int hg_meas hg_bound hg_lim
  have hdiff_zero : Tendsto (fun t : ℝ≥0 ↦
      (∫ s in (0 : ℝ)..(t : ℝ),
        sinPairCovBracket m κ (ouSameTimeCov m M ζ T t) (ouSameTimeCov m M ζ T s.toNNReal)
          (ouTwoTimeCov m M ζ T t s.toNNReal) α β j l xV) -
        ∫ s in (0 : ℝ)..(t : ℝ), g (t : ℝ) ((t : ℝ) - s)) atTop (𝓝 0) := by
    let cUX (t : ℝ≥0) : ℝ := κ *
      ((ouSameTimeCov m M ζ T t (Sum.inr α) (Sum.inl α) -
          ouSameTimeCov m M ζ T t (Sum.inr α) (Sum.inl β)) / m α +
        (ouSameTimeCov m M ζ T t (Sum.inr β) (Sum.inl α) -
          ouSameTimeCov m M ζ T t (Sum.inr β) (Sum.inl β)) / m β)
    let C_ux : ℝ := 2 * |κ| * minv * K
    let C_diff : ℝ := C_ux * (6 * |κ| * K)
    have hC_diff : 0 ≤ C_diff := by positivity
    have hcUX_bd (t : ℝ≥0) : |cUX t| ≤ C_ux * Real.exp (-δ * (2 * (t : ℝ))) := by
      dsimp only [cUX, C_ux, minv]
      rw [abs_mul]
      have ha : |(ouSameTimeCov m M ζ T t (Sum.inr α) (Sum.inl α) -
          ouSameTimeCov m M ζ T t (Sum.inr α) (Sum.inl β)) / m α| ≤
          |(m α)⁻¹| * (2 * (K * Real.exp (-δ * (2 * (t : ℝ))))) := by
        rw [div_eq_mul_inv, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by
          linarith [hbd_off t α α, hbd_off t α β])) (abs_nonneg _)
      have hb : |(ouSameTimeCov m M ζ T t (Sum.inr β) (Sum.inl α) -
          ouSameTimeCov m M ζ T t (Sum.inr β) (Sum.inl β)) / m β| ≤
          |(m β)⁻¹| * (2 * (K * Real.exp (-δ * (2 * (t : ℝ))))) := by
        rw [div_eq_mul_inv, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by
          linarith [hbd_off t β α, hbd_off t β β])) (abs_nonneg _)
      calc |κ| * |_ + _| ≤ |κ| * (|_| + |_|) := mul_le_mul_of_nonneg_left (abs_add_le _ _)
            (abs_nonneg _)
        _ ≤ |κ| * (|(m α)⁻¹| * (2 * (K * Real.exp (-δ * (2 * (t : ℝ))))) +
              |(m β)⁻¹| * (2 * (K * Real.exp (-δ * (2 * (t : ℝ)))))) := by gcongr
        _ = (2 * |κ| * (|(m α)⁻¹| + |(m β)⁻¹|) * K) * Real.exp (-δ * (2 * (t : ℝ))) := by ring
    have hg_int (t : ℝ≥0) : IntervalIntegrable (fun s : ℝ ↦ g (t : ℝ) ((t : ℝ) - s))
        volume 0 (t : ℝ) :=
      ((hg_cont (t : ℝ)).comp (continuous_const.sub continuous_id)).intervalIntegrable 0 (t : ℝ)
    have hpt_bd (t : ℝ≥0) : ∀ s ∈ Set.uIcc (0 : ℝ) (t : ℝ),
        ‖sinPairCovBracket m κ (ouSameTimeCov m M ζ T t) (ouSameTimeCov m M ζ T s.toNNReal)
            (ouTwoTimeCov m M ζ T t s.toNNReal) α β j l xV - g (t : ℝ) ((t : ℝ) - s)‖ ≤
          C_diff * Real.exp (-2 * δ * (t : ℝ)) := by
      intro s hs
      rw [Set.uIcc_of_le t.coe_nonneg] at hs
      let s' : ℝ≥0 := s.toNNReal
      have hs' : (s' : ℝ) = s := Real.coe_toNNReal s hs.1
      have hs't : s' ≤ t := Real.toNNReal_le_iff_le_coe.mpr hs.2
      have hts_nn : 0 ≤ (t : ℝ) - (s' : ℝ) := by rw [hs']; linarith [hs.2]
      have htwo_s : NormedSpace.exp (-((t : ℝ) - s) • driftMatrix m M ζ) *
          ouSameTimeCov m M ζ T ((t : ℝ) - ((t : ℝ) - s)).toNNReal =
          ouTwoTimeCov m M ζ T t s' := by
        rw [show (t : ℝ) - ((t : ℝ) - s) = s by ring, ouTwoTimeCov_apply,
          ite_eq_left_iff.mpr fun h ↦ absurd hs't h, hs']
      have hg_rew : g (t : ℝ) ((t : ℝ) - s) = sinPairBracketZeroUX m κ (ouSameTimeCov m M ζ T t)
          (ouSameTimeCov m M ζ T s') (ouTwoTimeCov m M ζ T t s') α β j l xV := by
        dsimp only [g]
        rw [Real.toNNReal_coe, htwo_s, show ((t : ℝ) - ((t : ℝ) - s)).toNNReal = s' from by
          rw [show (t : ℝ) - ((t : ℝ) - s) = s by ring]]
      have hge := ou_pair_sin_cov_nonneg m M ζ T t s' α β j l
      have hκ2 : 0 ≤ κ ^ 2 := sq_nonneg κ
      rw [Real.norm_eq_abs, hg_rew, show s.toNNReal = s' from rfl, sinPairCovBracket_apply]
      dsimp only [sinPairBracketZeroUX]
      have hsub := abs_sinProdCovBracket_sub_zero_cUX_le
        (cUV := ouTwoTimeCov m M ζ T t s' (Sum.inr α) xV / m α +
          ouTwoTimeCov m M ζ T t s' (Sum.inr β) xV / m β)
        (cUX := cUX t)
        (cUY := κ * ((ouTwoTimeCov m M ζ T t s' (Sum.inr α) (Sum.inl j) -
            ouTwoTimeCov m M ζ T t s' (Sum.inr α) (Sum.inl l)) / m α +
          (ouTwoTimeCov m M ζ T t s' (Sum.inr β) (Sum.inl j) -
            ouTwoTimeCov m M ζ T t s' (Sum.inr β) (Sum.inl l)) / m β))
        (cVX := κ * (ouTwoTimeCov m M ζ T t s' (Sum.inl α) xV -
          ouTwoTimeCov m M ζ T t s' (Sum.inl β) xV))
        (cVY := κ * (ouSameTimeCov m M ζ T s' xV (Sum.inl j) -
          ouSameTimeCov m M ζ T s' xV (Sum.inl l)))
        (vX := κ ^ 2 * (ouSameTimeCov m M ζ T t (Sum.inl α) (Sum.inl α) -
          2 * ouSameTimeCov m M ζ T t (Sum.inl α) (Sum.inl β) +
          ouSameTimeCov m M ζ T t (Sum.inl β) (Sum.inl β)))
        (vY := κ ^ 2 * (ouSameTimeCov m M ζ T s' (Sum.inl j) (Sum.inl j) -
          2 * ouSameTimeCov m M ζ T s' (Sum.inl j) (Sum.inl l) +
          ouSameTimeCov m M ζ T s' (Sum.inl l) (Sum.inl l)))
        (cXY := κ ^ 2 * (ouTwoTimeCov m M ζ T t s' (Sum.inl α) (Sum.inl j) -
          ouTwoTimeCov m M ζ T t s' (Sum.inl α) (Sum.inl l) -
          ouTwoTimeCov m M ζ T t s' (Sum.inl β) (Sum.inl j) +
          ouTwoTimeCov m M ζ T t s' (Sum.inl β) (Sum.inl l)))
        (mul_nonneg hκ2 hge.1) (mul_nonneg hκ2 hge.2.1)
        (by nlinarith [hge.2.2.1, hκ2]) (by nlinarith [hge.2.2.2, hκ2])
      have he_le : Real.exp (-δ * ((t : ℝ) - (s' : ℝ))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hδ_pos, hts_nn])
      have hVX : |κ * (ouTwoTimeCov m M ζ T t s' (Sum.inl α) xV -
          ouTwoTimeCov m M ζ T t s' (Sum.inl β) xV)| ≤ 2 * |κ| * K := by
        rw [abs_mul]
        have ha := (hbd_two t s' hs't (Sum.inl α) xV).trans (mul_le_of_le_one_right hK_pos.le he_le)
        have hb := (hbd_two t s' hs't (Sum.inl β) xV).trans (mul_le_of_le_one_right hK_pos.le he_le)
        have h1 : |ouTwoTimeCov m M ζ T t s' (Sum.inl α) xV -
            ouTwoTimeCov m M ζ T t s' (Sum.inl β) xV| ≤ 2 * K := by
          have := abs_sub (ouTwoTimeCov m M ζ T t s' (Sum.inl α) xV)
            (ouTwoTimeCov m M ζ T t s' (Sum.inl β) xV)
          linarith
        calc |κ| * |_ - _| ≤ |κ| * (2 * K) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
          _ = 2 * |κ| * K := by ring
      have hVY : |κ * (ouSameTimeCov m M ζ T s' xV (Sum.inl j) -
          ouSameTimeCov m M ζ T s' xV (Sum.inl l))| ≤ 2 * |κ| * K := by
        rw [abs_mul]
        have h1 : |ouSameTimeCov m M ζ T s' xV (Sum.inl j) -
            ouSameTimeCov m M ζ T s' xV (Sum.inl l)| ≤ 2 * K := by
          have := abs_sub (ouSameTimeCov m M ζ T s' xV (Sum.inl j))
            (ouSameTimeCov m M ζ T s' xV (Sum.inl l))
          linarith [hbd_same s' xV (Sum.inl j), hbd_same s' xV (Sum.inl l)]
        calc |κ| * |_ - _| ≤ |κ| * (2 * K) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
          _ = 2 * |κ| * K := by ring
      refine (hsub.trans (mul_le_mul (hcUX_bd t)
          (add_le_add hVX (mul_le_mul_of_nonneg_left hVY (by norm_num)))
          (by positivity) (by positivity))).trans_eq ?_
      dsimp only [C_diff]; rw [show -δ * (2 * (t : ℝ)) = -2 * δ * (t : ℝ) by ring]; ring
    have hnorm_bd (t : ℝ≥0) :
        ‖(∫ s in (0 : ℝ)..(t : ℝ), sinPairCovBracket m κ (ouSameTimeCov m M ζ T t)
            (ouSameTimeCov m M ζ T s.toNNReal) (ouTwoTimeCov m M ζ T t s.toNNReal) α β j l xV) -
          ∫ s in (0 : ℝ)..(t : ℝ), g (t : ℝ) ((t : ℝ) - s)‖ ≤
          (C_diff / (2 * δ)) * ((2 * δ * (t : ℝ)) ^ 1 * Real.exp (-(2 * δ * (t : ℝ)))) := by
      rw [← intervalIntegral.integral_sub
        (intervalIntegrable_sinPairCovBracket m M ζ T κ α β j l xV t) (hg_int t)]
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const
        (fun s hs ↦ hpt_bd t s (Set.uIoc_subset_uIcc hs))
      rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg t.coe_nonneg] at hle
      refine hle.trans_eq ?_
      rw [show -(2 * δ * (t : ℝ)) = -2 * δ * (t : ℝ) by ring, pow_one]
      field_simp [hδ_pos.ne']
    have h_top : Tendsto (fun t : ℝ≥0 ↦
        (C_diff / (2 * δ)) * ((2 * δ * (t : ℝ)) ^ 1 * Real.exp (-(2 * δ * (t : ℝ)))))
        atTop (𝓝 0) := by
      have hmul : Tendsto (fun t : ℝ≥0 ↦ 2 * δ * (t : ℝ)) atTop atTop :=
        (Tendsto.const_mul_atTop (by positivity : 0 < 2 * δ) tendsto_id).comp
          (NNReal.tendsto_coe_atTop.mpr tendsto_id)
      simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hmul).const_mul
        (C_diff / (2 * δ))
    exact squeeze_zero_norm' (.of_forall hnorm_bd) h_top
  have hadd := (hdiff_zero.add hmain).congr fun t ↦ sub_add_cancel _ _
  simpa only [zero_add, g_lim] using hadd

/-- Integrability on `(0, ∞)` of any product of two stationary lag covariance entries. -/
theorem integrableOn_stationaryLagCov_mul {N : ℕ} {m M ζ : Fin N → ℝ} (T : Fin N → ℝ)
    (hm : ∀ j, 0 < m j) (hM : ∀ j, 0 < M j) (hζ : ∀ j, 0 < ζ j)
    (x₁ y₁ x₂ y₂ : Fin N ⊕ Fin N) :
    IntegrableOn (fun u : ℝ ↦
      stationaryLagCov m M ζ T u x₁ y₁ * stationaryLagCov m M ζ T u x₂ y₂) (Set.Ioi 0) := by
  by_cases h1 : Sum.elim id id x₁ = Sum.elim id id y₁
  · by_cases h2 : Sum.elim id id x₂ = Sum.elim id id y₂
    · have hint := integrableOn_exp_neg_siteBlockA_prod T hm hM hζ (Sum.elim id id x₁)
        (Sum.elim id id x₂) (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) x₁)
        (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) y₁) (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) x₂)
        (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) y₂)
      refine hint.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
      rw [stationaryLagCov_apply, stationaryLagCov_apply,
        exp_neg_driftMatrix_mul_stationaryCov_apply, exp_neg_driftMatrix_mul_stationaryCov_apply,
        ite_eq_left h1, ite_eq_left h2]
    · have h0 : (fun u : ℝ ↦ stationaryLagCov m M ζ T u x₁ y₁ *
          stationaryLagCov m M ζ T u x₂ y₂) = fun _ ↦ 0 := by
        ext u; rw [stationaryLagCov_diff_site_eq_zero m M ζ T u h2, mul_zero]
      rw [h0]; exact integrableOn_zero
  · have h0 : (fun u : ℝ ↦ stationaryLagCov m M ζ T u x₁ y₁ *
        stationaryLagCov m M ζ T u x₂ y₂) = fun _ ↦ 0 := by
      ext u; rw [stationaryLagCov_diff_site_eq_zero m M ζ T u h1, zero_mul]
    rw [h0]; exact integrableOn_zero

/-- Explicit evaluation of `∫ u in (0, ∞), L(u)_{x₁,y₁} L(u)_{x₂,y₂} du` via `sylvesterSiteSol`. -/
theorem setIntegral_Ioi_stationaryLagCov_mul {N : ℕ} {m M ζ : Fin N → ℝ} (T : Fin N → ℝ)
    (hm : ∀ j, 0 < m j) (hM : ∀ j, 0 < M j) (hζ : ∀ j, 0 < ζ j)
    (x₁ y₁ x₂ y₂ : Fin N ⊕ Fin N) :
    ∫ u in Set.Ioi (0 : ℝ),
        stationaryLagCov m M ζ T u x₁ y₁ * stationaryLagCov m M ζ T u x₂ y₂ =
      if Sum.elim id id x₁ = Sum.elim id id y₁ ∧ Sum.elim id id x₂ = Sum.elim id id y₂ then
        sylvesterSiteSol m M ζ T (Sum.elim id id x₁) (Sum.elim id id x₂)
          (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) y₁) (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) y₂)
          (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) x₁) (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) x₂)
      else 0 := by
  by_cases h1 : Sum.elim id id x₁ = Sum.elim id id y₁
  · by_cases h2 : Sum.elim id id x₂ = Sum.elim id id y₂
    · rw [ite_eq_left ⟨h1, h2⟩,
        ← setIntegral_Ioi_exp_neg_siteBlockA_prod T hm hM hζ (Sum.elim id id x₁)
          (Sum.elim id id x₂) (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) x₁)
          (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) y₁) (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) x₂)
          (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) y₂)]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      rw [stationaryLagCov_apply, stationaryLagCov_apply,
        exp_neg_driftMatrix_mul_stationaryCov_apply, exp_neg_driftMatrix_mul_stationaryCov_apply,
        ite_eq_left h1, ite_eq_left h2]
    · rw [ite_eq_right (fun h ↦ h2 h.2)]
      have h0 : (fun u : ℝ ↦ stationaryLagCov m M ζ T u x₁ y₁ *
          stationaryLagCov m M ζ T u x₂ y₂) = fun _ ↦ 0 := by
        ext u; rw [stationaryLagCov_diff_site_eq_zero m M ζ T u h2, mul_zero]
      rw [h0, integral_zero]
  · rw [ite_eq_right (fun h ↦ h1 h.1)]
    have h0 : (fun u : ℝ ↦ stationaryLagCov m M ζ T u x₁ y₁ *
        stationaryLagCov m M ζ T u x₂ y₂) = fun _ ↦ 0 := by
      ext u; rw [stationaryLagCov_diff_site_eq_zero m M ζ T u h1, zero_mul]
    rw [h0, integral_zero]

/-- Congruence of `cov[X, Y; P]` under `P`-a.e. equality in the second argument. -/
theorem covariance_congr_right_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y₁ Y₂ : Ω → ℝ} (h : Y₁ =ᵐ[P] Y₂) : cov[X, Y₁; P] = cov[X, Y₂; P] := by
  simp only [covariance, integral_congr_ae h]
  exact integral_congr_ae (h.mono fun ω hω ↦ by dsimp only; rw [hω])

end SharedTimeIntegralBrackets

end

end

end Papers.arxiv_2309_03328
