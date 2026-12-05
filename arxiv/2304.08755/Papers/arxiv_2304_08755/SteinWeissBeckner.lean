module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Li, Zhanpeng Gu, Dunyan Yan, Zhongci
   Hang, "Sharp bounds for a class of integral operators in weighted-type spaces on Heisenberg
   group", arXiv:2304.08755, https://arxiv.org/abs/2304.08755. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_08755.SteinWeissKernel
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Instances.Matrix
import TauCeti.Geometry.Euclidean.Volume.OrthogonalGroup
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Integral.Dilation
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.Unique
import TauCeti.Topology.Algebra.OrthogonalGroup

/-!
# The Stein–Weiss–Beckner Sharp $L^p$ Inequality

Formalization of the classical Euclidean Stein–Weiss–Beckner theorem (Section 1, Theorem 1,
`\label{mian_01}` of `arXiv:2304.08755v1`), proved completely under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. `steinWeiss_beckner_bound` and `steinWeiss_beckner_norm_bound`: sharp $L^p(\mathbb{R}^n)$
   boundedness of `steinWeissOp K` with constant `steinWeissConst n p K` for `2 ≤ n` and `1 < p`.
2. `steinWeiss_beckner_sharp`: optimality of `steinWeissConst n p K` via near-critical power test
   functions on expanding annuli.

Kernel setup, finiteness of `steinWeissConst`, `SO(n)` transitivity, dual kernel symmetry, the
`n = 1` counterexample (`so1_counterexample_violates_bound`), and the `n = 2` non-vacuity check
(`steinWeissRadialKernel_nonvacuous_n2`) live in `Papers.arxiv_2304_08755.SteinWeissKernel`. -/

namespace Papers.arxiv_2304_08755

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

public section

private lemma rpow_dim_cancel {r : ℝ} (hr : 0 < r) (n : ℕ) : r ^ n * r ^ (-(n : ℝ)) = 1 := by
  rw [← Real.rpow_natCast r n, ← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero]

private noncomputable def soHaarMeasure (n : ℕ) :
    Measure (Matrix.specialOrthogonalGroup (Fin n) ℝ) := MeasureTheory.Measure.haarMeasure ⊤

private instance instIsProbabilityMeasureSoHaar (n : ℕ) :
    IsProbabilityMeasure (soHaarMeasure n) :=
  ⟨by simpa [soHaarMeasure] using (MeasureTheory.Measure.haarMeasure_self
    (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (Matrix.specialOrthogonalGroup (Fin n) ℝ))))⟩

private instance instIsMulRightInvariantSoHaar (n : ℕ) :
    (soHaarMeasure n).IsMulRightInvariant := by
  have : (soHaarMeasure n).IsHaarMeasure := by dsimp only [soHaarMeasure]; infer_instance
  exact MeasureTheory.Measure.isMulRightInvariant_of_isHaarMeasure_of_isFiniteMeasure _

private lemma lintegral_eq_toSphere_mul_lintegral_so {n : ℕ} (hn : 2 ≤ n)
    {g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ u, g u = (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere univ *
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (n - 1)) *
        ∫⁻ R : Matrix.specialOrthogonalGroup (Fin n) ℝ,
          g (r • soEquiv R (e1Vec (by omega))) ∂soHaarMeasure n := by
  have hn0 : 0 < n := by omega
  have : NeZero n := ⟨hn0.ne'⟩
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp [finrank_euclideanSpace]
  let ψ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    fun u ↦ ∫⁻ R : Matrix.specialOrthogonalGroup (Fin n) ℝ, g (soEquiv R u) ∂soHaarMeasure n
  have hact_meas : Measurable (Function.uncurry fun (R : Matrix.specialOrthogonalGroup (Fin n) ℝ)
      (u : EuclideanSpace ℝ (Fin n)) ↦ g (soEquiv R u)) :=
    hg.comp (continuous_soEquiv_act n).measurable
  have hψ_meas : Measurable ψ := (hact_meas.comp measurable_swap).lintegral_prod_right'
  have hψ_rot : ∀ (r : ℝ) (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
      ψ (r • (ω : EuclideanSpace ℝ (Fin n))) = ψ (r • e1Vec hn0) := by
    intro r ω
    obtain ⟨Q, hQ⟩ := exists_soEquiv_e1_eq hn (mem_sphere_zero_iff_norm.mp ω.2)
    have h1 : ψ (r • (ω : EuclideanSpace ℝ (Fin n))) =
        ∫⁻ R : Matrix.specialOrthogonalGroup (Fin n) ℝ,
          g (r • soEquiv (R * Q) (e1Vec hn0)) ∂soHaarMeasure n :=
      lintegral_congr fun R ↦ by rw [soEquiv_mul, hQ, map_smul]
    have h2 : ψ (r • e1Vec hn0) = ∫⁻ R : Matrix.specialOrthogonalGroup (Fin n) ℝ,
        g (r • soEquiv R (e1Vec hn0)) ∂soHaarMeasure n := lintegral_congr fun R ↦ by rw [map_smul]
    rw [h1, h2]
    exact (MeasureTheory.measurePreserving_mul_right (soHaarMeasure n) Q).lintegral_comp_emb
      (Homeomorph.mulRight Q).measurableEmbedding (fun R ↦ g (r • soEquiv R (e1Vec hn0)))
  have havg : ∫⁻ u, g u = ∫⁻ u, ψ u := by
    have hrot : ∀ R : Matrix.specialOrthogonalGroup (Fin n) ℝ,
        ∫⁻ u, g (soEquiv R u) = ∫⁻ u, g u := fun R ↦
      (soEquiv R).measurePreserving.lintegral_comp_emb
        (soEquiv R).toHomeomorph.measurableEmbedding g
    calc ∫⁻ u, g u = ∫⁻ _ : Matrix.specialOrthogonalGroup (Fin n) ℝ,
            (∫⁻ u, g u) ∂soHaarMeasure n := by
          rw [lintegral_const, IsProbabilityMeasure.measure_univ, mul_one]
      _ = ∫⁻ R : Matrix.specialOrthogonalGroup (Fin n) ℝ,
            (∫⁻ u, g (soEquiv R u)) ∂soHaarMeasure n := lintegral_congr fun R ↦ (hrot R).symm
      _ = ∫⁻ u, ψ u := lintegral_lintegral_swap hact_meas.aemeasurable
  rw [havg, TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hψ_meas]
  have hsph : (fun ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) -
        1)) * ψ (r • (ω : EuclideanSpace ℝ (Fin n)))) =
      fun _ ↦ ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (n - 1)) *
        ∫⁻ R : Matrix.specialOrthogonalGroup (Fin n) ℝ,
          g (r • soEquiv R (e1Vec hn0)) ∂soHaarMeasure n := by
    ext ω; simp only [hfin, hψ_rot _ ω, ψ]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    congr 1; exact lintegral_congr fun R ↦ by rw [map_smul]
  rw [hsph, lintegral_const, mul_comm]

private lemma lintegral_so_z_eq {n : ℕ} (hn : 2 ≤ n)
    {g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hg : Measurable g)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ≠ 0) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere univ *
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (n - 1)) *
          ∫⁻ R : Matrix.specialOrthogonalGroup (Fin n) ℝ, g (r • soEquiv R z) ∂soHaarMeasure n =
      ENNReal.ofReal (‖z‖ ^ (-(n : ℝ))) * ∫⁻ u, g u := by
  have hn0 : 0 < n := by omega
  have hs : 0 < ‖z‖ := norm_pos_iff.mpr hz
  obtain ⟨Q, hQ⟩ := exists_smul_soEquiv_e1_eq hn hz
  let H : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (t ^ (n - 1)) *
    ∫⁻ R : Matrix.specialOrthogonalGroup (Fin n) ℝ, g (t • soEquiv R (e1Vec hn0)) ∂soHaarMeasure n
  have hrad : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (n - 1)) *
        ∫⁻ R : Matrix.specialOrthogonalGroup (Fin n) ℝ, g (r • soEquiv R z) ∂soHaarMeasure n =
      ENNReal.ofReal (‖z‖ ^ (-(n : ℝ))) * ∫⁻ t in Ioi (0 : ℝ), H t := by
    have hstep1 : (fun r : ℝ ↦ ENNReal.ofReal (r ^ (n - 1)) *
          ∫⁻ R : Matrix.specialOrthogonalGroup (Fin n) ℝ, g (r • soEquiv R z) ∂soHaarMeasure n) =
        fun r : ℝ ↦ ENNReal.ofReal (‖z‖ ^ (-(n - 1 : ℕ) : ℝ)) * H (‖z‖ • r) := by
      ext r
      have hrot : ∫⁻ R : Matrix.specialOrthogonalGroup (Fin n) ℝ,
            g (r • soEquiv R z) ∂soHaarMeasure n =
          ∫⁻ R : Matrix.specialOrthogonalGroup (Fin n) ℝ,
            g ((‖z‖ • r) • soEquiv R (e1Vec hn0)) ∂soHaarMeasure n := by
        have h1 : ∀ R : Matrix.specialOrthogonalGroup (Fin n) ℝ,
            g (r • soEquiv R z) = g ((‖z‖ • r) • soEquiv (R * Q) (e1Vec hn0)) := fun R ↦ by
          rw [congr_arg (fun u ↦ g (r • soEquiv R u)) hQ.symm, map_smul, smul_smul,
            mul_comm r ‖z‖, ← soEquiv_mul]; rfl
        simp_rw [h1]
        exact (MeasureTheory.measurePreserving_mul_right (soHaarMeasure n) Q).lintegral_comp_emb
          (Homeomorph.mulRight Q).measurableEmbedding
          (fun R ↦ g ((‖z‖ • r) • soEquiv R (e1Vec hn0)))
      rw [hrot]
      simp only [H, smul_eq_mul, mul_pow, ENNReal.ofReal_mul (pow_nonneg hs.le _), ← mul_assoc]
      congr 1
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _), mul_comm (‖z‖ ^ _),
        rpow_dim_cancel hs (n - 1), ENNReal.ofReal_one, one_mul]
    simp_rw [hstep1]
    have hind : ∫⁻ r in Ioi (0 : ℝ), H (‖z‖ • r) = ∫⁻ r, (Ioi (0 : ℝ)).indicator H (‖z‖ • r) := by
      rw [← lintegral_indicator measurableSet_Ioi]; refine lintegral_congr fun r ↦ ?_
      by_cases hr : 0 < r
      · simp [Set.mem_Ioi, hr, mul_pos hs hr]
      · have hsr : ¬ (0 < ‖z‖ * r) :=
          not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hs.le (not_lt.mp hr))
        simp [Set.mem_Ioi, hr, hsr]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hind,
      Measure.lintegral_comp_smul volume _ hs.ne', lintegral_indicator measurableSet_Ioi]
    simp only [Module.finrank_self, pow_one, abs_of_pos (inv_pos.mpr hs), ← mul_assoc,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _)]
    congr 2; rw [← Real.rpow_neg_one, ← Real.rpow_add hs]; congr 1
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; ring
  rw [hrad, mul_left_comm ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere univ),
    ← lintegral_eq_toSphere_mul_lintegral_so hn hg]

/-! ### Theorem 1: Stein–Weiss–Beckner $L^p$ Boundedness and Sharpness -/

private lemma stronglyMeasurable_steinWeissOp_of_stronglyMeasurable {n : ℕ}
    {K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} (hK : IsSteinWeissKernel K)
    {f₀ : EuclideanSpace ℝ (Fin n) → ℝ} (hf₀ : StronglyMeasurable f₀) :
    StronglyMeasurable (steinWeissOp K f₀) := by
  let U : Set (EuclideanSpace ℝ (Fin n)) := {0}ᶜ
  have hK_cont : Continuous (fun q : U × EuclideanSpace ℝ (Fin n) ↦ K q.1.1 q.2) :=
    hK.continuousOn.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd) fun q ↦ by
        simp only [Set.mem_ofPred_eq, ne_eq, Prod.mk_eq_zero, not_and]
        exact fun h0 ↦ absurd h0 q.1.2
  have hint_U : StronglyMeasurable (Set.domRestrict U (steinWeissOp K f₀)) :=
    (hK_cont.stronglyMeasurable.mul (hf₀.comp_measurable measurable_snd)).integral_prod_right'
  have hint_Uc : StronglyMeasurable
      ((Uᶜ : Set (EuclideanSpace ℝ (Fin n))).domRestrict (steinWeissOp K f₀)) := by
    have heq : (Uᶜ : Set (EuclideanSpace ℝ (Fin n))).domRestrict (steinWeissOp K f₀) =
        fun _ : (Uᶜ : Set (EuclideanSpace ℝ (Fin n))) ↦ steinWeissOp K f₀ 0 := by
      ext u; rw [Set.domRestrict_apply, show u.1 = 0 by simpa [U] using u.2]
    rw [heq]; exact stronglyMeasurable_const
  exact stronglyMeasurable_of_restrict_of_restrict_compl
    isClosed_singleton.isOpen_compl.measurableSet hint_U hint_Uc

private lemma lintegral_steinWeissOp_rpow_holder_pt {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 1 < p)
    {K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} (hK : IsSteinWeissKernel K)
    {f₀ : EuclideanSpace ℝ (Fin n) → ℝ} (hf₀ : StronglyMeasurable f₀)
    (r : ℝ) (R : Matrix.specialOrthogonalGroup (Fin n) ℝ) (hr : 0 < r) :
    ‖steinWeissOp K f₀ (r • soEquiv R (e1Vec (by omega)))‖ₑ ^ p ≤
      ENNReal.ofReal (steinWeissConst n p K) ^ (p / (p / (p - 1))) *
        ∫⁻ z, ENNReal.ofReal (K (e1Vec (by omega)) z * ‖z‖ ^ ((n : ℝ) / (p / (p - 1)))) *
          ‖f₀ (r • soEquiv R z)‖ₑ ^ p := by
  have hn0 : 0 < n := by omega
  have : NeZero n := ⟨hn0.ne'⟩
  have hpq : p.HolderConjugate (p / (p - 1)) := Real.HolderConjugate.conjExponent hp
  set p' := p / (p - 1)
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp'0 : 0 < p' := hpq.symm.pos
  have hinv_sum : 1 / p + 1 / p' = 1 := by simpa [one_div] using hpq.inv_add_inv_eq_one
  have hK_meas := (continuous_kernel_left_e1 hn0 hK).measurable
  let x := r • soEquiv R (e1Vec hn0)
  have hstep1 : ‖steinWeissOp K f₀ x‖ₑ ≤
      ∫⁻ z, ENNReal.ofReal (K (e1Vec hn0) z) * ‖f₀ (r • soEquiv R z)‖ₑ := by
    calc ‖steinWeissOp K f₀ x‖ₑ ≤ ∫⁻ y, ‖K x y * f₀ y‖ₑ := eNorm_integral_le_lintegral_eNorm _
      _ = ∫⁻ y, ENNReal.ofReal (K x y) * ‖f₀ y‖ₑ :=
          lintegral_congr fun y ↦ by rw [eNorm_mul, Real.eNorm_of_nonneg (hK.nonneg x y)]
      _ = ENNReal.ofReal (r ^ n) *
            ∫⁻ z, ENNReal.ofReal (K x (r • soEquiv R z)) * ‖f₀ (r • soEquiv R z)‖ₑ :=
          lintegral_eq_rpow_mul_lintegral_smul_soEquiv R hr _
      _ = ∫⁻ z, ENNReal.ofReal (K (e1Vec hn0) z) * ‖f₀ (r • soEquiv R z)‖ₑ := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun z ↦ ?_
          have hK_sc : K x (r • soEquiv R z) = r ^ (-(n : ℝ)) * K (e1Vec hn0) z := by
            simp only [x]; rw [hK.homog hr, kernel_soEquiv hK R]
          rw [hK_sc, ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hr.le n),
            ← mul_assoc, rpow_dim_cancel hr n, one_mul]
  let U : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun z ↦
    ENNReal.ofReal (K (e1Vec hn0) z ^ (1 / p') * ‖z‖ ^ (-(n : ℝ) / (p * p')))
  let V : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun z ↦
    ENNReal.ofReal (K (e1Vec hn0) z ^ (1 / p) * ‖z‖ ^ ((n : ℝ) / (p * p'))) *
      ‖f₀ (r • soEquiv R z)‖ₑ
  have hU_meas : Measurable U :=
    ((hK_meas.pow_const _).mul (measurable_norm.pow_const _)).ennreal_ofReal
  have hV_meas : Measurable V :=
    (((hK_meas.pow_const _).mul (measurable_norm.pow_const _)).ennreal_ofReal).mul
      ((hf₀.measurable.comp ((soEquiv R).continuous.measurable.const_smul r)).eNorm)
  have hUV : ∀ᵐ z ∂volume,
      ENNReal.ofReal (K (e1Vec hn0) z) * ‖f₀ (r • soEquiv R z)‖ₑ = U z * V z := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin n)))]
      with z hz
    have hzs : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hKa : 0 ≤ K (e1Vec hn0) z := hK.nonneg _ _
    simp only [U, V, ← mul_assoc]; rw [← ENNReal.ofReal_mul (by positivity)]; congr 2
    calc K (e1Vec hn0) z = K (e1Vec hn0) z ^ (1 / p') * K (e1Vec hn0) z ^ (1 / p) *
            (‖z‖ ^ (-(n : ℝ) / (p * p')) * ‖z‖ ^ ((n : ℝ) / (p * p'))) := by
          rw [← Real.rpow_add' hKa (by linarith), add_comm, hinv_sum, Real.rpow_one,
            ← Real.rpow_add hzs, neg_div, neg_add_cancel, Real.rpow_zero, mul_one]
      _ = K (e1Vec hn0) z ^ (1 / p') * ‖z‖ ^ (-(n : ℝ) / (p * p')) *
            (K (e1Vec hn0) z ^ (1 / p) * ‖z‖ ^ ((n : ℝ) / (p * p'))) := by ring
  have hUp : ∀ z, U z ^ p' = ENNReal.ofReal (K (e1Vec hn0) z * ‖z‖ ^ (-(n : ℝ) / p)) := fun z ↦ by
    have hKa : 0 ≤ K (e1Vec hn0) z := hK.nonneg _ _; dsimp only [U]
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp'0.le,
      Real.mul_rpow (Real.rpow_nonneg hKa _) (Real.rpow_nonneg (norm_nonneg z) _),
      ← Real.rpow_mul hKa, ← Real.rpow_mul (norm_nonneg z), one_div_mul_cancel hp'0.ne',
      Real.rpow_one]
    congr 2; field_simp [hp0.ne', hp'0.ne']
  have hVp : ∀ z, V z ^ p = ENNReal.ofReal (K (e1Vec hn0) z * ‖z‖ ^ ((n : ℝ) / p')) *
      ‖f₀ (r • soEquiv R z)‖ₑ ^ p := fun z ↦ by
    have hKa : 0 ≤ K (e1Vec hn0) z := hK.nonneg _ _; dsimp only [V]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le,
      Real.mul_rpow (Real.rpow_nonneg hKa _) (Real.rpow_nonneg (norm_nonneg z) _),
      ← Real.rpow_mul hKa, ← Real.rpow_mul (norm_nonneg z), one_div_mul_cancel hp0.ne',
      Real.rpow_one]
    congr 3; field_simp [hp0.ne', hp'0.ne']
  have hstep2 : ‖steinWeissOp K f₀ x‖ₑ ≤ ENNReal.ofReal (steinWeissConst n p K) ^ (1 / p') *
      (∫⁻ z, ENNReal.ofReal (K (e1Vec hn0) z * ‖z‖ ^ ((n : ℝ) / p')) *
        ‖f₀ (r • soEquiv R z)‖ₑ ^ p) ^ (1 / p) := by
    calc ‖steinWeissOp K f₀ x‖ₑ ≤ ∫⁻ z, U z * V z := hstep1.trans_eq (lintegral_congr_ae hUV)
      _ ≤ (∫⁻ z, U z ^ p') ^ (1 / p') * (∫⁻ z, V z ^ p) ^ (1 / p) :=
          ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq.symm hU_meas.aemeasurable
            hV_meas.aemeasurable
      _ = ENNReal.ofReal (steinWeissConst n p K) ^ (1 / p') *
            (∫⁻ z, ENNReal.ofReal (K (e1Vec hn0) z * ‖z‖ ^ ((n : ℝ) / p')) *
              ‖f₀ (r • soEquiv R z)‖ₑ ^ p) ^ (1 / p) := by
          simp_rw [hUp, hVp, lintegral_kernel_e1_right_eq_const hn hp hK]
  calc ‖steinWeissOp K f₀ x‖ₑ ^ p ≤ (ENNReal.ofReal (steinWeissConst n p K) ^ (1 / p') *
        (∫⁻ z, ENNReal.ofReal (K (e1Vec hn0) z * ‖z‖ ^ ((n : ℝ) / p')) *
          ‖f₀ (r • soEquiv R z)‖ₑ ^ p) ^ (1 / p)) ^ p := ENNReal.rpow_le_rpow hstep2 hp0.le
    _ = ENNReal.ofReal (steinWeissConst n p K) ^ (p / p') *
          ∫⁻ z, ENNReal.ofReal (K (e1Vec hn0) z * ‖z‖ ^ ((n : ℝ) / p')) *
            ‖f₀ (r • soEquiv R z)‖ₑ ^ p := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          one_div_mul_cancel hp0.ne', ENNReal.rpow_one, one_div_mul_eq_div]

private lemma lintegral_steinWeissOp_rpow_le {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 1 < p)
    {K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} (hK : IsSteinWeissKernel K)
    {f₀ : EuclideanSpace ℝ (Fin n) → ℝ} (hf₀ : StronglyMeasurable f₀) :
    ∫⁻ x, ‖steinWeissOp K f₀ x‖ₑ ^ p ≤
      ENNReal.ofReal (steinWeissConst n p K) ^ p * ∫⁻ u, ‖f₀ u‖ₑ ^ p := by
  have hn0 : 0 < n := by omega
  have : NeZero n := ⟨hn0.ne'⟩
  have hpq : p.HolderConjugate (p / (p - 1)) := Real.HolderConjugate.conjExponent hp
  set p' := p / (p - 1)
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp'0 : 0 < p' := hpq.symm.pos
  set A := steinWeissConst n p K
  have hK_meas := (continuous_kernel_left_e1 hn0 hK).measurable
  have hTf_meas : Measurable (fun x ↦ ‖steinWeissOp K f₀ x‖ₑ ^ p) :=
    ((stronglyMeasurable_steinWeissOp_of_stronglyMeasurable hK hf₀).measurable.eNorm).pow_const p
  have hf_meas : Measurable (fun u ↦ ‖f₀ u‖ₑ ^ p) := (hf₀.measurable.eNorm).pow_const p
  let ν : Measure (ℝ × Matrix.specialOrthogonalGroup (Fin n) ℝ) :=
    (volume.restrict (Ioi (0 : ℝ))).prod (soHaarMeasure n)
  have hact_meas : Measurable
      (fun q : (ℝ × Matrix.specialOrthogonalGroup (Fin n) ℝ) × EuclideanSpace ℝ (Fin n) ↦
        q.1.1 • soEquiv q.1.2 q.2) :=
    (continuous_fst.fst.smul ((continuous_soEquiv_act n).comp
      (continuous_fst.snd.prodMk continuous_snd))).measurable
  let W : (ℝ × Matrix.specialOrthogonalGroup (Fin n) ℝ) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    fun q z ↦ ENNReal.ofReal (q.1 ^ (n - 1)) *
      (ENNReal.ofReal (K (e1Vec hn0) z * ‖z‖ ^ ((n : ℝ) / p')) *
        ‖f₀ (q.1 • soEquiv q.2 z)‖ₑ ^ p)
  have hW_meas : Measurable (Function.uncurry W) :=
    (((measurable_fst.comp measurable_fst).pow_const _).ennreal_ofReal).mul
      ((((hK_meas.comp measurable_snd).mul
        ((measurable_norm.comp measurable_snd).pow_const _)).ennreal_ofReal).mul
        (hf_meas.comp hact_meas))
  let I_W : ℝ≥0∞ := ∫⁻ q, (∫⁻ z, W q z) ∂ν
  have h1 : (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (n - 1)) *
        ∫⁻ R : Matrix.specialOrthogonalGroup (Fin n) ℝ,
          ‖steinWeissOp K f₀ (r • soEquiv R (e1Vec hn0))‖ₑ ^ p ∂soHaarMeasure n) ≤
      ENNReal.ofReal A ^ (p / p') * I_W := by
    have hIW : I_W = ∫⁻ r in Ioi (0 : ℝ), ∫⁻ R : Matrix.specialOrthogonalGroup (Fin n) ℝ,
        (∫⁻ z, W (r, R) z) ∂soHaarMeasure n :=
      lintegral_prod (fun q ↦ ∫⁻ z, W q z) hW_meas.lintegral_prod_right'.aemeasurable
    rw [hIW, ← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by positivity)
      ENNReal.ofReal_ne_top)]
    refine setLIntegral_mono' measurableSet_Ioi fun r hr ↦ ?_
    calc ENNReal.ofReal (r ^ (n - 1)) *
            ∫⁻ R : Matrix.specialOrthogonalGroup (Fin n) ℝ,
              ‖steinWeissOp K f₀ (r • soEquiv R (e1Vec hn0))‖ₑ ^ p ∂soHaarMeasure n
        ≤ ENNReal.ofReal (r ^ (n - 1)) *
            ∫⁻ R : Matrix.specialOrthogonalGroup (Fin n) ℝ,
              (ENNReal.ofReal A ^ (p / p') *
                ∫⁻ z, ENNReal.ofReal (K (e1Vec hn0) z * ‖z‖ ^ ((n : ℝ) / p')) *
                  ‖f₀ (r • soEquiv R z)‖ₑ ^ p) ∂soHaarMeasure n := by
          gcongr; exact lintegral_steinWeissOp_rpow_holder_pt hn hp hK hf₀ r _ hr
      _ = ENNReal.ofReal A ^ (p / p') * ∫⁻ R : Matrix.specialOrthogonalGroup (Fin n) ℝ,
            (∫⁻ z, W (r, R) z) ∂soHaarMeasure n := by
          rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by positivity)
            ENNReal.ofReal_ne_top), ← mul_assoc, mul_comm (ENNReal.ofReal (r ^ (n - 1))),
            mul_assoc, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1; exact lintegral_congr fun R ↦
            (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
  have h2 : (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere univ * I_W =
      ENNReal.ofReal A * ∫⁻ u, ‖f₀ u‖ₑ ^ p := by
    have hswap : I_W = ∫⁻ z, ∫⁻ q, W q z ∂ν :=
      lintegral_lintegral_swap (f := fun q z ↦ W q z) hW_meas.aemeasurable
    rw [hswap, ← lintegral_const_mul' _ _
      (measure_lt_top (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere univ).ne]
    have hinner_z : ∀ᵐ z ∂volume,
        (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere univ * (∫⁻ q, W q z ∂ν) =
          ENNReal.ofReal (K (e1Vec hn0) z * ‖z‖ ^ (-(n : ℝ) / p)) * ∫⁻ u, ‖f₀ u‖ₑ ^ p := by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin n)))]
        with z hz
      have hzs : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have hq_int : ∫⁻ q, W q z ∂ν =
          ENNReal.ofReal (K (e1Vec hn0) z * ‖z‖ ^ ((n : ℝ) / p')) *
            ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (n - 1)) *
              ∫⁻ R : Matrix.specialOrthogonalGroup (Fin n) ℝ,
                ‖f₀ (r • soEquiv R z)‖ₑ ^ p ∂soHaarMeasure n := by
        have hq_prod : ∫⁻ q, W q z ∂ν =
            ∫⁻ r in Ioi (0 : ℝ), ∫⁻ R : Matrix.specialOrthogonalGroup (Fin n) ℝ,
              W (r, R) z ∂soHaarMeasure n :=
          lintegral_prod (fun q ↦ W q z)
            (hW_meas.comp (measurable_id.prodMk measurable_const)).aemeasurable
        rw [hq_prod]
        have hinner_r : ∀ r : ℝ, ∫⁻ R : Matrix.specialOrthogonalGroup (Fin n) ℝ,
              W (r, R) z ∂soHaarMeasure n =
            ENNReal.ofReal (K (e1Vec hn0) z * ‖z‖ ^ ((n : ℝ) / p')) *
              (ENNReal.ofReal (r ^ (n - 1)) *
                ∫⁻ R : Matrix.specialOrthogonalGroup (Fin n) ℝ,
                  ‖f₀ (r • soEquiv R z)‖ₑ ^ p ∂soHaarMeasure n) := fun r ↦ by
          simp only [W]; rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
            mul_comm (ENNReal.ofReal (r ^ (n - 1))), mul_assoc]
        simp_rw [hinner_r]; exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      rw [hq_int, ← mul_assoc,
        mul_right_comm ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere univ),
        lintegral_so_z_eq hn hf_meas hz, mul_right_comm _ (∫⁻ u, ‖f₀ u‖ₑ ^ p),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hzs.le _)]
      congr 2; rw [mul_left_comm (‖z‖ ^ _), ← Real.rpow_add hzs]; congr 2
      have hinv_p : 1 - 1 / p' = 1 / p := by
        have h1 : 1 / p + 1 / p' = 1 := by simpa [one_div] using hpq.inv_add_inv_eq_one
        linarith
      calc -(n : ℝ) + (n : ℝ) / p' = -(n : ℝ) * (1 - 1 / p') := by ring
        _ = -(n : ℝ) * (1 / p) := by rw [hinv_p]
        _ = -(n : ℝ) / p := by ring
    have hfun_meas : AEMeasurable
        (fun a ↦ ENNReal.ofReal (K (e1Vec hn0) a * ‖a‖ ^ (-(n : ℝ) / p))) volume :=
      (hK_meas.mul (measurable_norm.pow_const _)).ennreal_ofReal.aemeasurable
    rw [lintegral_congr_ae hinner_z, lintegral_mul_const'' _ hfun_meas,
      lintegral_kernel_e1_right_eq_const hn hp hK]
  have hA_pow : ENNReal.ofReal A ^ (p / p') * ENNReal.ofReal A = ENNReal.ofReal A ^ p := by
    by_cases hAz : A = 0
    · simp [hAz, hp0, div_pos hp0 hp'0]
    · have hApos : 0 < A := lt_of_le_of_ne (steinWeissConst_nonneg n p hK) (Ne.symm hAz)
      nth_rw 2 [← ENNReal.rpow_one (ENNReal.ofReal A)]
      rw [← ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.mpr hApos).ne' ENNReal.ofReal_ne_top]
      congr 1; rw [hpq.div_conj_eq_sub_one, sub_add_cancel]
  dsimp only [A] at h1 h2 hA_pow ⊢
  rw [lintegral_eq_toSphere_mul_lintegral_so hn hTf_meas]
  calc (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere univ *
          ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (n - 1)) *
            ∫⁻ R : Matrix.specialOrthogonalGroup (Fin n) ℝ,
              ‖steinWeissOp K f₀ (r • soEquiv R (e1Vec hn0))‖ₑ ^ p ∂soHaarMeasure n
      ≤ (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere univ *
          (ENNReal.ofReal (steinWeissConst n p K) ^ (p / p') * I_W) := by gcongr
    _ = ENNReal.ofReal (steinWeissConst n p K) ^ (p / p') *
          ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere univ * I_W) := by ring
    _ = ENNReal.ofReal (steinWeissConst n p K) ^ p * ∫⁻ u, ‖f₀ u‖ₑ ^ p := by
        rw [h2, ← mul_assoc, hA_pow]

/-- **Stein–Weiss–Beckner $L^p$ Boundedness.**
For `2 ≤ n`, `1 < p`, and a Stein–Weiss kernel `K` on `ℝⁿ × ℝⁿ`, the integral operator
`T f (x) = ∫ y, K x y * f y` maps `L^p(ℝⁿ)` boundedly into `L^p(ℝⁿ)` with operator bound
`steinWeissConst n p K`. -/
theorem steinWeiss_beckner_bound {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 1 < p)
    {K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} (hK : IsSteinWeissKernel K)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemLp f (ENNReal.ofReal p) volume) :
    MemLp (steinWeissOp K f) (ENNReal.ofReal p) volume ∧
      eLpNorm (steinWeissOp K f) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (steinWeissConst n p K) * eLpNorm f (ENNReal.ofReal p) volume := by
  have hn0 : 0 < n := by omega
  have : NeZero n := ⟨hn0.ne'⟩
  have hp0 : 0 < p := zero_lt_one.trans hp
  let f₀ := hf.aestronglyMeasurable.mk f
  have hf₀ : StronglyMeasurable f₀ := hf.aestronglyMeasurable.stronglyMeasurable_mk
  have hfae : f =ᵐ[volume] f₀ := hf.aestronglyMeasurable.ae_eq_mk
  have hTop_ae : steinWeissOp K f =ᵐ[volume] steinWeissOp K f₀ := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin n)))]
      with x _
    rw [steinWeissOp_apply, steinWeissOp_apply]
    exact integral_congr_ae (hfae.mono fun y hy ↦ by dsimp only; rw [hy])
  have hbound : eLpNorm (steinWeissOp K f) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (steinWeissConst n p K) * eLpNorm f (ENNReal.ofReal p) volume := by
    rw [eLpNorm_congr_ae hTop_ae, eLpNorm_congr_ae hfae,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
        ENNReal.ofReal_ne_top
        (stronglyMeasurable_steinWeissOp_of_stronglyMeasurable hK hf₀).aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
        ENNReal.ofReal_ne_top hf₀.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
    calc (∫⁻ x, ‖steinWeissOp K f₀ x‖ₑ ^ p) ^ (1 / p)
        ≤ (ENNReal.ofReal (steinWeissConst n p K) ^ p * ∫⁻ u, ‖f₀ u‖ₑ ^ p) ^ (1 / p) :=
          ENNReal.rpow_le_rpow (lintegral_steinWeissOp_rpow_le hn hp hK hf₀) (by positivity)
      _ = ENNReal.ofReal (steinWeissConst n p K) * (∫⁻ u, ‖f₀ u‖ₑ ^ p) ^ (1 / p) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
  exact ⟨memLp_iff.mpr
    (hbound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)), hbound⟩

/-- Real-valued $L^p$ norm form of `steinWeiss_beckner_bound`. -/
theorem steinWeiss_beckner_norm_bound {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 1 < p)
    {K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} (hK : IsSteinWeissKernel K)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemLp f (ENNReal.ofReal p) volume) :
    (eLpNorm (steinWeissOp K f) (ENNReal.ofReal p) volume).toReal ≤
      steinWeissConst n p K * (eLpNorm f (ENNReal.ofReal p) volume).toReal := by
  obtain ⟨_, hbound⟩ := steinWeiss_beckner_bound hn hp hK hf
  exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eLpNorm_ne_top)
    hbound).trans_eq
    (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (steinWeissConst_nonneg n p hK)])

private lemma steinWeiss_beckner_sharp_annulus {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 1 < p)
    {K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} (hK : IsSteinWeissKernel K)
    {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, MemLp f (ENNReal.ofReal p) volume →
      eLpNorm (steinWeissOp K f) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume)
    (hint_z : Integrable
      (fun z : EuclideanSpace ℝ (Fin n) ↦ K (e1Vec (by omega)) z * ‖z‖ ^ (-(n : ℝ) / p)) volume)
    (k : ℕ) :
    ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((k + 2 : ℝ)) \
        Metric.ball 0 ((k + 2 : ℝ)⁻¹),
      K (e1Vec (by omega)) z * ‖z‖ ^ (-(n : ℝ) / p) ≤ C := by
  have hn0 : 0 < n := by omega
  have : NeZero n := ⟨hn0.ne'⟩
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hfinrank : (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) = n := by
    simp [finrank_euclideanSpace]
  have hω_pos : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    ENNReal.toReal_pos
      (Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self zero_lt_one⟩).ne'
      measure_ball_lt_top.ne
  let δ : ℝ := (k + 2 : ℝ)⁻¹
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt1 : δ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hδ_inv : δ⁻¹ = (k + 2 : ℝ) := inv_inv _
  let ann : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 (k + 2 : ℝ) \ Metric.ball 0 δ
  have hann_meas : MeasurableSet ann := measurableSet_ball.diff measurableSet_ball
  let I_k : ℝ := ∫ z in ann, K (e1Vec hn0) z * ‖z‖ ^ (-(n : ℝ) / p)
  have hIk_nn : 0 ≤ I_k := setIntegral_nonneg hann_meas
    fun z _ ↦ mul_nonneg (hK.nonneg _ _) (Real.rpow_nonneg (norm_nonneg z) _)
  have heps_bound : ∀ m : ℕ,
      δ ^ ((m + 2 : ℝ)⁻¹) * δ ^ ((m + 2 : ℝ)⁻¹) * δ ^ ((m + 2 : ℝ)⁻¹) * I_k ≤ C := by
    intro m
    let ε : ℝ := (m + 2 : ℝ)⁻¹
    have hε_pos : 0 < ε := by positivity
    let fε : EuclideanSpace ℝ (Fin n) → ℝ :=
      (Metric.ball 0 1).indicator (fun x ↦ ‖x‖ ^ (-(n : ℝ) / p + ε))
    have hexp : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) < (-(n : ℝ) / p + ε) * p := by
      rw [hfinrank, show (-(n : ℝ) / p + ε) * p = -(n : ℝ) + ε * p by field_simp [hp0.ne']]
      linarith [mul_pos hε_pos hp0]
    have hfε_norm : ∀ {r : ℝ} (hr : 0 < r),
        eLpNorm ((Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r).indicator
          (fun x ↦ ‖x‖ ^ (-(n : ℝ) / p + ε))) (ENNReal.ofReal p) volume =
          ENNReal.ofReal (((n : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
            (r ^ (ε * p) / (ε * p))) ^ (1 / p)) := by
      intro r hr
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
        ENNReal.ofReal_ne_top
        ((measurable_norm.pow_const _).indicator measurableSet_ball).aestronglyMeasurable,
        ENNReal.toReal_ofReal hp0.le]
      have heq_ind : (fun x : EuclideanSpace ℝ (Fin n) ↦
            ‖(Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r).indicator
              (fun x ↦ ‖x‖ ^ (-(n : ℝ) / p + ε)) x‖ₑ ^ p) =
          (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r).indicator
            (fun x ↦ ENNReal.ofReal (‖x‖ ^ ((-(n : ℝ) / p + ε) * p))) := by
        ext x; by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r
        · simp only [hx, Set.indicator_of_mem,
            Real.eNorm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)]
          rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _) hp0.le,
            ← Real.rpow_mul (norm_nonneg x)]
        · simp [hx, hp0]
      simp_rw [heq_ind]; rw [lintegral_indicator measurableSet_ball,
        ← ofReal_integral_eq_lintegral_ofReal (TauCeti.integrableOn_norm_rpow_ball hexp)
          (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
        TauCeti.integral_norm_rpow_ball hexp hr.le, hfinrank,
        ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
      congr 2; rw [show (-(n : ℝ) / p + ε) * p = -(n : ℝ) + ε * p by field_simp [hp0.ne'],
        add_neg_cancel_left]
    have hfε_mem : MemLp fε (ENNReal.ofReal p) volume :=
      memLp_iff.mpr (by rw [hfε_norm zero_lt_one]; exact ENNReal.ofReal_lt_top)
    have hfε_pos : 0 < eLpNorm fε (ENNReal.ofReal p) volume := by
      rw [hfε_norm zero_lt_one]
      exact ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by positivity) _)
    have hop_nn : ∀ x, 0 ≤ steinWeissOp K fε x := fun x ↦ by
      rw [steinWeissOp_apply]; exact integral_nonneg fun y ↦ mul_nonneg (hK.nonneg x y)
        (Set.indicator_nonneg (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) y)
    have hpt : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) δ \ {0},
        (δ ^ ε * δ ^ ε * I_k) * ‖x‖ ^ (-(n : ℝ) / p + ε) ≤ steinWeissOp K fε x := by
      intro x hx
      have hx0 : x ≠ 0 := hx.2
      have hrx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hrx_lt : ‖x‖ < δ := by simpa [mem_ball_zero_iff] using hx.1
      obtain ⟨R, hR⟩ := exists_smul_soEquiv_e1_eq hn hx0
      have hK_int : Integrable (fun y ↦ K x y * fε y) volume := by
        obtain ⟨M, _, hM⟩ := exists_sphere_upper_bound hK
        have hexp1 : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) < -(n : ℝ) / p + ε := by
          rw [hfinrank]; have : -(n : ℝ) < -(n : ℝ) / p := by
            rw [neg_div]; exact neg_lt_neg (div_lt_self (Nat.cast_pos.mpr hn0) hp)
          linarith
        have hKc : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦ K x y) :=
          hK.continuousOn.comp_continuous (continuous_const.prodMk continuous_id) fun y ↦ by
            simp only [Set.mem_ofPred_eq, ne_eq, Prod.mk_eq_zero, not_and]
            exact fun h0 ↦ absurd h0 hx0
        rw [show (fun y ↦ K x y * fε y) =
            (Metric.ball 0 1).indicator (fun y ↦ K x y * ‖y‖ ^ (-(n : ℝ) / p + ε)) by
          ext y; simp [fε, Set.indicator], integrable_indicator_iff measurableSet_ball]
        refine ((TauCeti.integrableOn_norm_rpow_ball hexp1).const_mul
          (M * ‖x‖ ^ (-(n : ℝ)))).mono'
          (hKc.aestronglyMeasurable.mul
            (measurable_norm.pow_const _).aestronglyMeasurable).restrict ?_
        filter_upwards [ae_restrict_mem measurableSet_ball] with y _
        have h1 : ‖(e1Vec hn0, (0 : EuclideanSpace ℝ (Fin n)))‖ = 1 := by
          simp [Prod.norm_def, norm_e1Vec hn0]
        have hK_le : K x y ≤ M * ‖x‖ ^ (-(n : ℝ)) :=
          (kernel_le_sphere_bound hK hM fun h ↦ hx0 (congr_arg Prod.fst h)).trans
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hrx (le_max_left _ _)
              (neg_nonpos.mpr (Nat.cast_nonneg n))) ((hK.nonneg (e1Vec hn0) 0).trans (hM _ h1)))
        rw [Real.norm_of_nonneg (mul_nonneg (hK.nonneg x y) (Real.rpow_nonneg (norm_nonneg y) _))]
        exact mul_le_mul_of_nonneg_right hK_le (Real.rpow_nonneg (norm_nonneg y) _)
      have hsub_ann : ∀ z ∈ ann,
          ENNReal.ofReal (δ ^ ε * (K (e1Vec hn0) z * ‖z‖ ^ (-(n : ℝ) / p)) *
            ‖x‖ ^ (-(n : ℝ) / p + ε)) ≤
          ENNReal.ofReal (‖x‖ ^ n) * ENNReal.ofReal (K x (‖x‖ • soEquiv R z) *
            fε (‖x‖ • soEquiv R z)) := by
        intro z hz
        have hz_lo : δ ≤ ‖z‖ := by
          have : ¬ (‖z‖ < δ) := by simpa [ann, mem_ball_zero_iff] using hz.2
          linarith
        have hz_hi : ‖z‖ < δ⁻¹ := by simpa [ann, hδ_inv, mem_ball_zero_iff] using hz.1
        have hy_mem : ‖x‖ • soEquiv R z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
          rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hrx.le,
            LinearIsometryEquiv.norm_map]
          exact (mul_lt_mul'' hrx_lt hz_hi hrx.le (norm_nonneg z)).trans_eq
            (mul_inv_cancel₀ hδ_pos.ne')
        have hK_sc : K x (‖x‖ • soEquiv R z) = ‖x‖ ^ (-(n : ℝ)) * K (e1Vec hn0) z := by
          rw [congr_arg (fun u ↦ K u (‖x‖ • soEquiv R z)) hR.symm, hK.homog hrx,
            kernel_soEquiv hK R]
        have hnz : ‖‖x‖ • soEquiv R z‖ = ‖x‖ * ‖z‖ := by
          rw [norm_smul, Real.norm_of_nonneg hrx.le, LinearIsometryEquiv.norm_map]
        simp only [fε, hy_mem, Set.indicator_of_mem, hK_sc, hnz]
        rw [← ENNReal.ofReal_mul (pow_nonneg hrx.le n)]; refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.mul_rpow hrx.le (norm_nonneg z), Real.rpow_add hrx,
          Real.rpow_add (hδ_pos.trans_le hz_lo)]
        have hδ_le : δ ^ ε ≤ ‖z‖ ^ ε := Real.rpow_le_rpow hδ_pos.le hz_lo hε_pos.le
        have hKz_nn : 0 ≤ K (e1Vec hn0) z * ‖z‖ ^ (-(n : ℝ) / p) :=
          mul_nonneg (hK.nonneg _ _) (Real.rpow_nonneg (norm_nonneg z) _)
        calc δ ^ ε * (K (e1Vec hn0) z * ‖z‖ ^ (-(n : ℝ) / p)) *
                (‖x‖ ^ (-(n : ℝ) / p) * ‖x‖ ^ ε)
            ≤ ‖z‖ ^ ε * (K (e1Vec hn0) z * ‖z‖ ^ (-(n : ℝ) / p)) *
                (‖x‖ ^ (-(n : ℝ) / p) * ‖x‖ ^ ε) := by gcongr
          _ = ‖x‖ ^ n * (‖x‖ ^ (-(n : ℝ)) * K (e1Vec hn0) z *
                (‖x‖ ^ (-(n : ℝ) / p) * ‖x‖ ^ ε * (‖z‖ ^ (-(n : ℝ) / p) * ‖z‖ ^ ε))) := by
              rw [← mul_assoc (‖x‖ ^ n), ← mul_assoc (‖x‖ ^ n), rpow_dim_cancel hrx n]; ring
      have hlint_lo : ENNReal.ofReal ((δ ^ ε * δ ^ ε * I_k) * ‖x‖ ^ (-(n : ℝ) / p + ε)) ≤
          ENNReal.ofReal (steinWeissOp K fε x) := by
        rw [steinWeissOp_apply, ofReal_integral_eq_lintegral_ofReal hK_int
            (Filter.Eventually.of_forall fun y ↦ mul_nonneg (hK.nonneg x y)
              (Set.indicator_nonneg (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) y)),
          lintegral_eq_rpow_mul_lintegral_smul_soEquiv R hrx _,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        have hint_ann : IntegrableOn (fun z ↦ δ ^ ε * (K (e1Vec hn0) z * ‖z‖ ^ (-(n : ℝ) / p)) *
            ‖x‖ ^ (-(n : ℝ) / p + ε)) ann volume := (hint_z.integrableOn.const_mul _).mul_const _
        have h1 : δ ^ ε * δ ^ ε ≤ δ ^ ε := by
          simpa using mul_le_mul_of_nonneg_left
            (Real.rpow_le_one hδ_pos.le hδ_lt1.le hε_pos.le) (Real.rpow_nonneg hδ_pos.le _)
        calc ENNReal.ofReal ((δ ^ ε * δ ^ ε * I_k) * ‖x‖ ^ (-(n : ℝ) / p + ε))
            ≤ ENNReal.ofReal ((δ ^ ε * I_k) * ‖x‖ ^ (-(n : ℝ) / p + ε)) :=
              ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right h1 hIk_nn) (Real.rpow_nonneg hrx.le _))
          _ = ∫⁻ z in ann, ENNReal.ofReal (δ ^ ε * (K (e1Vec hn0) z * ‖z‖ ^ (-(n : ℝ) / p)) *
                ‖x‖ ^ (-(n : ℝ) / p + ε)) := by
              rw [← ofReal_integral_eq_lintegral_ofReal hint_ann
                (Filter.Eventually.of_forall fun z ↦ mul_nonneg (mul_nonneg
                  (Real.rpow_nonneg hδ_pos.le _) (mul_nonneg (hK.nonneg _ _)
                    (Real.rpow_nonneg (norm_nonneg z) _))) (Real.rpow_nonneg hrx.le _)),
                integral_mul_const, integral_const_mul, mul_assoc]
          _ ≤ ∫⁻ z in ann, ENNReal.ofReal (‖x‖ ^ n) *
                ENNReal.ofReal (K x (‖x‖ • soEquiv R z) * fε (‖x‖ • soEquiv R z)) :=
              setLIntegral_mono' hann_meas hsub_ann
          _ ≤ ∫⁻ z, ENNReal.ofReal (‖x‖ ^ n) *
                ENNReal.ofReal (K x (‖x‖ • soEquiv R z) * fε (‖x‖ • soEquiv R z)) :=
              setLIntegral_le_lintegral _ _
      exact (ENNReal.ofReal_le_ofReal_iff (hop_nn x)).mp hlint_lo
    let g_lo : EuclideanSpace ℝ (Fin n) → ℝ :=
      (Metric.ball 0 δ \ {0}).indicator (fun x ↦ ‖x‖ ^ (-(n : ℝ) / p + ε))
    have hg_ae : g_lo =ᵐ[volume]
        (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) δ).indicator
          (fun x ↦ ‖x‖ ^ (-(n : ℝ) / p + ε)) := by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin n)))]
        with x hx
      have hx0 : x ≠ 0 := hx
      by_cases hxb : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) δ <;> simp [g_lo, hxb, hx0]
    have hcoeff_nn : 0 ≤ δ ^ ε * δ ^ ε * I_k := mul_nonneg (by positivity) hIk_nn
    have hmono_norm :
        ENNReal.ofReal (δ ^ ε * δ ^ ε * I_k) * eLpNorm g_lo (ENNReal.ofReal p) volume ≤
          eLpNorm (steinWeissOp K fε) (ENNReal.ofReal p) volume := by
      have hg_aes : AEStronglyMeasurable g_lo volume :=
        ((measurable_norm.pow_const _).indicator (measurableSet_ball.diff
          (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin n))))).aestronglyMeasurable
      rw [← Real.eNorm_of_nonneg hcoeff_nn, ← eLpNorm_const_smul]
      refine eLpNorm_mono_real (hg_aes.const_smul _) fun x ↦ ?_
      by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) δ \ {0}
      · rw [Pi.smul_apply, smul_eq_mul, Real.norm_of_nonneg (mul_nonneg hcoeff_nn
          (Set.indicator_nonneg (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) x))]
        simpa [g_lo, hx] using hpt x hx
      · dsimp only [g_lo]; rw [Pi.smul_apply, Set.indicator_of_notMem hx, smul_zero, norm_zero]
        exact hop_nn x
    have hg_eq_mul : eLpNorm g_lo (ENNReal.ofReal p) volume =
        ENNReal.ofReal (δ ^ ε) * eLpNorm fε (ENNReal.ofReal p) volume := by
      rw [eLpNorm_congr_ae hg_ae, hfε_norm hδ_pos, hfε_norm zero_lt_one,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hδ_pos.le _)]
      congr 1; have hfac : (n : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
          (δ ^ (ε * p) / (ε * p)) =
          δ ^ (ε * p) * ((n : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
            (1 / (ε * p))) := by ring
      rw [Real.one_rpow, one_div, hfac,
        Real.mul_rpow (Real.rpow_nonneg hδ_pos.le _) (by positivity),
        ← Real.rpow_mul hδ_pos.le, mul_assoc, mul_inv_cancel₀ hp0.ne', mul_one]
    have hmul_le : ENNReal.ofReal (δ ^ ε * δ ^ ε * δ ^ ε * I_k) *
        eLpNorm fε (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C * eLpNorm fε (ENNReal.ofReal p) volume := by
      rw [show δ ^ ε * δ ^ ε * δ ^ ε * I_k = (δ ^ ε * δ ^ ε * I_k) * δ ^ ε by ring,
        ENNReal.ofReal_mul hcoeff_nn, mul_assoc, ← hg_eq_mul]
      exact hmono_norm.trans (hC fε hfε_mem)
    exact (ENNReal.ofReal_le_ofReal_iff hC0).mp
      ((ENNReal.mul_le_mul_iff_left hfε_pos.ne' hfε_mem.eLpNorm_ne_top).mp hmul_le)
  have hpow1 : Tendsto (fun m : ℕ ↦ δ ^ ((m + 2 : ℝ)⁻¹)) atTop (𝓝 1) := by
    have h : Tendsto (fun m : ℕ ↦ δ ^ ((m + 2 : ℝ)⁻¹)) atTop (𝓝 (δ ^ (0 : ℝ))) :=
      (Real.continuousAt_const_rpow hδ_pos.ne').tendsto.comp
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    rwa [Real.rpow_zero] at h
  simpa using le_of_tendsto_of_tendsto (((hpow1.mul hpow1).mul hpow1).mul tendsto_const_nhds)
    tendsto_const_nhds (Filter.Eventually.of_forall heps_bound)

/-- **Sharpness of the Stein–Weiss–Beckner Constant.**
For `2 ≤ n`, `1 < p`, and a Stein–Weiss kernel `K`, `steinWeissConst n p K` is the sharp
$L^p(\mathbb{R}^n) \to L^p(\mathbb{R}^n)$ operator bound for `steinWeissOp K`. -/
theorem steinWeiss_beckner_sharp {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 1 < p)
    {K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} (hK : IsSteinWeissKernel K)
    {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, MemLp f (ENNReal.ofReal p) volume →
      eLpNorm (steinWeissOp K f) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume) :
    steinWeissConst n p K ≤ C := by
  have hn0 : 0 < n := by omega
  have : NeZero n := ⟨hn0.ne'⟩
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ K (e1Vec hn0) z * ‖z‖ ^ (-(n : ℝ) / p)
  have hg_nn : ∀ z, 0 ≤ g z :=
    fun z ↦ mul_nonneg (hK.nonneg _ _) (Real.rpow_nonneg (norm_nonneg z) _)
  have hint_z : Integrable g volume := by
    refine ⟨((continuous_kernel_left_e1 hn0 hK).measurable.mul
      (measurable_norm.pow_const _)).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, show (fun z ↦ ‖g z‖ₑ) = fun z ↦ ENNReal.ofReal (g z) by
      ext z; exact Real.eNorm_of_nonneg (hg_nn z), lintegral_kernel_e1_right_eq_const hn hp hK]
    exact ENNReal.ofReal_lt_top
  have hA_eq : steinWeissConst n p K = ∫ z, g z :=
    (ENNReal.ofReal_eq_ofReal_iff (steinWeissConst_nonneg n p hK) (integral_nonneg hg_nn)).mp (by
      rw [ofReal_integral_eq_lintegral_ofReal hint_z (Filter.Eventually.of_forall hg_nn),
        lintegral_kernel_e1_right_eq_const hn hp hK])
  let ann : ℕ → Set (EuclideanSpace ℝ (Fin n)) :=
    fun k ↦ Metric.ball 0 ((k + 2 : ℝ)) \ Metric.ball 0 ((k + 2 : ℝ)⁻¹)
  have hann_meas : ∀ k : ℕ, MeasurableSet (ann k) :=
    fun _ ↦ measurableSet_ball.diff measurableSet_ball
  have hdom_lim : Tendsto (fun k : ℕ ↦ ∫ z, (ann k).indicator g z) atTop (𝓝 (∫ z, g z)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z ↦ ‖g z‖)
      (Filter.Eventually.of_forall fun k ↦ hint_z.aestronglyMeasurable.indicator (hann_meas k))
      (Filter.Eventually.of_forall fun _ ↦ Filter.Eventually.of_forall fun z ↦
        norm_indicator_le_norm_self g z) hint_z.norm ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin n)))]
      with z hz
    have hzs : 0 < ‖z‖ := norm_pos_iff.mpr hz
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt ‖z‖; obtain ⟨N₂, hN₂⟩ := exists_nat_gt ‖z‖⁻¹
    have hev : ∀ᶠ k : ℕ in atTop, (ann k).indicator g z = g z := by
      filter_upwards [eventually_ge_atTop (max N₁ N₂)] with k hk
      have hk1 : (N₁ : ℝ) ≤ k := Nat.cast_le.mpr ((le_max_left _ _).trans hk)
      have hk2 : (N₂ : ℝ) ≤ k := Nat.cast_le.mpr ((le_max_right _ _).trans hk)
      have hmem : z ∈ ann k := ⟨by rw [mem_ball_zero_iff]; linarith,
        by rw [mem_ball_zero_iff, not_lt, inv_le_comm₀ (by positivity) hzs]; linarith⟩
      exact Set.indicator_of_mem hmem g
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  have hbound_k : ∀ k : ℕ, ∫ z, (ann k).indicator g z ≤ C := fun k ↦ by
    rw [integral_indicator (hann_meas k)]
    exact steinWeiss_beckner_sharp_annulus hn hp hK hC0 hC hint_z k
  exact hA_eq.trans_le
    (le_of_tendsto_of_tendsto hdom_lim tendsto_const_nhds (Filter.Eventually.of_forall hbound_k))
end
end Papers.arxiv_2304_08755
