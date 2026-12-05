module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gioia Carinci, Chiara Franceschini, Davide
   Gabrielli, Cristian Giardinà, Dimitrios Tsagkarogiannis, "Solvable stationary non equilibrium
   states", arXiv:2307.02793 (v2), https://arxiv.org/abs/2307.02793. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_02793.ContinuousHeatProof

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.FrullaniIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Frullani–Tonelli Engine and Boundary Laplace Transforms

This module implements the Frullani integral wrappers, antiderivative telescoping identity, general
Tonelli–Frullani product integration engine, and Laplace transforms + uniform `L¹((0, ∞)^N)`
bounds for the boundary gain and boundary loss operators of the continuous heat conduction model
(`s = 1/2`, `arXiv:2307.02793v2`, Section 5).

## Main declarations

* `integrableOn_exp_sub_exp_div_Ioi`, `integral_Ioi_exp_sub_exp_div`: Frullani integral lemmas
  derived from Mathlib's `Frullani.integral_Ioi_eq`.
* `integral_Icc_antideriv_telescoping`, `integral_Icc_log_telescoping`: one-dimensional
  antiderivative telescoping identity on `[a, b]`.
* `master_tonelli_prod_integral`, `master_tonelli_frullani`,
  `master_tonelli_frullani_phiGt`, `master_tonelli_frullani_phiLt`,
  `master_tonelli_frullani_phiLt_phiGt`: Tonelli interchange and Frullani evaluation engine on
  `(0, ∞)^N`.
* `laplace_bdryGain_sub`, `laplace_bdryLoss_add`: Laplace transforms and uniform `L¹` bounds for
  the boundary gain and sink contributions.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_02793

open MeasureTheory ProbabilityTheory Set Real Filter
open scoped ENNReal Topology

/-- Frullani integrability of `(exp (-a * α) - exp (-b * α)) / α` on `(0, ∞)` for `a, b > 0`. -/
lemma integrableOn_exp_sub_exp_div_Ioi {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun α : ℝ ↦ (Real.exp (-(a * α)) - Real.exp (-(b * α))) / α)
      (Set.Ioi 0) volume := by
  have hcont : ContinuousOn
      (fun α : ℝ ↦ (Real.exp (-(a * α)) - Real.exp (-(b * α))) / α) (Set.Ioi 0) := by
    refine ContinuousOn.div ?_ continuousOn_id (fun α hα ↦ (Set.mem_Ioi.mp hα).ne')
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn.sub
      (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn
  have hasm : AEStronglyMeasurable
      (fun α : ℝ ↦ (Real.exp (-(a * α)) - Real.exp (-(b * α))) / α)
      (volume.restrict (Set.Ioi 0)) :=
    hcont.aestronglyMeasurable measurableSet_Ioi
  have h01 : IntegrableOn
      (fun α : ℝ ↦ (Real.exp (-(a * α)) - Real.exp (-(b * α))) / α) (Set.Ioc 0 1) volume := by
    refine Integrable.mono'
      (integrableOn_const (C := |a - b|) (hs := measure_Ioc_lt_top.ne))
      (hasm.mono_set Set.Ioc_subset_Ioi_self)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun α hα ↦ ?_)
    have hdiff : Differentiable ℝ (fun x : ℝ ↦ Real.exp (-x)) := (differentiable_id.neg).exp
    have hnorm : ∀ t ∈ Set.Ici (0 : ℝ),
        ‖deriv (fun x : ℝ ↦ Real.exp (-x)) t‖ ≤ (1 : ℝ) := fun t ht ↦ by
      rw [((hasDerivAt_neg t).exp).deriv, norm_mul, norm_neg, norm_one, mul_one,
        Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      linarith [Set.mem_Ici.mp ht]
    have hmvt := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_deriv_le (fun t _ ↦ hdiff t) hnorm
      (mul_nonneg ha.le hα.1.le) (mul_nonneg hb.le hα.1.le)
    rw [Real.norm_eq_abs, abs_sub_comm] at hmvt
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hα.1]
    calc
      |Real.exp (-(a * α)) - Real.exp (-(b * α))| / α
          ≤ (1 * ‖b * α - a * α‖) / α :=
        div_le_div_of_nonneg_right hmvt hα.1.le
      _ = |a - b| := by
        rw [one_mul, ← sub_mul, Real.norm_eq_abs, abs_mul, abs_of_pos hα.1, abs_sub_comm]
        field_simp [hα.1.ne']
  have h1inf : IntegrableOn
      (fun α : ℝ ↦ (Real.exp (-(a * α)) - Real.exp (-(b * α))) / α) (Set.Ioi 1) volume := by
    have ha_int : IntegrableOn (fun α : ℝ ↦ Real.exp (-a * α)) (Set.Ioi 1) volume :=
      integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 1
    have hb_int : IntegrableOn (fun α : ℝ ↦ Real.exp (-b * α)) (Set.Ioi 1) volume :=
      integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hb) 1
    refine (ha_int.add hb_int).mono' (hasm.mono_set (Set.Ioi_subset_Ioi zero_le_one))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun α hα ↦ ?_)
    have hα1 : (1 : ℝ) < α := Set.mem_Ioi.mp hα
    have hα0 : 0 < α := zero_lt_one.trans hα1
    change ‖(Real.exp (-(a * α)) - Real.exp (-(b * α))) / α‖ ≤
      Real.exp (-a * α) + Real.exp (-b * α)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hα0]
    calc
      |Real.exp (-(a * α)) - Real.exp (-(b * α))| / α
          ≤ (Real.exp (-(a * α)) + Real.exp (-(b * α))) / α :=
        div_le_div_of_nonneg_right
          ((abs_sub _ _).trans_eq (by rw [abs_of_pos (Real.exp_pos _),
            abs_of_pos (Real.exp_pos _)])) hα0.le
      _ ≤ Real.exp (-(a * α)) + Real.exp (-(b * α)) :=
        div_le_self (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) hα1.le
      _ = Real.exp (-a * α) + Real.exp (-b * α) := by ring_nf
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 :=
    (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hunion]
  exact h01.union h1inf

/-- Frullani integral `∫ α in (0, ∞), (exp (-a * α) - exp (-b * α)) / α = log (b / a)`. -/
lemma integral_Ioi_exp_sub_exp_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ α : ℝ in Set.Ioi 0, (Real.exp (-(a * α)) - Real.exp (-(b * α))) / α =
      Real.log (b / a) := by
  have hint : IntegrableOn
      (fun α : ℝ ↦ α⁻¹ • (Real.exp (-(a * α)) - Real.exp (-(b * α)))) (Set.Ioi 0) volume := by
    simpa only [smul_eq_mul, div_eq_inv_mul] using integrableOn_exp_sub_exp_div_Ioi ha hb
  have hL : Tendsto (fun x : ℝ ↦ Real.exp (-x)) (𝓝[>] 0) (𝓝 1) := by
    have ht : Tendsto (fun x : ℝ ↦ Real.exp (-x)) (𝓝 0) (𝓝 (Real.exp (-0))) :=
      (Real.continuous_exp.comp continuous_neg).continuousAt.tendsto
    simpa using ht.mono_left nhdsWithin_le_nhds
  have hloc : LocallyIntegrableOn (fun x : ℝ ↦ Real.exp (-x)) (Set.Ioi 0) volume :=
    (Real.continuous_exp.comp continuous_neg).continuousOn.locallyIntegrableOn measurableSet_Ioi
  have hfr := Frullani.integral_Ioi_eq hloc ha hb hL Real.tendsto_exp_neg_atTop_nhds_zero hint
  simpa only [smul_eq_mul, div_eq_inv_mul, sub_zero, mul_one] using hfr

/-- Antiderivative telescoping identity `(F_a - 2 F_u + F_b) F'_u` integrated over `[a, b]`. -/
lemma integral_Icc_antideriv_telescoping {a b t : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (htb : t * b < 1) :
    ∫ u in Set.Icc a b,
      (expMGFAntideriv a t - 2 * expMGFAntideriv u t + expMGFAntideriv b t) *
        exponentialMGF u t = 0 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  let F : ℝ → ℝ := fun u ↦ expMGFAntideriv u t
  let G : ℝ → ℝ := fun u ↦ (F a + F b) * F u - (F u) ^ 2
  have htu_of : ∀ u ∈ Set.Icc a b, t * u < 1 := by
    intro u hu
    rcases le_or_gt t 0 with ht0 | ht0
    · exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg ht0 (ha.trans hu.1)) zero_lt_one
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hu.2 ht0.le) htb
  have hderiv : ∀ u ∈ Set.uIcc a b,
      HasDerivAt G ((F a - 2 * F u + F b) * exponentialMGF u t) u := by
    intro u hu
    rw [Set.uIcc_of_le hab] at hu
    have hF := hasDerivAt_expMGFAntideriv (htu_of u hu)
    have hsq : HasDerivAt (fun x ↦ F x * F x) (2 * F u * exponentialMGF u t) u := by
      refine (hF.mul hF).congr_deriv ?_
      ring
    have hsq' : HasDerivAt (fun x ↦ (F x) ^ 2) (2 * F u * exponentialMGF u t) u := by
      simpa only [pow_two] using hsq
    refine ((hF.const_mul (F a + F b)).sub hsq').congr_deriv ?_
    ring
  have hint : IntervalIntegrable
      (fun u ↦ (F a - 2 * F u + F b) * exponentialMGF u t) volume a b := by
    refine ContinuousOn.intervalIntegrable_of_Icc hab ?_
    intro u hu
    have htu := htu_of u hu
    have hF_cont : ContinuousAt F u := (hasDerivAt_expMGFAntideriv htu).continuousAt
    have hMGF_cont : ContinuousAt (fun x ↦ exponentialMGF x t) u := by
      have heq : (fun x ↦ exponentialMGF x t) = fun x ↦ (1 - t * x)⁻¹ := by
        ext x; rw [exponentialMGF_def]
      rw [heq]
      exact (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).inv₀
        (sub_pos.mpr htu).ne'
    exact (((continuousAt_const.sub (continuousAt_const.mul hF_cont)).add
      continuousAt_const).mul hMGF_cont).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [G]
  ring

/-- Log-MGF telescoping identity over `[a, b]` for `0 < a ≤ b` and `t ≤ 0`. -/
lemma integral_Icc_log_telescoping {a b t : ℝ} (ha : 0 < a) (hab : a ≤ b) (ht : t ≤ 0) :
    ∫ u in Set.Icc a b,
      (Real.log (exponentialMGF a t) - 2 * Real.log (exponentialMGF u t) +
        Real.log (exponentialMGF b t)) * exponentialMGF u t = 0 := by
  have htb : t * b < 1 :=
    lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg ht (ha.le.trans hab)) zero_lt_one
  have heq : Set.EqOn
      (fun u ↦ (Real.log (exponentialMGF a t) - 2 * Real.log (exponentialMGF u t) +
        Real.log (exponentialMGF b t)) * exponentialMGF u t)
      (fun u ↦ t * ((expMGFAntideriv a t - 2 * expMGFAntideriv u t + expMGFAntideriv b t) *
        exponentialMGF u t))
      (Set.Icc a b) := by
    intro u _
    dsimp only
    rw [log_exponentialMGF_eq_mul_antideriv a t, log_exponentialMGF_eq_mul_antideriv u t,
      log_exponentialMGF_eq_mul_antideriv b t]
    ring
  rw [setIntegral_congr_fun measurableSet_Icc heq, integral_const_mul,
    integral_Icc_antideriv_telescoping ha.le hab htb, mul_zero]

/-- Integrability and exact `L¹((0, ∞))` value `|log (b / a)|` of the Frullani difference
`|(exp (-a α) - exp (-b α)) / α|`. -/
lemma integral_Ioi_abs_exp_sub_exp_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun α : ℝ ↦ |(Real.exp (-(a * α)) - Real.exp (-(b * α))) / α|)
        (Set.Ioi 0) volume ∧
      ∫ α : ℝ in Set.Ioi 0, |(Real.exp (-(a * α)) - Real.exp (-(b * α))) / α| =
        |Real.log (b / a)| := by
  have hint : IntegrableOn (fun α : ℝ ↦ |(Real.exp (-(a * α)) - Real.exp (-(b * α))) / α|)
      (Set.Ioi 0) volume :=
    (integrableOn_exp_sub_exp_div_Ioi ha hb).norm.congr
      (ae_of_all _ fun α ↦ Real.norm_eq_abs _)
  refine ⟨hint, ?_⟩
  rcases le_or_gt a b with hab | hba
  · have hnn : Set.EqOn (fun α : ℝ ↦ |(Real.exp (-(a * α)) - Real.exp (-(b * α))) / α|)
        (fun α : ℝ ↦ (Real.exp (-(a * α)) - Real.exp (-(b * α))) / α) (Set.Ioi 0) := by
      intro α hα
      have hα0 : 0 < α := Set.mem_Ioi.mp hα
      dsimp only
      apply abs_of_nonneg
      refine div_nonneg (sub_nonneg.mpr ?_) hα0.le
      exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hab hα0.le))
    rw [setIntegral_congr_fun measurableSet_Ioi hnn, integral_Ioi_exp_sub_exp_div ha hb,
      abs_of_nonneg (Real.log_nonneg ((one_le_div ha).mpr hab))]
  · have hnp : Set.EqOn (fun α : ℝ ↦ |(Real.exp (-(a * α)) - Real.exp (-(b * α))) / α|)
        (fun α : ℝ ↦ (Real.exp (-(b * α)) - Real.exp (-(a * α))) / α) (Set.Ioi 0) := by
      intro α hα
      have hα0 : 0 < α := Set.mem_Ioi.mp hα
      dsimp only
      rw [← abs_neg, ← neg_div, neg_sub]
      apply abs_of_nonneg
      refine div_nonneg (sub_nonneg.mpr ?_) hα0.le
      exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hba.le hα0.le))
    rw [setIntegral_congr_fun measurableSet_Ioi hnp, integral_Ioi_exp_sub_exp_div hb ha]
    have hlog : Real.log (a / b) = -Real.log (b / a) := by
      rw [← Real.log_inv, inv_div]
    have hneg : Real.log (b / a) < 0 := Real.log_neg (div_pos hb ha) ((div_lt_one ha).mpr hba)
    rw [hlog, abs_of_neg hneg]

/-- Tonelli–Fubini interchange and `L¹((0, ∞)^N)` Frullani bound for product kernels. -/
lemma master_tonelli_prod_integral {N : ℕ}
    (c : ℝ → ℝ) (φ : Fin N → ℝ → ℝ → ℝ) {a b B : ℝ} (ha : 0 < a) (hb : 0 < b) (hB : 0 ≤ B)
    (hsm : StronglyMeasurable
      (fun p : (Fin N → ℝ) × ℝ ↦ c p.2 * ∏ k : Fin N, φ k p.2 (p.1 k)))
    (hφ_int : ∀ α ∈ Set.Ioi (0 : ℝ), ∀ k : Fin N, IntegrableOn (φ k α) (Set.Ioi 0) volume)
    (hbound : ∀ α ∈ Set.Ioi (0 : ℝ),
      ‖c α‖ * (∏ k : Fin N, ∫ u : ℝ in Set.Ioi 0, ‖φ k α u‖) ≤
        B * |(Real.exp (-(a * α)) - Real.exp (-(b * α))) / α|) :
    Integrable (fun p : (Fin N → ℝ) × ℝ ↦ c p.2 * ∏ k : Fin N, φ k p.2 (p.1 k))
      ((volume.restrict (posDomain N)).prod (volume.restrict (Set.Ioi 0))) ∧
    IntegrableOn (fun z : Fin N → ℝ ↦ ∫ α : ℝ in Set.Ioi 0, c α * ∏ k : Fin N, φ k α (z k))
      (posDomain N) volume ∧
    (∫ z : Fin N → ℝ in posDomain N,
      ∫ α : ℝ in Set.Ioi 0, c α * ∏ k : Fin N, φ k α (z k)) =
      (∫ α : ℝ in Set.Ioi 0, c α * ∏ k : Fin N, ∫ u : ℝ in Set.Ioi 0, φ k α u) ∧
    (∫ z : Fin N → ℝ in posDomain N,
      ‖∫ α : ℝ in Set.Ioi 0, c α * ∏ k : Fin N, φ k α (z k)‖) ≤ B * |Real.log (b / a)| := by
  let ρ : Measure (Fin N → ℝ) := volume.restrict (posDomain N)
  let ν₀ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let H : (Fin N → ℝ) × ℝ → ℝ := fun p ↦ c p.2 * ∏ k : Fin N, φ k p.2 (p.1 k)
  have hfrull := integral_Ioi_abs_exp_sub_exp_div ha hb
  have hB_int : Integrable (fun α : ℝ ↦ B * |(Real.exp (-(a * α)) - Real.exp (-(b * α))) / α|)
      ν₀ :=
    hfrull.1.const_mul B
  have hρ_eq : ρ = Measure.pi (fun _ : Fin N ↦ ν₀) := restrict_posDomain_eq_pi N
  have hslice_enorm (α : ℝ) (hα : α ∈ Set.Ioi (0 : ℝ)) :
      (∫⁻ z : Fin N → ℝ, ‖H (z, α)‖ₑ ∂ρ) =
        ‖c α‖ₑ * ENNReal.ofReal (∏ k : Fin N, ∫ u : ℝ in Set.Ioi 0, ‖φ k α u‖) := by
    have heq : (fun z : Fin N → ℝ ↦ ‖H (z, α)‖ₑ) =
        fun z : Fin N → ℝ ↦ ‖c α‖ₑ * ∏ k : Fin N, ‖φ k α (z k)‖ₑ := by
      ext z
      simp only [H, Real.eNorm_eq_ofReal_abs, abs_mul, Finset.abs_prod]
      rw [ENNReal.ofReal_mul (abs_nonneg _),
        ENNReal.ofReal_prod_of_nonneg (fun k _ ↦ abs_nonneg _)]
    rw [heq]
    have hprod_meas : ∀ k : Fin N, AEMeasurable (fun u : ℝ ↦ ‖φ k α u‖ₑ) ν₀ := fun k ↦
      (hφ_int α hα k).aestronglyMeasurable.eNorm
    rw [lintegral_const_mul' _ _ eNorm_ne_top]
    congr 1
    rw [hρ_eq, TauCeti.lintegral_fintype_prod_eq_prod₀ (fun _ : Fin N ↦ ν₀) hprod_meas]
    have hk_eq (k : Fin N) :
        (∫⁻ u : ℝ, ‖φ k α u‖ₑ ∂ν₀) = ENNReal.ofReal (∫ u : ℝ in Set.Ioi 0, ‖φ k α u‖) := by
      have hnorm_int := (hφ_int α hα k).norm
      have heq_u : (fun u ↦ ‖φ k α u‖ₑ) = fun u ↦ ENNReal.ofReal ‖φ k α u‖ := by
        ext u; rw [← ofReal_norm]
      rw [heq_u, ofReal_integral_eq_lintegral_ofReal hnorm_int
        (ae_of_all _ fun u ↦ norm_nonneg _)]
    simp_rw [hk_eq]
    rw [ENNReal.ofReal_prod_of_nonneg (fun k _ ↦ integral_nonneg fun u ↦ norm_nonneg _)]
  have hfin_enorm : (∫⁻ p : (Fin N → ℝ) × ℝ, ‖H p‖ₑ ∂(ρ.prod ν₀)) < ⊤ := by
    rw [lintegral_prod_symm (fun p ↦ ‖H p‖ₑ) hsm.aestronglyMeasurable.eNorm]
    have hle : (∫⁻ α : ℝ, (∫⁻ z : Fin N → ℝ, ‖H (z, α)‖ₑ ∂ρ) ∂ν₀) ≤
        ∫⁻ α : ℝ, ENNReal.ofReal (B * |(Real.exp (-(a * α)) - Real.exp (-(b * α))) / α|) ∂ν₀ := by
      refine lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun α hα ↦ ?_)
      rw [hslice_enorm α hα, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hbound α hα)
    refine hle.trans_lt ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hB_int
      (ae_of_all _ fun α ↦ mul_nonneg hB (abs_nonneg _))]
    exact ENNReal.ofReal_lt_top
  have hH_int : Integrable H (ρ.prod ν₀) := ⟨hsm.aestronglyMeasurable, hfin_enorm⟩
  refine ⟨hH_int, hH_int.integral_prod_left, ?_, ?_⟩
  · rw [← integral_prod _ hH_int, integral_prod_symm _ hH_int]
    refine setIntegral_congr_fun measurableSet_Ioi fun α hα ↦ ?_
    change (∫ z : Fin N → ℝ, c α * ∏ k : Fin N, φ k α (z k) ∂ρ) =
      c α * ∏ k : Fin N, ∫ u : ℝ in Set.Ioi 0, φ k α u
    rw [integral_const_mul, hρ_eq, integral_fintype_prod_eq_prod (fun k u ↦ φ k α u)]
  · calc
      ∫ z : Fin N → ℝ in posDomain N, ‖∫ α : ℝ in Set.Ioi 0, H (z, α)‖
          ≤ ∫ z : Fin N → ℝ, (∫ α : ℝ in Set.Ioi 0, ‖H (z, α)‖) ∂ρ := by
        refine integral_mono_of_nonneg (ae_of_all _ fun z ↦ norm_nonneg _) ?_
          (ae_of_all _ fun z ↦ norm_integral_le_integral_norm _)
        exact hH_int.norm.integral_prod_left
      _ = ∫ α : ℝ, (∫ z : Fin N → ℝ, ‖H (z, α)‖ ∂ρ) ∂ν₀ := by
        rw [← integral_prod _ hH_int.norm, integral_prod_symm _ hH_int.norm]
      _ ≤ ∫ α : ℝ in Set.Ioi 0, B * |(Real.exp (-(a * α)) - Real.exp (-(b * α))) / α| := by
        refine integral_mono_ae hH_int.norm.integral_prod_right hB_int ?_
        refine ae_restrict_of_forall_mem measurableSet_Ioi fun α hα ↦ ?_
        change (∫ z : Fin N → ℝ, ‖c α * ∏ k : Fin N, φ k α (z k)‖ ∂ρ) ≤ _
        have hnorm_eq : (fun z : Fin N → ℝ ↦ ‖c α * ∏ k : Fin N, φ k α (z k)‖) =
            fun z : Fin N → ℝ ↦ ‖c α‖ * ∏ k : Fin N, ‖φ k α (z k)‖ := by
          ext z; simp only [norm_mul, norm_prod]
        rw [hnorm_eq, integral_const_mul, hρ_eq,
          integral_fintype_prod_eq_prod (fun k u ↦ ‖φ k α u‖)]
        exact hbound α hα
      _ = B * |Real.log (b / a)| := by
        rw [integral_const_mul, hfrull.2]

/-- Product integral over `(0, ∞)^N` with coordinate `x` replaced by `phiGt m t x α`. -/
lemma prod_phiGt_integral {N : ℕ} {m t : Fin N → ℝ} (hm : ∀ k, 0 < m k)
    (ht : ∀ k, t k < (m k)⁻¹) (x : Fin N) {α : ℝ} (hα : 0 ≤ α) :
    (∏ k : Fin N, ∫ u in Set.Ioi 0,
      (if k = x then phiGt m t x α u else phiBase m t k u)) =
      Real.exp ((t x - (m x)⁻¹) * α) * prodExponentialMGF m t := by
  have heq : (fun k : Fin N ↦ ∫ u in Set.Ioi 0,
      (if k = x then phiGt m t x α u else phiBase m t k u)) =
      fun k ↦ if k = x then Real.exp ((t x - (m x)⁻¹) * α) * exponentialMGF (m x) (t x)
        else exponentialMGF (m k) (t k) := by
    ext k; split_ifs with hkx
    · subst hkx; exact (phiGt_int_norm hm ht k hα).2.1
    · exact (phiBase_int_norm hm ht k).2.1
  rw [heq, prod_single_replace, mul_assoc, prodExponentialMGF_def,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x)]

/-- Product integral over `(0, ∞)^N` with coordinate `x` replaced by `phiLt m t x α`. -/
lemma prod_phiLt_integral {N : ℕ} {m t : Fin N → ℝ} (hm : ∀ k, 0 < m k)
    (ht : ∀ k, t k < (m k)⁻¹) (x : Fin N) {α : ℝ} (hα : 0 ≤ α) :
    (∏ k : Fin N, ∫ u in Set.Ioi 0,
      (if k = x then phiLt m t x α u else phiBase m t k u)) =
      (1 - Real.exp ((t x - (m x)⁻¹) * α)) * prodExponentialMGF m t := by
  have heq : (fun k : Fin N ↦ ∫ u in Set.Ioi 0,
      (if k = x then phiLt m t x α u else phiBase m t k u)) =
      fun k ↦ if k = x then (1 - Real.exp ((t x - (m x)⁻¹) * α)) * exponentialMGF (m x) (t x)
        else exponentialMGF (m k) (t k) := by
    ext k; split_ifs with hkx
    · subst hkx; exact (phiLt_int_norm hm ht k hα).2.1
    · exact (phiBase_int_norm hm ht k).2.1
  rw [heq, prod_single_replace, mul_assoc, prodExponentialMGF_def,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x)]

/-- Product integral over `(0, ∞)^N` with `x` replaced by `phiLt` and `y` replaced by `phiGt`. -/
lemma prod_phiLt_phiGt_integral {N : ℕ} {m t : Fin N → ℝ} (hm : ∀ k, 0 < m k)
    (ht : ∀ k, t k < (m k)⁻¹) {x y : Fin N} (hxy : x ≠ y) {α : ℝ} (hα : 0 ≤ α) :
    (∏ k : Fin N, ∫ u in Set.Ioi 0,
      (if k = x then phiLt m t x α u else if k = y then phiGt m t y α u
        else phiBase m t k u)) =
      (1 - Real.exp ((t x - (m x)⁻¹) * α)) * Real.exp ((t y - (m y)⁻¹) * α) *
        prodExponentialMGF m t := by
  have hMGF_erase :
      exponentialMGF (m x) (t x) * exponentialMGF (m y) (t y) *
        (∏ k ∈ (Finset.univ.erase x).erase y, exponentialMGF (m k) (t k)) =
      prodExponentialMGF m t := by
    rw [prodExponentialMGF_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x),
      ← Finset.mul_prod_erase (Finset.univ.erase x) _
        (Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩)]
    ring
  have heq : (fun k : Fin N ↦ ∫ u in Set.Ioi 0,
      (if k = x then phiLt m t x α u else if k = y then phiGt m t y α u
        else phiBase m t k u)) =
      fun k ↦ if k = x then (1 - Real.exp ((t x - (m x)⁻¹) * α)) * exponentialMGF (m x) (t x)
        else if k = y then Real.exp ((t y - (m y)⁻¹) * α) * exponentialMGF (m y) (t y)
        else exponentialMGF (m k) (t k) := by
    ext k; split_ifs with hkx hky
    · subst hkx; exact (phiLt_int_norm hm ht k hα).2.1
    · subst hky; exact (phiGt_int_norm hm ht k hα).2.1
    · exact (phiBase_int_norm hm ht k).2.1
  rw [heq, prod_pair_replace _ hxy]
  calc
    (1 - Real.exp ((t x - (m x)⁻¹) * α)) * exponentialMGF (m x) (t x) *
        (Real.exp ((t y - (m y)⁻¹) * α) * exponentialMGF (m y) (t y)) *
        ∏ k ∈ (Finset.univ.erase x).erase y, exponentialMGF (m k) (t k)
        = (1 - Real.exp ((t x - (m x)⁻¹) * α)) * Real.exp ((t y - (m y)⁻¹) * α) *
            (exponentialMGF (m x) (t x) * exponentialMGF (m y) (t y) *
              ∏ k ∈ (Finset.univ.erase x).erase y, exponentialMGF (m k) (t k)) := by ring
    _ = (1 - Real.exp ((t x - (m x)⁻¹) * α)) * Real.exp ((t y - (m y)⁻¹) * α) *
          prodExponentialMGF m t := by rw [hMGF_erase]

/-- Combined Tonelli–Frullani evaluation and `L¹((0, ∞)^N)` bound for nonnegative product kernels
whose `α`-integrand matches a Frullani difference scaled by `prodExponentialMGF m t`. -/
lemma master_tonelli_frullani {N : ℕ} {m t : Fin N → ℝ} (hm : ∀ k, 0 < m k)
    (ht : ∀ k, t k ≤ 0) (c : ℝ → ℝ) (φ : Fin N → ℝ → ℝ → ℝ) {a₁ b₁ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁)
    (hsm : StronglyMeasurable
      (fun p : (Fin N → ℝ) × ℝ ↦ c p.2 * ∏ k : Fin N, φ k p.2 (p.1 k)))
    (hφ_int : ∀ α ∈ Set.Ioi (0 : ℝ), ∀ k : Fin N, IntegrableOn (φ k α) (Set.Ioi 0) volume)
    (hφ_nn : ∀ α ∈ Set.Ioi (0 : ℝ), ∀ k : Fin N, ∀ u, 0 ≤ φ k α u)
    (hprod_eq : ∀ α ∈ Set.Ioi (0 : ℝ),
      c α * (∏ k : Fin N, ∫ u in Set.Ioi 0, φ k α u) =
        prodExponentialMGF m t * ((Real.exp (-(a₁ * α)) - Real.exp (-(b₁ * α))) / α)) :
    IntegrableOn (fun z : Fin N → ℝ ↦ ∫ α in Set.Ioi 0, c α * ∏ k : Fin N, φ k α (z k))
      (posDomain N) volume ∧
    (∫ z in posDomain N, ∫ α in Set.Ioi 0, c α * ∏ k : Fin N, φ k α (z k)) =
      prodExponentialMGF m t * Real.log (b₁ / a₁) ∧
    (∫ z in posDomain N, ‖∫ α in Set.Ioi 0, c α * ∏ k : Fin N, φ k α (z k)‖) ≤
      prodExponentialMGF m t * |Real.log (b₁ / a₁)| := by
  have hMGF_nn : 0 ≤ prodExponentialMGF m t := prodExponentialMGF_nonneg hm ht
  have hbound : ∀ α ∈ Set.Ioi (0 : ℝ),
      ‖c α‖ * (∏ k : Fin N, ∫ u in Set.Ioi 0, ‖φ k α u‖) ≤
        prodExponentialMGF m t * |(Real.exp (-(a₁ * α)) - Real.exp (-(b₁ * α))) / α| := by
    intro α hα
    have heq_norm : (∏ k : Fin N, ∫ u in Set.Ioi 0, ‖φ k α u‖) =
        ∏ k : Fin N, ∫ u in Set.Ioi 0, φ k α u := by
      refine Finset.prod_congr rfl fun k _ ↦ setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      exact Real.norm_of_nonneg (hφ_nn α hα k u)
    have hnn_prod : 0 ≤ ∏ k : Fin N, ∫ u in Set.Ioi 0, φ k α u :=
      Finset.prod_nonneg fun k _ ↦ setIntegral_nonneg measurableSet_Ioi fun u _ ↦ hφ_nn α hα k u
    rw [heq_norm, ← Real.norm_of_nonneg hnn_prod, ← norm_mul, hprod_eq α hα, norm_mul,
      Real.norm_of_nonneg hMGF_nn, Real.norm_eq_abs]
  have hT := master_tonelli_prod_integral c φ ha₁ hb₁ hMGF_nn hsm hφ_int hbound
  refine ⟨hT.2.1, ?_, hT.2.2.2⟩
  rw [hT.2.2.1, setIntegral_congr_fun measurableSet_Ioi hprod_eq, integral_const_mul,
    integral_Ioi_exp_sub_exp_div ha₁ hb₁]

/-- Rewrites a `(0, z x)` integral scaled by `prodExponentialDensity m z * expWeight t z` as a
`(0, ∞)` integral with coordinate `x` truncated via `phiGt`. -/
lemma integral_Ioo_mul_prod_eq_phiGt {N : ℕ} (m t : Fin N → ℝ) (x : Fin N) (c : ℝ → ℝ)
    {z : Fin N → ℝ} (_ : z ∈ posDomain N) :
    (∫ α in Set.Ioo 0 (z x), c α) * (prodExponentialDensity m z * expWeight t z) =
      ∫ α in Set.Ioi 0,
        c α * ∏ k : Fin N, if k = x then phiGt m t x α (z k) else phiBase m t k (z k) := by
  rw [prodExponentialDensity_mul_expWeight, ← integral_mul_const]
  have hind : (Set.Ioo 0 (z x)).indicator
      (fun α ↦ c α * ∏ k : Fin N, phiBase m t k (z k)) =
      (Set.Ioi (0 : ℝ)).indicator (fun α ↦
        c α * ∏ k : Fin N, if k = x then phiGt m t x α (z k) else phiBase m t k (z k)) := by
    ext α
    by_cases hα0 : 0 < α
    · rw [Set.indicator_of_mem (s := Set.Ioi (0 : ℝ)) hα0]
      by_cases hα : α < z x
      · rw [Set.indicator_of_mem (s := Set.Ioo (0 : ℝ) (z x)) ⟨hα0, hα⟩]
        congr 1
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        split_ifs with hkx
        · subst hkx; simp [hα]
        · rfl
      · rw [Set.indicator_of_notMem (s := Set.Ioo (0 : ℝ) (z x)) (fun hmem ↦ hα hmem.2)]
        have hzero : (if x = x then phiGt m t x α (z x) else phiBase m t x (z x)) = 0 := by
          simp [hα]
        rw [Finset.prod_eq_zero (Finset.mem_univ x) hzero, mul_zero]
    · rw [Set.indicator_of_notMem (s := Set.Ioi (0 : ℝ)) hα0,
        Set.indicator_of_notMem (s := Set.Ioo (0 : ℝ) (z x)) (fun hmem ↦ hα0 hmem.1)]
  rw [← integral_indicator measurableSet_Ioo, hind, integral_indicator measurableSet_Ioi]

/-- Rewrites a `(z x, ∞)` tail integral scaled by `prodExponentialDensity m z * expWeight t z` as
a `(0, ∞)` integral with coordinate `x` truncated via `phiLt`. -/
lemma integral_Ioi_mul_prod_eq_phiLt {N : ℕ} (m t : Fin N → ℝ) (x : Fin N) (c : ℝ → ℝ)
    {z : Fin N → ℝ} (hz : z ∈ posDomain N) :
    (∫ α in Set.Ioi (z x), c α) * (prodExponentialDensity m z * expWeight t z) =
      ∫ α in Set.Ioi 0,
        c α * ∏ k : Fin N, if k = x then phiLt m t x α (z k) else phiBase m t k (z k) := by
  have hzx : 0 < z x := mem_posDomain.mp hz x
  rw [prodExponentialDensity_mul_expWeight, ← integral_mul_const]
  have hind : (Set.Ioi (z x)).indicator
      (fun α ↦ c α * ∏ k : Fin N, phiBase m t k (z k)) =
      (Set.Ioi (0 : ℝ)).indicator (fun α ↦
        c α * ∏ k : Fin N, if k = x then phiLt m t x α (z k) else phiBase m t k (z k)) := by
    ext α
    by_cases hα0 : 0 < α
    · rw [Set.indicator_of_mem (s := Set.Ioi (0 : ℝ)) hα0]
      by_cases hα : z x < α
      · rw [Set.indicator_of_mem hα]
        congr 1
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        split_ifs with hkx
        · subst hkx; simp [hα]
        · rfl
      · rw [Set.indicator_of_notMem hα]
        have hzero : (if x = x then phiLt m t x α (z x) else phiBase m t x (z x)) = 0 := by
          simp [hα]
        rw [Finset.prod_eq_zero (Finset.mem_univ x) hzero, mul_zero]
    · rw [Set.indicator_of_notMem (s := Set.Ioi (0 : ℝ)) hα0,
        Set.indicator_of_notMem (fun hmem : z x < α ↦ hα0 (hzx.trans hmem))]
  rw [← integral_indicator measurableSet_Ioi, hind, integral_indicator measurableSet_Ioi]

/-- Rewrites a `(z x, z y)` indicator integral scaled by
`prodExponentialDensity m z * expWeight t z` as a `(0, ∞)` integral with coordinate `x`
truncated via `phiLt` and coordinate `y` via `phiGt`. -/
lemma integral_Ioo_pair_mul_prod_eq_phiLt_phiGt {N : ℕ} (m t : Fin N → ℝ) {x y : Fin N}
    (hxy : x ≠ y) (c : ℝ → ℝ) {z : Fin N → ℝ} (_ : z ∈ posDomain N) :
    (∫ α in Set.Ioi 0, (Set.Ioo (z x) (z y)).indicator c α) *
        (prodExponentialDensity m z * expWeight t z) =
      ∫ α in Set.Ioi 0,
        c α * ∏ k : Fin N,
          if k = x then phiLt m t x α (z k)
          else if k = y then phiGt m t y α (z k)
          else phiBase m t k (z k) := by
  rw [prodExponentialDensity_mul_expWeight, ← integral_mul_const]
  refine setIntegral_congr_fun measurableSet_Ioi fun α _ ↦ ?_
  by_cases hαxy : z x < α ∧ α < z y
  · rw [Set.indicator_of_mem (s := Set.Ioo (z x) (z y)) hαxy]
    congr 1
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    split_ifs with hkx hky
    · subst hkx; simp [hαxy.1]
    · subst hky; simp [hαxy.2]
    · rfl
  · rw [Set.indicator_of_notMem (s := Set.Ioo (z x) (z y)) hαxy, zero_mul]
    by_cases hαx : z x < α
    · have hnoty : ¬ α < z y := fun h2 ↦ hαxy ⟨hαx, h2⟩
      have hzero : (if y = x then phiLt m t x α (z y)
          else if y = y then phiGt m t y α (z y) else phiBase m t y (z y)) = 0 := by
        simp [hxy.symm, hnoty]
      rw [Finset.prod_eq_zero (Finset.mem_univ y) hzero, mul_zero]
    · have hzero : (if x = x then phiLt m t x α (z x)
          else if x = y then phiGt m t y α (z x) else phiBase m t x (z x)) = 0 := by
        simp [hαx]
      rw [Finset.prod_eq_zero (Finset.mem_univ x) hzero, mul_zero]

private lemma master_tonelli_frullani_single {N : ℕ} {m t : Fin N → ℝ} (hm : ∀ k, 0 < m k)
    (ht : ∀ k, t k ≤ 0) (c : ℝ → ℝ) (hc : Measurable c) (x : Fin N) (ψ : ℝ → ℝ → ℝ)
    (hψ_meas : Measurable (fun q : ℝ × ℝ ↦ ψ q.1 q.2))
    (hψ_int : ∀ α, 0 ≤ α → IntegrableOn (ψ α) (Set.Ioi 0) volume)
    (hψ_nn : ∀ α u, 0 ≤ ψ α u)
    {a₁ b₁ : ℝ} (ha₁ : 0 < a₁) (hb₁ : 0 < b₁)
    (hprod_eq : ∀ α, 0 < α →
      c α * (∏ k : Fin N, ∫ u in Set.Ioi 0, if k = x then ψ α u else phiBase m t k u) =
        prodExponentialMGF m t * ((Real.exp (-(a₁ * α)) - Real.exp (-(b₁ * α))) / α)) :
    IntegrableOn (fun z : Fin N → ℝ ↦ ∫ α in Set.Ioi 0,
        c α * ∏ k : Fin N, if k = x then ψ α (z k) else phiBase m t k (z k))
      (posDomain N) volume ∧
    (∫ z in posDomain N, ∫ α in Set.Ioi 0,
        c α * ∏ k : Fin N, if k = x then ψ α (z k) else phiBase m t k (z k)) =
      prodExponentialMGF m t * Real.log (b₁ / a₁) ∧
    (∫ z in posDomain N, ‖∫ α in Set.Ioi 0,
        c α * ∏ k : Fin N, if k = x then ψ α (z k) else phiBase m t k (z k)‖) ≤
      prodExponentialMGF m t * |Real.log (b₁ / a₁)| := by
  have ht_lt : ∀ k, t k < (m k)⁻¹ := fun k ↦ lt_of_le_of_lt (ht k) (inv_pos.mpr (hm k))
  let φ : Fin N → ℝ → ℝ → ℝ := fun k α u ↦ if k = x then ψ α u else phiBase m t k u
  refine master_tonelli_frullani hm ht c φ ha₁ hb₁
    (((hc.comp measurable_snd).mul
      (measurable_prod_replace_single m t x ψ hψ_meas)).stronglyMeasurable)
    (fun α hα k ↦ by
      dsimp only [φ]; split_ifs
      · exact hψ_int α (Set.mem_Ioi.mp hα).le
      · exact (phiBase_int_norm hm ht_lt k).1)
    (fun α _ k u ↦ by
      dsimp only [φ]; split_ifs
      · exact hψ_nn α u
      · exact phiBase_nonneg hm t k u)
    (fun α hα ↦ hprod_eq α (Set.mem_Ioi.mp hα))

/-- Specialized Tonelli–Frullani evaluation with coordinate `x` truncated via `phiGt`. -/
lemma master_tonelli_frullani_phiGt {N : ℕ} {m t : Fin N → ℝ} (hm : ∀ k, 0 < m k)
    (ht : ∀ k, t k ≤ 0) (c : ℝ → ℝ) (hc : Measurable c) (x : Fin N) {a₁ b₁ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁)
    (halg : ∀ α, 0 < α →
      c α * (Real.exp ((t x - (m x)⁻¹) * α) * prodExponentialMGF m t) =
        prodExponentialMGF m t * ((Real.exp (-(a₁ * α)) - Real.exp (-(b₁ * α))) / α)) :
    IntegrableOn (fun z : Fin N → ℝ ↦ ∫ α in Set.Ioi 0,
        c α * ∏ k : Fin N, if k = x then phiGt m t x α (z k) else phiBase m t k (z k))
      (posDomain N) volume ∧
    (∫ z in posDomain N, ∫ α in Set.Ioi 0,
        c α * ∏ k : Fin N, if k = x then phiGt m t x α (z k) else phiBase m t k (z k)) =
      prodExponentialMGF m t * Real.log (b₁ / a₁) ∧
    (∫ z in posDomain N, ‖∫ α in Set.Ioi 0,
        c α * ∏ k : Fin N, if k = x then phiGt m t x α (z k) else phiBase m t k (z k)‖) ≤
      prodExponentialMGF m t * |Real.log (b₁ / a₁)| := by
  have ht_lt : ∀ k, t k < (m k)⁻¹ := fun k ↦ lt_of_le_of_lt (ht k) (inv_pos.mpr (hm k))
  refine master_tonelli_frullani_single hm ht c hc x (phiGt m t x)
    (measurable_phiGt_uncurry m t x) (fun α hα ↦ (phiGt_int_norm hm ht_lt x hα).1)
    (phiGt_nonneg hm t x) ha₁ hb₁ fun α hα0 ↦ ?_
  rw [prod_phiGt_integral hm ht_lt x hα0.le]
  exact halg α hα0

/-- Specialized Tonelli–Frullani evaluation with coordinate `x` truncated via `phiLt`. -/
lemma master_tonelli_frullani_phiLt {N : ℕ} {m t : Fin N → ℝ} (hm : ∀ k, 0 < m k)
    (ht : ∀ k, t k ≤ 0) (c : ℝ → ℝ) (hc : Measurable c) (x : Fin N) {a₁ b₁ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁)
    (halg : ∀ α, 0 < α →
      c α * ((1 - Real.exp ((t x - (m x)⁻¹) * α)) * prodExponentialMGF m t) =
        prodExponentialMGF m t * ((Real.exp (-(a₁ * α)) - Real.exp (-(b₁ * α))) / α)) :
    IntegrableOn (fun z : Fin N → ℝ ↦ ∫ α in Set.Ioi 0,
        c α * ∏ k : Fin N, if k = x then phiLt m t x α (z k) else phiBase m t k (z k))
      (posDomain N) volume ∧
    (∫ z in posDomain N, ∫ α in Set.Ioi 0,
        c α * ∏ k : Fin N, if k = x then phiLt m t x α (z k) else phiBase m t k (z k)) =
      prodExponentialMGF m t * Real.log (b₁ / a₁) ∧
    (∫ z in posDomain N, ‖∫ α in Set.Ioi 0,
        c α * ∏ k : Fin N, if k = x then phiLt m t x α (z k) else phiBase m t k (z k)‖) ≤
      prodExponentialMGF m t * |Real.log (b₁ / a₁)| := by
  have ht_lt : ∀ k, t k < (m k)⁻¹ := fun k ↦ lt_of_le_of_lt (ht k) (inv_pos.mpr (hm k))
  refine master_tonelli_frullani_single hm ht c hc x (phiLt m t x)
    (measurable_phiLt_uncurry m t x) (fun α hα ↦ (phiLt_int_norm hm ht_lt x hα).1)
    (phiLt_nonneg hm t x) ha₁ hb₁ fun α hα0 ↦ ?_
  rw [prod_phiLt_integral hm ht_lt x hα0.le]
  exact halg α hα0

/-- Specialized Tonelli–Frullani evaluation with `x` truncated via `phiLt` and `y` via `phiGt`. -/
lemma master_tonelli_frullani_phiLt_phiGt {N : ℕ} {m t : Fin N → ℝ} (hm : ∀ k, 0 < m k)
    (ht : ∀ k, t k ≤ 0) (c : ℝ → ℝ) (hc : Measurable c) {x y : Fin N} (hxy : x ≠ y)
    {a₁ b₁ : ℝ} (ha₁ : 0 < a₁) (hb₁ : 0 < b₁)
    (halg : ∀ α, 0 < α →
      c α * ((1 - Real.exp ((t x - (m x)⁻¹) * α)) * Real.exp ((t y - (m y)⁻¹) * α) *
          prodExponentialMGF m t) =
        prodExponentialMGF m t * ((Real.exp (-(a₁ * α)) - Real.exp (-(b₁ * α))) / α)) :
    IntegrableOn (fun z : Fin N → ℝ ↦ ∫ α in Set.Ioi 0,
        c α * ∏ k : Fin N,
          if k = x then phiLt m t x α (z k)
          else if k = y then phiGt m t y α (z k)
          else phiBase m t k (z k))
      (posDomain N) volume ∧
    (∫ z in posDomain N, ∫ α in Set.Ioi 0,
        c α * ∏ k : Fin N,
          if k = x then phiLt m t x α (z k)
          else if k = y then phiGt m t y α (z k)
          else phiBase m t k (z k)) =
      prodExponentialMGF m t * Real.log (b₁ / a₁) ∧
    (∫ z in posDomain N, ‖∫ α in Set.Ioi 0,
        c α * ∏ k : Fin N,
          if k = x then phiLt m t x α (z k)
          else if k = y then phiGt m t y α (z k)
          else phiBase m t k (z k)‖) ≤
      prodExponentialMGF m t * |Real.log (b₁ / a₁)| := by
  have ht_lt : ∀ k, t k < (m k)⁻¹ := fun k ↦ lt_of_le_of_lt (ht k) (inv_pos.mpr (hm k))
  let φ : Fin N → ℝ → ℝ → ℝ := fun k α u ↦
    if k = x then phiLt m t x α u else if k = y then phiGt m t y α u else phiBase m t k u
  refine master_tonelli_frullani hm ht c φ ha₁ hb₁
    (((hc.comp measurable_snd).mul
      (measurable_prod_replace_pair m t hxy (phiLt m t x) (phiGt m t y)
        (measurable_phiLt_uncurry m t x) (measurable_phiGt_uncurry m t y))).stronglyMeasurable)
    (fun α hα k ↦ by
      dsimp only [φ]; split_ifs
      · exact (phiLt_int_norm hm ht_lt x (Set.mem_Ioi.mp hα).le).1
      · exact (phiGt_int_norm hm ht_lt y (Set.mem_Ioi.mp hα).le).1
      · exact (phiBase_int_norm hm ht_lt k).1)
    (fun α _ k u ↦ by
      dsimp only [φ]; split_ifs
      · exact phiLt_nonneg hm t x α u
      · exact phiGt_nonneg hm t y α u
      · exact phiBase_nonneg hm t k u)
    (fun α hα ↦ ?_)
  have hα0 : 0 < α := Set.mem_Ioi.mp hα
  rw [prod_phiLt_phiGt_integral hm ht_lt hxy hα0.le]
  exact halg α hα0

/-- Laplace transform of the boundary reservoir gain `bdryGainIn - bdryGainOut` for a product
exponential density, together with a uniform `L¹((0, ∞)^N)` norm bound. -/
lemma laplace_bdryGain_sub {N : ℕ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {m : Fin N → ℝ} (hm : ∀ k, a ≤ m k ∧ m k ≤ b) {T : ℝ} (hTa : a ≤ T) (hTb : T ≤ b)
    {t : Fin N → ℝ} (ht : ∀ k, t k ≤ 0) (x : Fin N) :
    IntegrableOn (fun z ↦ (∏ k : Fin N, Real.exp (t k * z k)) *
        (bdryGainIn T x (prodExponentialDensity m) z -
          bdryGainOut T x (prodExponentialDensity m) z))
      (posDomain N) volume ∧
    (∫ z in posDomain N, (∏ k : Fin N, Real.exp (t k * z k)) *
        (bdryGainIn T x (prodExponentialDensity m) z -
          bdryGainOut T x (prodExponentialDensity m) z)) =
      prodExponentialMGF m t * Real.log (exponentialMGF T (t x)) ∧
    (∫ z in posDomain N, ‖(∏ k : Fin N, Real.exp (t k * z k)) *
        (bdryGainIn T x (prodExponentialDensity m) z -
          bdryGainOut T x (prodExponentialDensity m) z)‖) ≤
      2 * Real.log ((2 * a⁻¹ - t x) / b⁻¹) := by
  simp_rw [← expWeight_apply]
  have hT : 0 < T := ha.trans_le hTa
  have hm_pos : ∀ k, 0 < m k := fun k ↦ ha.trans_le (hm k).1
  have hMGF_le : prodExponentialMGF m t ≤ 1 := prodExponentialMGF_le_one hm_pos ht
  let c₁ : ℝ → ℝ := fun α ↦ α⁻¹ * Real.exp (-α / T) * (Real.exp (α / m x) - 1)
  let c₂ : ℝ → ℝ := fun α ↦ α⁻¹ * Real.exp (-α / T)
  let a₁ : ℝ := T⁻¹ - t x
  let a₂ : ℝ := T⁻¹
  let b₁ : ℝ := T⁻¹ + (m x)⁻¹ - t x
  have ha₁ : 0 < a₁ := by linarith [inv_pos.mpr hT, ht x]
  have ha₂ : 0 < a₂ := inv_pos.mpr hT
  have hb₁ : 0 < b₁ := by linarith [inv_pos.mpr (hm_pos x)]
  have hc₁ : Measurable c₁ :=
    (measurable_id.inv.mul (Real.continuous_exp.measurable.comp
      (measurable_id.neg.div_const T))).mul
      ((Real.continuous_exp.measurable.comp (measurable_id.div_const (m x))).sub measurable_const)
  have hc₂ : Measurable c₂ :=
    measurable_id.inv.mul (Real.continuous_exp.measurable.comp (measurable_id.neg.div_const T))
  have hT₁ := master_tonelli_frullani_phiGt hm_pos ht c₁ hc₁ x ha₁ hb₁ fun α _ ↦ by
    dsimp only [c₁, a₁, b₁]
    have h1 : Real.exp (-α / T) * Real.exp (α / m x) * Real.exp ((t x - (m x)⁻¹) * α) =
        Real.exp (-((T⁻¹ - t x) * α)) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (-α / T) * Real.exp ((t x - (m x)⁻¹) * α) =
        Real.exp (-((T⁻¹ + (m x)⁻¹ - t x) * α)) := by rw [← Real.exp_add]; congr 1; ring
    rw [← h1, ← h2, div_eq_mul_inv]; ring
  have hT₂ := master_tonelli_frullani_phiLt hm_pos ht c₂ hc₂ x ha₂ hb₁ fun α _ ↦ by
    dsimp only [c₂, a₂, b₁]
    have h1 : Real.exp (-α / T) = Real.exp (-(T⁻¹ * α)) := by congr 1; ring
    have h2 : Real.exp (-α / T) * Real.exp ((t x - (m x)⁻¹) * α) =
        Real.exp (-((T⁻¹ + (m x)⁻¹ - t x) * α)) := by rw [← Real.exp_add]; congr 1; ring
    rw [← h2, ← h1, div_eq_mul_inv]; ring
  have hcongr₁ : Set.EqOn (fun z ↦ expWeight t z * bdryGainIn T x (prodExponentialDensity m) z)
      (fun z ↦ ∫ α in Set.Ioi 0,
        c₁ α * ∏ k : Fin N, if k = x then phiGt m t x α (z k) else phiBase m t k (z k))
      (posDomain N) := fun z hz ↦ by
    dsimp only
    rw [bdryGainIn_prodExponentialDensity T m x hz,
      show expWeight t z * (prodExponentialDensity m z * ∫ α in Set.Ioo 0 (z x), c₁ α) =
        (∫ α in Set.Ioo 0 (z x), c₁ α) * (prodExponentialDensity m z * expWeight t z) by ring]
    exact integral_Ioo_mul_prod_eq_phiGt m t x c₁ hz
  have hcongr₂ : Set.EqOn (fun z ↦ expWeight t z * bdryGainOut T x (prodExponentialDensity m) z)
      (fun z ↦ ∫ α in Set.Ioi 0,
        c₂ α * ∏ k : Fin N, if k = x then phiLt m t x α (z k) else phiBase m t k (z k))
      (posDomain N) := fun z hz ↦ by
    dsimp only
    rw [bdryGainOut_def,
      show expWeight t z * (prodExponentialDensity m z * ∫ α in Set.Ioi (z x), c₂ α) =
        (∫ α in Set.Ioi (z x), c₂ α) * (prodExponentialDensity m z * expWeight t z) by ring]
    exact integral_Ioi_mul_prod_eq_phiLt m t x c₂ hz
  have hint₁ : IntegrableOn
      (fun z ↦ expWeight t z * bdryGainIn T x (prodExponentialDensity m) z)
      (posDomain N) volume := hT₁.1.congr_fun hcongr₁.symm (measurableSet_posDomain N)
  have hint₂ : IntegrableOn
      (fun z ↦ expWeight t z * bdryGainOut T x (prodExponentialDensity m) z)
      (posDomain N) volume := hT₂.1.congr_fun hcongr₂.symm (measurableSet_posDomain N)
  have hsub_eq : (fun z ↦ expWeight t z * (bdryGainIn T x (prodExponentialDensity m) z -
      bdryGainOut T x (prodExponentialDensity m) z)) =
      fun z ↦ expWeight t z * bdryGainIn T x (prodExponentialDensity m) z -
        expWeight t z * bdryGainOut T x (prodExponentialDensity m) z := by ext z; ring
  refine ⟨by rw [hsub_eq]; exact hint₁.sub hint₂, ?_, ?_⟩
  · rw [hsub_eq, integral_sub hint₁ hint₂,
      setIntegral_congr_fun (measurableSet_posDomain N) hcongr₁,
      setIntegral_congr_fun (measurableSet_posDomain N) hcongr₂,
      hT₁.2.1, hT₂.2.1, ← mul_sub, log_div_sub_log_div ha₁ ha₂ hb₁,
      log_exponentialMGF_eq_log_div hT (ht x)]
  · have hb_inv : 0 < b⁻¹ := inv_pos.mpr (ha.trans_le hab)
    have hT_lo : b⁻¹ ≤ T⁻¹ := inv_anti₀ hT hTb
    have hT_hi : T⁻¹ ≤ a⁻¹ := inv_anti₀ ha hTa
    have hm_hi : (m x)⁻¹ ≤ a⁻¹ := inv_anti₀ ha (hm x).1
    have hlog₁ : |Real.log (b₁ / a₁)| ≤ Real.log ((2 * a⁻¹ - t x) / b⁻¹) :=
      abs_log_div_le_of_bounds hb_inv (by dsimp [a₁]; linarith [ht x])
        (by dsimp [a₁]; linarith) (by dsimp [b₁]; linarith [inv_pos.mpr (hm_pos x), ht x])
        (by dsimp [b₁]; linarith)
    have hlog₂ : |Real.log (b₁ / a₂)| ≤ Real.log ((2 * a⁻¹ - t x) / b⁻¹) :=
      abs_log_div_le_of_bounds hb_inv hT_lo (by dsimp [a₂]; linarith [ht x])
        (by dsimp [b₁]; linarith [inv_pos.mpr (hm_pos x), ht x]) (by dsimp [b₁]; linarith)
    have hn₁ : (∫ z in posDomain N,
        ‖expWeight t z * bdryGainIn T x (prodExponentialDensity m) z‖) ≤
        Real.log ((2 * a⁻¹ - t x) / b⁻¹) := by
      rw [setIntegral_congr_fun (measurableSet_posDomain N) fun z hz ↦ congr_arg norm (hcongr₁ hz)]
      exact hT₁.2.2.trans ((mul_le_of_le_one_left (abs_nonneg _) hMGF_le).trans hlog₁)
    have hn₂ : (∫ z in posDomain N,
        ‖expWeight t z * bdryGainOut T x (prodExponentialDensity m) z‖) ≤
        Real.log ((2 * a⁻¹ - t x) / b⁻¹) := by
      rw [setIntegral_congr_fun (measurableSet_posDomain N) fun z hz ↦ congr_arg norm (hcongr₂ hz)]
      exact hT₂.2.2.trans ((mul_le_of_le_one_left (abs_nonneg _) hMGF_le).trans hlog₂)
    calc
      ∫ z in posDomain N, ‖expWeight t z *
          (bdryGainIn T x (prodExponentialDensity m) z -
            bdryGainOut T x (prodExponentialDensity m) z)‖
          ≤ ∫ z in posDomain N, (‖expWeight t z * bdryGainIn T x (prodExponentialDensity m) z‖ +
              ‖expWeight t z * bdryGainOut T x (prodExponentialDensity m) z‖) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun z ↦ norm_nonneg _)
          (hint₁.norm.add hint₂.norm) (ae_of_all _ fun z ↦ ?_)
        dsimp only; rw [congr_fun hsub_eq z]; exact norm_sub_le _ _
      _ = (∫ z in posDomain N, ‖expWeight t z * bdryGainIn T x (prodExponentialDensity m) z‖) +
          (∫ z in posDomain N, ‖expWeight t z * bdryGainOut T x (prodExponentialDensity m) z‖) :=
        integral_add hint₁.norm hint₂.norm
      _ ≤ 2 * Real.log ((2 * a⁻¹ - t x) / b⁻¹) := by linarith

/-- Laplace transform of the boundary sink contribution `bdryLossIn + bdryLossOut` for a product
exponential density, together with a uniform `L¹((0, ∞)^N)` norm bound. -/
lemma laplace_bdryLoss_add {N : ℕ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {m : Fin N → ℝ} (hm : ∀ k, a ≤ m k ∧ m k ≤ b)
    {t : Fin N → ℝ} (ht : ∀ k, t k ≤ 0) (x : Fin N) :
    IntegrableOn (fun z ↦ (∏ k : Fin N, Real.exp (t k * z k)) *
        (bdryLossIn x (prodExponentialDensity m) z +
          bdryLossOut x (prodExponentialDensity m) z))
      (posDomain N) volume ∧
    (∫ z in posDomain N, (∏ k : Fin N, Real.exp (t k * z k)) *
        (bdryLossIn x (prodExponentialDensity m) z +
          bdryLossOut x (prodExponentialDensity m) z)) =
      -(prodExponentialMGF m t * Real.log (exponentialMGF (m x) (t x))) ∧
    (∫ z in posDomain N, ‖(∏ k : Fin N, Real.exp (t k * z k)) *
        (bdryLossIn x (prodExponentialDensity m) z +
          bdryLossOut x (prodExponentialDensity m) z)‖) ≤
      2 * Real.log ((2 * a⁻¹ - t x) / b⁻¹) := by
  simp_rw [← expWeight_apply]
  have hm_pos : ∀ k, 0 < m k := fun k ↦ ha.trans_le (hm k).1
  have hMGF_le : prodExponentialMGF m t ≤ 1 := prodExponentialMGF_le_one hm_pos ht
  let c₁ : ℝ → ℝ := fun α ↦ α⁻¹ * (1 - Real.exp (-α / m x))
  let c₂ : ℝ → ℝ := fun α ↦ α⁻¹ * Real.exp (-α / m x)
  let a₁ : ℝ := (m x)⁻¹ - t x
  let a₂ : ℝ := (m x)⁻¹
  let b₁ : ℝ := 2 * (m x)⁻¹ - t x
  have ha₁ : 0 < a₁ := by linarith [inv_pos.mpr (hm_pos x), ht x]
  have ha₂ : 0 < a₂ := inv_pos.mpr (hm_pos x)
  have hb₁ : 0 < b₁ := by linarith [inv_pos.mpr (hm_pos x)]
  have hc₁ : Measurable c₁ :=
    measurable_id.inv.mul (measurable_const.sub
      (Real.continuous_exp.measurable.comp (measurable_id.neg.div_const (m x))))
  have hc₂ : Measurable c₂ :=
    measurable_id.inv.mul
      (Real.continuous_exp.measurable.comp (measurable_id.neg.div_const (m x)))
  have hT₁ := master_tonelli_frullani_phiGt hm_pos ht c₁ hc₁ x ha₁ hb₁ fun α _ ↦ by
    dsimp only [c₁, a₁, b₁]
    have h1 : Real.exp ((t x - (m x)⁻¹) * α) = Real.exp (-(((m x)⁻¹ - t x) * α)) := by
      congr 1; ring
    have h2 : Real.exp (-α / m x) * Real.exp ((t x - (m x)⁻¹) * α) =
        Real.exp (-((2 * (m x)⁻¹ - t x) * α)) := by rw [← Real.exp_add]; congr 1; ring
    rw [← h2, ← h1, div_eq_mul_inv]; ring
  have hT₂ := master_tonelli_frullani_phiLt hm_pos ht c₂ hc₂ x ha₂ hb₁ fun α _ ↦ by
    dsimp only [c₂, a₂, b₁]
    have h1 : Real.exp (-α / m x) = Real.exp (-((m x)⁻¹ * α)) := by congr 1; ring
    have h2 : Real.exp (-α / m x) * Real.exp ((t x - (m x)⁻¹) * α) =
        Real.exp (-((2 * (m x)⁻¹ - t x) * α)) := by rw [← Real.exp_add]; congr 1; ring
    rw [← h2, ← h1, div_eq_mul_inv]; ring
  have hcongr₁ : Set.EqOn
      (fun z ↦ -(expWeight t z * bdryLossIn x (prodExponentialDensity m) z))
      (fun z ↦ ∫ α in Set.Ioi 0,
        c₁ α * ∏ k : Fin N, if k = x then phiGt m t x α (z k) else phiBase m t k (z k))
      (posDomain N) := fun z hz ↦ by
    dsimp only
    have hneg_int : (∫ α in Set.Ioo 0 (z x), c₁ α) =
        -(∫ α in Set.Ioo 0 (z x), α⁻¹ * (Real.exp (-α / m x) - 1)) := by
      rw [← integral_neg]; congr 1; ext α; dsimp only [c₁]; ring
    rw [bdryLossIn_prodExponentialDensity m x hz,
      show -(expWeight t z * (prodExponentialDensity m z *
        ∫ α in Set.Ioo 0 (z x), α⁻¹ * (Real.exp (-α / m x) - 1))) =
        (∫ α in Set.Ioo 0 (z x), c₁ α) * (prodExponentialDensity m z * expWeight t z) by
        rw [hneg_int]; ring]
    exact integral_Ioo_mul_prod_eq_phiGt m t x c₁ hz
  have hcongr₂ : Set.EqOn (fun z ↦ expWeight t z * bdryLossOut x (prodExponentialDensity m) z)
      (fun z ↦ ∫ α in Set.Ioi 0,
        c₂ α * ∏ k : Fin N, if k = x then phiLt m t x α (z k) else phiBase m t k (z k))
      (posDomain N) := fun z hz ↦ by
    dsimp only
    rw [bdryLossOut_prodExponentialDensity m x hz,
      show expWeight t z * (prodExponentialDensity m z * ∫ α in Set.Ioi (z x), c₂ α) =
        (∫ α in Set.Ioi (z x), c₂ α) * (prodExponentialDensity m z * expWeight t z) by ring]
    exact integral_Ioi_mul_prod_eq_phiLt m t x c₂ hz
  have hint₁ : IntegrableOn
      (fun z ↦ expWeight t z * bdryLossIn x (prodExponentialDensity m) z)
      (posDomain N) volume := by
    simpa using (hT₁.1.congr_fun hcongr₁.symm (measurableSet_posDomain N)).neg
  have hint₂ : IntegrableOn
      (fun z ↦ expWeight t z * bdryLossOut x (prodExponentialDensity m) z)
      (posDomain N) volume := hT₂.1.congr_fun hcongr₂.symm (measurableSet_posDomain N)
  have hadd_eq : (fun z ↦ expWeight t z * (bdryLossIn x (prodExponentialDensity m) z +
      bdryLossOut x (prodExponentialDensity m) z)) =
      fun z ↦ expWeight t z * bdryLossIn x (prodExponentialDensity m) z +
        expWeight t z * bdryLossOut x (prodExponentialDensity m) z := by ext z; ring
  have hint₁_eq : (∫ z in posDomain N, expWeight t z * bdryLossIn x (prodExponentialDensity m) z) =
      -(prodExponentialMGF m t * Real.log (b₁ / a₁)) := by
    have h1 : (∫ z in posDomain N, -(expWeight t z * bdryLossIn x (prodExponentialDensity m) z)) =
        ∫ z in posDomain N, ∫ α in Set.Ioi 0,
          c₁ α * ∏ k : Fin N, if k = x then phiGt m t x α (z k) else phiBase m t k (z k) :=
      setIntegral_congr_fun (measurableSet_posDomain N) hcongr₁
    rw [integral_neg] at h1; linarith [hT₁.2.1]
  refine ⟨by rw [hadd_eq]; exact hint₁.add hint₂, ?_, ?_⟩
  · rw [hadd_eq, integral_add hint₁ hint₂, hint₁_eq,
      setIntegral_congr_fun (measurableSet_posDomain N) hcongr₂, hT₂.2.1,
      show -(prodExponentialMGF m t * Real.log (b₁ / a₁)) +
        prodExponentialMGF m t * Real.log (b₁ / a₂) =
        -(prodExponentialMGF m t * (Real.log (b₁ / a₁) - Real.log (b₁ / a₂))) by ring,
      log_div_sub_log_div ha₁ ha₂ hb₁, log_exponentialMGF_eq_log_div (hm_pos x) (ht x)]
  · have hb_inv : 0 < b⁻¹ := inv_pos.mpr (ha.trans_le hab)
    have hm_lo : b⁻¹ ≤ (m x)⁻¹ := inv_anti₀ (hm_pos x) (hm x).2
    have hm_hi : (m x)⁻¹ ≤ a⁻¹ := inv_anti₀ ha (hm x).1
    have hlog₁ : |Real.log (b₁ / a₁)| ≤ Real.log ((2 * a⁻¹ - t x) / b⁻¹) :=
      abs_log_div_le_of_bounds hb_inv (by dsimp [a₁]; linarith [ht x])
        (by dsimp [a₁]; linarith) (by dsimp [b₁]; linarith [ht x]) (by dsimp [b₁]; linarith)
    have hlog₂ : |Real.log (b₁ / a₂)| ≤ Real.log ((2 * a⁻¹ - t x) / b⁻¹) :=
      abs_log_div_le_of_bounds hb_inv hm_lo (by dsimp [a₂]; linarith [ht x])
        (by dsimp [b₁]; linarith [ht x]) (by dsimp [b₁]; linarith)
    have hn₁ : (∫ z in posDomain N,
        ‖expWeight t z * bdryLossIn x (prodExponentialDensity m) z‖) ≤
        Real.log ((2 * a⁻¹ - t x) / b⁻¹) := by
      have hnorm_eq : Set.EqOn
          (fun z ↦ ‖expWeight t z * bdryLossIn x (prodExponentialDensity m) z‖)
          (fun z ↦ ‖∫ α in Set.Ioi 0, c₁ α * ∏ k : Fin N,
            if k = x then phiGt m t x α (z k) else phiBase m t k (z k)‖)
          (posDomain N) := fun z hz ↦ by
        dsimp only; rw [← norm_neg]; exact congr_arg norm (hcongr₁ hz)
      rw [setIntegral_congr_fun (measurableSet_posDomain N) hnorm_eq]
      exact hT₁.2.2.trans ((mul_le_of_le_one_left (abs_nonneg _) hMGF_le).trans hlog₁)
    have hn₂ : (∫ z in posDomain N,
        ‖expWeight t z * bdryLossOut x (prodExponentialDensity m) z‖) ≤
        Real.log ((2 * a⁻¹ - t x) / b⁻¹) := by
      rw [setIntegral_congr_fun (measurableSet_posDomain N) fun z hz ↦ congr_arg norm (hcongr₂ hz)]
      exact hT₂.2.2.trans ((mul_le_of_le_one_left (abs_nonneg _) hMGF_le).trans hlog₂)
    calc
      ∫ z in posDomain N, ‖expWeight t z *
          (bdryLossIn x (prodExponentialDensity m) z +
            bdryLossOut x (prodExponentialDensity m) z)‖
          ≤ ∫ z in posDomain N, (‖expWeight t z * bdryLossIn x (prodExponentialDensity m) z‖ +
              ‖expWeight t z * bdryLossOut x (prodExponentialDensity m) z‖) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun z ↦ norm_nonneg _)
          (hint₁.norm.add hint₂.norm) (ae_of_all _ fun z ↦ ?_)
        dsimp only; rw [congr_fun hadd_eq z]; exact norm_add_le _ _
      _ = (∫ z in posDomain N, ‖expWeight t z * bdryLossIn x (prodExponentialDensity m) z‖) +
          (∫ z in posDomain N, ‖expWeight t z * bdryLossOut x (prodExponentialDensity m) z‖) :=
        integral_add hint₁.norm hint₂.norm
      _ ≤ 2 * Real.log ((2 * a⁻¹ - t x) / b⁻¹) := by linarith

end Papers.arxiv_2307_02793
