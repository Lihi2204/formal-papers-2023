module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James W. Webber, "Generalized Abel
   equations and applications to translation invariant Radon transforms", arXiv:2306.08180 (v1),
   https://arxiv.org/abs/2306.08180v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_08180.AbelSmoothing

import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Weakly Singular Volterra Inversion and Tricomi Second-Kind Reduction

This module completes the formalization of Theorem 3.1 of `arXiv:2306.08180v1`. For $j \in \{0,
1\}$,
$a \le b$, $\beta \in [0, 1)$, and a kernel $K$ having a continuous first-variable partial
derivative on $T_j$ (`HasContinuousFstDerivOnVolterra`) that is nonzero on the diagonal
$p = \omega \in [a, b]$:

1. For $\beta = 0$, the fundamental theorem of calculus and Fubini's theorem express
   `weaklySingularVolterra j a b 0 K f` as the slicewise antiderivative over $B_j(p)$ of
   $r \mapsto K(r, r) f(r) + (-1)^j \int_{B_j(r)} K_p(r, \omega) f(\omega)\,\mathrm{d}\omega$
   (`weaklySingularVolterra_zero_eq_antideriv`), reducing the first-kind equation to a Tricomi
   second-kind Volterra equation (`weaklySingularVolterra_tricomi_reduction_zero`).
2. For $\beta \in (0, 1)$, combining the Abel smoothing identity
   `abelTransform_weaklySingularVolterra_eq` with the $\beta = 0$ reduction for the smoothed
   kernel $L_\beta = \mathrm{abelTransformKernel}\,\beta\,K$ reduces the equation to Tricomi's
   second-kind equation with normalized kernel $N_\beta$
   (`weaklySingularVolterra_tricomi_reduction_pos`).
3. Consequently, `weaklySingularVolterra j a b β K` is injective on $L^2([a, b])$
   (`weaklySingularVolterra_injective_ae`), the Abel transform is injective on $L^2([a, b])$
   for $\beta \in (0, 1]$ (`abelTransform_injective_ae`), and every admissible antiderivative
   right-hand side has a unique $L^2([a, b])$ solution given explicitly by Tricomi's alternating
   Neumann series (`weaklySingularVolterra_eq_neumann_tsum`,
   `weaklySingularVolterra_existsUnique_of_antideriv`).

We also establish slicewise integral continuity (`continuousOn_setIntegral_volterraSlice`) and
uniqueness of Lebesgue indefinite slice integrals
(`ae_eq_zero_of_forall_setIntegral_volterraSlice_eq_zero`,
`ae_eq_zero_of_ae_setIntegral_volterraSlice_eq_zero`) for reuse on generalized Abel equations.

## Main declarations

* `Papers.arxiv_2306_08180.continuousOn_setIntegral_volterraSlice`,
  `Papers.arxiv_2306_08180.eqOn_Icc_of_continuousOn_of_ae_eq`,
  `Papers.arxiv_2306_08180.ae_eq_zero_of_forall_setIntegral_volterraSlice_eq_zero`,
  `Papers.arxiv_2306_08180.ae_eq_zero_of_ae_setIntegral_volterraSlice_eq_zero`.
* `Papers.arxiv_2306_08180.memLp_volterraAntiderivIntegrand`,
  `Papers.arxiv_2306_08180.weaklySingularVolterra_zero_eq_antideriv_of_hasDerivWithinAt`,
  `Papers.arxiv_2306_08180.weaklySingularVolterra_zero_eq_antideriv`.
* `Papers.arxiv_2306_08180.normalizedVolterraKernel`,
  `Papers.arxiv_2306_08180.continuousOn_normalizedVolterraKernel_zero`,
  `Papers.arxiv_2306_08180.continuousOn_normalizedVolterraKernel`.
* `Papers.arxiv_2306_08180.weaklySingularVolterra_tricomi_reduction_zero`,
  `Papers.arxiv_2306_08180.weaklySingularVolterra_tricomi_reduction_pos`,
  `Papers.arxiv_2306_08180.weaklySingularVolterra_injective_ae`,
  `Papers.arxiv_2306_08180.weaklySingularVolterra_eq_neumann_tsum`,
  `Papers.arxiv_2306_08180.abelTransform_injective_ae`,
  `Papers.arxiv_2306_08180.weaklySingularVolterra_neumann_tsum_solves`,
  `Papers.arxiv_2306_08180.weaklySingularVolterra_existsUnique_of_antideriv`,
  `Papers.arxiv_2306_08180.weaklySingularVolterra_not_surjective_L2`.

## Source correspondence

* `paper_5.tex` (`arXiv:2306.08180v1`):
  - `\label{weak_volt_thm}`, `\label{weak_volt_1}` (Theorem 3.1):
    `weaklySingularVolterra_zero_eq_antideriv`, `normalizedVolterraKernel`,
    `weaklySingularVolterra_tricomi_reduction_zero`,
    `weaklySingularVolterra_tricomi_reduction_pos`,
    `weaklySingularVolterra_injective_ae`, `weaklySingularVolterra_eq_neumann_tsum`,
    `abelTransform_injective_ae`, `weaklySingularVolterra_existsUnique_of_antideriv`,
    `weaklySingularVolterra_not_surjective_L2`.

## Formalization Notes

* Theorem 3.1 (`\label{weak_volt_thm}`, `paper_5.tex` L358) states unique solvability in
  `L^2([a, b])` without restricting the right-hand side `g` to the antiderivative range of the
  first-kind operator. Uniqueness (`weaklySingularVolterra_injective_ae`) holds unconditionally on
  `L^2([a, b])`, whereas unconstrained `L^2` surjectivity fails
  (`weaklySingularVolterra_not_surjective_L2` at `j = 0`, `[a, b] = [0, 1]`, `β = 0`, `K ≡ 1`,
  `g ≡ 1`). Sharp existence and uniqueness holds under the explicit antiderivative range hypotheses
  in `weaklySingularVolterra_existsUnique_of_antideriv`. See `README.md#formalization-notes`.
-/

public section
noncomputable section

namespace Papers.arxiv_2306_08180

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

/-! ### 1. Continuity and a.e. vanishing of slice integrals -/

/-- The slicewise integral `p ↦ ∫ r in volterraSlice j a b p, φ r` is continuous on `Icc a b` for
every function `φ` integrable on `Icc a b`. -/
theorem continuousOn_setIntegral_volterraSlice {j : ℕ} (hj : j = 0 ∨ j = 1) {a b : ℝ}
    {φ : ℝ → ℝ} (hφ : IntegrableOn φ (Icc a b) volume) :
    ContinuousOn (fun p ↦ ∫ r in volterraSlice j a b p, φ r) (Icc a b) := by
  by_cases hab : a ≤ b
  · rcases hj with rfl | rfl
    · have hcont : ContinuousOn (fun p ↦ ∫ r in Icc a p, φ r) (Icc a b) :=
        intervalIntegral.continuousOn_primitive_Icc hφ
      exact hcont.congr fun p _ ↦ by rw [volterraSlice_zero]
    · have huIcc : IntegrableOn φ (uIcc a b) volume := by rwa [uIcc_of_le hab]
      have hcont : ContinuousOn (fun p ↦ ∫ r in p..b, φ r) (uIcc a b) :=
        intervalIntegral.continuousOn_primitive_interval_left huIcc
      rw [uIcc_of_le hab] at hcont
      refine hcont.congr fun p hp ↦ ?_
      rw [volterraSlice_one, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hp.2]
  · rw [Icc_eq_empty hab]
    exact continuousOn_empty _

/-- Two functions continuous on `Icc a b` (`a < b`) that agree almost everywhere on `Icc a b`
agree pointwise everywhere on `Icc a b`. -/
theorem eqOn_Icc_of_continuousOn_of_ae_eq {a b : ℝ} (hab : a < b) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hae : f =ᵐ[volume.restrict (Icc a b)] g) :
    EqOn f g (Icc a b) :=
  Measure.eqOn_of_ae_eq hae hf hg (by rw [closure_interior_Icc hab.ne])

/-- **Uniqueness of Lebesgue indefinite slice integrals**: if `φ` is integrable on `Icc a b` and
`∫ r in volterraSlice j a b p, φ r = 0` for every `p ∈ Icc a b` (`j = 0` or `j = 1`), then `φ = 0`
almost everywhere on `Icc a b`. -/
theorem ae_eq_zero_of_forall_setIntegral_volterraSlice_eq_zero {j : ℕ} (hj : j = 0 ∨ j = 1)
    {a b : ℝ} {φ : ℝ → ℝ} (hφ : IntegrableOn φ (Icc a b) volume)
    (hzero : ∀ p ∈ Icc a b, ∫ r in volterraSlice j a b p, φ r = 0) :
    φ =ᵐ[volume.restrict (Icc a b)] 0 := by
  by_cases hab : a ≤ b
  · let μ : Measure ℝ := volume.restrict (Icc a b)
    have hφ' : Integrable φ μ := hφ
    have hfull : ∫ x in Icc a b, φ x = 0 := by
      rcases hj with rfl | rfl
      · simpa [volterraSlice_zero] using hzero b ⟨hab, le_rfl⟩
      · simpa [volterraSlice_one] using hzero a ⟨le_rfl, hab⟩
    have hIic : ∀ t : ℝ, ∫ x in Iic t, φ x ∂μ = 0 := by
      intro t
      rw [Measure.restrict_restrict measurableSet_Iic]
      rcases lt_or_ge t a with hta | hat
      · have hempty : Iic t ∩ Icc a b = ∅ := by
          ext x
          simp only [mem_inter_iff, mem_Iic, mem_Icc, mem_empty_iff_false, iff_false, not_and]
          intro hxt hax _
          linarith
        rw [hempty, setIntegral_empty]
      · rcases le_or_gt t b with htb | hbt
        · have hinter : Iic t ∩ Icc a b = Icc a t := by
            ext x
            simp only [mem_inter_iff, mem_Iic, mem_Icc]
            exact ⟨fun ⟨hxt, hax, _⟩ ↦ ⟨hax, hxt⟩, fun ⟨hax, hxt⟩ ↦ ⟨hxt, hax, hxt.trans htb⟩⟩
          rw [hinter]
          rcases hj with rfl | rfl
          · simpa [volterraSlice_zero] using hzero t ⟨hat, htb⟩
          · have hint_at : IntervalIntegrable φ volume a t :=
              (intervalIntegrable_iff_integrableOn_Icc_of_le hat).mpr
                (hφ.mono_set (Icc_subset_Icc_right htb))
            have hint_tb : IntervalIntegrable φ volume t b :=
              (intervalIntegrable_iff_integrableOn_Icc_of_le htb).mpr
                (hφ.mono_set (Icc_subset_Icc_left hat))
            have hadd := intervalIntegral.integral_add_adjacent_intervals hint_at hint_tb
            have h_tb : ∫ x in t..b, φ x = 0 := by
              rw [intervalIntegral.integral_of_le htb, ← integral_Icc_eq_integral_Ioc]
              simpa [volterraSlice_one] using hzero t ⟨hat, htb⟩
            have h_ab : ∫ x in a..b, φ x = 0 := by
              rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
              exact hfull
            rw [h_tb, h_ab, add_zero] at hadd
            rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hat, hadd]
        · have hinter : Iic t ∩ Icc a b = Icc a b := by
            ext x
            simp only [mem_inter_iff, mem_Iic, mem_Icc]
            exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hx.2.trans hbt.le, hx⟩⟩
          rw [hinter, hfull]
    let φp : ℝ → ℝ := fun x ↦ max (φ x) 0
    let φn : ℝ → ℝ := fun x ↦ max (-φ x) 0
    have hφp_int : Integrable φp μ := hφ'.pos_part
    have hφn_int : Integrable φn μ := hφ'.neg_part
    let μp : Measure ℝ := μ.withDensity (fun x ↦ ENNReal.ofReal (φp x))
    let μn : Measure ℝ := μ.withDensity (fun x ↦ ENNReal.ofReal (φn x))
    have : IsFiniteMeasure μp := isFiniteMeasure_withDensity_ofReal hφp_int.hasFiniteIntegral
    have : IsFiniteMeasure μn := isFiniteMeasure_withDensity_ofReal hφn_int.hasFiniteIntegral
    have hμ_meas : ∀ (s : Set ℝ), MeasurableSet s →
        μp s = ENNReal.ofReal (∫ x in s, φp x ∂μ) ∧
          μn s = ENNReal.ofReal (∫ x in s, φn x ∂μ) := by
      intro s hs
      refine ⟨?_, ?_⟩
      · rw [withDensity_apply _ hs, ← ofReal_integral_eq_lintegral_ofReal hφp_int.integrableOn
          (ae_of_all _ fun _ ↦ le_max_right _ _)]
      · rw [withDensity_apply _ hs, ← ofReal_integral_eq_lintegral_ofReal hφn_int.integrableOn
          (ae_of_all _ fun _ ↦ le_max_right _ _)]
    have hφ_sub : φ = fun x ↦ φp x - φn x := by
      ext x
      simp only [φp, φn]
      rcases le_total (φ x) 0 with hx | hx <;> simp [hx]
    have h_eq_Iic : ∀ t : ℝ, μp (Iic t) = μn (Iic t) := by
      intro t
      have hset := hIic t
      rw [hφ_sub, integral_sub hφp_int.integrableOn hφn_int.integrableOn, sub_eq_zero] at hset
      have hm := hμ_meas (Iic t) measurableSet_Iic
      rw [hm.1, hm.2, hset]
    have hμ_eq : μp = μn := Measure.ext_of_Iic μp μn h_eq_Iic
    refine hφ'.ae_eq_zero_of_forall_setIntegral_eq_zero fun s hs _ ↦ ?_
    have hm := hμ_meas s hs
    have heq_s : μp s = μn s := by rw [hμ_eq]
    rw [hm.1, hm.2] at heq_s
    have hnonneg_p : 0 ≤ ∫ x in s, φp x ∂μ := integral_nonneg fun _ ↦ le_max_right _ _
    have hnonneg_n : 0 ≤ ∫ x in s, φn x ∂μ := integral_nonneg fun _ ↦ le_max_right _ _
    have hint_eq : ∫ x in s, φp x ∂μ = ∫ x in s, φn x ∂μ := by
      simpa only [ENNReal.toReal_ofReal hnonneg_p, ENNReal.toReal_ofReal hnonneg_n] using
        congrArg ENNReal.toReal heq_s
    rw [hφ_sub, integral_sub hφp_int.integrableOn hφn_int.integrableOn, hint_eq, sub_self]
  · rw [Icc_eq_empty hab, Measure.restrict_empty, EventuallyEq, ae_zero]
    exact eventually_bot

/-- Variant of `ae_eq_zero_of_forall_setIntegral_volterraSlice_eq_zero` assuming slice integrals
vanish only almost everywhere on `Icc a b`. -/
theorem ae_eq_zero_of_ae_setIntegral_volterraSlice_eq_zero {j : ℕ} (hj : j = 0 ∨ j = 1)
    {a b : ℝ} {φ : ℝ → ℝ} (hφ : IntegrableOn φ (Icc a b) volume)
    (hzero : (fun p ↦ ∫ r in volterraSlice j a b p, φ r) =ᵐ[volume.restrict (Icc a b)] 0) :
    φ =ᵐ[volume.restrict (Icc a b)] 0 := by
  rcases lt_trichotomy a b with hab | rfl | hab
  · exact ae_eq_zero_of_forall_setIntegral_volterraSlice_eq_zero hj hφ
      (eqOn_Icc_of_continuousOn_of_ae_eq hab (continuousOn_setIntegral_volterraSlice hj hφ)
        continuousOn_const hzero)
  · rw [Icc_self, Measure.restrict_singleton, Real.volume_singleton, zero_smul, EventuallyEq,
      ae_zero]
    exact eventually_bot
  · rw [Icc_eq_empty (not_le_of_gt hab), Measure.restrict_empty, EventuallyEq, ae_zero]
    exact eventually_bot

/-! ### 2. Indefinite-integral differentiation formula on `T_j` (`β = 0`) -/

private lemma kernel_sub_diag_eq_setIntegral_zero {a b : ℝ} {K Kp : ℝ × ℝ → ℝ}
    (hK : ContinuousOn K (volterraTriangle 0 a b))
    (hKp : ContinuousOn Kp (volterraTriangle 0 a b))
    (hd : ∀ p ω, (p, ω) ∈ volterraOffDiag 0 a b →
      HasDerivWithinAt (fun r ↦ K (r, ω)) (Kp (p, ω)) (volterraOpenPSlice 0 a b ω) p)
    {p ω : ℝ} (hp : p ∈ Icc a b) (hω : ω ∈ Icc a p) :
    K (p, ω) - K (ω, ω) = ∫ r in Icc ω p, Kp (r, ω) := by
  rcases eq_or_lt_of_le hω.2 with rfl | hlt
  · simp
  · have hsub_tri : ∀ r ∈ Icc ω p, (r, ω) ∈ volterraTriangle 0 a b := fun r hr ↦
      mem_volterraTriangle_zero.mpr ⟨hω.1.trans hr.1, hr.2.trans hp.2, hω.1, hr.1⟩
    have hK_cont : ContinuousOn (fun r ↦ K (r, ω)) (Icc ω p) :=
      hK.comp (continuous_id.prodMk continuous_const).continuousOn hsub_tri
    have hKp_cont : ContinuousOn (fun r ↦ Kp (r, ω)) (Icc ω p) :=
      hKp.comp (continuous_id.prodMk continuous_const).continuousOn hsub_tri
    have hderiv : ∀ r ∈ Ioo ω p, HasDerivAt (fun x ↦ K (x, ω)) (Kp (r, ω)) r := by
      intro r hr
      have hoff : (r, ω) ∈ volterraOffDiag 0 a b := by
        refine mem_volterraOffDiag.mpr ⟨hsub_tri r ⟨hr.1.le, hr.2.le⟩, ?_⟩
        exact hr.1.ne'
      have hnhds : volterraOpenPSlice 0 a b ω ∈ 𝓝 r := by
        rw [volterraOpenPSlice_zero hω.1]
        exact Ioc_mem_nhds hr.1 (hr.2.trans_le hp.2)
      exact (hd r ω hoff).hasDerivAt hnhds
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlt.le hK_cont hderiv
      (hKp_cont.intervalIntegrable_of_Icc hlt.le)
    rw [intervalIntegral.integral_of_le hlt.le, ← integral_Icc_eq_integral_Ioc] at hftc
    exact hftc.symm

private lemma diag_sub_kernel_eq_setIntegral_one {a b : ℝ} {K Kp : ℝ × ℝ → ℝ}
    (hK : ContinuousOn K (volterraTriangle 1 a b))
    (hKp : ContinuousOn Kp (volterraTriangle 1 a b))
    (hd : ∀ p ω, (p, ω) ∈ volterraOffDiag 1 a b →
      HasDerivWithinAt (fun r ↦ K (r, ω)) (Kp (p, ω)) (volterraOpenPSlice 1 a b ω) p)
    {p ω : ℝ} (hp : p ∈ Icc a b) (hω : ω ∈ Icc p b) :
    K (ω, ω) - K (p, ω) = ∫ r in Icc p ω, Kp (r, ω) := by
  rcases eq_or_lt_of_le hω.1 with rfl | hlt
  · simp
  · have hsub_tri : ∀ r ∈ Icc p ω, (r, ω) ∈ volterraTriangle 1 a b := fun r hr ↦
      mem_volterraTriangle_one.mpr ⟨hp.1.trans hr.1, hr.2.trans hω.2, hr.2, hω.2⟩
    have hK_cont : ContinuousOn (fun r ↦ K (r, ω)) (Icc p ω) :=
      hK.comp (continuous_id.prodMk continuous_const).continuousOn hsub_tri
    have hKp_cont : ContinuousOn (fun r ↦ Kp (r, ω)) (Icc p ω) :=
      hKp.comp (continuous_id.prodMk continuous_const).continuousOn hsub_tri
    have hderiv : ∀ r ∈ Ioo p ω, HasDerivAt (fun x ↦ K (x, ω)) (Kp (r, ω)) r := by
      intro r hr
      have hoff : (r, ω) ∈ volterraOffDiag 1 a b := by
        refine mem_volterraOffDiag.mpr ⟨hsub_tri r ⟨hr.1.le, hr.2.le⟩, ?_⟩
        exact hr.2.ne
      have hnhds : volterraOpenPSlice 1 a b ω ∈ 𝓝 r := by
        rw [volterraOpenPSlice_one hω.2]
        exact Ico_mem_nhds (hp.1.trans_lt hr.1) hr.2
      exact (hd r ω hoff).hasDerivAt hnhds
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlt.le hK_cont hderiv
      (hKp_cont.intervalIntegrable_of_Icc hlt.le)
    rw [intervalIntegral.integral_of_le hlt.le, ← integral_Icc_eq_integral_Ioc] at hftc
    exact hftc.symm

/-- Square-integrability on `[a, b]` of the Volterra antiderivative integrand
`r ↦ K (r, r) * f r + (-1)^j * ∫ ω in B_j(r), Kp (r, ω) * f ω`. -/
theorem memLp_volterraAntiderivIntegrand {j : ℕ} (hj : j = 0 ∨ j = 1) {a b : ℝ} (hab : a ≤ b)
    {K Kp : ℝ × ℝ → ℝ} (hK : ContinuousOn K (volterraTriangle j a b))
    (hKp : ContinuousOn Kp (volterraTriangle j a b))
    {f : ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (Icc a b))) :
    MemLp (fun r ↦ K (r, r) * f r +
        (-1 : ℝ) ^ j * ∫ ω in volterraSlice j a b r, Kp (r, ω) * f ω)
      2 (volume.restrict (Icc a b)) := by
  have hdiag_cont : ContinuousOn (fun r ↦ K (r, r)) (Icc a b) :=
    hK.comp (continuous_id.prodMk continuous_id).continuousOn
      (fun r hr ↦ diag_mem_volterraTriangle hj hr)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hdiag_cont
  have h1 : MemLp (fun r ↦ K (r, r) * f r) 2 (volume.restrict (Icc a b)) :=
    hf.of_le_mul ((hdiag_cont.aestronglyMeasurable measurableSet_Icc).mul hf.aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Icc).mono fun r hr ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hM r hr) (norm_nonneg _))
  have hKp_mem := (memLp_weaklySingularVolterra hj hab (by norm_num : (0 : ℝ) < 1) hKp hf).2
  have h2 : MemLp (fun r ↦ (-1 : ℝ) ^ j * ∫ ω in volterraSlice j a b r, Kp (r, ω) * f ω)
      2 (volume.restrict (Icc a b)) := by
    simpa only [weaklySingularVolterra_zero_beta] using hKp_mem.const_mul ((-1 : ℝ) ^ j)
  exact h1.add h2

/-- Explicit antiderivative representation for `weaklySingularVolterra j a b 0 K f` using any
continuous first-variable derivative kernel `Kp` on `volterraTriangle j a b`. -/
theorem weaklySingularVolterra_zero_eq_antideriv_of_hasDerivWithinAt {j : ℕ}
    (hj : j = 0 ∨ j = 1) {a b : ℝ} (hab : a ≤ b) {K Kp : ℝ × ℝ → ℝ}
    (hK : ContinuousOn K (volterraTriangle j a b))
    (hKp : ContinuousOn Kp (volterraTriangle j a b))
    (hd : ∀ p ω, (p, ω) ∈ volterraOffDiag j a b →
      HasDerivWithinAt (fun r ↦ K (r, ω)) (Kp (p, ω)) (volterraOpenPSlice j a b ω) p)
    {f : ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (Icc a b))) {p : ℝ} (hp : p ∈ Icc a b) :
    weaklySingularVolterra j a b 0 K f p =
      ∫ r in volterraSlice j a b p,
        (K (r, r) * f r + (-1 : ℝ) ^ j * ∫ ω in volterraSlice j a b r, Kp (r, ω) * f ω) := by
  classical
  have : Fact ((volume.restrict (Icc a b)) univ < ⊤) := ⟨by simp⟩
  have hf_L1 : IntegrableOn f (Icc a b) volume :=
    memLp_one_iff_integrable.mp (hf.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2))
  have hsub_p : volterraSlice j a b p ⊆ Icc a b := volterraSlice_subset_Icc hj hp
  have hf_p : IntegrableOn f (volterraSlice j a b p) volume := hf_L1.mono_set hsub_p
  let μp : Measure ℝ := volume.restrict (volterraSlice j a b p)
  have : IsFiniteMeasure μp :=
    ⟨by simpa [μp] using ((isCompact_Icc (a := a) (b := b)).measure_lt_top.trans_le'
      (measure_mono hsub_p))⟩
  let S : Set (ℝ × ℝ) :=
    {q : ℝ × ℝ | q.1 ∈ volterraSlice j a b p ∧ q.2 ∈ volterraSlice j a b q.1}
  have hS_eq : S = (volterraSlice j a b p ×ˢ univ) ∩ volterraTriangle j a b := by
    ext ⟨r, ω⟩
    simp only [S, mem_ofPred_eq, mem_inter_iff, mem_prod, mem_univ, and_true,
      mk_mem_volterraTriangle_iff]
    exact ⟨fun ⟨hq1, hq2⟩ ↦ ⟨hq1, hsub_p hq1, hq2⟩, fun ⟨hq1, _, hq2⟩ ↦ ⟨hq1, hq2⟩⟩
  have hS_meas : MeasurableSet S := by
    rw [hS_eq]
    exact ((measurableSet_volterraSlice j a b p).prod MeasurableSet.univ).inter
      (measurableSet_volterraTriangle j a b)
  have hS_sub_tri : S ⊆ volterraTriangle j a b := by
    rw [hS_eq]
    exact inter_subset_right
  have hS_sub_prod : S ⊆ volterraSlice j a b p ×ˢ volterraSlice j a b p := by
    rintro ⟨r, ω⟩ ⟨hr, hω⟩
    refine ⟨hr, ?_⟩
    rcases hj with rfl | rfl
    · simp only [volterraSlice_zero, mem_Icc] at hr hω ⊢
      exact ⟨hω.1, hω.2.trans hr.2⟩
    · simp only [volterraSlice_one, mem_Icc] at hr hω ⊢
      exact ⟨hr.1.trans hω.1, hω.2⟩
  let F : ℝ × ℝ → ℝ := S.indicator fun q ↦ Kp (q.1, q.2) * f q.2
  have hKp_meas : AEStronglyMeasurable (S.indicator Kp) (μp.prod μp) := by
    have htri : AEStronglyMeasurable Kp (volume.restrict (volterraTriangle j a b)) :=
      hKp.aestronglyMeasurable (measurableSet_volterraTriangle j a b)
    have hrest : (μp.prod μp).restrict S = volume.restrict S := by
      dsimp only [μp]
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod,
        Measure.restrict_restrict_of_subset hS_sub_prod]
    rw [aestronglyMeasurable_indicator_iff hS_meas, hrest]
    exact htri.mono_measure (Measure.restrict_mono hS_sub_tri le_rfl)
  obtain ⟨M₀, hM₀⟩ := (isCompact_volterraTriangle j a b).exists_bound_of_continuousOn hKp
  let M : ℝ := max M₀ 0
  have hM0 : 0 ≤ M := le_max_right M₀ 0
  have hF_meas : AEStronglyMeasurable F (μp.prod μp) := by
    have hprod_meas : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ S.indicator Kp q * f q.2)
        (μp.prod μp) :=
      hKp_meas.mul hf_p.aestronglyMeasurable.comp_snd
    refine hprod_meas.congr (ae_of_all _ fun q ↦ ?_)
    by_cases hq : q ∈ S <;> simp [F, hq]
  have hF_bound : ∀ᵐ q ∂(μp.prod μp), ‖F q‖ ≤ M * ‖f q.2‖ := by
    refine ae_of_all _ fun q ↦ ?_
    by_cases hq : q ∈ S
    · have hK_le : ‖Kp q‖ ≤ M := (hM₀ q (hS_sub_tri hq)).trans (le_max_left M₀ 0)
      dsimp only [F]
      rw [indicator_of_mem hq, norm_mul]
      exact mul_le_mul_of_nonneg_right hK_le (norm_nonneg _)
    · dsimp only [F]
      rw [indicator_of_notMem hq, norm_zero]
      exact mul_nonneg hM0 (norm_nonneg _)
  have hF_int : Integrable F (μp.prod μp) :=
    ((hf_p.norm.comp_snd μp).const_mul M).mono' hF_meas hF_bound
  have hfubini : (∫ ω, (∫ r, F (r, ω) ∂μp) ∂μp) = ∫ r, (∫ ω, F (r, ω) ∂μp) ∂μp :=
    (integral_prod_symm F hF_int).symm.trans (integral_prod F hF_int)
  obtain ⟨M_K, hM_K⟩ := (isCompact_volterraTriangle j a b).exists_bound_of_continuousOn hK
  have hdiag_cont : ContinuousOn (fun ω ↦ K (ω, ω)) (volterraSlice j a b p) :=
    hK.comp (continuous_id.prodMk continuous_id).continuousOn fun ω hω ↦
      diag_mem_volterraTriangle hj (hsub_p hω)
  have hdiag_int : IntegrableOn (fun ω ↦ K (ω, ω) * f ω) (volterraSlice j a b p) volume :=
    hf_p.bdd_mul (hdiag_cont.aestronglyMeasurable (measurableSet_volterraSlice j a b p))
      ((ae_restrict_mem (measurableSet_volterraSlice j a b p)).mono fun ω hω ↦
        hM_K (ω, ω) (diag_mem_volterraTriangle hj (hsub_p hω)))
  have hK_slice_cont : ContinuousOn (fun ω ↦ K (p, ω)) (volterraSlice j a b p) :=
    hK.comp (continuous_const.prodMk continuous_id).continuousOn fun ω hω ↦
      mk_mem_volterraTriangle_iff.mpr ⟨hp, hω⟩
  have hK_slice_int : IntegrableOn (fun ω ↦ K (p, ω) * f ω) (volterraSlice j a b p) volume :=
    hf_p.bdd_mul (hK_slice_cont.aestronglyMeasurable (measurableSet_volterraSlice j a b p))
      ((ae_restrict_mem (measurableSet_volterraSlice j a b p)).mono fun ω hω ↦
        hM_K (p, ω) (mk_mem_volterraTriangle_iff.mpr ⟨hp, hω⟩))
  have hinner_int_int : IntegrableOn (fun r ↦ ∫ ω in volterraSlice j a b r, Kp (r, ω) * f ω)
      (volterraSlice j a b p) volume := by
    have hmem := (memLp_weaklySingularVolterra hj hab (by norm_num : (0 : ℝ) < 1) hKp hf).2
    have : Fact ((volume.restrict (Icc a b)) univ < ⊤) := ⟨by simp⟩
    have hL1 : IntegrableOn (weaklySingularVolterra j a b 0 Kp f) (Icc a b) volume :=
      memLp_one_iff_integrable.mp (hmem.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2))
    rw [show weaklySingularVolterra j a b 0 Kp f =
        fun r ↦ ∫ ω in volterraSlice j a b r, Kp (r, ω) * f ω from
      funext (weaklySingularVolterra_zero_beta j a b Kp f)] at hL1
    exact hL1.mono_set hsub_p
  have hrhs_fub : (∫ r, (∫ ω, F (r, ω) ∂μp) ∂μp) =
      ∫ r in volterraSlice j a b p, ∫ ω in volterraSlice j a b r, Kp (r, ω) * f ω := by
    refine setIntegral_congr_fun (measurableSet_volterraSlice j a b p) fun r hr ↦ ?_
    have hsub_r : volterraSlice j a b r ⊆ volterraSlice j a b p := by
      intro ω hω
      exact (hS_sub_prod (show (r, ω) ∈ S from ⟨hr, hω⟩)).2
    have hslice_eq : (fun ω ↦ F (r, ω)) =
        (volterraSlice j a b r).indicator (fun ω ↦ Kp (r, ω) * f ω) := by
      ext ω
      by_cases hω : ω ∈ volterraSlice j a b r
      · simp [F, S, hr, hω]
      · simp [F, S, hr, hω]
    rw [hslice_eq, integral_indicator (measurableSet_volterraSlice j a b r),
      Measure.restrict_restrict_of_subset hsub_r]
  rcases hj with rfl | rfl
  · have hlhs_fub : (∫ ω, (∫ r, F (r, ω) ∂μp) ∂μp) =
        ∫ ω in volterraSlice 0 a b p, (K (p, ω) - K (ω, ω)) * f ω := by
      refine setIntegral_congr_fun (measurableSet_volterraSlice 0 a b p) fun ω hω ↦ ?_
      dsimp only [μp]
      rw [volterraSlice_zero] at hω ⊢
      have hsub_ω : Icc ω p ⊆ Icc a p := Icc_subset_Icc_left hω.1
      have hslice_eq : (fun r ↦ F (r, ω)) = (Icc ω p).indicator (fun r ↦ Kp (r, ω) * f ω) := by
        ext r
        by_cases hr : r ∈ Icc ω p
        · have hrS : (r, ω) ∈ S := by
            simp only [S, mem_ofPred_eq, volterraSlice_zero, mem_Icc]
            exact ⟨⟨hω.1.trans hr.1, hr.2⟩, hω.1, hr.1⟩
          simp [F, indicator_of_mem hrS, indicator_of_mem hr]
        · have hrS : (r, ω) ∉ S := by
            simp only [S, mem_ofPred_eq, volterraSlice_zero, mem_Icc]
            rintro ⟨⟨_, hrp⟩, _, hωr⟩
            exact hr ⟨hωr, hrp⟩
          simp [F, indicator_of_notMem hrS, indicator_of_notMem hr]
      rw [hslice_eq, integral_indicator measurableSet_Icc,
        Measure.restrict_restrict_of_subset hsub_ω, integral_mul_const,
        ← kernel_sub_diag_eq_setIntegral_zero hK hKp hd hp hω]
    have hdiff : IntegrableOn (fun ω ↦ (K (p, ω) - K (ω, ω)) * f ω)
        (volterraSlice 0 a b p) volume := by
      rw [show (fun ω ↦ (K (p, ω) - K (ω, ω)) * f ω) =
          (fun ω ↦ K (p, ω) * f ω) - (fun ω ↦ K (ω, ω) * f ω) from by
        ext ω; simp only [Pi.sub_apply, sub_mul]]
      exact hK_slice_int.sub hdiag_int
    calc weaklySingularVolterra 0 a b 0 K f p
        = ∫ ω in volterraSlice 0 a b p, K (p, ω) * f ω :=
          weaklySingularVolterra_zero_beta 0 a b K f p
      _ = ∫ ω in volterraSlice 0 a b p, (K (ω, ω) * f ω + (K (p, ω) - K (ω, ω)) * f ω) := by
          refine setIntegral_congr_fun (measurableSet_volterraSlice 0 a b p) fun ω _ ↦ ?_
          ring
      _ = (∫ ω in volterraSlice 0 a b p, K (ω, ω) * f ω) +
            ∫ ω in volterraSlice 0 a b p, (K (p, ω) - K (ω, ω)) * f ω :=
          integral_add hdiag_int hdiff
      _ = (∫ r in volterraSlice 0 a b p, K (r, r) * f r) +
            ∫ r in volterraSlice 0 a b p, ∫ ω in volterraSlice 0 a b r, Kp (r, ω) * f ω := by
          rw [← hlhs_fub, hfubini, hrhs_fub]
      _ = ∫ r in volterraSlice 0 a b p,
            (K (r, r) * f r + (-1 : ℝ) ^ 0 * ∫ ω in volterraSlice 0 a b r, Kp (r, ω) * f ω) := by
          simp only [pow_zero, one_mul]
          exact (integral_add hdiag_int hinner_int_int).symm
  · have hlhs_fub : (∫ ω, (∫ r, F (r, ω) ∂μp) ∂μp) =
        ∫ ω in volterraSlice 1 a b p, (K (ω, ω) - K (p, ω)) * f ω := by
      refine setIntegral_congr_fun (measurableSet_volterraSlice 1 a b p) fun ω hω ↦ ?_
      dsimp only [μp]
      rw [volterraSlice_one] at hω ⊢
      have hsub_ω : Icc p ω ⊆ Icc p b := Icc_subset_Icc_right hω.2
      have hslice_eq : (fun r ↦ F (r, ω)) = (Icc p ω).indicator (fun r ↦ Kp (r, ω) * f ω) := by
        ext r
        by_cases hr : r ∈ Icc p ω
        · have hrS : (r, ω) ∈ S := by
            simp only [S, mem_ofPred_eq, volterraSlice_one, mem_Icc]
            exact ⟨⟨hr.1, hr.2.trans hω.2⟩, hr.2, hω.2⟩
          simp [F, indicator_of_mem hrS, indicator_of_mem hr]
        · have hrS : (r, ω) ∉ S := by
            simp only [S, mem_ofPred_eq, volterraSlice_one, mem_Icc]
            rintro ⟨⟨hpr, _⟩, hrω, _⟩
            exact hr ⟨hpr, hrω⟩
          simp [F, indicator_of_notMem hrS, indicator_of_notMem hr]
      rw [hslice_eq, integral_indicator measurableSet_Icc,
        Measure.restrict_restrict_of_subset hsub_ω, integral_mul_const,
        ← diag_sub_kernel_eq_setIntegral_one hK hKp hd hp hω]
    have hdiff : IntegrableOn (fun ω ↦ (K (ω, ω) - K (p, ω)) * f ω)
        (volterraSlice 1 a b p) volume := by
      rw [show (fun ω ↦ (K (ω, ω) - K (p, ω)) * f ω) =
          (fun ω ↦ K (ω, ω) * f ω) - (fun ω ↦ K (p, ω) * f ω) from by
        ext ω; simp only [Pi.sub_apply, sub_mul]]
      exact hdiag_int.sub hK_slice_int
    calc weaklySingularVolterra 1 a b 0 K f p
        = ∫ ω in volterraSlice 1 a b p, K (p, ω) * f ω :=
          weaklySingularVolterra_zero_beta 1 a b K f p
      _ = ∫ ω in volterraSlice 1 a b p, (K (ω, ω) * f ω - (K (ω, ω) - K (p, ω)) * f ω) := by
          refine setIntegral_congr_fun (measurableSet_volterraSlice 1 a b p) fun ω _ ↦ ?_
          ring
      _ = (∫ ω in volterraSlice 1 a b p, K (ω, ω) * f ω) -
            ∫ ω in volterraSlice 1 a b p, (K (ω, ω) - K (p, ω)) * f ω :=
          integral_sub hdiag_int hdiff
      _ = (∫ r in volterraSlice 1 a b p, K (r, r) * f r) -
            ∫ r in volterraSlice 1 a b p, ∫ ω in volterraSlice 1 a b r, Kp (r, ω) * f ω := by
          rw [← hlhs_fub, hfubini, hrhs_fub]
      _ = ∫ r in volterraSlice 1 a b p,
            (K (r, r) * f r + (-1 : ℝ) ^ 1 * ∫ ω in volterraSlice 1 a b r, Kp (r, ω) * f ω) := by
          simp only [pow_one, neg_one_mul, ← sub_eq_add_neg]
          exact (integral_sub hdiag_int hinner_int_int).symm

/-- Unified antiderivative representation for `weaklySingularVolterra j a b 0 K f` using
`HasContinuousFstDerivOnVolterra`. -/
theorem weaklySingularVolterra_zero_eq_antideriv {j : ℕ} (hj : j = 0 ∨ j = 1) {a b : ℝ}
    (hab : a ≤ b) {K : ℝ × ℝ → ℝ} (hK : HasContinuousFstDerivOnVolterra j a b K)
    {f : ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (Icc a b))) {p : ℝ} (hp : p ∈ Icc a b) :
    weaklySingularVolterra j a b 0 K f p =
      ∫ r in volterraSlice j a b p,
        (K (r, r) * f r +
          (-1 : ℝ) ^ j * ∫ ω in volterraSlice j a b r,
            volterraFstDeriv j a b K hK (r, ω) * f ω) :=
  weaklySingularVolterra_zero_eq_antideriv_of_hasDerivWithinAt hj hab hK.continuousOn
    (volterraFstDeriv_continuousOn hK) (fun _ _ hpω ↦ volterraFstDeriv_hasDerivWithinAt hK hpω)
    hf hp

/-! ### 3. Normalized second-kind kernel and Tricomi reduction -/

/-- Normalized Tricomi second-kind Volterra kernel `N_β` on `volterraTriangle j a b`:
* when `β = 0`, `N_0 (r, ω) = ((-1)^j / K (r, r)) * Kp (r, ω)`;
* when `β ≠ 0`, `N_β (r, ω) = ((-1)^j / L_β (r, r)) * (∂_r L_β) (r, ω)`, where
  `L_β = abelTransformKernel β K` and `∂_r L_β = abelTransformKernelDeriv β Kp`. -/
def normalizedVolterraKernel (j : ℕ) (β : ℝ) (K Kp : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  if β = 0 then ((-1 : ℝ) ^ j / K (q.1, q.1)) * Kp q
  else ((-1 : ℝ) ^ j / abelTransformKernel β K (q.1, q.1)) *
    abelTransformKernelDeriv β Kp q

theorem normalizedVolterraKernel_def (j : ℕ) (β : ℝ) (K Kp : ℝ × ℝ → ℝ) :
    normalizedVolterraKernel j β K Kp = fun q ↦
      if β = 0 then ((-1 : ℝ) ^ j / K (q.1, q.1)) * Kp q
      else ((-1 : ℝ) ^ j / abelTransformKernel β K (q.1, q.1)) *
        abelTransformKernelDeriv β Kp q := by
  rfl

@[simp, grind =]
theorem normalizedVolterraKernel_apply (j : ℕ) (β : ℝ) (K Kp : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    normalizedVolterraKernel j β K Kp q =
      if β = 0 then ((-1 : ℝ) ^ j / K (q.1, q.1)) * Kp q
      else ((-1 : ℝ) ^ j / abelTransformKernel β K (q.1, q.1)) *
        abelTransformKernelDeriv β Kp q := by
  rfl

theorem normalizedVolterraKernel_zero (j : ℕ) (K Kp : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    normalizedVolterraKernel j 0 K Kp q = ((-1 : ℝ) ^ j / K (q.1, q.1)) * Kp q := by
  simp [normalizedVolterraKernel]

theorem normalizedVolterraKernel_of_ne_zero (j : ℕ) {β : ℝ} (hβ : β ≠ 0) (K Kp : ℝ × ℝ → ℝ)
    (q : ℝ × ℝ) :
    normalizedVolterraKernel j β K Kp q =
      ((-1 : ℝ) ^ j / abelTransformKernel β K (q.1, q.1)) *
        abelTransformKernelDeriv β Kp q := by
  simp [normalizedVolterraKernel, hβ]

theorem normalizedVolterraKernel_pos_eq_zero (j : ℕ) {β : ℝ} (hβ : β ≠ 0) (K Kp : ℝ × ℝ → ℝ) :
    normalizedVolterraKernel j β K Kp =
      normalizedVolterraKernel j 0 (abelTransformKernel β K) (abelTransformKernelDeriv β Kp) := by
  ext q
  simp [hβ]

/-- Continuity of `normalizedVolterraKernel j 0 K Kp` on `volterraTriangle j a b` when `K, Kp`
are continuous on `T_j` and `K (p, p) ≠ 0` on `[a, b]`. -/
theorem continuousOn_normalizedVolterraKernel_zero {j : ℕ} (hj : j = 0 ∨ j = 1) {a b : ℝ}
    {K Kp : ℝ × ℝ → ℝ} (hK : ContinuousOn K (volterraTriangle j a b))
    (hKp : ContinuousOn Kp (volterraTriangle j a b)) (hdiag : ∀ p ∈ Icc a b, K (p, p) ≠ 0) :
    ContinuousOn (normalizedVolterraKernel j 0 K Kp) (volterraTriangle j a b) := by
  have hdiag_cont : ContinuousOn (fun q : ℝ × ℝ ↦ K (q.1, q.1)) (volterraTriangle j a b) :=
    hK.comp (continuous_fst.prodMk continuous_fst).continuousOn fun q hq ↦
      diag_mem_volterraTriangle hj (mk_mem_volterraTriangle_iff.mp hq).1
  have hdiv_cont : ContinuousOn (fun q : ℝ × ℝ ↦ (-1 : ℝ) ^ j / K (q.1, q.1))
      (volterraTriangle j a b) :=
    continuousOn_const.div hdiag_cont fun q hq ↦
      hdiag q.1 (mk_mem_volterraTriangle_iff.mp hq).1
  exact (hdiv_cont.mul hKp).congr fun q _ ↦ by simp

/-- Continuity of `normalizedVolterraKernel j β K (volterraFstDeriv j a b K hK)` on
`volterraTriangle j a b` for `β ∈ [0, 1)` when `K (p, p) ≠ 0` on `[a, b]`. -/
theorem continuousOn_normalizedVolterraKernel {j : ℕ} (hj : j = 0 ∨ j = 1) {a b β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) {K : ℝ × ℝ → ℝ}
    (hK : HasContinuousFstDerivOnVolterra j a b K) (hdiag : ∀ p ∈ Icc a b, K (p, p) ≠ 0) :
    ContinuousOn (normalizedVolterraKernel j β K (volterraFstDeriv j a b K hK))
      (volterraTriangle j a b) := by
  rcases eq_or_lt_of_le hβ0 with rfl | hβ_pos
  · exact continuousOn_normalizedVolterraKernel_zero hj hK.continuousOn
      (volterraFstDeriv_continuousOn hK) hdiag
  · obtain ⟨hL, hLp, _⟩ := continuousOn_abelTransformKernel_and_deriv hj hβ_pos hβ1 hK
    have hLdiag : ∀ p ∈ Icc a b, abelTransformKernel β K (p, p) ≠ 0 := fun p hp ↦
      abelTransformKernel_diag_ne_zero hβ_pos hβ1 (hdiag p hp)
    rw [normalizedVolterraKernel_pos_eq_zero j hβ_pos.ne']
    exact continuousOn_normalizedVolterraKernel_zero hj hL hLp hLdiag

private lemma continuousVolterraKernelL2_congr {𝕜 : Type*} [RCLike 𝕜] {j : ℕ} {a b : ℝ}
    {K₁ K₂ : ℝ × ℝ → 𝕜} (hK₁ : ContinuousOn K₁ (volterraTriangle j a b))
    (hK₂ : ContinuousOn K₂ (volterraTriangle j a b)) (h : K₁ = K₂) :
    continuousVolterraKernelL2 j a b K₁ hK₁ = continuousVolterraKernelL2 j a b K₂ hK₂ := by
  subst h
  rfl

private lemma weaklySingularVolterra_zero_eq_antideriv_normalized {j : ℕ} (hj : j = 0 ∨ j = 1)
    {a b : ℝ} (hab : a ≤ b) {K Kp : ℝ × ℝ → ℝ}
    (hK : ContinuousOn K (volterraTriangle j a b))
    (hKp : ContinuousOn Kp (volterraTriangle j a b))
    (hd : ∀ p ω, (p, ω) ∈ volterraOffDiag j a b →
      HasDerivWithinAt (fun r ↦ K (r, ω)) (Kp (p, ω)) (volterraOpenPSlice j a b ω) p)
    (hdiag : ∀ p ∈ Icc a b, K (p, p) ≠ 0)
    (fLp : Lp ℝ 2 (volume.restrict (Icc a b))) {p : ℝ} (hp : p ∈ Icc a b) :
    weaklySingularVolterra j a b 0 K fLp p =
      ∫ r in volterraSlice j a b p,
        K (r, r) * (volterraTriangleIntegralCLM hj a b
          (continuousVolterraKernelL2 j a b (normalizedVolterraKernel j 0 K Kp)
            (continuousOn_normalizedVolterraKernel_zero hj hK hKp hdiag)) fLp + fLp) r := by
  let N₀ := normalizedVolterraKernel j 0 K Kp
  let hN₀ := continuousOn_normalizedVolterraKernel_zero hj hK hKp hdiag
  let N₀_L2 := continuousVolterraKernelL2 j a b N₀ hN₀
  let T := volterraTriangleIntegralCLM hj a b N₀_L2
  have hsub := volterraSlice_subset_Icc hj hp
  have h_ae_sum : (fun r ↦ K (r, r) * fLp r +
        (-1 : ℝ) ^ j * ∫ ω in volterraSlice j a b r, Kp (r, ω) * fLp ω) =ᵐ[volume.restrict
        (volterraSlice j a b p)]
      fun r ↦ K (r, r) * (T fLp + fLp) r := by
    have hae_T := coeFn_volterraTriangleIntegralCLM_continuous hj a b hN₀ fLp
    have hae_add := Lp.coeFn_add (T fLp) fLp
    filter_upwards [ae_restrict_mem (measurableSet_volterraSlice j a b p),
      (hae_T.mono fun _ h ↦ h).filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl)),
      (hae_add.mono fun _ h ↦ h).filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))]
      with r hr hTr hadd
    have hr_Icc : r ∈ Icc a b := hsub hr
    have hKrr : K (r, r) ≠ 0 := hdiag r hr_Icc
    have hj_sq : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by
      rcases hj with rfl | rfl <;> norm_num
    have hpull : (-1 : ℝ) ^ j * ∫ ω in volterraSlice j a b r, Kp (r, ω) * fLp ω =
        K (r, r) * ∫ ω in volterraSlice j a b r, N₀ (r, ω) * fLp ω := by
      have hcongr : ∫ ω in volterraSlice j a b r, N₀ (r, ω) * fLp ω =
          ((-1 : ℝ) ^ j / K (r, r)) * ∫ ω in volterraSlice j a b r, Kp (r, ω) * fLp ω := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun (measurableSet_volterraSlice j a b r) fun ω _ ↦ ?_
        simp only [N₀, normalizedVolterraKernel_zero]
        ring
      rw [hcongr]
      calc (-1 : ℝ) ^ j * ∫ ω in volterraSlice j a b r, Kp (r, ω) * fLp ω
          = (K (r, r) * ((-1 : ℝ) ^ j / K (r, r))) *
              ((-1 : ℝ) ^ j * ((-1 : ℝ) ^ j *
                ∫ ω in volterraSlice j a b r, Kp (r, ω) * fLp ω)) := by
            rw [mul_div_cancel₀ _ hKrr, ← mul_assoc, hj_sq, one_mul]
        _ = K (r, r) * (((-1 : ℝ) ^ j / K (r, r)) *
              ∫ ω in volterraSlice j a b r, Kp (r, ω) * fLp ω) := by
            rcases hj with rfl | rfl <;> ring
    rw [Pi.add_apply] at hadd
    rw [hpull, hadd, hTr]
    ring
  rw [weaklySingularVolterra_zero_eq_antideriv_of_hasDerivWithinAt hj hab hK hKp hd
    (Lp.memLp fLp) hp]
  exact setIntegral_congr_ae (measurableSet_volterraSlice j a b p)
    ((ae_restrict_iff' (measurableSet_volterraSlice j a b p)).mp h_ae_sum)

/-- Tricomi second-kind reduction (`β = 0`, explicit derivative `Kp`): if `f ∈ L^2([a, b])` and
`weaklySingularVolterra j a b 0 K f` agrees a.e. on `[a, b]` with the slicewise antiderivative of
`r ↦ K (r, r) * rhs r` (`rhs ∈ L^2([a, b])`), then `f` solves `T_{N₀} f + f = rhs` in
`L^2([a, b])`. -/
theorem weaklySingularVolterra_tricomi_reduction_zero_of_hasDerivWithinAt {j : ℕ}
    (hj : j = 0 ∨ j = 1) {a b : ℝ} (hab : a ≤ b) {K Kp : ℝ × ℝ → ℝ}
    (hK : ContinuousOn K (volterraTriangle j a b))
    (hKp : ContinuousOn Kp (volterraTriangle j a b))
    (hd : ∀ p ω, (p, ω) ∈ volterraOffDiag j a b →
      HasDerivWithinAt (fun r ↦ K (r, ω)) (Kp (p, ω)) (volterraOpenPSlice j a b ω) p)
    (hdiag : ∀ p ∈ Icc a b, K (p, p) ≠ 0) {f rhs : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Icc a b)))
    (hrhs : MemLp rhs 2 (volume.restrict (Icc a b)))
    (hantideriv : weaklySingularVolterra j a b 0 K f =ᵐ[volume.restrict (Icc a b)]
      fun p ↦ ∫ r in volterraSlice j a b p, K (r, r) * rhs r) :
    volterraTriangleIntegralCLM hj a b
        (continuousVolterraKernelL2 j a b (normalizedVolterraKernel j 0 K Kp)
          (continuousOn_normalizedVolterraKernel_zero hj hK hKp hdiag))
        (hf.toLp f) + hf.toLp f =
      hrhs.toLp rhs := by
  let μ : Measure ℝ := volume.restrict (Icc a b)
  let N₀ := normalizedVolterraKernel j 0 K Kp
  let hN₀ := continuousOn_normalizedVolterraKernel_zero hj hK hKp hdiag
  let T := volterraTriangleIntegralCLM hj a b (continuousVolterraKernelL2 j a b N₀ hN₀)
  let fLp := hf.toLp f
  let rhsLp := hrhs.toLp rhs
  let diffLp := (T fLp + fLp) - rhsLp
  have : Fact (μ univ < ⊤) := ⟨by simp [μ]⟩
  have hdiag_cont : ContinuousOn (fun r ↦ K (r, r)) (Icc a b) :=
    hK.comp (continuous_id.prodMk continuous_id).continuousOn fun r hr ↦
      diag_mem_volterraTriangle hj hr
  have hdiff_int : IntegrableOn (fun r ↦ K (r, r) * diffLp r) (Icc a b) volume := by
    have hdiff_L1 : IntegrableOn diffLp (Icc a b) volume :=
      memLp_one_iff_integrable.mp
        ((Lp.memLp diffLp).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2))
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hdiag_cont
    exact hdiff_L1.bdd_mul (hdiag_cont.aestronglyMeasurable measurableSet_Icc)
      ((ae_restrict_mem measurableSet_Icc).mono fun r hr ↦ hM r hr)
  have hrhs_L1 : IntegrableOn rhs (Icc a b) volume :=
    memLp_one_iff_integrable.mp (hrhs.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2))
  have hrhsLp_L1 : IntegrableOn rhsLp (Icc a b) volume :=
    memLp_one_iff_integrable.mp
      ((Lp.memLp rhsLp).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2))
  have hsum_L1 : IntegrableOn (fun r ↦ K (r, r) * (T fLp + fLp) r) (Icc a b) volume := by
    have hL1 : IntegrableOn (T fLp + fLp) (Icc a b) volume :=
      memLp_one_iff_integrable.mp
        ((Lp.memLp (T fLp + fLp)).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2))
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hdiag_cont
    exact hL1.bdd_mul (hdiag_cont.aestronglyMeasurable measurableSet_Icc)
      ((ae_restrict_mem measurableSet_Icc).mono fun r hr ↦ hM r hr)
  have hKrhs_L1 : IntegrableOn (fun r ↦ K (r, r) * rhsLp r) (Icc a b) volume := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hdiag_cont
    exact hrhsLp_L1.bdd_mul (hdiag_cont.aestronglyMeasurable measurableSet_Icc)
      ((ae_restrict_mem measurableSet_Icc).mono fun r hr ↦ hM r hr)
  have hslice_ae_zero :
      (fun p ↦ ∫ r in volterraSlice j a b p, K (r, r) * diffLp r) =ᵐ[μ] 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hantideriv] with p hp hp_anti
    have hsub := volterraSlice_subset_Icc hj hp
    have hcongr_f : weaklySingularVolterra j a b 0 K f p =
        weaklySingularVolterra j a b 0 K fLp p :=
      weaklySingularVolterra_congr_ae hj 0 K hf.coeFn_toLp.symm hp
    have hcongr_rhs : ∫ r in volterraSlice j a b p, K (r, r) * rhs r =
        ∫ r in volterraSlice j a b p, K (r, r) * rhsLp r := by
      refine setIntegral_congr_ae (measurableSet_volterraSlice j a b p) ?_
      filter_upwards [ae_imp_of_ae_restrict hrhs.coeFn_toLp.symm] with r hr hmem
      rw [hr (hsub hmem)]
    have heq_p : ∫ r in volterraSlice j a b p, K (r, r) * (T fLp + fLp) r =
        ∫ r in volterraSlice j a b p, K (r, r) * rhsLp r := by
      rw [← weaklySingularVolterra_zero_eq_antideriv_normalized hj hab hK hKp hd hdiag fLp hp,
        ← hcongr_f, hp_anti, hcongr_rhs]
    have hsplit : (fun r ↦ K (r, r) * diffLp r) =ᵐ[volume.restrict (volterraSlice j a b p)]
        fun r ↦ K (r, r) * (T fLp + fLp) r - K (r, r) * rhsLp r := by
      filter_upwards [(Lp.coeFn_sub (T fLp + fLp) rhsLp).filter_mono
        (ae_mono (Measure.restrict_mono hsub le_rfl))] with r hr
      simp only [diffLp, hr, Pi.sub_apply, mul_sub]
    rw [setIntegral_congr_ae (measurableSet_volterraSlice j a b p)
      ((ae_restrict_iff' (measurableSet_volterraSlice j a b p)).mp hsplit),
      integral_sub (hsum_L1.mono_set hsub) (hKrhs_L1.mono_set hsub), heq_p, sub_self,
      Pi.zero_apply]
  have hKdiff_ae : (fun r ↦ K (r, r) * diffLp r) =ᵐ[μ] 0 :=
    ae_eq_zero_of_ae_setIntegral_volterraSlice_eq_zero hj hdiff_int hslice_ae_zero
  rw [← sub_eq_zero, Lp.ext_iff]
  filter_upwards [ae_restrict_mem measurableSet_Icc, hKdiff_ae,
    Lp.coeFn_zero ℝ 2 μ] with r hr hKr h0
  rw [h0]
  exact (mul_eq_zero.mp hKr).resolve_left (hdiag r hr)

/-- Tricomi second-kind reduction (`β = 0`): if `f ∈ L^2([a, b])` and
`weaklySingularVolterra j a b 0 K f` agrees a.e. on `[a, b]` with the slicewise antiderivative of
`r ↦ K (r, r) * rhs r` (`rhs ∈ L^2([a, b])`), then `f` solves `T_{N₀} f + f = rhs` in
`L^2([a, b])`. -/
theorem weaklySingularVolterra_tricomi_reduction_zero {j : ℕ} (hj : j = 0 ∨ j = 1) {a b : ℝ}
    (hab : a ≤ b) {K : ℝ × ℝ → ℝ} (hK : HasContinuousFstDerivOnVolterra j a b K)
    (hdiag : ∀ p ∈ Icc a b, K (p, p) ≠ 0) {f rhs : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Icc a b)))
    (hrhs : MemLp rhs 2 (volume.restrict (Icc a b)))
    (hantideriv : weaklySingularVolterra j a b 0 K f =ᵐ[volume.restrict (Icc a b)]
      fun p ↦ ∫ r in volterraSlice j a b p, K (r, r) * rhs r) :
    volterraTriangleIntegralCLM hj a b
        (continuousVolterraKernelL2 j a b
          (normalizedVolterraKernel j 0 K (volterraFstDeriv j a b K hK))
          (continuousOn_normalizedVolterraKernel hj le_rfl zero_lt_one hK hdiag))
        (hf.toLp f) + hf.toLp f =
      hrhs.toLp rhs :=
  weaklySingularVolterra_tricomi_reduction_zero_of_hasDerivWithinAt hj hab hK.continuousOn
    (volterraFstDeriv_continuousOn hK) (fun _ _ hpω ↦ volterraFstDeriv_hasDerivWithinAt hK hpω)
    hdiag hf hrhs hantideriv

/-- Tricomi second-kind reduction (`β ∈ (0, 1)`): if `f ∈ L^2([a, b])`,
`weaklySingularVolterra j a b β K f =ᵐ[Icc a b] g`, and `abelTransform j a b β g` agrees a.e. on
`[a, b]` with the slicewise antiderivative of `r ↦ abelTransformKernel β K (r, r) * rhs r`
(`rhs ∈ L^2([a, b])`), then `f` solves `T_{N_β} f + f = rhs` in `L^2([a, b])`. -/
theorem weaklySingularVolterra_tricomi_reduction_pos {j : ℕ} (hj : j = 0 ∨ j = 1) {a b β : ℝ}
    (hab : a ≤ b) (hβ0 : 0 < β) (hβ1 : β < 1) {K : ℝ × ℝ → ℝ}
    (hK : HasContinuousFstDerivOnVolterra j a b K) (hdiag : ∀ p ∈ Icc a b, K (p, p) ≠ 0)
    {f g rhs : ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (Icc a b)))
    (hrhs : MemLp rhs 2 (volume.restrict (Icc a b)))
    (hg : weaklySingularVolterra j a b β K f =ᵐ[volume.restrict (Icc a b)] g)
    (hantideriv : abelTransform j a b β g =ᵐ[volume.restrict (Icc a b)]
      fun p ↦ ∫ r in volterraSlice j a b p, abelTransformKernel β K (r, r) * rhs r) :
    volterraTriangleIntegralCLM hj a b
        (continuousVolterraKernelL2 j a b
          (normalizedVolterraKernel j β K (volterraFstDeriv j a b K hK))
          (continuousOn_normalizedVolterraKernel hj hβ0.le hβ1 hK hdiag))
        (hf.toLp f) + hf.toLp f =
      hrhs.toLp rhs := by
  let Kp := volterraFstDeriv j a b K hK
  obtain ⟨hL, hLp, hL_hd⟩ := continuousOn_abelTransformKernel_and_deriv hj hβ0 hβ1 hK
  have hLdiag : ∀ p ∈ Icc a b, abelTransformKernel β K (p, p) ≠ 0 := fun p hp ↦
    abelTransformKernel_diag_ne_zero hβ0 hβ1 (hdiag p hp)
  have hanti_L : weaklySingularVolterra j a b 0 (abelTransformKernel β K) f =ᵐ[volume.restrict
      (Icc a b)]
      fun p ↦ ∫ r in volterraSlice j a b p, abelTransformKernel β K (r, r) * rhs r := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hantideriv] with p hp hp_anti
    have h1 := abelTransform_weaklySingularVolterra_eq hj hβ0 hβ1 hp hK.continuousOn hf
    have h2 := abelTransform_congr_ae hj β hg hp
    rw [weaklySingularVolterra_zero_beta, ← h1, h2, hp_anti]
  have hred := weaklySingularVolterra_tricomi_reduction_zero_of_hasDerivWithinAt hj hab hL hLp hL_hd
    hLdiag hf hrhs hanti_L
  have hker : (continuousVolterraKernelL2 j a b
        (normalizedVolterraKernel j 0 (abelTransformKernel β K) (abelTransformKernelDeriv β Kp))
        (continuousOn_normalizedVolterraKernel_zero hj hL hLp hLdiag)) =
      continuousVolterraKernelL2 j a b (normalizedVolterraKernel j β K Kp)
        (continuousOn_normalizedVolterraKernel hj hβ0.le hβ1 hK hdiag) :=
    continuousVolterraKernelL2_congr _ _ (normalizedVolterraKernel_pos_eq_zero j hβ0.ne' K Kp).symm
  rwa [← hker]

/-! ### 4. Theorem 3.1: uniqueness, Neumann series, Abel injectivity, and solvability -/

/-- **Theorem 3.1 (`\label{weak_volt_thm}`, uniqueness)**: for `j = 0` or `j = 1`, `a ≤ b`,
`β ∈ [0, 1)`, a kernel `K` satisfying `HasContinuousFstDerivOnVolterra j a b K` with
`K (p, p) ≠ 0` on `[a, b]`, if `weaklySingularVolterra j a b β K f₁` and
`weaklySingularVolterra j a b β K f₂` agree almost everywhere on `[a, b]` for
`f₁, f₂ ∈ L^2([a, b])`, then `f₁ = f₂` almost everywhere on `[a, b]`. -/
theorem weaklySingularVolterra_injective_ae {j : ℕ} (hj : j = 0 ∨ j = 1) {a b β : ℝ}
    (hab : a ≤ b) (hβ0 : 0 ≤ β) (hβ1 : β < 1) {K : ℝ × ℝ → ℝ}
    (hK : HasContinuousFstDerivOnVolterra j a b K) (hdiag : ∀ p ∈ Icc a b, K (p, p) ≠ 0)
    {f₁ f₂ : ℝ → ℝ} (hf₁ : MemLp f₁ 2 (volume.restrict (Icc a b)))
    (hf₂ : MemLp f₂ 2 (volume.restrict (Icc a b)))
    (heq : weaklySingularVolterra j a b β K f₁ =ᵐ[volume.restrict (Icc a b)]
      weaklySingularVolterra j a b β K f₂) :
    f₁ =ᵐ[volume.restrict (Icc a b)] f₂ := by
  let μ : Measure ℝ := volume.restrict (Icc a b)
  let f : ℝ → ℝ := f₁ - f₂
  have hf : MemLp f 2 μ := hf₁.sub hf₂
  have hf_zero : weaklySingularVolterra j a b β K f =ᵐ[μ] 0 := by
    filter_upwards [weaklySingularVolterra_sub_ae hj hab hβ1 hK.continuousOn hf₁ hf₂, heq]
      with p hp_sub hp_eq
    simp only [f, hp_sub, Pi.sub_apply, hp_eq, sub_self, Pi.zero_apply]
  have h0_mem : MemLp (0 : ℝ → ℝ) 2 μ := MemLp.zero
  let N_L2 := continuousVolterraKernelL2 j a b
    (normalizedVolterraKernel j β K (volterraFstDeriv j a b K hK))
    (continuousOn_normalizedVolterraKernel hj hβ0 hβ1 hK hdiag)
  have hsol : volterraTriangleIntegralCLM hj a b N_L2 (hf.toLp f) + hf.toLp f = 0 := by
    have h0_toLp : h0_mem.toLp (0 : ℝ → ℝ) = 0 := MemLp.toLp_zero _
    rcases eq_or_lt_of_le hβ0 with rfl | hβ_pos
    · have hanti : weaklySingularVolterra j a b 0 K f =ᵐ[μ]
          fun p ↦ ∫ r in volterraSlice j a b p, K (r, r) * (0 : ℝ) := by
        simpa only [mul_zero, integral_zero] using
          (show weaklySingularVolterra j a b 0 K f =ᵐ[μ] fun _ ↦ (0 : ℝ) from hf_zero)
      simpa only [h0_toLp] using
        weaklySingularVolterra_tricomi_reduction_zero hj hab hK hdiag hf h0_mem hanti
    · have hanti : abelTransform j a b β (0 : ℝ → ℝ) =ᵐ[μ]
          fun p ↦ ∫ r in volterraSlice j a b p, abelTransformKernel β K (r, r) * (0 : ℝ) :=
        ae_of_all _ fun p ↦ by simp [abelTransform_apply]
      simpa only [h0_toLp] using
        weaklySingularVolterra_tricomi_reduction_pos hj hab hβ_pos hβ1 hK hdiag hf h0_mem
          hf_zero hanti
  have hzero_Lp : hf.toLp f = 0 := by
    refine (tricomi_existsUnique_volterra_second_kind hj N_L2 0).unique hsol ?_
    rw [map_zero, zero_add]
  have hf_ae : f =ᵐ[μ] 0 := hf.coeFn_toLp.symm.trans (hzero_Lp ▸ Lp.coeFn_zero ℝ 2 μ)
  filter_upwards [hf_ae] with x hx
  exact sub_eq_zero.mp hx

/-- Pointwise-on-`Icc` uniqueness corollary of `weaklySingularVolterra_injective_ae`. -/
theorem weaklySingularVolterra_injective_of_eqOn {j : ℕ} (hj : j = 0 ∨ j = 1) {a b β : ℝ}
    (hab : a ≤ b) (hβ0 : 0 ≤ β) (hβ1 : β < 1) {K : ℝ × ℝ → ℝ}
    (hK : HasContinuousFstDerivOnVolterra j a b K) (hdiag : ∀ p ∈ Icc a b, K (p, p) ≠ 0)
    {f₁ f₂ : ℝ → ℝ} (hf₁ : MemLp f₁ 2 (volume.restrict (Icc a b)))
    (hf₂ : MemLp f₂ 2 (volume.restrict (Icc a b)))
    (heq : EqOn (weaklySingularVolterra j a b β K f₁) (weaklySingularVolterra j a b β K f₂)
      (Icc a b)) :
    f₁ =ᵐ[volume.restrict (Icc a b)] f₂ :=
  weaklySingularVolterra_injective_ae hj hab hβ0 hβ1 hK hdiag hf₁ hf₂
    ((ae_restrict_mem measurableSet_Icc).mono heq)

/-- **Theorem 3.1 (`\label{weak_volt_thm}`, explicit Neumann-series inversion)**: if
`weaklySingularVolterra j a b β K f =ᵐ[Icc a b] g` and `rhs ∈ L^2([a, b])` is the normalized
slice derivative of `g` (when `β = 0`) or of `abelTransform j a b β g` (when `β ∈ (0, 1)`), then
`f` equals Tricomi's unconditionally convergent alternating Neumann series
`∑' m : ℕ, (-1 : ℝ) ^ m • (T_{N_β} ^ m) rhs` in `L^2([a, b])`. -/
theorem weaklySingularVolterra_eq_neumann_tsum {j : ℕ} (hj : j = 0 ∨ j = 1) {a b β : ℝ}
    (hab : a ≤ b) (hβ0 : 0 ≤ β) (hβ1 : β < 1) {K : ℝ × ℝ → ℝ}
    (hK : HasContinuousFstDerivOnVolterra j a b K) (hdiag : ∀ p ∈ Icc a b, K (p, p) ≠ 0)
    {f g rhs : ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (Icc a b)))
    (hrhs : MemLp rhs 2 (volume.restrict (Icc a b)))
    (hg : g =ᵐ[volume.restrict (Icc a b)] weaklySingularVolterra j a b β K f)
    (hantideriv : (if β = 0 then g else abelTransform j a b β g) =ᵐ[volume.restrict (Icc a b)]
      fun p ↦ ∫ r in volterraSlice j a b p,
        (if β = 0 then K (r, r) else abelTransformKernel β K (r, r)) * rhs r) :
    hf.toLp f = ∑' m : ℕ, (-1 : ℝ) ^ m •
      ((volterraTriangleIntegralCLM hj a b
        (continuousVolterraKernelL2 j a b
          (normalizedVolterraKernel j β K (volterraFstDeriv j a b K hK))
          (continuousOn_normalizedVolterraKernel hj hβ0 hβ1 hK hdiag))) ^ m)
      (hrhs.toLp rhs) := by
  let N_L2 := continuousVolterraKernelL2 j a b
    (normalizedVolterraKernel j β K (volterraFstDeriv j a b K hK))
    (continuousOn_normalizedVolterraKernel hj hβ0 hβ1 hK hdiag)
  rw [← tricomi_volterra_second_kind_iff_eq_tsum hj N_L2]
  rcases eq_or_lt_of_le hβ0 with rfl | hβ_pos
  · simp only [↓reduceIte] at hantideriv
    exact weaklySingularVolterra_tricomi_reduction_zero hj hab hK hdiag hf hrhs
      (hg.symm.trans hantideriv)
  · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hβ_pos.ne'] at hantideriv
    exact weaklySingularVolterra_tricomi_reduction_pos hj hab hβ_pos hβ1 hK hdiag hf hrhs
      hg.symm hantideriv

/-- **Injectivity of the Abel smoothing transform** on `L^2([a, b])` for `β ∈ (0, 1]`, obtained by
applying `weaklySingularVolterra_injective_ae` with constant kernel `K ≡ 1` and exponent
`1 - β ∈ [0, 1)`. -/
theorem abelTransform_injective_ae {j : ℕ} (hj : j = 0 ∨ j = 1) {a b β : ℝ} (hab : a ≤ b)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) {g₁ g₂ : ℝ → ℝ}
    (hg₁ : MemLp g₁ 2 (volume.restrict (Icc a b)))
    (hg₂ : MemLp g₂ 2 (volume.restrict (Icc a b)))
    (heq : abelTransform j a b β g₁ =ᵐ[volume.restrict (Icc a b)] abelTransform j a b β g₂) :
    g₁ =ᵐ[volume.restrict (Icc a b)] g₂ := by
  have hK : HasContinuousFstDerivOnVolterra j a b (fun _ : ℝ × ℝ ↦ (1 : ℝ)) :=
    HasContinuousFstDerivOnVolterra.of_hasDerivAt continuousOn_const continuousOn_const
      fun _ _ _ ↦ hasDerivAt_const _ (1 : ℝ)
  have hdiag : ∀ p ∈ Icc a b, (1 : ℝ) ≠ 0 := fun _ _ ↦ one_ne_zero
  rw [abelTransform_def, abelTransform_def] at heq
  exact weaklySingularVolterra_injective_ae hj hab (sub_nonneg.mpr hβ1) (sub_lt_self 1 hβ0) hK
    hdiag hg₁ hg₂ heq

/-- **Neumann series solves the weakly singular Volterra equation** on the antiderivative range:
for `β ∈ [0, 1)` and `g, rhs ∈ L^2([a, b])` satisfying the smoothed antiderivative condition,
Tricomi's alternating Neumann series solves `weaklySingularVolterra j a b β K f =ᵐ[Icc a b] g`. -/
theorem weaklySingularVolterra_neumann_tsum_solves {j : ℕ} (hj : j = 0 ∨ j = 1) {a b β : ℝ}
    (hab : a ≤ b) (hβ0 : 0 ≤ β) (hβ1 : β < 1) {K : ℝ × ℝ → ℝ}
    (hK : HasContinuousFstDerivOnVolterra j a b K) (hdiag : ∀ p ∈ Icc a b, K (p, p) ≠ 0)
    {g rhs : ℝ → ℝ} (hg : MemLp g 2 (volume.restrict (Icc a b)))
    (hrhs : MemLp rhs 2 (volume.restrict (Icc a b)))
    (hantideriv : (if β = 0 then g else abelTransform j a b β g) =ᵐ[volume.restrict (Icc a b)]
      fun p ↦ ∫ r in volterraSlice j a b p,
        (if β = 0 then K (r, r) else abelTransformKernel β K (r, r)) * rhs r) :
    weaklySingularVolterra j a b β K
        ((∑' m : ℕ, (-1 : ℝ) ^ m •
          ((volterraTriangleIntegralCLM hj a b
            (continuousVolterraKernelL2 j a b
              (normalizedVolterraKernel j β K (volterraFstDeriv j a b K hK))
              (continuousOn_normalizedVolterraKernel hj hβ0 hβ1 hK hdiag))) ^ m)
          (hrhs.toLp rhs) : Lp ℝ 2 (volume.restrict (Icc a b))) : ℝ → ℝ) =ᵐ[volume.restrict
        (Icc a b)] g := by
  let μ : Measure ℝ := volume.restrict (Icc a b)
  let N_L2 := continuousVolterraKernelL2 j a b
    (normalizedVolterraKernel j β K (volterraFstDeriv j a b K hK))
    (continuousOn_normalizedVolterraKernel hj hβ0 hβ1 hK hdiag)
  let fLp : Lp ℝ 2 μ :=
    ∑' m : ℕ, (-1 : ℝ) ^ m • ((volterraTriangleIntegralCLM hj a b N_L2) ^ m) (hrhs.toLp rhs)
  have hfLp_eq : volterraTriangleIntegralCLM hj a b N_L2 fLp + fLp = hrhs.toLp rhs :=
    (tricomi_volterra_second_kind_iff_eq_tsum hj N_L2).mpr rfl
  change weaklySingularVolterra j a b β K (fLp : ℝ → ℝ) =ᵐ[μ] g
  rcases eq_or_lt_of_le hβ0 with rfl | hβ_pos
  · simp only [↓reduceIte] at hantideriv
    have hpt : ∀ p ∈ Icc a b, weaklySingularVolterra j a b 0 K fLp p =
        ∫ r in volterraSlice j a b p, K (r, r) * rhs r := by
      intro p hp
      have hnorm := weaklySingularVolterra_zero_eq_antideriv_normalized hj hab hK.continuousOn
        (volterraFstDeriv_continuousOn hK) (fun _ _ hpω ↦ volterraFstDeriv_hasDerivWithinAt hK hpω)
        hdiag fLp hp
      have hker : continuousVolterraKernelL2 j a b
            (normalizedVolterraKernel j 0 K (volterraFstDeriv j a b K hK))
            (continuousOn_normalizedVolterraKernel_zero hj hK.continuousOn
              (volterraFstDeriv_continuousOn hK) hdiag) = N_L2 := rfl
      rw [hker, hfLp_eq] at hnorm
      rw [hnorm]
      refine setIntegral_congr_ae (measurableSet_volterraSlice j a b p) ?_
      filter_upwards [ae_imp_of_ae_restrict hrhs.coeFn_toLp] with r hr hmem
      rw [hr (volterraSlice_subset_Icc hj hp hmem)]
    filter_upwards [ae_restrict_mem measurableSet_Icc, hantideriv] with p hp hp_anti
    rw [hpt p hp, hp_anti]
  · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hβ_pos.ne'] at hantideriv
    obtain ⟨hL, hLp, hL_hd⟩ := continuousOn_abelTransformKernel_and_deriv hj hβ_pos hβ1 hK
    have hLdiag : ∀ p ∈ Icc a b, abelTransformKernel β K (p, p) ≠ 0 := fun p hp ↦
      abelTransformKernel_diag_ne_zero hβ_pos hβ1 (hdiag p hp)
    have hker : continuousVolterraKernelL2 j a b
          (normalizedVolterraKernel j 0 (abelTransformKernel β K)
            (abelTransformKernelDeriv β (volterraFstDeriv j a b K hK)))
          (continuousOn_normalizedVolterraKernel_zero hj hL hLp hLdiag) = N_L2 :=
      continuousVolterraKernelL2_congr _ _
        (normalizedVolterraKernel_pos_eq_zero j hβ_pos.ne' K (volterraFstDeriv j a b K hK)).symm
    have habel_eq : abelTransform j a b β (weaklySingularVolterra j a b β K fLp) =ᵐ[μ]
        abelTransform j a b β g := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, hantideriv] with p hp hp_anti
      rw [abelTransform_weaklySingularVolterra_eq hj hβ_pos hβ1 hp hK.continuousOn
          (Lp.memLp fLp),
        ← weaklySingularVolterra_zero_beta j a b (abelTransformKernel β K) fLp p]
      have hnorm := weaklySingularVolterra_zero_eq_antideriv_normalized hj hab hL hLp hL_hd
        hLdiag fLp hp
      rw [hker, hfLp_eq] at hnorm
      rw [hnorm, hp_anti]
      refine setIntegral_congr_ae (measurableSet_volterraSlice j a b p) ?_
      filter_upwards [ae_imp_of_ae_restrict hrhs.coeFn_toLp] with r hr hmem
      rw [hr (volterraSlice_subset_Icc hj hp hmem)]
    have hmem_lhs : MemLp (weaklySingularVolterra j a b β K fLp) 2 μ :=
      (memLp_weaklySingularVolterra hj hab hβ1 hK.continuousOn (Lp.memLp fLp)).2
    exact abelTransform_injective_ae hj hab hβ_pos hβ1.le hmem_lhs hg habel_eq

/-- **Theorem 3.1 (`\label{weak_volt_thm}`, existence and uniqueness on the antiderivative
range)**: for `j = 0` or `j = 1`, `a ≤ b`, `β ∈ [0, 1)`, `K` satisfying
`HasContinuousFstDerivOnVolterra j a b K` and `K (p, p) ≠ 0` on `[a, b]`, if `g ∈ L^2([a, b])`
has `g` (`β = 0`) or `abelTransform j a b β g` (`β ∈ (0, 1)`) equal a.e. to the
`volterraSlice`-antiderivative of `c_β(r) * rhs r` for some `rhs ∈ L^2([a, b])`, then there exists
a unique `f ∈ L^2([a, b])` solving `weaklySingularVolterra j a b β K f =ᵐ[Icc a b] g`. -/
theorem weaklySingularVolterra_existsUnique_of_antideriv {j : ℕ} (hj : j = 0 ∨ j = 1)
    {a b β : ℝ} (hab : a ≤ b) (hβ0 : 0 ≤ β) (hβ1 : β < 1) {K : ℝ × ℝ → ℝ}
    (hK : HasContinuousFstDerivOnVolterra j a b K) (hdiag : ∀ p ∈ Icc a b, K (p, p) ≠ 0)
    {g rhs : ℝ → ℝ} (hg : MemLp g 2 (volume.restrict (Icc a b)))
    (hrhs : MemLp rhs 2 (volume.restrict (Icc a b)))
    (hantideriv : (if β = 0 then g else abelTransform j a b β g) =ᵐ[volume.restrict (Icc a b)]
      fun p ↦ ∫ r in volterraSlice j a b p,
        (if β = 0 then K (r, r) else abelTransformKernel β K (r, r)) * rhs r) :
    ∃! f : Lp ℝ 2 (volume.restrict (Icc a b)),
      weaklySingularVolterra j a b β K f =ᵐ[volume.restrict (Icc a b)] g := by
  let N_L2 := continuousVolterraKernelL2 j a b
    (normalizedVolterraKernel j β K (volterraFstDeriv j a b K hK))
    (continuousOn_normalizedVolterraKernel hj hβ0 hβ1 hK hdiag)
  let f₀ : Lp ℝ 2 (volume.restrict (Icc a b)) :=
    ∑' m : ℕ, (-1 : ℝ) ^ m • ((volterraTriangleIntegralCLM hj a b N_L2) ^ m) (hrhs.toLp rhs)
  have hf₀ : weaklySingularVolterra j a b β K f₀ =ᵐ[volume.restrict (Icc a b)] g :=
    weaklySingularVolterra_neumann_tsum_solves hj hab hβ0 hβ1 hK hdiag hg hrhs hantideriv
  refine ⟨f₀, hf₀, fun f hf ↦ ?_⟩
  rw [Lp.ext_iff]
  exact weaklySingularVolterra_injective_ae hj hab hβ0 hβ1 hK hdiag (Lp.memLp f) (Lp.memLp f₀)
    (hf.trans hf₀.symm)

/-- Range erratum counterexample for the weakly singular Volterra equation: even under all
hypotheses (`j = 0`, `a = 0`, `b = 1`, `β = 0`, `K ≡ 1`), `weaklySingularVolterra` is not
surjective onto `L^2([0, 1])`: `g ≡ 1` lies in `L^2([0, 1])`, yet there exists no `f ∈ L^2([0, 1])`
with `weaklySingularVolterra 0 0 1 0 (fun _ ↦ 1) f =ᵐ[Icc 0 1] 1`. -/
theorem weaklySingularVolterra_not_surjective_L2 :
    HasContinuousFstDerivOnVolterra 0 0 1 (fun _ : ℝ × ℝ ↦ (1 : ℝ)) ∧
    (∀ p ∈ Icc (0 : ℝ) 1, (1 : ℝ) ≠ 0) ∧
    MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 (volume.restrict (Icc (0 : ℝ) 1)) ∧
    ¬ ∃ f : ℝ → ℝ, MemLp f 2 (volume.restrict (Icc (0 : ℝ) 1)) ∧
      weaklySingularVolterra 0 0 1 0 (fun _ : ℝ × ℝ ↦ (1 : ℝ)) f =ᵐ[volume.restrict
        (Icc (0 : ℝ) 1)] (fun _ ↦ (1 : ℝ)) := by
  refine ⟨HasContinuousFstDerivOnVolterra.of_hasDerivAt continuousOn_const continuousOn_const
      (fun _ _ _ ↦ hasDerivAt_const _ _), fun _ _ ↦ one_ne_zero, ?_, ?_⟩
  · have : Fact ((volume.restrict (Icc (0 : ℝ) 1)) univ < ⊤) := ⟨by simp⟩
    exact memLp_const (1 : ℝ)
  · rintro ⟨f, hf, heq⟩
    have hf1 : IntegrableOn f (Icc (0 : ℝ) 1) volume := by
      have : Fact ((volume.restrict (Icc (0 : ℝ) 1)) univ < ⊤) := ⟨by simp⟩
      exact memLp_one_iff_integrable.mp (hf.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2))
    have hfun : weaklySingularVolterra 0 0 1 0 (fun _ : ℝ × ℝ ↦ (1 : ℝ)) f =
        fun p ↦ ∫ ω in volterraSlice 0 0 1 p, f ω := by
      ext p
      simp [weaklySingularVolterra_apply, weaklySingularKernel_apply]
    have hcont : ContinuousOn (weaklySingularVolterra 0 0 1 0 (fun _ : ℝ × ℝ ↦ (1 : ℝ)) f)
        (Icc (0 : ℝ) 1) := by
      rw [hfun]
      exact continuousOn_setIntegral_volterraSlice (Or.inl rfl) hf1
    have heqOn := eqOn_Icc_of_continuousOn_of_ae_eq (by norm_num : (0 : ℝ) < 1) hcont
      continuousOn_const heq
    have h0 : weaklySingularVolterra 0 0 1 0 (fun _ : ℝ × ℝ ↦ (1 : ℝ)) f 0 = 0 := by
      simp only [hfun, volterraSlice_zero, Icc_self, Measure.restrict_singleton,
        Real.volume_singleton, zero_smul, integral_zero_measure]
    linarith [heqOn ⟨le_rfl, zero_le_one⟩, h0]

end Papers.arxiv_2306_08180

end
end
