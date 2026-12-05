module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan V. Fyodorov, "On the density of complex
   eigenvalues of Wigner reaction matrix in a disordered or chaotic system with absorption",
   arXiv:2308.05682 (v1), https://arxiv.org/abs/2308.05682. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_05682.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Appendix A: Boundary Limit and Polar Delta-Function Cancellation

Formalization of Appendix A of `arXiv:2308.05682v1`: evaluation of the boundary limit
$\lim_{x \to 1^+} (x^2 - 1)\Phi'(x) = -2$ for
$\Phi(x) = \int_{-1}^1 \frac{\mathcal{F}(\lambda, x)}{x - \lambda}\,d\lambda$ with
$\mathcal{F}(\lambda, 1) = 1$, the weak integration-by-parts boundary pairing for
$\mathcal{L}_x[\theta(x - 1)\Phi(x)]$, and the two-dimensional polar coordinate limit showing
that the boundary $\delta(x_1(u, v) - 1)$ singularity cancels the disconnected term
$\delta(u)\delta(v - 1)$.

## Main declarations

- `legendre_boundary_limit`: boundary limit $\lim_{x \to 1^+} (x^2 - 1)\Phi'(x) = -2$.
- `tendsto_mul_sq_sub_one_Φ_zero`: vanishing of $(x^2 - 1)\Phi(x)$ as $x \to 1^+$.
- `legendreDiffOp_ibp`, `tendsto_legendreDiffOp_weak_ibp`,
  `tendsto_legendreDiffOp_weak_ibp_zeroDim`: weak integration-by-parts identity for
  $\mathcal{L}_x$ recovering the boundary contribution $-2 g(1)$ as $a \to 1^+$, instantiated on
  $\mathcal{F}^{(0d)}$.
- `polar_delta_cancellation`: weak convergence of the two-sided Lorentzian boundary family to
  $\frac{1}{2}\delta(u)\delta(v - 1)$.
- `polar_delta_cancellation_one_sided`: half-line normalized version converging weakly to
  $\delta(u)\delta(v - 1)$.

## Source correspondence

- `K-eigenvalues.tex` (`arXiv:2308.05682v1`):
  Appendix A (Eqs. `\ref{denKcontFINA_M=1}`, `\ref{Legendre_dif}`, and `\ref{difftheta1}`).
-/

namespace Papers.arxiv_2308_05682

public section

private lemma integral_inv_sub_sq {x : ℝ} (hx : 1 < x) :
    ∫ lam in (-1 : ℝ)..1, 1 / (x - lam) ^ 2 = 2 / (x ^ 2 - 1) := by
  have hd : ∀ lam ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ 1 / (x - t)) (1 / (x - lam) ^ 2) lam := by
    intro lam hlam
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hlam
    have h1 : HasDerivAt (fun t : ℝ ↦ x - t) (-1) lam := by
      convert (hasDerivAt_const lam x).sub (hasDerivAt_id lam) using 1
      · ext t; simp
      · ring
    simpa [one_div] using h1.fun_inv (by linarith [hlam.2] : x - lam ≠ 0)
  have hint : IntervalIntegrable (fun lam : ℝ ↦ 1 / (x - lam) ^ 2) MeasureTheory.volume (-1) 1 := by
    refine ContinuousOn.intervalIntegrable fun lam hlam ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hlam
    have hxl : (x - lam) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith [hlam.2])
    fun_prop (disch := assumption)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  have hx1 : x - 1 ≠ 0 := by linarith
  have hx2 : x + 1 ≠ 0 := by linarith
  have hx3 : x ^ 2 - 1 ≠ 0 := by nlinarith
  field_simp [hx1, hx2, hx3]; ring

private lemma integral_inv_sub_eq_log {x : ℝ} (hx : 1 < x) :
    ∫ lam in (-1 : ℝ)..1, 1 / (x - lam) = Real.log ((x + 1) / (x - 1)) := by
  have hd : ∀ lam ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ -Real.log (x - t)) (1 / (x - lam)) lam := by
    intro lam hlam
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hlam
    have hxl : x - lam ≠ 0 := by linarith [hlam.2]
    have h1 : HasDerivAt (fun t : ℝ ↦ x - t) (-1) lam := by
      convert (hasDerivAt_const lam x).sub (hasDerivAt_id lam) using 1
      · ext t; simp
      · ring
    have h2 := (Real.hasDerivAt_log hxl).comp lam h1
    simp only [Function.comp_def] at h2
    convert h2.neg using 1
    field_simp [hxl]
  have hint : IntervalIntegrable (fun lam : ℝ ↦ 1 / (x - lam)) MeasureTheory.volume (-1) 1 := by
    refine ContinuousOn.intervalIntegrable fun lam hlam ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hlam
    have hxl : x - lam ≠ 0 := by linarith [hlam.2]
    fun_prop (disch := assumption)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint,
    Real.log_div (by linarith) (by linarith)]
  ring_nf

/-- Sharp boundary limit in Appendix A (`denKcontFINA_M=1`, `difftheta1`): for
$\Phi(x) = \int_{-1}^1 \frac{\mathcal{F}(\lambda, x)}{x - \lambda}\,d\lambda$ with
$\mathcal{F}(1, 1) = 1$, Lipschitz regularity $|\mathcal{F}(\lambda, 1) - 1| \le L(1 - \lambda)$
on $[-1, 1]$, and $\partial_x \mathcal{F}$ continuous on $[-1, 1] \times [1, 2]$,
$\lim_{x \to 1^+} (x^2 - 1)\Phi'(x) = -2$. -/
theorem legendre_boundary_limit_sharp {F Fx : ℝ → ℝ → ℝ}
    (hF_cont : ContinuousOn (Function.uncurry F) (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc 1 2))
    (hFlip : ∃ L : ℝ, ∀ lam ∈ Set.Icc (-1 : ℝ) 1, |F lam 1 - 1| ≤ L * (1 - lam))
    (hFx : ∀ lam ∈ Set.Icc (-1 : ℝ) 1, ∀ x ∈ Set.Ioo 1 2, HasDerivAt (F lam) (Fx lam x) x)
    (hFx_cont : ContinuousOn (Function.uncurry Fx) (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc 1 2)) :
    let Φ : ℝ → ℝ := fun x ↦ ∫ lam in (-1 : ℝ)..1, F lam x / (x - lam)
    Filter.Tendsto (fun x : ℝ ↦ (x ^ 2 - 1) * deriv Φ x)
      (nhdsWithin 1 (Set.Ioi 1)) (nhds (-2)) := by
  intro Φ
  obtain ⟨L₀, hL₀⟩ := hFlip
  set L : ℝ := max L₀ 0
  have hL_nonneg : 0 ≤ L := le_max_right _ _
  have hK : IsCompact (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (1 : ℝ) 2) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨CF0, hCF0⟩ := hK.exists_bound_of_continuousOn hF_cont
  obtain ⟨CFx0, hCFx0⟩ := hK.exists_bound_of_continuousOn hFx_cont
  set CF : ℝ := max CF0 0
  set CFx : ℝ := max CFx0 0
  have hCFx_nonneg : 0 ≤ CFx := le_max_right _ _
  have hF_bd : ∀ lam ∈ Set.Icc (-1 : ℝ) 1, ∀ x ∈ Set.Icc (1 : ℝ) 2, |F lam x| ≤ CF :=
    fun lam hlam x hx ↦ (hCF0 (lam, x) ⟨hlam, hx⟩).trans (le_max_left _ _)
  have hFx_bd : ∀ lam ∈ Set.Icc (-1 : ℝ) 1, ∀ x ∈ Set.Icc (1 : ℝ) 2, |Fx lam x| ≤ CFx :=
    fun lam hlam x hx ↦ (hCFx0 (lam, x) ⟨hlam, hx⟩).trans (le_max_left _ _)
  have hF_lam_cont : ∀ x ∈ Set.Icc (1 : ℝ) 2, ContinuousOn (fun lam ↦ F lam x) (Set.Icc (-1) 1) :=
    fun x hx ↦ hF_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun lam hlam ↦ ⟨hlam, hx⟩)
  have hFx_lam_cont : ∀ x ∈ Set.Icc (1 : ℝ) 2,
      ContinuousOn (fun lam ↦ Fx lam x) (Set.Icc (-1) 1) :=
    fun x hx ↦ hFx_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun lam hlam ↦ ⟨hlam, hx⟩)
  have hderiv_eq : ∀ x ∈ Set.Ioo (1 : ℝ) 2,
      deriv Φ x = ∫ lam in (-1 : ℝ)..1, (Fx lam x * (x - lam) - F lam x) / (x - lam) ^ 2 := by
    intro x₀ hx₀
    let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc (-1 : ℝ) 1)
    have hμ_fin : MeasureTheory.IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
    set δ : ℝ := min (x₀ - 1) (2 - x₀) / 2
    have hδ_pos : 0 < δ := by
      have : 0 < min (x₀ - 1) (2 - x₀) := lt_min (by linarith [hx₀.1]) (by linarith [hx₀.2])
      dsimp [δ]; linarith
    set s : Set ℝ := Set.Ioo (x₀ - δ) (x₀ + δ)
    have hs_mem : s ∈ nhds x₀ := Ioo_mem_nhds (by linarith) (by linarith)
    have hs_sub : ∀ x ∈ s, 1 + δ ≤ x ∧ x ≤ 2 - δ := by
      intro x hx
      have hmin1 : δ ≤ (x₀ - 1) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
      have hmin2 : δ ≤ (2 - x₀) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
      constructor <;> linarith [hx.1, hx.2]
    let G : ℝ → ℝ → ℝ := fun x lam ↦ F lam x / (x - lam)
    let G' : ℝ → ℝ → ℝ := fun x lam ↦ (Fx lam x * (x - lam) - F lam x) / (x - lam) ^ 2
    have hG_cont : ∀ x ∈ s, ContinuousOn (G x) (Set.Icc (-1 : ℝ) 1) := by
      intro x hx
      have hx12 : x ∈ Set.Icc (1 : ℝ) 2 :=
        ⟨by linarith [(hs_sub x hx).1], by linarith [(hs_sub x hx).2]⟩
      exact (hF_lam_cont x hx12).div (continuous_const.sub continuous_id).continuousOn
        (fun lam hlam ↦ by linarith [(hs_sub x hx).1, hlam.2])
    have hG'_cont : ContinuousOn (G' x₀) (Set.Icc (-1 : ℝ) 1) := by
      have hx12 : x₀ ∈ Set.Icc (1 : ℝ) 2 := Set.Ioo_subset_Icc_self hx₀
      exact (((hFx_lam_cont x₀ hx12).mul (continuous_const.sub continuous_id).continuousOn).sub
        (hF_lam_cont x₀ hx12)).div ((continuous_const.sub continuous_id).pow 2).continuousOn
        (fun lam hlam ↦ pow_ne_zero 2 (by linarith [hx₀.1, hlam.2]))
    have hF_meas : ∀ᶠ x in nhds x₀, MeasureTheory.AEStronglyMeasurable (G x) μ :=
      Filter.eventually_of_mem hs_mem fun x hx ↦
        ((hG_cont x hx).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    have hF_int : MeasureTheory.Integrable (G x₀) μ :=
      ((hG_cont x₀ (mem_of_mem_nhds hs_mem)).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    have hF'_meas : MeasureTheory.AEStronglyMeasurable (G' x₀) μ :=
      (hG'_cont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    set B : ℝ := (CFx * 3 + CF) / δ ^ 2
    have h_bound : ∀ᵐ lam ∂μ, ∀ x ∈ s, ‖G' x lam‖ ≤ B := by
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
      refine Filter.Eventually.of_forall fun lam hlam x hx ↦ ?_
      have hlam_icc : lam ∈ Set.Icc (-1 : ℝ) 1 := Set.Ioc_subset_Icc_self hlam
      have hx_icc : x ∈ Set.Icc (1 : ℝ) 2 :=
        ⟨by linarith [(hs_sub x hx).1], by linarith [(hs_sub x hx).2]⟩
      have hxl_lo : δ ≤ x - lam := by linarith [(hs_sub x hx).1, hlam_icc.2]
      have hxl_hi : x - lam ≤ 3 := by linarith [hx_icc.2, hlam_icc.1]
      rw [Real.norm_eq_abs, abs_div, abs_sq]
      have hnum : |Fx lam x * (x - lam) - F lam x| ≤ CFx * 3 + CF := by
        have hxl_pos : 0 < x - lam := lt_of_lt_of_le hδ_pos hxl_lo
        have h1 : |Fx lam x| * |x - lam| ≤ CFx * 3 := by
          rw [abs_of_pos hxl_pos]
          exact (mul_le_mul_of_nonneg_right (hFx_bd lam hlam_icc x hx_icc) hxl_pos.le).trans
            (mul_le_mul_of_nonneg_left hxl_hi hCFx_nonneg)
        calc |Fx lam x * (x - lam) - F lam x|
            ≤ |Fx lam x| * |x - lam| + |F lam x| := by rw [← abs_mul]; exact abs_sub _ _
          _ ≤ CFx * 3 + CF := add_le_add h1 (hF_bd lam hlam_icc x hx_icc)
      exact div_le_div₀ (by positivity) hnum (sq_pos_of_pos hδ_pos)
        (pow_le_pow_left₀ hδ_pos.le hxl_lo 2)
    have h_diff : ∀ᵐ lam ∂μ, ∀ x ∈ s, HasDerivAt (fun t ↦ G t lam) (G' x lam) x := by
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
      refine Filter.Eventually.of_forall fun lam hlam x hx ↦ ?_
      have hlam_icc : lam ∈ Set.Icc (-1 : ℝ) 1 := Set.Ioc_subset_Icc_self hlam
      have hx_ioo : x ∈ Set.Ioo (1 : ℝ) 2 :=
        ⟨by linarith [(hs_sub x hx).1], by linarith [(hs_sub x hx).2]⟩
      have hd := (hFx lam hlam_icc x hx_ioo).div ((hasDerivAt_id x).sub_const lam)
        (by dsimp; linarith [hx_ioo.1, hlam_icc.2])
      convert hd using 1
      · ext t; simp [G]
      · dsimp [G']; ring
    have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_mem hF_meas hF_int
      hF'_meas h_bound (MeasureTheory.integrable_const B) h_diff).2
    have hΦ_eq : Φ = fun x ↦ ∫ lam, G x lam ∂μ := funext fun _ ↦
      intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)
    rw [hΦ_eq, hmain.deriv, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hlip : ∀ lam ∈ Set.Icc (-1 : ℝ) 1, ∀ x ∈ Set.Ioo (1 : ℝ) 2,
      |F lam x - 1| ≤ CFx * (x - 1) + L * (1 - lam) := by
    intro lam hlam x hx
    have hfc : ContinuousOn (F lam) (Set.Icc 1 x) :=
      hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun t ht ↦ ⟨hlam, ⟨ht.1, ht.2.trans hx.2.le⟩⟩)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (F lam) (Fx lam) hx.1 hfc
      (fun t ht ↦ hFx lam hlam t ⟨ht.1, ht.2.trans hx.2⟩)
    rw [eq_div_iff (by linarith [hx.1] : x - 1 ≠ 0)] at hslope
    have hfx1 : |F lam x - F lam 1| ≤ CFx * (x - 1) := by
      rw [← hslope, abs_mul, abs_of_pos (by linarith [hx.1] : 0 < x - 1)]
      exact mul_le_mul_of_nonneg_right
        (hFx_bd lam hlam c ⟨hc.1.le, hc.2.le.trans hx.2.le⟩) (by linarith [hx.1])
    have hflam1 : |F lam 1 - 1| ≤ L * (1 - lam) :=
      (hL₀ lam hlam).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith [hlam.2]))
    calc |F lam x - 1| = |(F lam x - F lam 1) + (F lam 1 - 1)| := by ring_nf
      _ ≤ |F lam x - F lam 1| + |F lam 1 - 1| := abs_add_le _ _
      _ ≤ CFx * (x - 1) + L * (1 - lam) := add_le_add hfx1 hflam1
  have hbound_near : ∀ x ∈ Set.Ioo (1 : ℝ) 2,
      |(x ^ 2 - 1) * deriv Φ x - (-2)| ≤
        2 * (2 * CFx + L) * (x + 1) * Real.sqrt (x + 1) * Real.sqrt (x - 1) := by
    intro x hx
    rw [hderiv_eq x hx]
    have hx12 : x ∈ Set.Icc (1 : ℝ) 2 := Set.Ioo_subset_Icc_self hx
    have hrem_cont : ContinuousOn
        (fun lam : ℝ ↦ (Fx lam x * (x - lam) - (F lam x - 1)) / (x - lam) ^ 2)
        (Set.Icc (-1 : ℝ) 1) :=
      (((hFx_lam_cont x hx12).mul (continuous_const.sub continuous_id).continuousOn).sub
        ((hF_lam_cont x hx12).sub continuousOn_const)).div
        ((continuous_const.sub continuous_id).pow 2).continuousOn
        (fun lam hlam ↦ pow_ne_zero 2 (by linarith [hx.1, hlam.2]))
    have hint2 : IntervalIntegrable
        (fun lam : ℝ ↦ 1 / (x - lam) ^ 2) MeasureTheory.volume (-1) 1 := by
      refine ContinuousOn.intervalIntegrable fun lam hlam ↦ ?_
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hlam
      have hden : (x - lam) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith [hx.1, hlam.2])
      fun_prop (disch := assumption)
    have hsplit : (∫ lam in (-1 : ℝ)..1, (Fx lam x * (x - lam) - F lam x) / (x - lam) ^ 2) =
        (∫ lam in (-1 : ℝ)..1, (Fx lam x * (x - lam) - (F lam x - 1)) / (x - lam) ^ 2) -
          ∫ lam in (-1 : ℝ)..1, 1 / (x - lam) ^ 2 := by
      rw [← intervalIntegral.integral_sub (hrem_cont.intervalIntegrable_of_Icc (by norm_num)) hint2]
      exact intervalIntegral.integral_congr fun lam _ ↦ by ring
    rw [hsplit, integral_inv_sub_sq hx.1]
    have hxsq : x ^ 2 - 1 ≠ 0 := by nlinarith [hx.1]
    have hrew : (x ^ 2 - 1) *
        ((∫ lam in (-1 : ℝ)..1, (Fx lam x * (x - lam) - (F lam x - 1)) / (x - lam) ^ 2) -
          2 / (x ^ 2 - 1)) - (-2) =
        (x ^ 2 - 1) *
          ∫ lam in (-1 : ℝ)..1, (Fx lam x * (x - lam) - (F lam x - 1)) / (x - lam) ^ 2 := by
      field_simp [hxsq]; ring
    rw [hrew, abs_mul, abs_of_pos (by nlinarith [hx.1] : 0 < x ^ 2 - 1)]
    have hint_le : |∫ lam in (-1 : ℝ)..1,
        (Fx lam x * (x - lam) - (F lam x - 1)) / (x - lam) ^ 2| ≤
        (2 * CFx + L) * ∫ lam in (-1 : ℝ)..1, 1 / (x - lam) := by
      rw [← intervalIntegral.integral_const_mul]
      refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num : (-1 : ℝ) ≤ 1)).trans ?_
      refine intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
        (hrem_cont.abs.intervalIntegrable_of_Icc (by norm_num)) ?_ fun lam hlam ↦ ?_
      · refine ContinuousOn.intervalIntegrable fun lam hlam ↦ ?_
        rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hlam
        have hden : x - lam ≠ 0 := by linarith [hx.1, hlam.2]
        fun_prop (disch := assumption)
      · have hxl : 0 < x - lam := by linarith [hx.1, hlam.2]
        rw [abs_div, abs_sq]
        have hnum : |Fx lam x * (x - lam) - (F lam x - 1)| ≤ (2 * CFx + L) * (x - lam) := by
          calc |Fx lam x * (x - lam) - (F lam x - 1)|
              ≤ |Fx lam x * (x - lam)| + |F lam x - 1| := abs_sub _ _
            _ = |Fx lam x| * (x - lam) + |F lam x - 1| := by rw [abs_mul, abs_of_pos hxl]
            _ ≤ CFx * (x - lam) + (CFx * (x - 1) + L * (1 - lam)) :=
                add_le_add (mul_le_mul_of_nonneg_right (hFx_bd lam hlam x hx12) hxl.le)
                  (hlip lam hlam x hx)
            _ ≤ (2 * CFx + L) * (x - lam) := by nlinarith [hx.1, hlam.2]
        calc |Fx lam x * (x - lam) - (F lam x - 1)| / (x - lam) ^ 2
            ≤ ((2 * CFx + L) * (x - lam)) / (x - lam) ^ 2 :=
              div_le_div_of_nonneg_right hnum (sq_nonneg _)
          _ = (2 * CFx + L) * (1 / (x - lam)) := by field_simp [hxl.ne']
    have hlog_le : ∫ lam in (-1 : ℝ)..1, 1 / (x - lam) ≤ 2 * Real.sqrt ((x + 1) / (x - 1)) := by
      rw [integral_inv_sub_eq_log hx.1]
      set q : ℝ := Real.sqrt ((x + 1) / (x - 1))
      have hq_pos : 0 < q := Real.sqrt_pos.mpr (div_pos (by linarith [hx.1]) (by linarith [hx.1]))
      have hq_sq : q ^ 2 = (x + 1) / (x - 1) :=
        Real.sq_sqrt (div_nonneg (by linarith [hx.1]) (by linarith [hx.1]))
      rw [← hq_sq, Real.log_pow]; push_cast
      linarith [Real.log_le_sub_one_of_pos hq_pos]
    have hcomb : (x ^ 2 - 1) * ((2 * CFx + L) * (2 * Real.sqrt ((x + 1) / (x - 1)))) =
        2 * (2 * CFx + L) * (x + 1) * Real.sqrt (x + 1) * Real.sqrt (x - 1) := by
      have hsq_x1 : Real.sqrt (x - 1) * Real.sqrt (x - 1) = x - 1 :=
        Real.mul_self_sqrt (by linarith [hx.1])
      rw [Real.sqrt_div (by linarith [hx.1])]
      have hsqrt_ne : Real.sqrt (x - 1) ≠ 0 := (Real.sqrt_pos.mpr (by linarith [hx.1])).ne'
      calc (x ^ 2 - 1) * ((2 * CFx + L) * (2 * (Real.sqrt (x + 1) / Real.sqrt (x - 1))))
          = 2 * (2 * CFx + L) * ((x + 1) * (Real.sqrt (x - 1) * Real.sqrt (x - 1))) *
              (Real.sqrt (x + 1) / Real.sqrt (x - 1)) := by rw [hsq_x1]; ring
        _ = 2 * (2 * CFx + L) * (x + 1) * Real.sqrt (x + 1) * Real.sqrt (x - 1) := by
            field_simp [hsqrt_ne]
    calc (x ^ 2 - 1) * |∫ lam in (-1 : ℝ)..1,
          (Fx lam x * (x - lam) - (F lam x - 1)) / (x - lam) ^ 2|
        ≤ (x ^ 2 - 1) * ((2 * CFx + L) * ∫ lam in (-1 : ℝ)..1, 1 / (x - lam)) :=
          mul_le_mul_of_nonneg_left hint_le (by nlinarith [hx.1])
      _ ≤ (x ^ 2 - 1) * ((2 * CFx + L) * (2 * Real.sqrt ((x + 1) / (x - 1)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hlog_le (by positivity)) (by nlinarith [hx.1])
      _ = 2 * (2 * CFx + L) * (x + 1) * Real.sqrt (x + 1) * Real.sqrt (x - 1) := hcomb
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim0 : Filter.Tendsto
      (fun x : ℝ ↦ 2 * (2 * CFx + L) * (x + 1) * Real.sqrt (x + 1) * Real.sqrt (x - 1))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
    have hcont : Continuous (fun x : ℝ ↦
        2 * (2 * CFx + L) * (x + 1) * Real.sqrt (x + 1) * Real.sqrt (x - 1)) := by fun_prop
    have h0 :
        2 * (2 * CFx + L) * ((1 : ℝ) + 1) * Real.sqrt (1 + 1) * Real.sqrt (1 - 1) = 0 := by simp
    rw [← h0]; exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hlim0
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 : ℝ) < 2)] with x hx
  simpa [Real.norm_eq_abs] using hbound_near x hx

/-- Boundary limit in Appendix A (`denKcontFINA_M=1`, `difftheta1`): for
$\Phi(x) = \int_{-1}^1 \frac{\mathcal{F}(\lambda, x)}{x - \lambda}\,d\lambda$ with
$\mathcal{F}(\lambda, 1) = 1$ and $\partial_x \mathcal{F}$ bounded on $[-1, 1] \times [1, 2]$,
$\lim_{x \to 1^+} (x^2 - 1)\Phi'(x) = -2$. -/
theorem legendre_boundary_limit {F Fx : ℝ → ℝ → ℝ}
    (hF_cont : ContinuousOn (Function.uncurry F) (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc 1 2))
    (hF1 : ∀ lam ∈ Set.Icc (-1 : ℝ) 1, F lam 1 = 1)
    (hFx : ∀ lam ∈ Set.Icc (-1 : ℝ) 1, ∀ x ∈ Set.Ioo 1 2, HasDerivAt (F lam) (Fx lam x) x)
    (hFx_cont : ContinuousOn (Function.uncurry Fx) (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc 1 2)) :
    let Φ : ℝ → ℝ := fun x ↦ ∫ lam in (-1 : ℝ)..1, F lam x / (x - lam)
    Filter.Tendsto (fun x : ℝ ↦ (x ^ 2 - 1) * deriv Φ x)
      (nhdsWithin 1 (Set.Ioi 1)) (nhds (-2)) :=
  legendre_boundary_limit_sharp hF_cont ⟨0, fun lam hlam ↦ by simp [hF1 lam hlam]⟩ hFx hFx_cont

private lemma integral_Ioi_comp_mul_left (g : ℝ → ℝ) {a : ℝ} (ha : 0 < a) :
    ∫ r in Set.Ioi (0 : ℝ), g r = a * ∫ s in Set.Ioi (0 : ℝ), g (a * s) := by
  rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
    ← MeasureTheory.integral_indicator measurableSet_Ioi]
  have hind : (Set.Ioi (0 : ℝ)).indicator (fun s ↦ g (a * s)) =
      fun s : ℝ ↦ (Set.Ioi (0 : ℝ)).indicator g (a * s) := by
    ext s; by_cases hs : 0 < s
    · simp [hs, mul_pos ha hs]
    · simp [hs, not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos ha.le (not_lt.mp hs))]
  rw [hind,
    MeasureTheory.Measure.integral_comp_mul_left (fun r ↦ (Set.Ioi (0 : ℝ)).indicator g r) a,
    smul_eq_mul, abs_of_pos (inv_pos.mpr ha), ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]

private lemma integrableOn_Ioi_radial_lorentz {c : ℝ} (hc : 0 < c) :
    MeasureTheory.IntegrableOn (fun s : ℝ ↦ s / (s ^ 4 + c)) (Set.Ioi (0 : ℝ)) := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine MeasureTheory.IntegrableOn.union ?_ ?_
  · refine (ContinuousOn.integrableOn_Icc fun s _ ↦ ?_).mono_set Set.Ioc_subset_Icc_self
    have hden : s ^ 4 + c ≠ 0 := by positivity
    fun_prop (disch := assumption)
  · refine (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) zero_lt_one).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable (fun s _ ↦ ?_) measurableSet_Ioi
      have hden : s ^ 4 + c ≠ 0 := by positivity
      fun_prop (disch := assumption)
    · rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioi]
      refine Filter.Eventually.of_forall fun s hs ↦ ?_
      have hs_pos : 0 < s := zero_lt_one.trans hs
      rw [Real.norm_eq_abs, abs_of_pos (div_pos hs_pos (by positivity)),
        Real.rpow_neg hs_pos.le, ← Real.rpow_natCast]
      norm_num
      rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (pow_pos hs_pos 3)]
      nlinarith [sq_nonneg s, sq_nonneg (s ^ 2)]

private lemma integrableOn_prod_radial_lorentz (A : ℝ) {c : ℝ} (hc : 0 < c) :
    MeasureTheory.IntegrableOn (fun p : ℝ × ℝ ↦ A * (p.1 / (p.1 ^ 4 + c)))
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi) := by
  rw [MeasureTheory.IntegrableOn, MeasureTheory.Measure.volume_eq_prod,
    ← MeasureTheory.Measure.prod_restrict]
  have h2 : MeasureTheory.Integrable (fun _ : ℝ ↦ (1 : ℝ))
      (MeasureTheory.volume.restrict (Set.Ioo (-Real.pi) Real.pi)) :=
    MeasureTheory.integrableOn_const (hs := by simp [Real.volume_Ioo])
  simpa using ((integrableOn_Ioi_radial_lorentz hc).mul_prod h2).const_mul A

private lemma integral_Ioi_two_mul_div_one_add_pow_four :
    ∫ t in Set.Ioi (0 : ℝ), 2 * t / (1 + t ^ 4) = Real.pi / 2 := by
  have hd : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun s : ℝ ↦ Real.arctan (s ^ 2)) (2 * t / (1 + t ^ 4)) t := fun t _ ↦ by
    have h1 := ((hasDerivAt_pow 2 t).arctan)
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at h1
    convert h1 using 1; ring
  have h2 : MeasureTheory.IntegrableOn (fun t : ℝ ↦ 2 * (t / (t ^ 4 + 1))) (Set.Ioi (0 : ℝ)) :=
    (integrableOn_Ioi_radial_lorentz zero_lt_one).const_mul 2
  have hint : MeasureTheory.IntegrableOn (fun t : ℝ ↦ 2 * t / (1 + t ^ 4)) (Set.Ioi (0 : ℝ)) :=
    h2.congr_fun (fun _ _ ↦ by ring) measurableSet_Ioi
  have hlim : Filter.Tendsto (fun s : ℝ ↦ Real.arctan (s ^ 2)) Filter.atTop (nhds (Real.pi / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0))
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto (by fun_prop) hd hint hlim]; simp

private lemma cartanVar_one_sub_one_polar (r θ : ℝ) {v : ℝ} (hv : v = 1 + r * Real.sin θ)
    (hv_pos : 0 < v) :
    cartanVar 1 (r * Real.cos θ) v - 1 = r ^ 2 / (2 * v) := by
  rw [cartanVar_def, hv]
  have h1 : 1 + r * Real.sin θ ≠ 0 := by linarith
  field_simp [h1]
  linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ

private lemma eq_zero_of_notMem_tsupp {α : Type*} [TopologicalSpace α] {f : α → ℝ} {x : α}
    (hx : x ∉ tsupport f) : f x = 0 :=
  Function.notMem_support.mp fun h ↦ hx (subset_closure h)

/-- Appendix A (`difftheta1`): in two-dimensional polar coordinates around $(u, v) = (0, 1)$,
the Lorentzian boundary family
$\frac{1}{2\pi v^2} \frac{\varepsilon / \pi}{(x_1(u, v) - 1)^2 + \varepsilon^2}$
integrated over the upper half-plane $x_1(u, v) \ge 1$ converges weakly as $\varepsilon \to 0^+$
to $\frac{1}{2}\delta(u)\delta(v - 1)$. -/
theorem polar_delta_cancellation {φ : ℝ × ℝ → ℝ}
    (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ)
    (hφ_tsupp : tsupport φ ⊆ Set.univ ×ˢ Set.Ioi (0 : ℝ)) :
    Filter.Tendsto
      (fun ε : ℝ ↦
        ∫ p in Set.univ ×ˢ Set.Ioi (0 : ℝ),
          φ p * (1 / (2 * Real.pi * p.2 ^ 2)) *
            ((ε / Real.pi) / ((cartanVar 1 p.1 p.2 - 1) ^ 2 + ε ^ 2)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((1 / 2 : ℝ) * φ (0, 1))) := by
  by_cases hne : (tsupport φ).Nonempty
  · obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := hφ_supp.exists_isMinOn hne continuous_snd.continuousOn
    have hv₀ : 0 < p₀.2 := (hφ_tsupp hp₀_mem).2
    obtain ⟨Cφ0, hCφ0⟩ := hφ_supp.exists_bound_of_continuousOn hφ_cont.continuousOn
    set Cφ : ℝ := max Cφ0 0
    have hCφ_nonneg : 0 ≤ Cφ := le_max_right _ _
    have hφ_bd : ∀ p : ℝ × ℝ, |φ p| ≤ Cφ := fun p ↦ by
      by_cases hp : p ∈ tsupport φ
      · exact (hCφ0 p hp).trans (le_max_left _ _)
      · rw [eq_zero_of_notMem_tsupp hp, abs_zero]; exact hCφ_nonneg
    let J : ℝ → ℝ × ℝ → ℝ := fun ε p ↦
      φ (Real.sqrt ε * p.1 * Real.cos p.2, 1 + Real.sqrt ε * p.1 * Real.sin p.2) *
        (2 / Real.pi ^ 2) * (p.1 / (p.1 ^ 4 + 4 * (1 + Real.sqrt ε * p.1 * Real.sin p.2) ^ 2))
    let bound : ℝ × ℝ → ℝ := fun p ↦ Cφ * (2 / Real.pi ^ 2) * (p.1 / (p.1 ^ 4 + 4 * p₀.2 ^ 2))
    have hbound_int : MeasureTheory.IntegrableOn bound
        (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi) :=
      integrableOn_prod_radial_lorentz (Cφ * (2 / Real.pi ^ 2)) (by positivity)
    have hJ_bound : ∀ ε > 0, ∀ p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
        |J ε p| ≤ bound p := by
      intro ε _ p hp
      set q : ℝ × ℝ := (Real.sqrt ε * p.1 * Real.cos p.2, 1 + Real.sqrt ε * p.1 * Real.sin p.2)
      by_cases hq : q ∈ tsupport φ
      · have hq_v : p₀.2 ≤ q.2 := hp₀_min hq
        have hden_le : p.1 ^ 4 + 4 * p₀.2 ^ 2 ≤ p.1 ^ 4 + 4 * q.2 ^ 2 := by
          nlinarith [sq_nonneg p.1]
        have hden_pos : 0 < p.1 ^ 4 + 4 * p₀.2 ^ 2 := by positivity
        dsimp [J, bound]
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 / Real.pi ^ 2),
          abs_of_pos (div_pos hp.1 (hden_pos.trans_le hden_le))]
        exact mul_le_mul (mul_le_mul_of_nonneg_right (hφ_bd q) (by positivity))
          (div_le_div_of_nonneg_left hp.1.le hden_pos hden_le)
          (div_nonneg hp.1.le (hden_pos.trans_le hden_le).le) (by positivity)
      · dsimp [J, bound]; rw [eq_zero_of_notMem_tsupp hq, zero_mul, zero_mul, abs_zero]
        exact mul_nonneg (mul_nonneg hCφ_nonneg (by positivity))
          (div_nonneg hp.1.le (by positivity))
    have hcontJ : ∀ ε : ℝ, Continuous (J ε) := fun ε ↦ by
      have hden : ∀ p : ℝ × ℝ, p.1 ^ 4 + 4 * (1 + Real.sqrt ε * p.1 * Real.sin p.2) ^ 2 ≠ 0 := by
        intro p hp
        have hp1 : p.1 = 0 := eq_zero_of_pow_eq_zero (n := 4) (by
          nlinarith [sq_nonneg (p.1 ^ 2), sq_nonneg (1 + Real.sqrt ε * p.1 * Real.sin p.2)])
        rw [hp1] at hp; norm_num at hp
      exact ((hφ_cont.comp (by fun_prop)).mul continuous_const).mul
        (continuous_fst.div (by fun_prop) hden)
    have hJ_meas : ∀ ε > 0, MeasureTheory.AEStronglyMeasurable (J ε)
        (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi)) :=
      fun ε _ ↦ (hcontJ ε).aestronglyMeasurable
    have hrew : ∀ ε > 0,
        (∫ p in Set.univ ×ˢ Set.Ioi (0 : ℝ),
          φ p * (1 / (2 * Real.pi * p.2 ^ 2)) *
            ((ε / Real.pi) / ((cartanVar 1 p.1 p.2 - 1) ^ 2 + ε ^ 2))) =
        ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi, J ε p := by
      intro ε hε
      let G : ℝ × ℝ → ℝ := fun p ↦
        φ p * (1 / (2 * Real.pi * p.2 ^ 2)) *
          ((ε / Real.pi) / ((cartanVar 1 p.1 p.2 - 1) ^ 2 + ε ^ 2))
      have hcompl : ∀ p ∉ Set.univ ×ˢ Set.Ioi (0 : ℝ), G p = 0 := fun p hp ↦ by
        simp [G, eq_zero_of_notMem_tsupp (fun h ↦ hp (hφ_tsupp h))]
      rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
        ← MeasureTheory.integral_add_right_eq_self G ((0 : ℝ), (1 : ℝ)),
        ← integral_comp_polarCoord_symm, polarCoord_target]
      have hJ_int : MeasureTheory.IntegrableOn (J ε)
          (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi) :=
        hbound_int.mono' (hJ_meas ε hε)
          ((MeasureTheory.ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Ioo)).mpr
            (Filter.Eventually.of_forall fun p hp ↦ by
              rw [Real.norm_eq_abs]; exact hJ_bound ε hε p hp))
      have ha : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
      have ha_four : Real.sqrt ε ^ 4 = ε ^ 2 := by
        calc Real.sqrt ε ^ 4 = (Real.sqrt ε ^ 2) ^ 2 := by ring
          _ = ε ^ 2 := by rw [Real.sq_sqrt hε.le]
      have hpolar_eq : ∀ p : ℝ × ℝ, p.1 • G (polarCoord.symm p + (0, 1)) =
          (1 / Real.sqrt ε) * J ε (p.1 / Real.sqrt ε, p.2) := by
        intro p
        rw [smul_eq_mul, polarCoord_symm_apply]; dsimp; rw [add_zero]
        set u : ℝ := p.1 * Real.cos p.2
        set v : ℝ := p.1 * Real.sin p.2 + 1
        have hv_eq : v = 1 + p.1 * Real.sin p.2 := by ring
        have huv_id : (Real.sqrt ε * (p.1 / Real.sqrt ε) * Real.cos p.2,
            1 + Real.sqrt ε * (p.1 / Real.sqrt ε) * Real.sin p.2) = (u, v) := by
          ext
          · dsimp [u]; field_simp [ha.ne']
          · dsimp [v]; field_simp [ha.ne']; ring
        have hsin_id : 1 + Real.sqrt ε * (p.1 / Real.sqrt ε) * Real.sin p.2 = v := by
          dsimp [v]; field_simp [ha.ne']; ring
        by_cases hmem : (u, v) ∈ tsupport φ
        · have hv_pos : 0 < v := (hφ_tsupp hmem).2
          have hcv := cartanVar_one_sub_one_polar p.1 p.2 hv_eq hv_pos
          dsimp [G, J]; rw [hcv, huv_id, hsin_id]
          have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
          have hv_ne : v ≠ 0 := hv_pos.ne'
          have hden1 : (p.1 ^ 2 / (2 * v)) ^ 2 + ε ^ 2 ≠ 0 := by positivity
          have hden2 : (p.1 / Real.sqrt ε) ^ 4 + 4 * v ^ 2 ≠ 0 := by positivity
          field_simp [ha.ne', hpi, hv_ne, hden1, hden2]
          rw [ha_four, Real.sq_sqrt hε.le]; ring
        · dsimp [G, J]; rw [huv_id, eq_zero_of_notMem_tsupp hmem]; simp
      have hpolar_int : MeasureTheory.IntegrableOn
          (fun p : ℝ × ℝ ↦ p.1 • G (polarCoord.symm p + (0, 1)))
          (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi) := by
        refine (integrableOn_prod_radial_lorentz (Cφ * (2 / Real.pi ^ 2) * Real.sqrt ε ^ 2)
          (c := Real.sqrt ε ^ 4 * (4 * p₀.2 ^ 2)) (by positivity)).mono' ?_ ?_
        · have hcont_g : Continuous
              (fun p : ℝ × ℝ ↦ (1 / Real.sqrt ε) * J ε (p.1 / Real.sqrt ε, p.2)) :=
            continuous_const.mul
              ((hcontJ ε).comp ((continuous_fst.div_const _).prodMk continuous_snd))
          exact hcont_g.aestronglyMeasurable.congr
            (Filter.Eventually.of_forall fun p ↦ (hpolar_eq p).symm)
        · rw [MeasureTheory.ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Ioo)]
          refine Filter.Eventually.of_forall fun p hp ↦ ?_
          rw [hpolar_eq p, Real.norm_eq_abs, abs_mul, abs_of_pos (one_div_pos.mpr ha)]
          refine (mul_le_mul_of_nonneg_left
            (hJ_bound ε hε (p.1 / Real.sqrt ε, p.2) ⟨div_pos hp.1 ha, hp.2⟩)
            (one_div_nonneg.mpr ha.le)).trans_eq ?_
          dsimp [bound]
          have hden1 : p.1 ^ 4 + Real.sqrt ε ^ 4 * (4 * p₀.2 ^ 2) ≠ 0 := by
            have := ha; have := hv₀; positivity
          have hsub_div : (p.1 / Real.sqrt ε) / ((p.1 / Real.sqrt ε) ^ 4 + 4 * p₀.2 ^ 2) =
              Real.sqrt ε ^ 3 * (p.1 / (p.1 ^ 4 + Real.sqrt ε ^ 4 * (4 * p₀.2 ^ 2))) := by
            rw [div_pow, div_add' _ _ _ (pow_ne_zero 4 ha.ne'), div_div_div_eq]
            field_simp [ha.ne', hden1]
          have hpi2 : Real.pi ^ 2 ≠ 0 := by positivity
          rw [hsub_div]; field_simp [ha.ne', hpi2, hden1]
      rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _ hpolar_int,
        MeasureTheory.setIntegral_prod _ hJ_int, integral_Ioi_comp_mul_left _ ha,
        ← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
      rw [hpolar_eq (Real.sqrt ε * s, θ), mul_div_cancel_left₀ _ ha.ne',
        ← mul_assoc, mul_one_div_cancel ha.ne', one_mul]
    have hlim_eq : Filter.Tendsto
        (fun ε : ℝ ↦ ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi, J ε p)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ((1 / 2 : ℝ) * φ (0, 1))) := by
      let J0 : ℝ × ℝ → ℝ := fun p ↦ φ (0, 1) * (2 / Real.pi ^ 2) * (p.1 / (p.1 ^ 4 + 4))
      have htend : Filter.Tendsto
          (fun ε : ℝ ↦ ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi, J ε p)
          (nhdsWithin 0 (Set.Ioi 0))
          (nhds (∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi, J0 p)) := by
        refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound
          (Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε ↦ hJ_meas ε hε) ?_ hbound_int ?_
        · filter_upwards [self_mem_nhdsWithin] with ε hε
          rw [MeasureTheory.ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Ioo)]
          exact Filter.Eventually.of_forall fun p hp ↦ by
            rw [Real.norm_eq_abs]; exact hJ_bound ε hε p hp
        · rw [MeasureTheory.ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Ioo)]
          refine Filter.Eventually.of_forall fun p _ ↦ ?_
          have hsq0 : Filter.Tendsto Real.sqrt (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
            simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
          have h1 : Filter.Tendsto (fun ε : ℝ ↦ Real.sqrt ε * p.1 * Real.cos p.2)
              (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
            simpa using (hsq0.mul_const p.1).mul_const (Real.cos p.2)
          have h2 : Filter.Tendsto (fun ε : ℝ ↦ 1 + Real.sqrt ε * p.1 * Real.sin p.2)
              (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
            simpa using tendsto_const_nhds.add ((hsq0.mul_const p.1).mul_const (Real.sin p.2))
          have hden : p.1 ^ 4 + 4 ≠ 0 := by positivity
          exact
            (((hφ_cont.tendsto (0, 1)).comp (h1.prodMk_nhds h2)).mul_const (2 / Real.pi ^ 2)).mul
              (tendsto_const_nhds.div
                (by simpa using tendsto_const_nhds.add ((h2.pow 2).const_mul 4)) hden)
      have heval : (∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi, J0 p) =
          (1 / 2 : ℝ) * φ (0, 1) := by
        have hint0 : MeasureTheory.IntegrableOn J0
            (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi) :=
          integrableOn_prod_radial_lorentz (φ (0, 1) * (2 / Real.pi ^ 2)) (by norm_num)
        rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _ hint0]
        have houter : (∫ s in Set.Ioi (0 : ℝ), ∫ θ in Set.Ioo (-Real.pi) Real.pi, J0 (s, θ)) =
            (2 * Real.pi) * (φ (0, 1) * (2 / Real.pi ^ 2)) *
              ∫ s in Set.Ioi (0 : ℝ), s / (s ^ 4 + 4) := by
          rw [← MeasureTheory.integral_const_mul]
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
          have hc : (∫ θ in Set.Ioo (-Real.pi) Real.pi, J0 (s, θ)) =
              ∫ _ in Set.Ioo (-Real.pi) Real.pi, J0 (s, 0) :=
            MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ rfl
          rw [hc, MeasureTheory.integral_const, MeasureTheory.Measure.real,
            MeasureTheory.Measure.restrict_apply_univ, Real.volume_Ioo,
            ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
          dsimp [J0]; ring
        rw [houter, integral_Ioi_comp_mul_left _ (Real.sqrt_pos.mpr zero_lt_two)]
        have h4 : Real.sqrt 2 ^ 4 = 4 := by
          calc Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 := by ring
            _ = 4 := by rw [Real.sq_sqrt zero_le_two]; norm_num
        have hsub : (∫ t in Set.Ioi (0 : ℝ), (Real.sqrt 2 * t) / ((Real.sqrt 2 * t) ^ 4 + 4)) =
            (Real.sqrt 2 / 8) * ∫ t in Set.Ioi (0 : ℝ), 2 * t / (1 + t ^ 4) := by
          rw [← MeasureTheory.integral_const_mul]
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
          have hden : 1 + t ^ 4 ≠ 0 := by positivity
          rw [mul_pow, h4]; field_simp [hden]; ring
        rw [hsub, integral_Ioi_two_mul_div_one_add_pow_four]
        have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        calc (2 * Real.pi) * (φ (0, 1) * (2 / Real.pi ^ 2)) *
              (Real.sqrt 2 * ((Real.sqrt 2 / 8) * (Real.pi / 2)))
            = φ (0, 1) * (Real.sqrt 2 * Real.sqrt 2) * (Real.pi ^ 2 / Real.pi ^ 2) / 4 := by ring
          _ = φ (0, 1) * 2 * 1 / 4 := by rw [hsq2, div_self (pow_ne_zero 2 hpi)]
          _ = (1 / 2 : ℝ) * φ (0, 1) := by ring
      rwa [heval] at htend
    refine Filter.Tendsto.congr' ?_ hlim_eq
    filter_upwards [self_mem_nhdsWithin] with ε hε using (hrew ε hε).symm
  · have hφ0 : ∀ p : ℝ × ℝ, φ p = 0 := fun p ↦
      eq_zero_of_notMem_tsupp (by simp [Set.not_nonempty_iff_eq_empty.mp hne])
    have heq : (fun ε : ℝ ↦
        ∫ p in Set.univ ×ˢ Set.Ioi (0 : ℝ),
          φ p * (1 / (2 * Real.pi * p.2 ^ 2)) *
            ((ε / Real.pi) / ((cartanVar 1 p.1 p.2 - 1) ^ 2 + ε ^ 2))) = fun _ ↦ 0 := by
      ext ε; simp [hφ0]
    rw [heq, hφ0 (0, 1), mul_zero]
    exact tendsto_const_nhds

/-- One-sided half-space normalization of `polar_delta_cancellation` (`difftheta1`): using the
half-line normalized Cauchy kernel
$2 \cdot \frac{\varepsilon / \pi}{(x_1(u, v) - 1)^2 + \varepsilon^2}$
supported on $x_1(u, v) \ge 1$, the limit as $\varepsilon \to 0^+$ is $\varphi(0, 1)$. -/
theorem polar_delta_cancellation_one_sided {φ : ℝ × ℝ → ℝ}
    (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ)
    (hφ_tsupp : tsupport φ ⊆ Set.univ ×ˢ Set.Ioi (0 : ℝ)) :
    Filter.Tendsto
      (fun ε : ℝ ↦
        ∫ p in Set.univ ×ˢ Set.Ioi (0 : ℝ),
          φ p * (1 / (2 * Real.pi * p.2 ^ 2)) *
            (2 * ((ε / Real.pi) / ((cartanVar 1 p.1 p.2 - 1) ^ 2 + ε ^ 2))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (φ (0, 1))) := by
  have h := (polar_delta_cancellation hφ_cont hφ_supp hφ_tsupp).const_mul 2
  have hrew : (fun ε : ℝ ↦
      2 * ∫ p in Set.univ ×ˢ Set.Ioi (0 : ℝ),
        φ p * (1 / (2 * Real.pi * p.2 ^ 2)) *
          ((ε / Real.pi) / ((cartanVar 1 p.1 p.2 - 1) ^ 2 + ε ^ 2))) =
      fun ε : ℝ ↦
        ∫ p in Set.univ ×ˢ Set.Ioi (0 : ℝ),
          φ p * (1 / (2 * Real.pi * p.2 ^ 2)) *
            (2 * ((ε / Real.pi) / ((cartanVar 1 p.1 p.2 - 1) ^ 2 + ε ^ 2))) := by
    ext ε
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Ioi)
      fun p _ ↦ by ring
  rw [hrew] at h
  simpa using h

/-- Appendix A (`difftheta1`): under the continuity hypothesis of `legendre_boundary_limit_sharp`,
the boundary term $(x^2 - 1)\Phi(x)$ vanishes as $x \to 1^+$. -/
theorem tendsto_mul_sq_sub_one_Φ_zero {F : ℝ → ℝ → ℝ}
    (hF_cont : ContinuousOn (Function.uncurry F) (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc 1 2)) :
    let Φ : ℝ → ℝ := fun x ↦ ∫ lam in (-1 : ℝ)..1, F lam x / (x - lam)
    Filter.Tendsto (fun x : ℝ ↦ (x ^ 2 - 1) * Φ x)
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
  intro Φ
  have hK : IsCompact (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (1 : ℝ) 2) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨CF0, hCF0⟩ := hK.exists_bound_of_continuousOn hF_cont
  set CF : ℝ := max CF0 0
  have hCF_nonneg : 0 ≤ CF := le_max_right _ _
  have hF_bd : ∀ lam ∈ Set.Icc (-1 : ℝ) 1, ∀ x ∈ Set.Icc (1 : ℝ) 2, |F lam x| ≤ CF :=
    fun lam hlam x hx ↦ (hCF0 (lam, x) ⟨hlam, hx⟩).trans (le_max_left _ _)
  have hbound : ∀ x ∈ Set.Ioo (1 : ℝ) 2,
      |(x ^ 2 - 1) * Φ x| ≤ CF * (x + 1) *
        ((x - 1) * Real.log (x + 1) - (x - 1) * Real.log (x - 1)) := by
    intro x hx
    have hx12 : x ∈ Set.Icc (1 : ℝ) 2 := Set.Ioo_subset_Icc_self hx
    have hF_lam_cont : ContinuousOn (fun lam ↦ F lam x) (Set.Icc (-1) 1) :=
      hF_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun lam hlam ↦ ⟨hlam, hx12⟩)
    have hG_cont : ContinuousOn (fun lam : ℝ ↦ F lam x / (x - lam)) (Set.Icc (-1 : ℝ) 1) :=
      hF_lam_cont.div (continuous_const.sub continuous_id).continuousOn
        (fun lam hlam ↦ by linarith [hx.1, hlam.2])
    have hint2 : IntervalIntegrable (fun lam : ℝ ↦ 1 / (x - lam)) MeasureTheory.volume (-1) 1 := by
      refine ContinuousOn.intervalIntegrable fun lam hlam ↦ ?_
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hlam
      have hden : x - lam ≠ 0 := by linarith [hx.1, hlam.2]
      fun_prop (disch := assumption)
    have hint_le : |Φ x| ≤ CF * ∫ lam in (-1 : ℝ)..1, 1 / (x - lam) := by
      dsimp [Φ]
      rw [← intervalIntegral.integral_const_mul]
      refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num : (-1 : ℝ) ≤ 1)).trans ?_
      refine intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
        (hG_cont.abs.intervalIntegrable_of_Icc (by norm_num)) (hint2.const_mul CF)
        fun lam hlam ↦ ?_
      have hxl : 0 < x - lam := by linarith [hx.1, hlam.2]
      rw [abs_div, abs_of_pos hxl]
      calc |F lam x| / (x - lam) ≤ CF / (x - lam) :=
            div_le_div_of_nonneg_right (hF_bd lam hlam x hx12) hxl.le
        _ = CF * (1 / (x - lam)) := by ring
    rw [integral_inv_sub_eq_log hx.1, Real.log_div (by linarith [hx.1]) (by linarith [hx.1])]
      at hint_le
    rw [abs_mul, abs_of_pos (by nlinarith [hx.1] : 0 < x ^ 2 - 1)]
    calc (x ^ 2 - 1) * |Φ x|
        ≤ (x ^ 2 - 1) * (CF * (Real.log (x + 1) - Real.log (x - 1))) :=
          mul_le_mul_of_nonneg_left hint_le (by nlinarith [hx.1])
      _ = CF * (x + 1) * ((x - 1) * Real.log (x + 1) - (x - 1) * Real.log (x - 1)) := by ring
  have hlim0 : Filter.Tendsto
      (fun x : ℝ ↦ CF * (x + 1) * ((x - 1) * Real.log (x + 1) - (x - 1) * Real.log (x - 1)))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
    have hmul_log : ContinuousAt (fun x : ℝ ↦ (x - 1) * Real.log (x - 1)) 1 :=
      (Real.Continuous.mul_log (continuous_id.sub continuous_const)).continuousAt
    have hlog2 : ContinuousAt (fun x : ℝ ↦ (x - 1) * Real.log (x + 1)) 1 := by
      have hne : (1 : ℝ) + 1 ≠ 0 := by norm_num
      fun_prop (disch := assumption)
    have hca : ContinuousAt (fun x : ℝ ↦
        CF * (x + 1) * ((x - 1) * Real.log (x + 1) - (x - 1) * Real.log (x - 1))) 1 :=
      (continuousAt_const.mul (continuousAt_id.add continuousAt_const)).mul (hlog2.sub hmul_log)
    have h0 : CF * ((1 : ℝ) + 1) * ((1 - 1) * Real.log (1 + 1) - (1 - 1) * Real.log (1 - 1)) = 0 :=
      by simp
    rw [← h0]
    exact hca.tendsto.mono_left nhdsWithin_le_nhds
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' ?_ hlim0
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 : ℝ) < 2)] with x hx
  simpa [Real.norm_eq_abs] using hbound x hx

private lemma legendreDiffOp_eq_of_contDiffOn {U : Set ℝ} (hU : IsOpen U) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f U) {x : ℝ} (hx : x ∈ U) :
    legendreDiffOp f x = 2 * x * deriv f x + (x ^ 2 - 1) * deriv (deriv f) x := by
  have h1 : ContDiffOn ℝ 1 (deriv f) U := by
    have hs := (contDiffOn_succ_iff_deriv_of_isOpen hU (n := (1 : ℕ))).mp hf
    exact hs.2.2
  have hdf : HasDerivAt (deriv f) (deriv (deriv f) x) x :=
    ((h1.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasDerivAt
  have hx2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 - 1) (2 * x) x := by
    convert (hasDerivAt_pow 2 x).sub_const (1 : ℝ) using 1
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  have hmul : deriv (fun t : ℝ ↦ (t ^ 2 - 1) * deriv f t) x =
      2 * x * deriv f x + (x ^ 2 - 1) * deriv (deriv f) x :=
    (hx2.mul hdf).deriv
  rw [legendreDiffOp_def, hmul]

private lemma continuousOn_legendreDiffOp_of_contDiffOn {U : Set ℝ} (hU : IsOpen U) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f U) :
    ContinuousOn (legendreDiffOp f) U := by
  have h1 : ContDiffOn ℝ 1 (deriv f) U :=
    ((contDiffOn_succ_iff_deriv_of_isOpen hU (n := (1 : ℕ))).mp hf).2.2
  have h2 : ContinuousOn (deriv (deriv f)) U := by
    have hs := (contDiffOn_succ_iff_deriv_of_isOpen hU (n := (0 : ℕ))).mp h1
    rw [Nat.cast_zero, contDiffOn_zero] at hs
    exact hs.2.2
  have hcont : ContinuousOn (fun x : ℝ ↦ 2 * x * deriv f x + (x ^ 2 - 1) * deriv (deriv f) x) U :=
    ((continuousOn_const.mul continuousOn_id).mul h1.continuousOn).add
      (((continuousOn_id.pow 2).sub continuousOn_const).mul h2)
  exact hcont.congr fun x hx ↦ legendreDiffOp_eq_of_contDiffOn hU hf hx

/-- Appendix A (`difftheta1`): symmetric integration-by-parts identity for the Legendre-type
differential operator $\mathcal{L}_x = \frac{d}{dx}(x^2 - 1)\frac{d}{dx}$ on any interval
$[a, R] \subseteq U$ for $C^2$ functions on an open set $U$. -/
theorem legendreDiffOp_ibp {U : Set ℝ} (hU : IsOpen U) {g Φ : ℝ → ℝ} {a R : ℝ}
    (haR : a ≤ R) (hsub : Set.Icc a R ⊆ U)
    (hg : ContDiffOn ℝ 2 g U) (hΦ : ContDiffOn ℝ 2 Φ U) :
    (∫ x in a..R, legendreDiffOp g x * Φ x) -
        (∫ x in a..R, g x * legendreDiffOp Φ x) =
      (R ^ 2 - 1) * (deriv g R * Φ R - g R * deriv Φ R) -
        (a ^ 2 - 1) * (deriv g a * Φ a - g a * deriv Φ a) := by
  have hg1 : ContDiffOn ℝ 1 (deriv g) U :=
    ((contDiffOn_succ_iff_deriv_of_isOpen hU (n := (1 : ℕ))).mp hg).2.2
  have hΦ1 : ContDiffOn ℝ 1 (deriv Φ) U :=
    ((contDiffOn_succ_iff_deriv_of_isOpen hU (n := (1 : ℕ))).mp hΦ).2.2
  have hderiv : ∀ x ∈ Set.uIcc a R,
      HasDerivAt (fun t : ℝ ↦ (t ^ 2 - 1) * (deriv g t * Φ t - g t * deriv Φ t))
        (legendreDiffOp g x * Φ x - g x * legendreDiffOp Φ x) x := by
    intro x hx
    rw [Set.uIcc_of_le haR] at hx
    have hxU : x ∈ U := hsub hx
    have hxg : HasDerivAt g (deriv g x) x :=
      ((hg.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)).hasDerivAt
    have hxg' : HasDerivAt (deriv g) (deriv (deriv g) x) x :=
      ((hg1.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)).hasDerivAt
    have hxΦ : HasDerivAt Φ (deriv Φ x) x :=
      ((hΦ.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)).hasDerivAt
    have hxΦ' : HasDerivAt (deriv Φ) (deriv (deriv Φ) x) x :=
      ((hΦ1.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)).hasDerivAt
    have hx2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 - 1) (2 * x) x := by
      convert (hasDerivAt_pow 2 x).sub_const (1 : ℝ) using 1
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    have hprod := hx2.mul ((hxg'.mul hxΦ).sub (hxg.mul hxΦ'))
    convert hprod using 1
    rw [legendreDiffOp_eq_of_contDiffOn hU hg hxU, legendreDiffOp_eq_of_contDiffOn hU hΦ hxU]
    simp only [Pi.sub_apply, Pi.mul_apply]
    ring
  have hint1 : IntervalIntegrable (fun x ↦ legendreDiffOp g x * Φ x) MeasureTheory.volume a R :=
    (((continuousOn_legendreDiffOp_of_contDiffOn hU hg).mul hΦ.continuousOn).mono
      hsub).intervalIntegrable_of_Icc haR
  have hint2 : IntervalIntegrable (fun x ↦ g x * legendreDiffOp Φ x) MeasureTheory.volume a R :=
    ((hg.continuousOn.mul (continuousOn_legendreDiffOp_of_contDiffOn hU hΦ)).mono
      hsub).intervalIntegrable_of_Icc haR
  rw [← intervalIntegral.integral_sub hint1 hint2]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.sub hint2)

private lemma contDiffOn_Φ_Ioi {F Fx Fxx : ℝ → ℝ → ℝ}
    (hF_cont : ContinuousOn (Function.uncurry F) (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici 1))
    (hFx : ∀ lam ∈ Set.Icc (-1 : ℝ) 1, ∀ x ∈ Set.Ioi (1 : ℝ), HasDerivAt (F lam) (Fx lam x) x)
    (hFx_cont : ContinuousOn (Function.uncurry Fx) (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici 1))
    (hFxx : ∀ lam ∈ Set.Icc (-1 : ℝ) 1, ∀ x ∈ Set.Ioi (1 : ℝ), HasDerivAt (Fx lam) (Fxx lam x) x)
    (hFxx_cont : ContinuousOn (Function.uncurry Fxx) (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ioi 1)) :
    ContDiffOn ℝ 2 (fun x ↦ ∫ lam in (-1 : ℝ)..1, F lam x / (x - lam)) (Set.Ioi 1) := by
  let Φ : ℝ → ℝ := fun x ↦ ∫ lam in (-1 : ℝ)..1, F lam x / (x - lam)
  let Φ₁ : ℝ → ℝ := fun x ↦ ∫ lam in (-1 : ℝ)..1, (Fx lam x * (x - lam) - F lam x) / (x - lam) ^ 2
  let Φ₂ : ℝ → ℝ := fun x ↦ ∫ lam in (-1 : ℝ)..1,
    (Fxx lam x * (x - lam) ^ 2 - 2 * Fx lam x * (x - lam) + 2 * F lam x) / (x - lam) ^ 3
  have hΦ_deriv : ∀ x ∈ Set.Ioi (1 : ℝ), HasDerivAt Φ (Φ₁ x) x := by
    intro x₀ hx₀
    rw [Set.mem_Ioi] at hx₀
    let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc (-1 : ℝ) 1)
    have hμ_fin : MeasureTheory.IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
    set δ : ℝ := (x₀ - 1) / 2
    have hδ_pos : 0 < δ := by dsimp [δ]; linarith
    set s : Set ℝ := Set.Ioo (x₀ - δ) (x₀ + δ)
    have hs_mem : s ∈ nhds x₀ := Ioo_mem_nhds (by linarith) (by linarith)
    have hs_lo : ∀ x ∈ s, 1 + δ ≤ x := fun x hx ↦ by
      dsimp [s, δ] at hx ⊢; linarith [hx.1]
    have hs_hi : ∀ x ∈ s, x ≤ x₀ + δ := fun x hx ↦ hx.2.le
    have hK : IsCompact (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (1 : ℝ) (x₀ + δ)) :=
      isCompact_Icc.prod isCompact_Icc
    have hsubK : Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (1 : ℝ) (x₀ + δ) ⊆
        Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (1 : ℝ) := Set.prod_mono_right Set.Icc_subset_Ici_self
    obtain ⟨CF0, hCF0⟩ := hK.exists_bound_of_continuousOn (hF_cont.mono hsubK)
    obtain ⟨CFx0, hCFx0⟩ := hK.exists_bound_of_continuousOn (hFx_cont.mono hsubK)
    set CF : ℝ := max CF0 0
    set CFx : ℝ := max CFx0 0
    have hCFx_nonneg : 0 ≤ CFx := le_max_right _ _
    let G : ℝ → ℝ → ℝ := fun x lam ↦ F lam x / (x - lam)
    let G' : ℝ → ℝ → ℝ := fun x lam ↦ (Fx lam x * (x - lam) - F lam x) / (x - lam) ^ 2
    have hF_lam_cont : ∀ x ∈ Set.Ici (1 : ℝ), ContinuousOn (fun lam ↦ F lam x) (Set.Icc (-1) 1) :=
      fun x hx ↦ hF_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun lam hlam ↦ ⟨hlam, hx⟩)
    have hFx_lam_cont : ∀ x ∈ Set.Ici (1 : ℝ),
        ContinuousOn (fun lam ↦ Fx lam x) (Set.Icc (-1) 1) :=
      fun x hx ↦ hFx_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun lam hlam ↦ ⟨hlam, hx⟩)
    have hG_cont : ∀ x ∈ s, ContinuousOn (G x) (Set.Icc (-1 : ℝ) 1) := by
      intro x hx
      exact (hF_lam_cont x (Set.mem_Ici.mpr (by linarith [hs_lo x hx, hδ_pos]))).div
        (continuous_const.sub continuous_id).continuousOn
        (fun lam hlam ↦ by linarith [hs_lo x hx, hlam.2, hδ_pos])
    have hG'_cont : ContinuousOn (G' x₀) (Set.Icc (-1 : ℝ) 1) :=
      (((hFx_lam_cont x₀ hx₀.le).mul (continuous_const.sub continuous_id).continuousOn).sub
        (hF_lam_cont x₀ hx₀.le)).div ((continuous_const.sub continuous_id).pow 2).continuousOn
        (fun lam hlam ↦ pow_ne_zero 2 (by linarith [hx₀, hlam.2]))
    set M : ℝ := x₀ + δ + 1
    set B : ℝ := (CFx * M + CF) / δ ^ 2
    have h_bound : ∀ᵐ lam ∂μ, ∀ x ∈ s, ‖G' x lam‖ ≤ B := by
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
      refine Filter.Eventually.of_forall fun lam hlam x hx ↦ ?_
      have hlam_icc : lam ∈ Set.Icc (-1 : ℝ) 1 := Set.Ioc_subset_Icc_self hlam
      have hx_icc : x ∈ Set.Icc (1 : ℝ) (x₀ + δ) :=
        ⟨by linarith [hs_lo x hx, hδ_pos], hs_hi x hx⟩
      have hxl_lo : δ ≤ x - lam := by linarith [hs_lo x hx, hlam_icc.2]
      have hxl_hi : x - lam ≤ M := by dsimp [M]; linarith [hs_hi x hx, hlam_icc.1]
      have hxl_pos : 0 < x - lam := lt_of_lt_of_le hδ_pos hxl_lo
      have hF_bd : |F lam x| ≤ CF := (hCF0 (lam, x) ⟨hlam_icc, hx_icc⟩).trans (le_max_left _ _)
      have hFx_bd : |Fx lam x| ≤ CFx := (hCFx0 (lam, x) ⟨hlam_icc, hx_icc⟩).trans (le_max_left _ _)
      rw [Real.norm_eq_abs, abs_div, abs_sq]
      have hnum : |Fx lam x * (x - lam) - F lam x| ≤ CFx * M + CF := by
        have h1 : |Fx lam x| * |x - lam| ≤ CFx * M := by
          rw [abs_of_pos hxl_pos]
          exact (mul_le_mul_of_nonneg_right hFx_bd hxl_pos.le).trans
            (mul_le_mul_of_nonneg_left hxl_hi hCFx_nonneg)
        calc |Fx lam x * (x - lam) - F lam x|
            ≤ |Fx lam x| * |x - lam| + |F lam x| := by rw [← abs_mul]; exact abs_sub _ _
          _ ≤ CFx * M + CF := add_le_add h1 hF_bd
      exact div_le_div₀ (by positivity) hnum (sq_pos_of_pos hδ_pos)
        (pow_le_pow_left₀ hδ_pos.le hxl_lo 2)
    have h_diff : ∀ᵐ lam ∂μ, ∀ x ∈ s, HasDerivAt (fun t ↦ G t lam) (G' x lam) x := by
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
      refine Filter.Eventually.of_forall fun lam hlam x hx ↦ ?_
      have hlam_icc : lam ∈ Set.Icc (-1 : ℝ) 1 := Set.Ioc_subset_Icc_self hlam
      have hx_ioi : x ∈ Set.Ioi (1 : ℝ) := Set.mem_Ioi.mpr (by linarith [hs_lo x hx, hδ_pos])
      have hd := (hFx lam hlam_icc x hx_ioi).div ((hasDerivAt_id x).sub_const lam)
        (by dsimp; linarith [hs_lo x hx, hlam_icc.2, hδ_pos])
      convert hd using 1
      · ext t; simp [G]
      · dsimp [G']; ring
    have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_mem
      (Filter.eventually_of_mem hs_mem fun x hx ↦
        ((hG_cont x hx).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      (((hG_cont x₀ (mem_of_mem_nhds hs_mem)).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self)
      ((hG'_cont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      h_bound (MeasureTheory.integrable_const B) h_diff).2
    have hΦ_eq : Φ = fun x ↦ ∫ lam, G x lam ∂μ := funext fun _ ↦
      intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)
    have hΦ₁_eq : Φ₁ x₀ = ∫ lam, G' x₀ lam ∂μ :=
      intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)
    rwa [hΦ_eq, hΦ₁_eq]
  have hΦ₁_deriv : ∀ x ∈ Set.Ioi (1 : ℝ), HasDerivAt Φ₁ (Φ₂ x) x := by
    intro x₀ hx₀
    rw [Set.mem_Ioi] at hx₀
    let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc (-1 : ℝ) 1)
    have hμ_fin : MeasureTheory.IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
    set δ : ℝ := (x₀ - 1) / 2
    have hδ_pos : 0 < δ := by dsimp [δ]; linarith
    set s : Set ℝ := Set.Ioo (x₀ - δ) (x₀ + δ)
    have hs_mem : s ∈ nhds x₀ := Ioo_mem_nhds (by linarith) (by linarith)
    have hs_lo : ∀ x ∈ s, 1 + δ ≤ x := fun x hx ↦ by
      dsimp [s, δ] at hx ⊢; linarith [hx.1]
    have hs_hi : ∀ x ∈ s, x ≤ x₀ + δ := fun x hx ↦ hx.2.le
    have hK : IsCompact (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (1 + δ) (x₀ + δ)) :=
      isCompact_Icc.prod isCompact_Icc
    have hsub1 : Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (1 + δ) (x₀ + δ) ⊆
        Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (1 : ℝ) :=
      Set.prod_mono_right fun t ht ↦ Set.mem_Ici.mpr (by linarith [ht.1, hδ_pos])
    have hsub2 : Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (1 + δ) (x₀ + δ) ⊆
        Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ioi (1 : ℝ) :=
      Set.prod_mono_right fun t ht ↦ Set.mem_Ioi.mpr (by linarith [ht.1, hδ_pos])
    obtain ⟨CF0, hCF0⟩ := hK.exists_bound_of_continuousOn (hF_cont.mono hsub1)
    obtain ⟨CFx0, hCFx0⟩ := hK.exists_bound_of_continuousOn (hFx_cont.mono hsub1)
    obtain ⟨CFxx0, hCFxx0⟩ := hK.exists_bound_of_continuousOn (hFxx_cont.mono hsub2)
    set CF : ℝ := max CF0 0
    set CFx : ℝ := max CFx0 0
    set CFxx : ℝ := max CFxx0 0
    have hCFx_nonneg : 0 ≤ CFx := le_max_right _ _
    have hCFxx_nonneg : 0 ≤ CFxx := le_max_right _ _
    let G₁ : ℝ → ℝ → ℝ := fun x lam ↦ (Fx lam x * (x - lam) - F lam x) / (x - lam) ^ 2
    let G₂ : ℝ → ℝ → ℝ := fun x lam ↦
      (Fxx lam x * (x - lam) ^ 2 - 2 * Fx lam x * (x - lam) + 2 * F lam x) / (x - lam) ^ 3
    have hF_lam_cont : ∀ x ∈ Set.Ioi (1 : ℝ), ContinuousOn (fun lam ↦ F lam x) (Set.Icc (-1) 1) :=
      fun x hx ↦ hF_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun lam hlam ↦ ⟨hlam, hx.le⟩)
    have hFx_lam_cont : ∀ x ∈ Set.Ioi (1 : ℝ),
        ContinuousOn (fun lam ↦ Fx lam x) (Set.Icc (-1) 1) :=
      fun x hx ↦ hFx_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun lam hlam ↦ ⟨hlam, hx.le⟩)
    have hFxx_lam_cont : ∀ x ∈ Set.Ioi (1 : ℝ),
        ContinuousOn (fun lam ↦ Fxx lam x) (Set.Icc (-1) 1) :=
      fun x hx ↦ hFxx_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun lam hlam ↦ ⟨hlam, hx⟩)
    have hG₁_cont : ∀ x ∈ s, ContinuousOn (G₁ x) (Set.Icc (-1 : ℝ) 1) := by
      intro x hx
      have hx1 : x ∈ Set.Ioi (1 : ℝ) := Set.mem_Ioi.mpr (by linarith [hs_lo x hx, hδ_pos])
      exact (((hFx_lam_cont x hx1).mul (continuous_const.sub continuous_id).continuousOn).sub
        (hF_lam_cont x hx1)).div ((continuous_const.sub continuous_id).pow 2).continuousOn
        (fun lam hlam ↦ pow_ne_zero 2 (by linarith [hs_lo x hx, hlam.2, hδ_pos]))
    have hG₂_cont : ContinuousOn (G₂ x₀) (Set.Icc (-1 : ℝ) 1) :=
      ((((hFxx_lam_cont x₀ hx₀).mul ((continuous_const.sub continuous_id).pow 2).continuousOn).sub
        ((continuousOn_const.mul (hFx_lam_cont x₀ hx₀)).mul
          (continuous_const.sub continuous_id).continuousOn)).add
        (continuousOn_const.mul (hF_lam_cont x₀ hx₀))).div
        ((continuous_const.sub continuous_id).pow 3).continuousOn
        (fun lam hlam ↦ pow_ne_zero 3 (by linarith [hx₀, hlam.2]))
    set M : ℝ := x₀ + δ + 1
    set B : ℝ := (CFxx * M ^ 2 + 2 * CFx * M + 2 * CF) / δ ^ 3
    have h_bound : ∀ᵐ lam ∂μ, ∀ x ∈ s, ‖G₂ x lam‖ ≤ B := by
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
      refine Filter.Eventually.of_forall fun lam hlam x hx ↦ ?_
      have hlam_icc : lam ∈ Set.Icc (-1 : ℝ) 1 := Set.Ioc_subset_Icc_self hlam
      have hx_icc : x ∈ Set.Icc (1 + δ) (x₀ + δ) := ⟨hs_lo x hx, hs_hi x hx⟩
      have hxl_lo : δ ≤ x - lam := by linarith [hs_lo x hx, hlam_icc.2]
      have hxl_hi : x - lam ≤ M := by dsimp [M]; linarith [hs_hi x hx, hlam_icc.1]
      have hxl_pos : 0 < x - lam := lt_of_lt_of_le hδ_pos hxl_lo
      have hF_bd : |F lam x| ≤ CF := (hCF0 (lam, x) ⟨hlam_icc, hx_icc⟩).trans (le_max_left _ _)
      have hFx_bd : |Fx lam x| ≤ CFx := (hCFx0 (lam, x) ⟨hlam_icc, hx_icc⟩).trans (le_max_left _ _)
      have hFxx_bd : |Fxx lam x| ≤ CFxx :=
        (hCFxx0 (lam, x) ⟨hlam_icc, hx_icc⟩).trans (le_max_left _ _)
      rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos hxl_pos]
      have h1 : |Fxx lam x| * (x - lam) ^ 2 ≤ CFxx * M ^ 2 :=
        mul_le_mul hFxx_bd (pow_le_pow_left₀ hxl_pos.le hxl_hi 2) (sq_nonneg _) hCFxx_nonneg
      have h2 : 2 * |Fx lam x| * (x - lam) ≤ 2 * CFx * M :=
        mul_le_mul (mul_le_mul_of_nonneg_left hFx_bd zero_le_two) hxl_hi hxl_pos.le
          (by positivity)
      have hnum : |Fxx lam x * (x - lam) ^ 2 - 2 * Fx lam x * (x - lam) + 2 * F lam x| ≤
          CFxx * M ^ 2 + 2 * CFx * M + 2 * CF := by
        calc |Fxx lam x * (x - lam) ^ 2 - 2 * Fx lam x * (x - lam) + 2 * F lam x|
            ≤ |Fxx lam x * (x - lam) ^ 2 - 2 * Fx lam x * (x - lam)| + |2 * F lam x| :=
              abs_add_le _ _
          _ ≤ |Fxx lam x * (x - lam) ^ 2| + |2 * Fx lam x * (x - lam)| + |2 * F lam x| := by
              linarith [abs_sub (Fxx lam x * (x - lam) ^ 2) (2 * Fx lam x * (x - lam))]
          _ = |Fxx lam x| * (x - lam) ^ 2 + 2 * |Fx lam x| * (x - lam) + 2 * |F lam x| := by
              rw [abs_mul, abs_sq, abs_mul, abs_mul, abs_two, abs_mul, abs_two,
                abs_of_pos hxl_pos]
          _ ≤ CFxx * M ^ 2 + 2 * CFx * M + 2 * CF := by linarith
      exact div_le_div₀ (by positivity) hnum (pow_pos hδ_pos 3)
        (pow_le_pow_left₀ hδ_pos.le hxl_lo 3)
    have h_diff : ∀ᵐ lam ∂μ, ∀ x ∈ s, HasDerivAt (fun t ↦ G₁ t lam) (G₂ x lam) x := by
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
      refine Filter.Eventually.of_forall fun lam hlam x hx ↦ ?_
      have hlam_icc : lam ∈ Set.Icc (-1 : ℝ) 1 := Set.Ioc_subset_Icc_self hlam
      have hx_ioi : x ∈ Set.Ioi (1 : ℝ) := Set.mem_Ioi.mpr (by linarith [hs_lo x hx, hδ_pos])
      have hxl : x - lam ≠ 0 := by linarith [hs_lo x hx, hlam_icc.2, hδ_pos]
      have hnum_d : HasDerivAt (fun t : ℝ ↦ Fx lam t * (t - lam) - F lam t)
          (Fxx lam x * (x - lam)) x := by
        have hm := (hFxx lam hlam_icc x hx_ioi).mul ((hasDerivAt_id x).sub_const lam)
        convert hm.sub (hFx lam hlam_icc x hx_ioi) using 1
        · ext t; simp [id]
        · simp [id]
      have hden_d : HasDerivAt (fun t : ℝ ↦ (t - lam) ^ 2) (2 * (x - lam)) x := by
        convert ((hasDerivAt_id x).sub_const lam).pow 2 using 1
        · ext t; simp
        · simp
      convert hnum_d.div hden_d (pow_ne_zero 2 hxl) using 1
      dsimp [G₂]; field_simp [hxl]; ring
    have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_mem
      (Filter.eventually_of_mem hs_mem fun x hx ↦
        ((hG₁_cont x hx).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      (((hG₁_cont x₀ (mem_of_mem_nhds hs_mem)).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self)
      ((hG₂_cont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      h_bound (MeasureTheory.integrable_const B) h_diff).2
    have hΦ₁_eq : Φ₁ = fun x ↦ ∫ lam, G₁ x lam ∂μ := funext fun _ ↦
      intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)
    have hΦ₂_eq : Φ₂ x₀ = ∫ lam, G₂ x₀ lam ∂μ :=
      intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)
    rwa [hΦ₁_eq, hΦ₂_eq]
  have hΦ₂_cont : ContinuousOn Φ₂ (Set.Ioi 1) := by
    intro x₀ hx₀
    rw [Set.mem_Ioi] at hx₀
    let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc (-1 : ℝ) 1)
    have hμ_fin : MeasureTheory.IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
    set δ : ℝ := (x₀ - 1) / 2
    have hδ_pos : 0 < δ := by dsimp [δ]; linarith
    set s : Set ℝ := Set.Ioo (x₀ - δ) (x₀ + δ)
    have hs_mem : s ∈ nhds x₀ := Ioo_mem_nhds (by linarith) (by linarith)
    have hs_lo : ∀ x ∈ s, 1 + δ ≤ x := fun x hx ↦ by
      dsimp [s, δ] at hx ⊢; linarith [hx.1]
    have hs_hi : ∀ x ∈ s, x ≤ x₀ + δ := fun x hx ↦ hx.2.le
    have hK : IsCompact (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (1 + δ) (x₀ + δ)) :=
      isCompact_Icc.prod isCompact_Icc
    have hsub1 : Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (1 + δ) (x₀ + δ) ⊆
        Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (1 : ℝ) :=
      Set.prod_mono_right fun t ht ↦ Set.mem_Ici.mpr (by linarith [ht.1, hδ_pos])
    have hsub2 : Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (1 + δ) (x₀ + δ) ⊆
        Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ioi (1 : ℝ) :=
      Set.prod_mono_right fun t ht ↦ Set.mem_Ioi.mpr (by linarith [ht.1, hδ_pos])
    obtain ⟨CF0, hCF0⟩ := hK.exists_bound_of_continuousOn (hF_cont.mono hsub1)
    obtain ⟨CFx0, hCFx0⟩ := hK.exists_bound_of_continuousOn (hFx_cont.mono hsub1)
    obtain ⟨CFxx0, hCFxx0⟩ := hK.exists_bound_of_continuousOn (hFxx_cont.mono hsub2)
    set CF : ℝ := max CF0 0
    set CFx : ℝ := max CFx0 0
    set CFxx : ℝ := max CFxx0 0
    have hCFx_nonneg : 0 ≤ CFx := le_max_right _ _
    have hCFxx_nonneg : 0 ≤ CFxx := le_max_right _ _
    let G₂ : ℝ → ℝ → ℝ := fun x lam ↦
      (Fxx lam x * (x - lam) ^ 2 - 2 * Fx lam x * (x - lam) + 2 * F lam x) / (x - lam) ^ 3
    set M : ℝ := x₀ + δ + 1
    set B : ℝ := (CFxx * M ^ 2 + 2 * CFx * M + 2 * CF) / δ ^ 3
    have hF_lam_cont : ∀ x ∈ Set.Ioi (1 : ℝ), ContinuousOn (fun lam ↦ F lam x) (Set.Icc (-1) 1) :=
      fun x hx ↦ hF_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun lam hlam ↦ ⟨hlam, hx.le⟩)
    have hFx_lam_cont : ∀ x ∈ Set.Ioi (1 : ℝ),
        ContinuousOn (fun lam ↦ Fx lam x) (Set.Icc (-1) 1) :=
      fun x hx ↦ hFx_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun lam hlam ↦ ⟨hlam, hx.le⟩)
    have hFxx_lam_cont : ∀ x ∈ Set.Ioi (1 : ℝ),
        ContinuousOn (fun lam ↦ Fxx lam x) (Set.Icc (-1) 1) :=
      fun x hx ↦ hFxx_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun lam hlam ↦ ⟨hlam, hx⟩)
    have h_meas : ∀ x ∈ s, MeasureTheory.AEStronglyMeasurable (G₂ x) μ := by
      intro x hx
      have hx1 : x ∈ Set.Ioi (1 : ℝ) := Set.mem_Ioi.mpr (by linarith [hs_lo x hx, hδ_pos])
      have hcont : ContinuousOn (G₂ x) (Set.Icc (-1 : ℝ) 1) :=
        ((((hFxx_lam_cont x hx1).mul ((continuous_const.sub continuous_id).pow 2).continuousOn).sub
          ((continuousOn_const.mul (hFx_lam_cont x hx1)).mul
            (continuous_const.sub continuous_id).continuousOn)).add
          (continuousOn_const.mul (hF_lam_cont x hx1))).div
          ((continuous_const.sub continuous_id).pow 3).continuousOn
          (fun lam hlam ↦ pow_ne_zero 3 (by linarith [hs_lo x hx, hlam.2, hδ_pos]))
      exact (hcont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    have h_bound : ∀ x ∈ s, ∀ᵐ lam ∂μ, ‖G₂ x lam‖ ≤ B := by
      intro x hx
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
      refine Filter.Eventually.of_forall fun lam hlam ↦ ?_
      have hlam_icc : lam ∈ Set.Icc (-1 : ℝ) 1 := Set.Ioc_subset_Icc_self hlam
      have hx_icc : x ∈ Set.Icc (1 + δ) (x₀ + δ) := ⟨hs_lo x hx, hs_hi x hx⟩
      have hxl_lo : δ ≤ x - lam := by linarith [hs_lo x hx, hlam_icc.2]
      have hxl_hi : x - lam ≤ M := by dsimp [M]; linarith [hs_hi x hx, hlam_icc.1]
      have hxl_pos : 0 < x - lam := lt_of_lt_of_le hδ_pos hxl_lo
      have hF_bd : |F lam x| ≤ CF := (hCF0 (lam, x) ⟨hlam_icc, hx_icc⟩).trans (le_max_left _ _)
      have hFx_bd : |Fx lam x| ≤ CFx := (hCFx0 (lam, x) ⟨hlam_icc, hx_icc⟩).trans (le_max_left _ _)
      have hFxx_bd : |Fxx lam x| ≤ CFxx :=
        (hCFxx0 (lam, x) ⟨hlam_icc, hx_icc⟩).trans (le_max_left _ _)
      rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos hxl_pos]
      have h1 : |Fxx lam x| * (x - lam) ^ 2 ≤ CFxx * M ^ 2 :=
        mul_le_mul hFxx_bd (pow_le_pow_left₀ hxl_pos.le hxl_hi 2) (sq_nonneg _) hCFxx_nonneg
      have h2 : 2 * |Fx lam x| * (x - lam) ≤ 2 * CFx * M :=
        mul_le_mul (mul_le_mul_of_nonneg_left hFx_bd zero_le_two) hxl_hi hxl_pos.le
          (by positivity)
      have hnum : |Fxx lam x * (x - lam) ^ 2 - 2 * Fx lam x * (x - lam) + 2 * F lam x| ≤
          CFxx * M ^ 2 + 2 * CFx * M + 2 * CF := by
        calc |Fxx lam x * (x - lam) ^ 2 - 2 * Fx lam x * (x - lam) + 2 * F lam x|
            ≤ |Fxx lam x * (x - lam) ^ 2 - 2 * Fx lam x * (x - lam)| + |2 * F lam x| :=
              abs_add_le _ _
          _ ≤ |Fxx lam x * (x - lam) ^ 2| + |2 * Fx lam x * (x - lam)| + |2 * F lam x| := by
              linarith [abs_sub (Fxx lam x * (x - lam) ^ 2) (2 * Fx lam x * (x - lam))]
          _ = |Fxx lam x| * (x - lam) ^ 2 + 2 * |Fx lam x| * (x - lam) + 2 * |F lam x| := by
              rw [abs_mul, abs_sq, abs_mul, abs_mul, abs_two, abs_mul, abs_two,
                abs_of_pos hxl_pos]
          _ ≤ CFxx * M ^ 2 + 2 * CFx * M + 2 * CF := by linarith
      exact div_le_div₀ (by positivity) hnum (pow_pos hδ_pos 3)
        (pow_le_pow_left₀ hδ_pos.le hxl_lo 3)
    have h_cont : ∀ᵐ lam ∂μ, ContinuousOn (fun x ↦ G₂ x lam) s := by
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
      refine Filter.Eventually.of_forall fun lam hlam x hx ↦ ?_
      have hlam_icc : lam ∈ Set.Icc (-1 : ℝ) 1 := Set.Ioc_subset_Icc_self hlam
      have hx_ioi : x ∈ Set.Ioi (1 : ℝ) := Set.mem_Ioi.mpr (by linarith [hs_lo x hx, hδ_pos])
      have hF_x : ContinuousAt (fun t ↦ F lam t) x :=
        (hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun t ht ↦ ⟨hlam_icc, ht⟩)).continuousAt (Ici_mem_nhds hx_ioi)
      have hFx_x : ContinuousAt (fun t ↦ Fx lam t) x :=
        (hFx_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun t ht ↦ ⟨hlam_icc, ht⟩)).continuousAt (Ici_mem_nhds hx_ioi)
      have hFxx_x : ContinuousAt (fun t ↦ Fxx lam t) x :=
        (hFxx_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun t ht ↦ ⟨hlam_icc, ht⟩)).continuousAt (Ioi_mem_nhds hx_ioi)
      have hden : (x - lam) ^ 3 ≠ 0 := pow_ne_zero 3 (by linarith [hs_lo x hx, hlam_icc.2, hδ_pos])
      exact ((((hFxx_x.mul ((continuousAt_id.sub continuousAt_const).pow 2)).sub
        ((continuousAt_const.mul hFx_x).mul (continuousAt_id.sub continuousAt_const))).add
        (continuousAt_const.mul hF_x)).div ((continuousAt_id.sub continuousAt_const).pow 3)
          hden).continuousWithinAt
    have hcont_s : ContinuousOn (fun x ↦ ∫ lam, G₂ x lam ∂μ) s :=
      MeasureTheory.continuousOn_of_dominated h_meas h_bound (MeasureTheory.integrable_const B)
        h_cont
    have hΦ₂_eq : Φ₂ = fun x ↦ ∫ lam, G₂ x lam ∂μ := funext fun _ ↦
      intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)
    rw [hΦ₂_eq]
    exact (hcont_s.continuousAt hs_mem).continuousWithinAt
  have hΦ₁_cd : ContDiffOn ℝ 1 Φ₁ (Set.Ioi 1) := by
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 from rfl,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun t ht ↦ (hΦ₁_deriv t ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [Nat.cast_zero, contDiffOn_zero]
    exact hΦ₂_cont.congr fun t ht ↦ (hΦ₁_deriv t ht).deriv
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨fun t ht ↦ (hΦ_deriv t ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  exact hΦ₁_cd.congr fun t ht ↦ (hΦ_deriv t ht).deriv

/-- Appendix A (`difftheta1`): weak integration-by-parts boundary cancellation for
$\Phi(x) = \int_{-1}^1 \frac{\mathcal{F}(\lambda, x)}{x - \lambda}\,d\lambda$ tested against any
$C^2$ function $g$ with $\mathrm{tsupport} g \subset (-\infty, R)$ ($R > 1$). As $a \to 1^+$,
the difference $\int_a^R (\mathcal{L}_x g)\Phi - \int_a^R g(\mathcal{L}_x \Phi)$ converges to
$-2 g(1)$ because the boundary term $(a^2 - 1) g'(a)\Phi(a)$ vanishes while
$(a^2 - 1) g(a)\Phi'(a) \to -2 g(1)$. -/
theorem tendsto_legendreDiffOp_weak_ibp {R : ℝ} (hR : 1 < R) {g : ℝ → ℝ}
    (hg : ContDiff ℝ 2 g) (hg_supp : tsupport g ⊆ Set.Iio R) {F Fx Fxx : ℝ → ℝ → ℝ}
    (hF_cont : ContinuousOn (Function.uncurry F) (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici 1))
    (hFlip : ∃ L : ℝ, ∀ lam ∈ Set.Icc (-1 : ℝ) 1, |F lam 1 - 1| ≤ L * (1 - lam))
    (hFx : ∀ lam ∈ Set.Icc (-1 : ℝ) 1, ∀ x ∈ Set.Ioi (1 : ℝ), HasDerivAt (F lam) (Fx lam x) x)
    (hFx_cont : ContinuousOn (Function.uncurry Fx) (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici 1))
    (hFxx : ∀ lam ∈ Set.Icc (-1 : ℝ) 1, ∀ x ∈ Set.Ioi (1 : ℝ), HasDerivAt (Fx lam) (Fxx lam x) x)
    (hFxx_cont : ContinuousOn (Function.uncurry Fxx) (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ioi 1)) :
    let Φ : ℝ → ℝ := fun x ↦ ∫ lam in (-1 : ℝ)..1, F lam x / (x - lam)
    Filter.Tendsto
      (fun a : ℝ ↦
        (∫ x in a..R, legendreDiffOp g x * Φ x) -
          (∫ x in a..R, g x * legendreDiffOp Φ x))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds (-2 * g 1)) := by
  intro Φ
  have hgR_ev : g =ᶠ[nhds R] 0 := by
    have hnot : R ∉ tsupport g := fun h ↦ lt_irrefl R (hg_supp h)
    exact Filter.eventually_of_mem
      ((isClosed_closure : IsClosed (tsupport g)).isOpen_compl.mem_nhds hnot)
      fun x hx ↦ image_eq_zero_of_notMem_tsupport hx
  have hgR : g R = 0 := hgR_ev.eq_of_nhds
  have hdgR : deriv g R = 0 := by
    rw [hgR_ev.deriv_eq]; simp
  have hΦ_cd : ContDiffOn ℝ 2 Φ (Set.Ioi 1) :=
    contDiffOn_Φ_Ioi hF_cont hFx hFx_cont hFxx hFxx_cont
  have hsub12 : Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (1 : ℝ) 2 ⊆ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici 1 :=
    Set.prod_mono_right fun t ht ↦ ht.1
  have hlim1 := tendsto_mul_sq_sub_one_Φ_zero (hF_cont.mono hsub12)
  have hlim2 := legendre_boundary_limit_sharp (hF_cont.mono hsub12) hFlip
    (fun lam hlam x hx ↦ hFx lam hlam x hx.1) (hFx_cont.mono hsub12)
  have hdg_lim : Filter.Tendsto (deriv g) (nhdsWithin 1 (Set.Ioi 1)) (nhds (deriv g 1)) :=
    (hg.continuous_deriv (by norm_num)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hg_lim : Filter.Tendsto g (nhdsWithin 1 (Set.Ioi 1)) (nhds (g 1)) :=
    hg.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hcomb : Filter.Tendsto
      (fun a : ℝ ↦ -(((a ^ 2 - 1) * Φ a) * deriv g a) + g a * ((a ^ 2 - 1) * deriv Φ a))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds (-2 * g 1)) := by
    have ht := ((hlim1.mul hdg_lim).neg).add (hg_lim.mul hlim2)
    simpa [mul_comm] using ht
  refine hcomb.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hR] with a ha
  have hsub : Set.Icc a R ⊆ Set.Ioi (1 : ℝ) := fun x hx ↦ lt_of_lt_of_le ha.1 hx.1
  have hibp := legendreDiffOp_ibp isOpen_Ioi ha.2.le hsub hg.contDiffOn hΦ_cd
  rw [hibp, hgR, hdgR]
  ring

/-- Joint non-vacuity witness instantiating `tendsto_legendreDiffOp_weak_ibp` on the
zero-dimensional order parameter function $\mathcal{F}^{(0d)}(\lambda, x) = e^{-y(x - \lambda)}$
for all $y \in \mathbb{R}$, $R > 1$, and $C^2$ test functions $g$ with
$\mathrm{tsupport} g \subset (-\infty, R)$. -/
theorem tendsto_legendreDiffOp_weak_ibp_zeroDim (y : ℝ) {R : ℝ} (hR : 1 < R) {g : ℝ → ℝ}
    (hg : ContDiff ℝ 2 g) (hg_supp : tsupport g ⊆ Set.Iio R) :
    let Φ : ℝ → ℝ := fun x ↦ ∫ lam in (-1 : ℝ)..1, opfZeroDim y lam x / (x - lam)
    Filter.Tendsto
      (fun a : ℝ ↦
        (∫ x in a..R, legendreDiffOp g x * Φ x) -
          (∫ x in a..R, g x * legendreDiffOp Φ x))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds (-2 * g 1)) := by
  let Fx : ℝ → ℝ → ℝ := fun lam x ↦ -y * Real.exp (-y * (x - lam))
  let Fxx : ℝ → ℝ → ℝ := fun lam x ↦ y ^ 2 * Real.exp (-y * (x - lam))
  have hF_eq : Function.uncurry (opfZeroDim y) = fun p : ℝ × ℝ ↦ Real.exp (-y * (p.2 - p.1)) := by
    ext p; exact opfZeroDim_def y p.1 p.2
  have hF_cont : ContinuousOn (Function.uncurry (opfZeroDim y))
      (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici 1) := by
    rw [hF_eq]
    exact (by fun_prop : Continuous fun p : ℝ × ℝ ↦ Real.exp (-y * (p.2 - p.1))).continuousOn
  have hFx_cont : ContinuousOn (Function.uncurry Fx) (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici 1) :=
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦ -y * Real.exp (-y * (p.2 - p.1))).continuousOn
  have hFxx_cont : ContinuousOn (Function.uncurry Fxx) (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ioi 1) :=
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦ y ^ 2 * Real.exp (-y * (p.2 - p.1))).continuousOn
  have hFx : ∀ lam ∈ Set.Icc (-1 : ℝ) 1, ∀ x ∈ Set.Ioi (1 : ℝ),
      HasDerivAt (opfZeroDim y lam) (Fx lam x) x := by
    intro lam _ x _
    have hfn : opfZeroDim y lam = fun t ↦ Real.exp (-y * (t - lam)) :=
      funext fun t ↦ opfZeroDim_def y lam t
    rw [hfn]
    have hm : HasDerivAt (fun t : ℝ ↦ -y * (t - lam)) (-y) x := by
      simpa using ((hasDerivAt_id x).sub_const lam).const_mul (-y)
    convert hm.exp using 1
    dsimp [Fx]; ring
  have hFxx : ∀ lam ∈ Set.Icc (-1 : ℝ) 1, ∀ x ∈ Set.Ioi (1 : ℝ),
      HasDerivAt (Fx lam) (Fxx lam x) x := by
    intro lam _ x _
    have hm : HasDerivAt (fun t : ℝ ↦ -y * (t - lam)) (-y) x := by
      simpa using ((hasDerivAt_id x).sub_const lam).const_mul (-y)
    convert hm.exp.const_mul (-y) using 1
    dsimp [Fxx]; ring
  have hFlip : ∃ L : ℝ, ∀ lam ∈ Set.Icc (-1 : ℝ) 1, |opfZeroDim y lam 1 - 1| ≤ L * (1 - lam) := by
    refine ⟨|y| * Real.exp (2 * |y|), fun lam hlam ↦ ?_⟩
    rw [opfZeroDim_def]
    by_cases h1 : lam = 1
    · subst h1; simp
    · have hlt : lam < 1 := lt_of_le_of_ne hlam.2 h1
      have hd : ∀ t ∈ Set.Ioo lam 1,
          HasDerivAt (fun s : ℝ ↦ Real.exp (-y * (1 - s))) (y * Real.exp (-y * (1 - t))) t := by
        intro t _
        have hm : HasDerivAt (fun s : ℝ ↦ -y * (1 - s)) y t := by
          convert ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).const_mul (-y) using 1
          · ext s; simp
          · ring
        convert hm.exp using 1
        ring
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ Real.exp (-y * (1 - s)))
        (fun t : ℝ ↦ y * Real.exp (-y * (1 - t))) hlt (by fun_prop : Continuous _).continuousOn hd
      rw [sub_self, mul_zero, Real.exp_zero, eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hslope
      have hc1 : 0 ≤ 1 - c := by linarith [hc.2]
      have hc2 : 1 - c ≤ 2 := by linarith [hlam.1, hc.1]
      have hexp : Real.exp (-y * (1 - c)) ≤ Real.exp (2 * |y|) := by
        apply Real.exp_le_exp.mpr
        calc -y * (1 - c) ≤ |-y * (1 - c)| := le_abs_self _
          _ = |y| * (1 - c) := by rw [abs_mul, abs_neg, abs_of_nonneg hc1]
          _ ≤ |y| * 2 := mul_le_mul_of_nonneg_left hc2 (abs_nonneg y)
          _ = 2 * |y| := by ring
      calc |Real.exp (-y * (1 - lam)) - 1|
          = |-(y * Real.exp (-y * (1 - c)) * (1 - lam))| := by congr 1; linarith [hslope]
        _ = |y| * Real.exp (-y * (1 - c)) * (1 - lam) := by
            rw [abs_neg, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
              abs_of_pos (sub_pos.mpr hlt)]
        _ ≤ |y| * Real.exp (2 * |y|) * (1 - lam) := by
            gcongr
  exact tendsto_legendreDiffOp_weak_ibp hR hg hg_supp hF_cont hFlip hFx hFx_cont hFxx hFxx_cont

end

end Papers.arxiv_2308_05682
