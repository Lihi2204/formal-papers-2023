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
public import Papers.arxiv_2308_05682.SigmaModel
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Zero-Dimensional Exact Eigenvalue Densities and Two Non-Equivalent Channels

Evaluation of the connected nonlinear $\sigma$-model eigenvalue density for the
zero-dimensional order parameter function $\mathcal{F}^{(0d)}(\lambda, x) = e^{-y(x - \lambda)}$
in the single-channel ($M = 1$) and two-equivalent-channel ($M = 2$) cases, positivity of
$\rho_{0d, M=1}(u, v)$ for all $y > 0$, the confluent limit $\gamma_2 \to \gamma_1$ of the
two-channel radial integrand, and the closed-form eigenvalue density for two non-equivalent
channels $\gamma_1 \ne \gamma_2$.

## Main declarations

- `legendreDiffOp_zeroDimOneChannel_integral`: evaluates $\mathcal{L}_x \Phi_{0d,1}(x) =
  2 e^{-y x}(y \cosh y - \sinh y\,(1 - y x))$ for $x > 1$.
- `connectedDensity_zeroDimOneChannel`: proves `connectedDensity 1 (opfZeroDim y) γ u v =
  densityZeroDimOneChannel y γ u v` for $(u, v) \ne (0, \gamma)$.
- `densityZeroDimOneChannel_pos`: proves $0 < \rho_{0d, M=1}(u, v)$ for all $y > 0$,
  $\gamma > 0$, and $v > 0$.
- `legendreDiffOp_zeroDimTwoChannel_integral`: evaluates $\mathcal{L}_x \Phi_{0d,2}(x)$
  for $x > 1$.
- `connectedDensity_zeroDimTwoChannel`: proves `connectedDensity 2 (opfZeroDim y) γ u v =
  densityZeroDimTwoChannel y γ u v` for $(u, v) \ne (0, \gamma)$.
- `twoChannel_integrand_tendsto`: confluent limit $x_2 \to x_1$ of the two-channel
  integrand matching $M = 2$.
- `twoChannelDensity_zeroDim_eq`: explicit closed form of
  `twoChannelDensity (opfZeroDim y) γ₁ γ₂ u v` for two non-equivalent channels.
- `densityZeroDimTwoChannel_pos`: proves $0 < \rho_{0d, M=2}(u, v)$ for all $y > 0$,
  $\gamma > 0$, and $v > 0$.
- `twoChannelDensity_zeroDim_witness`: joint non-vacuity witness instantiating
  `twoChannelDensity_zeroDim_eq` and positivity at $(1, 1, 2, 1, 2)$.

## Source correspondence

- `K-eigenvalues.tex` (`arXiv:2308.05682v1`):
  Section 2.2 (Eqs. `\ref{twochannonequiv}`, `\ref{xdefnoneq}`, `\ref{singlechan0d}`,
  and `\ref{2chan0dequiv}`).

## Formalization notes

- Eqs. `\ref{twochannonequiv}`, `\ref{singlechan0d}`, and `\ref{2chan0dequiv}` in
  `arXiv:2308.05682v1` contain typographical omissions repaired in the statements above and verified
  by counterexamples in `Papers/arxiv-2308.05682/ErrataExamples.lean` and
  `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2308_05682

public section

/-! ### 1. Zero-Dimensional Single-Channel Eigenvalue Density (`singlechan0d`) -/

private lemma hasDerivAt_exp_neg_mul_sub (y x lam : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-y * (t - lam)))
      (Real.exp (-y * (x - lam)) * (-y)) x := by
  have hsub : HasDerivAt (fun t : ℝ ↦ t - lam) 1 x := by
    simpa using (hasDerivAt_id x).sub_const lam
  have hmul : HasDerivAt (fun t : ℝ ↦ -y * (t - lam)) (-y) x := by
    simpa using hsub.const_mul (-y)
  simpa [Function.comp_def] using (Real.hasDerivAt_exp (-y * (x - lam))).comp x hmul

private lemma hasDerivAt_opfZeroDim_div (y x lam : ℝ) (hxl : x ≠ lam) :
    HasDerivAt (fun t ↦ opfZeroDim y lam t / (t - lam))
      (-Real.exp (-y * (x - lam)) * (y * (x - lam) + 1) / (x - lam) ^ 2) x := by
  have hfn : (fun t ↦ opfZeroDim y lam t / (t - lam)) =
      fun t ↦ Real.exp (-y * (t - lam)) / (t - lam) :=
    funext fun t ↦ by rw [opfZeroDim_def]
  rw [hfn]
  have hsub : HasDerivAt (fun t : ℝ ↦ t - lam) 1 x := by
    simpa using (hasDerivAt_id x).sub_const lam
  convert (hasDerivAt_exp_neg_mul_sub y x lam).div hsub (sub_ne_zero.mpr hxl) using 1
  field_simp [sub_ne_zero.mpr hxl]
  ring

private lemma hasDerivAt_neg_opfZeroDim_div_lam (y x lam : ℝ) (hxl : x ≠ lam) :
    HasDerivAt (fun lam' ↦ -(opfZeroDim y lam' x / (x - lam')))
      (-Real.exp (-y * (x - lam)) * (y * (x - lam) + 1) / (x - lam) ^ 2) lam := by
  have hfn : (fun lam' ↦ -(opfZeroDim y lam' x / (x - lam'))) =
      fun lam' ↦ -(Real.exp (-y * (x - lam')) / (x - lam')) :=
    funext fun lam' ↦ by rw [opfZeroDim_def]
  rw [hfn]
  have hsub : HasDerivAt (fun lam' : ℝ ↦ x - lam') (-1) lam := by
    convert (hasDerivAt_const lam x).sub (hasDerivAt_id lam) using 1
    · ext t; simp
    · ring
  have hexp : HasDerivAt (fun lam' : ℝ ↦ Real.exp (-y * (x - lam')))
      (Real.exp (-y * (x - lam)) * y) lam := by
    have hmul : HasDerivAt (fun lam' : ℝ ↦ -y * (x - lam')) y lam := by
      convert hsub.const_mul (-y) using 1
      ring
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (-y * (x - lam))).comp lam hmul
  convert (hexp.div hsub (sub_ne_zero.mpr hxl)).neg using 1
  field_simp [sub_ne_zero.mpr hxl]
  ring

private lemma hasDerivAt_zeroDimOneChannel_integral (y : ℝ) {x : ℝ} (hx : 1 < x) :
    HasDerivAt (fun x' ↦ ∫ lam in (-1 : ℝ)..1, opfZeroDim y lam x' / (x' - lam))
      (Real.exp (-y * (x + 1)) / (x + 1) - Real.exp (-y * (x - 1)) / (x - 1)) x := by
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc (-1 : ℝ) 1)
  have hμ_fin : MeasureTheory.IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  set δ : ℝ := (x - 1) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  set s : Set ℝ := Set.Ioo (x - δ) (x + δ)
  have hs_mem : s ∈ nhds x := Ioo_mem_nhds (by linarith) (by linarith)
  have hs_lo : ∀ x' ∈ s, 1 + δ ≤ x' := by
    intro x' hx'
    have h1 : x - δ < x' := hx'.1
    dsimp [δ] at h1 ⊢
    linarith
  have hs_hi : ∀ x' ∈ s, x' ≤ x + δ := fun x' hx' ↦ hx'.2.le
  let G : ℝ → ℝ → ℝ := fun x' lam ↦ opfZeroDim y lam x' / (x' - lam)
  let G' : ℝ → ℝ → ℝ := fun x' lam ↦
    -Real.exp (-y * (x' - lam)) * (y * (x' - lam) + 1) / (x' - lam) ^ 2
  have hG_cont : ∀ x' ∈ s, ContinuousOn (G x') (Set.Icc (-1 : ℝ) 1) := by
    intro x' hx'
    have hfn : G x' = fun lam ↦ Real.exp (-y * (x' - lam)) / (x' - lam) :=
      funext fun lam ↦ by dsimp [G]; rw [opfZeroDim_def]
    rw [hfn]
    have hden : ∀ lam ∈ Set.Icc (-1 : ℝ) 1, x' - lam ≠ 0 :=
      fun lam hlam ↦ by linarith [hs_lo x' hx', hlam.2]
    fun_prop (disch := assumption)
  have hG'_cont : ContinuousOn (G' x) (Set.Icc (-1 : ℝ) 1) := by
    have hden : ∀ lam ∈ Set.Icc (-1 : ℝ) 1, (x - lam) ^ 2 ≠ 0 :=
      fun lam hlam ↦ pow_ne_zero 2 (by linarith [hlam.2])
    dsimp [G']; fun_prop (disch := assumption)
  have hF_meas : ∀ᶠ x' in nhds x, MeasureTheory.AEStronglyMeasurable (G x') μ :=
    Filter.eventually_of_mem hs_mem fun x' hx' ↦
      ((hG_cont x' hx').mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hF_int : MeasureTheory.Integrable (G x) μ :=
    ((hG_cont x (mem_of_mem_nhds hs_mem)).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hF'_meas : MeasureTheory.AEStronglyMeasurable (G' x) μ :=
    (hG'_cont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  set M : ℝ := x + δ + 1
  set B : ℝ := Real.exp (|y| * M) * (|y| * M + 1) / δ ^ 2
  have h_bound : ∀ᵐ lam ∂μ, ∀ x' ∈ s, ‖G' x' lam‖ ≤ B := by
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
    refine Filter.Eventually.of_forall fun lam hlam x' hx' ↦ ?_
    have hxl_lo : δ ≤ x' - lam := by linarith [hs_lo x' hx', hlam.2]
    have hxl_hi : x' - lam ≤ M := by dsimp [M]; linarith [hs_hi x' hx', hlam.1]
    have hxl_pos : 0 < x' - lam := lt_of_lt_of_le hδ hxl_lo
    dsimp [G', B]
    rw [abs_div, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _), abs_sq]
    have hexp_le : Real.exp (-y * (x' - lam)) ≤ Real.exp (|y| * M) := by
      apply Real.exp_le_exp.mpr
      calc -y * (x' - lam) ≤ |-y * (x' - lam)| := le_abs_self _
        _ = |y| * (x' - lam) := by rw [abs_mul, abs_neg, abs_of_pos hxl_pos]
        _ ≤ |y| * M := mul_le_mul_of_nonneg_left hxl_hi (abs_nonneg y)
    have hlin_le : |y * (x' - lam) + 1| ≤ |y| * M + 1 := by
      calc |y * (x' - lam) + 1| ≤ |y * (x' - lam)| + |1| := abs_add_le _ _
        _ = |y| * (x' - lam) + 1 := by rw [abs_mul, abs_of_pos hxl_pos, abs_one]
        _ ≤ |y| * M + 1 := by
            linarith [mul_le_mul_of_nonneg_left hxl_hi (abs_nonneg y)]
    exact div_le_div₀ (by positivity)
      (mul_le_mul hexp_le hlin_le (abs_nonneg _) (Real.exp_nonneg _))
      (sq_pos_of_pos hδ) (pow_le_pow_left₀ hδ.le hxl_lo 2)
  have h_diff : ∀ᵐ lam ∂μ, ∀ x' ∈ s, HasDerivAt (fun t ↦ G t lam) (G' x' lam) x' := by
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
    refine Filter.Eventually.of_forall fun lam hlam x' hx' ↦ ?_
    exact hasDerivAt_opfZeroDim_div y x' lam (by linarith [hs_lo x' hx', hlam.2])
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_mem hF_meas hF_int
    hF'_meas h_bound (MeasureTheory.integrable_const B) h_diff).2
  have hΦ_eq : (fun x' ↦ ∫ lam in (-1 : ℝ)..1, opfZeroDim y lam x' / (x' - lam)) =
      fun x' ↦ ∫ lam, G x' lam ∂μ :=
    funext fun _ ↦ intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)
  rw [hΦ_eq]
  have hftc : (∫ lam, G' x lam ∂μ) =
      Real.exp (-y * (x + 1)) / (x + 1) - Real.exp (-y * (x - 1)) / (x - 1) := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun lam ↦ -(opfZeroDim y lam x / (x - lam)))
        (fun lam hlam ↦ by
          rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hlam
          exact hasDerivAt_neg_opfZeroDim_div_lam y x lam (by linarith [hlam.2]))
        (hG'_cont.intervalIntegrable_of_Icc (by norm_num))]
    rw [opfZeroDim_def, opfZeroDim_def]
    ring_nf
  rwa [hftc] at hmain

private lemma contDiffAt_of_hasDerivAt_Ioi {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Ioi (1 : ℝ), HasDerivAt f (f' x) x)
    (hf' : ContDiffOn ℝ 1 f' (Set.Ioi 1)) {x : ℝ} (hx : 1 < x) :
    ContDiffAt ℝ 2 f x := by
  have h2 : ContDiffOn ℝ 2 f (Set.Ioi 1) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun t ht ↦ (hf t ht).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    exact hf'.congr fun t ht ↦ (hf t ht).deriv
  exact h2.contDiffAt (isOpen_Ioi.mem_nhds hx)

private lemma contDiffAt_zeroDimOneChannel_integral (y : ℝ) {x : ℝ} (hx : 1 < x) :
    ContDiffAt ℝ 2 (fun x' ↦ ∫ lam in (-1 : ℝ)..1, opfZeroDim y lam x' / (x' - lam)) x := by
  refine contDiffAt_of_hasDerivAt_Ioi (fun x' hx' ↦ hasDerivAt_zeroDimOneChannel_integral y hx')
    ?_ hx
  have h1 : ∀ x' ∈ Set.Ioi (1 : ℝ), x' + 1 ≠ 0 := fun x' hx' ↦ by
    rw [Set.mem_Ioi] at hx'; linarith
  have h2 : ∀ x' ∈ Set.Ioi (1 : ℝ), x' - 1 ≠ 0 := fun x' hx' ↦ by
    rw [Set.mem_Ioi] at hx'; linarith
  fun_prop (disch := assumption)

/-- Evaluation of the Legendre-type differential operator $\mathcal{L}_x$ on the
zero-dimensional single-channel radial integral (`singlechan0d`): for $x > 1$,
$\mathcal{L}_x \int_{-1}^1 \frac{e^{-y(x - \lambda)}}{x - \lambda}\,d\lambda
= 2 e^{-y x}\left(y\cosh y - \sinh y\,(1 - y x)\right)$. -/
theorem legendreDiffOp_zeroDimOneChannel_integral (y : ℝ) {x : ℝ} (hx : 1 < x) :
    legendreDiffOp (fun x' ↦ ∫ lam in (-1 : ℝ)..1, opfZeroDim y lam x' / (x' - lam)) x =
      2 * Real.exp (-y * x) * (y * Real.cosh y - Real.sinh y * (1 - y * x)) := by
  rw [legendreDiffOp_def]
  have hev : (fun t ↦ (t ^ 2 - 1) *
      deriv (fun x' ↦ ∫ lam in (-1 : ℝ)..1, opfZeroDim y lam x' / (x' - lam)) t) =ᶠ[nhds x]
      fun t ↦ -2 * Real.exp (-y * t) * (t * Real.sinh y + Real.cosh y) := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    rw [Set.mem_Ioi] at ht
    rw [(hasDerivAt_zeroDimOneChannel_integral y ht).deriv]
    have ht1 : t - 1 ≠ 0 := by linarith
    have ht2 : t + 1 ≠ 0 := by linarith
    have hexp_sub : Real.exp (-y * (t - 1)) = Real.exp (-y * t) * Real.exp y := by
      rw [← Real.exp_add]; ring_nf
    have hexp_add : Real.exp (-y * (t + 1)) = Real.exp (-y * t) * Real.exp (-y) := by
      rw [← Real.exp_add]; ring_nf
    rw [hexp_sub, hexp_add, Real.sinh_eq, Real.cosh_eq]
    field_simp [ht1, ht2]
    ring
  rw [hev.deriv_eq]
  have hexp : HasDerivAt (fun t : ℝ ↦ -2 * Real.exp (-y * t))
      (-2 * (Real.exp (-y * x) * (-y))) x := by
    have hmul : HasDerivAt (fun t : ℝ ↦ -y * t) (-y) x := by
      simpa using (hasDerivAt_id x).const_mul (-y)
    exact ((Real.hasDerivAt_exp (-y * x)).comp x hmul).const_mul (-2)
  have hlin : HasDerivAt (fun t : ℝ ↦ t * Real.sinh y + Real.cosh y) (Real.sinh y) x := by
    simpa using ((hasDerivAt_id x).mul_const (Real.sinh y)).add_const (Real.cosh y)
  convert (hexp.mul hlin).deriv using 1
  ring

/-- Eq. `\ref{singlechan0d}`: for $M = 1$, $\gamma > 0$, $v > 0$, and $(u, v) \ne (0, \gamma)$,
the connected eigenvalue density `connectedDensity 1 (opfZeroDim y) γ u v` equals the explicit
closed-form expression `densityZeroDimOneChannel y γ u v`. -/
theorem connectedDensity_zeroDimOneChannel (y : ℝ) {γ u v : ℝ}
    (hγ : 0 < γ) (hv : 0 < v) (huv : u ≠ 0 ∨ v ≠ γ) :
    connectedDensity 1 (opfZeroDim y) γ u v = densityZeroDimOneChannel y γ u v := by
  have huv' : ¬(u = 0 ∧ v = γ) := fun h ↦ huv.elim (fun hu ↦ hu h.1) (fun hv' ↦ hv' h.2)
  have hx : 1 < cartanVar γ u v := one_lt_cartanVar hγ hv huv'
  let Φ : ℝ → ℝ := fun x' ↦ ∫ lam in (-1 : ℝ)..1, opfZeroDim y lam x' / (x' - lam)
  have hcongr : ∀ u' v', 1 < cartanVar γ u' v' →
      (∫ lam in (-1 : ℝ)..1, (cartanVar γ u' v' - lam) ^ 1 *
        iteratedDeriv (1 - 1) (fun t ↦ opfZeroDim y lam t / (t - lam) ^ 2) (cartanVar γ u' v')) =
      Φ (cartanVar γ u' v') := by
    intro u' v' hx'
    refine intervalIntegral.integral_congr fun lam hlam ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hlam
    have hxl : cartanVar γ u' v' - lam ≠ 0 := by linarith [hlam.2]
    simp only [Nat.sub_self, iteratedDeriv_zero, pow_one]
    field_simp [hxl]
  have hcont : ContinuousAt (fun p : ℝ × ℝ ↦ cartanVar γ p.1 p.2) (u, v) := by
    rw [show (fun p : ℝ × ℝ ↦ cartanVar γ p.1 p.2) =
      fun p : ℝ × ℝ ↦ (p.1 ^ 2 + p.2 ^ 2 + γ ^ 2) / (2 * γ * p.2) from
      funext fun p ↦ cartanVar_def γ p.1 p.2]
    have hden : 2 * γ * v ≠ 0 := by positivity
    fun_prop (disch := assumption)
  have hopen : ∀ᶠ p : ℝ × ℝ in nhds (u, v), 1 < cartanVar γ p.1 p.2 :=
    hcont.eventually (Ioi_mem_nhds hx)
  have hopen_u : ∀ᶠ u' in nhds u, 1 < cartanVar γ u' v :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds hopen
  have hopen_v : ∀ᶠ v' in nhds v, 1 < cartanVar γ u v' :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds hopen
  have hdu : (fun u' ↦ deriv (fun u'' ↦
      ∫ lam in (-1 : ℝ)..1, (cartanVar γ u'' v - lam) ^ 1 *
        iteratedDeriv (1 - 1) (fun t ↦ opfZeroDim y lam t / (t - lam) ^ 2)
          (cartanVar γ u'' v)) u') =ᶠ[nhds u]
      fun u' ↦ deriv (fun u'' ↦ Φ (cartanVar γ u'' v)) u' :=
    hopen_u.eventually_nhds.mono fun _ hu' ↦
      Filter.EventuallyEq.deriv_eq (hu'.mono fun u'' hu'' ↦ hcongr u'' v hu'')
  have hdv : (fun v' ↦ deriv (fun v'' ↦
      ∫ lam in (-1 : ℝ)..1, (cartanVar γ u v'' - lam) ^ 1 *
        iteratedDeriv (1 - 1) (fun t ↦ opfZeroDim y lam t / (t - lam) ^ 2)
          (cartanVar γ u v'')) v') =ᶠ[nhds v]
      fun v' ↦ deriv (fun v'' ↦ Φ (cartanVar γ u v'')) v' :=
    hopen_v.eventually_nhds.mono fun _ hv' ↦
      Filter.EventuallyEq.deriv_eq (hv'.mono fun v'' hv'' ↦ hcongr u v'' hv'')
  rw [connectedDensity_def, densityZeroDimOneChannel_def]
  have hlap_eq : planarLaplacian (fun u' v' ↦
      ∫ lam in (-1 : ℝ)..1, (cartanVar γ u' v' - lam) ^ 1 *
        iteratedDeriv (1 - 1) (fun t ↦ opfZeroDim y lam t / (t - lam) ^ 2)
          (cartanVar γ u' v')) u v =
      planarLaplacian (fun u' v' ↦ Φ (cartanVar γ u' v')) u v := by
    rw [planarLaplacian_def, planarLaplacian_def, hdu.deriv_eq, hdv.deriv_eq]
  rw [hlap_eq, planarLaplacian_comp_cartanVar hγ hv (contDiffAt_zeroDimOneChannel_integral y hx),
    legendreDiffOp_zeroDimOneChannel_integral y hx]
  simp only [Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
  have hv2 : v ^ 2 ≠ 0 := by positivity
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hv2, hpi]
  ring

/-- Positivity of the zero-dimensional single-channel eigenvalue density
$\rho_{0d, M=1}(u, v) > 0$ for all $y > 0$, $\gamma > 0$, and $v > 0$. -/
theorem densityZeroDimOneChannel_pos {y γ u v : ℝ} (hy : 0 < y) (hγ : 0 < γ) (hv : 0 < v) :
    0 < densityZeroDimOneChannel y γ u v := by
  rw [densityZeroDimOneChannel_def]
  dsimp only
  have hx1 : 1 ≤ cartanVar γ u v := one_le_cartanVar hγ hv
  have hsinh_pos : 0 < Real.sinh y := Real.sinh_pos_iff.mpr hy
  have hy_le : y ≤ y * cartanVar γ u v := by nlinarith
  have hmono : y * Real.cosh y - Real.sinh y * (1 - y) ≤
      y * Real.cosh y - Real.sinh y * (1 - y * cartanVar γ u v) := by
    nlinarith
  have hexp_form : 2 * (y * Real.cosh y - Real.sinh y * (1 - y)) =
      (2 * y - 1) * Real.exp y + Real.exp (-y) := by
    rw [Real.cosh_eq, Real.sinh_eq]
    ring
  have hf_pos : 0 < (2 * y - 1) * Real.exp y + Real.exp (-y) := by
    let f : ℝ → ℝ := fun t ↦ (2 * t - 1) * Real.exp t + Real.exp (-t)
    have hf_deriv : ∀ t : ℝ, HasDerivAt f ((2 * t + 1) * Real.exp t - Real.exp (-t)) t := by
      intro t
      have h1 : HasDerivAt (fun s : ℝ ↦ (2 * s - 1) * Real.exp s)
          (2 * Real.exp t + (2 * t - 1) * Real.exp t) t := by
        have ha : HasDerivAt (fun s : ℝ ↦ 2 * s - 1) 2 t := by
          simpa using ((hasDerivAt_id t).const_mul 2).sub_const 1
        exact ha.mul (Real.hasDerivAt_exp t)
      have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (Real.exp (-t) * (-1)) t := by
        simpa [Function.comp_def] using (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
      convert h1.add h2 using 1
      ring
    have hstrict : StrictMonoOn f (Set.Ici 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici 0)
        (fun t _ ↦ (hf_deriv t).continuousAt.continuousWithinAt) fun t ht ↦ ?_
      rw [interior_Ici, Set.mem_Ioi] at ht
      rw [(hf_deriv t).deriv]
      have he1 : 1 < Real.exp t := Real.one_lt_exp_iff.mpr ht
      have he2 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
      nlinarith
    have hf0 : f 0 = 0 := by dsimp [f]; norm_num
    have hlt := hstrict (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy.le) hy
    rw [hf0] at hlt
    exact hlt
  have hfac_pos : 0 < y * Real.cosh y - Real.sinh y * (1 - y * cartanVar γ u v) := by
    linarith
  have hpref : 0 < 1 / (2 * Real.pi * v ^ 2) := by positivity
  exact mul_pos (mul_pos hpref (Real.exp_pos _)) hfac_pos

/-! ### 2. Zero-Dimensional Two-Channel Eigenvalue Density (`2chan0dequiv`) -/

private lemma iteratedDeriv_one_opfZeroDim_div_sq (y x lam : ℝ) (hxl : x ≠ lam) :
    (x - lam) ^ 2 * iteratedDeriv 1 (fun t ↦ opfZeroDim y lam t / (t - lam) ^ 2) x =
      -y * Real.exp (-y * (x - lam)) - 2 * Real.exp (-y * (x - lam)) / (x - lam) := by
  rw [iteratedDeriv_one]
  have hfn : (fun t ↦ opfZeroDim y lam t / (t - lam) ^ 2) =
      fun t ↦ Real.exp (-y * (t - lam)) / (t - lam) ^ 2 :=
    funext fun t ↦ by rw [opfZeroDim_def]
  rw [hfn]
  have hsub : HasDerivAt (fun t : ℝ ↦ t - lam) 1 x := by
    simpa using (hasDerivAt_id x).sub_const lam
  have hden : HasDerivAt (fun t : ℝ ↦ (t - lam) ^ 2) ((2 : ℕ) * (x - lam) ^ 1 * 1) x := by
    convert (hasDerivAt_pow 2 (x - lam)).comp x hsub using 1
    rfl
  have hd : HasDerivAt (fun t ↦ Real.exp (-y * (t - lam)) / (t - lam) ^ 2) _ x :=
    (hasDerivAt_exp_neg_mul_sub y x lam).div hden (pow_ne_zero 2 (sub_ne_zero.mpr hxl))
  rw [hd.deriv]
  have hne : x - lam ≠ 0 := sub_ne_zero.mpr hxl
  field_simp [hne]
  ring

private lemma hasDerivAt_zeroDimTwoChannel_integrand (y x lam : ℝ) (hxl : x ≠ lam) :
    HasDerivAt (fun t ↦ -y * Real.exp (-y * (t - lam)) - 2 * Real.exp (-y * (t - lam)) / (t - lam))
      (y ^ 2 * Real.exp (-y * (x - lam)) +
        2 * Real.exp (-y * (x - lam)) * (y * (x - lam) + 1) / (x - lam) ^ 2) x := by
  have hdiv : HasDerivAt (fun t ↦ Real.exp (-y * (t - lam)) / (t - lam))
      (-Real.exp (-y * (x - lam)) * (y * (x - lam) + 1) / (x - lam) ^ 2) x := by
    have h := hasDerivAt_opfZeroDim_div y x lam hxl
    convert h using 1
    ext t; rw [opfZeroDim_def]
  convert ((hasDerivAt_exp_neg_mul_sub y x lam).const_mul (-y)).sub (hdiv.const_mul 2) using 1
  · ext t; simp only [Pi.sub_apply]; ring
  · ring

private lemma hasDerivAt_neg_zeroDimTwoChannel_integrand_lam (y x lam : ℝ) (hxl : x ≠ lam) :
    HasDerivAt
      (fun lam' ↦ y * Real.exp (-y * (x - lam')) + 2 * Real.exp (-y * (x - lam')) / (x - lam'))
      (y ^ 2 * Real.exp (-y * (x - lam)) +
        2 * Real.exp (-y * (x - lam)) * (y * (x - lam) + 1) / (x - lam) ^ 2) lam := by
  have hsub : HasDerivAt (fun lam' : ℝ ↦ x - lam') (-1) lam := by
    convert (hasDerivAt_const lam x).sub (hasDerivAt_id lam) using 1
    · ext t; simp
    · ring
  have hexp : HasDerivAt (fun lam' : ℝ ↦ Real.exp (-y * (x - lam')))
      (Real.exp (-y * (x - lam)) * y) lam := by
    have hmul : HasDerivAt (fun lam' : ℝ ↦ -y * (x - lam')) y lam := by
      convert hsub.const_mul (-y) using 1
      ring
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (-y * (x - lam))).comp lam hmul
  have hdiv : HasDerivAt (fun lam' ↦ -(Real.exp (-y * (x - lam')) / (x - lam')))
      (-Real.exp (-y * (x - lam)) * (y * (x - lam) + 1) / (x - lam) ^ 2) lam := by
    have h := hasDerivAt_neg_opfZeroDim_div_lam y x lam hxl
    convert h using 1
    ext lam'; rw [opfZeroDim_def]
  convert (hexp.const_mul y).sub (hdiv.const_mul 2) using 1
  · ext lam'; simp only [Pi.sub_apply]; ring
  · ring

private lemma hasDerivAt_zeroDimTwoChannel_integral (y : ℝ) {x : ℝ} (hx : 1 < x) :
    HasDerivAt (fun x' ↦ ∫ lam in (-1 : ℝ)..1,
        (x' - lam) ^ 2 * iteratedDeriv 1 (fun t ↦ opfZeroDim y lam t / (t - lam) ^ 2) x')
      (y * (Real.exp (-y * (x - 1)) - Real.exp (-y * (x + 1))) +
        2 * (Real.exp (-y * (x - 1)) / (x - 1) - Real.exp (-y * (x + 1)) / (x + 1))) x := by
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc (-1 : ℝ) 1)
  have hμ_fin : MeasureTheory.IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  set δ : ℝ := (x - 1) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  set s : Set ℝ := Set.Ioo (x - δ) (x + δ)
  have hs_mem : s ∈ nhds x := Ioo_mem_nhds (by linarith) (by linarith)
  have hs_lo : ∀ x' ∈ s, 1 + δ ≤ x' := by
    intro x' hx'
    have h1 : x - δ < x' := hx'.1
    dsimp [δ] at h1 ⊢
    linarith
  have hs_hi : ∀ x' ∈ s, x' ≤ x + δ := fun x' hx' ↦ hx'.2.le
  let G : ℝ → ℝ → ℝ := fun x' lam ↦
    -y * Real.exp (-y * (x' - lam)) - 2 * Real.exp (-y * (x' - lam)) / (x' - lam)
  let G' : ℝ → ℝ → ℝ := fun x' lam ↦
    y ^ 2 * Real.exp (-y * (x' - lam)) +
      2 * Real.exp (-y * (x' - lam)) * (y * (x' - lam) + 1) / (x' - lam) ^ 2
  have hG_cont : ∀ x' ∈ s, ContinuousOn (G x') (Set.Icc (-1 : ℝ) 1) := by
    intro x' hx'
    have hden : ∀ lam ∈ Set.Icc (-1 : ℝ) 1, x' - lam ≠ 0 :=
      fun lam hlam ↦ by linarith [hs_lo x' hx', hlam.2]
    dsimp [G]; fun_prop (disch := assumption)
  have hG'_cont : ContinuousOn (G' x) (Set.Icc (-1 : ℝ) 1) := by
    have hden : ∀ lam ∈ Set.Icc (-1 : ℝ) 1, (x - lam) ^ 2 ≠ 0 :=
      fun lam hlam ↦ pow_ne_zero 2 (by linarith [hlam.2])
    dsimp [G']; fun_prop (disch := assumption)
  have hF_meas : ∀ᶠ x' in nhds x, MeasureTheory.AEStronglyMeasurable (G x') μ :=
    Filter.eventually_of_mem hs_mem fun x' hx' ↦
      ((hG_cont x' hx').mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hF_int : MeasureTheory.Integrable (G x) μ :=
    ((hG_cont x (mem_of_mem_nhds hs_mem)).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hF'_meas : MeasureTheory.AEStronglyMeasurable (G' x) μ :=
    (hG'_cont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  set M : ℝ := x + δ + 1
  set B : ℝ := y ^ 2 * Real.exp (|y| * M) +
    2 * Real.exp (|y| * M) * (|y| * M + 1) / δ ^ 2
  have h_bound : ∀ᵐ lam ∂μ, ∀ x' ∈ s, ‖G' x' lam‖ ≤ B := by
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
    refine Filter.Eventually.of_forall fun lam hlam x' hx' ↦ ?_
    have hxl_lo : δ ≤ x' - lam := by linarith [hs_lo x' hx', hlam.2]
    have hxl_hi : x' - lam ≤ M := by dsimp [M]; linarith [hs_hi x' hx', hlam.1]
    have hxl_pos : 0 < x' - lam := lt_of_lt_of_le hδ hxl_lo
    dsimp [G', B]
    have hexp_le : Real.exp (-y * (x' - lam)) ≤ Real.exp (|y| * M) := by
      apply Real.exp_le_exp.mpr
      calc -y * (x' - lam) ≤ |-y * (x' - lam)| := le_abs_self _
        _ = |y| * (x' - lam) := by rw [abs_mul, abs_neg, abs_of_pos hxl_pos]
        _ ≤ |y| * M := mul_le_mul_of_nonneg_left hxl_hi (abs_nonneg y)
    have hlin_le : |y * (x' - lam) + 1| ≤ |y| * M + 1 := by
      calc |y * (x' - lam) + 1| ≤ |y * (x' - lam)| + |1| := abs_add_le _ _
        _ = |y| * (x' - lam) + 1 := by rw [abs_mul, abs_of_pos hxl_pos, abs_one]
        _ ≤ |y| * M + 1 := by linarith [mul_le_mul_of_nonneg_left hxl_hi (abs_nonneg y)]
    have h1 : |y ^ 2 * Real.exp (-y * (x' - lam))| ≤ y ^ 2 * Real.exp (|y| * M) := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg y), abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left hexp_le (sq_nonneg y)
    have h2 : |2 * Real.exp (-y * (x' - lam)) * (y * (x' - lam) + 1) / (x' - lam) ^ 2| ≤
        2 * Real.exp (|y| * M) * (|y| * M + 1) / δ ^ 2 := by
      rw [abs_div, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos (Real.exp_pos _), abs_sq]
      exact div_le_div₀ (by positivity)
        (mul_le_mul (mul_le_mul_of_nonneg_left hexp_le zero_le_two) hlin_le
          (abs_nonneg _) (by positivity))
        (sq_pos_of_pos hδ) (pow_le_pow_left₀ hδ.le hxl_lo 2)
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have h_diff : ∀ᵐ lam ∂μ, ∀ x' ∈ s, HasDerivAt (fun t ↦ G t lam) (G' x' lam) x' := by
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
    refine Filter.Eventually.of_forall fun lam hlam x' hx' ↦ ?_
    exact hasDerivAt_zeroDimTwoChannel_integrand y x' lam (by linarith [hs_lo x' hx', hlam.2])
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_mem hF_meas hF_int
    hF'_meas h_bound (MeasureTheory.integrable_const B) h_diff).2
  have hev_int : (fun x' ↦ ∫ lam in (-1 : ℝ)..1,
      (x' - lam) ^ 2 * iteratedDeriv 1 (fun t ↦ opfZeroDim y lam t / (t - lam) ^ 2) x') =ᶠ[
      nhds x] fun x' ↦ ∫ lam, G x' lam ∂μ := by
    filter_upwards [Ioi_mem_nhds hx] with x' hx'
    rw [Set.mem_Ioi] at hx'
    rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    refine intervalIntegral.integral_congr fun lam hlam ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hlam
    exact iteratedDeriv_one_opfZeroDim_div_sq y x' lam (by linarith [hlam.2])
  have hftc : (∫ lam, G' x lam ∂μ) =
      y * (Real.exp (-y * (x - 1)) - Real.exp (-y * (x + 1))) +
        2 * (Real.exp (-y * (x - 1)) / (x - 1) - Real.exp (-y * (x + 1)) / (x + 1)) := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun lam ↦ y * Real.exp (-y * (x - lam)) + 2 * Real.exp (-y * (x - lam)) / (x - lam))
        (fun lam hlam ↦ by
          rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hlam
          exact hasDerivAt_neg_zeroDimTwoChannel_integrand_lam y x lam (by linarith [hlam.2]))
        (hG'_cont.intervalIntegrable_of_Icc (by norm_num))]
    ring_nf
  have hmain' := hmain.congr_of_eventuallyEq hev_int
  rwa [hftc] at hmain'

private lemma contDiffAt_zeroDimTwoChannel_integral (y : ℝ) {x : ℝ} (hx : 1 < x) :
    ContDiffAt ℝ 2 (fun x' ↦ ∫ lam in (-1 : ℝ)..1,
      (x' - lam) ^ 2 * iteratedDeriv 1 (fun t ↦ opfZeroDim y lam t / (t - lam) ^ 2) x') x := by
  refine contDiffAt_of_hasDerivAt_Ioi (fun x' hx' ↦ hasDerivAt_zeroDimTwoChannel_integral y hx')
    ?_ hx
  have h1 : ∀ x' ∈ Set.Ioi (1 : ℝ), x' - 1 ≠ 0 := fun x' hx' ↦ by
    rw [Set.mem_Ioi] at hx'; linarith
  have h2 : ∀ x' ∈ Set.Ioi (1 : ℝ), x' + 1 ≠ 0 := fun x' hx' ↦ by
    rw [Set.mem_Ioi] at hx'; linarith
  fun_prop (disch := assumption)

/-- Evaluation of the Legendre-type differential operator $\mathcal{L}_x$ on the
zero-dimensional two-channel radial integral (`2chan0dequiv`): for $x > 1$,
$\mathcal{L}_x \int_{-1}^1 (x - \lambda)^2 \frac{\partial}{\partial x}
\left[\frac{e^{-y(x - \lambda)}}{(x - \lambda)^2}\right]\,d\lambda
= -2 e^{-y x}\left(\sinh y\,(y^2(x^2 - 1) - 2 y x) +
2(y\cosh y - \sinh y\,(1 - y x))\right)$. -/
theorem legendreDiffOp_zeroDimTwoChannel_integral (y : ℝ) {x : ℝ} (hx : 1 < x) :
    legendreDiffOp (fun x' ↦ ∫ lam in (-1 : ℝ)..1,
        (x' - lam) ^ 2 * iteratedDeriv 1 (fun t ↦ opfZeroDim y lam t / (t - lam) ^ 2) x') x =
      -2 * Real.exp (-y * x) *
        (Real.sinh y * (y ^ 2 * (x ^ 2 - 1) - 2 * y * x) +
          2 * (y * Real.cosh y - Real.sinh y * (1 - y * x))) := by
  rw [legendreDiffOp_def]
  have hev : (fun t ↦ (t ^ 2 - 1) *
      deriv (fun x' ↦ ∫ lam in (-1 : ℝ)..1,
        (x' - lam) ^ 2 * iteratedDeriv 1 (fun t' ↦ opfZeroDim y lam t' / (t' - lam) ^ 2) x') t) =ᶠ[
      nhds x]
      fun t ↦ 2 * Real.exp (-y * t) *
        (y * (t ^ 2 - 1) * Real.sinh y + 2 * (t * Real.sinh y + Real.cosh y)) := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    rw [Set.mem_Ioi] at ht
    rw [(hasDerivAt_zeroDimTwoChannel_integral y ht).deriv]
    have ht1 : t - 1 ≠ 0 := by linarith
    have ht2 : t + 1 ≠ 0 := by linarith
    have hexp_sub : Real.exp (-y * (t - 1)) = Real.exp (-y * t) * Real.exp y := by
      rw [← Real.exp_add]; ring_nf
    have hexp_add : Real.exp (-y * (t + 1)) = Real.exp (-y * t) * Real.exp (-y) := by
      rw [← Real.exp_add]; ring_nf
    rw [hexp_sub, hexp_add, Real.sinh_eq, Real.cosh_eq]
    field_simp [ht1, ht2]
    ring
  rw [hev.deriv_eq]
  have hexp : HasDerivAt (fun t : ℝ ↦ 2 * Real.exp (-y * t))
      (2 * (Real.exp (-y * x) * (-y))) x := by
    have hmul : HasDerivAt (fun t : ℝ ↦ -y * t) (-y) x := by
      simpa using (hasDerivAt_id x).const_mul (-y)
    exact ((Real.hasDerivAt_exp (-y * x)).comp x hmul).const_mul 2
  have hpoly : HasDerivAt
      (fun t : ℝ ↦ y * (t ^ 2 - 1) * Real.sinh y + 2 * (t * Real.sinh y + Real.cosh y))
      (y * (2 * x) * Real.sinh y + 2 * Real.sinh y) x := by
    have hp1 : HasDerivAt (fun t : ℝ ↦ y * (t ^ 2 - 1) * Real.sinh y)
        (y * ((2 : ℕ) * x ^ 1) * Real.sinh y) x :=
      (((hasDerivAt_pow 2 x).sub_const 1).const_mul y).mul_const (Real.sinh y)
    have hp2 : HasDerivAt (fun t : ℝ ↦ 2 * (t * Real.sinh y + Real.cosh y))
        (2 * Real.sinh y) x := by
      simpa using (((hasDerivAt_id x).mul_const (Real.sinh y)).add_const (Real.cosh y)).const_mul 2
    convert hp1.add hp2 using 1
    ring
  convert (hexp.mul hpoly).deriv using 1
  ring

/-- Eq. `\ref{2chan0dequiv}`: for $M = 2$ equivalent channels, $\gamma > 0$, $v > 0$, and
$(u, v) \ne (0, \gamma)$, the connected eigenvalue density
`connectedDensity 2 (opfZeroDim y) γ u v` equals `densityZeroDimTwoChannel y γ u v`. -/
theorem connectedDensity_zeroDimTwoChannel (y : ℝ) {γ u v : ℝ}
    (hγ : 0 < γ) (hv : 0 < v) (huv : u ≠ 0 ∨ v ≠ γ) :
    connectedDensity 2 (opfZeroDim y) γ u v = densityZeroDimTwoChannel y γ u v := by
  have huv' : ¬(u = 0 ∧ v = γ) := fun h ↦ huv.elim (fun hu ↦ hu h.1) (fun hv' ↦ hv' h.2)
  have hx : 1 < cartanVar γ u v := one_lt_cartanVar hγ hv huv'
  let Φ : ℝ → ℝ := fun x' ↦ ∫ lam in (-1 : ℝ)..1,
    (x' - lam) ^ 2 * iteratedDeriv 1 (fun t ↦ opfZeroDim y lam t / (t - lam) ^ 2) x'
  rw [connectedDensity_def, densityZeroDimTwoChannel_def]
  simp only [Nat.add_one_sub_one, Nat.factorial_one, Nat.cast_one, pow_one, div_one]
  rw [planarLaplacian_comp_cartanVar hγ hv (contDiffAt_zeroDimTwoChannel_integral y hx),
    legendreDiffOp_zeroDimTwoChannel_integral y hx]
  have hv2 : v ^ 2 ≠ 0 := by positivity
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hv2, hpi]
  ring

/-! ### 3. Two Non-Equivalent Channels $\gamma_1 \ne \gamma_2$ (`twochannonequiv`) -/

/-- Confluent limit $x_2 \to x_1$ of the two-channel radial integrand in
Eq. `\ref{twochannonequiv}`: as $x_2 \to x_1$ ($x_2 \ne x_1$),
$-\frac{F(x_1) - F(x_2)}{x_1 - x_2} + \frac{F(x_1)}{x_1 - \lambda} + \frac{F(x_2)}{x_2 - \lambda}
\to -(x_1 - \lambda)^2 \frac{d}{dx_1}\left[\frac{F(x_1)}{(x_1 - \lambda)^2}\right]$,
recovering the $M = 2$ equivalent-channel integrand with sign $(-1)^{2-1}/(2-1)! = -1$. -/
theorem twoChannel_integrand_tendsto {lam x₁ : ℝ} (hlam : lam ∈ Set.Icc (-1 : ℝ) 1)
    (hx₁ : 1 < x₁) {F : ℝ → ℝ} (hF : DifferentiableAt ℝ F x₁) :
    Filter.Tendsto
      (fun x₂ : ℝ ↦ -((F x₁ - F x₂) / (x₁ - x₂)) + (F x₁ / (x₁ - lam) + F x₂ / (x₂ - lam)))
      (nhdsWithin x₁ {x₂ | x₂ ≠ x₁})
      (nhds (-((x₁ - lam) ^ 2 * iteratedDeriv 1 (fun t ↦ F t / (t - lam) ^ 2) x₁))) := by
  have hxl : x₁ - lam ≠ 0 := by linarith [hlam.2]
  have hslope : Filter.Tendsto (fun x₂ : ℝ ↦ (F x₁ - F x₂) / (x₁ - x₂))
      (nhdsWithin x₁ {x₂ | x₂ ≠ x₁}) (nhds (deriv F x₁)) := by
    have h1 := hasDerivAt_iff_tendsto_slope.mp hF.hasDerivAt
    have hcongr : slope F x₁ =ᶠ[nhdsWithin x₁ {x₂ | x₂ ≠ x₁}]
        fun x₂ : ℝ ↦ (F x₁ - F x₂) / (x₁ - x₂) := by
      filter_upwards [self_mem_nhdsWithin] with x₂ hx₂
      rw [slope_def_field]
      have hne1 : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr hx₂
      have hne2 : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx₂.symm
      field_simp [hne1, hne2]
      ring
    exact h1.congr' hcongr
  have hcontF : Filter.Tendsto F (nhdsWithin x₁ {x₂ | x₂ ≠ x₁}) (nhds (F x₁)) :=
    hF.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hsub_lim : Filter.Tendsto (fun x₂ : ℝ ↦ x₂ - lam)
      (nhdsWithin x₁ {x₂ | x₂ ≠ x₁}) (nhds (x₁ - lam)) :=
    ((continuous_id.sub continuous_const).tendsto x₁).mono_left nhdsWithin_le_nhds
  have hlim := hslope.neg.add
    ((tendsto_const_nhds (x := F x₁ / (x₁ - lam))).add (hcontF.div hsub_lim hxl))
  have hrhs : -((x₁ - lam) ^ 2 * iteratedDeriv 1 (fun t ↦ F t / (t - lam) ^ 2) x₁) =
      -deriv F x₁ + (F x₁ / (x₁ - lam) + F x₁ / (x₁ - lam)) := by
    rw [iteratedDeriv_one]
    have hsub : HasDerivAt (fun t : ℝ ↦ t - lam) 1 x₁ := by
      simpa using (hasDerivAt_id x₁).sub_const lam
    have hden : HasDerivAt (fun t : ℝ ↦ (t - lam) ^ 2) ((2 : ℕ) * (x₁ - lam) ^ 1 * 1) x₁ := by
      convert (hasDerivAt_pow 2 (x₁ - lam)).comp x₁ hsub using 1
      rfl
    have hd : HasDerivAt (fun t ↦ F t / (t - lam) ^ 2) _ x₁ :=
      hF.hasDerivAt.div hden (pow_ne_zero 2 hxl)
    rw [hd.deriv]
    field_simp [hxl]
    ring
  convert hlim using 1
  rw [hrhs]

private lemma inner_grad_cartanVar {γ₁ γ₂ u v : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hv : 0 < v) :
    deriv (fun u' ↦ cartanVar γ₁ u' v) u * deriv (fun u' ↦ cartanVar γ₂ u' v) u +
      deriv (fun v' ↦ cartanVar γ₁ u v') v * deriv (fun v' ↦ cartanVar γ₂ u v') v =
        (cartanVar γ₁ u v * cartanVar γ₂ u v - 1) / v ^ 2 -
          (γ₁ - γ₂) ^ 2 / (2 * γ₁ * γ₂ * v ^ 2) := by
  have hu : ∀ γ : ℝ, deriv (fun u' ↦ cartanVar γ u' v) u = u / (γ * v) := by
    intro γ
    have hd : HasDerivAt (fun u' ↦ (u' ^ 2 + v ^ 2 + γ ^ 2) / (2 * γ * v)) (u / (γ * v)) u := by
      convert (((hasDerivAt_pow 2 u).add_const (v ^ 2)).add_const (γ ^ 2)).div_const
        (2 * γ * v) using 1
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
    have hfn : (fun u' ↦ cartanVar γ u' v) =
        fun u' ↦ (u' ^ 2 + v ^ 2 + γ ^ 2) / (2 * γ * v) :=
      funext fun u' ↦ cartanVar_def γ u' v
    rw [hfn, hd.deriv]
  have hv_der : ∀ {γ : ℝ}, 0 < γ →
      deriv (fun v' ↦ cartanVar γ u v') v = (v ^ 2 - u ^ 2 - γ ^ 2) / (2 * γ * v ^ 2) := by
    intro γ hγ
    have hnum : HasDerivAt (fun v' : ℝ ↦ u ^ 2 + v' ^ 2 + γ ^ 2) (2 * v) v := by
      convert (((hasDerivAt_pow 2 v).const_add (u ^ 2)).add_const (γ ^ 2)) using 1
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    have hden : HasDerivAt (fun v' : ℝ ↦ 2 * γ * v') (2 * γ) v := by
      simpa using (hasDerivAt_id v).const_mul (2 * γ)
    have hd : HasDerivAt (fun v' ↦ (u ^ 2 + v' ^ 2 + γ ^ 2) / (2 * γ * v'))
        ((v ^ 2 - u ^ 2 - γ ^ 2) / (2 * γ * v ^ 2)) v := by
      convert hnum.div hden (by positivity) using 1
      field_simp; ring
    have hfn : (fun v' ↦ cartanVar γ u v') =
        fun v' ↦ (u ^ 2 + v' ^ 2 + γ ^ 2) / (2 * γ * v') :=
      funext fun v' ↦ cartanVar_def γ u v'
    rw [hfn, hd.deriv]
  rw [hu γ₁, hu γ₂, hv_der hγ₁, hv_der hγ₂, cartanVar_def, cartanVar_def]
  field_simp
  ring

private lemma secondDeriv_dividedDiff_curve {f a b : ℝ → ℝ} {s : ℝ}
    (ha : ContDiffAt ℝ 2 a s) (hb : ContDiffAt ℝ 2 b s)
    (hf1 : ContDiffAt ℝ 3 f (a s)) (hf2 : ContDiffAt ℝ 3 f (b s))
    (hab : a s ≠ b s) :
    deriv (fun s' ↦ deriv (fun s'' ↦ (f (a s'') - f (b s'')) / (a s'' - b s'')) s') s =
      (((deriv (deriv f) (a s) * (a s - b s) ^ 2 - 2 * deriv f (a s) * (a s - b s) +
          2 * (f (a s) - f (b s))) / (a s - b s) ^ 3) * (deriv a s) ^ 2 +
        2 * (((deriv f (a s) + deriv f (b s)) * (a s - b s) - 2 * (f (a s) - f (b s))) /
          (a s - b s) ^ 3) * (deriv a s * deriv b s) +
        ((-deriv (deriv f) (b s) * (a s - b s) ^ 2 - 2 * deriv f (b s) * (a s - b s) +
          2 * (f (a s) - f (b s))) / (a s - b s) ^ 3) * (deriv b s) ^ 2 +
        ((deriv f (a s) * (a s - b s) - (f (a s) - f (b s))) / (a s - b s) ^ 2) *
          deriv (deriv a) s +
        ((-deriv f (b s) * (a s - b s) + (f (a s) - f (b s))) / (a s - b s) ^ 2) *
          deriv (deriv b) s) := by
  let G1 : ℝ → ℝ → ℝ := fun p q ↦ (deriv f p * (p - q) - (f p - f q)) / (p - q) ^ 2
  let G2 : ℝ → ℝ → ℝ := fun p q ↦ (-deriv f q * (p - q) + (f p - f q)) / (p - q) ^ 2
  have h1_ev : (fun s' ↦ deriv (fun s'' ↦ (f (a s'') - f (b s'')) / (a s'' - b s'')) s') =ᶠ[nhds s]
      fun s' ↦ G1 (a s') (b s') * deriv a s' + G2 (a s') (b s') * deriv b s' := by
    have hne_ev : ∀ᶠ s' in nhds s, a s' ≠ b s' :=
      ((ha.continuousAt.sub hb.continuousAt).eventually_ne (sub_ne_zero.mpr hab)).mono
        fun _ h ↦ sub_ne_zero.mp h
    have hfa_ev : ∀ᶠ s' in nhds s, ContDiffAt ℝ 3 f (a s') :=
      ha.continuousAt.preimage_mem_nhds (hf1.eventually (by simp))
    have hfb_ev : ∀ᶠ s' in nhds s, ContDiffAt ℝ 3 f (b s') :=
      hb.continuousAt.preimage_mem_nhds (hf2.eventually (by simp))
    filter_upwards [hne_ev, hfa_ev, hfb_ev, ha.eventually (by simp), hb.eventually (by simp)] with
      s' hne hfa hfb ha' hb'
    have hfa_d : HasDerivAt (fun s'' ↦ f (a s'')) (deriv f (a s') * deriv a s') s' :=
      (hfa.differentiableAt (by simp)).hasDerivAt.comp s'
        (ha'.differentiableAt (by simp)).hasDerivAt
    have hfb_d : HasDerivAt (fun s'' ↦ f (b s'')) (deriv f (b s') * deriv b s') s' :=
      (hfb.differentiableAt (by simp)).hasDerivAt.comp s'
        (hb'.differentiableAt (by simp)).hasDerivAt
    have hd : HasDerivAt (fun s'' ↦ (f (a s'') - f (b s'')) / (a s'' - b s'')) _ s' :=
      (hfa_d.sub hfb_d).div
        ((ha'.differentiableAt (by simp)).hasDerivAt.sub
          (hb'.differentiableAt (by simp)).hasDerivAt)
        (sub_ne_zero.mpr hne)
    rw [hd.deriv]
    dsimp [G1, G2]
    have hne' : a s' - b s' ≠ 0 := sub_ne_zero.mpr hne
    field_simp [hne']
    ring
  rw [h1_ev.deriv_eq]
  have hdf1 : HasDerivAt f (deriv f (a s)) (a s) := (hf1.differentiableAt (by simp)).hasDerivAt
  have hdf2 : HasDerivAt f (deriv f (b s)) (b s) := (hf2.differentiableAt (by simp)).hasDerivAt
  have hddf1 : HasDerivAt (deriv f) (deriv (deriv f) (a s)) (a s) :=
    ((hf1.derivWithin (m := 2) (by norm_num)).differentiableAt (by simp)).hasDerivAt
  have hddf2 : HasDerivAt (deriv f) (deriv (deriv f) (b s)) (b s) :=
    ((hf2.derivWithin (m := 2) (by norm_num)).differentiableAt (by simp)).hasDerivAt
  have hda : HasDerivAt a (deriv a s) s := (ha.differentiableAt (by simp)).hasDerivAt
  have hdb : HasDerivAt b (deriv b s) s := (hb.differentiableAt (by simp)).hasDerivAt
  have hdda : HasDerivAt (deriv a) (deriv (deriv a) s) s :=
    ((ha.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)).hasDerivAt
  have hddb : HasDerivAt (deriv b) (deriv (deriv b) s) s :=
    ((hb.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)).hasDerivAt
  have hfa_s : HasDerivAt (fun s' ↦ f (a s')) (deriv f (a s) * deriv a s) s :=
    hdf1.comp s hda
  have hfb_s : HasDerivAt (fun s' ↦ f (b s')) (deriv f (b s) * deriv b s) s :=
    hdf2.comp s hdb
  have hdfa_s : HasDerivAt (fun s' ↦ deriv f (a s')) (deriv (deriv f) (a s) * deriv a s) s :=
    hddf1.comp s hda
  have hdfbw_s : HasDerivAt (fun s' ↦ deriv f (b s')) (deriv (deriv f) (b s) * deriv b s) s :=
    hddf2.comp s hdb
  have hdiff_s : HasDerivAt (fun s' ↦ a s' - b s') (deriv a s - deriv b s) s := hda.sub hdb
  have hden_s : HasDerivAt (fun s' ↦ (a s' - b s') ^ 2)
      ((2 : ℕ) * (a s - b s) ^ 1 * (deriv a s - deriv b s)) s := by
    convert (hasDerivAt_pow 2 (a s - b s)).comp s hdiff_s using 1
    rfl
  have hne_s : a s - b s ≠ 0 := sub_ne_zero.mpr hab
  have hG1_s : HasDerivAt (fun s' ↦ G1 (a s') (b s'))
      (((deriv (deriv f) (a s) * deriv a s * (a s - b s) +
          deriv f (a s) * (deriv a s - deriv b s) -
          (deriv f (a s) * deriv a s - deriv f (b s) * deriv b s)) * (a s - b s) ^ 2 -
        (deriv f (a s) * (a s - b s) - (f (a s) - f (b s))) *
          ((2 : ℕ) * (a s - b s) ^ 1 * (deriv a s - deriv b s))) /
        ((a s - b s) ^ 2) ^ 2) s :=
    ((hdfa_s.mul hdiff_s).sub (hfa_s.sub hfb_s)).div hden_s (pow_ne_zero 2 hne_s)
  have hG2_s : HasDerivAt (fun s' ↦ G2 (a s') (b s'))
      (((-(deriv (deriv f) (b s) * deriv b s) * (a s - b s) +
          (-deriv f (b s)) * (deriv a s - deriv b s) +
          (deriv f (a s) * deriv a s - deriv f (b s) * deriv b s)) * (a s - b s) ^ 2 -
        (-deriv f (b s) * (a s - b s) + (f (a s) - f (b s))) *
          ((2 : ℕ) * (a s - b s) ^ 1 * (deriv a s - deriv b s))) /
        ((a s - b s) ^ 2) ^ 2) s :=
    (((hdfbw_s.neg.mul hdiff_s).add (hfa_s.sub hfb_s))).div hden_s (pow_ne_zero 2 hne_s)
  have htot : HasDerivAt
      (fun s' ↦ G1 (a s') (b s') * deriv a s' + G2 (a s') (b s') * deriv b s') _ s :=
    (hG1_s.mul hdda).add (hG2_s.mul hddb)
  rw [htot.deriv]
  dsimp [G1, G2]
  field_simp [hne_s]
  ring

private lemma planarLaplacian_dividedDiff_cartanVar {f : ℝ → ℝ} {γ₁ γ₂ u v : ℝ}
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hv : 0 < v)
    (hx12 : cartanVar γ₁ u v ≠ cartanVar γ₂ u v)
    (hf1 : ContDiffAt ℝ 3 f (cartanVar γ₁ u v))
    (hf2 : ContDiffAt ℝ 3 f (cartanVar γ₂ u v)) :
    planarLaplacian
      (fun u' v' ↦ (f (cartanVar γ₁ u' v') - f (cartanVar γ₂ u' v')) /
        (cartanVar γ₁ u' v' - cartanVar γ₂ u' v')) u v =
      (1 / v ^ 2) *
        (((cartanVar γ₁ u v ^ 2 - 1) * deriv (deriv f) (cartanVar γ₁ u v) -
            (cartanVar γ₂ u v ^ 2 - 1) * deriv (deriv f) (cartanVar γ₂ u v)) /
            (cartanVar γ₁ u v - cartanVar γ₂ u v) -
          ((γ₁ - γ₂) ^ 2 / (γ₁ * γ₂)) *
            (((deriv f (cartanVar γ₁ u v) + deriv f (cartanVar γ₂ u v)) *
                (cartanVar γ₁ u v - cartanVar γ₂ u v) -
              2 * (f (cartanVar γ₁ u v) - f (cartanVar γ₂ u v))) /
              (cartanVar γ₁ u v - cartanVar γ₂ u v) ^ 3)) := by
  have hca_u : ∀ γ : ℝ, ContDiffAt ℝ 2 (fun u' ↦ cartanVar γ u' v) u := by
    intro γ
    rw [show (fun u' ↦ cartanVar γ u' v) = fun u' ↦ (u' ^ 2 + v ^ 2 + γ ^ 2) / (2 * γ * v) from
      funext fun u' ↦ cartanVar_def γ u' v]
    fun_prop
  have hca_v : ∀ {γ : ℝ}, 0 < γ → ContDiffAt ℝ 2 (fun v' ↦ cartanVar γ u v') v := by
    intro γ hγ
    rw [show (fun v' ↦ cartanVar γ u v') = fun v' ↦ (u ^ 2 + v' ^ 2 + γ ^ 2) / (2 * γ * v') from
      funext fun v' ↦ cartanVar_def γ u v']
    have hden : 2 * γ * v ≠ 0 := by positivity
    fun_prop (disch := assumption)
  rw [planarLaplacian_def,
    secondDeriv_dividedDiff_curve (hca_u γ₁) (hca_u γ₂) hf1 hf2 hx12,
    secondDeriv_dividedDiff_curve (hca_v hγ₁) (hca_v hγ₂) hf1 hf2 hx12]
  have hg1 := gradNormSq_cartanVar (u := u) hγ₁ hv
  have hg2 := gradNormSq_cartanVar (u := u) hγ₂ hv
  have hgin := inner_grad_cartanVar (u := u) hγ₁ hγ₂ hv
  have hlap1 := planarLaplacian_cartanVar (u := u) hγ₁ hv
  have hlap2 := planarLaplacian_cartanVar (u := u) hγ₂ hv
  rw [planarLaplacian_def] at hlap1 hlap2
  set x₁ := cartanVar γ₁ u v
  set x₂ := cartanVar γ₂ u v
  have hne : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx12
  have hv2 : v ^ 2 ≠ 0 := by positivity
  have hγ12 : γ₁ * γ₂ ≠ 0 := by positivity
  calc
    _ = ((deriv (deriv f) x₁ * (x₁ - x₂) ^ 2 - 2 * deriv f x₁ * (x₁ - x₂) +
            2 * (f x₁ - f x₂)) / (x₁ - x₂) ^ 3) *
          ((deriv (fun u' ↦ cartanVar γ₁ u' v) u) ^ 2 +
            (deriv (fun v' ↦ cartanVar γ₁ u v') v) ^ 2) +
        2 * (((deriv f x₁ + deriv f x₂) * (x₁ - x₂) - 2 * (f x₁ - f x₂)) / (x₁ - x₂) ^ 3) *
          (deriv (fun u' ↦ cartanVar γ₁ u' v) u * deriv (fun u' ↦ cartanVar γ₂ u' v) u +
            deriv (fun v' ↦ cartanVar γ₁ u v') v * deriv (fun v' ↦ cartanVar γ₂ u v') v) +
        ((-deriv (deriv f) x₂ * (x₁ - x₂) ^ 2 - 2 * deriv f x₂ * (x₁ - x₂) +
            2 * (f x₁ - f x₂)) / (x₁ - x₂) ^ 3) *
          ((deriv (fun u' ↦ cartanVar γ₂ u' v) u) ^ 2 +
            (deriv (fun v' ↦ cartanVar γ₂ u v') v) ^ 2) +
        ((deriv f x₁ * (x₁ - x₂) - (f x₁ - f x₂)) / (x₁ - x₂) ^ 2) *
          (deriv (fun u' ↦ deriv (fun u'' ↦ cartanVar γ₁ u'' v) u') u +
            deriv (fun v' ↦ deriv (fun v'' ↦ cartanVar γ₁ u v'') v') v) +
        ((-deriv f x₂ * (x₁ - x₂) + (f x₁ - f x₂)) / (x₁ - x₂) ^ 2) *
          (deriv (fun u' ↦ deriv (fun u'' ↦ cartanVar γ₂ u'' v) u') u +
            deriv (fun v' ↦ deriv (fun v'' ↦ cartanVar γ₂ u v'') v') v) := by ring
    _ = ((deriv (deriv f) x₁ * (x₁ - x₂) ^ 2 - 2 * deriv f x₁ * (x₁ - x₂) +
            2 * (f x₁ - f x₂)) / (x₁ - x₂) ^ 3) * ((x₁ ^ 2 - 1) / v ^ 2) +
        2 * (((deriv f x₁ + deriv f x₂) * (x₁ - x₂) - 2 * (f x₁ - f x₂)) / (x₁ - x₂) ^ 3) *
          ((x₁ * x₂ - 1) / v ^ 2 - (γ₁ - γ₂) ^ 2 / (2 * γ₁ * γ₂ * v ^ 2)) +
        ((-deriv (deriv f) x₂ * (x₁ - x₂) ^ 2 - 2 * deriv f x₂ * (x₁ - x₂) +
            2 * (f x₁ - f x₂)) / (x₁ - x₂) ^ 3) * ((x₂ ^ 2 - 1) / v ^ 2) +
        ((deriv f x₁ * (x₁ - x₂) - (f x₁ - f x₂)) / (x₁ - x₂) ^ 2) * (2 * x₁ / v ^ 2) +
        ((-deriv f x₂ * (x₁ - x₂) + (f x₁ - f x₂)) / (x₁ - x₂) ^ 2) * (2 * x₂ / v ^ 2) := by
          rw [hg1, hg2, hgin, hlap1, hlap2]
    _ = _ := by field_simp [hne, hv2, hγ12]; ring

private lemma integral_exp_mul_Icc (y : ℝ) :
    (∫ lam in (-1 : ℝ)..1, Real.exp (y * lam)) * y = 2 * Real.sinh y := by
  by_cases hy : y = 0
  · subst hy; simp
  · have hd : ∀ lam ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ Real.exp (y * t) / y) (Real.exp (y * lam)) lam := by
      intro lam _
      have hmul : HasDerivAt (fun t : ℝ ↦ y * t) y lam := by
        simpa using (hasDerivAt_id lam).const_mul y
      have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (y * t)) (Real.exp (y * lam) * y) lam := by
        simpa [Function.comp_def] using (Real.hasDerivAt_exp (y * lam)).comp lam hmul
      convert hexp.div_const y using 1
      field_simp [hy]
    have hint : IntervalIntegrable (fun lam : ℝ ↦ Real.exp (y * lam)) MeasureTheory.volume (-1) 1 :=
      (by fun_prop : Continuous fun lam : ℝ ↦ Real.exp (y * lam)).intervalIntegrable (-1) 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint, Real.sinh_eq]
    field_simp [hy]

/-- Eq. `\ref{twochannonequiv}` in the zero-dimensional limit: for two non-equivalent channels
($\gamma_1, \gamma_2 > 0$, $v > 0$, $(u, v) \notin \{(0, \gamma_1), (0, \gamma_2)\}$, and
$x_1 \ne x_2$), `twoChannelDensity (opfZeroDim y) γ₁ γ₂ u v` evaluates to the sum of the two
single-channel densities plus the explicit cross-channel interaction terms. -/
theorem twoChannelDensity_zeroDim_eq (y : ℝ) {γ₁ γ₂ u v : ℝ}
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hv : 0 < v)
    (huv₁ : u ≠ 0 ∨ v ≠ γ₁) (huv₂ : u ≠ 0 ∨ v ≠ γ₂)
    (hx12 : cartanVar γ₁ u v ≠ cartanVar γ₂ u v) :
    twoChannelDensity (opfZeroDim y) γ₁ γ₂ u v =
      let x₁ := cartanVar γ₁ u v
      let x₂ := cartanVar γ₂ u v
      densityZeroDimOneChannel y γ₁ u v + densityZeroDimOneChannel y γ₂ u v -
        (y * Real.sinh y / (2 * Real.pi * v ^ 2)) *
          (((x₁ ^ 2 - 1) * Real.exp (-y * x₁) - (x₂ ^ 2 - 1) * Real.exp (-y * x₂)) /
            (x₁ - x₂)) -
        ((γ₁ - γ₂) ^ 2 / (2 * Real.pi * γ₁ * γ₂ * v ^ 2)) *
          ((Real.sinh y * (Real.exp (-y * x₁) + Real.exp (-y * x₂)) * (x₁ - x₂) +
            (∫ lam in (-1 : ℝ)..1, Real.exp (y * lam)) *
              (Real.exp (-y * x₁) - Real.exp (-y * x₂))) /
            (x₁ - x₂) ^ 3) := by
  have huv₁' : ¬(u = 0 ∧ v = γ₁) := fun h ↦ huv₁.elim (fun hu ↦ hu h.1) (fun hv' ↦ hv' h.2)
  have huv₂' : ¬(u = 0 ∧ v = γ₂) := fun h ↦ huv₂.elim (fun hu ↦ hu h.1) (fun hv' ↦ hv' h.2)
  have hx₁ : 1 < cartanVar γ₁ u v := one_lt_cartanVar hγ₁ hv huv₁'
  have hx₂ : 1 < cartanVar γ₂ u v := one_lt_cartanVar hγ₂ hv huv₂'
  set I0 : ℝ := ∫ lam in (-1 : ℝ)..1, Real.exp (y * lam)
  let Φ : ℝ → ℝ := fun x' ↦ ∫ lam in (-1 : ℝ)..1, opfZeroDim y lam x' / (x' - lam)
  let A : ℝ → ℝ → ℝ := fun u' v' ↦
    -I0 * ((Real.exp (-y * cartanVar γ₁ u' v') - Real.exp (-y * cartanVar γ₂ u' v')) /
      (cartanVar γ₁ u' v' - cartanVar γ₂ u' v'))
  let B1 : ℝ → ℝ → ℝ := fun u' v' ↦ Φ (cartanVar γ₁ u' v')
  let B2 : ℝ → ℝ → ℝ := fun u' v' ↦ Φ (cartanVar γ₂ u' v')
  have h_split : ∀ u' v', 1 < cartanVar γ₁ u' v' → 1 < cartanVar γ₂ u' v' →
      (-(∫ lam in (-1 : ℝ)..1,
          (opfZeroDim y lam (cartanVar γ₁ u' v') - opfZeroDim y lam (cartanVar γ₂ u' v')) /
            (cartanVar γ₁ u' v' - cartanVar γ₂ u' v')) +
        ∫ lam in (-1 : ℝ)..1,
          (opfZeroDim y lam (cartanVar γ₁ u' v') / (cartanVar γ₁ u' v' - lam) +
            opfZeroDim y lam (cartanVar γ₂ u' v') / (cartanVar γ₂ u' v' - lam))) =
      A u' v' + (B1 u' v' + B2 u' v') := by
    intro u' v' hx1' hx2'
    have h1 : (∫ lam in (-1 : ℝ)..1,
        (opfZeroDim y lam (cartanVar γ₁ u' v') - opfZeroDim y lam (cartanVar γ₂ u' v')) /
          (cartanVar γ₁ u' v' - cartanVar γ₂ u' v')) =
        I0 * ((Real.exp (-y * cartanVar γ₁ u' v') - Real.exp (-y * cartanVar γ₂ u' v')) /
          (cartanVar γ₁ u' v' - cartanVar γ₂ u' v')) := by
      rw [← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_congr fun lam _ ↦ ?_
      rw [opfZeroDim_def, opfZeroDim_def]
      have he1 : Real.exp (-y * (cartanVar γ₁ u' v' - lam)) =
          Real.exp (y * lam) * Real.exp (-y * cartanVar γ₁ u' v') := by
        rw [← Real.exp_add]; ring_nf
      have he2 : Real.exp (-y * (cartanVar γ₂ u' v' - lam)) =
          Real.exp (y * lam) * Real.exp (-y * cartanVar γ₂ u' v') := by
        rw [← Real.exp_add]; ring_nf
      rw [he1, he2]; ring
    have hint1 : IntervalIntegrable
        (fun lam ↦ opfZeroDim y lam (cartanVar γ₁ u' v') / (cartanVar γ₁ u' v' - lam))
        MeasureTheory.volume (-1) 1 := by
      refine ContinuousOn.intervalIntegrable fun lam hlam ↦ ?_
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hlam
      have hfn : (fun lam ↦ opfZeroDim y lam (cartanVar γ₁ u' v') / (cartanVar γ₁ u' v' - lam)) =
          fun lam ↦ Real.exp (-y * (cartanVar γ₁ u' v' - lam)) / (cartanVar γ₁ u' v' - lam) :=
        funext fun lam ↦ by rw [opfZeroDim_def]
      rw [hfn]
      have hden : cartanVar γ₁ u' v' - lam ≠ 0 := by linarith [hlam.2]
      fun_prop (disch := assumption)
    have hint2 : IntervalIntegrable
        (fun lam ↦ opfZeroDim y lam (cartanVar γ₂ u' v') / (cartanVar γ₂ u' v' - lam))
        MeasureTheory.volume (-1) 1 := by
      refine ContinuousOn.intervalIntegrable fun lam hlam ↦ ?_
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hlam
      have hfn : (fun lam ↦ opfZeroDim y lam (cartanVar γ₂ u' v') / (cartanVar γ₂ u' v' - lam)) =
          fun lam ↦ Real.exp (-y * (cartanVar γ₂ u' v' - lam)) / (cartanVar γ₂ u' v' - lam) :=
        funext fun lam ↦ by rw [opfZeroDim_def]
      rw [hfn]
      have hden : cartanVar γ₂ u' v' - lam ≠ 0 := by linarith [hlam.2]
      fun_prop (disch := assumption)
    rw [h1, intervalIntegral.integral_add hint1 hint2]
    dsimp [A, B1, B2, Φ]; ring
  have hcont_cv : ∀ {γ : ℝ}, 0 < γ → ContinuousAt (fun p : ℝ × ℝ ↦ cartanVar γ p.1 p.2) (u, v) := by
    intro γ hγ
    rw [show (fun p : ℝ × ℝ ↦ cartanVar γ p.1 p.2) =
      fun p : ℝ × ℝ ↦ (p.1 ^ 2 + p.2 ^ 2 + γ ^ 2) / (2 * γ * p.2) from
      funext fun p ↦ cartanVar_def γ p.1 p.2]
    have hden : 2 * γ * v ≠ 0 := by positivity
    fun_prop (disch := assumption)
  have hopen1 : ∀ᶠ p : ℝ × ℝ in nhds (u, v), 1 < cartanVar γ₁ p.1 p.2 :=
    (hcont_cv hγ₁).eventually (Ioi_mem_nhds hx₁)
  have hopen2 : ∀ᶠ p : ℝ × ℝ in nhds (u, v), 1 < cartanVar γ₂ p.1 p.2 :=
    (hcont_cv hγ₂).eventually (Ioi_mem_nhds hx₂)
  have hopen_ne : ∀ᶠ p : ℝ × ℝ in nhds (u, v), cartanVar γ₁ p.1 p.2 ≠ cartanVar γ₂ p.1 p.2 :=
    (((hcont_cv hγ₁).sub (hcont_cv hγ₂)).eventually_ne (sub_ne_zero.mpr hx12)).mono
      fun _ hp ↦ sub_ne_zero.mp hp
  have hopen : ∀ᶠ p : ℝ × ℝ in nhds (u, v),
      1 < cartanVar γ₁ p.1 p.2 ∧ 1 < cartanVar γ₂ p.1 p.2 ∧
        cartanVar γ₁ p.1 p.2 ≠ cartanVar γ₂ p.1 p.2 :=
    hopen1.and (hopen2.and hopen_ne)
  have hopen_u : ∀ᶠ u' in nhds u,
      1 < cartanVar γ₁ u' v ∧ 1 < cartanVar γ₂ u' v ∧
        cartanVar γ₁ u' v ≠ cartanVar γ₂ u' v :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds hopen
  have hopen_v : ∀ᶠ v' in nhds v,
      1 < cartanVar γ₁ u v' ∧ 1 < cartanVar γ₂ u v' ∧
        cartanVar γ₁ u v' ≠ cartanVar γ₂ u v' :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds hopen
  have hca_u : ∀ γ : ℝ, ContDiffAt ℝ 2 (fun u' ↦ cartanVar γ u' v) u := by
    intro γ
    rw [show (fun u' ↦ cartanVar γ u' v) = fun u' ↦ (u' ^ 2 + v ^ 2 + γ ^ 2) / (2 * γ * v) from
      funext fun u' ↦ cartanVar_def γ u' v]
    fun_prop
  have hca_v : ∀ {γ : ℝ}, 0 < γ → ContDiffAt ℝ 2 (fun v' ↦ cartanVar γ u v') v := by
    intro γ hγ
    rw [show (fun v' ↦ cartanVar γ u v') = fun v' ↦ (u ^ 2 + v' ^ 2 + γ ^ 2) / (2 * γ * v') from
      funext fun v' ↦ cartanVar_def γ u v']
    have hden : 2 * γ * v ≠ 0 := by positivity
    fun_prop (disch := assumption)
  have hB1_u : ContDiffAt ℝ 2 (fun u' ↦ B1 u' v) u := by
    dsimp [B1, Φ]; exact (contDiffAt_zeroDimOneChannel_integral y hx₁).comp u (hca_u γ₁)
  have hB1_v : ContDiffAt ℝ 2 (fun v' ↦ B1 u v') v := by
    dsimp [B1, Φ]; exact (contDiffAt_zeroDimOneChannel_integral y hx₁).comp v (hca_v hγ₁)
  have hB2_u : ContDiffAt ℝ 2 (fun u' ↦ B2 u' v) u := by
    dsimp [B2, Φ]; exact (contDiffAt_zeroDimOneChannel_integral y hx₂).comp u (hca_u γ₂)
  have hB2_v : ContDiffAt ℝ 2 (fun v' ↦ B2 u v') v := by
    dsimp [B2, Φ]; exact (contDiffAt_zeroDimOneChannel_integral y hx₂).comp v (hca_v hγ₂)
  have hA_u : ContDiffAt ℝ 2 (fun u' ↦ A u' v) u := by
    have hne : cartanVar γ₁ u v - cartanVar γ₂ u v ≠ 0 := sub_ne_zero.mpr hx12
    have h1 : ContDiffAt ℝ 2 (fun u' ↦ cartanVar γ₁ u' v) u := hca_u γ₁
    have h2 : ContDiffAt ℝ 2 (fun u' ↦ cartanVar γ₂ u' v) u := hca_u γ₂
    dsimp [A]; fun_prop (disch := assumption)
  have hA_v : ContDiffAt ℝ 2 (fun v' ↦ A u v') v := by
    have hne : cartanVar γ₁ u v - cartanVar γ₂ u v ≠ 0 := sub_ne_zero.mpr hx12
    have h1 : ContDiffAt ℝ 2 (fun v' ↦ cartanVar γ₁ u v') v := hca_v hγ₁
    have h2 : ContDiffAt ℝ 2 (fun v' ↦ cartanVar γ₂ u v') v := hca_v hγ₂
    dsimp [A]; fun_prop (disch := assumption)
  have hlap_congr : planarLaplacian (fun u' v' ↦
      -(∫ lam in (-1 : ℝ)..1,
          (opfZeroDim y lam (cartanVar γ₁ u' v') - opfZeroDim y lam (cartanVar γ₂ u' v')) /
            (cartanVar γ₁ u' v' - cartanVar γ₂ u' v')) +
        ∫ lam in (-1 : ℝ)..1,
          (opfZeroDim y lam (cartanVar γ₁ u' v') / (cartanVar γ₁ u' v' - lam) +
            opfZeroDim y lam (cartanVar γ₂ u' v') / (cartanVar γ₂ u' v' - lam))) u v =
      planarLaplacian (fun u' v' ↦ A u' v' + (B1 u' v' + B2 u' v')) u v := by
    rw [planarLaplacian_def, planarLaplacian_def]
    have hdu : (fun u' ↦ deriv (fun u'' ↦
        -(∫ lam in (-1 : ℝ)..1,
            (opfZeroDim y lam (cartanVar γ₁ u'' v) - opfZeroDim y lam (cartanVar γ₂ u'' v)) /
              (cartanVar γ₁ u'' v - cartanVar γ₂ u'' v)) +
          ∫ lam in (-1 : ℝ)..1,
            (opfZeroDim y lam (cartanVar γ₁ u'' v) / (cartanVar γ₁ u'' v - lam) +
              opfZeroDim y lam (cartanVar γ₂ u'' v) / (cartanVar γ₂ u'' v - lam))) u') =ᶠ[
        nhds u] fun u' ↦ deriv (fun u'' ↦ A u'' v + (B1 u'' v + B2 u'' v)) u' :=
      hopen_u.eventually_nhds.mono fun _ hu' ↦
        Filter.EventuallyEq.deriv_eq (hu'.mono fun u'' hu'' ↦ h_split u'' v hu''.1 hu''.2.1)
    have hdv : (fun v' ↦ deriv (fun v'' ↦
        -(∫ lam in (-1 : ℝ)..1,
            (opfZeroDim y lam (cartanVar γ₁ u v'') - opfZeroDim y lam (cartanVar γ₂ u v'')) /
              (cartanVar γ₁ u v'' - cartanVar γ₂ u v'')) +
          ∫ lam in (-1 : ℝ)..1,
            (opfZeroDim y lam (cartanVar γ₁ u v'') / (cartanVar γ₁ u v'' - lam) +
              opfZeroDim y lam (cartanVar γ₂ u v'') / (cartanVar γ₂ u v'' - lam))) v') =ᶠ[
        nhds v] fun v' ↦ deriv (fun v'' ↦ A u v'' + (B1 u v'' + B2 u v'')) v' :=
      hopen_v.eventually_nhds.mono fun _ hv' ↦
        Filter.EventuallyEq.deriv_eq (hv'.mono fun v'' hv'' ↦ h_split u v'' hv''.1 hv''.2.1)
    rw [hdu.deriv_eq, hdv.deriv_eq]
  have hlap_add2 : ∀ {f g : ℝ → ℝ → ℝ},
      ContDiffAt ℝ 2 (fun u' ↦ f u' v) u → ContDiffAt ℝ 2 (fun u' ↦ g u' v) u →
      ContDiffAt ℝ 2 (fun v' ↦ f u v') v → ContDiffAt ℝ 2 (fun v' ↦ g u v') v →
      planarLaplacian (fun u' v' ↦ f u' v' + g u' v') u v =
        planarLaplacian f u v + planarLaplacian g u v := by
    intro f g hfu hgu hfv hgv
    rw [planarLaplacian_def, planarLaplacian_def, planarLaplacian_def]
    have hpu : (fun u' ↦ deriv (fun u'' ↦ f u'' v + g u'' v) u') =ᶠ[nhds u]
        fun u' ↦ deriv (fun u'' ↦ f u'' v) u' + deriv (fun u'' ↦ g u'' v) u' :=
      ((hfu.eventually (by simp)).and (hgu.eventually (by simp))).mono fun _ h ↦
        deriv_add (h.1.differentiableAt (by simp)) (h.2.differentiableAt (by simp))
    have hpv : (fun v' ↦ deriv (fun v'' ↦ f u v'' + g u v'') v') =ᶠ[nhds v]
        fun v' ↦ deriv (fun v'' ↦ f u v'') v' + deriv (fun v'' ↦ g u v'') v' :=
      ((hfv.eventually (by simp)).and (hgv.eventually (by simp))).mono fun _ h ↦
        deriv_add (h.1.differentiableAt (by simp)) (h.2.differentiableAt (by simp))
    have hd_u : deriv (fun u' ↦ deriv (fun u'' ↦ f u'' v) u' + deriv (fun u'' ↦ g u'' v) u') u =
        deriv (fun u' ↦ deriv (fun u'' ↦ f u'' v) u') u +
          deriv (fun u' ↦ deriv (fun u'' ↦ g u'' v) u') u :=
      (((hfu.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)).hasDerivAt.add
        ((hgu.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)).hasDerivAt).deriv
    have hd_v : deriv (fun v' ↦ deriv (fun v'' ↦ f u v'') v' + deriv (fun v'' ↦ g u v'') v') v =
        deriv (fun v' ↦ deriv (fun v'' ↦ f u v'') v') v +
          deriv (fun v' ↦ deriv (fun v'' ↦ g u v'') v') v :=
      (((hfv.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)).hasDerivAt.add
        ((hgv.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)).hasDerivAt).deriv
    rw [hpu.deriv_eq, hpv.deriv_eq, hd_u, hd_v]
    ring
  have hlap_B1 : (1 / (4 * Real.pi)) * planarLaplacian B1 u v =
      densityZeroDimOneChannel y γ₁ u v := by
    rw [planarLaplacian_comp_cartanVar hγ₁ hv (contDiffAt_zeroDimOneChannel_integral y hx₁),
      legendreDiffOp_zeroDimOneChannel_integral y hx₁, densityZeroDimOneChannel_def]
    have hv2 : v ^ 2 ≠ 0 := by positivity
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hv2, hpi]; ring
  have hlap_B2 : (1 / (4 * Real.pi)) * planarLaplacian B2 u v =
      densityZeroDimOneChannel y γ₂ u v := by
    rw [planarLaplacian_comp_cartanVar hγ₂ hv (contDiffAt_zeroDimOneChannel_integral y hx₂),
      legendreDiffOp_zeroDimOneChannel_integral y hx₂, densityZeroDimOneChannel_def]
    have hv2 : v ^ 2 ≠ 0 := by positivity
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hv2, hpi]; ring
  have hlap_A : planarLaplacian A u v =
      -I0 * ((1 / v ^ 2) *
        (((cartanVar γ₁ u v ^ 2 - 1) * (y ^ 2 * Real.exp (-y * cartanVar γ₁ u v)) -
            (cartanVar γ₂ u v ^ 2 - 1) * (y ^ 2 * Real.exp (-y * cartanVar γ₂ u v))) /
            (cartanVar γ₁ u v - cartanVar γ₂ u v) -
          ((γ₁ - γ₂) ^ 2 / (γ₁ * γ₂)) *
            (((-y * Real.exp (-y * cartanVar γ₁ u v) + -y * Real.exp (-y * cartanVar γ₂ u v)) *
                (cartanVar γ₁ u v - cartanVar γ₂ u v) -
              2 * (Real.exp (-y * cartanVar γ₁ u v) - Real.exp (-y * cartanVar γ₂ u v))) /
              (cartanVar γ₁ u v - cartanVar γ₂ u v) ^ 3))) := by
    have hconst : planarLaplacian A u v = (-I0) * planarLaplacian
        (fun u' v' ↦ (Real.exp (-y * cartanVar γ₁ u' v') - Real.exp (-y * cartanVar γ₂ u' v')) /
          (cartanVar γ₁ u' v' - cartanVar γ₂ u' v')) u v := by
      rw [planarLaplacian_def, planarLaplacian_def]
      have h1 : (fun u' ↦ deriv (fun u'' ↦ A u'' v) u') =
          fun u' ↦ (-I0) * deriv (fun u'' ↦
            (Real.exp (-y * cartanVar γ₁ u'' v) - Real.exp (-y * cartanVar γ₂ u'' v)) /
              (cartanVar γ₁ u'' v - cartanVar γ₂ u'' v)) u' :=
        funext fun _ ↦ deriv_const_mul_field (-I0)
      have h2 : (fun v' ↦ deriv (fun v'' ↦ A u v'') v') =
          fun v' ↦ (-I0) * deriv (fun v'' ↦
            (Real.exp (-y * cartanVar γ₁ u v'') - Real.exp (-y * cartanVar γ₂ u v'')) /
              (cartanVar γ₁ u v'' - cartanVar γ₂ u v'')) v' :=
        funext fun _ ↦ deriv_const_mul_field (-I0)
      rw [h1, h2, deriv_const_mul_field (-I0), deriv_const_mul_field (-I0)]
      ring
    rw [hconst, planarLaplacian_dividedDiff_cartanVar (f := fun t : ℝ ↦ Real.exp (-y * t))
      hγ₁ hγ₂ hv hx12 (by fun_prop) (by fun_prop)]
    have hd1 : ∀ x : ℝ, deriv (fun t : ℝ ↦ Real.exp (-y * t)) x = -y * Real.exp (-y * x) := by
      intro x
      have hmul : HasDerivAt (fun t : ℝ ↦ -y * t) (-y) x := by
        simpa using (hasDerivAt_id x).const_mul (-y)
      have h := (Real.hasDerivAt_exp (-y * x)).comp x hmul
      simp only [Function.comp_def] at h
      rw [h.deriv]; ring
    have hd2 : ∀ x : ℝ, deriv (deriv (fun t : ℝ ↦ Real.exp (-y * t))) x =
        y ^ 2 * Real.exp (-y * x) := by
      intro x
      have hfn : deriv (fun t : ℝ ↦ Real.exp (-y * t)) = fun t ↦ -y * Real.exp (-y * t) :=
        funext hd1
      rw [hfn]
      have hmul : HasDerivAt (fun t : ℝ ↦ -y * t) (-y) x := by
        simpa using (hasDerivAt_id x).const_mul (-y)
      have h := ((Real.hasDerivAt_exp (-y * x)).comp x hmul).const_mul (-y)
      simp only [Function.comp_def] at h
      rw [h.deriv]; ring
    simp_rw [hd1, hd2]
  have hI0y : I0 * y = 2 * Real.sinh y := integral_exp_mul_Icc y
  set x₁ := cartanVar γ₁ u v
  set x₂ := cartanVar γ₂ u v
  have hne : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx12
  have hv2 : v ^ 2 ≠ 0 := by positivity
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hγ12 : γ₁ * γ₂ ≠ 0 := by positivity
  have hA_term : (1 / (4 * Real.pi)) * planarLaplacian A u v =
      -(y * Real.sinh y / (2 * Real.pi * v ^ 2)) *
        (((x₁ ^ 2 - 1) * Real.exp (-y * x₁) - (x₂ ^ 2 - 1) * Real.exp (-y * x₂)) /
          (x₁ - x₂)) -
      ((γ₁ - γ₂) ^ 2 / (2 * Real.pi * γ₁ * γ₂ * v ^ 2)) *
        ((Real.sinh y * (Real.exp (-y * x₁) + Real.exp (-y * x₂)) * (x₁ - x₂) +
          I0 * (Real.exp (-y * x₁) - Real.exp (-y * x₂))) /
          (x₁ - x₂) ^ 3) := by
    rw [hlap_A]
    set E1 := Real.exp (-y * x₁)
    set E2 := Real.exp (-y * x₂)
    field_simp [hne, hv2, hpi, hγ12]
    linear_combination
      (-2 * (γ₁ * γ₂ * ((x₁ ^ 2 - 1) * E1 - (x₂ ^ 2 - 1) * E2) * y * (x₁ - x₂) ^ 2 +
        (γ₁ - γ₂) ^ 2 * (E1 + E2) * (x₁ - x₂))) * hI0y
  rw [twoChannelDensity_def, hlap_congr,
    hlap_add2 (f := A) (g := fun u' v' ↦ B1 u' v' + B2 u' v')
      hA_u (hB1_u.add hB2_u) hA_v (hB1_v.add hB2_v),
    hlap_add2 (f := B1) (g := B2) hB1_u hB2_u hB1_v hB2_v,
    mul_add, mul_add, hlap_B1, hlap_B2, hA_term]
  dsimp only [x₁, x₂, I0]
  ring

/-- Positivity of the zero-dimensional two-channel eigenvalue density
$\rho_{0d, M=2}(u, v) > 0$ for all $y > 0$, $\gamma > 0$, and $v > 0$. -/
theorem densityZeroDimTwoChannel_pos {y γ u v : ℝ} (hy : 0 < y) (hγ : 0 < γ) (hv : 0 < v) :
    0 < densityZeroDimTwoChannel y γ u v := by
  rw [densityZeroDimTwoChannel_def]
  dsimp only
  set x : ℝ := cartanVar γ u v
  have hx1 : 1 ≤ x := one_le_cartanVar hγ hv
  have hsinh_pos : 0 < Real.sinh y := Real.sinh_pos_iff.mpr hy
  have hterm1 : 0 ≤ y ^ 2 * (x ^ 2 - 1) * Real.sinh y := by
    have hxsq : 0 ≤ x ^ 2 - 1 := by nlinarith
    positivity
  let f : ℝ → ℝ := fun t ↦ t * Real.cosh t - Real.sinh t
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (t * Real.sinh t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ s * Real.cosh s)
        (1 * Real.cosh t + t * Real.sinh t) t :=
      (hasDerivAt_id t).mul (Real.hasDerivAt_cosh t)
    convert h1.sub (Real.hasDerivAt_sinh t) using 1
    ring
  have hstrict : StrictMonoOn f (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun t _ ↦ (hf_deriv t).continuousAt.continuousWithinAt) fun t ht ↦ ?_
    rw [interior_Ici, Set.mem_Ioi] at ht
    rw [(hf_deriv t).deriv]
    exact mul_pos ht (Real.sinh_pos_iff.mpr ht)
  have hf0 : f 0 = 0 := by dsimp [f]; norm_num
  have hpos_core : 0 < y * Real.cosh y - Real.sinh y := by
    have hlt := hstrict (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy.le) hy
    rw [hf0] at hlt
    exact hlt
  have hident :
      Real.sinh y * (y ^ 2 * (x ^ 2 - 1) - 2 * y * x) +
          2 * (y * Real.cosh y - Real.sinh y * (1 - y * x)) =
        y ^ 2 * (x ^ 2 - 1) * Real.sinh y + 2 * (y * Real.cosh y - Real.sinh y) := by
    ring
  have hfac_pos :
      0 < Real.sinh y * (y ^ 2 * (x ^ 2 - 1) - 2 * y * x) +
        2 * (y * Real.cosh y - Real.sinh y * (1 - y * x)) := by
    rw [hident]; linarith
  have hpref : 0 < 1 / (2 * Real.pi * v ^ 2) := by positivity
  exact mul_pos (mul_pos hpref (Real.exp_pos _)) hfac_pos

/-- Joint non-vacuity witness for `twoChannelDensity_zeroDim_eq`,
`densityZeroDimOneChannel_pos`, and `densityZeroDimTwoChannel_pos` at
$(y, \gamma_1, \gamma_2, u, v) = (1, 1, 2, 1, 2)$, where $x_1 = 3/2$ and $x_2 = 9/8$. -/
theorem twoChannelDensity_zeroDim_witness :
    let y : ℝ := 1
    let γ₁ : ℝ := 1
    let γ₂ : ℝ := 2
    let u : ℝ := 1
    let v : ℝ := 2
    (0 < γ₁ ∧ 0 < γ₂ ∧ 0 < v ∧ (u ≠ 0 ∨ v ≠ γ₁) ∧ (u ≠ 0 ∨ v ≠ γ₂) ∧
      cartanVar γ₁ u v ≠ cartanVar γ₂ u v) ∧
      twoChannelDensity (opfZeroDim y) γ₁ γ₂ u v =
        densityZeroDimOneChannel y γ₁ u v + densityZeroDimOneChannel y γ₂ u v -
          (Real.sinh 1 / (8 * Real.pi)) *
            ((((3 / 2 : ℝ) ^ 2 - 1) * Real.exp (-3 / 2) -
              ((9 / 8 : ℝ) ^ 2 - 1) * Real.exp (-9 / 8)) / (3 / 8 : ℝ)) -
          (1 / (16 * Real.pi)) *
            ((Real.sinh 1 * (Real.exp (-3 / 2) + Real.exp (-9 / 8)) * (3 / 8 : ℝ) +
              (2 * Real.sinh 1) * (Real.exp (-3 / 2) - Real.exp (-9 / 8))) /
              (3 / 8 : ℝ) ^ 3) ∧
      0 < densityZeroDimOneChannel y γ₁ u v ∧
      0 < densityZeroDimOneChannel y γ₂ u v ∧
      0 < densityZeroDimTwoChannel y γ₁ u v := by
  dsimp only
  have hx1 : cartanVar 1 1 2 = 3 / 2 := by rw [cartanVar_def]; norm_num
  have hx2 : cartanVar 2 1 2 = 9 / 8 := by rw [cartanVar_def]; norm_num
  have hx12 : cartanVar 1 1 2 ≠ cartanVar 2 1 2 := by rw [hx1, hx2]; norm_num
  have huv1 : (1 : ℝ) ≠ 0 ∨ (2 : ℝ) ≠ 1 := Or.inl one_ne_zero
  have huv2 : (1 : ℝ) ≠ 0 ∨ (2 : ℝ) ≠ 2 := Or.inl one_ne_zero
  have heq := twoChannelDensity_zeroDim_eq 1
    zero_lt_one zero_lt_two zero_lt_two huv1 huv2 hx12
  have hint : (∫ lam in (-1 : ℝ)..1, Real.exp ((1 : ℝ) * lam)) = 2 * Real.sinh 1 := by
    simpa only [mul_one] using integral_exp_mul_Icc 1
  rw [hx1, hx2, hint] at heq
  refine ⟨⟨zero_lt_one, zero_lt_two, zero_lt_two, huv1, huv2, hx12⟩, ?_,
    densityZeroDimOneChannel_pos zero_lt_one zero_lt_one zero_lt_two,
    densityZeroDimOneChannel_pos zero_lt_one zero_lt_two zero_lt_two,
    densityZeroDimTwoChannel_pos zero_lt_one zero_lt_one zero_lt_two⟩
  rw [heq]
  norm_num [Real.pi_ne_zero]
  ring

end

end Papers.arxiv_2308_05682
