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

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Fourier.FourierTransform
public import Papers.arxiv_2308_05682.Defs
public import Papers.arxiv_2308_05682.SpectralResolvent
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_2308_05682.WignerMatrix

/-!
# Branch-Cut Analytic Continuation, Fourier Inversion, and Disconnected Slit Limit

Formalization of the analytic continuation and Fourier inversion arguments in Section 2.1 and the
disconnected $\sigma$-model reduction in Section 2.2 of Yan V. Fyodorov (`arXiv:2308.05682v1`):
branch-cut jump across $q = -w \mp i\varepsilon$, Poisson-kernel distributional limit, sharp
non-resonance condition for vanishing off-diagonal slit jumps, inverse Fourier transform recovering
the empirical eigenvalue density, direct spectral reduction for diagonalizable Wigner reaction
matrices $\mathbf{K}(E \pm i\alpha)$, and exact reduction of `sigmaDisconnectedDiagKernel` to
$\sum_{c=1}^M \delta(u)\delta(v - \gamma_c)$ at $E = 0$, $\pi\nu(0) = 1$.

## Main declarations

- `fourierSpectralDiag_slit_jump`: trigonometric formula for the branch-cut jump of
  `fourierSpectralDiag` across $q = -w \mp i \varepsilon$.
- `tendsto_integral_fourierSpectralDiag_slit_jump`: Poisson-kernel distributional limit of the
  diagonal slit jump as $\varepsilon \to 0^+$.
- `fourierSpectralOffDiag_slit_jump_eq_zero_of_ne`, `fourierSpectralOffDiag_slit_jump_eq_zero`:
  sharp non-resonance condition ($u_c \ne u_{c'} \lor 2 w \ne v_c + v_{c'}$) and distinct-real-part
  criterion for vanishing of the off-diagonal slit jump.
- `fourier_inversion_eigenvalue_density`, `tendsto_fourier_inversion_slit_jump`: inverse Fourier
  transform in $k$ recovering the empirical eigenvalue density paired against test functions.
- `resolventTraceProduct_wignerReactionMatrix_eq`, `resolventTraceProduct_tightBinding_witness`:
  direct bridge from diagonalizable absorptive Wigner reaction matrices to `spectralDiagSum` and
  `spectralOffDiagSum` with $v_c = -\mathrm{Im}\,\mu_c > 0$, plus an $N = 2, M = 1$ witness.
- `sigmaDisconnectedDiagKernel_eq_spectralDiagSum`, `sigmaDisconnectedKernel_equivChannels_eq`,
  `tendsto_fourier_inversion_sigmaDisconnectedDiag`: spectral reduction of the diagonal
  disconnected $\sigma$-model correlator and its slit-jump inversion to
  $\sum_{c=1}^M \delta(u)\delta(v - \gamma_c)$.

## Source correspondence

- `K-eigenvalues.tex` (`arXiv:2308.05682v1`):
  Section 1 (Wigner semicircle normalization at $E = 0$), Section 2.1 (Eqs. `\ref{corr1}`,
  `\ref{corr2diag}`, `\ref{corr2off}`, `\ref{slit}`, `\ref{slitdiagA}`, and `\ref{slitdiagB}`),
  and Section 2.2 (Eq. `\ref{corrSUSYdisc}` and `\rho^{(disc)}(u, v)`).

## Formalization notes

- In `arXiv:2308.05682v1` (lines 210–211), distinctness $u_c - i v_c \ne u_{c'} - i v_{c'}$ is
  claimed sufficient for $\delta\tilde{C}^{(off)}_\alpha(k, w > 0) = 0$; the sharp condition at
  $q = -w$ is $u_c \ne u_{c'} \lor 2 w \ne v_c + v_{c'}$
  (`fourierSpectralOffDiag_slit_jump_eq_zero_of_ne`). In Section 2.2 (lines 241, 256, 363),
  the $\delta(u)\delta(v - \gamma_c)$ density arises from the diagonal part
  `sigmaDisconnectedDiagKernel`, whereas the double sum `sigmaDisconnectedKernel` carries an
  extra factor $M$ for equivalent channels. See `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2308_05682

public section

open scoped Matrix FourierTransform

private lemma re_add_im_mul_I_ne_zero' {x y : ℝ} (hy : y ≠ 0) :
    (x : ℂ) + (y : ℂ) * Complex.I ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp only [Complex.add_im, Complex.ofReal_im, Complex.ofReal_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, mul_one, mul_zero, add_zero, zero_add, Complex.zero_im] at him
  exact hy him

private lemma slit_jump_summand_eq (u_c v_c k w ε : ℝ) (hε : ε ≠ 0) :
    (1 / 2 : ℂ) *
        (Complex.exp (((k * u_c : ℝ) : ℂ) * Complex.I -
          ((|k| : ℝ) : ℂ) * (((-w : ℂ) - (ε : ℂ) * Complex.I) + (v_c : ℂ))) /
        (((-w : ℂ) - (ε : ℂ) * Complex.I) + (v_c : ℂ)) -
        Complex.exp (((k * u_c : ℝ) : ℂ) * Complex.I -
          ((|k| : ℝ) : ℂ) * (((-w : ℂ) + (ε : ℂ) * Complex.I) + (v_c : ℂ))) /
        (((-w : ℂ) + (ε : ℂ) * Complex.I) + (v_c : ℂ))) =
      Complex.I * Complex.exp (((k * u_c : ℝ) : ℂ) * Complex.I + ((|k| * (w - v_c) : ℝ) : ℂ)) *
        (((ε * Real.cos (ε * |k|) - Real.sin (ε * |k|) * (w - v_c)) /
          (ε ^ 2 + (w - v_c) ^ 2) : ℝ) : ℂ) := by
  have hden1 : ((-w : ℂ) - (ε : ℂ) * Complex.I) + (v_c : ℂ) ≠ 0 := by
    have heq : ((-w : ℂ) - (ε : ℂ) * Complex.I) + (v_c : ℂ) =
        ((v_c - w : ℝ) : ℂ) + ((-ε : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [heq]; exact re_add_im_mul_I_ne_zero' (neg_ne_zero.mpr hε)
  have hden2 : ((-w : ℂ) + (ε : ℂ) * Complex.I) + (v_c : ℂ) ≠ 0 := by
    have heq : ((-w : ℂ) + (ε : ℂ) * Complex.I) + (v_c : ℂ) =
        ((v_c - w : ℝ) : ℂ) + (ε : ℂ) * Complex.I := by push_cast; ring
    rw [heq]; exact re_add_im_mul_I_ne_zero' hε
  have hden_prod :
      (((-w : ℂ) - (ε : ℂ) * Complex.I) + (v_c : ℂ)) *
        (((-w : ℂ) + (ε : ℂ) * Complex.I) + (v_c : ℂ)) =
      (((ε ^ 2 + (w - v_c) ^ 2 : ℝ) : ℂ)) := by
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  have hden_real : (ε ^ 2 + (w - v_c) ^ 2 : ℝ) ≠ 0 := by positivity
  have hexp1 :
      Complex.exp (((k * u_c : ℝ) : ℂ) * Complex.I -
        ((|k| : ℝ) : ℂ) * (((-w : ℂ) - (ε : ℂ) * Complex.I) + (v_c : ℂ))) =
      Complex.exp (((k * u_c : ℝ) : ℂ) * Complex.I + ((|k| * (w - v_c) : ℝ) : ℂ)) *
        Complex.exp (((ε * |k| : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hexp2 :
      Complex.exp (((k * u_c : ℝ) : ℂ) * Complex.I -
        ((|k| : ℝ) : ℂ) * (((-w : ℂ) + (ε : ℂ) * Complex.I) + (v_c : ℂ))) =
      Complex.exp (((k * u_c : ℝ) : ℂ) * Complex.I + ((|k| * (w - v_c) : ℝ) : ℂ)) *
        Complex.exp (((-(ε * |k|) : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp1, hexp2, Complex.exp_mul_I, Complex.exp_mul_I,
    Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
    div_sub_div _ _ hden1 hden2, hden_prod]
  push_cast; field_simp [Complex.ofReal_ne_zero.mpr hden_real]; ring

/-- Exact trigonometric representation of the jump of `fourierSpectralDiag` across the
branch cut $q = -w \mp i \varepsilon$ for $\varepsilon \ne 0$. -/
theorem fourierSpectralDiag_slit_jump {M : ℕ} (u v : Fin M → ℝ) (k w : ℝ) {ε : ℝ}
    (hε : ε ≠ 0) :
    fourierSpectralDiag u v k ((-w : ℂ) - (ε : ℂ) * Complex.I) -
        fourierSpectralDiag u v k ((-w : ℂ) + (ε : ℂ) * Complex.I) =
      Complex.I * ∑ c : Fin M,
        Complex.exp (((k * u c : ℝ) : ℂ) * Complex.I + ((|k| * (w - v c) : ℝ) : ℂ)) *
          (((ε * Real.cos (ε * |k|) - Real.sin (ε * |k|) * (w - v c)) /
            (ε ^ 2 + (w - v c) ^ 2) : ℝ) : ℂ) := by
  rw [fourierSpectralDiag_def, fourierSpectralDiag_def, ← mul_sub, ← Finset.sum_sub_distrib,
    Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ ↦ by rw [← mul_assoc]; exact slit_jump_summand_eq _ _ k w ε hε

private lemma tendsto_poisson_kernel_integral {v₀ : ℝ} {g : ℝ → ℂ} (hg_cont : Continuous g)
    (hg_supp : HasCompactSupport g) :
    Filter.Tendsto
      (fun ε : ℝ ↦ ∫ w : ℝ, ((ε / (ε ^ 2 + (w - v₀) ^ 2) : ℝ) : ℂ) * g w)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((Real.pi : ℂ) * g v₀)) := by
  obtain ⟨C, hC⟩ := hg_cont.bounded_above_of_compact_support hg_supp
  have hscale :
      ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        (∫ w : ℝ, ((ε / (ε ^ 2 + (w - v₀) ^ 2) : ℝ) : ℂ) * g w) =
        ∫ y : ℝ, ((1 + y ^ 2)⁻¹ : ℝ) • g (v₀ + ε * y) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hshift :
        (∫ w : ℝ, ((ε / (ε ^ 2 + (w - v₀) ^ 2) : ℝ) : ℂ) * g w) =
        ∫ x : ℝ, ((ε / (ε ^ 2 + x ^ 2) : ℝ) : ℂ) * g (v₀ + x) := by
      rw [← MeasureTheory.integral_add_left_eq_self _ v₀]
      refine MeasureTheory.integral_congr_ae (.of_forall fun x ↦ ?_)
      simp [add_sub_cancel_left]
    rw [hshift]
    have heq :
        (∫ x : ℝ, ((ε / (ε ^ 2 + (ε * x) ^ 2) : ℝ) : ℂ) * g (v₀ + ε * x)) =
        |ε⁻¹| • ∫ y : ℝ, ((ε / (ε ^ 2 + y ^ 2) : ℝ) : ℂ) * g (v₀ + y) :=
      MeasureTheory.Measure.integral_comp_mul_left
        (fun x : ℝ ↦ ((ε / (ε ^ 2 + x ^ 2) : ℝ) : ℂ) * g (v₀ + x)) ε
    rw [abs_of_pos (inv_pos.mpr hε)] at heq
    have heq2 := congrArg (fun z : ℂ ↦ ε • z) heq
    rw [← smul_assoc, smul_eq_mul, mul_inv_cancel₀ hε.ne', one_smul] at heq2
    rw [← heq2, ← MeasureTheory.integral_smul]
    refine MeasureTheory.integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    rw [Complex.real_smul, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul]
    congr 2; field_simp [hε.ne']
  rw [Filter.tendsto_congr' hscale]
  have hlim :
      Filter.Tendsto
        (fun ε : ℝ ↦ ∫ y : ℝ, ((1 + y ^ 2)⁻¹ : ℝ) • g (v₀ + ε * y))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (∫ y : ℝ, ((1 + y ^ 2)⁻¹ : ℝ) • g v₀)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun y : ℝ ↦ (1 + y ^ 2)⁻¹ * C) ?_ ?_ ?_ ?_
    · filter_upwards with ε
      exact (by fun_prop (disch := intro _; positivity) : Continuous fun y : ℝ ↦
        ((1 + y ^ 2)⁻¹ : ℝ) • g (v₀ + ε * y)).aestronglyMeasurable
    · filter_upwards with ε
      refine .of_forall fun y ↦ ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left (hC _) (by positivity)
    · exact integrable_inv_one_add_sq.mul_const C
    · refine .of_forall fun y ↦ ?_
      have ht := (by fun_prop : ContinuousAt
        (fun ε : ℝ ↦ ((1 + y ^ 2)⁻¹ : ℝ) • g (v₀ + ε * y)) 0).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa only [zero_mul, add_zero] using ht
  have heval : (∫ y : ℝ, ((1 + y ^ 2)⁻¹ : ℝ) • g v₀) = (Real.pi : ℂ) * g v₀ := by
    rw [integral_smul_const, integral_univ_inv_one_add_sq, Complex.real_smul]
  rwa [heval] at hlim

private lemma tendsto_hilbert_remainder_integral {v₀ : ℝ} (k : ℝ) {g : ℝ → ℂ}
    (hg_cont : Continuous g) (hg_supp : HasCompactSupport g) :
    Filter.Tendsto
      (fun ε : ℝ ↦ ∫ w : ℝ,
        (((Real.sin (ε * |k|) * (w - v₀)) / (ε ^ 2 + (w - v₀) ^ 2) : ℝ) : ℂ) * g w)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds 0) := by
  have hlim :
      Filter.Tendsto
        (fun ε : ℝ ↦ ∫ w : ℝ,
          (((Real.sin (ε * |k|) * (w - v₀)) / (ε ^ 2 + (w - v₀) ^ 2) : ℝ) : ℂ) * g w)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhds (∫ _w : ℝ, (0 : ℂ))) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun w : ℝ ↦ (|k| / 2) * ‖g w‖) ?_ ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact (by fun_prop (disch := intro _; positivity) : Continuous fun w : ℝ ↦
        (((Real.sin (ε * |k|) * (w - v₀)) /
          (ε ^ 2 + (w - v₀) ^ 2) : ℝ) : ℂ) * g w).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      refine .of_forall fun w ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul,
        abs_of_pos (by positivity : 0 < ε ^ 2 + (w - v₀) ^ 2)]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have hsin : |Real.sin (ε * |k|)| ≤ ε * |k| := by
        simpa [abs_of_pos hε] using Real.abs_sin_le_abs (x := ε * |k|)
      have hker : |w - v₀| / (ε ^ 2 + (w - v₀) ^ 2) ≤ (2 * ε)⁻¹ := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [sq_nonneg (ε - |w - v₀|), sq_abs (w - v₀),
          mul_inv_cancel₀ (mul_ne_zero two_ne_zero hε.ne')]
      calc
        |Real.sin (ε * |k|)| * |w - v₀| / (ε ^ 2 + (w - v₀) ^ 2) =
            |Real.sin (ε * |k|)| * (|w - v₀| / (ε ^ 2 + (w - v₀) ^ 2)) := by ring
        _ ≤ (ε * |k|) * (2 * ε)⁻¹ := mul_le_mul hsin hker (by positivity) (by positivity)
        _ = |k| / 2 := by field_simp [hε.ne']
    · exact (hg_cont.norm.integrable_of_hasCompactSupport hg_supp.norm).const_mul (|k| / 2)
    · have hae : ∀ᵐ w : ℝ, w ≠ v₀ := by
        rw [MeasureTheory.ae_iff]
        have hsing : {w : ℝ | ¬w ≠ v₀} = ({v₀} : Set ℝ) := by ext w; simp
        rw [hsing, MeasureTheory.measure_singleton]
      refine hae.mono fun w (hw : w ≠ v₀) ↦ ?_
      have hden : (0 : ℝ) ^ 2 + (w - v₀) ^ 2 ≠ 0 := by
        have : w - v₀ ≠ 0 := sub_ne_zero.mpr hw; positivity
      have hcont_w : ContinuousAt (fun ε : ℝ ↦
          (((Real.sin (ε * |k|) * (w - v₀)) / (ε ^ 2 + (w - v₀) ^ 2) : ℝ) : ℂ) * g w) 0 := by
        fun_prop (disch := exact hden)
      simpa using hcont_w.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  simpa using hlim

/-- Poisson-kernel distributional limit of the diagonal slit jump as $\varepsilon \to 0^+$,
recovering $i \pi \sum_{c=1}^M e^{i k u_c} \varphi(v_c)$ for continuous compactly supported
test functions $\varphi$ supported in $(0, \infty)$. -/
theorem tendsto_integral_fourierSpectralDiag_slit_jump {M : ℕ} (u v : Fin M → ℝ) (k : ℝ)
    {φ : ℝ → ℂ} (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ)
    (hφ_pos : tsupport φ ⊆ Set.Ioi 0) :
    Filter.Tendsto
      (fun ε : ℝ ↦ ∫ w in Set.Ioi (0 : ℝ),
        (fourierSpectralDiag u v k ((-w : ℂ) - ((ε : ℝ) : ℂ) * Complex.I) -
          fourierSpectralDiag u v k ((-w : ℂ) + ((ε : ℝ) : ℂ) * Complex.I)) * φ w)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds (Complex.I * (Real.pi : ℂ) *
        ∑ c : Fin M, Complex.exp (((k * u c : ℝ) : ℂ) * Complex.I) * φ (v c))) := by
  let g : Fin M → ℝ → ℂ := fun c w ↦
    Complex.exp (((k * u c : ℝ) : ℂ) * Complex.I + ((|k| * (w - v c) : ℝ) : ℂ)) * φ w
  have hg_cont : ∀ c : Fin M, Continuous (g c) := fun _ ↦ by fun_prop
  have hg_supp : ∀ c : Fin M, HasCompactSupport (g c) := fun _ ↦ hφ_supp.mul_left
  let jump : ℝ → ℝ → ℂ := fun w ε ↦
    fourierSpectralDiag u v k ((-w : ℂ) - ((ε : ℝ) : ℂ) * Complex.I) -
      fourierSpectralDiag u v k ((-w : ℂ) + ((ε : ℝ) : ℂ) * Complex.I)
  have hrewrite :
      ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        (∫ w in Set.Ioi (0 : ℝ), jump w ε * φ w) =
        Complex.I * ∑ c : Fin M,
          ((Real.cos (ε * |k|) : ℂ) *
            (∫ w : ℝ, ((ε / (ε ^ 2 + (w - v c) ^ 2) : ℝ) : ℂ) * g c w) -
           (∫ w : ℝ,
              (((Real.sin (ε * |k|) * (w - v c)) / (ε ^ 2 + (w - v c) ^ 2) : ℝ) : ℂ) *
                g c w)) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hset : (∫ w in Set.Ioi (0 : ℝ), jump w ε * φ w) = ∫ w : ℝ, jump w ε * φ w := by
      refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw ↦ ?_
      simp [image_eq_zero_of_notMem_tsupport fun hmem ↦ hw (hφ_pos hmem)]
    rw [hset]
    have hsum_fn :
        (fun w : ℝ ↦ jump w ε * φ w) =
        fun w : ℝ ↦ Complex.I * ∑ c : Fin M,
          (((ε * Real.cos (ε * |k|) - Real.sin (ε * |k|) * (w - v c)) /
            (ε ^ 2 + (w - v c) ^ 2) : ℝ) : ℂ) * g c w := by
      ext w
      dsimp only [jump]
      rw [fourierSpectralDiag_slit_jump u v k w hε.ne', mul_assoc, Finset.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun c _ ↦ by dsimp only [g]; ring
    have hden_pos : ∀ c : Fin M, ∀ w : ℝ, ε ^ 2 + (w - v c) ^ 2 ≠ 0 := fun _ _ ↦ by positivity
    rw [hsum_fn, MeasureTheory.integral_const_mul, MeasureTheory.integral_finsetSum Finset.univ]
    · congr 1
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hint1 : MeasureTheory.Integrable
          (fun w : ℝ ↦ (Real.cos (ε * |k|) : ℂ) *
            (((ε / (ε ^ 2 + (w - v c) ^ 2) : ℝ) : ℂ) * g c w)) :=
        ((by fun_prop (disch := exact hden_pos c) : Continuous fun w : ℝ ↦
          ((ε / (ε ^ 2 + (w - v c) ^ 2) : ℝ) : ℂ) * g c w).integrable_of_hasCompactSupport
            (hg_supp c).mul_left).const_mul _
      have hint2 : MeasureTheory.Integrable
          (fun w : ℝ ↦
            (((Real.sin (ε * |k|) * (w - v c)) / (ε ^ 2 + (w - v c) ^ 2) : ℝ) : ℂ) * g c w) :=
        (by fun_prop (disch := exact hden_pos c) : Continuous fun w : ℝ ↦
          (((Real.sin (ε * |k|) * (w - v c)) / (ε ^ 2 + (w - v c) ^ 2) : ℝ) : ℂ) *
            g c w).integrable_of_hasCompactSupport (hg_supp c).mul_left
      have hsplit_g :
          (fun w : ℝ ↦
            (((ε * Real.cos (ε * |k|) - Real.sin (ε * |k|) * (w - v c)) /
              (ε ^ 2 + (w - v c) ^ 2) : ℝ) : ℂ) * g c w) =
          fun w : ℝ ↦
            (Real.cos (ε * |k|) : ℂ) *
              (((ε / (ε ^ 2 + (w - v c) ^ 2) : ℝ) : ℂ) * g c w) -
            (((Real.sin (ε * |k|) * (w - v c)) / (ε ^ 2 + (w - v c) ^ 2) : ℝ) : ℂ) * g c w := by
        ext w; push_cast; field_simp [hden_pos c w]
      rw [hsplit_g, MeasureTheory.integral_sub hint1 hint2, MeasureTheory.integral_const_mul]
    · intro c _
      exact (by fun_prop (disch := exact hden_pos c) : Continuous fun w : ℝ ↦
        (((ε * Real.cos (ε * |k|) - Real.sin (ε * |k|) * (w - v c)) /
          (ε ^ 2 + (w - v c) ^ 2) : ℝ) : ℂ) * g c w).integrable_of_hasCompactSupport
        (hg_supp c).mul_left
  rw [Filter.tendsto_congr' hrewrite]
  have hsum_lim :
      Filter.Tendsto
        (fun ε : ℝ ↦ ∑ c : Fin M,
          ((Real.cos (ε * |k|) : ℂ) *
            (∫ w : ℝ, ((ε / (ε ^ 2 + (w - v c) ^ 2) : ℝ) : ℂ) * g c w) -
           (∫ w : ℝ,
              (((Real.sin (ε * |k|) * (w - v c)) / (ε ^ 2 + (w - v c) ^ 2) : ℝ) : ℂ) *
                g c w)))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (∑ c : Fin M,
          (Real.pi : ℂ) * (Complex.exp (((k * u c : ℝ) : ℂ) * Complex.I) * φ (v c)))) := by
    refine tendsto_finsetSum Finset.univ fun c _ ↦ ?_
    have hcos : Filter.Tendsto (fun ε : ℝ ↦ (Real.cos (ε * |k|) : ℂ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have hc : ContinuousAt (fun ε : ℝ ↦ (Real.cos (ε * |k|) : ℂ)) 0 := by fun_prop
      have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa only [zero_mul, Real.cos_zero, Complex.ofReal_one] using ht
    have hsub := (hcos.mul (tendsto_poisson_kernel_integral (v₀ := v c) (hg_cont c)
      (hg_supp c))).sub (tendsto_hilbert_remainder_integral (v₀ := v c) k (hg_cont c) (hg_supp c))
    have hval :
        (1 : ℂ) * ((Real.pi : ℂ) * g c (v c)) - 0 =
          (Real.pi : ℂ) * (Complex.exp (((k * u c : ℝ) : ℂ) * Complex.I) * φ (v c)) := by
      simp [g]
    rwa [hval] at hsub
  have hmul := hsum_lim.const_mul Complex.I
  have hrhs :
      Complex.I * ∑ c : Fin M,
        (Real.pi : ℂ) * (Complex.exp (((k * u c : ℝ) : ℂ) * Complex.I) * φ (v c)) =
      Complex.I * (Real.pi : ℂ) *
        ∑ c : Fin M, Complex.exp (((k * u c : ℝ) : ℂ) * Complex.I) * φ (v c) := by
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ by ring
  rwa [hrhs] at hmul

/-- Sharp non-resonance criterion for vanishing of the off-diagonal slit jump at $q = -w$:
whenever $u_c \ne u_{c'} \lor 2 w \ne v_c + v_{c'}$ for all $c \ne c'$, the jump across
$q = -w \mp i\varepsilon$ tends to $0$ as $\varepsilon \to 0^+$. -/
theorem fourierSpectralOffDiag_slit_jump_eq_zero_of_ne {M : ℕ} (u v : Fin M → ℝ) (k w : ℝ)
    (huv : ∀ c c' : Fin M, c ≠ c' → u c ≠ u c' ∨ 2 * w ≠ v c + v c') :
    Filter.Tendsto
      (fun ε : ℝ ↦
        fourierSpectralOffDiag u v k ((-w : ℂ) - ((ε : ℝ) : ℂ) * Complex.I) -
          fourierSpectralOffDiag u v k ((-w : ℂ) + ((ε : ℝ) : ℂ) * Complex.I))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds 0) := by
  have hcont_G :
      Filter.Tendsto (fun q : ℂ ↦ fourierSpectralOffDiag u v k q)
        (nhds (-w : ℂ)) (nhds (fourierSpectralOffDiag u v k (-w : ℂ))) := by
    simp_rw [fourierSpectralOffDiag_def]
    refine tendsto_finsetSum Finset.univ fun c _ ↦
      tendsto_finsetSum (Finset.univ.erase c) fun c' hc' ↦ ?_
    have hcc' : c ≠ c' := (Finset.ne_of_mem_erase hc').symm
    have hden :
        ((u c - u c' : ℝ) : ℂ) -
          Complex.I * (2 * (-w : ℂ) + ((v c + v c' : ℝ) : ℂ)) ≠ 0 := by
      intro h
      rcases huv c c' hcc' with hune | hvne
      · have hre := congrArg Complex.re h
        have hre_calc :
            (((u c - u c' : ℝ) : ℂ) -
              Complex.I * (2 * (-w : ℂ) + ((v c + v c' : ℝ) : ℂ))).re = u c - u c' := by
          simp [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.add_re]
        rw [hre_calc] at hre
        exact hune (sub_eq_zero.mp hre)
      · have him := congrArg Complex.im h
        have him_calc :
            (((u c - u c' : ℝ) : ℂ) -
              Complex.I * (2 * (-w : ℂ) + ((v c + v c' : ℝ) : ℂ))).im =
            2 * w - (v c + v c') := by
          simp
          ring
        rw [him_calc] at him
        exact hvne (sub_eq_zero.mp him)
    have hct : ContinuousAt (fun q : ℂ ↦
        (-Complex.I / (((u c - u c' : ℝ) : ℂ) - Complex.I * (2 * q + ((v c + v c' : ℝ) : ℂ)))) *
          ((if k < 0 then
              Complex.exp (((k * u c : ℝ) : ℂ) * Complex.I + (k : ℂ) * (q + (v c : ℂ)))
            else 0) +
           (if 0 < k then
              Complex.exp (((k * u c' : ℝ) : ℂ) * Complex.I - (k : ℂ) * (q + (v c' : ℂ)))
            else 0))) (-w : ℂ) := by
      by_cases hk1 : k < 0 <;> by_cases hk2 : 0 < k
      · simp only [hk1, hk2, ↓reduceIte]; fun_prop (disch := exact hden)
      · simp only [hk1, hk2, ↓reduceIte, add_zero]; fun_prop (disch := exact hden)
      · simp only [hk1, hk2, ↓reduceIte, zero_add]; fun_prop (disch := exact hden)
      · simp only [hk1, hk2, ↓reduceIte, add_zero, mul_zero]; exact continuousAt_const
    exact hct.tendsto
  have hm : Filter.Tendsto (fun ε : ℝ ↦ (-w : ℂ) - ((ε : ℝ) : ℂ) * Complex.I)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-w : ℂ)) := by
    have hc : ContinuousAt (fun ε : ℝ ↦ (-w : ℂ) - ((ε : ℝ) : ℂ) * Complex.I) 0 := by fun_prop
    simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hp : Filter.Tendsto (fun ε : ℝ ↦ (-w : ℂ) + ((ε : ℝ) : ℂ) * Complex.I)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-w : ℂ)) := by
    have hc : ContinuousAt (fun ε : ℝ ↦ (-w : ℂ) + ((ε : ℝ) : ℂ) * Complex.I) 0 := by fun_prop
    simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hsub := (hcont_G.comp hm).sub (hcont_G.comp hp)
  rw [sub_self] at hsub
  exact hsub

/-- Vanishing of the off-diagonal slit jump at $q = -w$ as $\varepsilon \to 0^+$ when the real
parts $u_c$ of the eigenvalues are pairwise distinct. -/
theorem fourierSpectralOffDiag_slit_jump_eq_zero {M : ℕ} (u v : Fin M → ℝ)
    (hu : ∀ c c' : Fin M, c ≠ c' → u c ≠ u c') (k w : ℝ) :
    Filter.Tendsto
      (fun ε : ℝ ↦
        fourierSpectralOffDiag u v k ((-w : ℂ) - ((ε : ℝ) : ℂ) * Complex.I) -
          fourierSpectralOffDiag u v k ((-w : ℂ) + ((ε : ℝ) : ℂ) * Complex.I))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds 0) :=
  fourierSpectralOffDiag_slit_jump_eq_zero_of_ne u v k w fun c c' hcc' ↦ Or.inl (hu c c' hcc')

/-- Inverse Fourier transform in $k$ recovering the empirical eigenvalue density
$\sum_{c=1}^M \psi(u_c)$ from the limiting slit-jump trace against a regular test function
$\psi \in C(\mathbb{R}, \mathbb{C}) \cap L^1(\mathbb{R})$ with integrable Fourier transform. -/
theorem fourier_inversion_eigenvalue_density {M : ℕ} (u : Fin M → ℝ) (v : Fin M → ℝ)
    {ψ : ℝ → ℂ} (hψ_cont : Continuous ψ) (hψ_int : MeasureTheory.Integrable ψ)
    (hψ_fourier_int : MeasureTheory.Integrable (𝓕 ψ)) {φ : ℝ → ℂ} :
    ((1 / (2 * Real.pi ^ 2 * Complex.I) : ℂ) *
      ∫ k : ℝ, (Complex.I * (Real.pi : ℂ) *
        ∑ c : Fin M, Complex.exp (((k * u c : ℝ) : ℂ) * Complex.I) * φ (v c)) *
          ∫ r : ℝ, Complex.exp (-((k * r : ℝ) : ℂ) * Complex.I) * ψ r) =
      ∑ c : Fin M, ψ (u c) * φ (v c) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  let fψ : ℝ → ℂ := fun k ↦ ∫ r : ℝ, Complex.exp (-((k * r : ℝ) : ℂ) * Complex.I) * ψ r
  have hfourier_scaled : fψ = fun k : ℝ ↦ 𝓕 ψ (k / (2 * Real.pi)) := by
    ext k; dsimp only [fψ]
    rw [Real.fourier_real_eq_integral_exp_smul]
    refine MeasureTheory.integral_congr_ae (.of_forall fun r ↦ ?_)
    dsimp only; rw [smul_eq_mul]
    have harg : -((k * r : ℝ) : ℂ) * Complex.I =
        ((-2 * Real.pi * r * (k / (2 * Real.pi)) : ℝ) : ℂ) * Complex.I := by
      push_cast; field_simp [hpi]
    rw [harg]
  have hint_base : MeasureTheory.Integrable fψ := by
    rw [hfourier_scaled]
    exact hψ_fourier_int.comp_div (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  have hcont_fψ : Continuous fψ := by
    rw [hfourier_scaled]
    have hcont_fourier : Continuous (𝓕 ψ) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (by fun_prop) hψ_int
    fun_prop
  have hconst :
      ((1 / (2 * Real.pi ^ 2 * Complex.I) : ℂ) *
        ∫ k : ℝ, (Complex.I * (Real.pi : ℂ) *
          ∑ c : Fin M, Complex.exp (((k * u c : ℝ) : ℂ) * Complex.I) * φ (v c)) * fψ k) =
      ∑ c : Fin M, ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        (∫ k : ℝ, Complex.exp (((k * u c : ℝ) : ℂ) * Complex.I) * fψ k) * φ (v c) := by
    have hfun :
        (fun k : ℝ ↦ (Complex.I * (Real.pi : ℂ) *
          ∑ c : Fin M, Complex.exp (((k * u c : ℝ) : ℂ) * Complex.I) * φ (v c)) * fψ k) =
        fun k : ℝ ↦ ∑ c : Fin M,
          ((Complex.I * (Real.pi : ℂ)) * φ (v c)) *
            (Complex.exp (((k * u c : ℝ) : ℂ) * Complex.I) * fψ k) := by
      ext k; rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ ↦ by ring
    have hint_c : ∀ c : Fin M, MeasureTheory.Integrable (fun k : ℝ ↦
        ((Complex.I * (Real.pi : ℂ)) * φ (v c)) *
          (Complex.exp (((k * u c : ℝ) : ℂ) * Complex.I) * fψ k)) := by
      intro c
      have hint_mul : MeasureTheory.Integrable (fun k : ℝ ↦
          Complex.exp (((k * u c : ℝ) : ℂ) * Complex.I) * fψ k) := by
        refine hint_base.mono ?_ (.of_forall fun k ↦ ?_)
        · exact ((by fun_prop : Continuous fun k : ℝ ↦
            Complex.exp (((k * u c : ℝ) : ℂ) * Complex.I)).mul hcont_fψ).aestronglyMeasurable
        · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact hint_mul.const_mul _
    rw [hfun, MeasureTheory.integral_finsetSum Finset.univ (fun c _ ↦ hint_c c), Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [MeasureTheory.integral_const_mul]
    have hcoeff :
        (1 / (2 * (Real.pi : ℂ) ^ 2 * Complex.I)) * (Complex.I * (Real.pi : ℂ) * φ (v c)) =
        ((1 / (2 * Real.pi) : ℝ) : ℂ) * φ (v c) := by
      push_cast; field_simp [hpi, Complex.I_ne_zero]
    rw [← mul_assoc, hcoeff]; ring
  change ((1 / (2 * Real.pi ^ 2 * Complex.I) : ℂ) *
      ∫ k : ℝ, (Complex.I * (Real.pi : ℂ) *
        ∑ c : Fin M, Complex.exp (((k * u c : ℝ) : ℂ) * Complex.I) * φ (v c)) * fψ k) = _
  rw [hconst]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hpoint := congrFun (hψ_cont.fourierInv_fourier_eq hψ_int hψ_fourier_int) (u c)
  rw [Real.fourierInv_eq'] at hpoint
  have hscale :
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        (∫ k : ℝ, Complex.exp (((k * u c : ℝ) : ℂ) * Complex.I) * fψ k) = ψ (u c) := by
    have hcomp := MeasureTheory.Measure.integral_comp_mul_left
      (fun ξ : ℝ ↦ Complex.exp (((2 * Real.pi * ξ * u c : ℝ) : ℂ) * Complex.I) * 𝓕 ψ ξ)
      (1 / (2 * Real.pi))
    have hrew :
        (∫ k : ℝ, Complex.exp (((k * u c : ℝ) : ℂ) * Complex.I) * fψ k) =
        ∫ k : ℝ, Complex.exp (((2 * Real.pi * ((1 / (2 * Real.pi)) * k) * u c : ℝ) : ℂ) *
          Complex.I) * 𝓕 ψ ((1 / (2 * Real.pi)) * k) := by
      refine MeasureTheory.integral_congr_ae (.of_forall fun k ↦ ?_)
      dsimp only
      have harg_k : ((k * u c : ℝ) : ℂ) * Complex.I =
          ((2 * Real.pi * ((1 / (2 * Real.pi)) * k) * u c : ℝ) : ℂ) * Complex.I := by
        push_cast; field_simp [hpi]
      have harg_f : fψ k = 𝓕 ψ ((1 / (2 * Real.pi)) * k) := by
        have hk_div : k / (2 * Real.pi) = (1 / (2 * Real.pi)) * k := by ring
        rw [congrFun hfourier_scaled k, hk_div]
      rw [harg_k, harg_f]
    rw [hrew, hcomp]
    have habs : |(1 / (2 * Real.pi))⁻¹| = 2 * Real.pi := by
      rw [one_div, inv_inv, abs_of_pos (by positivity)]
    rw [habs, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul]
    have hone : (1 / (2 * Real.pi)) * (2 * Real.pi) = 1 := by field_simp [Real.pi_ne_zero]
    rw [hone, Complex.ofReal_one, one_mul]
    have hinner : ∀ ξ : ℝ, inner ℝ ξ (u c) = ξ * u c := fun ξ ↦ mul_comm _ _
    simpa only [smul_eq_mul, hinner, mul_assoc] using hpoint
  rw [hscale]

/-- Combined Eq. `\ref{slitdiagB}` pairing: taking the $\varepsilon \to 0^+$ limit of the
branch-cut jump in $w$ via `Filter.limUnder` and then performing Fourier inversion in $k$
against $\psi$ yields the empirical eigenvalue density $\sum_{c=1}^M \psi(u_c)\varphi(v_c)$. -/
theorem tendsto_fourier_inversion_slit_jump {M : ℕ} (u v : Fin M → ℝ)
    {φ : ℝ → ℂ} (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ)
    (hφ_pos : tsupport φ ⊆ Set.Ioi 0) {ψ : ℝ → ℂ} (hψ_cont : Continuous ψ)
    (hψ_int : MeasureTheory.Integrable ψ) (hψ_fourier_int : MeasureTheory.Integrable (𝓕 ψ)) :
    ((1 / (2 * Real.pi ^ 2 * Complex.I) : ℂ) *
      ∫ k : ℝ,
        (Filter.limUnder (nhdsWithin (0 : ℝ) (Set.Ioi 0)) fun ε : ℝ ↦
          ∫ w in Set.Ioi (0 : ℝ),
            (fourierSpectralDiag u v k ((-w : ℂ) - ((ε : ℝ) : ℂ) * Complex.I) -
              fourierSpectralDiag u v k ((-w : ℂ) + ((ε : ℝ) : ℂ) * Complex.I)) * φ w) *
        ∫ r : ℝ, Complex.exp (-((k * r : ℝ) : ℂ) * Complex.I) * ψ r) =
      ∑ c : Fin M, ψ (u c) * φ (v c) := by
  have hlim : ∀ k : ℝ,
      Filter.limUnder (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (fun ε : ℝ ↦
        ∫ w in Set.Ioi (0 : ℝ),
          (fourierSpectralDiag u v k ((-w : ℂ) - ((ε : ℝ) : ℂ) * Complex.I) -
            fourierSpectralDiag u v k ((-w : ℂ) + ((ε : ℝ) : ℂ) * Complex.I)) * φ w) =
      Complex.I * (Real.pi : ℂ) *
        ∑ c : Fin M, Complex.exp (((k * u c : ℝ) : ℂ) * Complex.I) * φ (v c) :=
    fun k ↦ (tendsto_integral_fourierSpectralDiag_slit_jump u v k
      hφ_cont hφ_supp hφ_pos).limUnder_eq
  simp_rw [hlim]
  exact fourier_inversion_eigenvalue_density u v hψ_cont hψ_int hψ_fourier_int

/-- Exact spectral reduction of the diagonal ($c = b$) disconnected $\sigma$-model correlator
Eq. `\ref{corrSUSYdisc}` to `spectralDiagSum` with centers $u_c = \gamma_c E / 2$ and
widths $v_c = \pi \nu \gamma_c$. -/
theorem sigmaDisconnectedDiagKernel_eq_spectralDiagSum {M : ℕ} (γ : Fin M → ℝ) (E ν p q : ℝ) :
    sigmaDisconnectedDiagKernel γ E ν p q =
      (spectralDiagSum (fun c ↦ γ c * E / 2) (fun c ↦ Real.pi * ν * γ c) p q : ℂ) := by
  rw [sigmaDisconnectedDiagKernel_def, spectralDiagSum_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  set a : ℝ := p - γ c * E / 2
  set b : ℝ := q + Real.pi * ν * γ c
  have ha : (p : ℂ) - ((γ c * E / 2 : ℝ) : ℂ) = (a : ℂ) := by dsimp [a]; push_cast; ring
  have hb : (q : ℂ) + ((Real.pi * ν * γ c : ℝ) : ℂ) = (b : ℂ) := by dsimp [b]; push_cast; ring
  change (1 / (((p - γ c * E / 2 : ℝ) : ℂ) - Complex.I * ((q + Real.pi * ν * γ c : ℝ) : ℂ))) *
      (1 / (((p - γ c * E / 2 : ℝ) : ℂ) + Complex.I * ((q + Real.pi * ν * γ c : ℝ) : ℂ))) =
    ((1 / (a ^ 2 + b ^ 2) : ℝ) : ℂ)
  change (1 / ((a : ℂ) - Complex.I * (b : ℂ))) * (1 / ((a : ℂ) + Complex.I * (b : ℂ))) = _
  by_cases hab : a ^ 2 + b ^ 2 = 0
  · have ha0 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb0 : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    simp [ha0, hb0]
  · have hprod : ((a : ℂ) - Complex.I * (b : ℂ)) * ((a : ℂ) + Complex.I * (b : ℂ)) =
        (((a ^ 2 + b ^ 2 : ℝ) : ℂ)) := by
      push_cast; ring_nf; rw [Complex.I_sq]; ring
    rw [one_div, one_div, ← mul_inv, hprod]
    push_cast; rw [one_div]

/-- For $M$ equivalent channels ($\gamma_c = \gamma_0$), the full double-sum disconnected
correlator `sigmaDisconnectedKernel` equals $M$ times its diagonal part
`sigmaDisconnectedDiagKernel` (and hence $M^2$ times a single channel Lorentzian). -/
theorem sigmaDisconnectedKernel_equivChannels_eq {M : ℕ} {γ : Fin M → ℝ} {γ₀ : ℝ}
    (hγ : ∀ c : Fin M, γ c = γ₀) (E ν p q : ℝ) :
    sigmaDisconnectedKernel γ E ν p q =
      (M : ℂ) * sigmaDisconnectedDiagKernel γ E ν p q := by
  rw [sigmaDisconnectedKernel_def, sigmaDisconnectedDiagKernel_def]
  have hf : ∀ c : Fin M,
      (1 / (((p - γ c * E / 2 : ℝ) : ℂ) - Complex.I * ((q + Real.pi * ν * γ c : ℝ) : ℂ))) =
      (1 / (((p - γ₀ * E / 2 : ℝ) : ℂ) - Complex.I * ((q + Real.pi * ν * γ₀ : ℝ) : ℂ))) :=
    fun c ↦ by rw [hγ c]
  have hg : ∀ c : Fin M,
      (1 / (((p - γ c * E / 2 : ℝ) : ℂ) + Complex.I * ((q + Real.pi * ν * γ c : ℝ) : ℂ))) =
      (1 / (((p - γ₀ * E / 2 : ℝ) : ℂ) + Complex.I * ((q + Real.pi * ν * γ₀ : ℝ) : ℂ))) :=
    fun c ↦ by rw [hγ c]
  simp_rw [hf, hg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Disconnected $\sigma$-model density theorem (Section 2.2, line 256): at $E = 0$,
$\pi \nu(0) = 1$, and nonnegative couplings $\gamma_c \ge 0$, the Fourier transform of
`sigmaDisconnectedDiagKernel` for $q > 0$ equals `fourierSpectralDiag 0 γ k q`, and its
slit-jump Fourier inversion against test functions $\psi, \varphi$ recovers
$\sum_{c=1}^M \psi(0)\varphi(\gamma_c)$ (representing $\sum_{c=1}^M \delta(u)\delta(v - \gamma_c)$).
-/
theorem tendsto_fourier_inversion_sigmaDisconnectedDiag {M : ℕ} (γ : Fin M → ℝ)
    (hγ : ∀ c : Fin M, 0 ≤ γ c) {φ : ℝ → ℂ} (hφ_cont : Continuous φ)
    (hφ_supp : HasCompactSupport φ) (hφ_pos : tsupport φ ⊆ Set.Ioi 0)
    {ψ : ℝ → ℂ} (hψ_cont : Continuous ψ) (hψ_int : MeasureTheory.Integrable ψ)
    (hψ_fourier_int : MeasureTheory.Integrable (𝓕 ψ)) :
    (∀ k : ℝ, ∀ q : ℝ, 0 < q →
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ p : ℝ, Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) *
          sigmaDisconnectedDiagKernel γ 0 (1 / Real.pi) p q =
        fourierSpectralDiag 0 γ k (q : ℂ)) ∧
    ((1 / (2 * Real.pi ^ 2 * Complex.I) : ℂ) *
      ∫ k : ℝ,
        (Filter.limUnder (nhdsWithin (0 : ℝ) (Set.Ioi 0)) fun ε : ℝ ↦
          ∫ w in Set.Ioi (0 : ℝ),
            (fourierSpectralDiag 0 γ k ((-w : ℂ) - ((ε : ℝ) : ℂ) * Complex.I) -
              fourierSpectralDiag 0 γ k ((-w : ℂ) + ((ε : ℝ) : ℂ) * Complex.I)) * φ w) *
        ∫ r : ℝ, Complex.exp (-((k * r : ℝ) : ℂ) * Complex.I) * ψ r) =
      ∑ c : Fin M, ψ 0 * φ (γ c) := by
  refine ⟨fun k q hq ↦ ?_, ?_⟩
  · have hpi : Real.pi * (1 / Real.pi) = 1 := mul_one_div_cancel Real.pi_ne_zero
    have hdiag : ∀ p : ℝ, sigmaDisconnectedDiagKernel γ 0 (1 / Real.pi) p q =
        (spectralDiagSum 0 γ p q : ℂ) := by
      intro p
      rw [sigmaDisconnectedDiagKernel_eq_spectralDiagSum]
      congr 2
      · ext c; simp
      · ext c; rw [hpi, one_mul]
    simp_rw [hdiag]
    exact fourierIntegral_spectralDiagSum 0 γ k hq hγ
  · simpa using tendsto_fourier_inversion_slit_jump 0 γ hφ_cont hφ_supp hφ_pos hψ_cont hψ_int
      hψ_fourier_int

/-- Wigner semicircle density $\nu(E) = \frac{1}{2\pi}\sqrt{4 - E^2}$ normalization at $E = 0$
(Section 1, line 124 and Section 2.2, line 255): $\pi \nu(0) = 1$. -/
theorem wignerSemicircle_zero_mul_pi :
    Real.pi * ((1 / (2 * Real.pi)) * Real.sqrt (4 - (0 : ℝ) ^ 2)) = 1 := by
  have hsqrt : Real.sqrt (4 - (0 : ℝ) ^ 2) = 2 := by
    rw [sq, mul_zero, sub_zero]
    exact Real.sqrt_eq_iff_mul_self_eq_of_pos zero_lt_two |>.mpr (by norm_num)
  rw [hsqrt]
  field_simp [Real.pi_ne_zero]

/-- Spectral decomposition of `resolventTraceProduct` directly for the Wigner reaction matrix
$\mathbf{K}(E \pm i\alpha)$ (`Eqs. \ref{corr1}–\ref{corr2off}`): when $H$ is Hermitian,
$\alpha > 0$, $W^{\dagger} W = \mathrm{diag}(\gamma_c)$ with $\gamma_c > 0$, and
$\mathbf{K}(E + i\alpha) = P\,\mathrm{diag}(\mu_c)\,P^{-1}$ is similarity-diagonalizable, every
eigenvalue satisfies $v_c := -\mathrm{Im}\,\mu_c > 0$ and for $q > 0$, `resolventTraceProduct`
decomposes into `spectralDiagSum` plus `spectralOffDiagSum`. -/
theorem resolventTraceProduct_wignerReactionMatrix_eq {N M : ℕ}
    {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian)
    {W : Matrix (Fin N) (Fin M) ℂ} {γ : Fin M → ℝ}
    (hW : IsOrthogonalCoupling W γ) (hγ : ∀ c : Fin M, 0 < γ c)
    {E α : ℝ} (hα : 0 < α)
    (P : Matrix (Fin M) (Fin M) ℂ) (hP : IsUnit P) (μ : Fin M → ℂ)
    (hdiag : wignerReactionMatrix H W ((E : ℂ) + (α : ℂ) * Complex.I) =
      P * Matrix.diagonal μ * P⁻¹)
    (p : ℝ) {q : ℝ} (hq : 0 < q) :
    let u : Fin M → ℝ := fun c ↦ (μ c).re
    let v : Fin M → ℝ := fun c ↦ -(μ c).im
    (∀ c : Fin M, 0 < v c) ∧
    resolventTraceProduct
        (wignerReactionMatrix H W ((E : ℂ) + (α : ℂ) * Complex.I))
        (wignerReactionMatrix H W ((E : ℂ) - (α : ℂ) * Complex.I)) p q =
      (spectralDiagSum u v p q : ℂ) + spectralOffDiagSum u v p q := by
  dsimp only
  have hP_det : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have hv : ∀ c : Fin M, 0 < -(μ c).im := by
    intro c
    let x : Fin M → ℂ := P *ᵥ Pi.single c 1
    have hx : x ≠ 0 := by
      intro hx0
      have h1 : (P⁻¹ * P) *ᵥ Pi.single c (1 : ℂ) = 0 := by
        rw [← Matrix.mulVec_mulVec, show P *ᵥ Pi.single c (1 : ℂ) = x from rfl, hx0,
          Matrix.mulVec_zero]
      rw [Matrix.nonsing_inv_mul P hP_det, Matrix.one_mulVec] at h1
      have hc := congrFun h1 c
      simp at hc
    have heig : wignerReactionMatrix H W ((E : ℂ) + (α : ℂ) * Complex.I) *ᵥ x = μ c • x := by
      rw [hdiag]
      change (P * Matrix.diagonal μ * P⁻¹) *ᵥ (P *ᵥ Pi.single c 1) = μ c • (P *ᵥ Pi.single c 1)
      have hdiag_v : Matrix.diagonal μ *ᵥ Pi.single c (1 : ℂ) = μ c • Pi.single c (1 : ℂ) := by
        ext i
        rw [Matrix.mulVec_diagonal]
        by_cases hi : i = c <;> simp [hi]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec (Pi.single c 1) P⁻¹ P, Matrix.nonsing_inv_mul P hP_det,
        Matrix.one_mulVec, hdiag_v, Matrix.mulVec_smul]
    exact neg_pos.mpr (eigenvalue_im_neg_of_absorption hH hα hW hγ hx heig)
  refine ⟨hv, ?_⟩
  have hμ_eq : Matrix.diagonal μ =
      Matrix.diagonal (fun c ↦ ((μ c).re : ℂ) - ((-(μ c).im : ℝ) : ℂ) * Complex.I) := by
    congr 1; ext c; apply Complex.ext <;> simp
  have hKPlus : wignerReactionMatrix H W ((E : ℂ) + (α : ℂ) * Complex.I) =
      P * Matrix.diagonal (fun c ↦ ((μ c).re : ℂ) - ((-(μ c).im : ℝ) : ℂ) * Complex.I) *
        P⁻¹ := by
    rw [← hμ_eq, hdiag]
  rw [wignerReactionMatrix_conj_eq_conjTranspose hH W E α, hKPlus]
  exact resolventTraceProduct_conj_diagonal_eq P hP (fun c ↦ (μ c).re) (fun c ↦ -(μ c).im)
    hq (fun c ↦ (hv c).le)

/-- Joint non-vacuity witness pairing `resolventTraceProduct_wignerReactionMatrix_eq` with the
$N = 2, M = 1$ complete-graph tight-binding model (`wignerReactionMatrix_tightBinding_witness`),
giving $C_1(p, q) = ((p + 1)^2 + (q + 1)^2)^{-1}$ for all $q > 0$. -/
theorem resolventTraceProduct_tightBinding_witness {p q : ℝ} (hq : 0 < q) :
    let G : SimpleGraph (Fin 2) := ⊤
    let H := tightBindingHamiltonian G 0 (fun _ _ ↦ 1)
    let W : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun _ _ ↦ 1
    let μ : Fin 1 → ℂ := fun _ ↦ -1 - Complex.I
    H.IsHermitian ∧ IsOrthogonalCoupling W (fun _ ↦ 2) ∧ (∀ c : Fin 1, 0 < -(μ c).im) ∧
      resolventTraceProduct
          (wignerReactionMatrix H W ((0 : ℂ) + (1 : ℂ) * Complex.I))
          (wignerReactionMatrix H W ((0 : ℂ) - (1 : ℂ) * Complex.I)) p q =
        ((1 / ((p + 1) ^ 2 + (q + 1) ^ 2) : ℝ) : ℂ) := by
  dsimp only
  set G : SimpleGraph (Fin 2) := ⊤
  set H := tightBindingHamiltonian G 0 (fun _ _ ↦ 1)
  set W : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun _ _ ↦ 1
  set γ : Fin 1 → ℝ := fun _ ↦ 2
  set μ : Fin 1 → ℂ := fun _ ↦ -1 - Complex.I
  obtain ⟨hH, hW, hγ, heig, _, _⟩ := wignerReactionMatrix_tightBinding_witness
  have hdiag : wignerReactionMatrix H W ((0 : ℂ) + (1 : ℂ) * Complex.I) =
      (1 : Matrix (Fin 1) (Fin 1) ℂ) * Matrix.diagonal μ *
        (1 : Matrix (Fin 1) (Fin 1) ℂ)⁻¹ := by
    rw [Matrix.one_mul, inv_one, Matrix.mul_one]
    ext c c'
    fin_cases c; fin_cases c'
    have h0 := congrFun heig 0
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_one] using h0
  obtain ⟨hv, hres⟩ := resolventTraceProduct_wignerReactionMatrix_eq hH hW hγ zero_lt_one
    (1 : Matrix (Fin 1) (Fin 1) ℂ) isUnit_one μ hdiag p hq
  simp only [Complex.ofReal_zero, Complex.ofReal_one] at hres
  refine ⟨hH, hW, hv, ?_⟩
  rw [hres, spectralDiagSum_def, spectralOffDiagSum_def, Fin.sum_univ_one, Fin.sum_univ_one]
  have her : (Finset.univ.erase (0 : Fin 1)) = ∅ := by decide
  rw [her, Finset.sum_empty, add_zero]
  simp only [μ, Complex.sub_re, Complex.neg_re, Complex.one_re, Complex.I_re, sub_zero,
    Complex.sub_im, Complex.neg_im, Complex.one_im, Complex.I_im, neg_zero, zero_sub, neg_neg]
  push_cast; ring

end

end Papers.arxiv_2308_05682
