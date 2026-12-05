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
public import Papers.arxiv_2308_05682.ConnectedSlit
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Pointwise Branch-Cut Slit-Jump Limits (`slitphiA`–`slitphiB`) and Erratum 7

Pointwise branch-cut jump evaluation $\delta\phi(k, v > 0) = \lim_{\varepsilon \to 0^+}
(\phi(k, -v - i\varepsilon) - \phi(k, -v + i\varepsilon))$ in Section 2.2 of Yan V. Fyodorov
(`arXiv:2308.05682v1`, lines 274–282, Eqs. `\ref{slitphiA}` and `\ref{slitphiB}`), together
with the counterexample for the omitted $-i$ factor in Eq. `\ref{slitphiB}`.

## Main declarations

- `phiKernel_slit_jump_outside`: vanishing of the slit jump outside the branch cut
  ($2\gamma\lambda_1 v - v^2 - \gamma^2 < 0$).
- `tendsto_slitBranchRoot_neg_sub_I`, `tendsto_slitBranchRoot_neg_add_I`: lower- and upper-edge
  limits $a(-v \mp i\varepsilon) \to \mp i s(\lambda_1, v)$ inside the branch cut.
- `phiKernel_slit_jump_inside`: exact limit
  $-i\pi\gamma(\partial_v^2 - k^2)\bigl(v \frac{\cos(k s)}{s}\bigr)$ inside the cut.
- `erratum_slitphiB_missing_neg_I`: verified counterexample at $(\gamma, \lambda_1, k, v) =
  (1, 2, 0, 1)$ showing Eq. `\ref{slitphiB}` omits $-i$.

## Source correspondence

- `K-eigenvalues.tex` (`arXiv:2308.05682v1`):
  Section 2.2 (lines 274–282, Eqs. `\ref{slitphiA}` and `\ref{slitphiB}`).

## Formalization notes

- Eq. `\ref{slitphiB}` (line 280) omits the factor $-i$ in $\delta\phi(k, v > 0)$; see
  `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2308_05682

public section

/-- Outside the branch cut ($2\gamma\lambda_1 v - v^2 - \gamma^2 < 0$), `phiKernel` is continuous
at $q = -v$, so the slit jump vanishes as $\varepsilon \to 0^+$. -/
theorem phiKernel_slit_jump_outside (γ lam1 : ℝ) (hγ : 0 < γ) (hlam1 : 1 ≤ lam1)
    (k : ℝ) {v : ℝ} (hv : 2 * γ * lam1 * v - v ^ 2 - γ ^ 2 < 0) :
    Filter.Tendsto
      (fun ε : ℝ ↦ phiKernel γ lam1 k ((-v : ℂ) - (ε : ℂ) * Complex.I) -
        phiKernel γ lam1 k ((-v : ℂ) + (ε : ℂ) * Complex.I))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds 0) := by
  have hprod : 0 < (-v - slitRootPlus γ lam1) * (-v - slitRootMinus γ lam1) := by
    rw [slitRoot_factorization_real γ lam1 hlam1 (-v)]
    linarith
  have hle := (slitRootMinus_le_slitRootPlus hγ hlam1).1
  have hv_mem : (-v : ℂ) ∈ slitCutCompl γ lam1 := by
    rw [slitCutCompl_def]
    by_cases h1 : -v < slitRootMinus γ lam1
    · exact Or.inr (Or.inl (by simpa using h1))
    · have h2 : slitRootPlus γ lam1 < -v := by
        rcases mul_pos_iff.mp hprod with ⟨hp, hm⟩ | ⟨hp, hm⟩
        · linarith
        · exact absurd (by linarith : -v < slitRootMinus γ lam1) h1
      exact Or.inr (Or.inr (by simpa using h2))
  have hcont : ContinuousAt (slitKernelDiff γ lam1 k) (-v : ℂ) := by
    obtain ⟨hqp, _⟩ := slitCutCompl_ne_roots hγ hlam1 hv_mem
    have ha_ne : slitBranchRoot γ lam1 (-v : ℂ) ≠ 0 := slitBranchRoot_ne_zero_of_ne hqp
    have ha_cont : ContinuousAt (slitBranchRoot γ lam1) (-v : ℂ) :=
      (hasDerivAt_slitBranchRoot hγ hlam1 hv_mem).continuousAt
    rw [show slitKernelDiff γ lam1 k = fun w ↦
      let a := slitBranchRoot γ lam1 w
      let c : ℂ := ((|k| : ℝ) : ℂ)
      let Q := (γ : ℂ) * (-2 * (lam1 : ℂ) * w ^ 2 -
        (γ : ℂ) * ((lam1 : ℂ) ^ 2 + 3) * w - 2 * (γ : ℂ) ^ 2 * (lam1 : ℂ))
      Complex.exp (-c * a) *
        (c ^ 2 * (γ : ℂ) ^ 2 * ((lam1 : ℂ) ^ 2 - 1) * w / a ^ 3 + (1 + c * a) * Q / a ^ 5) from
      funext fun w ↦ slitKernelDiff_def γ lam1 k w]
    fun_prop (disch := exact pow_ne_zero _ ha_ne)
  have hm : Filter.Tendsto (fun ε : ℝ ↦ (-v : ℂ) - (ε : ℂ) * Complex.I)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (-v : ℂ)) := by
    have hc : ContinuousAt (fun ε : ℝ ↦ (-v : ℂ) - (ε : ℂ) * Complex.I) 0 := by fun_prop
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hp : Filter.Tendsto (fun ε : ℝ ↦ (-v : ℂ) + (ε : ℂ) * Complex.I)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (-v : ℂ)) := by
    have hc : ContinuousAt (fun ε : ℝ ↦ (-v : ℂ) + (ε : ℂ) * Complex.I) 0 := by fun_prop
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hphi_m : ∀ᶠ (ε : ℝ) in nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)),
      phiKernel γ lam1 k ((-v : ℂ) - (ε : ℂ) * Complex.I) =
        ((Real.pi * γ / 2 : ℝ) : ℂ) *
          slitKernelDiff γ lam1 k ((-v : ℂ) - (ε : ℂ) * Complex.I) := by
    filter_upwards [self_mem_nhdsWithin] with (ε : ℝ) (hε : (0 : ℝ) < ε)
    have hmem : ((-v : ℂ) - (ε : ℂ) * Complex.I) ∈ slitCutCompl γ lam1 := by
      rw [slitCutCompl_def]; left; simp [hε.ne']
    exact phiKernel_eq_slitKernelDiff hγ hlam1 k hmem
  have hphi_p : ∀ᶠ (ε : ℝ) in nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)),
      phiKernel γ lam1 k ((-v : ℂ) + (ε : ℂ) * Complex.I) =
        ((Real.pi * γ / 2 : ℝ) : ℂ) *
          slitKernelDiff γ lam1 k ((-v : ℂ) + (ε : ℂ) * Complex.I) := by
    filter_upwards [self_mem_nhdsWithin] with (ε : ℝ) (hε : (0 : ℝ) < ε)
    have hmem : ((-v : ℂ) + (ε : ℂ) * Complex.I) ∈ slitCutCompl γ lam1 := by
      rw [slitCutCompl_def]; left; simp [hε.ne']
    exact phiKernel_eq_slitKernelDiff hγ hlam1 k hmem
  have hlim_m : Filter.Tendsto
      (fun ε : ℝ ↦ ((Real.pi * γ / 2 : ℝ) : ℂ) *
        slitKernelDiff γ lam1 k ((-v : ℂ) - (ε : ℂ) * Complex.I))
      (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)))
      (nhds (((Real.pi * γ / 2 : ℝ) : ℂ) * slitKernelDiff γ lam1 k (-v : ℂ))) :=
    (hcont.tendsto.comp hm).const_mul _
  have hlim_p : Filter.Tendsto
      (fun ε : ℝ ↦ ((Real.pi * γ / 2 : ℝ) : ℂ) *
        slitKernelDiff γ lam1 k ((-v : ℂ) + (ε : ℂ) * Complex.I))
      (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)))
      (nhds (((Real.pi * γ / 2 : ℝ) : ℂ) * slitKernelDiff γ lam1 k (-v : ℂ))) :=
    (hcont.tendsto.comp hp).const_mul _
  have hsub := (hlim_m.congr' (hphi_m.mono fun _ h ↦ h.symm)).sub
    (hlim_p.congr' (hphi_p.mono fun _ h ↦ h.symm))
  simpa only [sub_self] using hsub

private lemma cut_bounds_of_pos {γ lam1 v : ℝ} (hγ : 0 < γ) (hlam1 : 1 ≤ lam1)
    (hv : 0 < 2 * γ * lam1 * v - v ^ 2 - γ ^ 2) :
    slitRootMinus γ lam1 < -v ∧ -v < slitRootPlus γ lam1 := by
  have hprod : (-v - slitRootPlus γ lam1) * (-v - slitRootMinus γ lam1) < 0 := by
    rw [slitRoot_factorization_real γ lam1 hlam1 (-v)]
    linarith
  have hle := (slitRootMinus_le_slitRootPlus hγ hlam1).1
  have h1 : slitRootMinus γ lam1 < -v := by
    by_contra h
    have hn : -v ≤ slitRootMinus γ lam1 := not_lt.mp h
    have hp : -v ≤ slitRootPlus γ lam1 := hn.trans hle
    exact absurd (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hp) (sub_nonpos.mpr hn))
      (not_le.mpr hprod)
  have h2 : -v < slitRootPlus γ lam1 := by
    by_contra h
    have hp : slitRootPlus γ lam1 ≤ -v := not_lt.mp h
    have hn : slitRootMinus γ lam1 ≤ -v := hle.trans hp
    exact absurd (mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hn)) (not_le.mpr hprod)
  exact ⟨h1, h2⟩

private lemma slitBranchRoot_neg_sub_or_add_tendsto (γ lam1 : ℝ) (hγ : 0 < γ) (hlam1 : 1 ≤ lam1)
    {v : ℝ} (hv : 0 < 2 * γ * lam1 * v - v ^ 2 - γ ^ 2) (sgn : ℝ) (hsgn : sgn = -1 ∨ sgn = 1) :
    Filter.Tendsto
      (fun ε : ℝ ↦ slitBranchRoot γ lam1 ((-v : ℂ) + (sgn * ε : ℝ) * Complex.I))
      (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)))
      (nhds ((sgn : ℂ) * Complex.I * (slitCutSqrt γ lam1 v : ℂ))) := by
  obtain ⟨hm_lt, hp_gt⟩ := cut_bounds_of_pos hγ hlam1 hv
  set a : ℝ := -v - slitRootMinus γ lam1
  set b : ℝ := v + slitRootPlus γ lam1
  have ha_pos : 0 < a := sub_pos.mpr hm_lt
  have hb_pos : 0 < b := by dsimp [b]; linarith
  have hab : a * b = 2 * γ * lam1 * v - v ^ 2 - γ ^ 2 := by
    have hfac := slitRoot_factorization_real γ lam1 hlam1 (-v)
    dsimp [a, b]
    nlinarith
  have hs_eq : b * Real.sqrt (a / b) = slitCutSqrt γ lam1 v := by
    rw [slitCutSqrt_def, ← hab, Real.sqrt_div ha_pos.le, Real.sqrt_mul ha_pos.le]
    have hsb : Real.sqrt b ≠ 0 := (Real.sqrt_pos.mpr hb_pos).ne'
    field_simp [hsb]
    rw [Real.sq_sqrt hb_pos.le]
  let r : ℝ → ℂ := fun ε ↦
    (((-v : ℂ) + (sgn * ε : ℝ) * Complex.I) - (slitRootMinus γ lam1 : ℂ)) /
      (((-v : ℂ) + (sgn * ε : ℝ) * Complex.I) - (slitRootPlus γ lam1 : ℂ))
  have hr_eq : ∀ ε : ℝ, 0 < ε →
      r ε = (((-a * b + ε ^ 2) / (b ^ 2 + ε ^ 2) : ℝ) : ℂ) +
        (((-sgn * ε * (a + b)) / (b ^ 2 + ε ^ 2) : ℝ) : ℂ) * Complex.I := by
    intro ε _
    have hden_c : ((-v : ℂ) + (sgn * ε : ℝ) * Complex.I) - (slitRootPlus γ lam1 : ℂ) ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp only [Complex.sub_re, Complex.add_re, Complex.neg_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
        sub_zero, add_zero, Complex.zero_re] at hre
      linarith
    have hden_r : b ^ 2 + ε ^ 2 ≠ 0 := by positivity
    have hsgn2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    have hsgn2_c : (sgn : ℂ) ^ 2 = 1 := by exact_mod_cast hsgn2
    dsimp [r]
    rw [div_eq_iff hden_c]
    dsimp [a, b]
    push_cast
    have hden_c2 : ((v : ℂ) + (slitRootPlus γ lam1 : ℂ)) ^ 2 + (ε : ℂ) ^ 2 ≠ 0 := by
      dsimp [b] at hden_r
      exact_mod_cast hden_r
    field_simp [hden_c2]
    ring_nf
    rw [Complex.I_sq, hsgn2_c]
    ring
  have hr_lim : Filter.Tendsto r (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)))
      (nhds ((-(a / b) : ℝ) : ℂ)) := by
    have hr_re : Filter.Tendsto (fun ε : ℝ ↦ (-a * b + ε ^ 2) / (b ^ 2 + ε ^ 2))
        (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) (nhds (-(a / b))) := by
      have hc : ContinuousAt (fun ε : ℝ ↦ (-a * b + ε ^ 2) / (b ^ 2 + ε ^ 2)) 0 := by
        fun_prop (disch := positivity)
      have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      have hval : (-a * b + (0 : ℝ) ^ 2) / (b ^ 2 + 0 ^ 2) = -(a / b) := by
        field_simp [hb_pos.ne']; ring
      rwa [hval] at ht
    have hr_im : Filter.Tendsto (fun ε : ℝ ↦ -sgn * ε * (a + b) / (b ^ 2 + ε ^ 2))
        (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) (nhds 0) := by
      have hc : ContinuousAt (fun ε : ℝ ↦ -sgn * ε * (a + b) / (b ^ 2 + ε ^ 2)) 0 := by
        fun_prop (disch := positivity)
      have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa using ht
    have hcomb := (Complex.continuous_ofReal.continuousAt.tendsto.comp hr_re).add
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp hr_im).mul_const Complex.I)
    have hcomb' : Filter.Tendsto (fun ε : ℝ ↦
        (((-a * b + ε ^ 2) / (b ^ 2 + ε ^ 2) : ℝ) : ℂ) +
          (((-sgn * ε * (a + b)) / (b ^ 2 + ε ^ 2) : ℝ) : ℂ) * Complex.I)
        (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) (nhds ((-(a / b) : ℝ) : ℂ)) := by
      simpa only [Function.comp_def, Complex.ofReal_zero, zero_mul, add_zero] using hcomb
    have hev : (fun ε : ℝ ↦
        (((-a * b + ε ^ 2) / (b ^ 2 + ε ^ 2) : ℝ) : ℂ) +
          (((-sgn * ε * (a + b)) / (b ^ 2 + ε ^ 2) : ℝ) : ℂ) * Complex.I) =ᶠ[
        nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))] r := by
      filter_upwards [self_mem_nhdsWithin] with (ε : ℝ) (hε : (0 : ℝ) < ε)
      exact (hr_eq ε hε).symm
    exact hcomb'.congr' hev
  have hr_norm : Filter.Tendsto (fun ε : ℝ ↦ ‖r ε‖)
      (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) (nhds (a / b)) := by
    have h := (continuous_norm.continuousAt.tendsto.comp hr_lim)
    have hn : ‖((-(a / b) : ℝ) : ℂ)‖ = a / b := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos ha_pos hb_pos)]
    rwa [hn] at h
  have hr_quot : Filter.Tendsto (fun ε : ℝ ↦ (r ε).re / ‖r ε‖)
      (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) (nhds (-1)) := by
    have hre : Filter.Tendsto (fun ε : ℝ ↦ (r ε).re)
        (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) (nhds (-(a / b))) :=
      Complex.continuous_re.continuousAt.tendsto.comp hr_lim
    have hdiv := hre.div hr_norm (div_pos ha_pos hb_pos).ne'
    have hval : -(a / b) / (a / b) = -1 := by field_simp [ha_pos.ne', hb_pos.ne']
    rwa [hval] at hdiv
  have hr_arg : Filter.Tendsto (fun ε : ℝ ↦ (r ε).arg)
      (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) (nhds (-sgn * Real.pi)) := by
    have harc : Filter.Tendsto (fun ε : ℝ ↦ Real.arccos ((r ε).re / ‖r ε‖))
        (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) (nhds Real.pi) := by
      simpa [Real.arccos_neg_one, Function.comp_def] using
        Real.continuous_arccos.continuousAt.tendsto.comp hr_quot
    rcases hsgn with rfl | rfl
    · simp only [neg_neg, one_mul]
      refine harc.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      have him : 0 < (r ε).im := by
        rw [hr_eq ε hε]
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_re, mul_zero, Complex.I_im, mul_one, add_zero, zero_add]
        have : -(-1 : ℝ) * ε * (a + b) / (b ^ 2 + ε ^ 2) = ε * (a + b) / (b ^ 2 + ε ^ 2) := by ring
        rw [this]
        positivity
      exact (Complex.arg_of_im_pos him).symm
    · simp only [neg_mul, one_mul]
      refine harc.neg.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      have him : (r ε).im < 0 := by
        rw [hr_eq ε hε]
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_re, mul_zero, Complex.I_im, mul_one, add_zero, zero_add]
        have : -(1 : ℝ) * ε * (a + b) / (b ^ 2 + ε ^ 2) = -(ε * (a + b) / (b ^ 2 + ε ^ 2)) := by
          ring
        rw [this]
        exact neg_neg_of_pos (by positivity)
      exact (Complex.arg_of_im_neg him).symm
  have hr_log_re : Filter.Tendsto (fun ε : ℝ ↦ (Complex.log (r ε)).re)
      (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) (nhds (Real.log (a / b))) := by
    have hlog := (Real.continuousAt_log (div_pos ha_pos hb_pos).ne').tendsto.comp hr_norm
    exact hlog.congr fun ε ↦ (Complex.log_re (r ε)).symm
  have hr_log : Filter.Tendsto (fun ε : ℝ ↦ Complex.log (r ε))
      (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)))
      (nhds ((Real.log (a / b) : ℂ) + ((-sgn * Real.pi : ℝ) : ℂ) * Complex.I)) := by
    have hcomb := (Complex.continuous_ofReal.continuousAt.tendsto.comp hr_log_re).add
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp hr_arg).mul_const Complex.I)
    refine hcomb.congr fun ε ↦ ?_
    change ((Complex.log (r ε)).re : ℂ) + ((r ε).arg : ℂ) * Complex.I = Complex.log (r ε)
    rw [← Complex.log_im (r ε)]
    exact Complex.re_add_im (Complex.log (r ε))
  have hexp : Filter.Tendsto (fun ε : ℝ ↦ Complex.exp ((1 / 2 : ℂ) * Complex.log (r ε)))
      (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)))
      (nhds (-(sgn : ℂ) * Complex.I * (Real.sqrt (a / b) : ℂ))) := by
    have ht := (Complex.continuous_exp.continuousAt.tendsto.comp (hr_log.const_mul (1 / 2 : ℂ)))
    have hval : Complex.exp ((1 / 2 : ℂ) *
        ((Real.log (a / b) : ℂ) + ((-sgn * Real.pi : ℝ) : ℂ) * Complex.I)) =
        -(sgn : ℂ) * Complex.I * (Real.sqrt (a / b) : ℂ) := by
      have harg :
          (1 / 2 : ℂ) * ((Real.log (a / b) : ℂ) + ((-sgn * Real.pi : ℝ) : ℂ) * Complex.I) =
            ((1 / 2 * Real.log (a / b) : ℝ) : ℂ) +
              ((-sgn * (Real.pi / 2) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_add, ← Complex.ofReal_exp, mul_comm (1 / 2 : ℝ) (Real.log (a / b)),
        ← Real.rpow_def_of_pos (div_pos ha_pos hb_pos), ← Real.sqrt_eq_rpow, Complex.exp_mul_I]
      rcases hsgn with rfl | rfl
      · simp; ring
      · simp; ring
    rwa [hval] at ht
  have hw : Filter.Tendsto
      (fun ε : ℝ ↦ ((-v : ℂ) + (sgn * ε : ℝ) * Complex.I) - (slitRootPlus γ lam1 : ℂ))
      (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) (nhds (-(b : ℂ))) := by
    have hc : ContinuousAt (fun ε : ℝ ↦
        ((-v : ℂ) + (sgn * ε : ℝ) * Complex.I) - (slitRootPlus γ lam1 : ℂ)) 0 := by
      fun_prop
    have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    have hval : ((-v : ℂ) + (sgn * (0 : ℝ) : ℝ) * Complex.I) - (slitRootPlus γ lam1 : ℂ) =
        -(b : ℂ) := by
      dsimp [b]; push_cast; ring
    rwa [hval] at ht
  have hmul := hw.mul hexp
  have hlim_eq : -(b : ℂ) * (-(sgn : ℂ) * Complex.I * (Real.sqrt (a / b) : ℂ)) =
      (sgn : ℂ) * Complex.I * (slitCutSqrt γ lam1 v : ℂ) := by
    rw [← hs_eq]
    push_cast
    ring
  rw [hlim_eq] at hmul
  exact hmul.congr fun ε ↦ (slitBranchRoot_def γ lam1 _).symm

/-- Lower-edge limit of `slitBranchRoot` across the branch cut
($0 < 2\gamma\lambda_1 v - v^2 - \gamma^2$): $a(-v - i\varepsilon) \to -i s(\lambda_1, v)$
as $\varepsilon \to 0^+$. -/
theorem tendsto_slitBranchRoot_neg_sub_I (γ lam1 : ℝ) (hγ : 0 < γ) (hlam1 : 1 ≤ lam1)
    {v : ℝ} (hv : 0 < 2 * γ * lam1 * v - v ^ 2 - γ ^ 2) :
    Filter.Tendsto
      (fun ε : ℝ ↦ slitBranchRoot γ lam1 ((-v : ℂ) - (ε : ℂ) * Complex.I))
      (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)))
      (nhds (-Complex.I * (slitCutSqrt γ lam1 v : ℂ))) := by
  have h := slitBranchRoot_neg_sub_or_add_tendsto γ lam1 hγ hlam1 hv (-1) (Or.inl rfl)
  refine h.congr' (Filter.Eventually.of_forall fun ε ↦ ?_) |>.mono_right (by simp)
  congr 1; push_cast; ring

/-- Upper-edge limit of `slitBranchRoot` across the branch cut
($0 < 2\gamma\lambda_1 v - v^2 - \gamma^2$): $a(-v + i\varepsilon) \to +i s(\lambda_1, v)$
as $\varepsilon \to 0^+$. -/
theorem tendsto_slitBranchRoot_neg_add_I (γ lam1 : ℝ) (hγ : 0 < γ) (hlam1 : 1 ≤ lam1)
    {v : ℝ} (hv : 0 < 2 * γ * lam1 * v - v ^ 2 - γ ^ 2) :
    Filter.Tendsto
      (fun ε : ℝ ↦ slitBranchRoot γ lam1 ((-v : ℂ) + (ε : ℂ) * Complex.I))
      (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)))
      (nhds (Complex.I * (slitCutSqrt γ lam1 v : ℂ))) := by
  have h := slitBranchRoot_neg_sub_or_add_tendsto γ lam1 hγ hlam1 hv 1 (Or.inr rfl)
  refine h.congr' (Filter.Eventually.of_forall fun ε ↦ ?_) |>.mono_right (by simp)
  congr 1; push_cast; ring

private noncomputable def slitCosArgD1 (γ lam1 k w : ℝ) : ℝ :=
  let s := slitCutSqrt γ lam1 w;
  γ * (lam1 * w - γ) / s ^ 3 * Real.cos (k * s) -
    k * w * (γ * lam1 - w) / s ^ 2 * Real.sin (k * s)

private noncomputable def slitCosArgD2Diff (γ lam1 k v : ℝ) : ℝ :=
  let s := slitCutSqrt γ lam1 v;
  -k ^ 2 * γ ^ 2 * (lam1 ^ 2 - 1) * v / s ^ 3 * Real.cos (k * s) +
    γ * (2 * lam1 * v ^ 2 - γ * (lam1 ^ 2 + 3) * v + 2 * γ ^ 2 * lam1) / s ^ 5 *
      (Real.cos (k * s) + k * s * Real.sin (k * s))

private lemma hasDerivAt_slitCutSqrt (γ lam1 : ℝ) {v : ℝ}
    (hv : 0 < 2 * γ * lam1 * v - v ^ 2 - γ ^ 2) :
    HasDerivAt (slitCutSqrt γ lam1) ((γ * lam1 - v) / slitCutSqrt γ lam1 v) v := by
  have hinner : HasDerivAt (fun w : ℝ ↦ 2 * γ * lam1 * w - w ^ 2 - γ ^ 2)
      (2 * γ * lam1 - 2 * v) v := by
    have h1 := ((hasDerivAt_id v).const_mul (2 * γ * lam1)).sub (hasDerivAt_pow 2 v)
    exact (h1.sub_const (γ ^ 2)).congr_deriv (by simp)
  have hsq := (Real.hasDerivAt_sqrt hv.ne').comp v hinner
  refine (hsq.congr_of_eventuallyEq
    (.of_forall fun w ↦ by dsimp [Function.comp_def]; rw [slitCutSqrt_def])).congr_deriv ?_
  rw [slitCutSqrt_def]; field_simp

private lemma hasDerivAt_slitCosArg (γ lam1 k : ℝ) {v : ℝ}
    (hv : 0 < 2 * γ * lam1 * v - v ^ 2 - γ ^ 2) :
    HasDerivAt (fun w : ℝ ↦ w * Real.cos (k * slitCutSqrt γ lam1 w) / slitCutSqrt γ lam1 w)
      (slitCosArgD1 γ lam1 k v) v := by
  set s := slitCutSqrt γ lam1 v
  have hs_def : s = Real.sqrt (2 * γ * lam1 * v - v ^ 2 - γ ^ 2) := slitCutSqrt_def γ lam1 v
  have hs_pos : 0 < s := hs_def ▸ Real.sqrt_pos.mpr hv
  have hs_sq : s ^ 2 = 2 * γ * lam1 * v - v ^ 2 - γ ^ 2 := hs_def ▸ Real.sq_sqrt hv.le
  have hs_d := hasDerivAt_slitCutSqrt γ lam1 hv
  have hcos_d : HasDerivAt (fun w : ℝ ↦ Real.cos (k * slitCutSqrt γ lam1 w))
      (-Real.sin (k * s) * (k * ((γ * lam1 - v) / s))) v :=
    ((hs_d.const_mul k).cos)
  have hnum := (hasDerivAt_id v).mul hcos_d
  have hdiv := hnum.div hs_d hs_pos.ne'
  refine hdiv.congr_deriv ?_
  unfold slitCosArgD1
  dsimp only [Pi.mul_apply, Pi.div_apply, id_eq]
  rw [show slitCutSqrt γ lam1 v = s from rfl]
  field_simp [hs_pos.ne']
  linear_combination Real.cos (k * s) * hs_sq

private lemma hasDerivAt_slitCosArgD1 (γ lam1 k : ℝ) {v : ℝ}
    (hv : 0 < 2 * γ * lam1 * v - v ^ 2 - γ ^ 2) :
    HasDerivAt (slitCosArgD1 γ lam1 k)
      (slitCosArgD2Diff γ lam1 k v +
        k ^ 2 * (v * Real.cos (k * slitCutSqrt γ lam1 v) / slitCutSqrt γ lam1 v)) v := by
  set s := slitCutSqrt γ lam1 v
  have hs_def : s = Real.sqrt (2 * γ * lam1 * v - v ^ 2 - γ ^ 2) := slitCutSqrt_def γ lam1 v
  have hs_pos : 0 < s := hs_def ▸ Real.sqrt_pos.mpr hv
  have hs_sq : s ^ 2 = 2 * γ * lam1 * v - v ^ 2 - γ ^ 2 := hs_def ▸ Real.sq_sqrt hv.le
  have hs_d := hasDerivAt_slitCutSqrt γ lam1 hv
  have hcos_d : HasDerivAt (fun w : ℝ ↦ Real.cos (k * slitCutSqrt γ lam1 w))
      (-Real.sin (k * s) * (k * ((γ * lam1 - v) / s))) v := (hs_d.const_mul k).cos
  have hsin_d : HasDerivAt (fun w : ℝ ↦ Real.sin (k * slitCutSqrt γ lam1 w))
      (Real.cos (k * s) * (k * ((γ * lam1 - v) / s))) v := (hs_d.const_mul k).sin
  have hA_num : HasDerivAt (fun w : ℝ ↦ γ * (lam1 * w - γ)) (γ * lam1) v := by
    have h1 := ((hasDerivAt_id v).const_mul lam1).sub_const γ
    exact (h1.const_mul γ).congr_deriv (by simp)
  have hA_den : HasDerivAt (fun w : ℝ ↦ slitCutSqrt γ lam1 w ^ 3)
      (3 * s ^ 2 * ((γ * lam1 - v) / s)) v := by
    have h := (hasDerivAt_pow 3 s).comp v hs_d
    exact (h.congr_of_eventuallyEq (.of_forall fun w ↦ rfl)).congr_deriv (by simp [s])
  have hA := hA_num.div hA_den (pow_ne_zero 3 hs_pos.ne')
  have hB_num : HasDerivAt (fun w : ℝ ↦ k * w * (γ * lam1 - w))
      (k * (γ * lam1 - v) + k * v * (-1)) v := by
    have h1 := ((hasDerivAt_id v).const_mul k).mul
      ((hasDerivAt_const v (γ * lam1)).sub (hasDerivAt_id v))
    exact (h1.congr_of_eventuallyEq (.of_forall fun w ↦ rfl)).congr_deriv (by simp)
  have hB_den : HasDerivAt (fun w : ℝ ↦ slitCutSqrt γ lam1 w ^ 2)
      (2 * s * ((γ * lam1 - v) / s)) v := by
    have h := (hasDerivAt_pow 2 s).comp v hs_d
    exact (h.congr_of_eventuallyEq (.of_forall fun w ↦ rfl)).congr_deriv (by simp [s])
  have hB := hB_num.div hB_den (pow_ne_zero 2 hs_pos.ne')
  have htot := ((hA.mul hcos_d).sub (hB.mul hsin_d)).congr_of_eventuallyEq
    (.of_forall fun w ↦ rfl)
  refine htot.congr_deriv ?_
  unfold slitCosArgD2Diff
  dsimp only [Pi.sub_apply, Pi.mul_apply, Pi.div_apply]
  rw [show slitCutSqrt γ lam1 v = s from rfl]
  have hs3 : s ^ 3 = s * (2 * γ * lam1 * v - v ^ 2 - γ ^ 2) := by
    rw [pow_succ, hs_sq]; ring
  have hs4 : s ^ 4 = (2 * γ * lam1 * v - v ^ 2 - γ ^ 2) ^ 2 := by
    rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs_sq]
  field_simp [hs_pos.ne']
  ring_nf
  rw [hs4, hs3, hs_sq]
  ring

/-- Inside the branch cut ($0 < 2\gamma\lambda_1 v - v^2 - \gamma^2$), the slit jump of `phiKernel`
across $q = -v \mp i\varepsilon$ converges as $\varepsilon \to 0^+$ to
$-i\pi\gamma(\partial_v^2 - k^2)\left(v\frac{\cos(k s)}{s}\right)$
(Section 2.2, line 280, repairing the omitted $-i$ factor in Eq. `\ref{slitphiB}`). -/
theorem phiKernel_slit_jump_inside (γ lam1 : ℝ) (hγ : 0 < γ) (hlam1 : 1 ≤ lam1)
    (k : ℝ) {v : ℝ} (hv : 0 < 2 * γ * lam1 * v - v ^ 2 - γ ^ 2) :
    Filter.Tendsto
      (fun ε : ℝ ↦ phiKernel γ lam1 k ((-v : ℂ) - (ε : ℂ) * Complex.I) -
        phiKernel γ lam1 k ((-v : ℂ) + (ε : ℂ) * Complex.I))
      (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)))
      (nhds (-Complex.I * ((Real.pi * γ : ℝ) : ℂ) *
        ((deriv (deriv (fun w : ℝ ↦
          w * Real.cos (k * slitCutSqrt γ lam1 w) / slitCutSqrt γ lam1 w)) v -
          k ^ 2 * (v * Real.cos (k * slitCutSqrt γ lam1 v) / slitCutSqrt γ lam1 v) : ℝ) : ℂ))) := by
  set s := slitCutSqrt γ lam1 v
  have hs_def : s = Real.sqrt (2 * γ * lam1 * v - v ^ 2 - γ ^ 2) := slitCutSqrt_def γ lam1 v
  have hs_pos : 0 < s := hs_def ▸ Real.sqrt_pos.mpr hv
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  have hm_a := tendsto_slitBranchRoot_neg_sub_I γ lam1 hγ hlam1 hv
  have hp_a := tendsto_slitBranchRoot_neg_add_I γ lam1 hγ hlam1 hv
  have hm_w : Filter.Tendsto (fun ε : ℝ ↦ (-v : ℂ) - (ε : ℂ) * Complex.I)
      (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) (nhds (-v : ℂ)) := by
    have hc : ContinuousAt (fun ε : ℝ ↦ (-v : ℂ) - (ε : ℂ) * Complex.I) 0 := by fun_prop
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hp_w : Filter.Tendsto (fun ε : ℝ ↦ (-v : ℂ) + (ε : ℂ) * Complex.I)
      (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) (nhds (-v : ℂ)) := by
    have hc : ContinuousAt (fun ε : ℝ ↦ (-v : ℂ) + (ε : ℂ) * Complex.I) 0 := by fun_prop
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  let F : ℂ → ℂ → ℂ := fun w a ↦
    let c : ℂ := ((|k| : ℝ) : ℂ)
    let Q := (γ : ℂ) * (-2 * (lam1 : ℂ) * w ^ 2 -
      (γ : ℂ) * ((lam1 : ℂ) ^ 2 + 3) * w - 2 * (γ : ℂ) ^ 2 * (lam1 : ℂ))
    Complex.exp (-c * a) *
      (c ^ 2 * (γ : ℂ) ^ 2 * ((lam1 : ℂ) ^ 2 - 1) * w / a ^ 3 + (1 + c * a) * Q / a ^ 5)
  have hF_m : ContinuousAt (fun p : ℂ × ℂ ↦ F p.1 p.2) ((-v : ℂ), -Complex.I * (s : ℂ)) := by
    have ha_ne : (-Complex.I * (s : ℂ)) ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hs_ne
    dsimp [F]; fun_prop (disch := exact pow_ne_zero _ ha_ne)
  have hF_p : ContinuousAt (fun p : ℂ × ℂ ↦ F p.1 p.2) ((-v : ℂ), Complex.I * (s : ℂ)) := by
    have ha_ne : (Complex.I * (s : ℂ)) ≠ 0 := mul_ne_zero Complex.I_ne_zero hs_ne
    dsimp [F]; fun_prop (disch := exact pow_ne_zero _ ha_ne)
  have hlim_m : Filter.Tendsto
      (fun ε : ℝ ↦ phiKernel γ lam1 k ((-v : ℂ) - (ε : ℂ) * Complex.I))
      (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)))
      (nhds (((Real.pi * γ / 2 : ℝ) : ℂ) * F (-v : ℂ) (-Complex.I * (s : ℂ)))) := by
    have ht := (hF_m.tendsto.comp (hm_w.prodMk_nhds hm_a)).const_mul ((Real.pi * γ / 2 : ℝ) : ℂ)
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with (ε : ℝ) (hε : (0 : ℝ) < ε)
    have hmem : ((-v : ℂ) - (ε : ℂ) * Complex.I) ∈ slitCutCompl γ lam1 := by
      rw [slitCutCompl_def]; left; simp [hε.ne']
    dsimp only [Function.comp_def, F]
    rw [phiKernel_eq_slitKernelDiff hγ hlam1 k hmem, slitKernelDiff_def]
  have hlim_p : Filter.Tendsto
      (fun ε : ℝ ↦ phiKernel γ lam1 k ((-v : ℂ) + (ε : ℂ) * Complex.I))
      (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)))
      (nhds (((Real.pi * γ / 2 : ℝ) : ℂ) * F (-v : ℂ) (Complex.I * (s : ℂ)))) := by
    have ht := (hF_p.tendsto.comp (hp_w.prodMk_nhds hp_a)).const_mul ((Real.pi * γ / 2 : ℝ) : ℂ)
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with (ε : ℝ) (hε : (0 : ℝ) < ε)
    have hmem : ((-v : ℂ) + (ε : ℂ) * Complex.I) ∈ slitCutCompl γ lam1 := by
      rw [slitCutCompl_def]; left; simp [hε.ne']
    dsimp only [Function.comp_def, F]
    rw [phiKernel_eq_slitKernelDiff hγ hlam1 k hmem, slitKernelDiff_def]
  have hderiv_v : deriv (deriv (fun w : ℝ ↦
      w * Real.cos (k * slitCutSqrt γ lam1 w) / slitCutSqrt γ lam1 w)) v -
      k ^ 2 * (v * Real.cos (k * s) / s) = slitCosArgD2Diff γ lam1 k v := by
    have hopen : IsOpen {w : ℝ | 0 < 2 * γ * lam1 * w - w ^ 2 - γ ^ 2} :=
      isOpen_lt continuous_const (by fun_prop)
    have hev : (fun w : ℝ ↦
        deriv (fun w' : ℝ ↦ w' * Real.cos (k * slitCutSqrt γ lam1 w') / slitCutSqrt γ lam1 w') w)
        =ᶠ[nhds v] slitCosArgD1 γ lam1 k := by
      filter_upwards [hopen.mem_nhds hv] with w hw
      exact (hasDerivAt_slitCosArg γ lam1 k hw).deriv
    rw [hev.deriv_eq, (hasDerivAt_slitCosArgD1 γ lam1 k hv).deriv, add_sub_cancel_right]
  have hval : ((Real.pi * γ / 2 : ℝ) : ℂ) * F (-v : ℂ) (-Complex.I * (s : ℂ)) -
      ((Real.pi * γ / 2 : ℝ) : ℂ) * F (-v : ℂ) (Complex.I * (s : ℂ)) =
      -Complex.I * ((Real.pi * γ : ℝ) : ℂ) * ((slitCosArgD2Diff γ lam1 k v : ℝ) : ℂ) := by
    dsimp [F, slitCosArgD2Diff]
    rw [show slitCutSqrt γ lam1 v = s from rfl]
    have hcos_abs : Real.cos (|k| * s) = Real.cos (k * s) := by
      rcases le_total k 0 with hk | hk
      · rw [abs_of_nonpos hk, neg_mul, Real.cos_neg]
      · rw [abs_of_nonneg hk]
    have hsin_abs : |k| * Real.sin (|k| * s) = k * Real.sin (k * s) := by
      rcases le_total k 0 with hk | hk
      · rw [abs_of_nonpos hk, neg_mul, neg_mul, Real.sin_neg]; ring
      · rw [abs_of_nonneg hk]
    have hexp_m : Complex.exp (-((|k| : ℝ) : ℂ) * (-Complex.I * (s : ℂ))) =
        (Real.cos (k * s) : ℂ) + (Real.sin (|k| * s) : ℂ) * Complex.I := by
      rw [show -((|k| : ℝ) : ℂ) * (-Complex.I * (s : ℂ)) = ((|k| * s : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos_abs]
    have hexp_p : Complex.exp (-((|k| : ℝ) : ℂ) * (Complex.I * (s : ℂ))) =
        (Real.cos (k * s) : ℂ) - (Real.sin (|k| * s) : ℂ) * Complex.I := by
      rw [show -((|k| : ℝ) : ℂ) * (Complex.I * (s : ℂ)) = ((-(|k| * s) : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
        hcos_abs]
      push_cast; ring
    have hc2 : (((|k| : ℝ) : ℂ)) ^ 2 = ((k ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, sq_abs]
    rw [hexp_m, hexp_p, hc2]
    have hIm : (-Complex.I * (s : ℂ)) ^ 3 = Complex.I * (s : ℂ) ^ 3 := by
      calc (-Complex.I * (s : ℂ)) ^ 3 = -Complex.I ^ 3 * (s : ℂ) ^ 3 := by ring
        _ = -(Complex.I ^ 2 * Complex.I) * (s : ℂ) ^ 3 := by ring
        _ = Complex.I * (s : ℂ) ^ 3 := by rw [Complex.I_sq]; ring
    have hIp : (Complex.I * (s : ℂ)) ^ 3 = -Complex.I * (s : ℂ) ^ 3 := by
      calc (Complex.I * (s : ℂ)) ^ 3 = (Complex.I ^ 2 * Complex.I) * (s : ℂ) ^ 3 := by ring
        _ = -Complex.I * (s : ℂ) ^ 3 := by rw [Complex.I_sq]; ring
    have hIm5 : (-Complex.I * (s : ℂ)) ^ 5 = -Complex.I * (s : ℂ) ^ 5 := by
      calc (-Complex.I * (s : ℂ)) ^ 5 = -(Complex.I ^ 2) ^ 2 * Complex.I * (s : ℂ) ^ 5 := by ring
        _ = -Complex.I * (s : ℂ) ^ 5 := by rw [Complex.I_sq]; ring
    have hIp5 : (Complex.I * (s : ℂ)) ^ 5 = Complex.I * (s : ℂ) ^ 5 := by
      calc (Complex.I * (s : ℂ)) ^ 5 = (Complex.I ^ 2) ^ 2 * Complex.I * (s : ℂ) ^ 5 := by ring
        _ = Complex.I * (s : ℂ) ^ 5 := by rw [Complex.I_sq]; ring
    rw [hIm, hIp, hIm5, hIp5]
    set Sabs : ℂ := (Real.sin (|k| * s) : ℂ)
    have hsin_c : (((|k| : ℝ) : ℂ) * Sabs) = (k : ℂ) * (Real.sin (k * s) : ℂ) := by
      dsimp only [Sabs]; rw [← Complex.ofReal_mul, hsin_abs, Complex.ofReal_mul]
    rw [show ((Real.pi * γ / 2 : ℝ) : ℂ) = (Real.pi : ℂ) * (γ : ℂ) / 2 by push_cast; rfl]
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_ofNat,
      Complex.ofReal_one]
    have hden3 : Complex.I * (s : ℂ) ^ 3 ≠ 0 := mul_ne_zero Complex.I_ne_zero (pow_ne_zero 3 hs_ne)
    have hden3n : -Complex.I * (s : ℂ) ^ 3 ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (pow_ne_zero 3 hs_ne)
    have hden5 : Complex.I * (s : ℂ) ^ 5 ≠ 0 := mul_ne_zero Complex.I_ne_zero (pow_ne_zero 5 hs_ne)
    have hden5n : -Complex.I * (s : ℂ) ^ 5 ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (pow_ne_zero 5 hs_ne)
    field_simp [hs_ne, hden3, hden3n, hden5, hden5n]
    ring_nf
    rw [Complex.I_sq]
    ring_nf
    linear_combination
      (4 * (γ : ℂ) ^ 2 * (lam1 : ℂ) * (v : ℂ) ^ 2 * (s : ℂ) -
        2 * (γ : ℂ) ^ 3 * (lam1 : ℂ) ^ 2 * (v : ℂ) * (s : ℂ) -
        6 * (γ : ℂ) ^ 3 * (v : ℂ) * (s : ℂ) +
        4 * (γ : ℂ) ^ 4 * (lam1 : ℂ) * (s : ℂ)) * hsin_c
  rw [hderiv_v, ← hval]
  exact hlim_m.sub hlim_p

/-- Counterexample for Eq. `\ref{slitphiB}` (`K-eigenvalues.tex`, Section 2.2, line 280):
at $(\gamma, \lambda_1, k, v) = (1, 2, 0, 1)$, the printed right-hand side evaluates to the
strictly positive real number $\frac{\pi}{4\sqrt{2}}$, whereas the true slit jump
$\lim_{\varepsilon\to 0^+}(\phi(0, -1 - i\varepsilon) - \phi(0, -1 + i\varepsilon))$ equals
$-i\frac{\pi}{4\sqrt{2}} \notin \mathbb{R}$. -/
theorem erratum_slitphiB_missing_neg_I :
    let printed :=
      Real.pi * 1 *
        (deriv (deriv (fun w : ℝ ↦
          w * Real.cos (0 * slitCutSqrt 1 2 w) / slitCutSqrt 1 2 w)) 1 -
          0 ^ 2 * (1 * Real.cos (0 * slitCutSqrt 1 2 1) / slitCutSqrt 1 2 1))
    printed = Real.pi / (4 * Real.sqrt 2) ∧
    0 < printed ∧
    Filter.Tendsto
      (fun ε : ℝ ↦ phiKernel 1 2 0 ((-1 : ℂ) - (ε : ℂ) * Complex.I) -
        phiKernel 1 2 0 ((-1 : ℂ) + (ε : ℂ) * Complex.I))
      (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)))
      (nhds (-Complex.I * ((Real.pi / (4 * Real.sqrt 2) : ℝ) : ℂ))) ∧
    (printed : ℂ) ≠ -Complex.I * ((Real.pi / (4 * Real.sqrt 2) : ℝ) : ℂ) := by
  dsimp only
  have hv : (0 : ℝ) < 2 * 1 * 2 * 1 - 1 ^ 2 - 1 ^ 2 := by norm_num
  have hjump := phiKernel_slit_jump_inside 1 2 zero_lt_one (by norm_num : (1 : ℝ) ≤ 2) 0 hv
  have hopen : IsOpen {w : ℝ | 0 < 2 * 1 * 2 * w - w ^ 2 - 1 ^ 2} :=
    isOpen_lt continuous_const (by fun_prop)
  have hev : (fun w : ℝ ↦
      deriv (fun w' : ℝ ↦ w' * Real.cos (0 * slitCutSqrt 1 2 w') / slitCutSqrt 1 2 w') w)
      =ᶠ[nhds (1 : ℝ)] slitCosArgD1 1 2 0 := by
    filter_upwards [hopen.mem_nhds hv] with w hw
    exact (hasDerivAt_slitCosArg 1 2 0 hw).deriv
  have hd2 : deriv (deriv (fun w : ℝ ↦
      w * Real.cos (0 * slitCutSqrt 1 2 w) / slitCutSqrt 1 2 w)) 1 -
      0 ^ 2 * (1 * Real.cos (0 * slitCutSqrt 1 2 1) / slitCutSqrt 1 2 1) =
      1 / (4 * Real.sqrt 2) := by
    rw [hev.deriv_eq, (hasDerivAt_slitCosArgD1 1 2 0 hv).deriv]
    norm_num [slitCosArgD2Diff, slitCutSqrt_def]
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have hs5 : Real.sqrt 2 ^ 5 = 4 * Real.sqrt 2 := by
      rw [show Real.sqrt 2 ^ 5 = (Real.sqrt 2 ^ 2) ^ 2 * Real.sqrt 2 by ring, hs2]; norm_num
    rw [hs5]
    ring
  have hprint : Real.pi * 1 *
      (deriv (deriv (fun w : ℝ ↦
        w * Real.cos (0 * slitCutSqrt 1 2 w) / slitCutSqrt 1 2 w)) 1 -
        0 ^ 2 * (1 * Real.cos (0 * slitCutSqrt 1 2 1) / slitCutSqrt 1 2 1)) =
      Real.pi / (4 * Real.sqrt 2) := by
    rw [hd2]; ring
  have hpos : 0 < Real.pi / (4 * Real.sqrt 2) := by positivity
  refine ⟨hprint, by rw [hprint]; exact hpos, ?_, ?_⟩
  · have hlim_eq : -Complex.I * ((Real.pi * 1 : ℝ) : ℂ) *
        ((deriv (deriv (fun w : ℝ ↦
          w * Real.cos (0 * slitCutSqrt 1 2 w) / slitCutSqrt 1 2 w)) 1 -
          0 ^ 2 * (1 * Real.cos (0 * slitCutSqrt 1 2 1) / slitCutSqrt 1 2 1) : ℝ) : ℂ) =
        -Complex.I * ((Real.pi / (4 * Real.sqrt 2) : ℝ) : ℂ) := by
      rw [hd2]; push_cast; ring
    simpa only [hlim_eq, Complex.ofReal_one] using hjump
  · rw [hprint]
    intro heq
    have him := congrArg Complex.im heq
    simp only [Complex.ofReal_im, Complex.mul_im, Complex.neg_im, Complex.I_im,
      Complex.ofReal_re] at him
    linarith

end

end Papers.arxiv_2308_05682
