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

public import Papers.arxiv_2308_05682.ConnectedSlit
import Papers.arxiv_2308_05682.ConnectedSlitJump
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Distributional Branch-Cut Limit of the Connected Fourier Kernel

Evaluation of the distributional branch-cut limit $\varepsilon \to 0^+$ of
$\phi(k, -v - i\varepsilon) - \phi(k, -v + i\varepsilon)$ tested against
$\chi \in C_c^2((0, \infty), \mathbb{C})$ in Section 2.2 of Yan V. Fyodorov
(`arXiv:2308.05682v1`, Eqs. `\ref{slitphiA}` and `\ref{slitphiB}`).

## Main declarations

- `tendsto_integral_phiKernel_slit_jump`: proves that after integrating by parts twice in $v$ and
  passing $\varepsilon \to 0^+$ via dominated convergence against the integrable square-root
  majorant $|v - v_\pm|^{-1/2}$, the branch-cut pairing converges to
  $-i\pi\gamma \int_{v_-}^{v_+} \frac{v \cos(k s)}{s}(\chi''(v) - k^2 \chi(v))\,dv$.

## Source correspondence

- `K-eigenvalues.tex` (`arXiv:2308.05682v1`):
  Section 2.2 (lines 272–282, Eqs. `\ref{slitphiA}` and `\ref{slitphiB}`).

## Formalization notes

- Restores the $-i$ factor omitted on line 280 of Eq. `\ref{slitphiB}` (see
  `erratum_slitphiB_missing_neg_I` in `ConnectedSlitJump.lean` and
  `README.md#formalization-notes`).
-/

namespace Papers.arxiv_2308_05682

public section

open scoped Pointwise

private lemma intervalIntegrable_abs_sub_rpow {r : ℝ} (hr : -1 < r) (c a b : ℝ) :
    IntervalIntegrable (fun v : ℝ ↦ |v - c| ^ r) MeasureTheory.volume a b := by
  have hpos : ∀ u v : ℝ, 0 ≤ u → u ≤ v →
      IntervalIntegrable (fun t : ℝ ↦ |t| ^ r) MeasureTheory.volume u v := by
    intro u v hu huv
    refine (intervalIntegral.intervalIntegrable_rpow' hr).congr_ae ?_
    change (fun x : ℝ ↦ x ^ r) =ᵐ[MeasureTheory.volume.restrict (Set.uIoc u v)]
      fun t : ℝ ↦ |t| ^ r
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    refine .of_forall fun t ht ↦ ?_
    rw [Set.uIoc_of_le huv] at ht
    rw [abs_of_nonneg (hu.trans ht.1.le)]
  have hneg : ∀ u v : ℝ, u ≤ v → v ≤ 0 →
      IntervalIntegrable (fun t : ℝ ↦ |t| ^ r) MeasureTheory.volume u v := by
    intro u v huv hv
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le huv]
    have h1 : MeasureTheory.IntegrableOn (fun t : ℝ ↦ t ^ r) (Set.Ioc (-v) (-u)) :=
      (intervalIntegral.intervalIntegrable_rpow' (a := -v) (b := -u) hr).1
    have h2 : MeasureTheory.IntegrableOn (fun t : ℝ ↦ (-t) ^ r) (Set.Ico u v) := by
      have hset : -(Set.Ioc (-v) (-u)) = Set.Ico u v := by
        ext x
        simp only [Set.mem_neg, Set.mem_Ioc, Set.mem_Ico]
        constructor <;> intro ⟨h1', h2'⟩ <;> exact ⟨by linarith, by linarith⟩
      simpa [hset] using h1.comp_neg
    refine (h2.congr_set_ae MeasureTheory.Ico_ae_eq_Ioc.symm).congr_fun ?_ measurableSet_Ioc
    intro t ht
    dsimp only
    rw [abs_of_nonpos (ht.2.trans hv)]
  have hmono : ∀ u v : ℝ, u ≤ v →
      IntervalIntegrable (fun t : ℝ ↦ |t| ^ r) MeasureTheory.volume u v := by
    intro u v huv
    by_cases hu : 0 ≤ u
    · exact hpos u v hu huv
    · by_cases hv : v ≤ 0
      · exact hneg u v huv hv
      · have hu0 : u ≤ 0 := (not_le.mp hu).le
        have hv0 : 0 ≤ v := (not_le.mp hv).le
        exact (hneg u 0 hu0 le_rfl).trans (hpos 0 v le_rfl hv0)
  have habs_rpow :
      IntervalIntegrable (fun t : ℝ ↦ |t| ^ r) MeasureTheory.volume (a - c) (b - c) := by
    rcases le_total (a - c) (b - c) with h | h
    · exact hmono _ _ h
    · exact (hmono _ _ h).symm
  simpa [sub_eq_add_neg] using habs_rpow.comp_sub_right c

private lemma exists_Ioo_subset_Ioi_of_compact_support {E : Type*} [Zero E]
    {f : ℝ → E} (hf_supp : HasCompactSupport f) (hf_pos : tsupport f ⊆ Set.Ioi 0)
    (hne : (tsupport f).Nonempty) :
    ∃ A B : ℝ, 0 < A ∧ A < B ∧ tsupport f ⊆ Set.Ioo A B := by
  obtain ⟨m, hm_mem, hm_min⟩ := hf_supp.isCompact.exists_isMinOn hne continuousOn_id
  obtain ⟨M, _, hM_max⟩ := hf_supp.isCompact.exists_isMaxOn hne continuousOn_id
  have hm_pos : 0 < m := hf_pos hm_mem
  have hm_le_M : m ≤ M := hM_max hm_mem
  refine ⟨m / 2, M + 1, by linarith, by linarith, fun x hx ↦ ?_⟩
  have h1 : m ≤ x := hm_min hx
  have h2 : x ≤ M := hM_max hx
  exact ⟨by linarith, by linarith⟩

private lemma hasDerivAt_slitKernelArg_neg_I {γ lam1 : ℝ} (hγ : 0 < γ) (hlam1 : 1 ≤ lam1)
    (k : ℝ) {ε : ℝ} (hε : ε ≠ 0) (sgn : ℝ) (hsgn : sgn = -1 ∨ sgn = 1) (v : ℝ) :
    HasDerivAt
      (fun w : ℝ ↦ slitKernelArg γ lam1 k ((-w : ℂ) + ((sgn * ε : ℝ) : ℂ) * Complex.I))
      (-slitKernelArgD1 γ lam1 k ((-v : ℂ) + ((sgn * ε : ℝ) : ℂ) * Complex.I)) v := by
  have him : ((-v : ℂ) + ((sgn * ε : ℝ) : ℂ) * Complex.I).im ≠ 0 := by
    simp only [Complex.add_im, Complex.neg_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero, neg_zero]
    rcases hsgn with rfl | rfl <;> simp [hε]
  have hmem : ((-v : ℂ) + ((sgn * ε : ℝ) : ℂ) * Complex.I) ∈ slitCutCompl γ lam1 := by
    rw [slitCutCompl_def]; exact Or.inl him
  have hlin : HasDerivAt (fun w : ℝ ↦ (-w : ℂ) + ((sgn * ε : ℝ) : ℂ) * Complex.I) (-1) v := by
    simpa using ((hasDerivAt_id v).ofReal_comp.neg).add_const (((sgn * ε : ℝ) : ℂ) * Complex.I)
  have hc := (hasDerivAt_slitKernelArg hγ hlam1 k hmem).comp v hlin
  simpa [Function.comp_def] using hc

private lemma hasDerivAt_slitKernelArgD1_neg_I {γ lam1 : ℝ} (hγ : 0 < γ) (hlam1 : 1 ≤ lam1)
    (k : ℝ) {ε : ℝ} (hε : ε ≠ 0) (sgn : ℝ) (hsgn : sgn = -1 ∨ sgn = 1) (v : ℝ) :
    HasDerivAt
      (fun w : ℝ ↦ -slitKernelArgD1 γ lam1 k ((-w : ℂ) + ((sgn * ε : ℝ) : ℂ) * Complex.I))
      (slitKernelDiff γ lam1 k ((-v : ℂ) + ((sgn * ε : ℝ) : ℂ) * Complex.I) +
        ((k ^ 2 : ℝ) : ℂ) *
          slitKernelArg γ lam1 k ((-v : ℂ) + ((sgn * ε : ℝ) : ℂ) * Complex.I)) v := by
  have him : ((-v : ℂ) + ((sgn * ε : ℝ) : ℂ) * Complex.I).im ≠ 0 := by
    simp only [Complex.add_im, Complex.neg_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero, neg_zero]
    rcases hsgn with rfl | rfl <;> simp [hε]
  have hmem : ((-v : ℂ) + ((sgn * ε : ℝ) : ℂ) * Complex.I) ∈ slitCutCompl γ lam1 := by
    rw [slitCutCompl_def]; exact Or.inl him
  have hlin : HasDerivAt (fun w : ℝ ↦ (-w : ℂ) + ((sgn * ε : ℝ) : ℂ) * Complex.I) (-1) v := by
    simpa using ((hasDerivAt_id v).ofReal_comp.neg).add_const (((sgn * ε : ℝ) : ℂ) * Complex.I)
  have hc := ((hasDerivAt_slitKernelArgD1 hγ hlam1 k hmem).comp v hlin).neg
  refine hc.congr_deriv ?_
  ring

private lemma slitBranchRoot_norm_sq {γ lam1 : ℝ} (hlam1 : 1 ≤ lam1) {w : ℂ}
    (hqp : w ≠ (slitRootPlus γ lam1 : ℂ)) (hqm : w ≠ (slitRootMinus γ lam1 : ℂ)) :
    ‖slitBranchRoot γ lam1 w‖ ^ 2 =
      ‖w - (slitRootPlus γ lam1 : ℂ)‖ * ‖w - (slitRootMinus γ lam1 : ℂ)‖ := by
  rw [← norm_pow, slitBranchRoot_sq γ lam1 hlam1 hqp hqm,
    ← slitRoot_factorization_complex γ lam1 hlam1 w, norm_mul]

private lemma tendsto_slitKernelArg_jump_inside {γ lam1 : ℝ} (hγ : 0 < γ) (hlam1 : 1 ≤ lam1)
    (k : ℝ) {v : ℝ} (hv : 0 < 2 * γ * lam1 * v - v ^ 2 - γ ^ 2) :
    Filter.Tendsto
      (fun ε : ℝ ↦ slitKernelArg γ lam1 k ((-v : ℂ) - (ε : ℂ) * Complex.I) -
        slitKernelArg γ lam1 k ((-v : ℂ) + (ε : ℂ) * Complex.I))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (-2 * Complex.I * ((v * Real.cos (k * slitCutSqrt γ lam1 v) /
        slitCutSqrt γ lam1 v : ℝ) : ℂ))) := by
  set s : ℝ := slitCutSqrt γ lam1 v
  have hs_pos : 0 < s := by
    rw [show s = Real.sqrt (2 * γ * lam1 * v - v ^ 2 - γ ^ 2) from slitCutSqrt_def γ lam1 v]
    exact Real.sqrt_pos.mpr hv
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  have hm_a := tendsto_slitBranchRoot_neg_sub_I γ lam1 hγ hlam1 hv
  have hp_a := tendsto_slitBranchRoot_neg_add_I γ lam1 hγ hlam1 hv
  have hm_w : Filter.Tendsto (fun ε : ℝ ↦ (-v : ℂ) - (ε : ℂ) * Complex.I)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-v : ℂ)) := by
    have hc : Continuous (fun ε : ℝ ↦ (-v : ℂ) - (ε : ℂ) * Complex.I) := by fun_prop
    simpa using ((hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds)
  have hp_w : Filter.Tendsto (fun ε : ℝ ↦ (-v : ℂ) + (ε : ℂ) * Complex.I)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-v : ℂ)) := by
    have hc : Continuous (fun ε : ℝ ↦ (-v : ℂ) + (ε : ℂ) * Complex.I) := by fun_prop
    simpa using ((hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds)
  have hm_e : Filter.Tendsto
      (fun ε : ℝ ↦ Complex.exp
        (-((|k| : ℝ) : ℂ) * slitBranchRoot γ lam1 ((-v : ℂ) - (ε : ℂ) * Complex.I)))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Complex.exp (-((|k| : ℝ) : ℂ) * (-Complex.I * (s : ℂ))))) :=
    Complex.continuous_exp.continuousAt.tendsto.comp (hm_a.const_mul (-((|k| : ℝ) : ℂ)))
  have hp_e : Filter.Tendsto
      (fun ε : ℝ ↦ Complex.exp
        (-((|k| : ℝ) : ℂ) * slitBranchRoot γ lam1 ((-v : ℂ) + (ε : ℂ) * Complex.I)))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Complex.exp (-((|k| : ℝ) : ℂ) * (Complex.I * (s : ℂ))))) :=
    Complex.continuous_exp.continuousAt.tendsto.comp (hp_a.const_mul (-((|k| : ℝ) : ℂ)))
  have hm_arg := ((hm_w.mul hm_e).div hm_a
    (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hs_ne)).congr
    fun ε ↦ (slitKernelArg_def γ lam1 k _).symm
  have hp_arg := ((hp_w.mul hp_e).div hp_a
    (mul_ne_zero Complex.I_ne_zero hs_ne)).congr
    fun ε ↦ (slitKernelArg_def γ lam1 k _).symm
  have hcos_abs : Real.cos (|k| * s) = Real.cos (k * s) := by
    rcases le_total k 0 with hk | hk
    · rw [abs_of_nonpos hk, neg_mul, Real.cos_neg]
    · rw [abs_of_nonneg hk]
  have hlim_eq : (-v : ℂ) * Complex.exp (-((|k| : ℝ) : ℂ) * (-Complex.I * (s : ℂ))) /
        (-Complex.I * (s : ℂ)) -
      (-v : ℂ) * Complex.exp (-((|k| : ℝ) : ℂ) * (Complex.I * (s : ℂ))) /
        (Complex.I * (s : ℂ)) =
      -2 * Complex.I * ((v * Real.cos (k * s) / s : ℝ) : ℂ) := by
    have hexp_m : Complex.exp (-((|k| : ℝ) : ℂ) * (-Complex.I * (s : ℂ))) =
        (Real.cos (k * s) : ℂ) + (Real.sin (|k| * s) : ℂ) * Complex.I := by
      rw [show -((|k| : ℝ) : ℂ) * (-Complex.I * (s : ℂ)) = ((|k| * s : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos_abs]
    have hexp_p : Complex.exp (-((|k| : ℝ) : ℂ) * (Complex.I * (s : ℂ))) =
        (Real.cos (k * s) : ℂ) - (Real.sin (|k| * s) : ℂ) * Complex.I := by
      rw [show -((|k| : ℝ) : ℂ) * (Complex.I * (s : ℂ)) = ((-(|k| * s) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg, hcos_abs]
      push_cast; ring
    rw [hexp_m, hexp_p, Complex.ofReal_div, Complex.ofReal_mul]
    field_simp [hs_ne, Complex.I_ne_zero]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [← hlim_eq]
  exact hm_arg.sub hp_arg

private lemma tendsto_slitKernelArg_jump_outside {γ lam1 : ℝ} (hγ : 0 < γ) (hlam1 : 1 ≤ lam1)
    (k : ℝ) {v : ℝ} (hv : 2 * γ * lam1 * v - v ^ 2 - γ ^ 2 < 0) :
    Filter.Tendsto
      (fun ε : ℝ ↦ slitKernelArg γ lam1 k ((-v : ℂ) - (ε : ℂ) * Complex.I) -
        slitKernelArg γ lam1 k ((-v : ℂ) + (ε : ℂ) * Complex.I))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds 0) := by
  have hprod : 0 < (-v - slitRootPlus γ lam1) * (-v - slitRootMinus γ lam1) := by
    rw [slitRoot_factorization_real γ lam1 hlam1 (-v)]; linarith
  have hle := (slitRootMinus_le_slitRootPlus hγ hlam1).1
  have hv_mem : (-v : ℂ) ∈ slitCutCompl γ lam1 := by
    rw [slitCutCompl_def]
    by_cases h1 : -v < slitRootMinus γ lam1
    · exact Or.inr (Or.inl (by simpa using h1))
    · have h2 : slitRootPlus γ lam1 < -v := by
        rcases mul_pos_iff.mp hprod with ⟨hp, _⟩ | ⟨_, hm⟩
        · linarith
        · exact absurd (by linarith : -v < slitRootMinus γ lam1) h1
      exact Or.inr (Or.inr (by simpa using h2))
  obtain ⟨hqp, _⟩ := slitCutCompl_ne_roots hγ hlam1 hv_mem
  have ha_ne : slitBranchRoot γ lam1 (-v : ℂ) ≠ 0 := slitBranchRoot_ne_zero_of_ne hqp
  have ha_cont : ContinuousAt (slitBranchRoot γ lam1) (-v : ℂ) :=
    (hasDerivAt_slitBranchRoot hγ hlam1 hv_mem).continuousAt
  have hcont : ContinuousAt (slitKernelArg γ lam1 k) (-v : ℂ) := by
    rw [show slitKernelArg γ lam1 k = fun w ↦
      w * Complex.exp (-((|k| : ℝ) : ℂ) * slitBranchRoot γ lam1 w) /
        slitBranchRoot γ lam1 w from funext fun w ↦ slitKernelArg_def γ lam1 k w]
    fun_prop (disch := exact ha_ne)
  have hm : Filter.Tendsto (fun ε : ℝ ↦ (-v : ℂ) - (ε : ℂ) * Complex.I)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-v : ℂ)) := by
    have hc : Continuous (fun ε : ℝ ↦ (-v : ℂ) - (ε : ℂ) * Complex.I) := by fun_prop
    simpa using ((hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds)
  have hp : Filter.Tendsto (fun ε : ℝ ↦ (-v : ℂ) + (ε : ℂ) * Complex.I)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-v : ℂ)) := by
    have hc : Continuous (fun ε : ℝ ↦ (-v : ℂ) + (ε : ℂ) * Complex.I) := by fun_prop
    simpa using ((hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds)
  simpa only [Function.comp_def, sub_self] using
    (hcont.tendsto.comp hm).sub (hcont.tendsto.comp hp)

private lemma quad_neg_iff_mem_Ioo {γ lam1 v : ℝ} (hγ : 0 < γ) (hlam1 : 1 ≤ lam1) :
    0 < 2 * γ * lam1 * v - v ^ 2 - γ ^ 2 ↔
      v ∈ Set.Ioo (-slitRootPlus γ lam1) (-slitRootMinus γ lam1) := by
  have hfac : 2 * γ * lam1 * v - v ^ 2 - γ ^ 2 =
      -((v - (-slitRootPlus γ lam1)) * (v - (-slitRootMinus γ lam1))) := by
    have h := slitRoot_factorization_real γ lam1 hlam1 (-v)
    nlinarith
  have hle : -slitRootPlus γ lam1 ≤ -slitRootMinus γ lam1 := by
    linarith [(slitRootMinus_le_slitRootPlus hγ hlam1).1]
  rw [hfac, Set.mem_Ioo]
  constructor
  · intro hv
    have hneg : (v - -slitRootPlus γ lam1) * (v - -slitRootMinus γ lam1) < 0 := by linarith
    rcases mul_neg_iff.mp hneg with ⟨hp, hn⟩ | ⟨hn, hp⟩
    · exact ⟨by linarith, by linarith⟩
    · exfalso; linarith
  · rintro ⟨h1, h2⟩
    have : (v - -slitRootPlus γ lam1) * (v - -slitRootMinus γ lam1) < 0 :=
      mul_neg_of_pos_of_neg (by linarith) (by linarith)
    linarith

/-- Distributional branch-cut jump of `phiKernel` (Section 2.2, Eqs. `\ref{slitphiA}`–
`\ref{slitphiB}`, repairing the omitted $-i$ factor on line 280): for $\gamma > 0$, $\lambda_1 > 1$,
$k \in \mathbb{R}$, and $\chi \in C_c^2((0, \infty), \mathbb{C})$, integrating by parts twice in $v$
and passing $\varepsilon \to 0^+$ yields
$-i \pi \gamma \int_{v_-}^{v_+} \frac{v \cos(k s)}{s}(\chi''(v) - k^2 \chi(v))\,dv$,
where $v_\pm = \gamma(\lambda_1 \mp \sqrt{\lambda_1^2 - 1})$ and
$s = \sqrt{2\gamma\lambda_1 v - v^2 - \gamma^2}$. -/
theorem tendsto_integral_phiKernel_slit_jump (γ lam1 : ℝ) (hγ : 0 < γ) (hlam1 : 1 < lam1)
    (k : ℝ) {χ : ℝ → ℂ} (hχ_cont : ContDiff ℝ 2 χ) (hχ_supp : HasCompactSupport χ)
    (hχ_pos : tsupport χ ⊆ Set.Ioi 0) :
    Filter.Tendsto
      (fun ε : ℝ ↦ ∫ v in Set.Ioi (0 : ℝ),
        (phiKernel γ lam1 k ((-v : ℂ) - (ε : ℂ) * Complex.I) -
          phiKernel γ lam1 k ((-v : ℂ) + (ε : ℂ) * Complex.I)) * χ v)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (-Complex.I * ((Real.pi * γ : ℝ) : ℂ) *
        ∫ v in (-slitRootPlus γ lam1)..(-slitRootMinus γ lam1),
          ((v * Real.cos (k * slitCutSqrt γ lam1 v) / slitCutSqrt γ lam1 v : ℝ) : ℂ) *
            (deriv (deriv χ) v - ((k ^ 2 : ℝ) : ℂ) * χ v))) := by
  by_cases hne : (tsupport χ).Nonempty
  · obtain ⟨A, B, hA_pos, hAB, hχ_sub⟩ :=
      exists_Ioo_subset_Ioi_of_compact_support hχ_supp hχ_pos hne
    have hχ'_cont : ContDiff ℝ 1 (deriv χ) :=
      ((contDiff_succ_iff_deriv (n := (1 : ℕ))).mp hχ_cont).2.2
    have hχ''_cont : Continuous (deriv (deriv χ)) := hχ'_cont.continuous_deriv (by norm_num)
    have hχ_ev0 : ∀ x ∉ Set.Ioo A B, χ =ᶠ[nhds x] 0 := fun x hx ↦ by
      have hx_not : x ∉ tsupport χ := fun h ↦ hx (hχ_sub h)
      exact Filter.eventually_of_mem
        ((isClosed_closure : IsClosed (tsupport χ)).isOpen_compl.mem_nhds hx_not)
        fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
    have hχA : χ A = 0 := (hχ_ev0 A (by simp)).eq_of_nhds
    have hχB : χ B = 0 := (hχ_ev0 B (by simp)).eq_of_nhds
    have hdχA : deriv χ A = 0 := by rw [(hχ_ev0 A (by simp)).deriv_eq]; simp
    have hdχB : deriv χ B = 0 := by rw [(hχ_ev0 B (by simp)).deriv_eq]; simp
    let g : ℝ → ℂ := fun v ↦ deriv (deriv χ) v - ((k ^ 2 : ℝ) : ℂ) * χ v
    have hg_cont : Continuous g := hχ''_cont.sub (continuous_const.mul hχ_cont.continuous)
    have hg_zero : ∀ v ∉ Set.Ioo A B, g v = 0 := fun v hv ↦ by
      have hev : χ =ᶠ[nhds v] 0 := hχ_ev0 v hv
      have h1 : deriv χ =ᶠ[nhds v] 0 := by
        filter_upwards [hev.eventually_nhds] with y hy
        have hy' : χ =ᶠ[nhds y] 0 := hy
        rw [hy'.deriv_eq]; simp
      dsimp [g]; rw [hev.eq_of_nhds, h1.deriv_eq]; simp
    let Jarg : ℝ → ℝ → ℂ := fun ε v ↦
      slitKernelArg γ lam1 k ((-v : ℂ) - (ε : ℂ) * Complex.I) -
        slitKernelArg γ lam1 k ((-v : ℂ) + (ε : ℂ) * Complex.I)
    have hrewrite : ∀ ε : ℝ, 0 < ε →
        (∫ v in Set.Ioi (0 : ℝ),
          (phiKernel γ lam1 k ((-v : ℂ) - (ε : ℂ) * Complex.I) -
            phiKernel γ lam1 k ((-v : ℂ) + (ε : ℂ) * Complex.I)) * χ v) =
        ((Real.pi * γ / 2 : ℝ) : ℂ) * ∫ v in Set.Ioc A B, Jarg ε v * g v := by
      intro ε hε
      have hset_eq : (∫ v in Set.Ioi (0 : ℝ),
          (phiKernel γ lam1 k ((-v : ℂ) - (ε : ℂ) * Complex.I) -
            phiKernel γ lam1 k ((-v : ℂ) + (ε : ℂ) * Complex.I)) * χ v) =
          ∫ v in A..B,
            (phiKernel γ lam1 k ((-v : ℂ) - (ε : ℂ) * Complex.I) -
              phiKernel γ lam1 k ((-v : ℂ) + (ε : ℂ) * Complex.I)) * χ v := by
        have h1 : (∫ v in Set.Ioi (0 : ℝ),
            (phiKernel γ lam1 k ((-v : ℂ) - (ε : ℂ) * Complex.I) -
              phiKernel γ lam1 k ((-v : ℂ) + (ε : ℂ) * Complex.I)) * χ v) =
            ∫ v : ℝ,
              (phiKernel γ lam1 k ((-v : ℂ) - (ε : ℂ) * Complex.I) -
                phiKernel γ lam1 k ((-v : ℂ) + (ε : ℂ) * Complex.I)) * χ v :=
          MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv ↦ by
            simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hv (hχ_pos hm)]
        have h2 : (∫ v in A..B,
            (phiKernel γ lam1 k ((-v : ℂ) - (ε : ℂ) * Complex.I) -
              phiKernel γ lam1 k ((-v : ℂ) + (ε : ℂ) * Complex.I)) * χ v) =
            ∫ v : ℝ,
              (phiKernel γ lam1 k ((-v : ℂ) - (ε : ℂ) * Complex.I) -
                phiKernel γ lam1 k ((-v : ℂ) + (ε : ℂ) * Complex.I)) * χ v := by
          rw [intervalIntegral.integral_of_le hAB.le]
          exact MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv ↦ by
            have hv0 : v ∉ Set.Ioo A B := fun h ↦ hv ⟨h.1, h.2.le⟩
            simp [(hχ_ev0 v hv0).eq_of_nhds]
        exact h1.trans h2.symm
      rw [hset_eq]
      let Jd1 : ℝ → ℂ := fun v ↦
        -slitKernelArgD1 γ lam1 k ((-v : ℂ) - (ε : ℂ) * Complex.I) -
          (-slitKernelArgD1 γ lam1 k ((-v : ℂ) + (ε : ℂ) * Complex.I))
      have hJd1_d : ∀ v : ℝ, HasDerivAt (Jarg ε) (Jd1 v) v := fun v ↦ by
        have hm := hasDerivAt_slitKernelArg_neg_I hγ hlam1.le k hε.ne' (-1) (Or.inl rfl) v
        have hp := hasDerivAt_slitKernelArg_neg_I hγ hlam1.le k hε.ne' 1 (Or.inr rfl) v
        have hm' : HasDerivAt (fun w : ℝ ↦ slitKernelArg γ lam1 k ((-w : ℂ) - (ε : ℂ) * Complex.I))
            (-slitKernelArgD1 γ lam1 k ((-v : ℂ) - (ε : ℂ) * Complex.I)) v :=
          (hm.congr_of_eventuallyEq (.of_forall fun w ↦ by
            congr 1; push_cast; ring)).congr_deriv (by congr 2; push_cast; ring)
        have hp' : HasDerivAt (fun w : ℝ ↦ slitKernelArg γ lam1 k ((-w : ℂ) + (ε : ℂ) * Complex.I))
            (-slitKernelArgD1 γ lam1 k ((-v : ℂ) + (ε : ℂ) * Complex.I)) v :=
          (hp.congr_of_eventuallyEq (.of_forall fun w ↦ by
            congr 1; push_cast; ring)).congr_deriv (by congr 2; push_cast; ring)
        exact hm'.sub hp'
      have hJd2_d : ∀ v : ℝ, HasDerivAt Jd1
          ((slitKernelDiff γ lam1 k ((-v : ℂ) - (ε : ℂ) * Complex.I) -
              slitKernelDiff γ lam1 k ((-v : ℂ) + (ε : ℂ) * Complex.I)) +
            ((k ^ 2 : ℝ) : ℂ) * Jarg ε v) v := fun v ↦ by
        have hm := hasDerivAt_slitKernelArgD1_neg_I hγ hlam1.le k hε.ne' (-1) (Or.inl rfl) v
        have hp := hasDerivAt_slitKernelArgD1_neg_I hγ hlam1.le k hε.ne' 1 (Or.inr rfl) v
        have hm' : HasDerivAt
            (fun w : ℝ ↦ -slitKernelArgD1 γ lam1 k ((-w : ℂ) - (ε : ℂ) * Complex.I))
            (slitKernelDiff γ lam1 k ((-v : ℂ) - (ε : ℂ) * Complex.I) +
              ((k ^ 2 : ℝ) : ℂ) * slitKernelArg γ lam1 k ((-v : ℂ) - (ε : ℂ) * Complex.I)) v :=
          (hm.congr_of_eventuallyEq (.of_forall fun w ↦ by
            congr 2; push_cast; ring)).congr_deriv (by congr 2 <;> (congr 1; push_cast; ring))
        have hp' : HasDerivAt
            (fun w : ℝ ↦ -slitKernelArgD1 γ lam1 k ((-w : ℂ) + (ε : ℂ) * Complex.I))
            (slitKernelDiff γ lam1 k ((-v : ℂ) + (ε : ℂ) * Complex.I) +
              ((k ^ 2 : ℝ) : ℂ) * slitKernelArg γ lam1 k ((-v : ℂ) + (ε : ℂ) * Complex.I)) v :=
          (hp.congr_of_eventuallyEq (.of_forall fun w ↦ by
            congr 2; push_cast; ring)).congr_deriv (by congr 2 <;> (congr 1; push_cast; ring))
        refine (hm'.sub hp').congr_deriv ?_
        dsimp [Jarg]; ring
      have hphi_eq : ∀ v : ℝ,
          phiKernel γ lam1 k ((-v : ℂ) - (ε : ℂ) * Complex.I) -
            phiKernel γ lam1 k ((-v : ℂ) + (ε : ℂ) * Complex.I) =
          ((Real.pi * γ / 2 : ℝ) : ℂ) *
            ((slitKernelDiff γ lam1 k ((-v : ℂ) - (ε : ℂ) * Complex.I) -
                slitKernelDiff γ lam1 k ((-v : ℂ) + (ε : ℂ) * Complex.I))) := by
        intro v
        have hm_mem : ((-v : ℂ) - (ε : ℂ) * Complex.I) ∈ slitCutCompl γ lam1 := by
          rw [slitCutCompl_def]; left; simp [hε.ne']
        have hp_mem : ((-v : ℂ) + (ε : ℂ) * Complex.I) ∈ slitCutCompl γ lam1 := by
          rw [slitCutCompl_def]; left; simp [hε.ne']
        rw [phiKernel_eq_slitKernelDiff hγ hlam1.le k hm_mem,
          phiKernel_eq_slitKernelDiff hγ hlam1.le k hp_mem, mul_sub]
      have hcont_Jarg : Continuous (Jarg ε) := continuous_iff_continuousAt.mpr fun v ↦
        (hJd1_d v).continuousAt
      have hcont_Jd1 : Continuous Jd1 := continuous_iff_continuousAt.mpr fun v ↦
        (hJd2_d v).continuousAt
      have hcont_Jd2 : Continuous (fun v : ℝ ↦
          (slitKernelDiff γ lam1 k ((-v : ℂ) - (ε : ℂ) * Complex.I) -
            slitKernelDiff γ lam1 k ((-v : ℂ) + (ε : ℂ) * Complex.I)) +
          ((k ^ 2 : ℝ) : ℂ) * Jarg ε v) :=
        continuous_iff_continuousAt.mpr fun v : ℝ ↦ by
          have ha_ne_m : slitBranchRoot γ lam1 ((-v : ℂ) - (ε : ℂ) * Complex.I) ≠ 0 := by
            apply slitBranchRoot_ne_zero_of_ne
            intro h; have := congrArg Complex.im h; simp [hε.ne'] at this
          have ha_ne_p : slitBranchRoot γ lam1 ((-v : ℂ) + (ε : ℂ) * Complex.I) ≠ 0 := by
            apply slitBranchRoot_ne_zero_of_ne
            intro h; have := congrArg Complex.im h; simp [hε.ne'] at this
          have hmem_m : ((-v : ℂ) - (ε : ℂ) * Complex.I) ∈ slitCutCompl γ lam1 := by
            rw [slitCutCompl_def]; left; simp [hε.ne']
          have hmem_p : ((-v : ℂ) + (ε : ℂ) * Complex.I) ∈ slitCutCompl γ lam1 := by
            rw [slitCutCompl_def]; left; simp [hε.ne']
          have hcm : ContinuousAt
              (fun w : ℝ ↦ slitBranchRoot γ lam1 ((-w : ℂ) - (ε : ℂ) * Complex.I)) v :=
            (hasDerivAt_slitBranchRoot hγ hlam1.le hmem_m).continuousAt.comp
              (by fun_prop : Continuous (fun w : ℝ ↦ (-w : ℂ) - (ε : ℂ) * Complex.I)).continuousAt
                (x := v)
          have hcp : ContinuousAt
              (fun w : ℝ ↦ slitBranchRoot γ lam1 ((-w : ℂ) + (ε : ℂ) * Complex.I)) v :=
            (hasDerivAt_slitBranchRoot hγ hlam1.le hmem_p).continuousAt.comp
              (by fun_prop : Continuous (fun w : ℝ ↦ (-w : ℂ) + (ε : ℂ) * Complex.I)).continuousAt
                (x := v)
          have hdm : ContinuousAt
              (fun w : ℝ ↦ slitKernelDiff γ lam1 k ((-w : ℂ) - (ε : ℂ) * Complex.I)) v := by
            simp_rw [slitKernelDiff_def]
            fun_prop (disch := exact pow_ne_zero _ ha_ne_m)
          have hdp : ContinuousAt
              (fun w : ℝ ↦ slitKernelDiff γ lam1 k ((-w : ℂ) + (ε : ℂ) * Complex.I)) v := by
            simp_rw [slitKernelDiff_def]
            fun_prop (disch := exact pow_ne_zero _ ha_ne_p)
          exact (hdm.sub hdp).add (continuousAt_const.mul hcont_Jarg.continuousAt)
      have hibp1 : (∫ v in A..B,
          ((slitKernelDiff γ lam1 k ((-v : ℂ) - (ε : ℂ) * Complex.I) -
              slitKernelDiff γ lam1 k ((-v : ℂ) + (ε : ℂ) * Complex.I)) +
            ((k ^ 2 : ℝ) : ℂ) * Jarg ε v) * χ v) =
          -(∫ v in A..B, Jd1 v * deriv χ v) := by
        have hpart := intervalIntegral.integral_mul_deriv_eq_deriv_mul
          (fun v _ ↦ hJd2_d v)
          (fun v _ ↦ (hχ_cont.differentiable (by norm_num) v).hasDerivAt)
          (hcont_Jd2.intervalIntegrable A B)
          ((hχ_cont.continuous_deriv (by norm_num)).intervalIntegrable A B)
        rw [hpart, hχA, hχB, mul_zero, mul_zero, sub_self, zero_sub, neg_neg]
      have hibp2 : (∫ v in A..B, Jd1 v * deriv χ v) =
          -(∫ v in A..B, Jarg ε v * deriv (deriv χ) v) := by
        have hpart := intervalIntegral.integral_mul_deriv_eq_deriv_mul
          (fun v _ ↦ hJd1_d v)
          (fun v _ ↦ (hχ'_cont.differentiable one_ne_zero v).hasDerivAt)
          (hcont_Jd1.intervalIntegrable A B)
          (hχ''_cont.intervalIntegrable A B)
        rw [hpart, hdχA, hdχB, mul_zero, mul_zero, sub_self, zero_sub, neg_neg]
      have hsplit : (∫ v in A..B,
          (slitKernelDiff γ lam1 k ((-v : ℂ) - (ε : ℂ) * Complex.I) -
            slitKernelDiff γ lam1 k ((-v : ℂ) + (ε : ℂ) * Complex.I)) * χ v) =
          (∫ v in A..B,
            ((slitKernelDiff γ lam1 k ((-v : ℂ) - (ε : ℂ) * Complex.I) -
                slitKernelDiff γ lam1 k ((-v : ℂ) + (ε : ℂ) * Complex.I)) +
              ((k ^ 2 : ℝ) : ℂ) * Jarg ε v) * χ v) -
          ∫ v in A..B, Jarg ε v * (((k ^ 2 : ℝ) : ℂ) * χ v) := by
        have hi1 : IntervalIntegrable (fun v : ℝ ↦
            ((slitKernelDiff γ lam1 k ((-v : ℂ) - (ε : ℂ) * Complex.I) -
                slitKernelDiff γ lam1 k ((-v : ℂ) + (ε : ℂ) * Complex.I)) +
              ((k ^ 2 : ℝ) : ℂ) * Jarg ε v) * χ v) MeasureTheory.volume A B :=
          (hcont_Jd2.mul hχ_cont.continuous).intervalIntegrable A B
        have hi2 : IntervalIntegrable
            (fun v : ℝ ↦ Jarg ε v * (((k ^ 2 : ℝ) : ℂ) * χ v)) MeasureTheory.volume A B :=
          (by fun_prop : Continuous fun v : ℝ ↦
            Jarg ε v * (((k ^ 2 : ℝ) : ℂ) * χ v)).intervalIntegrable A B
        rw [← intervalIntegral.integral_sub hi1 hi2]
        refine intervalIntegral.integral_congr fun v _ ↦ by ring
      have hstep : (∫ v in A..B,
          (slitKernelDiff γ lam1 k ((-v : ℂ) - (ε : ℂ) * Complex.I) -
            slitKernelDiff γ lam1 k ((-v : ℂ) + (ε : ℂ) * Complex.I)) * χ v) =
          ∫ v in A..B, Jarg ε v * g v := by
        have hi1 : IntervalIntegrable (fun v : ℝ ↦ Jarg ε v * deriv (deriv χ) v)
            MeasureTheory.volume A B :=
          (hcont_Jarg.mul hχ''_cont).intervalIntegrable A B
        have hi2 : IntervalIntegrable (fun v : ℝ ↦ Jarg ε v * (((k ^ 2 : ℝ) : ℂ) * χ v))
            MeasureTheory.volume A B :=
          (by fun_prop : Continuous fun v : ℝ ↦
            Jarg ε v * (((k ^ 2 : ℝ) : ℂ) * χ v)).intervalIntegrable A B
        rw [hsplit, hibp1, hibp2, neg_neg, ← intervalIntegral.integral_sub hi1 hi2]
        refine intervalIntegral.integral_congr fun v _ ↦ ?_
        dsimp [g]; ring
      have hcongr_phi : (∫ v in A..B,
          (phiKernel γ lam1 k ((-v : ℂ) - (ε : ℂ) * Complex.I) -
            phiKernel γ lam1 k ((-v : ℂ) + (ε : ℂ) * Complex.I)) * χ v) =
          ((Real.pi * γ / 2 : ℝ) : ℂ) * ∫ v in A..B, Jarg ε v * g v := by
        rw [← hstep, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun v _ ↦ ?_
        rw [hphi_eq v, mul_assoc]
      rw [hcongr_phi, intervalIntegral.integral_of_le hAB.le]
    let v_m : ℝ := -slitRootPlus γ lam1
    let v_p : ℝ := -slitRootMinus γ lam1
    have hlt_v : v_m < v_p := by
      dsimp [v_m, v_p]; linarith [(slitRootMinus_lt_slitRootPlus hγ hlam1).1]
    set d : ℝ := v_p - v_m
    have hd_pos : 0 < d := sub_pos.mpr hlt_v
    obtain ⟨Mg0, hMg0⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont.continuousOn
    set Mg : ℝ := max Mg0 0
    have hMg_bd : ∀ v ∈ Set.Ioc A B, ‖g v‖ ≤ Mg := fun v hv ↦
      (hMg0 v (Set.Ioc_subset_Icc_self hv)).trans (le_max_left _ _)
    set Rw : ℝ := max |A| |B| + 1
    set Ma : ℝ := Real.sqrt ((Rw + |slitRootPlus γ lam1|) * (Rw + |slitRootMinus γ lam1|))
    have hMa_nonneg : 0 ≤ Ma := Real.sqrt_nonneg _
    set Cker : ℝ := 2 * Rw * Real.exp (|k| * Ma) * (Real.sqrt (d / 2))⁻¹
    have hCker_nn : 0 ≤ Cker := by positivity
    let bound : ℝ → ℝ := fun v ↦
      (Cker * Mg) * (|v - v_m| ^ (-1 / 2 : ℝ) + |v - v_p| ^ (-1 / 2 : ℝ))
    have hbound_int : MeasureTheory.IntegrableOn bound (Set.Ioc A B) := by
      have h1 := (intervalIntegrable_abs_sub_rpow (by norm_num : (-1 : ℝ) < -1 / 2) v_m A B).1
      have h2 := (intervalIntegrable_abs_sub_rpow (by norm_num : (-1 : ℝ) < -1 / 2) v_p A B).1
      exact (h1.add h2).const_mul (Cker * Mg)
    have hae_ne : ∀ᵐ v ∂(MeasureTheory.volume.restrict (Set.Ioc A B)),
        v ≠ v_m ∧ v ≠ v_p := by
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
      have hsing : ∀ c : ℝ, ∀ᵐ v : ℝ, v ≠ c := fun c ↦ by
        rw [MeasureTheory.ae_iff]
        have : {v : ℝ | ¬v ≠ c} = ({c} : Set ℝ) := by ext v; simp
        rw [this, MeasureTheory.measure_singleton]
      exact ((hsing v_m).and (hsing v_p)).mono fun v hv _ ↦ hv
    have harg_bd : ∀ {v ε : ℝ}, v ∈ Set.Ioc A B → ε ∈ Set.Ioo (0 : ℝ) 1 → v ≠ v_m → v ≠ v_p →
        ∀ sgn : ℝ, sgn = -1 ∨ sgn = 1 →
          ‖slitKernelArg γ lam1 k ((-v : ℂ) + ((sgn * ε : ℝ) : ℂ) * Complex.I)‖ ≤
            (Cker / 2) * (|v - v_m| ^ (-1 / 2 : ℝ) + |v - v_p| ^ (-1 / 2 : ℝ)) := by
      intro v ε hv hε hvm hvp sgn hsgn
      set w : ℂ := (-v : ℂ) + ((sgn * ε : ℝ) : ℂ) * Complex.I
      have hε_ne : ε ≠ 0 := hε.1.ne'
      have him : w.im ≠ 0 := by
        dsimp [w]; simp only [Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero]
        rcases hsgn with rfl | rfl <;> simp [hε_ne]
      have hw_ne_p : w ≠ (slitRootPlus γ lam1 : ℂ) := by
        intro h; have := congrArg Complex.im h
        simp only [Complex.ofReal_im] at this; exact him this
      have hw_ne_m : w ≠ (slitRootMinus γ lam1 : ℂ) := by
        intro h; have := congrArg Complex.im h
        simp only [Complex.ofReal_im] at this; exact him this
      have hv_abs : |v| ≤ max |A| |B| := by
        rw [abs_le]
        have hv1 : -max |A| |B| ≤ A := neg_le.mpr (le_trans (neg_le_abs A) (le_max_left _ _))
        have hv2 : B ≤ max |A| |B| := le_trans (le_abs_self B) (le_max_right _ _)
        exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
      have hw_norm : ‖w‖ ≤ Rw := by
        have hw1 : ‖(-v : ℂ)‖ = |v| := by simp
        have hw2 : ‖((sgn * ε : ℝ) : ℂ) * Complex.I‖ ≤ 1 := by
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul]
          have hs1 : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> simp
          rw [hs1, one_mul, abs_of_pos hε.1]
          exact hε.2.le
        calc ‖w‖ ≤ ‖(-v : ℂ)‖ + ‖((sgn * ε : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
          _ ≤ |v| + 1 := add_le_add hw1.le hw2
          _ ≤ Rw := by dsimp [Rw]; linarith
      have ha_sq : ‖slitBranchRoot γ lam1 w‖ ^ 2 =
          ‖w - (slitRootPlus γ lam1 : ℂ)‖ * ‖w - (slitRootMinus γ lam1 : ℂ)‖ :=
        slitBranchRoot_norm_sq hlam1.le hw_ne_p hw_ne_m
      have ha_ub : ‖slitBranchRoot γ lam1 w‖ ≤ Ma := by
        have hwp : ‖w - (slitRootPlus γ lam1 : ℂ)‖ ≤ Rw + |slitRootPlus γ lam1| :=
          (norm_sub_le w _).trans (add_le_add hw_norm (by simp))
        have hwm : ‖w - (slitRootMinus γ lam1 : ℂ)‖ ≤ Rw + |slitRootMinus γ lam1| :=
          (norm_sub_le w _).trans (add_le_add hw_norm (by simp))
        rw [← Real.sqrt_sq (norm_nonneg (slitBranchRoot γ lam1 w)), ha_sq]
        exact Real.sqrt_le_sqrt (mul_le_mul hwp hwm (norm_nonneg _) (by positivity))
      have hexp_ub : ‖Complex.exp (-((|k| : ℝ) : ℂ) * slitBranchRoot γ lam1 w)‖ ≤
          Real.exp (|k| * Ma) := by
        rw [Complex.norm_exp]
        apply Real.exp_le_exp.mpr
        have hre : (-((|k| : ℝ) : ℂ) * slitBranchRoot γ lam1 w).re =
            -|k| * (slitBranchRoot γ lam1 w).re := by simp
        rw [hre]
        have habs : |(slitBranchRoot γ lam1 w).re| ≤ Ma :=
          (Complex.abs_re_le_norm _).trans ha_ub
        have : -((slitBranchRoot γ lam1 w).re) ≤ Ma := (neg_le_abs _).trans habs
        nlinarith [abs_nonneg k]
      have hre_p : |v - v_m| ≤ ‖w - (slitRootPlus γ lam1 : ℂ)‖ := by
        have h1 : (w - (slitRootPlus γ lam1 : ℂ)).re = -(v - v_m) := by
          dsimp [w, v_m]; simp; ring
        have h2 := Complex.abs_re_le_norm (w - (slitRootPlus γ lam1 : ℂ))
        rw [h1, abs_neg] at h2; exact h2
      have hre_m : |v - v_p| ≤ ‖w - (slitRootMinus γ lam1 : ℂ)‖ := by
        have h1 : (w - (slitRootMinus γ lam1 : ℂ)).re = -(v - v_p) := by
          dsimp [w, v_p]; simp; ring
        have h2 := Complex.abs_re_le_norm (w - (slitRootMinus γ lam1 : ℂ))
        rw [h1, abs_neg] at h2; exact h2
      have ha_lb_sq : |v - v_m| * |v - v_p| ≤ ‖slitBranchRoot γ lam1 w‖ ^ 2 := by
        rw [ha_sq]
        exact mul_le_mul hre_p hre_m (abs_nonneg _) (norm_nonneg _)
      have ha_lb : Real.sqrt (|v - v_m| * |v - v_p|) ≤ ‖slitBranchRoot γ lam1 w‖ := by
        rw [← Real.sqrt_sq (norm_nonneg (slitBranchRoot γ lam1 w))]
        exact Real.sqrt_le_sqrt ha_lb_sq
      have ha_inv : ‖slitBranchRoot γ lam1 w‖⁻¹ ≤
          (Real.sqrt (d / 2))⁻¹ * (|v - v_m| ^ (-1 / 2 : ℝ) + |v - v_p| ^ (-1 / 2 : ℝ)) := by
        have hvm_pos : 0 < |v - v_m| := abs_pos.mpr (sub_ne_zero.mpr hvm)
        have hvp_pos : 0 < |v - v_p| := abs_pos.mpr (sub_ne_zero.mpr hvp)
        have hsq_pos : 0 < Real.sqrt (|v - v_m| * |v - v_p|) := Real.sqrt_pos.mpr (by positivity)
        have hinv1 : ‖slitBranchRoot γ lam1 w‖⁻¹ ≤ (Real.sqrt (|v - v_m| * |v - v_p|))⁻¹ :=
          inv_anti₀ hsq_pos ha_lb
        have hsplit : Real.sqrt (|v - v_m| * |v - v_p|) =
            Real.sqrt |v - v_m| * Real.sqrt |v - v_p| :=
          Real.sqrt_mul (abs_nonneg _) _
        have htri : d ≤ |v - v_m| + |v - v_p| := by
          dsimp [d]; calc v_p - v_m = (v - v_m) - (v - v_p) := by ring
            _ ≤ |v - v_m| + |v - v_p| := by
              linarith [le_abs_self (v - v_m), neg_le_abs (v - v_p)]
        have hrpow_m : (Real.sqrt |v - v_m|)⁻¹ = |v - v_m| ^ (-1 / 2 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (abs_nonneg _)]; congr 1; norm_num
        have hrpow_p : (Real.sqrt |v - v_p|)⁻¹ = |v - v_p| ^ (-1 / 2 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (abs_nonneg _)]; congr 1; norm_num
        refine hinv1.trans ?_
        rw [hsplit, mul_inv]
        rcases le_total (d / 2) |v - v_p| with hbig | hbig
        · have hsm : Real.sqrt (d / 2) ≤ Real.sqrt |v - v_p| := Real.sqrt_le_sqrt hbig
          have hinv_sm : (Real.sqrt |v - v_p|)⁻¹ ≤ (Real.sqrt (d / 2))⁻¹ :=
            inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) hsm
          calc (Real.sqrt |v - v_m|)⁻¹ * (Real.sqrt |v - v_p|)⁻¹
              ≤ (Real.sqrt |v - v_m|)⁻¹ * (Real.sqrt (d / 2))⁻¹ :=
                mul_le_mul_of_nonneg_left hinv_sm (inv_nonneg.mpr (Real.sqrt_nonneg _))
            _ = (Real.sqrt (d / 2))⁻¹ * |v - v_m| ^ (-1 / 2 : ℝ) := by rw [hrpow_m, mul_comm]
            _ ≤ (Real.sqrt (d / 2))⁻¹ *
                  (|v - v_m| ^ (-1 / 2 : ℝ) + |v - v_p| ^ (-1 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_left
                  (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _)) (by positivity)
        · have hbig2 : d / 2 ≤ |v - v_m| := by linarith
          have hsm : Real.sqrt (d / 2) ≤ Real.sqrt |v - v_m| := Real.sqrt_le_sqrt hbig2
          have hinv_sm : (Real.sqrt |v - v_m|)⁻¹ ≤ (Real.sqrt (d / 2))⁻¹ :=
            inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) hsm
          calc (Real.sqrt |v - v_m|)⁻¹ * (Real.sqrt |v - v_p|)⁻¹
              ≤ (Real.sqrt (d / 2))⁻¹ * (Real.sqrt |v - v_p|)⁻¹ :=
                mul_le_mul_of_nonneg_right hinv_sm (inv_nonneg.mpr (Real.sqrt_nonneg _))
            _ = (Real.sqrt (d / 2))⁻¹ * |v - v_p| ^ (-1 / 2 : ℝ) := by rw [hrpow_p]
            _ ≤ (Real.sqrt (d / 2))⁻¹ *
                  (|v - v_m| ^ (-1 / 2 : ℝ) + |v - v_p| ^ (-1 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_left
                  (le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) _)) (by positivity)
      rw [slitKernelArg_def, norm_div, norm_mul]
      calc ‖w‖ * ‖Complex.exp (-((|k| : ℝ) : ℂ) * slitBranchRoot γ lam1 w)‖ /
            ‖slitBranchRoot γ lam1 w‖
          = (‖w‖ * ‖Complex.exp (-((|k| : ℝ) : ℂ) * slitBranchRoot γ lam1 w)‖) *
              ‖slitBranchRoot γ lam1 w‖⁻¹ := div_eq_mul_inv _ _
        _ ≤ (Rw * Real.exp (|k| * Ma)) *
              ((Real.sqrt (d / 2))⁻¹ * (|v - v_m| ^ (-1 / 2 : ℝ) + |v - v_p| ^ (-1 / 2 : ℝ))) :=
            mul_le_mul (mul_le_mul hw_norm hexp_ub (norm_nonneg _) (by positivity)) ha_inv
              (inv_nonneg.mpr (norm_nonneg _)) (by positivity)
        _ = (Cker / 2) * (|v - v_m| ^ (-1 / 2 : ℝ) + |v - v_p| ^ (-1 / 2 : ℝ)) := by
            dsimp [Cker]; ring
    let limFun : ℝ → ℂ := fun v ↦
      (if v ∈ Set.Ioo v_m v_p then
        -2 * Complex.I * ((v * Real.cos (k * slitCutSqrt γ lam1 v) /
          slitCutSqrt γ lam1 v : ℝ) : ℂ)
      else 0) * g v
    have hlim_dc : Filter.Tendsto (fun ε : ℝ ↦ ∫ v in Set.Ioc A B, Jarg ε v * g v)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ v in Set.Ioc A B, limFun v)) := by
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound ?_ ?_
        hbound_int ?_
      · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        have hcont_J : Continuous (Jarg ε) := continuous_iff_continuousAt.mpr fun v ↦ by
          have hm := hasDerivAt_slitKernelArg_neg_I hγ hlam1.le k hε.ne' (-1) (Or.inl rfl) v
          have hp := hasDerivAt_slitKernelArg_neg_I hγ hlam1.le k hε.ne' 1 (Or.inr rfl) v
          have hm' : HasDerivAt
              (fun w : ℝ ↦ slitKernelArg γ lam1 k ((-w : ℂ) - (ε : ℂ) * Complex.I))
              (-slitKernelArgD1 γ lam1 k ((-v : ℂ) - (ε : ℂ) * Complex.I)) v :=
            (hm.congr_of_eventuallyEq (.of_forall fun w ↦ by
              congr 1; push_cast; ring)).congr_deriv (by congr 2; push_cast; ring)
          have hp' : HasDerivAt
              (fun w : ℝ ↦ slitKernelArg γ lam1 k ((-w : ℂ) + (ε : ℂ) * Complex.I))
              (-slitKernelArgD1 γ lam1 k ((-v : ℂ) + (ε : ℂ) * Complex.I)) v :=
            (hp.congr_of_eventuallyEq (.of_forall fun w ↦ by
              congr 1; push_cast; ring)).congr_deriv (by congr 2; push_cast; ring)
          exact (hm'.sub hp').continuousAt
        exact (hcont_J.mul hg_cont).aestronglyMeasurable
      · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hε
        refine (hae_ne.and (MeasureTheory.ae_restrict_mem measurableSet_Ioc)).mono
          fun v ⟨hne_v, hv⟩ ↦ ?_
        have hvm := hne_v.1
        have hvp := hne_v.2
        have hm := harg_bd hv hε hvm hvp (-1) (Or.inl rfl)
        have hp := harg_bd hv hε hvm hvp 1 (Or.inr rfl)
        have hm' : ‖slitKernelArg γ lam1 k ((-v : ℂ) - (ε : ℂ) * Complex.I)‖ ≤
            (Cker / 2) * (|v - v_m| ^ (-1 / 2 : ℝ) + |v - v_p| ^ (-1 / 2 : ℝ)) := by
          convert hm using 2; congr 1; push_cast; ring
        have hp' : ‖slitKernelArg γ lam1 k ((-v : ℂ) + (ε : ℂ) * Complex.I)‖ ≤
            (Cker / 2) * (|v - v_m| ^ (-1 / 2 : ℝ) + |v - v_p| ^ (-1 / 2 : ℝ)) := by
          convert hp using 2; congr 1; push_cast; ring
        have hJ_bd : ‖Jarg ε v‖ ≤ Cker * (|v - v_m| ^ (-1 / 2 : ℝ) + |v - v_p| ^ (-1 / 2 : ℝ)) := by
          calc ‖Jarg ε v‖ ≤ ‖slitKernelArg γ lam1 k ((-v : ℂ) - (ε : ℂ) * Complex.I)‖ +
                ‖slitKernelArg γ lam1 k ((-v : ℂ) + (ε : ℂ) * Complex.I)‖ := norm_sub_le _ _
            _ ≤ (Cker / 2) * (|v - v_m| ^ (-1 / 2 : ℝ) + |v - v_p| ^ (-1 / 2 : ℝ)) +
                (Cker / 2) * (|v - v_m| ^ (-1 / 2 : ℝ) + |v - v_p| ^ (-1 / 2 : ℝ)) :=
                  add_le_add hm' hp'
            _ = Cker * (|v - v_m| ^ (-1 / 2 : ℝ) + |v - v_p| ^ (-1 / 2 : ℝ)) := by ring
        calc ‖Jarg ε v * g v‖ = ‖Jarg ε v‖ * ‖g v‖ := norm_mul _ _
          _ ≤ (Cker * (|v - v_m| ^ (-1 / 2 : ℝ) + |v - v_p| ^ (-1 / 2 : ℝ))) * Mg :=
              mul_le_mul hJ_bd (hMg_bd v hv) (norm_nonneg _) (by positivity)
          _ = bound v := by dsimp [bound]; ring
      · refine hae_ne.mono fun v ⟨hvm, hvp⟩ ↦ ?_
        by_cases hmem : v ∈ Set.Ioo v_m v_p
        · have hv_q : 0 < 2 * γ * lam1 * v - v ^ 2 - γ ^ 2 :=
            (quad_neg_iff_mem_Ioo hγ hlam1.le).mpr hmem
          have ht := (tendsto_slitKernelArg_jump_inside hγ hlam1.le k hv_q).mul_const (g v)
          dsimp only [limFun]
          simp only [hmem, ↓reduceIte]
          simpa using ht
        · have hle_m_or_p : v < v_m ∨ v_p < v := by
            rcases lt_or_gt_of_ne hvm with h1 | h1
            · exact Or.inl h1
            · exact Or.inr (lt_of_le_of_ne (not_lt.mp fun h2 ↦ hmem ⟨h1, h2⟩) hvp.symm)
          have hv_q : 2 * γ * lam1 * v - v ^ 2 - γ ^ 2 < 0 := by
            have hfac : 2 * γ * lam1 * v - v ^ 2 - γ ^ 2 =
                -((v - v_m) * (v - v_p)) := by
              have h := slitRoot_factorization_real γ lam1 hlam1.le (-v)
              dsimp [v_m, v_p]; nlinarith
            rw [hfac]
            rcases hle_m_or_p with h1 | h1
            · have : 0 < (v - v_m) * (v - v_p) :=
                mul_pos_of_neg_of_neg (by linarith) (by linarith)
              linarith
            · have : 0 < (v - v_m) * (v - v_p) := mul_pos (by linarith) (by linarith)
              linarith
          have ht := (tendsto_slitKernelArg_jump_outside hγ hlam1.le k hv_q).mul_const (g v)
          dsimp only [limFun]
          simp only [hmem, ↓reduceIte]
          simpa using ht
    have hlim_eq : ((Real.pi * γ / 2 : ℝ) : ℂ) * ∫ v in Set.Ioc A B, limFun v =
        -Complex.I * ((Real.pi * γ : ℝ) : ℂ) *
          ∫ v in (-slitRootPlus γ lam1)..(-slitRootMinus γ lam1),
            ((v * Real.cos (k * slitCutSqrt γ lam1 v) / slitCutSqrt γ lam1 v : ℝ) : ℂ) * g v := by
      have hfull1 : (∫ v in Set.Ioc A B, limFun v) = ∫ v : ℝ, limFun v :=
        MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv ↦ by
          have hv0 : v ∉ Set.Ioo A B := fun h ↦ hv ⟨h.1, h.2.le⟩
          simp [limFun, hg_zero v hv0]
      have hfull2 : (∫ v : ℝ, limFun v) =
          ∫ v in Set.Ioo v_m v_p,
            (-2 * Complex.I * ((v * Real.cos (k * slitCutSqrt γ lam1 v) /
              slitCutSqrt γ lam1 v : ℝ) : ℂ)) * g v := by
        rw [← MeasureTheory.integral_indicator measurableSet_Ioo]
        refine MeasureTheory.integral_congr_ae (.of_forall fun v ↦ ?_)
        dsimp [limFun]; by_cases h : v ∈ Set.Ioo v_m v_p <;> simp [h]
      have hioo_ioc : (∫ v in Set.Ioo v_m v_p,
          (-2 * Complex.I * ((v * Real.cos (k * slitCutSqrt γ lam1 v) /
            slitCutSqrt γ lam1 v : ℝ) : ℂ)) * g v) =
          ∫ v in Set.Ioc v_m v_p,
            (-2 * Complex.I * ((v * Real.cos (k * slitCutSqrt γ lam1 v) /
              slitCutSqrt γ lam1 v : ℝ) : ℂ)) * g v :=
        MeasureTheory.integral_Ioc_eq_integral_Ioo.symm
      rw [hfull1, hfull2, hioo_ioc, ← intervalIntegral.integral_of_le hlt_v.le]
      have hfactor : (∫ v in v_m..v_p,
          (-2 * Complex.I * ((v * Real.cos (k * slitCutSqrt γ lam1 v) /
            slitCutSqrt γ lam1 v : ℝ) : ℂ)) * g v) =
          (-2 * Complex.I) * ∫ v in v_m..v_p,
            ((v * Real.cos (k * slitCutSqrt γ lam1 v) / slitCutSqrt γ lam1 v : ℝ) : ℂ) * g v := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun v _ ↦ by ring
      rw [hfactor, ← mul_assoc]
      congr 1; push_cast; ring
    have ht_scaled := (hlim_dc.const_mul ((Real.pi * γ / 2 : ℝ) : ℂ)).congr' (by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact (hrewrite ε hε).symm)
    simpa only [hlim_eq] using ht_scaled
  · have hχ0 : ∀ v : ℝ, χ v = 0 := fun v ↦
      image_eq_zero_of_notMem_tsupport (by simp [Set.not_nonempty_iff_eq_empty.mp hne])
    have heq0 : (fun ε : ℝ ↦ ∫ v in Set.Ioi (0 : ℝ),
        (phiKernel γ lam1 k ((-v : ℂ) - (ε : ℂ) * Complex.I) -
          phiKernel γ lam1 k ((-v : ℂ) + (ε : ℂ) * Complex.I)) * χ v) = fun _ ↦ 0 := by
      ext ε; simp [hχ0]
    have hd2 : ∀ v : ℝ, deriv (deriv χ) v = 0 := fun v ↦ by
      have : deriv χ = fun _ ↦ 0 := funext fun w ↦ by simp [show χ = 0 from funext hχ0]
      rw [this]; simp
    have hrhs0 : ∫ v in (-slitRootPlus γ lam1)..(-slitRootMinus γ lam1),
        ((v * Real.cos (k * slitCutSqrt γ lam1 v) / slitCutSqrt γ lam1 v : ℝ) : ℂ) *
          (deriv (deriv χ) v - ((k ^ 2 : ℝ) : ℂ) * χ v) = 0 := by
      simp [hχ0, hd2]
    rw [heq0, hrhs0, mul_zero]
    exact tendsto_const_nhds

end

end Papers.arxiv_2308_05682
