module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongzhichao Wan, Jieao Zhu, Linglong Dai,
   "Can Continuous Aperture MIMO Achieve Much Better Performance than Discrete MIMO?",
   arXiv:2301.08411 (v1), https://arxiv.org/abs/2301.08411. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2301_08411/README.md.
-/

public import Papers.arxiv_2301_08411.DiscreteReceiver

import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Section 4: Comparison between Continuous and Discrete Transceivers

This module formalizes Section 4.1 (eqs. (36)–(49), **Lemma 4**, **Lemma 5**, and **Theorem 2**)
of Wan–Zhu–Dai (`arXiv:2301.08411v1`) under standard Lean axioms, building on
`Papers.arxiv_2301_08411.DiscreteReceiver`:

1. **Bivariate kernel and 2D noise-power convergence (`equ_n0_m1m2_n2`)**: `bivarKernel`,
   $O((\min(m_1, m_2))^{-2})$ convergence of $(l^2 / (m_1 m_2)) n_2$ to $n_0$, and a uniform
   positive lower bound on $(l^2 / (m_1 m_2)) n_2$ for all $m_1, m_2 \ge 1$.
2. **Lemma 4**: $O((\min(m_1, m_2))^{-2})$ convergence of $|I_0'' - I_0|$.
3. **Bivariate minor series and `2n`-variable quadrature**: `bivarDetIntegrand`,
   `txDiscretizedMinor` (`equ_Cmn_expression`), `txRxQuadMinor` as a `2n`-dimensional product
   midpoint sum, Bornemann's bivariate Nyström expansion `fredholmDet_sub_txRxNystromDet_eq_tsum`
   (using the exact signed difference $\int - V$), and the `2n`-variable Hadamard $C^2$ quadrature
   error bound (`equ_m1_unequal_m2`).
4. **Lemma 5 and Theorem 2**: $O((\min(m_1, m_2))^{-2})$ bounds on $|I_2 - I_0''|$ and
   $|I_2 - I_0|$, and convergence $I_2 \to I_0$ as $(m_1, m_2) \to (\infty, \infty)$.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_08411

open Complex Filter MeasureTheory Set
open scoped ComplexOrder ContDiff Matrix Topology

/-! ### Private Differential, Integral & Convergence Helpers -/

private lemma fderiv_apply_eq_snd_fderiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} (hg : ContDiff ℝ 2 g) (w₁ w₂ p : E) :
    fderiv ℝ (fun q ↦ fderiv ℝ g q w₁) p w₂ = fderiv ℝ (fderiv ℝ g) p w₂ w₁ := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ g) p :=
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) p
  have hcomp := (ContinuousLinearMap.apply ℝ F w₁).hasFDerivAt.comp p hdf.hasFDerivAt
  rw [show (fun q ↦ fderiv ℝ g q w₁) = ⇑(ContinuousLinearMap.apply ℝ F w₁) ∘ fderiv ℝ g from rfl,
    hcomp.fderiv]; rfl

private lemma norm_snd_fderiv_le_iteratedFDeriv_two {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} (hg : ContDiff ℝ 2 g)
    {w₁ w₂ : E} (hw₁ : ‖w₁‖ = 1) (hw₂ : ‖w₂‖ = 1) (p : E) :
    ‖fderiv ℝ (fun q ↦ fderiv ℝ g q w₁) p w₂‖ ≤ ‖iteratedFDeriv ℝ 2 g p‖ := by
  rw [fderiv_apply_eq_snd_fderiv hg w₁ w₂ p]
  have h2 := iteratedFDeriv_two_apply (𝕜 := ℝ) g p ![w₂, w₁]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h2
  rw [← h2]
  exact (ContinuousMultilinearMap.le_opNorm _ _).trans_eq
    (by simp [Fin.prod_univ_two, hw₁, hw₂])

private lemma hasDerivAt_comp_line {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} (hg : Differentiable ℝ g)
    (c v : E) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ g (c + u • v)) (fderiv ℝ g (c + t • v) v) t := by
  have hl : HasDerivAt (fun u : ℝ ↦ c + u • v) v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add c
  exact (hg (c + t • v)).hasFDerivAt.comp_hasDerivAt t hl

private lemma norm_iteratedDeriv_two_line_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} (hf : ContDiff ℝ 2 f) (c v : E) (hv : ‖v‖ = 1) (t : ℝ) :
    |iteratedDeriv 2 (fun u : ℝ ↦ f (c + u • v)) t| ≤ ‖iteratedFDeriv ℝ 2 f (c + t • v)‖ := by
  have hDf : Differentiable ℝ (fun q ↦ fderiv ℝ f q v) :=
    ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable one_ne_zero
  have hd1 (u : ℝ) := hasDerivAt_comp_line (hf.differentiable (by norm_num)) c v u
  have hd2 := hasDerivAt_comp_line hDf c v t
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (fun u : ℝ ↦ f (c + u • v)) = fun u ↦ fderiv ℝ f (c + u • v) v from
      funext fun u ↦ (hd1 u).deriv, hd2.deriv, ← Real.norm_eq_abs]
  exact norm_snd_fderiv_le_iteratedFDeriv_two hf hv hv (c + t • v)

private lemma hasDerivAt_tri_fst {F : ℝ × ℝ × ℝ → ℂ} (hF : Differentiable ℝ F) (u v w : ℝ) :
    HasDerivAt (fun z ↦ F (z, v, w)) (fderiv ℝ F (u, v, w) (1, 0, 0)) u :=
  (hF (u, v, w)).hasFDerivAt.comp_hasDerivAt u
    (show HasDerivAt (fun z : ℝ ↦ (z, v, w)) (1, 0, 0) u from
      (hasDerivAt_id u).prodMk (hasDerivAt_const u (v, w)))

private lemma hasDerivAt_tri_snd {F : ℝ × ℝ × ℝ → ℂ} (hF : Differentiable ℝ F) (u v w : ℝ) :
    HasDerivAt (fun z ↦ F (u, z, w)) (fderiv ℝ F (u, v, w) (0, 1, 0)) v :=
  (hF (u, v, w)).hasFDerivAt.comp_hasDerivAt v
    (show HasDerivAt (fun z : ℝ ↦ (u, z, w)) (0, 1, 0) v from
      (hasDerivAt_const v u).prodMk ((hasDerivAt_id v).prodMk (hasDerivAt_const v w)))

private lemma hasDerivAt_tri_thd {F : ℝ × ℝ × ℝ → ℂ} (hF : Differentiable ℝ F) (u v w : ℝ) :
    HasDerivAt (fun z ↦ F (u, v, z)) (fderiv ℝ F (u, v, w) (0, 0, 1)) w :=
  (hF (u, v, w)).hasFDerivAt.comp_hasDerivAt w
    (show HasDerivAt (fun z : ℝ ↦ (u, v, z)) (0, 0, 1) w from
      (hasDerivAt_const w u).prodMk ((hasDerivAt_const w v).prodMk (hasDerivAt_id w)))

private lemma intervalIntegral_double_norm_sq_pos {l d lam Z₀ : ℝ} (hl : 0 < l) (hd : 0 < d)
    (hlam : 0 < lam) (hZ₀ : 0 < Z₀) :
    0 < ∫ r in (0 : ℝ)..l, ∫ s in (0 : ℝ)..l, ‖greenScalar d lam Z₀ r s‖ ^ 2 := by
  simpa only [re_kernelE_diag_eq, one_mul] using
    intervalIntegral_re_kernelE_diag_pos hl hd hlam hZ₀ zero_lt_one (P := 1)

private lemma abs_log_sub_log_le_of_one_le {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    |Real.log a - Real.log b| ≤ |a - b| :=
  (Real.abs_log_sub_log_le_div_min (by positivity) (by positivity)).trans
    (div_le_self (abs_nonneg _) (le_min ha hb))

private lemma tendsto_of_abs_sub_le_min_sq {f : ℕ → ℕ → ℝ} {L C : ℝ}
    (hbd : ∀ m₁ m₂ : ℕ, 1 ≤ m₁ → 1 ≤ m₂ → |f m₁ m₂ - L| ≤ C / ((min m₁ m₂ : ℕ) : ℝ) ^ 2) :
    Tendsto (fun p : ℕ × ℕ ↦ f p.1 p.2) (atTop ×ˢ atTop) (𝓝 L) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hmin : Tendsto (fun p : ℕ × ℕ ↦ min p.1 p.2) (atTop ×ˢ atTop) atTop :=
    tendsto_atTop.2 fun N ↦
      ((eventually_ge_atTop N).prod_mk (eventually_ge_atTop N)).mono fun _ ⟨h1, h2⟩ ↦
        le_min h1 h2
  have hrate : Tendsto (fun p : ℕ × ℕ ↦ C / ((min p.1 p.2 : ℕ) : ℝ) ^ 2)
      (atTop ×ˢ atTop) (𝓝 0) :=
    (tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)).comp hmin
  exact squeeze_zero_norm'
    (((eventually_ge_atTop 1).prod_mk (eventually_ge_atTop 1)).mono fun _ ⟨h1, h2⟩ ↦ by
      simpa [Real.norm_eq_abs] using hbd _ _ h1 h2)
    hrate

/-! ### 1. Bivariate Kernel and 2D Noise-Power Convergence (`equ_n0_m1m2_n2`) -/

section BivarKernelAndNoisePower

/-- Bivariate channel integrand $g(x, y, s) = P \, G(x, s) G^*(y, s)$ satisfying
$\int_0^l g(x, y, s)\,\mathrm{d}s = K_E(x, y)$. -/
def bivarKernel (d lam Z₀ P x y s : ℝ) : ℂ :=
  (P : ℂ) * greenScalar d lam Z₀ x s * starRingEnd ℂ (greenScalar d lam Z₀ y s)

theorem bivarKernel_def (d lam Z₀ P x y s : ℝ) :
    bivarKernel d lam Z₀ P x y s =
      (P : ℂ) * greenScalar d lam Z₀ x s * starRingEnd ℂ (greenScalar d lam Z₀ y s) := by
  rw [bivarKernel]

theorem integral_bivarKernel_eq_kernelE (l d lam Z₀ P x y : ℝ) :
    ∫ s in (0 : ℝ)..l, bivarKernel d lam Z₀ P x y s = kernelE l d lam Z₀ P x y := by
  rw [kernelE_def, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun s _ ↦ by rw [bivarKernel_def, mul_assoc]

theorem contDiff_bivarKernel {d lam Z₀ P : ℝ} (hd : d ≠ 0) :
    ContDiff ℝ ⊤ (fun q : ℝ × ℝ × ℝ ↦ bivarKernel d lam Z₀ P q.1 q.2.1 q.2.2) := by
  have hG : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ greenScalar d lam Z₀ p.1 p.2) := contDiff_greenScalar hd
  have h1 : ContDiff ℝ ⊤ (fun q : ℝ × ℝ × ℝ ↦ greenScalar d lam Z₀ q.1 q.2.2) :=
    hG.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))
  have h2 : ContDiff ℝ ⊤
      (fun q : ℝ × ℝ × ℝ ↦ starRingEnd ℂ (greenScalar d lam Z₀ q.2.1 q.2.2)) :=
    (Complex.conjCLE.contDiff (n := ⊤)).comp
      (hG.comp ((contDiff_fst.comp contDiff_snd).prodMk (contDiff_snd.comp contDiff_snd)))
  simp_rw [bivarKernel_def, mul_assoc]; exact contDiff_const.mul (h1.mul h2)

private lemma contDiff_norm_sq_greenScalar {d lam Z₀ : ℝ} (hd : d ≠ 0) :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ ‖greenScalar d lam Z₀ p.1 p.2‖ ^ 2) := by
  have hG := contDiff_greenScalar (lam := lam) (Z₀ := Z₀) hd
  rw [show (fun p : ℝ × ℝ ↦ ‖greenScalar d lam Z₀ p.1 p.2‖ ^ 2) = fun p : ℝ × ℝ ↦
      (greenScalar d lam Z₀ p.1 p.2).re ^ 2 + (greenScalar d lam Z₀ p.1 p.2).im ^ 2 from
    funext fun p ↦ by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring]
  exact (((Complex.reCLM.contDiff (n := ⊤)).comp hG).pow 2).add
    (((Complex.imCLM.contDiff (n := ⊤)).comp hG).pow 2)

private lemma integral_boxMeasure_finTwo (l : ℝ) (hl : 0 ≤ l) (f : (Fin 2 → ℝ) → ℝ)
    (hf : ContinuousOn f (Set.pi Set.univ fun _ : Fin 2 ↦ Set.Icc 0 l)) :
    (∫ x : Fin 2 → ℝ, f x ∂Quadrature.boxMeasure (fun _ ↦ 0) (fun _ ↦ l)) =
      ∫ r in (0 : ℝ)..l, ∫ s in (0 : ℝ)..l, f ![r, s] := by
  rw [Quadrature.integral_boxMeasure_succ_cons hl hf]
  refine intervalIntegral.integral_congr fun r hr ↦ ?_; rw [uIcc_of_le hl] at hr
  have hf_tail : ContinuousOn (fun y : Fin 1 → ℝ ↦ f (Fin.cons r y))
      (Set.pi Set.univ fun _ : Fin 1 ↦ Set.Icc 0 l) := by
    refine hf.comp (Continuous.continuousOn ?_) fun y hy i _ ↦ ?_
    · rw [continuous_pi_iff]; exact Fin.cases continuous_const fun j ↦ continuous_apply j
    · exact Fin.cases (by simpa using hr) (fun j ↦ by simpa using hy j (Set.mem_univ j)) i
  rw [show Fin.tail (fun _ : Fin 2 ↦ (0 : ℝ)) = fun _ : Fin 1 ↦ 0 from rfl,
    show Fin.tail (fun _ : Fin 2 ↦ l) = fun _ : Fin 1 ↦ l from rfl,
    Quadrature.integral_boxMeasure_succ_cons hl hf_tail]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [Quadrature.integral_boxMeasure_zero]
  exact congrArg f (funext fun i ↦ by fin_cases i <;> rfl)

private lemma productMidpointSum_finTwo (l : ℝ) (m₂ m₁ : ℕ) (g : ℝ → ℝ → ℝ) :
    Quadrature.productMidpointSum (fun x : Fin 2 → ℝ ↦ g (x 0) (x 1))
        (fun _ ↦ 0) (fun _ ↦ l) ![m₂, m₁] =
      (l ^ 2 / ((m₁ : ℝ) * (m₂ : ℝ))) * ∑ i : Fin m₂, ∑ j : Fin m₁,
        g (antennaNode l m₂ i) (antennaNode l m₁ j) := by
  rw [Quadrature.productMidpointSum_succ_cons_real, PaperLib.Quadrature.compositeMidpointSum_def,
    sub_zero]
  have htail0 : Fin.tail (fun _ : Fin 2 ↦ (0 : ℝ)) = fun _ : Fin 1 ↦ 0 := rfl
  have htaill : Fin.tail (fun _ : Fin 2 ↦ l) = fun _ : Fin 1 ↦ l := rfl
  have htailm : Fin.tail ![m₂, m₁] = ![m₁] := by ext i; fin_cases i; rfl
  have hcons0 (r s : ℝ) : (Fin.cons r (fun _ : Fin 1 ↦ s) : Fin 2 → ℝ) 0 = r := rfl
  have hcons1 (r s : ℝ) : (Fin.cons r (fun _ : Fin 1 ↦ s) : Fin 2 → ℝ) 1 = s := rfl
  simp_rw [Matrix.cons_val_zero, htail0, htaill, htailm,
    Quadrature.productMidpointSum_one_dim_real, PaperLib.Quadrature.compositeMidpointSum_def,
    Matrix.cons_val_zero, sub_zero, zero_add, ← Fin.sum_univ_eq_sum_range,
    hcons0, hcons1, antennaNode_def, ← Finset.mul_sum]
  ring

/-- **Eq. (`equ_n0_m1m2_n2`)**: 2D composite midpoint convergence rate for discrete transceiver
noise power $n_2$, valid uniformly for all $m_1, m_2 \ge 1$. -/
theorem abs_div_txRxNoisePower_sub_le {l d lam Z₀ n₀ M_r M_s : ℝ} (hl : 0 < l) (hd : 0 < d)
    (hlam : 0 < lam) (hZ₀ : 0 < Z₀) (hn₀ : 0 ≤ n₀) {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁)
    (hm₂ : 1 ≤ m₂)
    (hM_r : ∀ r ∈ Set.Ioo 0 l, ∀ s ∈ Set.Icc 0 l,
      |iteratedDeriv 2 (fun t ↦ ‖greenScalar d lam Z₀ t s‖ ^ 2) r| ≤ M_r)
    (hM_s : ∀ r ∈ Set.Icc 0 l, ∀ s ∈ Set.Ioo 0 l,
      |iteratedDeriv 2 (fun t ↦ ‖greenScalar d lam Z₀ r t‖ ^ 2) s| ≤ M_s) :
    |(l ^ 2 / ((m₁ : ℝ) * (m₂ : ℝ))) * txRxNoisePower l d lam Z₀ n₀ m₁ m₂ - n₀| ≤
      n₀ * l ^ 4 * M_r /
          (24 * (m₂ : ℝ) ^ 2 *
            ∫ r in (0 : ℝ)..l, ∫ s in (0 : ℝ)..l, ‖greenScalar d lam Z₀ r s‖ ^ 2) +
        n₀ * l ^ 4 * M_s /
          (24 * (m₁ : ℝ) ^ 2 *
            ∫ r in (0 : ℝ)..l, ∫ s in (0 : ℝ)..l, ‖greenScalar d lam Z₀ r s‖ ^ 2) ∧
      |(l ^ 2 / ((m₁ : ℝ) * (m₂ : ℝ))) * txRxNoisePower l d lam Z₀ n₀ m₁ m₂ - n₀| ≤
        n₀ * l ^ 4 * (M_r + M_s) /
          (24 * ((min m₁ m₂ : ℕ) : ℝ) ^ 2 *
            ∫ r in (0 : ℝ)..l, ∫ s in (0 : ℝ)..l, ‖greenScalar d lam Z₀ r s‖ ^ 2) := by
  let J : ℝ := ∫ r in (0 : ℝ)..l, ∫ s in (0 : ℝ)..l, ‖greenScalar d lam Z₀ r s‖ ^ 2
  have hJ_pos : 0 < J := intervalIntegral_double_norm_sq_pos hl hd hlam hZ₀
  let φ : (Fin 2 → ℝ) → ℝ := fun x ↦ ‖greenScalar d lam Z₀ (x 0) (x 1)‖ ^ 2
  let Q : ℝ := Quadrature.productMidpointSum φ (fun _ ↦ 0) (fun _ ↦ l) ![m₂, m₁]
  have hφ_smooth : ContDiff ℝ ⊤ φ := (contDiff_norm_sq_greenScalar hd.ne').comp
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff.prodMk
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff)
  have hJ_eq : (∫ x : Fin 2 → ℝ, φ x ∂Quadrature.boxMeasure (fun _ ↦ 0) (fun _ ↦ l)) = J := by
    simpa [J, φ] using integral_boxMeasure_finTwo l hl.le φ hφ_smooth.continuous.continuousOn
  have hQ_eq : Q = (l ^ 2 / ((m₁ : ℝ) * (m₂ : ℝ))) * ∑ i : Fin m₂, ∑ j : Fin m₁,
      ‖greenScalar d lam Z₀ (antennaNode l m₂ i) (antennaNode l m₁ j)‖ ^ 2 :=
    productMidpointSum_finTwo l m₂ m₁ fun r s ↦ ‖greenScalar d lam Z₀ r s‖ ^ 2
  have hslice (i : Fin 2) (x : Fin 2 → ℝ) :
      ContDiffOn ℝ 2 (fun t ↦ φ (Function.update x i t)) (Set.Icc 0 l) := by
    have hupd : ContDiff ℝ 2 (fun t : ℝ ↦ Function.update x i t) := by
      rw [contDiff_pi]; intro j; by_cases hj : j = i
      · subst hj; simp only [Function.update_self]; exact contDiff_id
      · simp only [Function.update_of_ne hj]; exact contDiff_const
    exact ((hφ_smooth.of_le (by simp)).comp hupd).contDiffOn
  have hbd (i : Fin 2) (x : Fin 2 → ℝ) (hx : x ∈ Set.pi Set.univ fun _ : Fin 2 ↦ Set.Icc 0 l)
      (t : ℝ) (ht : t ∈ Set.Ioo 0 l) :
      |iteratedDeriv 2 (fun s ↦ φ (Function.update x i s)) t| ≤ ![M_r, M_s] i := by
    fin_cases i <;> dsimp
    · rw [show (fun s ↦ φ (Function.update x 0 s)) = fun s ↦ ‖greenScalar d lam Z₀ s (x 1)‖ ^ 2
        from funext fun s ↦ by simp [φ]]
      exact hM_r t ht (x 1) (hx 1 (Set.mem_univ 1))
    · rw [show (fun s ↦ φ (Function.update x 1 s)) = fun s ↦ ‖greenScalar d lam Z₀ (x 0) s‖ ^ 2
        from funext fun s ↦ by simp [φ]]
      exact hM_s (x 0) (hx 0 (Set.mem_univ 0)) t ht
  have hquad := Quadrature.abs_integral_sub_productMidpointSum_le (N := 2) (f := φ)
    (a := fun _ ↦ 0) (b := fun _ ↦ l) (m := ![m₂, m₁]) (M := ![M_r, M_s]) (fun _ ↦ hl.le)
    (fun i ↦ by fin_cases i <;> simp [hm₁, hm₂]) hφ_smooth.continuous.continuousOn
    (fun i x _ ↦ hslice i x) hbd
  rw [hJ_eq] at hquad
  have hquad_sum : |J - Q| ≤
      l ^ 4 * M_r / (24 * (m₂ : ℝ) ^ 2) + l ^ 4 * M_s / (24 * (m₁ : ℝ) ^ 2) := by
    refine hquad.trans_eq ?_
    have h0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    have h1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
    rw [Fin.sum_univ_two]
    simp only [h0, h1, Finset.prod_singleton, sub_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hdiff : (l ^ 2 / ((m₁ : ℝ) * (m₂ : ℝ))) * txRxNoisePower l d lam Z₀ n₀ m₁ m₂ - n₀ =
      n₀ * (Q - J) / J := by
    rw [txRxNoisePower_def]
    change (l ^ 2 / ((m₁ : ℝ) * (m₂ : ℝ))) * (n₀ * (∑ i : Fin m₂, ∑ j : Fin m₁,
      ‖greenScalar d lam Z₀ (antennaNode l m₂ i) (antennaNode l m₁ j)‖ ^ 2) / J) - n₀ =
        n₀ * (Q - J) / J
    rw [show (l ^ 2 / ((m₁ : ℝ) * (m₂ : ℝ))) * (n₀ * (∑ i : Fin m₂, ∑ j : Fin m₁,
        ‖greenScalar d lam Z₀ (antennaNode l m₂ i) (antennaNode l m₁ j)‖ ^ 2) / J) =
        n₀ * Q / J by rw [hQ_eq]; ring]
    field_simp [hJ_pos.ne']
  have hbd1 : |(l ^ 2 / ((m₁ : ℝ) * (m₂ : ℝ))) * txRxNoisePower l d lam Z₀ n₀ m₁ m₂ - n₀| ≤
      n₀ * l ^ 4 * M_r / (24 * (m₂ : ℝ) ^ 2 * J) +
        n₀ * l ^ 4 * M_s / (24 * (m₁ : ℝ) ^ 2 * J) := by
    rw [hdiff, abs_div, abs_mul, abs_of_nonneg hn₀, abs_of_pos hJ_pos, abs_sub_comm]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hquad_sum hn₀)
      hJ_pos.le).trans_eq (by ring)
  refine ⟨hbd1, hbd1.trans ?_⟩
  have hMr_nn : 0 ≤ M_r :=
    (abs_nonneg _).trans (hM_r (l / 2) ⟨half_pos hl, half_lt_self hl⟩ 0 ⟨le_rfl, hl.le⟩)
  have hMs_nn : 0 ≤ M_s :=
    (abs_nonneg _).trans (hM_s 0 ⟨le_rfl, hl.le⟩ (l / 2) ⟨half_pos hl, half_lt_self hl⟩)
  have hmin_pos : (0 : ℝ) < ((min m₁ m₂ : ℕ) : ℝ) := Nat.cast_pos.2 (lt_min hm₁ hm₂)
  have hmin_m1 : min m₁ m₂ ≤ m₁ := min_le_left m₁ m₂
  have hmin_m2 : min m₁ m₂ ≤ m₂ := min_le_right m₁ m₂
  calc n₀ * l ^ 4 * M_r / (24 * (m₂ : ℝ) ^ 2 * J) + n₀ * l ^ 4 * M_s / (24 * (m₁ : ℝ) ^ 2 * J)
      ≤ n₀ * l ^ 4 * M_r / (24 * ((min m₁ m₂ : ℕ) : ℝ) ^ 2 * J) +
          n₀ * l ^ 4 * M_s / (24 * ((min m₁ m₂ : ℕ) : ℝ) ^ 2 * J) := by gcongr
    _ = _ := by ring

private lemma exists_bound_norm_sq_greenScalar_deriv2 {l d lam Z₀ : ℝ} (hl : 0 ≤ l)
    (hd : d ≠ 0) :
    ∃ M₂ : ℝ, 0 ≤ M₂ ∧
      (∀ r ∈ Set.Ioo 0 l, ∀ s ∈ Set.Icc 0 l,
        |iteratedDeriv 2 (fun t ↦ ‖greenScalar d lam Z₀ t s‖ ^ 2) r| ≤ M₂) ∧
      (∀ r ∈ Set.Icc 0 l, ∀ s ∈ Set.Ioo 0 l,
        |iteratedDeriv 2 (fun t ↦ ‖greenScalar d lam Z₀ r t‖ ^ 2) s| ≤ M₂) := by
  let ψ : ℝ × ℝ → ℝ := fun p ↦ ‖greenScalar d lam Z₀ p.1 p.2‖ ^ 2
  have hψ : ContDiff ℝ 2 ψ := (contDiff_norm_sq_greenScalar hd).of_le (by simp)
  obtain ⟨p₀, _, hp₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ⟨(0, 0), ⟨le_rfl, hl⟩, ⟨le_rfl, hl⟩⟩ ((hψ.continuous_iteratedFDeriv le_rfl).norm.continuousOn)
  refine ⟨‖iteratedFDeriv ℝ 2 ψ p₀‖, norm_nonneg _, fun r hr s hs ↦ ?_, fun r hr s hs ↦ ?_⟩
  · rw [show (fun t ↦ ‖greenScalar d lam Z₀ t s‖ ^ 2) = fun t ↦ ψ ((0, s) + t • (1, 0)) from
      funext fun t ↦ by simp [ψ]]
    exact (norm_iteratedDeriv_two_line_le hψ (0, s) (1, 0) (by simp [Prod.norm_def]) r).trans
      (by simpa using hp₀ ⟨Set.Ioo_subset_Icc_self hr, hs⟩)
  · rw [show (fun t ↦ ‖greenScalar d lam Z₀ r t‖ ^ 2) = fun t ↦ ψ ((r, 0) + t • (0, 1)) from
      funext fun t ↦ by simp [ψ]]
    exact (norm_iteratedDeriv_two_line_le hψ (r, 0) (0, 1) (by simp [Prod.norm_def]) s).trans
      (by simpa using hp₀ ⟨hr, Set.Ioo_subset_Icc_self hs⟩)

/-- Asymptotic $O((\min(m_1, m_2))^{-2})$ convergence of `(l^2 / (m_1 m_2)) * n_2` to `n_0`. -/
theorem exists_txRxNoisePower_convergence {l d lam Z₀ n₀ : ℝ} (hl : 0 < l) (hd : 0 < d)
    (hlam : 0 < lam) (hZ₀ : 0 < Z₀) (hn₀ : 0 ≤ n₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m₁ m₂ : ℕ, 1 ≤ m₁ → 1 ≤ m₂ →
      |(l ^ 2 / ((m₁ : ℝ) * (m₂ : ℝ))) * txRxNoisePower l d lam Z₀ n₀ m₁ m₂ - n₀| ≤
        C / ((min m₁ m₂ : ℕ) : ℝ) ^ 2 := by
  obtain ⟨M₂, hM₂, hr, hs⟩ := exists_bound_norm_sq_greenScalar_deriv2 hl.le hd.ne'
  let J : ℝ := ∫ r in (0 : ℝ)..l, ∫ s in (0 : ℝ)..l, ‖greenScalar d lam Z₀ r s‖ ^ 2
  have hJ_pos : 0 < J := intervalIntegral_double_norm_sq_pos hl hd hlam hZ₀
  refine ⟨n₀ * l ^ 4 * (M₂ + M₂) / (24 * J), by positivity, fun m₁ m₂ hm₁ hm₂ ↦ ?_⟩
  exact (abs_div_txRxNoisePower_sub_le hl hd hlam hZ₀ hn₀ hm₁ hm₂ hr hs).2.trans_eq
    (by dsimp only [J]; ring)

/-- Uniform positive lower bound on `(l^2 / (m_1 * m_2)) * txRxNoisePower l d lam Z₀ n₀ m_1 m_2`
valid for all `m₁, m₂ ≥ 1`. -/
theorem txRxNoisePower_scaled_ge {l d lam Z₀ n₀ : ℝ} (hl : 0 < l) (hd : 0 < d) (hlam : 0 < lam)
    (hZ₀ : 0 < Z₀) (hn₀ : 0 < n₀) {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) :
    let gmin := Z₀ * d ^ 2 / (4 * lam * (Real.sqrt (l ^ 2 + d ^ 2)) ^ 3) *
      min 1 (2 * Real.pi * d / lam)
    n₀ * l ^ 2 * gmin ^ 2 /
        (∫ r in (0 : ℝ)..l, ∫ s in (0 : ℝ)..l, ‖greenScalar d lam Z₀ r s‖ ^ 2) ≤
      (l ^ 2 / ((m₁ : ℝ) * (m₂ : ℝ))) * txRxNoisePower l d lam Z₀ n₀ m₁ m₂ := by
  intro gmin
  let J : ℝ := ∫ r in (0 : ℝ)..l, ∫ s in (0 : ℝ)..l, ‖greenScalar d lam Z₀ r s‖ ^ 2
  have hJ_pos : 0 < J := intervalIntegral_double_norm_sq_pos hl hd hlam hZ₀
  have hg_nonneg : 0 ≤ gmin := by positivity
  have hsum_ge : (m₂ : ℝ) * (m₁ : ℝ) * gmin ^ 2 ≤ ∑ i : Fin m₂, ∑ j : Fin m₁,
      ‖greenScalar d lam Z₀ (antennaNode l m₂ i) (antennaNode l m₁ j)‖ ^ 2 := by
    calc (m₂ : ℝ) * (m₁ : ℝ) * gmin ^ 2 = ∑ _i : Fin m₂, ∑ _j : Fin m₁, gmin ^ 2 := by
          simp [Finset.sum_const, mul_assoc]
      _ ≤ _ := Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
          pow_le_pow_left₀ hg_nonneg (norm_greenScalar_ge_on_Icc hl.le hd hlam hZ₀
            (antennaNode_mem_Icc hl.le i) (antennaNode_mem_Icc hl.le j)) 2
  have hm₁_pos : (0 : ℝ) < (m₁ : ℝ) := Nat.cast_pos.2 hm₁
  have hm₂_pos : (0 : ℝ) < (m₂ : ℝ) := Nat.cast_pos.2 hm₂
  rw [txRxNoisePower_def]
  calc n₀ * l ^ 2 * gmin ^ 2 / J
      = (l ^ 2 / ((m₁ : ℝ) * (m₂ : ℝ))) * (n₀ * ((m₂ : ℝ) * (m₁ : ℝ) * gmin ^ 2) / J) := by
        field_simp [hm₁_pos.ne', hm₂_pos.ne', hJ_pos.ne']
    _ ≤ _ := by gcongr

/-- Uniform positive lower bound `0 < c_low ≤ (l^2 / (m_1 * m_2)) * txRxNoisePower` and matching
upper bound `2 * m_1 * m_2 / (l^2 * txRxNoisePower) ≤ 2 / c_low` for all `m₁, m₂ ≥ 1`. -/
theorem exists_pos_le_div_txRxNoisePower {l d lam Z₀ n₀ : ℝ} (hl : 0 < l) (hd : 0 < d)
    (hlam : 0 < lam) (hZ₀ : 0 < Z₀) (hn₀ : 0 < n₀) :
    ∃ c_low : ℝ, 0 < c_low ∧ ∀ m₁ m₂ : ℕ, 1 ≤ m₁ → 1 ≤ m₂ →
      c_low ≤ (l ^ 2 / ((m₁ : ℝ) * (m₂ : ℝ))) * txRxNoisePower l d lam Z₀ n₀ m₁ m₂ ∧
        2 * (m₁ : ℝ) * (m₂ : ℝ) / (l ^ 2 * txRxNoisePower l d lam Z₀ n₀ m₁ m₂) ≤ 2 / c_low := by
  let gmin := Z₀ * d ^ 2 / (4 * lam * (Real.sqrt (l ^ 2 + d ^ 2)) ^ 3) *
    min 1 (2 * Real.pi * d / lam)
  have hg_pos : 0 < gmin :=
    mul_pos (div_pos (by positivity) (by positivity)) (lt_min zero_lt_one (by positivity))
  let J : ℝ := ∫ r in (0 : ℝ)..l, ∫ s in (0 : ℝ)..l, ‖greenScalar d lam Z₀ r s‖ ^ 2
  have hJ_pos : 0 < J := intervalIntegral_double_norm_sq_pos hl hd hlam hZ₀
  refine ⟨n₀ * l ^ 2 * gmin ^ 2 / J, by positivity, fun m₁ m₂ hm₁ hm₂ ↦ ?_⟩
  have hge := txRxNoisePower_scaled_ge hl hd hlam hZ₀ hn₀ hm₁ hm₂
  have hm₁_pos : (0 : ℝ) < (m₁ : ℝ) := Nat.cast_pos.2 hm₁
  have hm₂_pos : (0 : ℝ) < (m₂ : ℝ) := Nat.cast_pos.2 hm₂
  have hn₂ := txRxNoisePower_pos hl hd hlam hZ₀ hn₀ hm₁ hm₂
  have hdiv_eq : 2 * (m₁ : ℝ) * (m₂ : ℝ) / (l ^ 2 * txRxNoisePower l d lam Z₀ n₀ m₁ m₂) =
      2 / ((l ^ 2 / ((m₁ : ℝ) * (m₂ : ℝ))) * txRxNoisePower l d lam Z₀ n₀ m₁ m₂) := by
    field_simp [hl.ne', hm₁_pos.ne', hm₂_pos.ne', hn₂.ne']
  exact ⟨hge, hdiv_eq ▸ div_le_div_of_nonneg_left zero_le_two (by positivity) hge⟩

end BivarKernelAndNoisePower

/-! ### 2. Lemma 4: Convergence of `|I_0'' - I_0|` -/

section Lemma4

/-- **Lemma 4**: quantitative $O((\min(m_1, m_2))^{-2})$ bound on $|I_0'' - I_0|$ valid for all
$m_1, m_2 \ge 1$. -/
theorem abs_txRxIntermediateMutualInfo_sub_continuousMutualInfo_le
    {l d lam Z₀ P n₀ : ℝ} (hl : 0 < l) (hd : 0 < d) (hlam : 0 < lam)
    (hZ₀ : 0 < Z₀) (hn₀ : 0 < n₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m₁ m₂ : ℕ, 1 ≤ m₁ → 1 ≤ m₂ →
      |txRxIntermediateMutualInfo l d lam Z₀ P n₀ m₁ m₂ -
        continuousMutualInfo l d lam Z₀ P n₀| ≤ C / ((min m₁ m₂ : ℕ) : ℝ) ^ 2 := by
  obtain ⟨c_low, hc_low, hc_bd⟩ := exists_pos_le_div_txRxNoisePower hl hd hlam hZ₀ hn₀
  obtain ⟨C₁, hC₁, hlem⟩ := exists_txRxNoisePower_convergence hl hd hlam hZ₀ hn₀.le
  let z : ℝ := 2 / n₀
  let z_max : ℝ := max z (2 / c_low)
  have hz_nonneg : 0 ≤ z := by positivity
  obtain ⟨M, hM, hlip⟩ := abs_re_fredholmDet_smul_transceiverOp_sub_le l d lam Z₀ P
    (le_trans hz_nonneg (le_max_left _ _))
  refine ⟨M * (2 / (n₀ * c_low)) * C₁, by positivity, fun m₁ m₂ hm₁ hm₂ ↦ ?_⟩
  let n₂ := txRxNoisePower l d lam Z₀ n₀ m₁ m₂
  let z₂ : ℝ := 2 * (m₁ : ℝ) * (m₂ : ℝ) / (l ^ 2 * n₂)
  have hn₂ : 0 < n₂ := txRxNoisePower_pos hl hd hlam hZ₀ hn₀ hm₁ hm₂
  have hz₂_nonneg : 0 ≤ z₂ := by positivity
  let a : ℝ := (((z₂ : ℂ) • transceiverOp l d lam Z₀ P).fredholmDet).re
  let b : ℝ := (((z : ℂ) • transceiverOp l d lam Z₀ P).fredholmDet).re
  have hlog : |txRxIntermediateMutualInfo l d lam Z₀ P n₀ m₁ m₂ -
      continuousMutualInfo l d lam Z₀ P n₀| ≤ |a - b| := by
    rw [txRxIntermediateMutualInfo_def, continuousMutualInfo_def]
    exact abs_log_sub_log_le_of_one_le
      (one_le_re_fredholmDet_smul_transceiverOp hz₂_nonneg).1
      (one_le_re_fredholmDet_smul_transceiverOp hz_nonneg).1
  have hm₁_pos : (0 : ℝ) < (m₁ : ℝ) := Nat.cast_pos.2 hm₁
  have hm₂_pos : (0 : ℝ) < (m₂ : ℝ) := Nat.cast_pos.2 hm₂
  have hscaled_pos : 0 < (l ^ 2 / ((m₁ : ℝ) * (m₂ : ℝ))) * n₂ := by positivity
  have hz_diff : |z₂ - z| ≤
      (2 / (n₀ * c_low)) * |(l ^ 2 / ((m₁ : ℝ) * (m₂ : ℝ))) * n₂ - n₀| := by
    have heq : z₂ - z = -(2 * ((l ^ 2 / ((m₁ : ℝ) * (m₂ : ℝ))) * n₂ - n₀)) /
        (n₀ * ((l ^ 2 / ((m₁ : ℝ) * (m₂ : ℝ))) * n₂)) := by
      dsimp only [z₂, z]; field_simp [hl.ne', hm₁_pos.ne', hm₂_pos.ne', hn₂.ne', hn₀.ne']; ring
    rw [heq, abs_div, abs_neg, abs_mul, abs_of_pos zero_lt_two,
      abs_of_pos (mul_pos hn₀ hscaled_pos)]
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left (hc_bd m₁ m₂ hm₁ hm₂).1 hn₀.le)).trans_eq (by ring)
  calc |txRxIntermediateMutualInfo l d lam Z₀ P n₀ m₁ m₂ - continuousMutualInfo l d lam Z₀ P n₀|
      ≤ |a - b| := hlog
    _ ≤ M * |z₂ - z| :=
        hlip z₂ ⟨hz₂_nonneg, (hc_bd m₁ m₂ hm₁ hm₂).2.trans (le_max_right _ _)⟩
          z ⟨hz_nonneg, le_max_left _ _⟩
    _ ≤ M * ((2 / (n₀ * c_low)) * |(l ^ 2 / ((m₁ : ℝ) * (m₂ : ℝ))) * n₂ - n₀|) :=
        mul_le_mul_of_nonneg_left hz_diff hM
    _ ≤ M * ((2 / (n₀ * c_low)) * (C₁ / ((min m₁ m₂ : ℕ) : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hlem m₁ m₂ hm₁ hm₂) (by positivity)) hM
    _ = M * (2 / (n₀ * c_low)) * C₁ / ((min m₁ m₂ : ℕ) : ℝ) ^ 2 := by ring

/-- Convergence `I_0'' - I_0 → 0` as `(m₁, m₂) → (∞, ∞)`. -/
theorem tendsto_txRxIntermediateMutualInfo_sub_continuousMutualInfo
    {l d lam Z₀ P n₀ : ℝ} (hl : 0 < l) (hd : 0 < d) (hlam : 0 < lam)
    (hZ₀ : 0 < Z₀) (hn₀ : 0 < n₀) :
    Tendsto (fun p : ℕ × ℕ ↦ txRxIntermediateMutualInfo l d lam Z₀ P n₀ p.1 p.2 -
        continuousMutualInfo l d lam Z₀ P n₀)
      (atTop ×ˢ atTop) (𝓝 0) := by
  obtain ⟨C, _, hbd⟩ :=
    abs_txRxIntermediateMutualInfo_sub_continuousMutualInfo_le (P := P) hl hd hlam hZ₀ hn₀
  exact tendsto_of_abs_sub_le_min_sq
    (f := fun m₁ m₂ ↦ txRxIntermediateMutualInfo l d lam Z₀ P n₀ m₁ m₂ -
      continuousMutualInfo l d lam Z₀ P n₀) (L := 0)
    fun m₁ m₂ hm₁ hm₂ ↦ by simpa using hbd m₁ m₂ hm₁ hm₂

end Lemma4

/-! ### 3. Bivariate Minor Expansion and `2n`-Variable Quadrature Bound -/

section Lemma5BuildingBlocks

/-- Bivariate principal-minor integrand
$g_n(x_1, \dots, x_n, s_1, \dots, s_n) = \det(g(x_i, x_j, s_i))_{i,j=1}^n$. -/
def bivarDetIntegrand (d lam Z₀ P : ℝ) (n : ℕ) (x s : Fin n → ℝ) : ℂ :=
  (Matrix.of fun i j ↦ bivarKernel d lam Z₀ P (x i) (x j) (s i)).det

theorem bivarDetIntegrand_def (d lam Z₀ P : ℝ) (n : ℕ) (x s : Fin n → ℝ) :
    bivarDetIntegrand d lam Z₀ P n x s =
      (Matrix.of fun i j ↦ bivarKernel d lam Z₀ P (x i) (x j) (s i)).det := by
  rw [bivarDetIntegrand]

/-- Combined `(n + n)`-variable form of `bivarDetIntegrand` on `[0, l]^{2n}`. -/
def bivarDetBoxIntegrand (d lam Z₀ P : ℝ) (n : ℕ) (w : Fin (n + n) → ℝ) : ℂ :=
  bivarDetIntegrand d lam Z₀ P n (fun i ↦ w (Fin.castAdd n i)) (fun i ↦ w (Fin.natAdd n i))

theorem bivarDetBoxIntegrand_def (d lam Z₀ P : ℝ) (n : ℕ) (w : Fin (n + n) → ℝ) :
    bivarDetBoxIntegrand d lam Z₀ P n w =
      bivarDetIntegrand d lam Z₀ P n
        (fun i ↦ w (Fin.castAdd n i)) (fun i ↦ w (Fin.natAdd n i)) := by
  rw [bivarDetBoxIntegrand]

private lemma contDiff_bivarDetBoxIntegrand {d lam Z₀ P : ℝ} (hd : d ≠ 0) (n : ℕ) :
    ContDiff ℝ ⊤ (bivarDetBoxIntegrand d lam Z₀ P n) := by
  have hG3 := contDiff_bivarKernel (lam := lam) (Z₀ := Z₀) (P := P) hd
  have hdet : bivarDetBoxIntegrand d lam Z₀ P n = fun w : Fin (n + n) → ℝ ↦
      ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∏ j : Fin n, bivarKernel d lam Z₀ P
          (w (Fin.castAdd n (σ j))) (w (Fin.castAdd n j)) (w (Fin.natAdd n (σ j))) := by
    ext w; rw [bivarDetBoxIntegrand_def, bivarDetIntegrand_def, Matrix.det_apply']
    exact Finset.sum_congr rfl fun σ _ ↦ by simp only [Matrix.of_apply]
  rw [hdet]
  refine ContDiff.sum fun σ _ ↦ contDiff_const.mul <| contDiff_prod fun j _ ↦ ?_
  exact hG3.comp
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + n) ↦ ℝ)
        (Fin.castAdd n (σ j))).contDiff.prodMk
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + n) ↦ ℝ)
          (Fin.castAdd n j)).contDiff.prodMk
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + n) ↦ ℝ)
          (Fin.natAdd n (σ j))).contDiff))

private lemma integral_boxMeasure_prod_complex {N : ℕ} (g : Fin N → ℝ → ℂ)
    {a b : Fin N → ℝ} (hab : ∀ i, a i ≤ b i)
    (hg : ∀ i, ContinuousOn (g i) (Set.Icc (a i) (b i))) :
    (∫ x : Fin N → ℝ, (∏ i : Fin N, g i (x i)) ∂Quadrature.boxMeasure a b) =
      ∏ i : Fin N, ∫ t in (a i)..(b i), g i t := by
  induction N with
  | zero => rw [Quadrature.integral_boxMeasure_zero, Fin.prod_univ_zero, Fin.prod_univ_zero]
  | succ N ih =>
    have hcont : ContinuousOn (fun x : Fin (N + 1) → ℝ ↦ ∏ i : Fin (N + 1), g i (x i))
        (Set.pi Set.univ fun i ↦ Set.Icc (a i) (b i)) :=
      continuousOn_finsetProd _ fun i _ ↦
        (hg i).comp (continuous_apply i).continuousOn fun x hx ↦ hx i (Set.mem_univ i)
    rw [Quadrature.integral_boxMeasure_succ_cons (hab 0) hcont, Fin.prod_univ_succ,
      ← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp_rw [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, MeasureTheory.integral_const_mul,
      ih (fun i ↦ g i.succ) (a := Fin.tail a) (b := Fin.tail b)
        (fun i ↦ hab i.succ) (fun i ↦ hg i.succ)]; rfl

/-- Integrating `bivarDetIntegrand` over the `n` source coordinates reproduces
`kernelEDetIntegrand`. -/
theorem integral_bivarDetIntegrand_eq_kernelEDetIntegrand {l d lam Z₀ P : ℝ} (hl : 0 ≤ l)
    (hd : d ≠ 0) (n : ℕ) (x : Fin n → ℝ) :
    (∫ s : Fin n → ℝ, bivarDetIntegrand d lam Z₀ P n x s
        ∂Quadrature.boxMeasure (fun _ ↦ 0) (fun _ ↦ l)) =
      kernelEDetIntegrand l d lam Z₀ P n x := by
  have hG3 := (contDiff_bivarKernel (lam := lam) (Z₀ := Z₀) (P := P) hd).continuous
  have hterm (σ : Equiv.Perm (Fin n)) (i : Fin n) :
      Continuous (fun t : ℝ ↦ bivarKernel d lam Z₀ P (x i) (x (σ i)) t) :=
    hG3.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have hprod_int (σ : Equiv.Perm (Fin n)) :
      Integrable (fun s : Fin n → ℝ ↦ ∏ i : Fin n, bivarKernel d lam Z₀ P (x i) (x (σ i)) (s i))
        (Quadrature.boxMeasure (fun _ ↦ 0) (fun _ ↦ l)) := by
    have hc : Continuous
        (fun s : Fin n → ℝ ↦ ∏ i : Fin n, bivarKernel d lam Z₀ P (x i) (x (σ i)) (s i)) :=
      continuous_finsetProd _ fun i _ ↦ (hterm σ i).comp (continuous_apply i)
    have hint := hc.continuousOn.integrableOn_compact (μ := volume)
      (isCompact_univ_pi fun _ ↦ isCompact_Icc (a := 0) (b := l))
    rwa [IntegrableOn, ← Quadrature.boxMeasure_eq_volume_restrict] at hint
  have hdet_eq : (fun s : Fin n → ℝ ↦ bivarDetIntegrand d lam Z₀ P n x s) = fun s : Fin n → ℝ ↦
      ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∏ i : Fin n, bivarKernel d lam Z₀ P (x i) (x (σ i)) (s i) := by
    ext s; rw [bivarDetIntegrand_def, ← Matrix.det_transpose, Matrix.det_apply']
    exact Finset.sum_congr rfl fun σ _ ↦ by simp only [Matrix.transpose_apply, Matrix.of_apply]
  rw [hdet_eq, MeasureTheory.integral_finsetSum Finset.univ fun σ _ ↦ (hprod_int σ).const_mul _]
  simp_rw [MeasureTheory.integral_const_mul]
  rw [kernelEDetIntegrand_def, ← Matrix.det_transpose, Matrix.det_apply']
  refine Finset.sum_congr rfl fun σ _ ↦ congrArg _ ?_
  rw [integral_boxMeasure_prod_complex _ (fun _ ↦ hl) fun i ↦ (hterm σ i).continuousOn]
  exact Finset.prod_congr rfl fun i _ ↦ by
    simpa only [Matrix.transpose_apply, Matrix.of_apply] using
      integral_bivarKernel_eq_kernelE l d lam Z₀ P (x i) (x (σ i))

/-- Fubini identification of the `2n`-variable integral of `bivarDetBoxIntegrand` with the
`n`-variable integral of `kernelEDetIntegrand`. -/
theorem integral_bivarDetBoxIntegrand_eq {l d lam Z₀ P : ℝ} (hl : 0 ≤ l) (hd : d ≠ 0) (n : ℕ) :
    (∫ w : Fin (n + n) → ℝ, bivarDetBoxIntegrand d lam Z₀ P n w
        ∂Quadrature.boxMeasure (fun _ ↦ 0) (fun _ ↦ l)) =
      ∫ x : Fin n → ℝ, kernelEDetIntegrand l d lam Z₀ P n x
        ∂Quadrature.boxMeasure (fun _ ↦ 0) (fun _ ↦ l) := by
  let μ₀ : Measure ℝ := volume.restrict (Set.Icc 0 l)
  let μn : Measure (Fin n → ℝ) := Quadrature.boxMeasure (fun _ ↦ 0) (fun _ ↦ l)
  let μ2n : Measure (Fin (n + n) → ℝ) := Quadrature.boxMeasure (fun _ ↦ 0) (fun _ ↦ l)
  have _ : IsFiniteMeasure μ₀ :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]; exact measure_Icc_lt_top⟩
  have _ : IsFiniteMeasure μn := Quadrature.isFiniteMeasure_boxMeasure _ _
  let e₁ : (Fin n ⊕ Fin n → ℝ) ≃ᵐ (Fin (n + n) → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) finSumFinEquiv
  let e₂ : (Fin n → ℝ) × (Fin n → ℝ) ≃ᵐ (Fin n ⊕ Fin n → ℝ) :=
    (MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ ℝ)).symm
  let e : (Fin n → ℝ) × (Fin n → ℝ) ≃ᵐ (Fin (n + n) → ℝ) := e₂.trans e₁
  have hmp : MeasurePreserving e (μn.prod μn) μ2n := by
    simpa only [e, MeasurableEquiv.coe_trans, μn, μ2n, μ₀, Quadrature.boxMeasure_def] using
      (measurePreserving_piCongrLeft (fun _ : Fin (n + n) ↦ μ₀) finSumFinEquiv).comp
        (measurePreserving_sumPiEquivProdPi_symm fun _ : Fin n ⊕ Fin n ↦ μ₀)
  have he_eval (x s : Fin n → ℝ) :
      bivarDetBoxIntegrand d lam Z₀ P n (e (x, s)) = bivarDetIntegrand d lam Z₀ P n x s := by
    rw [bivarDetBoxIntegrand_def]; congr 1
    · ext i
      change (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) finSumFinEquiv)
        ((MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ ℝ)).symm (x, s)) (Fin.castAdd n i) = x i
      rw [← finSumFinEquiv_apply_left i, MeasurableEquiv.piCongrLeft_apply_apply]; rfl
    · ext i
      change (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) finSumFinEquiv)
        ((MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ ℝ)).symm (x, s)) (Fin.natAdd n i) = s i
      rw [← finSumFinEquiv_apply_right i, MeasurableEquiv.piCongrLeft_apply_apply]; rfl
  have hint_prod : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
      bivarDetBoxIntegrand d lam Z₀ P n (e p)) (μn.prod μn) := by
    have hc := (contDiff_bivarDetBoxIntegrand (lam := lam) (Z₀ := Z₀) (P := P) hd n).continuous
    have hcompact := hc.continuousOn.integrableOn_compact (μ := volume)
      (isCompact_univ_pi fun _ ↦ isCompact_Icc (a := 0) (b := l))
    rw [IntegrableOn, ← Quadrature.boxMeasure_eq_volume_restrict] at hcompact
    exact hmp.integrable_comp_of_integrable hcompact
  rw [← hmp.integral_comp' (bivarDetBoxIntegrand d lam Z₀ P n),
    MeasureTheory.integral_prod _ hint_prod]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp_rw [he_eval]; exact integral_bivarDetIntegrand_eq_kernelEDetIntegrand hl hd n x

/-- Transmitter-discretized minor $C_{m_1}^n(g_n)$ evaluated at receiver vector `x`. -/
def txDiscretizedMinor (l d lam Z₀ P : ℝ) (m₁ n : ℕ) (x : Fin n → ℝ) : ℂ :=
  (Matrix.of fun i j ↦ ∑ a : Fin m₁, ((l / m₁ : ℝ) : ℂ) *
    bivarKernel d lam Z₀ P (x i) (x j) (antennaNode l m₁ a)).det

theorem txDiscretizedMinor_def (l d lam Z₀ P : ℝ) (m₁ n : ℕ) (x : Fin n → ℝ) :
    txDiscretizedMinor l d lam Z₀ P m₁ n x =
      (Matrix.of fun i j ↦ ∑ a : Fin m₁, ((l / m₁ : ℝ) : ℂ) *
        bivarKernel d lam Z₀ P (x i) (x j) (antennaNode l m₁ a)).det := by
  rw [txDiscretizedMinor]

/-- Multilinearity expansion (`equ_Cmn_expression`) of `txDiscretizedMinor`. -/
theorem txDiscretizedMinor_eq_sum (l d lam Z₀ P : ℝ) (m₁ n : ℕ) (x : Fin n → ℝ) :
    txDiscretizedMinor l d lam Z₀ P m₁ n x =
      ∑ α : Fin n → Fin m₁, (∏ _i : Fin n, ((l / m₁ : ℝ) : ℂ)) *
        bivarDetIntegrand d lam Z₀ P n x (fun i ↦ antennaNode l m₁ (α i)) := by
  rw [txDiscretizedMinor_def]
  exact Matrix.det_of_sum_row_eq (fun _ : Fin m₁ ↦ ((l / m₁ : ℝ) : ℂ))
    (fun i j a ↦ bivarKernel d lam Z₀ P (x i) (x j) (antennaNode l m₁ a))

/-- Double-discretized quadrature minor $V_{m_1, m_2}^n(g_n)$. -/
def txRxQuadMinor (l d lam Z₀ P : ℝ) (m₁ m₂ n : ℕ) : ℂ :=
  ∑ f : Fin n → Fin m₂, (∏ _i : Fin n, ((l / m₂ : ℝ) : ℂ)) *
    txDiscretizedMinor l d lam Z₀ P m₁ n (fun i ↦ antennaNode l m₂ (f i))

theorem txRxQuadMinor_def (l d lam Z₀ P : ℝ) (m₁ m₂ n : ℕ) :
    txRxQuadMinor l d lam Z₀ P m₁ m₂ n =
      ∑ f : Fin n → Fin m₂, (∏ _i : Fin n, ((l / m₂ : ℝ) : ℂ)) *
        txDiscretizedMinor l d lam Z₀ P m₁ n (fun i ↦ antennaNode l m₂ (f i)) := by
  rw [txRxQuadMinor]

/-- Identification of `txRxQuadMinor` with `Quadrature.productMidpointSum` on `[0, l]^{2n}` with
grid sizes `Fin.append (fun _ ↦ m₂) (fun _ ↦ m₁)`. -/
theorem txRxQuadMinor_eq_productMidpointSum (l d lam Z₀ P : ℝ) (m₁ m₂ n : ℕ) :
    txRxQuadMinor l d lam Z₀ P m₁ m₂ n =
      Quadrature.productMidpointSum (bivarDetBoxIntegrand d lam Z₀ P n)
        (fun _ ↦ 0) (fun _ ↦ l) (Fin.append (fun _ : Fin n ↦ m₂) (fun _ : Fin n ↦ m₁)) := by
  let mGrid : Fin (n + n) → ℕ := Fin.append (fun _ : Fin n ↦ m₂) (fun _ : Fin n ↦ m₁)
  have hmL (a : Fin n) : m₂ = mGrid (Fin.castAdd n a) := by dsimp [mGrid]; rw [Fin.append_left]
  have hmR (b : Fin n) : m₁ = mGrid (Fin.natAdd n b) := by dsimp [mGrid]; rw [Fin.append_right]
  let e : (Fin n → Fin m₂) × (Fin n → Fin m₁) ≃ ((i : Fin (n + n)) → Fin (mGrid i)) :=
    { toFun := fun p i ↦ if hi : (i : ℕ) < n then
        Fin.cast (by simpa using hmL ⟨i.1, hi⟩) (p.1 ⟨i.1, hi⟩)
      else
        Fin.cast (by
          rw [show i = Fin.natAdd n ⟨i.1 - n, by omega⟩ from Fin.ext (by dsimp; omega)]
          exact hmR ⟨i.1 - n, by omega⟩) (p.2 ⟨i.1 - n, by omega⟩)
      invFun := fun j ↦
        (fun a ↦ Fin.cast (hmL a).symm (j (Fin.castAdd n a)),
         fun b ↦ Fin.cast (hmR b).symm (j (Fin.natAdd n b)))
      left_inv := fun ⟨f, α⟩ ↦ by ext a <;> simp
      right_inv := fun j ↦ by
        ext i; by_cases hi : (i : ℕ) < n
        · simp [hi]
        · dsimp only; rw [dite_eq_right hi]
          have hfin : Fin.natAdd n ⟨i.1 - n, by omega⟩ = i :=
            Fin.ext (by change n + (i.1 - n) = i.1; omega)
          exact congrArg (fun k ↦ (j k).1) hfin }
  rw [txRxQuadMinor_def]
  simp_rw [txDiscretizedMinor_eq_sum, Finset.mul_sum]
  rw [Quadrature.productMidpointSum_def, Complex.real_smul, Fin.prod_univ_add]
  simp_rw [Fin.append_left, Fin.append_right, sub_zero, Complex.ofReal_mul, Complex.ofReal_prod,
    Finset.mul_sum, ← Fintype.sum_prod_type']
  change _ = ∑ j : (i : Fin (n + n)) → Fin (mGrid i),
    ((∏ _i : Fin n, ((l / m₂ : ℝ) : ℂ)) * ∏ _i : Fin n, ((l / m₁ : ℝ) : ℂ)) *
      bivarDetBoxIntegrand d lam Z₀ P n fun i ↦ Quadrature.midpointNode 0 l (mGrid i) (j i)
  refine Fintype.sum_equiv (M := ℂ) e _ _ fun p ↦ ?_
  rw [← mul_assoc]; congr 1; rw [bivarDetBoxIntegrand_def]; congr 1
  · ext a; simp [e, mGrid, Quadrature.midpointNode_def, antennaNode_def, a.isLt]
  · ext b
    have hval : ((e p (Fin.natAdd n b) : Fin (mGrid (Fin.natAdd n b))) : ℕ) = (p.2 b : ℕ) := by
      simp [e]
    rw [Quadrature.midpointNode_def, antennaNode_def, hval, ← hmR b]; simp

/-- Discrete transceiver Nyström determinant $d_V(z)$. -/
def txRxNystromDet (l d lam Z₀ P : ℝ) (m₁ m₂ : ℕ) (z : ℂ) : ℂ :=
  (1 + z • Matrix.of fun i j : Fin m₂ ↦ ((l / m₂ : ℝ) : ℂ) *
    ∑ k : Fin m₁, ((l / m₁ : ℝ) : ℂ) *
      bivarKernel d lam Z₀ P (antennaNode l m₂ i) (antennaNode l m₂ j) (antennaNode l m₁ k)).det

theorem txRxNystromDet_def (l d lam Z₀ P : ℝ) (m₁ m₂ : ℕ) (z : ℂ) :
    txRxNystromDet l d lam Z₀ P m₁ m₂ z =
      (1 + z • Matrix.of fun i j : Fin m₂ ↦ ((l / m₂ : ℝ) : ℂ) *
        ∑ k : Fin m₁, ((l / m₁ : ℝ) : ℂ) * bivarKernel d lam Z₀ P
          (antennaNode l m₂ i) (antennaNode l m₂ j) (antennaNode l m₁ k)).det := by
  rw [txRxNystromDet]

private lemma txRxNystromDet_scaled_eq {l d lam Z₀ P n₀ : ℝ} (hl : 0 < l) (hd : 0 < d)
    (hlam : 0 < lam) (hZ₀ : 0 < Z₀) (hn₀ : 0 < n₀) {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) :
    txRxNystromDet l d lam Z₀ P m₁ m₂
        ((2 * (m₁ : ℝ) * (m₂ : ℝ) / (l ^ 2 * txRxNoisePower l d lam Z₀ n₀ m₁ m₂) : ℝ) : ℂ) =
      (1 + ((2 / txRxNoisePower l d lam Z₀ n₀ m₁ m₂ : ℝ) •
        txRxCorrelationMatrix l d lam Z₀ P m₂ m₁)).det := by
  have hn₂ := txRxNoisePower_pos hl hd hlam hZ₀ hn₀ hm₁ hm₂
  have hm₁_ne : (m₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hm₂_ne : (m₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [txRxNystromDet_def]; congr 2; ext i j
  simp only [Matrix.smul_apply, Matrix.of_apply, Complex.real_smul, smul_eq_mul,
    txRxCorrelationMatrix_apply, bivarKernel_def]
  simp_rw [mul_assoc, ← Finset.mul_sum, ← mul_assoc]; congr 1; congr 1
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]; congr 1
  field_simp [hl.ne', hm₁_ne, hm₂_ne, hn₂.ne']

/-- Identity relating discrete transceiver mutual information to `txRxNystromDet`. -/
theorem txRxDiscreteMutualInfo_eq_log_re_txRxNystromDet {l d lam Z₀ P n₀ : ℝ} (hl : 0 < l)
    (hd : 0 < d) (hlam : 0 < lam) (hZ₀ : 0 < Z₀) (hn₀ : 0 < n₀) {m₁ m₂ : ℕ}
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) :
    txRxDiscreteMutualInfo l d lam Z₀ P n₀ m₁ m₂ =
      Real.log (Complex.re (txRxNystromDet l d lam Z₀ P m₁ m₂
        ((2 * (m₁ : ℝ) * (m₂ : ℝ) /
          (l ^ 2 * txRxNoisePower l d lam Z₀ n₀ m₁ m₂) : ℝ) : ℂ))) := by
  have hmat : ((2 * P / txRxNoisePower l d lam Z₀ n₀ m₁ m₂ : ℝ) •
      (txRxChannelMatrix l d lam Z₀ m₂ m₁ * (txRxChannelMatrix l d lam Z₀ m₂ m₁)ᴴ)) =
      ((2 / txRxNoisePower l d lam Z₀ n₀ m₁ m₂ : ℝ) •
        txRxCorrelationMatrix l d lam Z₀ P m₂ m₁) := by
    rw [txRxCorrelationMatrix_eq_smul_mul_conjTranspose, smul_smul]; congr 1; ring
  rw [txRxDiscreteMutualInfo_eq_mimoInstCapacityNats hl hd hlam hZ₀ hn₀ hm₁ hm₂, hmat,
    PaperLib.InformationTheory.mimoInstCapacityNats_def,
    txRxNystromDet_scaled_eq hl hd hlam hZ₀ hn₀ hm₁ hm₂]

/-- Positivity lower bound `1 ≤ (txRxNystromDet ... z₂).re` for the discrete transceiver
determinant. -/
theorem one_le_re_txRxNystromDet {l d lam Z₀ P n₀ : ℝ} (hl : 0 < l) (hd : 0 < d)
    (hlam : 0 < lam) (hZ₀ : 0 < Z₀) (hP : 0 ≤ P) (hn₀ : 0 < n₀) {m₁ m₂ : ℕ}
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) :
    1 ≤ Complex.re (txRxNystromDet l d lam Z₀ P m₁ m₂
      ((2 * (m₁ : ℝ) * (m₂ : ℝ) /
        (l ^ 2 * txRxNoisePower l d lam Z₀ n₀ m₁ m₂) : ℝ) : ℂ)) := by
  have hn₂ := txRxNoisePower_pos hl hd hlam hZ₀ hn₀ hm₁ hm₂
  rw [txRxNystromDet_scaled_eq hl hd hlam hZ₀ hn₀ hm₁ hm₂]
  exact PaperLib.InformationTheory.one_le_re_det_one_add
    ((txRxCorrelationMatrix_posSemidef l d lam Z₀ hP m₂ m₁).smul (by positivity))

/-- Bornemann's bivariate Nyström determinant difference expansion for `transceiverOp` and
`txRxNystromDet`, using the exact signed difference
`∫_{[0,l]^{2(n+1)}} g_{n+1} - V_{m₁, m₂}^{n+1}`. -/
theorem fredholmDet_sub_txRxNystromDet_eq_tsum {l d lam Z₀ P : ℝ} (hl : 0 ≤ l) (hd : d ≠ 0)
    (hP : 0 ≤ P) (m₁ m₂ : ℕ) (z : ℂ) :
    (z • transceiverOp l d lam Z₀ P).fredholmDet - txRxNystromDet l d lam Z₀ P m₁ m₂ z =
      ∑' n : ℕ, (z ^ (n + 1) / ((n + 1).factorial : ℂ)) *
        ((∫ w : Fin ((n + 1) + (n + 1)) → ℝ,
            bivarDetBoxIntegrand d lam Z₀ P (n + 1) w
            ∂Quadrature.boxMeasure (fun _ ↦ 0) (fun _ ↦ l)) -
          txRxQuadMinor l d lam Z₀ P m₁ m₂ (n + 1)) := by
  let K : Set.Icc (0 : ℝ) l × Set.Icc (0 : ℝ) l → ℂ :=
    fun p ↦ kernelE l d lam Z₀ P p.1.1 p.2.1
  have hK_cont : Continuous K :=
    (contDiff_kernelE hd).continuous.comp (continuous_subtype_val.prodMap continuous_subtype_val)
  have hK_bd : ∃ C : ℝ, ∀ p : Set.Icc (0 : ℝ) l × Set.Icc (0 : ℝ) l, ‖K p‖ ≤ C := by
    obtain ⟨p₀, _, hp₀⟩ := (isCompact_Icc.prod isCompact_Icc :
        IsCompact (Set.Icc 0 l ×ˢ Set.Icc 0 l)).exists_isMaxOn
      ⟨(0, 0), ⟨le_rfl, hl⟩, ⟨le_rfl, hl⟩⟩ (contDiff_kernelE hd).continuous.norm.continuousOn
    exact ⟨‖kernelE l d lam Z₀ P p₀.1 p₀.2‖, fun p ↦ hp₀ (Set.mk_mem_prod p.1.2 p.2.2)⟩
  have hT_tc : (hilbertSchmidtIntegralCLM (kernelEL2 l d lam Z₀ P)).nuclearENorm < ⊤ := by
    rw [← transceiverOp_eq_hilbertSchmidtIntegralCLM hl hd hP]
    exact transceiverOp_nuclearENorm_lt_top l d lam Z₀ P
  have hT_tr : (hilbertSchmidtIntegralCLM (kernelEL2 l d lam Z₀ P)).operatorTrace =
      ∫ x : Set.Icc (0 : ℝ) l, K (x, x) ∂(iccMeasure l) := by
    rw [← transceiverOp_eq_hilbertSchmidtIntegralCLM hl hd hP,
      transceiverOp_operatorTrace_eq_integral_diag hl hd hP, iccMeasure_def]
    exact (MeasureTheory.integral_comap_subtype_Icc_eq_intervalIntegral hl
      (g' := fun r ↦ kernelE l d lam Z₀ P r r) fun _ ↦ rfl).symm
  have hfred := MeasureTheory.fredholmDet_hilbertSchmidtIntegralCLM_eq_tsum hK_cont.measurable
    hK_bd (kernelEL2 l d lam Z₀ P) (coeFn_kernelEL2 hd) hT_tc hT_tr z
  rw [← transceiverOp_eq_hilbertSchmidtIntegralCLM hl hd hP] at hfred
  let KV : Fin m₂ → Fin m₂ → ℂ := fun i j ↦ ∑ k : Fin m₁, ((l / m₁ : ℝ) : ℂ) *
    bivarKernel d lam Z₀ P (antennaNode l m₂ i) (antennaNode l m₂ j) (antennaNode l m₁ k)
  have hnys : txRxNystromDet l d lam Z₀ P m₁ m₂ z = 1 + ∑' n : ℕ,
      (z ^ (n + 1) / ((n + 1).factorial : ℂ)) * txRxQuadMinor l d lam Z₀ P m₁ m₂ (n + 1) := by
    rw [txRxNystromDet_def, Matrix.det_one_add_smul_mul_col_eq_tsum
      (fun _ : Fin m₂ ↦ ((l / m₂ : ℝ) : ℂ)) KV z]; rfl
  rw [hfred, hnys, add_sub_add_left_eq_sub]
  obtain ⟨C₀, hC₀, hKE_bd⟩ :=
    exists_bound_iteratedFDeriv_kernelE (l := l) (lam := lam) (Z₀ := Z₀) (P := P) hl hd 0
  have hsum1 : Summable fun n : ℕ ↦ (z ^ (n + 1) / ((n + 1).factorial : ℂ)) *
      MeasureTheory.kernelDetIntegral K (iccMeasure l) (n + 1) := by
    refine .of_norm ((summable_bornemann_factor (‖z‖ * l * C₀)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_)
    rw [kernelDetIntegral_kernelE_eq_boxIntegral hd (n + 1), norm_mul, norm_div, norm_pow,
      Complex.norm_natCast]
    let μ := Quadrature.boxMeasure (fun _ : Fin (n + 1) ↦ (0 : ℝ)) (fun _ ↦ l)
    have _ : IsFiniteMeasure μ := Quadrature.isFiniteMeasure_boxMeasure _ _
    have hbox_mem : ∀ᵐ x : Fin (n + 1) → ℝ ∂μ,
        x ∈ Set.pi Set.univ fun _ : Fin (n + 1) ↦ Set.Icc 0 l := by
      rw [show μ = volume.restrict (Set.pi Set.univ fun _ : Fin (n + 1) ↦ Set.Icc 0 l) from
        Quadrature.boxMeasure_eq_volume_restrict _ _]
      exact ae_restrict_mem (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
    have hpt : ∀ᵐ x : Fin (n + 1) → ℝ ∂μ,
        ‖kernelEDetIntegrand l d lam Z₀ P (n + 1) x‖ ≤
          ((n + 1 : ℕ) : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) * C₀ ^ (n + 1) :=
      hbox_mem.mono fun x hx ↦ by
        rw [kernelEDetIntegrand_def]
        exact Matrix.norm_det_le_rpow_of_le hC₀ fun i j ↦ by
          simpa [norm_iteratedFDeriv_zero] using
            hKE_bd (x i) (hx i (Set.mem_univ i)) (x j) (hx j (Set.mem_univ j))
    have hint_le : ‖∫ x : Fin (n + 1) → ℝ, kernelEDetIntegrand l d lam Z₀ P (n + 1) x ∂μ‖ ≤
        ((n + 1 : ℕ) : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) * C₀ ^ (n + 1) * l ^ (n + 1) := by
      have h1 := MeasureTheory.norm_integral_le_of_norm_le_const hpt
      have hvol : μ.real Set.univ = l ^ (n + 1) := by
        simpa [μ, sub_zero, Finset.prod_const, Finset.card_fin] using
          Quadrature.boxMeasure_real_univ (N := n + 1) (a := fun _ ↦ 0) (b := fun _ ↦ l)
            fun _ ↦ hl
      rwa [hvol] at h1
    have hrpow_le : (n + 1 : ℝ) ^ ((n + 1 : ℝ) / 2) ≤ (n + 1 : ℝ) ^ ((n + 1 : ℝ) / 2 + 1) := by
      rw [Real.rpow_add (by positivity), Real.rpow_one]
      exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast Nat.succ_pos n)
    calc (‖z‖ ^ (n + 1) / ((n + 1).factorial : ℝ)) *
          ‖∫ x : Fin (n + 1) → ℝ, kernelEDetIntegrand l d lam Z₀ P (n + 1) x ∂μ‖
        ≤ (‖z‖ ^ (n + 1) / ((n + 1).factorial : ℝ)) *
            ((n + 1 : ℝ) ^ ((n + 1 : ℝ) / 2) * C₀ ^ (n + 1) * l ^ (n + 1)) := by
          gcongr; exact_mod_cast hint_le
      _ ≤ (‖z‖ ^ (n + 1) / ((n + 1).factorial : ℝ)) *
            ((n + 1 : ℝ) ^ ((n + 1 : ℝ) / 2 + 1) * C₀ ^ (n + 1) * l ^ (n + 1)) := by gcongr
      _ = ((n + 1 : ℝ) ^ ((n + 1 : ℝ) / 2 + 1) / ((n + 1).factorial : ℝ)) *
            (‖z‖ * l * C₀) ^ (n + 1) := by rw [mul_pow, mul_pow]; ring
  have hsum2 : Summable fun n : ℕ ↦ (z ^ (n + 1) / ((n + 1).factorial : ℂ)) *
      txRxQuadMinor l d lam Z₀ P m₁ m₂ (n + 1) := by
    refine summable_of_ne_finset_zero (s := Finset.range m₂) fun n hn ↦ ?_
    rw [Finset.mem_range, not_lt] at hn
    have hzero : txRxQuadMinor l d lam Z₀ P m₁ m₂ (n + 1) = 0 := by
      rw [txRxQuadMinor_def]; refine Finset.sum_eq_zero fun f _ ↦ ?_
      have hnot : ¬ Function.Injective f := fun hinj ↦ by
        have hle := Fintype.card_le_of_injective f hinj; simp at hle; omega
      rw [Function.Injective] at hnot; push Not at hnot; obtain ⟨a, b, hfab, hab⟩ := hnot
      rw [txDiscretizedMinor_def,
        Matrix.det_zero_of_row_eq hab (funext fun c ↦ by simp [hfab]), mul_zero]
    rw [hzero, mul_zero]
  rw [← hsum1.tsum_sub hsum2]
  refine tsum_congr fun n ↦ ?_
  rw [kernelDetIntegral_kernelE_eq_boxIntegral hd (n + 1),
    ← integral_bivarDetBoxIntegrand_eq hl hd (n + 1), ← mul_sub]

/-- **Eq. (`equ_m1_unequal_m2`)**: `2n`-variable composite midpoint + Hadamard $C^2$ quadrature
error bound for `bivarDetBoxIntegrand` and `txRxQuadMinor` on `[0, l]^{2n}`, valid uniformly for
all `m₁, m₂ ≥ 1`. -/
theorem norm_integral_bivarDetBoxIntegrand_sub_txRxQuadMinor_le
    {l d lam Z₀ P B : ℝ} (hl : 0 ≤ l) (hd : d ≠ 0) (hB : 0 ≤ B)
    (hbound : ∀ k ≤ 2, ∀ u ∈ Set.Icc 0 l, ∀ v ∈ Set.Icc 0 l, ∀ w ∈ Set.Icc 0 l,
      ‖iteratedFDeriv ℝ k
        (fun q : ℝ × ℝ × ℝ ↦ bivarKernel d lam Z₀ P q.1 q.2.1 q.2.2) (u, v, w)‖ ≤ B)
    (n : ℕ) {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) :
    ‖(∫ w : Fin (n + n) → ℝ, bivarDetBoxIntegrand d lam Z₀ P n w
        ∂Quadrature.boxMeasure (fun _ ↦ 0) (fun _ ↦ l)) -
      txRxQuadMinor l d lam Z₀ P m₁ m₂ n‖ ≤
      l ^ (2 * n + 2) * (n : ℝ) ^ ((n : ℝ) / 2 + 1) * B ^ n /
        (3 * ((min m₁ m₂ : ℕ) : ℝ) ^ 2) := by
  let G3 : ℝ × ℝ × ℝ → ℂ := fun q ↦ bivarKernel d lam Z₀ P q.1 q.2.1 q.2.2
  have hG3_3 : ContDiff ℝ 3 G3 := (contDiff_bivarKernel hd).of_le (by simp)
  have hG3_2 : ContDiff ℝ 2 G3 := hG3_3.of_le (by norm_num)
  have hDG3_2 : ContDiff ℝ 2 (fderiv ℝ G3) := hG3_3.fderiv_right (m := 2) (by norm_num)
  let e₁ : ℝ × ℝ × ℝ := (1, 0, 0)
  let e₂ : ℝ × ℝ × ℝ := (0, 1, 0)
  let e₃ : ℝ × ℝ × ℝ := (0, 0, 1)
  have he₁ : ‖e₁‖ = 1 := by simp [e₁, Prod.norm_def]
  have he₂ : ‖e₂‖ = 1 := by simp [e₂, Prod.norm_def]
  have he₃ : ‖e₃‖ = 1 := by simp [e₃, Prod.norm_def]
  let g := bivarKernel d lam Z₀ P
  let g₁₀₀ (u v w : ℝ) := fderiv ℝ G3 (u, v, w) e₁
  let g₀₁₀ (u v w : ℝ) := fderiv ℝ G3 (u, v, w) e₂
  let g₀₀₁ (u v w : ℝ) := fderiv ℝ G3 (u, v, w) e₃
  let g₂₀₀ (u v w : ℝ) := fderiv ℝ (fun q ↦ fderiv ℝ G3 q e₁) (u, v, w) e₁
  let g₁₁₀ (u v w : ℝ) := fderiv ℝ (fun q ↦ fderiv ℝ G3 q e₁) (u, v, w) e₂
  let g₀₂₀ (u v w : ℝ) := fderiv ℝ (fun q ↦ fderiv ℝ G3 q e₂) (u, v, w) e₂
  let g₀₀₂ (u v w : ℝ) := fderiv ℝ (fun q ↦ fderiv ℝ G3 q e₃) (u, v, w) e₃
  have hG3_diff : Differentiable ℝ G3 := hG3_2.differentiable (by norm_num)
  have hD_diff (e : ℝ × ℝ × ℝ) : Differentiable ℝ (fun q ↦ fderiv ℝ G3 q e) :=
    ((hDG3_2.of_le (by norm_num)).clm_apply contDiff_const).differentiable one_ne_zero
  have h110_col : ∀ u ∈ (Set.univ : Set ℝ), ∀ v ∈ (Set.univ : Set ℝ), ∀ w ∈ (Set.univ : Set ℝ),
      HasDerivAt (fun z ↦ g₀₁₀ z v w) (g₁₁₀ u v w) u := fun u _ v _ w _ ↦ by
    have hd0 := hasDerivAt_tri_fst (hD_diff e₂) u v w
    have hsymm : fderiv ℝ (fun q ↦ fderiv ℝ G3 q e₂) (u, v, w) e₁ = g₁₁₀ u v w := by
      rw [fderiv_apply_eq_snd_fderiv hG3_2 e₂ e₁ (u, v, w),
        (hG3_2.contDiffAt.isSymmSndFDerivAt (by simp)).eq e₁ e₂]
      exact (fderiv_apply_eq_snd_fderiv hG3_2 e₁ e₂ (u, v, w)).symm
    rwa [hsymm] at hd0
  have hcont₁₀₀ : ∀ w ∈ (Set.univ : Set ℝ),
      ContinuousOn (fun p : ℝ × ℝ ↦ g₁₀₀ p.1 p.2 w) (Set.univ ×ˢ Set.univ) := fun w _ ↦
    ((hD_diff e₁).continuous.comp
      (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))).continuousOn
  have hcont₁₁₀ : ∀ w ∈ (Set.univ : Set ℝ),
      ContinuousOn (fun p : ℝ × ℝ ↦ g₁₁₀ p.1 p.2 w) (Set.univ ×ˢ Set.univ) := fun w _ ↦
    (((hDG3_2.clm_apply contDiff_const).fderiv_right (m := 0)
      (by norm_num)).continuous.clm_apply continuous_const).comp_continuousOn
      (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).continuousOn
  have hg_bd : ∀ u ∈ Set.Icc 0 l, ∀ v ∈ Set.Icc 0 l, ∀ w ∈ Set.Icc 0 l, ‖g u v w‖ ≤ B :=
    fun u hu v hv w hw ↦
      (norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := G3) (x := (u, v, w))).symm.trans_le
        (hbound 0 (by omega) u hu v hv w hw)
  have hd1_bd (e : ℝ × ℝ × ℝ) (he : ‖e‖ = 1) : ∀ u ∈ Set.Icc 0 l, ∀ v ∈ Set.Icc 0 l,
      ∀ w ∈ Set.Icc 0 l, ‖fderiv ℝ G3 (u, v, w) e‖ ≤ B := fun u hu v hv w hw ↦
    ((ContinuousLinearMap.le_opNorm _ _).trans_eq
      (by rw [he, mul_one, norm_iteratedFDeriv_one])).trans (hbound 1 (by omega) u hu v hv w hw)
  have hd2_bd (e₁' e₂' : ℝ × ℝ × ℝ) (he₁' : ‖e₁'‖ = 1) (he₂' : ‖e₂'‖ = 1) : ∀ u ∈ Set.Icc 0 l,
      ∀ v ∈ Set.Icc 0 l, ∀ w ∈ Set.Icc 0 l,
      ‖fderiv ℝ (fun q ↦ fderiv ℝ G3 q e₁') (u, v, w) e₂'‖ ≤ B := fun u hu v hv w hw ↦
    (norm_snd_fderiv_le_iteratedFDeriv_two hG3_2 he₁' he₂' (u, v, w)).trans
      (hbound 2 le_rfl u hu v hv w hw)
  have hslice (i : Fin (n + n)) (z : Fin (n + n) → ℝ) :
      ContDiffOn ℝ 2 (fun t ↦ bivarDetBoxIntegrand d lam Z₀ P n (Function.update z i t))
        (Set.Icc 0 l) := by
    have hupd : ContDiff ℝ 2 (fun t : ℝ ↦ Function.update z i t) := by
      rw [contDiff_pi]; intro j; by_cases hj : j = i
      · subst hj; simp only [Function.update_self]; exact contDiff_id
      · simp only [Function.update_of_ne hj]; exact contDiff_const
    exact (((contDiff_bivarDetBoxIntegrand hd n).of_le (by simp)).comp hupd).contDiffOn
  have hderiv2 (i : Fin (n + n)) (z : Fin (n + n) → ℝ)
      (hz : z ∈ Set.pi Set.univ fun _ : Fin (n + n) ↦ Set.Icc 0 l)
      (t : ℝ) (ht : t ∈ Set.Ioo 0 l) :
      ‖iteratedDeriv 2 (fun u ↦ bivarDetBoxIntegrand d lam Z₀ P n (Function.update z i u)) t‖ ≤
        4 * (n : ℝ) ^ ((n : ℝ) / 2) * B ^ n := by
    let x : Fin n → ℝ := fun a ↦ z (Fin.castAdd n a)
    let s : Fin n → ℝ := fun a ↦ z (Fin.natAdd n a)
    have hx_mem : ∀ a, x a ∈ Set.Icc 0 l := fun a ↦ hz (Fin.castAdd n a) (Set.mem_univ _)
    have hs_mem : ∀ a, s a ∈ Set.Icc 0 l := fun a ↦ hz (Fin.natAdd n a) (Set.mem_univ _)
    by_cases hi : (i : ℕ) < n
    · let r : Fin n := ⟨i.1, hi⟩
      have hi_eq : i = Fin.castAdd n r := Fin.ext rfl
      have hfn : (fun u ↦ bivarDetBoxIntegrand d lam Z₀ P n (Function.update z i u)) =
          fun u ↦ (Matrix.of fun a b ↦
            g (Function.update x r u a) (Function.update x r u b) (s a)).det := by
        ext u; rw [bivarDetBoxIntegrand_def, bivarDetIntegrand_def]; congr 2; ext a b
        have hc (a : Fin n) :
            Function.update z i u (Fin.castAdd n a) = Function.update x r u a := by
          rw [hi_eq]; by_cases har : a = r
          · subst har; simp [x]
          · rw [Function.update_of_ne har,
              Function.update_of_ne fun h ↦ har (Fin.ext (by simpa using congrArg Fin.val h))]
        have hs' : Function.update z i u (Fin.natAdd n a) = s a := by
          rw [hi_eq, Function.update_of_ne]; intro h
          have hval := congrArg Fin.val h; simp at hval; omega
        rw [hc a, hc b, hs']
      have hd1 (u : ℝ) : HasDerivAt
          (fun w ↦ bivarDetBoxIntegrand d lam Z₀ P n (Function.update z i w))
          (Matrix.updateKernelRowColDeriv (fun a u v ↦ g u v (s a))
            (fun a u v ↦ g₁₀₀ u v (s a)) (fun a u v ↦ g₀₁₀ u v (s a)) x r u) u := by
        rw [hfn]
        exact Matrix.hasDerivAt_det_bivarUpdateX g g₁₀₀ g₀₁₀ isOpen_univ subset_rfl r
          (fun u _ v _ w _ ↦ hasDerivAt_tri_fst hG3_diff u v w)
          (fun u _ v _ w _ ↦ hasDerivAt_tri_snd hG3_diff u v w)
          hcont₁₀₀ (fun _ _ ↦ trivial) (fun _ ↦ trivial) trivial
      have hd2 : HasDerivAt
          (Matrix.updateKernelRowColDeriv (fun a u v ↦ g u v (s a))
            (fun a u v ↦ g₁₀₀ u v (s a)) (fun a u v ↦ g₀₁₀ u v (s a)) x r)
          (Matrix.updateKernelRowColSecondDeriv (fun a u v ↦ g u v (s a))
            (fun a u v ↦ g₁₀₀ u v (s a)) (fun a u v ↦ g₀₁₀ u v (s a))
            (fun a u v ↦ g₂₀₀ u v (s a)) (fun a u v ↦ g₁₁₀ u v (s a))
            (fun a u v ↦ g₀₂₀ u v (s a)) x r t) t :=
        Matrix.hasDerivAt_second_det_bivarUpdateX g g₁₀₀ g₀₁₀ g₂₀₀ g₁₁₀ g₀₂₀ isOpen_univ
          subset_rfl r (fun u _ v _ w _ ↦ hasDerivAt_tri_fst hG3_diff u v w)
          (fun u _ v _ w _ ↦ hasDerivAt_tri_snd hG3_diff u v w)
          (fun u _ v _ w _ ↦ hasDerivAt_tri_fst (hD_diff e₁) u v w)
          (fun u _ v _ w _ ↦ hasDerivAt_tri_snd (hD_diff e₁) u v w)
          h110_col (fun u _ v _ w _ ↦ hasDerivAt_tri_snd (hD_diff e₂) u v w)
          hcont₁₁₀ (fun _ _ ↦ trivial) (fun _ ↦ trivial) trivial
      rw [iteratedDeriv_succ, iteratedDeriv_one,
        show deriv (fun w ↦ bivarDetBoxIntegrand d lam Z₀ P n (Function.update z i w)) =
          Matrix.updateKernelRowColDeriv (fun a u v ↦ g u v (s a))
            (fun a u v ↦ g₁₀₀ u v (s a)) (fun a u v ↦ g₀₁₀ u v (s a)) x r from
          funext fun u ↦ (hd1 u).deriv, hd2.deriv]
      exact Matrix.norm_det_bivarUpdateX_secondDeriv_le g g₁₀₀ g₀₁₀ g₂₀₀ g₁₁₀ g₀₂₀ r
        (fun a _ ↦ hx_mem a) hs_mem (Set.Ioo_subset_Icc_self ht) hB hg_bd
        (hd1_bd e₁ he₁) (hd1_bd e₂ he₂)
        (hd2_bd e₁ e₁ he₁ he₁) (hd2_bd e₁ e₂ he₁ he₂) (hd2_bd e₂ e₂ he₂ he₂)
    · let r : Fin n := ⟨i.1 - n, by omega⟩
      have hi_eq : i = Fin.natAdd n r := Fin.ext (by dsimp [r]; omega)
      have hfn : (fun u ↦ bivarDetBoxIntegrand d lam Z₀ P n (Function.update z i u)) =
          fun u ↦ (Matrix.of fun a b ↦ g (x a) (x b) (Function.update s r u a)).det := by
        ext u; rw [bivarDetBoxIntegrand_def, bivarDetIntegrand_def]; congr 2; ext a b
        have hc (c : Fin n) : Function.update z i u (Fin.castAdd n c) = x c := by
          rw [hi_eq, Function.update_of_ne]; intro h
          have hval := congrArg Fin.val h; simp at hval; omega
        have hs' : Function.update z i u (Fin.natAdd n a) = Function.update s r u a := by
          rw [hi_eq]; by_cases har : a = r
          · subst har; simp [s]
          · rw [Function.update_of_ne har, Function.update_of_ne fun h ↦
              har (Fin.ext (by have hv := congrArg Fin.val h; simp at hv; omega))]
        rw [hc a, hc b, hs']
      have hd1 (u : ℝ) : HasDerivAt
          (fun w ↦ bivarDetBoxIntegrand d lam Z₀ P n (Function.update z i w))
          (((Matrix.of fun a b ↦ g (x a) (x b) (s a)).updateRow r
            (fun b ↦ g₀₀₁ (x r) (x b) u)).det) u := by
        rw [hfn]
        exact Matrix.hasDerivAt_det_bivarUpdateS (S := Set.univ) (U := Set.univ) g g₀₀₁ r
          (fun u _ v _ w _ ↦ hasDerivAt_tri_thd hG3_diff u v w) (fun _ ↦ trivial) trivial
      have hd2 : HasDerivAt
          (fun u ↦ ((Matrix.of fun a b ↦ g (x a) (x b) (s a)).updateRow r
            (fun b ↦ g₀₀₁ (x r) (x b) u)).det)
          (((Matrix.of fun a b ↦ g (x a) (x b) (s a)).updateRow r
            (fun b ↦ g₀₀₂ (x r) (x b) t)).det) t :=
        Matrix.hasDerivAt_second_det_bivarUpdateS (S := Set.univ) (U := Set.univ) g g₀₀₁ g₀₀₂ r
          (fun u _ v _ w _ ↦ hasDerivAt_tri_thd (hD_diff e₃) u v w) (fun _ ↦ trivial) trivial
      rw [iteratedDeriv_succ, iteratedDeriv_one,
        show deriv (fun w ↦ bivarDetBoxIntegrand d lam Z₀ P n (Function.update z i w)) =
          fun u ↦ ((Matrix.of fun a b ↦ g (x a) (x b) (s a)).updateRow r
            (fun b ↦ g₀₀₁ (x r) (x b) u)).det from
          funext fun u ↦ (hd1 u).deriv, hd2.deriv]
      have hnorm := Matrix.norm_det_bivarUpdateS_secondDeriv_le g g₀₀₂ r hx_mem
        (fun a _ ↦ hs_mem a) (Set.Ioo_subset_Icc_self ht) hB hg_bd (hd2_bd e₃ e₃ he₃ he₃)
      have hnn : 0 ≤ (n : ℝ) ^ ((n : ℝ) / 2) * B ^ n := by positivity
      linarith
  let mGrid : Fin (n + n) → ℕ := Fin.append (fun _ : Fin n ↦ m₂) (fun _ : Fin n ↦ m₁)
  have hmGrid_ge : ∀ i : Fin (n + n), 1 ≤ mGrid i := fun i ↦ by
    dsimp only [mGrid]; by_cases hi : (i : ℕ) < n
    · rw [show i = Fin.castAdd n ⟨i.1, hi⟩ from Fin.ext rfl, Fin.append_left]; exact hm₂
    · rw [show i = Fin.natAdd n ⟨i.1 - n, by omega⟩ from Fin.ext (by dsimp; omega),
        Fin.append_right]; exact hm₁
  have hmGrid_min : ∀ i : Fin (n + n), min m₁ m₂ ≤ mGrid i := fun i ↦ by
    dsimp only [mGrid]; by_cases hi : (i : ℕ) < n
    · rw [show i = Fin.castAdd n ⟨i.1, hi⟩ from Fin.ext rfl, Fin.append_left]
      exact min_le_right m₁ m₂
    · rw [show i = Fin.natAdd n ⟨i.1 - n, by omega⟩ from Fin.ext (by dsimp; omega),
        Fin.append_right]; exact min_le_left m₁ m₂
  have hquad := Quadrature.norm_integral_sub_productMidpointSum_cube_le
    (N := n + n) (f := bivarDetBoxIntegrand d lam Z₀ P n) (a₀ := 0) (b₀ := l)
    (m := mGrid) (M := fun _ ↦ 4 * (n : ℝ) ^ ((n : ℝ) / 2) * B ^ n) hl hmGrid_ge
    (contDiff_bivarDetBoxIntegrand hd n).continuous.continuousOn
    (fun i z _ ↦ hslice i z) hderiv2
  rw [← txRxQuadMinor_eq_productMidpointSum] at hquad
  refine hquad.trans ?_
  by_cases hn : n = 0
  · subst hn; simp
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
    have hmin_pos : (0 : ℝ) < ((min m₁ m₂ : ℕ) : ℝ) := Nat.cast_pos.2 (lt_min hm₁ hm₂)
    calc ∑ i : Fin (n + n), (l - 0) ^ (n + n + 2) *
            (4 * (n : ℝ) ^ ((n : ℝ) / 2) * B ^ n) / (24 * (mGrid i : ℝ) ^ 2)
        ≤ ∑ _i : Fin (n + n), (l - 0) ^ (n + n + 2) *
            (4 * (n : ℝ) ^ ((n : ℝ) / 2) * B ^ n) / (24 * ((min m₁ m₂ : ℕ) : ℝ) ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ by gcongr; exact hmGrid_min i
      _ = l ^ (2 * n + 2) * (n : ℝ) ^ ((n : ℝ) / 2 + 1) * B ^ n /
            (3 * ((min m₁ m₂ : ℕ) : ℝ) ^ 2) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, sub_zero,
            show n + n + 2 = 2 * n + 2 by omega, Real.rpow_add hn_pos, Real.rpow_one]
          push_cast; ring

/-- Existence of a uniform $C^2$ bound `B ≥ 0` on `bivarKernel` yielding the $O((\min(m_1,
m_2))^{-2})$ `2n`-variable quadrature bound for `bivarDetBoxIntegrand` and `txRxQuadMinor`. -/
theorem exists_bivarDet_quadrature_bound {l d lam Z₀ P : ℝ} (hl : 0 ≤ l) (hd : d ≠ 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n m₁ m₂ : ℕ, 1 ≤ m₁ → 1 ≤ m₂ →
      ‖(∫ w : Fin (n + n) → ℝ, bivarDetBoxIntegrand d lam Z₀ P n w
          ∂Quadrature.boxMeasure (fun _ ↦ 0) (fun _ ↦ l)) -
        txRxQuadMinor l d lam Z₀ P m₁ m₂ n‖ ≤
        l ^ (2 * n + 2) * (n : ℝ) ^ ((n : ℝ) / 2 + 1) * B ^ n /
          (3 * ((min m₁ m₂ : ℕ) : ℝ) ^ 2) := by
  let G3 : ℝ × ℝ × ℝ → ℂ := fun q ↦ bivarKernel d lam Z₀ P q.1 q.2.1 q.2.2
  have hG3 : ContDiff ℝ 2 G3 := (contDiff_bivarKernel hd).of_le (by simp)
  have hK_compact : IsCompact (Set.Icc 0 l ×ˢ (Set.Icc 0 l ×ˢ Set.Icc 0 l)) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hK_ne : (Set.Icc 0 l ×ˢ (Set.Icc 0 l ×ˢ Set.Icc 0 l)).Nonempty :=
    ⟨(0, 0, 0), ⟨le_rfl, hl⟩, ⟨le_rfl, hl⟩, ⟨le_rfl, hl⟩⟩
  have hbd_k (k : ℕ) (hk : k ≤ 2) : ∃ Bk : ℝ, 0 ≤ Bk ∧
      ∀ u ∈ Set.Icc 0 l, ∀ v ∈ Set.Icc 0 l, ∀ w ∈ Set.Icc 0 l,
        ‖iteratedFDeriv ℝ k G3 (u, v, w)‖ ≤ Bk := by
    obtain ⟨q₀, _, hq₀⟩ := hK_compact.exists_isMaxOn hK_ne
      ((hG3.continuous_iteratedFDeriv (by exact_mod_cast hk)).norm.continuousOn)
    exact ⟨‖iteratedFDeriv ℝ k G3 q₀‖, norm_nonneg _, fun u hu v hv w hw ↦ hq₀ ⟨hu, hv, hw⟩⟩
  obtain ⟨B₀, hB₀, h0⟩ := hbd_k 0 (by omega)
  obtain ⟨B₁, _, h1⟩ := hbd_k 1 (by omega)
  obtain ⟨B₂, _, h2⟩ := hbd_k 2 le_rfl
  refine ⟨max B₀ (max B₁ B₂), le_trans hB₀ (le_max_left _ _), fun n m₁ m₂ hm₁ hm₂ ↦ ?_⟩
  refine norm_integral_bivarDetBoxIntegrand_sub_txRxQuadMinor_le hl hd
    (le_trans hB₀ (le_max_left _ _)) (fun k hk u hu v hv w hw ↦ ?_) n hm₁ hm₂
  interval_cases k
  · exact (h0 u hu v hv w hw).trans (le_max_left _ _)
  · exact (h1 u hu v hv w hw).trans (le_trans (le_max_left _ _) (le_max_right _ _))
  · exact (h2 u hu v hv w hw).trans (le_trans (le_max_right _ _) (le_max_right _ _))

end Lemma5BuildingBlocks

/-! ### 4. Lemma 5 and Theorem 2 -/

section Lemma5AndTheorem2

/-- **Lemma 5**: quantitative $O((\min(m_1, m_2))^{-2})$ bound on $|I_2 - I_0''|$ valid for all
$m_1, m_2 \ge 1$. -/
theorem abs_txRxDiscreteMutualInfo_sub_txRxIntermediateMutualInfo_le
    {l d lam Z₀ P n₀ : ℝ} (hl : 0 < l) (hd : 0 < d) (hlam : 0 < lam)
    (hZ₀ : 0 < Z₀) (hP : 0 ≤ P) (hn₀ : 0 < n₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m₁ m₂ : ℕ, 1 ≤ m₁ → 1 ≤ m₂ →
      |txRxDiscreteMutualInfo l d lam Z₀ P n₀ m₁ m₂ -
        txRxIntermediateMutualInfo l d lam Z₀ P n₀ m₁ m₂| ≤
        C / ((min m₁ m₂ : ℕ) : ℝ) ^ 2 := by
  obtain ⟨c_low, _, hc_bd⟩ := exists_pos_le_div_txRxNoisePower hl hd hlam hZ₀ hn₀
  obtain ⟨B, hB, hquad⟩ := exists_bivarDet_quadrature_bound (d := d) (lam := lam)
    (Z₀ := Z₀) (P := P) hl.le hd.ne'
  let z_max : ℝ := 2 / c_low
  let C : ℝ := (1 / 3) * ∑' n : ℕ, (z_max ^ (n + 1) / ((n + 1).factorial : ℝ)) *
    (l ^ (2 * (n + 1) + 2) * (n + 1 : ℝ) ^ ((n + 1 : ℝ) / 2 + 1) * B ^ (n + 1))
  have hsum := summable_bornemann_bound_bivar z_max l B
  refine ⟨C, mul_nonneg (by norm_num) (tsum_nonneg fun _ ↦ by positivity),
    fun m₁ m₂ hm₁ hm₂ ↦ ?_⟩
  let z₂ : ℝ := 2 * (m₁ : ℝ) * (m₂ : ℝ) / (l ^ 2 * txRxNoisePower l d lam Z₀ n₀ m₁ m₂)
  have hn₂ := txRxNoisePower_pos hl hd hlam hZ₀ hn₀ hm₁ hm₂
  have hz₂_nonneg : 0 ≤ z₂ := by positivity
  have hz₂_le : z₂ ≤ z_max := (hc_bd m₁ m₂ hm₁ hm₂).2
  let a : ℝ := (txRxNystromDet l d lam Z₀ P m₁ m₂ (z₂ : ℂ)).re
  let b : ℝ := (((z₂ : ℂ) • transceiverOp l d lam Z₀ P).fredholmDet).re
  have hlog : |txRxDiscreteMutualInfo l d lam Z₀ P n₀ m₁ m₂ -
      txRxIntermediateMutualInfo l d lam Z₀ P n₀ m₁ m₂| ≤ |a - b| := by
    rw [txRxDiscreteMutualInfo_eq_log_re_txRxNystromDet hl hd hlam hZ₀ hn₀ hm₁ hm₂,
      txRxIntermediateMutualInfo_def]
    exact abs_log_sub_log_le_of_one_le
      (one_le_re_txRxNystromDet hl hd hlam hZ₀ hP hn₀ hm₁ hm₂)
      (one_le_re_fredholmDet_smul_transceiverOp hz₂_nonneg).1
  have hdet_diff : |a - b| ≤
      ‖((z₂ : ℂ) • transceiverOp l d lam Z₀ P).fredholmDet -
        txRxNystromDet l d lam Z₀ P m₁ m₂ (z₂ : ℂ)‖ := by
    rw [abs_sub_comm]
    simpa [a, b] using Complex.abs_re_le_norm
      (((z₂ : ℂ) • transceiverOp l d lam Z₀ P).fredholmDet -
        txRxNystromDet l d lam Z₀ P m₁ m₂ (z₂ : ℂ))
  let term : ℕ → ℂ := fun n ↦ ((z₂ : ℂ) ^ (n + 1) / ((n + 1).factorial : ℂ)) *
    ((∫ w : Fin ((n + 1) + (n + 1)) → ℝ, bivarDetBoxIntegrand d lam Z₀ P (n + 1) w
        ∂Quadrature.boxMeasure (fun _ ↦ 0) (fun _ ↦ l)) -
      txRxQuadMinor l d lam Z₀ P m₁ m₂ (n + 1))
  let maj : ℕ → ℝ := fun n ↦ (1 / (3 * ((min m₁ m₂ : ℕ) : ℝ) ^ 2)) *
    ((z_max ^ (n + 1) / ((n + 1).factorial : ℝ)) *
      (l ^ (2 * (n + 1) + 2) * (n + 1 : ℝ) ^ ((n + 1 : ℝ) / 2 + 1) * B ^ (n + 1)))
  have hterm_le (n : ℕ) : ‖term n‖ ≤ maj n := by
    dsimp only [term, maj]
    rw [norm_mul, norm_div, norm_pow, Complex.norm_of_nonneg hz₂_nonneg, Complex.norm_natCast]
    have hq := hquad (n + 1) m₁ m₂ hm₁ hm₂
    simp only [Nat.cast_add, Nat.cast_one] at hq
    refine (mul_le_mul
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ hz₂_nonneg hz₂_le _) (by positivity))
      hq (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hmaj_sum : Summable maj := hsum.mul_left (1 / (3 * ((min m₁ m₂ : ℕ) : ℝ) ^ 2))
  have hterm_sum : Summable (fun n ↦ ‖term n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hmaj_sum
  have htsum_bd : ‖∑' n : ℕ, term n‖ ≤ C / ((min m₁ m₂ : ℕ) : ℝ) ^ 2 :=
    (norm_tsum_le_tsum_norm hterm_sum).trans <|
      (hterm_sum.tsum_le_tsum hterm_le hmaj_sum).trans_eq <|
        (tsum_mul_left).trans (by dsimp [C]; ring)
  rw [fredholmDet_sub_txRxNystromDet_eq_tsum hl.le hd.ne' hP m₁ m₂ (z₂ : ℂ)] at hdet_diff
  exact hlog.trans (hdet_diff.trans htsum_bd)

/-- Convergence `I_2 - I_0'' → 0` as `(m₁, m₂) → (∞, ∞)`. -/
theorem tendsto_txRxDiscreteMutualInfo_sub_txRxIntermediateMutualInfo
    {l d lam Z₀ P n₀ : ℝ} (hl : 0 < l) (hd : 0 < d) (hlam : 0 < lam)
    (hZ₀ : 0 < Z₀) (hP : 0 ≤ P) (hn₀ : 0 < n₀) :
    Tendsto (fun p : ℕ × ℕ ↦ txRxDiscreteMutualInfo l d lam Z₀ P n₀ p.1 p.2 -
        txRxIntermediateMutualInfo l d lam Z₀ P n₀ p.1 p.2)
      (atTop ×ˢ atTop) (𝓝 0) := by
  obtain ⟨C, _, hbd⟩ :=
    abs_txRxDiscreteMutualInfo_sub_txRxIntermediateMutualInfo_le hl hd hlam hZ₀ hP hn₀
  exact tendsto_of_abs_sub_le_min_sq
    (f := fun m₁ m₂ ↦ txRxDiscreteMutualInfo l d lam Z₀ P n₀ m₁ m₂ -
      txRxIntermediateMutualInfo l d lam Z₀ P n₀ m₁ m₂) (L := 0)
    fun m₁ m₂ hm₁ hm₂ ↦ by simpa using hbd m₁ m₂ hm₁ hm₂

/-- **Theorem 2** (convergence rate): for all `m₁, m₂ ≥ 1`, `|I_2 - I_0| ≤ C / (min m₁ m₂)^2`
with `C` independent of `m₁, m₂`. -/
theorem abs_txRxDiscreteMutualInfo_sub_continuousMutualInfo_le
    {l d lam Z₀ P n₀ : ℝ} (hl : 0 < l) (hd : 0 < d) (hlam : 0 < lam)
    (hZ₀ : 0 < Z₀) (hP : 0 ≤ P) (hn₀ : 0 < n₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m₁ m₂ : ℕ, 1 ≤ m₁ → 1 ≤ m₂ →
      |txRxDiscreteMutualInfo l d lam Z₀ P n₀ m₁ m₂ -
        continuousMutualInfo l d lam Z₀ P n₀| ≤ C / ((min m₁ m₂ : ℕ) : ℝ) ^ 2 := by
  obtain ⟨C₅, hC₅, hlem5⟩ :=
    abs_txRxDiscreteMutualInfo_sub_txRxIntermediateMutualInfo_le hl hd hlam hZ₀ hP hn₀
  obtain ⟨C₄, hC₄, hlem4⟩ :=
    abs_txRxIntermediateMutualInfo_sub_continuousMutualInfo_le (P := P) hl hd hlam hZ₀ hn₀
  refine ⟨C₅ + C₄, add_nonneg hC₅ hC₄, fun m₁ m₂ hm₁ hm₂ ↦ ?_⟩
  calc |txRxDiscreteMutualInfo l d lam Z₀ P n₀ m₁ m₂ - continuousMutualInfo l d lam Z₀ P n₀|
      ≤ |txRxDiscreteMutualInfo l d lam Z₀ P n₀ m₁ m₂ -
            txRxIntermediateMutualInfo l d lam Z₀ P n₀ m₁ m₂| +
          |txRxIntermediateMutualInfo l d lam Z₀ P n₀ m₁ m₂ -
            continuousMutualInfo l d lam Z₀ P n₀| := abs_sub_le _ _ _
    _ ≤ C₅ / ((min m₁ m₂ : ℕ) : ℝ) ^ 2 + C₄ / ((min m₁ m₂ : ℕ) : ℝ) ^ 2 :=
        add_le_add (hlem5 m₁ m₂ hm₁ hm₂) (hlem4 m₁ m₂ hm₁ hm₂)
    _ = (C₅ + C₄) / ((min m₁ m₂ : ℕ) : ℝ) ^ 2 := by ring

/-- **Theorem 2** (convergence limit): `I_2 → I_0` as `min m₁ m₂ → ∞`. -/
theorem tendsto_txRxDiscreteMutualInfo
    {l d lam Z₀ P n₀ : ℝ} (hl : 0 < l) (hd : 0 < d) (hlam : 0 < lam)
    (hZ₀ : 0 < Z₀) (hP : 0 ≤ P) (hn₀ : 0 < n₀) :
    Tendsto (fun p : ℕ × ℕ ↦ txRxDiscreteMutualInfo l d lam Z₀ P n₀ p.1 p.2)
      (atTop ×ˢ atTop) (𝓝 (continuousMutualInfo l d lam Z₀ P n₀)) := by
  obtain ⟨C, _, hbd⟩ :=
    abs_txRxDiscreteMutualInfo_sub_continuousMutualInfo_le hl hd hlam hZ₀ hP hn₀
  exact tendsto_of_abs_sub_le_min_sq hbd

end Lemma5AndTheorem2

end Papers.arxiv_2301_08411
