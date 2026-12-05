module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Bildhauer, Martin Fuchs,
   "Splitting-type variational problems with asymmetrical growth conditions", arXiv:2301.01072,
   https://arxiv.org/abs/2301.01072. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01072.Assumptions
public import Papers.arxiv_2301_01072.FirstVariation

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.Separation.Regular
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.DifferenceQuotient
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.DifferenceQuotient
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Difference-Quotient $W^{2,2}_{\mathrm{loc}}$ Regularity of Lipschitz Local Minimizers

Difference-quotient regularity showing that every bounded Lipschitz local minimizer of a strictly
convex $C^2$ splitting-type variational functional on a bounded open set $D \subset \mathbb{R}^n$
belongs to $W^{2,2}_{\mathrm{loc}}(D)$ (hence `IsRegularSobolevFun D u`).

## Main declarations

* `Papers.arxiv_2301_01072.gradient_splittingIntegrand_apply`: coordinate formula
  $(\nabla f(Z))_j = f_j'(Z_j)$ for a splitting integrand $f(Z) = \sum_j f_j(Z_j)$.
* `Papers.arxiv_2301_01072.fderiv_fderiv_splittingIntegrand`: diagonal Hessian formula
  $D^2 f(Z)(A, B) = \sum_j f_j''(Z_j) A_j B_j$.
* `Papers.arxiv_2301_01072.exists_splitting_ellipticity_bounds`: uniform coercivity and
  Lipschitz constants $0 < \lambda \le \Lambda$ for $f_j'$ on $[-K, K]$.
* `Papers.arxiv_2301_01072.isRegularSobolevFun_of_lipschitz_localMinimizer`: every bounded
  Lipschitz local minimizer of $J[w, D]$ satisfies `IsRegularSobolevFun D u`.

## Source correspondence

* `asymmetrical_splitting.tex` (`arXiv:2301.01072v1`):
  - Section 3 (`\label{regular}`, Lemma 3.1 (iii) `\label{regular lem 1}`):
    `isRegularSobolevFun_of_lipschitz_localMinimizer`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2301_01072

section SplittingCalculus

/-- Coordinate formula $(\nabla f(Z))_j = f_j'(Z_j)$ for a $C^2$ splitting integrand
$f(Z) = \sum_{j=1}^n f_j(Z_j)$. -/
theorem gradient_splittingIntegrand_apply {n : ℕ} {f : Fin n → ℝ → ℝ}
    (hf_c2 : ∀ i, ContDiff ℝ 2 (f i)) (Z : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    gradient (splittingIntegrand f) Z j = deriv (f j) (Z j) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hspl : splittingIntegrand f = fun W : E ↦ ∑ i ∈ Finset.univ, f i (W i) :=
    funext fun W ↦ splittingIntegrand_def f W
  have hsum : HasFDerivAt (fun W : E ↦ ∑ i ∈ Finset.univ, f i (W i))
      (∑ i ∈ Finset.univ,
        deriv (f i) (Z i) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) i)) Z := by
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    have hd1 : HasDerivAt (f i) (deriv (f i) (Z i)) (Z i) :=
      ((hf_c2 i).differentiable (by decide) (Z i)).hasDerivAt
    exact hd1.comp_hasFDerivAt Z (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) i).hasFDerivAt
  have hcoord : gradient (splittingIntegrand f) Z j =
      ⟪gradient (splittingIntegrand f) Z, EuclideanSpace.single j 1⟫_ℝ := by
    rw [EuclideanSpace.inner_single_right]; simp
  rw [hcoord, inner_gradient_left, hspl, hsum.fderiv]
  simp [EuclideanSpace.single]

/-- Diagonal Hessian formula $D^2 f(Z)(A, B) = \sum_{j=1}^n f_j''(Z_j) A_j B_j$ for a $C^2$
splitting integrand $f(Z) = \sum_{j=1}^n f_j(Z_j)$. -/
theorem fderiv_fderiv_splittingIntegrand {n : ℕ} {f : Fin n → ℝ → ℝ}
    (hf_c2 : ∀ i, ContDiff ℝ 2 (f i)) (Z A B : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ (splittingIntegrand f)) Z A B =
      ∑ j : Fin n, deriv (deriv (f j)) (Z j) * A j * B j := by
  let E := EuclideanSpace ℝ (Fin n)
  have hf1 : ∀ Y : E, fderiv ℝ (splittingIntegrand f) Y =
      ∑ j : Fin n, deriv (f j) (Y j) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) j) := by
    intro Y
    have hspl : splittingIntegrand f = fun W : E ↦ ∑ j ∈ Finset.univ, f j (W j) :=
      funext fun W ↦ splittingIntegrand_def f W
    have hsum : HasFDerivAt (fun W : E ↦ ∑ j ∈ Finset.univ, f j (W j))
        (∑ j ∈ Finset.univ,
          deriv (f j) (Y j) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) j)) Y := by
      refine HasFDerivAt.fun_sum fun j _ ↦ ?_
      have hd1 : HasDerivAt (f j) (deriv (f j) (Y j)) (Y j) :=
        ((hf_c2 j).differentiable (by decide) (Y j)).hasDerivAt
      exact hd1.comp_hasFDerivAt Y (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) j).hasFDerivAt
    rw [hspl, hsum.fderiv]
  have hfun : fderiv ℝ (splittingIntegrand f) =
      fun Y : E ↦ ∑ j ∈ Finset.univ, deriv (f j) (Y j) •
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) j) := funext hf1
  have hsum2 : HasFDerivAt
      (fun Y : E ↦ ∑ j ∈ Finset.univ, deriv (f j) (Y j) •
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) j))
      (∑ j ∈ Finset.univ,
        (deriv (deriv (f j)) (Z j) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) j)).smulRight
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) j)) Z := by
    refine HasFDerivAt.fun_sum fun j _ ↦ ?_
    have hcj : ContDiff ℝ 1 (deriv (f j)) :=
      ((contDiff_succ_iff_deriv (n := (1 : WithTop ℕ∞))).mp (hf_c2 j)).2.2
    have hd1 : HasDerivAt (deriv (f j)) (deriv (deriv (f j)) (Z j)) (Z j) :=
      (hcj.differentiable one_ne_zero (Z j)).hasDerivAt
    exact (hd1.comp_hasFDerivAt Z
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) j).hasFDerivAt).smul_const
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) j)
  rw [hfun, hsum2.fderiv]
  simp

/-- Uniform coercivity and Lipschitz constants $0 < \lambda \le \Lambda$ for the first and second
derivatives of a strictly convex $C^2$ splitting integrand on $[-K, K]$. -/
theorem exists_splitting_ellipticity_bounds {n : ℕ} {f : Fin n → ℝ → ℝ}
    (hf_c2 : ∀ i, ContDiff ℝ 2 (f i)) (hf_pos : ∀ i t, 0 < deriv (deriv (f i)) t)
    {K : ℝ} (hK : 0 ≤ K) :
    ∃ lam Lam : ℝ, 0 < lam ∧ lam ≤ Lam ∧
      (∀ i, ∀ t ∈ Set.Icc (-K) K, lam ≤ deriv (deriv (f i)) t ∧
        deriv (deriv (f i)) t ≤ Lam) ∧
      (∀ i, ∀ a ∈ Set.Icc (-K) K, ∀ b ∈ Set.Icc (-K) K,
        lam * (b - a) ^ 2 ≤ (deriv (f i) b - deriv (f i) a) * (b - a) ∧
        |deriv (f i) b - deriv (f i) a| ≤ Lam * |b - a|) := by
  have hIcc_ne : (Set.Icc (-K) K).Nonempty := ⟨0, by linarith, by linarith⟩
  have hcomp_bounds : ∀ i : Fin n, ∃ l u : ℝ, 0 < l ∧ l ≤ u ∧
      ∀ t ∈ Set.Icc (-K) K, l ≤ deriv (deriv (f i)) t ∧ deriv (deriv (f i)) t ≤ u := fun i ↦ by
    have hc1 : ContDiff ℝ 1 (deriv (f i)) :=
      ((contDiff_succ_iff_deriv (n := (1 : WithTop ℕ∞))).mp (hf_c2 i)).2.2
    have hc2 : Continuous (deriv (deriv (f i))) := hc1.continuous_deriv le_rfl
    obtain ⟨tmin, htmin_mem, htmin⟩ := isCompact_Icc.exists_isMinOn hIcc_ne hc2.continuousOn
    obtain ⟨tmax, htmax_mem, htmax⟩ := isCompact_Icc.exists_isMaxOn hIcc_ne hc2.continuousOn
    refine ⟨deriv (deriv (f i)) tmin, deriv (deriv (f i)) tmax, hf_pos i tmin,
      htmin htmax_mem, fun t ht ↦ ⟨htmin ht, htmax ht⟩⟩
  have hmv_step : ∀ (lam Lam : ℝ), 0 < lam → lam ≤ Lam →
      (∀ i, ∀ t ∈ Set.Icc (-K) K, lam ≤ deriv (deriv (f i)) t ∧
        deriv (deriv (f i)) t ≤ Lam) →
      ∀ i, ∀ a ∈ Set.Icc (-K) K, ∀ b ∈ Set.Icc (-K) K,
        lam * (b - a) ^ 2 ≤ (deriv (f i) b - deriv (f i) a) * (b - a) ∧
        |deriv (f i) b - deriv (f i) a| ≤ Lam * |b - a| := by
    intro lam Lam hlam hlamLam hbnd i a ha b hb
    have hc1 : ContDiff ℝ 1 (deriv (f i)) :=
      ((contDiff_succ_iff_deriv (n := (1 : WithTop ℕ∞))).mp (hf_c2 i)).2.2
    have hdiff : Differentiable ℝ (deriv (f i)) := hc1.differentiable one_ne_zero
    have hlt_case : ∀ x y : ℝ, x ∈ Set.Icc (-K) K → y ∈ Set.Icc (-K) K → x < y →
        lam * (y - x) ^ 2 ≤ (deriv (f i) y - deriv (f i) x) * (y - x) ∧
        |deriv (f i) y - deriv (f i) x| ≤ Lam * |y - x| := by
      intro x y hx hy hxy
      obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (deriv (f i)) hxy
        hdiff.continuous.continuousOn (fun z _ ↦ hdiff.differentiableAt.differentiableWithinAt)
      have hc_mem : c ∈ Set.Icc (-K) K := ⟨hx.1.trans hc.1.le, hc.2.le.trans hy.2⟩
      have hpos : 0 < y - x := sub_pos.mpr hxy
      have heq : deriv (f i) y - deriv (f i) x = deriv (deriv (f i)) c * (y - x) := by
        have h1 := congrArg (· * (y - x)) hslope
        rw [div_mul_cancel₀ _ hpos.ne'] at h1
        exact h1.symm
      obtain ⟨hlc, huc⟩ := hbnd i c hc_mem
      refine ⟨?_, ?_⟩
      · rw [heq]
        nlinarith [sq_nonneg (y - x)]
      · rw [heq, abs_mul, abs_of_pos (hlam.trans_le hlc)]
        exact mul_le_mul_of_nonneg_right huc (abs_nonneg _)
    rcases lt_trichotomy a b with hab | rfl | hba
    · exact hlt_case a b ha hb hab
    · simp
    · obtain ⟨h1, h2⟩ := hlt_case b a hb ha hba
      refine ⟨?_, ?_⟩
      · have heq1 : (b - a) ^ 2 = (a - b) ^ 2 := by ring
        have heq2 : (deriv (f i) b - deriv (f i) a) * (b - a) =
            (deriv (f i) a - deriv (f i) b) * (a - b) := by ring
        rw [heq1, heq2]
        exact h1
      · rw [abs_sub_comm (deriv (f i) b), abs_sub_comm b a]
        exact h2
  rcases n with _ | m
  · exact ⟨1, 1, zero_lt_one, le_rfl, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  · choose l u hl hlu hlu_spec using hcomp_bounds
    let lam : ℝ := Finset.univ.inf' Finset.univ_nonempty l
    let Lam : ℝ := Finset.univ.sup' Finset.univ_nonempty u
    have hlam : 0 < lam := (Finset.lt_inf'_iff _).2 fun i _ ↦ hl i
    have hlamLam : lam ≤ Lam := by
      have i0 : Fin (m + 1) := 0
      exact (Finset.inf'_le l (Finset.mem_univ i0)).trans
        ((hlu i0).trans (Finset.le_sup' u (Finset.mem_univ i0)))
    have hbnd : ∀ i, ∀ t ∈ Set.Icc (-K) K,
        lam ≤ deriv (deriv (f i)) t ∧ deriv (deriv (f i)) t ≤ Lam := fun i t ht ↦
      ⟨(Finset.inf'_le l (Finset.mem_univ i)).trans (hlu_spec i t ht).1,
        (hlu_spec i t ht).2.trans (Finset.le_sup' u (Finset.mem_univ i))⟩
    exact ⟨lam, Lam, hlam, hlamLam, hbnd, hmv_step lam Lam hlam hlamLam hbnd⟩

end SplittingCalculus

section DifferenceQuotientW22

private lemma exists_w1p_inf_and_two {n : ℕ}
    {D : Opens (EuclideanSpace ℝ (Fin n))}
    (hD_bdd : Bornology.IsBounded (D : Set (EuclideanSpace ℝ (Fin n))))
    {u : W1p volume D 1}
    (hu_linf : MemLp (W1p.value u) ⊤ (volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))))
    {K : ℝ} (hu_grad : ∀ᵐ x ∂volume.restrict (D : Set (EuclideanSpace ℝ (Fin n))),
      ‖W1p.gradient u x‖ ≤ K) :
    (∀ V : Opens (EuclideanSpace ℝ (Fin n)), V ≤ D →
      ∃ uInf : W1p volume V ∞,
        W1p.value uInf =ᵐ[volume.restrict (V : Set (EuclideanSpace ℝ (Fin n)))] W1p.value u ∧
        W1p.gradient uInf =ᵐ[volume.restrict (V : Set (EuclideanSpace ℝ (Fin n)))]
          W1p.gradient u) ∧
    (∃ u2 : W1p volume D 2,
      W1p.value u2 =ᵐ[volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))] W1p.value u ∧
      W1p.gradient u2 =ᵐ[volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))]
        W1p.gradient u) := by
  let E := EuclideanSpace ℝ (Fin n)
  let Ds : Set E := D
  have hfin_D : IsFiniteMeasure (volume.restrict Ds) :=
    isFiniteMeasure_restrict.2 hD_bdd.measure_lt_top.ne
  have hD_grad_top : MemLp (fun x ↦ innerSL ℝ (W1p.gradient u x)) ⊤ (volume.restrict Ds) := by
    refine memLp_top_of_bound
      ((InnerProductSpace.toDual ℝ E).continuous.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable (W1p.gradient u))) K ?_
    filter_upwards [hu_grad] with x hx
    have hnorm : ‖innerSL ℝ (W1p.gradient u x)‖ = ‖W1p.gradient u x‖ :=
      (InnerProductSpace.toDual ℝ E).norm_map (W1p.gradient u x)
    rw [hnorm]
    exact hx
  refine ⟨fun V hVD ↦ ?_, ?_⟩
  · let Vs : Set E := V
    have hmono : volume.restrict Vs ≤ volume.restrict Ds := Measure.restrict_mono hVD le_rfl
    have hweak : HasWeakFDerivOn volume V (W1p.value u) (fun x ↦ innerSL ℝ (W1p.gradient u x)) := by
      have hres := W1p.hasWeakFDerivOn (W1p.restrictL hVD u)
      exact (hres.congr_ae (W1p.value_restrictL_ae hVD u)).congr_ae_deriv (by
        filter_upwards [W1p.gradient_restrictL_ae hVD u] with x hx
        rw [hx])
    obtain ⟨uInf, hval, hgrad⟩ := W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
      (hu_linf.mono_measure hmono) (hD_grad_top.mono_measure hmono) hweak
    refine ⟨uInf, hval, ?_⟩
    filter_upwards [hgrad] with x hx
    rw [hx]
    exact (InnerProductSpace.toDual ℝ E).symm_apply_apply (W1p.gradient u x)
  · obtain ⟨u2, hval, hgrad⟩ := W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn (p := 2)
      (hu_linf.mono_exponent le_top) (hD_grad_top.mono_exponent le_top) (W1p.hasWeakFDerivOn u)
    refine ⟨u2, hval, ?_⟩
    filter_upwards [hgrad] with x hx
    rw [hx]
    exact (InnerProductSpace.toDual ℝ E).symm_apply_apply (W1p.gradient u x)

private lemma eulerLagrange_testFunction_of_grad_bound {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ 2 g)
    {D : Opens (EuclideanSpace ℝ (Fin n))} {u : W1p volume D 1}
    {K : ℝ} (hu_grad : ∀ᵐ x ∂volume.restrict (D : Set (EuclideanSpace ℝ (Fin n))),
      ‖W1p.gradient u x‖ ≤ K)
    (hmin : IsGeneralLocalMinimizer g D u) (φ : 𝓓(D, ℝ)) :
    ∫ x in (D : Set (EuclideanSpace ℝ (Fin n))),
      ⟪gradient g (W1p.gradient u x),
        gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ = 0 := by
  obtain ⟨hmin1, hmin2⟩ := (isGeneralLocalMinimizer_def g D u).mp hmin
  let E := EuclideanSpace ℝ (Fin n)
  let Ds : Set E := D
  let Kφ : Set E := tsupport (φ : E → ℝ)
  have hKc : IsCompact Kφ := φ.hasCompactSupport
  have hKD : Kφ ⊆ Ds := φ.tsupport_subset
  obtain ⟨Mφ, _, _, hgradφ⟩ :=
    (φ.contDiff.of_le (by simp)).exists_abs_le_and_norm_gradient_le φ.hasCompactSupport
  let R : ℝ := max K 0 + Mφ + 1
  have hDg_cont : Continuous (fun Z : E ↦ fderiv ℝ g Z) := hg.continuous_fderiv (by norm_num)
  obtain ⟨Lg, hLg⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn
    hDg_cont.continuousOn
  let L : ℝ := max Lg 1
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let Φ : W1p volume D 1 := W1p.ofTestFunctionₗ volume D 1 φ
  let F : ℝ → ℝ := fun t ↦ ∫ x in Ds, g (W1p.gradient u x + t • gradient (φ : E → ℝ) x)
  have hgrad_pert : ∀ t : ℝ, W1p.gradient (u + t • Φ) =ᵐ[volume.restrict Ds]
      fun x ↦ W1p.gradient u x + t • gradient (φ : E → ℝ) x := fun t ↦ by
    have hlin : W1p.gradient (u + t • Φ) = W1p.gradient u + t • W1p.gradient Φ := by
      simp only [← W1p.gradientL_apply, map_add, map_smul]
    rw [hlin]
    filter_upwards [Lp.coeFn_add (W1p.gradient u) (t • W1p.gradient Φ),
      Lp.coeFn_smul t (W1p.gradient Φ), gradientTestFunctionLp_apply_ae (mu := volume) 1 φ]
      with x h1 h2 h3
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, W1p.gradient_ofTestFunctionₗ, h3]
  have hval_pert : ∀ t : ℝ, ∀ᵐ x ∂volume.restrict Ds,
      x ∉ Kφ → W1p.value u x = W1p.value (u + t • Φ) x := fun t ↦ by
    have hlin : W1p.value (u + t • Φ) = W1p.value u + t • W1p.value Φ := by
      simp only [← W1p.valueL_apply, map_add, map_smul]
    rw [hlin]
    filter_upwards [Lp.coeFn_add (W1p.value u) (t • W1p.value Φ),
      Lp.coeFn_smul t (W1p.value Φ), testFunctionLp_apply_ae (mu := volume) 1 φ]
      with x h1 h2 h3 hxK
    have hφ0 : (φ : E → ℝ) x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hxK).self_of_nhds
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, W1p.value_ofTestFunctionₗ, h3, hφ0,
      smul_zero, add_zero]
  have hbound_diff : ∀ t ∈ Metric.ball (0 : ℝ) 1, ∀ᵐ x ∂volume.restrict Ds,
      ‖g (W1p.gradient u x + t • gradient (φ : E → ℝ) x) - g (W1p.gradient u x)‖ ≤
        Kφ.indicator (fun _ : E ↦ L * Mφ) x := fun t ht ↦ by
    have ht1 : |t| < 1 := by simpa [Real.dist_eq] using ht
    filter_upwards [hu_grad] with x hMux
    by_cases hxK : x ∈ Kφ
    · rw [indicator_of_mem hxK]
      have hseg : ∀ s ∈ segment ℝ (W1p.gradient u x)
          (W1p.gradient u x + t • gradient (φ : E → ℝ) x), ‖fderiv ℝ g s‖ ≤ L := by
        rintro _ ⟨a, b, ha, hb, hab, rfl⟩
        have hnorm_s :
            ‖a • W1p.gradient u x + b • (W1p.gradient u x + t • gradient (φ : E → ℝ) x)‖ ≤ R := by
          have h1 : a • W1p.gradient u x + b • (W1p.gradient u x + t • gradient (φ : E → ℝ) x) =
              W1p.gradient u x + (b * t) • gradient (φ : E → ℝ) x := by
            calc
              a • W1p.gradient u x + b • (W1p.gradient u x + t • gradient (φ : E → ℝ) x)
                = (a + b) • W1p.gradient u x + (b * t) • gradient (φ : E → ℝ) x := by
                    rw [smul_add, add_smul, mul_smul]; abel
              _ = W1p.gradient u x + (b * t) • gradient (φ : E → ℝ) x := by rw [hab, one_smul]
          rw [h1]
          have hbt : |b * t| ≤ 1 := by
            rw [abs_mul, abs_of_nonneg hb]
            nlinarith [abs_nonneg t]
          calc
            ‖W1p.gradient u x + (b * t) • gradient (φ : E → ℝ) x‖
              ≤ ‖W1p.gradient u x‖ + |b * t| * ‖gradient (φ : E → ℝ) x‖ := by
                  simpa [norm_smul, Real.norm_eq_abs] using
                    norm_add_le (W1p.gradient u x) ((b * t) • gradient (φ : E → ℝ) x)
            _ ≤ max K 0 + 1 * Mφ :=
                  add_le_add (hMux.trans (le_max_left _ _))
                    (mul_le_mul hbt (hgradφ x) (norm_nonneg _) zero_le_one)
            _ ≤ R := by dsimp [R]; linarith
        exact (hLg _ (by simpa [Metric.mem_closedBall, dist_zero_right] using hnorm_s)).trans
          (le_max_left _ _)
      have hmv := (convex_segment _ _).norm_image_sub_le_of_norm_fderiv_le
        (fun z _ ↦ (hg.differentiable (by simp)).differentiableAt) hseg
        (right_mem_segment ℝ _ _) (left_mem_segment ℝ _ _)
      rw [norm_sub_rev, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs] at hmv
      calc
        ‖g (W1p.gradient u x + t • gradient (φ : E → ℝ) x) - g (W1p.gradient u x)‖
          ≤ L * (|t| * ‖gradient (φ : E → ℝ) x‖) := hmv
        _ ≤ L * (1 * Mφ) := mul_le_mul_of_nonneg_left
              (mul_le_mul ht1.le (hgradφ x) (norm_nonneg _) zero_le_one) hL.le
        _ = L * Mφ := by ring
    · rw [indicator_of_notMem hxK]
      have hgrad0 : gradient (φ : E → ℝ) x = 0 :=
        (notMem_tsupport_iff_eventuallyEq.mp hxK).gradient_eq.trans
          (gradient_fun_const x (0 : ℝ))
      simp [hgrad0]
  have hint_bound : IntegrableOn (Kφ.indicator fun _ : E ↦ L * Mφ) Ds volume :=
    (integrableOn_indicator_iff hKc.measurableSet.nullMeasurableSet).2
      ((integrableOn_const (C := L * Mφ) (hs := hKc.measure_lt_top.ne)
        (hC := eNorm_ne_top)).mono_set inter_subset_left)
  have hgu_meas : AEStronglyMeasurable (W1p.gradient u : E → E) (volume.restrict Ds) :=
    Lp.aestronglyMeasurable (W1p.gradient u)
  have hgφ_meas : AEStronglyMeasurable (gradient (φ : E → ℝ)) (volume.restrict Ds) :=
    ((InnerProductSpace.toDual ℝ E).symm.continuous.comp
      (φ.contDiff.fderiv_right (m := 1) (by simp)).continuous).aestronglyMeasurable
  have hint_pert : ∀ t ∈ Metric.ball (0 : ℝ) 1,
      IntegrableOn (fun x ↦ g (W1p.gradient u x + t • gradient (φ : E → ℝ) x))
        Ds volume := fun t ht ↦ by
    have hsub : IntegrableOn
        (fun x ↦ g (W1p.gradient u x + t • gradient (φ : E → ℝ) x) - g (W1p.gradient u x))
        Ds volume :=
      hint_bound.mono'
        ((hg.continuous.comp_aestronglyMeasurable (hgu_meas.add (hgφ_meas.const_smul t))).sub
          (hg.continuous.comp_aestronglyMeasurable hgu_meas))
        (hbound_diff t ht)
    exact (hsub.add hmin1).congr (Eventually.of_forall fun x ↦ sub_add_cancel _ _)
  have hderiv : HasDerivAt F
      (∫ x in Ds, ⟪gradient g (W1p.gradient u x), gradient (φ : E → ℝ) x⟫_ℝ) 0 := by
    have hmin_Ds : Integrable (fun x ↦ g (W1p.gradient u x + (0 : ℝ) • gradient (φ : E → ℝ) x))
        (volume.restrict Ds) := by
      simp only [zero_smul, add_zero]
      exact hmin1
    have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict Ds)
      (F := fun t x ↦ g (W1p.gradient u x + t • gradient (φ : E → ℝ) x))
      (F' := fun t x ↦
        ⟪gradient g (W1p.gradient u x + t • gradient (φ : E → ℝ) x), gradient (φ : E → ℝ) x⟫_ℝ)
      (bound := Kφ.indicator fun _ : E ↦ L * Mφ)
      (Metric.ball_mem_nhds 0 zero_lt_one)
      (Eventually.of_forall fun t ↦
        hg.continuous.comp_aestronglyMeasurable (hgu_meas.add (hgφ_meas.const_smul t)))
      hmin_Ds
      (((InnerProductSpace.toDual ℝ E).symm.continuous.comp
        hDg_cont).comp_aestronglyMeasurable (by simpa using hgu_meas) |>.inner hgφ_meas)
      (?_) hint_bound ?_
    · simpa using hdiff.2
    · filter_upwards [hu_grad] with x hMux t ht
      have ht1 : |t| < 1 := by simpa [Real.dist_eq] using ht
      by_cases hxK : x ∈ Kφ
      · rw [indicator_of_mem hxK]
        have hnorm_pt : ‖W1p.gradient u x + t • gradient (φ : E → ℝ) x‖ ≤ R := by
          calc
            ‖W1p.gradient u x + t • gradient (φ : E → ℝ) x‖
              ≤ ‖W1p.gradient u x‖ + |t| * ‖gradient (φ : E → ℝ) x‖ := by
                  simpa [norm_smul, Real.norm_eq_abs] using
                    norm_add_le (W1p.gradient u x) (t • gradient (φ : E → ℝ) x)
            _ ≤ max K 0 + 1 * Mφ :=
                  add_le_add (hMux.trans (le_max_left _ _))
                    (mul_le_mul ht1.le (hgradφ x) (norm_nonneg _) zero_le_one)
            _ ≤ R := by dsimp [R]; linarith
        have h1 : ‖fderiv ℝ g (W1p.gradient u x + t • gradient (φ : E → ℝ) x)‖ ≤ L :=
          (hLg _ (by simpa [Metric.mem_closedBall, dist_zero_right] using hnorm_pt)).trans
            (le_max_left Lg 1)
        calc
          ‖⟪gradient g (W1p.gradient u x + t • gradient (φ : E → ℝ) x),
              gradient (φ : E → ℝ) x⟫_ℝ‖
            ≤ ‖gradient g (W1p.gradient u x + t • gradient (φ : E → ℝ) x)‖ *
                ‖gradient (φ : E → ℝ) x‖ := abs_real_inner_le_norm _ _
          _ = ‖fderiv ℝ g (W1p.gradient u x + t • gradient (φ : E → ℝ) x)‖ *
                ‖gradient (φ : E → ℝ) x‖ := by
              rw [← (InnerProductSpace.toDual ℝ E).norm_map, toDual_gradient]
          _ ≤ L * Mφ := mul_le_mul h1 (hgradφ x) (norm_nonneg _) hL.le
      · rw [indicator_of_notMem hxK]
        have hgrad0 : gradient (φ : E → ℝ) x = 0 :=
          (notMem_tsupport_iff_eventuallyEq.mp hxK).gradient_eq.trans
            (gradient_fun_const x (0 : ℝ))
        simp [hgrad0]
    · filter_upwards with x t _
      have hd1 : HasDerivAt (fun s : ℝ ↦ W1p.gradient u x + s • gradient (φ : E → ℝ) x)
          (gradient (φ : E → ℝ) x) t := by
        simpa using ((hasDerivAt_id t).smul_const (gradient (φ : E → ℝ) x)).const_add
          (W1p.gradient u x)
      have hd2 := ((hg.differentiable (by simp)).differentiableAt (x :=
        W1p.gradient u x + t • gradient (φ : E → ℝ) x)).hasFDerivAt.comp_hasDerivAt t hd1
      convert hd2 using 1
      · rfl
      · rw [inner_gradient_left]
  have hisMin : IsLocalMin F 0 := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 zero_lt_one) fun t ht ↦ ?_
    have h0 : F 0 = ∫ x in Ds, g (W1p.gradient u x) := by simp [F]
    have ht_eq : (∫ x in Ds, g (W1p.gradient (u + t • Φ) x)) = F t :=
      integral_congr_ae ((hgrad_pert t).mono fun x hx ↦ congrArg g hx)
    have ht_int : IntegrableOn (fun x ↦ g (W1p.gradient (u + t • Φ) x)) Ds volume :=
      (hint_pert t ht).congr ((hgrad_pert t).symm.mono fun x hx ↦ congrArg g hx)
    rw [h0, ← ht_eq]
    exact hmin2 (u + t • Φ) ht_int ⟨Kφ, hKD, hKc, hval_pert t⟩
  exact hisMin.hasDerivAt_eq_zero hderiv

private lemma eulerLagrange_w1p0_of_grad_bound {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ 2 g)
    {D : Opens (EuclideanSpace ℝ (Fin n))}
    (hD_bdd : Bornology.IsBounded (D : Set (EuclideanSpace ℝ (Fin n))))
    {u : W1p volume D 1} {K : ℝ} (_hK : 0 ≤ K)
    (hu_grad : ∀ᵐ x ∂volume.restrict (D : Set (EuclideanSpace ℝ (Fin n))),
      ‖W1p.gradient u x‖ ≤ K)
    (hmin : IsGeneralLocalMinimizer g D u)
    {ψ : W1p volume D 2} (hψ : ψ ∈ w1p0Submodule volume D 2) :
    ∫ x in (D : Set (EuclideanSpace ℝ (Fin n))),
      ⟪gradient g (W1p.gradient u x), W1p.gradient ψ x⟫_ℝ = 0 := by
  let E := EuclideanSpace ℝ (Fin n)
  let Ds : Set E := D
  have hfin_D : IsFiniteMeasure (volume.restrict Ds) :=
    isFiniteMeasure_restrict.2 hD_bdd.measure_lt_top.ne
  have hgradg_cont : Continuous (fun Z : E ↦ gradient g Z) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hg.continuous_fderiv (by norm_num))
  obtain ⟨Mg, hMg⟩ := (isCompact_closedBall (0 : E) K).exists_bound_of_continuousOn
    hgradg_cont.continuousOn
  let M : ℝ := max Mg 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let G : E → E := fun x ↦ gradient g (W1p.gradient u x)
  have hG_bound : ∀ᵐ x ∂volume.restrict Ds, ‖G x‖ ≤ M := by
    filter_upwards [hu_grad] with x hx
    have hx' : ‖W1p.gradient u x‖ ≤ K := hx
    exact (hMg _ (by simpa [Metric.mem_closedBall, dist_zero_right] using hx')).trans
      (le_max_left _ _)
  have hG_memLp : MemLp G 2 (volume.restrict Ds) :=
    (memLp_top_of_bound (hgradg_cont.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable (W1p.gradient u))) M hG_bound).mono_exponent le_top
  let GLp : Lp E 2 (volume.restrict Ds) := hG_memLp.toLp G
  have h_int : ∀ w : W1p volume D 2,
      (∫ x in Ds, ⟪G x, W1p.gradient w x⟫_ℝ) = ⟪GLp, W1p.gradient w⟫_ℝ := fun w ↦ by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hG_memLp.coeFn_toLp] with x hx
    rw [hx, real_inner_comm]
  let L_func : W1p volume D 2 →L[ℝ] ℝ :=
    (innerSL ℝ GLp).comp (W1p.gradientL (mu := volume) (Omega := D) (p := 2))
  have hL_eq : ∀ w : W1p volume D 2,
      L_func w = ∫ x in Ds, ⟪G x, W1p.gradient w x⟫_ℝ := fun w ↦ by
    rw [h_int w]
    change ⟪GLp, W1p.gradientL w⟫_ℝ = ⟪GLp, W1p.gradient w⟫_ℝ
    rw [W1p.gradientL_apply]
  have hclosed : IsClosed {w : W1p volume D 2 | L_func w = 0} :=
    isClosed_singleton.preimage L_func.continuous
  have hmem : ψ ∈ {w : W1p volume D 2 | L_func w = 0} := by
    refine w1p0Submodule_subset_of_isClosed hclosed (fun φ ↦ ?_) hψ
    change L_func (W1p.ofTestFunctionₗ volume D 2 φ) = 0
    rw [hL_eq]
    have hae : (fun x ↦ ⟪G x, W1p.gradient (W1p.ofTestFunctionₗ volume D 2 φ) x⟫_ℝ) =ᵐ[
        volume.restrict Ds] fun x ↦ ⟪G x, gradient (φ : E → ℝ) x⟫_ℝ := by
      filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) 2 φ] with x hx
      rw [W1p.gradient_ofTestFunctionₗ, hx]
    rw [integral_congr_ae hae]
    exact eulerLagrange_testFunction_of_grad_bound hg hu_grad hmin φ
  exact (hL_eq ψ).symm.trans hmem

private lemma eLpNorm_two_toReal_sq {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : α → E} (hf : MemLp f 2 μ) :
    (eLpNorm f 2 μ).toReal ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  let flp : Lp E 2 μ := hf.toLp f
  have hnorm : ‖flp‖ = (eLpNorm f 2 μ).toReal := Lp.norm_toLp f hf
  rw [← hnorm, ← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

private lemma eLpNorm_two_le_of_integral_sq_le {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : α → E} {C : ℝ} (hC : 0 ≤ C)
    (hf : MemLp f 2 μ) (hint : (∫ x, ‖f x‖ ^ 2 ∂μ) ≤ C ^ 2) :
    eLpNorm f 2 μ ≤ ENNReal.ofReal C := by
  have hf_ne_top : eLpNorm f 2 μ ≠ ⊤ := hf.eLpNorm_lt_top.ne
  rw [← ENNReal.ofReal_toReal hf_ne_top]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsq : (eLpNorm f 2 μ).toReal ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := eLpNorm_two_toReal_sq hf
  nlinarith [ENNReal.toReal_nonneg (a := eLpNorm f 2 μ), hsq, hint]

private lemma differenceQuotient_pointwise_young {n : ℕ}
    {f : Fin n → ℝ → ℝ} (hf_c2 : ∀ i, ContDiff ℝ 2 (f i))
    {K lam Lam : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    (hmv : ∀ i, ∀ a ∈ Set.Icc (-K) K, ∀ b ∈ Set.Icc (-K) K,
      lam * (b - a) ^ 2 ≤ (deriv (f i) b - deriv (f i) a) * (b - a) ∧
      |deriv (f i) b - deriv (f i) a| ≤ Lam * |b - a|)
    (t : ℝ) {u0 u1 gη : EuclideanSpace ℝ (Fin n)} (hu0 : ‖u0‖ ≤ K) (hu1 : ‖u1‖ ≤ K)
    (ηx Δux : ℝ) :
    let A := t⁻¹ • (u1 - u0)
    let B := t⁻¹ • (gradient (splittingIntegrand f) u1 - gradient (splittingIntegrand f) u0)
    (lam / 2) * (ηx ^ 2 * ‖A‖ ^ 2) ≤
      ⟪B, ηx ^ 2 • A + (2 * ηx * Δux) • gη⟫_ℝ +
        (2 * Lam ^ 2 / lam) * (Δux ^ 2 * ‖gη‖ ^ 2) := by
  intro A B
  have hcoord : ∀ j : Fin n, u0 j ∈ Set.Icc (-K) K ∧ u1 j ∈ Set.Icc (-K) K := fun j ↦ by
    have h0 : |u0 j| ≤ K :=
      (show |u0 j| ≤ ‖u0‖ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u0 j).trans hu0
    have h1 : |u1 j| ≤ K :=
      (show |u1 j| ≤ ‖u1‖ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u1 j).trans hu1
    exact ⟨abs_le.mp h0, abs_le.mp h1⟩
  have hcoerc : lam * ‖A‖ ^ 2 ≤ ⟪B, A⟫_ℝ := by
    rw [EuclideanSpace.norm_sq_eq, PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hAj : A j = t⁻¹ * (u1 j - u0 j) := by simp [A]
    have hBj : B j = t⁻¹ * (deriv (f j) (u1 j) - deriv (f j) (u0 j)) := by
      simp [B, gradient_splittingIntegrand_apply hf_c2]
    rw [hAj, hBj, Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial]
    have hm := (hmv j _ (hcoord j).1 _ (hcoord j).2).1
    have ht2 : 0 ≤ (t⁻¹) ^ 2 := sq_nonneg _
    have heq1 : lam * (t⁻¹ * (u1 j - u0 j)) ^ 2 = (t⁻¹) ^ 2 * (lam * (u1 j - u0 j) ^ 2) := by ring
    have heq2 : (t⁻¹ * (u1 j - u0 j)) * (t⁻¹ * (deriv (f j) (u1 j) - deriv (f j) (u0 j))) =
        (t⁻¹) ^ 2 * ((deriv (f j) (u1 j) - deriv (f j) (u0 j)) * (u1 j - u0 j)) := by ring
    rw [heq1, heq2]
    exact mul_le_mul_of_nonneg_left hm ht2
  have hlipB : ‖B‖ ≤ Lam * ‖A‖ := by
    have hsq : ‖B‖ ^ 2 ≤ (Lam * ‖A‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hAj : A j = t⁻¹ * (u1 j - u0 j) := by simp [A]
      have hBj : B j = t⁻¹ * (deriv (f j) (u1 j) - deriv (f j) (u0 j)) := by
        simp [B, gradient_splittingIntegrand_apply hf_c2]
      rw [hAj, hBj, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      have hm := (hmv j _ (hcoord j).1 _ (hcoord j).2).2
      have hsq_j : (deriv (f j) (u1 j) - deriv (f j) (u0 j)) ^ 2 ≤
          Lam ^ 2 * (u1 j - u0 j) ^ 2 := by
        rw [← sq_abs, ← sq_abs (u1 j - u0 j), ← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) hm 2
      have ht2 : 0 ≤ (t⁻¹) ^ 2 := sq_nonneg _
      have heq1 : (t⁻¹ * (deriv (f j) (u1 j) - deriv (f j) (u0 j))) ^ 2 =
          (t⁻¹) ^ 2 * (deriv (f j) (u1 j) - deriv (f j) (u0 j)) ^ 2 := by ring
      have heq2 : Lam ^ 2 * (t⁻¹ * (u1 j - u0 j)) ^ 2 =
          (t⁻¹) ^ 2 * (Lam ^ 2 * (u1 j - u0 j) ^ 2) := by ring
      rw [heq1, heq2]
      exact mul_le_mul_of_nonneg_left hsq_j ht2
    have hLamA : 0 ≤ Lam * ‖A‖ := mul_nonneg (hlam.le.trans hlamLam) (norm_nonneg A)
    nlinarith [norm_nonneg B, hLamA, hsq]
  have hinner_exp : ⟪B, ηx ^ 2 • A + (2 * ηx * Δux) • gη⟫_ℝ =
      ηx ^ 2 * ⟪B, A⟫_ℝ + 2 * ηx * Δux * ⟪B, gη⟫_ℝ := by
    rw [inner_add_right, real_inner_smul_right (x := B) (y := A),
      real_inner_smul_right (x := B) (y := gη)]
  rw [hinner_exp]
  have hcross : |2 * ηx * Δux * ⟪B, gη⟫_ℝ| ≤
      2 * Lam * (|ηx| * ‖A‖) * (|Δux| * ‖gη‖) := by
    calc
      |2 * ηx * Δux * ⟪B, gη⟫_ℝ|
        = 2 * |ηx| * |Δux| * |⟪B, gη⟫_ℝ| := by
            simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      _ ≤ 2 * |ηx| * |Δux| * (‖B‖ * ‖gη‖) := by
            refine mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) ?_
            positivity
      _ ≤ 2 * |ηx| * |Δux| * (Lam * ‖A‖ * ‖gη‖) := by
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hlipB (norm_nonneg _)) ?_
            positivity
      _ = 2 * Lam * (|ηx| * ‖A‖) * (|Δux| * ‖gη‖) := by ring
  have hyoung : 2 * Lam * (|ηx| * ‖A‖) * (|Δux| * ‖gη‖) ≤
      (lam / 2) * (ηx ^ 2 * ‖A‖ ^ 2) + (2 * Lam ^ 2 / lam) * (Δux ^ 2 * ‖gη‖ ^ 2) := by
    have hsq0 : 0 ≤ (lam * (|ηx| * ‖A‖) - 2 * Lam * (|Δux| * ‖gη‖)) ^ 2 := sq_nonneg _
    have h1 : 2 * lam * (2 * Lam * (|ηx| * ‖A‖) * (|Δux| * ‖gη‖)) ≤
        lam ^ 2 * (ηx ^ 2 * ‖A‖ ^ 2) + 4 * Lam ^ 2 * (Δux ^ 2 * ‖gη‖ ^ 2) := by
      have hsq_abs1 : (|ηx| * ‖A‖) ^ 2 = ηx ^ 2 * ‖A‖ ^ 2 := by rw [mul_pow, sq_abs]
      have hsq_abs2 : (|Δux| * ‖gη‖) ^ 2 = Δux ^ 2 * ‖gη‖ ^ 2 := by rw [mul_pow, sq_abs]
      nlinarith [hsq0, hsq_abs1, hsq_abs2]
    have hdiv := div_le_div_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ 2 * lam)
    have hne : lam ≠ 0 := hlam.ne'
    convert hdiv using 1
    · field_simp [hne]
    · field_simp [hne]; ring
  have hη_coerc : lam * (ηx ^ 2 * ‖A‖ ^ 2) ≤ ηx ^ 2 * ⟪B, A⟫_ℝ := by
    have h1 := mul_le_mul_of_nonneg_left hcoerc (sq_nonneg ηx)
    linarith
  have habs_neg : -(2 * ηx * Δux * ⟪B, gη⟫_ℝ) ≤ |2 * ηx * Δux * ⟪B, gη⟫_ℝ| := neg_le_abs _
  linarith

private lemma differenceQuotient_ibp_zero {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ 2 g)
    {D W : Opens (EuclideanSpace ℝ (Fin n))}
    (hD_bdd : Bornology.IsBounded (D : Set (EuclideanSpace ℝ (Fin n))))
    (hW_sub_D : W ≤ D)
    {u : W1p volume D 1} {K : ℝ} (hK : 0 ≤ K)
    (hu_grad : ∀ᵐ x ∂volume.restrict (D : Set (EuclideanSpace ℝ (Fin n))),
      ‖W1p.gradient u x‖ ≤ K)
    (hmin : IsGeneralLocalMinimizer g D u)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS_cpt : IsCompact S)
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1)
    {δ t : ℝ} (hδ : 0 < δ) (ht0 : t ≠ 0) (htδ : |t| < δ)
    (hKshift_sub : Metric.cthickening δ S ⊆ (D : Set (EuclideanSpace ℝ (Fin n))))
    (hmaps_pos : MapsTo (fun x ↦ x + t • v) (W : Set (EuclideanSpace ℝ (Fin n)))
      (D : Set (EuclideanSpace ℝ (Fin n))))
    {wW : W1p volume W 2} (hwW_mem : wW ∈ w1p0Submodule volume W 2)
    (hwW_zero : ∀ᵐ x ∂volume.restrict (W : Set (EuclideanSpace ℝ (Fin n))),
      x ∉ S → W1p.value wW x = 0) :
    ∫ x in (W : Set (EuclideanSpace ℝ (Fin n))),
      ⟪t⁻¹ • (gradient g (W1p.gradient u (x + t • v)) - gradient g (W1p.gradient u x)),
        W1p.gradient wW x⟫_ℝ = 0 := by
  let E := EuclideanSpace ℝ (Fin n)
  let Ds : Set E := D
  let Ws : Set E := W
  have h2_ne_top : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hfin_W : IsFiniteMeasure (volume.restrict Ws) :=
    isFiniteMeasure_restrict.2 (hD_bdd.subset hW_sub_D).measure_lt_top.ne
  let G : E → E := fun x ↦ gradient g (W1p.gradient u x)
  have hG_cont : Continuous (gradient g) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hg.continuous_fderiv (by norm_num))
  obtain ⟨MG, hMG⟩ := (isCompact_closedBall (0 : E) K).exists_bound_of_continuousOn
    hG_cont.continuousOn
  let MG0 : ℝ := max MG 1
  have hMG0 : 0 < MG0 := zero_lt_one.trans_le (le_max_right _ _)
  let w0 : W1p0 volume W 2 := ⟨wW, hwW_mem⟩
  let wTop0 : W1p0 volume ⊤ 2 := W1p0.extendByZeroL le_top w0
  let wTop : W1p volume ⊤ 2 := wTop0.1
  let ψTop : W1p volume ⊤ 2 := W1p.differenceQuotient le_rfl v (-t) (mapsTo_univ _ _) wTop
  let ψD : W1p volume D 2 := W1p.restrictL le_top ψTop
  have hwTop_val_ae : W1p.value wTop =ᵐ[volume] Ws.indicator (W1p.value wW) := by
    have hval := W1p0.value_extendByZeroL le_top w0
    have h1 := coeFn_extendByZeroLpₗᵢ ℝ W.isOpen.nullMeasurableSet
      (subset_univ Ws) (W1p.value wW)
    have h2 := h1.filter_mono (ae_mono (le_of_eq Measure.restrict_univ.symm))
    rw [← hval] at h2
    exact h2
  have hwTop_grad_ae : W1p.gradient wTop =ᵐ[volume] Ws.indicator (W1p.gradient wW) := by
    have hgrad := W1p0.gradient_extendByZeroL le_top w0
    have h1 := coeFn_extendByZeroLpₗᵢ ℝ W.isOpen.nullMeasurableSet
      (subset_univ Ws) (W1p.gradient wW)
    have h2 := h1.filter_mono (ae_mono (le_of_eq Measure.restrict_univ.symm))
    rw [← hgrad] at h2
    exact h2
  have hwTop_val_zero_compl : ∀ᵐ x ∂volume, x ∉ S → W1p.value wTop x = 0 := by
    have h1 : ∀ᵐ x ∂volume, x ∈ Ws → x ∉ S → W1p.value wW x = 0 := by
      rwa [← ae_restrict_iff' W.isOpen.measurableSet]
    filter_upwards [hwTop_val_ae, h1] with x hx_ind hx_w hxS
    rw [hx_ind]
    by_cases hxW : x ∈ Ws
    · rw [indicator_of_mem hxW]; exact hx_w hxW hxS
    · rw [indicator_of_notMem hxW]
  have hψD_mem : ψD ∈ w1p0Submodule volume D 2 := by
    refine W1p.mem_w1p0Submodule_of_isCompact h2_ne_top hS_cpt.cthickening hKshift_sub ?_
    have hshift_zero : ∀ᵐ x ∂volume, x + (-t) • v ∉ S → W1p.value wTop (x + (-t) • v) = 0 :=
      (measurePreserving_add_right volume ((-t) • v)).quasiMeasurePreserving.ae
        hwTop_val_zero_compl
    have hval_ψ : W1p.value ψD =ᵐ[volume.restrict Ds]
        fun x ↦ (-t)⁻¹ * (W1p.value wTop (x + (-t) • v) - W1p.value wTop x) := by
      have h1 := W1p.value_restrictL_ae (mu := volume) (p := 2) (le_top : D ≤ ⊤) ψTop
      have h2 : W1p.value ψTop =ᵐ[volume]
          fun x ↦ (-t)⁻¹ * (W1p.value wTop (x + (-t) • v) - W1p.value wTop x) := by
        have h2' := W1p.value_differenceQuotient_ae (mu := volume) (p := 2)
          (le_rfl : (⊤ : Opens E) ≤ ⊤) v (-t) (mapsTo_univ _ _) wTop
        have hμ_eq : volume.restrict ((⊤ : Opens E) : Set E) = volume := by
          rw [Opens.coe_top, Measure.restrict_univ]
        exact h2'.filter_mono (ae_mono (le_of_eq hμ_eq.symm))
      filter_upwards [h1, h2.filter_mono (ae_mono Measure.restrict_le_self)] with x hx1 hx2
      rw [hx1, hx2]
    filter_upwards [hval_ψ, hwTop_val_zero_compl.filter_mono (ae_mono Measure.restrict_le_self),
      hshift_zero.filter_mono (ae_mono Measure.restrict_le_self)] with x hx1 hx2 hx3 hxnot
    rw [hx1]
    have hx_notS : x ∉ S := fun hxS ↦
      hxnot (Metric.mem_cthickening_of_dist_le x x δ S hxS (by simp [hδ.le]))
    have hxs_notS : x + (-t) • v ∉ S := fun hxsS ↦ by
      refine hxnot (Metric.mem_cthickening_of_dist_le x (x + (-t) • v) δ S hxsS ?_)
      rw [dist_self_add_right, norm_smul, Real.norm_eq_abs, abs_neg, hv, mul_one]
      exact htδ.le
    rw [hx2 hx_notS, hx3 hxs_notS, sub_self, mul_zero]
  have hEL := eulerLagrange_w1p0_of_grad_bound hg hD_bdd hK hu_grad hmin hψD_mem
  have hG_ind_bound : ∀ᵐ x ∂volume, ‖Ds.indicator G x‖ ≤ MG0 := by
    have h1 : ∀ᵐ x ∂volume, x ∈ Ds → ‖W1p.gradient u x‖ ≤ K := by
      rwa [← ae_restrict_iff' D.isOpen.measurableSet]
    filter_upwards [h1] with x hx
    by_cases hxD : x ∈ Ds
    · rw [indicator_of_mem hxD]
      exact (hMG _ (by simpa [Metric.mem_closedBall, dist_zero_right] using hx hxD)).trans
        (le_max_left _ _)
    · rw [indicator_of_notMem hxD, norm_zero]
      exact hMG0.le
  have hwTop_grad_int : Integrable (fun x ↦ ‖W1p.gradient wTop x‖) volume := by
    have h1 : Integrable (fun x ↦ Ws.indicator (fun y ↦ ‖W1p.gradient wW y‖) x) volume := by
      rw [integrable_indicator_iff W.isOpen.measurableSet]
      exact ((Lp.memLp (W1p.gradient wW)).integrable Fact.out).norm
    refine h1.congr ?_
    filter_upwards [hwTop_grad_ae] with x hx
    rw [hx]
    by_cases hxW : x ∈ Ws <;> simp [hxW]
  have hψ_grad_ae : W1p.gradient ψD =ᵐ[volume.restrict Ds]
      fun x ↦ (-t)⁻¹ • (W1p.gradient wTop (x + (-t) • v) - W1p.gradient wTop x) := by
    have h1 := W1p.gradient_restrictL_ae (mu := volume) (p := 2) (le_top : D ≤ ⊤) ψTop
    have h2 : W1p.gradient ψTop =ᵐ[volume]
        fun x ↦ (-t)⁻¹ • (W1p.gradient wTop (x + (-t) • v) - W1p.gradient wTop x) := by
      have h2' := W1p.gradient_differenceQuotient_ae (mu := volume) (p := 2)
        (le_rfl : (⊤ : Opens E) ≤ ⊤) v (-t) (mapsTo_univ _ _) wTop
      have hμ_eq : volume.restrict ((⊤ : Opens E) : Set E) = volume := by
        rw [Opens.coe_top, Measure.restrict_univ]
      exact h2'.filter_mono (ae_mono (le_of_eq hμ_eq.symm))
    filter_upwards [h1, h2.filter_mono (ae_mono Measure.restrict_le_self)] with x hx1 hx2
    rw [hx1, hx2]
  have hEL_full : ∫ x, ⟪Ds.indicator G x,
      (-t)⁻¹ • (W1p.gradient wTop (x + (-t) • v) - W1p.gradient wTop x)⟫_ℝ = 0 := by
    rw [← hEL, ← integral_indicator D.isOpen.measurableSet]
    refine (integral_congr_ae ?_).symm
    have h1 : ∀ᵐ x ∂volume, x ∈ Ds → W1p.gradient ψD x =
        (-t)⁻¹ • (W1p.gradient wTop (x + (-t) • v) - W1p.gradient wTop x) := by
      rwa [← ae_restrict_iff' D.isOpen.measurableSet]
    filter_upwards [h1] with x hx
    by_cases hxD : x ∈ Ds
    · rw [indicator_of_mem hxD, indicator_of_mem hxD, hx hxD]
    · rw [indicator_of_notMem hxD, indicator_of_notMem hxD, inner_zero_left]
  have hG_ind_meas : AEStronglyMeasurable (Ds.indicator G) volume :=
    (aestronglyMeasurable_indicator_iff D.isOpen.measurableSet).mpr
      (hG_cont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (W1p.gradient u)))
  have hwTop_grad_meas : AEStronglyMeasurable (W1p.gradient wTop : E → E) volume := by
    simpa [Opens.coe_top, Measure.restrict_univ] using Lp.aestronglyMeasurable (W1p.gradient wTop)
  have hint1 : Integrable (fun x ↦ ⟪Ds.indicator G x, W1p.gradient wTop (x + (-t) • v)⟫_ℝ)
      volume := by
    have hdom : Integrable (fun x ↦ MG0 * ‖W1p.gradient wTop (x + (-t) • v)‖) volume :=
      (hwTop_grad_int.comp_add_right ((-t) • v)).const_mul MG0
    refine hdom.mono' (hG_ind_meas.inner
      (hwTop_grad_meas.comp_quasiMeasurePreserving
        (measurePreserving_add_right volume ((-t) • v)).quasiMeasurePreserving)) ?_
    filter_upwards [hG_ind_bound] with x hx
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  have hint2 : Integrable (fun x ↦ ⟪Ds.indicator G x, W1p.gradient wTop x⟫_ℝ) volume := by
    have hdom : Integrable (fun x ↦ MG0 * ‖W1p.gradient wTop x‖) volume :=
      hwTop_grad_int.const_mul MG0
    refine hdom.mono' (hG_ind_meas.inner hwTop_grad_meas) ?_
    filter_upwards [hG_ind_bound] with x hx
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  have hsplit : (∫ x, ⟪Ds.indicator G x,
        (-t)⁻¹ • (W1p.gradient wTop (x + (-t) • v) - W1p.gradient wTop x)⟫_ℝ) =
      (-t)⁻¹ * ((∫ x, ⟪Ds.indicator G x, W1p.gradient wTop (x + (-t) • v)⟫_ℝ) -
        (∫ x, ⟪Ds.indicator G x, W1p.gradient wTop x⟫_ℝ)) := by
    simp_rw [inner_smul_right, inner_sub_right]
    rw [integral_const_mul, integral_sub hint1 hint2]
  have hshift : (∫ x, ⟪Ds.indicator G x, W1p.gradient wTop (x + (-t) • v)⟫_ℝ) =
      ∫ x, ⟪Ds.indicator G (x + t • v), W1p.gradient wTop x⟫_ℝ := by
    rw [← integral_add_right_eq_self (fun x ↦ ⟪Ds.indicator G x,
      W1p.gradient wTop (x + (-t) • v)⟫_ℝ) (t • v)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have hcancel : x + t • v + (-t) • v = x := by
      rw [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
    rw [hcancel]
  have hint1' : Integrable (fun x ↦ ⟪Ds.indicator G (x + t • v), W1p.gradient wTop x⟫_ℝ)
      volume := by
    refine (hint1.comp_add_right (t • v)).congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have hcancel : x + t • v + (-t) • v = x := by
      rw [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
    rw [hcancel]
  rw [hsplit, hshift, ← integral_sub hint1' hint2] at hEL_full
  have hzero_diff : (∫ x, (⟪Ds.indicator G (x + t • v), W1p.gradient wTop x⟫_ℝ -
      ⟪Ds.indicator G x, W1p.gradient wTop x⟫_ℝ)) = 0 :=
    (mul_eq_zero.mp hEL_full).resolve_left (inv_ne_zero (neg_ne_zero.mpr ht0))
  have hrew : (∫ x in Ws, ⟪t⁻¹ • (G (x + t • v) - G x), W1p.gradient wW x⟫_ℝ) =
      t⁻¹ * ∫ x, (⟪Ds.indicator G (x + t • v), W1p.gradient wTop x⟫_ℝ -
        ⟪Ds.indicator G x, W1p.gradient wTop x⟫_ℝ) := by
    rw [← integral_const_mul, ← integral_indicator W.isOpen.measurableSet]
    refine integral_congr_ae ?_
    filter_upwards [hwTop_grad_ae] with x hx
    rw [hx]
    by_cases hxW : x ∈ Ws
    · rw [indicator_of_mem hxW, indicator_of_mem hxW, indicator_of_mem (hmaps_pos hxW),
        indicator_of_mem (hW_sub_D hxW), inner_smul_left, inner_sub_left]
      simp
    · rw [indicator_of_notMem hxW, indicator_of_notMem hxW]
      simp
  rw [hrew, hzero_diff, mul_zero]

private lemma differenceQuotient_energy_bound {n : ℕ}
    {f : Fin n → ℝ → ℝ} (hf_c2 : ∀ i, ContDiff ℝ 2 (f i))
    (hf_pos : ∀ i t, 0 < deriv (deriv (f i)) t)
    {D : Opens (EuclideanSpace ℝ (Fin n))}
    (hD_bdd : Bornology.IsBounded (D : Set (EuclideanSpace ℝ (Fin n))))
    {u : W1p volume D 1} {u2 : W1p volume D 2}
    (hu2_grad : W1p.gradient u2 =ᵐ[volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))]
      W1p.gradient u)
    {K : ℝ} (hK : 0 ≤ K)
    (hu_grad : ∀ᵐ x ∂volume.restrict (D : Set (EuclideanSpace ℝ (Fin n))),
      ‖W1p.gradient u x‖ ≤ K)
    (hmin : IsLocalMinimizer f D u)
    {V : Opens (EuclideanSpace ℝ (Fin n))}
    (hVD : closure (V : Set (EuclideanSpace ℝ (Fin n))) ⊆ D)
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ t : ℝ, t ≠ 0 → |t| < δ →
        AEStronglyMeasurable
          (fun x ↦ t⁻¹ • (W1p.gradient u (x + t • v) - W1p.gradient u x))
          (volume.restrict (V : Set (EuclideanSpace ℝ (Fin n)))) ∧
        eLpNorm (fun x ↦ t⁻¹ • (W1p.gradient u (x + t • v) - W1p.gradient u x)) 2
          (volume.restrict (V : Set (EuclideanSpace ℝ (Fin n)))) ≤ ENNReal.ofReal C := by
  let E := EuclideanSpace ℝ (Fin n)
  let Ds : Set E := D
  let Vs : Set E := V
  have hVcpt : IsCompact (closure Vs) :=
    hD_bdd.isCompact_closure.of_isClosed_subset isClosed_closure
      (closure_mono (subset_closure.trans hVD))
  obtain ⟨η, Mη, hη_sm, hη_range, hV_one, hη_cpt, hη_tsupp, hMη0, _, hgradη⟩ :=
    hVcpt.exists_contDiff_cutoff_with_bounds D.isOpen hVD
  let S : Set E := tsupport η
  obtain ⟨W_set, hWo, hSW, hWD, hWc⟩ :=
    exists_open_between_and_isCompact_closure hη_cpt D.isOpen hη_tsupp
  let W : Opens E := ⟨W_set, hWo⟩
  let Ws : Set E := W
  have hW_sub_D : W ≤ D := subset_closure.trans hWD
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := hWc.exists_cthickening_subset_open D.isOpen hWD
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := hη_cpt.exists_cthickening_subset_open D.isOpen hη_tsupp
  let δ : ℝ := min (δ₀ / 2) δ₁
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) hδ₁_pos
  have hδ_le_δ₀ : δ ≤ δ₀ := (min_le_left _ _).trans (by linarith)
  have hδ_le_δ₁ : δ ≤ δ₁ := min_le_right _ _
  obtain ⟨lam, Lam, hlam, hlamLam, _, hmv⟩ := exists_splitting_ellipticity_bounds hf_c2 hf_pos hK
  have h2_ne_top : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hfin_W : IsFiniteMeasure (volume.restrict Ws) :=
    isFiniteMeasure_restrict.2 (lt_of_le_of_lt (measure_mono subset_closure) hWc.measure_lt_top).ne
  let g : E → ℝ := splittingIntegrand f
  have hg_c2 : ContDiff ℝ 2 g := contDiff_splittingIntegrand hf_c2
  let G : E → E := fun x ↦ gradient g (W1p.gradient u x)
  have hG_cont : Continuous (gradient g) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hg_c2.continuous_fderiv (by norm_num))
  obtain ⟨MG, hMG⟩ := (isCompact_closedBall (0 : E) K).exists_bound_of_continuousOn
    hG_cont.continuousOn
  let MG0 : ℝ := max MG 1
  let C : ℝ := (2 * Lam / lam) * Mη * (eLpNorm (W1p.gradient u2) 2 (volume.restrict Ds)).toReal
  have hC0 : 0 ≤ C :=
    mul_nonneg
      (mul_nonneg (div_nonneg (mul_nonneg zero_le_two (hlam.le.trans hlamLam)) hlam.le) hMη0)
      ENNReal.toReal_nonneg
  refine ⟨C, hC0, δ, hδ_pos, fun t ht0 htδ ↦ ?_⟩
  have hmaps_pos : MapsTo (fun x ↦ x + t • v) Ws Ds := fun x hxW ↦ by
    refine hδ₀_sub ?_
    refine Metric.mem_cthickening_of_dist_le (x + t • v) x δ₀ (closure Ws) (subset_closure hxW) ?_
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hv, mul_one]
    exact htδ.le.trans hδ_le_δ₀
  have hmaps_seg : ∀ x ∈ S, ∀ s ∈ Set.Icc (0 : ℝ) 1, x + s • t • v ∈ Ds := fun x hxS s hs ↦ by
    refine hδ₀_sub ?_
    refine Metric.mem_cthickening_of_dist_le (x + s • t • v) x δ₀ (closure Ws)
      (subset_closure (hSW hxS)) ?_
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      hv, mul_one, abs_of_nonneg hs.1]
    have hst : s * |t| ≤ 1 * |t| := mul_le_mul_of_nonneg_right hs.2 (abs_nonneg _)
    linarith [htδ.le.trans hδ_le_δ₀]
  let du : W1p volume W 2 := W1p.differenceQuotient hW_sub_D v t hmaps_pos u2
  let ηsq : E → ℝ := fun x ↦ (η x) ^ 2
  have hηsq_sm : ContDiff ℝ ∞ ηsq := hη_sm.pow 2
  have hηsq_grad : ∀ x : E, gradient ηsq x = (2 * η x) • gradient η x := fun x ↦ by
    have hd : HasFDerivAt ηsq ((2 * η x) • fderiv ℝ η x) x := by
      have h1 := ((hasDerivAt_pow 2 (η x)).comp_hasFDerivAt x
        (hη_sm.differentiable (by simp) x).hasFDerivAt)
      have hcomp : (fun s : ℝ ↦ s ^ 2) ∘ η = ηsq := rfl
      rw [hcomp] at h1
      convert h1 using 1
      ext y; simp
    exact (InnerProductSpace.toDual ℝ E).injective (by
      rw [toDual_gradient, hd.fderiv, map_smul, toDual_gradient])
  let Mηsq : ℝ := max 1 (2 * Mη)
  have hMηsq0 : 0 ≤ Mηsq := zero_le_one.trans (le_max_left _ _)
  have hηsq_val_le : ∀ x ∈ W, |ηsq x| ≤ Mηsq := fun x _ ↦ by
    have h01 := hη_range (mem_range_self x)
    have h1 : |ηsq x| ≤ 1 := by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [h01.1, h01.2]
    exact h1.trans (le_max_left _ _)
  have hηsq_grad_le : ∀ x ∈ W, ‖gradient ηsq x‖ ≤ Mηsq := fun x _ ↦ by
    have h01 := hη_range (mem_range_self x)
    rw [hηsq_grad x, norm_smul, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg h01.1]
    have h1 : 2 * η x * ‖gradient η x‖ ≤ 2 * Mη := by
      nlinarith [h01.1, h01.2, hgradη x, norm_nonneg (gradient η x)]
    exact h1.trans (le_max_right _ _)
  have hηsq_tsupp : tsupport ηsq ⊆ S :=
    closure_minimal (fun x hx ↦ subset_tsupport η fun h0 ↦ hx (by simp [ηsq, h0]))
      (isClosed_tsupport η)
  have hηsq_cpt : HasCompactSupport ηsq :=
    hη_cpt.of_isClosed_subset (isClosed_tsupport ηsq) hηsq_tsupp
  let wW : W1p volume W 2 := W1p.contDiffSMul ηsq hηsq_sm hMηsq0 hηsq_val_le hηsq_grad_le du
  have hwW_mem : wW ∈ w1p0Submodule volume W 2 :=
    W1p.contDiffSMul_mem_w1p0Submodule_of_hasCompactSupport h2_ne_top hηsq_sm hMηsq0
      hηsq_val_le hηsq_grad_le hηsq_cpt (hηsq_tsupp.trans hSW) du
  have hwW_zero : ∀ᵐ x ∂volume.restrict Ws, x ∉ S → W1p.value wW x = 0 := by
    filter_upwards [W1p.value_contDiffSMul_ae hηsq_sm hMηsq0 hηsq_val_le hηsq_grad_le du]
      with x hx hxS
    rw [hx, show ηsq x = 0 by simp [ηsq, image_eq_zero_of_notMem_tsupport hxS], zero_smul]
  have hKshift_sub : Metric.cthickening δ S ⊆ Ds :=
    (Metric.cthickening_mono hδ_le_δ₁ S).trans hδ₁_sub
  have h_ibp_zero : ∫ x in Ws,
      ⟪t⁻¹ • (G (x + t • v) - G x), W1p.gradient wW x⟫_ℝ = 0 :=
    differenceQuotient_ibp_zero hg_c2 hD_bdd hW_sub_D hK hu_grad hmin.toIsGeneralLocalMinimizer
      hη_cpt hv hδ_pos ht0 htδ hKshift_sub hmaps_pos hwW_mem hwW_zero
  let A : E → E := fun x ↦ t⁻¹ • (W1p.gradient u (x + t • v) - W1p.gradient u x)
  let B : E → E := fun x ↦ t⁻¹ • (G (x + t • v) - G x)
  let Δu : E → ℝ := fun x ↦ t⁻¹ * (W1p.value u2 (x + t • v) - W1p.value u2 x)
  have hu_grad_W : ∀ᵐ x ∂volume.restrict Ws, ‖W1p.gradient u x‖ ≤ K :=
    hu_grad.filter_mono (ae_mono (Measure.restrict_mono hW_sub_D le_rfl))
  have hu_grad_shift_W : ∀ᵐ x ∂volume.restrict Ws, ‖W1p.gradient u (x + t • v)‖ ≤ K := by
    have h1 : ∀ᵐ y ∂volume, y ∈ Ds → ‖W1p.gradient u y‖ ≤ K := by
      rwa [← ae_restrict_iff' D.isOpen.measurableSet]
    have h2 := (measurePreserving_add_right volume (t • v)).quasiMeasurePreserving.ae h1
    rw [ae_restrict_iff' W.isOpen.measurableSet]
    filter_upwards [h2] with x hx hxW
    exact hx (hmaps_pos hxW)
  have hu2_grad_W : W1p.gradient u2 =ᵐ[volume.restrict Ws] W1p.gradient u :=
    hu2_grad.filter_mono (ae_mono (Measure.restrict_mono hW_sub_D le_rfl))
  have hu2_grad_shift_W : (fun x ↦ W1p.gradient u2 (x + t • v)) =ᵐ[volume.restrict Ws]
      fun x ↦ W1p.gradient u (x + t • v) := by
    have h1 : ∀ᵐ y ∂volume, y ∈ Ds → W1p.gradient u2 y = W1p.gradient u y := by
      rwa [← ae_restrict_iff' D.isOpen.measurableSet]
    have h2 := (measurePreserving_add_right volume (t • v)).quasiMeasurePreserving.ae h1
    change ∀ᵐ x ∂volume.restrict Ws, W1p.gradient u2 (x + t • v) = W1p.gradient u (x + t • v)
    rw [ae_restrict_iff' W.isOpen.measurableSet]
    filter_upwards [h2] with x hx hxW
    exact hx (hmaps_pos hxW)
  have hwW_grad_ae : ∀ᵐ x ∂volume.restrict Ws,
      W1p.gradient wW x = (η x) ^ 2 • A x + (2 * η x * Δu x) • gradient η x := by
    filter_upwards [W1p.gradient_contDiffSMul_ae hηsq_sm hMηsq0 hηsq_val_le hηsq_grad_le du,
      W1p.value_differenceQuotient_ae hW_sub_D v t hmaps_pos u2,
      W1p.gradient_differenceQuotient_ae hW_sub_D v t hmaps_pos u2,
      hu2_grad_W, hu2_grad_shift_W] with x hx1 hx2 hx3 hx4 hx5
    rw [hx1, hx2, hx3, hηsq_grad x, hx4, hx5]
    simp only [ηsq, A, Δu, smul_smul]
    ring_nf
  have hpt_young : ∀ᵐ x ∂volume.restrict Ws,
      (lam / 2) * ((η x) ^ 2 * ‖A x‖ ^ 2) ≤
        ⟪B x, W1p.gradient wW x⟫_ℝ +
          (2 * Lam ^ 2 / lam) * ((Δu x) ^ 2 * ‖gradient η x‖ ^ 2) := by
    filter_upwards [hu_grad_W, hu_grad_shift_W, hwW_grad_ae] with x hux huxt hgradw
    rw [hgradw]
    exact differenceQuotient_pointwise_young hf_c2 hlam hlamLam hmv t hux huxt (η x) (Δu x)
  have hA_memLp : MemLp A 2 (volume.restrict Ws) := by
    refine (Lp.memLp (W1p.gradient du)).ae_eq ?_
    filter_upwards [W1p.gradient_differenceQuotient_ae hW_sub_D v t hmaps_pos u2,
      hu2_grad_W, hu2_grad_shift_W] with x hx1 hx2 hx3
    rw [hx1, hx2, hx3]
  have hΔu_memLp : MemLp Δu 2 (volume.restrict Ws) :=
    (Lp.memLp (W1p.value du)).ae_eq (W1p.value_differenceQuotient_ae hW_sub_D v t hmaps_pos u2)
  have hB_memLp : MemLp B 2 (volume.restrict Ws) := by
    have hmeas : AEStronglyMeasurable B (volume.restrict Ws) := by
      have h1 : AEStronglyMeasurable G (volume.restrict Ws) :=
        hG_cont.comp_aestronglyMeasurable
          ((Lp.aestronglyMeasurable (W1p.gradient u)).mono_measure
            (Measure.restrict_mono hW_sub_D le_rfl))
      have h2 : AEStronglyMeasurable (fun x ↦ G (x + t • v)) (volume.restrict Ws) := by
        have hG_D : AEStronglyMeasurable (Ds.indicator G) volume :=
          (aestronglyMeasurable_indicator_iff D.isOpen.measurableSet).mpr
            (hG_cont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (W1p.gradient u)))
        have h3 := (hG_D.comp_quasiMeasurePreserving
          (measurePreserving_add_right volume (t • v)).quasiMeasurePreserving).mono_measure
          (Measure.restrict_le_self (s := Ws))
        refine h3.congr ?_
        change ∀ᵐ x ∂volume.restrict Ws, (Ds.indicator G ∘ fun x ↦ x + t • v) x = G (x + t • v)
        rw [ae_restrict_iff' W.isOpen.measurableSet]
        exact Eventually.of_forall fun x hxW ↦ indicator_of_mem (hmaps_pos hxW) G
      exact (h2.sub h1).const_smul t⁻¹
    refine (memLp_top_of_bound hmeas (|t⁻¹| * (2 * MG0)) ?_).mono_exponent le_top
    filter_upwards [hu_grad_W, hu_grad_shift_W] with x h1 h2
    have h1' : ‖W1p.gradient u x‖ ≤ K := h1
    have h2' : ‖W1p.gradient u (x + t • v)‖ ≤ K := h2
    have hG1 : ‖G x‖ ≤ MG0 :=
      (hMG _ (by simpa [Metric.mem_closedBall, dist_zero_right] using h1')).trans (le_max_left _ _)
    have hG2 : ‖G (x + t • v)‖ ≤ MG0 :=
      (hMG _ (by simpa [Metric.mem_closedBall, dist_zero_right] using h2')).trans (le_max_left _ _)
    calc
      ‖B x‖ = |t⁻¹| * ‖G (x + t • v) - G x‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ |t⁻¹| * (‖G (x + t • v)‖ + ‖G x‖) :=
            mul_le_mul_of_nonneg_left (norm_sub_le _ _) (abs_nonneg _)
      _ ≤ |t⁻¹| * (2 * MG0) :=
            mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have hint_lhs : IntegrableOn (fun x ↦ (lam / 2) * ((η x) ^ 2 * ‖A x‖ ^ 2)) Ws volume := by
    have hdom : IntegrableOn (fun x ↦ (lam / 2) * ‖A x‖ ^ 2) Ws volume :=
      hA_memLp.norm.integrable_sq.const_mul (lam / 2)
    refine hdom.mono' (((hη_sm.continuous.pow 2).aestronglyMeasurable.mul
      (hA_memLp.aestronglyMeasurable.norm.pow 2)).const_mul (lam / 2)) ?_
    filter_upwards with x
    have h01 := hη_range (mem_range_self x)
    rw [Real.norm_of_nonneg (by positivity)]
    have hsq1 : (η x) ^ 2 ≤ 1 := by nlinarith [h01.1, h01.2]
    have hsq2 : (η x) ^ 2 * ‖A x‖ ^ 2 ≤ ‖A x‖ ^ 2 := by
      simpa using mul_le_mul_of_nonneg_right hsq1 (sq_nonneg ‖A x‖)
    exact mul_le_mul_of_nonneg_left hsq2 (by linarith)
  have hint_mid : IntegrableOn (fun x ↦ ⟪B x, W1p.gradient wW x⟫_ℝ) Ws volume := by
    refine (hB_memLp.norm.integrable_sq.add
      (Lp.memLp (W1p.gradient wW)).norm.integrable_sq).mono'
      (hB_memLp.aestronglyMeasurable.inner (Lp.aestronglyMeasurable (W1p.gradient wW))) ?_
    filter_upwards with x
    dsimp only [Pi.add_apply]
    have hcs := abs_real_inner_le_norm (B x) (W1p.gradient wW x)
    have hsq : ‖B x‖ * ‖W1p.gradient wW x‖ ≤ ‖B x‖ ^ 2 + ‖W1p.gradient wW x‖ ^ 2 := by
      nlinarith [sq_nonneg (‖B x‖ - ‖W1p.gradient wW x‖), norm_nonneg (B x),
        norm_nonneg (W1p.gradient wW x)]
    rw [Real.norm_eq_abs]
    exact hcs.trans hsq
  have hint_rhs : IntegrableOn
      (fun x ↦ (2 * Lam ^ 2 / lam) * ((Δu x) ^ 2 * ‖gradient η x‖ ^ 2)) Ws volume := by
    have hdom : IntegrableOn (fun x ↦ (2 * Lam ^ 2 / lam) * (Mη ^ 2 * (Δu x) ^ 2)) Ws volume :=
      (hΔu_memLp.integrable_sq.const_mul (Mη ^ 2)).const_mul (2 * Lam ^ 2 / lam)
    have hgradη_cont : Continuous (gradient η) :=
      (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hη_sm.continuous_fderiv (by simp))
    refine hdom.mono' ((((hΔu_memLp.aestronglyMeasurable.pow 2).mul
      (hgradη_cont.norm.pow 2).aestronglyMeasurable)).const_mul (2 * Lam ^ 2 / lam)) ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 : ‖gradient η x‖ ^ 2 ≤ Mη ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hgradη x) 2
    have h2 : (Δu x) ^ 2 * ‖gradient η x‖ ^ 2 ≤ Mη ^ 2 * (Δu x) ^ 2 := by
      nlinarith [sq_nonneg (Δu x), h1]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have hint_ineq : ∫ x in Ws, (lam / 2) * ((η x) ^ 2 * ‖A x‖ ^ 2) ≤
      ∫ x in Ws, (2 * Lam ^ 2 / lam) * ((Δu x) ^ 2 * ‖gradient η x‖ ^ 2) := by
    have h1 := integral_mono_ae hint_lhs (hint_mid.add hint_rhs) hpt_young
    change (∫ x in Ws, (lam / 2) * ((η x) ^ 2 * ‖A x‖ ^ 2)) ≤
      ∫ x in Ws, (⟪B x, W1p.gradient wW x⟫_ℝ +
        (2 * Lam ^ 2 / lam) * ((Δu x) ^ 2 * ‖gradient η x‖ ^ 2)) at h1
    rw [integral_add hint_mid hint_rhs, h_ibp_zero, zero_add] at h1
    exact h1
  have hΔu_S_le : ∫ x in S, (Δu x) ^ 2 ≤
      (eLpNorm (W1p.gradient u2) 2 (volume.restrict Ds)).toReal ^ 2 := by
    have hstep := W1p.eLpNorm_inv_mul_value_comp_add_smul_sub_le h2_ne_top u2 v t
      hη_cpt Subset.rfl hmaps_seg
    have hinner_le : eLpNorm (fun x ↦ ⟪v, W1p.gradient u2 x⟫_ℝ) 2 (volume.restrict Ds) ≤
        eLpNorm (W1p.gradient u2) 2 (volume.restrict Ds) := by
      refine eLpNorm_mono
        (aestronglyMeasurable_const.inner (Lp.aestronglyMeasurable (W1p.gradient u2))) fun x ↦ ?_
      rw [Real.norm_eq_abs]
      have h1 := abs_real_inner_le_norm v (W1p.gradient u2 x)
      rwa [hv, one_mul] at h1
    have hle : eLpNorm Δu 2 (volume.restrict S) ≤
        eLpNorm (W1p.gradient u2) 2 (volume.restrict Ds) := hstep.trans hinner_le
    have hne_top : eLpNorm (W1p.gradient u2) 2 (volume.restrict Ds) ≠ ⊤ :=
      (Lp.memLp (W1p.gradient u2)).eLpNorm_lt_top.ne
    have htoReal : (eLpNorm Δu 2 (volume.restrict S)).toReal ≤
        (eLpNorm (W1p.gradient u2) 2 (volume.restrict Ds)).toReal :=
      ENNReal.toReal_mono hne_top hle
    have hsq_eq : (eLpNorm Δu 2 (volume.restrict S)).toReal ^ 2 = ∫ x in S, (Δu x) ^ 2 := by
      have h1 := eLpNorm_two_toReal_sq (hΔu_memLp.mono_measure (Measure.restrict_mono hSW le_rfl))
      simpa [Real.norm_eq_abs, sq_abs] using h1
    rw [← hsq_eq]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg htoReal 2
  have hrhs_le : ∫ x in Ws, (2 * Lam ^ 2 / lam) * ((Δu x) ^ 2 * ‖gradient η x‖ ^ 2) ≤
      (2 * Lam ^ 2 / lam) * Mη ^ 2 *
        (eLpNorm (W1p.gradient u2) 2 (volume.restrict Ds)).toReal ^ 2 := by
    rw [integral_const_mul]
    have hsupp_eq : (∫ x in Ws, (Δu x) ^ 2 * ‖gradient η x‖ ^ 2) =
        ∫ x in S, (Δu x) ^ 2 * ‖gradient η x‖ ^ 2 := by
      have h1 : (∫ x in Ws, (Δu x) ^ 2 * ‖gradient η x‖ ^ 2) =
          ∫ x in Ws, S.indicator (fun y ↦ (Δu y) ^ 2 * ‖gradient η y‖ ^ 2) x := by
        refine setIntegral_congr_fun W.isOpen.measurableSet fun x _ ↦ ?_
        by_cases hxS : x ∈ S
        · rw [indicator_of_mem hxS]
        · rw [indicator_of_notMem hxS]
          have hg0 : gradient η x = 0 :=
            (notMem_tsupport_iff_eventuallyEq.mp hxS).gradient_eq.trans
              (gradient_fun_const x (0 : ℝ))
          simp [hg0]
      rw [h1, setIntegral_indicator hη_cpt.measurableSet]
      have hinter : Ws ∩ S = S := inter_eq_right.mpr hSW
      rw [hinter]
    rw [hsupp_eq]
    have hS_bound : ∫ x in S, (Δu x) ^ 2 * ‖gradient η x‖ ^ 2 ≤
        Mη ^ 2 * ∫ x in S, (Δu x) ^ 2 := by
      rw [← integral_const_mul]
      have hS_int : IntegrableOn (fun x ↦ (Δu x) ^ 2) S volume :=
        IntegrableOn.mono_set hΔu_memLp.integrable_sq hSW
      refine integral_mono_ae ?_ (hS_int.const_mul (Mη ^ 2)) (Eventually.of_forall fun x ↦ ?_)
      · have hgradη_cont : Continuous (gradient η) :=
          (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hη_sm.continuous_fderiv (by simp))
        refine (hS_int.const_mul (Mη ^ 2)).mono'
          (((hΔu_memLp.aestronglyMeasurable.mono_measure
            (Measure.restrict_mono hSW le_rfl)).pow 2).mul
            (hgradη_cont.norm.pow 2).aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_)
        rw [Real.norm_of_nonneg (by positivity)]
        have h1 : ‖gradient η x‖ ^ 2 ≤ Mη ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hgradη x) 2
        nlinarith [sq_nonneg (Δu x)]
      · have h1 : ‖gradient η x‖ ^ 2 ≤ Mη ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hgradη x) 2
        nlinarith [sq_nonneg (Δu x)]
    calc
      (2 * Lam ^ 2 / lam) * ∫ x in S, (Δu x) ^ 2 * ‖gradient η x‖ ^ 2
        ≤ (2 * Lam ^ 2 / lam) * (Mη ^ 2 * ∫ x in S, (Δu x) ^ 2) :=
            mul_le_mul_of_nonneg_left hS_bound (by positivity)
      _ = (2 * Lam ^ 2 / lam) * Mη ^ 2 * ∫ x in S, (Δu x) ^ 2 := by ring
      _ ≤ (2 * Lam ^ 2 / lam) * Mη ^ 2 *
            (eLpNorm (W1p.gradient u2) 2 (volume.restrict Ds)).toReal ^ 2 :=
            mul_le_mul_of_nonneg_left hΔu_S_le (by positivity)
  have hVW : Vs ⊆ Ws := fun x hxV ↦
    hSW (subset_tsupport η (by
      have h1 : η x = 1 := interior_subset (hV_one (subset_closure hxV))
      rw [Function.mem_support, h1]; exact one_ne_zero))
  have hlhs_ge : (lam / 2) * ∫ x in Vs, ‖A x‖ ^ 2 ≤
      ∫ x in Ws, (lam / 2) * ((η x) ^ 2 * ‖A x‖ ^ 2) := by
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hV_eq : (∫ x in Vs, ‖A x‖ ^ 2) = ∫ x in Vs, (η x) ^ 2 * ‖A x‖ ^ 2 := by
      refine setIntegral_congr_fun V.isOpen.measurableSet fun x hxV ↦ ?_
      have h1 : η x = 1 := interior_subset (hV_one (subset_closure hxV))
      rw [h1]; ring
    rw [hV_eq]
    have hW_int : IntegrableOn (fun x ↦ (η x) ^ 2 * ‖A x‖ ^ 2) Ws volume := by
      have h1 := hint_lhs.const_mul (2 / lam)
      refine h1.congr (Eventually.of_forall fun x ↦ ?_)
      field_simp [hlam.ne']
    exact setIntegral_mono_set hW_int (Eventually.of_forall fun _ ↦ by positivity)
      (Eventually.of_forall hVW)
  have hV_sq : ∫ x in Vs, ‖A x‖ ^ 2 ≤ C ^ 2 := by
    have h1 : (lam / 2) * ∫ x in Vs, ‖A x‖ ^ 2 ≤
        (2 * Lam ^ 2 / lam) * Mη ^ 2 *
          (eLpNorm (W1p.gradient u2) 2 (volume.restrict Ds)).toReal ^ 2 :=
      hlhs_ge.trans (hint_ineq.trans hrhs_le)
    have h2 : (2 / lam) * ((lam / 2) * ∫ x in Vs, ‖A x‖ ^ 2) ≤
        (2 / lam) * ((2 * Lam ^ 2 / lam) * Mη ^ 2 *
          (eLpNorm (W1p.gradient u2) 2 (volume.restrict Ds)).toReal ^ 2) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have hne : lam ≠ 0 := hlam.ne'
    have hL : (2 / lam) * ((lam / 2) * ∫ x in Vs, ‖A x‖ ^ 2) = ∫ x in Vs, ‖A x‖ ^ 2 := by
      field_simp [hne]
    have hR : (2 / lam) * ((2 * Lam ^ 2 / lam) * Mη ^ 2 *
          (eLpNorm (W1p.gradient u2) 2 (volume.restrict Ds)).toReal ^ 2) = C ^ 2 := by
      dsimp only [C]; field_simp [hne]
    rwa [hL, hR] at h2
  have hA_V : MemLp A 2 (volume.restrict Vs) :=
    hA_memLp.mono_measure (Measure.restrict_mono hVW le_rfl)
  exact ⟨hA_V.aestronglyMeasurable, eLpNorm_two_le_of_integral_sq_le hC0 hA_V hV_sq⟩

/-- **Difference-quotient $W^{2,2}_{\mathrm{loc}}$ regularity of bounded Lipschitz minimizers.**
Every bounded local minimizer $u \in W^{1,1}(D)$ with $\|\nabla u\|_{L^\infty(D)} \le K$ of a
strictly convex $C^2$ splitting-type variational integral on a bounded open set $D \subset
\mathbb{R}^n$ belongs to $L^\infty(D) \cap W^{1,\infty}_{\mathrm{loc}}(D) \cap
W^{2,2}_{\mathrm{loc}}(D)$, i.e., `IsRegularSobolevFun D u`. -/
theorem isRegularSobolevFun_of_lipschitz_localMinimizer {n : ℕ}
    {f : Fin n → ℝ → ℝ}
    (_hf0 : ∀ i t, 0 ≤ f i t) (hf_c2 : ∀ i, ContDiff ℝ 2 (f i))
    (hf_pos : ∀ i t, 0 < deriv (deriv (f i)) t)
    {D : Opens (EuclideanSpace ℝ (Fin n))}
    (hD_bdd : Bornology.IsBounded (D : Set (EuclideanSpace ℝ (Fin n))))
    {u : W1p volume D 1}
    (hu_linf : MemLp (W1p.value u) ⊤ (volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))))
    {K : ℝ} (hK : 0 ≤ K)
    (hu_grad : ∀ᵐ x ∂volume.restrict (D : Set (EuclideanSpace ℝ (Fin n))),
      ‖W1p.gradient u x‖ ≤ K)
    (hmin : IsLocalMinimizer f D u) :
    IsRegularSobolevFun D u := by
  let E := EuclideanSpace ℝ (Fin n)
  let Ds : Set E := D
  obtain ⟨hInf, u2, hu2_val, hu2_grad⟩ := exists_w1p_inf_and_two hD_bdd hu_linf hu_grad
  rw [isRegularSobolevFun_def]
  refine ⟨hu_linf, fun V hVD ↦ ?_⟩
  have hV_sub_D : V ≤ D := subset_closure.trans hVD
  obtain ⟨uInf, huInf_val, _⟩ := hInf V hV_sub_D
  refine ⟨⟨uInf, huInf_val⟩, ?_⟩
  have hfin_V : IsFiniteMeasure (volume.restrict (V : Set E)) :=
    isFiniteMeasure_restrict.2 (hD_bdd.subset hV_sub_D).measure_lt_top.ne
  let u2V : W1p volume V 2 := W1p.restrictL hV_sub_D u2
  have hu2V_val : W1p.value u2V =ᵐ[volume.restrict (V : Set E)] W1p.value u :=
    (W1p.value_restrictL_ae hV_sub_D u2).trans
      (hu2_val.filter_mono (ae_mono (Measure.restrict_mono hV_sub_D le_rfl)))
  have hu2V_grad : W1p.gradient u2V =ᵐ[volume.restrict (V : Set E)] W1p.gradient u :=
    (W1p.gradient_restrictL_ae hV_sub_D u2).trans
      (hu2_grad.filter_mono (ae_mono (Measure.restrict_mono hV_sub_D le_rfl)))
  let b : OrthonormalBasis (Fin n) ℝ E := EuclideanSpace.basisFun (Fin n) ℝ
  have hweak_all : ∀ k j : Fin n, ∃ g : Lp ℝ 2 (volume.restrict (V : Set E)),
      HasWeakLineDerivOn volume V (fun x ↦ ⟪W1p.gradient u2V x, b j⟫_ℝ) (g : E → ℝ) (b k) := by
    intro k j
    have hbk_norm : ‖b k‖ = 1 := b.orthonormal.1 k
    have hbj_norm : ‖b j‖ = 1 := b.orthonormal.1 j
    obtain ⟨C, hC0, δ, hδ, hstep⟩ := differenceQuotient_energy_bound hf_c2 hf_pos hD_bdd
      hu2_grad hK hu_grad hmin hVD hbk_norm
    have hloc : LocallyIntegrableOn (fun x ↦ ⟪W1p.gradient u x, b j⟫_ℝ) (V : Set E) volume := by
      have hint : IntegrableOn (fun x ↦ ⟪W1p.gradient u x, b j⟫_ℝ) (V : Set E) volume := by
        refine (integrableOn_const (C := K) (hs := (hD_bdd.subset hV_sub_D).measure_lt_top.ne)
          (hC := eNorm_ne_top)).mono'
          (((Lp.aestronglyMeasurable (W1p.gradient u)).mono_measure
            (Measure.restrict_mono hV_sub_D le_rfl)).inner aestronglyMeasurable_const) ?_
        filter_upwards [hu_grad.filter_mono (ae_mono (Measure.restrict_mono hV_sub_D le_rfl))]
          with x hx
        have hx' : ‖W1p.gradient u x‖ ≤ K := hx
        have hcs : |⟪W1p.gradient u x, b j⟫_ℝ| ≤ ‖W1p.gradient u x‖ := by
          simpa [hbj_norm] using abs_real_inner_le_norm (W1p.gradient u x) (b j)
        rw [Real.norm_eq_abs]
        exact hcs.trans hx'
      exact hint.locallyIntegrableOn
    have hfreq : ∀ K₀ ⊆ (V : Set E), IsCompact K₀ →
        ∃ᶠ t in nhdsWithin (0 : ℝ) ({0}ᶜ),
          eLpNorm (fun x ↦ t⁻¹ * (⟪W1p.gradient u (x + t • b k), b j⟫_ℝ -
            ⟪W1p.gradient u x, b j⟫_ℝ)) 2 (volume.restrict K₀) ≤ ENNReal.ofReal C :=
      fun K₀ hK₀V _ ↦ by
        have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) ({0}ᶜ), t ≠ 0 ∧ |t| < δ := by
          have h1 : ∀ᶠ t in nhdsWithin (0 : ℝ) ({0}ᶜ), t ≠ 0 :=
            eventually_nhdsWithin_of_forall fun _ ht ↦ ht
          have h2 : ∀ᶠ t in nhdsWithin (0 : ℝ) ({0}ᶜ), |t| < δ :=
            nhdsWithin_le_nhds
              (by simpa [Metric.ball, Real.dist_eq] using Metric.ball_mem_nhds (0 : ℝ) hδ)
          exact h1.and h2
        refine Filter.Eventually.frequently (hev.mono fun t ⟨ht0, htδ⟩ ↦ ?_)
        have hmono : eLpNorm (fun x ↦ t⁻¹ *
              (⟪W1p.gradient u (x + t • b k), b j⟫_ℝ - ⟪W1p.gradient u x, b j⟫_ℝ)) 2
              (volume.restrict K₀) ≤
            eLpNorm (fun x ↦ t⁻¹ *
              (⟪W1p.gradient u (x + t • b k), b j⟫_ℝ - ⟪W1p.gradient u x, b j⟫_ℝ)) 2
              (volume.restrict (V : Set E)) :=
          eLpNorm_mono_measure _ (Measure.restrict_mono hK₀V le_rfl)
        obtain ⟨hA_meas, hA_bound⟩ := hstep t ht0 htδ
        have hcoord_eq : (fun x ↦ t⁻¹ *
              (⟪W1p.gradient u (x + t • b k), b j⟫_ℝ - ⟪W1p.gradient u x, b j⟫_ℝ)) =
            fun x ↦ ⟪t⁻¹ • (W1p.gradient u (x + t • b k) - W1p.gradient u x), b j⟫_ℝ := by
          ext x; rw [inner_smul_left, inner_sub_left]; simp
        have hcoord : eLpNorm (fun x ↦ t⁻¹ *
              (⟪W1p.gradient u (x + t • b k), b j⟫_ℝ - ⟪W1p.gradient u x, b j⟫_ℝ)) 2
              (volume.restrict (V : Set E)) ≤
            eLpNorm (fun x ↦ t⁻¹ • (W1p.gradient u (x + t • b k) - W1p.gradient u x)) 2
              (volume.restrict (V : Set E)) := by
          rw [hcoord_eq]
          refine eLpNorm_mono (hA_meas.inner aestronglyMeasurable_const) fun x ↦ ?_
          rw [Real.norm_eq_abs]
          have hcs := abs_real_inner_le_norm
            (t⁻¹ • (W1p.gradient u (x + t • b k) - W1p.gradient u x)) (b j)
          simpa [hbj_norm] using hcs
        exact hmono.trans (hcoord.trans hA_bound)
    obtain ⟨g, _, hg_weak⟩ :=
      TauCeti.exists_norm_le_hasWeakLineDerivOn_of_frequently_eLpNorm_inv_mul_sub_le
        hloc (b k) hC0 hfreq
    refine ⟨g, hg_weak.congr_ae ?_⟩
    filter_upwards [hu2V_grad] with x hx
    rw [hx]
  obtain ⟨u22, hu22_lo⟩ := W1p.exists_lowerOrder_eq_of_forall_hasWeakLineDerivOn u2V b hweak_all
  refine ⟨u22, ?_⟩
  rw [← Wkp.value_lowerOrder_one u22, hu22_lo]
  exact hu2V_val

end DifferenceQuotientW22

end Papers.arxiv_2301_01072
