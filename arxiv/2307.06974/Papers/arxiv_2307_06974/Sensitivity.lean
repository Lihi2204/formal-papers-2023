module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge M. Ramirez, Juan M. Restrepo, Valerio
   Lucarini, David Weston, "Probabilistic Measures for Biological Adaptation and Resilience",
   arXiv:2307.06974 (v1), https://arxiv.org/abs/2307.06974, DOI:
   https://doi.org/10.1103/PhysRevE.109.024413. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_06974.LinearResponse

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Stationary Mean Sensitivity Formula (Proposition 3.1, `arXiv:2307.06974v1`)

Formalizes Proposition 3.1 of:
Jorge M. Ramirez, Juan M. Restrepo, Valerio Lucarini, and David Weston,
*Probabilistic Measures for Biological Adaptation and Resilience*, `arXiv:2307.06974v1`
(`q-bio.QM`, 2023; DOI: `10.1103/PhysRevE.109.024413`).

All results in this module are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2307_06974.grad_eps_stationaryMean_eq_poisson_expectation`,
  `Papers.arxiv_2307_06974.grad_alpha_stationaryMean_eq_poisson_expectation`:
  Proposition 3.1 expressing parameter sensitivities of stationary means
  via solutions to the Poisson equation $-\mathcal{L}_{\epsilon_0,\alpha_0}[\psi] = S$.

## Source correspondence

Compiled source `resilience.tex` (`arXiv:2307.06974v1`):
* `\label{prop:gradS}` (lines 325–348):
  `grad_eps_stationaryMean_eq_poisson_expectation`,
  `grad_alpha_stationaryMean_eq_poisson_expectation`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2307_06974

section Proposition31

variable {N P Q : ℕ}

private lemma eucPartial_product_fst {d₁ d₂ : ℕ}
    {g : EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) → ℝ}
    (hg : Differentiable ℝ g) (i : Fin d₁)
    (a : EuclideanSpace ℝ (Fin d₁)) (b : EuclideanSpace ℝ (Fin d₂)) :
    eucPartial i (fun u ↦ g (u, b)) a =
      fderiv ℝ g (a, b) (EuclideanSpace.single i 1, 0) := by
  have hpair : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin d₁) ↦ (u, b))
      (ContinuousLinearMap.inl ℝ
        (EuclideanSpace ℝ (Fin d₁)) (EuclideanSpace ℝ (Fin d₂))) a :=
    (hasFDerivAt_id a).prodMk (hasFDerivAt_const b a)
  have hcomp := (hg (a, b)).hasFDerivAt.comp a hpair
  change fderiv ℝ (g ∘ fun u ↦ (u, b)) a (EuclideanSpace.single i 1) = _
  rw [hcomp.fderiv]; simp

private lemma eucPartial_product_snd {d₁ d₂ : ℕ}
    {g : EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) → ℝ}
    (hg : Differentiable ℝ g) (j : Fin d₂)
    (a : EuclideanSpace ℝ (Fin d₁)) (b : EuclideanSpace ℝ (Fin d₂)) :
    eucPartial j (fun v ↦ g (a, v)) b =
      fderiv ℝ g (a, b) (0, EuclideanSpace.single j 1) := by
  have hpair : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin d₂) ↦ (a, v))
      (ContinuousLinearMap.inr ℝ
        (EuclideanSpace ℝ (Fin d₁)) (EuclideanSpace ℝ (Fin d₂))) b :=
    (hasFDerivAt_const a b).prodMk (hasFDerivAt_id b)
  have hcomp := (hg (a, b)).hasFDerivAt.comp b hpair
  change fderiv ℝ (g ∘ fun v ↦ (a, v)) b (EuclideanSpace.single j 1) = _
  rw [hcomp.fderiv]; simp

private lemma eucPartial_comm_product {d₁ d₂ : ℕ}
    {g : EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) → ℝ}
    (hg : ContDiff ℝ 2 g) (i : Fin d₁) (j : Fin d₂)
    (a : EuclideanSpace ℝ (Fin d₁)) (b : EuclideanSpace ℝ (Fin d₂)) :
    eucPartial i (fun u ↦ eucPartial j (fun v ↦ g (u, v)) b) a =
      eucPartial j (fun v ↦ eucPartial i (fun u ↦ g (u, v)) a) b := by
  let E₁ := EuclideanSpace ℝ (Fin d₁)
  let E₂ := EuclideanSpace ℝ (Fin d₂)
  let v₁ : E₁ × E₂ := (EuclideanSpace.single i 1, 0)
  let v₂ : E₁ × E₂ := (0, EuclideanSpace.single j 1)
  have hdiff1 : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hdiff_fd : Differentiable ℝ (fderiv ℝ g) :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have heq1 : (fun u : E₁ ↦ eucPartial j (fun v : E₂ ↦ g (u, v)) b) =
      fun u : E₁ ↦ fderiv ℝ g (u, b) v₂ :=
    funext fun u ↦ eucPartial_product_snd hdiff1 j u b
  have heq2 : (fun v : E₂ ↦ eucPartial i (fun u : E₁ ↦ g (u, v)) a) =
      fun v : E₂ ↦ fderiv ℝ g (a, v) v₁ :=
    funext fun v ↦ eucPartial_product_fst hdiff1 i a v
  have hleft : eucPartial i (fun u : E₁ ↦ fderiv ℝ g (u, b) v₂) a =
      fderiv ℝ (fderiv ℝ g) (a, b) v₁ v₂ := by
    have hcomp : HasFDerivAt (fun u : E₁ ↦ fderiv ℝ g (u, b))
        ((fderiv ℝ (fderiv ℝ g) (a, b)).comp (ContinuousLinearMap.inl ℝ E₁ E₂)) a :=
      (hdiff_fd (a, b)).hasFDerivAt.comp a ((hasFDerivAt_id a).prodMk (hasFDerivAt_const b a))
    rw [eucPartial_apply, (hcomp.clm_apply (hasFDerivAt_const v₂ a)).fderiv]
    simp only [add_apply, ContinuousLinearMap.comp_apply, zero_apply,
      ContinuousLinearMap.flip_apply, map_zero, zero_add]
    rfl
  have hright : eucPartial j (fun v : E₂ ↦ fderiv ℝ g (a, v) v₁) b =
      fderiv ℝ (fderiv ℝ g) (a, b) v₂ v₁ := by
    have hcomp : HasFDerivAt (fun v : E₂ ↦ fderiv ℝ g (a, v))
        ((fderiv ℝ (fderiv ℝ g) (a, b)).comp (ContinuousLinearMap.inr ℝ E₁ E₂)) b :=
      (hdiff_fd (a, b)).hasFDerivAt.comp b ((hasFDerivAt_const a b).prodMk (hasFDerivAt_id b))
    rw [eucPartial_apply, (hcomp.clm_apply (hasFDerivAt_const v₁ b)).fderiv]
    simp only [add_apply, ContinuousLinearMap.comp_apply, zero_apply,
      ContinuousLinearMap.flip_apply, map_zero, zero_add]
    rfl
  rw [heq1, heq2, hleft, hright]
  exact ((hg.contDiffAt (x := (a, b))).isSymmSndFDerivAt (by norm_num)).eq v₁ v₂

private lemma contDiff_eucPartial_fst {d₁ d₂ : ℕ} {m : ℕ}
    {g : EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) → ℝ}
    (hg : ContDiff ℝ (m + 1) g) (i : Fin d₁) (a : EuclideanSpace ℝ (Fin d₁)) :
    ContDiff ℝ m (fun b ↦ eucPartial i (fun u ↦ g (u, b)) a) := by
  have heq : (fun b ↦ eucPartial i (fun u ↦ g (u, b)) a) =
      fun b ↦ fderiv ℝ g (a, b) (EuclideanSpace.single i 1, 0) :=
    funext fun b ↦ eucPartial_product_fst (hg.differentiable (by norm_cast)) i a b
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1, 0)).contDiff.comp
    ((hg.fderiv_right (m := m) (by norm_cast)).comp (contDiff_const.prodMk contDiff_id))

private lemma contDiff_eucPartial_snd {d₁ d₂ : ℕ} {m : ℕ}
    {g : EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) → ℝ}
    (hg : ContDiff ℝ (m + 1) g) (j : Fin d₂) (b : EuclideanSpace ℝ (Fin d₂)) :
    ContDiff ℝ m (fun a ↦ eucPartial j (fun v ↦ g (a, v)) b) := by
  have heq : (fun a ↦ eucPartial j (fun v ↦ g (a, v)) b) =
      fun a ↦ fderiv ℝ g (a, b) (0, EuclideanSpace.single j 1) :=
    funext fun a ↦ eucPartial_product_snd (hg.differentiable (by norm_cast)) j a b
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ (0, EuclideanSpace.single j 1)).contDiff.comp
    ((hg.fderiv_right (m := m) (by norm_cast)).comp (contDiff_id.prodMk contDiff_const))

private lemma eucPartial_eucHessian_comm_product {d₁ d₂ : ℕ}
    {g : EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) → ℝ}
    (hg : ContDiff ℝ 3 g) (i : Fin d₁) (j : Fin d₂)
    (a : EuclideanSpace ℝ (Fin d₁)) (b : EuclideanSpace ℝ (Fin d₂)) :
    eucPartial i (fun u ↦ eucHessian j j (fun v ↦ g (u, v)) b) a =
      eucHessian j j (fun v ↦ eucPartial i (fun u ↦ g (u, v)) a) b := by
  let g₁ : EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) → ℝ :=
    fun q ↦ eucPartial j (fun v ↦ g (q.1, v)) q.2
  have hg₁_cd : ContDiff ℝ 2 g₁ := by
    have heq : g₁ = fun q ↦ fderiv ℝ g q (0, EuclideanSpace.single j 1) :=
      funext fun q ↦ eucPartial_product_snd (hg.differentiable (by norm_num)) j q.1 q.2
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ (0, EuclideanSpace.single j 1)).contDiff.comp
      (hg.fderiv_right (m := 2) (by norm_num))
  have h1 := eucPartial_comm_product hg₁_cd i j a b
  have h2 : (fun v ↦ eucPartial i (fun u ↦ g₁ (u, v)) a) =
      fun v ↦ eucPartial j (fun z ↦ eucPartial i (fun u ↦ g (u, z)) a) v :=
    funext fun v ↦ eucPartial_comm_product (hg.of_le (by norm_num)) i j a v
  simpa only [eucHessian_apply, g₁, h2] using h1

private lemma fokkerPlanck_param_deriv_identity
    {F : StressorSpace P → AdaptationSpace Q → StateSpace N → StateSpace N}
    {pbar : StressorSpace P → AdaptationSpace Q → StateSpace N → ℝ}
    (σ : ℝ) (ε₀ : StressorSpace P) (α₀ : AdaptationSpace Q) (i : Fin P)
    (hp_cd : ContDiff ℝ 3 (fun q : StressorSpace P × StateSpace N ↦ pbar q.1 α₀ q.2))
    (hF_cd : ∀ j : Fin N,
      ContDiff ℝ 2 (fun q : StressorSpace P × StateSpace N ↦ F q.1 α₀ q.2 j))
    (hstat : ∀ᶠ ε in 𝓝 ε₀, ∀ x, fokkerPlanckOperator F σ ε α₀ (pbar ε α₀) x = 0)
    (x : StateSpace N) :
    fokkerPlanckOperator F σ ε₀ α₀ (fun y ↦ eucPartial i (fun ε ↦ pbar ε α₀ y) ε₀) x =
      eucDiv (fun y ↦ pbar ε₀ α₀ y • stressorPartialDrift F ε₀ α₀ i y) x := by
  let δp : StateSpace N → ℝ := fun y ↦ eucPartial i (fun ε ↦ pbar ε α₀ y) ε₀
  let δF : StateSpace N → StateSpace N := stressorPartialDrift F ε₀ α₀ i
  have hδp_cd : ContDiff ℝ 2 δp := contDiff_eucPartial_fst (m := 2) hp_cd i ε₀
  have hδF_eq : ∀ j : Fin N,
      (fun y ↦ δF y j) = fun y ↦ eucPartial i (fun ε ↦ F ε α₀ y j) ε₀ := fun j ↦
    funext fun y ↦ stressorPartialDrift_apply F ε₀ α₀ i y j
  have hδF_cd : ∀ j : Fin N, ContDiff ℝ 1 (fun y ↦ δF y j) := fun j ↦ by
    rw [hδF_eq j]; exact contDiff_eucPartial_fst (m := 1) (hF_cd j) i ε₀
  have hp_x_diff : ∀ ε, DifferentiableAt ℝ (fun y ↦ pbar ε α₀ y) x := fun ε ↦
    ((hp_cd.comp (contDiff_const.prodMk contDiff_id)).contDiffAt (x := x)).differentiableAt
      (by norm_num)
  have hF_x_diff : ∀ ε (j : Fin N), DifferentiableAt ℝ (fun y ↦ F ε α₀ y j) x := fun ε j ↦
    (((hF_cd j).comp (contDiff_const.prodMk contDiff_id)).contDiffAt (x := x)).differentiableAt
      (by norm_num)
  have hp_ε_diff : ∀ y, DifferentiableAt ℝ (fun ε ↦ pbar ε α₀ y) ε₀ := fun y ↦
    ((hp_cd.comp (contDiff_id.prodMk contDiff_const)).contDiffAt (x := ε₀)).differentiableAt
      (by norm_num)
  have hF_ε_diff : ∀ y (j : Fin N), DifferentiableAt ℝ (fun ε ↦ F ε α₀ y j) ε₀ := fun y j ↦
    (((hF_cd j).comp (contDiff_id.prodMk contDiff_const)).contDiffAt (x := ε₀)).differentiableAt
      (by norm_num)
  have hd_px : ∀ j : Fin N,
      DifferentiableAt ℝ (fun ε ↦ eucPartial j (fun y ↦ pbar ε α₀ y) x) ε₀ := fun j ↦
    ((contDiff_eucPartial_snd (m := 2) hp_cd j x).contDiffAt (x := ε₀)).differentiableAt
      (by norm_num)
  have hd_Fx : ∀ j : Fin N,
      DifferentiableAt ℝ (fun ε ↦ eucPartial j (fun y ↦ F ε α₀ y j) x) ε₀ := fun j ↦
    ((contDiff_eucPartial_snd (m := 1) (hF_cd j) j x).contDiffAt (x := ε₀)).differentiableAt
      one_ne_zero
  have hexpand_j : ∀ j : Fin N,
      (fun ε ↦ eucPartial j (fun y ↦ pbar ε α₀ y * F ε α₀ y j) x) =
        fun ε ↦ eucPartial j (fun y ↦ pbar ε α₀ y) x * F ε α₀ x j +
          pbar ε α₀ x * eucPartial j (fun y ↦ F ε α₀ y j) x :=
    fun j ↦ funext fun ε ↦ eucPartial_mul j (hp_x_diff ε) (hF_x_diff ε j)
  have hd_adv_j : ∀ j : Fin N,
      DifferentiableAt ℝ (fun ε ↦ eucPartial j (fun y ↦ pbar ε α₀ y * F ε α₀ y j) x) ε₀ := by
    intro j; rw [hexpand_j j]
    exact ((hd_px j).fun_mul (hF_ε_diff x j)).add ((hp_ε_diff x).fun_mul (hd_Fx j))
  have hadv_term : ∀ j : Fin N,
      eucPartial i (fun ε ↦ eucPartial j (fun y ↦ pbar ε α₀ y * F ε α₀ y j) x) ε₀ =
        eucPartial j (fun y ↦ δp y * F ε₀ α₀ y j) x +
          eucPartial j (fun y ↦ pbar ε₀ α₀ y * δF y j) x := by
    intro j
    rw [hexpand_j j,
      eucPartial_add i ((hd_px j).fun_mul (hF_ε_diff x j)) ((hp_ε_diff x).fun_mul (hd_Fx j)),
      eucPartial_mul i (hd_px j) (hF_ε_diff x j), eucPartial_mul i (hp_ε_diff x) (hd_Fx j),
      eucPartial_comm_product (hp_cd.of_le (by norm_num)) i j ε₀ x,
      eucPartial_comm_product (hF_cd j) i j ε₀ x,
      eucPartial_mul j ((hδp_cd.contDiffAt (x := x)).differentiableAt (by norm_num))
        (hF_x_diff ε₀ j),
      eucPartial_mul j (hp_x_diff ε₀)
        (((hδF_cd j).contDiffAt (x := x)).differentiableAt one_ne_zero)]
    simp only [δp, δF, stressorPartialDrift_apply]; ring
  have hd_lap_j : ∀ j : Fin N,
      DifferentiableAt ℝ (fun ε ↦ eucHessian j j (fun y ↦ pbar ε α₀ y) x) ε₀ := by
    intro j
    let g₁ : StressorSpace P × StateSpace N → ℝ :=
      fun q ↦ eucPartial j (fun v ↦ pbar q.1 α₀ v) q.2
    have hg₁_cd : ContDiff ℝ 2 g₁ := by
      have heq : g₁ = fun q ↦
          fderiv ℝ (fun r : StressorSpace P × StateSpace N ↦ pbar r.1 α₀ r.2)
            q (0, EuclideanSpace.single j 1) :=
        funext fun q ↦ eucPartial_product_snd (hp_cd.differentiable (by norm_num)) j q.1 q.2
      rw [heq]
      exact (ContinuousLinearMap.apply ℝ ℝ (0, EuclideanSpace.single j 1)).contDiff.comp
        (hp_cd.fderiv_right (m := 2) (by norm_num))
    exact ((contDiff_eucPartial_snd (m := 1) hg₁_cd j x).contDiffAt (x := ε₀)).differentiableAt
      one_ne_zero
  have hzero_deriv :
      eucPartial i (fun ε ↦ fokkerPlanckOperator F σ ε α₀ (pbar ε α₀) x) ε₀ = 0 := by
    have hev : (fun ε ↦ fokkerPlanckOperator F σ ε α₀ (pbar ε α₀) x) =ᶠ[𝓝 ε₀] fun _ ↦ (0 : ℝ) :=
      hstat.mono fun ε hε ↦ hε x
    rw [eucPartial_apply, hev.fderiv_eq]; simp
  have hdiv_eq : (fun ε ↦ eucDiv (fun y ↦ pbar ε α₀ y • F ε α₀ y) x) =
      ∑ j : Fin N, fun ε ↦ eucPartial j (fun y ↦ pbar ε α₀ y * F ε α₀ y j) x := by
    ext ε; simp [eucDiv_apply]
  have hlap_eq : (fun ε ↦ eucLaplacian (pbar ε α₀) x) =
      ∑ j : Fin N, fun ε ↦ eucHessian j j (fun y ↦ pbar ε α₀ y) x := by
    ext ε; simp [eucLaplacian_apply]
  have hsum_adv : eucPartial i (fun ε ↦ eucDiv (fun y ↦ pbar ε α₀ y • F ε α₀ y) x) ε₀ =
      eucDiv (fun y ↦ δp y • F ε₀ α₀ y) x + eucDiv (fun y ↦ pbar ε₀ α₀ y • δF y) x := by
    rw [hdiv_eq, eucPartial_apply,
      (HasFDerivAt.sum fun j _ ↦ (hd_adv_j j).hasFDerivAt).fderiv]
    simp only [sum_apply, ← eucPartial_apply, hadv_term, Finset.sum_add_distrib,
      eucDiv_apply, PiLp.smul_apply, smul_eq_mul]
  have hsum_lap :
      eucPartial i (fun ε ↦ eucLaplacian (pbar ε α₀) x) ε₀ = eucLaplacian δp x := by
    rw [hlap_eq, eucPartial_apply,
      (HasFDerivAt.sum fun j _ ↦ (hd_lap_j j).hasFDerivAt).fderiv]
    simp only [sum_apply, ← eucPartial_apply,
      eucPartial_eucHessian_comm_product hp_cd i _ ε₀ x, eucLaplacian_apply]
    rfl
  have hd_adv : DifferentiableAt ℝ (fun ε ↦ eucDiv (fun y ↦ pbar ε α₀ y • F ε α₀ y) x) ε₀ := by
    rw [hdiv_eq]; exact DifferentiableAt.sum fun j _ ↦ hd_adv_j j
  have hd_lap : DifferentiableAt ℝ (fun ε ↦ eucLaplacian (pbar ε α₀) x) ε₀ := by
    rw [hlap_eq]; exact DifferentiableAt.sum fun j _ ↦ hd_lap_j j
  have hfp_expand : (fun ε ↦ fokkerPlanckOperator F σ ε α₀ (pbar ε α₀) x) =
      fun ε ↦ - eucDiv (fun y ↦ pbar ε α₀ y • F ε α₀ y) x +
        (σ ^ 2 / 2) * eucLaplacian (pbar ε α₀) x :=
    funext fun ε ↦ fokkerPlanckOperator_apply F σ ε α₀ (pbar ε α₀) x
  have hadd_p := eucPartial_add i
    (u := fun ε ↦ - eucDiv (fun y ↦ pbar ε α₀ y • F ε α₀ y) x)
    (v := fun ε ↦ (σ ^ 2 / 2) * eucLaplacian (pbar ε α₀) x)
    hd_adv.neg (hd_lap.const_mul (σ ^ 2 / 2))
  rw [hfp_expand, hadd_p] at hzero_deriv
  have hneg_fd : HasFDerivAt (fun ε ↦ - eucDiv (fun y ↦ pbar ε α₀ y • F ε α₀ y) x)
      (- fderiv ℝ (fun ε ↦ eucDiv (fun y ↦ pbar ε α₀ y • F ε α₀ y) x) ε₀) ε₀ :=
    hd_adv.hasFDerivAt.neg
  have hneg_p : eucPartial i (fun ε ↦ - eucDiv (fun y ↦ pbar ε α₀ y • F ε α₀ y) x) ε₀ =
      - eucPartial i (fun ε ↦ eucDiv (fun y ↦ pbar ε α₀ y • F ε α₀ y) x) ε₀ := by
    rw [eucPartial_apply, hneg_fd.fderiv, neg_apply, eucPartial_apply]
  have hmul_p : eucPartial i (fun ε ↦ (σ ^ 2 / 2) * eucLaplacian (pbar ε α₀) x) ε₀ =
      (σ ^ 2 / 2) * eucPartial i (fun ε ↦ eucLaplacian (pbar ε α₀) x) ε₀ := by
    simpa [eucPartial_apply] using eucPartial_mul i (differentiableAt_const (σ ^ 2 / 2)) hd_lap
  rw [hneg_p, hmul_p, hsum_adv, hsum_lap] at hzero_deriv
  rw [fokkerPlanckOperator_apply]
  change - eucDiv (fun y ↦ δp y • F ε₀ α₀ y) x + (σ ^ 2 / 2) * eucLaplacian δp x =
    eucDiv (fun y ↦ pbar ε₀ α₀ y • δF y) x
  linarith

/-- **Proposition 3.1 (`\label{prop:gradS}`, stressor sensitivity)**: for an $\epsilon$-independent
observable $S$, stationary densities $\bar{p}_{\epsilon,\alpha_0}$ solving
$\mathcal{L}^*_{\epsilon,\alpha_0}[\bar{p}_{\epsilon,\alpha_0}] = 0$ near $\epsilon_0$, and a
Poisson solution $\psi$ satisfying $-\mathcal{L}_{\epsilon_0,\alpha_0}[\psi] = S$, the
$i$-th stressor partial derivative of the stationary expectation equals the unperturbed
stationary expectation of $\langle \partial_{\epsilon^{(i)}} F_{\epsilon_0,\alpha_0},
\nabla \psi \rangle$. -/
theorem grad_eps_stationaryMean_eq_poisson_expectation
    {F : StressorSpace P → AdaptationSpace Q → StateSpace N → StateSpace N}
    {pbar : StressorSpace P → AdaptationSpace Q → StateSpace N → ℝ}
    {S ψ : StateSpace N → ℝ} (σ : ℝ) (ε₀ : StressorSpace P) (α₀ : AdaptationSpace Q) (i : Fin P)
    (hS_meas : Measurable S) (hψ_cd : ContDiff ℝ 2 ψ)
    (hpoisson : ∀ x, -kolmogorovGenerator F σ ε₀ α₀ ψ x = S x)
    (hp_cd : ContDiff ℝ 3 (fun q : StressorSpace P × StateSpace N ↦ pbar q.1 α₀ q.2))
    (hF_cd : ∀ j : Fin N,
      ContDiff ℝ 2 (fun q : StressorSpace P × StateSpace N ↦ F q.1 α₀ q.2 j))
    (hstat : ∀ᶠ ε in 𝓝 ε₀, ∀ x, fokkerPlanckOperator F σ ε α₀ (pbar ε α₀) x = 0)
    (hSp_int : Integrable (fun x ↦ S x * pbar ε₀ α₀ x) volume)
    {U : Set (StressorSpace P)} (hU : U ∈ 𝓝 ε₀)
    {bound : StateSpace N → ℝ} (hbound_int : Integrable bound volume)
    (hbound : ∀ᵐ x ∂volume, ∀ ε ∈ U, |S x| * ‖fderiv ℝ (fun ε' ↦ pbar ε' α₀ x) ε‖ ≤ bound x)
    (hψδpF : ∀ j : Fin N, Integrable
      (fun x ↦ ψ x * (eucPartial i (fun ε ↦ pbar ε α₀ x) ε₀ * F ε₀ α₀ x j)) volume)
    (hψ'δpF : ∀ j : Fin N, Integrable
      (fun x ↦ eucPartial j ψ x *
        (eucPartial i (fun ε ↦ pbar ε α₀ x) ε₀ * F ε₀ α₀ x j)) volume)
    (hψδpF' : ∀ j : Fin N, Integrable (fun x ↦
      ψ x * eucPartial j (fun y ↦
        eucPartial i (fun ε ↦ pbar ε α₀ y) ε₀ * F ε₀ α₀ y j) x) volume)
    (hψδp' : ∀ j : Fin N, Integrable
      (fun x ↦ ψ x * eucPartial j (fun y ↦ eucPartial i (fun ε ↦ pbar ε α₀ y) ε₀) x) volume)
    (hδpψ' : ∀ j : Fin N, Integrable
      (fun x ↦ eucPartial i (fun ε ↦ pbar ε α₀ x) ε₀ * eucPartial j ψ x) volume)
    (hψ'δp' : ∀ j : Fin N, Integrable (fun x ↦
      eucPartial j ψ x * eucPartial j (fun y ↦ eucPartial i (fun ε ↦ pbar ε α₀ y) ε₀) x) volume)
    (hψLδp : ∀ j : Fin N, Integrable
      (fun x ↦ ψ x * eucHessian j j (fun y ↦ eucPartial i (fun ε ↦ pbar ε α₀ y) ε₀) x) volume)
    (hLψδp : ∀ j : Fin N, Integrable
      (fun x ↦ eucHessian j j ψ x * eucPartial i (fun ε ↦ pbar ε α₀ x) ε₀) volume)
    (hψpδF : ∀ j : Fin N, Integrable
      (fun x ↦ ψ x * (pbar ε₀ α₀ x * stressorPartialDrift F ε₀ α₀ i x j)) volume)
    (hψ'pδF : ∀ j : Fin N, Integrable
      (fun x ↦ eucPartial j ψ x * (pbar ε₀ α₀ x * stressorPartialDrift F ε₀ α₀ i x j)) volume)
    (hψpδF' : ∀ j : Fin N, Integrable (fun x ↦
      ψ x * eucPartial j (fun y ↦
        pbar ε₀ α₀ y * stressorPartialDrift F ε₀ α₀ i y j) x) volume) :
    eucPartial i (fun ε ↦ stationaryMean (pbar ε α₀) S) ε₀ =
      ∫ x, ⟪stressorPartialDrift F ε₀ α₀ i x, eucGrad ψ x⟫ * pbar ε₀ α₀ x := by
  let δp : StateSpace N → ℝ := fun y ↦ eucPartial i (fun ε ↦ pbar ε α₀ y) ε₀
  let δF : StateSpace N → StateSpace N := stressorPartialDrift F ε₀ α₀ i
  have hδp_cd : ContDiff ℝ 2 δp := contDiff_eucPartial_fst (m := 2) hp_cd i ε₀
  have hδF_eq : ∀ j : Fin N,
      (fun y ↦ δF y j) = fun y ↦ eucPartial i (fun ε ↦ F ε α₀ y j) ε₀ := fun j ↦
    funext fun y ↦ stressorPartialDrift_apply F ε₀ α₀ i y j
  have hδF_cd : ∀ j : Fin N, ContDiff ℝ 1 (fun y ↦ δF y j) := fun j ↦ by
    rw [hδF_eq j]; exact contDiff_eucPartial_fst (m := 1) (hF_cd j) i ε₀
  have hF_meas : ∀ᶠ ε in 𝓝 ε₀, AEStronglyMeasurable (fun x ↦ S x * pbar ε α₀ x) volume :=
    Filter.Eventually.of_forall fun ε ↦ hS_meas.aestronglyMeasurable.mul
      ((hp_cd.comp (contDiff_const.prodMk contDiff_id)).continuous.aestronglyMeasurable)
  have hfderiv_cont : Continuous (fun x ↦ fderiv ℝ (fun ε' ↦ pbar ε' α₀ x) ε₀) := by
    have hp_diff := hp_cd.differentiable (by norm_num)
    have heq : (fun x ↦ fderiv ℝ (fun ε' ↦ pbar ε' α₀ x) ε₀) =
        fun x ↦ (fderiv ℝ (fun q : StressorSpace P × StateSpace N ↦ pbar q.1 α₀ q.2)
          (ε₀, x)).comp (ContinuousLinearMap.inl ℝ (StressorSpace P) (StateSpace N)) := by
      ext x v
      have hpair : HasFDerivAt (fun ε' : StressorSpace P ↦ (ε', x))
          (ContinuousLinearMap.inl ℝ (StressorSpace P) (StateSpace N)) ε₀ :=
        (hasFDerivAt_id ε₀).prodMk (hasFDerivAt_const x ε₀)
      have hcomp := (hp_diff (ε₀, x)).hasFDerivAt.comp ε₀ hpair
      change fderiv ℝ ((fun q : StressorSpace P × StateSpace N ↦ pbar q.1 α₀ q.2) ∘
        fun ε' ↦ (ε', x)) ε₀ v = _
      rw [hcomp.fderiv]
    rw [heq]
    exact ((ContinuousLinearMap.compL ℝ (StressorSpace P)
      (StressorSpace P × StateSpace N) ℝ).flip
        (ContinuousLinearMap.inl ℝ (StressorSpace P) (StateSpace N))).continuous.comp
      (((hp_cd.fderiv_right (m := 1) (by norm_num)).continuous).comp
        (continuous_const.prodMk continuous_id))
  have hF'_meas : AEStronglyMeasurable
      (fun x ↦ S x • fderiv ℝ (fun ε' ↦ pbar ε' α₀ x) ε₀) volume :=
    hS_meas.aestronglyMeasurable.smul hfderiv_cont.aestronglyMeasurable
  have hbound' : ∀ᵐ x ∂volume, ∀ ε ∈ U,
      ‖S x • fderiv ℝ (fun ε' ↦ pbar ε' α₀ x) ε‖ ≤ bound x := by
    filter_upwards [hbound] with x hx ε hε
    rw [norm_smul, Real.norm_eq_abs]; exact hx ε hε
  have hdiff_F : ∀ᵐ x ∂volume, ∀ ε ∈ U,
      HasFDerivAt (fun ε' ↦ S x * pbar ε' α₀ x)
        (S x • fderiv ℝ (fun ε' ↦ pbar ε' α₀ x) ε) ε := by
    refine Filter.Eventually.of_forall fun x ε _ ↦ ?_
    exact (((hp_cd.comp (contDiff_id.prodMk contDiff_const)).contDiffAt
      (x := ε)).differentiableAt (by norm_num)).hasFDerivAt.const_mul (S x)
  have hF'_int : Integrable (fun x ↦ S x • fderiv ℝ (fun ε' ↦ pbar ε' α₀ x) ε₀) volume :=
    hbound_int.mono' hF'_meas (hbound'.mono fun _ hx ↦ hx ε₀ (mem_of_mem_nhds hU))
  have hfderiv_int := hasFDerivAt_integral_of_dominated_of_fderiv_le
    hU hF_meas hSp_int hF'_meas hbound' hbound_int hdiff_F
  have hstep1 : eucPartial i (fun ε ↦ stationaryMean (pbar ε α₀) S) ε₀ = ∫ x, S x * δp x := by
    have hsm : (fun ε ↦ stationaryMean (pbar ε α₀) S) = fun ε ↦ ∫ x, S x * pbar ε α₀ x :=
      funext fun ε ↦ stationaryMean_def (pbar ε α₀) S
    rw [hsm, eucPartial_apply, hfderiv_int.fderiv,
      ContinuousLinearMap.integral_apply hF'_int (EuclideanSpace.single i 1)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [δp, eucPartial_apply]
  have hstep2 : ∫ x, S x * δp x = - ∫ x, ψ x * fokkerPlanckOperator F σ ε₀ α₀ δp x := by
    have hsub : (fun x ↦ S x * δp x) =
        fun x ↦ - (kolmogorovGenerator F σ ε₀ α₀ ψ x * δp x) := by
      ext x; rw [← hpoisson x]; ring
    rw [hsub, integral_neg, kolmogorovGenerator_def, fokkerPlanckOperator_def]
    congr 1
    have hF₀_cd : ∀ j : Fin N, ContDiff ℝ 1 (fun y ↦ F ε₀ α₀ y j) := fun j ↦
      ((hF_cd j).comp (contDiff_const.prodMk contDiff_id)).of_le (by norm_num)
    exact (integral_mul_isotropicFokkerPlanckOp_eq_backwardKolmogorovOp σ hψ_cd hδp_cd
      hF₀_cd hψδpF hψ'δpF hψδpF' hψδp' hδpψ' hψ'δp' hψLδp hLψδp).symm
  have hstep3 : - ∫ x, ψ x * fokkerPlanckOperator F σ ε₀ α₀ δp x =
      - ∫ x, ψ x * eucDiv (fun y ↦ pbar ε₀ α₀ y • δF y) x := by
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [fokkerPlanck_param_deriv_identity σ ε₀ α₀ i hp_cd hF_cd hstat x]
  have hstep4 : - ∫ x, ψ x * eucDiv (fun y ↦ pbar ε₀ α₀ y • δF y) x =
      ∫ x, ⟪δF x, eucGrad ψ x⟫ * pbar ε₀ α₀ x := by
    have hp₀_cd : ContDiff ℝ 1 (fun y ↦ pbar ε₀ α₀ y) :=
      (hp_cd.comp (contDiff_const.prodMk contDiff_id)).of_le (by norm_num)
    have hibp := integral_mul_eucDiv_eq_neg_inner_eucGrad
      (F := fun y ↦ pbar ε₀ α₀ y • δF y) (hψ_cd.of_le (by norm_num))
      (fun j ↦ hp₀_cd.mul (hδF_cd j)) hψpδF hψ'pδF hψpδF'
    rw [hibp, neg_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [inner_smul_right, real_inner_comm]; ring
  rw [hstep1, hstep2, hstep3, hstep4]

/-- **Proposition 3.1 (`\label{prop:gradS}`, adaptation sensitivity)**: for an $\alpha$-independent
observable $S$, stationary densities $\bar{p}_{\epsilon_0,\alpha}$ solving
$\mathcal{L}^*_{\epsilon_0,\alpha}[\bar{p}_{\epsilon_0,\alpha}] = 0$ near $\alpha_0$, and a
Poisson solution $\psi$ satisfying $-\mathcal{L}_{\epsilon_0,\alpha_0}[\psi] = S$, the
$i$-th adaptation partial derivative of the stationary expectation equals the unperturbed
stationary expectation of $\langle \partial_{\alpha^{(i)}} F_{\epsilon_0,\alpha_0},
\nabla \psi \rangle$. -/
theorem grad_alpha_stationaryMean_eq_poisson_expectation
    {F : StressorSpace P → AdaptationSpace Q → StateSpace N → StateSpace N}
    {pbar : StressorSpace P → AdaptationSpace Q → StateSpace N → ℝ}
    {S ψ : StateSpace N → ℝ} (σ : ℝ) (ε₀ : StressorSpace P) (α₀ : AdaptationSpace Q) (i : Fin Q)
    (hS_meas : Measurable S) (hψ_cd : ContDiff ℝ 2 ψ)
    (hpoisson : ∀ x, -kolmogorovGenerator F σ ε₀ α₀ ψ x = S x)
    (hp_cd : ContDiff ℝ 3 (fun q : AdaptationSpace Q × StateSpace N ↦ pbar ε₀ q.1 q.2))
    (hF_cd : ∀ j : Fin N,
      ContDiff ℝ 2 (fun q : AdaptationSpace Q × StateSpace N ↦ F ε₀ q.1 q.2 j))
    (hstat : ∀ᶠ α in 𝓝 α₀, ∀ x, fokkerPlanckOperator F σ ε₀ α (pbar ε₀ α) x = 0)
    (hSp_int : Integrable (fun x ↦ S x * pbar ε₀ α₀ x) volume)
    {U : Set (AdaptationSpace Q)} (hU : U ∈ 𝓝 α₀)
    {bound : StateSpace N → ℝ} (hbound_int : Integrable bound volume)
    (hbound : ∀ᵐ x ∂volume, ∀ α ∈ U, |S x| * ‖fderiv ℝ (fun α' ↦ pbar ε₀ α' x) α‖ ≤ bound x)
    (hψδpF : ∀ j : Fin N, Integrable
      (fun x ↦ ψ x * (eucPartial i (fun α ↦ pbar ε₀ α x) α₀ * F ε₀ α₀ x j)) volume)
    (hψ'δpF : ∀ j : Fin N, Integrable
      (fun x ↦ eucPartial j ψ x *
        (eucPartial i (fun α ↦ pbar ε₀ α x) α₀ * F ε₀ α₀ x j)) volume)
    (hψδpF' : ∀ j : Fin N, Integrable (fun x ↦
      ψ x * eucPartial j (fun y ↦
        eucPartial i (fun α ↦ pbar ε₀ α y) α₀ * F ε₀ α₀ y j) x) volume)
    (hψδp' : ∀ j : Fin N, Integrable
      (fun x ↦ ψ x * eucPartial j (fun y ↦ eucPartial i (fun α ↦ pbar ε₀ α y) α₀) x) volume)
    (hδpψ' : ∀ j : Fin N, Integrable
      (fun x ↦ eucPartial i (fun α ↦ pbar ε₀ α x) α₀ * eucPartial j ψ x) volume)
    (hψ'δp' : ∀ j : Fin N, Integrable (fun x ↦
      eucPartial j ψ x * eucPartial j (fun y ↦ eucPartial i (fun α ↦ pbar ε₀ α y) α₀) x) volume)
    (hψLδp : ∀ j : Fin N, Integrable
      (fun x ↦ ψ x * eucHessian j j (fun y ↦ eucPartial i (fun α ↦ pbar ε₀ α y) α₀) x) volume)
    (hLψδp : ∀ j : Fin N, Integrable
      (fun x ↦ eucHessian j j ψ x * eucPartial i (fun α ↦ pbar ε₀ α x) α₀) volume)
    (hψpδF : ∀ j : Fin N, Integrable
      (fun x ↦ ψ x * (pbar ε₀ α₀ x * adaptationPartialDrift F ε₀ α₀ i x j)) volume)
    (hψ'pδF : ∀ j : Fin N, Integrable
      (fun x ↦ eucPartial j ψ x * (pbar ε₀ α₀ x * adaptationPartialDrift F ε₀ α₀ i x j)) volume)
    (hψpδF' : ∀ j : Fin N, Integrable (fun x ↦
      ψ x * eucPartial j (fun y ↦
        pbar ε₀ α₀ y * adaptationPartialDrift F ε₀ α₀ i y j) x) volume) :
    eucPartial i (fun α ↦ stationaryMean (pbar ε₀ α) S) α₀ =
      ∫ x, ⟪adaptationPartialDrift F ε₀ α₀ i x, eucGrad ψ x⟫ * pbar ε₀ α₀ x := by
  have hst_eq : ∀ y j,
      stressorPartialDrift (fun α ε x ↦ F ε α x) α₀ ε₀ i y j =
        adaptationPartialDrift F ε₀ α₀ i y j := fun y j ↦ by
    rw [stressorPartialDrift_apply, adaptationPartialDrift_apply]
  have hdrift : ∀ x, stressorPartialDrift (fun α ε y ↦ F ε α y) α₀ ε₀ i x =
      adaptationPartialDrift F ε₀ α₀ i x := fun x ↦ by
    ext j; exact hst_eq x j
  have hmain := grad_eps_stationaryMean_eq_poisson_expectation
    (F := fun α ε x ↦ F ε α x) (pbar := fun α ε x ↦ pbar ε α x)
    σ α₀ ε₀ i hS_meas hψ_cd
    (fun x ↦ by simpa [kolmogorovGenerator_apply] using hpoisson x)
    hp_cd hF_cd
    (hstat.mono fun α hα x ↦ by simpa [fokkerPlanckOperator_apply] using hα x)
    hSp_int hU hbound_int hbound
    hψδpF hψ'δpF hψδpF' hψδp' hδpψ' hψ'δp' hψLδp hLψδp
    (fun j ↦ by simpa only [hst_eq] using hψpδF j)
    (fun j ↦ by simpa only [hst_eq] using hψ'pδF j)
    (fun j ↦ by simpa only [hst_eq] using hψpδF' j)
  simpa only [hdrift] using hmain

end Proposition31

end Papers.arxiv_2307_06974
