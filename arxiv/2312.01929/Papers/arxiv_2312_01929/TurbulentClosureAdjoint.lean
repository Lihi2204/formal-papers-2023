module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pritpal Matharu, Bartosz Protas,
   "Adjoint-Based Enforcement of State Constraints in PDE Optimization Problems",
   arXiv:2312.01929 (v2), https://arxiv.org/abs/2312.01929v2, DOI:
   https://doi.org/10.1016/j.jcp.2024.113298. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_01929.TurbulentClosureEquations

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Adjoint 2D LES Optimization: Gateaux Differentials, Flux Linearization, and Space-Time Duality

Formalizes the Gâteaux differentials of the palinstrophy objective and enstrophy constraint, the
exact eddy-viscosity flux linearization (with genuine-carrier counterexamples and sharp repairs for
the paper's `eq:Pert` / `eq:AdjJ2` chain-rule discrepancy), periodic space-time adjoint duality,
and the specialized objective/enstrophy adjoint systems and gradient pairings (`arXiv:2312.01929v2`,
Section 3.3) under standard Lean axioms.

## Source correspondence

* `mp23a_v14x.tex` (`arXiv:2312.01929v2`): Section 3.3.

## Formalization Notes

* Section 3.3: in differentiating the Smagorinsky-type
  closure $\nu(s) = (\eta^3 \sqrt{s} + \nu_0)\,\varphi(s / s_{\max})$ with respect to $s =
  \|\nabla \tilde{\omega}\|^2$, the printed coefficient $d\nu/ds \cdot \varphi + (\eta^3 \sqrt{s}
  + \nu_0)/s_{\max} \cdot \varphi'$ repeats $\varphi$ and the $\varphi'$ term; the sharp derivative
  is $d\nu/ds = \frac{\eta^3}{2\sqrt{s}}\varphi(s / s_{\max}) + \frac{\eta^3\sqrt{s} + \nu_0}
  {s_{\max}} \varphi'(s / s_{\max})$ (verified by counterexamples
  `les_perturbation_chain_rule_counterexample`, `lesAdjointOp1_printed_ne` and repair
  `hasDerivAt_eddyFluxVec`).
-/

public section
noncomputable section
namespace Papers.arxiv_2312_01929

open Filter InnerProductSpace Laplacian MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal Gradient InnerProductSpace Matrix Topology

section GateauxDifferentials

private theorem torusBox_eq :
    torusBox = (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) ⁻¹' Ioo 0 (2 * Real.pi)) ∩
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) ⁻¹' Ioo 0 (2 * Real.pi)) := by
  ext x; simp [mem_torusBox_iff]

private theorem measurableSet_torusBox : MeasurableSet torusBox := by
  rw [torusBox_eq]
  exact (measurableSet_Ioo.preimage
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable).inter
    (measurableSet_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable)

private theorem isCompact_torusBoxClosure :
    IsCompact ((fun p : ℝ × ℝ ↦ vec2Mk p.1 p.2) '' (Icc 0 (2 * Real.pi) ×ˢ Icc 0 (2 * Real.pi))) :=
  (isCompact_Icc.prod isCompact_Icc).image continuous_vec2Mk

private theorem torusBox_subset_torusBoxClosure :
    torusBox ⊆ (fun p : ℝ × ℝ ↦ vec2Mk p.1 p.2) ''
      (Icc 0 (2 * Real.pi) ×ˢ Icc 0 (2 * Real.pi)) := fun x hx ↦
  ⟨(x 0, x 1), ⟨Ioo_subset_Icc_self ((mem_torusBox_iff x).mp hx).1,
    Ioo_subset_Icc_self ((mem_torusBox_iff x).mp hx).2⟩, vec2Mk_eta x⟩

private theorem volume_torusBox_ne_top : volume torusBox ≠ (∞ : ℝ≥0∞) :=
  ne_top_of_le_ne_top isCompact_torusBoxClosure.measure_lt_top.ne
    (measure_mono torusBox_subset_torusBoxClosure)

/-- Parametric differentiation under `torusIntegral` at $\epsilon = 0$ for $C^1$ integrands on
$\mathbb{R} \times \mathbb{R}^2$. -/
theorem hasDerivAt_torusIntegral {f f' : ℝ → Vec2 → ℝ}
    (hf : ContDiff ℝ 1 (fun p : ℝ × Vec2 ↦ f p.1 p.2))
    (hd : ∀ x : Vec2, ∀ ε : ℝ, HasDerivAt (fun r ↦ f r x) (f' ε x) ε) :
    HasDerivAt (fun ε ↦ torusIntegral (f ε)) (torusIntegral (f' 0)) 0 := by
  have hIO : ∀ {g : Vec2 → ℝ}, Continuous g →
      torusIntegral g = ∫ x in torusBox, g x ∂volume := fun hg ↦
    torusIntegral_eq_setIntegral (hg.continuousOn.integrableOn_of_subset_isCompact
      isCompact_torusBoxClosure measurableSet_torusBox torusBox_subset_torusBoxClosure
      volume_torusBox_ne_top)
  have heq_fd : (fun x : Vec2 ↦ fderiv ℝ (fun r ↦ f r x) 0) = fun x ↦
      (fderiv ℝ (fun p : ℝ × Vec2 ↦ f p.1 p.2) (0, x)).comp
        (ContinuousLinearMap.inl ℝ ℝ Vec2) := funext fun x ↦ by
    have hp : HasFDerivAt (fun r : ℝ ↦ (r, x)) (ContinuousLinearMap.inl ℝ ℝ Vec2) (0 : ℝ) := by
      simpa using (ContinuousLinearMap.inl ℝ ℝ Vec2).hasFDerivAt.const_add ((0 : ℝ), x)
    exact ((hf.differentiable one_ne_zero (0, x)).hasFDerivAt.comp (0 : ℝ) hp).fderiv
  have hcont_fd : Continuous fun x : Vec2 ↦ fderiv ℝ (fun r ↦ f r x) 0 := by
    rw [heq_fd]
    exact (ContinuousLinearMap.compL ℝ ℝ (ℝ × Vec2) ℝ).continuous₂.comp₂
      ((hf.continuous_fderiv one_ne_zero).comp (continuous_const.prodMk continuous_id))
      continuous_const
  have hf'_cont : Continuous (f' 0) := by
    rw [show f' 0 = fun x ↦ fderiv ℝ (fun r ↦ f r x) 0 1 from funext fun x ↦ (hd x 0).deriv.symm]
    exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.comp hcont_fd
  have hIOε (ε : ℝ) : torusIntegral (f ε) = ∫ x in torusBox, f ε x ∂volume :=
    hIO (hf.continuous.comp ((continuous_const (y := ε)).prodMk continuous_id))
  simp_rw [hIOε]; rw [hIO hf'_cont]
  have hfd := (hasFDerivAt_integral_of_contDiffOn (μ := volume) (f := f) (x₀ := (0 : ℝ))
    (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))
    isCompact_torusBoxClosure volume_torusBox_ne_top torusBox_subset_torusBoxClosure
    hf.contDiffOn).hasDerivAt
  refine hfd.congr_deriv ?_
  rw [ContinuousLinearMap.integral_apply
    (hcont_fd.continuousOn.integrableOn_of_subset_isCompact isCompact_torusBoxClosure
      measurableSet_torusBox torusBox_subset_torusBoxClosure volume_torusBox_ne_top) 1]
  exact setIntegral_congr_fun measurableSet_torusBox fun x _ ↦ (hd x 0).deriv

private theorem continuousOn_torusIntegral {T : ℝ} (hT : 0 ≤ T) {g : ℝ → Vec2 → ℝ}
    (hg : ContinuousOn (Function.uncurry g) (Icc 0 T ×ˢ univ)) :
    ContinuousOn (fun t ↦ torusIntegral (g t)) (Icc 0 T) := by
  let p2 : ℝ → ℝ := fun s ↦ (projIcc 0 (2 * Real.pi) Real.two_pi_pos.le s : ℝ)
  have hp2 : Continuous p2 := continuous_subtype_val.comp continuous_projIcc
  let G : (Icc 0 T × ℝ) × ℝ → ℝ := fun q ↦ g q.1.1.1 (vec2Mk (p2 q.1.2) (p2 q.2))
  have hG : Continuous G :=
    hg.comp_continuous ((continuous_subtype_val.comp continuous_fst.fst).prodMk
      (continuous_vec2Mk.comp ((hp2.comp continuous_fst.snd).prodMk (hp2.comp continuous_snd))))
      fun q ↦ ⟨q.1.1.2, trivial⟩
  have h1 : Continuous fun p : Icc 0 T × ℝ ↦ ∫ x₁ in (0 : ℝ)..(2 * Real.pi), G (p, x₁) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (p : Icc 0 T × ℝ) x₁ ↦ G (p, x₁)) hG 0 (2 * Real.pi)
  have h2 : Continuous fun t : Icc 0 T ↦
      ∫ x₀ in (0 : ℝ)..(2 * Real.pi), ∫ x₁ in (0 : ℝ)..(2 * Real.pi), G ((t, x₀), x₁) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (t : Icc 0 T) x₀ ↦ ∫ x₁ in (0 : ℝ)..(2 * Real.pi), G ((t, x₀), x₁)) h1 0
      (2 * Real.pi)
  refine (h2.comp (continuous_projIcc (h := hT))).continuousOn.congr fun t ht ↦ ?_
  simp only [Function.comp_apply, torusIntegral_def, projIcc_of_mem hT ht]
  refine intervalIntegral.integral_congr fun x₀ hx₀ ↦ intervalIntegral.integral_congr
    fun x₁ hx₁ ↦ ?_
  rw [uIcc_of_le Real.two_pi_pos.le] at hx₀ hx₁
  simp [G, p2, projIcc_of_mem Real.two_pi_pos.le hx₀, projIcc_of_mem Real.two_pi_pos.le hx₁]

/-- Spatial gradient of an affine perturbation $u + \epsilon v$ on `Vec2`. -/
theorem gradient_add_smul {u v : Vec2 → ℝ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (ε : ℝ) (x : Vec2) : ∇ (fun y ↦ u y + ε * v y) x = ∇ u x + ε • ∇ v x := by
  have hfd : fderiv ℝ (fun y ↦ u y + ε * v y) x = fderiv ℝ u x + ε • fderiv ℝ v x :=
    ((hu.differentiable one_ne_zero x).hasFDerivAt.add
      ((hv.differentiable one_ne_zero x).hasFDerivAt.const_mul ε)).fderiv
  change (InnerProductSpace.toDual ℝ Vec2).symm (fderiv ℝ (fun y ↦ u y + ε * v y) x) = _
  rw [hfd, map_add, map_smul]; rfl

/-- Exact quadratic expansion of `palinstrophy2D` under an affine perturbation $\tilde{\omega} +
\epsilon \tilde{\omega}'$. -/
theorem palinstrophy2D_add_smul {tw tw' : ℝ → Vec2 → ℝ} {t : ℝ}
    (htw : ContDiff ℝ 1 (tw t)) (htw' : ContDiff ℝ 1 (tw' t)) (ε : ℝ) :
    palinstrophy2D (fun s x ↦ tw s x + ε * tw' s x) t =
      palinstrophy2D tw t + ε * torusIntegral (fun x ↦ ⟪∇ (tw t) x, ∇ (tw' t) x⟫_ℝ) +
        ε ^ 2 * palinstrophy2D tw' t := by
  have hrew : (fun x ↦ ‖∇ (fun y ↦ tw t y + ε * tw' t y) x‖ ^ 2) = fun x ↦
      ‖∇ (tw t) x‖ ^ 2 + ((2 * ε) * ⟪∇ (tw t) x, ∇ (tw' t) x⟫_ℝ +
        ε ^ 2 * ‖∇ (tw' t) x‖ ^ 2) := funext fun x ↦ by
    rw [gradient_add_smul htw htw' ε x, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs, inner_smul_right]; ring
  have hc0 : Continuous (fun x ↦ ‖∇ (tw t) x‖ ^ 2) := (continuous_gradient htw).norm.pow 2
  have hc1 : Continuous (fun x ↦ (2 * ε) * ⟪∇ (tw t) x, ∇ (tw' t) x⟫_ℝ) :=
    continuous_const.mul ((continuous_gradient htw).inner (continuous_gradient htw'))
  have hc2 : Continuous (fun x ↦ ε ^ 2 * ‖∇ (tw' t) x‖ ^ 2) :=
    continuous_const.mul ((continuous_gradient htw').norm.pow 2)
  have hc12 : Continuous (fun x ↦ (2 * ε) * ⟪∇ (tw t) x, ∇ (tw' t) x⟫_ℝ +
      ε ^ 2 * ‖∇ (tw' t) x‖ ^ 2) := hc1.add hc2
  rw [palinstrophy2D_def, hrew, torusIntegral_add hc0 hc12, torusIntegral_add hc1 hc2,
    torusIntegral_const_mul, torusIntegral_const_mul, palinstrophy2D_def, palinstrophy2D_def]; ring

/-- Gâteaux derivative of instantaneous 2D palinstrophy `palinstrophy2D` under an affine
perturbation $\tilde{\omega} + \epsilon \tilde{\omega}'$ at $\epsilon = 0$. -/
theorem hasDerivAt_palinstrophy2D_perturbation {tw tw' : ℝ → Vec2 → ℝ} {t : ℝ}
    (htw : ContDiff ℝ 2 (tw t)) (htw' : ContDiff ℝ 1 (tw' t))
    (htw_per : IsDoublyTwoPiPeriodic (tw t)) (htw'_per : IsDoublyTwoPiPeriodic (tw' t)) :
    HasDerivAt (fun ε ↦ palinstrophy2D (fun s x ↦ tw s x + ε * tw' s x) t)
      (-torusIntegral (fun x ↦ Δ (tw t) x * tw' t x)) 0 := by
  rw [show (fun ε ↦ palinstrophy2D (fun s x ↦ tw s x + ε * tw' s x) t) = fun ε ↦
      palinstrophy2D tw t + ε * torusIntegral (fun x ↦ ⟪∇ (tw t) x, ∇ (tw' t) x⟫_ℝ) +
        ε ^ 2 * palinstrophy2D tw' t from
    funext (palinstrophy2D_add_smul (htw.of_le (by norm_num)) htw')]
  have hd1 := ((hasDerivAt_id' (0 : ℝ)).mul_const
    (torusIntegral (fun x ↦ ⟪∇ (tw t) x, ∇ (tw' t) x⟫_ℝ))).const_add (palinstrophy2D tw t)
  refine (hd1.add ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (palinstrophy2D tw' t))).congr_deriv ?_
  simp [torusIntegral_laplacian_mul htw htw' htw_per htw'_per]

/-- Gâteaux differential `\label{eq:dJ2}` of `closureObjective` under an affine state
perturbation $\tilde{\omega} + \epsilon \tilde{\omega}'$. -/
theorem hasDerivAt_closureObjective_perturbation {T D : ℝ} {Ptarget : ℝ → ℝ}
    {tw tw' : ℝ → Vec2 → ℝ} (hT : 0 ≤ T) (hP : ContinuousOn Ptarget (Icc 0 T))
    (htw : ∀ t ∈ Icc 0 T, ContDiff ℝ 2 (tw t) ∧ IsDoublyTwoPiPeriodic (tw t))
    (htw' : ∀ t ∈ Icc 0 T, ContDiff ℝ 1 (tw' t) ∧ IsDoublyTwoPiPeriodic (tw' t))
    (hgrad : ContinuousOn (fun p : ℝ × Vec2 ↦ ∇ (tw p.1) p.2) (Icc 0 T ×ˢ univ))
    (hgrad' : ContinuousOn (fun p : ℝ × Vec2 ↦ ∇ (tw' p.1) p.2) (Icc 0 T ×ˢ univ)) :
    HasDerivAt (fun ε ↦ closureObjective T D Ptarget (fun s x ↦ tw s x + ε * tw' s x))
      ((1 / D) * ∫ t in (0 : ℝ)..T, (Ptarget t - palinstrophy2D tw t) *
        torusIntegral (fun x ↦ Δ (tw t) x * tw' t x)) 0 := by
  let P₀ : ℝ → ℝ := palinstrophy2D tw
  let P₁ : ℝ → ℝ := fun t ↦ torusIntegral (fun x ↦ ⟪∇ (tw t) x, ∇ (tw' t) x⟫_ℝ)
  let P₂ : ℝ → ℝ := palinstrophy2D tw'
  have hcP₀ : ContinuousOn P₀ (Icc 0 T) := by
    rw [show P₀ = fun t ↦ (1 / 2 : ℝ) * torusIntegral (fun x ↦ ‖∇ (tw t) x‖ ^ 2) from
      funext (palinstrophy2D_def tw)]
    exact continuousOn_const.mul
      (continuousOn_torusIntegral hT (g := fun t x ↦ ‖∇ (tw t) x‖ ^ 2) (hgrad.norm.pow 2))
  have hcP₁ : ContinuousOn P₁ (Icc 0 T) :=
    continuousOn_torusIntegral hT (g := fun t x ↦ ⟪∇ (tw t) x, ∇ (tw' t) x⟫_ℝ) (hgrad.inner hgrad')
  have hcP₂ : ContinuousOn P₂ (Icc 0 T) := by
    rw [show P₂ = fun t ↦ (1 / 2 : ℝ) * torusIntegral (fun x ↦ ‖∇ (tw' t) x‖ ^ 2) from
      funext (palinstrophy2D_def tw')]
    exact continuousOn_const.mul
      (continuousOn_torusIntegral hT (g := fun t x ↦ ‖∇ (tw' t) x‖ ^ 2) (hgrad'.norm.pow 2))
  have hi₀ : IntervalIntegrable (fun t ↦ (Ptarget t - P₀ t) ^ 2) volume 0 T :=
    ((hP.sub hcP₀).pow 2).intervalIntegrable_of_Icc (μ := volume) hT
  have hi₁ : IntervalIntegrable (fun t ↦ -2 * ((Ptarget t - P₀ t) * P₁ t)) volume 0 T :=
    ((continuousOn_const (c := (-2 : ℝ))).mul
      ((hP.sub hcP₀).mul hcP₁)).intervalIntegrable_of_Icc (μ := volume) hT
  have hi₂ : IntervalIntegrable (fun t ↦ P₁ t ^ 2 - 2 * ((Ptarget t - P₀ t) * P₂ t))
      volume 0 T :=
    ((hcP₁.pow 2).sub ((continuousOn_const (c := (2 : ℝ))).mul
      ((hP.sub hcP₀).mul hcP₂))).intervalIntegrable_of_Icc (μ := volume) hT
  have hi₃ : IntervalIntegrable (fun t ↦ 2 * (P₁ t * P₂ t)) volume 0 T :=
    ((continuousOn_const (c := (2 : ℝ))).mul (hcP₁.mul hcP₂)).intervalIntegrable_of_Icc
      (μ := volume) hT
  have hi₄ : IntervalIntegrable (fun t ↦ P₂ t ^ 2) volume 0 T :=
    (hcP₂.pow 2).intervalIntegrable_of_Icc (μ := volume) hT
  let c₀ := ∫ t in (0 : ℝ)..T, (Ptarget t - P₀ t) ^ 2
  let c₁ := ∫ t in (0 : ℝ)..T, -2 * ((Ptarget t - P₀ t) * P₁ t)
  let c₂ := ∫ t in (0 : ℝ)..T, P₁ t ^ 2 - 2 * ((Ptarget t - P₀ t) * P₂ t)
  let c₃ := ∫ t in (0 : ℝ)..T, 2 * (P₁ t * P₂ t)
  let c₄ := ∫ t in (0 : ℝ)..T, P₂ t ^ 2
  rw [show (fun ε ↦ closureObjective T D Ptarget (fun s x ↦ tw s x + ε * tw' s x)) = fun ε ↦
      (1 / (2 * D)) * (c₀ + ε * c₁ + ε ^ 2 * c₂ + ε ^ 3 * c₃ + ε ^ 4 * c₄) from funext fun ε ↦ by
    rw [closureObjective_def]; congr 1
    have hcongr : ∫ t in (0 : ℝ)..T,
          (Ptarget t - palinstrophy2D (fun s x ↦ tw s x + ε * tw' s x) t) ^ 2 =
        ∫ t in (0 : ℝ)..T, (Ptarget t - P₀ t) ^ 2 + ε * (-2 * ((Ptarget t - P₀ t) * P₁ t)) +
          ε ^ 2 * (P₁ t ^ 2 - 2 * ((Ptarget t - P₀ t) * P₂ t)) + ε ^ 3 * (2 * (P₁ t * P₂ t)) +
          ε ^ 4 * P₂ t ^ 2 :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le hT] at ht
        rw [palinstrophy2D_add_smul ((htw t ht).1.of_le (by norm_num)) (htw' t ht).1 ε]
        change (Ptarget t - (P₀ t + ε * P₁ t + ε ^ 2 * P₂ t)) ^ 2 = _
        ring
    rw [hcongr, intervalIntegral.integral_add
        (((hi₀.add (hi₁.const_mul ε)).add (hi₂.const_mul (ε ^ 2))).add (hi₃.const_mul (ε ^ 3)))
        (hi₄.const_mul (ε ^ 4)),
      intervalIntegral.integral_add ((hi₀.add (hi₁.const_mul ε)).add (hi₂.const_mul (ε ^ 2)))
        (hi₃.const_mul (ε ^ 3)),
      intervalIntegral.integral_add (hi₀.add (hi₁.const_mul ε)) (hi₂.const_mul (ε ^ 2)),
      intervalIntegral.integral_add hi₀ (hi₁.const_mul ε)]
    simp only [intervalIntegral.integral_const_mul, c₀, c₁, c₂, c₃, c₄]]
  have h1 := ((hasDerivAt_id' (0 : ℝ)).mul_const c₁).const_add c₀
  refine ((((h1.add ((hasDerivAt_pow 2 0).mul_const c₂)).add
    ((hasDerivAt_pow 3 0).mul_const c₃)).add
    ((hasDerivAt_pow 4 0).mul_const c₄)).const_mul (1 / (2 * D))).congr_deriv ?_
  have hibp : c₁ = 2 * ∫ t in (0 : ℝ)..T,
      (Ptarget t - P₀ t) * torusIntegral (fun x ↦ Δ (tw t) x * tw' t x) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hT] at ht
    have hlap := torusIntegral_laplacian_mul (htw t ht).1 (htw' t ht).1 (htw t ht).2 (htw' t ht).2
    have hP1 : P₁ t = -torusIntegral (fun x ↦ Δ (tw t) x * tw' t x) := by dsimp only [P₁]; linarith
    rw [hP1]; ring
  rw [hibp]; simp [P₀]; ring

/-- Exact quadratic expansion of `enstrophy2D` under an affine perturbation $\tilde{\omega} +
\epsilon \tilde{\omega}'$. -/
theorem enstrophy2D_add_smul {tw tw' : ℝ → Vec2 → ℝ} {t : ℝ}
    (htw : Continuous (tw t)) (htw' : Continuous (tw' t)) (ε : ℝ) :
    enstrophy2D (fun s x ↦ tw s x + ε * tw' s x) t =
      enstrophy2D tw t + ε * torusIntegral (fun x ↦ tw t x * tw' t x) +
        ε ^ 2 * enstrophy2D tw' t := by
  have hrew : (fun x ↦ (tw t x + ε * tw' t x) ^ 2) = fun x ↦
      tw t x ^ 2 + ((2 * ε) * (tw t x * tw' t x) + ε ^ 2 * tw' t x ^ 2) := funext fun x ↦ by ring
  have hc0 : Continuous (fun x ↦ tw t x ^ 2) := htw.pow 2
  have hc1 : Continuous (fun x ↦ (2 * ε) * (tw t x * tw' t x)) :=
    continuous_const.mul (htw.mul htw')
  have hc2 : Continuous (fun x ↦ ε ^ 2 * tw' t x ^ 2) := continuous_const.mul (htw'.pow 2)
  have hc12 : Continuous (fun x ↦ (2 * ε) * (tw t x * tw' t x) + ε ^ 2 * tw' t x ^ 2) :=
    hc1.add hc2
  rw [enstrophy2D_def, hrew, torusIntegral_add hc0 hc12, torusIntegral_add hc1 hc2,
    torusIntegral_const_mul, torusIntegral_const_mul, enstrophy2D_def, enstrophy2D_def]; ring

/-- Gâteaux differential `\label{eq:RieszE0}` of `closureAvgEnstrophy` under an affine state
perturbation $\tilde{\omega} + \epsilon \tilde{\omega}'$. -/
theorem hasDerivAt_closureAvgEnstrophy_perturbation {T : ℝ} {tw tw' : ℝ → Vec2 → ℝ}
    (hT : 0 ≤ T) (htw : ContinuousOn (Function.uncurry tw) (Icc 0 T ×ˢ univ))
    (htw' : ContinuousOn (Function.uncurry tw') (Icc 0 T ×ˢ univ)) :
    HasDerivAt (fun ε ↦ closureAvgEnstrophy T (fun s x ↦ tw s x + ε * tw' s x))
      (T⁻¹ * ∫ t in (0 : ℝ)..T, torusIntegral (fun x ↦ tw t x * tw' t x)) 0 := by
  let E₀ : ℝ → ℝ := enstrophy2D tw
  let E₁ : ℝ → ℝ := fun t ↦ torusIntegral (fun x ↦ tw t x * tw' t x)
  let E₂ : ℝ → ℝ := enstrophy2D tw'
  have hcE₀ : ContinuousOn E₀ (Icc 0 T) := by
    rw [show E₀ = fun t ↦ (1 / 2 : ℝ) * torusIntegral (fun x ↦ tw t x ^ 2) from
      funext (enstrophy2D_def tw)]
    exact continuousOn_const.mul
      (continuousOn_torusIntegral hT (g := fun t x ↦ tw t x ^ 2) (htw.pow 2))
  have hcE₁ : ContinuousOn E₁ (Icc 0 T) :=
    continuousOn_torusIntegral hT (g := fun t x ↦ tw t x * tw' t x) (htw.mul htw')
  have hcE₂ : ContinuousOn E₂ (Icc 0 T) := by
    rw [show E₂ = fun t ↦ (1 / 2 : ℝ) * torusIntegral (fun x ↦ tw' t x ^ 2) from
      funext (enstrophy2D_def tw')]
    exact continuousOn_const.mul
      (continuousOn_torusIntegral hT (g := fun t x ↦ tw' t x ^ 2) (htw'.pow 2))
  have hi₀ : IntervalIntegrable E₀ volume 0 T := hcE₀.intervalIntegrable_of_Icc (μ := volume) hT
  have hi₁ : IntervalIntegrable E₁ volume 0 T := hcE₁.intervalIntegrable_of_Icc (μ := volume) hT
  have hi₂ : IntervalIntegrable E₂ volume 0 T := hcE₂.intervalIntegrable_of_Icc (μ := volume) hT
  rw [show (fun ε ↦ closureAvgEnstrophy T (fun s x ↦ tw s x + ε * tw' s x)) = fun ε ↦
      T⁻¹ * ((∫ t in (0 : ℝ)..T, E₀ t) + ε * (∫ t in (0 : ℝ)..T, E₁ t) +
        ε ^ 2 * (∫ t in (0 : ℝ)..T, E₂ t)) from funext fun ε ↦ by
    rw [closureAvgEnstrophy_def, timeAvg_def]; congr 1
    have hcongr : ∫ t in (0 : ℝ)..T, enstrophy2D (fun s x ↦ tw s x + ε * tw' s x) t =
        ∫ t in (0 : ℝ)..T, E₀ t + ε * E₁ t + ε ^ 2 * E₂ t :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le hT] at ht
        exact enstrophy2D_add_smul
          (htw.comp_continuous (continuous_const.prodMk continuous_id) fun _ ↦ ⟨ht, trivial⟩)
          (htw'.comp_continuous (continuous_const.prodMk continuous_id) fun _ ↦ ⟨ht, trivial⟩) ε
    rw [hcongr, intervalIntegral.integral_add (hi₀.add (hi₁.const_mul ε)) (hi₂.const_mul (ε ^ 2)),
      intervalIntegral.integral_add hi₀ (hi₁.const_mul ε),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]]
  have h1 := ((hasDerivAt_id' (0 : ℝ)).mul_const (∫ t in (0 : ℝ)..T, E₁ t)).const_add
    (∫ t in (0 : ℝ)..T, E₀ t)
  refine ((h1.add ((hasDerivAt_pow 2 0).mul_const (∫ t in (0 : ℝ)..T, E₂ t))).const_mul
    T⁻¹).congr_deriv ?_
  simp [E₁]

end GateauxDifferentials

section EddyViscosityLinearization

/-- Exact state-derivative $\frac{d\nu}{ds}(s)$ of `eddyViscosity η ν₀ smax φ` for $s > 0$. -/
def eddyViscosityDerivS (η ν₀ smax : ℝ) (φ φ' : ℝ → ℝ) (s : ℝ) : ℝ :=
  (η ^ 3 / (2 * Real.sqrt s)) * φ (s / smax) + ((η ^ 3 * Real.sqrt s + ν₀) / smax) * φ' (s / smax)

theorem eddyViscosityDerivS_def (η ν₀ smax φ φ' s) : eddyViscosityDerivS η ν₀ smax φ φ' s =
    (η ^ 3 / (2 * Real.sqrt s)) * φ (s / smax) +
      ((η ^ 3 * Real.sqrt s + ν₀) / smax) * φ' (s / smax) := by rfl

/-- Printed erratum coefficient in `mp23a_v14x.tex` `\label{eq:Pert}` / `\label{eq:AdjJ2}`. -/
def eddyViscosityDerivSPrinted (η ν₀ smax : ℝ) (φ φ' : ℝ → ℝ) (s : ℝ) : ℝ :=
  eddyViscosityDerivS η ν₀ smax φ φ' s * φ (s / smax) +
    ((η ^ 3 * Real.sqrt s + ν₀) / smax) * φ' (s / smax)

theorem eddyViscosityDerivSPrinted_def (η ν₀ smax φ φ' s) :
    eddyViscosityDerivSPrinted η ν₀ smax φ φ' s =
      eddyViscosityDerivS η ν₀ smax φ φ' s * φ (s / smax) +
        ((η ^ 3 * Real.sqrt s + ν₀) / smax) * φ' (s / smax) := by rfl

/-- Exact 1D derivative `HasDerivAt` of `eddyViscosity η ν₀ smax φ` at $s > 0$. -/
theorem hasDerivAt_eddyViscosity {η ν₀ smax s : ℝ} {φ φ' : ℝ → ℝ} (hs : 0 < s)
    (hsmax : 0 < smax) (hφ : HasDerivAt φ (φ' (s / smax)) (s / smax)) :
    HasDerivAt (eddyViscosity η ν₀ smax φ) (eddyViscosityDerivS η ν₀ smax φ φ' s) s := by
  rw [show eddyViscosity η ν₀ smax φ = fun r ↦ (η ^ 3 * Real.sqrt r + ν₀) * φ (r / smax) from
    funext fun r ↦ by rw [eddyViscosity_def, eddyViscosityBase_def]]
  have hbase := ((Real.hasDerivAt_sqrt hs.ne').const_mul (η ^ 3)).add_const ν₀
  have hcomp := hφ.comp s (by simpa using (hasDerivAt_id s).div_const smax)
  refine (hbase.mul hcomp).congr_deriv ?_
  rw [eddyViscosityDerivS_def]; dsimp [Function.comp_def]; field_simp [hsmax.ne']

/-- State-dependent diffusive eddy flux vector $(\nu_N + \nu(\|g\|^2; \varphi))\,g$. -/
def eddyFluxVec (νN η ν₀ smax : ℝ) (φ : ℝ → ℝ) (g : Vec2) : Vec2 :=
  (νN + eddyViscosity η ν₀ smax φ (‖g‖ ^ 2)) • g

theorem eddyFluxVec_def (νN η ν₀ smax φ g) :
    eddyFluxVec νN η ν₀ smax φ g = (νN + eddyViscosity η ν₀ smax φ (‖g‖ ^ 2)) • g := by rfl

/-- Exact directional linearization of `eddyFluxVec` at gradient $g$ in direction $h$. -/
def eddyFluxLinearized (νN η ν₀ smax : ℝ) (φ φ' : ℝ → ℝ) (g h : Vec2) : Vec2 :=
  (2 * ⟪g, h⟫_ℝ * eddyViscosityDerivS η ν₀ smax φ φ' (‖g‖ ^ 2)) • g +
    (νN + eddyViscosity η ν₀ smax φ (‖g‖ ^ 2)) • h

theorem eddyFluxLinearized_def (νN η ν₀ smax φ φ' g h) : eddyFluxLinearized νN η ν₀ smax φ φ' g h =
    (2 * ⟪g, h⟫_ℝ * eddyViscosityDerivS η ν₀ smax φ φ' (‖g‖ ^ 2)) • g +
      (νN + eddyViscosity η ν₀ smax φ (‖g‖ ^ 2)) • h := by rfl

/-- Exact Gateaux derivative of `eddyFluxVec` along $g + r h$ at $r = 0$ when $g \neq 0$. -/
theorem hasDerivAt_eddyFluxVec {νN η ν₀ smax : ℝ} {φ φ' : ℝ → ℝ} {g h : Vec2}
    (hg : g ≠ 0) (hsmax : 0 < smax)
    (hφ : HasDerivAt φ (φ' (‖g‖ ^ 2 / smax)) (‖g‖ ^ 2 / smax)) :
    HasDerivAt (fun r : ℝ ↦ eddyFluxVec νN η ν₀ smax φ (g + r • h))
      (eddyFluxLinearized νN η ν₀ smax φ φ' g h) 0 := by
  have hnorm : HasDerivAt (fun r : ℝ ↦ ‖g + r • h‖ ^ 2) (2 * ⟪g, h⟫_ℝ) 0 := by
    rw [show (fun r : ℝ ↦ ‖g + r • h‖ ^ 2) = fun r ↦
        ‖g‖ ^ 2 + r * (2 * ⟪g, h⟫_ℝ) + r ^ 2 * ‖h‖ ^ 2 from funext fun r ↦ by
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right]; ring]
    refine ((((hasDerivAt_id' (0 : ℝ)).mul_const (2 * ⟪g, h⟫_ℝ)).const_add (‖g‖ ^ 2)).add
      ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (‖h‖ ^ 2))).congr_deriv ?_
    rw [show (2 : ℕ) - 1 = 1 from rfl]; simp
  have hev : HasDerivAt (eddyViscosity η ν₀ smax φ)
      (eddyViscosityDerivS η ν₀ smax φ φ' (‖g‖ ^ 2)) (‖g + (0 : ℝ) • h‖ ^ 2) := by
    simpa using hasDerivAt_eddyViscosity (η := η) (ν₀ := ν₀)
      (sq_pos_of_pos (norm_pos_iff.mpr hg)) hsmax hφ
  have hscalar : HasDerivAt (fun r : ℝ ↦ νN + eddyViscosity η ν₀ smax φ (‖g + r • h‖ ^ 2))
      (eddyViscosityDerivS η ν₀ smax φ φ' (‖g‖ ^ 2) * (2 * ⟪g, h⟫_ℝ)) 0 := by
    simpa [Function.comp_def] using (hev.comp (0 : ℝ) hnorm).const_add νN
  have hvec : HasDerivAt (fun r : ℝ ↦ g + r • h) h 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add g
  rw [show (fun r : ℝ ↦ eddyFluxVec νN η ν₀ smax φ (g + r • h)) =
      fun r : ℝ ↦ (νN + eddyViscosity η ν₀ smax φ (‖g + r • h‖ ^ 2)) • (g + r • h) from
    funext fun r ↦ eddyFluxVec_def _ _ _ _ _ _]
  refine (hscalar.smul hvec).congr_deriv ?_
  rw [eddyFluxLinearized_def, zero_smul, add_zero]; module

/-- Gateaux derivative of `eddyFluxVec` at the origin $g = 0$ when $\varphi$ is continuous from
the right at $0$ and $0 \le s_{\max}$. -/
theorem hasDerivAt_eddyFluxVec_zero {νN η ν₀ smax : ℝ} {φ : ℝ → ℝ} (h₀ : 0 ≤ smax)
    (hφ : ContinuousWithinAt φ (Ici 0) 0) (h : Vec2) :
    HasDerivAt (fun r : ℝ ↦ eddyFluxVec νN η ν₀ smax φ (r • h)) ((νN + ν₀ * φ 0) • h) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hten_arg : Tendsto (fun r : ℝ ↦ ‖r • h‖ ^ 2 / smax) (𝓝[≠] 0) (𝓝[Ici 0] 0) := by
    have hc : Continuous (fun r : ℝ ↦ ‖r • h‖ ^ 2 / smax) :=
      ((continuous_id.smul continuous_const).norm.pow 2).div_const smax
    exact tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds,
       Eventually.of_forall fun r ↦ div_nonneg (sq_nonneg _) h₀⟩
  have hten_sq : Tendsto (fun r : ℝ ↦ Real.sqrt (‖r • h‖ ^ 2)) (𝓝[≠] 0) (𝓝 0) := by
    have hc : Continuous (fun r : ℝ ↦ Real.sqrt (‖r • h‖ ^ 2)) :=
      ((continuous_id.smul continuous_const).norm.pow 2).sqrt
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hten_c : Tendsto (fun r : ℝ ↦ (νN + eddyViscosity η ν₀ smax φ (‖r • h‖ ^ 2)) • h)
      (𝓝[≠] 0) (𝓝 ((νN + ν₀ * φ 0) • h)) := by
    simp_rw [eddyViscosity_def, eddyViscosityBase_def]
    have hcoeff : Tendsto (fun r : ℝ ↦ νN + (η ^ 3 * Real.sqrt (‖r • h‖ ^ 2) + ν₀) *
        φ (‖r • h‖ ^ 2 / smax)) (𝓝[≠] 0) (𝓝 (νN + ν₀ * φ 0)) := by
      simpa [mul_zero, zero_add] using tendsto_const_nhds.add
        (((tendsto_const_nhds.mul hten_sq).add tendsto_const_nhds).mul (hφ.tendsto.comp hten_arg))
    exact hcoeff.smul_const h
  refine hten_c.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : r ≠ 0)
  simp only [slope, zero_smul, eddyFluxVec_def, smul_zero, sub_zero, vsub_eq_sub, smul_smul]
  rw [mul_left_comm, inv_mul_cancel₀ hr, mul_one]

/-- Symmetry of the linearized eddy-flux bilinear form `eddyFluxLinearized`. -/
theorem inner_eddyFluxLinearized_symm (νN η ν₀ smax : ℝ) (φ φ' : ℝ → ℝ) (g h₁ h₂ : Vec2) :
    ⟪eddyFluxLinearized νN η ν₀ smax φ φ' g h₁, h₂⟫_ℝ =
      ⟪h₁, eddyFluxLinearized νN η ν₀ smax φ φ' g h₂⟫_ℝ := by
  simp only [eddyFluxLinearized_def, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, conj_trivial]; rw [real_inner_comm h₁ g]; ring

/-- Counterexample demonstrating the chain-rule discrepancy in `mp23a_v14x.tex` `\label{eq:Pert}`
and `\label{eq:AdjJ2}` at $\eta = 1$, $\nu_0 = 1$, $s_{\max} = 1$, $\varphi \equiv 2$,
$\varphi' \equiv 0$, $g = (1, 0)$, and $g' = (1, 0)$ for every $\nu_N \in \mathbb{R}$. -/
theorem les_perturbation_chain_rule_counterexample (νN : ℝ) :
    let g : Vec2 := vec2Mk 1 0
    let g' : Vec2 := vec2Mk 1 0
    let φ : ℝ → ℝ := fun _ ↦ 2
    let φ' : ℝ → ℝ := fun _ ↦ 0
    HasDerivAt (fun r : ℝ ↦ eddyFluxVec νN 1 1 1 φ (g + r • g'))
      (eddyFluxLinearized νN 1 1 1 φ φ' g g') 0 ∧
      eddyFluxLinearized νN 1 1 1 φ φ' g g' ≠
        (2 * ⟪g, g'⟫_ℝ * eddyViscosityDerivSPrinted 1 1 1 φ φ' (‖g‖ ^ 2)) • g +
          (νN + eddyViscosity 1 1 1 φ (‖g‖ ^ 2)) • g' := by
  intro g g' φ φ'
  have hg_norm : ‖g‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, inner_vec2_eq]; simp [g]
  have hgg' : ⟪g, g'⟫_ℝ = 1 := by rw [inner_vec2_eq]; simp [g, g']
  have hg0 : g ≠ 0 := fun h ↦ by have := congr_arg (fun v : Vec2 ↦ v 0) h; simp [g] at this
  refine ⟨hasDerivAt_eddyFluxVec hg0 one_pos (by simpa [φ'] using hasDerivAt_const _ (2 : ℝ)),
    fun heq ↦ ?_⟩
  have h0 := congr_arg (fun v : Vec2 ↦ v 0) heq
  simp only [eddyFluxLinearized_def, eddyViscosityDerivS_def, eddyViscosityDerivSPrinted_def,
    eddyViscosity_def, eddyViscosityBase_def, hg_norm, hgg', Real.sqrt_one, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, φ, φ', g, g', vec2Mk_apply_zero] at h0
  linarith

end EddyViscosityLinearization

section LinearizedAndAdjointDuality

/-- First component of the linearized 2D LES vorticity operator
$\mathcal{K}_1[\tilde{\omega}', \tilde{\psi}']$ from `\label{eq:Pert}`. -/
def lesLinearOp1 (T νN α η ν₀ smax : ℝ) (φ φ' : ℝ → ℝ)
    (tw tψ tw' tψ' : ℝ → Vec2 → ℝ) (t : ℝ) (x : Vec2) : ℝ :=
  derivWithin (fun s ↦ tw' s x) (Icc 0 T) t + ⟪perpGrad (tψ' t) x, ∇ (tw t) x⟫_ℝ +
    ⟪perpGrad (tψ t) x, ∇ (tw' t) x⟫_ℝ + α * tw' t x - TauCeti.PDE.pointwiseDiv (fun y ↦
      eddyFluxLinearized νN η ν₀ smax φ φ' (∇ (tw t) y) (∇ (tw' t) y)) x

theorem lesLinearOp1_def (T νN α η ν₀ smax φ φ' tw tψ tw' tψ' t x) :
    lesLinearOp1 T νN α η ν₀ smax φ φ' tw tψ tw' tψ' t x =
      derivWithin (fun s ↦ tw' s x) (Icc 0 T) t + ⟪perpGrad (tψ' t) x, ∇ (tw t) x⟫_ℝ +
        ⟪perpGrad (tψ t) x, ∇ (tw' t) x⟫_ℝ + α * tw' t x - TauCeti.PDE.pointwiseDiv (fun y ↦
          eddyFluxLinearized νN η ν₀ smax φ φ' (∇ (tw t) y) (∇ (tw' t) y)) x := by rfl

/-- Second component of the linearized 2D LES vorticity operator
$\mathcal{K}_2[\tilde{\omega}', \tilde{\psi}'] = \Delta \tilde{\psi}' + \tilde{\omega}'$. -/
def lesLinearOp2 (tw' tψ' : ℝ → Vec2 → ℝ) (t : ℝ) (x : Vec2) : ℝ := Δ (tψ' t) x + tw' t x
theorem lesLinearOp2_def (tw' tψ' t x) : lesLinearOp2 tw' tψ' t x = Δ (tψ' t) x + tw' t x := by rfl

/-- First component of the adjoint 2D LES vorticity operator
$\mathcal{K}^*_1[\tilde{\omega}^*, \tilde{\psi}^*]$ from `\label{eq:AdjJ2}`. -/
def lesAdjointOp1 (T νN α η ν₀ smax : ℝ) (φ φ' : ℝ → ℝ)
    (tw tψ twStar tψStar : ℝ → Vec2 → ℝ) (t : ℝ) (x : Vec2) : ℝ :=
  -derivWithin (fun s ↦ twStar s x) (Icc 0 T) t - ⟪perpGrad (tψ t) x, ∇ (twStar t) x⟫_ℝ +
    α * twStar t x + tψStar t x - TauCeti.PDE.pointwiseDiv (fun y ↦
      eddyFluxLinearized νN η ν₀ smax φ φ' (∇ (tw t) y) (∇ (twStar t) y)) x

theorem lesAdjointOp1_def (T νN α η ν₀ smax φ φ' tw tψ twStar tψStar t x) :
    lesAdjointOp1 T νN α η ν₀ smax φ φ' tw tψ twStar tψStar t x =
      -derivWithin (fun s ↦ twStar s x) (Icc 0 T) t - ⟪perpGrad (tψ t) x, ∇ (twStar t) x⟫_ℝ +
        α * twStar t x + tψStar t x - TauCeti.PDE.pointwiseDiv (fun y ↦
          eddyFluxLinearized νN η ν₀ smax φ φ' (∇ (tw t) y) (∇ (twStar t) y)) x := by rfl

/-- Second component of the adjoint 2D LES vorticity operator
$\mathcal{K}^*_2[\tilde{\omega}^*, \tilde{\psi}^*] =
\Delta \tilde{\psi}^* - \nabla^\perp \cdot (\tilde{\omega}^* \nabla \tilde{\omega})$. -/
def lesAdjointOp2 (tw twStar tψStar : ℝ → Vec2 → ℝ) (t : ℝ) (x : Vec2) : ℝ :=
  Δ (tψStar t) x - perpDiv (fun y ↦ twStar t y • ∇ (tw t) y) x

theorem lesAdjointOp2_def (tw twStar tψStar t x) : lesAdjointOp2 tw twStar tψStar t x =
    Δ (tψStar t) x - perpDiv (fun y ↦ twStar t y • ∇ (tw t) y) x := by rfl

/-- Classical solution predicate for the linearized LES perturbation system `\label{eq:Pert}`
driven by a control perturbation $d\varphi$ with zero initial vorticity perturbation. -/
def SolvesLESPerturbation (T νN α η ν₀ smax : ℝ) (φ φ' dφ : ℝ → ℝ)
    (tw tψ tw' tψ' : ℝ → Vec2 → ℝ) : Prop :=
  0 < T ∧ 0 < smax ∧
    (∀ t ∈ Icc 0 T, ContDiff ℝ 2 (tw' t) ∧ ContDiff ℝ 2 (tψ' t) ∧
      IsDoublyTwoPiPeriodic (tw' t) ∧ IsDoublyTwoPiPeriodic (tψ' t)) ∧
    (∀ x : Vec2, ContDiffOn ℝ 1 (fun t ↦ tw' t x) (Icc 0 T)) ∧
    (∀ t ∈ Ioc 0 T, ContDiff ℝ 1 (fun y ↦
      (eddyViscosityBase η ν₀ (‖∇ (tw t) y‖ ^ 2) * dφ (‖∇ (tw t) y‖ ^ 2 / smax)) •
        ∇ (tw t) y)) ∧
    (∀ t ∈ Ioc 0 T, ∀ x : Vec2,
      lesLinearOp1 T νN α η ν₀ smax φ φ' tw tψ tw' tψ' t x = TauCeti.PDE.pointwiseDiv (fun y ↦
        (eddyViscosityBase η ν₀ (‖∇ (tw t) y‖ ^ 2) * dφ (‖∇ (tw t) y‖ ^ 2 / smax)) •
          ∇ (tw t) y) x ∧ lesLinearOp2 tw' tψ' t x = 0) ∧
    (∀ x : Vec2, tw' 0 x = 0)

theorem solvesLESPerturbation_def (T νN α η ν₀ smax φ φ' dφ tw tψ tw' tψ') :
    SolvesLESPerturbation T νN α η ν₀ smax φ φ' dφ tw tψ tw' tψ' ↔ 0 < T ∧ 0 < smax ∧
      (∀ t ∈ Icc 0 T, ContDiff ℝ 2 (tw' t) ∧ ContDiff ℝ 2 (tψ' t) ∧
        IsDoublyTwoPiPeriodic (tw' t) ∧ IsDoublyTwoPiPeriodic (tψ' t)) ∧
      (∀ x : Vec2, ContDiffOn ℝ 1 (fun t ↦ tw' t x) (Icc 0 T)) ∧
      (∀ t ∈ Ioc 0 T, ContDiff ℝ 1 (fun y ↦
        (eddyViscosityBase η ν₀ (‖∇ (tw t) y‖ ^ 2) * dφ (‖∇ (tw t) y‖ ^ 2 / smax)) •
          ∇ (tw t) y)) ∧
      (∀ t ∈ Ioc 0 T, ∀ x : Vec2,
        lesLinearOp1 T νN α η ν₀ smax φ φ' tw tψ tw' tψ' t x = TauCeti.PDE.pointwiseDiv (fun y ↦
          (eddyViscosityBase η ν₀ (‖∇ (tw t) y‖ ^ 2) * dφ (‖∇ (tw t) y‖ ^ 2 / smax)) •
            ∇ (tw t) y) x ∧ lesLinearOp2 tw' tψ' t x = 0) ∧
      (∀ x : Vec2, tw' 0 x = 0) := by rfl

/-- Classical solution predicate for the adjoint 2D LES system `\label{eq:AdjJ2}` with source
$W$ and zero terminal condition $\tilde{\omega}^*(T, x) = 0$. -/
def SolvesLESAdjoint (T νN α η ν₀ smax : ℝ) (φ φ' : ℝ → ℝ)
    (tw tψ W twStar tψStar : ℝ → Vec2 → ℝ) : Prop :=
  0 < T ∧ 0 < smax ∧
    (∀ t ∈ Icc 0 T, ContDiff ℝ 2 (twStar t) ∧ ContDiff ℝ 2 (tψStar t) ∧
      IsDoublyTwoPiPeriodic (twStar t) ∧ IsDoublyTwoPiPeriodic (tψStar t)) ∧
    (∀ x : Vec2, ContDiffOn ℝ 1 (fun t ↦ twStar t x) (Icc 0 T)) ∧
    (∀ t ∈ Ioc 0 T, ∀ x : Vec2,
      lesAdjointOp1 T νN α η ν₀ smax φ φ' tw tψ twStar tψStar t x = W t x ∧
      lesAdjointOp2 tw twStar tψStar t x = 0) ∧
    (∀ x : Vec2, twStar T x = 0)

theorem solvesLESAdjoint_def (T νN α η ν₀ smax φ φ' tw tψ W twStar tψStar) :
    SolvesLESAdjoint T νN α η ν₀ smax φ φ' tw tψ W twStar tψStar ↔ 0 < T ∧ 0 < smax ∧
      (∀ t ∈ Icc 0 T, ContDiff ℝ 2 (twStar t) ∧ ContDiff ℝ 2 (tψStar t) ∧
        IsDoublyTwoPiPeriodic (twStar t) ∧ IsDoublyTwoPiPeriodic (tψStar t)) ∧
      (∀ x : Vec2, ContDiffOn ℝ 1 (fun t ↦ twStar t x) (Icc 0 T)) ∧
      (∀ t ∈ Ioc 0 T, ∀ x : Vec2,
        lesAdjointOp1 T νN α η ν₀ smax φ φ' tw tψ twStar tψStar t x = W t x ∧
        lesAdjointOp2 tw twStar tψStar t x = 0) ∧
      (∀ x : Vec2, twStar T x = 0) := by rfl

private theorem contDiff_one_gradient {u : Vec2 → ℝ} (hu : ContDiff ℝ 2 u) : ContDiff ℝ 1 (∇ u) :=
  (InnerProductSpace.toDual ℝ Vec2).symm.contDiff.comp (hu.fderiv_right (by norm_num))

private theorem continuous_pointwiseDiv {V : Vec2 → Vec2} (hV : ContDiff ℝ 1 V) :
    Continuous (TauCeti.PDE.pointwiseDiv V) := by
  have hc0 : ContDiff ℝ 1 (fun y ↦ V y 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hV
  have hc1 : ContDiff ℝ 1 (fun y ↦ V y 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hV
  rw [show TauCeti.PDE.pointwiseDiv V = fun x ↦ fderiv ℝ (fun y ↦ V y 0) x
      (EuclideanSpace.single 0 1) + fderiv ℝ (fun y ↦ V y 1) x (EuclideanSpace.single 1 1) from
    funext fun x ↦ pointwiseDiv_vec2_eq (hV.differentiable one_ne_zero x)]
  exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single 0 1)).continuous.comp
      (hc0.continuous_fderiv one_ne_zero)).add
    ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single 1 1)).continuous.comp
      (hc1.continuous_fderiv one_ne_zero))

private theorem continuous_perpDiv {V : Vec2 → Vec2} (hV : ContDiff ℝ 1 V) :
    Continuous (perpDiv V) := by
  have h0 : ContDiff ℝ 1 (fun y ↦ V y 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hV
  have h1 : ContDiff ℝ 1 (fun y ↦ V y 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hV
  rw [show perpDiv V = fun x ↦ fderiv ℝ (fun y ↦ V y 0) x (EuclideanSpace.single 1 1) -
      fderiv ℝ (fun y ↦ V y 1) x (EuclideanSpace.single 0 1) from funext fun x ↦ perpDiv_def _ _]
  exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single 1 1)).continuous.comp
      (h0.continuous_fderiv one_ne_zero)).sub
    ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single 0 1)).continuous.comp
      (h1.continuous_fderiv one_ne_zero))

private theorem continuous_laplacian {u : Vec2 → ℝ} (hu : ContDiff ℝ 2 u) : Continuous (Δ u) := by
  rw [show Δ u = TauCeti.PDE.pointwiseDiv (∇ u) from
    funext fun x ↦ (pointwiseDiv_gradient_eq_laplacian hu x).symm]
  exact continuous_pointwiseDiv (contDiff_one_gradient hu)

private theorem cont_add {f g : Vec2 → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ f x + g x) := hf.add hg
private theorem cont_sub {f g : Vec2 → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ f x - g x) := hf.sub hg
private theorem cont_mul {f g : Vec2 → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ f x * g x) := hf.mul hg
private theorem cont_cmul (c : ℝ) {f : Vec2 → ℝ} (hf : Continuous f) :
    Continuous (fun x ↦ c * f x) := continuous_const.mul hf
private theorem cont_neg {f : Vec2 → ℝ} (hf : Continuous f) : Continuous (fun x ↦ -f x) := hf.neg

private theorem isDoublyTwoPiPeriodic_gradient {u : Vec2 → ℝ} (hper : IsDoublyTwoPiPeriodic u) :
    IsDoublyTwoPiPeriodic (∇ u) := by
  have hfu := (isDoublyTwoPiPeriodic_def (fderiv ℝ u)).mp (isDoublyTwoPiPeriodic_fderiv hper)
  exact (isDoublyTwoPiPeriodic_def (∇ u)).mpr
    ⟨fun x ↦ by simp only [gradient, hfu.1 x], fun x ↦ by simp only [gradient, hfu.2 x]⟩

private theorem torusIntegral_sum6 {a b c d e f : Vec2 → ℝ} (ha : Continuous a)
    (hb : Continuous b) (hc : Continuous c) (hd : Continuous d) (he : Continuous e)
    (hf : Continuous f) :
    torusIntegral (fun x ↦ a x + b x + c x + d x + e x + f x) =
      torusIntegral a + torusIntegral b + torusIntegral c + torusIntegral d +
        torusIntegral e + torusIntegral f := by
  rw [torusIntegral_add (cont_add (cont_add (cont_add (cont_add ha hb) hc) hd) he) hf,
    torusIntegral_add (cont_add (cont_add (cont_add ha hb) hc) hd) he,
    torusIntegral_add (cont_add (cont_add ha hb) hc) hd,
    torusIntegral_add (cont_add ha hb) hc, torusIntegral_add ha hb]

private theorem intervalIntegral_congr_Ioc {T : ℝ} (hT : 0 ≤ T) {f g : ℝ → ℝ}
    (h : ∀ t ∈ Ioc 0 T, f t = g t) : ∫ t in (0 : ℝ)..T, f t = ∫ t in (0 : ℝ)..T, g t := by
  rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT]
  exact setIntegral_congr_fun measurableSet_Ioc h

/-- Spatial $C^1$ regularity of `eddyFluxLinearized` in the linear-eddy-viscosity regime $\eta = 0$.
-/
theorem contDiff_one_eddyFluxLinearized_of_eta_zero (νN ν₀ smax : ℝ) {φ φ' : ℝ → ℝ}
    {u v : Vec2 → ℝ} (hφ : ContDiff ℝ 1 φ) (hφ' : ContDiff ℝ 1 φ')
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) :
    ContDiff ℝ 1 (fun y ↦ eddyFluxLinearized νN 0 ν₀ smax φ φ' (∇ u y) (∇ v y)) := by
  have hgu := contDiff_one_gradient hu; have hgv := contDiff_one_gradient hv
  have harg : ContDiff ℝ 1 (fun y ↦ ‖∇ u y‖ ^ 2 / smax) :=
    (by simpa only [real_inner_self_eq_norm_sq] using hgu.inner ℝ hgu :
      ContDiff ℝ 1 (fun y ↦ ‖∇ u y‖ ^ 2)).div_const smax
  rw [show (fun y ↦ eddyFluxLinearized νN 0 ν₀ smax φ φ' (∇ u y) (∇ v y)) = fun y ↦
      ((2 : ℝ) * ⟪∇ u y, ∇ v y⟫_ℝ * ((ν₀ / smax) * φ' (‖∇ u y‖ ^ 2 / smax))) • ∇ u y +
        (νN + ν₀ * φ (‖∇ u y‖ ^ 2 / smax)) • ∇ v y from funext fun y ↦ by
    simp [eddyFluxLinearized_def, eddyViscosityDerivS_def, eddyViscosity_def,
      eddyViscosityBase_def]]
  exact (((contDiff_const.mul (hgu.inner ℝ hgv)).mul
      (contDiff_const.mul (hφ'.comp harg))).smul hgu).add
    ((contDiff_const.add (contDiff_const.mul (hφ.comp harg))).smul hgv)

/-- Spatial $C^1$ regularity of `eddyFluxLinearized` for general $\eta \in \mathbb{R}$ away from
critical points ($\forall y, \nabla u(y) \neq 0$). -/
theorem contDiff_one_eddyFluxLinearized_of_grad_ne_zero (νN η ν₀ smax : ℝ) {φ φ' : ℝ → ℝ}
    {u v : Vec2 → ℝ} (hφ : ContDiff ℝ 1 φ) (hφ' : ContDiff ℝ 1 φ')
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hne : ∀ y : Vec2, ∇ u y ≠ 0) :
    ContDiff ℝ 1 (fun y ↦ eddyFluxLinearized νN η ν₀ smax φ φ' (∇ u y) (∇ v y)) := by
  have hgu := contDiff_one_gradient hu; have hgv := contDiff_one_gradient hv
  have hnsq : ContDiff ℝ 1 (fun y ↦ ‖∇ u y‖ ^ 2) := by
    simpa only [real_inner_self_eq_norm_sq] using hgu.inner ℝ hgu
  have hsqrt : ContDiff ℝ 1 (fun y ↦ Real.sqrt (‖∇ u y‖ ^ 2)) :=
    hnsq.sqrt fun y ↦ (sq_pos_of_pos (norm_pos_iff.mpr (hne y))).ne'
  have harg : ContDiff ℝ 1 (fun y ↦ ‖∇ u y‖ ^ 2 / smax) := hnsq.div_const smax
  have h2sq : ∀ y : Vec2, 2 * Real.sqrt (‖∇ u y‖ ^ 2) ≠ 0 := fun y ↦
    mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr (hne y)))).ne'
  have hderivS : ContDiff ℝ 1 (fun y ↦ eddyViscosityDerivS η ν₀ smax φ φ' (‖∇ u y‖ ^ 2)) := by
    rw [show (fun y ↦ eddyViscosityDerivS η ν₀ smax φ φ' (‖∇ u y‖ ^ 2)) = fun y ↦
        (η ^ 3 / (2 * Real.sqrt (‖∇ u y‖ ^ 2))) * φ (‖∇ u y‖ ^ 2 / smax) +
          ((η ^ 3 * Real.sqrt (‖∇ u y‖ ^ 2) + ν₀) / smax) * φ' (‖∇ u y‖ ^ 2 / smax) from
      funext fun y ↦ eddyViscosityDerivS_def _ _ _ _ _ _]
    exact (((contDiff_const (c := η ^ 3)).div ((contDiff_const (c := (2 : ℝ))).mul hsqrt)
        h2sq).mul (hφ.comp harg)).add (((((contDiff_const (c := η ^ 3)).mul hsqrt).add
      (contDiff_const (c := ν₀))).div_const smax).mul (hφ'.comp harg))
  have hvisc : ContDiff ℝ 1 (fun y ↦ eddyViscosity η ν₀ smax φ (‖∇ u y‖ ^ 2)) := by
    rw [show (fun y ↦ eddyViscosity η ν₀ smax φ (‖∇ u y‖ ^ 2)) = fun y ↦
        (η ^ 3 * Real.sqrt (‖∇ u y‖ ^ 2) + ν₀) * φ (‖∇ u y‖ ^ 2 / smax) from funext fun y ↦ by
      rw [eddyViscosity_def, eddyViscosityBase_def]]
    exact (((contDiff_const (c := η ^ 3)).mul hsqrt).add contDiff_const).mul (hφ.comp harg)
  rw [show (fun y ↦ eddyFluxLinearized νN η ν₀ smax φ φ' (∇ u y) (∇ v y)) = fun y ↦
      (2 * ⟪∇ u y, ∇ v y⟫_ℝ * eddyViscosityDerivS η ν₀ smax φ φ' (‖∇ u y‖ ^ 2)) • ∇ u y +
        (νN + eddyViscosity η ν₀ smax φ (‖∇ u y‖ ^ 2)) • ∇ v y from
    funext fun y ↦ eddyFluxLinearized_def _ _ _ _ _ _ _ _]
  exact (((contDiff_const.mul (hgu.inner ℝ hgv)).mul hderivS).smul hgu).add
    ((contDiff_const.add hvisc).smul hgv)

private theorem intervalIntegral_torusIntegral_swap {T : ℝ} (hT : 0 ≤ T) {F : ℝ → Vec2 → ℝ}
    (hF : ContinuousOn (Function.uncurry F) (Icc 0 T ×ˢ univ)) :
    ∫ t in (0 : ℝ)..T, torusIntegral (F t) = torusIntegral (fun x ↦ ∫ t in (0 : ℝ)..T, F t x) := by
  let pT : ℝ → ℝ := fun t ↦ (projIcc 0 T hT t : ℝ)
  let p2 : ℝ → ℝ := fun s ↦ (projIcc 0 (2 * Real.pi) Real.two_pi_pos.le s : ℝ)
  have hpT := continuous_subtype_val.comp (continuous_projIcc (h := hT))
  have hp2 := continuous_subtype_val.comp (continuous_projIcc (h := Real.two_pi_pos.le))
  let G : (ℝ × ℝ) × ℝ → ℝ := fun q ↦ F (pT q.1.1) (vec2Mk (p2 q.1.2) (p2 q.2))
  have hG : Continuous G := hF.comp_continuous ((hpT.comp continuous_fst.fst).prodMk
    (continuous_vec2Mk.comp ((hp2.comp continuous_fst.snd).prodMk (hp2.comp continuous_snd))))
    fun q ↦ ⟨(projIcc 0 T hT q.1.1).2, trivial⟩
  have hGe : ∀ t ∈ uIcc 0 T, ∀ x₀ ∈ uIcc 0 (2 * Real.pi), ∀ x₁ ∈ uIcc 0 (2 * Real.pi),
      F t (vec2Mk x₀ x₁) = G ((t, x₀), x₁) := fun t ht x₀ hx₀ x₁ hx₁ ↦ by
    rw [uIcc_of_le hT] at ht; rw [uIcc_of_le Real.two_pi_pos.le] at hx₀ hx₁
    simp [G, pT, p2, projIcc_of_mem hT ht, projIcc_of_mem Real.two_pi_pos.le hx₀,
      projIcc_of_mem Real.two_pi_pos.le hx₁]
  have h_ic : Continuous fun p : ℝ × ℝ ↦ ∫ x₁ in (0 : ℝ)..(2 * Real.pi), G (p, x₁) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun p : ℝ × ℝ ↦ fun x₁ ↦ G (p, x₁)) hG 0 (2 * Real.pi)
  have hInt1 : Integrable (Function.uncurry fun t x₀ ↦
      ∫ x₁ in (0 : ℝ)..(2 * Real.pi), G ((t, x₀), x₁))
      ((volume.restrict (uIoc 0 T)).prod (volume.restrict (Ioc 0 (2 * Real.pi)))) := by
    rw [uIoc_of_le hT, Measure.prod_restrict]
    exact (h_ic.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hInt2 (x₀ : ℝ) : Integrable (Function.uncurry fun t x₁ ↦ G ((t, x₀), x₁))
      ((volume.restrict (uIoc 0 T)).prod (volume.restrict (Ioc 0 (2 * Real.pi)))) := by
    rw [uIoc_of_le hT, Measure.prod_restrict]
    exact ((hG.comp ((continuous_fst.prodMk continuous_const).prodMk
      continuous_snd)).continuousOn.integrableOn_compact (isCompact_Icc.prod
      isCompact_Icc)).mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hswap1 := MeasureTheory.intervalIntegral_integral_swap (a := 0) (b := T) hInt1
  simp_rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le] at hswap1
  rw [show ∫ t in (0 : ℝ)..T, torusIntegral (F t) = ∫ t in (0 : ℝ)..T,
      ∫ x₀ in (0 : ℝ)..(2 * Real.pi), ∫ x₁ in (0 : ℝ)..(2 * Real.pi), G ((t, x₀), x₁) from
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [torusIntegral_def]; exact intervalIntegral.integral_congr fun x₀ hx₀ ↦
          intervalIntegral.integral_congr fun x₁ hx₁ ↦ hGe t ht x₀ hx₀ x₁ hx₁,
    show torusIntegral (fun x ↦ ∫ t in (0 : ℝ)..T, F t x) = ∫ x₀ in (0 : ℝ)..(2 * Real.pi),
      ∫ x₁ in (0 : ℝ)..(2 * Real.pi), ∫ t in (0 : ℝ)..T, G ((t, x₀), x₁) from by
      rw [torusIntegral_def]; exact intervalIntegral.integral_congr fun x₀ hx₀ ↦
        intervalIntegral.integral_congr fun x₁ hx₁ ↦ intervalIntegral.integral_congr fun t ht ↦
          hGe t ht x₀ hx₀ x₁ hx₁, hswap1]
  refine intervalIntegral.integral_congr fun x₀ _ ↦ ?_
  simpa [← intervalIntegral.integral_of_le Real.two_pi_pos.le] using
    MeasureTheory.intervalIntegral_integral_swap (a := 0) (b := T) (hInt2 x₀)

private theorem torusIntegral_timeIBP {T : ℝ} (hT : 0 < T) {u v : ℝ → Vec2 → ℝ}
    (hu_t : ∀ x : Vec2, ContDiffOn ℝ 1 (fun t ↦ u t x) (Icc 0 T))
    (hv_t : ∀ x : Vec2, ContDiffOn ℝ 1 (fun t ↦ v t x) (Icc 0 T))
    (hu_ic : ∀ x : Vec2, u 0 x = 0) (hv_tc : ∀ x : Vec2, v T x = 0)
    (hcu : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ))
    (hcv : ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ univ))
    (hcdu : ContinuousOn (fun p : ℝ × Vec2 ↦ derivWithin (fun s ↦ u s p.2) (Icc 0 T) p.1)
      (Icc 0 T ×ˢ univ))
    (hcdv : ContinuousOn (fun p : ℝ × Vec2 ↦ derivWithin (fun s ↦ v s p.2) (Icc 0 T) p.1)
      (Icc 0 T ×ˢ univ)) :
    ∫ t in (0 : ℝ)..T, torusIntegral (fun x ↦ derivWithin (fun s ↦ u s x) (Icc 0 T) t * v t x) =
      ∫ t in (0 : ℝ)..T,
        torusIntegral (fun x ↦ u t x * (-derivWithin (fun s ↦ v s x) (Icc 0 T) t)) := by
  rw [intervalIntegral_torusIntegral_swap hT.le
      (F := fun t x ↦ derivWithin (fun s ↦ u s x) (Icc 0 T) t * v t x) (hcdu.mul hcv),
    intervalIntegral_torusIntegral_swap hT.le
      (F := fun t x ↦ u t x * (-derivWithin (fun s ↦ v s x) (Icc 0 T) t)) (hcu.mul hcdv.neg)]
  refine congr_arg torusIntegral (funext fun x ↦ ?_)
  have hud (t : ℝ) (ht : t ∈ uIcc 0 T) : HasDerivWithinAt (fun s ↦ u s x)
      (derivWithin (fun s ↦ u s x) (Icc 0 T) t) (uIcc 0 T) t := by
    rw [uIcc_of_le hT.le] at ht ⊢
    exact ((hu_t x).differentiableOn one_ne_zero t ht).hasDerivWithinAt
  have hvd (t : ℝ) (ht : t ∈ uIcc 0 T) : HasDerivWithinAt (fun s ↦ v s x)
      (derivWithin (fun s ↦ v s x) (Icc 0 T) t) (uIcc 0 T) t := by
    rw [uIcc_of_le hT.le] at ht ⊢
    exact ((hv_t x).differentiableOn one_ne_zero t ht).hasDerivWithinAt
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt hvd hud
    ((hcdv.comp (continuous_id.prodMk continuous_const).continuousOn
      fun t ht ↦ ⟨ht, trivial⟩).intervalIntegrable_of_Icc (μ := volume) hT.le)
    ((hcdu.comp (continuous_id.prodMk continuous_const).continuousOn
      fun t ht ↦ ⟨ht, trivial⟩).intervalIntegrable_of_Icc (μ := volume) hT.le)
  have h1 : ∫ t in (0 : ℝ)..T, derivWithin (fun s ↦ u s x) (Icc 0 T) t * v t x =
      ∫ t in (0 : ℝ)..T, v t x * derivWithin (fun s ↦ u s x) (Icc 0 T) t :=
    intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
  have h2 : ∫ t in (0 : ℝ)..T, u t x * (-derivWithin (fun s ↦ v s x) (Icc 0 T) t) =
      -(∫ t in (0 : ℝ)..T, derivWithin (fun s ↦ v s x) (Icc 0 T) t * u t x) := by
    rw [← intervalIntegral.integral_neg]; exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [h1, hibp, hu_ic x, hv_tc x, h2]; ring

private theorem spatial_les_duality {νN α η ν₀ smax : ℝ} {φ φ' : ℝ → ℝ}
    {tw tψ tw' tψ' twStar tψStar : Vec2 → ℝ} (htw : ContDiff ℝ 2 tw) (htψ : ContDiff ℝ 2 tψ)
    (htw_per : IsDoublyTwoPiPeriodic tw) (htψ_per : IsDoublyTwoPiPeriodic tψ)
    (htw' : ContDiff ℝ 2 tw') (htψ' : ContDiff ℝ 2 tψ') (htw'_per : IsDoublyTwoPiPeriodic tw')
    (htψ'_per : IsDoublyTwoPiPeriodic tψ') (htwStar : ContDiff ℝ 2 twStar)
    (htψStar : ContDiff ℝ 2 tψStar) (htwStar_per : IsDoublyTwoPiPeriodic twStar)
    (htψStar_per : IsDoublyTwoPiPeriodic tψStar)
    (hF' : ContDiff ℝ 1 (fun y ↦ eddyFluxLinearized νN η ν₀ smax φ φ' (∇ tw y) (∇ tw' y)))
    (hFStar : ContDiff ℝ 1 (fun y ↦ eddyFluxLinearized νN η ν₀ smax φ φ' (∇ tw y) (∇ twStar y))) :
    torusIntegral (fun x ↦
      (⟪perpGrad tψ' x, ∇ tw x⟫_ℝ + ⟪perpGrad tψ x, ∇ tw' x⟫_ℝ + α * tw' x -
        TauCeti.PDE.pointwiseDiv
          (fun y ↦ eddyFluxLinearized νN η ν₀ smax φ φ' (∇ tw y) (∇ tw' y)) x) * twStar x +
      (Δ tψ' x + tw' x) * tψStar x) =
      torusIntegral (fun x ↦
        tw' x * (-⟪perpGrad tψ x, ∇ twStar x⟫_ℝ + α * twStar x + tψStar x -
          TauCeti.PDE.pointwiseDiv
            (fun y ↦ eddyFluxLinearized νN η ν₀ smax φ φ' (∇ tw y) (∇ twStar y)) x) +
        tψ' x * (Δ tψStar x - perpDiv (fun y ↦ twStar y • ∇ tw y) x)) := by
  let F' : Vec2 → Vec2 := fun y ↦ eddyFluxLinearized νN η ν₀ smax φ φ' (∇ tw y) (∇ tw' y)
  let FStar : Vec2 → Vec2 := fun y ↦ eddyFluxLinearized νN η ν₀ smax φ φ' (∇ tw y) (∇ twStar y)
  have hg_tw := contDiff_one_gradient htw; have hg_tw' := contDiff_one_gradient htw'
  have hg_twStar := contDiff_one_gradient htwStar
  have hp_tψ := contDiff_one_perpGrad htψ; have hp_tψ' := contDiff_one_perpGrad htψ'
  have htw_gp := (isDoublyTwoPiPeriodic_def (∇ tw)).mp (isDoublyTwoPiPeriodic_gradient htw_per)
  have htw'_gp := (isDoublyTwoPiPeriodic_def (∇ tw')).mp (isDoublyTwoPiPeriodic_gradient htw'_per)
  have htwS_gp :=
    (isDoublyTwoPiPeriodic_def (∇ twStar)).mp (isDoublyTwoPiPeriodic_gradient htwStar_per)
  have htwS_p := (isDoublyTwoPiPeriodic_def twStar).mp htwStar_per
  have hF'_per : IsDoublyTwoPiPeriodic F' := (isDoublyTwoPiPeriodic_def F').mpr
    ⟨fun x ↦ by simp [F', htw_gp.1 x, htw'_gp.1 x], fun x ↦ by simp [F', htw_gp.2 x, htw'_gp.2 x]⟩
  have hFStar_per : IsDoublyTwoPiPeriodic FStar := (isDoublyTwoPiPeriodic_def FStar).mpr
    ⟨fun x ↦ by simp [FStar, htw_gp.1 x, htwS_gp.1 x],
      fun x ↦ by simp [FStar, htw_gp.2 x, htwS_gp.2 x]⟩
  have hV_cd : ContDiff ℝ 1 (fun y ↦ twStar y • ∇ tw y) := (htwStar.of_le (by norm_num)).smul hg_tw
  have hV_per : IsDoublyTwoPiPeriodic (fun y ↦ twStar y • ∇ tw y) :=
    (isDoublyTwoPiPeriodic_def (fun y ↦ twStar y • ∇ tw y)).mpr
      ⟨fun x ↦ by simp [htwS_p.1 x, htw_gp.1 x], fun x ↦ by simp [htwS_p.2 x, htw_gp.2 x]⟩
  rw [show (fun x ↦ (⟪perpGrad tψ' x, ∇ tw x⟫_ℝ + ⟪perpGrad tψ x, ∇ tw' x⟫_ℝ + α * tw' x -
        TauCeti.PDE.pointwiseDiv F' x) * twStar x + (Δ tψ' x + tw' x) * tψStar x) = fun x ↦
      ⟪perpGrad tψ' x, twStar x • ∇ tw x⟫_ℝ + ⟪perpGrad tψ x, ∇ tw' x⟫_ℝ * twStar x +
        α * tw' x * twStar x + -(TauCeti.PDE.pointwiseDiv F' x * twStar x) +
        Δ tψ' x * tψStar x + tw' x * tψStar x from funext fun x ↦ by rw [inner_smul_right]; ring,
    show (fun x ↦ tw' x * (-⟪perpGrad tψ x, ∇ twStar x⟫_ℝ + α * twStar x + tψStar x -
        TauCeti.PDE.pointwiseDiv FStar x) + tψ' x * (Δ tψStar x -
        perpDiv (fun y ↦ twStar y • ∇ tw y) x)) = fun x ↦
      -(tψ' x * perpDiv (fun y ↦ twStar y • ∇ tw y) x) + -(tw' x * ⟪perpGrad tψ x, ∇ twStar x⟫_ℝ) +
        tw' x * (α * twStar x) + -(tw' x * TauCeti.PDE.pointwiseDiv FStar x) +
        tψ' x * Δ tψStar x + tw' x * tψStar x from funext fun x ↦ by ring,
    torusIntegral_sum6 (hp_tψ'.continuous.inner hV_cd.continuous)
      (cont_mul (hp_tψ.continuous.inner hg_tw'.continuous) htwStar.continuous)
      (cont_mul (cont_cmul α htw'.continuous) htwStar.continuous)
      (cont_neg (cont_mul (continuous_pointwiseDiv hF') htwStar.continuous))
      (cont_mul (continuous_laplacian htψ') htψStar.continuous)
      (cont_mul htw'.continuous htψStar.continuous),
    torusIntegral_sum6 (cont_neg (cont_mul htψ'.continuous (continuous_perpDiv hV_cd)))
      (cont_neg (cont_mul htw'.continuous (hp_tψ.continuous.inner hg_twStar.continuous)))
      (cont_mul htw'.continuous (cont_cmul α htwStar.continuous))
      (cont_neg (cont_mul htw'.continuous (continuous_pointwiseDiv hFStar)))
      (cont_mul htψ'.continuous (continuous_laplacian htψStar))
      (cont_mul htw'.continuous htψStar.continuous)]
  have e4 : torusIntegral (fun x ↦ -(TauCeti.PDE.pointwiseDiv F' x * twStar x)) =
      torusIntegral (fun x ↦ -(tw' x * TauCeti.PDE.pointwiseDiv FStar x)) := by
    rw [torusIntegral_neg, torusIntegral_neg,
      show (fun x ↦ tw' x * TauCeti.PDE.pointwiseDiv FStar x) =
        fun x ↦ TauCeti.PDE.pointwiseDiv FStar x * tw' x from funext fun _ ↦ mul_comm _ _,
      torusIntegral_pointwiseDiv_mul hF' (htwStar.of_le (by norm_num)) hF'_per htwStar_per, neg_neg,
      show torusIntegral (fun x ↦ ⟪F' x, ∇ twStar x⟫_ℝ) =
          torusIntegral (fun x ↦ ⟪FStar x, ∇ tw' x⟫_ℝ) from
        congrArg torusIntegral
          (funext fun x ↦ by rw [inner_eddyFluxLinearized_symm, real_inner_comm]),
      torusIntegral_pointwiseDiv_mul hFStar (htw'.of_le (by norm_num)) hFStar_per htw'_per, neg_neg]
  rw [show torusIntegral (fun x ↦ ⟪perpGrad tψ' x, twStar x • ∇ tw x⟫_ℝ) =
      torusIntegral (fun x ↦ -(tψ' x * perpDiv (fun y ↦ twStar y • ∇ tw y) x)) by
      rw [torusIntegral_neg, torusIntegral_perpGrad_mul_eq_neg_perpDiv (htψ'.of_le (by norm_num))
        hV_cd htψ'_per hV_per],
    show torusIntegral (fun x ↦ ⟪perpGrad tψ x, ∇ tw' x⟫_ℝ * twStar x) =
      torusIntegral (fun x ↦ -(tw' x * ⟪perpGrad tψ x, ∇ twStar x⟫_ℝ)) by
      rw [torusIntegral_neg, torusIntegral_perpGrad_convection_skew htψ (htw'.of_le (by norm_num))
        (htwStar.of_le (by norm_num)) htψ_per htw'_per htwStar_per],
    show torusIntegral (fun x ↦ α * tw' x * twStar x) =
      torusIntegral (fun x ↦ tw' x * (α * twStar x)) from
      congrArg torusIntegral (funext fun _ ↦ by ring),
    e4, torusIntegral_laplacian_symm htψ' htψStar htψ'_per htψStar_per]

/-- Space-time periodic duality pairing `\label{eq:dual2}` for the linearized and adjoint 2D LES
operators `lesLinearOp1`/`lesLinearOp2` and `lesAdjointOp1`/`lesAdjointOp2`. -/
theorem les_duality_pairing {T νN α η ν₀ smax : ℝ} {φ φ' : ℝ → ℝ}
    {tw tψ tw' tψ' twStar tψStar : ℝ → Vec2 → ℝ} (hT : 0 < T)
    (htw_reg : ∀ t ∈ Icc 0 T, ContDiff ℝ 2 (tw t) ∧ ContDiff ℝ 2 (tψ t) ∧
      IsDoublyTwoPiPeriodic (tw t) ∧ IsDoublyTwoPiPeriodic (tψ t))
    (htw'_reg : ∀ t ∈ Icc 0 T, ContDiff ℝ 2 (tw' t) ∧ ContDiff ℝ 2 (tψ' t) ∧
      IsDoublyTwoPiPeriodic (tw' t) ∧ IsDoublyTwoPiPeriodic (tψ' t))
    (htwStar_reg : ∀ t ∈ Icc 0 T, ContDiff ℝ 2 (twStar t) ∧ ContDiff ℝ 2 (tψStar t) ∧
      IsDoublyTwoPiPeriodic (twStar t) ∧ IsDoublyTwoPiPeriodic (tψStar t))
    (htw'_time : ∀ x : Vec2, ContDiffOn ℝ 1 (fun t ↦ tw' t x) (Icc 0 T))
    (htwStar_time : ∀ x : Vec2, ContDiffOn ℝ 1 (fun t ↦ twStar t x) (Icc 0 T))
    (htw'_ic : ∀ x : Vec2, tw' 0 x = 0) (htwStar_tc : ∀ x : Vec2, twStar T x = 0)
    (hflux' : ∀ t ∈ Ioc 0 T, ContDiff ℝ 1 (fun y ↦
      eddyFluxLinearized νN η ν₀ smax φ φ' (∇ (tw t) y) (∇ (tw' t) y)))
    (hfluxStar : ∀ t ∈ Ioc 0 T, ContDiff ℝ 1 (fun y ↦
      eddyFluxLinearized νN η ν₀ smax φ φ' (∇ (tw t) y) (∇ (twStar t) y)))
    (hc_w' : ContinuousOn (Function.uncurry tw') (Icc 0 T ×ˢ univ))
    (hc_wStar : ContinuousOn (Function.uncurry twStar) (Icc 0 T ×ˢ univ))
    (hc_dw' : ContinuousOn (fun p : ℝ × Vec2 ↦ derivWithin (fun s ↦ tw' s p.2) (Icc 0 T) p.1)
      (Icc 0 T ×ˢ univ))
    (hc_dwStar : ContinuousOn (fun p : ℝ × Vec2 ↦ derivWithin (fun s ↦ twStar s p.2) (Icc 0 T) p.1)
      (Icc 0 T ×ˢ univ))
    (hint_lhs : IntervalIntegrable (fun t ↦ torusIntegral (fun x ↦
      lesLinearOp1 T νN α η ν₀ smax φ φ' tw tψ tw' tψ' t x * twStar t x +
        lesLinearOp2 tw' tψ' t x * tψStar t x)) volume 0 T) :
    ∫ t in (0 : ℝ)..T, torusIntegral (fun x ↦
      lesLinearOp1 T νN α η ν₀ smax φ φ' tw tψ tw' tψ' t x * twStar t x +
        lesLinearOp2 tw' tψ' t x * tψStar t x) =
      ∫ t in (0 : ℝ)..T, torusIntegral (fun x ↦
        tw' t x * lesAdjointOp1 T νN α η ν₀ smax φ φ' tw tψ twStar tψStar t x +
          tψ' t x * lesAdjointOp2 tw twStar tψStar t x) := by
  let timeL : ℝ → ℝ := fun t ↦
    torusIntegral (fun x ↦ derivWithin (fun s ↦ tw' s x) (Icc 0 T) t * twStar t x)
  let timeR : ℝ → ℝ := fun t ↦
    torusIntegral (fun x ↦ tw' t x * (-derivWithin (fun s ↦ twStar s x) (Icc 0 T) t))
  let spatL_fun : ℝ → Vec2 → ℝ := fun t x ↦
    (⟪perpGrad (tψ' t) x, ∇ (tw t) x⟫_ℝ + ⟪perpGrad (tψ t) x, ∇ (tw' t) x⟫_ℝ + α * tw' t x -
      TauCeti.PDE.pointwiseDiv (fun y ↦
        eddyFluxLinearized νN η ν₀ smax φ φ' (∇ (tw t) y) (∇ (tw' t) y)) x) * twStar t x +
      (Δ (tψ' t) x + tw' t x) * tψStar t x
  let spatR_fun : ℝ → Vec2 → ℝ := fun t x ↦
    tw' t x * (-⟪perpGrad (tψ t) x, ∇ (twStar t) x⟫_ℝ + α * twStar t x + tψStar t x -
      TauCeti.PDE.pointwiseDiv (fun y ↦
        eddyFluxLinearized νN η ν₀ smax φ φ' (∇ (tw t) y) (∇ (twStar t) y)) x) +
      tψ' t x * (Δ (tψStar t) x - perpDiv (fun y ↦ twStar t y • ∇ (tw t) y) x)
  let spatL : ℝ → ℝ := fun t ↦ torusIntegral (spatL_fun t)
  let spatR : ℝ → ℝ := fun t ↦ torusIntegral (spatR_fun t)
  have hi_timeL : IntervalIntegrable timeL volume 0 T :=
    (continuousOn_torusIntegral hT.le
      (g := fun t x ↦ derivWithin (fun s ↦ tw' s x) (Icc 0 T) t * twStar t x)
      (hc_dw'.mul hc_wStar)).intervalIntegrable_of_Icc (μ := volume) hT.le
  have hi_timeR : IntervalIntegrable timeR volume 0 T :=
    (continuousOn_torusIntegral hT.le
      (g := fun t x ↦ tw' t x * (-derivWithin (fun s ↦ twStar s x) (Icc 0 T) t))
      (hc_w'.mul hc_dwStar.neg)).intervalIntegrable_of_Icc (μ := volume) hT.le
  have hlhs_split : ∀ t ∈ Ioc 0 T, torusIntegral (fun x ↦
      lesLinearOp1 T νN α η ν₀ smax φ φ' tw tψ tw' tψ' t x * twStar t x +
        lesLinearOp2 tw' tψ' t x * tψStar t x) = timeL t + spatL t := fun t ht0 ↦ by
    have ht := Ioc_subset_Icc_self ht0
    have h1 := htw_reg t ht; have h2 := htw'_reg t ht; have h3 := htwStar_reg t ht
    rw [show (fun x ↦ lesLinearOp1 T νN α η ν₀ smax φ φ' tw tψ tw' tψ' t x * twStar t x +
        lesLinearOp2 tw' tψ' t x * tψStar t x) = fun x ↦
        derivWithin (fun s ↦ tw' s x) (Icc 0 T) t * twStar t x + spatL_fun t x from
      funext fun x ↦ by rw [lesLinearOp1_def, lesLinearOp2_def]; dsimp only [spatL_fun]; ring]
    exact torusIntegral_add (cont_mul (hc_dw'.comp_continuous (continuous_const.prodMk
        continuous_id) fun _ ↦ ⟨ht, trivial⟩) h3.1.continuous)
      (cont_add (cont_mul (cont_sub (cont_add (cont_add
          ((contDiff_one_perpGrad h2.2.1).continuous.inner (contDiff_one_gradient h1.1).continuous)
          ((contDiff_one_perpGrad h1.2.1).continuous.inner (contDiff_one_gradient h2.1).continuous))
          (cont_cmul α h2.1.continuous)) (continuous_pointwiseDiv (hflux' t ht0))) h3.1.continuous)
        (cont_mul (cont_add (continuous_laplacian h2.2.1) h2.1.continuous) h3.2.1.continuous))
  have hrhs_split : ∀ t ∈ Ioc 0 T, torusIntegral (fun x ↦
      tw' t x * lesAdjointOp1 T νN α η ν₀ smax φ φ' tw tψ twStar tψStar t x +
        tψ' t x * lesAdjointOp2 tw twStar tψStar t x) = timeR t + spatR t := fun t ht0 ↦ by
    have ht := Ioc_subset_Icc_self ht0
    have h1 := htw_reg t ht; have h2 := htw'_reg t ht; have h3 := htwStar_reg t ht
    rw [show (fun x ↦ tw' t x * lesAdjointOp1 T νN α η ν₀ smax φ φ' tw tψ twStar tψStar t x +
        tψ' t x * lesAdjointOp2 tw twStar tψStar t x) = fun x ↦
        tw' t x * (-derivWithin (fun s ↦ twStar s x) (Icc 0 T) t) + spatR_fun t x from
      funext fun x ↦ by rw [lesAdjointOp1_def, lesAdjointOp2_def]; dsimp only [spatR_fun]; ring]
    exact torusIntegral_add (cont_mul h2.1.continuous (cont_neg (hc_dwStar.comp_continuous
        (continuous_const.prodMk continuous_id) fun _ ↦ ⟨ht, trivial⟩)))
      (cont_add (cont_mul h2.1.continuous (cont_sub (cont_add (cont_add (cont_neg
          ((contDiff_one_perpGrad h1.2.1).continuous.inner (contDiff_one_gradient h3.1).continuous))
          (cont_cmul α h3.1.continuous)) h3.2.1.continuous)
          (continuous_pointwiseDiv (hfluxStar t ht0))))
        (cont_mul h2.2.1.continuous (cont_sub (continuous_laplacian h3.2.1)
          (continuous_perpDiv ((h3.1.of_le (by norm_num)).smul (contDiff_one_gradient h1.1))))))
  have hspat_eq : ∀ t ∈ Ioc 0 T, spatL t = spatR t := fun t ht0 ↦
    let ht := Ioc_subset_Icc_self ht0
    let h1 := htw_reg t ht; let h2 := htw'_reg t ht; let h3 := htwStar_reg t ht
    spatial_les_duality h1.1 h1.2.1 h1.2.2.1 h1.2.2.2 h2.1 h2.2.1 h2.2.2.1 h2.2.2.2
      h3.1 h3.2.1 h3.2.2.1 h3.2.2.2 (hflux' t ht0) (hfluxStar t ht0)
  have hi_spatL : IntervalIntegrable spatL volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le] at hint_lhs hi_timeL ⊢
    exact (hint_lhs.sub hi_timeL).congr_fun
      (fun t ht ↦ by dsimp only [Pi.sub_apply]; rw [hlhs_split t ht]; exact add_sub_cancel_left _ _)
      measurableSet_Ioc
  have hi_spatR : IntervalIntegrable spatR volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le] at hi_spatL ⊢
    exact hi_spatL.congr_fun hspat_eq measurableSet_Ioc
  rw [intervalIntegral_congr_Ioc hT.le hlhs_split, intervalIntegral.integral_add hi_timeL hi_spatL,
    intervalIntegral_congr_Ioc hT.le hrhs_split, intervalIntegral.integral_add hi_timeR hi_spatR,
    torusIntegral_timeIBP hT htw'_time htwStar_time htw'_ic htwStar_tc hc_w' hc_wStar hc_dw'
      hc_dwStar, intervalIntegral_congr_Ioc hT.le hspat_eq]

/-- Adjoint gradient pairing `\label{eq:dJ2b}` for `SolvesLESPerturbation` and
`SolvesLESAdjoint`. -/
theorem les_adjoint_gradient_pairing {T νN α η ν₀ smax : ℝ} {φ φ' dφ : ℝ → ℝ}
    {tw tψ tw' tψ' W twStar tψStar : ℝ → Vec2 → ℝ}
    (htw_reg : ∀ t ∈ Icc 0 T, ContDiff ℝ 2 (tw t) ∧ ContDiff ℝ 2 (tψ t) ∧
      IsDoublyTwoPiPeriodic (tw t) ∧ IsDoublyTwoPiPeriodic (tψ t))
    (hpert : SolvesLESPerturbation T νN α η ν₀ smax φ φ' dφ tw tψ tw' tψ')
    (hadj : SolvesLESAdjoint T νN α η ν₀ smax φ φ' tw tψ W twStar tψStar)
    (hflux' : ∀ t ∈ Ioc 0 T, ContDiff ℝ 1 (fun y ↦
      eddyFluxLinearized νN η ν₀ smax φ φ' (∇ (tw t) y) (∇ (tw' t) y)))
    (hfluxStar : ∀ t ∈ Ioc 0 T, ContDiff ℝ 1 (fun y ↦
      eddyFluxLinearized νN η ν₀ smax φ φ' (∇ (tw t) y) (∇ (twStar t) y)))
    (hc_w' : ContinuousOn (Function.uncurry tw') (Icc 0 T ×ˢ univ))
    (hc_wStar : ContinuousOn (Function.uncurry twStar) (Icc 0 T ×ˢ univ))
    (hc_dw' : ContinuousOn (fun p : ℝ × Vec2 ↦ derivWithin (fun s ↦ tw' s p.2) (Icc 0 T) p.1)
      (Icc 0 T ×ˢ univ))
    (hc_dwStar : ContinuousOn (fun p : ℝ × Vec2 ↦ derivWithin (fun s ↦ twStar s p.2) (Icc 0 T) p.1)
      (Icc 0 T ×ˢ univ))
    (hc_rhs : ContinuousOn (fun p : ℝ × Vec2 ↦ eddyViscosityBase η ν₀ (‖∇ (tw p.1) p.2‖ ^ 2) *
      ⟪∇ (tw p.1) p.2, ∇ (twStar p.1) p.2⟫_ℝ * dφ (‖∇ (tw p.1) p.2‖ ^ 2 / smax))
      (Icc 0 T ×ˢ univ)) :
    ∫ t in (0 : ℝ)..T, torusIntegral (fun x ↦ W t x * tw' t x) =
      -∫ t in (0 : ℝ)..T, torusIntegral (fun x ↦ eddyViscosityBase η ν₀ (‖∇ (tw t) x‖ ^ 2) *
        ⟪∇ (tw t) x, ∇ (twStar t) x⟫_ℝ * dφ (‖∇ (tw t) x‖ ^ 2 / smax)) := by
  rw [solvesLESPerturbation_def] at hpert; rw [solvesLESAdjoint_def] at hadj
  rcases hpert with ⟨hT, _, htw'_reg, htw'_time, hdφ_cd, hpde', htw'_ic⟩
  rcases hadj with ⟨_, _, htwStar_reg, htwStar_time, hpdeStar, htwStar_tc⟩
  have hlhs_eq : ∀ t ∈ Ioc 0 T, torusIntegral (fun x ↦
      lesLinearOp1 T νN α η ν₀ smax φ φ' tw tψ tw' tψ' t x * twStar t x +
        lesLinearOp2 tw' tψ' t x * tψStar t x) =
      -torusIntegral (fun x ↦ eddyViscosityBase η ν₀ (‖∇ (tw t) x‖ ^ 2) *
        ⟪∇ (tw t) x, ∇ (twStar t) x⟫_ℝ * dφ (‖∇ (tw t) x‖ ^ 2 / smax)) := fun t ht0 ↦ by
    have ht := Ioc_subset_Icc_self ht0
    let V : Vec2 → Vec2 := fun y ↦
      (eddyViscosityBase η ν₀ (‖∇ (tw t) y‖ ^ 2) * dφ (‖∇ (tw t) y‖ ^ 2 / smax)) • ∇ (tw t) y
    have hg_per := (isDoublyTwoPiPeriodic_def (∇ (tw t))).mp
      (isDoublyTwoPiPeriodic_gradient (htw_reg t ht).2.2.1)
    have hibp := torusIntegral_pointwiseDiv_mul (hdφ_cd t ht0)
      ((htwStar_reg t ht).1.of_le (by norm_num))
      ((isDoublyTwoPiPeriodic_def V).mpr
        ⟨fun x ↦ by simp [V, hg_per.1 x], fun x ↦ by simp [V, hg_per.2 x]⟩)
      (htwStar_reg t ht).2.2.1
    rw [show (fun x ↦ lesLinearOp1 T νN α η ν₀ smax φ φ' tw tψ tw' tψ' t x * twStar t x +
          lesLinearOp2 tw' tψ' t x * tψStar t x) =
        fun x ↦ TauCeti.PDE.pointwiseDiv V x * twStar t x from
      funext fun x ↦ by rw [(hpde' t ht0 x).1, (hpde' t ht0 x).2, zero_mul, add_zero], hibp]
    congr 2; ext x; simp only [inner_smul_left, conj_trivial]; ring
  have hrhs_eq : ∀ t ∈ Ioc 0 T, torusIntegral (fun x ↦
      tw' t x * lesAdjointOp1 T νN α η ν₀ smax φ φ' tw tψ twStar tψStar t x +
        tψ' t x * lesAdjointOp2 tw twStar tψStar t x) =
      torusIntegral (fun x ↦ W t x * tw' t x) := fun t ht0 ↦ by
    congr 1; ext x; rw [(hpdeStar t ht0 x).1, (hpdeStar t ht0 x).2, mul_zero, add_zero, mul_comm]
  have hint_rhs : IntervalIntegrable (fun t ↦ -torusIntegral (fun x ↦
      eddyViscosityBase η ν₀ (‖∇ (tw t) x‖ ^ 2) * ⟪∇ (tw t) x, ∇ (twStar t) x⟫_ℝ *
        dφ (‖∇ (tw t) x‖ ^ 2 / smax))) volume 0 T :=
    (continuousOn_torusIntegral hT.le (g := fun t x ↦
      eddyViscosityBase η ν₀ (‖∇ (tw t) x‖ ^ 2) * ⟪∇ (tw t) x, ∇ (twStar t) x⟫_ℝ *
        dφ (‖∇ (tw t) x‖ ^ 2 / smax)) hc_rhs).neg.intervalIntegrable_of_Icc (μ := volume) hT.le
  have hint_lhs : IntervalIntegrable (fun t ↦ torusIntegral (fun x ↦
      lesLinearOp1 T νN α η ν₀ smax φ φ' tw tψ tw' tψ' t x * twStar t x +
        lesLinearOp2 tw' tψ' t x * tψStar t x)) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le] at hint_rhs ⊢
    exact hint_rhs.congr_fun (fun t ht0 ↦ (hlhs_eq t ht0).symm) measurableSet_Ioc
  rw [← intervalIntegral_congr_Ioc hT.le hrhs_eq,
    ← les_duality_pairing hT htw_reg htw'_reg htwStar_reg htw'_time htwStar_time htw'_ic
      htwStar_tc hflux' hfluxStar hc_w' hc_wStar hc_dw' hc_dwStar hint_lhs,
    intervalIntegral_congr_Ioc hT.le hlhs_eq, intervalIntegral.integral_neg]

/-- Printed adjoint/linearized eddy-flux vector using the erratum chain-rule factor
`eddyViscosityDerivSPrinted`. -/
def eddyFluxLinearizedPrinted (νN η ν₀ smax : ℝ) (φ φ' : ℝ → ℝ) (g h : Vec2) : Vec2 :=
  (2 * ⟪g, h⟫_ℝ * eddyViscosityDerivSPrinted η ν₀ smax φ φ' (‖g‖ ^ 2)) • g +
    (νN + eddyViscosity η ν₀ smax φ (‖g‖ ^ 2)) • h

theorem eddyFluxLinearizedPrinted_def (νN η ν₀ smax φ φ' g h) :
    eddyFluxLinearizedPrinted νN η ν₀ smax φ φ' g h =
      (2 * ⟪g, h⟫_ℝ * eddyViscosityDerivSPrinted η ν₀ smax φ φ' (‖g‖ ^ 2)) • g +
        (νN + eddyViscosity η ν₀ smax φ (‖g‖ ^ 2)) • h := by rfl

/-- Printed first component of the adjoint 2D LES vorticity operator using
`eddyFluxLinearizedPrinted`. -/
def lesAdjointOp1Printed (T νN α η ν₀ smax : ℝ) (φ φ' : ℝ → ℝ)
    (tw tψ twStar tψStar : ℝ → Vec2 → ℝ) (t : ℝ) (x : Vec2) : ℝ :=
  -derivWithin (fun s ↦ twStar s x) (Icc 0 T) t - ⟪perpGrad (tψ t) x, ∇ (twStar t) x⟫_ℝ +
    α * twStar t x + tψStar t x - TauCeti.PDE.pointwiseDiv (fun y ↦
      eddyFluxLinearizedPrinted νN η ν₀ smax φ φ' (∇ (tw t) y) (∇ (twStar t) y)) x

theorem lesAdjointOp1Printed_def (T νN α η ν₀ smax φ φ' tw tψ twStar tψStar t x) :
    lesAdjointOp1Printed T νN α η ν₀ smax φ φ' tw tψ twStar tψStar t x =
      -derivWithin (fun s ↦ twStar s x) (Icc 0 T) t - ⟪perpGrad (tψ t) x, ∇ (twStar t) x⟫_ℝ +
        α * twStar t x + tψStar t x - TauCeti.PDE.pointwiseDiv (fun y ↦
          eddyFluxLinearizedPrinted νN η ν₀ smax φ φ' (∇ (tw t) y) (∇ (twStar t) y)) x := by rfl

private lemma gradient_mul_cos_x0 (c : ℝ) (y : Vec2) :
    ∇ (fun z : Vec2 ↦ c * Real.cos (z 0)) y = vec2Mk (-c * Real.sin (y 0)) 0 := by
  have hcos : HasFDerivAt (fun z : Vec2 ↦ c * Real.cos (z 0))
      ((c * (-Real.sin (y 0))) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))) y := by
    simpa [Function.comp_def, smul_smul] using ((Real.hasDerivAt_cos (y 0)).comp_hasFDerivAt y
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt).const_mul c
  have h0 : ∇ (fun z : Vec2 ↦ c * Real.cos (z 0)) y 0 = -c * Real.sin (y 0) := by
    have h : ⟪∇ (fun z : Vec2 ↦ c * Real.cos (z 0)) y, EuclideanSpace.single 0 1⟫_ℝ =
        fderiv ℝ (fun z : Vec2 ↦ c * Real.cos (z 0)) y (EuclideanSpace.single 0 1) := by
      simp [gradient]
    rw [inner_vec2_eq, hcos.fderiv] at h; simpa [mul_comm] using h
  have h1 : ∇ (fun z : Vec2 ↦ c * Real.cos (z 0)) y 1 = 0 := by
    have h : ⟪∇ (fun z : Vec2 ↦ c * Real.cos (z 0)) y, EuclideanSpace.single 1 1⟫_ℝ =
        fderiv ℝ (fun z : Vec2 ↦ c * Real.cos (z 0)) y (EuclideanSpace.single 1 1) := by
      simp [gradient]
    rw [inner_vec2_eq, hcos.fderiv] at h; simpa using h
  rw [← vec2Mk_eta (∇ (fun z : Vec2 ↦ c * Real.cos (z 0)) y), h0, h1]

/-- Genuine-carrier counterexample showing the printed `\label{eq:AdjJ2}` adjoint operator
`lesAdjointOp1Printed` differs pointwise from the true adjoint operator `lesAdjointOp1` at
$x = (\pi/4, 0)$ for $\eta = \nu_0 = s_{\max} = 1$, $\varphi \equiv 2$,
$\tilde{\omega}(t, y) = \sqrt{2}\cos(y_0)$, $\tilde{\omega}^*(t, y) = \cos(y_0)$. -/
theorem lesAdjointOp1_printed_ne (T νN α : ℝ) (tψ tψStar : ℝ → Vec2 → ℝ) (t : ℝ) :
    let φ : ℝ → ℝ := fun _ ↦ 2
    let φ' : ℝ → ℝ := fun _ ↦ 0
    let tw : ℝ → Vec2 → ℝ := fun _ y ↦ Real.sqrt 2 * Real.cos (y 0)
    let twStar : ℝ → Vec2 → ℝ := fun _ y ↦ Real.cos (y 0)
    let x : Vec2 := vec2Mk (Real.pi / 4) 0
    lesAdjointOp1Printed T νN α 1 1 1 φ φ' tw tψ twStar tψStar t x ≠
      lesAdjointOp1 T νN α 1 1 1 φ φ' tw tψ twStar tψStar t x := by
  intro φ φ' tw twStar x
  let g : Vec2 → Vec2 := fun y ↦ ∇ (tw t) y
  let gStar : Vec2 → Vec2 := fun y ↦ ∇ (twStar t) y
  let FEx : Vec2 → Vec2 := fun y ↦ eddyFluxLinearized νN 1 1 1 φ φ' (g y) (gStar y)
  let FPr : Vec2 → Vec2 := fun y ↦ eddyFluxLinearizedPrinted νN 1 1 1 φ φ' (g y) (gStar y)
  have hg_eq : ∀ y : Vec2, g y = vec2Mk (-Real.sqrt 2 * Real.sin (y 0)) 0 :=
    fun y ↦ gradient_mul_cos_x0 (Real.sqrt 2) y
  have hgS_eq : ∀ y : Vec2, gStar y = vec2Mk (-Real.sin (y 0)) 0 := fun y ↦ by
    simpa [twStar] using gradient_mul_cos_x0 1 y
  have hcos_cd : ContDiff ℝ 2 (fun y : Vec2 ↦ Real.cos (y 0)) :=
    (Real.contDiff_cos.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).of_le le_top
  have hg_cd : ContDiff ℝ 1 g := contDiff_one_gradient (contDiff_const.mul hcos_cd)
  have hgS_cd : ContDiff ℝ 1 gStar := contDiff_one_gradient hcos_cd
  have hx0_sin : 0 < Real.sin (x 0) := by
    have hx0 : x 0 = Real.pi / 4 := vec2Mk_apply_zero _ _
    rw [hx0, Real.sin_pi_div_four]; positivity
  have hgx_ne : g x ≠ 0 := fun h0 ↦ by
    have h := congr_arg (fun v : Vec2 ↦ v 0) h0
    rw [hg_eq] at h; simp only [vec2Mk_apply_zero, PiLp.zero_apply] at h
    exact (mul_ne_zero (neg_ne_zero.2 (Real.sqrt_ne_zero'.2 two_pos)) hx0_sin.ne') h
  have hnsq_pos : 0 < ‖g x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hgx_ne)
  have hnsq_diff : DifferentiableAt ℝ (fun y ↦ ‖g y‖ ^ 2) x := by
    have hcd : ContDiff ℝ 1 (fun y ↦ ‖g y‖ ^ 2) := by
      simpa only [real_inner_self_eq_norm_sq] using hg_cd.inner ℝ hg_cd
    exact hcd.differentiable one_ne_zero x
  have hsqrt_diff : DifferentiableAt ℝ (fun y ↦ Real.sqrt (‖g y‖ ^ 2)) x :=
    hnsq_diff.sqrt hnsq_pos.ne'
  have hsqrt_inv : DifferentiableAt ℝ (fun y ↦ (Real.sqrt (‖g y‖ ^ 2))⁻¹) x :=
    hsqrt_diff.inv (Real.sqrt_pos.2 hnsq_pos).ne'
  have hg_diff : DifferentiableAt ℝ g x := hg_cd.differentiable one_ne_zero x
  have hgS_diff : DifferentiableAt ℝ gStar x := hgS_cd.differentiable one_ne_zero x
  have hFEx_diff : DifferentiableAt ℝ FEx x := by
    have hs1 : DifferentiableAt ℝ (fun y ↦ eddyViscosityDerivS 1 1 1 φ φ' (‖g y‖ ^ 2)) x := by
      rw [show (fun y ↦ eddyViscosityDerivS 1 1 1 φ φ' (‖g y‖ ^ 2)) =
          fun y ↦ (Real.sqrt (‖g y‖ ^ 2))⁻¹ from funext fun y ↦ by
        simp only [eddyViscosityDerivS_def, φ, φ', one_pow, mul_zero, add_zero, one_div]
        by_cases hr : Real.sqrt (‖g y‖ ^ 2) = 0
        · simp [hr]
        · field_simp [hr]]
      exact hsqrt_inv
    have hs2 : DifferentiableAt ℝ (fun y ↦ eddyViscosity 1 1 1 φ (‖g y‖ ^ 2)) x := by
      rw [show (fun y ↦ eddyViscosity 1 1 1 φ (‖g y‖ ^ 2)) =
          fun y ↦ (Real.sqrt (‖g y‖ ^ 2) + 1) * 2 from
        funext fun y ↦ by simp [eddyViscosity_def, eddyViscosityBase_def, φ]]
      exact (hsqrt_diff.add_const 1).mul_const 2
    rw [show FEx = fun y ↦
        (2 * ⟪g y, gStar y⟫_ℝ * eddyViscosityDerivS 1 1 1 φ φ' (‖g y‖ ^ 2)) • g y +
          (νN + eddyViscosity 1 1 1 φ (‖g y‖ ^ 2)) • gStar y from
      funext fun y ↦ eddyFluxLinearized_def _ _ _ _ _ _ _ _]
    exact (((((hg_diff.inner ℝ hgS_diff).const_mul 2).mul hs1).smul hg_diff)).add
      ((hs2.const_add νN).smul hgS_diff)
  have hFPr_diff : DifferentiableAt ℝ FPr x := by
    have hs1 : DifferentiableAt ℝ
        (fun y ↦ eddyViscosityDerivSPrinted 1 1 1 φ φ' (‖g y‖ ^ 2)) x := by
      rw [show (fun y ↦ eddyViscosityDerivSPrinted 1 1 1 φ φ' (‖g y‖ ^ 2)) =
          fun y ↦ 2 * (Real.sqrt (‖g y‖ ^ 2))⁻¹ from funext fun y ↦ by
        simp only [eddyViscosityDerivSPrinted_def, eddyViscosityDerivS_def, φ, φ', one_pow,
          mul_zero, add_zero, one_div]
        by_cases hr : Real.sqrt (‖g y‖ ^ 2) = 0
        · simp [hr]
        · field_simp [hr]]
      exact hsqrt_inv.const_mul 2
    have hs2 : DifferentiableAt ℝ (fun y ↦ eddyViscosity 1 1 1 φ (‖g y‖ ^ 2)) x := by
      rw [show (fun y ↦ eddyViscosity 1 1 1 φ (‖g y‖ ^ 2)) =
          fun y ↦ (Real.sqrt (‖g y‖ ^ 2) + 1) * 2 from
        funext fun y ↦ by simp [eddyViscosity_def, eddyViscosityBase_def, φ]]
      exact (hsqrt_diff.add_const 1).mul_const 2
    rw [show FPr = fun y ↦
        (2 * ⟪g y, gStar y⟫_ℝ * eddyViscosityDerivSPrinted 1 1 1 φ φ' (‖g y‖ ^ 2)) • g y +
          (νN + eddyViscosity 1 1 1 φ (‖g y‖ ^ 2)) • gStar y from
      funext fun y ↦ eddyFluxLinearizedPrinted_def _ _ _ _ _ _ _ _]
    exact (((((hg_diff.inner ℝ hgS_diff).const_mul 2).mul hs1).smul hg_diff)).add
      ((hs2.const_add νN).smul hgS_diff)
  let D : Vec2 → Vec2 := fun y ↦ vec2Mk (-2 * Real.sqrt 2 * Real.sin (y 0) ^ 2) 0
  have hev : (fun y ↦ FPr y - FEx y) =ᶠ[𝓝 x] D := by
    have hU : {y : Vec2 | 0 < Real.sin (y 0)} ∈ 𝓝 x :=
      (isOpen_lt continuous_const (Real.continuous_sin.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous)).mem_nhds hx0_sin
    filter_upwards [hU] with y hy
    have hnsq : ‖g y‖ ^ 2 = 2 * Real.sin (y 0) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_vec2_eq, hg_eq]
      simp only [vec2Mk_apply_zero, vec2Mk_apply_one, mul_zero, add_zero]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hsq : Real.sqrt (‖g y‖ ^ 2) = Real.sqrt 2 * Real.sin (y 0) := by
      have hnonneg : 0 ≤ Real.sqrt 2 * Real.sin (y 0) := mul_nonneg (Real.sqrt_nonneg _) hy.le
      rw [hnsq, show 2 * Real.sin (y 0) ^ 2 = (Real.sqrt 2 * Real.sin (y 0)) ^ 2 by
        rw [mul_pow, Real.sq_sqrt (by norm_num)], Real.sqrt_sq hnonneg]
    have hinn : ⟪g y, gStar y⟫_ℝ = Real.sqrt 2 * Real.sin (y 0) ^ 2 := by
      rw [inner_vec2_eq, hg_eq, hgS_eq]
      simp only [vec2Mk_apply_zero, vec2Mk_apply_one, mul_zero, add_zero]; ring
    have hdiff : FPr y - FEx y =
        (2 * ⟪g y, gStar y⟫_ℝ * (eddyViscosityDerivSPrinted 1 1 1 φ φ' (‖g y‖ ^ 2) -
          eddyViscosityDerivS 1 1 1 φ φ' (‖g y‖ ^ 2))) • g y := by
      dsimp only [FPr, FEx]
      rw [eddyFluxLinearizedPrinted_def, eddyFluxLinearized_def]
      module
    have hdv : eddyViscosityDerivSPrinted 1 1 1 φ φ' (‖g y‖ ^ 2) -
        eddyViscosityDerivS 1 1 1 φ φ' (‖g y‖ ^ 2) = (Real.sqrt 2 * Real.sin (y 0))⁻¹ := by
      simp only [eddyViscosityDerivSPrinted_def, eddyViscosityDerivS_def, hsq, φ, φ',
        one_pow, mul_zero, add_zero, one_div]
      have hne : Real.sqrt 2 * Real.sin (y 0) ≠ 0 :=
        mul_ne_zero (Real.sqrt_pos.2 two_pos).ne' hy.ne'
      field_simp [hne]; ring
    have hsc : 2 * (Real.sqrt 2 * Real.sin (y 0) ^ 2) *
        (Real.sqrt 2 * Real.sin (y 0))⁻¹ = 2 * Real.sin (y 0) := by
      have hne : Real.sqrt 2 * Real.sin (y 0) ≠ 0 :=
        mul_ne_zero (Real.sqrt_pos.2 two_pos).ne' hy.ne'
      field_simp [hne]
    rw [hdiff, hdv, hinn, hg_eq, hsc, ← vec2Mk_eta (_ • vec2Mk _ _)]
    dsimp only [D]; congr 1
    · simp only [PiLp.smul_apply, smul_eq_mul, vec2Mk_apply_zero]; ring
    · simp only [PiLp.smul_apply, smul_eq_mul, vec2Mk_apply_one, mul_zero]
  have hD_div : TauCeti.PDE.pointwiseDiv D x = -2 * Real.sqrt 2 := by
    have hfd0 : HasFDerivAt (fun y : Vec2 ↦ D y 0)
        ((-4 * Real.sqrt 2 * Real.sin (x 0) * Real.cos (x 0)) •
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))) x := by
      have hs := (((Real.hasDerivAt_sin (x 0)).pow 2).comp_hasFDerivAt x
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt).const_mul (-2 * Real.sqrt 2)
      convert hs using 1
      · ext y; simp [D]
      · ext v; simp [smul_eq_mul]; ring
    have hD_diff : DifferentiableAt ℝ D x := by
      have heq : D = fun y : Vec2 ↦ D y 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
        ext y i; fin_cases i <;> simp [D]
      rw [heq]; exact hfd0.differentiableAt.smul_const _
    rw [pointwiseDiv_vec2_eq hD_diff, hfd0.fderiv, show (fun y : Vec2 ↦ D y 1) = fun _ ↦ 0 from
      funext fun y ↦ by simp [D]]
    simp only [Fin.isValue, smul_apply, PiLp.proj_apply, PiLp.single_eq_same, smul_eq_mul,
      mul_one, fderiv_fun_const, Pi.zero_apply, zero_apply, add_zero]
    have hx0 : x 0 = Real.pi / 4 := vec2Mk_apply_zero _ _
    rw [hx0, Real.sin_pi_div_four, Real.cos_pi_div_four]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    calc (-4 : ℝ) * Real.sqrt 2 * (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2)
        = -Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt 2) := by ring
      _ = -2 * Real.sqrt 2 := by rw [h2]; ring
  have hsub_div : TauCeti.PDE.pointwiseDiv FPr x - TauCeti.PDE.pointwiseDiv FEx x =
      TauCeti.PDE.pointwiseDiv D x := by
    rw [TauCeti.PDE.pointwiseDiv_apply, TauCeti.PDE.pointwiseDiv_apply,
      TauCeti.PDE.pointwiseDiv_apply, ← LinearMap.map_sub, ← ContinuousLinearMap.toLinearMap_sub,
      ← (hFPr_diff.hasFDerivAt.sub hFEx_diff.hasFDerivAt).fderiv,
      show FPr - FEx = fun y ↦ FPr y - FEx y from rfl, ← hev.fderiv_eq]
  intro heq
  have h0 : lesAdjointOp1Printed T νN α 1 1 1 φ φ' tw tψ twStar tψStar t x -
      lesAdjointOp1 T νN α 1 1 1 φ φ' tw tψ twStar tψStar t x = 0 := sub_eq_zero.2 heq
  rw [lesAdjointOp1Printed_def, lesAdjointOp1_def] at h0
  have h1 : TauCeti.PDE.pointwiseDiv FPr x - TauCeti.PDE.pointwiseDiv FEx x = 0 := by
    change _ - _ = 0 at h0; dsimp [FPr, FEx, g, gStar] at *; linarith
  rw [hsub_div, hD_div] at h1
  have hpos : (0 : ℝ) < 2 * Real.sqrt 2 := mul_pos two_pos (Real.sqrt_pos.2 two_pos)
  linarith

/-- Objective-gradient adjoint 2D LES system (`\label{eq:AdjJ2}` with palinstrophy source
$W(t, x) = D^{-1} (\mathcal{P}(t) - \widetilde{\mathcal{P}}(t)) \Delta \tilde{\omega}(t, x)$).
-/
def SolvesLESObjAdjoint (T D νN α η ν₀ smax : ℝ) (Ptarget : ℝ → ℝ) (φ φ' : ℝ → ℝ)
    (tw tψ twStar tψStar : ℝ → Vec2 → ℝ) : Prop :=
  SolvesLESAdjoint T νN α η ν₀ smax φ φ' tw tψ
    (fun t x ↦ (1 / D) * (Ptarget t - palinstrophy2D tw t) * Δ (tw t) x) twStar tψStar

theorem solvesLESObjAdjoint_def (T D νN α η ν₀ smax Ptarget φ φ' tw tψ twStar tψStar) :
    SolvesLESObjAdjoint T D νN α η ν₀ smax Ptarget φ φ' tw tψ twStar tψStar ↔
      SolvesLESAdjoint T νN α η ν₀ smax φ φ' tw tψ
        (fun t x ↦ (1 / D) * (Ptarget t - palinstrophy2D tw t) * Δ (tw t) x)
        twStar tψStar := by rfl

/-- Enstrophy-constraint adjoint 2D LES system (`\label{eq:AdjJ2}` with enstrophy source
$W(t, x) = T^{-1} \tilde{\omega}(t, x)$). -/
def SolvesLESEnstrophyAdjoint (T νN α η ν₀ smax : ℝ) (φ φ' : ℝ → ℝ)
    (tw tψ tbwStar tbψStar : ℝ → Vec2 → ℝ) : Prop :=
  SolvesLESAdjoint T νN α η ν₀ smax φ φ' tw tψ (fun t x ↦ T⁻¹ * tw t x) tbwStar tbψStar

theorem solvesLESEnstrophyAdjoint_def (T νN α η ν₀ smax φ φ' tw tψ tbwStar tbψStar) :
    SolvesLESEnstrophyAdjoint T νN α η ν₀ smax φ φ' tw tψ tbwStar tbψStar ↔
      SolvesLESAdjoint T νN α η ν₀ smax φ φ' tw tψ
        (fun t x ↦ T⁻¹ * tw t x) tbwStar tbψStar := by rfl

/-- Adjoint gradient pairing `\label{eq:dJ2}`--`\label{eq:dJ2b}` specialized to the
palinstrophy-matching objective source `SolvesLESObjAdjoint`. -/
theorem les_obj_adjoint_gradient_pairing {T D νN α η ν₀ smax : ℝ} {Ptarget : ℝ → ℝ}
    {φ φ' dφ : ℝ → ℝ} {tw tψ tw' tψ' twStar tψStar : ℝ → Vec2 → ℝ}
    (htw_reg : ∀ t ∈ Icc 0 T, ContDiff ℝ 2 (tw t) ∧ ContDiff ℝ 2 (tψ t) ∧
      IsDoublyTwoPiPeriodic (tw t) ∧ IsDoublyTwoPiPeriodic (tψ t))
    (hpert : SolvesLESPerturbation T νN α η ν₀ smax φ φ' dφ tw tψ tw' tψ')
    (hadj : SolvesLESObjAdjoint T D νN α η ν₀ smax Ptarget φ φ' tw tψ twStar tψStar)
    (hflux' : ∀ t ∈ Ioc 0 T, ContDiff ℝ 1 (fun y ↦
      eddyFluxLinearized νN η ν₀ smax φ φ' (∇ (tw t) y) (∇ (tw' t) y)))
    (hfluxStar : ∀ t ∈ Ioc 0 T, ContDiff ℝ 1 (fun y ↦
      eddyFluxLinearized νN η ν₀ smax φ φ' (∇ (tw t) y) (∇ (twStar t) y)))
    (hc_w' : ContinuousOn (Function.uncurry tw') (Icc 0 T ×ˢ univ))
    (hc_wStar : ContinuousOn (Function.uncurry twStar) (Icc 0 T ×ˢ univ))
    (hc_dw' : ContinuousOn (fun p : ℝ × Vec2 ↦ derivWithin (fun s ↦ tw' s p.2) (Icc 0 T) p.1)
      (Icc 0 T ×ˢ univ))
    (hc_dwStar : ContinuousOn (fun p : ℝ × Vec2 ↦ derivWithin (fun s ↦ twStar s p.2) (Icc 0 T) p.1)
      (Icc 0 T ×ˢ univ))
    (hc_rhs : ContinuousOn (fun p : ℝ × Vec2 ↦ eddyViscosityBase η ν₀ (‖∇ (tw p.1) p.2‖ ^ 2) *
      ⟪∇ (tw p.1) p.2, ∇ (twStar p.1) p.2⟫_ℝ * dφ (‖∇ (tw p.1) p.2‖ ^ 2 / smax))
      (Icc 0 T ×ˢ univ)) :
    (1 / D) * ∫ t in (0 : ℝ)..T, (Ptarget t - palinstrophy2D tw t) *
        torusIntegral (fun x ↦ Δ (tw t) x * tw' t x) =
      -∫ t in (0 : ℝ)..T, torusIntegral (fun x ↦ eddyViscosityBase η ν₀ (‖∇ (tw t) x‖ ^ 2) *
        ⟪∇ (tw t) x, ∇ (twStar t) x⟫_ℝ * dφ (‖∇ (tw t) x‖ ^ 2 / smax)) := by
  have hpair := les_adjoint_gradient_pairing htw_reg hpert hadj hflux' hfluxStar hc_w' hc_wStar
    hc_dw' hc_dwStar hc_rhs
  rw [← hpair, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [← mul_assoc, ← torusIntegral_const_mul]
  congr 1; ext x; ring

/-- Adjoint gradient pairing `\label{eq:RieszE0}` specialized to the time-averaged enstrophy
constraint source `SolvesLESEnstrophyAdjoint`. -/
theorem les_enstrophy_adjoint_gradient_pairing {T νN α η ν₀ smax : ℝ}
    {φ φ' dφ : ℝ → ℝ} {tw tψ tw' tψ' tbwStar tbψStar : ℝ → Vec2 → ℝ}
    (htw_reg : ∀ t ∈ Icc 0 T, ContDiff ℝ 2 (tw t) ∧ ContDiff ℝ 2 (tψ t) ∧
      IsDoublyTwoPiPeriodic (tw t) ∧ IsDoublyTwoPiPeriodic (tψ t))
    (hpert : SolvesLESPerturbation T νN α η ν₀ smax φ φ' dφ tw tψ tw' tψ')
    (hadj : SolvesLESEnstrophyAdjoint T νN α η ν₀ smax φ φ' tw tψ tbwStar tbψStar)
    (hflux' : ∀ t ∈ Ioc 0 T, ContDiff ℝ 1 (fun y ↦
      eddyFluxLinearized νN η ν₀ smax φ φ' (∇ (tw t) y) (∇ (tw' t) y)))
    (hfluxStar : ∀ t ∈ Ioc 0 T, ContDiff ℝ 1 (fun y ↦
      eddyFluxLinearized νN η ν₀ smax φ φ' (∇ (tw t) y) (∇ (tbwStar t) y)))
    (hc_w' : ContinuousOn (Function.uncurry tw') (Icc 0 T ×ˢ univ))
    (hc_wStar : ContinuousOn (Function.uncurry tbwStar) (Icc 0 T ×ˢ univ))
    (hc_dw' : ContinuousOn (fun p : ℝ × Vec2 ↦ derivWithin (fun s ↦ tw' s p.2) (Icc 0 T) p.1)
      (Icc 0 T ×ˢ univ))
    (hc_dwStar : ContinuousOn (fun p : ℝ × Vec2 ↦ derivWithin (fun s ↦ tbwStar s p.2) (Icc 0 T) p.1)
      (Icc 0 T ×ˢ univ))
    (hc_rhs : ContinuousOn (fun p : ℝ × Vec2 ↦ eddyViscosityBase η ν₀ (‖∇ (tw p.1) p.2‖ ^ 2) *
      ⟪∇ (tw p.1) p.2, ∇ (tbwStar p.1) p.2⟫_ℝ * dφ (‖∇ (tw p.1) p.2‖ ^ 2 / smax))
      (Icc 0 T ×ˢ univ)) :
    T⁻¹ * ∫ t in (0 : ℝ)..T, torusIntegral (fun x ↦ tw t x * tw' t x) =
      -∫ t in (0 : ℝ)..T, torusIntegral (fun x ↦ eddyViscosityBase η ν₀ (‖∇ (tw t) x‖ ^ 2) *
        ⟪∇ (tw t) x, ∇ (tbwStar t) x⟫_ℝ * dφ (‖∇ (tw t) x‖ ^ 2 / smax)) := by
  have hpair := les_adjoint_gradient_pairing htw_reg hpert hadj hflux' hfluxStar hc_w' hc_wStar
    hc_dw' hc_dwStar hc_rhs
  rw [← hpair, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [← torusIntegral_const_mul]
  congr 1; ext x; ring

end LinearizedAndAdjointDuality

end Papers.arxiv_2312_01929
