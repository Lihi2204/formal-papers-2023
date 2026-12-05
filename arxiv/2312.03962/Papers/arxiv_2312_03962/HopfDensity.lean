module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter H. Baxendale, "Lyapunov exponents and
   shear-induced chaos for a Hopf bifurcation with additive noise", arXiv:2312.03962,
   https://arxiv.org/abs/2312.03962, DOI: https://doi.org/10.1007/s00440-024-01301-4. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03962.HopfDiffusion

import PaperLib.Probability.Diffusion.EllipticPositivity
import PaperLib.Probability.HypoellipticDiffusion.HormanderCondition
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Smooth Strictly Positive Density for the Projective-Polar Hopf Diffusion

This module constructs the global two-dimensional isothermal covering projection
`Papers.«arxiv-2312.03962».iso2 (u, θ) = (e^u, θ mod π)` and proves that every invariant
probability measure `ν`
of `Papers.«arxiv-2312.03962».hopfGenerator μ a b σ` (`σ ≠ 0`) admits a globally `C^∞` , `π`
-periodic, everywhere
strictly positive density `ρ : EuclideanSpace ℝ (Fin 2) → ℝ` representing `ν` on the fundamental
strip `ℝ × [0, π)`, and hence satisfies `Measure.IsOpenPosMeasure`.

## Main declarations

* `Papers.«arxiv-2312.03962».iso2` , `Papers.«arxiv-2312.03962».iso2_def` ,
  `Papers.«arxiv-2312.03962».iso2_fst` , `Papers.«arxiv-2312.03962».iso2_snd` ,
  `Papers.«arxiv-2312.03962».continuous_iso2` , `Papers.«arxiv-2312.03962».iso2_add_single_one_pi`
  : two-dimensional isothermal
  covering map `(u, θ) ↦ (e^u, θ mod π)` and its `π`-periodicity.
* `Papers.«arxiv-2312.03962».exists_smooth_pos_density_of_isHopfInvariantProbMeasure` : global
  `C^∞` , strictly
  positive, `π`-periodic density representation on `ℝ × [0, π)` via local Hörmander regularity,
  overlap gluing, the classical Fokker–Planck adjoint PDE, and the Hopf strong minimum principle.
* `Papers.«arxiv-2312.03962».isOpenPosMeasure_of_isHopfInvariantProbMeasure` : strict positivity on
  all nonempty
  open subsets of `Set.Ioi (0 : ℝ) × AddCircle Real.pi`.

## Source correspondence

* Section 1.1 (`\eqref{r}`, `\eqref{psi}`): smooth strictly positive density and full support of
  stationary distributions of the projective-polar Hopf diffusion ↔
  `Papers.«arxiv-2312.03962».exists_smooth_pos_density_of_isHopfInvariantProbMeasure`,
  `Papers.«arxiv-2312.03962».isOpenPosMeasure_of_isHopfInvariantProbMeasure`.

-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal

namespace Papers.arxiv_2312_03962

/-! ### Part 1: 2D isothermal coordinates and elliptic generator comparison -/

/-- Two-dimensional isothermal covering projection `(u, θ) ↦ (e^u, θ mod π)` from
`EuclideanSpace ℝ (Fin 2)` onto `Set.Ioi (0 : ℝ) × AddCircle Real.pi`. -/
def iso2 (x : EuclideanSpace ℝ (Fin 2)) : Set.Ioi (0 : ℝ) × AddCircle Real.pi :=
  (⟨Real.exp (x 0), Real.exp_pos (x 0)⟩, (x 1 : AddCircle Real.pi))

/-- Definitional expansion of `iso2`. -/
theorem iso2_def (x : EuclideanSpace ℝ (Fin 2)) :
    iso2 x = (⟨Real.exp (x 0), Real.exp_pos (x 0)⟩, (x 1 : AddCircle Real.pi)) := rfl

/-- First coordinate of `iso2`. -/
@[simp, grind =] theorem iso2_fst (x : EuclideanSpace ℝ (Fin 2)) :
    (iso2 x).1 = ⟨Real.exp (x 0), Real.exp_pos (x 0)⟩ := rfl

/-- Second coordinate of `iso2`. -/
@[simp, grind =] theorem iso2_snd (x : EuclideanSpace ℝ (Fin 2)) :
    (iso2 x).2 = (x 1 : AddCircle Real.pi) := rfl

/-- Continuity of `iso2`. -/
@[continuity, fun_prop] theorem continuous_iso2 : Continuous iso2 :=
  (Real.continuous_exp.comp (EuclideanSpace.proj (0 : Fin 2)).continuous).subtype_mk _ |>.prodMk
    (QuotientAddGroup.continuous_mk.comp (EuclideanSpace.proj (1 : Fin 2)).continuous)

/-- `π`-periodicity of `iso2` in the angular coordinate. -/
@[simp, grind =] theorem iso2_add_single_one_pi (x : EuclideanSpace ℝ (Fin 2)) :
    iso2 (x + EuclideanSpace.single (1 : Fin 2) Real.pi) = iso2 x := by
  ext
  · simp [iso2_def]
  · change (((x 1 + Real.pi : ℝ) : AddCircle Real.pi)) = (x 1 : AddCircle Real.pi)
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]; exact ⟨-1, by simp⟩

private lemma iso2_add_zsmul_pi (x : EuclideanSpace ℝ (Fin 2)) (k : ℤ) :
    iso2 (x + (k : ℝ) • EuclideanSpace.single (1 : Fin 2) Real.pi) = iso2 x := by
  ext
  · simp [iso2_def]
  · change (((x 1 + (k : ℝ) * Real.pi : ℝ) : AddCircle Real.pi)) = (x 1 : AddCircle Real.pi)
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]; exact ⟨-k, by simp [zsmul_eq_mul]⟩

private lemma periodic_zsmul {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hper : ∀ x, g (x + EuclideanSpace.single (1 : Fin 2) Real.pi) = g x)
    (x : EuclideanSpace ℝ (Fin 2)) (k : ℤ) :
    g (x + (k : ℝ) • EuclideanSpace.single (1 : Fin 2) Real.pi) = g x := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [show (((n : ℤ) + 1 : ℤ) : ℝ) • EuclideanSpace.single (1 : Fin 2) Real.pi =
        ((n : ℤ) : ℝ) • EuclideanSpace.single (1 : Fin 2) Real.pi +
          EuclideanSpace.single (1 : Fin 2) Real.pi by
      push_cast; rw [add_smul, one_smul], ← add_assoc, hper, ih]
  | pred n ih =>
    have hstep := hper (x + ((-(n : ℤ) - 1 : ℤ) : ℝ) • EuclideanSpace.single (1 : Fin 2) Real.pi)
    rw [add_assoc, show ((-(n : ℤ) - 1 : ℤ) : ℝ) • EuclideanSpace.single (1 : Fin 2) Real.pi +
        EuclideanSpace.single (1 : Fin 2) Real.pi =
        ((-(n : ℤ) : ℤ) : ℝ) • EuclideanSpace.single (1 : Fin 2) Real.pi by
      push_cast; rw [sub_smul, one_smul, sub_add_cancel]] at hstep
    exact hstep.symm.trans ih

private lemma isOpenMap_iso2 : IsOpenMap iso2 := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ₜ ℝ × ℝ :=
    { toFun := fun x ↦ (x 0, x 1)
      invFun := fun q ↦ !₂[q.1, q.2]
      left_inv := fun x ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun q ↦ by ext <;> rfl
      continuous_toFun :=
        (EuclideanSpace.proj (0 : Fin 2)).continuous.prodMk
          (EuclideanSpace.proj (1 : Fin 2)).continuous
      continuous_invFun := (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i ↦ by
        fin_cases i; exacts [continuous_fst, continuous_snd] }
  let expH : ℝ ≃ₜ Set.Ioi (0 : ℝ) :=
    { toFun := fun u ↦ ⟨Real.exp u, Real.exp_pos u⟩
      invFun := fun r ↦ Real.log r.1
      left_inv := Real.log_exp
      right_inv := fun r ↦ Subtype.ext (Real.exp_log r.2)
      continuous_toFun := Real.continuous_exp.subtype_mk _
      continuous_invFun := Real.continuousOn_log.comp_continuous continuous_subtype_val
        fun r ↦ r.2.ne' }
  rw [show iso2 = (Prod.map expH (fun θ : ℝ ↦ (θ : AddCircle Real.pi))) ∘ e from by ext x <;> rfl]
  exact (expH.isOpenMap.prodMap
    (QuotientAddGroup.isOpenQuotientMap_mk (N := AddSubgroup.zmultiples Real.pi)).isOpenMap).comp
    e.isOpenMap

private lemma injOn_iso2_ball (x₀ : EuclideanSpace ℝ (Fin 2)) :
    Set.InjOn iso2 (Metric.ball x₀ (Real.pi / 2)) := by
  intro x hx y hy hxy
  have h0 : x 0 = y 0 := Real.exp_injective (congrArg (fun p ↦ p.1.1) hxy)
  have h1_mod : (x 1 : AddCircle Real.pi) = (y 1 : AddCircle Real.pi) := congrArg Prod.snd hxy
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at h1_mod
  obtain ⟨k, hk⟩ := h1_mod
  have hdiff : y 1 - x 1 = (k : ℝ) * Real.pi := by
    have hk' : (k : ℝ) * Real.pi = -x 1 + y 1 := by simpa [zsmul_eq_mul] using hk
    linarith
  have hdist : dist y x < Real.pi := by
    calc dist y x ≤ dist y x₀ + dist x₀ x := dist_triangle y x₀ x
      _ = dist y x₀ + dist x x₀ := by rw [dist_comm x₀ x]
      _ < Real.pi / 2 + Real.pi / 2 := add_lt_add (Metric.mem_ball.mp hy) (Metric.mem_ball.mp hx)
      _ = Real.pi := by ring
  have habs_lt : |y 1 - x 1| < Real.pi := by
    calc |y 1 - x 1| = ‖(y - x) 1‖ := by simp [Real.norm_eq_abs]
      _ ≤ ‖y - x‖ := PiLp.norm_apply_le (y - x) 1
      _ = dist y x := (dist_eq_norm y x).symm
      _ < Real.pi := hdist
  rw [hdiff, abs_mul, abs_of_pos Real.pi_pos] at habs_lt
  have hk_abs : |(k : ℝ)| < 1 := by nlinarith [Real.pi_pos]
  have hk0 : k = 0 := by
    have hlt1 : |k| < 1 := by exact_mod_cast hk_abs
    have hnn : 0 ≤ |k| := abs_nonneg k
    exact abs_eq_zero.mp (by omega)
  have h1 : x 1 = y 1 := by rw [hk0, Int.cast_zero, zero_mul] at hdiff; linarith
  ext i; fin_cases i; exacts [h0, h1]

private def hopfIsoV0 (μ a b σ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[μ - a * Real.exp (2 * x 0) + (1 / 2 : ℝ) * σ ^ 2 * Real.exp (-2 * x 0),
     2 * Real.exp (2 * x 0) * Real.cos (x 1) * (b * Real.cos (x 1) + a * Real.sin (x 1))]

private def hopfIsoV (σ : ℝ) (k : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single k (σ * Real.exp (-x 0))

private def hopfIsoB (μ a b : ℝ) (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if i = 0 then μ - a * Real.exp (2 * x 0)
  else 2 * Real.exp (2 * x 0) * Real.cos (x 1) * (b * Real.cos (x 1) + a * Real.sin (x 1))

private lemma contDiff_hopfIsoB {m : WithTop ℕ∞} (μ a b : ℝ) (i : Fin 2) :
    ContDiff ℝ m (hopfIsoB μ a b i) := by
  have hp0 : ContDiff ℝ m (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  have hp1 : ContDiff ℝ m (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  fin_cases i
  · exact contDiff_const.sub (contDiff_const.mul
      (Real.contDiff_exp.comp (contDiff_const.mul hp0)))
  · exact ((contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul hp0))).mul
      (Real.contDiff_cos.comp hp1)).mul
      ((contDiff_const.mul (Real.contDiff_cos.comp hp1)).add
        (contDiff_const.mul (Real.contDiff_sin.comp hp1)))

private lemma contDiff_euclid2_pair {m : WithTop ℕ∞} {f₀ f₁ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf₀ : ContDiff ℝ m f₀) (hf₁ : ContDiff ℝ m f₁) :
    ContDiff ℝ m (fun x : EuclideanSpace ℝ (Fin 2) ↦ !₂[f₀ x, f₁ x]) := by
  rw [show (fun x : EuclideanSpace ℝ (Fin 2) ↦ !₂[f₀ x, f₁ x]) =
      fun x ↦ f₀ x • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        f₁ x • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) from by
    ext x i; fin_cases i <;> simp]
  exact (hf₀.smul contDiff_const).add (hf₁.smul contDiff_const)

private lemma isHormanderDiffusion_hopfIso (μ a b : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    IsHormanderDiffusion (hopfIsoV0 μ a b σ) (hopfIsoV σ) := by
  have hp0 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  have hs0 : ContDiff ℝ ∞ (hopfIsoV0 μ a b σ) := contDiff_euclid2_pair
    ((contDiff_hopfIsoB μ a b 0).add
      (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul hp0))))
    (contDiff_hopfIsoB μ a b 1)
  have hsV : ∀ k : Fin 2, ContDiff ℝ ∞ (hopfIsoV σ k) := fun k ↦ by
    rw [show hopfIsoV σ k = fun x ↦ (σ * Real.exp (-x 0)) • EuclideanSpace.single k (1 : ℝ) from by
      ext x i; by_cases hik : i = k <;> simp [hopfIsoV, hik]]
    exact (contDiff_const.mul (Real.contDiff_exp.comp hp0.neg)).smul contDiff_const
  refine ⟨hs0, hsV, satisfiesHormanderCondition_of_step_zero _ _ fun x ↦ ?_⟩
  rw [eq_top_iff]; intro v _
  have hne : σ * Real.exp (-x 0) ≠ 0 := mul_ne_zero hσ (Real.exp_ne_zero _)
  rw [show v = (v 0 / (σ * Real.exp (-x 0))) • hopfIsoV σ 0 x +
      (v 1 / (σ * Real.exp (-x 0))) • hopfIsoV σ 1 x from by
    ext i; fin_cases i <;> simp [hopfIsoV, div_mul_cancel₀ _ hne]]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))

private lemma lineDeriv_euclid2_eq {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (x v : EuclideanSpace ℝ (Fin 2)) :
    lineDeriv ℝ φ x v =
      v 0 * lineDeriv ℝ φ x (EuclideanSpace.single 0 1) +
        v 1 * lineDeriv ℝ φ x (EuclideanSpace.single 1 1) := by
  have hd := hφ.differentiable one_ne_zero x
  rw [hd.lineDeriv_eq_fderiv, hd.lineDeriv_eq_fderiv, hd.lineDeriv_eq_fderiv]
  conv_lhs => rw [show v = v 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      v 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) from by ext i; fin_cases i <;> simp]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

private lemma ellipticOp_hopfIso_eq {μ a b σ : ℝ} {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (x : EuclideanSpace ℝ (Fin 2)) :
    ellipticOp (fun z ↦ σ ^ 2 * Real.exp (-2 * z 0)) (hopfIsoB μ a b) 0 φ x =
      stratonovichDiffusionOp (hopfIsoV0 μ a b σ) (hopfIsoV σ) φ x := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have hd_cd : ∀ k : Fin 2, ContDiff ℝ 1
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ lineDeriv ℝ φ y (EuclideanSpace.single k 1)) :=
    fun k ↦ by
      rw [show (fun y ↦ lineDeriv ℝ φ y (EuclideanSpace.single k 1)) =
        fun y ↦ fderiv ℝ φ y (EuclideanSpace.single k 1) from
        funext fun y ↦ (hφ1.differentiable one_ne_zero y).lineDeriv_eq_fderiv]
      exact ((hφ.of_le (by simp : (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).fderiv_right
        (m := 1) (by norm_num)).clm_apply contDiff_const
  have hv_act : ∀ (k : Fin 2) (g : EuclideanSpace ℝ (Fin 2) → ℝ), ContDiff ℝ 1 g →
      ∀ y : EuclideanSpace ℝ (Fin 2),
        vecFieldAct (hopfIsoV σ k) g y =
          σ * Real.exp (-y 0) * lineDeriv ℝ g y (EuclideanSpace.single k 1) := fun k g hg y ↦ by
    rw [vecFieldAct_apply, lineDeriv_euclid2_eq hg y (hopfIsoV σ k y)]
    fin_cases k <;> simp [hopfIsoV]
  have hv0 : vecFieldAct (hopfIsoV0 μ a b σ) φ x =
      (hopfIsoB μ a b 0 x + (1 / 2 : ℝ) * σ ^ 2 * Real.exp (-2 * x 0)) *
        lineDeriv ℝ φ x (EuclideanSpace.single 0 1) +
      hopfIsoB μ a b 1 x * lineDeriv ℝ φ x (EuclideanSpace.single 1 1) := by
    rw [vecFieldAct_apply, lineDeriv_euclid2_eq hφ1 x (hopfIsoV0 μ a b σ x)]
    simp [hopfIsoV0, hopfIsoB]
  have hp0 : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦ σ * Real.exp (-y 0)) :=
    contDiff_const.mul (Real.contDiff_exp.comp
      ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.neg))
  have hv_sq : ∀ k : Fin 2,
      vecFieldAct (hopfIsoV σ k) (vecFieldAct (hopfIsoV σ k) φ) x =
        σ ^ 2 * Real.exp (-2 * x 0) *
          (lineDeriv ℝ (fun y ↦ lineDeriv ℝ φ y (EuclideanSpace.single k 1)) x
            (EuclideanSpace.single k 1) -
          (if k = 0 then lineDeriv ℝ φ x (EuclideanSpace.single 0 1) else 0)) := fun k ↦ by
    rw [show vecFieldAct (hopfIsoV σ k) φ =
      fun y ↦ (σ * Real.exp (-y 0)) * lineDeriv ℝ φ y (EuclideanSpace.single k 1) from
      funext (hv_act k φ hφ1), hv_act k _ (hp0.mul (hd_cd k)) x]
    have hmul : lineDeriv ℝ (fun y ↦ (σ * Real.exp (-y 0)) *
          lineDeriv ℝ φ y (EuclideanSpace.single k 1)) x (EuclideanSpace.single k 1) =
        lineDeriv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ σ * Real.exp (-y 0)) x
          (EuclideanSpace.single k 1) * lineDeriv ℝ φ x (EuclideanSpace.single k 1) +
        (σ * Real.exp (-x 0)) * lineDeriv ℝ (fun y ↦ lineDeriv ℝ φ y (EuclideanSpace.single k 1)) x
          (EuclideanSpace.single k 1) := by
      simpa only [lineDeriv, zero_smul, add_zero] using
        deriv_fun_mul (hp0.differentiable one_ne_zero x).lineDifferentiableAt
          ((hd_cd k).differentiable one_ne_zero x).lineDifferentiableAt
    have hexp_d : lineDeriv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ σ * Real.exp (-y 0)) x
        (EuclideanSpace.single k 1) = if k = 0 then -(σ * Real.exp (-x 0)) else 0 := by
      rw [lineDeriv]; fin_cases k
      · dsimp only
        have hfn : (fun t : ℝ ↦
            σ * Real.exp (-(x + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0)) =
            fun t ↦ σ * Real.exp (-(x 0 + t)) := by ext t; simp
        change deriv (fun t : ℝ ↦
            σ * Real.exp (-(x + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0)) 0 = _
        rw [hfn]; simpa using
          ((((hasDerivAt_id (0 : ℝ)).const_add (x 0)).fun_neg).exp.const_mul σ).deriv
      · dsimp only
        have hfn : (fun t : ℝ ↦
            σ * Real.exp (-(x + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0)) =
            fun _ ↦ σ * Real.exp (-x 0) := by ext t; simp
        change deriv (fun t : ℝ ↦
            σ * Real.exp (-(x + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0)) 0 = _
        rw [hfn, deriv_const]; rfl
    rw [hmul, hexp_d, show -2 * x 0 = -x 0 + -x 0 by ring, Real.exp_add]
    fin_cases k <;> simp <;> ring
  rw [ellipticOp_apply, stratonovichDiffusionOp_apply, Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_two, hv0, hv_sq 0, hv_sq 1]
  simp only [Pi.zero_apply, zero_mul, add_zero, ↓reduceIte, Fin.one_eq_zero_iff,
    Nat.reduceEqDiff]; ring

/-! ### Part 2: Local ball pushforwards, pullbacks, and smooth approximation -/

private def hopf2Push (x₀ : EuclideanSpace ℝ (Fin 2)) (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) : ℝ := by
  classical
  exact if h : ∃ y ∈ Metric.ball x₀ (Real.pi / 2), iso2 y = p then φ h.choose else 0

private lemma hopf2Push_iso2_of_mem {x₀ y : EuclideanSpace ℝ (Fin 2)}
    (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (hy : y ∈ Metric.ball x₀ (Real.pi / 2)) :
    hopf2Push x₀ φ (iso2 y) = φ y := by
  classical
  have hex : ∃ z ∈ Metric.ball x₀ (Real.pi / 2), iso2 z = iso2 y := ⟨y, hy, rfl⟩
  rw [hopf2Push, dite_eq_left_of_eq_true (eq_true hex)]
  congr 1; exact injOn_iso2_ball x₀ hex.choose_spec.1 hy hex.choose_spec.2

private lemma hopf2Push_eq_zero_of_notMem {x₀ : EuclideanSpace ℝ (Fin 2)}
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {p : Set.Ioi (0 : ℝ) × AddCircle Real.pi} (hp : p ∉ iso2 '' tsupport φ) :
    hopf2Push x₀ φ p = 0 := by
  classical
  dsimp only [hopf2Push]; split_ifs with h
  · exact image_eq_zero_of_notMem_tsupport fun hmem ↦ hp ⟨h.choose, hmem, h.choose_spec.2⟩
  · rfl

private lemma hasCompactSupport_hopf2Push {x₀ : EuclideanSpace ℝ (Fin 2)}
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hsupp : HasCompactSupport φ) :
    HasCompactSupport (hopf2Push x₀ φ) :=
  HasCompactSupport.of_support_subset_isCompact (hsupp.image continuous_iso2) fun _ hp ↦ by
    by_contra hnot; exact Function.mem_support.mp hp (hopf2Push_eq_zero_of_notMem hnot)

private lemma isHopfSmooth_hopf2Push {x₀ : EuclideanSpace ℝ (Fin 2)}
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ)
    (hsub : tsupport φ ⊆ Metric.ball x₀ (Real.pi / 2)) :
    IsHopfSmooth ∞ (hopf2Push x₀ φ) := by
  rw [isHopfSmooth_iff]; intro q hq; have hr : 0 < q.1 := hq.1
  refine ContDiffAt.contDiffWithinAt ?_
  let p : Set.Ioi (0 : ℝ) × AddCircle Real.pi := (⟨q.1, hr⟩, (q.2 : AddCircle Real.pi))
  by_cases hex : ∃ y ∈ Metric.ball x₀ (Real.pi / 2), iso2 y = p
  · obtain ⟨y, hy_ball, hy_eq⟩ := hex
    have hy0 : y 0 = Real.log q.1 := by
      have h0 : Real.exp (y 0) = q.1 := congrArg (fun z ↦ z.1.1) hy_eq
      rw [← h0, Real.log_exp]
    have hy1_mod : (y 1 : AddCircle Real.pi) = (q.2 : AddCircle Real.pi) := congrArg Prod.snd hy_eq
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hy1_mod
    obtain ⟨k, hk⟩ := hy1_mod
    have hy1 : y 1 = q.2 + ((-k : ℤ) : ℝ) * Real.pi := by
      have hk' : (k : ℝ) * Real.pi = -y 1 + q.2 := by simpa [zsmul_eq_mul] using hk
      push_cast; linarith
    let g : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun z ↦ !₂[Real.log z.1, z.2 + ((-k : ℤ) : ℝ) * Real.pi]
    have hg_q : g q = y := by ext i; fin_cases i; exacts [hy0.symm, hy1.symm]
    have hg_cd : ContDiffAt ℝ ∞ g q := by
      have hlog : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ ↦ Real.log z.1) q :=
        (Real.contDiffAt_log.mpr hr.ne').comp q contDiff_fst.contDiffAt
      have hlin : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ ↦ z.2 + ((-k : ℤ) : ℝ) * Real.pi) q :=
        contDiff_snd.contDiffAt.add contDiffAt_const
      rw [show g = fun z ↦ (Real.log z.1) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          (z.2 + ((-k : ℤ) : ℝ) * Real.pi) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) from by
        ext z i; fin_cases i <;> simp [g]]
      exact (hlog.smul contDiffAt_const).add (hlin.smul contDiffAt_const)
    refine (hφ.contDiffAt.comp q hg_cd).congr_of_eventuallyEq ?_
    filter_upwards [Filter.inter_mem ((isOpen_Ioi.preimage continuous_fst).mem_nhds hr)
      (hg_cd.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (hg_q ▸ hy_ball)))]
      with z ⟨hz_pos, hz_ball⟩
    have hz0 : 0 < z.1 := hz_pos
    have hiso : iso2 (g z) = (⟨z.1, hz0⟩, (z.2 : AddCircle Real.pi)) := by
      ext
      · simp [iso2_def, g, Real.exp_log hz0]
      · change (((z.2 + ((-k : ℤ) : ℝ) * Real.pi : ℝ) : AddCircle Real.pi)) =
          (z.2 : AddCircle Real.pi)
        rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]; exact ⟨k, by simp [zsmul_eq_mul]⟩
    change (if h : 0 < z.1 then hopf2Push x₀ φ (⟨z.1, h⟩, (z.2 : AddCircle Real.pi)) else 0) =
      φ (g z)
    rw [dite_eq_left_of_eq_true (eq_true hz0), ← hiso, hopf2Push_iso2_of_mem φ hz_ball]
  · have hp_not : p ∉ iso2 '' tsupport φ := fun ⟨y, hy, hy_eq⟩ ↦ hex ⟨y, hsub hy, hy_eq⟩
    have hclosed : IsClosed (iso2 '' tsupport φ) := (hsupp.image continuous_iso2).isClosed
    let g₀ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun z ↦ !₂[Real.log z.1, z.2]
    let ψ : ℝ × ℝ → Set.Ioi (0 : ℝ) × AddCircle Real.pi := iso2 ∘ g₀
    have hψ_cont : ContinuousAt ψ q := by
      have hg₀_cont : ContinuousAt g₀ q := by
        rw [show g₀ = fun z ↦ Real.log z.1 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
            z.2 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) from by
          ext z i; fin_cases i <;> simp [g₀]]
        exact (((Real.continuousAt_log hr.ne').comp continuous_fst.continuousAt).smul
          continuousAt_const).add (continuous_snd.continuousAt.smul continuousAt_const)
      exact continuous_iso2.continuousAt.comp hg₀_cont
    have hψ_q : ψ q = p := by
      ext
      · exact Real.exp_log hr
      · rfl
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Filter.inter_mem ((isOpen_Ioi.preimage continuous_fst).mem_nhds hr)
      (hψ_cont.preimage_mem_nhds (hclosed.isOpen_compl.mem_nhds (hψ_q ▸ hp_not)))]
      with z ⟨hz_pos, hz_not⟩
    have hz0 : 0 < z.1 := hz_pos
    change (if h : 0 < z.1 then hopf2Push x₀ φ (⟨z.1, h⟩, (z.2 : AddCircle Real.pi)) else 0) = 0
    rw [dite_eq_left_of_eq_true (eq_true hz0)]
    apply hopf2Push_eq_zero_of_notMem
    have heq : (⟨z.1, hz0⟩, (z.2 : AddCircle Real.pi)) = ψ z := by
      ext
      · exact (Real.exp_log hz0).symm
      · rfl
    rw [heq]; exact hz_not

private lemma hopfGenerator_hopf2Push_iso2 {μ a b σ : ℝ} {x₀ x : EuclideanSpace ℝ (Fin 2)}
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hx : x ∈ Metric.ball x₀ (Real.pi / 2)) :
    hopfGenerator μ a b σ (hopf2Push x₀ φ) (iso2 x) =
      ellipticOp (fun z ↦ σ ^ 2 * Real.exp (-2 * z 0)) (hopfIsoB μ a b) 0 φ x := by
  let h0 : ℝ → ℝ := fun u ↦ φ !₂[u, x 1]
  have hh0_cd : ContDiff ℝ ∞ h0 := hφ.comp <| by
    rw [show (fun u : ℝ ↦ (!₂[u, x 1] : EuclideanSpace ℝ (Fin 2))) =
        fun u ↦ u • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          x 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) from by ext u i; fin_cases i <;> simp]
    exact (contDiff_id.smul contDiff_const).add contDiff_const
  have hh0_d1 : Differentiable ℝ h0 := hh0_cd.differentiable (by simp)
  have hh0_d2 : Differentiable ℝ (deriv h0) :=
    ((contDiff_succ_iff_deriv.mp (hh0_cd.of_le (by simp))).2.2).differentiable one_ne_zero
  have hrad_ev : (fun r : ℝ ↦ if hr : 0 < r then hopf2Push x₀ φ (⟨r, hr⟩, (iso2 x).2) else 0)
      =ᶠ[𝓝 (Real.exp (x 0))] fun r ↦ h0 (Real.log r) := by
    let g : ℝ → EuclideanSpace ℝ (Fin 2) := fun r ↦ !₂[Real.log r, x 1]
    have hg_cont : ContinuousAt g (Real.exp (x 0)) := by
      rw [show g = fun r ↦ Real.log r • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          x 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) from by ext r i; fin_cases i <;> simp [g]]
      exact ((Real.continuousAt_log (Real.exp_ne_zero _)).smul continuousAt_const).add
        continuousAt_const
    have hg_at : g (Real.exp (x 0)) = x := by ext i; fin_cases i; exacts [by simp [g], rfl]
    filter_upwards [Filter.inter_mem (isOpen_Ioi.mem_nhds (Real.exp_pos (x 0)))
      (hg_cont.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (hg_at ▸ hx)))] with r ⟨hr, hr_ball⟩
    have hr0 : 0 < r := hr
    rw [dite_eq_left_of_eq_true (eq_true hr0)]
    have hiso : iso2 (g r) = (⟨r, hr0⟩, (iso2 x).2) := by
      ext
      · simp [iso2_def, g, Real.exp_log hr0]
      · rfl
    rw [← hiso, hopf2Push_iso2_of_mem φ hr_ball]
  have hpr1 : partialR (hopf2Push x₀ φ) (iso2 x) = deriv h0 (x 0) * (Real.exp (x 0))⁻¹ := by
    rw [partialR_def]; change deriv _ (Real.exp (x 0)) = _; rw [hrad_ev.deriv_eq]
    exact ((hh0_d1 (x 0)).hasDerivAt.comp_of_eq (Real.exp (x 0))
      (Real.hasDerivAt_log (Real.exp_ne_zero _)) (Real.log_exp _).symm).deriv
  have hpr2 : partialRR (hopf2Push x₀ φ) (iso2 x) =
      (deriv (deriv h0) (x 0) - deriv h0 (x 0)) / Real.exp (x 0) ^ 2 := by
    rw [partialRR_eq_deriv_deriv]; change deriv (deriv _) (Real.exp (x 0)) = _
    rw [hrad_ev.deriv.deriv_eq]
    have hd_ev : deriv (fun r ↦ h0 (Real.log r)) =ᶠ[𝓝 (Real.exp (x 0))]
        fun r ↦ deriv h0 (Real.log r) * r⁻¹ := by
      filter_upwards [isOpen_Ioi.mem_nhds (Real.exp_pos (x 0))] with r (hr : 0 < r)
      exact ((hh0_d1 (Real.log r)).hasDerivAt.comp r (Real.hasDerivAt_log hr.ne')).deriv
    rw [hd_ev.deriv_eq]
    have hd1 : HasDerivAt (fun r ↦ deriv h0 (Real.log r))
        (deriv (deriv h0) (x 0) * (Real.exp (x 0))⁻¹) (Real.exp (x 0)) :=
      (hh0_d2 (x 0)).hasDerivAt.comp_of_eq (Real.exp (x 0))
        (Real.hasDerivAt_log (Real.exp_ne_zero _)) (Real.log_exp _).symm
    rw [(hd1.fun_mul (hasDerivAt_inv (Real.exp_ne_zero _))).deriv, Real.log_exp]
    field_simp [Real.exp_ne_zero (x 0)]; ring
  have hline0_1 : ∀ u : ℝ,
      lineDeriv ℝ φ !₂[u, x 1] (EuclideanSpace.single 0 1) = deriv h0 u := fun u ↦ by
    rw [lineDeriv, show (fun t : ℝ ↦ φ (!₂[u, x 1] + t • EuclideanSpace.single (0 : Fin 2) 1)) =
        fun t ↦ h0 (u + t) from funext fun t ↦ by congr 1; ext i; fin_cases i <;> simp,
      deriv_comp_const_add h0 u 0, add_zero]
  have hline0_2 : lineDeriv ℝ (fun y ↦ lineDeriv ℝ φ y (EuclideanSpace.single 0 1)) x
      (EuclideanSpace.single 0 1) = deriv (deriv h0) (x 0) := by
    rw [lineDeriv, show (fun t : ℝ ↦ lineDeriv ℝ φ (x + t • EuclideanSpace.single (0 : Fin 2) 1)
          (EuclideanSpace.single 0 1)) = fun t ↦ deriv h0 (x 0 + t) from funext fun t ↦ by
      rw [show x + t • EuclideanSpace.single (0 : Fin 2) 1 = !₂[x 0 + t, x 1] from by
        ext i; fin_cases i <;> simp, hline0_1],
      deriv_comp_const_add (deriv h0) (x 0) 0, add_zero]
  let h1 : ℝ → ℝ := fun θ ↦ φ !₂[x 0, θ]
  have hang_ev : (fun θ : ℝ ↦ hopf2Push x₀ φ ((iso2 x).1, (θ : AddCircle Real.pi)))
      =ᶠ[𝓝 (x 1)] h1 := by
    let g : ℝ → EuclideanSpace ℝ (Fin 2) := fun θ ↦ !₂[x 0, θ]
    have hg_cont : ContinuousAt g (x 1) := by
      rw [show g = fun θ ↦ x 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          θ • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) from by ext θ i; fin_cases i <;> simp [g]]
      exact continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    have hg_at : g (x 1) = x := by ext i; fin_cases i <;> rfl
    filter_upwards [hg_cont.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (hg_at ▸ hx))]
      with θ hθ_ball
    rw [← show iso2 (g θ) = ((iso2 x).1, (θ : AddCircle Real.pi)) from by ext <;> rfl,
      hopf2Push_iso2_of_mem φ hθ_ball]
  have hppsi1 : partialPsi (hopf2Push x₀ φ) (iso2 x) = deriv h1 (x 1) := by
    rw [iso2_def, partialPsi_mk]; exact hang_ev.deriv_eq
  have hppsi2 : partialPsiPsi (hopf2Push x₀ φ) (iso2 x) = deriv (deriv h1) (x 1) := by
    rw [iso2_def, partialPsiPsi_mk]; exact hang_ev.deriv.deriv_eq
  have hline1_1 : ∀ θ : ℝ,
      lineDeriv ℝ φ !₂[x 0, θ] (EuclideanSpace.single 1 1) = deriv h1 θ := fun θ ↦ by
    rw [lineDeriv, show (fun t : ℝ ↦ φ (!₂[x 0, θ] + t • EuclideanSpace.single (1 : Fin 2) 1)) =
        fun t ↦ h1 (θ + t) from funext fun t ↦ by congr 1; ext i; fin_cases i <;> simp,
      deriv_comp_const_add h1 θ 0, add_zero]
  have hline1_2 : lineDeriv ℝ (fun y ↦ lineDeriv ℝ φ y (EuclideanSpace.single 1 1)) x
      (EuclideanSpace.single 1 1) = deriv (deriv h1) (x 1) := by
    rw [lineDeriv, show (fun t : ℝ ↦ lineDeriv ℝ φ (x + t • EuclideanSpace.single (1 : Fin 2) 1)
          (EuclideanSpace.single 1 1)) = fun t ↦ deriv h1 (x 1 + t) from funext fun t ↦ by
      rw [show x + t • EuclideanSpace.single (1 : Fin 2) 1 = !₂[x 0, x 1 + t] from by
        ext i; fin_cases i <;> simp, hline1_1],
      deriv_comp_const_add (deriv h1) (x 1) 0, add_zero]
  have hx_eq : !₂[x 0, x 1] = x := by ext i; fin_cases i <;> rfl
  rw [hopfGenerator_apply, hopfGenR_apply, hopfGenPsi_apply, hpr1, hpr2, hppsi1, hppsi2,
    ellipticOp_apply, Fin.sum_univ_two, Fin.sum_univ_two,
    show lineDeriv ℝ φ x (EuclideanSpace.single 0 1) = deriv h0 (x 0) by
      simpa [hx_eq] using hline0_1 (x 0),
    show lineDeriv ℝ φ x (EuclideanSpace.single 1 1) = deriv h1 (x 1) by
      simpa [hx_eq] using hline1_1 (x 1), hline0_2, hline1_2,
    show hopfIsoB μ a b 0 x = μ - a * Real.exp (2 * x 0) from rfl,
    show hopfIsoB μ a b 1 x =
      2 * Real.exp (2 * x 0) * Real.cos (x 1) * (b * Real.cos (x 1) + a * Real.sin (x 1)) from rfl]
  simp only [iso2_def, hopfRadialDrift_apply, hopfPsiDrift_mk, Pi.zero_apply, zero_mul, add_zero]
  rw [← show (Real.exp (2 * x 0))⁻¹ = Real.exp (-2 * x 0) by rw [← Real.exp_neg, neg_mul],
    ← show Real.exp (x 0) ^ 2 = Real.exp (2 * x 0) by rw [← Real.exp_nat_mul]; norm_num]
  field_simp [Real.exp_ne_zero (x 0)]; ring

private lemma nonneg_of_nonneg_integral_ball_euclid2 {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : Continuous f) {x₀ : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hint : ∀ φ : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∀ x, 0 ≤ φ x) → tsupport φ ⊆ Metric.ball x₀ r → 0 ≤ ∫ x, φ x * f x) :
    ∀ y ∈ Metric.ball x₀ r, 0 ≤ f y := fun y hy ↦ by
  by_contra hlt; push Not at hlt
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp <|
    Filter.inter_mem (Metric.isOpen_ball.mem_nhds hy)
      ((isOpen_Iio.preimage hf).mem_nhds (show f y < f y / 2 by linarith))
  let b : ContDiffBump y := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  have hb_sub : tsupport (b : EuclideanSpace ℝ (Fin 2) → ℝ) ⊆ Metric.ball x₀ r := by
    rw [b.tsupport_eq, show b.rOut = δ / 2 from rfl]
    exact (Metric.closedBall_subset_ball (by linarith)).trans (hδ_sub.trans inter_subset_left)
  have hnonneg : 0 ≤ ∫ x, b x * f x :=
    hint b b.contDiff b.hasCompactSupport (fun _ ↦ b.nonneg) hb_sub
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -(b x * f x)
  have hg_int : Integrable g :=
    ((b.continuous.mul hf).neg).integrable_of_hasCompactSupport b.hasCompactSupport.mul_right.neg
  have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ by
    dsimp only [g]
    by_cases hx : x ∈ Metric.closedBall y (δ / 2)
    · have hfx : f x < f y / 2 := (hδ_sub (Metric.closedBall_subset_ball (by linarith) hx)).2
      nlinarith [b.nonneg (x := x)]
    · rw [image_eq_zero_of_notMem_tsupport (f := (b : _ → ℝ))
        (by rwa [b.tsupport_eq, show b.rOut = δ / 2 from rfl]), zero_mul, neg_zero]
  set s := Metric.ball y (δ / 4)
  have hs_pos : 0 < (volume s).toReal := ENNReal.toReal_pos
    (Metric.isOpen_ball.measure_pos volume ⟨y, Metric.mem_ball_self (by positivity)⟩).ne'
    measure_ball_lt_top.ne
  have hconst_le : ∫ _ in s, (-f y / 2) ≤ ∫ x in s, g x := by
    refine setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
      hg_int.integrableOn Metric.isOpen_ball.measurableSet fun x hx ↦ ?_
    have hfx : f x < f y / 2 := (hδ_sub (Metric.ball_subset_ball (by linarith) hx)).2
    dsimp only [g]; rw [b.one_of_mem_closedBall (Metric.ball_subset_closedBall hx), one_mul]
    linarith
  have h1 : 0 < ∫ _ in s, (-f y / 2) := by
    rw [setIntegral_const, Measure.real, smul_eq_mul]; exact mul_pos hs_pos (by linarith)
  have hpos_int := h1.trans_le (hconst_le.trans (setIntegral_le_integral hg_int (.of_forall hg_nn)))
  have hneg : ∫ x, g x = -∫ x, b x * f x := integral_neg (fun x ↦ b x * f x)
  linarith

private lemma exists_smooth_approx_open_euclid2 {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsOpen U) :
    ∃ g : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ,
      (∀ m, ContDiff ℝ ∞ (g m)) ∧ (∀ m, HasCompactSupport (g m)) ∧
      (∀ m x, 0 ≤ g m x ∧ g m x ≤ 1) ∧ (∀ m x, g m x ≤ g (m + 1) x) ∧
      (∀ m, tsupport (g m) ⊆ U) ∧ (∀ x, ⨆ m, ENNReal.ofReal (g m x) = U.indicator 1 x) := by
  classical
  obtain ⟨c, hc_dense⟩ := TopologicalSpace.exists_dense_seq (EuclideanSpace ℝ (Fin 2))
  let f : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun k ↦
    let p := Nat.unpair k; let r : ℝ := 1 / ((p.2 : ℝ) + 1)
    if Metric.closedBall (c p.1) (2 * r) ⊆ U then
      (⟨r, 2 * r, by positivity, lt_two_mul_self (by positivity)⟩ : ContDiffBump (c p.1))
    else 0
  have hf_sm : ∀ k, ContDiff ℝ ∞ (f k) := fun k ↦ by
    dsimp only [f]; split_ifs; exacts [ContDiffBump.contDiff _, contDiff_const]
  have hf_supp : ∀ k, HasCompactSupport (f k) := fun k ↦ by
    dsimp only [f]; split_ifs; exacts [ContDiffBump.hasCompactSupport _, HasCompactSupport.zero]
  have hf_bd : ∀ k x, 0 ≤ f k x ∧ f k x ≤ 1 := fun k x ↦ by
    dsimp only [f]; split_ifs
    · exact ⟨ContDiffBump.nonneg _, ContDiffBump.le_one _⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hf_sub : ∀ k, tsupport (f k) ⊆ U := fun k ↦ by
    dsimp only [f]; split_ifs with h; exacts [by simpa [ContDiffBump.tsupport_eq] using h, by simp]
  have hf_cov : ∀ x ∈ U, ∃ k, f k x = 1 := fun x hx ↦ by
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hU x hx
    obtain ⟨j, hj⟩ := exists_nat_gt (3 / δ)
    set r : ℝ := 1 / ((j : ℝ) + 1)
    have h3r : 3 * r < δ := by
      have hmul := (div_lt_iff₀ hδ_pos).mp (lt_trans hj (lt_add_one (j : ℝ)))
      dsimp only [r]; rw [mul_one_div, div_lt_iff₀ (by positivity)]; linarith
    obtain ⟨i, hi⟩ := Metric.denseRange_iff.mp hc_dense x r (by positivity)
    refine ⟨Nat.pair i j, ?_⟩; dsimp only [f]; rw [Nat.unpair_pair]
    have hball_sub : Metric.closedBall (c i) (2 * r) ⊆ U := fun z hz ↦ hδ_sub <|
      Metric.mem_ball.mpr <| calc
        dist z x ≤ dist z (c i) + dist (c i) x := dist_triangle z (c i) x
        _ ≤ 2 * r + dist x (c i) := by
            rw [dist_comm (c i) x]; exact add_le_add (Metric.mem_closedBall.mp hz) le_rfl
        _ < δ := by linarith
    have hball_sub' : Metric.closedBall (c i) (2 * (1 / ((j : ℝ) + 1))) ⊆ U := hball_sub
    simp only [hball_sub', ↓reduceIte]
    exact ContDiffBump.one_of_mem_closedBall _ (Metric.mem_closedBall.mpr hi.le)
  let g : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun m x ↦ 1 - ∏ k ∈ Finset.range m, (1 - f k x)
  have hprod_bd : ∀ m x,
      0 ≤ ∏ k ∈ Finset.range m, (1 - f k x) ∧ ∏ k ∈ Finset.range m, (1 - f k x) ≤ 1 :=
    fun m x ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.prod_range_succ]
        exact ⟨mul_nonneg ih.1 (by linarith [(hf_bd m x).2]),
          by nlinarith [ih.1, ih.2, (hf_bd m x).1, (hf_bd m x).2]⟩
  have hg_tsupp : ∀ m, tsupport (g m) ⊆ ⋃ k ∈ Finset.range m, tsupport (f k) := fun m ↦ by
    refine closure_minimal (fun x hx ↦ ?_)
      ((Finset.finite_toSet _).isClosed_biUnion fun k _ ↦ isClosed_tsupport _)
    by_contra hnot; simp only [Set.mem_iUnion, not_exists] at hnot
    exact hx (by
      dsimp only [g]
      rw [Finset.prod_eq_one fun k hk ↦ by
        rw [image_eq_zero_of_notMem_tsupport (hnot k hk), sub_zero], sub_self])
  have hprod_sm : ∀ m, ContDiff ℝ ∞ (fun x ↦ ∏ k ∈ Finset.range m, (1 - f k x)) := fun m ↦ by
    induction m with
    | zero => simpa using contDiff_const
    | succ m ih =>
      rw [show (fun x ↦ ∏ k ∈ Finset.range (m + 1), (1 - f k x)) =
        fun x ↦ (∏ k ∈ Finset.range m, (1 - f k x)) * (1 - f m x) from
        funext fun x ↦ Finset.prod_range_succ _ m]
      exact ih.mul (contDiff_const.sub (hf_sm m))
  refine ⟨g, fun m ↦ contDiff_const.sub (hprod_sm m), fun m ↦
      ((Finset.finite_toSet _).isCompact_biUnion fun k _ ↦ hf_supp k).of_isClosed_subset
        (isClosed_tsupport _) (hg_tsupp m),
    fun m x ↦ ⟨by linarith [(hprod_bd m x).2], by linarith [(hprod_bd m x).1]⟩,
    fun m x ↦ by
      dsimp only [g]; rw [Finset.prod_range_succ]; nlinarith [(hprod_bd m x).1, (hf_bd m x).1],
    fun m ↦ (hg_tsupp m).trans (Set.iUnion₂_subset fun k _ ↦ hf_sub k), fun x ↦ ?_⟩
  by_cases hx : x ∈ U
  · rw [Set.indicator_of_mem hx, Pi.one_apply]; obtain ⟨k₀, hk₀⟩ := hf_cov x hx
    refine le_antisymm
      (iSup_le fun m ↦ ENNReal.ofReal_le_one.mpr (by linarith [(hprod_bd m x).1]))
      (le_iSup_of_le (k₀ + 1) ?_)
    dsimp only [g]
    rw [Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_succ_self k₀)) (by rw [hk₀, sub_self]),
      sub_zero, ENNReal.ofReal_one]
  · rw [Set.indicator_of_notMem hx]
    refine le_antisymm (iSup_le fun m ↦ ?_) zero_le
    rw [image_eq_zero_of_notMem_tsupport
      (fun hm ↦ hx ((hg_tsupp m).trans (Set.iUnion₂_subset fun k _ ↦ hf_sub k) hm)),
      ENNReal.ofReal_zero]

private def ballPullbackMeasure (ν : Measure (Set.Ioi (0 : ℝ) × AddCircle Real.pi))
    (x₀ : EuclideanSpace ℝ (Fin 2)) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  Measure.map (Subtype.val : Metric.ball x₀ (Real.pi / 2) → EuclideanSpace ℝ (Fin 2))
    (Measure.comap (fun y : Metric.ball x₀ (Real.pi / 2) ↦ iso2 y.1) ν)

private lemma isOpenEmbedding_iso2_ball (x₀ : EuclideanSpace ℝ (Fin 2)) :
    IsOpenEmbedding (fun y : Metric.ball x₀ (Real.pi / 2) ↦ iso2 y.1) :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_iso2.comp continuous_subtype_val)
    (fun y₁ y₂ h ↦ Subtype.ext (injOn_iso2_ball x₀ y₁.2 y₂.2 h))
    (isOpenMap_iso2.comp Metric.isOpen_ball.isOpenEmbedding_subtypeVal.isOpenMap)

private lemma map_iso2_ballPullbackMeasure (ν : Measure (Set.Ioi (0 : ℝ) × AddCircle Real.pi))
    (x₀ : EuclideanSpace ℝ (Fin 2)) :
    Measure.map iso2 (ballPullbackMeasure ν x₀) =
      ν.restrict (iso2 '' Metric.ball x₀ (Real.pi / 2)) := by
  let f : Metric.ball x₀ (Real.pi / 2) → Set.Ioi (0 : ℝ) × AddCircle Real.pi := fun y ↦ iso2 y.1
  have hf_emb : MeasurableEmbedding f := (isOpenEmbedding_iso2_ball x₀).measurableEmbedding
  rw [ballPullbackMeasure, Measure.map_map continuous_iso2.measurable measurable_subtype_coe]
  change Measure.map f (Measure.comap f ν) = ν.restrict (iso2 '' Metric.ball x₀ (Real.pi / 2))
  ext T hT
  rw [Measure.map_apply hf_emb.measurable hT,
    Measure.comap_apply f hf_emb.injective (fun _ hs ↦ hf_emb.measurableSet_image.mpr hs) _
      (hf_emb.measurable hT), Set.image_preimage_eq_inter_range, Measure.restrict_apply hT,
    show Set.range f = iso2 '' Metric.ball x₀ (Real.pi / 2) from by
      ext p; exact ⟨fun ⟨y, hy⟩ ↦ ⟨y.1, y.2, hy⟩, fun ⟨y, hy, hp⟩ ↦ ⟨⟨y, hy⟩, hp⟩⟩]

private lemma ballPullbackMeasure_compl_ball_zero
    (ν : Measure (Set.Ioi (0 : ℝ) × AddCircle Real.pi)) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    ballPullbackMeasure ν x₀ (Metric.ball x₀ (Real.pi / 2))ᶜ = 0 := by
  rw [ballPullbackMeasure,
    Measure.map_apply measurable_subtype_coe Metric.isOpen_ball.measurableSet.compl,
    show (Subtype.val ⁻¹' (Metric.ball x₀ (Real.pi / 2))ᶜ :
      Set (Metric.ball x₀ (Real.pi / 2))) = ∅ from by ext z; simp, measure_empty]

private lemma isFiniteMeasure_ballPullbackMeasure
    (ν : Measure (Set.Ioi (0 : ℝ) × AddCircle Real.pi)) [IsFiniteMeasure ν]
    (x₀ : EuclideanSpace ℝ (Fin 2)) : IsFiniteMeasure (ballPullbackMeasure ν x₀) := by
  constructor
  have huniv : ballPullbackMeasure ν x₀ Set.univ =
      (Measure.map iso2 (ballPullbackMeasure ν x₀)) Set.univ := by
    rw [Measure.map_apply continuous_iso2.measurable MeasurableSet.univ, Set.preimage_univ]
  rw [huniv, map_iso2_ballPullbackMeasure, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter]
  exact measure_lt_top ν _

private lemma integral_ballPullbackMeasure_eq_push
    {ν : Measure (Set.Ioi (0 : ℝ) × AddCircle Real.pi)}
    {x₀ : EuclideanSpace ℝ (Fin 2)} {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg_cont : Continuous g) (hg_sub : tsupport g ⊆ Metric.ball x₀ (Real.pi / 2))
    (hg_supp : HasCompactSupport g) :
    ∫ x, g x ∂(ballPullbackMeasure ν x₀) = ∫ p, hopf2Push x₀ g p ∂ν := by
  have hpush_cont : Continuous (hopf2Push x₀ g) := by
    have hopen : IsOpen (iso2 '' Metric.ball x₀ (Real.pi / 2)) :=
      isOpenMap_iso2 _ Metric.isOpen_ball
    have hclosed : IsClosed (iso2 '' tsupport g) := (hg_supp.image continuous_iso2).isClosed
    rw [continuous_iff_continuousAt]; intro p
    by_cases hp : p ∈ iso2 '' Metric.ball x₀ (Real.pi / 2)
    · obtain ⟨y, hy_ball, rfl⟩ := hp
      rw [ContinuousAt, Filter.tendsto_def]
      intro V hV
      have hV' : g ⁻¹' V ∈ 𝓝 y := hg_cont.continuousAt.preimage_mem_nhds
        (by rwa [hopf2Push_iso2_of_mem g hy_ball] at hV)
      obtain ⟨W, hW_sub, hW_open, hyW⟩ := mem_nhds_iff.mp hV'
      have hU_open : IsOpen (iso2 '' (W ∩ Metric.ball x₀ (Real.pi / 2))) :=
        isOpenMap_iso2 _ (hW_open.inter Metric.isOpen_ball)
      refine Filter.mem_of_superset (hU_open.mem_nhds ⟨y, ⟨hyW, hy_ball⟩, rfl⟩) ?_
      rintro q ⟨z, ⟨hzW, hz_ball⟩, rfl⟩
      rw [Set.mem_preimage, hopf2Push_iso2_of_mem g hz_ball]
      exact hW_sub hzW
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [hclosed.isOpen_compl.mem_nhds fun h ↦ hp (Set.image_mono hg_sub h)] with q hq
      exact (hopf2Push_eq_zero_of_notMem hq).symm
  have h1 : ∫ x, g x ∂(ballPullbackMeasure ν x₀) =
      ∫ x, hopf2Push x₀ g (iso2 x) ∂(ballPullbackMeasure ν x₀) :=
    integral_congr_ae ((ae_iff.mpr (ballPullbackMeasure_compl_ball_zero ν x₀)).mono fun x hx ↦
      (hopf2Push_iso2_of_mem g hx).symm)
  rw [h1, ← integral_map continuous_iso2.measurable.aemeasurable hpush_cont.aestronglyMeasurable,
    map_iso2_ballPullbackMeasure ν x₀]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hp ↦
    hopf2Push_eq_zero_of_notMem fun hm ↦ hp (Set.image_mono hg_sub hm)

private lemma contDiff_coordD_continuous {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiff ℝ 2 f) (i : Fin 2) :
    Continuous (fun x ↦ lineDeriv ℝ f x (EuclideanSpace.single i 1)) ∧
    Continuous (fun x ↦ lineDeriv ℝ (fun z ↦ lineDeriv ℝ f z (EuclideanSpace.single i 1)) x
      (EuclideanSpace.single i 1)) := by
  have hcd1 : ContDiff ℝ 1 (fun x ↦ lineDeriv ℝ f x (EuclideanSpace.single i 1)) := by
    rw [show (fun x ↦ lineDeriv ℝ f x (EuclideanSpace.single i 1)) =
      fun x ↦ fderiv ℝ f x (EuclideanSpace.single i 1) from
      funext fun x ↦ (hf.differentiable two_ne_zero x).lineDeriv_eq_fderiv]
    exact (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  refine ⟨hcd1.continuous, ?_⟩
  rw [show (fun x ↦ lineDeriv ℝ (fun z ↦ lineDeriv ℝ f z (EuclideanSpace.single i 1)) x
      (EuclideanSpace.single i 1)) =
    fun x ↦ fderiv ℝ (fun z ↦ lineDeriv ℝ f z (EuclideanSpace.single i 1)) x
      (EuclideanSpace.single i 1) from
    funext fun x ↦ (hcd1.differentiable one_ne_zero x).lineDeriv_eq_fderiv]
  exact (hcd1.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-! ### Part 3: Global smooth strictly positive density and open-positivity -/

/-- **Global smooth strictly positive `π`-periodic density representation**: for any `σ ≠ 0` and
any invariant probability measure `ν` of `hopfGenerator μ a b σ` on
`Set.Ioi (0 : ℝ) × AddCircle Real.pi`, there exists a globally `C^∞`, everywhere strictly positive,
`π`-periodic density `ρ : EuclideanSpace ℝ (Fin 2) → ℝ` such that `ν` is the pushforward along
`iso2` of `ρ` times Lebesgue measure on the fundamental strip `ℝ × [0, π)`. -/
theorem exists_smooth_pos_density_of_isHopfInvariantProbMeasure {μ a b σ : ℝ} (hσ : σ ≠ 0)
    {ν : Measure (Set.Ioi (0 : ℝ) × AddCircle Real.pi)}
    (hν : IsHopfInvariantProbMeasure μ a b σ ν) :
    ∃ ρ : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContDiff ℝ ∞ ρ ∧ (∀ x, 0 < ρ x) ∧
      (∀ x, ρ (x + EuclideanSpace.single (1 : Fin 2) Real.pi) = ρ x) ∧
      ν = Measure.map iso2
        ((volume.restrict {x : EuclideanSpace ℝ (Fin 2) | x 1 ∈ Set.Ico 0 Real.pi}).withDensity
          (fun x ↦ ENNReal.ofReal (ρ x))) := by
  have _ : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  have _ : IsHormanderDiffusion (hopfIsoV0 μ a b σ) (hopfIsoV σ) :=
    isHormanderDiffusion_hopfIso μ a b hσ
  have hball_inv : ∀ x₀ : EuclideanSpace ℝ (Fin 2),
      ∀ φ : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ Metric.ball x₀ (Real.pi / 4) →
        ∫ x, stratonovichDiffusionOp (hopfIsoV0 μ a b σ) (hopfIsoV σ) φ x
          ∂(ballPullbackMeasure ν x₀) = 0 := by
    intro x₀ φ hφ_sm hφ_supp hφ_sub
    have hsub2 : tsupport φ ⊆ Metric.ball x₀ (Real.pi / 2) :=
      hφ_sub.trans (Metric.ball_subset_ball (by linarith [Real.pi_pos]))
    have hpush_sm : IsHopfSmooth ∞ (hopf2Push x₀ φ) :=
      isHopfSmooth_hopf2Push hφ_sm hφ_supp hsub2
    have hpush_supp : HasCompactSupport (hopf2Push x₀ φ) := hasCompactSupport_hopf2Push hφ_supp
    have hL_cont : Continuous (hopfGenerator μ a b σ (hopf2Push x₀ φ)) :=
      (hpush_sm.of_le (by simp)).continuous_hopfGenerator μ a b σ
    have hcongr : ∫ x, stratonovichDiffusionOp (hopfIsoV0 μ a b σ) (hopfIsoV σ) φ x
          ∂(ballPullbackMeasure ν x₀) =
        ∫ x, hopfGenerator μ a b σ (hopf2Push x₀ φ) (iso2 x)
          ∂(ballPullbackMeasure ν x₀) :=
      integral_congr_ae ((ae_iff.mpr (ballPullbackMeasure_compl_ball_zero ν x₀)).mono fun x hx ↦ by
        dsimp only; rw [← ellipticOp_hopfIso_eq hφ_sm x, hopfGenerator_hopf2Push_iso2 hφ_sm hx])
    rw [hcongr, ← integral_map continuous_iso2.measurable.aemeasurable hL_cont.aestronglyMeasurable,
      map_iso2_ballPullbackMeasure ν x₀]
    have hzero_out : ∀ p ∈ (iso2 '' Metric.ball x₀ (Real.pi / 2))ᶜ,
        hopfGenerator μ a b σ (hopf2Push x₀ φ) p = 0 := fun p hp ↦ by
      have htsupp_push : tsupport (hopf2Push x₀ φ) ⊆ iso2 '' tsupport φ :=
        closure_minimal (fun q hq ↦ by
          by_contra hnot; exact hq (hopf2Push_eq_zero_of_notMem hnot))
          (hφ_supp.image continuous_iso2).isClosed
      have hnot : p ∉ tsupport (hopf2Push x₀ φ) :=
        fun hm ↦ hp (Set.image_mono hsub2 (htsupp_push hm))
      have h0 : ∀ w ∈ (tsupport (hopf2Push x₀ φ))ᶜ, hopf2Push x₀ φ w = 0 :=
        fun _ hw ↦ image_eq_zero_of_notMem_tsupport hw
      have hevR : (fun r : ℝ ↦ if hr : 0 < r then hopf2Push x₀ φ (⟨r, hr⟩, p.2) else 0)
          =ᶠ[𝓝 p.1.1] fun _ ↦ 0 := by
        have hmem : {r : Set.Ioi (0 : ℝ) | (r, p.2) ∈ (tsupport (hopf2Push x₀ φ))ᶜ} ∈ 𝓝 p.1 :=
          ((isClosed_tsupport _).isOpen_compl.preimage
            (continuous_id.prodMk continuous_const)).mem_nhds hnot
        rw [nhds_subtype_eq_comap] at hmem; obtain ⟨V, hV_nhds, hV_sub⟩ := hmem
        filter_upwards [Filter.inter_mem (isOpen_Ioi.mem_nhds p.1.2) hV_nhds] with r ⟨hr0, hrV⟩
        have hr' : 0 < r := hr0
        rw [dite_eq_left_of_eq_true (eq_true hr')]; exact h0 _ (hV_sub hrV)
      have hevP : (fun t : ℝ ↦ hopf2Push x₀ φ (p.1, p.2 + (t : AddCircle Real.pi)))
          =ᶠ[𝓝 0] fun _ ↦ 0 := by
        have hcont : Continuous (fun t : ℝ ↦ (p.1, p.2 + (t : AddCircle Real.pi))) :=
          continuous_const.prodMk (continuous_const.add QuotientAddGroup.continuous_mk)
        filter_upwards [((isClosed_tsupport _).isOpen_compl.preimage hcont).mem_nhds
          (by simpa using hnot)] with t ht; exact h0 _ ht
      have hpPP : partialPsiPsi (hopf2Push x₀ φ) p = 0 := by
        obtain ⟨r, ψ⟩ := p
        induction ψ using Quotient.inductionOn' with
        | h θ =>
          rw [partialPsiPsi_mk]
          have hevP' : (fun φ₀ : ℝ ↦ hopf2Push x₀ φ (r, (φ₀ : AddCircle Real.pi)))
              =ᶠ[𝓝 θ] fun _ ↦ 0 := by
            have hcont : Continuous (fun φ₀ : ℝ ↦ (r, (φ₀ : AddCircle Real.pi))) :=
              continuous_const.prodMk QuotientAddGroup.continuous_mk
            filter_upwards [((isClosed_tsupport _).isOpen_compl.preimage hcont).mem_nhds hnot]
              with φ₀ hφ₀; exact h0 _ hφ₀
          rw [hevP'.deriv.deriv_eq]; simp
      rw [hopfGenerator_apply, hopfGenR_apply, hopfGenPsi_apply,
        show partialR (hopf2Push x₀ φ) p = 0 by rw [partialR_def, hevR.deriv_eq, deriv_const],
        show partialRR (hopf2Push x₀ φ) p = 0 by
          rw [partialRR_eq_deriv_deriv, hevR.deriv.deriv_eq]; simp,
        show partialPsi (hopf2Push x₀ φ) p = 0 by rw [partialPsi_def, hevP.deriv_eq, deriv_const],
        hpPP]; ring
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero_out]
    exact hν.integral_hopfGenerator_eq_zero (hpush_sm.of_le (by simp)) hpush_supp
  -- Local smooth densities on balls
  choose r hr_pos hr_le ρ_loc hρ_sm hρ_loc_nn hρ_int using fun x₀ : EuclideanSpace ℝ (Fin 2) ↦ by
    have hfin_ball : IsFiniteMeasure (ballPullbackMeasure ν x₀) :=
      isFiniteMeasure_ballPullbackMeasure ν x₀
    exact exists_local_smooth_density_of_ball_invariant _ _ x₀
      (by positivity : (0 : ℝ) < Real.pi / 4) (hball_inv x₀)
  -- Overlap agreement of local densities
  have hoverlap : ∀ x₁ x₂ y : EuclideanSpace ℝ (Fin 2),
      y ∈ Metric.ball x₁ (r x₁) → y ∈ Metric.ball x₂ (r x₂) → ρ_loc x₁ y = ρ_loc x₂ y := by
    intro x₁ x₂ y hy₁ hy₂
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp
      (Metric.isOpen_ball.inter Metric.isOpen_ball) y ⟨hy₁, hy₂⟩
    have hdiff_nn : ∀ a₀ b₀ : EuclideanSpace ℝ (Fin 2),
        Metric.ball y δ ⊆ Metric.ball a₀ (r a₀) → Metric.ball y δ ⊆ Metric.ball b₀ (r b₀) →
        0 ≤ ρ_loc a₀ y - ρ_loc b₀ y := fun a₀ b₀ ha₀ hb₀ ↦ by
      refine nonneg_of_nonneg_integral_ball_euclid2
        ((hρ_sm a₀).continuous.sub (hρ_sm b₀).continuous)
        (fun φ hφ_sm hφ_supp _ hφ_sub ↦ ?_) y (Metric.mem_ball_self hδ_pos)
      have ha_sub : tsupport φ ⊆ Metric.ball a₀ (Real.pi / 2) :=
        (hφ_sub.trans ha₀).trans (Metric.ball_subset_ball (by linarith [hr_le a₀, Real.pi_pos]))
      have hb_sub : tsupport φ ⊆ Metric.ball b₀ (Real.pi / 2) :=
        (hφ_sub.trans hb₀).trans (Metric.ball_subset_ball (by linarith [hr_le b₀, Real.pi_pos]))
      have hpush_eq : hopf2Push a₀ φ = hopf2Push b₀ φ := by
        ext p; by_cases hp : p ∈ iso2 '' tsupport φ
        · obtain ⟨z, hz, rfl⟩ := hp
          rw [hopf2Push_iso2_of_mem φ (ha_sub hz), hopf2Push_iso2_of_mem φ (hb_sub hz)]
        · rw [hopf2Push_eq_zero_of_notMem hp, hopf2Push_eq_zero_of_notMem hp]
      have hint_a : Integrable (fun x ↦ φ x * ρ_loc a₀ x) :=
        (hφ_sm.continuous.mul (hρ_sm a₀).continuous).integrable_of_hasCompactSupport
          hφ_supp.mul_right
      have hint_b : Integrable (fun x ↦ φ x * ρ_loc b₀ x) :=
        (hφ_sm.continuous.mul (hρ_sm b₀).continuous).integrable_of_hasCompactSupport
          hφ_supp.mul_right
      rw [show (fun x ↦ φ x * (ρ_loc a₀ - ρ_loc b₀) x) =
            fun x ↦ φ x * ρ_loc a₀ x - φ x * ρ_loc b₀ x from funext fun x ↦ by simp; ring,
        integral_sub hint_a hint_b,
        ← hρ_int a₀ φ hφ_sm hφ_supp (hφ_sub.trans ha₀),
        ← hρ_int b₀ φ hφ_sm hφ_supp (hφ_sub.trans hb₀),
        integral_ballPullbackMeasure_eq_push hφ_sm.continuous ha_sub hφ_supp,
        integral_ballPullbackMeasure_eq_push hφ_sm.continuous hb_sub hφ_supp, hpush_eq, sub_self]
    linarith [hdiff_nn x₁ x₂ (hδ_sub.trans inter_subset_left) (hδ_sub.trans inter_subset_right),
      hdiff_nn x₂ x₁ (hδ_sub.trans inter_subset_right) (hδ_sub.trans inter_subset_left)]
  let ρ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ρ_loc x x
  have hρ_eq_loc : ∀ x₀ y, y ∈ Metric.ball x₀ (r x₀) → ρ y = ρ_loc x₀ y := fun x₀ y hy ↦
    hoverlap y x₀ y (Metric.mem_ball_self (hr_pos y)) hy
  have hρ_sm_glob : ContDiff ℝ ∞ ρ := contDiff_iff_contDiffAt.mpr fun x₀ ↦
    (hρ_sm x₀).contDiffAt.congr_of_eventuallyEq <| by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (hr_pos x₀))] with y hy
      exact hρ_eq_loc x₀ y hy
  have hρ_nn : ∀ x, 0 ≤ ρ x := fun x ↦ hρ_loc_nn x x (Metric.mem_ball_self (hr_pos x))
  have hρ_ball_int : ∀ x₀ (φ : EuclideanSpace ℝ (Fin 2) → ℝ), ContDiff ℝ ∞ φ →
      HasCompactSupport φ → tsupport φ ⊆ Metric.ball x₀ (r x₀) →
      ∫ x, φ x ∂(ballPullbackMeasure ν x₀) = ∫ x, φ x * ρ x := fun x₀ φ hφ_sm hφ_supp hφ_sub ↦ by
    rw [hρ_int x₀ φ hφ_sm hφ_supp hφ_sub]
    refine integral_congr_ae (.of_forall fun z ↦ ?_); dsimp only
    by_cases hz : z ∈ tsupport φ
    · rw [hρ_eq_loc x₀ z (hφ_sub hz)]
    · rw [image_eq_zero_of_notMem_tsupport hz, zero_mul, zero_mul]
  -- π-periodicity of ρ
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) Real.pi
  have hρ_per : ∀ x, ρ (x + e1) = ρ x := fun x₀ ↦ by
    let r₀ : ℝ := min (r x₀) (r (x₀ + e1))
    have hdiff : ∀ s : ℝ, s = 1 ∨ s = -1 → 0 ≤ s * (ρ (x₀ + e1) - ρ x₀) := fun s _ ↦ by
      refine nonneg_of_nonneg_integral_ball_euclid2 (f := fun z ↦ s * (ρ (z + e1) - ρ z))
        (continuous_const.mul ((hρ_sm_glob.continuous.comp
          (continuous_id.add continuous_const)).sub hρ_sm_glob.continuous))
        (fun φ hφ_sm hφ_supp _ hφ_sub ↦ ?_) x₀
        (Metric.mem_ball_self (lt_min (hr_pos x₀) (hr_pos (x₀ + e1))))
      have hφ_sub0 : tsupport φ ⊆ Metric.ball x₀ (r x₀) :=
        hφ_sub.trans (Metric.ball_subset_ball (min_le_left _ _))
      let φ_sh : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ φ (z - e1)
      have hφ_sh_sm : ContDiff ℝ ∞ φ_sh := hφ_sm.comp (contDiff_id.sub contDiff_const)
      have hφ_sh_supp : HasCompactSupport φ_sh :=
        hφ_supp.comp_homeomorph (Homeomorph.subRight e1)
      have hφ_sh_tsupp : tsupport φ_sh = (Homeomorph.subRight e1) ⁻¹' tsupport φ :=
        tsupport_comp_eq_preimage φ (Homeomorph.subRight e1)
      have hφ_sh_sub : tsupport φ_sh ⊆ Metric.ball (x₀ + e1) (r (x₀ + e1)) := by
        rw [hφ_sh_tsupp]
        intro z hz; have hball := hφ_sub hz; rw [Metric.mem_ball, dist_eq_norm] at hball ⊢
        calc ‖z - (x₀ + e1)‖ = ‖(z - e1) - x₀‖ := by congr 1; abel
          _ < r₀ := hball
          _ ≤ r (x₀ + e1) := min_le_right _ _
      have hsub0_2 : tsupport φ ⊆ Metric.ball x₀ (Real.pi / 2) :=
        hφ_sub0.trans (Metric.ball_subset_ball (by linarith [hr_le x₀, Real.pi_pos]))
      have hsub1_2 : tsupport φ_sh ⊆ Metric.ball (x₀ + e1) (Real.pi / 2) :=
        hφ_sh_sub.trans (Metric.ball_subset_ball (by linarith [hr_le (x₀ + e1), Real.pi_pos]))
      have hpush_eq : hopf2Push (x₀ + e1) φ_sh = hopf2Push x₀ φ := by
        ext p; by_cases hp : p ∈ iso2 '' tsupport φ
        · obtain ⟨z, hz, rfl⟩ := hp
          have hz1 : z + e1 ∈ Metric.ball (x₀ + e1) (Real.pi / 2) := by
            have hball := hsub0_2 hz; rw [Metric.mem_ball, dist_eq_norm] at hball ⊢
            simpa [show z + e1 - (x₀ + e1) = z - x₀ by abel] using hball
          rw [← iso2_add_single_one_pi z, hopf2Push_iso2_of_mem φ_sh hz1,
            iso2_add_single_one_pi z, hopf2Push_iso2_of_mem φ (hsub0_2 hz)]; simp [φ_sh]
        · have hp' : p ∉ iso2 '' tsupport φ_sh := by
            rintro ⟨z, hz, rfl⟩
            rw [hφ_sh_tsupp] at hz
            refine hp ⟨z - e1, hz, ?_⟩
            have hper_iso := iso2_add_single_one_pi (z - e1)
            change iso2 (z - e1 + e1) = iso2 (z - e1) at hper_iso
            rw [sub_add_cancel] at hper_iso; exact hper_iso.symm
          rw [hopf2Push_eq_zero_of_notMem hp', hopf2Push_eq_zero_of_notMem hp]
      have heq_int : ∫ z, φ z * ρ (z + e1) = ∫ z, φ z * ρ z := by
        have htr : ∫ z, φ z * ρ (z + e1) = ∫ z, φ_sh z * ρ z := by
          have := integral_sub_right_eq_self (μ := (volume : Measure (EuclideanSpace ℝ (Fin 2))))
            (fun z ↦ φ z * ρ (z + e1)) e1
          simpa [φ_sh, sub_add_cancel] using this.symm
        rw [htr, ← hρ_ball_int (x₀ + e1) φ_sh hφ_sh_sm hφ_sh_supp hφ_sh_sub,
          ← hρ_ball_int x₀ φ hφ_sm hφ_supp hφ_sub0,
          integral_ballPullbackMeasure_eq_push hφ_sh_sm.continuous hsub1_2 hφ_sh_supp,
          integral_ballPullbackMeasure_eq_push hφ_sm.continuous hsub0_2 hφ_supp, hpush_eq]
      have hint1 : Integrable (fun z ↦ φ z * ρ (z + e1)) :=
        (hφ_sm.continuous.mul (hρ_sm_glob.continuous.comp
          (continuous_id.add continuous_const))).integrable_of_hasCompactSupport hφ_supp.mul_right
      have hint2 : Integrable (fun z ↦ φ z * ρ z) :=
        (hφ_sm.continuous.mul hρ_sm_glob.continuous).integrable_of_hasCompactSupport
          hφ_supp.mul_right
      rw [show (fun z ↦ φ z * (s * (ρ (z + e1) - ρ z))) =
            fun z ↦ s * (φ z * ρ (z + e1) - φ z * ρ z) from funext fun _ ↦ by ring,
        integral_const_mul, integral_sub hint1 hint2, heq_int, sub_self, mul_zero]
    linarith [hdiff 1 (Or.inl rfl), hdiff (-1) (Or.inr rfl)]
  -- Measure equality on every local ball Metric.ball x₀ (r x₀)
  have hball_meas : ∀ x₀ : EuclideanSpace ℝ (Fin 2),
      (ballPullbackMeasure ν x₀).restrict (Metric.ball x₀ (r x₀)) =
        (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x))).restrict (Metric.ball x₀ (r x₀)) :=
    fun x₀ ↦ by
      have _ : IsFiniteMeasure (ballPullbackMeasure ν x₀) :=
        isFiniteMeasure_ballPullbackMeasure ν x₀
      have hopen_eq : ∀ U : Set (EuclideanSpace ℝ (Fin 2)), IsOpen U →
          (ballPullbackMeasure ν x₀).restrict (Metric.ball x₀ (r x₀)) U =
            (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x))).restrict
              (Metric.ball x₀ (r x₀)) U := fun U hU ↦ by
        let W := U ∩ Metric.ball x₀ (r x₀)
        rw [Measure.restrict_apply hU.measurableSet, Measure.restrict_apply hU.measurableSet]
        obtain ⟨g, hg_sm, hg_supp, hg_bd, hg_mono, hg_sub, hg_sup⟩ :=
          exists_smooth_approx_open_euclid2 (hU.inter Metric.isOpen_ball)
        have hstep : ∀ m : ℕ,
            ∫⁻ x, ENNReal.ofReal (g m x) ∂(ballPullbackMeasure ν x₀) =
              ∫⁻ x, ENNReal.ofReal (g m x) * ENNReal.ofReal (ρ x) ∂volume := fun m ↦ by
          have hint_v : Integrable (fun x ↦ g m x * ρ x) volume :=
            ((hg_sm m).continuous.mul hρ_sm_glob.continuous).integrable_of_hasCompactSupport
              (hg_supp m).mul_right
          rw [← ofReal_integral_eq_lintegral_ofReal
              ((hg_sm m).continuous.integrable_of_hasCompactSupport (hg_supp m))
              (.of_forall fun x ↦ (hg_bd m x).1),
            hρ_ball_int x₀ (g m) (hg_sm m) (hg_supp m) ((hg_sub m).trans inter_subset_right),
            ofReal_integral_eq_lintegral_ofReal hint_v
              (.of_forall fun x ↦ mul_nonneg (hg_bd m x).1 (hρ_nn x))]
          exact lintegral_congr fun x ↦ ENNReal.ofReal_mul (hg_bd m x).1
        have hlhs : ballPullbackMeasure ν x₀ W =
            ⨆ m, ∫⁻ x, ENNReal.ofReal (g m x) ∂(ballPullbackMeasure ν x₀) := by
          rw [← lintegral_iSup (fun m ↦ (hg_sm m).continuous.measurable.ennreal_ofReal)
            (monotone_nat_of_le_succ fun m x ↦ ENNReal.ofReal_le_ofReal (hg_mono m x))]
          simp_rw [hg_sup]; rw [lintegral_indicator_one (hU.inter Metric.isOpen_ball).measurableSet]
        have hrhs : (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x))) W =
            ⨆ m, ∫⁻ x, ENNReal.ofReal (g m x) * ENNReal.ofReal (ρ x) ∂volume := by
          rw [← lintegral_iSup
            (f := fun m x ↦ ENNReal.ofReal (g m x) * ENNReal.ofReal (ρ x))
            (fun m ↦ Measurable.mul (hg_sm m).continuous.measurable.ennreal_ofReal
              hρ_sm_glob.continuous.measurable.ennreal_ofReal)
            (monotone_nat_of_le_succ fun m x ↦
              mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hg_mono m x)) zero_le),
            withDensity_apply _ (hU.inter Metric.isOpen_ball).measurableSet,
            ← lintegral_indicator (hU.inter Metric.isOpen_ball).measurableSet]
          refine lintegral_congr fun x ↦ ?_
          rw [← ENNReal.iSup_mul, hg_sup]
          by_cases hx : x ∈ W
          · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Pi.one_apply, one_mul]
          · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, zero_mul]
        rw [hlhs, hrhs]; exact iSup_congr hstep
      exact ext_of_generate_finite {U | IsOpen U} BorelSpace.measurable_eq isPiSystem_isOpen
        hopen_eq (hopen_eq Set.univ isOpen_univ)
  -- Strip representation ν = ν'
  let S₀ : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 1 ∈ Set.Ico 0 Real.pi}
  have hS₀_meas : MeasurableSet S₀ :=
    measurableSet_Ico.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable
  let ν' : Measure (Set.Ioi (0 : ℝ) × AddCircle Real.pi) :=
    Measure.map iso2 ((volume.restrict S₀).withDensity (fun x ↦ ENNReal.ofReal (ρ x)))
  have hν_eq_local : ∀ x₀ : EuclideanSpace ℝ (Fin 2),
      ∀ A : Set (Set.Ioi (0 : ℝ) × AddCircle Real.pi), MeasurableSet A →
        A ⊆ iso2 '' Metric.ball x₀ (r x₀) → ν A = ν' A := fun x₀ A hA hA_sub ↦ by
    have hA_sub2 : A ⊆ iso2 '' Metric.ball x₀ (Real.pi / 2) :=
      hA_sub.trans (Set.image_mono (Metric.ball_subset_ball (by linarith [hr_le x₀, Real.pi_pos])))
    let E : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball x₀ (r x₀) ∩ iso2 ⁻¹' A
    have hE_meas : MeasurableSet E :=
      Metric.isOpen_ball.measurableSet.inter (continuous_iso2.measurable hA)
    have hνA : ν A = ∫⁻ x in E, ENNReal.ofReal (ρ x) ∂volume := by
      have h1 : ν A = (Measure.map iso2 (ballPullbackMeasure ν x₀)) A := by
        rw [map_iso2_ballPullbackMeasure ν x₀, Measure.restrict_apply hA,
          Set.inter_eq_left.mpr hA_sub2]
      rw [h1, Measure.map_apply continuous_iso2.measurable hA]
      have hdiff_sub : iso2 ⁻¹' A \ Metric.ball x₀ (r x₀) ⊆ (Metric.ball x₀ (Real.pi / 2))ᶜ := by
        intro y ⟨hyA, hy_not⟩ hy2
        obtain ⟨z, hz, hzy⟩ := hA_sub hyA
        exact hy_not (injOn_iso2_ball x₀
          (Metric.ball_subset_ball (by linarith [hr_le x₀, Real.pi_pos]) hz) hy2 hzy ▸ hz)
      have hdiff_zero : ballPullbackMeasure ν x₀ (iso2 ⁻¹' A \ Metric.ball x₀ (r x₀)) = 0 :=
        measure_mono_null hdiff_sub (ballPullbackMeasure_compl_ball_zero ν x₀)
      have hpre : ballPullbackMeasure ν x₀ (iso2 ⁻¹' A) =
          (ballPullbackMeasure ν x₀).restrict (Metric.ball x₀ (r x₀)) (iso2 ⁻¹' A) := by
        rw [Measure.restrict_apply (continuous_iso2.measurable hA), Set.inter_comm]
        calc ballPullbackMeasure ν x₀ (iso2 ⁻¹' A)
            = ballPullbackMeasure ν x₀ ((Metric.ball x₀ (r x₀) ∩ iso2 ⁻¹' A) ∪
                (iso2 ⁻¹' A \ Metric.ball x₀ (r x₀))) := by
              congr 1; ext y; by_cases h : y ∈ Metric.ball x₀ (r x₀) <;> simp [h]
          _ = ballPullbackMeasure ν x₀ (Metric.ball x₀ (r x₀) ∩ iso2 ⁻¹' A) +
                ballPullbackMeasure ν x₀ (iso2 ⁻¹' A \ Metric.ball x₀ (r x₀)) :=
              measure_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.1)
                ((continuous_iso2.measurable hA).diff Metric.isOpen_ball.measurableSet)
          _ = ballPullbackMeasure ν x₀ (Metric.ball x₀ (r x₀) ∩ iso2 ⁻¹' A) := by
              rw [hdiff_zero, add_zero]
      rw [hpre, hball_meas x₀, Measure.restrict_apply (continuous_iso2.measurable hA),
        Set.inter_comm, withDensity_apply _ hE_meas]
    let T : ℤ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun k x ↦ x + (k : ℝ) • e1
    let F : ℤ → Set (EuclideanSpace ℝ (Fin 2)) := fun k ↦ S₀ ∩ T k ⁻¹' E
    let Sk : ℤ → Set (EuclideanSpace ℝ (Fin 2)) :=
      fun k ↦ {x | x 1 ∈ Set.Ico ((k : ℝ) * Real.pi) (((k : ℝ) + 1) * Real.pi)}
    have hF_meas : ∀ k : ℤ, MeasurableSet (F k) := fun k ↦
      hS₀_meas.inter ((measurable_id.add_const _) hE_meas)
    have hSk_meas : ∀ k : ℤ, MeasurableSet (Sk k) := fun k ↦
      measurableSet_Ico.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable
    have hF_union : (⋃ k : ℤ, F k) = S₀ ∩ iso2 ⁻¹' A := by
      ext y; simp only [Set.mem_iUnion, F, Set.mem_inter_iff, Set.mem_preimage]
      refine ⟨fun ⟨k, hyS, hyE⟩ ↦ ⟨hyS, by simpa [T, e1, iso2_add_zsmul_pi] using hyE.2⟩,
        fun ⟨hyS, hyA⟩ ↦ ?_⟩
      obtain ⟨x, hx_ball, hx_eq⟩ := hA_sub hyA
      have hx0 : x 0 = y 0 := Real.exp_injective (congrArg (fun p ↦ p.1.1) hx_eq)
      have hx1_mod : (x 1 : AddCircle Real.pi) = (y 1 : AddCircle Real.pi) :=
        congrArg Prod.snd hx_eq
      rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hx1_mod
      obtain ⟨k, hk⟩ := hx1_mod
      have hTx : T (-k) y = x := by
        ext i; fin_cases i
        · simp [T, e1, hx0]
        · have hk' : (k : ℝ) * Real.pi = -x 1 + y 1 := by simpa [zsmul_eq_mul] using hk
          simp [T, e1]; linarith
      refine ⟨-k, hyS, ?_⟩; rw [hTx]
      exact ⟨hx_ball, by change iso2 x ∈ A; rw [hx_eq]; exact hyA⟩
    have hT1 : ∀ (k : ℤ) (y : EuclideanSpace ℝ (Fin 2)), (T k y) 1 = y 1 + (k : ℝ) * Real.pi :=
      fun k y ↦ by simp [T, e1]
    have hF_disj : Pairwise (fun k₁ k₂ ↦ Disjoint (F k₁) (F k₂)) := fun k₁ k₂ hne ↦ by
      dsimp only; rw [Set.disjoint_left]; intro y hy₁ hy₂
      have heq := injOn_iso2_ball x₀
        (Metric.ball_subset_ball (by linarith [hr_le x₀, Real.pi_pos]) hy₁.2.1)
        (Metric.ball_subset_ball (by linarith [hr_le x₀, Real.pi_pos]) hy₂.2.1)
        (by simp [T, e1, iso2_add_zsmul_pi])
      have hcoord : (T k₁ y) 1 = (T k₂ y) 1 := congrArg (fun z ↦ z 1) heq
      rw [hT1 k₁ y, hT1 k₂ y] at hcoord
      exact hne (Int.cast_injective (mul_right_cancel₀ Real.pi_pos.ne' (by linarith)))
    have hSk_union : (⋃ k : ℤ, Sk k ∩ E) = E := by
      ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff]
      refine ⟨fun ⟨_, _, hxE⟩ ↦ hxE, fun hxE ↦ ⟨⌊x 1 / Real.pi⌋,
        ⟨(le_div_iff₀ Real.pi_pos).mp (Int.floor_le (x 1 / Real.pi)),
          (div_lt_iff₀ Real.pi_pos).mp (Int.lt_floor_add_one (x 1 / Real.pi))⟩, hxE⟩⟩
    have hSk_disj : Pairwise (fun k₁ k₂ ↦ Disjoint (Sk k₁ ∩ E) (Sk k₂ ∩ E)) := fun k₁ k₂ hne ↦ by
      dsimp only; rw [Set.disjoint_left]; intro x hx₁ hx₂
      rcases lt_or_gt_of_ne hne with h | h
      · have hle : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr h
        nlinarith [hx₁.1.2, hx₂.1.1, Real.pi_pos]
      · have hle : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr h
        nlinarith [hx₂.1.2, hx₁.1.1, Real.pi_pos]
    have hpiece : ∀ k : ℤ,
        ∫⁻ y in F k, ENNReal.ofReal (ρ y) ∂volume =
          ∫⁻ x in Sk k ∩ E, ENNReal.ofReal (ρ x) ∂volume := fun k ↦ by
      have hmp := MeasureTheory.measurePreserving_add_right
        (volume : Measure (EuclideanSpace ℝ (Fin 2))) ((k : ℝ) • e1)
      have hpre : T k ⁻¹' (Sk k ∩ E) = F k := by
        ext y
        change ((T k y) 1 ∈ Set.Ico ((k : ℝ) * Real.pi) (((k : ℝ) + 1) * Real.pi) ∧
          T k y ∈ E) ↔ (y 1 ∈ Set.Ico 0 Real.pi ∧ T k y ∈ E)
        rw [hT1 k y, Set.mem_Ico, Set.mem_Ico]
        constructor <;> rintro ⟨⟨h1, h2⟩, hyE⟩ <;> exact ⟨⟨by linarith, by linarith⟩, hyE⟩
      have hch := hmp.setLIntegral_comp_preimage_emb
        (Homeomorph.addRight ((k : ℝ) • e1)).measurableEmbedding
        (fun x ↦ ENNReal.ofReal (ρ x)) (Sk k ∩ E)
      rw [hpre] at hch; rw [← hch]
      exact setLIntegral_congr_fun (hF_meas k) fun y _ ↦
        congrArg ENNReal.ofReal (periodic_zsmul hρ_per y k).symm
    rw [hνA]; dsimp only [ν']
    rw [Measure.map_apply continuous_iso2.measurable hA,
      withDensity_apply _ (continuous_iso2.measurable hA),
      Measure.restrict_restrict (continuous_iso2.measurable hA), Set.inter_comm,
      ← hF_union, lintegral_iUnion hF_meas hF_disj]
    simp_rw [hpiece]
    rw [← lintegral_iUnion (fun k ↦ (hSk_meas k).inter hE_meas) hSk_disj, hSk_union]
  have hν_eq : ν = ν' := by
    have hcov : (Set.univ : Set (Set.Ioi (0 : ℝ) × AddCircle Real.pi)) ⊆
        ⋃ x₀ : EuclideanSpace ℝ (Fin 2), iso2 '' Metric.ball x₀ (r x₀) := fun ⟨r₀, ψ⟩ _ ↦ by
      induction ψ using Quotient.inductionOn' with
      | h θ =>
        refine Set.mem_iUnion.mpr ⟨!₂[Real.log r₀.1, θ], !₂[Real.log r₀.1, θ],
          Metric.mem_ball_self (hr_pos _), ?_⟩
        ext
        · simp [iso2_def, Real.exp_log r₀.2]
        · rfl
    obtain ⟨s, hs_cnt, hs_cov⟩ := TopologicalSpace.isOpen_iUnion_countable
      (fun x₀ : EuclideanSpace ℝ (Fin 2) ↦ iso2 '' Metric.ball x₀ (r x₀))
      (fun x₀ ↦ isOpenMap_iso2 _ Metric.isOpen_ball)
    have hs_ne : s.Nonempty := by
      by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hmem : (⟨1, zero_lt_one⟩, (0 : AddCircle Real.pi)) ∈
          ⋃ x₀ ∈ s, iso2 '' Metric.ball x₀ (r x₀) := by rw [hs_cov]; exact hcov trivial
      simp [hempty] at hmem
    obtain ⟨c, hc_surj⟩ := hs_cnt.exists_eq_range hs_ne
    let U : ℕ → Set (Set.Ioi (0 : ℝ) × AddCircle Real.pi) :=
      fun n ↦ iso2 '' Metric.ball (c n) (r (c n))
    have hU_meas : ∀ n, MeasurableSet (U n) := fun n ↦
      (isOpenMap_iso2 _ Metric.isOpen_ball).measurableSet
    have hU_cov : (⋃ n : ℕ, U n) = Set.univ := Set.eq_univ_iff_forall.mpr fun p ↦ by
      have hmem : p ∈ ⋃ x₀ ∈ s, iso2 '' Metric.ball x₀ (r x₀) := by rw [hs_cov]; exact hcov trivial
      rw [hc_surj] at hmem; obtain ⟨_, ⟨n, rfl⟩, hp⟩ := Set.mem_iUnion₂.mp hmem
      exact Set.mem_iUnion.mpr ⟨n, hp⟩
    let D : ℕ → Set (Set.Ioi (0 : ℝ) × AddCircle Real.pi) := disjointed U
    have hD_meas : ∀ n, MeasurableSet (D n) := MeasurableSet.disjointed hU_meas
    have hD_disj : Pairwise (fun i j ↦ Disjoint (D i) (D j)) := disjoint_disjointed U
    ext E hE
    have hED : (⋃ n : ℕ, E ∩ D n) = E := by
      rw [← Set.inter_iUnion, iUnion_disjointed, hU_cov, Set.inter_univ]
    have hED_disj : Pairwise (fun i j ↦ Disjoint (E ∩ D i) (E ∩ D j)) := fun i j hij ↦
      (hD_disj hij).mono inter_subset_right inter_subset_right
    rw [← hED, measure_iUnion hED_disj (fun n ↦ hE.inter (hD_meas n)),
      measure_iUnion hED_disj (fun n ↦ hE.inter (hD_meas n))]
    exact tsum_congr fun n ↦ hν_eq_local (c n) (E ∩ D n) (hE.inter (hD_meas n))
      (inter_subset_right.trans (disjointed_subset U n))
  -- Strict positivity via classical adjoint PDE + Hopf strong minimum principle
  have hρ_pos_ex : ∃ x₁, 0 < ρ x₁ := by
    by_contra hall; push Not at hall
    have hzero : ∀ x, ρ x = 0 := fun x ↦ le_antisymm (hall x) (hρ_nn x)
    have h1 : ν Set.univ = 1 := measure_univ
    rw [hν_eq] at h1; dsimp only [ν'] at h1
    rw [Measure.map_apply continuous_iso2.measurable MeasurableSet.univ, Set.preimage_univ,
      withDensity_apply _ MeasurableSet.univ,
      show (fun x ↦ ENNReal.ofReal (ρ x)) = fun _ ↦ (0 : ℝ≥0∞) from
        funext fun x ↦ by rw [hzero x, ENNReal.ofReal_zero], lintegral_zero] at h1
    exact zero_ne_one h1
  let σ_sq : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ σ ^ 2 * Real.exp (-2 * z 0)
  have hσ_inf : ContDiff ℝ ∞ σ_sq := contDiff_const.mul (Real.contDiff_exp.comp
    (contDiff_const.mul
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff))
  have hσ_cd : ContDiff ℝ 2 σ_sq := hσ_inf.of_le (by simp)
  have hB_cd : ∀ i : Fin 2, ContDiff ℝ 2 (hopfIsoB μ a b i) := fun i ↦ contDiff_hopfIsoB μ a b i
  have hadj_zero : ∀ y : EuclideanSpace ℝ (Fin 2),
      ellipticOp σ_sq
        (fun i x ↦ lineDeriv ℝ σ_sq x (EuclideanSpace.single i 1) - hopfIsoB μ a b i x)
        (fun x ↦ (1 / 2 : ℝ) *
          (∑ i : Fin 2,
            lineDeriv ℝ (fun z ↦ lineDeriv ℝ σ_sq z (EuclideanSpace.single i 1)) x
              (EuclideanSpace.single i 1)) -
          ∑ i : Fin 2, lineDeriv ℝ (hopfIsoB μ a b i) x (EuclideanSpace.single i 1))
        ρ y = 0 := fun y ↦ by
    refine ellipticOp_eq_zero_of_ball_invariant_density hσ_cd hB_cd (hρ_sm_glob.of_le (by simp))
      (x₀ := y) (r := r y) (fun φ hφ_sm hφ_supp hφ_sub ↦ ?_) y (Metric.mem_ball_self (hr_pos y))
    rw [show (fun x ↦ ellipticOp σ_sq (hopfIsoB μ a b) 0 φ x * ρ x) =
      fun x ↦ stratonovichDiffusionOp (hopfIsoV0 μ a b σ) (hopfIsoV σ) φ x * ρ x from
      funext fun x ↦ by rw [ellipticOp_hopfIso_eq hφ_sm x]]
    have hL_sm : ContDiff ℝ ∞ (stratonovichDiffusionOp (hopfIsoV0 μ a b σ) (hopfIsoV σ) φ) := by
      rw [show stratonovichDiffusionOp (hopfIsoV0 μ a b σ) (hopfIsoV σ) φ =
        ellipticOp σ_sq (hopfIsoB μ a b) 0 φ from
          funext fun x ↦ (ellipticOp_hopfIso_eq hφ_sm x).symm,
        ellipticOp_def]
      have hd1 : ∀ i : Fin 2, ContDiff ℝ ∞
          (fun z ↦ lineDeriv ℝ φ z (EuclideanSpace.single i 1)) := fun i ↦ by
        rw [show (fun z ↦ lineDeriv ℝ φ z (EuclideanSpace.single i 1)) =
          fun z ↦ fderiv ℝ φ z (EuclideanSpace.single i 1) from
          funext fun z ↦ (hφ_sm.differentiable (by simp) z).lineDeriv_eq_fderiv]
        exact (hφ_sm.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
      have hd2 : ∀ i : Fin 2, ContDiff ℝ ∞
          (fun z ↦ lineDeriv ℝ (fun w ↦ lineDeriv ℝ φ w (EuclideanSpace.single i 1)) z
            (EuclideanSpace.single i 1)) := fun i ↦ by
        rw [show (fun z ↦ lineDeriv ℝ (fun w ↦ lineDeriv ℝ φ w (EuclideanSpace.single i 1)) z
            (EuclideanSpace.single i 1)) =
          fun z ↦ fderiv ℝ (fun w ↦ lineDeriv ℝ φ w (EuclideanSpace.single i 1)) z
            (EuclideanSpace.single i 1) from
          funext fun z ↦ ((hd1 i).differentiable (by simp) z).lineDeriv_eq_fderiv]
        exact ((hd1 i).fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
      exact (((contDiff_const.mul hσ_inf).mul (ContDiff.sum fun i _ ↦ hd2 i)).add
        (ContDiff.sum fun i _ ↦ (contDiff_hopfIsoB μ a b i).mul (hd1 i))).add
        (contDiff_const.mul hφ_sm)
    have hL_tsupp : tsupport (stratonovichDiffusionOp (hopfIsoV0 μ a b σ) (hopfIsoV σ) φ) ⊆
        tsupport φ := closure_minimal (fun z hz ↦ by
      by_contra hnot
      have hne : stratonovichDiffusionOp (hopfIsoV0 μ a b σ) (hopfIsoV σ) φ z ≠ 0 :=
        Function.mem_support.mp hz
      rw [← ellipticOp_hopfIso_eq hφ_sm z, ellipticOp_apply] at hne
      have hd1 : ∀ i : Fin 2, lineDeriv ℝ φ z (EuclideanSpace.single i 1) = 0 := fun i ↦ by
        rw [(notMem_tsupport_iff_eventuallyEq.mp hnot).lineDeriv_eq]; simp [lineDeriv]
      have hd2 : ∀ i : Fin 2, lineDeriv ℝ (fun w ↦ lineDeriv ℝ φ w (EuclideanSpace.single i 1)) z
          (EuclideanSpace.single i 1) = 0 := fun i ↦ by
        have hev : (fun w ↦ lineDeriv ℝ φ w (EuclideanSpace.single i 1)) =ᶠ[𝓝 z] 0 := by
          filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnot] with w hw
          rw [(notMem_tsupport_iff_eventuallyEq.mp hw).lineDeriv_eq]; simp [lineDeriv]
        rw [hev.lineDeriv_eq]; simp [lineDeriv]
      exact hne (by simp [hd1, hd2])) (isClosed_tsupport _)
    rw [← hρ_ball_int y _ hL_sm (hφ_supp.of_isClosed_subset (isClosed_tsupport _) hL_tsupp)
      (hL_tsupp.trans hφ_sub)]
    exact hball_inv y φ hφ_sm hφ_supp (hφ_sub.trans (Metric.ball_subset_ball (hr_le y)))
  have hρ_pos : ∀ x, 0 < ρ x :=
    pos_of_elliptic_supersolution hσ_cd.continuous
      (fun i ↦ (contDiff_coordD_continuous hσ_cd i).1.sub (hB_cd i).continuous)
      ((continuous_const.mul (by
        rw [show (fun x ↦ ∑ i : Fin 2,
          lineDeriv ℝ (fun z ↦ lineDeriv ℝ σ_sq z (EuclideanSpace.single i 1)) x
            (EuclideanSpace.single i 1)) =
          fun x ↦ lineDeriv ℝ (fun z ↦ lineDeriv ℝ σ_sq z (EuclideanSpace.single 0 1)) x
              (EuclideanSpace.single 0 1) +
            lineDeriv ℝ (fun z ↦ lineDeriv ℝ σ_sq z (EuclideanSpace.single 1 1)) x
              (EuclideanSpace.single 1 1) from funext fun _ ↦ Fin.sum_univ_two _]
        exact (contDiff_coordD_continuous hσ_cd 0).2.add
          (contDiff_coordD_continuous hσ_cd 1).2)).sub
        (by
          rw [show (fun x ↦ ∑ i : Fin 2,
            lineDeriv ℝ (hopfIsoB μ a b i) x (EuclideanSpace.single i 1)) =
            fun x ↦ lineDeriv ℝ (hopfIsoB μ a b 0) x (EuclideanSpace.single 0 1) +
              lineDeriv ℝ (hopfIsoB μ a b 1) x (EuclideanSpace.single 1 1) from
            funext fun _ ↦ Fin.sum_univ_two _]
          exact (contDiff_coordD_continuous (hB_cd 0) 0).1.add
            (contDiff_coordD_continuous (hB_cd 1) 1).1))
      (fun x ↦ mul_pos (sq_pos_of_ne_zero hσ) (Real.exp_pos _))
      (hρ_sm_glob.of_le (by simp)) hρ_nn hρ_pos_ex (fun x ↦ (hadj_zero x).le)
  exact ⟨ρ, hρ_sm_glob, hρ_pos, hρ_per, hν_eq⟩

/-- Every invariant probability measure of `hopfGenerator μ a b σ` (`σ ≠ 0`) assigns
strictly positive measure to every nonempty open subset of `Set.Ioi (0 : ℝ) × AddCircle Real.pi`. -/
theorem isOpenPosMeasure_of_isHopfInvariantProbMeasure {μ a b σ : ℝ} (hσ : σ ≠ 0)
    {ν : Measure (Set.Ioi (0 : ℝ) × AddCircle Real.pi)}
    (hν : IsHopfInvariantProbMeasure μ a b σ ν) : ν.IsOpenPosMeasure := by
  obtain ⟨ρ, hρ_sm, hρ_pos, _, hν_eq⟩ :=
    exists_smooth_pos_density_of_isHopfInvariantProbMeasure hσ hν
  constructor; intro U hU ⟨p, hp⟩
  let S₀ : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 1 ∈ Set.Ico 0 Real.pi}
  let S_open : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 1 ∈ Set.Ioo 0 Real.pi}
  have hS_open : IsOpen S_open :=
    isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous
  have hpre_open : IsOpen (iso2 ⁻¹' U) := hU.preimage continuous_iso2
  have hinter_ne : (iso2 ⁻¹' U ∩ S_open).Nonempty := by
    obtain ⟨r₀, ψ⟩ := p
    induction ψ using Quotient.inductionOn' with
    | h θ =>
      let k : ℤ := ⌊θ / Real.pi⌋; let θ₀ : ℝ := θ - (k : ℝ) * Real.pi
      have hθ₀_ge : 0 ≤ θ₀ := by
        dsimp only [θ₀, k]; linarith [(le_div_iff₀ Real.pi_pos).mp (Int.floor_le (θ / Real.pi))]
      have hθ₀_lt : θ₀ < Real.pi := by
        dsimp only [θ₀, k]
        linarith [(div_lt_iff₀ Real.pi_pos).mp (Int.lt_floor_add_one (θ / Real.pi))]
      let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[Real.log r₀.1, θ₀]
      have hx₀_mem : x₀ ∈ iso2 ⁻¹' U := by
        change iso2 x₀ ∈ U
        have heq : iso2 x₀ = (r₀, (θ : AddCircle Real.pi)) := by
          ext
          · simp [iso2_def, x₀, Real.exp_log r₀.2]
          · change (θ₀ : AddCircle Real.pi) = (θ : AddCircle Real.pi)
            rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
            exact ⟨k, by dsimp only [θ₀]; simp [zsmul_eq_mul]⟩
        rwa [heq]
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hpre_open x₀ hx₀_mem
      let ε : ℝ := min (δ / 2) ((Real.pi - θ₀) / 2)
      have hε_pos : 0 < ε := lt_min (half_pos hδ_pos) (half_pos (sub_pos.mpr hθ₀_lt))
      let x₁ : EuclideanSpace ℝ (Fin 2) := x₀ + EuclideanSpace.single (1 : Fin 2) ε
      have hx₁_1 : x₁ 1 = θ₀ + ε := by simp [x₁, x₀]
      refine ⟨x₁, hδ_sub ?_, ?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, show x₁ - x₀ = EuclideanSpace.single (1 : Fin 2) ε by
          dsimp only [x₁]; abel, PiLp.norm_single, Real.norm_of_nonneg hε_pos.le]
        exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
      · change 0 < x₁ 1; rw [hx₁_1]; linarith
      · change x₁ 1 < Real.pi; rw [hx₁_1]; linarith [min_le_right (δ / 2) ((Real.pi - θ₀) / 2)]
  rw [hν_eq, Measure.map_apply continuous_iso2.measurable hU.measurableSet,
    withDensity_apply _ (continuous_iso2.measurable hU.measurableSet),
    Measure.restrict_restrict (continuous_iso2.measurable hU.measurableSet)]
  have hpos_lint : 0 < ∫⁻ x in iso2 ⁻¹' U ∩ S_open, ENNReal.ofReal (ρ x) ∂volume := by
    rw [lintegral_pos_iff_support hρ_sm.continuous.measurable.ennreal_ofReal,
      show Function.support (fun x ↦ ENNReal.ofReal (ρ x)) = Set.univ from
        Set.eq_univ_of_forall fun x ↦ (ENNReal.ofReal_pos.mpr (hρ_pos x)).ne',
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact (hpre_open.inter hS_open).measure_pos volume hinter_ne
  have hsub_strip : iso2 ⁻¹' U ∩ S_open ⊆ iso2 ⁻¹' U ∩ S₀ :=
    fun _ ⟨h1, h2⟩ ↦ ⟨h1, ⟨h2.1.le, h2.2⟩⟩
  exact (hpos_lint.trans_le (lintegral_mono_set hsub_strip)).ne'

end Papers.arxiv_2312_03962

end
