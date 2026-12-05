module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bohan Wang, Huishuai Zhang, Zhi-Ming Ma,
   Wei Chen, "Convergence of AdaGrad for Non-convex Objectives: Simple Proofs and Relaxed
   Assumptions", arXiv:2305.18471 (v1), https://arxiv.org/abs/2305.18471. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_18471.Defs

import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Analytical Infrastructure for Theorem 5 (`(L₀, L₁)`-Smooth Divergence Counterexamples)

Reusable analytical foundations for the 2D `C^2` glide-symmetric exponential counterexamples
to Theorem 5 (`Main_Results.tex:422–425`, `Appendix.tex:635–680`) in `arXiv:2305.18471v1`:
1. Dimension lift `EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d)` (`2 ≤ d`) and exact
   scaling from `(L₀ = 0, L₁ = 1, η₀)` to arbitrary `0 ≤ L₀`, `0 < L₁`, `η > η₀ / L₁`.
2. Symmetric `2 × 2` matrix operator-norm polynomial check, single-step Grönwall
   `(0, 1)`-smoothness (`M ≤ Real.log 2`), short-distance Grönwall, and multi-subinterval
   directional Grönwall estimates.
3. Global `C^2` uniform cubic B-spline `b3` via truncated cubes, symmetry, local polynomial
   representations, and linear reproduction.
4. Exact trajectory divergence theorems for glide-symmetric `C * Real.exp (u s t)` objectives
   under both AdaGrad-Norm (`detAdaGradNormIter`) and coordinatewise AdaGrad (`detAdaGradIter`).
-/

public section

namespace Papers.arxiv_2305_18471

open Filter
open scoped InnerProductSpace BigOperators Topology

/-! ## Section 1: 2D Projection, Isometric Lift, and Exact Scaling -/

/-- Orthogonal projection from `EuclideanSpace ℝ (Fin d)` onto the first two coordinates when
`2 ≤ d`. -/
noncomputable def proj2 (d : ℕ) (hd : 2 ≤ d) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ WithLp.toLp 2 ![w.ofLp ⟨0, by omega⟩, w.ofLp ⟨1, by omega⟩]
      map_add' := fun x y ↦ by
        ext i; fin_cases i <;> simp
      map_smul' := fun c x ↦ by
        ext i; fin_cases i <;> simp }
    1
    (fun w ↦ by
      dsimp only
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      change (w.ofLp ⟨0, by omega⟩) ^ 2 + (w.ofLp ⟨1, by omega⟩) ^ 2 ≤ ∑ i : Fin d, (w.ofLp i) ^ 2
      have h01 : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
      have hsum :
          (w.ofLp ⟨0, by omega⟩) ^ 2 + (w.ofLp ⟨1, by omega⟩) ^ 2 =
            ∑ i ∈ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin d)), (w.ofLp i) ^ 2 := by
        rw [Finset.sum_pair h01]
      rw [hsum]
      exact Finset.sum_le_univ_sum_of_nonneg fun i ↦ sq_nonneg _)

@[simp]
theorem proj2_ofLp {d : ℕ} (hd : 2 ≤ d) (w : EuclideanSpace ℝ (Fin d)) (i : Fin 2) :
    (proj2 d hd w).ofLp i = w.ofLp ⟨i.1, lt_of_lt_of_le i.2 hd⟩ := by
  fin_cases i <;> rfl

/-- Isometric embedding of `EuclideanSpace ℝ (Fin 2)` into the first two coordinates of
`EuclideanSpace ℝ (Fin d)` when `2 ≤ d`. -/
noncomputable def lift2 (d : ℕ) (hd : 2 ≤ d) :
    EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun v := WithLp.toLp 2 fun j : Fin d ↦ if h : j.1 < 2 then v.ofLp ⟨j.1, h⟩ else 0
  map_add' x y := by
    ext j
    by_cases hj : j.1 < 2
    · simp only [PiLp.add_apply, dite_eq_left hj]
    · simp only [PiLp.add_apply, dite_eq_right hj, add_zero]
  map_smul' c x := by
    ext j
    by_cases hj : j.1 < 2
    · simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, dite_eq_left hj]
    · simp only [PiLp.smul_apply, smul_eq_mul, dite_eq_right hj, mul_zero]
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
    have h01 : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin d)),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩)]
    have hzero : ∀ j ∈ (Finset.univ.erase (⟨0, by omega⟩ : Fin d)).erase ⟨1, by omega⟩,
        (if h : j.1 < 2 then v.ofLp ⟨j.1, h⟩ else 0) ^ 2 = 0 := by
      intro j hj
      rw [Finset.mem_erase, Finset.mem_erase] at hj
      have hj0 : j.1 ≠ 0 := fun h0 ↦ hj.2.1 (Fin.ext h0)
      have hj1 : j.1 ≠ 1 := fun h1 ↦ hj.1 (Fin.ext h1)
      have hnot : ¬ j.1 < 2 := by omega
      simp [hnot]
    rw [Finset.sum_eq_zero hzero, add_zero, Fin.sum_univ_two]
    simp

@[simp]
theorem lift2_ofLp_lt {d : ℕ} (hd : 2 ≤ d) (v : EuclideanSpace ℝ (Fin 2)) {j : Fin d}
    (hj : j.1 < 2) : (lift2 d hd v).ofLp j = v.ofLp ⟨j.1, hj⟩ := by
  change (if h : j.1 < 2 then v.ofLp ⟨j.1, h⟩ else 0) = _
  simp [hj]

@[simp]
theorem lift2_ofLp_ge {d : ℕ} (hd : 2 ≤ d) (v : EuclideanSpace ℝ (Fin 2)) {j : Fin d}
    (hj : 2 ≤ j.1) : (lift2 d hd v).ofLp j = 0 := by
  change (if h : j.1 < 2 then v.ofLp ⟨j.1, h⟩ else 0) = _
  simp [Nat.not_lt.mpr hj]

@[simp]
theorem proj2_lift2 {d : ℕ} (hd : 2 ≤ d) (v : EuclideanSpace ℝ (Fin 2)) :
    proj2 d hd (lift2 d hd v) = v := by
  ext i; rw [proj2_ofLp]; exact lift2_ofLp_lt hd v i.2

theorem inner_lift2_left {d : ℕ} (hd : 2 ≤ d) (v : EuclideanSpace ℝ (Fin 2))
    (w : EuclideanSpace ℝ (Fin d)) : ⟪lift2 d hd v, w⟫_ℝ = ⟪v, proj2 d hd w⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  have h01 : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin d)),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩)]
  have hzero : ∀ j ∈ (Finset.univ.erase (⟨0, by omega⟩ : Fin d)).erase ⟨1, by omega⟩,
      w.ofLp j * (lift2 d hd v).ofLp j = 0 := by
    intro j hj
    rw [Finset.mem_erase, Finset.mem_erase] at hj
    have hj0 : j.1 ≠ 0 := fun h0 ↦ hj.2.1 (Fin.ext h0)
    have hj1 : j.1 ≠ 1 := fun h1 ↦ hj.1 (Fin.ext h1)
    rw [lift2_ofLp_ge hd v (by omega), mul_zero]
  rw [Finset.sum_eq_zero hzero, add_zero, Fin.sum_univ_two]
  simp only [proj2_ofLp, Fin.val_zero, Fin.val_one]
  rw [lift2_ofLp_lt hd v (show (⟨0, by omega⟩ : Fin d).1 < 2 by simp),
    lift2_ofLp_lt hd v (show (⟨1, by omega⟩ : Fin d).1 < 2 by simp)]
  have h0 : (⟨0, by omega⟩ : Fin 2) = 0 := rfl
  have h1 : (⟨1, by omega⟩ : Fin 2) = 1 := rfl
  simp only [h0, h1]

theorem norm_proj2_le {d : ℕ} (hd : 2 ≤ d) (w : EuclideanSpace ℝ (Fin d)) :
    ‖proj2 d hd w‖ ≤ ‖w‖ := by
  have hle : ‖proj2 d hd w‖ ≤ ‖proj2 d hd‖ * ‖w‖ := (proj2 d hd).le_opNorm w
  have hnorm : ‖proj2 d hd‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  exact hle.trans (mul_le_of_le_one_left (norm_nonneg _) hnorm)

/-- Scaled and lifted objective `f(w) = α * f2 (α⁻¹ • proj2 d hd w)` on `EuclideanSpace ℝ (Fin d)`.
-/
noncomputable def scaleLiftObj (d : ℕ) (hd : 2 ≤ d) (α : ℝ)
    (f2 : EuclideanSpace ℝ (Fin 2) → ℝ) (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  α * f2 (α⁻¹ • proj2 d hd w)

theorem scaleLiftObj_def (d : ℕ) (hd : 2 ≤ d) (α : ℝ)
    (f2 : EuclideanSpace ℝ (Fin 2) → ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    scaleLiftObj d hd α f2 w = α * f2 (α⁻¹ • proj2 d hd w) := by
  rfl

@[simp]
theorem scaleLiftObj_apply (d : ℕ) (hd : 2 ≤ d) (α : ℝ)
    (f2 : EuclideanSpace ℝ (Fin 2) → ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    scaleLiftObj d hd α f2 w = α * f2 (α⁻¹ • proj2 d hd w) := by
  rfl

theorem hasGradientAt_scaleLiftObj {d : ℕ} (hd : 2 ≤ d) {α : ℝ} (hα : α ≠ 0)
    {f2 : EuclideanSpace ℝ (Fin 2) → ℝ} {g : EuclideanSpace ℝ (Fin 2)}
    {w : EuclideanSpace ℝ (Fin d)} (hg : HasGradientAt f2 g (α⁻¹ • proj2 d hd w)) :
    HasGradientAt (scaleLiftObj d hd α f2) (lift2 d hd g) w := by
  rw [hasGradientAt_iff_hasFDerivAt] at hg ⊢
  have hL : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ α⁻¹ • proj2 d hd x)
      (α⁻¹ • proj2 d hd) w := (α⁻¹ • proj2 d hd).hasFDerivAt
  have hcomp := (hg.comp w hL).const_mul α
  have hfn : (fun y ↦ α * (f2 ∘ fun x ↦ α⁻¹ • proj2 d hd x) y) = scaleLiftObj d hd α f2 := rfl
  have hder : α • ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) g).comp
      (α⁻¹ • proj2 d hd)) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (lift2 d hd g) := by
    apply ContinuousLinearMap.ext; intro h
    simp [InnerProductSpace.toDual_apply_apply, inner_lift2_left, hα]
  rwa [hfn, hder] at hcomp

theorem isLowerBoundedBy_scaleLiftObj {d : ℕ} (hd : 2 ≤ d) {α : ℝ} (hα : 0 ≤ α)
    {f2 : EuclideanSpace ℝ (Fin 2) → ℝ} (hf2 : IsLowerBoundedBy 0 f2) :
    IsLowerBoundedBy 0 (scaleLiftObj d hd α f2) := by
  rw [isLowerBoundedBy_iff] at hf2 ⊢
  intro w; exact mul_nonneg hα (hf2 _)

theorem isL0L1Smooth_scaleLiftObj {d : ℕ} (hd : 2 ≤ d) {L₀ L₁ η₀ η : ℝ}
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 < L₁) (hη₀ : 0 < η₀) (hη : η₀ / L₁ < η)
    {f2 : EuclideanSpace ℝ (Fin 2) → ℝ} (hf2 : IsL0L1Smooth 0 1 f2) :
    IsL0L1Smooth L₀ L₁ (scaleLiftObj d hd (η / η₀) f2) := by
  rw [isL0L1Smooth_iff] at hf2 ⊢
  rcases hf2 with ⟨_, _, hf2_diff, hf2_lip⟩
  set α : ℝ := η / η₀
  have hα : 0 < α := div_pos (lt_trans (div_pos hη₀ hL₁) hη) hη₀
  have hα_inv_lt : α⁻¹ < L₁ := by
    rw [inv_div, div_lt_iff₀ (lt_trans (div_pos hη₀ hL₁) hη)]
    calc η₀ = (η₀ / L₁) * L₁ := by field_simp [hL₁.ne']
      _ < η * L₁ := mul_lt_mul_of_pos_right hη hL₁
      _ = L₁ * η := mul_comm η L₁
  have hgrad : ∀ w, gradient (scaleLiftObj d hd α f2) w =
      lift2 d hd (gradient f2 (α⁻¹ • proj2 d hd w)) := fun w ↦
    (hasGradientAt_scaleLiftObj hd hα.ne' (hf2_diff _).hasGradientAt).gradient
  have hdiff : Differentiable ℝ (scaleLiftObj d hd α f2) := fun w ↦
    (hasGradientAt_scaleLiftObj hd hα.ne' (hf2_diff _).hasGradientAt).differentiableAt
  refine ⟨hL₀, hL₁, hdiff, fun w₁ w₂ hw ↦ ?_⟩
  rw [hgrad w₁, hgrad w₂, ← map_sub, (lift2 d hd).norm_map]
  have hdist : ‖α⁻¹ • proj2 d hd w₁ - α⁻¹ • proj2 d hd w₂‖ ≤ 1 / 1 := by
    rw [one_div, inv_one, ← smul_sub, ← map_sub, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hα.le)]
    calc α⁻¹ * ‖proj2 d hd (w₁ - w₂)‖ ≤ α⁻¹ * ‖w₁ - w₂‖ :=
          mul_le_mul_of_nonneg_left (norm_proj2_le hd _) (inv_nonneg.mpr hα.le)
      _ ≤ L₁ * (1 / L₁) := mul_le_mul hα_inv_lt.le hw (norm_nonneg _) hL₁.le
      _ = 1 := mul_one_div_cancel hL₁.ne'
  have hlip := hf2_lip _ _ hdist
  rw [one_mul, add_zero, ← smul_sub, ← map_sub, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hα.le)] at hlip
  calc ‖gradient f2 (α⁻¹ • proj2 d hd w₁) - gradient f2 (α⁻¹ • proj2 d hd w₂)‖
      ≤ ‖gradient f2 (α⁻¹ • proj2 d hd w₁)‖ * (α⁻¹ * ‖proj2 d hd (w₁ - w₂)‖) := hlip
    _ ≤ ‖gradient f2 (α⁻¹ • proj2 d hd w₁)‖ * (L₁ * ‖w₁ - w₂‖) := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          calc α⁻¹ * ‖proj2 d hd (w₁ - w₂)‖ ≤ α⁻¹ * ‖w₁ - w₂‖ :=
                mul_le_mul_of_nonneg_left (norm_proj2_le hd _) (inv_nonneg.mpr hα.le)
            _ ≤ L₁ * ‖w₁ - w₂‖ := mul_le_mul_of_nonneg_right hα_inv_lt.le (norm_nonneg _)
    _ = (L₁ * ‖lift2 d hd (gradient f2 (α⁻¹ • proj2 d hd w₁))‖) * ‖w₁ - w₂‖ := by
          rw [(lift2 d hd).norm_map]; ring
    _ ≤ (L₁ * ‖lift2 d hd (gradient f2 (α⁻¹ • proj2 d hd w₁))‖ + L₀) * ‖w₁ - w₂‖ := by
          nlinarith [norm_nonneg (w₁ - w₂)]

theorem detAdaGradNormIter_scaleLiftObj {d : ℕ} (hd : 2 ≤ d) {η₀ η ν₀ : ℝ}
    (hη₀ : 0 < η₀) (hη : 0 < η) {f2 : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf2 : Differentiable ℝ f2) (P₁ : EuclideanSpace ℝ (Fin 2)) :
    ∀ k : ℕ,
      let α : ℝ := η / η₀
      detAdaGradNormIter (scaleLiftObj d hd α f2) η (α • lift2 d hd P₁) ν₀ (k + 1) =
        α • lift2 d hd (detAdaGradNormIter f2 η₀ P₁ ν₀ (k + 1)) ∧
      detAdaGradNormCond (scaleLiftObj d hd α f2) η (α • lift2 d hd P₁) ν₀ k =
        detAdaGradNormCond f2 η₀ P₁ ν₀ k
  | 0 => ⟨by simp, by simp⟩
  | k + 1 => by
      intro α
      have hα : α ≠ 0 := (div_pos hη hη₀).ne'
      obtain ⟨ih_it, ih_cd⟩ := detAdaGradNormIter_scaleLiftObj hd hη₀ hη hf2 P₁ k
      have hgrad_at (x : EuclideanSpace ℝ (Fin 2)) :
          gradient (scaleLiftObj d hd α f2) (α • lift2 d hd x) =
            lift2 d hd (gradient f2 x) := by
        have hpt : α⁻¹ • proj2 d hd (α • lift2 d hd x) = x := by
          rw [map_smul, proj2_lift2, smul_smul, inv_mul_cancel₀ hα, one_smul]
        exact (hasGradientAt_scaleLiftObj hd hα (w := α • lift2 d hd x)
          (by rw [hpt]; exact (hf2 x).hasGradientAt)).gradient
      have hgrad : gradient (scaleLiftObj d hd α f2)
          (detAdaGradNormIter (scaleLiftObj d hd α f2) η (α • lift2 d hd P₁) ν₀ (k + 1)) =
          lift2 d hd (gradient f2 (detAdaGradNormIter f2 η₀ P₁ ν₀ (k + 1))) := by
        rw [ih_it]; exact hgrad_at _
      have hcond : detAdaGradNormCond (scaleLiftObj d hd α f2) η (α • lift2 d hd P₁) ν₀ (k + 1) =
          detAdaGradNormCond f2 η₀ P₁ ν₀ (k + 1) := by
        rw [detAdaGradNormCond_succ, detAdaGradNormCond_succ, ih_cd, hgrad, (lift2 d hd).norm_map]
      refine ⟨?_, hcond⟩
      have hα_mul :
          α * (η₀ / Real.sqrt (detAdaGradNormCond f2 η₀ P₁ ν₀ (k + 1))) =
            η / Real.sqrt (detAdaGradNormCond f2 η₀ P₁ ν₀ (k + 1)) := by
        dsimp [α]; field_simp [hη₀.ne']
      rw [detAdaGradNormIter_succ_of_pos (t := k + 1) _ _ _ _ (by omega),
        detAdaGradNormIter_succ_of_pos (t := k + 1) f2 _ _ _ (by omega),
        hgrad, ih_it, hcond, map_sub, map_smul, smul_sub, smul_smul, hα_mul]

theorem divergesGradNorm_scaleLiftObj_norm {d : ℕ} (hd : 2 ≤ d) {η₀ η ν₀ : ℝ}
    (hη₀ : 0 < η₀) (hη : 0 < η) {f2 : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf2 : Differentiable ℝ f2) {P₁ : EuclideanSpace ℝ (Fin 2)}
    (hdiv : DivergesGradNorm f2 (detAdaGradNormIter f2 η₀ P₁ ν₀)) :
    let α : ℝ := η / η₀
    DivergesGradNorm (scaleLiftObj d hd α f2)
      (detAdaGradNormIter (scaleLiftObj d hd α f2) η (α • lift2 d hd P₁) ν₀) := by
  intro α
  rw [divergesGradNorm_iff] at hdiv ⊢
  have hα : α ≠ 0 := (div_pos hη hη₀).ne'
  refine hdiv.congr' ((eventually_ge_atTop 1).mono fun t ht ↦ ?_)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  have hit := (detAdaGradNormIter_scaleLiftObj (ν₀ := ν₀) hd hη₀ hη hf2 P₁ k).1
  dsimp only
  rw [hit]
  have hpt : α⁻¹ • proj2 d hd (α • lift2 d hd (detAdaGradNormIter f2 η₀ P₁ ν₀ (k + 1))) =
      detAdaGradNormIter f2 η₀ P₁ ν₀ (k + 1) := by
    rw [map_smul, proj2_lift2, smul_smul, inv_mul_cancel₀ hα, one_smul]
  have hg := (hasGradientAt_scaleLiftObj hd hα
    (w := α • lift2 d hd (detAdaGradNormIter f2 η₀ P₁ ν₀ (k + 1)))
    (by rw [hpt]; exact (hf2 _).hasGradientAt)).gradient
  rw [hg, (lift2 d hd).norm_map]

theorem detAdaGradIter_scaleLiftObj {d : ℕ} (hd : 2 ≤ d) {η₀ η : ℝ}
    (hη₀ : 0 < η₀) (hη : 0 < η) {f2 : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf2 : Differentiable ℝ f2) (P₁ : EuclideanSpace ℝ (Fin 2))
    (ν₀d : EuclideanSpace ℝ (Fin d)) (ν₀2 : EuclideanSpace ℝ (Fin 2))
    (hν₀ : ∀ i : Fin 2, ν₀d.ofLp ⟨i.1, lt_of_lt_of_le i.2 hd⟩ = ν₀2.ofLp i) :
    ∀ k : ℕ,
      let α : ℝ := η / η₀
      detAdaGradIter (scaleLiftObj d hd α f2) η (α • lift2 d hd P₁) ν₀d (k + 1) =
        α • lift2 d hd (detAdaGradIter f2 η₀ P₁ ν₀2 (k + 1)) ∧
      ∀ i : Fin 2,
        (detAdaGradCond (scaleLiftObj d hd α f2) η (α • lift2 d hd P₁) ν₀d k).ofLp
          ⟨i.1, lt_of_lt_of_le i.2 hd⟩ = (detAdaGradCond f2 η₀ P₁ ν₀2 k).ofLp i
  | 0 => ⟨by simp, fun i ↦ by simp [hν₀ i]⟩
  | k + 1 => by
      intro α
      have hα : α ≠ 0 := (div_pos hη hη₀).ne'
      obtain ⟨ih_it, ih_cd⟩ := detAdaGradIter_scaleLiftObj hd hη₀ hη hf2 P₁ ν₀d ν₀2 hν₀ k
      have hgrad_at (x : EuclideanSpace ℝ (Fin 2)) :
          gradient (scaleLiftObj d hd α f2) (α • lift2 d hd x) =
            lift2 d hd (gradient f2 x) := by
        have hpt : α⁻¹ • proj2 d hd (α • lift2 d hd x) = x := by
          rw [map_smul, proj2_lift2, smul_smul, inv_mul_cancel₀ hα, one_smul]
        exact (hasGradientAt_scaleLiftObj hd hα (w := α • lift2 d hd x)
          (by rw [hpt]; exact (hf2 x).hasGradientAt)).gradient
      have hgrad : gradient (scaleLiftObj d hd α f2)
          (detAdaGradIter (scaleLiftObj d hd α f2) η (α • lift2 d hd P₁) ν₀d (k + 1)) =
          lift2 d hd (gradient f2 (detAdaGradIter f2 η₀ P₁ ν₀2 (k + 1))) := by
        rw [ih_it]; exact hgrad_at _
      have hcond : ∀ i : Fin 2,
          (detAdaGradCond (scaleLiftObj d hd α f2) η (α • lift2 d hd P₁) ν₀d (k + 1)).ofLp
            ⟨i.1, lt_of_lt_of_le i.2 hd⟩ = (detAdaGradCond f2 η₀ P₁ ν₀2 (k + 1)).ofLp i := by
        intro i
        rw [detAdaGradCond_succ, detAdaGradCond_succ]
        simp only [PiLp.add_apply, hadamardSq_ofLp]
        rw [ih_cd i, hgrad, lift2_ofLp_lt hd _ i.2]
      refine ⟨?_, hcond⟩
      rw [detAdaGradIter_succ_of_pos (t := k + 1) _ _ _ _ (by omega),
        detAdaGradIter_succ_of_pos (t := k + 1) f2 _ _ _ (by omega), hgrad, ih_it]
      ext j
      by_cases hj : j.1 < 2
      · let i : Fin 2 := ⟨j.1, hj⟩
        have hcond_j :
            (detAdaGradCond (scaleLiftObj d hd α f2) η (α • lift2 d hd P₁) ν₀d (k + 1)).ofLp j =
              (detAdaGradCond f2 η₀ P₁ ν₀2 (k + 1)).ofLp i := hcond i
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, map_sub, map_smul]
        rw [hadamardMul_ofLp, hadamardInvSqrt_ofLp,
          lift2_ofLp_lt hd _ hj, lift2_ofLp_lt hd _ hj, lift2_ofLp_lt hd _ hj,
          hadamardMul_ofLp, hadamardInvSqrt_ofLp, hcond_j]
        dsimp [α, i]; field_simp [hη₀.ne']
      · have hjge : 2 ≤ j.1 := Nat.not_lt.mp hj
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hadamardMul_ofLp,
          map_sub, map_smul]
        rw [lift2_ofLp_ge hd _ hjge, lift2_ofLp_ge hd _ hjge, lift2_ofLp_ge hd _ hjge]
        ring

theorem divergesGradNorm_scaleLiftObj_coord {d : ℕ} (hd : 2 ≤ d) {η₀ η : ℝ}
    (hη₀ : 0 < η₀) (hη : 0 < η) {f2 : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf2 : Differentiable ℝ f2) {P₁ : EuclideanSpace ℝ (Fin 2)}
    (ν₀d : EuclideanSpace ℝ (Fin d)) (ν₀2 : EuclideanSpace ℝ (Fin 2))
    (hν₀ : ∀ i : Fin 2, ν₀d.ofLp ⟨i.1, lt_of_lt_of_le i.2 hd⟩ = ν₀2.ofLp i)
    (hdiv : DivergesGradNorm f2 (detAdaGradIter f2 η₀ P₁ ν₀2)) :
    let α : ℝ := η / η₀
    DivergesGradNorm (scaleLiftObj d hd α f2)
      (detAdaGradIter (scaleLiftObj d hd α f2) η (α • lift2 d hd P₁) ν₀d) := by
  intro α
  rw [divergesGradNorm_iff] at hdiv ⊢
  have hα : α ≠ 0 := (div_pos hη hη₀).ne'
  refine hdiv.congr' ((eventually_ge_atTop 1).mono fun t ht ↦ ?_)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  have hit := (detAdaGradIter_scaleLiftObj hd hη₀ hη hf2 P₁ ν₀d ν₀2 hν₀ k).1
  dsimp only
  rw [hit]
  have hpt : α⁻¹ • proj2 d hd (α • lift2 d hd (detAdaGradIter f2 η₀ P₁ ν₀2 (k + 1))) =
      detAdaGradIter f2 η₀ P₁ ν₀2 (k + 1) := by
    rw [map_smul, proj2_lift2, smul_smul, inv_mul_cancel₀ hα, one_smul]
  have hg := (hasGradientAt_scaleLiftObj hd hα
    (w := α • lift2 d hd (detAdaGradIter f2 η₀ P₁ ν₀2 (k + 1)))
    (by rw [hpt]; exact (hf2 _).hasGradientAt)).gradient
  rw [hg, (lift2 d hd).norm_map]

/-! ## Section 2: Matrix Norm Bounds, Grönwall, and Multi-Subinterval Estimates -/

/-- Exact polynomial criterion for `‖[[a, b], [b, c]] (x, y)‖² ≤ R2 * (x² + y²)`. -/
theorem matrix2_opNorm_sq_le {a b c R2 x y : ℝ} (hP : 0 ≤ R2 - (a ^ 2 + b ^ 2))
    (hQ : 0 ≤ R2 - (b ^ 2 + c ^ 2))
    (hDet : (b * (a + c)) ^ 2 ≤ (R2 - (a ^ 2 + b ^ 2)) * (R2 - (b ^ 2 + c ^ 2))) :
    (a * x + b * y) ^ 2 + (b * x + c * y) ^ 2 ≤ R2 * (x ^ 2 + y ^ 2) := by
  set P := R2 - (a ^ 2 + b ^ 2)
  set Q := R2 - (b ^ 2 + c ^ 2)
  set K := b * (a + c)
  have hid : R2 * (x ^ 2 + y ^ 2) - ((a * x + b * y) ^ 2 + (b * x + c * y) ^ 2) =
      P * x ^ 2 - 2 * K * x * y + Q * y ^ 2 := by
    dsimp [P, Q, K]; ring
  rw [← sub_nonneg, hid]
  rcases eq_or_lt_of_le hP with hP0 | hPpos
  · have hK0 : K = 0 := by
      have : K ^ 2 ≤ 0 := by nlinarith
      exact sq_eq_zero_iff.mp (le_antisymm this (sq_nonneg K))
    rw [← hP0, hK0]
    nlinarith [sq_nonneg y]
  · have hmul : 0 ≤ P * (P * x ^ 2 - 2 * K * x * y + Q * y ^ 2) := by
      have hsq : P * (P * x ^ 2 - 2 * K * x * y + Q * y ^ 2) =
          (P * x - K * y) ^ 2 + (P * Q - K ^ 2) * y ^ 2 := by ring
      rw [hsq]
      exact add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hDet) (sq_nonneg y))
    exact nonneg_of_mul_nonneg_right hmul hPpos

/-- Short-distance Grönwall bound: if `‖D²f‖ ≤ M * ‖∇f‖` everywhere and `exp(M * d₀) - 1 ≤ d₀`,
then `‖∇f w₁ - ∇f w₂‖ ≤ ‖∇f w₁‖ * ‖w₁ - w₂‖` for all `‖w₁ - w₂‖ ≤ d₀`. -/
theorem grad_sub_norm_le_of_fderiv_bound_on_dist {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {g : E → E} {H : E → E →L[ℝ] E}
    (_hg : ∀ w, HasGradientAt f (g w) w) (hH : ∀ w, HasFDerivAt g (H w) w)
    {M d₀ : ℝ} (hM : 0 < M) (hd₀ : 0 < d₀) (hexp : Real.exp (M * d₀) - 1 ≤ d₀)
    (hbound : ∀ w, ‖H w‖ ≤ M * ‖g w‖) {w₁ w₂ : E} (hw : ‖w₁ - w₂‖ ≤ d₀) :
    ‖g w₁ - g w₂‖ ≤ ‖g w₁‖ * ‖w₁ - w₂‖ := by
  by_cases h0 : ‖w₁ - w₂‖ = 0
  · have heq : w₁ = w₂ := sub_eq_zero.mp (norm_eq_zero.mp h0)
    subst heq; simp
  have hpos : 0 < ‖w₁ - w₂‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
  let γ : ℝ → E := fun τ ↦ w₁ + τ • (w₂ - w₁)
  let φ : ℝ → E := fun τ ↦ g (γ τ) - g w₁
  have hγ_deriv : ∀ τ, HasDerivAt γ (w₂ - w₁) τ := fun τ ↦ by
    simpa [γ] using (((hasDerivAt_id τ).smul_const (w₂ - w₁)).const_add w₁)
  have hφ_deriv : ∀ τ, HasDerivAt φ (H (γ τ) (w₂ - w₁)) τ := fun τ ↦
    ((hH (γ τ)).comp_hasDerivAt τ (hγ_deriv τ)).sub_const (g w₁)
  have hφ_cont : ContinuousOn φ (Set.Icc 0 1) :=
    fun τ _ ↦ (hφ_deriv τ).continuousAt.continuousWithinAt
  have hφ_right : ∀ τ ∈ Set.Ico (0 : ℝ) 1,
      HasDerivWithinAt φ (H (γ τ) (w₂ - w₁)) (Set.Ici τ) τ := fun τ _ ↦
    (hφ_deriv τ).hasDerivWithinAt
  have hK : ∀ τ ∈ Set.Ico (0 : ℝ) 1,
      ‖H (γ τ) (w₂ - w₁)‖ ≤ (M * ‖w₁ - w₂‖) * ‖φ τ‖ + M * ‖w₁ - w₂‖ * ‖g w₁‖ := by
    intro τ _
    have hnorm : ‖w₂ - w₁‖ = ‖w₁ - w₂‖ := norm_sub_rev w₂ w₁
    have htri : ‖g (γ τ)‖ ≤ ‖g (γ τ) - g w₁‖ + ‖g w₁‖ := by
      calc ‖g (γ τ)‖ = ‖(g (γ τ) - g w₁) + g w₁‖ := by abel_nf
        _ ≤ ‖g (γ τ) - g w₁‖ + ‖g w₁‖ := norm_add_le _ _
    calc ‖H (γ τ) (w₂ - w₁)‖
        ≤ ‖H (γ τ)‖ * ‖w₂ - w₁‖ := (H (γ τ)).le_opNorm _
      _ ≤ (M * ‖g (γ τ)‖) * ‖w₁ - w₂‖ := by
          rw [hnorm]; exact mul_le_mul_of_nonneg_right (hbound _) (norm_nonneg _)
      _ ≤ (M * (‖g (γ τ) - g w₁‖ + ‖g w₁‖)) * ‖w₁ - w₂‖ := by gcongr
      _ = (M * ‖w₁ - w₂‖) * ‖φ τ‖ + M * ‖w₁ - w₂‖ * ‖g w₁‖ := by
          dsimp [φ]; ring
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le hφ_cont hφ_right
    (by simp [φ, γ] : ‖φ 0‖ ≤ 0) hK 1 ⟨zero_le_one, le_rfl⟩
  have hK_ne : M * ‖w₁ - w₂‖ ≠ 0 := mul_ne_zero hM.ne' hpos.ne'
  rw [sub_zero, gronwallBound_of_K_ne_0 hK_ne] at hgron
  dsimp only at hgron
  rw [zero_mul, zero_add, mul_one,
    show (M * ‖w₁ - w₂‖ * ‖g w₁‖) / (M * ‖w₁ - w₂‖) = ‖g w₁‖ by field_simp [hK_ne]] at hgron
  have hγ1 : φ 1 = g w₂ - g w₁ := by simp [φ, γ]
  rw [hγ1, norm_sub_rev] at hgron
  have hexp_le : Real.exp (M * ‖w₁ - w₂‖) - 1 ≤ ‖w₁ - w₂‖ := by
    set x : ℝ := ‖w₁ - w₂‖
    rcases eq_or_lt_of_le hw with hxd | hxlt
    · rw [hxd]; exact hexp
    · let K : ℝ := (Real.exp (M * d₀) - 1) / d₀
      let ψ : ℝ → ℝ := fun t ↦ Real.exp (M * t) - 1 - K * t
      have hψ_deriv : ∀ t, HasDerivAt ψ (M * Real.exp (M * t) - K) t := fun t ↦ by
        have hlin : HasDerivAt (fun s ↦ M * s) (M * 1) t :=
          (hasDerivAt_id t).const_mul M
        have hexp1 : HasDerivAt (fun s ↦ Real.exp (M * s) - 1) (M * Real.exp (M * t)) t := by
          rw [show M * Real.exp (M * t) = Real.exp (M * t) * (M * 1) by ring]
          exact hlin.exp.sub_const 1
        rw [show M * Real.exp (M * t) - K = M * Real.exp (M * t) - K * 1 by ring]
        exact hexp1.sub ((hasDerivAt_id t).const_mul K)
      have hψ0 : ψ 0 = 0 := by simp [ψ]
      have hψd : ψ d₀ = 0 := by
        dsimp [ψ, K]; field_simp [hd₀.ne']; ring
      obtain ⟨c₁, hc₁, hslope₁⟩ := exists_hasDerivAt_eq_slope ψ _ hpos
        (fun t _ ↦ (hψ_deriv t).continuousAt.continuousWithinAt)
        (fun t _ ↦ hψ_deriv t)
      obtain ⟨c₂, hc₂, hslope₂⟩ := exists_hasDerivAt_eq_slope ψ _ hxlt
        (fun t _ ↦ (hψ_deriv t).continuousAt.continuousWithinAt)
        (fun t _ ↦ hψ_deriv t)
      have hmono : M * Real.exp (M * c₁) - K ≤ M * Real.exp (M * c₂) - K := by
        have hc12 : c₁ < c₂ := hc₁.2.trans hc₂.1
        gcongr
      rw [hslope₁, hslope₂, hψ0, hψd, sub_zero, sub_zero, zero_sub, neg_div] at hmono
      have hψx_le : ψ x ≤ 0 := by
        have hmul : ψ x * (d₀ / (x * (d₀ - x))) ≤ 0 := by
          have hid : ψ x * (d₀ / (x * (d₀ - x))) =
              (ψ x / x) + (ψ x / (d₀ - x)) := by
            have hxne : x ≠ 0 := hpos.ne'
            have hdxne : d₀ - x ≠ 0 := sub_ne_zero.mpr hxlt.ne'
            field_simp [hxne, hdxne]; ring
          rw [hid]
          linarith
        have hpos_fac : 0 < d₀ / (x * (d₀ - x)) :=
          div_pos hd₀ (mul_pos hpos (sub_pos.mpr hxlt))
        exact nonpos_of_mul_nonpos_left hmul hpos_fac
      have hKx : K * x ≤ x := by
        have hK1 : K ≤ 1 := (div_le_one hd₀).mpr hexp
        exact mul_le_of_le_one_left (norm_nonneg _) hK1
      linarith [show Real.exp (M * x) - 1 = ψ x + K * x by dsimp [ψ]; ring]
  exact hgron.trans (mul_le_mul_of_nonneg_left hexp_le (norm_nonneg _))

/-- Single-step `IsL0L1Smooth 0 1 f` whenever `‖D²f‖ ≤ M * ‖∇f‖` and `0 < M ≤ Real.log 2`. -/
theorem isL0L1Smooth_of_hasFDerivAt_gradient_le {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hg : ∀ w, HasGradientAt f (g w) w) (hH : ∀ w, HasFDerivAt g (H w) w)
    {M : ℝ} (hM : 0 < M) (hM_log2 : M ≤ Real.log 2)
    (hbound : ∀ w, ‖H w‖ ≤ M * ‖g w‖) : IsL0L1Smooth 0 1 f := by
  rw [isL0L1Smooth_iff]
  have hdiff : Differentiable ℝ f := fun w ↦ (hg w).differentiableAt
  have hgrad : ∀ w, gradient f w = g w := fun w ↦ (hg w).gradient
  refine ⟨le_rfl, one_pos, hdiff, fun w₁ w₂ hw ↦ ?_⟩
  rw [one_div, inv_one] at hw
  rw [hgrad w₁, hgrad w₂, one_mul, add_zero]
  have hexp : Real.exp (M * 1) - 1 ≤ 1 := by
    have : Real.exp (M * 1) ≤ Real.exp (Real.log 2) := by
      rw [mul_one]; exact Real.exp_le_exp.mpr hM_log2
    rw [Real.exp_log two_pos] at this; linarith
  exact grad_sub_norm_le_of_fderiv_bound_on_dist hg hH hM one_pos hexp hbound hw

/-- Exponential integral factor `(exp (A * h) - 1) / A` (with value `h` at `A = 0`). -/
noncomputable def phiExp (A h : ℝ) : ℝ :=
  if A = 0 then h else (Real.exp (A * h) - 1) / A

theorem phiExp_def (A h : ℝ) :
    phiExp A h = if A = 0 then h else (Real.exp (A * h) - 1) / A := by
  rfl

theorem phiExp_nonneg {A h : ℝ} (hh : 0 ≤ h) : 0 ≤ phiExp A h := by
  rw [phiExp_def]; split_ifs with hA
  · exact hh
  · rcases lt_or_gt_of_ne hA with hlt | hgt
    · have hle : Real.exp (A * h) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hlt.le hh)
      exact div_nonneg_of_nonpos (sub_nonpos.mpr hle) hlt.le
    · have hge : 1 ≤ Real.exp (A * h) := Real.one_le_exp (mul_nonneg hgt.le hh)
      exact div_nonneg (sub_nonneg.mpr hge) hgt.le

theorem phiExp_le_of_exp_bound {A h U : ℝ} (hA : A ≠ 0)
    (hbound : (Real.exp (A * h) - 1) / A ≤ U) : phiExp A h ≤ U := by
  rw [phiExp_def, ite_eq_right_iff.mpr fun h ↦ absurd h hA]; exact hbound

/-- Growth of `‖g(τ)‖` on `[a, b]` when `⟪g'(τ), g(τ)⟫ ≤ A * ‖g(τ)‖²`. -/
theorem norm_le_exp_of_inner_deriv_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {g g' : ℝ → E} {a b A : ℝ} (_hab : a ≤ b)
    (hg : ∀ τ ∈ Set.Icc a b, HasDerivAt g (g' τ) τ)
    (hbound : ∀ τ ∈ Set.Ico a b, ⟪g' τ, g τ⟫_ℝ ≤ A * ‖g τ‖ ^ 2) :
    ∀ τ ∈ Set.Icc a b, ‖g τ‖ ≤ ‖g a‖ * Real.exp (A * (τ - a)) := by
  let ψ : ℝ → ℝ := fun τ ↦ ‖g τ‖ ^ 2 * Real.exp (-2 * A * (τ - a))
  have hψ_cont : ContinuousOn ψ (Set.Icc a b) := fun τ hτ ↦
    (((hg τ hτ).continuousAt.norm.pow 2).mul (by fun_prop)).continuousWithinAt
  have hψ_deriv : ∀ τ ∈ Set.Ico a b, HasDerivWithinAt ψ
      ((2 * ⟪g' τ, g τ⟫_ℝ - 2 * A * ‖g τ‖ ^ 2) * Real.exp (-2 * A * (τ - a))) (Set.Ici τ) τ := by
    intro τ hτ
    have hn2 : HasDerivAt (fun t ↦ ‖g t‖ ^ 2) (2 * ⟪g' τ, g τ⟫_ℝ) τ := by
      have hinner : HasDerivAt (fun t ↦ ⟪g t, g t⟫_ℝ) (⟪g τ, g' τ⟫_ℝ + ⟪g' τ, g τ⟫_ℝ) τ :=
        (hg τ (Set.Ico_subset_Icc_self hτ)).inner ℝ (hg τ (Set.Ico_subset_Icc_self hτ))
      simp_rw [real_inner_self_eq_norm_sq] at hinner
      convert hinner using 1
      rw [real_inner_comm (g τ) (g' τ)]; ring
    have hlin : HasDerivAt (fun t ↦ -2 * A * (t - a)) (-2 * A * 1) τ :=
      ((hasDerivAt_id τ).sub_const a).const_mul (-2 * A)
    have hexp : HasDerivAt (fun t ↦ Real.exp (-2 * A * (t - a)))
        ((-2 * A) * Real.exp (-2 * A * (τ - a))) τ := by
      rw [show (-2 * A) * Real.exp (-2 * A * (τ - a)) =
        Real.exp (-2 * A * (τ - a)) * (-2 * A * 1) by ring]
      exact hlin.exp
    have hmul := (hn2.mul hexp).hasDerivWithinAt (s := Set.Ici τ)
    convert hmul using 1; ring
  have hB_le : ∀ τ ∈ Set.Ico a b,
      (2 * ⟪g' τ, g τ⟫_ℝ - 2 * A * ‖g τ‖ ^ 2) * Real.exp (-2 * A * (τ - a)) ≤ 0 := fun τ hτ ↦ by
    have h1 : 2 * ⟪g' τ, g τ⟫_ℝ - 2 * A * ‖g τ‖ ^ 2 ≤ 0 := by linarith [hbound τ hτ]
    exact mul_nonpos_of_nonpos_of_nonneg h1 (Real.exp_pos _).le
  have hle := image_le_of_deriv_right_le_deriv_boundary (B := fun _ ↦ ‖g a‖ ^ 2)
    hψ_cont hψ_deriv (by simp [ψ]) continuousOn_const (fun _ _ ↦ hasDerivWithinAt_const _ _ _) hB_le
  intro τ hτ
  have hψ_le := hle hτ
  dsimp only [ψ] at hψ_le
  have hsq : ‖g τ‖ ^ 2 ≤ (‖g a‖ * Real.exp (A * (τ - a))) ^ 2 := by
    calc ‖g τ‖ ^ 2 = (‖g τ‖ ^ 2 * Real.exp (-2 * A * (τ - a))) * Real.exp (2 * A * (τ - a)) := by
          rw [mul_assoc, ← Real.exp_add]; ring_nf; simp
      _ ≤ ‖g a‖ ^ 2 * Real.exp (2 * A * (τ - a)) :=
          mul_le_mul_of_nonneg_right hψ_le (Real.exp_pos _).le
      _ = (‖g a‖ * Real.exp (A * (τ - a))) ^ 2 := by
          rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
  exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)

/-- Single-subinterval displacement bound from directional norm & inner-product bounds. -/
theorem norm_sub_le_phiExp_of_norm_deriv_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {g g' : ℝ → E} {a b A B : ℝ} (hab : a ≤ b) (hB : 0 ≤ B)
    (hg : ∀ τ ∈ Set.Icc a b, HasDerivAt g (g' τ) τ)
    (hinner : ∀ τ ∈ Set.Ico a b, ⟪g' τ, g τ⟫_ℝ ≤ A * ‖g τ‖ ^ 2)
    (hnorm : ∀ τ ∈ Set.Ico a b, ‖g' τ‖ ≤ B * ‖g τ‖) :
    ‖g b - g a‖ ≤ ‖g a‖ * B * phiExp A (b - a) := by
  let φ : ℝ → E := fun τ ↦ g τ - g a
  have hφ_cont : ContinuousOn φ (Set.Icc a b) := fun τ hτ ↦
    ((hg τ hτ).continuousAt.sub continuousAt_const).continuousWithinAt
  have hφ_right : ∀ τ ∈ Set.Ico a b, HasDerivWithinAt φ (g' τ) (Set.Ici τ) τ := fun τ hτ ↦
    ((hg τ (Set.Ico_subset_Icc_self hτ)).sub_const (g a)).hasDerivWithinAt
  let U : ℝ → ℝ := fun τ ↦ ‖g a‖ * B * phiExp A (τ - a)
  have hU_deriv : ∀ τ, HasDerivAt U (‖g a‖ * B * Real.exp (A * (τ - a))) τ := by
    intro τ
    by_cases hA : A = 0
    · subst hA
      have hU_eq : U = fun t ↦ ‖g a‖ * B * (t - a) := by ext t; simp [U, phiExp_def]
      rw [hU_eq]; simp only [zero_mul, Real.exp_zero, mul_one]
      simpa using ((hasDerivAt_id τ).sub_const a).const_mul (‖g a‖ * B)
    · have hU_eq : U = fun t ↦ (‖g a‖ * B / A) * (Real.exp (A * (t - a)) - 1) := by
        ext t; simp only [U, phiExp_def, ite_eq_right_iff.mpr fun h ↦ absurd h hA]; ring
      rw [hU_eq]
      have hlin : HasDerivAt (fun t ↦ A * (t - a)) (A * 1) τ :=
        ((hasDerivAt_id τ).sub_const a).const_mul A
      have hd : HasDerivAt (fun t ↦ Real.exp (A * (t - a)) - 1)
          (A * Real.exp (A * (τ - a))) τ := by
        rw [show A * Real.exp (A * (τ - a)) = Real.exp (A * (τ - a)) * (A * 1) by ring]
        exact hlin.exp.sub_const 1
      convert hd.const_mul (‖g a‖ * B / A) using 1
      field_simp [hA]
  have hbound : ∀ τ ∈ Set.Ico a b, ‖g' τ‖ ≤ ‖g a‖ * B * Real.exp (A * (τ - a)) := fun τ hτ ↦ by
    have hgn := norm_le_exp_of_inner_deriv_le hab hg hinner τ (Set.Ico_subset_Icc_self hτ)
    calc ‖g' τ‖ ≤ B * ‖g τ‖ := hnorm τ hτ
      _ ≤ B * (‖g a‖ * Real.exp (A * (τ - a))) := mul_le_mul_of_nonneg_left hgn hB
      _ = ‖g a‖ * B * Real.exp (A * (τ - a)) := by ring
  have hres := image_norm_le_of_norm_deriv_right_le_deriv_boundary hφ_cont hφ_right
    (by simp [φ, U, phiExp_def]) hU_deriv hbound ⟨hab, le_rfl⟩
  simpa [φ, U] using hres

/-! ## Section 3: Uniform Cubic B-Spline `b3` (`C²`, Compact Support, Linear Reproduction) -/

/-- Truncated cube `t ↦ (max 0 t) ^ 3`, globally `C²` on `ℝ`. -/
def posCube (t : ℝ) : ℝ := (max 0 t) ^ 3

theorem posCube_def (t : ℝ) : posCube t = (max 0 t) ^ 3 := by
  rfl

theorem posCube_nonpos {t : ℝ} (ht : t ≤ 0) : posCube t = 0 := by
  simp [posCube_def, max_eq_left ht]

theorem posCube_nonneg_arg {t : ℝ} (ht : 0 ≤ t) : posCube t = t ^ 3 := by
  simp [posCube_def, max_eq_right ht]

private def threeMaxSq (t : ℝ) : ℝ := 3 * (max 0 t) ^ 2

theorem hasDerivAt_posCube (t : ℝ) : HasDerivAt posCube (3 * (max 0 t) ^ 2) t := by
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · have hev : posCube =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (isOpen_Iio.mem_nhds hlt) fun x hx ↦ posCube_nonpos (le_of_lt hx)
    rw [max_eq_left hlt.le]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · simp only [le_refl, max_eq_left, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero]
    rw [hasDerivAt_iff_tendsto]
    refine squeeze_zero_norm (fun x ↦ ?_) (by
      simpa using (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.pow 2)
    have hx_abs : |max 0 x| ≤ |x| := abs_le.mpr ⟨by linarith [le_max_left 0 x, abs_nonneg x],
      max_le (abs_nonneg _) (le_abs_self x)⟩
    have hx_le : ‖posCube x - posCube 0 - (x - 0) • (0 : ℝ)‖ ≤ |x| ^ 3 := by
      simp only [posCube_def, max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        sub_zero, smul_eq_mul, mul_zero, Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hx_abs 3
    rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))]
    by_cases hx : x = 0
    · subst hx; simp
    · calc ‖x - 0‖⁻¹ * ‖posCube x - posCube 0 - (x - 0) • (0 : ℝ)‖
          ≤ |x|⁻¹ * |x| ^ 3 := by
            have hn : ‖x - 0‖ = |x| := by simp [Real.norm_eq_abs]
            rw [hn]
            exact mul_le_mul_of_nonneg_left hx_le (inv_nonneg.mpr (abs_nonneg _))
        _ = |x| ^ 2 := by field_simp [abs_ne_zero.mpr hx]
        _ = x ^ 2 := sq_abs x
  · have hev : posCube =ᶠ[𝓝 t] fun x ↦ x ^ 3 :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hgt) fun x hx ↦
        posCube_nonneg_arg (le_of_lt hx)
    rw [max_eq_right hgt.le]
    have hd : HasDerivAt (fun x : ℝ ↦ x ^ 3) (3 * t ^ 2) t := by
      convert hasDerivAt_pow 3 t using 1
    exact hd.congr_of_eventuallyEq hev

theorem hasDerivAt_three_max_sq (t : ℝ) :
    HasDerivAt (fun x ↦ 3 * (max 0 x) ^ 2) (6 * max 0 t) t := by
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · have hev : (fun x ↦ 3 * (max 0 x) ^ 2) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (isOpen_Iio.mem_nhds hlt) fun x hx ↦ by
        simp [max_eq_left (le_of_lt hx)]
    rw [max_eq_left hlt.le, mul_zero]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · simp only [le_refl, max_eq_left, mul_zero]
    rw [hasDerivAt_iff_tendsto]
    refine squeeze_zero_norm (fun x ↦ ?_) (by
      simpa using ((continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.const_mul 3))
    rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))]
    by_cases hx : x = 0
    · subst hx; simp
    · have hx_abs : |max 0 x| ≤ |x| := abs_le.mpr ⟨by linarith [le_max_left 0 x, abs_nonneg x],
        max_le (abs_nonneg _) (le_abs_self x)⟩
      have hm : ‖3 * (max 0 x) ^ 2 - 3 * (max 0 0) ^ 2 - (x - 0) • (0 : ℝ)‖ ≤ 3 * |x| ^ 2 := by
        simp only [max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
          sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, Nat.abs_ofNat, abs_pow]
        gcongr
      calc ‖x - 0‖⁻¹ * ‖3 * (max 0 x) ^ 2 - 3 * (max 0 0) ^ 2 - (x - 0) • (0 : ℝ)‖
          ≤ |x|⁻¹ * (3 * |x| ^ 2) := by
            have hn : ‖x - 0‖ = |x| := by simp [Real.norm_eq_abs]
            rw [hn]
            exact mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr (abs_nonneg _))
        _ = 3 * |x| := by field_simp [abs_ne_zero.mpr hx]
  · have hev : (fun x ↦ 3 * (max 0 x) ^ 2) =ᶠ[𝓝 t] fun x ↦ 3 * x ^ 2 :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hgt) fun x hx ↦ by
        simp [max_eq_right (le_of_lt hx)]
    rw [max_eq_right hgt.le]
    have hd : HasDerivAt (fun x : ℝ ↦ 3 * x ^ 2) (6 * t) t := by
      convert (hasDerivAt_pow 2 t).const_mul 3 using 1; ring
    exact hd.congr_of_eventuallyEq hev

/-- Centered uniform cubic B-spline `B₃(x)` supported on `[-2, 2]`. -/
noncomputable def b3 (x : ℝ) : ℝ :=
  (posCube (x + 2) - 4 * posCube (x + 1) + 6 * posCube x - 4 * posCube (x - 1) +
    posCube (x - 2)) / 6

/-- First derivative `B₃'(x)`. -/
noncomputable def b3d (x : ℝ) : ℝ :=
  (3 * (max 0 (x + 2)) ^ 2 - 12 * (max 0 (x + 1)) ^ 2 + 18 * (max 0 x) ^ 2 -
    12 * (max 0 (x - 1)) ^ 2 + 3 * (max 0 (x - 2)) ^ 2) / 6

/-- Second derivative `B₃''(x)`. -/
def b3dd (x : ℝ) : ℝ :=
  max 0 (x + 2) - 4 * max 0 (x + 1) + 6 * max 0 x - 4 * max 0 (x - 1) + max 0 (x - 2)

theorem b3_def (x : ℝ) :
    b3 x = (posCube (x + 2) - 4 * posCube (x + 1) + 6 * posCube x - 4 * posCube (x - 1) +
      posCube (x - 2)) / 6 := by
  rfl

theorem b3d_def (x : ℝ) :
    b3d x = (3 * (max 0 (x + 2)) ^ 2 - 12 * (max 0 (x + 1)) ^ 2 + 18 * (max 0 x) ^ 2 -
      12 * (max 0 (x - 1)) ^ 2 + 3 * (max 0 (x - 2)) ^ 2) / 6 := by
  rfl

theorem b3dd_def (x : ℝ) :
    b3dd x = max 0 (x + 2) - 4 * max 0 (x + 1) + 6 * max 0 x - 4 * max 0 (x - 1) +
      max 0 (x - 2) := by
  rfl

theorem hasDerivAt_b3 (x : ℝ) : HasDerivAt b3 (b3d x) x := by
  have h2 := (hasDerivAt_posCube (x + 2)).comp x ((hasDerivAt_id x).add_const 2)
  have h1 := (hasDerivAt_posCube (x + 1)).comp x ((hasDerivAt_id x).add_const 1)
  have h0 := hasDerivAt_posCube x
  have hm1 := (hasDerivAt_posCube (x - 1)).comp x ((hasDerivAt_id x).sub_const 1)
  have hm2 := (hasDerivAt_posCube (x - 2)).comp x ((hasDerivAt_id x).sub_const 2)
  have hall := ((((h2.sub (h1.const_mul 4)).add (h0.const_mul 6)).sub
    (hm1.const_mul 4)).add hm2).div_const 6
  have hfn : (fun y ↦ (((((posCube ∘ fun z ↦ id z + 2) - fun z ↦
      4 * (posCube ∘ fun w ↦ id w + 1) z) + fun z ↦ 6 * posCube z) - fun z ↦
      4 * (posCube ∘ fun w ↦ id w - 1) z) + posCube ∘ fun w ↦ id w - 2) y / 6) = b3 := by
    ext y; simp [b3]
  rw [hfn] at hall
  convert hall using 1
  simp only [b3d]; ring

theorem hasDerivAt_b3d (x : ℝ) : HasDerivAt b3d (b3dd x) x := by
  have hsq : ∀ t, HasDerivAt threeMaxSq (6 * max 0 t) t := hasDerivAt_three_max_sq
  have h2 := (hsq (x + 2)).comp x ((hasDerivAt_id x).add_const 2)
  have h1 := (hsq (x + 1)).comp x ((hasDerivAt_id x).add_const 1)
  have h0 := hsq x
  have hm1 := (hsq (x - 1)).comp x ((hasDerivAt_id x).sub_const 1)
  have hm2 := (hsq (x - 2)).comp x ((hasDerivAt_id x).sub_const 2)
  have hall := ((((h2.sub (h1.const_mul 4)).add (h0.const_mul 6)).sub
    (hm1.const_mul 4)).add hm2).div_const 6
  have hfn : (fun y ↦ (((((threeMaxSq ∘ fun z ↦ id z + 2) - fun z ↦
      4 * (threeMaxSq ∘ fun w ↦ id w + 1) z) + fun z ↦ 6 * threeMaxSq z) - fun z ↦
      4 * (threeMaxSq ∘ fun w ↦ id w - 1) z) + threeMaxSq ∘ fun w ↦ id w - 2) y / 6) = b3d := by
    ext y; simp only [Pi.sub_apply, Pi.add_apply, Function.comp_apply, id_eq, threeMaxSq, b3d]; ring
  rw [hfn] at hall
  convert hall using 1
  simp only [b3dd]; ring

@[continuity, fun_prop]
theorem continuous_b3dd : Continuous b3dd := by
  unfold b3dd; fun_prop

theorem b3_eq_zero_of_abs_ge_two {x : ℝ} (hx : 2 ≤ |x|) : b3 x = 0 := by
  rcases le_abs.mp hx with hge | hneg
  · simp only [b3, posCube_nonneg_arg (by linarith : 0 ≤ x + 2),
      posCube_nonneg_arg (by linarith : 0 ≤ x + 1), posCube_nonneg_arg (by linarith : 0 ≤ x),
      posCube_nonneg_arg (by linarith : 0 ≤ x - 1), posCube_nonneg_arg (by linarith : 0 ≤ x - 2)]
    ring
  · have hle : x ≤ -2 := by linarith
    simp only [b3, posCube_nonpos (by linarith : x + 2 ≤ 0),
      posCube_nonpos (by linarith : x + 1 ≤ 0), posCube_nonpos (by linarith : x ≤ 0),
      posCube_nonpos (by linarith : x - 1 ≤ 0), posCube_nonpos (by linarith : x - 2 ≤ 0)]
    ring

theorem b3d_eq_zero_of_abs_ge_two {x : ℝ} (hx : 2 ≤ |x|) : b3d x = 0 := by
  rcases le_abs.mp hx with hge | hneg
  · simp only [b3d, max_eq_right (by linarith : 0 ≤ x + 2),
      max_eq_right (by linarith : 0 ≤ x + 1), max_eq_right (by linarith : 0 ≤ x),
      max_eq_right (by linarith : 0 ≤ x - 1), max_eq_right (by linarith : 0 ≤ x - 2)]
    ring
  · have hle : x ≤ -2 := by linarith
    simp only [b3d, max_eq_left (by linarith : x + 2 ≤ 0),
      max_eq_left (by linarith : x + 1 ≤ 0), max_eq_left (by linarith : x ≤ 0),
      max_eq_left (by linarith : x - 1 ≤ 0), max_eq_left (by linarith : x - 2 ≤ 0)]
    ring

theorem b3dd_eq_zero_of_abs_ge_two {x : ℝ} (hx : 2 ≤ |x|) : b3dd x = 0 := by
  rcases le_abs.mp hx with hge | hneg
  · simp only [b3dd, max_eq_right (by linarith : 0 ≤ x + 2),
      max_eq_right (by linarith : 0 ≤ x + 1), max_eq_right (by linarith : 0 ≤ x),
      max_eq_right (by linarith : 0 ≤ x - 1), max_eq_right (by linarith : 0 ≤ x - 2)]
    ring
  · have hle : x ≤ -2 := by linarith
    simp only [b3dd, max_eq_left (by linarith : x + 2 ≤ 0),
      max_eq_left (by linarith : x + 1 ≤ 0), max_eq_left (by linarith : x ≤ 0),
      max_eq_left (by linarith : x - 1 ≤ 0), max_eq_left (by linarith : x - 2 ≤ 0)]
    ring

theorem b3_neg (x : ℝ) : b3 (-x) = b3 x := by
  have hdiff (y : ℝ) : posCube (-y) - posCube y = -(y ^ 3) := by
    rcases le_total y 0 with hy | hy
    · rw [posCube_nonneg_arg (neg_nonneg.mpr hy), posCube_nonpos hy]; ring
    · rw [posCube_nonpos (neg_nonpos.mpr hy), posCube_nonneg_arg hy]; ring
  have h1 : b3 (-x) - b3 x =
      ((posCube (-x + 2) - posCube (x - 2)) - 4 * (posCube (-x + 1) - posCube (x - 1)) +
        6 * (posCube (-x) - posCube x) - 4 * (posCube (-x - 1) - posCube (x + 1)) +
        (posCube (-x - 2) - posCube (x + 2))) / 6 := by
    simp only [b3]; ring
  rw [← sub_eq_zero, h1]
  rw [show (-x + 2 : ℝ) = -(x - 2) by ring, show (-x + 1 : ℝ) = -(x - 1) by ring,
    show (-x - 1 : ℝ) = -(x + 1) by ring, show (-x - 2 : ℝ) = -(x + 2) by ring,
    hdiff (x - 2), hdiff (x - 1), hdiff x, hdiff (x + 1), hdiff (x + 2)]
  ring

/-- Exact cubic expressions for `b3` on each piece of `[0, 1]` shifted by `-1, 0, 1, 2`. -/
theorem b3_pieces_of_mem_Icc {ξ : ℝ} (h0 : 0 ≤ ξ) (h1 : ξ ≤ 1) :
    b3 (ξ + 1) = (1 - ξ) ^ 3 / 6 ∧
    b3 ξ = (4 - 6 * ξ ^ 2 + 3 * ξ ^ 3) / 6 ∧
    b3 (ξ - 1) = (1 + 3 * ξ + 3 * ξ ^ 2 - 3 * ξ ^ 3) / 6 ∧
    b3 (ξ - 2) = ξ ^ 3 / 6 := by
  have hb3p1 : b3 (ξ + 1) = (1 - ξ) ^ 3 / 6 := by
    simp only [b3, show ξ + 1 + 2 = ξ + 3 by ring, show ξ + 1 + 1 = ξ + 2 by ring,
      show ξ + 1 - 1 = ξ by ring, show ξ + 1 - 2 = ξ - 1 by ring,
      posCube_nonneg_arg (by linarith : 0 ≤ ξ + 3), posCube_nonneg_arg (by linarith : 0 ≤ ξ + 2),
      posCube_nonneg_arg (by linarith : 0 ≤ ξ + 1), posCube_nonneg_arg h0,
      posCube_nonpos (by linarith : ξ - 1 ≤ 0)]
    ring
  have hb3_0 : b3 ξ = (4 - 6 * ξ ^ 2 + 3 * ξ ^ 3) / 6 := by
    simp only [b3, posCube_nonneg_arg (by linarith : 0 ≤ ξ + 2),
      posCube_nonneg_arg (by linarith : 0 ≤ ξ + 1), posCube_nonneg_arg h0,
      posCube_nonpos (by linarith : ξ - 1 ≤ 0), posCube_nonpos (by linarith : ξ - 2 ≤ 0)]
    ring
  have hb3_m1 : b3 (ξ - 1) = (1 + 3 * ξ + 3 * ξ ^ 2 - 3 * ξ ^ 3) / 6 := by
    simp only [b3, show ξ - 1 + 2 = ξ + 1 by ring, show ξ - 1 + 1 = ξ by ring,
      show ξ - 1 - 1 = ξ - 2 by ring, show ξ - 1 - 2 = ξ - 3 by ring,
      posCube_nonneg_arg (by linarith : 0 ≤ ξ + 1), posCube_nonneg_arg h0,
      posCube_nonpos (by linarith : ξ - 1 ≤ 0), posCube_nonpos (by linarith : ξ - 2 ≤ 0),
      posCube_nonpos (by linarith : ξ - 3 ≤ 0)]
    ring
  have hb3_m2 : b3 (ξ - 2) = ξ ^ 3 / 6 := by
    simp only [b3, show ξ - 2 + 2 = ξ by ring, show ξ - 2 + 1 = ξ - 1 by ring,
      show ξ - 2 - 1 = ξ - 3 by ring, show ξ - 2 - 2 = ξ - 4 by ring,
      posCube_nonneg_arg h0, posCube_nonpos (by linarith : ξ - 1 ≤ 0),
      posCube_nonpos (by linarith : ξ - 2 ≤ 0), posCube_nonpos (by linarith : ξ - 3 ≤ 0),
      posCube_nonpos (by linarith : ξ - 4 ≤ 0)]
    ring
  exact ⟨hb3p1, hb3_0, hb3_m1, hb3_m2⟩

/-- Partition of unity and linear reproduction of cubic B-splines on `[k, k + 1]`. -/
theorem b3_sum_unit_and_linear {k : ℤ} {y : ℝ} (hk0 : (k : ℝ) ≤ y) (hk1 : y ≤ (k : ℝ) + 1) :
    (b3 (y - (k - 1)) + b3 (y - k) + b3 (y - (k + 1)) + b3 (y - (k + 2)) = 1) ∧
    (((k - 1 : ℤ) : ℝ) * b3 (y - (k - 1)) + (k : ℝ) * b3 (y - k) +
      ((k + 1 : ℤ) : ℝ) * b3 (y - (k + 1)) + ((k + 2 : ℤ) : ℝ) * b3 (y - (k + 2)) = y) := by
  set ξ : ℝ := y - k
  have hξ0 : 0 ≤ ξ := sub_nonneg.mpr hk0
  have hξ1 : ξ ≤ 1 := sub_le_iff_le_add'.mpr (by linarith)
  obtain ⟨hp1, h0, hm1, hm2⟩ := b3_pieces_of_mem_Icc hξ0 hξ1
  have e1 : y - ((k : ℝ) - 1) = ξ + 1 := by dsimp [ξ]; ring
  have em1 : y - ((k : ℝ) + 1) = ξ - 1 := by dsimp [ξ]; ring
  have em2 : y - ((k : ℝ) + 2) = ξ - 2 := by dsimp [ξ]; ring
  rw [e1, em1, em2, hp1, h0, hm1, hm2]
  constructor
  · ring
  · push_cast; dsimp [ξ]; ring

/-! ## Section 4: Glide-Symmetric Exponential Objectives & AdaGrad Divergence -/

private theorem glide_grad_of_u {r S : ℝ} {u gs gt : ℝ → ℝ → ℝ}
    (hgrad_u : ∀ w : EuclideanSpace ℝ (Fin 2),
      HasGradientAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ u (z.ofLp 0) (z.ofLp 1))
        (WithLp.toLp 2 ![gs (w.ofLp 0) (w.ofLp 1), gt (w.ofLp 0) (w.ofLp 1)]) w)
    (hglide : ∀ s t, u (s + S) (-t) = u s t + Real.log r) (s t : ℝ) :
    gs (s + S) (-t) = gs s t ∧ gt (s + S) (-t) = -gt s t := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearMap.mkContinuous
      { toFun := fun v ↦ WithLp.toLp 2 ![v.ofLp 0, -(v.ofLp 1)]
        map_add' := fun x y ↦ by ext i; fin_cases i <;> simp; ring
        map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }
      1 (fun v ↦ by
        dsimp only
        rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
          EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        simp [Fin.sum_univ_two])
  let sh : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![S, 0]
  let T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z ↦ L z + sh
  have hL : HasFDerivAt T L (WithLp.toLp 2 ![s, t]) := L.hasFDerivAt.add_const sh
  have hpt : T (WithLp.toLp 2 ![s, t]) = WithLp.toLp 2 ![s + S, -t] := by
    ext i; fin_cases i <;> simp [T, L, sh]
  have hu2 := (hgrad_u (WithLp.toLp 2 ![s + S, -t])).hasFDerivAt
  rw [← hpt] at hu2
  have hcomp := hu2.comp (WithLp.toLp 2 ![s, t]) hL
  have hfn : (fun z : EuclideanSpace ℝ (Fin 2) ↦ u (z.ofLp 0) (z.ofLp 1)) ∘ T =
      fun z : EuclideanSpace ℝ (Fin 2) ↦ u (z.ofLp 0) (z.ofLp 1) + Real.log r := by
    ext z
    have hT0 : (T z).ofLp 0 = z.ofLp 0 + S := by simp [T, L, sh]
    have hT1 : (T z).ofLp 1 = -(z.ofLp 1) := by simp [T, L, sh]
    simp only [Function.comp_apply, hT0, hT1, hglide]
  rw [hfn] at hcomp
  have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ u (z.ofLp 0) (z.ofLp 1) + Real.log r)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
        (WithLp.toLp 2 ![gs s t, gt s t])) (WithLp.toLp 2 ![s, t]) :=
    (hgrad_u (WithLp.toLp 2 ![s, t])).hasFDerivAt.add_const (Real.log r)
  have huniq := h1.unique hcomp
  rw [hpt] at huniq
  constructor
  · have hv := congr_arg (fun φ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) ↦
      φ (WithLp.toLp 2 ![1, 0])) huniq
    simpa [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, L] using hv.symm
  · have hv := congr_arg (fun φ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) ↦
      φ (WithLp.toLp 2 ![0, 1])) huniq
    simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, ContinuousLinearMap.comp_apply] at hv
    have hv' : gt s t = -gt (s + S) (-t) := by
      simpa [L] using hv
    linarith

theorem hasGradientAt_exp_u {C : ℝ} {u gs gt : ℝ → ℝ → ℝ}
    (hgrad_u : ∀ w : EuclideanSpace ℝ (Fin 2),
      HasGradientAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ u (z.ofLp 0) (z.ofLp 1))
        (WithLp.toLp 2 ![gs (w.ofLp 0) (w.ofLp 1), gt (w.ofLp 0) (w.ofLp 1)]) w)
    (w : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ C * Real.exp (u (z.ofLp 0) (z.ofLp 1)))
      ((C * Real.exp (u (w.ofLp 0) (w.ofLp 1))) •
        WithLp.toLp 2 ![gs (w.ofLp 0) (w.ofLp 1), gt (w.ofLp 0) (w.ofLp 1)]) w := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hu := (hgrad_u w).hasFDerivAt
  have hexp := (Real.hasDerivAt_exp (u (w.ofLp 0) (w.ofLp 1))).comp_hasFDerivAt w hu
  have hmul := hexp.const_mul C
  have hfn : (fun z ↦ C * (Real.exp ∘ fun z : EuclideanSpace ℝ (Fin 2) ↦
      u (z.ofLp 0) (z.ofLp 1)) z) =
      fun z : EuclideanSpace ℝ (Fin 2) ↦ C * Real.exp (u (z.ofLp 0) (z.ofLp 1)) := rfl
  have hder : C • Real.exp (u (w.ofLp 0) (w.ofLp 1)) •
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
        (WithLp.toLp 2 ![gs (w.ofLp 0) (w.ofLp 1), gt (w.ofLp 0) (w.ofLp 1)]) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
        ((C * Real.exp (u (w.ofLp 0) (w.ofLp 1))) •
          WithLp.toLp 2 ![gs (w.ofLp 0) (w.ofLp 1), gt (w.ofLp 0) (w.ofLp 1)]) := by
    apply ContinuousLinearMap.ext; intro v
    simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, smul_eq_mul]; ring
  rwa [hfn, hder] at hmul

/-- Trajectory divergence for AdaGrad-Norm (`ν₀ = 1`) on a `C^2` glide-symmetric exponential
objective `f(s, t) = C * exp(u s t)`. -/
theorem divergesGradNorm_glide_norm {r η₀ S t₀ a c_th s_th : ℝ}
    (hr : 1 < r) (hη₀ : 0 < η₀) (ha : 0 < a) (hc2s2 : c_th ^ 2 + s_th ^ 2 = 1)
    (hS : S = (η₀ * Real.sqrt (r ^ 2 - 1) / r) * c_th)
    (ht₀ : 2 * t₀ = (η₀ * Real.sqrt (r ^ 2 - 1) / r) * s_th)
    {u gs gt : ℝ → ℝ → ℝ}
    (hgrad_u : ∀ w : EuclideanSpace ℝ (Fin 2),
      HasGradientAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ u (z.ofLp 0) (z.ofLp 1))
        (WithLp.toLp 2 ![gs (w.ofLp 0) (w.ofLp 1), gt (w.ofLp 0) (w.ofLp 1)]) w)
    (hglide : ∀ s t, u (s + S) (-t) = u s t + Real.log r)
    (hinit_g : gs 0 (-t₀) = -a * c_th ∧ gt 0 (-t₀) = -a * s_th) :
    let C : ℝ := Real.sqrt (r ^ 2 - 1) / (a * Real.exp (u 0 (-t₀)))
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ C * Real.exp (u (w.ofLp 0) (w.ofLp 1))
    let P₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -t₀]
    IsLowerBoundedBy 0 f ∧ Differentiable ℝ f ∧
      DivergesGradNorm f (detAdaGradNormIter f η₀ P₁ 1) := by
  intro C f P₁
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hr2 : 0 < r ^ 2 - 1 := by nlinarith
  have hC_pos : 0 < C := div_pos (Real.sqrt_pos.mpr hr2) (mul_pos ha (Real.exp_pos _))
  have hflb : IsLowerBoundedBy 0 f := by
    rw [isLowerBoundedBy_iff]
    intro w; exact mul_nonneg hC_pos.le (Real.exp_pos _).le
  have hgrad_f : ∀ w, HasGradientAt f
      ((C * Real.exp (u (w.ofLp 0) (w.ofLp 1))) •
        WithLp.toLp 2 ![gs (w.ofLp 0) (w.ofLp 1), gt (w.ofLp 0) (w.ofLp 1)]) w :=
    hasGradientAt_exp_u hgrad_u
  have hf_diff : Differentiable ℝ f := fun w ↦ (hgrad_f w).differentiableAt
  have hglide_grad := glide_grad_of_u hgrad_u hglide
  let Pt : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦
    WithLp.toLp 2 ![(k : ℝ) * S, (-1 : ℝ) ^ (k + 1) * t₀]
  have hPt_zero : Pt 0 = P₁ := by
    ext i; fin_cases i <;> simp [Pt, P₁]
  have hPt_u : ∀ k : ℕ, u ((Pt k).ofLp 0) ((Pt k).ofLp 1) = u 0 (-t₀) + (k : ℝ) * Real.log r ∧
      gs ((Pt k).ofLp 0) ((Pt k).ofLp 1) = -a * c_th ∧
      gt ((Pt k).ofLp 0) ((Pt k).ofLp 1) = (-1 : ℝ) ^ (k + 1) * (a * s_th) := by
    intro k
    induction k with
    | zero =>
        simp only [Pt, Nat.cast_zero, zero_mul, zero_add, pow_one, neg_one_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        exact ⟨by ring, hinit_g.1, by rw [hinit_g.2]; ring⟩
    | succ k ih =>
        obtain ⟨ihu, ihgs, ihgt⟩ := ih
        simp only [Pt, Matrix.cons_val_zero, Matrix.cons_val_one] at ihu ihgs ihgt ⊢
        have hs_eq : ((k + 1 : ℕ) : ℝ) * S = (k : ℝ) * S + S := by push_cast; ring
        have ht_eq : (-1 : ℝ) ^ (k + 1 + 1) * t₀ = -((-1 : ℝ) ^ (k + 1) * t₀) := by
          rw [pow_succ]; ring
        rw [hs_eq, ht_eq, hglide, ihu, (hglide_grad _ _).1, (hglide_grad _ _).2, ihgs, ihgt]
        refine ⟨by push_cast; ring, rfl, ?_⟩
        rw [pow_succ]; ring
  have hPt_grad : ∀ k : ℕ, gradient f (Pt k) =
      (r ^ k * Real.sqrt (r ^ 2 - 1)) • WithLp.toLp 2 ![-c_th, (-1 : ℝ) ^ (k + 1) * s_th] := by
    intro k
    rw [(hgrad_f (Pt k)).gradient]
    obtain ⟨hu_eq, hgs_eq, ihgt_eq⟩ := hPt_u k
    have hexp_eq : C * Real.exp (u ((Pt k).ofLp 0) ((Pt k).ofLp 1)) =
        (r ^ k * Real.sqrt (r ^ 2 - 1)) / a := by
      rw [hu_eq, Real.exp_add, Real.exp_nat_mul, Real.exp_log hr_pos]
      dsimp [C]; field_simp [ha.ne', (Real.exp_pos _).ne']
    rw [hexp_eq, hgs_eq, ihgt_eq]
    ext i; fin_cases i
    · simp only [PiLp.smul_apply, smul_eq_mul]; norm_num; field_simp [ha.ne']
    · simp only [PiLp.smul_apply, smul_eq_mul]; norm_num; field_simp [ha.ne']
  have hPt_grad_norm : ∀ k : ℕ, ‖gradient f (Pt k)‖ = r ^ k * Real.sqrt (r ^ 2 - 1) := by
    intro k
    rw [hPt_grad k, norm_smul, Real.norm_of_nonneg (mul_nonneg (pow_nonneg hr_pos.le _)
      (Real.sqrt_nonneg _))]
    have hunit : ‖(WithLp.toLp 2 ![-c_th, (-1 : ℝ) ^ (k + 1) * s_th] :
        EuclideanSpace ℝ (Fin 2))‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
        Matrix.cons_val_one, neg_sq, mul_pow, ← pow_mul, show (-1 : ℝ) ^ ((k + 1) * 2) = 1 by
          rw [mul_comm, pow_mul]; norm_num, one_mul, hc2s2, Real.sqrt_one]
    rw [hunit, mul_one]
  have htraj : ∀ t : ℕ,
      detAdaGradNormIter f η₀ P₁ 1 (t + 1) = Pt t ∧
      detAdaGradNormCond f η₀ P₁ 1 t = r ^ (2 * t) := by
    intro t
    induction t with
    | zero => simp [hPt_zero]
    | succ k ih =>
        obtain ⟨ih_it, ih_cd⟩ := ih
        have hν : detAdaGradNormCond f η₀ P₁ 1 (k + 1) = r ^ (2 * (k + 1)) := by
          rw [detAdaGradNormCond_succ, ih_cd, ih_it, hPt_grad_norm k, mul_pow,
            Real.sq_sqrt hr2.le, ← pow_mul, mul_comm k 2, pow_mul]
          have hpow : r ^ (2 * (k + 1)) = (r ^ 2) ^ k * r ^ 2 := by
            rw [mul_add, mul_one, pow_add, ← pow_mul, mul_comm]
          rw [hpow]; ring
        refine ⟨?_, hν⟩
        rw [detAdaGradNormIter_succ_of_pos _ _ _ _ (by omega), ih_it, hν, hPt_grad k]
        have hsqrt : Real.sqrt (r ^ (2 * (k + 1))) = r ^ (k + 1) := by
          rw [show (2 * (k + 1) : ℕ) = (k + 1) * 2 by omega, pow_mul]
          exact Real.sqrt_sq (pow_nonneg hr_pos.le _)
        rw [hsqrt]
        ext i; fin_cases i
        · simp only [Pt, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one]
          change (k : ℝ) * S - (η₀ / r ^ (k + 1)) * (r ^ k * Real.sqrt (r ^ 2 - 1) * -c_th) =
            ((k : ℝ) + 1) * S
          have heq : (η₀ / r ^ (k + 1)) * (r ^ k * Real.sqrt (r ^ 2 - 1) * -c_th) =
              -((η₀ * Real.sqrt (r ^ 2 - 1) / r) * c_th) := by
            rw [pow_succ]; field_simp [hr_pos.ne']
          rw [heq, ← hS]; ring
        · simp only [Pt, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          change (-1 : ℝ) ^ (k + 1) * t₀ -
              (η₀ / r ^ (k + 1)) *
                (r ^ k * Real.sqrt (r ^ 2 - 1) * ((-1 : ℝ) ^ (k + 1) * s_th)) =
            (-1 : ℝ) ^ (k + 1 + 1) * t₀
          have hpow : (-1 : ℝ) ^ (k + 1 + 1) = -((-1 : ℝ) ^ (k + 1)) := by
            rw [pow_succ]; ring
          have heq : (η₀ / r ^ (k + 1)) *
              (r ^ k * Real.sqrt (r ^ 2 - 1) * ((-1 : ℝ) ^ (k + 1) * s_th)) =
              (-1 : ℝ) ^ (k + 1) * ((η₀ * Real.sqrt (r ^ 2 - 1) / r) * s_th) := by
            rw [pow_succ]; field_simp [hr_pos.ne']
          rw [heq, ← ht₀, hpow]; ring
  refine ⟨hflb, hf_diff, ?_⟩
  rw [divergesGradNorm_iff]
  have hev : ∀ t ≥ 1, ‖gradient f (detAdaGradNormIter f η₀ P₁ 1 t)‖ =
      r ^ (t - 1) * Real.sqrt (r ^ 2 - 1) := by
    intro t ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
    rw [(htraj k).1, hPt_grad_norm k, Nat.add_sub_cancel]
  have htend : Tendsto (fun t : ℕ ↦ r ^ (t - 1) * Real.sqrt (r ^ 2 - 1)) atTop atTop :=
    ((tendsto_pow_atTop_atTop_of_one_lt hr).comp (tendsto_sub_atTop_nat 1)).atTop_mul_const
      (Real.sqrt_pos.mpr hr2)
  exact htend.congr' ((eventually_ge_atTop 1).mono fun t ht ↦ (hev t ht).symm)

/-- Trajectory divergence for coordinatewise AdaGrad (`ν₀ = (1, 1)`) on a `C^2` glide-symmetric
exponential objective `f(s, t) = C * exp(u s t)` with diagonal step `(S, 2 t₀) = (A, A)`. -/
theorem divergesGradNorm_glide_coord {r η₀ A a : ℝ}
    (hr : 1 < r) (hη₀ : 0 < η₀) (ha : 0 < a)
    (hA : A = η₀ * Real.sqrt (r ^ 2 - 1) / r)
    {u gs gt : ℝ → ℝ → ℝ}
    (hgrad_u : ∀ w : EuclideanSpace ℝ (Fin 2),
      HasGradientAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ u (z.ofLp 0) (z.ofLp 1))
        (WithLp.toLp 2 ![gs (w.ofLp 0) (w.ofLp 1), gt (w.ofLp 0) (w.ofLp 1)]) w)
    (hglide : ∀ s t, u (s + A) (-t) = u s t + Real.log r)
    (hinit_g : gs 0 (-(A / 2)) = -a / Real.sqrt 2 ∧ gt 0 (-(A / 2)) = -a / Real.sqrt 2) :
    let C : ℝ := Real.sqrt (2 * (r ^ 2 - 1)) / (a * Real.exp (u 0 (-(A / 2))))
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ C * Real.exp (u (w.ofLp 0) (w.ofLp 1))
    let P₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -(A / 2)]
    let ν₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ 1)
    IsLowerBoundedBy 0 f ∧ Differentiable ℝ f ∧
      DivergesGradNorm f (detAdaGradIter f η₀ P₁ ν₀) := by
  intro C f P₁ ν₀
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hr2 : 0 < r ^ 2 - 1 := by nlinarith
  have h2r2 : 0 < 2 * (r ^ 2 - 1) := by linarith
  have hsq2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hC_pos : 0 < C := div_pos (Real.sqrt_pos.mpr h2r2) (mul_pos ha (Real.exp_pos _))
  have hflb : IsLowerBoundedBy 0 f := by
    rw [isLowerBoundedBy_iff]
    intro w; exact mul_nonneg hC_pos.le (Real.exp_pos _).le
  have hgrad_f : ∀ w, HasGradientAt f
      ((C * Real.exp (u (w.ofLp 0) (w.ofLp 1))) •
        WithLp.toLp 2 ![gs (w.ofLp 0) (w.ofLp 1), gt (w.ofLp 0) (w.ofLp 1)]) w :=
    hasGradientAt_exp_u hgrad_u
  have hf_diff : Differentiable ℝ f := fun w ↦ (hgrad_f w).differentiableAt
  have hglide_grad := glide_grad_of_u hgrad_u hglide
  let t₀ : ℝ := A / 2
  let Pt : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦
    WithLp.toLp 2 ![(k : ℝ) * A, (-1 : ℝ) ^ (k + 1) * t₀]
  have hPt_zero : Pt 0 = P₁ := by
    ext i; fin_cases i <;> simp [Pt, P₁, t₀]
  have hPt_u : ∀ k : ℕ, u ((Pt k).ofLp 0) ((Pt k).ofLp 1) = u 0 (-t₀) + (k : ℝ) * Real.log r ∧
      gs ((Pt k).ofLp 0) ((Pt k).ofLp 1) = -a / Real.sqrt 2 ∧
      gt ((Pt k).ofLp 0) ((Pt k).ofLp 1) = (-1 : ℝ) ^ (k + 1) * (a / Real.sqrt 2) := by
    intro k
    induction k with
    | zero =>
        simp only [Pt, Nat.cast_zero, zero_mul, zero_add, pow_one, neg_one_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        exact ⟨by ring, hinit_g.1, by rw [hinit_g.2]; ring⟩
    | succ k ih =>
        obtain ⟨ihu, ihgs, ihgt⟩ := ih
        simp only [Pt, Matrix.cons_val_zero, Matrix.cons_val_one] at ihu ihgs ihgt ⊢
        have hs_eq : ((k + 1 : ℕ) : ℝ) * A = (k : ℝ) * A + A := by push_cast; ring
        have ht_eq : (-1 : ℝ) ^ (k + 1 + 1) * t₀ = -((-1 : ℝ) ^ (k + 1) * t₀) := by
          rw [pow_succ]; ring
        rw [hs_eq, ht_eq, hglide, ihu, (hglide_grad _ _).1, (hglide_grad _ _).2, ihgs, ihgt]
        refine ⟨by push_cast; ring, rfl, ?_⟩
        rw [pow_succ]; ring
  have hPt_grad : ∀ k : ℕ, gradient f (Pt k) =
      (r ^ k * Real.sqrt (r ^ 2 - 1)) • WithLp.toLp 2 ![-1, (-1 : ℝ) ^ (k + 1)] := by
    intro k
    rw [(hgrad_f (Pt k)).gradient]
    obtain ⟨hu_eq, hgs_eq, ihgt_eq⟩ := hPt_u k
    have hsqrt2 : Real.sqrt (2 * (r ^ 2 - 1)) / Real.sqrt 2 = Real.sqrt (r ^ 2 - 1) := by
      rw [Real.sqrt_mul two_pos.le]; field_simp [hsq2_ne]
    have hexp_eq : C * Real.exp (u ((Pt k).ofLp 0) ((Pt k).ofLp 1)) =
        (r ^ k * Real.sqrt (2 * (r ^ 2 - 1))) / a := by
      rw [hu_eq, Real.exp_add, Real.exp_nat_mul, Real.exp_log hr_pos]
      dsimp [C, t₀]; field_simp [ha.ne', (Real.exp_pos _).ne']
    rw [hexp_eq, hgs_eq, ihgt_eq]
    ext i; fin_cases i
    · simp only [PiLp.smul_apply, smul_eq_mul]
      calc (r ^ k * Real.sqrt (2 * (r ^ 2 - 1)) / a) * (-a / Real.sqrt 2)
          = -(r ^ k * (Real.sqrt (2 * (r ^ 2 - 1)) / Real.sqrt 2)) := by
            field_simp [ha.ne', hsq2_ne]
        _ = r ^ k * Real.sqrt (r ^ 2 - 1) * -1 := by rw [hsqrt2]; ring
    · simp only [PiLp.smul_apply, smul_eq_mul]
      calc (r ^ k * Real.sqrt (2 * (r ^ 2 - 1)) / a) *
            ((-1 : ℝ) ^ (k + 1) * (a / Real.sqrt 2))
          = r ^ k * (Real.sqrt (2 * (r ^ 2 - 1)) / Real.sqrt 2) * (-1 : ℝ) ^ (k + 1) := by
            field_simp [ha.ne', hsq2_ne]
        _ = r ^ k * Real.sqrt (r ^ 2 - 1) * (-1 : ℝ) ^ (k + 1) := by rw [hsqrt2]
  have hPt_grad_norm : ∀ k : ℕ,
      ‖gradient f (Pt k)‖ = r ^ k * Real.sqrt (2 * (r ^ 2 - 1)) := by
    intro k
    rw [hPt_grad k, norm_smul, Real.norm_of_nonneg (mul_nonneg (pow_nonneg hr_pos.le _)
      (Real.sqrt_nonneg _))]
    have hunit : ‖(WithLp.toLp 2 ![-1, (-1 : ℝ) ^ (k + 1)] :
        EuclideanSpace ℝ (Fin 2))‖ = Real.sqrt 2 := by
      rw [EuclideanSpace.norm_eq]
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
        Matrix.cons_val_one, neg_sq, one_pow, ← pow_mul, show (-1 : ℝ) ^ ((k + 1) * 2) = 1 by
          rw [mul_comm, pow_mul]; norm_num]
      norm_num
    rw [hunit, mul_assoc, ← Real.sqrt_mul hr2.le, mul_comm (r ^ 2 - 1) 2]
  have htraj : ∀ t : ℕ,
      detAdaGradIter f η₀ P₁ ν₀ (t + 1) = Pt t ∧
      detAdaGradCond f η₀ P₁ ν₀ t = WithLp.toLp 2 (fun _ ↦ r ^ (2 * t)) := by
    intro t
    induction t with
    | zero => simp [hPt_zero, ν₀]
    | succ k ih =>
        obtain ⟨ih_it, ih_cd⟩ := ih
        have hν : detAdaGradCond f η₀ P₁ ν₀ (k + 1) =
            WithLp.toLp 2 (fun _ ↦ r ^ (2 * (k + 1))) := by
          rw [detAdaGradCond_succ, ih_cd, ih_it, hPt_grad k]
          ext i
          simp only [PiLp.add_apply, hadamardSq_ofLp, PiLp.smul_apply, smul_eq_mul]
          have hsq : ((-1 : ℝ) ^ (k + 1)) ^ 2 = 1 := by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num
          have hcoord : (r ^ k * Real.sqrt (r ^ 2 - 1) *
              (![-1, (-1 : ℝ) ^ (k + 1)] : Fin 2 → ℝ) i) ^ 2 =
              r ^ (2 * k) * (r ^ 2 - 1) := by
            fin_cases i
            · change (r ^ k * Real.sqrt (r ^ 2 - 1) * -1) ^ 2 = r ^ (2 * k) * (r ^ 2 - 1)
              rw [mul_neg, mul_one, neg_sq, mul_pow, Real.sq_sqrt hr2.le, ← pow_mul, mul_comm k 2]
            · change (r ^ k * Real.sqrt (r ^ 2 - 1) * (-1 : ℝ) ^ (k + 1)) ^ 2 =
                r ^ (2 * k) * (r ^ 2 - 1)
              rw [mul_pow, mul_pow, Real.sq_sqrt hr2.le, hsq, mul_one, ← pow_mul, mul_comm k 2]
          rw [hcoord]
          have hpow : r ^ (2 * (k + 1)) = r ^ (2 * k) * r ^ 2 := by
            rw [mul_add, mul_one, pow_add]
          rw [hpow]; ring
        refine ⟨?_, hν⟩
        rw [detAdaGradIter_succ_of_pos _ _ _ _ (by omega), ih_it, hν, hPt_grad k]
        have hsqrt : Real.sqrt (r ^ (2 * (k + 1))) = r ^ (k + 1) := by
          rw [show (2 * (k + 1) : ℕ) = (k + 1) * 2 by omega, pow_mul]
          exact Real.sqrt_sq (pow_nonneg hr_pos.le _)
        ext i; fin_cases i
        · simp only [Pt, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hadamardMul_ofLp,
            hadamardInvSqrt_ofLp, Nat.cast_add, Nat.cast_one]
          rw [hsqrt]
          change (k : ℝ) * A -
              η₀ * (1 / r ^ (k + 1) * (r ^ k * Real.sqrt (r ^ 2 - 1) * -1)) =
            ((k : ℝ) + 1) * A
          have heq : η₀ * (1 / r ^ (k + 1) * (r ^ k * Real.sqrt (r ^ 2 - 1) * -1)) = -A := by
            rw [hA, pow_succ]; field_simp [hr_pos.ne']
          rw [heq]; ring
        · simp only [Pt, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hadamardMul_ofLp,
            hadamardInvSqrt_ofLp]
          rw [hsqrt]
          change (-1 : ℝ) ^ (k + 1) * t₀ -
              η₀ * (1 / r ^ (k + 1) * (r ^ k * Real.sqrt (r ^ 2 - 1) * (-1 : ℝ) ^ (k + 1))) =
            (-1 : ℝ) ^ (k + 1 + 1) * t₀
          have hpow : (-1 : ℝ) ^ (k + 1 + 1) = -((-1 : ℝ) ^ (k + 1)) := by
            rw [pow_succ]; ring
          have heq : η₀ * (1 / r ^ (k + 1) *
              (r ^ k * Real.sqrt (r ^ 2 - 1) * (-1 : ℝ) ^ (k + 1))) =
              (-1 : ℝ) ^ (k + 1) * A := by
            rw [hA, pow_succ]; field_simp [hr_pos.ne']
          rw [heq, hpow]; dsimp [t₀]; ring
  refine ⟨hflb, hf_diff, ?_⟩
  rw [divergesGradNorm_iff]
  have hev : ∀ t ≥ 1, ‖gradient f (detAdaGradIter f η₀ P₁ ν₀ t)‖ =
      r ^ (t - 1) * Real.sqrt (2 * (r ^ 2 - 1)) := by
    intro t ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
    rw [(htraj k).1, hPt_grad_norm k, Nat.add_sub_cancel]
  have htend : Tendsto (fun t : ℕ ↦ r ^ (t - 1) * Real.sqrt (2 * (r ^ 2 - 1))) atTop atTop :=
    ((tendsto_pow_atTop_atTop_of_one_lt hr).comp (tendsto_sub_atTop_nat 1)).atTop_mul_const
      (Real.sqrt_pos.mpr h2r2)
  exact htend.congr' ((eventually_ge_atTop 1).mono fun t ht ↦ (hev t ht).symm)

end Papers.arxiv_2305_18471
