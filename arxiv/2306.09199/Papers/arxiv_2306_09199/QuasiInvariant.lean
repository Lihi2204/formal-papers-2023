module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Albi, Federica Ferrarese, Claudia
   Totzeck, "Kinetic based optimization enhanced by genetic dynamics", arXiv:2306.09199 (v1),
   https://arxiv.org/abs/2306.09199v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_09199.Model
public import Mathlib.Analysis.Calculus.Taylor

/-!
# Quasi-Invariant Boltzmann Collision Operator and Leader Scaling Limit

This module formalizes the first half of the quasi-invariant Boltzmann collision limit in Section 3
of Giacomo Albi, Federica Ferrarese, and Claudia Totzeck, *Kinetic based optimization enhanced by
genetic dynamics* (`arXiv:2306.09199v1`):

1. **Weak Boltzmann collision operator and quasi-invariant scaling**: `weakCollisionPair`,
   `weakCollisionPair_follower_follower`, and `quasiInvariantParams`.
2. **Taylor remainder bounds and pointwise quasi-invariant limits**: global second-order bound
   `norm_taylor_sub_fderiv_le`, mean-value bound `norm_sub_le_of_norm_fderiv_le`, pointwise leader
   generator limit `tendsto_quasiInvariant_leader_pointwise`, and symmetrized pointwise
   follower–leader generator limit `tendsto_quasiInvariant_follower_symm_pointwise`.
3. **Weak quasi-invariant leader limit**: `tendsto_weakCollisionPair_leader` via dominated
   convergence.

## Main declarations

- `Papers.arxiv_2306_09199.weakCollisionPair`,
  `Papers.arxiv_2306_09199.weakCollisionPair_follower_follower`,
  `Papers.arxiv_2306_09199.quasiInvariantParams`: weak binary collision pairing and
  quasi-invariant scaling map.
- `Papers.arxiv_2306_09199.norm_taylor_sub_fderiv_le`,
  `Papers.arxiv_2306_09199.norm_sub_le_of_norm_fderiv_le`: Fréchet mean-value and second-order
  Taylor remainder estimates.
- `Papers.arxiv_2306_09199.tendsto_quasiInvariant_leader_pointwise`,
  `Papers.arxiv_2306_09199.tendsto_quasiInvariant_follower_symm_pointwise`,
  `Papers.arxiv_2306_09199.tendsto_weakCollisionPair_leader`: pointwise and weak `ε → 0⁺`
  quasi-invariant limits.

## Source correspondence

- Equations `(\ref{eq:boltz_lin})`–`(\ref{eq:boltz_strong_lead_foll})`
  (`AFT_arxiv.tex`, Section 3).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2306_09199

/-! ### Weak Boltzmann collision operator and quasi-invariant limit -/

/-- Weak binary collision pairing `η ∫_{ℝ^{2d}} (φ(x') - φ(x)) f_λ(x) f_{λ_*}(x_*) dx dx_*`
for a test function `φ` and fixed noise vector `ξ`. -/
noncomputable def weakCollisionPair {d : ℕ} (η : ℝ) (kind : DiffusionKind)
    (ν_F ν_L σ_F : ℝ) (xHat : EuclideanSpace ℝ (Fin d))
    (f_lam f_lamStar : EuclideanSpace ℝ (Fin d) → ℝ) (lam lamStar : Fin 2)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  η * ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
    (φ (gkboBinaryStep kind ν_F ν_L σ_F xHat p.1 p.2 ξ lam lamStar).1 - φ p.1) *
      f_lam p.1 * f_lamStar p.2 ∂(volume.prod volume)

/-- Follower–follower collisions produce zero weak collision contribution
(`λ = 0`, `λ_* = 0`). -/
@[simp]
theorem weakCollisionPair_follower_follower {d : ℕ} (η : ℝ) (kind : DiffusionKind)
    (ν_F ν_L σ_F : ℝ) (xHat : EuclideanSpace ℝ (Fin d))
    (f₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    weakCollisionPair η kind ν_F ν_L σ_F xHat f₀ f₀ 0 0 φ ξ = 0 := by
  simp [weakCollisionPair]

/-- Quasi-invariant scaling
`(ν_F, ν_L, σ_F, η) ↦ ((ν_F/ρ₁)ε, (ν_L/ρ₁)ε, (σ_F/√ρ₁)√ε, ε⁻¹)`. -/
noncomputable def quasiInvariantParams (ε ρ₁ ν_F ν_L σ_F : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  ((ν_F / ρ₁) * ε, (ν_L / ρ₁) * ε, (σ_F / Real.sqrt ρ₁) * Real.sqrt ε, ε⁻¹)

/-- Second-order Taylor expansion bound for a `C^2` test function `φ` with globally bounded
second Fréchet derivative `‖fderiv ℝ (fderiv ℝ φ) z‖ ≤ M₂`:
`‖φ(x + h) - φ(x) - fderiv ℝ φ x h‖ ≤ M₂ * ‖h‖ ^ 2`. -/
theorem norm_taylor_sub_fderiv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} {M₂ : ℝ} (hM₂ : 0 ≤ M₂)
    (hdiff₁ : Differentiable ℝ φ)
    (hdiff₂ : Differentiable ℝ (fderiv ℝ φ))
    (hbound₂ : ∀ z : E, ‖fderiv ℝ (fderiv ℝ φ) z‖ ≤ M₂)
    (x h : E) :
    ‖φ (x + h) - φ x - fderiv ℝ φ x h‖ ≤ M₂ * ‖h‖ ^ 2 := by
  let g : ℝ → ℝ := fun t ↦ φ (x + t • h)
  have hg_deriv (t : ℝ) : HasDerivAt g (fderiv ℝ φ (x + t • h) h) t := by
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • h) h t := by
      simpa using ((hasDerivAt_id t).smul_const h).const_add x
    exact (hdiff₁ (x + t • h)).hasFDerivAt.comp_hasDerivAt t hline
  have hg'_bound (t : ℝ) :
      ‖fderiv ℝ φ (x + t • h) h - fderiv ℝ φ x h‖ ≤ (M₂ * ‖h‖ ^ 2) * |t| := by
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s : ℝ ↦ fderiv ℝ φ (x + s • h) h)
      (f' := fun s : ℝ ↦ fderiv ℝ (fderiv ℝ φ) (x + s • h) h h)
      (C := M₂ * ‖h‖ ^ 2)
      (fun s _ ↦ ?_) (fun s _ ↦ ?_) (convex_Icc (min 0 t) (max 0 t))
      (Set.left_mem_Icc.mpr min_le_max) (Set.right_mem_Icc.mpr min_le_max)
    · have h0 : fderiv ℝ φ (x + (0 : ℝ) • h) h = fderiv ℝ φ x h := by simp
      rcases le_total 0 t with ht | ht
      · have hmin : min 0 t = 0 := min_eq_left ht
        have hmax : max 0 t = t := max_eq_right ht
        rw [hmin, hmax, h0] at hmv
        simpa [Real.norm_eq_abs] using hmv
      · have hmin : min 0 t = t := min_eq_right ht
        have hmax : max 0 t = 0 := max_eq_left ht
        rw [hmin, hmax, h0, norm_sub_rev] at hmv
        simpa [Real.norm_eq_abs] using hmv
    · have hline : HasFDerivAt (fun s : ℝ ↦ x + s • h)
          ((ContinuousLinearMap.id ℝ ℝ).smulRight h) s :=
        ((hasFDerivAt_id s).smul_const h).const_add x
      have hfd : HasFDerivAt (fun z : E ↦ fderiv ℝ φ z h)
          ((ContinuousLinearMap.apply ℝ ℝ h).comp (fderiv ℝ (fderiv ℝ φ) (x + s • h)))
          (x + s • h) :=
        (ContinuousLinearMap.apply ℝ ℝ h).hasFDerivAt.comp (x + s • h)
          (hdiff₂ (x + s • h)).hasFDerivAt
      refine (hfd.comp s hline).hasDerivAt.hasDerivWithinAt.congr_deriv ?_
      simp
    · have h1 : ‖fderiv ℝ (fderiv ℝ φ) (x + s • h) h h‖ ≤
          ‖fderiv ℝ (fderiv ℝ φ) (x + s • h) h‖ * ‖h‖ :=
        ContinuousLinearMap.le_opNorm _ h
      have h2 : ‖fderiv ℝ (fderiv ℝ φ) (x + s • h) h‖ ≤
          ‖fderiv ℝ (fderiv ℝ φ) (x + s • h)‖ * ‖h‖ :=
        ContinuousLinearMap.le_opNorm _ h
      have h3 : ‖fderiv ℝ (fderiv ℝ φ) (x + s • h)‖ ≤ M₂ := hbound₂ (x + s • h)
      nlinarith [norm_nonneg h]
  have hrem := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t : ℝ ↦ g t - t * fderiv ℝ φ x h)
    (f' := fun t : ℝ ↦ fderiv ℝ φ (x + t • h) h - fderiv ℝ φ x h)
    (C := M₂ * ‖h‖ ^ 2)
    (fun t _ ↦ by
      refine ((hg_deriv t).sub
        ((hasDerivAt_id t).mul_const (fderiv ℝ φ x h))).hasDerivWithinAt.congr_deriv ?_
      simp)
    (fun t ht ↦ ?_) (convex_Icc (0 : ℝ) 1)
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  · have hsub_eq :
        g 1 - 1 * fderiv ℝ φ x h - (g 0 - 0 * fderiv ℝ φ x h) =
          φ (x + h) - φ x - fderiv ℝ φ x h := by
      dsimp [g]
      simp only [one_smul, zero_smul, add_zero, one_mul, zero_mul, sub_zero]
      ring
    rw [hsub_eq] at hrem
    simpa using hrem
  · have ht0 : 0 ≤ t := ht.1
    have ht1 : t ≤ 1 := ht.2
    calc
      ‖fderiv ℝ φ (x + t • h) h - fderiv ℝ φ x h‖
        ≤ (M₂ * ‖h‖ ^ 2) * |t| := hg'_bound t
      _ = (M₂ * ‖h‖ ^ 2) * t := by rw [abs_of_nonneg ht0]
      _ ≤ (M₂ * ‖h‖ ^ 2) * 1 := mul_le_mul_of_nonneg_left ht1 (by positivity)
      _ = M₂ * ‖h‖ ^ 2 := mul_one _

/-- Pointwise quasi-invariant leader generator limit: as `ε → 0⁺`,
`ε⁻¹ (φ(x + (ν_L / ρ₁) ε (xHat - x)) - φ(x)) → (ν_L / ρ₁) fderiv ℝ φ x (xHat - x)`. -/
theorem tendsto_quasiInvariant_leader_pointwise {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : Differentiable ℝ φ)
    (ν_L ρ₁ : ℝ) (xHat x : EuclideanSpace ℝ (Fin d)) :
    Tendsto
      (fun ε : ℝ ↦ ε⁻¹ * (φ (x + ((ν_L / ρ₁) * ε) • (xHat - x)) - φ x))
      (𝓝[>] 0) (𝓝 ((ν_L / ρ₁) * fderiv ℝ φ x (xHat - x))) := by
  let v : EuclideanSpace ℝ (Fin d) := (ν_L / ρ₁) • (xHat - x)
  have hline : HasDerivAt (fun ε : ℝ ↦ x + ε • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hcomp : HasDerivAt (fun ε : ℝ ↦ φ (x + ε • v)) (fderiv ℝ φ x v) 0 := by
    have h0 : x + (0 : ℝ) • v = x := by simp
    have hd0 : HasFDerivAt φ (fderiv ℝ φ x) (x + (0 : ℝ) • v) := by
      rw [h0]
      exact (hφ x).hasFDerivAt
    exact hd0.comp_hasDerivAt 0 hline
  have hsl :
      Tendsto (fun ε : ℝ ↦ ε⁻¹ * (φ (x + ε • v) - φ x)) (𝓝[>] 0) (𝓝 (fderiv ℝ φ x v)) := by
    have hd := hcomp.tendsto_slope_zero_right
    simpa [slope_def_field, div_eq_inv_mul] using hd
  have hrew :
      (fun ε : ℝ ↦ ε⁻¹ * (φ (x + ((ν_L / ρ₁) * ε) • (xHat - x)) - φ x)) =
        fun ε : ℝ ↦ ε⁻¹ * (φ (x + ε • v) - φ x) := by
    funext ε
    dsimp only [v]
    rw [mul_comm (ν_L / ρ₁) ε, mul_smul]
  rw [hrew]
  have hval : fderiv ℝ φ x v = (ν_L / ρ₁) * fderiv ℝ φ x (xHat - x) := by
    dsimp only [v]
    rw [map_smul, smul_eq_mul]
  rwa [hval] at hsl

/-- Mean value inequality `‖φ y - φ x‖ ≤ M₁ ‖y - x‖` for a Fréchet-differentiable scalar
function `φ : E → ℝ` with `‖fderiv ℝ φ z‖ ≤ M₁`. -/
lemma norm_sub_le_of_norm_fderiv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} {M₁ : ℝ} (hφ₁ : Differentiable ℝ φ)
    (hbound₁ : ∀ z : E, ‖fderiv ℝ φ z‖ ≤ M₁) (x y : E) :
    ‖φ y - φ x‖ ≤ M₁ * ‖y - x‖ := by
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t : ℝ ↦ φ (x + t • (y - x)))
    (f' := fun t : ℝ ↦ fderiv ℝ φ (x + t • (y - x)) (y - x))
    (C := M₁ * ‖y - x‖)
    (fun t _ ↦ ((hφ₁ (x + t • (y - x))).hasFDerivAt.comp_hasDerivAt t
      (by simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x)).hasDerivWithinAt)
    (fun t _ ↦ (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hbound₁ _) (norm_nonneg _)))
    (convex_Icc (0 : ℝ) 1)
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  simpa using hmv

/-- Local Peano second-order Taylor remainder bound for a `C^2` test function `φ` whose
second Fréchet derivative is continuous at `x`: for every `η > 0`, there is `δ > 0` such that
`‖φ(x + h) - φ(x) - Dφ(x) h - (1/2) D^2φ(x)(h, h)‖ ≤ η ‖h‖^2` whenever `‖h‖ < δ`. -/
private lemma norm_taylor_second_remainder_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} (hdiff₁ : Differentiable ℝ φ) (hdiff₂ : Differentiable ℝ (fderiv ℝ φ))
    (hcont₂ : Continuous (fderiv ℝ (fderiv ℝ φ))) (x : E) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ h : E, ‖h‖ < δ →
      ‖φ (x + h) - φ x - fderiv ℝ φ x h -
        (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ φ) x h h‖ ≤ η * ‖h‖ ^ 2 := by
  have hopen : IsOpen {z : E | ‖fderiv ℝ (fderiv ℝ φ) z - fderiv ℝ (fderiv ℝ φ) x‖ < η} :=
    isOpen_lt (hcont₂.sub continuous_const).norm continuous_const
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen x (by simpa using hη)
  refine ⟨δ, hδ_pos, fun h hh ↦ ?_⟩
  let B := fderiv ℝ (fderiv ℝ φ) x
  have hseg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖fderiv ℝ (fderiv ℝ φ) (x + t • h) h h - B h h‖ ≤ η * ‖h‖ ^ 2 := by
    have hdist : dist (x + t • h) x < δ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg h)).trans_lt (by simpa using hh)
    have hη' : ‖fderiv ℝ (fderiv ℝ φ) (x + t • h) - B‖ ≤ η := (hball hdist).le
    have hop1 : ‖(fderiv ℝ (fderiv ℝ φ) (x + t • h) - B) h h‖ ≤
        ‖(fderiv ℝ (fderiv ℝ φ) (x + t • h) - B) h‖ * ‖h‖ := ContinuousLinearMap.le_opNorm _ h
    have hop2 : ‖(fderiv ℝ (fderiv ℝ φ) (x + t • h) - B) h‖ ≤
        ‖fderiv ℝ (fderiv ℝ φ) (x + t • h) - B‖ * ‖h‖ := ContinuousLinearMap.le_opNorm _ h
    rw [show fderiv ℝ (fderiv ℝ φ) (x + t • h) h h - B h h =
      (fderiv ℝ (fderiv ℝ φ) (x + t • h) - B) h h from rfl]
    nlinarith [norm_nonneg h]
  let g₁ : ℝ → ℝ := fun t ↦ fderiv ℝ φ (x + t • h) h - fderiv ℝ φ x h - t * B h h
  have hg₁_deriv (t : ℝ) : HasDerivAt g₁ (fderiv ℝ (fderiv ℝ φ) (x + t • h) h h - B h h) t := by
    have hline : HasFDerivAt (fun s : ℝ ↦ x + s • h)
        ((ContinuousLinearMap.id ℝ ℝ).smulRight h) t :=
      ((hasFDerivAt_id t).smul_const h).const_add x
    have hfd : HasFDerivAt (fun z : E ↦ fderiv ℝ φ z h)
        ((ContinuousLinearMap.apply ℝ ℝ h).comp (fderiv ℝ (fderiv ℝ φ) (x + t • h)))
        (x + t • h) :=
      (ContinuousLinearMap.apply ℝ ℝ h).hasFDerivAt.comp (x + t • h)
        (hdiff₂ (x + t • h)).hasFDerivAt
    have hd1 : HasDerivAt (fun s : ℝ ↦ fderiv ℝ φ (x + s • h) h)
        (fderiv ℝ (fderiv ℝ φ) (x + t • h) h h) t := by
      refine (hfd.comp t hline).hasDerivAt.congr_deriv ?_; simp
    have hd2 : HasDerivAt (fun s : ℝ ↦ fderiv ℝ φ x h + s * B h h) (B h h) t := by
      simpa using ((hasDerivAt_id t).mul_const (B h h)).const_add (fderiv ℝ φ x h)
    rw [show g₁ = fun s : ℝ ↦ fderiv ℝ φ (x + s • h) h - (fderiv ℝ φ x h + s * B h h) from
      funext fun s ↦ by dsimp only [g₁]; ring]
    exact hd1.sub hd2
  have hg₁_bound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖g₁ t‖ ≤ η * ‖h‖ ^ 2 := by
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := g₁) (f' := fun s : ℝ ↦ fderiv ℝ (fderiv ℝ φ) (x + s • h) h h - B h h)
      (C := η * ‖h‖ ^ 2) (fun s _ ↦ (hg₁_deriv s).hasDerivWithinAt)
      hseg (convex_Icc (0 : ℝ) 1) (Set.left_mem_Icc.mpr zero_le_one) ht
    have hg₁_zero : g₁ 0 = 0 := by simp [g₁]
    simp only [hg₁_zero, sub_zero, Real.norm_eq_abs, abs_of_nonneg ht.1] at hmv
    exact hmv.trans ((mul_le_mul_of_nonneg_left ht.2 (by positivity)).trans_eq (mul_one _))
  let g₀ : ℝ → ℝ := fun t ↦ φ (x + t • h) - φ x - t * fderiv ℝ φ x h - (t ^ 2 / 2) * B h h
  have hg₀_deriv (t : ℝ) : HasDerivAt g₀ (g₁ t) t := by
    have hd0 : HasDerivAt (fun s : ℝ ↦ φ (x + s • h)) (fderiv ℝ φ (x + t • h) h) t :=
      (hdiff₁ (x + t • h)).hasFDerivAt.comp_hasDerivAt t
        (by simpa using ((hasDerivAt_id t).smul_const h).const_add x)
    have hd1 : HasDerivAt (fun s : ℝ ↦ φ x + s * fderiv ℝ φ x h) (fderiv ℝ φ x h) t := by
      simpa using ((hasDerivAt_id t).mul_const (fderiv ℝ φ x h)).const_add (φ x)
    have hd2 : HasDerivAt (fun s : ℝ ↦ (s ^ 2 / 2) * B h h) (t * B h h) t := by
      have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      exact ((hpow.div_const 2).mul_const (B h h)).congr_deriv (by ring)
    rw [show g₀ = fun s : ℝ ↦ (φ (x + s • h) - (φ x +
      s * fderiv ℝ φ x h)) - (s ^ 2 / 2) * B h h from
      funext fun s ↦ by dsimp only [g₀]; ring]
    exact (hd0.sub hd1).sub hd2
  have hmv₀ := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := g₀) (f' := g₁) (C := η * ‖h‖ ^ 2) (fun s _ ↦ (hg₀_deriv s).hasDerivWithinAt)
    hg₁_bound (convex_Icc (0 : ℝ) 1)
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  have hg₀_zero : g₀ 0 = 0 := by simp [g₀]
  have hg₀_one : g₀ 1 = φ (x + h) - φ x - fderiv ℝ φ x h - (1 / 2 : ℝ) * B h h := by
    dsimp only [g₀]; simp only [one_smul, one_mul, one_pow]
  simp only [hg₀_zero, hg₀_one, sub_zero, norm_one, mul_one] at hmv₀
  exact hmv₀

/-- Pointwise quasi-invariant follower–leader generator limit (`λ = 0`, `λ_* = 1`): under `±ξ`
symmetrization, the odd `√ε` diffusion terms cancel and the scaled binary increment converges
as `ε → 0⁺` to the directional drift plus second-order diffusion pairing. -/
theorem tendsto_quasiInvariant_follower_symm_pointwise {d : ℕ} (kind : DiffusionKind)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ₁ : Differentiable ℝ φ) (hφ₂ : Differentiable ℝ (fderiv ℝ φ))
    (hcont₂ : Continuous (fderiv ℝ (fderiv ℝ φ)))
    {ρ₁ : ℝ} (hρ₁ : 0 < ρ₁) (ν_F ν_L σ_F : ℝ)
    (xHat x xStar ξ : EuclideanSpace ℝ (Fin d)) :
    Tendsto
      (fun ε : ℝ ↦
        (1 / 2 : ℝ) *
          (ε⁻¹ * (φ (gkboBinaryStep kind ((ν_F / ρ₁) * ε) ((ν_L / ρ₁) * ε)
              ((σ_F / Real.sqrt ρ₁) * Real.sqrt ε) xHat x xStar ξ 0 1).1 - φ x) +
            ε⁻¹ * (φ (gkboBinaryStep kind ((ν_F / ρ₁) * ε) ((ν_L / ρ₁) * ε)
              ((σ_F / Real.sqrt ρ₁) * Real.sqrt ε) xHat x xStar (-ξ) 0 1).1 - φ x)))
      (𝓝[>] 0)
      (𝓝 ((ν_F / ρ₁) * fderiv ℝ φ x (xStar - x) +
        (σ_F ^ 2 / (2 * ρ₁)) *
          fderiv ℝ (fderiv ℝ φ) x
            (WithLp.toLp 2 (diffusionMatrix kind (xHat - x) *ᵥ ξ.ofLp))
            (WithLp.toLp 2 (diffusionMatrix kind (xHat - x) *ᵥ ξ.ofLp)))) := by
  let E := EuclideanSpace ℝ (Fin d)
  let u : E := (ν_F / ρ₁) • (xStar - x)
  let v : E := WithLp.toLp 2 (diffusionMatrix kind (xHat - x) *ᵥ ξ.ofLp)
  let w : E := (σ_F / Real.sqrt ρ₁) • v
  let B := fderiv ℝ (fderiv ℝ φ) x
  let hp : ℝ → EuclideanSpace ℝ (Fin d) := fun ε ↦ ε • u + Real.sqrt ε • w
  let hm : ℝ → EuclideanSpace ℝ (Fin d) := fun ε ↦ ε • u - Real.sqrt ε • w
  let Rp : ℝ → ℝ := fun ε ↦
    φ (x + hp ε) - φ x - fderiv ℝ φ x (hp ε) - (1 / 2 : ℝ) * B (hp ε) (hp ε)
  let Rm : ℝ → ℝ := fun ε ↦
    φ (x + hm ε) - φ x - fderiv ℝ φ x (hm ε) - (1 / 2 : ℝ) * B (hm ε) (hm ε)
  let L : ℝ := (ν_F / ρ₁) * fderiv ℝ φ x (xStar - x) + (σ_F ^ 2 / (2 * ρ₁)) * B v v
  have hsqrt_ρ₁ : Real.sqrt ρ₁ ^ 2 = ρ₁ := Real.sq_sqrt hρ₁.le
  have hstep_p (ε : ℝ) :
      (gkboBinaryStep kind ((ν_F / ρ₁) * ε) ((ν_L / ρ₁) * ε)
        ((σ_F / Real.sqrt ρ₁) * Real.sqrt ε) xHat x xStar ξ 0 1).1 = x + hp ε := by
    rw [gkboBinaryStep_follower_leader]
    dsimp only [hp, u, w, v]
    rw [mul_comm (ν_F / ρ₁) ε, mul_comm (σ_F / Real.sqrt ρ₁) (Real.sqrt ε), mul_smul, mul_smul,
      add_assoc]
  have hstep_m (ε : ℝ) :
      (gkboBinaryStep kind ((ν_F / ρ₁) * ε) ((ν_L / ρ₁) * ε)
        ((σ_F / Real.sqrt ρ₁) * Real.sqrt ε) xHat x xStar (-ξ) 0 1).1 = x + hm ε := by
    rw [gkboBinaryStep_follower_leader]
    have hneg_v :
        WithLp.toLp 2 (diffusionMatrix kind (xHat - x) *ᵥ (-ξ).ofLp) = -v := by
      dsimp only [v]
      rw [WithLp.ofLp_neg, Matrix.mulVec_neg, WithLp.toLp_neg]
    rw [hneg_v, smul_neg]
    dsimp only [hm, u, w]
    rw [mul_comm (ν_F / ρ₁) ε, mul_comm (σ_F / Real.sqrt ρ₁) (Real.sqrt ε), mul_smul, mul_smul]
    abel
  have hdecomp :
      ∀ᶠ ε : ℝ in 𝓝[>] 0,
        (1 / 2 : ℝ) *
            (ε⁻¹ * (φ (gkboBinaryStep kind ((ν_F / ρ₁) * ε) ((ν_L / ρ₁) * ε)
                ((σ_F / Real.sqrt ρ₁) * Real.sqrt ε) xHat x xStar ξ 0 1).1 - φ x) +
              ε⁻¹ * (φ (gkboBinaryStep kind ((ν_F / ρ₁) * ε) ((ν_L / ρ₁) * ε)
                ((σ_F / Real.sqrt ρ₁) * Real.sqrt ε) xHat x xStar (-ξ) 0 1).1 - φ x)) =
          L + (1 / 2 : ℝ) * ε * B u u + (1 / 2 : ℝ) * ε⁻¹ * (Rp ε + Rm ε) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [hstep_p ε, hstep_m ε]
    have hsq_ε : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
    have hlin_sum : fderiv ℝ φ x (hp ε) + fderiv ℝ φ x (hm ε) = 2 * ε * fderiv ℝ φ x u := by
      dsimp only [hp, hm]
      rw [map_add, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      ring
    have hquad_sum :
        B (hp ε) (hp ε) + B (hm ε) (hm ε) = 2 * ε ^ 2 * B u u + 2 * ε * B w w := by
      dsimp only [hp, hm]
      simp only [map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply, smul_eq_mul]
      ring_nf
      rw [hsq_ε]
      ring
    have hBu : fderiv ℝ φ x u = (ν_F / ρ₁) * fderiv ℝ φ x (xStar - x) := by
      dsimp only [u]; rw [map_smul, smul_eq_mul]
    have hBw : B w w = (σ_F ^ 2 / ρ₁) * B v v := by
      dsimp only [w]
      simp only [map_smul, smul_apply, smul_eq_mul]
      calc
        (σ_F / Real.sqrt ρ₁) * ((σ_F / Real.sqrt ρ₁) * B v v)
          = (σ_F ^ 2 / Real.sqrt ρ₁ ^ 2) * B v v := by ring
        _ = (σ_F ^ 2 / ρ₁) * B v v := by rw [hsqrt_ρ₁]
    have hφp :
        φ (x + hp ε) - φ x = fderiv ℝ φ x (hp ε) + (1 / 2 : ℝ) * B (hp ε) (hp ε) + Rp ε := by
      dsimp only [Rp]; ring
    have hφm :
        φ (x + hm ε) - φ x = fderiv ℝ φ x (hm ε) + (1 / 2 : ℝ) * B (hm ε) (hm ε) + Rm ε := by
      dsimp only [Rm]; ring
    rw [hφp, hφm]
    have hcomb :
        (1 / 2 : ℝ) *
            (ε⁻¹ * (fderiv ℝ φ x (hp ε) + (1 / 2 : ℝ) * B (hp ε) (hp ε) + Rp ε) +
              ε⁻¹ * (fderiv ℝ φ x (hm ε) + (1 / 2 : ℝ) * B (hm ε) (hm ε) + Rm ε)) =
          (1 / 2 : ℝ) * ε⁻¹ * (fderiv ℝ φ x (hp ε) + fderiv ℝ φ x (hm ε)) +
            (1 / 4 : ℝ) * ε⁻¹ * (B (hp ε) (hp ε) + B (hm ε) (hm ε)) +
            (1 / 2 : ℝ) * ε⁻¹ * (Rp ε + Rm ε) := by
      ring
    rw [hcomb, hlin_sum, hquad_sum, hBu, hBw]
    dsimp only [L]
    have hc1 : (1 / 2 : ℝ) * ε⁻¹ * (2 * ε * ((ν_F / ρ₁) * fderiv ℝ φ x (xStar - x))) =
        (ν_F / ρ₁) * fderiv ℝ φ x (xStar - x) := by
      field_simp [hε.ne']
    have hc2 :
        (1 / 4 : ℝ) * ε⁻¹ * (2 * ε ^ 2 * B u u + 2 * ε * ((σ_F ^ 2 / ρ₁) * B v v)) =
          (σ_F ^ 2 / (2 * ρ₁)) * B v v + (1 / 2 : ℝ) * ε * B u u := by
      field_simp [hε.ne', hρ₁.ne']; ring
    rw [hc1, hc2]; ring
  rw [tendsto_congr' hdecomp]
  have hsqrt_tendsto : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto Real.sqrt (𝓝 0) (𝓝 0) := by
      convert (Real.continuous_sqrt.tendsto 0) using 1
      simp
    exact h0.mono_left nhdsWithin_le_nhds
  have hid_tendsto : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
    continuous_id.continuousAt.mono_left nhdsWithin_le_nhds
  have hhp_tendsto : Tendsto hp (𝓝[>] 0) (𝓝 0) := by
    simpa [hp] using (hid_tendsto.smul_const u).add (hsqrt_tendsto.smul_const w)
  have hhm_tendsto : Tendsto hm (𝓝[>] 0) (𝓝 0) := by
    simpa [hm] using (hid_tendsto.smul_const u).sub (hsqrt_tendsto.smul_const w)
  have hquad_u_tendsto : Tendsto (fun ε : ℝ ↦ L + (1 / 2 : ℝ) * ε * B u u) (𝓝[>] 0) (𝓝 L) := by
    have hcont : Continuous (fun ε : ℝ ↦ L + (1 / 2 : ℝ) * ε * B u u) := by fun_prop
    have h0 : Tendsto (fun ε : ℝ ↦ L + (1 / 2 : ℝ) * ε * B u u) (𝓝 0) (𝓝 L) := by
      simpa using hcont.tendsto 0
    exact h0.mono_left nhdsWithin_le_nhds
  have hrem_tendsto :
      Tendsto (fun ε : ℝ ↦ (1 / 2 : ℝ) * ε⁻¹ * (Rp ε + Rm ε)) (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro τ hτ
    let C : ℝ := (‖u‖ + ‖w‖) ^ 2 + 1
    have hC_pos : 0 < C := by positivity
    let η : ℝ := τ / C
    have hη_pos : 0 < η := div_pos hτ hC_pos
    obtain ⟨δ, hδ_pos, hpeano⟩ := norm_taylor_second_remainder_le hφ₁ hφ₂ hcont₂ x hη_pos
    have hhp_ball : ∀ᶠ ε : ℝ in 𝓝[>] 0, ‖hp ε‖ < δ := by
      have := Metric.tendsto_nhds.mp hhp_tendsto δ hδ_pos
      filter_upwards [this] with ε hε; simpa using hε
    have hhm_ball : ∀ᶠ ε : ℝ in 𝓝[>] 0, ‖hm ε‖ < δ := by
      have := Metric.tendsto_nhds.mp hhm_tendsto δ hδ_pos
      filter_upwards [this] with ε hε; simpa using hε
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hhp_ball, hhm_ball]
      with ε ⟨hε0, hε1⟩ hhpδ hhmδ
    have hsqrt_le : ε ≤ Real.sqrt ε := by
      calc
        ε = Real.sqrt ε * Real.sqrt ε := (Real.mul_self_sqrt hε0.le).symm
        _ ≤ 1 * Real.sqrt ε :=
              mul_le_mul_of_nonneg_right (Real.sqrt_le_one.mpr hε1.le) (Real.sqrt_nonneg ε)
        _ = Real.sqrt ε := one_mul _
    have hstep_sq (z : E) (hz : ‖z‖ ≤ ‖ε • u‖ + ‖Real.sqrt ε • w‖) :
        ‖z‖ ^ 2 ≤ ε * (‖u‖ + ‖w‖) ^ 2 := by
      have hn : ‖z‖ ≤ Real.sqrt ε * (‖u‖ + ‖w‖) := by
        calc
          ‖z‖ ≤ ‖ε • u‖ + ‖Real.sqrt ε • w‖ := hz
          _ = ε * ‖u‖ + Real.sqrt ε * ‖w‖ := by
                simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hε0,
                  abs_of_nonneg (Real.sqrt_nonneg ε)]
          _ ≤ Real.sqrt ε * ‖u‖ + Real.sqrt ε * ‖w‖ :=
                add_le_add_left (mul_le_mul_of_nonneg_right hsqrt_le (norm_nonneg u)) _
          _ = Real.sqrt ε * (‖u‖ + ‖w‖) := by ring
      calc
        ‖z‖ ^ 2 ≤ (Real.sqrt ε * (‖u‖ + ‖w‖)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
        _ = Real.sqrt ε ^ 2 * (‖u‖ + ‖w‖) ^ 2 := by ring
        _ = ε * (‖u‖ + ‖w‖) ^ 2 := by rw [Real.sq_sqrt hε0.le]
    have hRp : ‖Rp ε‖ ≤ η * (ε * (‖u‖ + ‖w‖) ^ 2) :=
      (hpeano (hp ε) hhpδ).trans
        (mul_le_mul_of_nonneg_left (hstep_sq (hp ε) (norm_add_le _ _)) hη_pos.le)
    have hRm : ‖Rm ε‖ ≤ η * (ε * (‖u‖ + ‖w‖) ^ 2) :=
      (hpeano (hm ε) hhmδ).trans
        (mul_le_mul_of_nonneg_left (hstep_sq (hm ε) (norm_sub_le _ _)) hη_pos.le)
    rw [dist_zero_right, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos (inv_pos.mpr hε0)]
    have hsum_abs : |Rp ε + Rm ε| ≤ 2 * (η * (ε * (‖u‖ + ‖w‖) ^ 2)) := by
      rw [Real.norm_eq_abs] at hRp hRm
      exact (abs_add_le _ _).trans (by linarith)
    calc
      (1 / 2 : ℝ) * ε⁻¹ * |Rp ε + Rm ε|
        ≤ (1 / 2 : ℝ) * ε⁻¹ * (2 * (η * (ε * (‖u‖ + ‖w‖) ^ 2))) :=
            mul_le_mul_of_nonneg_left hsum_abs (by positivity)
      _ = η * (‖u‖ + ‖w‖) ^ 2 := by field_simp [hε0.ne']
      _ < η * C := mul_lt_mul_of_pos_left (by dsimp only [C]; linarith) hη_pos
      _ = τ := div_mul_cancel₀ τ hC_pos.ne'
  simpa [L, v] using hquad_u_tendsto.add hrem_tendsto

/-- Weak Boltzmann quasi-invariant leader limit (`λ = 1`, any `λ_* ∈ {0, 1}`): as `ε → 0⁺`,
`weakCollisionPair ε⁻¹ ... 1 lamStar φ ξ` converges by dominated convergence to
`(ν_L / ρ₁) ∫_{ℝ^{2d}} Dφ(x)(xHat - x) f_λ(x) f_{λ_*}(x_*) dx dx_*`. -/
theorem tendsto_weakCollisionPair_leader {d : ℕ} (kind : DiffusionKind)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {M₁ : ℝ}
    (hφ₁ : Differentiable ℝ φ)
    (hbound₁ : ∀ z : EuclideanSpace ℝ (Fin d), ‖fderiv ℝ φ z‖ ≤ M₁)
    (ν_F ν_L ρ₁ σ_F : ℝ) (xHat : EuclideanSpace ℝ (Fin d))
    {f_lam f_lamStar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_int : Integrable f_lam volume)
    (hfStar_int : Integrable f_lamStar volume)
    (hf_m1 : Integrable (fun x ↦ ‖x‖ * |f_lam x|) volume)
    (lamStar : Fin 2) (ξ : EuclideanSpace ℝ (Fin d)) :
    Tendsto
      (fun ε : ℝ ↦
        weakCollisionPair ε⁻¹ kind ((ν_F / ρ₁) * ε) ((ν_L / ρ₁) * ε)
          ((σ_F / Real.sqrt ρ₁) * Real.sqrt ε) xHat f_lam f_lamStar 1 lamStar φ ξ)
      (𝓝[>] 0)
      (𝓝 ((ν_L / ρ₁) *
        ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          fderiv ℝ φ p.1 (xHat - p.1) * f_lam p.1 * f_lamStar p.2 ∂(volume.prod volume))) := by
  let E := EuclideanSpace ℝ (Fin d)
  let F : ℝ → E × E → ℝ := fun ε p ↦
    ε⁻¹ * (φ (p.1 + ((ν_L / ρ₁) * ε) • (xHat - p.1)) - φ p.1) * f_lam p.1 * f_lamStar p.2
  let Flim : E × E → ℝ := fun p ↦
    (ν_L / ρ₁) * fderiv ℝ φ p.1 (xHat - p.1) * f_lam p.1 * f_lamStar p.2
  have hM₁_nn : 0 ≤ M₁ := (norm_nonneg (fderiv ℝ φ 0)).trans (hbound₁ 0)
  let bound : E × E → ℝ := fun p ↦
    (M₁ * |ν_L / ρ₁| * (‖xHat‖ + ‖p.1‖) * |f_lam p.1|) * |f_lamStar p.2|
  have hrew :
      (fun ε : ℝ ↦
        weakCollisionPair ε⁻¹ kind ((ν_F / ρ₁) * ε) ((ν_L / ρ₁) * ε)
          ((σ_F / Real.sqrt ρ₁) * Real.sqrt ε) xHat f_lam f_lamStar 1 lamStar φ ξ) =
        fun ε : ℝ ↦ ∫ p : E × E, F ε p ∂(volume.prod volume) := by
    funext ε
    dsimp only [weakCollisionPair, F]
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    simp only [gkboBinaryStep_leader]
    ring
  rw [hrew]
  have hmeas : ∀ᶠ ε : ℝ in 𝓝[>] 0, AEStronglyMeasurable (F ε) (volume.prod volume) := by
    refine Eventually.of_forall fun ε ↦ ?_
    have hcont : Continuous (fun p : E × E ↦
        ε⁻¹ * (φ (p.1 + ((ν_L / ρ₁) * ε) • (xHat - p.1)) - φ p.1)) := by
      have hφc := hφ₁.continuous
      fun_prop
    have hprod : AEStronglyMeasurable (fun p : E × E ↦ f_lam p.1 * f_lamStar p.2)
        (volume.prod volume) :=
      hf_int.aestronglyMeasurable.comp_fst.mul hfStar_int.aestronglyMeasurable.comp_snd
    rw [show F ε = fun p : E × E ↦
        (ε⁻¹ * (φ (p.1 + ((ν_L / ρ₁) * ε) • (xHat - p.1)) - φ p.1)) *
          (f_lam p.1 * f_lamStar p.2) from funext fun p ↦ by dsimp only [F]; ring]
    exact hcont.aestronglyMeasurable.mul hprod
  have hdom : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ᵐ p : E × E ∂(volume.prod volume), ‖F ε p‖ ≤ bound p := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    refine ae_of_all _ fun p ↦ ?_
    have hmv : ‖φ (p.1 + ((ν_L / ρ₁) * ε) • (xHat - p.1)) - φ p.1‖ ≤
        M₁ * ‖((ν_L / ρ₁) * ε) • (xHat - p.1)‖ := by
      simpa using norm_sub_le_of_norm_fderiv_le hφ₁ hbound₁ p.1
        (p.1 + ((ν_L / ρ₁) * ε) • (xHat - p.1))
    have hstep_norm :
        ‖((ν_L / ρ₁) * ε) • (xHat - p.1)‖ ≤ |ν_L / ρ₁| * ε * (‖xHat‖ + ‖p.1‖) := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hε]
      exact mul_le_mul_of_nonneg_left (norm_sub_le xHat p.1) (by positivity)
    dsimp only [F, bound]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hε)]
    have h1 : ε⁻¹ * |φ (p.1 + ((ν_L / ρ₁) * ε) • (xHat - p.1)) - φ p.1| ≤
        M₁ * |ν_L / ρ₁| * (‖xHat‖ + ‖p.1‖) := by
      calc
        ε⁻¹ * |φ (p.1 + ((ν_L / ρ₁) * ε) • (xHat - p.1)) - φ p.1|
          ≤ ε⁻¹ * (M₁ * (|ν_L / ρ₁| * ε * (‖xHat‖ + ‖p.1‖))) :=
              mul_le_mul_of_nonneg_left (hmv.trans (mul_le_mul_of_nonneg_left hstep_norm hM₁_nn))
                (inv_nonneg.mpr hε.le)
        _ = M₁ * |ν_L / ρ₁| * (‖xHat‖ + ‖p.1‖) := by field_simp [hε.ne']
    calc
      ε⁻¹ * |φ (p.1 + ((ν_L / ρ₁) * ε) • (xHat - p.1)) - φ p.1| * |f_lam p.1| * |f_lamStar p.2|
        ≤ (M₁ * |ν_L / ρ₁| * (‖xHat‖ + ‖p.1‖)) * |f_lam p.1| * |f_lamStar p.2| :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)) (abs_nonneg _)
      _ = (M₁ * |ν_L / ρ₁| * (‖xHat‖ + ‖p.1‖) * |f_lam p.1|) * |f_lamStar p.2| := by ring
  have hbound_int : Integrable bound (volume.prod volume) := by
    have h1 :
        Integrable (fun x : E ↦ M₁ * |ν_L / ρ₁| * (‖xHat‖ + ‖x‖) * |f_lam x|) volume := by
      rw [show (fun x : E ↦ M₁ * |ν_L / ρ₁| * (‖xHat‖ + ‖x‖) * |f_lam x|) =
          fun x : E ↦
            (M₁ * |ν_L / ρ₁| * ‖xHat‖) * |f_lam x| + (M₁ * |ν_L / ρ₁|) * (‖x‖ * |f_lam x|) from
        funext fun x ↦ by ring]
      exact (hf_int.norm.const_mul _).add (hf_m1.const_mul _)
    exact h1.mul_prod hfStar_int.norm
  have hlim : ∀ᵐ p : E × E ∂(volume.prod volume),
    Tendsto (fun ε : ℝ ↦ F ε p) (𝓝[>] 0) (𝓝 (Flim p)) := by
    refine ae_of_all _ fun p ↦ ?_
    have hpt := tendsto_quasiInvariant_leader_pointwise hφ₁ ν_L ρ₁ xHat p.1
    simpa [F, Flim, mul_assoc] using (hpt.mul_const (f_lam p.1 * f_lamStar p.2))
  have hdct := tendsto_integral_filter_of_dominated_convergence bound hmeas hdom hbound_int hlim
  have hint_pull :
      ∫ p : E × E, Flim p ∂(volume.prod volume) =
        (ν_L / ρ₁) *
          ∫ p : E × E, fderiv ℝ φ p.1 (xHat -
            p.1) * f_lam p.1 * f_lamStar p.2 ∂(volume.prod volume) := by
    rw [show Flim = fun p : E × E ↦
        (ν_L / ρ₁) * (fderiv ℝ φ p.1 (xHat - p.1) * f_lam p.1 * f_lamStar p.2) from
      funext fun p ↦ by dsimp only [Flim]; ring, integral_const_mul]
  rwa [hint_pull] at hdct

end Papers.arxiv_2306_09199
