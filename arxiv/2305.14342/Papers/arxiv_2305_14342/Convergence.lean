module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong Liu, Zhiyuan Li, David Hall, Percy
   Liang, Tengyu Ma, "Sophia: A Scalable Stochastic Second-order Optimizer for Language Model
   Pre-training", arXiv:2305.14342 (v1), https://arxiv.org/abs/2305.14342v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2305_14342.MirrorODE

import PaperLib.Optimization.SelfConcordant.MatrixBounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Instances.Matrix

/-!
# Clipped-Newton Descent, Two-Phase Dynamics, and Global Convex Convergence for Sophia

Formalizes the assumption-generality bridges, clipped-decrement suboptimality bound, one-step
clipped-Newton descent lemma, unclipped local second phase, and global iteration complexity of
deterministic Sophia on strictly convex objectives from *Sophia: A Scalable Stochastic Second-order
Optimizer for Language Model Pre-training* (`arXiv:2305.14342v1`), under standard Lean axioms.

## Main declarations

* `tendsto_loss_cocompact_atTop_of_strictConvexOn`, `hasSophiaMinPD_of_multLipschitz`:
  coercivity from strict convexity alone and positive definiteness at `θstar` under
  multiplicative Hessian continuity.
* `small_decrement_imply_small_loss`, `small_decrement_imply_small_loss_special`:
  suboptimality bounds from a small clipped Newton decrement.
* `sophia_descent_lemma`: one-step loss decrease of the eigenspace-clipped Newton update.
* `sophia_second_phase_convex`: local transition to unclipped damped Newton steps and exponential
  loss contraction.
* `sophia_convex_convergence`, `sophia_convex_main`: condition-number-free two-phase global
  iteration complexity of deterministic Sophia.

## Source correspondence

* `appendix.tex`: `tendsto_loss_cocompact_atTop_of_strictConvexOn`,
  `small_decrement_imply_small_loss`, `small_decrement_imply_small_loss_special`,
  `sophia_descent_lemma`, `sophia_second_phase_convex`.
* `theoretical_analysis.tex`:
  `hasSophiaMinPD_of_multLipschitz`, `sophia_convex_convergence`, `sophia_convex_main`.

## Formalization Notes

* `appendix.tex` (`\label{lem:2nd_phase_convex}`, lines 376–394):
  the local second-phase transition requires `0 < η ≤ 1` and `ρ ≤ R / √2` in addition to
  `η * ρ ≤ R / √d` (counterexamples formalized in `Papers/arxiv_2305_14342/ErrataWitnesses.lean`).
-/

public section

noncomputable section

open Filter InnerProductSpace Matrix MeasureTheory Metric Set Unitary
open scoped BigOperators MatrixOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2305_14342

private abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Orthogonal Eigendecomposition and Analytic Helpers -/

section EigenHelpers

private lemma dotProduct_self_eq_norm_sq {d : ℕ} (v : Vec d) : v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]

private lemma abs_ofLp_le_norm {d : ℕ} (z : Vec d) (i : Fin d) : |z.ofLp i| ≤ ‖z‖ := by
  refine (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, ← Real.norm_eq_abs]
  exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖z.ofLp j‖) (Finset.mem_univ i)

private lemma sum_mul_piSingle_sq {d : ℕ} (f : Fin d → ℝ) (i : Fin d) :
    ∑ x : Fin d, f x * (Pi.single (M := fun _ : Fin d ↦ ℝ) i 1 x) ^ 2 = f i := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma norm_toLp_piSingle_one {d : ℕ} (i : Fin d) :
    ‖WithLp.toLp 2 (Pi.single (M := fun _ : Fin d ↦ ℝ) i 1)‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, one_pow]
  simpa only [one_mul] using sum_mul_piSingle_sq (fun _ ↦ (1 : ℝ)) i

private lemma norm_toLp_transpose_mulVec {d : ℕ} {V : Matrix (Fin d) (Fin d) ℝ}
    (horth : V * Vᵀ = 1) (u : Fin d → ℝ) :
    ‖WithLp.toLp 2 (Vᵀ *ᵥ u)‖ = ‖WithLp.toLp 2 u‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← dotProduct_self_eq_norm_sq, ← dotProduct_self_eq_norm_sq, WithLp.ofLp_toLp,
    WithLp.ofLp_toLp, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec,
    horth, Matrix.one_mulVec]

private lemma norm_toLp_mulVec {d : ℕ} {V : Matrix (Fin d) (Fin d) ℝ}
    (hVtV : Vᵀ * V = 1) (u : Fin d → ℝ) :
    ‖WithLp.toLp 2 (V *ᵥ u)‖ = ‖WithLp.toLp 2 u‖ := by
  simpa only [Matrix.transpose_transpose] using
    norm_toLp_transpose_mulVec (V := Vᵀ) (by simpa only [Matrix.transpose_transpose] using hVtV) u

private lemma quadForm_of_isEigenDecomp {d : ℕ} {A V : Matrix (Fin d) (Fin d) ℝ} {σ : Fin d → ℝ}
    (hdec : IsEigenDecomp A V σ) (x : Fin d → ℝ) :
    x ⬝ᵥ (A *ᵥ x) = ∑ i : Fin d, σ i * ((V *ᵥ x) i) ^ 2 := by
  have hmul : A *ᵥ x = Vᵀ *ᵥ (Matrix.diagonal σ *ᵥ (V *ᵥ x)) := by
    rw [hdec.decomp]; simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
  rw [hmul, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.mulVec_diagonal]; ring

private lemma mulVec_of_isEigenDecomp {d : ℕ} {A V : Matrix (Fin d) (Fin d) ℝ} {σ : Fin d → ℝ}
    (hdec : IsEigenDecomp A V σ) (x : Fin d → ℝ) (i : Fin d) :
    (V *ᵥ (A *ᵥ x)) i = σ i * (V *ᵥ x) i := by
  have h : V *ᵥ (A *ᵥ x) = Matrix.diagonal σ *ᵥ (V *ᵥ x) := by
    calc V *ᵥ (A *ᵥ x) = V *ᵥ (Vᵀ *ᵥ (Matrix.diagonal σ *ᵥ (V *ᵥ x))) := by
          rw [hdec.decomp]; simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
      _ = Matrix.diagonal σ *ᵥ (V *ᵥ x) := by
          rw [Matrix.mulVec_mulVec, hdec.orth, Matrix.one_mulVec]
  rw [h, Matrix.mulVec_diagonal]

private lemma isEigenDecomp_inv {d : ℕ} {A V : Matrix (Fin d) (Fin d) ℝ} {σ : Fin d → ℝ}
    (hdec : IsEigenDecomp A V σ) (hσ : ∀ i, 0 < σ i) :
    IsEigenDecomp A⁻¹ V (fun i ↦ (σ i)⁻¹) := by
  refine ⟨hdec.orth, Matrix.inv_eq_right_inv ?_⟩
  calc A * (Vᵀ * Matrix.diagonal (fun i ↦ (σ i)⁻¹) * V)
      = Vᵀ * (Matrix.diagonal σ * (V * Vᵀ) * Matrix.diagonal (fun i ↦ (σ i)⁻¹)) * V := by
          nth_rw 1 [hdec.decomp]; simp only [Matrix.mul_assoc]
    _ = Vᵀ * (1 : Matrix (Fin d) (Fin d) ℝ) * V := by
          rw [hdec.orth, Matrix.mul_one]; congr 2; ext i j; rw [Matrix.diagonal_mul_diagonal]
          by_cases hij : i = j
          · subst hij; simp [(hσ i).ne']
          · simp [hij]
    _ = 1 := by rw [Matrix.mul_one]; exact hdec.transpose_mul_self

private lemma sum_sq_le_sq_sum {d : ℕ} {a : Fin d → ℝ} (ha : ∀ i, 0 ≤ a i) :
    ∑ i : Fin d, (a i) ^ 2 ≤ (∑ i : Fin d, a i) ^ 2 := by
  rw [sq, Finset.sum_mul]; refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [sq, Finset.mul_sum]
  exact Finset.single_le_sum (fun j _ ↦ mul_nonneg (ha i) (ha j)) (Finset.mem_univ i)

private lemma sophiaDecrement_nonneg {d : ℕ} {L : Vec d → ℝ} {θ : Vec d}
    {V : Matrix (Fin d) (Fin d) ℝ} {σ : Fin d → ℝ} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hσ : ∀ i, 0 < σ i) : 0 ≤ sophiaDecrement L θ V σ ρ := by
  rw [sophiaDecrement_def]
  exact Finset.sum_nonneg fun i _ ↦
    le_min (mul_nonneg hρ (abs_nonneg _)) (mul_nonneg (inv_nonneg.mpr (hσ i).le) (sq_nonneg _))

private lemma bilinearForm_continuous {d : ℕ} (u v : Fin d → ℝ) :
    Continuous (fun M : Matrix (Fin d) (Fin d) ℝ ↦ u ⬝ᵥ (M *ᵥ v)) :=
  ({ toFun := fun M : Matrix (Fin d) (Fin d) ℝ ↦ u ⬝ᵥ (M *ᵥ v)
     map_add' := fun M₁ M₂ ↦ by rw [Matrix.add_mulVec, dotProduct_add]
     map_smul' := fun r M ↦ by rw [Matrix.smul_mulVec, dotProduct_smul, RingHom.id_apply] } :
      Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] ℝ).continuous_of_finiteDimensional

private lemma integral_one_sub_mul_add_const (a b : ℝ) :
    ∫ t in (0 : ℝ)..1, ((1 - t) * a + b) = (1 / 2 : ℝ) * a + b := by
  have hint : IntervalIntegrable (fun t : ℝ ↦ (1 - t) * a + b) volume 0 1 :=
    (((continuous_const.sub continuous_id).mul continuous_const).add
      continuous_const).intervalIntegrable 0 1
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ (s - s * s / 2) * a + s * b) ((1 - t) * a + b) t := fun t _ ↦ by
    have h1 := ((hasDerivAt_id t).sub
      (((hasDerivAt_id t).mul (hasDerivAt_id t)).div_const 2)).mul_const a
    convert h1.add ((hasDerivAt_id t).mul_const b) using 1
    · ext s; simp
    · simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]; ring

end EigenHelpers

/-! ### Assumption Generality and Equivalence Bridges -/

section AssumptionBridges

/-- Every continuous, globally strictly convex function `L : EuclideanSpace ℝ (Fin d) → ℝ` with a
global minimizer `θstar` tends to `+∞` along the cocompact filter, without assuming twice
differentiability or positive definiteness at `θstar`. -/
theorem tendsto_loss_cocompact_atTop_of_strictConvexOn {d : ℕ}
    {L : EuclideanSpace ℝ (Fin d) → ℝ} {θstar : EuclideanSpace ℝ (Fin d)}
    (hc : Continuous L) (hconv : StrictConvexOn ℝ Set.univ L)
    (hmin : IsMinOn L Set.univ θstar) :
    Filter.Tendsto L (Filter.cocompact (EuclideanSpace ℝ (Fin d))) Filter.atTop := by
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · rw [Filter.cocompact_eq_bot]; exact Filter.tendsto_bot
  · have : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
    obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := (isCompact_sphere (0 : Vec d) 1).exists_isMinOn
      (NormedSpace.sphere_nonempty.mpr zero_le_one)
      (hc.comp (continuous_const.add continuous_id)).continuousOn
    have hu₀_ne : θstar ≠ θstar + u₀ := fun h ↦ by
      have h0 : u₀ = 0 := by simpa using (congrArg (· - θstar) h).symm
      have hn := mem_sphere_zero_iff_norm.mp hu₀_mem; rw [h0, norm_zero] at hn; norm_num at hn
    let Δ : ℝ := L (θstar + u₀) - L θstar
    have hΔ_pos : 0 < Δ := by
      have hmid := hconv.2 (mem_univ θstar) (mem_univ (θstar + u₀)) hu₀_ne
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      rw [smul_eq_mul, smul_eq_mul] at hmid
      have hmin_mid : L θstar ≤ L ((1 / 2 : ℝ) • θstar + (1 / 2 : ℝ) • (θstar + u₀)) :=
        hmin (mem_univ _)
      dsimp [Δ]; linarith
    rw [Filter.tendsto_atTop]; intro M
    let K : ℝ := max (‖θstar‖ + 1) (‖θstar‖ + (M - L θstar) / Δ)
    refine Filter.mem_of_superset (isCompact_closedBall (0 : Vec d) K).compl_mem_cocompact
      fun θ hθ ↦ ?_
    rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hθ
    have hdist_ge : 1 ≤ ‖θ - θstar‖ := by
      linarith [le_max_left (‖θstar‖ + 1) (‖θstar‖ + (M - L θstar) / Δ), norm_sub_norm_le θ θstar]
    have hdist_pos : 0 < ‖θ - θstar‖ := lt_of_lt_of_le zero_lt_one hdist_ge
    let r : ℝ := ‖θ - θstar‖
    have hconv_r := hconv.convexOn.2 (mem_univ θstar) (mem_univ θ)
      (sub_nonneg.mpr (inv_le_one_of_one_le₀ hdist_ge)) (inv_nonneg.mpr hdist_pos.le)
      (sub_add_cancel 1 r⁻¹)
    rw [show (1 - r⁻¹) • θstar + r⁻¹ • θ = θstar + r⁻¹ • (θ - θstar) by module,
      smul_eq_mul, smul_eq_mul] at hconv_r
    have hsp : r⁻¹ • (θ - θstar) ∈ Metric.sphere (0 : Vec d) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hdist_pos.le)]
      exact inv_mul_cancel₀ hdist_pos.ne'
    have hmin_u : L (θstar + u₀) ≤ L (θstar + r⁻¹ • (θ - θstar)) := hu₀_min hsp
    have hstep1 : Δ ≤ r⁻¹ * (L θ - L θstar) := by dsimp [Δ]; linarith
    have hstep2 : r * Δ ≤ L θ - L θstar :=
      (mul_le_mul_of_nonneg_left hstep1 hdist_pos.le).trans_eq
        (by rw [← mul_assoc, mul_inv_cancel₀ hdist_pos.ne', one_mul])
    have hM_le : M - L θstar ≤ r * Δ := (div_mul_cancel₀ _ hΔ_pos.ne').symm.trans_le
      (mul_le_mul_of_nonneg_right
        (by linarith [le_max_right (‖θstar‖ + 1) (‖θstar‖ + (M - L θstar) / Δ),
          norm_sub_norm_le θ θstar]) hΔ_pos.le)
    change M ≤ L θ; linarith

/-- In positive dimension `d > 0`, any `C²`, strictly convex objective `L` minimized at `θstar`
that satisfies `HasHessianMultLipschitz` automatically satisfies `HasSophiaMinPD` with
`μ = λ_min(∇² L(θstar)) > 0`. -/
theorem hasSophiaMinPD_of_multLipschitz {d : ℕ} [NeZero d]
    {L : EuclideanSpace ℝ (Fin d) → ℝ} {θstar : EuclideanSpace ℝ (Fin d)} {R : ℝ}
    (hc2 : ContDiff ℝ 2 L) (hconv : StrictConvexOn ℝ Set.univ L)
    (hmin : IsMinOn L Set.univ θstar) (h2 : HasHessianMultLipschitz L R) :
    HasSophiaMinPD L θstar
      (Finset.univ.inf' Finset.univ_nonempty
        (Optimization.isHermitian_hessianMat (hc2.contDiffAt (x := θstar))).eigenvalues) := by
  let H : Matrix (Fin d) (Fin d) ℝ := Optimization.hessianMat L θstar
  let hH : H.IsHermitian := Optimization.isHermitian_hessianMat (hc2.contDiffAt (x := θstar))
  have hpsd : H.PosSemidef := Optimization.posSemidef_hessianMat hc2 hconv.convexOn θstar
  have hdet : H.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp (h2.hessian_isUnit θstar)).ne_zero
  have heig_pos : ∀ i : Fin d, 0 < hH.eigenvalues i := fun i ↦
    lt_of_le_of_ne (hpsd.eigenvalues_nonneg i) fun h0 ↦ hdet <| by
      rw [hH.det_eq_prod_eigenvalues]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [← h0])
  let V : Matrix (Fin d) (Fin d) ℝ := canonicalEigenMat H hH
  have hdec : IsEigenDecomp H V hH.eigenvalues := isEigenDecomp_canonical hH
  refine ⟨hc2, hconv, hmin, (Finset.lt_inf'_iff _).mpr (fun i _ ↦ heig_pos i), fun v ↦ ?_, ?_⟩
  · rw [quadForm_of_isEigenDecomp hdec v.ofLp]
    have hnorm : ‖v‖ ^ 2 = ∑ i : Fin d, ((V *ᵥ v.ofLp) i) ^ 2 := by
      have hn := norm_toLp_mulVec hdec.transpose_mul_self v.ofLp
      rw [WithLp.toLp_ofLp] at hn; rw [← hn, EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs, sq_abs]
    rw [hnorm, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ i)) (sq_nonneg _)
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hH.eigenvalues
    let e : Fin d → ℝ := Pi.single i₀ 1
    let v₀ : Vec d := WithLp.toLp 2 (Vᵀ *ᵥ e)
    have hVe : V *ᵥ v₀.ofLp = e := by
      dsimp [v₀]; rw [Matrix.mulVec_mulVec, hdec.orth, Matrix.one_mulVec]
    have hv₀_norm : ‖v₀‖ = 1 := by
      dsimp [v₀]; rw [norm_toLp_transpose_mulVec hdec.orth e]; exact norm_toLp_piSingle_one i₀
    refine ⟨v₀, hv₀_norm, ?_⟩
    rw [quadForm_of_isEigenDecomp hdec v₀.ofLp, hVe, sum_mul_piSingle_sq, ← hi₀]

end AssumptionBridges

/-! ### Clipped Decrement Suboptimality Bound -/

section SmallDecrement

private lemma quadForm_inv_le_of_rayleigh_ge {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} {c : ℝ}
    (hunit : IsUnit A) (hc : 0 < c) (hray : ∀ y : Vec d, c * ‖y‖ ^ 2 ≤ y.ofLp ⬝ᵥ (A *ᵥ y.ofLp))
    (u : Vec d) : u.ofLp ⬝ᵥ (A⁻¹ *ᵥ u.ofLp) ≤ c⁻¹ * ‖u‖ ^ 2 := by
  let z : Vec d := WithLp.toLp 2 (A⁻¹ *ᵥ u.ofLp)
  have hAz : A *ᵥ z.ofLp = u.ofLp := by
    dsimp [z]; rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]
  have hlow : c * ‖z‖ ^ 2 ≤ u.ofLp ⬝ᵥ z.ofLp := by
    have hr := hray z; rwa [hAz, dotProduct_comm] at hr
  have hcs : u.ofLp ⬝ᵥ z.ofLp ≤ ‖u‖ * ‖z‖ := by
    have hi := real_inner_le_norm u z
    rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at hi
  have hcq : c * (u.ofLp ⬝ᵥ z.ofLp) ≤ ‖u‖ ^ 2 := by
    rcases eq_or_lt_of_le (norm_nonneg z) with hz0 | hz_pos
    · rw [← hz0, mul_zero] at hcs
      exact (mul_nonpos_of_nonneg_of_nonpos hc.le hcs).trans (sq_nonneg _)
    · have hcz : c * ‖z‖ ≤ ‖u‖ := by nlinarith
      nlinarith [norm_nonneg u]
  exact (le_inv_mul_iff₀ hc).mpr (by simpa [z, mul_comm] using hcq)

private lemma segment_loss_sub_eq_integral {d : ℕ} {L : Vec d → ℝ} {R : ℝ}
    (hL : ContDiff ℝ 2 L) (h2 : HasHessianMultLipschitz L R) {θ w : Vec d} {x : ℝ → Vec d}
    (hx_cont : ContinuousOn x (Set.Icc 0 1)) (hx0 : x 0 = θ)
    (hgrad : ∀ t ∈ Set.Icc (0 : ℝ) 1, gradient L (x t) = gradient L θ - t • w)
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt x (-WithLp.toLp 2 ((Optimization.hessianMat L (x t))⁻¹ *ᵥ w.ofLp))
        (Set.Icc 0 1) t) :
    IntervalIntegrable
        (fun t ↦ (gradient L θ - t • w).ofLp ⬝ᵥ ((Optimization.hessianMat L (x t))⁻¹ *ᵥ w.ofLp))
        volume 0 1 ∧
      L θ - L (x 1) = ∫ t in (0 : ℝ)..1,
        (gradient L θ - t • w).ofLp ⬝ᵥ ((Optimization.hessianMat L (x t))⁻¹ *ᵥ w.ofLp) := by
  let q : ℝ → ℝ := fun t ↦
    (gradient L θ - t • w).ofLp ⬝ᵥ ((Optimization.hessianMat L (x t))⁻¹ *ᵥ w.ofLp)
  have hMinv_cont : ContinuousOn (fun t ↦ (Optimization.hessianMat L (x t))⁻¹) (Set.Icc 0 1) :=
    fun t ht ↦ by
      have hdet_ne : (Optimization.hessianMat L (x t)).det ≠ 0 :=
        ((Matrix.isUnit_iff_isUnit_det _).mp (h2.hessian_isUnit (x t))).ne_zero
      have hring : ContinuousAt (Ring.inverse : ℝ → ℝ) (Optimization.hessianMat L (x t)).det :=
        (continuousAt_id.inv₀ hdet_ne).congr
          (Filter.Eventually.of_forall fun r ↦ (Ring.inverse_eq_inv r).symm)
      exact ContinuousAt.comp_continuousWithinAt (g := Inv.inv)
        (f := fun u ↦ Optimization.hessianMat L (x u))
        (continuousAt_matrix_inv (Optimization.hessianMat L (x t)) hring)
        (ContinuousAt.comp_continuousWithinAt
          ((Optimization.continuous_hessianMat hL).continuousAt (x := x t)) (hx_cont t ht))
  have hq_cont : ContinuousOn q (Set.Icc 0 1) := by
    have hq_eq : q = fun t ↦
        (gradient L θ).ofLp ⬝ᵥ ((Optimization.hessianMat L (x t))⁻¹ *ᵥ w.ofLp) -
          t * (w.ofLp ⬝ᵥ ((Optimization.hessianMat L (x t))⁻¹ *ᵥ w.ofLp)) := by
      funext t; dsimp [q]; rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]
    rw [hq_eq]
    exact ((bilinearForm_continuous (gradient L θ).ofLp w.ofLp).comp_continuousOn hMinv_cont).sub
      (continuousOn_id.mul ((bilinearForm_continuous w.ofLp w.ofLp).comp_continuousOn hMinv_cont))
  have hq_int : IntervalIntegrable q volume 0 1 := hq_cont.intervalIntegrable_of_Icc zero_le_one
  have hLx_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (L ∘ x) (-q t) t := fun t ht ↦ by
    have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    have hcomp :=
      (hL.differentiable (by norm_num) (x t)).hasGradientAt.hasFDerivAt.comp_hasDerivAt
        t ((hderiv t ht01).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    have hval : (toDual ℝ (Vec d)) (gradient L (x t))
        (-WithLp.toLp 2 ((Optimization.hessianMat L (x t))⁻¹ *ᵥ w.ofLp)) = -q t := by
      rw [toDual_apply_apply, hgrad t ht01, inner_neg_right,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, WithLp.ofLp_toLp, dotProduct_comm]
    rwa [hval] at hcomp
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (hL.continuous.comp_continuousOn hx_cont) hLx_deriv hq_int.neg
  rw [intervalIntegral.integral_neg] at hftc
  change -∫ t in (0 : ℝ)..1, _ = L (x 1) - L (x 0) at hftc
  rw [hx0] at hftc; exact ⟨hq_int, by linarith⟩

private lemma psd_cross_dotProduct_le {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) (u v : Fin d → ℝ) :
    u ⬝ᵥ (M *ᵥ v) ≤ u ⬝ᵥ (M *ᵥ u) + (1 / 4 : ℝ) * (v ⬝ᵥ (M *ᵥ v)) := by
  have hsymm : Mᵀ = M := isHermitian_iff_isSymm.mp hM.isHermitian
  have hvu : v ⬝ᵥ (M *ᵥ u) = u ⬝ᵥ (M *ᵥ v) := by
    rw [Matrix.dotProduct_mulVec, ← hsymm, Matrix.vecMul_transpose, dotProduct_comm, hsymm]
  have hz : 0 ≤ (u - (1 / 2 : ℝ) • v) ⬝ᵥ (M *ᵥ (u - (1 / 2 : ℝ) • v)) := by
    simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg (u - (1 / 2 : ℝ) • v)
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, sub_dotProduct, sub_dotProduct,
    dotProduct_smul, dotProduct_smul, smul_dotProduct, smul_dotProduct, hvu] at hz
  simp only [smul_eq_mul] at hz; linarith

/-- Small clipped Newton decrement implies small loss suboptimality: when
`ρ ≤ R / (2 * √d)`, `Δ ≤ R * ρ * μ / 10`, and `sophiaDecrement L θ V σ ρ ≤ Δ`, the suboptimality
satisfies `L θ - L θstar ≤ Δ + 25 * Δ ^ 2 / (ρ ^ 2 * μ)`. -/
theorem small_decrement_imply_small_loss {d : ℕ} {L : EuclideanSpace ℝ (Fin d) → ℝ}
    {θstar θ : EuclideanSpace ℝ (Fin d)} {V : Matrix (Fin d) (Fin d) ℝ} {σ : Fin d → ℝ}
    {μ R ρ Δ : ℝ}
    (h1 : HasSophiaMinPD L θstar μ) (h2 : HasHessianMultLipschitz L R)
    (hdec : IsEigenDecomp (Optimization.hessianMat L θ) V σ)
    (hρ_pos : 0 < ρ) (hρ : ρ ≤ R / (2 * Real.sqrt d))
    (hΔ : Δ ≤ R * ρ * μ / 10) (hdecr : sophiaDecrement L θ V σ ρ ≤ Δ) :
    L θ - L θstar ≤ Δ + 25 * Δ ^ 2 / (ρ ^ 2 * μ) := by
  classical
  have hsqrtd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr h1.dim_pos)
  have hσ_pos : ∀ i, 0 < σ i := hdec.eigenval_pos (posDef_hessianMat_of_assumptions h1 h2 θ)
  have hdec_inv := isEigenDecomp_inv hdec hσ_pos
  have hΔ_nonneg : 0 ≤ Δ := (sophiaDecrement_nonneg hρ_pos.le hσ_pos).trans hdecr
  let gtilde : Fin d → ℝ := V *ᵥ (gradient L θ).ofLp
  let P : Fin d → Prop := fun i ↦ (σ i)⁻¹ * |gtilde i| ≤ ρ
  let wtilde : Fin d → ℝ := fun i ↦ if P i then gtilde i else 0
  let w : Vec d := WithLp.toLp 2 (Vᵀ *ᵥ wtilde)
  have hVw : V *ᵥ w.ofLp = wtilde := by
    dsimp [w]; rw [Matrix.mulVec_mulVec, hdec.orth, Matrix.one_mulVec]
  have hterm_split : ∀ i : Fin d, min (ρ * |gtilde i|) ((σ i)⁻¹ * |gtilde i| ^ 2) =
      (if P i then (σ i)⁻¹ * |gtilde i| ^ 2 else 0) + (if P i then 0 else ρ * |gtilde i|) :=
    fun i ↦ by
      by_cases hPi : P i
      · simp only [hPi, ↓reduceIte, add_zero]
        exact min_eq_right ((by ring : (σ i)⁻¹ * |gtilde i| ^ 2 =
          ((σ i)⁻¹ * |gtilde i|) * |gtilde i|).trans_le
            (mul_le_mul_of_nonneg_right hPi (abs_nonneg _)))
      · simp only [hPi, ↓reduceIte, zero_add]
        exact min_eq_left ((mul_le_mul_of_nonneg_right (lt_of_not_ge hPi).le
          (abs_nonneg _)).trans_eq (by ring))
  have hsum_split : (∑ i : Fin d, if P i then (σ i)⁻¹ * |gtilde i| ^ 2 else 0) +
      (∑ i : Fin d, if P i then 0 else ρ * |gtilde i|) ≤ Δ := by
    rw [← Finset.sum_add_distrib]
    exact (Finset.sum_congr rfl fun i _ ↦ (hterm_split i).symm).le.trans
      (by rwa [sophiaDecrement_def] at hdecr)
  have hsum1_nonneg : 0 ≤ ∑ i : Fin d, if P i then (σ i)⁻¹ * |gtilde i| ^ 2 else 0 :=
    Finset.sum_nonneg fun i _ ↦ by have := hσ_pos i; split_ifs <;> positivity
  have hsum2_nonneg : 0 ≤ ∑ i : Fin d, if P i then 0 else ρ * |gtilde i| :=
    Finset.sum_nonneg fun i _ ↦ by split_ifs <;> positivity
  have hw_quad_le : w.ofLp ⬝ᵥ ((Optimization.hessianMat L θ)⁻¹ *ᵥ w.ofLp) ≤ Δ := by
    rw [quadForm_of_isEigenDecomp hdec_inv w.ofLp, hVw]
    have heq : (∑ i : Fin d, (σ i)⁻¹ * (wtilde i) ^ 2) =
        ∑ i : Fin d, if P i then (σ i)⁻¹ * |gtilde i| ^ 2 else 0 :=
      Finset.sum_congr rfl fun i _ ↦ by dsimp [wtilde]; split_ifs <;> simp [sq_abs]
    rw [heq]; linarith
  have hgw_norm : ‖gradient L θ - w‖ ≤ Δ / ρ := by
    have hgw_eq : gradient L θ - w =
        WithLp.toLp 2 (Vᵀ *ᵥ fun i ↦ if P i then 0 else gtilde i) := by
      apply WithLp.ofLp_injective
      have hVg : Vᵀ *ᵥ gtilde = (gradient L θ).ofLp := by
        dsimp [gtilde]; rw [Matrix.mulVec_mulVec, hdec.transpose_mul_self, Matrix.one_mulVec]
      rw [WithLp.ofLp_sub, WithLp.ofLp_toLp, ← hVg]; dsimp [w]
      rw [← Matrix.mulVec_sub]; congr 1; ext i; dsimp [wtilde]; split_ifs <;> simp
    rw [hgw_eq, norm_toLp_transpose_mulVec hdec.orth]
    have hnorm_l1 : ‖WithLp.toLp 2 (fun i : Fin d ↦ if P i then (0 : ℝ) else gtilde i)‖ ≤
        ∑ i : Fin d, if P i then (0 : ℝ) else |gtilde i| := by
      refine (sq_le_sq₀ (norm_nonneg _)
        (Finset.sum_nonneg fun i _ ↦ by split_ifs <;> positivity)).mp ?_
      rw [EuclideanSpace.norm_sq_eq]
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).le.trans
        (sum_sq_le_sq_sum (a := fun i ↦ if P i then 0 else |gtilde i|)
          fun i ↦ by split_ifs <;> positivity)
      rw [WithLp.ofLp_toLp, Real.norm_eq_abs]; split_ifs <;> simp
    refine hnorm_l1.trans ((le_div_iff₀ hρ_pos).mpr ?_)
    rw [Finset.sum_mul, show (∑ i : Fin d, (if P i then (0 : ℝ) else |gtilde i|) * ρ) =
      ∑ i : Fin d, if P i then 0 else ρ * |gtilde i| from
        Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring]
    linarith
  have hw_step : ‖WithLp.toLp 2 ((Optimization.hessianMat L θ)⁻¹ *ᵥ w.ofLp)‖ ≤ R / 2 := by
    rw [← norm_toLp_mulVec hdec.transpose_mul_self ((Optimization.hessianMat L θ)⁻¹ *ᵥ w.ofLp)]
    let u_step : Vec d := WithLp.toLp 2 (V *ᵥ ((Optimization.hessianMat L θ)⁻¹ *ᵥ w.ofLp))
    have hcoord_le : ∀ i : Fin d, |u_step.ofLp i| ≤ ρ := fun i ↦ by
      dsimp [u_step]; rw [mulVec_of_isEigenDecomp hdec_inv w.ofLp i, hVw]; dsimp [wtilde]
      split_ifs with hPi
      · rwa [abs_mul, abs_of_pos (inv_pos.mpr (hσ_pos i))]
      · simp [hρ_pos.le]
    have hu_norm : ‖u_step‖ ≤ Real.sqrt d * ρ := by
      rw [← clipVec_eq_self_of_forall_abs_le hcoord_le]
      simpa using norm_clipVec_le u_step hρ_pos.le
    exact hu_norm.trans ((mul_le_mul_of_nonneg_left hρ hsqrtd_pos.le).trans_eq
      (by field_simp [hsqrtd_pos.ne']))
  obtain ⟨x, hx_cont, hx0, hball, hgrad, hderiv⟩ :=
    exists_grad_segment_curve_on_closedBall h1 h2 θ w hw_step
  have hderiv_norm : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖-WithLp.toLp 2 ((Optimization.hessianMat L (x t))⁻¹ *ᵥ w.ofLp)‖ ≤ R := fun t ht ↦ by
    rw [norm_neg]
    have hfac : WithLp.toLp 2 ((Optimization.hessianMat L (x t))⁻¹ *ᵥ w.ofLp) =
        Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
          ((Optimization.hessianMat L (x t))⁻¹ * Optimization.hessianMat L θ)
          (WithLp.toLp 2 ((Optimization.hessianMat L θ)⁻¹ *ᵥ w.ofLp)) := by
      generalize w.ofLp = u
      rw [Matrix.toEuclideanCLM_toLp]
      apply WithLp.ofLp_injective
      rw [WithLp.ofLp_toLp, WithLp.ofLp_toLp, Matrix.mulVec_mulVec, Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (h2.hessian_isUnit θ)),
        Matrix.mul_one]
    rw [hfac]
    have hlip := h2.mult_lipschitz θ (x t) (by rw [norm_sub_rev]; exact hball t ht)
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_mul hlip hw_step (norm_nonneg _) (by norm_num)).trans (by linarith))
  have hx1_dist_t : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖x t - x 1‖ ≤ R := fun t ht ↦ by
    rw [norm_sub_rev]
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hderiv_norm
      (convex_Icc 0 1) ht (right_mem_Icc.mpr zero_le_one)
    rw [Real.norm_of_nonneg (sub_nonneg.mpr ht.2)] at hmvt
    exact hmvt.trans (mul_le_of_le_one_right h2.R_pos.le (by linarith [ht.1]))
  have hgx1_eq : gradient L (x 1) = gradient L θ - w := by
    simpa using hgrad 1 (right_mem_Icc.mpr zero_le_one)
  have hgx1_le_half : ‖gradient L (x 1)‖ ≤ R * μ / 2 := by
    rw [hgx1_eq]; have : Δ / ρ ≤ R * μ / 10 := by rw [div_le_iff₀ hρ_pos]; linarith
    have : 0 < R * μ := mul_pos h2.R_pos h1.mu_pos; linarith [hgw_norm]
  have hx1_star : ‖x 1 - θstar‖ ≤ R :=
    (small_gradient_imply_small_loss h1 h2 hgx1_le_half).1.trans
      (small_gradient_imply_small_loss h1 h2 hgx1_le_half).2
  have hx1_loss : L (x 1) - L θstar ≤ Δ ^ 2 / (ρ ^ 2 * μ) := by
    have hpl := small_loss_or_gradient_imply_PL h1 h2 (Or.inr hgx1_le_half)
    rw [hgx1_eq] at hpl
    exact hpl.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hgw_norm 2)
      (inv_nonneg.mpr h1.mu_pos.le)).trans_eq (by ring))
  have hxt_rayleigh : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y : Vec d,
      (μ / 4) * ‖y‖ ^ 2 ≤ y.ofLp ⬝ᵥ (Optimization.hessianMat L (x t) *ᵥ y.ofLp) := fun t ht y ↦ by
    have htwoR : ‖x t - θstar‖ ≤ 2 * R := by
      calc ‖x t - θstar‖ = ‖(x t - x 1) + (x 1 - θstar)‖ := by abel_nf
        _ ≤ ‖x t - x 1‖ + ‖x 1 - θstar‖ := norm_add_le _ _
        _ ≤ R + R := add_le_add (hx1_dist_t t ht) hx1_star
        _ = 2 * R := by ring
    have hq1 := Matrix.dotProduct_mulVec_le_of_loewner
      (hessianMat_loewner_twoR h1 h2 htwoR) y.ofLp
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hq1
    exact (by linarith [h1.rayleigh_ge y] : (μ / 4) * ‖y‖ ^ 2 ≤
      (1 / 4 : ℝ) * (y.ofLp ⬝ᵥ (Optimization.hessianMat L θstar *ᵥ y.ofLp))).trans hq1
  have hσ_ge : ∀ i : Fin d, μ / 4 ≤ σ i := fun i ↦ by
    let e : Fin d → ℝ := Pi.single i 1
    let yi : Vec d := WithLp.toLp 2 (Vᵀ *ᵥ e)
    have hVy : V *ᵥ yi.ofLp = e := by
      dsimp [yi]; rw [Matrix.mulVec_mulVec, hdec.orth, Matrix.one_mulVec]
    have hy_norm : ‖yi‖ = 1 := by
      dsimp [yi]; rw [norm_toLp_transpose_mulVec hdec.orth e]; exact norm_toLp_piSingle_one i
    have hr := hxt_rayleigh 0 (left_mem_Icc.mpr zero_le_one) yi
    rwa [hx0, hy_norm, one_pow, mul_one, quadForm_of_isEigenDecomp hdec yi.ofLp, hVy,
      sum_mul_piSingle_sq] at hr
  rcases le_or_gt Δ (ρ ^ 2 * μ / 4) with hcase1 | hcase2
  · have hallP : ∀ i : Fin d, P i := fun i ↦ by
      by_contra hnotP
      have hgt : ρ < (σ i)⁻¹ * |gtilde i| := lt_of_not_ge hnotP
      have hgt2 : ρ * σ i < |gtilde i| := by
        have := mul_lt_mul_of_pos_left hgt (hσ_pos i)
        rwa [← mul_assoc, mul_inv_cancel₀ (hσ_pos i).ne', one_mul, mul_comm] at this
      have hgt3 : ρ * (μ / 4) < |gtilde i| :=
        (mul_le_mul_of_nonneg_left (hσ_ge i) hρ_pos.le).trans_lt hgt2
      have hterm_le : min (ρ * |gtilde i|) ((σ i)⁻¹ * |gtilde i| ^ 2) ≤ Δ :=
        (Finset.single_le_sum (f := fun j : Fin d ↦ min (ρ * |gtilde j|) ((σ j)⁻¹ * |gtilde j| ^ 2))
          (fun j _ ↦ le_min (mul_nonneg hρ_pos.le (abs_nonneg _))
            (mul_nonneg (inv_nonneg.mpr (hσ_pos j).le) (sq_nonneg _)))
          (Finset.mem_univ i)).trans (by rwa [sophiaDecrement_def] at hdecr)
      rw [hterm_split i] at hterm_le; simp only [hnotP, ↓reduceIte, zero_add] at hterm_le
      nlinarith
    have hw_eq : w = gradient L θ := by
      apply WithLp.ofLp_injective
      have hwtilde_eq : wtilde = gtilde := funext fun i ↦ by simp [wtilde, hallP i]
      dsimp [w]; rw [hwtilde_eq]
      dsimp [gtilde]; rw [Matrix.mulVec_mulVec, hdec.transpose_mul_self, Matrix.one_mulVec]
    rw [hw_eq] at hw_step hw_quad_le
    have hloss_le := (no_clipping_imply_loss_approximation h1 h2 hw_step).1.trans hw_quad_le
    have : 0 ≤ 25 * Δ ^ 2 / (ρ ^ 2 * μ) := by have := h1.mu_pos; positivity
    linarith
  · obtain ⟨hq_int, hint_eq⟩ := segment_loss_sub_eq_integral h1.contDiff h2 hx_cont hx0 hgrad hderiv
    let Q : ℝ := Δ ^ 2 / (ρ ^ 2 * μ)
    let C : ℝ := (1 / 2 : ℝ) * Δ + 4 * Q
    have hq_le : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (gradient L θ - t • w).ofLp ⬝ᵥ ((Optimization.hessianMat L (x t))⁻¹ *ᵥ w.ofLp) ≤
          (1 - t) * (2 * Δ) + C := fun t ht ↦ by
      set M : Matrix (Fin d) (Fin d) ℝ := (Optimization.hessianMat L (x t))⁻¹
      set u_diff : Fin d → ℝ := (gradient L θ - w).ofLp
      have hM_psd : M.PosSemidef := (posDef_hessianMat_of_assumptions h1 h2 (x t)).posSemidef.inv
      have hvec_decomp : (gradient L θ - t • w).ofLp = (1 - t) • w.ofLp + u_diff := by
        ext i; dsimp [u_diff]; ring
      have hwMw : w.ofLp ⬝ᵥ (M *ᵥ w.ofLp) ≤ 2 * Δ := by
        have hloew := Matrix.dotProduct_mulVec_le_of_loewner
          (hessianMat_loewner_of_norm_sub_le h1 h2 (hball t ht)).2.2 w.ofLp
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hloew; linarith
      have huMu : u_diff ⬝ᵥ (M *ᵥ u_diff) ≤ 4 * Q :=
        (quadForm_inv_le_of_rayleigh_ge (h2.hessian_isUnit (x t)) (div_pos h1.mu_pos (by norm_num))
          (hxt_rayleigh t ht) (gradient L θ - w)).trans
          ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hgw_norm 2)
            (inv_nonneg.mpr (div_nonneg h1.mu_pos.le (by norm_num)))).trans_eq (by dsimp [Q]; ring))
      have hcross := psd_cross_dotProduct_le hM_psd u_diff w.ofLp
      have h1t := mul_le_mul_of_nonneg_left hwMw (sub_nonneg.mpr ht.2)
      rw [hvec_decomp, add_dotProduct, smul_dotProduct, smul_eq_mul]; dsimp [C]; linarith
    have hrhs_int : IntervalIntegrable (fun t : ℝ ↦ (1 - t) * (2 * Δ) + C) volume 0 1 :=
      (((continuous_const.sub continuous_id).mul continuous_const).add
        continuous_const).intervalIntegrable 0 1
    have hint_mono := intervalIntegral.integral_mono_on (a := 0) (b := 1) zero_le_one
      hq_int hrhs_int hq_le
    rw [← hint_eq, integral_one_sub_mul_add_const,
      show (1 / 2 : ℝ) * (2 * Δ) = Δ by ring] at hint_mono
    have hhalfΔ : (1 / 2 : ℝ) * Δ ≤ 2 * Q := by
      dsimp [Q]; rw [← mul_div_assoc, le_div_iff₀ (mul_pos (sq_pos_of_pos hρ_pos) h1.mu_pos)]
      nlinarith
    have hQ_nonneg : 0 ≤ Q := div_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) h1.mu_pos.le)
    have hx1_Q : L (x 1) - L θstar ≤ Q := hx1_loss
    dsimp [C] at hint_mono; rw [mul_div_assoc]; change L θ - L θstar ≤ Δ + 25 * Q; linarith

/-- Specialization of `small_decrement_imply_small_loss` to `Δ = μ * ρ ^ 2 / 20`, yielding
`L θ - L θstar ≤ μ * ρ ^ 2 / 8`. -/
theorem small_decrement_imply_small_loss_special {d : ℕ} {L : EuclideanSpace ℝ (Fin d) → ℝ}
    {θstar θ : EuclideanSpace ℝ (Fin d)} {V : Matrix (Fin d) (Fin d) ℝ} {σ : Fin d → ℝ}
    {μ R ρ : ℝ}
    (h1 : HasSophiaMinPD L θstar μ) (h2 : HasHessianMultLipschitz L R)
    (hdec : IsEigenDecomp (Optimization.hessianMat L θ) V σ)
    (hρ_pos : 0 < ρ) (hρ : ρ ≤ R / (2 * Real.sqrt d))
    (hdecr : sophiaDecrement L θ V σ ρ ≤ μ * ρ ^ 2 / 20) :
    L θ - L θstar ≤ μ * ρ ^ 2 / 8 := by
  have hd1 : (1 : ℝ) ≤ Real.sqrt d := by rw [Real.one_le_sqrt]; exact_mod_cast h1.dim_pos
  have hρ_le_R : ρ ≤ R / 2 :=
    hρ.trans (div_le_div_of_nonneg_left h2.R_pos.le (by norm_num) (by linarith))
  have hΔ_cond : μ * ρ ^ 2 / 20 ≤ R * ρ * μ / 10 := by have := mul_pos h1.mu_pos hρ_pos; nlinarith
  have hmain := small_decrement_imply_small_loss h1 h2 hdec hρ_pos hρ hΔ_cond hdecr
  have hcalc : μ * ρ ^ 2 / 20 + 25 * (μ * ρ ^ 2 / 20) ^ 2 / (ρ ^ 2 * μ) =
      (9 / 80 : ℝ) * (μ * ρ ^ 2) := by field_simp [hρ_pos.ne', h1.mu_pos.ne']; ring
  rw [hcalc] at hmain
  have : 0 ≤ μ * ρ ^ 2 := mul_nonneg h1.mu_pos.le (sq_nonneg _); linarith

end SmallDecrement

/-! ### Clipped-Newton Descent Lemma -/

section DescentLemma

private lemma second_order_taylor_upper {d : ℕ} {L : Vec d → ℝ} {θstar : Vec d} {μ R : ℝ}
    (h1 : HasSophiaMinPD L θstar μ) (h2 : HasHessianMultLipschitz L R)
    (θ : Vec d) {δ : Vec d} (hδ : ‖δ‖ ≤ R) :
    L (θ + δ) - L θ ≤
      ⟪gradient L θ, δ⟫_ℝ + δ.ofLp ⬝ᵥ (Optimization.hessianMat L θ *ᵥ δ.ofLp) := by
  let ψ : ℝ → ℝ := fun t ↦ L (θ + t • δ) + (1 - t) * ⟪δ, gradient L (θ + t • δ)⟫_ℝ
  let f : ℝ → ℝ := fun t ↦
    (1 - t) * (δ.ofLp ⬝ᵥ (Optimization.hessianMat L (θ + t • δ) *ᵥ δ.ofLp))
  have hf_cont : Continuous f :=
    (continuous_const.sub continuous_id).mul <|
      (bilinearForm_continuous δ.ofLp δ.ofLp).comp <|
        (Optimization.continuous_hessianMat h1.contDiff).comp
          (continuous_const.add (continuous_id.smul continuous_const))
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt ψ (f t) t := fun t _ ↦ by
    have hγ : HasDerivAt (fun s : ℝ ↦ θ + s • δ) δ t := by
      simpa using ((hasDerivAt_id t).smul_const δ).const_add θ
    have hd1 : HasDerivAt (fun s : ℝ ↦ L (θ + s • δ)) ⟪δ, gradient L (θ + t • δ)⟫_ℝ t := by
      simpa only [Function.comp_def, toDual_apply_apply, real_inner_comm] using
        (h1.contDiff.differentiable (by norm_num) (θ + t • δ)).hasGradientAt.hasFDerivAt
          |>.comp_hasDerivAt t hγ
    have hd2 : HasDerivAt (fun s : ℝ ↦ ⟪δ, gradient L (θ + s • δ)⟫_ℝ)
        (δ.ofLp ⬝ᵥ (Optimization.hessianMat L (θ + t • δ) *ᵥ δ.ofLp)) t := by
      simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm,
        Optimization.dotProduct_hessianMat_mulVec_eq_inner_hessianOperator] using
        (innerSL ℝ δ).hasFDerivAt.comp_hasDerivAt t
          ((h1.contDiff.contDiffAt (x := θ + t • δ)).hasDerivAt_gradient_comp hγ)
    have hlin : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
      convert (hasDerivAt_id t).const_sub (1 : ℝ) using 1; funext s; simp
    convert hd1.add (hlin.mul hd2) using 1; dsimp only [f]; ring
  have hftc :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hf_cont.intervalIntegrable 0 1)
  let c : ℝ := 2 * (δ.ofLp ⬝ᵥ (Optimization.hessianMat L θ *ᵥ δ.ofLp))
  have hc_int : IntervalIntegrable (fun t : ℝ ↦ (1 - t) * c + 0) volume 0 1 :=
    (((continuous_const.sub continuous_id).mul continuous_const).add
      continuous_const).intervalIntegrable 0 1
  have hmono := intervalIntegral.integral_mono_on (a := 0) (b := 1) zero_le_one
    (hf_cont.intervalIntegrable 0 1) hc_int fun t ht ↦ by
      have hdist : ‖(θ + t • δ) - θ‖ ≤ R := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hδ
      have hq := Matrix.dotProduct_mulVec_le_of_loewner
        (hessianMat_loewner_of_norm_sub_le h1 h2 hdist).1.2 δ.ofLp
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hq
      rw [add_zero]; exact mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr ht.2)
  rw [hftc, show ψ 1 = L (θ + δ) by simp [ψ], show ψ 0 = L θ + ⟪gradient L θ, δ⟫_ℝ by simp [ψ],
    integral_one_sub_mul_add_const, add_zero] at hmono
  dsimp [c] at hmono; linarith

/-- One-step clipped-Newton descent lemma: whenever `0 < η`, `0 < ρ`, and `η * ρ ≤ R / √d`,
`L (sophiaNewtonStep L η ρ V θ) - L θ ≤ -(η - η ^ 2) * sophiaDecrement L θ V σ ρ`. -/
theorem sophia_descent_lemma {d : ℕ} {L : EuclideanSpace ℝ (Fin d) → ℝ}
    {θstar θ : EuclideanSpace ℝ (Fin d)} {V : Matrix (Fin d) (Fin d) ℝ} {σ : Fin d → ℝ}
    {μ R η ρ : ℝ}
    (h1 : HasSophiaMinPD L θstar μ) (h2 : HasHessianMultLipschitz L R)
    (hdec : IsEigenDecomp (Optimization.hessianMat L θ) V σ)
    (hη : 0 < η) (hρ : 0 < ρ) (hηρ : η * ρ ≤ R / Real.sqrt d) :
    L (sophiaNewtonStep L η ρ V θ) - L θ ≤ -(η - η ^ 2) * sophiaDecrement L θ V σ ρ := by
  have hsqrtd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr h1.dim_pos)
  have hσ_pos : ∀ i, 0 < σ i := hdec.eigenval_pos (posDef_hessianMat_of_assumptions h1 h2 θ)
  have hdec_inv := isEigenDecomp_inv hdec hσ_pos
  let g : Vec d := gradient L θ
  let gtilde : Fin d → ℝ := V *ᵥ g.ofLp
  let z : Vec d := WithLp.toLp 2 (V *ᵥ ((Optimization.hessianMat L θ)⁻¹ *ᵥ g.ofLp))
  let u : Vec d := clipVec z ρ
  let δ : Vec d := -(η • WithLp.toLp 2 (Vᵀ *ᵥ u.ofLp))
  have hstep_eq : sophiaNewtonStep L η ρ V θ = θ + δ := by
    rw [sophiaNewtonStep_def, sub_eq_add_neg]
  have hδ_norm : ‖δ‖ ≤ R := by
    dsimp [δ]
    rw [norm_neg, norm_smul, Real.norm_of_nonneg hη.le, norm_toLp_transpose_mulVec hdec.orth]
    have hu_norm : ‖u‖ ≤ Real.sqrt d * ρ := by simpa using norm_clipVec_le z hρ.le
    calc η * ‖u‖ ≤ η * (Real.sqrt d * ρ) := mul_le_mul_of_nonneg_left hu_norm hη.le
      _ ≤ (R / Real.sqrt d) * Real.sqrt d := by nlinarith
      _ = R := div_mul_cancel₀ R hsqrtd_pos.ne'
  have htaylor := second_order_taylor_upper h1 h2 θ hδ_norm
  have hz_apply : ∀ i : Fin d, z.ofLp i = (σ i)⁻¹ * gtilde i := fun i ↦ by
    dsimp [z, gtilde]; rw [mulVec_of_isEigenDecomp hdec_inv g.ofLp i]
  have hmin_id : ∀ i : Fin d, |gtilde i| * min ((σ i)⁻¹ * |gtilde i|) ρ =
      min (ρ * |gtilde i|) ((σ i)⁻¹ * |gtilde i| ^ 2) := fun i ↦ by
    rw [mul_min_of_nonneg _ _ (abs_nonneg _), min_comm]; congr 1 <;> ring
  have hinner_eq : ⟪g, δ⟫_ℝ = -η * sophiaDecrement L θ V σ ρ := by
    dsimp [δ]
    rw [inner_neg_right, real_inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, WithLp.ofLp_toLp, dotProduct_comm, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, dotProduct, sophiaDecrement_def]
    have hsum_eq : (∑ i : Fin d, (V *ᵥ g.ofLp) i * u.ofLp i) =
        ∑ i : Fin d, min (ρ * |gtilde i|) ((σ i)⁻¹ * |gtilde i| ^ 2) :=
      Finset.sum_congr rfl fun i _ ↦ by
        change gtilde i * (clipVec z ρ).ofLp i = _
        rw [clipVec_apply, hz_apply i]
        nth_rw 1 [← mul_inv_cancel_left₀ (hσ_pos i).ne' (gtilde i)]
        rw [mul_assoc (σ i), mul_clipScalar_eq hρ.le, abs_mul,
          abs_of_pos (inv_pos.mpr (hσ_pos i)), ← mul_assoc (σ i),
          mul_inv_cancel_left₀ (hσ_pos i).ne', hmin_id i]
    rw [hsum_eq]; ring
  have hquad_le : δ.ofLp ⬝ᵥ (Optimization.hessianMat L θ *ᵥ δ.ofLp) ≤
      η ^ 2 * sophiaDecrement L θ V σ ρ := by
    have hVδ : V *ᵥ δ.ofLp = (-η) • u.ofLp := by
      dsimp [δ]; rw [← neg_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hdec.orth,
        Matrix.one_mulVec]
    rw [quadForm_of_isEigenDecomp hdec δ.ofLp, hVδ, sophiaDecrement_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul]
    have hu_abs : |u.ofLp i| = min ((σ i)⁻¹ * |gtilde i|) ρ := by
      change |(clipVec z ρ).ofLp i| = _
      rw [clipVec_apply, hz_apply i, abs_clipScalar_eq_min hρ.le, abs_mul,
        abs_of_pos (inv_pos.mpr (hσ_pos i))]
    have hu_sq : (u.ofLp i) ^ 2 ≤ ((σ i)⁻¹ * |gtilde i|) * min ((σ i)⁻¹ * |gtilde i|) ρ := by
      rw [← sq_abs, hu_abs, sq]
      exact mul_le_mul_of_nonneg_right (min_le_left _ _)
        (le_min (mul_nonneg (inv_nonneg.mpr (hσ_pos i).le) (abs_nonneg _)) hρ.le)
    calc σ i * (-η * u.ofLp i) ^ 2 = η ^ 2 * (σ i * (u.ofLp i) ^ 2) := by ring
      _ ≤ η ^ 2 * (σ i * (((σ i)⁻¹ * |gtilde i|) * min ((σ i)⁻¹ * |gtilde i|) ρ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu_sq (hσ_pos i).le) (sq_nonneg η)
      _ = η ^ 2 * min (ρ * |gtilde i|) ((σ i)⁻¹ * |gtilde i| ^ 2) := by
          rw [← mul_assoc (σ i), mul_inv_cancel_left₀ (hσ_pos i).ne', hmin_id i]
  rw [hstep_eq]; linarith

end DescentLemma

/-! ### Second-Phase Unclipped Newton Regime and Global Convergence -/

section SecondPhaseAndConvergence

/-- Second-phase convex transition and exponential convergence: once
`L (θ T) - L θstar ≤ μ * ρ ^ 2 / 8` under `0 < η ≤ 1`, `0 < ρ ≤ R / √2`, and
`η * ρ ≤ R / √d`, every subsequent iterate takes an unclipped damped Newton step and contracts
suboptimality at rate `1 - η * (1 - η)`. -/
theorem sophia_second_phase_convex {d : ℕ} {L : EuclideanSpace ℝ (Fin d) → ℝ}
    {θstar : EuclideanSpace ℝ (Fin d)} {θ : ℕ → EuclideanSpace ℝ (Fin d)}
    {μ R η ρ : ℝ} {T : ℕ}
    (h1 : HasSophiaMinPD L θstar μ) (h2 : HasHessianMultLipschitz L R)
    (hη_pos : 0 < η) (hη_le : η ≤ 1) (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ R / Real.sqrt 2)
    (hηρ : η * ρ ≤ R / Real.sqrt d) (htraj : IsSophiaConvexTrajectory L η ρ θ)
    (hT : L (θ T) - L θstar ≤ μ * ρ ^ 2 / 8) :
    ∀ t ≥ T,
      θ (t + 1) = θ t - η • WithLp.toLp 2
        ((Optimization.hessianMat L (θ t))⁻¹ *ᵥ (gradient L (θ t)).ofLp) ∧
      L (θ t) - L θstar ≤ (1 - η * (1 - η)) ^ (t - T) * (L (θ T) - L θstar) := by
  have hρ_sq : ρ ^ 2 ≤ R ^ 2 / 2 := by
    have hsq := pow_le_pow_left₀ hρ_pos.le hρ_le 2; rwa [div_pow, Real.sq_sqrt (by norm_num)] at hsq
  have hstep : ∀ {s : ℕ}, L (θ s) - L θstar ≤ μ * ρ ^ 2 / 8 →
      θ (s + 1) = θ s - η • WithLp.toLp 2
          ((Optimization.hessianMat L (θ s))⁻¹ *ᵥ (gradient L (θ s)).ofLp) ∧
        L (θ (s + 1)) - L θstar ≤ (1 - η * (1 - η)) * (L (θ s) - L θstar) := fun {s} hs ↦ by
    obtain ⟨V, σ, hdec, hstep_eq⟩ := (isSophiaConvexTrajectory_iff L η ρ θ).mp htraj s
    have hσ_pos : ∀ i, 0 < σ i := hdec.eigenval_pos (posDef_hessianMat_of_assumptions h1 h2 (θ s))
    have hdec_inv := isEigenDecomp_inv hdec hσ_pos
    have hs_R16 : L (θ s) - L θstar ≤ μ * R ^ 2 / 16 := hs.trans (by nlinarith [h1.mu_pos])
    have hnoclip :
        ‖WithLp.toLp 2 ((Optimization.hessianMat L (θ s))⁻¹ *ᵥ (gradient L (θ s)).ofLp)‖ ≤ ρ :=
      (small_loss_imply_no_clipping h1 h2 hs_R16).trans
        ((Real.sqrt_le_sqrt (by rw [div_le_iff₀ h1.mu_pos]; linarith)).trans_eq
          (Real.sqrt_sq hρ_pos.le))
    let z : Vec d := WithLp.toLp 2
      (V *ᵥ ((Optimization.hessianMat L (θ s))⁻¹ *ᵥ (gradient L (θ s)).ofLp))
    have hz_abs : ∀ i : Fin d, |z.ofLp i| ≤ ρ := fun i ↦
      (abs_ofLp_le_norm z i).trans (by dsimp [z]; rwa [norm_toLp_mulVec hdec.transpose_mul_self])
    have hstep_u : θ (s + 1) = θ s - η • WithLp.toLp 2
        ((Optimization.hessianMat L (θ s))⁻¹ *ᵥ (gradient L (θ s)).ofLp) := by
      rw [hstep_eq, sophiaNewtonStep_def]
      change θ s - η • WithLp.toLp 2 (Vᵀ *ᵥ (clipVec z ρ).ofLp) = _
      rw [clipVec_eq_self_of_forall_abs_le hz_abs]; congr 2; apply WithLp.ofLp_injective
      dsimp [z]; rw [Matrix.mulVec_mulVec, hdec.transpose_mul_self, Matrix.one_mulVec]
    have hdecr_eq : sophiaDecrement L (θ s) V σ ρ = (gradient L (θ s)).ofLp ⬝ᵥ
        ((Optimization.hessianMat L (θ s))⁻¹ *ᵥ (gradient L (θ s)).ofLp) := by
      rw [sophiaDecrement_def, quadForm_of_isEigenDecomp hdec_inv (gradient L (θ s)).ofLp]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hzi : |z.ofLp i| = (σ i)⁻¹ * |(V *ᵥ (gradient L (θ s)).ofLp) i| := by
        dsimp [z]; rw [mulVec_of_isEigenDecomp hdec_inv (gradient L (θ s)).ofLp i,
          abs_mul, abs_of_pos (inv_pos.mpr (hσ_pos i))]
      rw [min_eq_right ((by ring : (σ i)⁻¹ * |(V *ᵥ (gradient L (θ s)).ofLp) i| ^ 2 =
        ((σ i)⁻¹ * |(V *ᵥ (gradient L (θ s)).ofLp) i|) *
          |(V *ᵥ (gradient L (θ s)).ofLp) i|).trans_le
        (mul_le_mul_of_nonneg_right (hzi ▸ hz_abs i) (abs_nonneg _))), sq_abs]
    have hloss_le : L (θ s) - L θstar ≤ sophiaDecrement L (θ s) V σ ρ :=
      hdecr_eq ▸ (small_loss_or_gradient_imply_loss_approx h1 h2 (Or.inl hs_R16)).1
    have hdesc := hstep_eq ▸ sophia_descent_lemma h1 h2 hdec hη_pos hρ_pos hηρ
    have hη_nonneg : 0 ≤ η - η ^ 2 := by nlinarith
    exact ⟨hstep_u, by nlinarith⟩
  have hrate_nonneg : 0 ≤ 1 - η * (1 - η) := by nlinarith
  have hrate_le_one : 1 - η * (1 - η) ≤ 1 := by nlinarith
  have hind : ∀ k : ℕ, L (θ (T + k)) - L θstar ≤ (1 - η * (1 - η)) ^ k * (L (θ T) - L θstar) ∧
      L (θ (T + k)) - L θstar ≤ μ * ρ ^ 2 / 8 := fun k ↦ by
    induction k with
    | zero => simp [hT]
    | succ k ih =>
      have hs := hstep ih.2
      have hsub_nonneg : 0 ≤ L (θ (T + k)) - L θstar := sub_nonneg.mpr (h1.isMin (mem_univ _))
      rw [← Nat.add_assoc]
      exact ⟨hs.2.trans ((mul_le_mul_of_nonneg_left ih.1 hrate_nonneg).trans_eq
        (by rw [pow_succ', mul_assoc])),
        hs.2.trans ((mul_le_mul_of_nonneg_right hrate_le_one hsub_nonneg).trans
          (by linarith [ih.2]))⟩
  intro t ht
  have htk := Nat.add_sub_of_le ht ▸ hind (t - T)
  exact ⟨(hstep htk.2).1, htk.1⟩

/-- Global two-phase iteration complexity of deterministic Sophia for every target accuracy
`0 < ε`: with `η = 1 / 2` and `ρ = R / (2 * √d)`, `L (θ t) - L θstar ≤ ε` holds for all `t ≥ T`
with `T ≤ 544 * (d * (L (θ 0) - L θstar) / (μ * R ^ 2) +`
`max 0 (log (μ * R ^ 2 / (32 * d * ε))))`. -/
theorem sophia_convex_convergence {d : ℕ} {L : EuclideanSpace ℝ (Fin d) → ℝ}
    {θstar : EuclideanSpace ℝ (Fin d)} {θ : ℕ → EuclideanSpace ℝ (Fin d)} {μ R ε : ℝ}
    (h1 : HasSophiaMinPD L θstar μ) (h2 : HasHessianMultLipschitz L R)
    (htraj : IsSophiaConvexTrajectory L (1 / 2) (R / (2 * Real.sqrt d)) θ) (hε : 0 < ε) :
    ∃ T : ℕ,
      (T : ℝ) ≤ 544 * ((d : ℝ) * (L (θ 0) - L θstar) / (μ * R ^ 2) +
        max 0 (Real.log (μ * R ^ 2 / (32 * (d : ℝ) * ε)))) ∧
      ∀ t ≥ T, L (θ t) - L θstar ≤ ε := by
  have hd_real_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr h1.dim_pos
  have hsqrtd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_real_pos
  have hd1 : (1 : ℝ) ≤ Real.sqrt d := by rw [Real.one_le_sqrt]; exact_mod_cast h1.dim_pos
  let η : ℝ := 1 / 2
  let ρ : ℝ := R / (2 * Real.sqrt d)
  have hρ_pos : 0 < ρ := div_pos h2.R_pos (by positivity)
  have hηρ : η * ρ ≤ R / Real.sqrt d := by
    dsimp [η, ρ]
    exact ((by ring : (1 / 2 : ℝ) * (R / (2 * Real.sqrt d)) =
      (1 / 4 : ℝ) * (R / Real.sqrt d)).le.trans
        (mul_le_mul_of_nonneg_right (by norm_num)
          (div_nonneg h2.R_pos.le hsqrtd_pos.le))).trans_eq (one_mul _)
  have hsqrt2_le_two : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hρ_le_sqrt2 : ρ ≤ R / Real.sqrt 2 :=
    div_le_div_of_nonneg_left h2.R_pos.le (Real.sqrt_pos.mpr (by norm_num)) (by linarith)
  have hρ_sq : ρ ^ 2 = R ^ 2 / (4 * (d : ℝ)) := by
    dsimp [ρ]; rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]; ring
  let M : ℝ := μ * R ^ 2 / (32 * (d : ℝ))
  have hM_pos : 0 < M := by dsimp [M]; have := h1.mu_pos; have := h2.R_pos; positivity
  have hM_eq : M = μ * ρ ^ 2 / 8 := by dsimp [M]; rw [hρ_sq]; ring
  have hmono_zero : ∀ s : ℕ, L (θ s) ≤ L (θ 0) := fun s ↦ by
    induction s with
    | zero => exact le_rfl
    | succ s ih =>
      obtain ⟨V, σ, hdec, hstep_eq⟩ := (isSophiaConvexTrajectory_iff L η ρ θ).mp htraj s
      have hσ_pos := hdec.eigenval_pos (posDef_hessianMat_of_assumptions h1 h2 (θ s))
      have hdesc := hstep_eq ▸ sophia_descent_lemma h1 h2 hdec (by norm_num : (0 : ℝ) < η)
        hρ_pos hηρ
      have h0 := sophiaDecrement_nonneg hρ_pos.le hσ_pos (L := L) (θ := θ s) (V := V)
      dsimp [η] at hdesc; linarith
  let A : ℝ := L (θ 0) - L θstar
  have hA_nonneg : 0 ≤ A := sub_nonneg.mpr (h1.isMin (mem_univ _))
  let K₁ : ℕ := Nat.floor (320 * ((d : ℝ) * A / (μ * R ^ 2)))
  have hphase1 : ∃ T₁ ≤ K₁, L (θ T₁) - L θstar ≤ M := by
    by_contra hnone; push Not at hnone
    have hdrop : ∀ s ∈ Finset.range (K₁ + 1),
        μ * R ^ 2 / (320 * (d : ℝ)) ≤ L (θ s) - L (θ (s + 1)) := fun s hs ↦ by
      obtain ⟨V, σ, hdec, hstep_eq⟩ := (isSophiaConvexTrajectory_iff L η ρ θ).mp htraj s
      have hdecr_gt : μ * ρ ^ 2 / 20 < sophiaDecrement L (θ s) V σ ρ := by
        by_contra hle
        exact not_le.mpr (hnone s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)))
          ((small_decrement_imply_small_loss_special h1 h2 hdec hρ_pos le_rfl
            (not_lt.mp hle)).trans_eq hM_eq.symm)
      have hdesc := hstep_eq ▸ sophia_descent_lemma h1 h2 hdec (by norm_num : (0 : ℝ) < η)
        hρ_pos hηρ
      have hdecr_val : μ * ρ ^ 2 / 20 = μ * R ^ 2 / (80 * (d : ℝ)) := by rw [hρ_sq]; ring
      have hq4 : (1 / 4 : ℝ) * (μ * R ^ 2 / (80 * (d : ℝ))) = μ * R ^ 2 / (320 * (d : ℝ)) := by
        ring
      dsimp [η] at hdesc; linarith
    have htele : ∀ n : ℕ, ∑ s ∈ Finset.range n, (L (θ s) - L (θ (s + 1))) = L (θ 0) - L (θ n) :=
      fun n ↦ by induction n with | zero => simp | succ n ih => rw [Finset.sum_range_succ, ih]; ring
    have hsum_ge : ((K₁ : ℝ) + 1) * (μ * R ^ 2 / (320 * (d : ℝ))) ≤ L (θ 0) - L (θ (K₁ + 1)) := by
      rw [← htele (K₁ + 1)]
      exact (by simp [Nat.cast_add] : ((K₁ : ℝ) + 1) * (μ * R ^ 2 / (320 * (d : ℝ))) =
        ∑ _s ∈ Finset.range (K₁ + 1), (μ * R ^ 2 / (320 * (d : ℝ)))).le.trans
        (Finset.sum_le_sum hdrop)
    have hstep_pos : 0 < μ * R ^ 2 / (320 * (d : ℝ)) := by
      have := h1.mu_pos; have := h2.R_pos; positivity
    have hA_lt : A < ((K₁ : ℝ) + 1) * (μ * R ^ 2 / (320 * (d : ℝ))) := by
      have hfl : 320 * ((d : ℝ) * A / (μ * R ^ 2)) < (K₁ : ℝ) + 1 :=
        Nat.lt_floor_add_one (320 * ((d : ℝ) * A / (μ * R ^ 2)))
      have hmul := mul_lt_mul_of_pos_right hfl hstep_pos
      rwa [show 320 * ((d : ℝ) * A / (μ * R ^ 2)) * (μ * R ^ 2 / (320 * (d : ℝ))) = A by
        field_simp [h1.mu_pos.ne', h2.R_pos.ne', hd_real_pos.ne']] at hmul
    have hmin_k : L θstar ≤ L (θ (K₁ + 1)) := h1.isMin (mem_univ _)
    dsimp [A] at hA_lt; linarith
  obtain ⟨T₁, hT₁_le_K₁, hT₁_M⟩ := hphase1
  have hT₁_bound : (T₁ : ℝ) ≤ 320 * ((d : ℝ) * A / (μ * R ^ 2)) :=
    (Nat.cast_le.mpr hT₁_le_K₁).trans
      (Nat.floor_le (by have := h1.mu_pos; have := h2.R_pos; positivity))
  have hphase2 := sophia_second_phase_convex h1 h2 (by norm_num : (0 : ℝ) < η)
    (by norm_num : η ≤ 1) hρ_pos hρ_le_sqrt2 hηρ htraj (hT₁_M.trans_eq hM_eq)
  let B : ℝ := L (θ T₁) - L θstar
  have hB_nonneg : 0 ≤ B := sub_nonneg.mpr (h1.isMin (mem_univ _))
  have hB_le_A : B ≤ A := by dsimp [B, A]; linarith [hmono_zero T₁]
  have hdecay : ∀ t ≥ T₁, L (θ t) - L θstar ≤ (3 / 4 : ℝ) ^ (t - T₁) * B := fun t ht ↦ by
    simpa [show (1 - η * (1 - η) : ℝ) = 3 / 4 by dsimp [η]; norm_num] using (hphase2 t ht).2
  have hterm1_nonneg : 0 ≤ (d : ℝ) * A / (μ * R ^ 2) := by
    have := h1.mu_pos; have := h2.R_pos; positivity
  rcases le_or_gt B ε with hB_le_ε | hε_lt_B
  · refine ⟨T₁, ?_, fun t ht ↦ (hdecay t ht).trans
      ((mul_le_mul_of_nonneg_right (pow_le_one₀ (by norm_num) (by norm_num))
        hB_nonneg).trans (by linarith))⟩
    have := le_max_left 0 (Real.log (μ * R ^ 2 / (32 * (d : ℝ) * ε)))
    change (T₁ : ℝ) ≤ 544 * ((d : ℝ) * A / (μ * R ^ 2) + _); linarith
  · have hB_pos : 0 < B := hε.trans hε_lt_B
    let K₂ : ℕ := Nat.ceil (4 * Real.log (B / ε))
    refine ⟨T₁ + K₂, ?_, fun t ht ↦ ?_⟩
    · have hlog_pos : 0 < Real.log (B / ε) := Real.log_pos ((one_lt_div hε).mpr hε_lt_B)
      have hK₂_le : (K₂ : ℝ) ≤ 4 * Real.log (B / ε) + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      have hMB_pos : 0 < M / B := div_pos hM_pos hB_pos
      have hone_le : 1 ≤ B / M + Real.log (M / B) := by
        have hexp := Real.add_one_le_exp (-Real.log (M / B))
        rw [Real.exp_neg, Real.exp_log hMB_pos, inv_div] at hexp; linarith
      have hlog_MB_nonneg : 0 ≤ Real.log (M / B) := Real.log_nonneg ((one_le_div hB_pos).mpr hT₁_M)
      have hlog_add : Real.log (B / ε) + Real.log (M / B) =
          Real.log (μ * R ^ 2 / (32 * (d : ℝ) * ε)) := by
        rw [← Real.log_mul (div_pos hB_pos hε).ne' hMB_pos.ne']; congr 1
        dsimp [M]; field_simp [hB_pos.ne', hε.ne', hd_real_pos.ne']
      have hBM_le : B / M ≤ 32 * ((d : ℝ) * A / (μ * R ^ 2)) :=
        (div_le_div_of_nonneg_right hB_le_A hM_pos.le).trans_eq
          (by dsimp [M]; field_simp [h1.mu_pos.ne', h2.R_pos.ne', hd_real_pos.ne'])
      have := le_max_right 0 (Real.log (μ * R ^ 2 / (32 * (d : ℝ) * ε)))
      have := le_max_left 0 (Real.log (μ * R ^ 2 / (32 * (d : ℝ) * ε)))
      rw [Nat.cast_add]; change (T₁ : ℝ) + (K₂ : ℝ) ≤ 544 * ((d : ℝ) * A / (μ * R ^ 2) + _)
      linarith
    · have hpow_le : (3 / 4 : ℝ) ^ (t - T₁) ≤ ε / B := by
        calc (3 / 4 : ℝ) ^ (t - T₁) ≤ (3 / 4 : ℝ) ^ K₂ :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_sub_of_add_le' ht)
          _ ≤ (Real.exp (-(1 / 4 : ℝ))) ^ K₂ :=
              pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]) K₂
          _ = Real.exp (-(K₂ : ℝ) / 4) := by rw [← Real.exp_nat_mul]; congr 1; ring
          _ ≤ Real.exp (-Real.log (B / ε)) :=
              Real.exp_le_exp.mpr (by linarith [Nat.le_ceil (4 * Real.log (B / ε))])
          _ = ε / B := by rw [Real.exp_neg, Real.exp_log (div_pos hB_pos hε), inv_div]
      exact (hdecay t (le_trans (Nat.le_add_right T₁ K₂) ht)).trans
        ((mul_le_mul_of_nonneg_right hpow_le hB_pos.le).trans_eq (div_mul_cancel₀ ε hB_pos.ne'))

/-- Condition-number-free global convergence rate of deterministic Sophia in the small-accuracy
regime `0 < ε ≤ μ * R ^ 2 / (32 * d)`, matching the logarithmic complexity formula
`d * (L (θ 0) - L θstar) / (μ * R ^ 2) + log (μ * R ^ 2 / (32 * d * ε))`. -/
theorem sophia_convex_main {d : ℕ} {L : EuclideanSpace ℝ (Fin d) → ℝ}
    {θstar : EuclideanSpace ℝ (Fin d)} {θ : ℕ → EuclideanSpace ℝ (Fin d)} {μ R ε : ℝ}
    (h1 : HasSophiaMinPD L θstar μ) (h2 : HasHessianMultLipschitz L R)
    (htraj : IsSophiaConvexTrajectory L (1 / 2) (R / (2 * Real.sqrt d)) θ)
    (hε_pos : 0 < ε) (hε_le : ε ≤ μ * R ^ 2 / (32 * (d : ℝ))) :
    ∃ T : ℕ,
      (T : ℝ) ≤ 544 * ((d : ℝ) * (L (θ 0) - L θstar) / (μ * R ^ 2) +
        Real.log (μ * R ^ 2 / (32 * (d : ℝ) * ε))) ∧
      ∀ t ≥ T, L (θ t) - L θstar ≤ ε := by
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr h1.dim_pos
  have hone_le : 1 ≤ μ * R ^ 2 / (32 * (d : ℝ) * ε) := by
    rw [one_le_div (by positivity)]
    exact (mul_le_mul_of_nonneg_left hε_le (by positivity : 0 ≤ 32 * (d : ℝ))).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  have hmax : max 0 (Real.log (μ * R ^ 2 / (32 * (d : ℝ) * ε))) =
      Real.log (μ * R ^ 2 / (32 * (d : ℝ) * ε)) := max_eq_right (Real.log_nonneg hone_le)
  simpa only [hmax] using sophia_convex_convergence h1 h2 htraj hε_pos

/-- Direct global convergence rate of deterministic Sophia stated purely from `C²` regularity,
strict convexity, global minimality at `θstar`, and `HasHessianMultLipschitz L R` in positive
dimension `d > 0`, with `μ = λ_min(∇² L(θstar))` derived automatically. -/
theorem sophia_convex_convergence_of_strictConvexOn {d : ℕ} [NeZero d]
    {L : EuclideanSpace ℝ (Fin d) → ℝ} {θstar : EuclideanSpace ℝ (Fin d)}
    {θ : ℕ → EuclideanSpace ℝ (Fin d)} {R ε : ℝ}
    (hc2 : ContDiff ℝ 2 L) (hconv : StrictConvexOn ℝ Set.univ L)
    (hmin : IsMinOn L Set.univ θstar) (h2 : HasHessianMultLipschitz L R)
    (htraj : IsSophiaConvexTrajectory L (1 / 2) (R / (2 * Real.sqrt d)) θ) (hε : 0 < ε) :
    let μ := Finset.univ.inf' Finset.univ_nonempty
      (Optimization.isHermitian_hessianMat (hc2.contDiffAt (x := θstar))).eigenvalues
    0 < μ ∧ ∃ T : ℕ,
      (T : ℝ) ≤ 544 * ((d : ℝ) * (L (θ 0) - L θstar) / (μ * R ^ 2) +
        max 0 (Real.log (μ * R ^ 2 / (32 * (d : ℝ) * ε)))) ∧
      ∀ t ≥ T, L (θ t) - L θstar ≤ ε := by
  have h1 := hasSophiaMinPD_of_multLipschitz hc2 hconv hmin h2
  exact ⟨h1.mu_pos, sophia_convex_convergence h1 h2 htraj hε⟩

/-- Small-accuracy specialization of `sophia_convex_convergence_of_strictConvexOn` without assuming
`HasSophiaMinPD` upfront. -/
theorem sophia_convex_main_of_strictConvexOn {d : ℕ} [NeZero d]
    {L : EuclideanSpace ℝ (Fin d) → ℝ} {θstar : EuclideanSpace ℝ (Fin d)}
    {θ : ℕ → EuclideanSpace ℝ (Fin d)} {R ε : ℝ}
    (hc2 : ContDiff ℝ 2 L) (hconv : StrictConvexOn ℝ Set.univ L)
    (hmin : IsMinOn L Set.univ θstar) (h2 : HasHessianMultLipschitz L R)
    (htraj : IsSophiaConvexTrajectory L (1 / 2) (R / (2 * Real.sqrt d)) θ)
    (hε_pos : 0 < ε)
    (hε_le : ε ≤ (Finset.univ.inf' Finset.univ_nonempty
      (Optimization.isHermitian_hessianMat (hc2.contDiffAt (x := θstar))).eigenvalues) *
        R ^ 2 / (32 * (d : ℝ))) :
    let μ := Finset.univ.inf' Finset.univ_nonempty
      (Optimization.isHermitian_hessianMat (hc2.contDiffAt (x := θstar))).eigenvalues
    ∃ T : ℕ,
      (T : ℝ) ≤ 544 * ((d : ℝ) * (L (θ 0) - L θstar) / (μ * R ^ 2) +
        Real.log (μ * R ^ 2 / (32 * (d : ℝ) * ε))) ∧
      ∀ t ≥ T, L (θ t) - L θstar ≤ ε :=
  sophia_convex_main (hasSophiaMinPD_of_multLipschitz hc2 hconv hmin h2) h2 htraj hε_pos hε_le

end SecondPhaseAndConvergence

end Papers.arxiv_2305_14342
