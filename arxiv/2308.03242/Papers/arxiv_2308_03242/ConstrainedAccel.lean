module

/- Source paper attribution (adapted work):
Title: Analysis Accelerated Mirror Descent via High-resolution ODEs
Authors: Ya-xiang Yuan and Yi Zhang
Source: arXiv:2308.03242 (v1), https://arxiv.org/abs/2308.03242
Copyright: Copyright (c) 2023 Ya-xiang Yuan and Yi Zhang
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2308_03242.Defs

/-!
# Constrained Accelerated Mirror Descent

Primal–dual equivalence between Nesterov's primal constrained accelerated mirror-descent recursion
and the mirror-map formulation via the constrained Legendre–Fenchel conjugate $\varphi_C^*$,
one-step Lyapunov descent inequality, $O(1 / (k(k + 1)))$ objective-value convergence rate, and
$o(1 / k^3)$ convergence rate of the squared proximal-gradient step residual
$\min_{0 \le i \le k} \|y_{i+1} - x_i\|^2$.

## Main declarations

- Primal–dual bridge: `isConstrainedAccelMirrorSeq_of_isNesterovAccelMirrorSeq`.
- Feasibility and Lyapunov descent: `IsConstrainedAccelMirrorSeq.x_mem`,
  `constrainedAccelLyapunov_sub_le`.
- Nonnegativity and convergence rates: `constrainedAccelLyapunov_nonneg`,
  `constrainedAccelLyapunov_antitone`, `bregmanDivergence_constrainedConjugateReal_eq`,
  `constrainedAccel_sub_le_dual`, `constrainedAccel_sub_le`,
  `constrainedAccel_sub_le_of_hasGradientAt`, `constrainedAccel_min_step_norm_sq_isLittleO`.

## Source correspondence

Anchored to `mirror.tex` (`arXiv:2308.03242v1`):

- Section 1 & Section 3.3 (Eq. (4) ↔ Theorem 5):
  `isConstrainedAccelMirrorSeq_of_isNesterovAccelMirrorSeq`.
- Section 3.3 (Theorem 5) & Appendix B.2:
  `IsConstrainedAccelMirrorSeq.x_mem`, `constrainedAccelLyapunov_sub_le`.
- Section 3.3 (Corollary 5):
  `constrainedAccelLyapunov_nonneg`, `constrainedAccelLyapunov_antitone`,
  `bregmanDivergence_constrainedConjugateReal_eq`, `constrainedAccel_sub_le_dual`,
  `constrainedAccel_sub_le`, `constrainedAccel_sub_le_of_hasGradientAt`,
  `constrainedAccel_min_step_norm_sq_isLittleO`.
-/

public section

open Filter Set Topology
open scoped Asymptotics InnerProductSpace

namespace Papers.arxiv_2308_03242

section ConstrainedAccel

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma toDual_eq_innerSL (v : H) : InnerProductSpace.toDual ℝ H v = innerSL ℝ v := by
  ext w; simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]

private lemma hasFDerivAt_of_hasGradientAt {f : H → ℝ} {g x : H} (hga : HasGradientAt f g x) :
    HasFDerivAt f (innerSL ℝ g) x :=
  toDual_eq_innerSL g ▸ hasGradientAt_iff_hasFDerivAt.mp hga

/-! ### Primal–dual equivalence via the constrained mirror map -/

private lemma isMinOn_grad_step_iff {C : Set H} {s : ℝ} {f : H → ℝ} {xk yNext : H} :
    IsMinOn (fun w ↦ s * ⟪gradient f xk, w - xk⟫_ℝ + (1 / 2) * ‖w - xk‖ ^ 2) C yNext ↔
      IsMinOn (fun w ↦ s * ⟪gradient f xk, w⟫_ℝ + (1 / 2) * ‖w - xk‖ ^ 2) C yNext := by
  refine ⟨fun h w hw ↦ ?_, fun h w hw ↦ ?_⟩
  · have hle : s * ⟪gradient f xk, yNext - xk⟫_ℝ + (1 / 2) * ‖yNext - xk‖ ^ 2 ≤
        s * ⟪gradient f xk, w - xk⟫_ℝ + (1 / 2) * ‖w - xk‖ ^ 2 := h hw
    change s * ⟪gradient f xk, yNext⟫_ℝ + (1 / 2) * ‖yNext - xk‖ ^ 2 ≤
      s * ⟪gradient f xk, w⟫_ℝ + (1 / 2) * ‖w - xk‖ ^ 2
    rw [inner_sub_right, inner_sub_right] at hle
    linarith
  · have hle : s * ⟪gradient f xk, yNext⟫_ℝ + (1 / 2) * ‖yNext - xk‖ ^ 2 ≤
        s * ⟪gradient f xk, w⟫_ℝ + (1 / 2) * ‖w - xk‖ ^ 2 := h hw
    change s * ⟪gradient f xk, yNext - xk⟫_ℝ + (1 / 2) * ‖yNext - xk‖ ^ 2 ≤
      s * ⟪gradient f xk, w - xk⟫_ℝ + (1 / 2) * ‖w - xk‖ ^ 2
    rw [inner_sub_right, inner_sub_right]
    linarith

private lemma subgradient_of_isMinOn_nesterov_dual {C : Set H} {σ s : ℝ} {f φ : H → ℝ}
    {x : ℕ → H} {k : ℕ} {wStar : H} (hσ : 0 < σ) (hs : 0 < s)
    (hmin : IsMinOn (fun w ↦ (1 / (σ * s)) * φ w +
      ∑ i ∈ Finset.Iic k, (((i : ℝ) + 1) / 2) * (f (x i) + ⟪gradient f (x i), w - x i⟫_ℝ))
      C wStar) :
    ∀ y ∈ C,
      φ wStar + ⟪-(σ * s) • ∑ i ∈ Finset.range (k + 1),
        (((i : ℝ) + 1) / 2) • gradient f (x i), y - wStar⟫_ℝ ≤ φ y := by
  intro y hy
  have hle :
      (1 / (σ * s)) * φ wStar +
        ∑ i ∈ Finset.Iic k, (((i : ℝ) + 1) / 2) * (f (x i) + ⟪gradient f (x i), wStar - x i⟫_ℝ) ≤
      (1 / (σ * s)) * φ y +
        ∑ i ∈ Finset.Iic k, (((i : ℝ) + 1) / 2) * (f (x i) + ⟪gradient f (x i), y - x i⟫_ℝ) :=
    hmin hy
  have hσs : 0 < σ * s := mul_pos hσ hs
  have hsum_sub :
      ∑ i ∈ Finset.Iic k, (((i : ℝ) + 1) / 2) * (f (x i) + ⟪gradient f (x i), y - x i⟫_ℝ) -
        ∑ i ∈ Finset.Iic k,
          (((i : ℝ) + 1) / 2) * (f (x i) + ⟪gradient f (x i), wStar - x i⟫_ℝ) =
      ∑ i ∈ Finset.Iic k, (((i : ℝ) + 1) / 2) * ⟪gradient f (x i), y - wStar⟫_ℝ := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdiff : y - x i - (wStar - x i) = y - wStar := by abel
    have hinner : ⟪gradient f (x i), y - x i⟫_ℝ - ⟪gradient f (x i), wStar - x i⟫_ℝ =
        ⟪gradient f (x i), y - wStar⟫_ℝ := by
      rw [← inner_sub_right, hdiff]
    calc (((i : ℝ) + 1) / 2) * (f (x i) + ⟪gradient f (x i), y - x i⟫_ℝ) -
          (((i : ℝ) + 1) / 2) * (f (x i) + ⟪gradient f (x i), wStar - x i⟫_ℝ)
        = (((i : ℝ) + 1) / 2) *
            (⟪gradient f (x i), y - x i⟫_ℝ - ⟪gradient f (x i), wStar - x i⟫_ℝ) := by ring
      _ = (((i : ℝ) + 1) / 2) * ⟪gradient f (x i), y - wStar⟫_ℝ := by rw [hinner]
  have hinner_eq :
      ⟪-(σ * s) • ∑ i ∈ Finset.range (k + 1),
        (((i : ℝ) + 1) / 2) • gradient f (x i), y - wStar⟫_ℝ =
      -(σ * s) *
        ∑ i ∈ Finset.Iic k, (((i : ℝ) + 1) / 2) * ⟪gradient f (x i), y - wStar⟫_ℝ := by
    rw [Nat.range_succ_eq_Iic, real_inner_smul_left, sum_inner]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_left]
  have hmul : (σ * s) * ((1 / (σ * s)) * φ wStar) ≤
      (σ * s) * ((1 / (σ * s)) * φ y +
        ∑ i ∈ Finset.Iic k, (((i : ℝ) + 1) / 2) * ⟪gradient f (x i), y - wStar⟫_ℝ) := by
    refine mul_le_mul_of_nonneg_left ?_ hσs.le
    linarith
  have hcancel1 : (σ * s) * ((1 / (σ * s)) * φ wStar) = φ wStar := by field_simp [hσs.ne']
  have hcancel2 : (σ * s) * ((1 / (σ * s)) * φ y) = φ y := by field_simp [hσs.ne']
  rw [mul_add, hcancel1, hcancel2] at hmul
  linarith

/-- Equivalence between Nesterov's primal constrained accelerated mirror-descent recursion and the
dual mirror-map recursion via $\nabla \varphi_C^*$, with dual iterates
$z_k = -\sigma s \sum_{i=0}^{k-1} \frac{i+1}{2} \nabla f(x_i)$. -/
theorem isConstrainedAccelMirrorSeq_of_isNesterovAccelMirrorSeq {C : Set H} {σ s : ℝ}
    {f φ : H → ℝ} {x y zPrimal : ℕ → H} (hC_cl : IsClosed C) (hstr : StrongConvexOn C σ φ)
    (hcont : ContinuousOn φ C) (hσ : 0 < σ) (hs : 0 < s)
    (hNest : IsNesterovAccelMirrorSeq C σ s f φ x y zPrimal) :
    let z : ℕ → H := fun k ↦
      -(σ * s) • ∑ i ∈ Finset.range k, (((i : ℝ) + 1) / 2) • gradient f (x i)
    gradient (constrainedConjugateReal C φ) (z 0) = x 0 ∧
      (∀ k : ℕ, gradient (constrainedConjugateReal C φ) (z (k + 1)) = zPrimal (k + 1)) ∧
      IsConstrainedAccelMirrorSeq C σ s f φ x y z := by
  intro z
  obtain ⟨hx0, hmin0, hy0, hstep⟩ := hNest
  have h0 : gradient (constrainedConjugateReal C φ) (z 0) = x 0 := by
    have hz0 : z 0 = 0 := by simp [z]
    rw [hz0]
    exact (gradient_constrainedConjugateReal_zero_of_isMinOn hC_cl hstr hcont hσ hx0 hmin0).1
  have hsucc_grad :
      ∀ k : ℕ, gradient (constrainedConjugateReal C φ) (z (k + 1)) = zPrimal (k + 1) :=
    fun k ↦ by
      obtain ⟨_, _, hzMem, hzMin, _⟩ := hstep k
      exact (gradient_constrainedConjugateReal_of_forall_le hC_cl hstr hcont hσ hzMem
        (subgradient_of_isMinOn_nesterov_dual hσ hs hzMin)).1
  refine ⟨h0, hsucc_grad, h0.symm, hy0 ▸ hx0, fun k ↦ ?_⟩
  obtain ⟨hyMem, hyMin, _, _, hxNext⟩ := hstep k
  have hz_step : z (k + 1) = z k - (((k : ℝ) + 1) * σ * s / 2) • gradient f (x k) := by
    dsimp only [z]
    rw [Finset.sum_range_succ, smul_add, neg_smul, neg_smul, ← sub_eq_add_neg]
    congr 1
    rw [smul_smul]
    congr 1
    ring
  refine ⟨hz_step, hyMem, isMinOn_grad_step_iff.mp hyMin, ?_⟩
  rw [hxNext, hsucc_grad k, add_comm]

/-! ### Feasible iterates and one-step Lyapunov descent -/

/-- Every primal iterate $x_k$ of a constrained accelerated mirror-descent sequence over a convex
set $C$ lies in $C$. -/
theorem IsConstrainedAccelMirrorSeq.x_mem {C : Set H} {σ s : ℝ} {f φ : H → ℝ} {x y z : ℕ → H}
    (hC_ne : C.Nonempty) (hC_cl : IsClosed C) (hstr : StrongConvexOn C σ φ)
    (hcont : ContinuousOn φ C) (hσ : 0 < σ) (hseq : IsConstrainedAccelMirrorSeq C σ s f φ x y z)
    (k : ℕ) : x k ∈ C := by
  rw [hseq.x_eq k]
  have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  refine hstr.1 (hseq.y_mem k) (gradient_constrainedConjugateReal_mem hC_ne hC_cl hstr hcont hσ _)
    (by positivity) (by positivity) ?_
  field_simp [hk_pos.ne']

private lemma hasLipschitzGrad_sub_le {L : ℝ} {f : H → ℝ}
    (hf_lip : TauCeti.HasLipschitzGrad L f (gradient f)) (u v : H) :
    f u - f v ≤ ⟪gradient f v, u - v⟫_ℝ + (L / 2) * ‖u - v‖ ^ 2 := by
  have hle := le_add_fderiv_add_div_two convex_univ
    (fun z _ ↦ (hf_lip.hasFDerivAt z).hasFDerivWithinAt)
    (fun a _ b _ ↦ by
      refine ContinuousLinearMap.opNorm_le_bound _
        (mul_nonneg hf_lip.nonneg (norm_nonneg _)) fun w ↦ ?_
      rw [sub_apply, innerSL_apply_apply, innerSL_apply_apply, ← inner_sub_left, Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hf_lip.lipschitz a b) (norm_nonneg w)))
    (mem_univ u) (mem_univ v)
  rw [innerSL_apply_apply] at hle
  linarith

omit [CompleteSpace H] in
private lemma convexOn_sub_le_of_hasFDerivAt {f : H → ℝ} {g v : H}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_fd : HasFDerivAt f (innerSL ℝ g) v) (u : H) :
    f v - f u ≤ ⟪g, v - u⟫_ℝ := by
  have htan := hf_conv.add_inner_le_of_hasFDerivAt (g := fun _ ↦ g) hf_fd u
  rw [show u - v = -(v - u) by abel, inner_neg_right] at htan
  linarith

private lemma constrainedAccel_term1_bound {C : Set H} {σ s L : ℝ} {f φ : H → ℝ}
    {x y z : ℕ → H} (hC_ne : C.Nonempty) (hC_cl : IsClosed C) (hstr : StrongConvexOn C σ φ)
    (hcont : ContinuousOn φ C) (hσ : 0 < σ) (hs : 0 ≤ s)
    (hf_lip : TauCeti.HasLipschitzGrad L f (gradient f))
    (hseq : IsConstrainedAccelMirrorSeq C σ s f φ x y z) (k : ℕ) :
    ((k : ℝ) + 1) * ((k : ℝ) + 2) * σ * s * (f (y (k + 1)) - f (x k)) ≤
      ((k : ℝ) + 1) * σ * s *
        ⟪gradient f (x k),
          (k : ℝ) • y k + (2 : ℝ) • gradient (constrainedConjugateReal C φ) (z (k + 1)) -
            ((k : ℝ) + 2) • x k⟫_ℝ +
      2 * σ * ‖gradient (constrainedConjugateReal C φ) (z (k + 1)) -
        gradient (constrainedConjugateReal C φ) (z k)‖ ^ 2 -
      (((k : ℝ) + 1) * ((k : ℝ) + 2) * (1 - L * s) * σ / 2) * ‖y (k + 1) - x k‖ ^ 2 := by
  set g := gradient (constrainedConjugateReal C φ)
  have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hk2_ne : (k : ℝ) + 2 ≠ 0 := hk2_pos.ne'
  set wTrial : H :=
    ((k : ℝ) / ((k : ℝ) + 2)) • y k + (2 / ((k : ℝ) + 2)) • g (z (k + 1))
  have hw_mem : wTrial ∈ C := by
    refine hstr.1 (hseq.y_mem k)
      (gradient_constrainedConjugateReal_mem hC_ne hC_cl hstr hcont hσ (z (k + 1)))
      (by positivity) (by positivity) ?_
    field_simp [hk2_ne]
  have hmin_le :
      s * ⟪gradient f (x k), y (k + 1)⟫_ℝ + (1 / 2) * ‖y (k + 1) - x k‖ ^ 2 ≤
        s * ⟪gradient f (x k), wTrial⟫_ℝ + (1 / 2) * ‖wTrial - x k‖ ^ 2 :=
    (hseq.2.2 k).2.2.1 hw_mem
  have hs_lip :
      s * (f (y (k + 1)) - f (x k)) ≤
        s * ⟪gradient f (x k), y (k + 1) - x k⟫_ℝ + (L * s / 2) * ‖y (k + 1) - x k‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left (hasLipschitzGrad_sub_le hf_lip (y (k + 1)) (x k)) hs
    linarith
  have hs_trial :
      s * (f (y (k + 1)) - f (x k)) ≤
        s * ⟪gradient f (x k), wTrial - x k⟫_ℝ + (1 / 2) * ‖wTrial - x k‖ ^ 2 -
          ((1 - L * s) / 2) * ‖y (k + 1) - x k‖ ^ 2 := by
    rw [inner_sub_right] at hs_lip ⊢
    linarith
  have hw_diff : wTrial - x k = (2 / ((k : ℝ) + 2)) • (g (z (k + 1)) - g (z k)) := by
    dsimp only [wTrial]
    rw [hseq.x_eq k]
    module
  have hw_scaled :
      ((k : ℝ) + 2) • (wTrial - x k) =
        (k : ℝ) • y k + (2 : ℝ) • g (z (k + 1)) - ((k : ℝ) + 2) • x k := by
    dsimp only [wTrial]
    rw [smul_sub, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hk2_ne,
      mul_div_cancel₀ _ hk2_ne]
  have hw_norm_sq :
      (1 / 2) * ‖wTrial - x k‖ ^ 2 =
        (2 / ((k : ℝ) + 2) ^ 2) * ‖g (z (k + 1)) - g (z k)‖ ^ 2 := by
    rw [hw_diff, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
    field_simp [hk2_ne]
  have hpref_nn : 0 ≤ ((k : ℝ) + 1) * ((k : ℝ) + 2) * σ := by positivity
  have hmul := mul_le_mul_of_nonneg_left hs_trial hpref_nn
  have htermA :
      ((k : ℝ) + 1) * ((k : ℝ) + 2) * σ * (s * ⟪gradient f (x k), wTrial - x k⟫_ℝ) =
        ((k : ℝ) + 1) * σ * s *
          ⟪gradient f (x k), (k : ℝ) • y k + (2 : ℝ) • g (z (k + 1)) - ((k : ℝ) + 2) • x k⟫_ℝ := by
    calc ((k : ℝ) + 1) * ((k : ℝ) + 2) * σ * (s * ⟪gradient f (x k), wTrial - x k⟫_ℝ)
        = ((k : ℝ) + 1) * σ * s * (((k : ℝ) + 2) * ⟪gradient f (x k), wTrial - x k⟫_ℝ) := by ring
      _ = ((k : ℝ) + 1) * σ * s * ⟪gradient f (x k), ((k : ℝ) + 2) • (wTrial - x k)⟫_ℝ := by
            rw [real_inner_smul_right]
      _ = ((k : ℝ) + 1) * σ * s *
            ⟪gradient f (x k),
              (k : ℝ) • y k + (2 : ℝ) • g (z (k + 1)) - ((k : ℝ) + 2) • x k⟫_ℝ := by
            rw [hw_scaled]
  have htermB :
      ((k : ℝ) + 1) * ((k : ℝ) + 2) * σ * ((1 / 2) * ‖wTrial - x k‖ ^ 2) ≤
        2 * σ * ‖g (z (k + 1)) - g (z k)‖ ^ 2 := by
    rw [hw_norm_sq]
    have hrew :
        ((k : ℝ) + 1) * ((k : ℝ) + 2) * σ *
          ((2 / ((k : ℝ) + 2) ^ 2) * ‖g (z (k + 1)) - g (z k)‖ ^ 2) =
        (((k : ℝ) + 1) / ((k : ℝ) + 2)) * (2 * σ * ‖g (z (k + 1)) - g (z k)‖ ^ 2) := by
      field_simp [hk2_ne]
    rw [hrew]
    have hratio : ((k : ℝ) + 1) / ((k : ℝ) + 2) ≤ 1 := by
      rw [div_le_one hk2_pos]
      linarith
    have hnn : 0 ≤ 2 * σ * ‖g (z (k + 1)) - g (z k)‖ ^ 2 := by positivity
    nlinarith
  have htermC :
      ((k : ℝ) + 1) * ((k : ℝ) + 2) * σ * (((1 - L * s) / 2) * ‖y (k + 1) - x k‖ ^ 2) =
        (((k : ℝ) + 1) * ((k : ℝ) + 2) * (1 - L * s) * σ / 2) * ‖y (k + 1) - x k‖ ^ 2 := by
    ring
  have hlhs_eq :
      ((k : ℝ) + 1) * ((k : ℝ) + 2) * σ * s * (f (y (k + 1)) - f (x k)) =
        ((k : ℝ) + 1) * ((k : ℝ) + 2) * σ * (s * (f (y (k + 1)) - f (x k))) := by
    ring
  rw [hlhs_eq]
  linarith

/-- One-step Lyapunov difference bound for constrained accelerated mirror descent:
$\mathcal{E}(k+1) - \mathcal{E}(k) \le -\frac{(k+1)(k+2)(1 - Ls)\sigma}{2} \|y_{k+1} - x_k\|^2$. -/
theorem constrainedAccelLyapunov_sub_le {C : Set H} {σ s L : ℝ} {f φ : H → ℝ}
    {x y z : ℕ → H} {xStar zStar : H} (hC_ne : C.Nonempty) (hC_cl : IsClosed C)
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_lip : TauCeti.HasLipschitzGrad L f (gradient f))
    (hstr : StrongConvexOn C σ φ) (hcont : ContinuousOn φ C) (hσ : 0 < σ) (hs : 0 ≤ s)
    (hseq : IsConstrainedAccelMirrorSeq C σ s f φ x y z)
    (hzStar : gradient (constrainedConjugateReal C φ) zStar = xStar) (k : ℕ) :
    constrainedAccelLyapunov C σ s f φ xStar zStar y z (k + 1) -
      constrainedAccelLyapunov C σ s f φ xStar zStar y z k ≤
        -(((k : ℝ) + 1) * ((k : ℝ) + 2) * (1 - L * s) * σ / 2) * ‖y (k + 1) - x k‖ ^ 2 := by
  set ψ := constrainedConjugateReal C φ
  set g := gradient (constrainedConjugateReal C φ)
  have hψ_conv := convexOn_constrainedConjugateReal hC_ne hC_cl hstr hcont hσ
  have hψ_lip := hasLipschitzGrad_constrainedConjugateReal hC_ne hC_cl hstr hcont hσ
  have hψ_grad := hasGradientAt_constrainedConjugateReal hC_ne hC_cl hstr hcont hσ
  have hdecomp :
      constrainedAccelLyapunov C σ s f φ xStar zStar y z (k + 1) -
        constrainedAccelLyapunov C σ s f φ xStar zStar y z k =
      ((k : ℝ) + 1) * ((k : ℝ) + 2) * σ * s * (f (y (k + 1)) - f (x k)) +
        (k : ℝ) * ((k : ℝ) + 1) * σ * s * (f (x k) - f (y k)) +
        (2 * (k : ℝ) + 2) * σ * s * (f (x k) - f xStar) +
        4 * (bregmanDivergence ψ (z (k + 1)) zStar - bregmanDivergence ψ (z k) zStar) := by
    simp only [constrainedAccelLyapunov_apply]
    push_cast
    ring
  have hI := constrainedAccel_term1_bound hC_ne hC_cl hstr hcont hσ hs hf_lip hseq k
  have hII :
      (k : ℝ) * ((k : ℝ) + 1) * σ * s * (f (x k) - f (y k)) ≤
        ((k : ℝ) + 1) * σ * s * ⟪gradient f (x k), (k : ℝ) • x k - (k : ℝ) • y k⟫_ℝ := by
    have hconv_y := convexOn_sub_le_of_hasFDerivAt hf_conv (hf_lip.hasFDerivAt (x k)) (y k)
    have hmul :=
      mul_le_mul_of_nonneg_left hconv_y (by positivity : 0 ≤ (k : ℝ) * ((k : ℝ) + 1) * σ * s)
    calc (k : ℝ) * ((k : ℝ) + 1) * σ * s * (f (x k) - f (y k))
        ≤ (k : ℝ) * ((k : ℝ) + 1) * σ * s * ⟪gradient f (x k), x k - y k⟫_ℝ := hmul
      _ = ((k : ℝ) + 1) * σ * s * ((k : ℝ) * ⟪gradient f (x k), x k - y k⟫_ℝ) := by ring
      _ = ((k : ℝ) + 1) * σ * s * ⟪gradient f (x k), (k : ℝ) • x k - (k : ℝ) • y k⟫_ℝ := by
            rw [← real_inner_smul_right, smul_sub]
  have hIII :
      (2 * (k : ℝ) + 2) * σ * s * (f (x k) - f xStar) ≤
        ((k : ℝ) + 1) * σ * s * ⟪gradient f (x k), (2 : ℝ) • x k - (2 : ℝ) • xStar⟫_ℝ := by
    have hconv_s := convexOn_sub_le_of_hasFDerivAt hf_conv (hf_lip.hasFDerivAt (x k)) xStar
    have hmul := mul_le_mul_of_nonneg_left hconv_s (by positivity : 0 ≤ (2 * (k : ℝ) + 2) * σ * s)
    calc (2 * (k : ℝ) + 2) * σ * s * (f (x k) - f xStar)
        ≤ (2 * (k : ℝ) + 2) * σ * s * ⟪gradient f (x k), x k - xStar⟫_ℝ := hmul
      _ = ((k : ℝ) + 1) * σ * s * ((2 : ℝ) * ⟪gradient f (x k), x k - xStar⟫_ℝ) := by ring
      _ = ((k : ℝ) + 1) * σ * s * ⟪gradient f (x k), (2 : ℝ) • x k - (2 : ℝ) • xStar⟫_ℝ := by
            rw [← real_inner_smul_right, smul_sub]
  have hfd_zStar : HasFDerivAt ψ (innerSL ℝ xStar) zStar := by
    have hga : HasGradientAt ψ (g zStar) zStar := hψ_grad zStar
    rw [hzStar] at hga
    exact hasFDerivAt_of_hasGradientAt hga
  have hbreg_diff :
      bregmanDivergence ψ (z (k + 1)) zStar - bregmanDivergence ψ (z k) zStar =
        ψ (z (k + 1)) - ψ (z k) - ⟪xStar, z (k + 1) - z k⟫_ℝ := by
    rw [hfd_zStar.bregmanDivergence_eq, hfd_zStar.bregmanDivergence_eq,
      innerSL_apply_apply, innerSL_apply_apply, inner_sub_right, inner_sub_right, inner_sub_right]
    ring
  have hIV :
      4 * (bregmanDivergence ψ (z (k + 1)) zStar - bregmanDivergence ψ (z k) zStar) ≤
        4 * ⟪z (k + 1) - z k, g (z (k + 1)) - xStar⟫_ℝ -
          2 * σ * ‖g (z (k + 1)) - g (z k)‖ ^ 2 := by
    have hcoco := sub_le_inner_sub_half_mul_norm_grad_sub_sq hσ hψ_conv hψ_lip (z (k + 1)) (z k)
    have hcomm : ⟪xStar, z (k + 1) - z k⟫_ℝ = ⟪z (k + 1) - z k, xStar⟫_ℝ := real_inner_comm _ _
    rw [hbreg_diff, hcomm, inner_sub_right]
    linarith
  have hsum123 :
      ((k : ℝ) + 1) * σ * s *
          ⟪gradient f (x k), (k : ℝ) • y k + (2 : ℝ) • g (z (k + 1)) - ((k : ℝ) + 2) • x k⟫_ℝ +
        ((k : ℝ) + 1) * σ * s * ⟪gradient f (x k), (k : ℝ) • x k - (k : ℝ) • y k⟫_ℝ +
        ((k : ℝ) + 1) * σ * s * ⟪gradient f (x k), (2 : ℝ) • x k - (2 : ℝ) • xStar⟫_ℝ =
      -4 * ⟪z (k + 1) - z k, g (z (k + 1)) - xStar⟫_ℝ := by
    have hvec :
        ((k : ℝ) • y k + (2 : ℝ) • g (z (k + 1)) - ((k : ℝ) + 2) • x k) +
          ((k : ℝ) • x k - (k : ℝ) • y k) + ((2 : ℝ) • x k - (2 : ℝ) • xStar) =
        (2 : ℝ) • (g (z (k + 1)) - xStar) := by
      module
    have hz_rel : (((k : ℝ) + 1) * σ * s) • gradient f (x k) = -(2 : ℝ) • (z (k + 1) - z k) := by
      rw [(hseq.2.2 k).1]
      module
    calc ((k : ℝ) + 1) * σ * s *
            ⟪gradient f (x k), (k : ℝ) • y k + (2 : ℝ) • g (z (k + 1)) - ((k : ℝ) + 2) • x k⟫_ℝ +
          ((k : ℝ) + 1) * σ * s * ⟪gradient f (x k), (k : ℝ) • x k - (k : ℝ) • y k⟫_ℝ +
          ((k : ℝ) + 1) * σ * s * ⟪gradient f (x k), (2 : ℝ) • x k - (2 : ℝ) • xStar⟫_ℝ
        = ((k : ℝ) + 1) * σ * s *
            ⟪gradient f (x k),
              ((k : ℝ) • y k + (2 : ℝ) • g (z (k + 1)) - ((k : ℝ) + 2) • x k) +
                ((k : ℝ) • x k - (k : ℝ) • y k) + ((2 : ℝ) • x k - (2 : ℝ) • xStar)⟫_ℝ := by
            rw [← mul_add, ← mul_add, ← inner_add_right, ← inner_add_right]
      _ = ⟪(((k : ℝ) + 1) * σ * s) • gradient f (x k), (2 : ℝ) • (g (z (k + 1)) - xStar)⟫_ℝ := by
            rw [hvec, real_inner_smul_left]
      _ = ⟪-(2 : ℝ) • (z (k + 1) - z k), (2 : ℝ) • (g (z (k + 1)) - xStar)⟫_ℝ := by
            rw [hz_rel]
      _ = -4 * ⟪z (k + 1) - z k, g (z (k + 1)) - xStar⟫_ℝ := by
            rw [real_inner_smul_left, real_inner_smul_right]
            ring
  linarith

/-! ### Nonnegativity and convergence rates -/

/-- Nonnegativity of `constrainedAccelLyapunov` along feasible sequences when $x^*$ minimizes $f$
over $C$ and $s \ge 0$. -/
theorem constrainedAccelLyapunov_nonneg {C : Set H} {σ s : ℝ} {f φ : H → ℝ}
    {xStar zStar : H} {y z : ℕ → H} (hC_ne : C.Nonempty) (hC_cl : IsClosed C)
    (hstr : StrongConvexOn C σ φ) (hcont : ContinuousOn φ C) (hσ : 0 < σ) (hs : 0 ≤ s)
    (hxMin : IsMinOn f C xStar) (hy : ∀ k : ℕ, y k ∈ C) (k : ℕ) :
    0 ≤ constrainedAccelLyapunov C σ s f φ xStar zStar y z k := by
  set ψ := constrainedConjugateReal C φ
  have hψ_conv := convexOn_constrainedConjugateReal hC_ne hC_cl hstr hcont hσ
  have hψ_diff : Differentiable ℝ ψ := fun w ↦
    (hasGradientAt_constrainedConjugateReal hC_ne hC_cl hstr hcont hσ w).differentiableAt
  have hbreg_nn : 0 ≤ bregmanDivergence ψ (z k) zStar :=
    (convexOn_univ_iff_bregmanDivergence_nonneg hψ_diff).mp hψ_conv (z k) zStar
  have hf_nn : 0 ≤ f (y k) - f xStar := sub_nonneg.mpr (hxMin (hy k))
  rw [constrainedAccelLyapunov_apply]
  positivity

/-- Monotonicity of `constrainedAccelLyapunov` when $0 < L$ and $0 \le s \le 1 / L$. -/
theorem constrainedAccelLyapunov_antitone {C : Set H} {σ s L : ℝ} {f φ : H → ℝ}
    {x y z : ℕ → H} {xStar zStar : H} (hC_ne : C.Nonempty) (hC_cl : IsClosed C)
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_lip : TauCeti.HasLipschitzGrad L f (gradient f))
    (hstr : StrongConvexOn C σ φ) (hcont : ContinuousOn φ C) (hσ : 0 < σ) (hL : 0 < L)
    (hs : 0 ≤ s) (hs_le : s ≤ 1 / L) (hseq : IsConstrainedAccelMirrorSeq C σ s f φ x y z)
    (hzStar : gradient (constrainedConjugateReal C φ) zStar = xStar) :
    Antitone (constrainedAccelLyapunov C σ s f φ xStar zStar y z) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hstep := constrainedAccelLyapunov_sub_le hC_ne hC_cl hf_conv hf_lip hstr hcont hσ hs
    hseq hzStar k
  have hLs : L * s ≤ 1 := (le_div_iff₀' hL).mp hs_le
  have hdrop_nn :
      0 ≤ (((k : ℝ) + 1) * ((k : ℝ) + 2) * (1 - L * s) * σ / 2) * ‖y (k + 1) - x k‖ ^ 2 := by
    have h1Ls : 0 ≤ 1 - L * s := sub_nonneg.mpr hLs
    positivity
  linarith

/-- Dual-to-primal Bregman divergence transfer $D_{\varphi_C^*}(z_0, z^*) = D_\varphi(x^*, x_0)$
when $z_0 = \nabla \varphi(x_0)$ and $z^* \in \partial(\varphi + \iota_C)(x^*)$. -/
private theorem bregmanDivergence_constrainedConjugateReal_eq {C : Set H} {σ : ℝ} {φ : H → ℝ}
    {x₀ z₀ xStar zStar : H} (hC_cl : IsClosed C) (hstr : StrongConvexOn C σ φ)
    (hcont : ContinuousOn φ C) (hσ : 0 < σ) (hx₀ : x₀ ∈ C) (hga₀ : HasGradientAt φ z₀ x₀)
    (hxStar : xStar ∈ C) (hsubStar : ∀ w ∈ C, φ xStar + ⟪zStar, w - xStar⟫_ℝ ≤ φ w) :
    gradient (constrainedConjugateReal C φ) z₀ = x₀ ∧
      gradient (constrainedConjugateReal C φ) zStar = xStar ∧
      bregmanDivergence (constrainedConjugateReal C φ) z₀ zStar =
        bregmanDivergence φ xStar x₀ := by
  have h0 := gradient_constrainedConjugateReal_of_hasGradientAt hC_cl hstr hcont hσ hx₀ hga₀
  have hS := gradient_constrainedConjugateReal_of_forall_le hC_cl hstr hcont hσ hxStar hsubStar
  refine ⟨h0.1, hS.1, ?_⟩
  rw [hS.2.2 z₀, h0.2.1, (hasFDerivAt_of_hasGradientAt hga₀).bregmanDivergence_eq xStar,
    innerSL_apply_apply, inner_sub_right, real_inner_comm x₀ z₀, real_inner_comm xStar z₀]
  ring

/-- Dual-Bregman $O(1 / (k(k + 1)))$ objective convergence rate for constrained accelerated mirror
descent with $0 < s \le 1 / L$. -/
theorem constrainedAccel_sub_le_dual {C : Set H} {σ s L : ℝ} {f φ : H → ℝ}
    {x y z : ℕ → H} {xStar zStar : H} (hC_ne : C.Nonempty) (hC_cl : IsClosed C)
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_lip : TauCeti.HasLipschitzGrad L f (gradient f))
    (hstr : StrongConvexOn C σ φ) (hcont : ContinuousOn φ C) (hσ : 0 < σ) (hL : 0 < L)
    (hs_pos : 0 < s) (hs_le : s ≤ 1 / L)
    (hseq : IsConstrainedAccelMirrorSeq C σ s f φ x y z)
    (hzStar : gradient (constrainedConjugateReal C φ) zStar = xStar) {k : ℕ} (hk : 1 ≤ k) :
    f (y k) - f xStar ≤
      4 * bregmanDivergence (constrainedConjugateReal C φ) (z 0) zStar /
        ((k : ℝ) * ((k : ℝ) + 1) * σ * s) := by
  set ψ := constrainedConjugateReal C φ
  have hψ_conv := convexOn_constrainedConjugateReal hC_ne hC_cl hstr hcont hσ
  have hψ_diff : Differentiable ℝ ψ := fun w ↦
    (hasGradientAt_constrainedConjugateReal hC_ne hC_cl hstr hcont hσ w).differentiableAt
  have hbreg_nn : 0 ≤ bregmanDivergence ψ (z k) zStar :=
    (convexOn_univ_iff_bregmanDivergence_nonneg hψ_diff).mp hψ_conv (z k) zStar
  have hanti := constrainedAccelLyapunov_antitone hC_ne hC_cl hf_conv hf_lip hstr hcont hσ hL
    hs_pos.le hs_le hseq hzStar
  have hEk_le_E0 :
      constrainedAccelLyapunov C σ s f φ xStar zStar y z k ≤
        constrainedAccelLyapunov C σ s f φ xStar zStar y z 0 :=
    hanti (Nat.zero_le k)
  have hE0 :
      constrainedAccelLyapunov C σ s f φ xStar zStar y z 0 =
        4 * bregmanDivergence ψ (z 0) zStar := by
    simp [constrainedAccelLyapunov_apply, ψ]
  have hprod_le :
      (k : ℝ) * ((k : ℝ) + 1) * σ * s * (f (y k) - f xStar) ≤
        4 * bregmanDivergence ψ (z 0) zStar := by
    rw [constrainedAccelLyapunov_apply] at hEk_le_E0
    linarith [hE0]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden_pos : (0 : ℝ) < (k : ℝ) * ((k : ℝ) + 1) * σ * s := by positivity
  exact (le_div_iff₀' hden_pos).mpr hprod_le

/-- Primal-Bregman $O(1 / (k(k + 1)))$ objective convergence rate for constrained accelerated
mirror descent with $0 < s \le 1 / L$. -/
theorem constrainedAccel_sub_le {C : Set H} {σ s L : ℝ} {f φ : H → ℝ}
    {x y z : ℕ → H} {x₀ xStar zStar : H} (hC_ne : C.Nonempty) (hC_cl : IsClosed C)
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_lip : TauCeti.HasLipschitzGrad L f (gradient f))
    (hstr : StrongConvexOn C σ φ) (hcont : ContinuousOn φ C) (hσ : 0 < σ) (hL : 0 < L)
    (hs_pos : 0 < s) (hs_le : s ≤ 1 / L)
    (hseq : IsConstrainedAccelMirrorSeq C σ s f φ x y z)
    (hzStar : gradient (constrainedConjugateReal C φ) zStar = xStar)
    (hbreg : bregmanDivergence (constrainedConjugateReal C φ) (z 0) zStar =
      bregmanDivergence φ xStar x₀)
    {k : ℕ} (hk : 1 ≤ k) :
    f (y k) - f xStar ≤
      4 * bregmanDivergence φ xStar x₀ / ((k : ℝ) * ((k : ℝ) + 1) * σ * s) := by
  rw [← hbreg]
  exact constrainedAccel_sub_le_dual hC_ne hC_cl hf_conv hf_lip hstr hcont hσ hL hs_pos hs_le
    hseq hzStar hk

/-- Primal-Bregman $O(1 / (k(k + 1)))$ objective convergence rate deduced directly from
$z_0 = \nabla \varphi(x_0)$ and $z^* \in \partial(\varphi + \iota_C)(x^*)$. -/
theorem constrainedAccel_sub_le_of_hasGradientAt {C : Set H} {σ s L : ℝ} {f φ : H → ℝ}
    {x y z : ℕ → H} {x₀ xStar zStar : H} (hC_cl : IsClosed C)
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_lip : TauCeti.HasLipschitzGrad L f (gradient f))
    (hstr : StrongConvexOn C σ φ) (hcont : ContinuousOn φ C) (hσ : 0 < σ) (hL : 0 < L)
    (hs_pos : 0 < s) (hs_le : s ≤ 1 / L)
    (hseq : IsConstrainedAccelMirrorSeq C σ s f φ x y z)
    (hx₀ : x₀ ∈ C) (hga₀ : HasGradientAt φ (z 0) x₀)
    (hxStar : xStar ∈ C)
    (hsubStar : ∀ w ∈ C, φ xStar + ⟪zStar, w - xStar⟫_ℝ ≤ φ w)
    {k : ℕ} (hk : 1 ≤ k) :
    f (y k) - f xStar ≤
      4 * bregmanDivergence φ xStar x₀ / ((k : ℝ) * ((k : ℝ) + 1) * σ * s) := by
  have htr := bregmanDivergence_constrainedConjugateReal_eq hC_cl hstr hcont hσ hx₀ hga₀
    hxStar hsubStar
  exact constrainedAccel_sub_le ⟨x₀, hx₀⟩ hC_cl hf_conv hf_lip hstr hcont hσ hL hs_pos hs_le
    hseq htr.2.1 htr.2.2 hk

/-- Inverse-cubic asymptotic convergence rate
$\min_{0 \le i \le k} \|y_{i+1} - x_i\|^2 = o(1 / k^3)$ for constrained accelerated mirror
descent when $0 < s < 1 / L$. -/
theorem constrainedAccel_min_step_norm_sq_isLittleO {C : Set H} {σ s L : ℝ} {f φ : H → ℝ}
    {x y z : ℕ → H} {xStar zStar : H} (hC_ne : C.Nonempty) (hC_cl : IsClosed C)
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_lip : TauCeti.HasLipschitzGrad L f (gradient f))
    (hstr : StrongConvexOn C σ φ) (hcont : ContinuousOn φ C) (hσ : 0 < σ) (hL : 0 < L)
    (hs_pos : 0 < s) (hs_lt : s < 1 / L)
    (hseq : IsConstrainedAccelMirrorSeq C σ s f φ x y z) (hxMin : IsMinOn f C xStar)
    (hzStar : gradient (constrainedConjugateReal C φ) zStar = xStar) :
    (fun k : ℕ ↦ (Finset.Iic k).inf' Finset.nonempty_Iic (fun i ↦ ‖y (i + 1) - x i‖ ^ 2))
      =o[Filter.atTop] (fun k : ℕ ↦ 1 / (k : ℝ) ^ 3) := by
  have hLs : L * s < 1 := (lt_div_iff₀' hL).mp hs_lt
  have hc : 0 < (1 - L * s) * σ / 2 := by
    have h1Ls : 0 < 1 - L * s := sub_pos.mpr hLs
    positivity
  refine inf'_Iic_isLittleO_inv_pow
    (E := constrainedAccelLyapunov C σ s f φ xStar zStar y z) hc
    (constrainedAccelLyapunov_nonneg hC_ne hC_cl hstr hcont hσ hs_pos.le hxMin hseq.y_mem)
    (fun _ ↦ sq_nonneg _) ⟨0, fun i _ ↦ ?_⟩
  have hstep := constrainedAccelLyapunov_sub_le hC_ne hC_cl hf_conv hf_lip hstr hcont hσ
    hs_pos.le hseq hzStar i
  have hquad :
      ((1 - L * s) * σ / 2) * (i : ℝ) ^ 2 ≤
        ((i : ℝ) + 1) * ((i : ℝ) + 2) * (1 - L * s) * σ / 2 := by
    have hpoly : (i : ℝ) ^ 2 ≤ ((i : ℝ) + 1) * ((i : ℝ) + 2) := by
      have hi_nn : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
      nlinarith
    have hrew :
        ((i : ℝ) + 1) * ((i : ℝ) + 2) * (1 - L * s) * σ / 2 =
          ((1 - L * s) * σ / 2) * (((i : ℝ) + 1) * ((i : ℝ) + 2)) := by ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_left hpoly hc.le
  have hmul := mul_le_mul_of_nonneg_right hquad (sq_nonneg ‖y (i + 1) - x i‖)
  linarith

end ConstrainedAccel

end Papers.arxiv_2308_03242
