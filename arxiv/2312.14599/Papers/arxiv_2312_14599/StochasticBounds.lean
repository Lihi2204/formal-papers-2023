module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacek Cyranka, Piotr B. Mucha, "A
   Polarization Opinion Model Inspired by Bounded Confidence Communications", arXiv:2312.14599
   (v1), https://arxiv.org/abs/2312.14599. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_14599.Defs
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Trajectory Lipschitz Bounds, Perturbation Stability, and Subadditivity

Foundational deterministic stability and subsample convexity estimates for Section 4 (Theorem 2) of
Jacek Cyranka and Piotr B. Mucha (*A Polarization Opinion Model Inspired by Bounded Confidence
Communications*, `arXiv:2312.14599v1`).

## Main declarations

* `Papers.arxiv_2312_14599.norm_detStep_sub_le`,
  `Papers.arxiv_2312_14599.norm_detTrajectory_sub_le`,
  `Papers.arxiv_2312_14599.norm_gradient_detTrajectory_sub_le`, and
  `Papers.arxiv_2312_14599.norm_thetaVec_detTrajectory_sub_le`: trajectory displacement and
  polarization-gradient Lipschitz bounds across time-splitting blocks.
* `Papers.arxiv_2312_14599.IsPerturbationStable` and
  `Papers.arxiv_2312_14599.friendVCH_locally_constant`: perturbation stability and local constancy
  of the deterministic leader selector `friendVCH`.
* `Papers.arxiv_2312_14599.sum_sup_inner_subsample_ge`: subadditivity of the directional support
  maximum across `p` subsamples.

## Source correspondence

* Section 4 (Theorem 2, Eqs. (22)–(26), and support-maximum subadditivity in Eq. (29)) of
  `arXiv:2312.14599v1`.
-/

public section

namespace Papers.arxiv_2312_14599

open scoped NNReal

noncomputable section

/-- One deterministic step moves each agent `k` by at most `Δt * R`, where `R` bounds the
pairwise distances of the configuration (`0 ≤ Δt`). -/
theorem norm_detStep_sub_le {N D : ℕ} [NeZero N] (g : EuclideanSpace ℝ (Fin D) → ℝ)
    {Δt R : ℝ} (hΔt : 0 ≤ Δt) (z : Config N D) (hR : ∀ i j, ‖z i - z j‖ ≤ R)
    (k : Fin N) :
    ‖detStep g Δt z k - z k‖ ≤ Δt * R := by
  have hdiff : detStep g Δt z k - z k = Δt • (z (friendVCH g z k) - z k) := by
    simp only [detStep_apply]
    module
  rw [hdiff, norm_smul, Real.norm_of_nonneg hΔt]
  exact mul_le_mul_of_nonneg_left (hR (friendVCH g z k) k) hΔt

/-- Over `l` discrete steps along `detTrajectory g Δt z₀`, each agent moves by at most
`l * Δt * R`. -/
theorem norm_detTrajectory_sub_le {N D : ℕ} [NeZero N] (g : EuclideanSpace ℝ (Fin D) → ℝ)
    {Δt R : ℝ} (hΔt : 0 ≤ Δt) (z₀ : Config N D)
    (hR : ∀ n i j, ‖detTrajectory g Δt z₀ n i - detTrajectory g Δt z₀ n j‖ ≤ R)
    (k : Fin N) (n l : ℕ) :
    ‖detTrajectory g Δt z₀ (n + l) k - detTrajectory g Δt z₀ n k‖ ≤ (l : ℝ) * Δt * R := by
  induction l with
  | zero =>
    simp
  | succ l ih =>
    have hsplit :
        detTrajectory g Δt z₀ (n + (l + 1)) k - detTrajectory g Δt z₀ n k =
          (detTrajectory g Δt z₀ ((n + l) + 1) k - detTrajectory g Δt z₀ (n + l) k) +
            (detTrajectory g Δt z₀ (n + l) k - detTrajectory g Δt z₀ n k) := by
      rw [← Nat.add_assoc]
      abel
    rw [hsplit]
    have hstep :
        ‖detTrajectory g Δt z₀ ((n + l) + 1) k - detTrajectory g Δt z₀ (n + l) k‖ ≤ Δt * R := by
      rw [detTrajectory_succ]
      exact norm_detStep_sub_le g hΔt _ (hR (n + l)) k
    calc
      ‖(detTrajectory g Δt z₀ ((n + l) + 1) k - detTrajectory g Δt z₀ (n + l) k) +
          (detTrajectory g Δt z₀ (n + l) k - detTrajectory g Δt z₀ n k)‖
        ≤ ‖detTrajectory g Δt z₀ ((n + l) + 1) k - detTrajectory g Δt z₀ (n + l) k‖ +
            ‖detTrajectory g Δt z₀ (n + l) k - detTrajectory g Δt z₀ n k‖ := norm_add_le _ _
      _ ≤ Δt * R + (l : ℝ) * Δt * R := add_le_add hstep ih
      _ = ((l + 1 : ℕ) : ℝ) * Δt * R := by push_cast; ring

/-- Pairwise gradient variation along `detTrajectory g Δt z₀` over `l` steps with `l * Δt ≤ Δt₀`
is bounded by `2 * M * R * Δt₀` when `gradient g` is `M`-Lipschitz. -/
theorem norm_gradient_detTrajectory_sub_le {N D : ℕ} [NeZero N]
    {g : EuclideanSpace ℝ (Fin D) → ℝ} {M : ℝ≥0} (hg : LipschitzWith M (gradient g))
    {Δt Δt₀ R : ℝ} (hΔt : 0 ≤ Δt) (z₀ : Config N D)
    (hR : ∀ n i j, ‖detTrajectory g Δt z₀ n i - detTrajectory g Δt z₀ n j‖ ≤ R)
    (k m : Fin N) {n l : ℕ} (hl : (l : ℝ) * Δt ≤ Δt₀) :
    ‖gradient g (detTrajectory g Δt z₀ (n + l) k - detTrajectory g Δt z₀ (n + l) m) -
        gradient g (detTrajectory g Δt z₀ n k - detTrajectory g Δt z₀ n m)‖ ≤
      2 * (M : ℝ) * R * Δt₀ := by
  have hR_nonneg : 0 ≤ R := le_trans (norm_nonneg _) (hR 0 0 0)
  have hlip := hg.norm_sub_le
    (detTrajectory g Δt z₀ (n + l) k - detTrajectory g Δt z₀ (n + l) m)
    (detTrajectory g Δt z₀ n k - detTrajectory g Δt z₀ n m)
  have harg :
      ‖(detTrajectory g Δt z₀ (n + l) k - detTrajectory g Δt z₀ (n + l) m) -
          (detTrajectory g Δt z₀ n k - detTrajectory g Δt z₀ n m)‖ ≤
        2 * ((l : ℝ) * Δt * R) := by
    have hrew :
        (detTrajectory g Δt z₀ (n + l) k - detTrajectory g Δt z₀ (n + l) m) -
            (detTrajectory g Δt z₀ n k - detTrajectory g Δt z₀ n m) =
          (detTrajectory g Δt z₀ (n + l) k - detTrajectory g Δt z₀ n k) -
            (detTrajectory g Δt z₀ (n + l) m - detTrajectory g Δt z₀ n m) := by
      abel
    rw [hrew]
    calc
      ‖(detTrajectory g Δt z₀ (n + l) k - detTrajectory g Δt z₀ n k) -
          (detTrajectory g Δt z₀ (n + l) m - detTrajectory g Δt z₀ n m)‖
        ≤ ‖detTrajectory g Δt z₀ (n + l) k - detTrajectory g Δt z₀ n k‖ +
            ‖detTrajectory g Δt z₀ (n + l) m - detTrajectory g Δt z₀ n m‖ := norm_sub_le _ _
      _ ≤ (l : ℝ) * Δt * R + (l : ℝ) * Δt * R :=
          add_le_add (norm_detTrajectory_sub_le g hΔt z₀ hR k n l)
            (norm_detTrajectory_sub_le g hΔt z₀ hR m n l)
      _ = 2 * ((l : ℝ) * Δt * R) := by ring
  calc
    ‖gradient g (detTrajectory g Δt z₀ (n + l) k - detTrajectory g Δt z₀ (n + l) m) -
        gradient g (detTrajectory g Δt z₀ n k - detTrajectory g Δt z₀ n m)‖
      ≤ (M : ℝ) *
          ‖(detTrajectory g Δt z₀ (n + l) k - detTrajectory g Δt z₀ (n + l) m) -
            (detTrajectory g Δt z₀ n k - detTrajectory g Δt z₀ n m)‖ := hlip
    _ ≤ (M : ℝ) * (2 * ((l : ℝ) * Δt * R)) :=
        mul_le_mul_of_nonneg_left harg M.coe_nonneg
    _ = 2 * (M : ℝ) * R * ((l : ℝ) * Δt) := by ring
    _ ≤ 2 * (M : ℝ) * R * Δt₀ := by
        have hMR : 0 ≤ 2 * (M : ℝ) * R := by positivity
        exact mul_le_mul_of_nonneg_left hl hMR

/-- Variation of the full polarization gradient `thetaVec g · k` along `detTrajectory g Δt z₀`
over `l` steps with `l * Δt ≤ Δt₀` is bounded by `2 * M * R * Δt₀`. -/
theorem norm_thetaVec_detTrajectory_sub_le {N D : ℕ} [NeZero N]
    {g : EuclideanSpace ℝ (Fin D) → ℝ} {M : ℝ≥0} (hg : LipschitzWith M (gradient g))
    {Δt Δt₀ R : ℝ} (hΔt : 0 ≤ Δt) (z₀ : Config N D)
    (hR : ∀ n i j, ‖detTrajectory g Δt z₀ n i - detTrajectory g Δt z₀ n j‖ ≤ R)
    (k : Fin N) {n l : ℕ} (hl : (l : ℝ) * Δt ≤ Δt₀) :
    ‖thetaVec g (detTrajectory g Δt z₀ (n + l)) k -
        thetaVec g (detTrajectory g Δt z₀ n) k‖ ≤
      2 * (M : ℝ) * R * Δt₀ := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hdiff :
      thetaVec g (detTrajectory g Δt z₀ (n + l)) k - thetaVec g (detTrajectory g Δt z₀ n) k =
        (1 / (N : ℝ)) • ∑ m : Fin N,
          (gradient g (detTrajectory g Δt z₀ (n + l) k - detTrajectory g Δt z₀ (n + l) m) -
            gradient g (detTrajectory g Δt z₀ n k - detTrajectory g Δt z₀ n m)) := by
    simp only [thetaVec_def, ← smul_sub, ← Finset.sum_sub_distrib]
  rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc
    (1 / (N : ℝ)) *
        ‖∑ m : Fin N,
          (gradient g (detTrajectory g Δt z₀ (n + l) k - detTrajectory g Δt z₀ (n + l) m) -
            gradient g (detTrajectory g Δt z₀ n k - detTrajectory g Δt z₀ n m))‖
      ≤ (1 / (N : ℝ)) *
          ∑ m : Fin N,
            ‖gradient g (detTrajectory g Δt z₀ (n + l) k - detTrajectory g Δt z₀ (n + l) m) -
              gradient g (detTrajectory g Δt z₀ n k - detTrajectory g Δt z₀ n m)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (1 / (N : ℝ)) * ∑ _m : Fin N, (2 * (M : ℝ) * R * Δt₀) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun m _ ↦ norm_gradient_detTrajectory_sub_le hg hΔt z₀ hR k m hl)
          (by positivity)
    _ = 2 * (M : ℝ) * R * Δt₀ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hN_pos.ne']

/-- Stability of the leader selection `friendVCH g z k` under perturbations of size `< δ` to both
the gradient vector `thetaVec g z k` and the agent positions `z`. -/
def IsPerturbationStable {N D : ℕ} [NeZero N] (g : EuclideanSpace ℝ (Fin D) → ℝ)
    (z : Config N D) (k : Fin N) (δ : ℝ) : Prop :=
  0 < δ ∧
    ∀ (Z : EuclideanSpace ℝ (Fin D)) (z' : Config N D),
      ‖Z‖ < δ → (∀ j, ‖z' j - z j‖ < δ) →
        argStarMax (vchIndices z') (vchIndices_nonempty z')
          (fun j ↦ inner ℝ (thetaVec g z k + Z) (z' j - z' k)) = friendVCH g z k

/-- Characterization of `IsPerturbationStable`. -/
@[simp]
theorem isPerturbationStable_iff {N D : ℕ} [NeZero N] (g : EuclideanSpace ℝ (Fin D) → ℝ)
    (z : Config N D) (k : Fin N) (δ : ℝ) :
    IsPerturbationStable g z k δ ↔
      0 < δ ∧
        ∀ (Z : EuclideanSpace ℝ (Fin D)) (z' : Config N D),
          ‖Z‖ < δ → (∀ j, ‖z' j - z j‖ < δ) →
            argStarMax (vchIndices z') (vchIndices_nonempty z')
              (fun j ↦ inner ℝ (thetaVec g z k + Z) (z' j - z' k)) = friendVCH g z k := by
  exact Iff.rfl

/-- Under Lipschitz gradient and perturbation stability at step `n₀`, the deterministic leader
`friendVCH` is locally constant on `[n₀, n₀ + l]` whenever `l * Δt ≤ Δt₀` and
`(2 * M * R + R + 1) * Δt₀ < δ`. -/
theorem friendVCH_locally_constant {N D : ℕ} [NeZero N]
    {g : EuclideanSpace ℝ (Fin D) → ℝ} {M : ℝ≥0} (hg : LipschitzWith M (gradient g))
    {Δt Δt₀ R δ : ℝ} (hΔt : 0 < Δt) (hΔt₀ : 0 < Δt₀) (z₀ : Config N D)
    (hR : ∀ n i j, ‖detTrajectory g Δt z₀ n i - detTrajectory g Δt z₀ n j‖ ≤ R)
    (k : Fin N) (n₀ : ℕ)
    (hstab : IsPerturbationStable g (detTrajectory g Δt z₀ n₀) k δ)
    (hsmall : (2 * (M : ℝ) * R + R + 1) * Δt₀ < δ)
    {l : ℕ} (hl : (l : ℝ) * Δt ≤ Δt₀) :
    friendVCH g (detTrajectory g Δt z₀ (n₀ + l)) k =
      friendVCH g (detTrajectory g Δt z₀ n₀) k := by
  have hR_nonneg : 0 ≤ R := le_trans (norm_nonneg _) (hR 0 0 0)
  have hMR_nonneg : 0 ≤ 2 * (M : ℝ) * R * Δt₀ := by positivity
  have hRΔ_nonneg : 0 ≤ R * Δt₀ := by positivity
  set z := detTrajectory g Δt z₀ n₀
  set z' := detTrajectory g Δt z₀ (n₀ + l)
  set Z := thetaVec g z' k - thetaVec g z k
  have hZ_norm : ‖Z‖ < δ := by
    have hstep : 2 * (M : ℝ) * R * Δt₀ < (2 * (M : ℝ) * R + R + 1) * Δt₀ := by linarith
    calc
      ‖Z‖ ≤ 2 * (M : ℝ) * R * Δt₀ :=
        norm_thetaVec_detTrajectory_sub_le hg hΔt.le z₀ hR k hl
      _ < (2 * (M : ℝ) * R + R + 1) * Δt₀ := hstep
      _ < δ := hsmall
  have hz'_norm : ∀ j, ‖z' j - z j‖ < δ := by
    intro j
    have hstep : Δt₀ * R ≤ (2 * (M : ℝ) * R + R + 1) * Δt₀ := by linarith
    calc
      ‖z' j - z j‖ ≤ (l : ℝ) * Δt * R := norm_detTrajectory_sub_le g hΔt.le z₀ hR j n₀ l
      _ ≤ Δt₀ * R := mul_le_mul_of_nonneg_right hl hR_nonneg
      _ ≤ (2 * (M : ℝ) * R + R + 1) * Δt₀ := hstep
      _ < δ := hsmall
  have hrewrite : thetaVec g z k + Z = thetaVec g z' k := add_sub_cancel _ _
  calc
    friendVCH g z' k =
        argStarMax (vchIndices z') (vchIndices_nonempty z')
          (fun j ↦ inner ℝ (thetaVec g z k + Z) (z' j - z' k)) := by
      rw [friendVCH_def, hrewrite]
    _ = friendVCH g z k := hstab.2 Z z' hZ_norm hz'_norm

/-- Subadditivity of the directional support maximum across `p` subsamples: the sum over
`r = 1, \dots, p` of `\max_{j \in VCH(\bar{z})} \theta_{S_r}[k] \cdot (z_j - z_k)` is at least `p`
times the maximum for the pooled gradient estimator
`\theta_{\mathrm{pool}} = \frac{1}{p} \sum_{r=1}^p \theta_{S_r}[k]`. -/
theorem sum_sup_inner_subsample_ge {N D p S : ℕ} [NeZero N] (hp : 0 < p)
    (g : EuclideanSpace ℝ (Fin D) → ℝ) (z : Config N D)
    (samples : Fin p → Fin S → Fin N) (k : Fin N) :
    let θ_pool := ((1 : ℝ) / p) • ∑ r : Fin p, thetaSubsample g z (samples r) k
    (p : ℝ) * (vchIndices z).sup' (vchIndices_nonempty z)
        (fun j ↦ inner ℝ θ_pool (z j - z k)) ≤
      ∑ r : Fin p, (vchIndices z).sup' (vchIndices_nonempty z)
        (fun j ↦ inner ℝ (thetaSubsample g z (samples r) k) (z j - z k)) := by
  intro θ_pool
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  set J := vchIndices z
  have hJ := vchIndices_nonempty z
  have hpointwise :
      ∀ j ∈ J,
        inner ℝ θ_pool (z j - z k) ≤
          (1 / (p : ℝ)) * ∑ r : Fin p,
            J.sup' hJ (fun j' ↦ inner ℝ (thetaSubsample g z (samples r) k) (z j' - z k)) := by
    intro j hj
    have hlin :
        inner ℝ θ_pool (z j - z k) =
          (1 / (p : ℝ)) * ∑ r : Fin p,
            inner ℝ (thetaSubsample g z (samples r) k) (z j - z k) := by
      simp only [θ_pool, inner_smul_left, sum_inner, RCLike.conj_to_real]
    rw [hlin]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ ?_) (by positivity)
    exact Finset.le_sup' (fun j' ↦ inner ℝ (thetaSubsample g z (samples r) k) (z j' - z k)) hj
  have hsup :
      J.sup' hJ (fun j ↦ inner ℝ θ_pool (z j - z k)) ≤
        (1 / (p : ℝ)) * ∑ r : Fin p,
          J.sup' hJ (fun j' ↦ inner ℝ (thetaSubsample g z (samples r) k) (z j' - z k)) :=
    Finset.sup'_le hJ _ hpointwise
  calc
    (p : ℝ) * J.sup' hJ (fun j ↦ inner ℝ θ_pool (z j - z k))
      ≤ (p : ℝ) * ((1 / (p : ℝ)) * ∑ r : Fin p,
          J.sup' hJ (fun j' ↦ inner ℝ (thetaSubsample g z (samples r) k) (z j' - z k))) :=
        mul_le_mul_of_nonneg_left hsup hp_pos.le
    _ = ∑ r : Fin p,
          J.sup' hJ (fun j' ↦ inner ℝ (thetaSubsample g z (samples r) k) (z j' - z k)) := by
        field_simp [hp_pos.ne']

end

end Papers.arxiv_2312_14599
