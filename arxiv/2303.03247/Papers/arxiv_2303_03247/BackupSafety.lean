module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamas G. Molnar, Aaron D. Ames,
   "Safety-Critical Control with Bounded Inputs via Reduced Order Models", arXiv:2303.03247
   (v1), https://arxiv.org/abs/2303.03247v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_03247.BackupFeasibility
public import Papers.arxiv_2303_03247.FlowRegularity

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Backup Set Safety Theorem

Formalization of Section II-B (Theorem 2, ) from Tamas G. Molnar and
Aaron D. Ames, *Safety-Critical Control with Bounded Inputs via Reduced Order Models*
(`arXiv:2303.03247v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `backup_controller_exists`, `HasInwardBackupDirection`, `hasInwardBackupDirection_zero`,
  `isClosed_backupEnlargedSet`, `mem_tangentConeAt_backupEnlargedSet`,
  `forward_invariant_backupEnlargedSet`, `backup_controller_forward_invariant_of_flow`,
  `backup_controller_forward_invariant`, `backup_set_safety`.

## Source correspondence & formalization notes

- `2022_acc.tex` (`arXiv:2303.03247v1`): Theorem 2; sensitivity IVP and optimization problems
  `(eq:backupOP)`,
  `(eq:backupOPdiscretized)`, `(eq:backupOProbust)` are in
  `Papers/arxiv_2303_03247/BackupOptimization.lean`.
- `disturbed_nagumo_viability` (along with the Bouligand tangent-cone and autonomous Nagumo
  viability lemmas) is imported from `Papers.arxiv_2303_03247.Nagumo`.
- `backup_controller_forward_invariant` and `backup_set_safety` discharge all backup-flow
  regularity hypotheses from `IsBackupData` and `ContDiff ℝ 1 (closedLoopField f g k_b)` via
  `Papers.arxiv_2303_03247.FlowRegularity`.
- Theorem 2 (`backup_controller_forward_invariant`, `backup_set_safety`) includes the explicit
  Mangasarian–Fromovitz inward-vector condition `HasInwardBackupDirection h h_b φ_b T` ruling out
  boundary pinch singularities on $\mathcal{S}_{\rm I}(T)$ for $T > 0$ (automatic at $T = 0$ via
  `hasInwardBackupDirection_zero`), and `backup_set_safety` includes compactness of
  $\mathcal{S}_{\rm I}(T)$ for the existence part; see `Papers/arxiv_2303_03247/README.md`
  (`## Formalization Notes`) and `Errata.lean`.
-/

public section

open Filter Metric Set Topology
open scoped InnerProductSpace Matrix.Norms.Elementwise NNReal

namespace Papers.arxiv_2303_03247

section BackupSafety

variable {n m : ℕ}

private lemma tendsto_rightSlope_of_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ 1 f) (x u : E) :
    Tendsto (fun t : ℝ ↦ t⁻¹ • (f (x + t • u) - f x)) (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ f x u)) := by
  have hfd : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • u) := by
    simpa only [zero_smul, add_zero] using (hf.differentiable one_ne_zero x).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • u) u 0 := by
    simpa [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x
  simpa only [Function.comp_def, zero_add, zero_smul, add_zero] using
    (hasDerivAt_iff_tendsto_slope_zero.mp (hfd.comp_hasDerivAt 0 hline)).mono_left
      (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt (Set.mem_Ioi.mp ht))

private lemma exists_pos_fderiv_of_ne_zero
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} (hL : L ≠ 0) :
    ∃ w : EuclideanSpace ℝ (Fin n), 0 < L w := by
  let w := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm L
  have hw_ne : w ≠ 0 := fun hw0 ↦
    hL (by simpa only [w, LinearIsometryEquiv.symm_apply_eq, map_zero] using hw0)
  refine ⟨w, ?_⟩
  have hinner : L w = inner ℝ w w :=
    (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := w) (y := L)).symm
  rw [hinner, real_inner_self_eq_norm_sq]
  exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hw_ne)

private lemma nonneg_of_pos_inv_mul {t val : ℝ} (ht : 0 < t) (h : 0 < t⁻¹ • (val - 0)) :
    0 ≤ val := by
  rw [sub_zero, smul_eq_mul] at h
  have hcancel : t * (t⁻¹ * val) = val := by rw [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
  linarith [mul_pos ht h]

private lemma exists_lipschitzWith_radialCutoff_backup
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hv : LocallyLipschitz v) {R : ℝ} :
    ∃ (L : ℝ≥0) (φ : EuclideanSpace ℝ (Fin n) → ℝ),
      (∀ y, 0 ≤ φ y) ∧
      (∀ y, ‖y‖ ≤ R → φ y = 1) ∧
      LipschitzWith L (fun y ↦ φ y • v y) := by
  let B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (R + 1)
  obtain ⟨Lv, hLv⟩ := (hv.locallyLipschitzOn (s := B)).exists_lipschitzOnWith_of_compact
    (isCompact_closedBall 0 (R + 1))
  obtain ⟨M₀, hM₀⟩ := ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n))
    (R + 1)).image_of_continuousOn hLv.continuousOn).isBounded.subset_closedBall 0
  let M : ℝ := max M₀ 0
  have hM : 0 ≤ M := le_max_right M₀ 0
  have hv_bound : ∀ y ∈ B, ‖v y‖ ≤ M := fun y hy ↦ by
    have hmem := hM₀ (mem_image_of_mem v hy)
    rw [mem_closedBall_zero_iff] at hmem
    exact hmem.trans (le_max_left M₀ 0)
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ max 0 (min 1 (R + 1 - ‖y‖))
  have hφ_nonneg : ∀ y, 0 ≤ φ y := fun _ ↦ le_max_left 0 _
  have hφ_le_one : ∀ y, φ y ≤ 1 := fun _ ↦ max_le zero_le_one (min_le_left 1 _)
  have hφ_one : ∀ y, ‖y‖ ≤ R → φ y = 1 := fun y hy ↦ by
    simp [φ, min_eq_left (by linarith : 1 ≤ R + 1 - ‖y‖)]
  have hφ_zero : ∀ y, R + 1 ≤ ‖y‖ → φ y = 0 := fun y hy ↦ by
    simp [φ, max_eq_left ((min_le_right 1 _).trans (by linarith : R + 1 - ‖y‖ ≤ 0))]
  have hφ_lip : ∀ y z, |φ y - φ z| ≤ ‖y - z‖ := fun y z ↦ by
    have h1 : |φ y - φ z| ≤ |min 1 (R + 1 - ‖y‖) - min 1 (R + 1 - ‖z‖)| := by
      simpa only [φ, Real.dist_eq, NNReal.coe_one, one_mul, id_eq] using
        (LipschitzWith.id.const_max 0).dist_le_mul (min 1 (R + 1 - ‖y‖)) (min 1 (R + 1 - ‖z‖))
    have h2 : |min 1 (R + 1 - ‖y‖) - min 1 (R + 1 - ‖z‖)| ≤ |‖y‖ - ‖z‖| := by
      simpa only [Real.dist_eq, NNReal.coe_one, one_mul, id_eq, sub_sub_sub_cancel_left,
        abs_sub_comm] using (LipschitzWith.id.const_min 1).dist_le_mul (R + 1 - ‖y‖) (R + 1 - ‖z‖)
    exact h1.trans (h2.trans (abs_norm_sub_norm_le y z))
  have hhalf : ∀ {y z : EuclideanSpace ℝ (Fin n)},
      y ∈ B → z ∉ B → ‖φ y • v y - φ z • v z‖ ≤ ((Lv : ℝ) + M) * ‖y - z‖ := fun {y z} hy hz ↦ by
    have hφz0 : φ z = 0 := hφ_zero z (not_le.mp (by simpa [B, mem_closedBall_zero_iff] using hz)).le
    rw [hφz0, zero_smul, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hφ_nonneg y)]
    have hφy_le : φ y ≤ ‖y - z‖ := by
      simpa only [hφz0, sub_zero, abs_of_nonneg (hφ_nonneg y)] using hφ_lip y z
    have h1 := mul_le_mul hφy_le (hv_bound y hy) (norm_nonneg _) (norm_nonneg _)
    nlinarith [Lv.coe_nonneg, norm_nonneg (y - z)]
  refine ⟨Lv + ⟨M, hM⟩, φ, hφ_nonneg, hφ_one, LipschitzWith.of_dist_le_mul fun y z ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm, show ((Lv + ⟨M, hM⟩ : ℝ≥0) : ℝ) = (Lv : ℝ) + M from rfl]
  by_cases hy : y ∈ B <;> by_cases hz : z ∈ B
  · have hsplit : φ y • v y - φ z • v z = φ y • (v y - v z) + (φ y - φ z) • v z := by
      rw [smul_sub, sub_smul]; abel
    have ht1 : ‖φ y • (v y - v z)‖ ≤ (Lv : ℝ) * ‖y - z‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hφ_nonneg y)]
      have hlip_yz : ‖v y - v z‖ ≤ (Lv : ℝ) * ‖y - z‖ := by
        simpa only [dist_eq_norm] using hLv.dist_le_mul y hy z hz
      simpa only [one_mul] using mul_le_mul (hφ_le_one y) hlip_yz (norm_nonneg _) zero_le_one
    have ht2 : ‖(φ y - φ z) • v z‖ ≤ M * ‖y - z‖ := by
      rw [norm_smul, Real.norm_eq_abs, mul_comm M]
      exact mul_le_mul (hφ_lip y z) (hv_bound z hz) (norm_nonneg _) (norm_nonneg _)
    have htri := (hsplit ▸ norm_add_le _ _ : ‖φ y • v y - φ z • v z‖ ≤ _)
    linarith
  · exact hhalf hy hz
  · rw [norm_sub_rev (φ y • v y), norm_sub_rev y z]; exact hhalf hz hy
  · rw [hφ_zero y (not_le.mp (by simpa [B] using hy)).le,
      hφ_zero z (not_le.mp (by simpa [B] using hz)).le, zero_smul, zero_smul, sub_self, norm_zero]
    positivity

/-- **Existence of a safe backup-compatible controller**: under backup assumptions
(`IsBackupData`), $C^1$ regularity of the closed-loop backup field $f + g k_{\rm b}$,
compactness of $\mathcal{S}_{\rm I}(T)$, and $k_{\rm b}(x) \in \mathcal{U}$ on
$\mathbb{R}^n$, there exist $\alpha, \alpha_{\rm b} \in \mathcal{K}_\infty$ and a locally
Lipschitz controller $k : \mathbb{R}^n \to \mathcal{U}$ satisfying the backup CBF inequalities
for all $x \in \mathcal{S}_{\rm I}(T)$. -/
theorem backup_controller_exists
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {h h_b : EuclideanSpace ℝ (Fin n) → ℝ}
    {k_b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hback : IsBackupData f g U h h_b k_b φ_b)
    (hfb_c1 : ContDiff ℝ 1 (closedLoopField f g k_b))
    {T : ℝ} (hT : 0 ≤ T)
    (hkb_U : ∀ x, k_b x ∈ U)
    (hSI_comp : IsCompact (backupEnlargedSet h h_b φ_b T)) :
    ∃ (α α_b : ℝ → ℝ) (k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)),
      ODE.IsClassKInf α ∧ ODE.IsClassKInf α_b ∧
      LocallyLipschitz k ∧ (∀ x, k x ∈ U) ∧
      ∀ x ∈ backupEnlargedSet h h_b φ_b T,
        (∀ θ ∈ Icc (0 : ℝ) T, -(α (h (φ_b θ x))) ≤ composedHDot h f g φ_b θ x (k x)) ∧
        -(α_b (h_b (φ_b T x))) ≤ composedHDot h_b f g φ_b T x (k x) :=
  let ⟨α, α_b, hα, hαb, hfeas⟩ := backup_feasibility hback hfb_c1 hT hSI_comp
  ⟨α, α_b, k_b, hα, hαb, hback.lip_kb, hkb_U, hfeas⟩

/-- **Mangasarian–Fromovitz inward-vector condition for $\mathcal{S}_{\rm I}(T)$**: at every
$x \in \mathcal{S}_{\rm I}(T)$, there exists a direction $w \in \mathbb{R}^n$ strictly increasing
all active boundary constraints $h(\phi_{\rm b}(\theta, x)) = 0$ ($\theta \in [0, T]$) and
$h_{\rm b}(\phi_{\rm b}(T, x)) = 0$. At $T = 0$, this holds automatically from
`IsRegularZeroLevel h_b`. -/
@[expose] def HasInwardBackupDirection
    (h h_b : EuclideanSpace ℝ (Fin n) → ℝ)
    (φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (T : ℝ) : Prop :=
  ∀ x ∈ backupEnlargedSet h h_b φ_b T,
    ∃ w : EuclideanSpace ℝ (Fin n),
      (∀ θ ∈ Icc (0 : ℝ) T, h (φ_b θ x) = 0 →
        0 < fderiv ℝ (fun y ↦ h (φ_b θ y)) x w) ∧
      (h_b (φ_b T x) = 0 →
        0 < fderiv ℝ (fun y ↦ h_b (φ_b T y)) x w)

theorem hasInwardBackupDirection_def (h h_b : EuclideanSpace ℝ (Fin n) → ℝ)
    (φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (T : ℝ) :
    HasInwardBackupDirection h h_b φ_b T =
      (∀ x ∈ backupEnlargedSet h h_b φ_b T, ∃ w : EuclideanSpace ℝ (Fin n),
        (∀ θ ∈ Icc (0 : ℝ) T, h (φ_b θ x) = 0 → 0 < fderiv ℝ (fun y ↦ h (φ_b θ y)) x w) ∧
        (h_b (φ_b T x) = 0 → 0 < fderiv ℝ (fun y ↦ h_b (φ_b T y)) x w)) := rfl

@[simp]
theorem hasInwardBackupDirection_iff {h h_b : EuclideanSpace ℝ (Fin n) → ℝ}
    {φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {T : ℝ} :
    HasInwardBackupDirection h h_b φ_b T ↔
      ∀ x ∈ backupEnlargedSet h h_b φ_b T, ∃ w : EuclideanSpace ℝ (Fin n),
        (∀ θ ∈ Icc (0 : ℝ) T, h (φ_b θ x) = 0 → 0 < fderiv ℝ (fun y ↦ h (φ_b θ y)) x w) ∧
        (h_b (φ_b T x) = 0 → 0 < fderiv ℝ (fun y ↦ h_b (φ_b T y)) x w) := Iff.rfl

/-- At horizon $T = 0$, `HasInwardBackupDirection` holds automatically whenever
$\mathcal{S}_{\rm b} \subseteq \mathcal{S}$, $\phi_{\rm b}(0, x) = x$, and $0$ is a regular
value of both $h$ and $h_{\rm b}$. -/
theorem hasInwardBackupDirection_zero
    {h h_b : EuclideanSpace ℝ (Fin n) → ℝ}
    {φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hsub : superlevelSet h_b ⊆ superlevelSet h)
    (hreg : IsRegularZeroLevel h) (hreg_b : IsRegularZeroLevel h_b)
    (hφ0 : ∀ x, φ_b 0 x = x) :
    HasInwardBackupDirection h h_b φ_b 0 := by
  intro x hx
  rw [backupEnlargedSet_zero hsub hφ0] at hx
  have hfun_h : (fun y ↦ h (φ_b 0 y)) = h := by ext y; rw [hφ0]
  have hfun_hb : (fun y ↦ h_b (φ_b 0 y)) = h_b := by ext y; rw [hφ0]
  by_cases hbx0 : h_b x = 0
  · obtain ⟨w, hw_pos⟩ := exists_pos_fderiv_of_ne_zero (hreg_b.2 x hbx0)
    refine ⟨w, fun θ hθ hx0 ↦ ?_, fun _ ↦ by rwa [hfun_hb]⟩
    obtain rfl : θ = 0 := by simpa using hθ
    rw [hφ0] at hx0
    rw [hfun_h]
    have hnonneg_dir : ∀ u : EuclideanSpace ℝ (Fin n),
        0 < fderiv ℝ h_b x u → 0 ≤ fderiv ℝ h x u := by
      intro u hu
      have hev := tendsto_rightSlope_of_contDiff hreg_b.1 x u (Ioi_mem_nhds hu)
      have hmem_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), x + t • u ∈ superlevelSet h := by
        filter_upwards [hev, self_mem_nhdsWithin] with t ht ht_pos
        rw [hbx0] at ht
        exact hsub (nonneg_of_pos_inv_mul (Set.mem_Ioi.mp ht_pos) ht)
      refine ge_of_tendsto (tendsto_rightSlope_of_contDiff hreg.1 x u) ?_
      filter_upwards [hmem_ev, self_mem_nhdsWithin] with t ht ht_pos
      rw [hx0, sub_zero, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr (Set.mem_Ioi.mp ht_pos).le) (mem_superlevelSet_iff.mp ht)
    refine lt_of_le_of_ne (hnonneg_dir w hw_pos) fun heq ↦ ?_
    apply hreg.2 x hx0
    ext v
    have hdir_nonneg : ∀ u : EuclideanSpace ℝ (Fin n), 0 ≤ fderiv ℝ h x u := by
      intro u
      let s : ℝ := fderiv ℝ h_b x w / (2 * (|fderiv ℝ h_b x u| + 1))
      have hs_pos : 0 < s := by dsimp [s]; positivity
      have hb_comb : 0 < fderiv ℝ h_b x (w + s • u) := by
        rw [map_add, map_smul, smul_eq_mul]
        have hmul_le : s * |fderiv ℝ h_b x u| ≤ fderiv ℝ h_b x w / 2 := by
          dsimp [s]
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [abs_nonneg (fderiv ℝ h_b x u)]
        have hneg : -(s * |fderiv ℝ h_b x u|) ≤ s * fderiv ℝ h_b x u := by
          rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_abs_le _) hs_pos.le
        linarith [hw_pos]
      have hh_comb := hnonneg_dir (w + s • u) hb_comb
      rw [map_add, map_smul, smul_eq_mul, ← heq, zero_add] at hh_comb
      exact nonneg_of_mul_nonneg_right hh_comb hs_pos
    simp only [zero_apply]
    linarith [hdir_nonneg v, show 0 ≤ -(fderiv ℝ h x v) by simpa [map_neg] using hdir_nonneg (-v)]
  · by_cases hx0 : h x = 0
    · obtain ⟨w, hw_pos⟩ := exists_pos_fderiv_of_ne_zero (hreg.2 x hx0)
      refine ⟨w, fun θ hθ _ ↦ ?_, fun h0 ↦ (hbx0 (by rwa [hφ0] at h0)).elim⟩
      obtain rfl : θ = 0 := by simpa using hθ
      rwa [hfun_h]
    · refine ⟨0, fun θ hθ h0 ↦ (hx0 ?_).elim, fun h0 ↦ (hbx0 (by rwa [hφ0] at h0)).elim⟩
      obtain rfl : θ = 0 := by simpa using hθ
      rwa [hφ0] at h0

/-- Closedness of the enlarged backup set $\mathcal{S}_{\rm I}(T)$ whenever $h$, $h_{\rm b}$,
and $\phi_{\rm b}(\theta, \cdot)$ ($\theta \in [0, T]$) are continuous. -/
theorem isClosed_backupEnlargedSet
    {h h_b : EuclideanSpace ℝ (Fin n) → ℝ}
    {φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {T : ℝ} (hT : 0 ≤ T) (hh : Continuous h) (hh_b : Continuous h_b)
    (hφ_cont : ∀ θ ∈ Icc (0 : ℝ) T, Continuous (fun x ↦ φ_b θ x)) :
    IsClosed (backupEnlargedSet h h_b φ_b T) := by
  have heq : backupEnlargedSet h h_b φ_b T =
      (⋂ θ ∈ Icc (0 : ℝ) T, {x | 0 ≤ h (φ_b θ x)}) ∩ {x | 0 ≤ h_b (φ_b T x)} := by
    ext x; simp [mem_backupEnlargedSet_iff]
  rw [heq]
  exact IsClosed.inter (isClosed_biInter fun θ hθ ↦ isClosed_Ici.preimage (hh.comp (hφ_cont θ hθ)))
    (isClosed_Ici.preimage (hh_b.comp (hφ_cont T ⟨hT, le_rfl⟩)))

/-- **Bouligand tangent-cone criterion for $\mathcal{S}_{\rm I}(T)$**: under $C^1$ regularity
of $h$, $h_{\rm b}$, and $\phi_{\rm b}(\theta, \cdot)$, joint continuity of $\phi_{\rm b}$ and
the sensitivity gradient on $[0, T] \times \mathbb{R}^n$, and
`HasInwardBackupDirection h h_b φ_b T`, any vector $v \in \mathbb{R}^n$ having nonnegative
directional derivatives along all active constraints at $x \in \mathcal{S}_{\rm I}(T)$ belongs to
`tangentConeAt ℝ≥0 (backupEnlargedSet h h_b φ_b T) x`. -/
theorem mem_tangentConeAt_backupEnlargedSet
    {h h_b : EuclideanSpace ℝ (Fin n) → ℝ}
    {φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {T : ℝ} (hT : 0 ≤ T)
    (hh : ContDiff ℝ 1 h) (hh_b : ContDiff ℝ 1 h_b)
    (hφ_cont : ContinuousOn (Function.uncurry φ_b) (Icc (0 : ℝ) T ×ˢ univ))
    (hφ_smooth : ∀ θ ∈ Icc (0 : ℝ) T, ContDiff ℝ 1 (fun x ↦ φ_b θ x))
    (hfd_h_cont : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ fderiv ℝ (fun y ↦ h (φ_b p.1 y)) p.2)
      (Icc (0 : ℝ) T ×ˢ univ))
    (hinw : HasInwardBackupDirection h h_b φ_b T)
    {x v : EuclideanSpace ℝ (Fin n)} (hx : x ∈ backupEnlargedSet h h_b φ_b T)
    (hv_h : ∀ θ ∈ Icc (0 : ℝ) T, h (φ_b θ x) = 0 →
      0 ≤ fderiv ℝ (fun y ↦ h (φ_b θ y)) x v)
    (hv_hb : h_b (φ_b T x) = 0 → 0 ≤ fderiv ℝ (fun y ↦ h_b (φ_b T y)) x v) :
    v ∈ tangentConeAt ℝ≥0 (backupEnlargedSet h h_b φ_b T) x := by
  obtain ⟨w, hw_h, hw_hb⟩ := hinw x hx
  have hpert : ∀ ε : ℝ, 0 < ε →
      v + ε • w ∈ tangentConeAt ℝ≥0 (backupEnlargedSet h h_b φ_b T) x := by
    intro ε hε
    set d : EuclideanSpace ℝ (Fin n) := v + ε • w
    have hd_h_pos : ∀ θ ∈ Icc (0 : ℝ) T, h (φ_b θ x) = 0 →
        0 < fderiv ℝ (fun y ↦ h (φ_b θ y)) x d := by
      intro θ hθ hx0
      simp only [d, map_add, map_smul, smul_eq_mul]
      linarith [hv_h θ hθ hx0, mul_pos hε (hw_h θ hθ hx0)]
    have hd_hb_pos : h_b (φ_b T x) = 0 → 0 < fderiv ℝ (fun y ↦ h_b (φ_b T y)) x d := by
      intro hx0
      simp only [d, map_add, map_smul, smul_eq_mul]
      linarith [hv_hb hx0, mul_pos hε (hw_hb hx0)]
    have hθ_ball : ∀ θ : Icc (0 : ℝ) T, ∃ r > 0,
        ∀ θ' ∈ ball θ r, ∀ t ∈ Icc (0 : ℝ) r, 0 ≤ h (φ_b θ'.1 (x + t • d)) := by
      intro θ
      rcases lt_or_eq_of_le (mem_superlevelSet_iff.mp ((mem_backupEnlargedSet_iff.mp hx).1 θ.1 θ.2))
        with hpos | hx0
      · have hline_cont : Continuous (fun t : ℝ ↦ x + t • d) :=
          continuous_const.add (continuous_id.smul continuous_const)
        have hφ_line : Continuous (fun q : Icc (0 : ℝ) T × ℝ ↦ φ_b q.1.1 (x + q.2 • d)) :=
          hφ_cont.comp_continuous (continuous_subtype_val.prodMap hline_cont)
            (fun q ↦ ⟨q.1.2, trivial⟩)
        have hc : ContinuousAt
            (fun q : Icc (0 : ℝ) T × ℝ ↦ h (φ_b q.1.1 (x + q.2 • d))) (θ, 0) :=
          (hh.continuous.comp hφ_line).continuousAt
        obtain ⟨r₀, hr₀, hball⟩ :=
          Metric.continuousAt_iff.mp hc (h (φ_b θ.1 x) / 2) (half_pos hpos)
        refine ⟨r₀ / 2, half_pos hr₀, fun θ' hθ' t ht ↦ ?_⟩
        have hdist : dist (θ', t) (θ, (0 : ℝ)) < r₀ := by
          refine max_lt (lt_trans hθ' (half_lt_self hr₀)) ?_
          rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
          exact lt_of_le_of_lt ht.2 (half_lt_self hr₀)
        have hval := hball hdist
        simp only [zero_smul, add_zero, Real.dist_eq] at hval
        linarith [(abs_lt.mp hval).1]
      · have hder_pos : 0 < fderiv ℝ (fun y ↦ h (φ_b θ.1 y)) x d := hd_h_pos θ.1 θ.2 hx0.symm
        have hder_cont : ContinuousWithinAt
            (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ fderiv ℝ (fun y ↦ h (φ_b p.1 y)) p.2 d)
            (Icc (0 : ℝ) T ×ˢ univ) (θ.1, x) :=
          (hfd_h_cont.clm_apply continuousOn_const) (θ.1, x) ⟨θ.2, trivial⟩
        obtain ⟨r₀, hr₀, hball⟩ := Metric.continuousWithinAt_iff.mp hder_cont
          (fderiv ℝ (fun y ↦ h (φ_b θ.1 y)) x d / 2) (half_pos hder_pos)
        let r : ℝ := r₀ / (‖d‖ + 1)
        have hr : 0 < r := by dsimp [r]; positivity
        refine ⟨r, hr, fun θ' hθ' t ht ↦ ?_⟩
        rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
        · simpa using (mem_backupEnlargedSet_iff.mp hx).1 θ'.1 θ'.2
        · have hr_le : r ≤ r₀ := div_le_self hr₀.le (by linarith [norm_nonneg d])
          have hseg_der : ∀ s ∈ Ioo (0 : ℝ) t,
              HasDerivAt (fun τ : ℝ ↦ h (φ_b θ'.1 (x + τ • d)))
                (fderiv ℝ (fun z ↦ h (φ_b θ'.1 z)) (x + s • d) d) s := fun s _ ↦ by
            have hfd_at : HasFDerivAt (fun z ↦ h (φ_b θ'.1 z))
                (fderiv ℝ (fun z ↦ h (φ_b θ'.1 z)) (x + s • d)) (x + s • d) :=
              ((hh.comp (hφ_smooth θ'.1 θ'.2)).differentiable one_ne_zero (x + s • d)).hasFDerivAt
            have hline : HasDerivAt (fun τ : ℝ ↦ x + τ • d) d s := by
              simpa [one_smul] using ((hasDerivAt_id s).smul_const d).const_add x
            simpa only [Function.comp_def] using hfd_at.comp_hasDerivAt s hline
          obtain ⟨c, hc, hmvt⟩ := exists_hasDerivAt_eq_slope
            (fun τ : ℝ ↦ h (φ_b θ'.1 (x + τ • d)))
            (fun s ↦ fderiv ℝ (fun z ↦ h (φ_b θ'.1 z)) (x + s • d) d) ht_pos
            (((hh.comp (hφ_smooth θ'.1 θ'.2)).continuous.comp
              (continuous_const.add (continuous_id.smul continuous_const))).continuousOn)
            hseg_der
          simp only [zero_smul, add_zero, sub_zero] at hmvt
          have hc_dist : dist (θ'.1, x + c • d) (θ.1, x) < r₀ := by
            refine max_lt (lt_of_lt_of_le hθ' hr_le) ?_
            rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
              abs_of_nonneg hc.1.le]
            calc c * ‖d‖ ≤ r * ‖d‖ :=
                  mul_le_mul_of_nonneg_right (hc.2.le.trans ht.2) (norm_nonneg d)
              _ < r * (‖d‖ + 1) := mul_lt_mul_of_pos_left (by linarith) hr
              _ = r₀ := div_mul_cancel₀ r₀ (by positivity)
          have hval := hball ⟨θ'.2, trivial⟩ hc_dist
          rw [Real.dist_eq] at hval
          have hpos_der : 0 < fderiv ℝ (fun z ↦ h (φ_b θ'.1 z)) (x + c • d) d := by
            linarith [(abs_lt.mp hval).1]
          have hbase : 0 ≤ h (φ_b θ'.1 x) := (mem_backupEnlargedSet_iff.mp hx).1 θ'.1 θ'.2
          linarith [(div_pos_iff_of_pos_right ht_pos).mp (hmvt ▸ hpos_der)]
    have h_hb_ball : ∃ r_b > 0, ∀ t ∈ Icc (0 : ℝ) r_b, 0 ≤ h_b (φ_b T (x + t • d)) := by
      rcases lt_or_eq_of_le (mem_superlevelSet_iff.mp (mem_backupEnlargedSet_iff.mp hx).2)
        with hpos | hx0
      · have hc : ContinuousAt (fun t : ℝ ↦ h_b (φ_b T (x + t • d))) 0 :=
          (hh_b.continuous.comp ((hφ_smooth T ⟨hT, le_rfl⟩).continuous.comp
            (continuous_const.add (continuous_id.smul continuous_const)))).continuousAt
        obtain ⟨r₀, hr₀, hball⟩ := Metric.continuousAt_iff.mp hc (h_b (φ_b T x) / 2) (half_pos hpos)
        refine ⟨r₀ / 2, half_pos hr₀, fun t ht ↦ ?_⟩
        have hdist : dist t (0 : ℝ) < r₀ := by
          rw [Real.dist_eq, sub_zero,
            abs_of_nonneg ht.1]; exact lt_of_le_of_lt ht.2 (half_lt_self hr₀)
        have hval := hball hdist
        simp only [zero_smul, add_zero, Real.dist_eq] at hval
        linarith [(abs_lt.mp hval).1]
      · have hder_pos : 0 < fderiv ℝ (fun y ↦ h_b (φ_b T y)) x d := hd_hb_pos hx0.symm
        have hev := tendsto_rightSlope_of_contDiff (hh_b.comp (hφ_smooth T ⟨hT, le_rfl⟩)) x d
          (Ioi_mem_nhds hder_pos)
        obtain ⟨r_b, hr_b, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev
        refine ⟨r_b / 2, half_pos hr_b, fun t ht ↦ ?_⟩
        rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
        · simpa using (mem_backupEnlargedSet_iff.mp hx).2
        · have hmem_ball : t ∈ Metric.ball (0 : ℝ) r_b ∩ Ioi 0 :=
            ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; linarith [ht.2,
              hr_b],
              Set.mem_Ioi.mpr ht_pos⟩
          exact nonneg_of_pos_inv_mul ht_pos
            (by simpa only [Function.comp_def, Set.mem_preimage, Set.mem_Ioi, hx0.symm] using
              hball hmem_ball)
    choose r hr_pos hr_ball using hθ_ball
    obtain ⟨r_b, hrb_pos, hrb_ball⟩ := h_hb_ball
    have : CompactSpace (Icc (0 : ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun θ : Icc (0 : ℝ) T ↦ ball θ (r θ))
      (fun _ ↦ isOpen_ball) (fun θ _ ↦ mem_iUnion.mpr ⟨θ, mem_ball_self (hr_pos θ)⟩)
    have hs_ne : s.Nonempty := by
      rcases s.eq_empty_or_nonempty with rfl | hne
      · have hmem := hs (mem_univ (⟨0, ⟨le_rfl, hT⟩⟩ : Icc (0 : ℝ) T)); simp at hmem
      · exact hne
    let δ : ℝ := min r_b (s.inf' hs_ne r)
    have hδ : 0 < δ := lt_min hrb_pos ((Finset.lt_inf'_iff hs_ne).mpr fun θ _ ↦ hr_pos θ)
    rw [mem_tangentConeAt_nnreal_iff_seq]
    let step : ℕ → ℝ := fun k ↦ (δ / 2) / ((k : ℝ) + 1)
    have hstep_pos : ∀ k, 0 < step k := fun _ ↦ by positivity
    have hstep_le : ∀ k, step k ≤ δ := fun k ↦ by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      linarith [div_le_self (by positivity : 0 ≤ δ / 2) hk1]
    have hstep_lim : Tendsto step atTop (𝓝 0) := by
      simpa only [step, zero_div] using
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine ⟨step, fun k ↦ x + step k • d, hstep_pos, hstep_lim, fun k ↦ ?_, ?_⟩
    · rw [mem_backupEnlargedSet_iff]
      refine ⟨fun θ hθ ↦ ?_, hrb_ball (step k) ⟨(hstep_pos k).le,
        (hstep_le k).trans (min_le_left _ _)⟩⟩
      have hmem := hs (mem_univ (⟨θ, hθ⟩ : Icc (0 : ℝ) T))
      rw [mem_iUnion] at hmem; obtain ⟨θ₀, hmem⟩ := hmem
      rw [mem_iUnion] at hmem; obtain ⟨hθ₀_s, hball_θ⟩ := hmem
      exact hr_ball θ₀ ⟨θ, hθ⟩ hball_θ (step k)
        ⟨(hstep_pos k).le, (hstep_le k).trans ((min_le_right _ _).trans (Finset.inf'_le r hθ₀_s))⟩
    · have hseq_eq : (fun k ↦ (step k)⁻¹ • ((x + step k • d) - x)) = fun _ ↦ d := by
        ext k; rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (hstep_pos k).ne', one_smul]
      rw [hseq_eq]; exact tendsto_const_nhds
  have hlim : Tendsto (fun k : ℕ ↦ v + ((1 : ℝ) / ((k : ℝ) + 1)) • w) atTop (𝓝 v) := by
    have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [zero_smul, add_zero] using tendsto_const_nhds.add (h0.smul_const w)
  exact (isClosed_tangentConeAt (backupEnlargedSet h h_b φ_b T) x).mem_of_tendsto hlim
    (Eventually.of_forall fun k ↦ hpert ((1 : ℝ) / ((k : ℝ) + 1)) (by positivity))

/-- **Nagumo forward invariance of `backupEnlargedSet` along a locally Lipschitz field**: if
$H, H_{\rm b} \in C^1$, $\Phi_{\rm b}$ is continuous on $[0, T] \times \mathbb{R}^n$, $C^1$ in
state, and has continuous spatial derivative on $[0, T] \times \mathbb{R}^n$,
`HasInwardBackupDirection H H_b Φ_b T` holds, and $V : \mathbb{R}^n \to \mathbb{R}^n$ is locally
Lipschitz with nonnegative active boundary directional derivatives on $\mathcal{S}_{\rm I}(T)$,
then $\mathcal{S}_{\rm I}(T)$ is forward invariant along global forward solutions of
$\dot{x} = V(x)$. -/
theorem forward_invariant_backupEnlargedSet
    {V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h h_b : EuclideanSpace ℝ (Fin n) → ℝ}
    {φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {T : ℝ} (hT : 0 ≤ T) (hh : ContDiff ℝ 1 h) (hh_b : ContDiff ℝ 1 h_b)
    (hV : LocallyLipschitz V)
    (hφ_cont : ContinuousOn (Function.uncurry φ_b) (Icc (0 : ℝ) T ×ˢ univ))
    (hφ_smooth : ∀ θ ∈ Icc (0 : ℝ) T, ContDiff ℝ 1 (fun x ↦ φ_b θ x))
    (hfd_h_cont : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ fderiv ℝ (fun y ↦ h (φ_b p.1 y)) p.2)
      (Icc (0 : ℝ) T ×ˢ univ))
    (hinw : HasInwardBackupDirection h h_b φ_b T)
    (hbdry : ∀ x ∈ backupEnlargedSet h h_b φ_b T,
      (∀ θ ∈ Icc (0 : ℝ) T, h (φ_b θ x) = 0 →
        0 ≤ (fderiv ℝ (fun y ↦ h (φ_b θ y)) x) (V x)) ∧
      (h_b (φ_b T x) = 0 →
        0 ≤ (fderiv ℝ (fun y ↦ h_b (φ_b T y)) x) (V x))) :
    ODE.IsForwardInvariant V (backupEnlargedSet h h_b φ_b T) := by
  intro x₀ hx₀ γ hγ T₀ hT₀
  obtain ⟨R₀, hR₀⟩ := (isCompact_Icc.image_of_continuousOn
    (hγ.continuousOn.mono Icc_subset_Ici_self)).isBounded.subset_closedBall 0
  have hγ_norm : ∀ t ∈ Icc 0 T₀, ‖γ t‖ ≤ R₀ := fun t ht ↦ by
    have hmem := hR₀ (mem_image_of_mem γ ht); rwa [mem_closedBall_zero_iff] at hmem
  obtain ⟨L, φ, hφ_nonneg, hφ_one, hcut_lip⟩ := exists_lipschitzWith_radialCutoff_backup hV
  let v_cut : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y ↦ φ y • V y
  have htan_cut : ∀ x ∈ backupEnlargedSet h h_b φ_b T,
      v_cut x ∈ tangentConeAt ℝ≥0 (backupEnlargedSet h h_b φ_b T) x := fun x hx ↦
    smul_mem_tangentConeAt
      (mem_tangentConeAt_backupEnlargedSet hT hh hh_b hφ_cont hφ_smooth hfd_h_cont hinw hx
        (hbdry x hx).1 (hbdry x hx).2) ⟨φ x, hφ_nonneg x⟩
  let γ_ext : ℝ → EuclideanSpace ℝ (Fin n) :=
    fun t ↦ if 0 ≤ t then γ t else γ 0 + t • v_cut (γ 0)
  have hγ_ext_nonneg : ∀ {t : ℝ}, 0 ≤ t → γ_ext t = γ t := fun ht ↦ ite_eq_left_iff.mpr (by tauto)
  have hγ0_eq : v_cut (γ 0) = V (γ 0) := by
    dsimp [v_cut]; rw [hφ_one (γ 0) (hγ_norm 0 ⟨le_rfl, hT₀⟩), one_smul]
  have hγ_ext_deriv : ∀ t ∈ Icc 0 T₀, HasDerivAt γ_ext (v_cut (γ_ext t)) t := by
    intro t ht
    rw [hγ_ext_nonneg ht.1, show v_cut (γ t) = V (γ t) by
      dsimp [v_cut]; rw [hφ_one (γ t) (hγ_norm t ht), one_smul]]
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · have hright : HasDerivWithinAt γ_ext (V (γ 0)) (Ici 0) 0 :=
        (hγ.hasDerivWithinAt le_rfl).congr (fun s hs ↦ hγ_ext_nonneg hs) (hγ_ext_nonneg le_rfl)
      have hleft_line : HasDerivAt (fun s : ℝ ↦ γ 0 + s • v_cut (γ 0)) (V (γ 0)) 0 := by
        simpa [one_smul, hγ0_eq] using
          ((hasDerivAt_id (0 : ℝ)).smul_const (v_cut (γ 0))).const_add (γ 0)
      have hleft : HasDerivWithinAt γ_ext (V (γ 0)) (Iic 0) 0 := by
        refine hleft_line.hasDerivWithinAt.congr (fun s hs ↦ ?_) (by simp [hγ_ext_nonneg le_rfl])
        rcases eq_or_lt_of_le (Set.mem_Iic.mp hs) with rfl | hs_neg
        · simp [hγ_ext_nonneg le_rfl]
        · exact ite_eq_right_iff.mpr (fun h ↦ (not_le.mpr hs_neg h).elim)
      rw [← hasDerivWithinAt_univ, ← Iic_union_Ici]; exact hleft.union hright
    · exact ((hγ.hasDerivWithinAt ht.1).hasDerivAt (Ici_mem_nhds ht_pos)).congr_of_eventuallyEq
        (by filter_upwards [Ioi_mem_nhds ht_pos] with s hs
            exact hγ_ext_nonneg (Set.mem_Ioi.mp hs).le)
  have hγ_ext_0 : γ_ext 0 ∈ backupEnlargedSet h h_b φ_b T := by
    rw [hγ_ext_nonneg le_rfl, hγ.apply_zero]; exact hx₀
  have hmem := nagumo_viability (isClosed_backupEnlargedSet hT hh.continuous hh_b.continuous
    (fun θ hθ ↦ (hφ_smooth θ hθ).continuous)) hcut_lip htan_cut hγ_ext_0 hγ_ext_deriv T₀ ⟨hT₀,
      le_rfl⟩
  rwa [hγ_ext_nonneg hT₀] at hmem

/-- **Forward invariance of $\mathcal{S}_{\rm I}(T)$ under the backup CBF condition
(flow-regularity explicit form)**: any locally Lipschitz controller $k : \mathbb{R}^n \to
\mathbb{R}^m$ satisfying the backup CBF inequalities for all $x \in \mathcal{S}_{\rm I}(T)$ with
$\alpha, \alpha_{\rm b} \in \mathcal{K}_\infty$ renders $\mathcal{S}_{\rm I}(T)$ forward
invariant along the closed-loop system $\dot{x} = f(x) + g(x) k(x)$. -/
theorem backup_controller_forward_invariant_of_flow
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {h h_b : EuclideanSpace ℝ (Fin n) → ℝ}
    {φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {α α_b : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (hh : ContDiff ℝ 1 h) (hh_b : ContDiff ℝ 1 h_b)
    (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) (hk : LocallyLipschitz k)
    (hφ_cont : ContinuousOn (Function.uncurry φ_b) (Icc (0 : ℝ) T ×ˢ univ))
    (hφ_smooth : ∀ θ ∈ Icc (0 : ℝ) T, ContDiff ℝ 1 (fun x ↦ φ_b θ x))
    (hfd_h_cont : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ fderiv ℝ (fun y ↦ h (φ_b p.1 y)) p.2)
      (Icc (0 : ℝ) T ×ˢ univ))
    (hinw : HasInwardBackupDirection h h_b φ_b T)
    (hα : ODE.IsClassKInf α) (hαb : ODE.IsClassKInf α_b)
    (hcond : ∀ x ∈ backupEnlargedSet h h_b φ_b T,
      (∀ θ ∈ Icc (0 : ℝ) T,
        -(α (h (φ_b θ x))) ≤ composedHDot h f g φ_b θ x (k x)) ∧
      -(α_b (h_b (φ_b T x))) ≤ composedHDot h_b f g φ_b T x (k x)) :
    IsForwardInvariantClosedLoop f g k (backupEnlargedSet h h_b φ_b T) :=
  forward_invariant_backupEnlargedSet hT hh hh_b (locallyLipschitz_closedLoopField hf hg hk)
    hφ_cont hφ_smooth hfd_h_cont hinw fun x hx ↦
    ⟨fun θ hθ hx0 ↦ by
      have h1 := (hcond x hx).1 θ hθ; rwa [hx0, hα.isClassK.map_zero, neg_zero] at h1,
     fun hx0 ↦ by
      have h1 := (hcond x hx).2; rwa [hx0, hαb.isClassK.map_zero, neg_zero] at h1⟩

/-- **Forward invariance of $\mathcal{S}_{\rm I}(T)$ under the backup CBF condition (Theorem 2,
forward invariance part)**: under `IsBackupData`, $C^1$ regularity of the closed-loop backup field
$f + g k_{\rm b}$, and `HasInwardBackupDirection`, any locally Lipschitz controller
$k : \mathbb{R}^n \to \mathbb{R}^m$ satisfying the backup CBF inequalities for all
$x \in \mathcal{S}_{\rm I}(T)$ with $\alpha, \alpha_{\rm b} \in \mathcal{K}_\infty$ renders
$\mathcal{S}_{\rm I}(T)$ forward invariant along $\dot{x} = f(x) + g(x) k(x)$. -/
theorem backup_controller_forward_invariant
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {k k_b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {h h_b : EuclideanSpace ℝ (Fin n) → ℝ}
    {φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {α α_b : ℝ → ℝ} {T : ℝ}
    (hback : IsBackupData f g U h h_b k_b φ_b)
    (hfb_c1 : ContDiff ℝ 1 (closedLoopField f g k_b))
    (hT : 0 ≤ T)
    (hinw : HasInwardBackupDirection h h_b φ_b T)
    (hα : ODE.IsClassKInf α) (hαb : ODE.IsClassKInf α_b)
    (hk : LocallyLipschitz k)
    (hcond : ∀ x ∈ backupEnlargedSet h h_b φ_b T,
      (∀ θ ∈ Icc (0 : ℝ) T,
        -(α (h (φ_b θ x))) ≤ composedHDot h f g φ_b θ x (k x)) ∧
      -(α_b (h_b (φ_b T x))) ≤ composedHDot h_b f g φ_b T x (k x)) :
    IsForwardInvariantClosedLoop f g k (backupEnlargedSet h h_b φ_b T) :=
  backup_controller_forward_invariant_of_flow hT hback.reg_h.1 hback.reg_hb.1
    hback.lip_f hback.lip_g hk
    (continuousOn_flow_of_contDiff hfb_c1 hback.flow_sol hT)
    (fun _ hθ ↦ contDiff_flow_of_isGlobalForwardODESol hfb_c1 hback.flow_sol hθ.1)
    (continuousOn_fderiv_comp_flow_of_isGlobalForwardODESol
      hfb_c1 hback.flow_sol hT hback.reg_h.1)
    hinw hα hαb hcond

/-- **Backup set safety theorem (Section II-B, Theorem 2, )**: under backup
assumptions (`IsBackupData`), $C^1$ regularity of the closed-loop backup field $f + g k_{\rm b}$,
input admissibility $k_{\rm b}(x) \in \mathcal{U}$ on $\mathbb{R}^n$, compactness of
$\mathcal{S}_{\rm I}(T)$, and the inward-direction condition `HasInwardBackupDirection`:
1. $\mathcal{S}_{\rm I}(T) \subseteq \mathcal{S}$;
2. there exist $\alpha, \alpha_{\rm b} \in \mathcal{K}_\infty$ and a locally Lipschitz
   admissible controller $k : \mathbb{R}^n \to \mathcal{U}$ satisfying the backup CBF inequalities
   on $\mathcal{S}_{\rm I}(T)$;
3. $\mathcal{S}_{\rm I}(T)$ is control invariant;
4. every locally Lipschitz admissible controller $k : \mathbb{R}^n \to \mathcal{U}$ satisfying the
   backup CBF inequalities on $\mathcal{S}_{\rm I}(T)$ renders $\mathcal{S}_{\rm I}(T)$ forward
   invariant along $\dot{x} = f(x) + g(x) k(x)$. -/
theorem backup_set_safety
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {h h_b : EuclideanSpace ℝ (Fin n) → ℝ}
    {k_b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hback : IsBackupData f g U h h_b k_b φ_b)
    (hfb_c1 : ContDiff ℝ 1 (closedLoopField f g k_b))
    {T : ℝ} (hT : 0 ≤ T)
    (hkb_U : ∀ x, k_b x ∈ U)
    (hSI_comp : IsCompact (backupEnlargedSet h h_b φ_b T))
    (hinw : HasInwardBackupDirection h h_b φ_b T) :
    backupEnlargedSet h h_b φ_b T ⊆ superlevelSet h ∧
    (∃ (α α_b : ℝ → ℝ) (k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)),
      ODE.IsClassKInf α ∧ ODE.IsClassKInf α_b ∧
      LocallyLipschitz k ∧ (∀ x, k x ∈ U) ∧
      ∀ x ∈ backupEnlargedSet h h_b φ_b T,
        (∀ θ ∈ Icc (0 : ℝ) T, -(α (h (φ_b θ x))) ≤ composedHDot h f g φ_b θ x (k x)) ∧
        -(α_b (h_b (φ_b T x))) ≤ composedHDot h_b f g φ_b T x (k x)) ∧
    IsControlInvariant f g U (backupEnlargedSet h h_b φ_b T) ∧
    ∀ (α α_b : ℝ → ℝ) (k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)),
      ODE.IsClassKInf α → ODE.IsClassKInf α_b →
      LocallyLipschitz k → (∀ x, k x ∈ U) →
      (∀ x ∈ backupEnlargedSet h h_b φ_b T,
        (∀ θ ∈ Icc (0 : ℝ) T, -(α (h (φ_b θ x))) ≤ composedHDot h f g φ_b θ x (k x)) ∧
        -(α_b (h_b (φ_b T x))) ≤ composedHDot h_b f g φ_b T x (k x)) →
      IsForwardInvariantClosedLoop f g k (backupEnlargedSet h h_b φ_b T) :=
  ⟨backupEnlargedSet_subset_safe hT fun x ↦ (hback.flow_sol x).apply_zero,
   backup_controller_exists hback hfb_c1 hT hkb_U hSI_comp,
   (backup_invariance hback hT hkb_U).1,
   fun _ _ _ hα hαb hk _ hcond ↦
     backup_controller_forward_invariant hback hfb_c1 hT hinw hα hαb hk hcond⟩

end BackupSafety

end Papers.arxiv_2303_03247
