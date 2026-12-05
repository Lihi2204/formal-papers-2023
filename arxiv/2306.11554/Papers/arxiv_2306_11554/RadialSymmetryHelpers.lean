module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lingwei Ma, Yahong Guo, Zhenqiu Zhang,
   "Radial symmetry and Liouville theorem for master equations", arXiv:2306.11554,
   https://arxiv.org/abs/2306.11554. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_11554.BallBoundaryLimit
public import Papers.arxiv_2306_11554.MaximumPrinciples
public import Papers.arxiv_2306_11554.SlowIncreaseIntegrals

/-!
# Moving-Plane Continuity, Minimum-Point, and Strong-Zero Helpers on $B_1(0)$

Supporting lemmas for Section 4.1 and Theorem 1.2 of
Lingwei Ma, Yahong Guo, and Zhenqiu Zhang, *Radial symmetry and Liouville theorem for master
equations* (`arXiv:2306.11554`):

- `isParabolicHolderLoc_antisymmDiff`: local parabolic Hölder regularity of $w_{\nu,\mu}$ on
  spherical caps $\Omega_{\nu,\mu} = B_1(0) \cap \Sigma_{\nu,\mu}$ for $\mu < 0$.
- `continuous_of_ball_eq_and_sphere_zero`: global continuity on $\mathbb{R}^n \times \mathbb{R}$
  for a function agreeing with a continuous function $v$ on $B_1(0) \times \mathbb{R}$, vanishing
  outside $B_1(0) \times \mathbb{R}$, and satisfying $v|_{\partial B_1(0) \times \mathbb{R}} = 0$.
- `exists_min_on_ballCap_slab`: attainment of the global minimum of the time-perturbed
  antisymmetric difference $W(x, t) = w(x, t) - \varepsilon m \eta(t - t_k)$ in the interior of
  $\Omega_{\nu,\lambda} \times (t_k - 1, t_k + 1)$.
- `step2_C_val_lower_bound`: quantitative lower bound on $C_\lambda(\bar{x}^k, \bar{t}_k)$ and
  $\mathrm{dist}(\bar{x}^k, T_{\lambda_k})$ at an interior minimum point
  (`\eqref{MR8}`–`\eqref{MR9}`).
- `strong_zero_slice_of_antisymm_ballCap`: everywhere vanishing on
  $\Sigma_{\nu,\lambda} \times (-\infty, t_0]$ for a continuous antisymmetric solution vanishing
  at an interior point $(x_0, t_0) \in \Omega_{\nu,\lambda} \times \mathbb{R}$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_11554

open MeasureTheory Metric Set Real Filter Topology

theorem isOpen_ballCap {n : ℕ} (ν : EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    IsOpen (ballCap ν lam) := by
  have heq : ballCap ν lam =
      Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 ∩ {x | inner ℝ x ν < lam} := by
    ext x; simp [ballCap_def]
  rw [heq]
  exact (Metric.isOpen_ball (x := (0 : EuclideanSpace ℝ (Fin n))) (ε := 1)).inter
    (isOpen_lt (continuous_id.inner continuous_const) continuous_const)

theorem isParabolicHolderLoc_of_isParabolicHolder {n : ℕ} {α : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {I : Set ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu : IsParabolicHolder n α U I u) :
    IsParabolicHolderLoc n α U I u := by
  refine ⟨fun Kx _ hKx Kt _ hKt ↦ isParabolicHolder_mono hKx hKt hu, ?_, ?_⟩
  · intro hα t ht x hx
    rw [IsParabolicHolder_def] at hu
    split_ifs at hu with h1 h2
    · linarith
    · obtain ⟨_, _, _, hdx, _, _⟩ := hu
      exact hdx t ht x hx
    · obtain ⟨_, hdx, _, _, _⟩ := hu
      exact hdx t ht x hx
  · intro hα x hx t ht
    rw [IsParabolicHolder_def] at hu
    split_ifs at hu with h1 h2
    · linarith
    · linarith
    · obtain ⟨hdt, _, _, _, _⟩ := hu
      exact hdt x hx t ht

theorem isParabolicHolder_congr {n : ℕ} {α : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {I : Set ℝ} (hI : IsOpen I)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu : IsParabolicHolder n α U I u)
    (heq : ∀ x ∈ U, ∀ t ∈ I, u x t = v x t) :
    IsParabolicHolder n α U I v := by
  induction h_ind : Nat.floor α using Nat.strong_induction_on generalizing α u v with
  | ind k ih =>
    rw [IsParabolicHolder_def] at hu ⊢
    split_ifs at hu ⊢ with hα1 hα2
    · obtain ⟨C, hC0, hC⟩ := hu
      refine ⟨C, hC0, fun x hx t ht y hy τ hτ ↦ ?_⟩
      rw [← heq x hx t ht, ← heq y hy τ hτ]
      exact hC x hx t ht y hy τ hτ
    · obtain ⟨C, hC0, ht_b, hdx, hdt_x, hdt_t⟩ := hu
      have hcongr_x : ∀ t ∈ I, ∀ x ∈ U,
          (fun z ↦ u z t) =ᶠ[nhds x] (fun z ↦ v z t) := fun t ht x hx ↦
        Filter.eventuallyEq_of_mem (hU.mem_nhds hx) fun z hz ↦ heq z hz t ht
      refine ⟨C, hC0, ?_, ?_, ?_, ?_⟩
      · intro x hx t ht τ hτ
        rw [← heq x hx t ht, ← heq x hx τ hτ]
        exact ht_b x hx t ht τ hτ
      · intro t ht x hx
        exact (hdx t ht x hx).congr_of_eventuallyEq (hcongr_x t ht x hx).symm
      · intro x hx y hy t ht
        rw [← (hcongr_x t ht x hx).fderiv_eq, ← (hcongr_x t ht y hy).fderiv_eq]
        exact hdt_x x hx y hy t ht
      · intro x hx t ht τ hτ
        rw [← (hcongr_x t ht x hx).fderiv_eq, ← (hcongr_x τ hτ x hx).fderiv_eq]
        exact hdt_t x hx t ht τ hτ
    · obtain ⟨hdt, hdx, hddx, hih_t, hih_x⟩ := hu
      have hα_gt : 1 < α := by linarith
      have hk_sub : Nat.floor (α - 1) < k := by
        rw [Nat.floor_sub_one α, ← h_ind]
        have hle : 1 ≤ Nat.floor α := Nat.le_floor (by exact_mod_cast hα_gt.le)
        omega
      have hcongr_t : ∀ x ∈ U, ∀ t ∈ I,
          (fun τ ↦ u x τ) =ᶠ[nhds t] (fun τ ↦ v x τ) := fun x hx t ht ↦
        Filter.eventuallyEq_of_mem (hI.mem_nhds ht) fun τ hτ ↦ heq x hx τ hτ
      have hcongr_x : ∀ t ∈ I, ∀ x ∈ U,
          (fun z ↦ u z t) =ᶠ[nhds x] (fun z ↦ v z t) := fun t ht x hx ↦
        Filter.eventuallyEq_of_mem (hU.mem_nhds hx) fun z hz ↦ heq z hz t ht
      refine ⟨fun x hx t ht ↦ (hdt x hx t ht).congr_of_eventuallyEq (hcongr_t x hx t ht).symm,
        fun t ht x hx ↦ (hdx t ht x hx).congr_of_eventuallyEq (hcongr_x t ht x hx).symm, ?_, ?_, ?_⟩
      · intro t ht v₁ x hx
        have hcongr_df : (fun z ↦ fderiv ℝ (fun w ↦ u w t) z v₁) =ᶠ[nhds x]
            (fun z ↦ fderiv ℝ (fun w ↦ v w t) z v₁) := by
          filter_upwards [hU.mem_nhds hx] with z hz
          rw [(hcongr_x t ht z hz).fderiv_eq]
        exact (hddx t ht v₁ x hx).congr_of_eventuallyEq hcongr_df.symm
      · refine ih (Nat.floor (α - 1)) hk_sub hih_t (fun x hx t ht ↦ ?_) rfl
        exact (hcongr_t x hx t ht).deriv_eq
      · intro v₁ v₂
        refine ih (Nat.floor (α - 1)) hk_sub (hih_x v₁ v₂) (fun x hx t ht ↦ ?_) rfl
        have hcongr_df : (fun z ↦ fderiv ℝ (fun w ↦ u w t) z v₁) =ᶠ[nhds x]
            (fun z ↦ fderiv ℝ (fun w ↦ v w t) z v₁) := by
          filter_upwards [hU.mem_nhds hx] with z hz
          rw [(hcongr_x t ht z hz).fderiv_eq]
        rw [hcongr_df.fderiv_eq]

theorem isParabolicHolder_sub {n : ℕ} {α : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {I : Set ℝ} (hI : IsOpen I)
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (h₁ : IsParabolicHolder n α U I u₁)
    (h₂ : IsParabolicHolder n α U I u₂) :
    IsParabolicHolder n α U I (fun x t ↦ u₁ x t - u₂ x t) := by
  induction h_ind : Nat.floor α using Nat.strong_induction_on generalizing α u₁ u₂ with
  | ind k ih =>
    rw [IsParabolicHolder_def] at h₁ h₂ ⊢
    split_ifs at h₁ h₂ ⊢ with hα1 hα2
    · obtain ⟨C₁, hC₁, hA⟩ := h₁
      obtain ⟨C₂, hC₂, hB⟩ := h₂
      refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun x hx t ht y hy τ hτ ↦ ?_⟩
      have hsub : |(u₁ x t - u₂ x t) - (u₁ y τ - u₂ y τ)| ≤
          |u₁ x t - u₁ y τ| + |u₂ x t - u₂ y τ| := by
        have heq : (u₁ x t - u₂ x t) - (u₁ y τ - u₂ y τ) =
            (u₁ x t - u₁ y τ) - (u₂ x t - u₂ y τ) := by ring
        rw [heq]; exact abs_sub _ _
      have h1 := hA x hx t ht y hy τ hτ
      have h2 := hB x hx t ht y hy τ hτ
      have hpow : 0 ≤ (‖x - y‖ + Real.sqrt |t - τ|) ^ (2 * α) := Real.rpow_nonneg (by positivity) _
      nlinarith
    · obtain ⟨C₁, hC₁, ht₁, hdx₁, hdt_x₁, hdt_t₁⟩ := h₁
      obtain ⟨C₂, hC₂, ht₂, hdx₂, hdt_x₂, hdt_t₂⟩ := h₂
      refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, ?_, ?_, ?_, ?_⟩
      · intro x hx t ht τ hτ
        have heq : (u₁ x t - u₂ x t) - (u₁ x τ - u₂ x τ) =
            (u₁ x t - u₁ x τ) - (u₂ x t - u₂ x τ) := by ring
        rw [heq]
        have h1 := ht₁ x hx t ht τ hτ
        have h2 := ht₂ x hx t ht τ hτ
        calc |(u₁ x t - u₁ x τ) - (u₂ x t - u₂ x τ)|
            ≤ |u₁ x t - u₁ x τ| + |u₂ x t - u₂ x τ| := abs_sub _ _
          _ ≤ C₁ * |t - τ| ^ α + C₂ * |t - τ| ^ α := add_le_add h1 h2
          _ = (C₁ + C₂) * |t - τ| ^ α := by ring
      · intro t ht x hx
        exact (hdx₁ t ht x hx).sub (hdx₂ t ht x hx)
      · intro x hx y hy t ht
        have hf1 : fderiv ℝ (fun z ↦ u₁ z t - u₂ z t) x =
            fderiv ℝ (fun z ↦ u₁ z t) x - fderiv ℝ (fun z ↦ u₂ z t) x :=
          fderiv_sub (hdx₁ t ht x hx) (hdx₂ t ht x hx)
        have hf2 : fderiv ℝ (fun z ↦ u₁ z t - u₂ z t) y =
            fderiv ℝ (fun z ↦ u₁ z t) y - fderiv ℝ (fun z ↦ u₂ z t) y :=
          fderiv_sub (hdx₁ t ht y hy) (hdx₂ t ht y hy)
        rw [hf1, hf2]
        have heq : (fderiv ℝ (fun z ↦ u₁ z t) x - fderiv ℝ (fun z ↦ u₂ z t) x) -
            (fderiv ℝ (fun z ↦ u₁ z t) y - fderiv ℝ (fun z ↦ u₂ z t) y) =
            (fderiv ℝ (fun z ↦ u₁ z t) x - fderiv ℝ (fun z ↦ u₁ z t) y) -
              (fderiv ℝ (fun z ↦ u₂ z t) x - fderiv ℝ (fun z ↦ u₂ z t) y) := by abel
        rw [heq]
        calc ‖(fderiv ℝ (fun z ↦ u₁ z t) x - fderiv ℝ (fun z ↦ u₁ z t) y) -
              (fderiv ℝ (fun z ↦ u₂ z t) x - fderiv ℝ (fun z ↦ u₂ z t) y)‖
            ≤ ‖fderiv ℝ (fun z ↦ u₁ z t) x - fderiv ℝ (fun z ↦ u₁ z t) y‖ +
              ‖fderiv ℝ (fun z ↦ u₂ z t) x - fderiv ℝ (fun z ↦ u₂ z t) y‖ := norm_sub_le _ _
          _ ≤ C₁ * ‖x - y‖ ^ (2 * α - 1) + C₂ * ‖x - y‖ ^ (2 * α - 1) :=
              add_le_add (hdt_x₁ x hx y hy t ht) (hdt_x₂ x hx y hy t ht)
          _ = (C₁ + C₂) * ‖x - y‖ ^ (2 * α - 1) := by ring
      · intro x hx t ht τ hτ
        have hf1 : fderiv ℝ (fun z ↦ u₁ z t - u₂ z t) x =
            fderiv ℝ (fun z ↦ u₁ z t) x - fderiv ℝ (fun z ↦ u₂ z t) x :=
          fderiv_sub (hdx₁ t ht x hx) (hdx₂ t ht x hx)
        have hf2 : fderiv ℝ (fun z ↦ u₁ z τ - u₂ z τ) x =
            fderiv ℝ (fun z ↦ u₁ z τ) x - fderiv ℝ (fun z ↦ u₂ z τ) x :=
          fderiv_sub (hdx₁ τ hτ x hx) (hdx₂ τ hτ x hx)
        rw [hf1, hf2]
        have heq : (fderiv ℝ (fun z ↦ u₁ z t) x - fderiv ℝ (fun z ↦ u₂ z t) x) -
            (fderiv ℝ (fun z ↦ u₁ z τ) x - fderiv ℝ (fun z ↦ u₂ z τ) x) =
            (fderiv ℝ (fun z ↦ u₁ z t) x - fderiv ℝ (fun z ↦ u₁ z τ) x) -
              (fderiv ℝ (fun z ↦ u₂ z t) x - fderiv ℝ (fun z ↦ u₂ z τ) x) := by abel
        rw [heq]
        calc ‖(fderiv ℝ (fun z ↦ u₁ z t) x - fderiv ℝ (fun z ↦ u₁ z τ) x) -
              (fderiv ℝ (fun z ↦ u₂ z t) x - fderiv ℝ (fun z ↦ u₂ z τ) x)‖
            ≤ ‖fderiv ℝ (fun z ↦ u₁ z t) x - fderiv ℝ (fun z ↦ u₁ z τ) x‖ +
              ‖fderiv ℝ (fun z ↦ u₂ z t) x - fderiv ℝ (fun z ↦ u₂ z τ) x‖ := norm_sub_le _ _
          _ ≤ C₁ * |t - τ| ^ (α - 1 / 2) + C₂ * |t - τ| ^ (α - 1 / 2) :=
              add_le_add (hdt_t₁ x hx t ht τ hτ) (hdt_t₂ x hx t ht τ hτ)
          _ = (C₁ + C₂) * |t - τ| ^ (α - 1 / 2) := by ring
    · obtain ⟨hdt₁, hdx₁, hddx₁, hih_t₁, hih_x₁⟩ := h₁
      obtain ⟨hdt₂, hdx₂, hddx₂, hih_t₂, hih_x₂⟩ := h₂
      have hα_gt : 1 < α := by linarith
      have hk_sub : Nat.floor (α - 1) < k := by
        rw [Nat.floor_sub_one α, ← h_ind]
        have hle : 1 ≤ Nat.floor α := Nat.le_floor (by exact_mod_cast hα_gt.le)
        omega
      have hcongr_dx : ∀ t ∈ I, ∀ v : EuclideanSpace ℝ (Fin n), ∀ x ∈ U,
          (fun z ↦ fderiv ℝ (fun w ↦ u₁ w t - u₂ w t) z v) =ᶠ[nhds x]
            fun z ↦ fderiv ℝ (fun w ↦ u₁ w t) z v - fderiv ℝ (fun w ↦ u₂ w t) z v := by
        intro t ht v x hx
        filter_upwards [hU.mem_nhds hx] with z hz
        have hpi : (fun w ↦ u₁ w t - u₂ w t) = (fun w ↦ u₁ w t) - (fun w ↦ u₂ w t) := rfl
        rw [hpi, fderiv_sub (hdx₁ t ht z hz) (hdx₂ t ht z hz), sub_apply]
      refine ⟨fun x hx t ht ↦ (hdt₁ x hx t ht).sub (hdt₂ x hx t ht),
        fun t ht x hx ↦ (hdx₁ t ht x hx).sub (hdx₂ t ht x hx),
        fun t ht v x hx ↦
          ((hddx₁ t ht v x hx).sub (hddx₂ t ht v x hx)).congr_of_eventuallyEq
            (hcongr_dx t ht v x hx), ?_, ?_⟩
      · refine isParabolicHolder_congr hU hI
          (ih (Nat.floor (α - 1)) hk_sub hih_t₁ hih_t₂ rfl) fun x hx t ht ↦ ?_
        have hcongr_t : (fun τ ↦ u₁ x τ - u₂ x τ) =ᶠ[nhds t]
            fun τ ↦ u₁ x τ - u₂ x τ := EventuallyEq.rfl
        have h_eq_d : deriv (fun τ ↦ u₁ x τ - u₂ x τ) t =
            deriv (fun τ ↦ u₁ x τ) t - deriv (fun τ ↦ u₂ x τ) t :=
          deriv_sub (hdt₁ x hx t ht) (hdt₂ x hx t ht)
        exact h_eq_d.symm
      · intro v₁ v₂
        refine isParabolicHolder_congr hU hI
          (ih (Nat.floor (α - 1)) hk_sub (hih_x₁ v₁ v₂) (hih_x₂ v₁ v₂) rfl) fun x hx t ht ↦ ?_
        have hpi : (fun z ↦ fderiv ℝ (fun w ↦ u₁ w t) z v₁ - fderiv ℝ (fun w ↦ u₂ w t) z v₁) =
            (fun z ↦ fderiv ℝ (fun w ↦ u₁ w t) z v₁) -
              (fun z ↦ fderiv ℝ (fun w ↦ u₂ w t) z v₁) := rfl
        rw [(hcongr_dx t ht v₁ x hx).fderiv_eq, hpi,
          fderiv_sub (hddx₁ t ht v₁ x hx) (hddx₂ t ht v₁ x hx), sub_apply]

theorem isParabolicHolder_comp_reflectAcross {n : ℕ} {α : ℝ}
    {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) {μ : ℝ} (hμ : μ < 0)
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu : IsParabolicHolder n α (Metric.ball 0 1) Set.univ u) :
    IsParabolicHolder n α (ballCap ν μ) Set.univ (fun x t ↦ u (reflectAcross ν μ x) t) := by
  let R : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := reflectAcross ν μ
  let R_lin : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) -
      (2 : ℝ) • ((innerSL ℝ ν).smulRight ν)
  have hR_eq : ∀ x, R x = R_lin x + (2 * μ) • ν := by
    intro x
    simp only [R, R_lin, reflectAcross_def, sub_apply,
      ContinuousLinearMap.id_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
    rw [real_inner_comm x ν]
    module
  have hR_fderiv : ∀ x, HasFDerivAt R R_lin x := fun x ↦ by
    have h1 : R = fun z ↦ R_lin z + (2 * μ) • ν := funext hR_eq
    rw [h1]
    exact R_lin.hasFDerivAt.add_const _
  have hR_lin_norm : ∀ v, ‖R_lin v‖ = ‖v‖ := by
    intro v
    have h1 : R v - R 0 = R_lin v := by
      rw [hR_eq v, hR_eq 0, map_zero, zero_add]
      abel
    have h2 : ‖R v - R 0‖ = ‖v - 0‖ := by
      simpa [dist_eq_norm, R] using (isometry_reflectAcross hν μ).dist_eq v 0
    simpa [h1] using h2
  have hR_lin_opNorm : ‖R_lin‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by rw [hR_lin_norm, one_mul]
  induction h_ind : Nat.floor α using Nat.strong_induction_on generalizing α u with
  | ind k ih =>
    rw [IsParabolicHolder_def] at hu ⊢
    split_ifs at hu ⊢ with hα1 hα2
    · obtain ⟨C, hC0, hC⟩ := hu
      refine ⟨C, hC0, fun x hx t _ y hy τ _ ↦ ?_⟩
      have h_iso : ‖R x - R y‖ = ‖x - y‖ := by
        simpa [dist_eq_norm, R] using (isometry_reflectAcross hν μ).dist_eq x y
      have h1 := hC (R x) (reflectAcross_mem_ball_of_mem_ballCap hν hμ hx) t trivial
        (R y) (reflectAcross_mem_ball_of_mem_ballCap hν hμ hy) τ trivial
      rwa [h_iso] at h1
    · obtain ⟨C, hC0, ht_b, hdx, hdt_x, hdt_t⟩ := hu
      have hf_eq : ∀ t : ℝ, ∀ x ∈ ballCap ν μ,
          fderiv ℝ (fun z ↦ u (R z) t) x =
            (fderiv ℝ (fun w ↦ u w t) (R x)).comp R_lin := by
        intro t x hx
        exact ((hdx t trivial (R x)
          (reflectAcross_mem_ball_of_mem_ballCap hν hμ hx)).hasFDerivAt.comp x
          (hR_fderiv x)).fderiv
      refine ⟨C, hC0, ?_, ?_, ?_, ?_⟩
      · intro x hx t _ τ _
        exact ht_b (R x) (reflectAcross_mem_ball_of_mem_ballCap hν hμ hx) t trivial τ trivial
      · intro t _ x hx
        exact (hdx t trivial (R x)
          (reflectAcross_mem_ball_of_mem_ballCap hν hμ hx)).comp x (hR_fderiv x).differentiableAt
      · intro x hx y hy t _
        rw [hf_eq t x hx, hf_eq t y hy, ← ContinuousLinearMap.sub_comp]
        have h_iso : ‖R x - R y‖ = ‖x - y‖ := by
          simpa [dist_eq_norm, R] using (isometry_reflectAcross hν μ).dist_eq x y
        calc ‖(fderiv ℝ (fun w ↦ u w t) (R x) - fderiv ℝ (fun w ↦ u w t) (R y)).comp R_lin‖
            ≤ ‖fderiv ℝ (fun w ↦ u w t) (R x) - fderiv ℝ (fun w ↦ u w t) (R y)‖ * ‖R_lin‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ (C * ‖R x - R y‖ ^ (2 * α - 1)) * 1 :=
              mul_le_mul (hdt_x (R x) (reflectAcross_mem_ball_of_mem_ballCap hν hμ hx)
                (R y) (reflectAcross_mem_ball_of_mem_ballCap hν hμ hy) t trivial)
                hR_lin_opNorm (norm_nonneg _) (by positivity)
          _ = C * ‖x - y‖ ^ (2 * α - 1) := by rw [h_iso, mul_one]
      · intro x hx t _ τ _
        rw [hf_eq t x hx, hf_eq τ x hx, ← ContinuousLinearMap.sub_comp]
        calc ‖(fderiv ℝ (fun w ↦ u w t) (R x) - fderiv ℝ (fun w ↦ u w τ) (R x)).comp R_lin‖
            ≤ ‖fderiv ℝ (fun w ↦ u w t) (R x) - fderiv ℝ (fun w ↦ u w τ) (R x)‖ * ‖R_lin‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ (C * |t - τ| ^ (α - 1 / 2)) * 1 :=
              mul_le_mul (hdt_t (R x) (reflectAcross_mem_ball_of_mem_ballCap hν hμ hx)
                t trivial τ trivial)
                hR_lin_opNorm (norm_nonneg _) (by positivity)
          _ = C * |t - τ| ^ (α - 1 / 2) := by rw [mul_one]
    · obtain ⟨hdt, hdx, hddx, hih_t, hih_x⟩ := hu
      have hα_gt : 1 < α := by linarith
      have hk_sub : Nat.floor (α - 1) < k := by
        rw [Nat.floor_sub_one α, ← h_ind]
        have hle : 1 ≤ Nat.floor α := Nat.le_floor (by exact_mod_cast hα_gt.le)
        omega
      have hcongr_df : ∀ t : ℝ, ∀ v₁ : EuclideanSpace ℝ (Fin n), ∀ x ∈ ballCap ν μ,
          (fun z ↦ fderiv ℝ (fun w ↦ u (R w) t) z v₁) =ᶠ[nhds x]
            fun z ↦ fderiv ℝ (fun w ↦ u w t) (R z) (R_lin v₁) := by
        intro t v₁ x hx
        filter_upwards [(isOpen_ballCap ν μ).mem_nhds hx] with z hz
        have hf_eq : fderiv ℝ (fun w ↦ u (R w) t) z =
            (fderiv ℝ (fun w ↦ u w t) (R z)).comp R_lin :=
          ((hdx t trivial (R z)
            (reflectAcross_mem_ball_of_mem_ballCap hν hμ hz)).hasFDerivAt.comp z
            (hR_fderiv z)).fderiv
        rw [hf_eq, ContinuousLinearMap.comp_apply]
      refine ⟨fun x hx t _ ↦ hdt (R x) (reflectAcross_mem_ball_of_mem_ballCap hν hμ hx) t trivial,
        fun t _ x hx ↦ (hdx t trivial (R x)
          (reflectAcross_mem_ball_of_mem_ballCap hν hμ hx)).comp x (hR_fderiv x).differentiableAt,
        ?_, ih (Nat.floor (α - 1)) hk_sub hih_t rfl, ?_⟩
      · intro t _ v₁ x hx
        have hcomp : HasFDerivAt (fun z ↦ fderiv ℝ (fun w ↦ u w t) (R z) (R_lin v₁))
            ((fderiv ℝ (fun y ↦ fderiv ℝ (fun w ↦ u w t) y (R_lin v₁)) (R x)).comp R_lin) x :=
          (hddx t trivial (R_lin v₁) (R x)
            (reflectAcross_mem_ball_of_mem_ballCap hν hμ hx)).hasFDerivAt.comp x (hR_fderiv x)
        exact hcomp.differentiableAt.congr_of_eventuallyEq (hcongr_df t v₁ x hx)
      · intro v₁ v₂
        refine isParabolicHolder_congr (isOpen_ballCap ν μ) isOpen_univ
          (ih (Nat.floor (α - 1)) hk_sub (hih_x (R_lin v₁) (R_lin v₂)) rfl) fun x hx t _ ↦ ?_
        have hcomp : HasFDerivAt (fun z ↦ fderiv ℝ (fun w ↦ u w t) (R z) (R_lin v₁))
            ((fderiv ℝ (fun y ↦ fderiv ℝ (fun w ↦ u w t) y (R_lin v₁)) (R x)).comp R_lin) x :=
          (hddx t trivial (R_lin v₁) (R x)
            (reflectAcross_mem_ball_of_mem_ballCap hν hμ hx)).hasFDerivAt.comp x (hR_fderiv x)
        rw [(hcongr_df t v₁ x hx).fderiv_eq, hcomp.fderiv, ContinuousLinearMap.comp_apply]

theorem isParabolicHolderLoc_antisymmDiff {n : ℕ} {α : ℝ}
    {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) {μ : ℝ} (hμ : μ < 0)
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu_hol : IsParabolicHolder n α (Metric.ball 0 1) Set.univ u) :
    IsParabolicHolderLoc n α (ballCap ν μ) Set.univ (antisymmDiff ν μ u) := by
  have hcap_sub : ballCap ν μ ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := fun _ hx ↦ hx.1
  exact isParabolicHolderLoc_of_isParabolicHolder
    (isParabolicHolder_sub (isOpen_ballCap ν μ) isOpen_univ
      (isParabolicHolder_comp_reflectAcross hν hμ hu_hol)
      (isParabolicHolder_mono hcap_sub Subset.rfl hu_hol))

theorem continuous_of_ball_eq_and_sphere_zero {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {v : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hv_cont : Continuous v)
    (hu_eq_v : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ t : ℝ, u x t = v (x, t))
    (hu_zero_out : ∀ x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ t : ℝ, u x t = 0)
    (hv_sphere_zero : ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ = 1 → ∀ t : ℝ, v (x, t) = 0) :
    Continuous (Function.uncurry u) := by
  rw [continuous_iff_continuousAt]
  intro ⟨x, t⟩
  rcases lt_trichotomy ‖x‖ 1 with hlt | heq | hgt
  · have hmem : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ Set.univ ∈ nhds (x, t) :=
      ((Metric.isOpen_ball (x := (0 : EuclideanSpace ℝ (Fin n))) (ε := 1)).prod
        isOpen_univ).mem_nhds
        ⟨by rw [Metric.mem_ball, dist_zero_right]; exact hlt, trivial⟩
    refine hv_cont.continuousAt.congr ?_
    filter_upwards [hmem] with ⟨y, τ⟩ ⟨hy, _⟩
    exact (hu_eq_v y hy τ).symm
  · have hu_xt : Function.uncurry u (x, t) = 0 := by
      apply hu_zero_out x _ t
      rw [Metric.mem_ball, dist_zero_right, heq]
      exact lt_irrefl 1
    have hv_xt : v (x, t) = 0 := hv_sphere_zero x heq t
    rw [Metric.continuousAt_iff]
    intro δ hδ
    obtain ⟨ρ, hρ0, hρ⟩ := Metric.continuousAt_iff.mp hv_cont.continuousAt δ hδ
    refine ⟨ρ, hρ0, fun ⟨y, τ⟩ hdist ↦ ?_⟩
    rw [Real.dist_eq, hu_xt, sub_zero]
    by_cases hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1
    · change |u y τ| < δ
      rw [hu_eq_v y hy τ]
      have h1 := hρ hdist
      rwa [Real.dist_eq, hv_xt, sub_zero] at h1
    · change |u y τ| < δ
      rw [hu_zero_out y hy τ, abs_zero]
      exact hδ
  · have hopen : IsOpen ({y : EuclideanSpace ℝ (Fin n) | 1 < ‖y‖} ×ˢ (Set.univ : Set ℝ)) :=
      (isOpen_lt continuous_const continuous_norm).prod isOpen_univ
    have hmem :
        ({y : EuclideanSpace ℝ (Fin n) | 1 < ‖y‖} ×ˢ (Set.univ : Set ℝ)) ∈ nhds (x, t) :=
      hopen.mem_nhds ⟨hgt, trivial⟩
    refine (continuousAt_const (x := (x, t)) (y := (0 : ℝ))).congr ?_
    filter_upwards [hmem] with ⟨y, τ⟩ ⟨hy, _⟩
    have hy' : 1 < ‖y‖ := hy
    have hy_not : y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      rw [Metric.mem_ball, dist_zero_right]; linarith
    exact (hu_zero_out y hy_not τ).symm

theorem exists_min_on_ballCap_slab {n : ℕ}
    {ν : EuclideanSpace ℝ (Fin n)} {lam m ε t_k : ℝ}
    (hm0 : 0 < m) (hε0 : 0 < ε) (hε1 : ε < 1)
    {x_k : EuclideanSpace ℝ (Fin n)} (hx_k : x_k ∈ ballCap ν lam)
    {w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hw_cont : Continuous (Function.uncurry w))
    (hw_inf : ∀ x ∈ ballCap ν lam, ∀ t : ℝ, -m ≤ w x t)
    (hw_cl_nonneg : ∀ x ∈ closure (ballCap ν lam) \ ballCap ν lam, ∀ t : ℝ, 0 ≤ w x t)
    (hw_xk : w x_k t_k ≤ -m + ε * m) :
    ∃ x_bar ∈ ballCap ν lam, ∃ t_bar ∈ Set.Ioo (t_k - 1) (t_k + 1),
      (let W : EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
        fun x t ↦ w x t - ε * m * timeCutoff (t - t_k);
      -m - ε * m ≤ W x_bar t_bar ∧ W x_bar t_bar ≤ -m ∧
        ∀ x ∈ ballCap ν lam, ∀ t : ℝ, W x_bar t_bar ≤ W x t) := by
  let W : EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
    fun x t ↦ w x t - ε * m * timeCutoff (t - t_k)
  have hW_cont : Continuous (Function.uncurry W) := by
    have heq : Function.uncurry W =
        fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
          Function.uncurry w p - ε * m * timeCutoff (p.2 - t_k) := rfl
    rw [heq]
    exact hw_cont.sub
      (continuous_const.mul
        (contDiff_timeCutoff.continuous.comp (continuous_snd.sub continuous_const)))
  have hW_xk : W x_k t_k ≤ -m := by
    have hη0 : timeCutoff (t_k - t_k) = 1 := timeCutoff_eq_one (by simp)
    dsimp only [W]
    rw [hη0, mul_one]
    linarith
  have hW_global : ∀ x ∈ ballCap ν lam, ∀ t : ℝ, -m - ε * m ≤ W x t := by
    intro x hx t
    have hη1 : timeCutoff (t - t_k) ≤ 1 := timeCutoff_le_one _
    have h1 := hw_inf x hx t
    have hεm_nn : 0 ≤ ε * m := mul_nonneg hε0.le hm0.le
    have hmul : ε * m * timeCutoff (t - t_k) ≤ ε * m := by nlinarith
    dsimp only [W]
    linarith
  have hW_far_t : ∀ x ∈ ballCap ν lam, ∀ t : ℝ, |t - t_k| ≥ 1 → -m ≤ W x t := by
    intro x hx t ht
    have hη0 : timeCutoff (t - t_k) = 0 := timeCutoff_eq_zero ht
    dsimp only [W]
    rw [hη0, mul_zero, sub_zero]
    exact hw_inf x hx t
  have hcap_bdd : Bornology.IsBounded (ballCap ν lam) :=
    Metric.isBounded_ball.subset (fun _ hy ↦ hy.1)
  let K : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
    closure (ballCap ν lam) ×ˢ Set.Icc (t_k - 1) (t_k + 1)
  have hK_comp : IsCompact K := hcap_bdd.isCompact_closure.prod isCompact_Icc
  have hK_ne : K.Nonempty := ⟨(x_k, t_k), subset_closure hx_k, ⟨by linarith, by linarith⟩⟩
  obtain ⟨p_bar, hp_mem, hp_min⟩ := hK_comp.exists_isMinOn hK_ne hW_cont.continuousOn
  have hp_le_m : W p_bar.1 p_bar.2 ≤ -m :=
    (hp_min (a := (x_k, t_k)) ⟨subset_closure hx_k, ⟨by linarith, by linarith⟩⟩).trans hW_xk
  have hp1_in : p_bar.1 ∈ ballCap ν lam := by
    by_contra hnot
    have hw0 := hw_cl_nonneg p_bar.1 ⟨hp_mem.1, hnot⟩ p_bar.2
    have hη1 : timeCutoff (p_bar.2 - t_k) ≤ 1 := timeCutoff_le_one _
    have hεm_nn : 0 ≤ ε * m := mul_nonneg hε0.le hm0.le
    have hmul : ε * m * timeCutoff (p_bar.2 - t_k) ≤ ε * m := by nlinarith
    have hem_lt : ε * m < m := by nlinarith
    have hgt : -m < W p_bar.1 p_bar.2 := by
      dsimp only [W]
      linarith
    linarith
  by_cases hp2_in : p_bar.2 ∈ Set.Ioo (t_k - 1) (t_k + 1)
  · refine ⟨p_bar.1, hp1_in, p_bar.2, hp2_in, hW_global p_bar.1 hp1_in p_bar.2, hp_le_m, ?_⟩
    intro x hx t
    by_cases ht : t ∈ Set.Icc (t_k - 1) (t_k + 1)
    · exact hp_min (a := (x, t)) ⟨subset_closure hx, ht⟩
    · simp only [Set.mem_Icc, not_and_or, not_le] at ht
      have habs : 1 ≤ |t - t_k| := by
        rw [le_abs]
        rcases ht with h1 | h2
        · right; linarith
        · left; linarith
      exact hp_le_m.trans (hW_far_t x hx t habs)
  · have habs : 1 ≤ |p_bar.2 - t_k| := by
      have hcc := hp_mem.2
      simp only [Set.mem_Ioo, not_and_or, not_lt] at hp2_in
      rw [le_abs]
      rcases hp2_in with h1 | h2
      · right; linarith
      · left; linarith
    have hp_ge_m : -m ≤ W p_bar.1 p_bar.2 := hW_far_t p_bar.1 hp1_in p_bar.2 habs
    have hW_xk_eq : W x_k t_k = -m := by
      have h1 : W p_bar.1 p_bar.2 ≤ W x_k t_k :=
        hp_min (a := (x_k, t_k)) ⟨subset_closure hx_k, ⟨by linarith, by linarith⟩⟩
      linarith
    have hεm_nn : 0 ≤ ε * m := mul_nonneg hε0.le hm0.le
    refine ⟨x_k, hx_k, t_k, ⟨by linarith, by linarith⟩, ?_⟩
    change -m - ε * m ≤ W x_k t_k ∧ W x_k t_k ≤ -m ∧
      ∀ x ∈ ballCap ν lam, ∀ t : ℝ, W x_k t_k ≤ W x t
    refine ⟨by linarith, hW_xk_eq.le, ?_⟩
    intro x hx t
    rw [hW_xk_eq]
    by_cases ht : t ∈ Set.Icc (t_k - 1) (t_k + 1)
    · have h1 : W p_bar.1 p_bar.2 ≤ W x t := hp_min (a := (x, t)) ⟨subset_closure hx, ht⟩
      linarith
    · simp only [Set.mem_Icc, not_and_or, not_le] at ht
      have habs2 : 1 ≤ |t - t_k| := by
        rw [le_abs]
        rcases ht with h1 | h2
        · right; linarith
        · left; linarith
      exact hW_far_t x hx t habs2

theorem step2_C_val_lower_bound {n : ℕ} {s ε_hol c_slab C_eta : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hε_hol : 0 < ε_hol)
    (hc_slab0 : 0 < c_slab) (hC_eta0 : 0 ≤ C_eta)
    (h_slab : ∀ {ν : EuclideanSpace ℝ (Fin n)}, ‖ν‖ = 1 →
      ∀ (lam : ℝ) {x : EuclideanSpace ℝ (Fin n)}, x ∈ leftHalfSpace ν lam →
      ∀ {d : ℝ}, 0 < d → lam - inner ℝ x ν ≤ d → ∀ (t : ℝ),
        c_slab / d ^ (2 * s) ≤ fractionalHeatConst n s *
          ∫ τ in Set.Iio t, ∫ y in leftHalfSpace ν lam,
            fractionalHeatKernel n s x t (reflectAcross ν lam y) τ)
    (h_cut : ∀ (t₀ l : ℝ), 0 < l → ∀ (t : ℝ),
      |marchaudLeftDeriv s (fun τ ↦ timeCutoff ((τ - t₀) / l)) t| ≤ C_eta / l ^ s)
    {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1)
    {lam m ε t_k C_val : ℝ} (hlam_hi : lam ≤ 1)
    (hm0 : 0 < m) (hε0 : 0 < ε) (hε_half : ε < 1 / 2)
    {w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hw_loc : IsParabolicHolderLoc n (s + ε_hol) (ballCap ν lam) Set.univ w)
    (hw_slow : IsSlowlyIncreasing n s w)
    (hw_meas : AEStronglyMeasurable (Function.uncurry w) volume)
    (hw_anti : ∀ (y : EuclideanSpace ℝ (Fin n)) (τ : ℝ), w (reflectAcross ν lam y) τ = -w y τ)
    (hw_ext : ∀ x ∈ leftHalfSpace ν lam \ ballCap ν lam, ∀ t : ℝ, 0 ≤ w x t)
    (hw_inf : ∀ x ∈ ballCap ν lam, ∀ t : ℝ, -m ≤ w x t)
    {x_bar : EuclideanSpace ℝ (Fin n)} (hx_bar : x_bar ∈ ballCap ν lam) (t_bar : ℝ)
    (hW_le : w x_bar t_bar - ε * m * timeCutoff (t_bar - t_k) ≤ -m)
    (hW_min : ∀ x ∈ ballCap ν lam, ∀ t : ℝ,
      w x_bar t_bar - ε * m * timeCutoff (t_bar - t_k) ≤ w x t - ε * m * timeCutoff (t - t_k))
    (hw_pde : fractionalHeatOp n s w x_bar t_bar = C_val * w x_bar t_bar) :
    c_slab * (1 - ε) ≤ (max C_val 0 + C_eta * ε) * (lam - inner ℝ x_bar ν) ^ (2 * s) ∧
      (c_slab / 2 ^ (2 * s)) * (1 - ε) ≤ max C_val 0 + C_eta * ε := by
  let ηk : ℝ → ℝ := fun t ↦ timeCutoff (t - t_k)
  let W : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun x t ↦ w x t - ε * m * ηk t
  have hW_bar_le : W x_bar t_bar ≤ -m := hW_le
  have hW_global_min : ∀ y ∈ leftHalfSpace ν lam, ∀ τ : ℝ, W x_bar t_bar ≤ W y τ := by
    intro y hyH τ
    by_cases hy_cap : y ∈ ballCap ν lam
    · exact hW_min y hy_cap τ
    · have hw_ge0 := hw_ext y ⟨hyH, hy_cap⟩ τ
      have hη1 : ηk τ ≤ 1 := timeCutoff_le_one _
      have hεm_nn : 0 ≤ ε * m := mul_nonneg hε0.le hm0.le
      have hmul : ε * m * ηk τ ≤ ε * m := by nlinarith
      have hem_lt : ε * m ≤ m := by nlinarith
      have hWy : -m ≤ W y τ := by dsimp only [W]; linarith
      exact hW_bar_le.trans hWy
  have hw_bar_bounds : -m ≤ w x_bar t_bar ∧ w x_bar t_bar ≤ -m + ε * m := by
    have h1 := hw_inf x_bar hx_bar t_bar
    have hη1 : ηk t_bar ≤ 1 := timeCutoff_le_one _
    have h2 : w x_bar t_bar = W x_bar t_bar + ε * m * ηk t_bar := by simp [W]
    have hεm_nn : 0 ≤ ε * m := mul_nonneg hε0.le hm0.le
    have hmul : ε * m * ηk t_bar ≤ ε * m := by nlinarith
    refine ⟨h1, ?_⟩
    linarith
  have hw_bar_neg : w x_bar t_bar < 0 := by nlinarith
  have hd_bounds := inner_sub_hyperplane_bounds hν hlam_hi hx_bar
  set d : ℝ := lam - inner ℝ x_bar ν
  have hd0 : 0 < d := hd_bounds.1
  have hd_lt2 : d < 2 := hd_bounds.2
  have hcap_open : IsOpen (ballCap ν lam) := isOpen_ballCap ν lam
  obtain ⟨hint_w_y, hint_w_t⟩ :=
    integrable_fractionalHeatIntegrand_of_isSlowlyIncreasing hs0 hs1 hε_hol hcap_open hx_bar
      hw_loc hw_slow hw_meas t_bar
  have hsub : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun t : ℝ ↦ t - t_k) := contDiff_id.sub contDiff_const
  have hη_diff : ContDiff ℝ (↑(⊤ : ℕ∞)) ηk := contDiff_timeCutoff.comp hsub
  have hη_supp : HasCompactSupport ηk :=
    hasCompactSupport_timeCutoff.comp_homeomorph (Homeomorph.subRight t_k)
  have hint_η_t := integrableOn_marchaudLeftDeriv_of_contDiff hs0 hs1 hη_diff hη_supp t_bar
  have hcongr_ae : ∀ᵐ τ ∂(volume.restrict (Set.Iio t_bar)),
      (∫ y : EuclideanSpace ℝ (Fin n),
        (W x_bar t_bar - W y τ) * fractionalHeatKernel n s x_bar t_bar y τ) =
      (∫ y : EuclideanSpace ℝ (Fin n),
        (w x_bar t_bar - w y τ) * fractionalHeatKernel n s x_bar t_bar y τ) -
      (ε * m * (4 * Real.pi) ^ ((n : ℝ) / 2)) * ((ηk t_bar - ηk τ) / (t_bar - τ) ^ (1 + s)) := by
    filter_upwards [hint_w_y, ae_restrict_mem measurableSet_Iio] with τ hw_int hτ
    have hdt : 0 < t_bar - τ := sub_pos.mpr hτ
    have ha4 : 0 < 1 / (4 * (t_bar - τ)) := by positivity
    have heq_η : (fun y : EuclideanSpace ℝ (Fin n) ↦
        (ε * m * (ηk t_bar - ηk τ)) * fractionalHeatKernel n s x_bar t_bar y τ) =
        fun y ↦ ((ε * m * (ηk t_bar - ηk τ)) / (t_bar - τ) ^ ((n : ℝ) / 2 + 1 + s)) *
          Real.exp (-(1 / (4 * (t_bar - τ))) * ‖x_bar - y‖ ^ 2) := by
      ext y; simp only [fractionalHeatKernel_def]
      have hexp : -‖x_bar - y‖ ^ 2 / (4 * (t_bar - τ)) =
          -(1 / (4 * (t_bar - τ))) * ‖x_bar - y‖ ^ 2 := by ring
      rw [hexp]; ring
    have hη_gauss : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
        (ε * m * (ηk t_bar - ηk τ)) * fractionalHeatKernel n s x_bar t_bar y τ) := by
      rw [heq_η]
      exact (integrable_gaussian_euclidean n ha4 x_bar).const_mul _
    have hη_val : (∫ y : EuclideanSpace ℝ (Fin n),
        (ε * m * (ηk t_bar - ηk τ)) * fractionalHeatKernel n s x_bar t_bar y τ) =
        (ε * m * (4 * Real.pi) ^ ((n : ℝ) / 2)) *
          ((ηk t_bar - ηk τ) / (t_bar - τ) ^ (1 + s)) := by
      rw [heq_η, integral_const_mul, integral_gaussian_euclidean n ha4 x_bar]
      have hpi : Real.pi / (1 / (4 * (t_bar - τ))) = (4 * Real.pi) * (t_bar - τ) := by
        field_simp
      rw [hpi, Real.mul_rpow (by positivity) hdt.le]
      have hpow : (t_bar - τ) ^ ((n : ℝ) / 2 + 1 + s) =
          (t_bar - τ) ^ ((n : ℝ) / 2) * (t_bar - τ) ^ (1 + s) := by
        rw [← Real.rpow_add hdt]; ring_nf
      rw [hpow]
      have hne : (t_bar - τ) ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hdt _).ne'
      field_simp
    have hsub_y : (fun y : EuclideanSpace ℝ (Fin n) ↦
        (W x_bar t_bar - W y τ) * fractionalHeatKernel n s x_bar t_bar y τ) =
        fun y ↦ (w x_bar t_bar - w y τ) * fractionalHeatKernel n s x_bar t_bar y τ -
          (ε * m * (ηk t_bar - ηk τ)) * fractionalHeatKernel n s x_bar t_bar y τ := by
      ext y; simp only [W]; ring
    rw [hsub_y, integral_sub hw_int hη_gauss, hη_val]
  have hop_upper : fractionalHeatOp n s W x_bar t_bar ≤
      2 * (-m + ε * m) * (c_slab / d ^ (2 * s)) := by
    have hC_pos := fractionalHeatConst_pos n hs0 hs1
    have hH_open : IsOpen (leftHalfSpace ν lam) :=
      isOpen_lt (continuous_id.inner continuous_const) continuous_const
    have hH_meas : MeasurableSet (leftHalfSpace ν lam) := hH_open.measurableSet
    have hT_meas : MeasurableSet (hyperplane ν lam) :=
      isClosed_eq (continuous_id.inner continuous_const) continuous_const |>.measurableSet
    have hR_img : (reflectAcross ν lam) '' leftHalfSpace ν lam =
        {y | lam < inner ℝ y ν} := by
      ext y; simp only [mem_image, leftHalfSpace_def, mem_ofPred_eq]
      constructor
      · rintro ⟨z, hz, rfl⟩
        rw [inner_reflectAcross hν]; linarith
      · intro hy
        refine ⟨reflectAcross ν lam y, ?_, reflectAcross_involutive hν lam y⟩
        rw [inner_reflectAcross hν]; linarith
    have hR_meas : MeasurableSet ((reflectAcross ν lam) '' leftHalfSpace ν lam) := by
      rw [hR_img]
      exact isOpen_lt continuous_const (continuous_id.inner continuous_const) |>.measurableSet
    have huniv : (Set.univ : Set (EuclideanSpace ℝ (Fin n))) =
        leftHalfSpace ν lam ∪
          (hyperplane ν lam ∪ (reflectAcross ν lam) '' leftHalfSpace ν lam) := by
      ext y; rw [hR_img]
      simp only [mem_univ, mem_union, leftHalfSpace_def, hyperplane_def, mem_ofPred_eq, true_iff]
      rcases lt_trichotomy (inner ℝ y ν) lam with h1 | h2 | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
    have hdisj1 : Disjoint (leftHalfSpace ν lam)
        (hyperplane ν lam ∪ (reflectAcross ν lam) '' leftHalfSpace ν lam) := by
      rw [hR_img, Set.disjoint_left]; intro y hy1 hy2
      simp only [leftHalfSpace_def, hyperplane_def, mem_union, mem_ofPred_eq] at hy1 hy2
      rcases hy2 with h2 | h3 <;> linarith
    have hdisj2 : Disjoint (hyperplane ν lam) ((reflectAcross ν lam) '' leftHalfSpace ν lam) := by
      rw [hR_img, Set.disjoint_left]; intro y hy1 hy2
      simp only [hyperplane_def, mem_ofPred_eq] at hy1 hy2
      linarith
    have hint_W_t : IntegrableOn (fun τ : ℝ ↦ ∫ y : EuclideanSpace ℝ (Fin n),
        (W x_bar t_bar - W y τ) * fractionalHeatKernel n s x_bar t_bar y τ)
        (Set.Iio t_bar) := by
      refine (hint_w_t.sub (hint_η_t.const_mul
        (ε * m * (4 * Real.pi) ^ ((n : ℝ) / 2)))).congr ?_
      filter_upwards [hcongr_ae] with τ hτ
      exact hτ.symm
    have hint_rhs := integrableOn_fractionalHeatKernel_reflect_Iio n hs0 hν lam hx_bar.2 t_bar
    rw [fractionalHeatOp_def]
    have hstep : (∫ τ in Set.Iio t_bar, ∫ y : EuclideanSpace ℝ (Fin n),
          (W x_bar t_bar - W y τ) * fractionalHeatKernel n s x_bar t_bar y τ) ≤
        (2 * (-m + ε * m)) * ∫ τ in Set.Iio t_bar, ∫ y in leftHalfSpace ν lam,
          fractionalHeatKernel n s x_bar t_bar (reflectAcross ν lam y) τ := by
      rw [← integral_const_mul]
      refine setIntegral_mono_ae_restrict hint_W_t (hint_rhs.const_mul _) ?_
      filter_upwards [hint_w_y, ae_restrict_mem measurableSet_Iio] with τ hw_int hτ
      have hdt : 0 < t_bar - τ := sub_pos.mpr hτ
      have ha4 : 0 < 1 / (4 * (t_bar - τ)) := by positivity
      have heq_η : (fun y : EuclideanSpace ℝ (Fin n) ↦
          (ε * m * (ηk t_bar - ηk τ)) * fractionalHeatKernel n s x_bar t_bar y τ) =
          fun y ↦ ((ε * m * (ηk t_bar - ηk τ)) / (t_bar - τ) ^ ((n : ℝ) / 2 + 1 + s)) *
            Real.exp (-(1 / (4 * (t_bar - τ))) * ‖x_bar - y‖ ^ 2) := by
        ext y; simp only [fractionalHeatKernel_def]
        have hexp : -‖x_bar - y‖ ^ 2 / (4 * (t_bar - τ)) =
            -(1 / (4 * (t_bar - τ))) * ‖x_bar - y‖ ^ 2 := by ring
        rw [hexp]; ring
      have hη_gauss : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
          (ε * m * (ηk t_bar - ηk τ)) * fractionalHeatKernel n s x_bar t_bar y τ) := by
        rw [heq_η]; exact (integrable_gaussian_euclidean n ha4 x_bar).const_mul _
      have hsub_y : (fun y : EuclideanSpace ℝ (Fin n) ↦
          (W x_bar t_bar - W y τ) * fractionalHeatKernel n s x_bar t_bar y τ) =
          fun y ↦ (w x_bar t_bar - w y τ) * fractionalHeatKernel n s x_bar t_bar y τ -
            (ε * m * (ηk t_bar - ηk τ)) * fractionalHeatKernel n s x_bar t_bar y τ := by
        ext y; simp only [W]; ring
      have hW_y_int : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
          (W x_bar t_bar - W y τ) * fractionalHeatKernel n s x_bar t_bar y τ) := by
        rw [hsub_y]; exact hw_int.sub hη_gauss
      have hK_int := integrableOn_fractionalHeatKernel_reflect s hν lam hx_bar.2 hτ
      have h_fold : (∫ y : EuclideanSpace ℝ (Fin n),
          (W x_bar t_bar - W y τ) * fractionalHeatKernel n s x_bar t_bar y τ) =
          ∫ y in leftHalfSpace ν lam,
            ((W x_bar t_bar - W y τ) * fractionalHeatKernel n s x_bar t_bar y τ +
             (W x_bar t_bar - W (reflectAcross ν lam y) τ) *
               fractionalHeatKernel n s x_bar t_bar (reflectAcross ν lam y) τ) := by
        have hint1 : IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) ↦
            (W x_bar t_bar - W y τ) * fractionalHeatKernel n s x_bar t_bar y τ)
            (leftHalfSpace ν lam) := hW_y_int.integrableOn
        have hint2 : IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) ↦
            (W x_bar t_bar - W (reflectAcross ν lam y) τ) *
              fractionalHeatKernel n s x_bar t_bar (reflectAcross ν lam y) τ)
            (leftHalfSpace ν lam) :=
          (((measurePreserving_reflectAcross hν lam).integrable_comp_emb
            (measurableEmbedding_reflectAcross hν lam)).mpr hW_y_int).integrableOn
        have hrefl_int : (∫ y in (reflectAcross ν lam) '' leftHalfSpace ν lam,
              (W x_bar t_bar - W y τ) * fractionalHeatKernel n s x_bar t_bar y τ) =
            ∫ y in leftHalfSpace ν lam,
              (W x_bar t_bar - W (reflectAcross ν lam y) τ) *
                fractionalHeatKernel n s x_bar t_bar (reflectAcross ν lam y) τ := by
          rw [(measurePreserving_reflectAcross hν lam).setIntegral_image_emb
            (measurableEmbedding_reflectAcross hν lam) _ (leftHalfSpace ν lam)]
        rw [← setIntegral_univ, huniv,
          setIntegral_union hdisj1 (hT_meas.union hR_meas)
            hW_y_int.integrableOn hW_y_int.integrableOn,
          setIntegral_union hdisj2 hR_meas hW_y_int.integrableOn hW_y_int.integrableOn,
          setIntegral_measure_zero _ (volume_hyperplane_eq_zero hν lam), zero_add,
          hrefl_int, integral_add hint1 hint2]
      rw [h_fold, ← integral_const_mul]
      refine setIntegral_mono_on (hW_y_int.integrableOn.add
        (((measurePreserving_reflectAcross hν lam).integrable_comp_emb
          (measurableEmbedding_reflectAcross hν lam)).mpr hW_y_int).integrableOn)
        (hK_int.const_mul _) hH_meas fun y hy ↦ ?_
      have hdiff_nonpos : W x_bar t_bar - W y τ ≤ 0 := sub_nonpos.mpr (hW_global_min y hy τ)
      have hK_lt := (fractionalHeatKernel_reflectAcross_lt s hν hx_bar.2 hy hτ).le
      have h1 : (W x_bar t_bar - W y τ) * fractionalHeatKernel n s x_bar t_bar y τ ≤
          (W x_bar t_bar - W y τ) *
            fractionalHeatKernel n s x_bar t_bar (reflectAcross ν lam y) τ :=
        mul_le_mul_of_nonpos_left hK_lt hdiff_nonpos
      have h_symm : (W x_bar t_bar - W y τ) + (W x_bar t_bar - W (reflectAcross ν lam y) τ) ≤
          2 * (-m + ε * m) := by
        have hw_sum : w y τ + w (reflectAcross ν lam y) τ = 0 := by rw [hw_anti]; ring
        have hη1 : ηk τ ≤ 1 := timeCutoff_le_one _
        have hεm_nn : 0 ≤ ε * m := mul_nonneg hε0.le hm0.le
        have hmul : ε * m * ηk τ ≤ ε * m := by nlinarith
        have hW_bar_m : w x_bar t_bar - ε * m * ηk t_bar ≤ -m := hW_bar_le
        dsimp only [W]
        linarith
      have hK_pos := (fractionalHeatKernel_pos n s x_bar (reflectAcross ν lam y) hτ).le
      have h2 := mul_le_mul_of_nonneg_right h_symm hK_pos
      linarith
    have h_two_neg : 2 * (-m + ε * m) ≤ 0 := by nlinarith
    have h_slab_le := h_slab hν lam hx_bar.2 hd0 le_rfl t_bar
    calc fractionalHeatConst n s *
          ∫ τ in Set.Iio t_bar, ∫ y : EuclideanSpace ℝ (Fin n),
            (W x_bar t_bar - W y τ) * fractionalHeatKernel n s x_bar t_bar y τ
        ≤ fractionalHeatConst n s *
            ((2 * (-m + ε * m)) * ∫ τ in Set.Iio t_bar, ∫ y in leftHalfSpace ν lam,
              fractionalHeatKernel n s x_bar t_bar (reflectAcross ν lam y) τ) :=
          mul_le_mul_of_nonneg_left hstep hC_pos.le
      _ = (2 * (-m + ε * m)) *
            (fractionalHeatConst n s * ∫ τ in Set.Iio t_bar, ∫ y in leftHalfSpace ν lam,
              fractionalHeatKernel n s x_bar t_bar (reflectAcross ν lam y) τ) := by ring
      _ ≤ (2 * (-m + ε * m)) * (c_slab / d ^ (2 * s)) :=
          mul_le_mul_of_nonpos_left h_slab_le h_two_neg
  have hop_lower : -max C_val 0 * m - C_eta * ε * m ≤ fractionalHeatOp n s W x_bar t_bar := by
    have hC_pos := fractionalHeatConst_pos n hs0 hs1
    rw [fractionalHeatOp_def]
    have h_t_eq : (∫ τ in Set.Iio t_bar, ∫ y : EuclideanSpace ℝ (Fin n),
          (W x_bar t_bar - W y τ) * fractionalHeatKernel n s x_bar t_bar y τ) =
        (∫ τ in Set.Iio t_bar, ∫ y : EuclideanSpace ℝ (Fin n),
          (w x_bar t_bar - w y τ) * fractionalHeatKernel n s x_bar t_bar y τ) -
        (ε * m * (4 * Real.pi) ^ ((n : ℝ) / 2)) *
          (∫ τ in Set.Iio t_bar, (ηk t_bar - ηk τ) / (t_bar - τ) ^ (1 + s)) := by
      rw [setIntegral_congr_ae measurableSet_Iio
          ((ae_restrict_iff' measurableSet_Iio).mp hcongr_ae),
        integral_sub hint_w_t (hint_η_t.const_mul _), integral_const_mul]
    rw [h_t_eq, mul_sub]
    have h_w_term : fractionalHeatConst n s *
        ∫ τ in Set.Iio t_bar, ∫ y : EuclideanSpace ℝ (Fin n),
          (w x_bar t_bar - w y τ) * fractionalHeatKernel n s x_bar t_bar y τ =
        C_val * w x_bar t_bar := by
      rw [← fractionalHeatOp_def, hw_pde]
    have h_η_term : fractionalHeatConst n s *
        ((ε * m * (4 * Real.pi) ^ ((n : ℝ) / 2)) *
          ∫ τ in Set.Iio t_bar, (ηk t_bar - ηk τ) / (t_bar - τ) ^ (1 + s)) =
        (ε * m) * marchaudLeftDeriv s ηk t_bar := by
      rw [fractionalHeatConst_def, marchaudLeftDeriv_def]
      have hpi_ne : Real.pi ^ ((n : ℝ) / 2) ≠ 0 :=
        (Real.rpow_pos_of_pos Real.pi_pos _).ne'
      have h4_eq : (4 * Real.pi) ^ ((n : ℝ) / 2) =
          (4 : ℝ) ^ ((n : ℝ) / 2) * Real.pi ^ ((n : ℝ) / 2) :=
        Real.mul_rpow (by positivity) Real.pi_pos.le
      rw [h4_eq]
      field_simp [hpi_ne]
    rw [h_w_term, h_η_term]
    have hη_bound : |marchaudLeftDeriv s ηk t_bar| ≤ C_eta := by
      have h1 := h_cut t_k 1 zero_lt_one t_bar
      have heq_η : (fun τ : ℝ ↦ timeCutoff ((τ - t_k) / 1)) = ηk := by ext τ; simp [ηk]
      rw [heq_η, Real.one_rpow, div_one] at h1
      exact h1
    have hCw_ge : -max C_val 0 * m ≤ C_val * w x_bar t_bar := by
      rcases le_or_gt C_val 0 with hC_le | hC_gt
      · rw [max_eq_right hC_le, neg_zero, zero_mul]
        exact mul_nonneg_of_nonpos_of_nonpos hC_le hw_bar_neg.le
      · rw [max_eq_left hC_gt.le]
        nlinarith [hw_bar_bounds.1]
    have h_err_le : (ε * m) * marchaudLeftDeriv s ηk t_bar ≤ C_eta * ε * m := by
      have h1 := (abs_le.mp hη_bound).2
      have h2 : 0 ≤ ε * m := mul_nonneg hε0.le hm0.le
      nlinarith
    linarith
  have h_comb : 2 * (c_slab / d ^ (2 * s)) * (1 - ε) ≤ max C_val 0 + C_eta * ε := by
    have h1 : -max C_val 0 * m - C_eta * ε * m ≤ 2 * (-m + ε * m) * (c_slab / d ^ (2 * s)) :=
      hop_lower.trans hop_upper
    have h2 : (2 * (c_slab / d ^ (2 * s)) * (1 - ε)) * m ≤ (max C_val 0 + C_eta * ε) * m := by
      linarith
    exact le_of_mul_le_mul_right h2 hm0
  have hd_pow_pos : 0 < d ^ (2 * s) := Real.rpow_pos_of_pos hd0 _
  have h_first : c_slab * (1 - ε) ≤ (max C_val 0 + C_eta * ε) * d ^ (2 * s) := by
    have h1 : c_slab / d ^ (2 * s) * (1 - ε) ≤ max C_val 0 + C_eta * ε := by
      have hpos_t : 0 ≤ (c_slab / d ^ (2 * s)) * (1 - ε) :=
        mul_nonneg (div_nonneg hc_slab0.le hd_pow_pos.le) (by linarith)
      linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hd_pow_pos] at h1
    exact h1
  have hd_pow_le : d ^ (2 * s) ≤ 2 ^ (2 * s) :=
    Real.rpow_le_rpow hd0.le hd_lt2.le (by positivity)
  have h_rhs_nonneg : 0 ≤ max C_val 0 + C_eta * ε := by positivity
  have h_second : (c_slab / 2 ^ (2 * s)) * (1 - ε) ≤ max C_val 0 + C_eta * ε := by
    have h2 : (max C_val 0 + C_eta * ε) * d ^ (2 * s) ≤ (max C_val 0 + C_eta * ε) * 2 ^ (2 * s) :=
      mul_le_mul_of_nonneg_left hd_pow_le h_rhs_nonneg
    have h3 : c_slab * (1 - ε) ≤ (max C_val 0 + C_eta * ε) * 2 ^ (2 * s) := h_first.trans h2
    rw [div_mul_eq_mul_div, div_le_iff₀ (Real.rpow_pos_of_pos zero_lt_two _)]
    exact h3
  exact ⟨h_first, h_second⟩

theorem strong_zero_slice_of_antisymm_ballCap {n : ℕ} {s ε : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hε : 0 < ε)
    {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) (lam : ℝ)
    {w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hw_cont : Continuous (Function.uncurry w))
    (hw_loc : IsParabolicHolderLoc n (s + ε) (ballCap ν lam) Set.univ w)
    (hw_slow : IsSlowlyIncreasing n s w)
    (hw_anti : ∀ (y : EuclideanSpace ℝ (Fin n)) (τ : ℝ), w (reflectAcross ν lam y) τ = -w y τ)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ ballCap ν lam) (t₀ : ℝ)
    (hw_zero_pt : w x₀ t₀ = 0)
    (hw_nonneg : ∀ y ∈ leftHalfSpace ν lam, ∀ τ ≤ t₀, 0 ≤ w y τ)
    (hop_zero : fractionalHeatOp n s w x₀ t₀ = 0) :
    ∀ y ∈ leftHalfSpace ν lam, ∀ τ ≤ t₀, w y τ = 0 := by
  have hcap_open : IsOpen (ballCap ν lam) := isOpen_ballCap ν lam
  have hae := fractionalHeatOp_strict_zero_of_antisymm_slow hs0 hs1 hε hν lam hcap_open
    hw_loc hw_slow hw_cont.measurable.aestronglyMeasurable hw_anti hx₀ hx₀.2 t₀ hw_zero_pt
    (fun y hy τ hτ ↦ hw_nonneg y hy τ hτ.le) hop_zero
  have h_all_lt : ∀ y ∈ leftHalfSpace ν lam, ∀ τ < t₀, w y τ = 0 := by
    have hH_open : IsOpen (leftHalfSpace ν lam) :=
      isOpen_lt (continuous_id.inner continuous_const) continuous_const
    intro y hy τ hτ
    by_contra hne
    have h_open : IsOpen {p : EuclideanSpace ℝ (Fin n) × ℝ |
        p.1 ∈ leftHalfSpace ν lam ∧ w p.1 p.2 ≠ 0} :=
      (hH_open.preimage continuous_fst).inter (isOpen_ne.preimage hw_cont)
    obtain ⟨U₁, hU₁, U₂, hU₂, hsub⟩ :=
      mem_nhds_prod_iff.mp (h_open.mem_nhds ⟨hy, hne⟩)
    obtain ⟨δ₁, hδ₁0, hδ₁⟩ := Metric.nhds_basis_ball.mem_iff.mp hU₁
    obtain ⟨δ₂, hδ₂0, hδ₂⟩ := Metric.nhds_basis_ball.mem_iff.mp hU₂
    let δ : ℝ := min δ₂ ((t₀ - τ) / 2)
    have hδ0 : 0 < δ := lt_min hδ₂0 (by linarith)
    have h_pos_t : 0 < volume (Metric.ball τ δ ∩ Set.Iio t₀) := by
      have hsub_t : Metric.ball τ δ ⊆ Metric.ball τ δ ∩ Set.Iio t₀ := by
        intro σ hσ; refine ⟨hσ, ?_⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hσ
        have hδ_le : δ ≤ (t₀ - τ) / 2 := min_le_right _ _
        change σ < t₀
        linarith [hσ.2, hδ_le]
      exact lt_of_lt_of_le (Metric.measure_ball_pos volume τ hδ0) (measure_mono hsub_t)
    have h_ev_t : ∃ σ ∈ Metric.ball τ δ ∩ Set.Iio t₀,
        ∀ᵐ z ∂(volume.restrict (leftHalfSpace ν lam)), w z σ = 0 := by
      have h_compl : (volume.restrict (Set.Iio t₀))
          {σ | ¬ ∀ᵐ z ∂(volume.restrict (leftHalfSpace ν lam)), w z σ = 0} = 0 :=
        ae_iff.mp hae
      by_contra hnone
      have hnone' : ∀ σ ∈ Metric.ball τ δ ∩ Set.Iio t₀,
          ¬ ∀ᵐ z ∂(volume.restrict (leftHalfSpace ν lam)), w z σ = 0 :=
        fun σ hσ h_ae ↦ hnone ⟨σ, hσ, h_ae⟩
      have hmeas0 : (volume.restrict (Set.Iio t₀)) (Metric.ball τ δ ∩ Set.Iio t₀) = 0 :=
        measure_mono_null (fun σ hσ ↦ hnone' σ hσ) h_compl
      rw [Measure.restrict_apply' measurableSet_Iio, inter_assoc, inter_self] at hmeas0
      exact h_pos_t.ne' hmeas0
    obtain ⟨σ, hσ_mem, hae_z⟩ := h_ev_t
    have h_pos_z : 0 < (volume.restrict (leftHalfSpace ν lam)) (Metric.ball y δ₁) := by
      rw [Measure.restrict_apply' hH_open.measurableSet]
      exact ((Metric.isOpen_ball (x := y) (ε := δ₁)).inter hH_open).measure_pos volume
        ⟨y, Metric.mem_ball_self hδ₁0, hy⟩
    have h_ev_z : ∃ z ∈ Metric.ball y δ₁ ∩ leftHalfSpace ν lam, w z σ = 0 := by
      have h_compl : (volume.restrict (leftHalfSpace ν lam)) {z | w z σ ≠ 0} = 0 :=
        ae_iff.mp hae_z
      by_contra hnone; push Not at hnone
      have hmeas0 : (volume.restrict (leftHalfSpace ν lam))
          (Metric.ball y δ₁ ∩ leftHalfSpace ν lam) = 0 :=
        measure_mono_null (fun z hz ↦ hnone z hz) h_compl
      rw [Measure.restrict_apply' hH_open.measurableSet, inter_assoc, inter_self] at hmeas0
      rw [Measure.restrict_apply' hH_open.measurableSet] at h_pos_z
      exact h_pos_z.ne' hmeas0
    obtain ⟨z, hz_mem, hwz0⟩ := h_ev_z
    have hz_u1 : z ∈ U₁ := hδ₁ hz_mem.1
    have hσ_u2 : σ ∈ U₂ := hδ₂ (Metric.ball_subset_ball (min_le_left _ _) hσ_mem.1)
    have hne_z : w z σ ≠ 0 := (hsub (Set.mk_mem_prod hz_u1 hσ_u2)).2
    exact hne_z hwz0
  intro y hy τ hτ
  rcases lt_or_eq_of_le hτ with hlt | heq
  · exact h_all_lt y hy τ hlt
  · rw [heq]
    have h_lim_0 : Tendsto (fun k : ℕ ↦ w y (t₀ - 1 / ((k : ℝ) + 1))) atTop (nhds (w y t₀)) := by
      have h_t : Tendsto (fun k : ℕ ↦ t₀ - 1 / ((k : ℝ) + 1)) atTop (nhds t₀) := by
        simpa [sub_zero] using
          (tendsto_const_nhds (x := t₀)).sub tendsto_one_div_add_atTop_nhds_zero_nat
      have h_pair : Tendsto (fun k : ℕ ↦ (y, t₀ - 1 / ((k : ℝ) + 1))) atTop (nhds (y, t₀)) := by
        rw [nhds_prod_eq]
        exact tendsto_const_nhds.prodMk h_t
      exact (hw_cont.continuousAt (x := (y, t₀))).tendsto.comp h_pair
    have h_zero_seq : ∀ k : ℕ, w y (t₀ - 1 / ((k : ℝ) + 1)) = 0 := fun k ↦
      h_all_lt y hy _ (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity])
    simp_rw [h_zero_seq] at h_lim_0
    exact tendsto_nhds_unique h_lim_0 tendsto_const_nhds

/-! ### Unit-Ball Parabolic Second-Difference Bound -/

private lemma bounded_on_unitBall_Icc_of_isParabolicHolder {n : ℕ} :
    ∀ (k : ℕ) {α : ℝ}, 0 < α → Nat.floor α = k →
      ∀ {w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ},
        IsParabolicHolder n α (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) Set.univ w →
        ∀ t₀ : ℝ, ∃ M_w : ℝ, 0 ≤ M_w ∧
          ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
            ∀ t ∈ Set.Icc (t₀ - 1) (t₀ + 1), |w x t| ≤ M_w
  | 0, α, hα, hk, w, hw, t₀ => by
    have hlt1 : α < 1 := by
      by_contra hge
      have h1 : 1 ≤ Nat.floor α := Nat.le_floor (by exact_mod_cast not_lt.mp hge)
      omega
    have hx0_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      Metric.mem_ball_self zero_lt_one
    rw [IsParabolicHolder_def] at hw
    split_ifs at hw with hhalf hle1
    · obtain ⟨C, hC0, hC⟩ := hw
      refine ⟨|w 0 t₀| + C * (2 : ℝ) ^ (2 * α), by positivity, fun x hx t ht ↦ ?_⟩
      have h1 := hC x hx t (Set.mem_univ t) 0 hx0_mem t₀ (Set.mem_univ t₀)
      rw [sub_zero] at h1
      have hx_le : ‖x‖ ≤ 1 := (dist_zero_right x).symm.trans_le (Metric.mem_ball.mp hx).le
      have ht_le : |t - t₀| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hsqrt_le : Real.sqrt |t - t₀| ≤ 1 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ht_le
      have hsum_le : ‖x‖ + Real.sqrt |t - t₀| ≤ 2 := by linarith
      have hpow_le : (‖x‖ + Real.sqrt |t - t₀|) ^ (2 * α) ≤ (2 : ℝ) ^ (2 * α) :=
        Real.rpow_le_rpow (by positivity) hsum_le (by positivity)
      have habs : |w x t| ≤ |w 0 t₀| + |w x t - w 0 t₀| := by
        simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
          abs_add_le (w 0 t₀) (w x t - w 0 t₀)
      linarith [habs, h1.trans (mul_le_mul_of_nonneg_left hpow_le hC0)]
    · obtain ⟨C, hC0, hCt, hDiff, hDx, _⟩ := hw
      let M₁ : ℝ := ‖fderiv ℝ (fun z ↦ w z t₀) 0‖ + C
      refine ⟨|w 0 t₀| + M₁ + C, by positivity, fun x hx t ht ↦ ?_⟩
      have hx_le : ‖x‖ ≤ 1 := (dist_zero_right x).symm.trans_le (Metric.mem_ball.mp hx).le
      have ht_le : |t - t₀| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hMx : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
          ‖fderiv ℝ (fun z ↦ w z t₀) y‖ ≤ M₁ := by
        intro y hy
        have hy_le : ‖y‖ ≤ 1 := (dist_zero_right y).symm.trans_le (Metric.mem_ball.mp hy).le
        have hd := hDx y hy 0 hx0_mem t₀ (Set.mem_univ t₀)
        rw [sub_zero] at hd
        have hpow_le : ‖y‖ ^ (2 * α - 1) ≤ 1 :=
          Real.rpow_le_one (norm_nonneg y) hy_le (by linarith)
        have htri : ‖fderiv ℝ (fun z ↦ w z t₀) y‖ ≤
            ‖fderiv ℝ (fun z ↦ w z t₀) 0‖ +
              ‖fderiv ℝ (fun z ↦ w z t₀) y - fderiv ℝ (fun z ↦ w z t₀) 0‖ := by
          simpa using norm_add_le (fderiv ℝ (fun z ↦ w z t₀) 0)
            (fderiv ℝ (fun z ↦ w z t₀) y - fderiv ℝ (fun z ↦ w z t₀) 0)
        dsimp only [M₁]
        nlinarith
      have hsp :=
        (convex_ball (0 : EuclideanSpace ℝ (Fin n)) 1).norm_image_sub_le_of_norm_fderiv_le
          (hDiff t₀ (Set.mem_univ t₀)) hMx hx0_mem hx
      rw [Real.norm_eq_abs, sub_zero] at hsp
      have hsp_le : |w x t₀ - w 0 t₀| ≤ M₁ :=
        hsp.trans (mul_le_of_le_one_right (by positivity) hx_le)
      have htm := hCt x hx t (Set.mem_univ t) t₀ (Set.mem_univ t₀)
      have htm_le : |w x t - w x t₀| ≤ C :=
        htm.trans (mul_le_of_le_one_right hC0 (Real.rpow_le_one (abs_nonneg _) ht_le hα.le))
      have habs : |w x t| ≤ |w 0 t₀| + |w x t₀ - w 0 t₀| + |w x t - w x t₀| := by
        have h1 : |w x t| ≤ |w x t₀| + |w x t - w x t₀| := by
          simpa [sub_eq_add_neg, add_assoc] using abs_add_le (w x t₀) (w x t - w x t₀)
        have h2 : |w x t₀| ≤ |w 0 t₀| + |w x t₀ - w 0 t₀| := by
          simpa [sub_eq_add_neg, add_assoc] using abs_add_le (w 0 t₀) (w x t₀ - w 0 t₀)
        linarith
      linarith
    · linarith
  | k + 1, α, hα, hk, w, hw, t₀ => by
    have ih := fun {α' : ℝ} (hα' : 0 < α') (hk' : Nat.floor α' = k)
        {w' : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
        (hw' : IsParabolicHolder n α' (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) Set.univ w')
        (t₀' : ℝ) ↦
      bounded_on_unitBall_Icc_of_isParabolicHolder k hα' hk' hw' t₀'
    have hx0_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      Metric.mem_ball_self zero_lt_one
    have hα_ge1 : (1 : ℝ) ≤ α := by
      simpa using (Nat.le_floor_iff (n := 1) hα.le).mp (by omega)
    rcases eq_or_lt_of_le hα_ge1 with rfl | hα_gt
    · rw [IsParabolicHolder_def] at hw
      split_ifs at hw with hhalf
      · linarith
      · obtain ⟨C, hC0, hCt, hDiff, hDx, _⟩ := hw
        let M₁ : ℝ := ‖fderiv ℝ (fun z ↦ w z t₀) 0‖ + C
        refine ⟨|w 0 t₀| + M₁ + C, by positivity, fun x hx t ht ↦ ?_⟩
        have hx_le : ‖x‖ ≤ 1 := (dist_zero_right x).symm.trans_le (Metric.mem_ball.mp hx).le
        have ht_le : |t - t₀| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have hMx : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
            ‖fderiv ℝ (fun z ↦ w z t₀) y‖ ≤ M₁ := by
          intro y hy
          have hy_le : ‖y‖ ≤ 1 := (dist_zero_right y).symm.trans_le (Metric.mem_ball.mp hy).le
          have hd := hDx y hy 0 hx0_mem t₀ (Set.mem_univ t₀)
          rw [sub_zero, show 2 * (1 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] at hd
          have htri : ‖fderiv ℝ (fun z ↦ w z t₀) y‖ ≤
              ‖fderiv ℝ (fun z ↦ w z t₀) 0‖ +
                ‖fderiv ℝ (fun z ↦ w z t₀) y - fderiv ℝ (fun z ↦ w z t₀) 0‖ := by
            simpa using norm_add_le (fderiv ℝ (fun z ↦ w z t₀) 0)
              (fderiv ℝ (fun z ↦ w z t₀) y - fderiv ℝ (fun z ↦ w z t₀) 0)
          dsimp only [M₁]; nlinarith
        have hsp :=
          (convex_ball (0 : EuclideanSpace ℝ (Fin n)) 1).norm_image_sub_le_of_norm_fderiv_le
            (hDiff t₀ (Set.mem_univ t₀)) hMx hx0_mem hx
        rw [Real.norm_eq_abs, sub_zero] at hsp
        have hsp_le : |w x t₀ - w 0 t₀| ≤ M₁ :=
          hsp.trans (mul_le_of_le_one_right (by positivity) hx_le)
        have htm := hCt x hx t (Set.mem_univ t) t₀ (Set.mem_univ t₀)
        rw [Real.rpow_one] at htm
        have htm_le : |w x t - w x t₀| ≤ C := htm.trans (mul_le_of_le_one_right hC0 ht_le)
        have habs : |w x t| ≤ |w 0 t₀| + |w x t₀ - w 0 t₀| + |w x t - w x t₀| := by
          have h1 : |w x t| ≤ |w x t₀| + |w x t - w x t₀| := by
            simpa [sub_eq_add_neg, add_assoc] using abs_add_le (w x t₀) (w x t - w x t₀)
          have h2 : |w x t₀| ≤ |w 0 t₀| + |w x t₀ - w 0 t₀| := by
            simpa [sub_eq_add_neg, add_assoc] using abs_add_le (w 0 t₀) (w x t₀ - w 0 t₀)
          linarith
        linarith
    · rw [IsParabolicHolder_def] at hw
      split_ifs at hw with hhalf hle1
      · linarith
      · linarith
      obtain ⟨hDiff_t, hDiff_x, hDiff_xx, hdt_holder, hdxx_holder⟩ := hw
      have hk_sub : Nat.floor (α - 1) = k := by rw [Nat.floor_sub_one α, hk]; omega
      obtain ⟨Mt, hMt0, hMt⟩ := ih (by linarith) hk_sub hdt_holder t₀
      let b := EuclideanSpace.basisFun (Fin n) ℝ
      have hcomp : ∀ i j : Fin n, ∃ Mij : ℝ, 0 ≤ Mij ∧
          ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
            |fderiv ℝ (fun z ↦ fderiv ℝ (fun w' ↦ w w' t₀) z (b i)) x (b j)| ≤ Mij := by
        intro i j
        obtain ⟨Mij, hMij0, hMij⟩ := ih (by linarith) hk_sub (hdxx_holder (b i) (b j)) t₀
        exact ⟨Mij, hMij0, fun x hx ↦ hMij x hx t₀ ⟨by linarith, by linarith⟩⟩
      choose Mij hMij0 hMij using hcomp
      let M₂ : ℝ := ∑ i : Fin n, ∑ j : Fin n, Mij i j
      have hM₂0 : 0 ≤ M₂ := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hMij0 i j
      have hM₂_bound : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
          ∀ v : EuclideanSpace ℝ (Fin n),
            ‖fderiv ℝ (fun z ↦ fderiv ℝ (fun w' ↦ w w' t₀) z v) x‖ ≤ M₂ * ‖v‖ := by
        intro x hx v
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u' ↦ ?_
        have hv_eq : v = ∑ i : Fin n, v i • b i := (b.sum_repr v).symm
        have hu'_eq : u' = ∑ j : Fin n, u' j • b j := (b.sum_repr u').symm
        have hbilin : fderiv ℝ (fun z ↦ fderiv ℝ (fun w' ↦ w w' t₀) z v) x u' =
            ∑ i : Fin n, ∑ j : Fin n, (v i * u' j) *
              fderiv ℝ (fun z ↦ fderiv ℝ (fun w' ↦ w w' t₀) z (b i)) x (b j) := by
          have hlin_v : (fun z ↦ fderiv ℝ (fun w' ↦ w w' t₀) z v) =
              ∑ i : Fin n, v i • (fun z ↦ fderiv ℝ (fun w' ↦ w w' t₀) z (b i)) := by
            ext z
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            conv_lhs => rw [hv_eq, map_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [map_smul, smul_eq_mul]
          rw [hlin_v,
            fderiv_sum (fun i _ ↦ (hDiff_xx t₀ (Set.mem_univ t₀) (b i) x hx).const_smul _)]
          simp only [sum_apply, fderiv_const_smul (hDiff_xx t₀ (Set.mem_univ t₀) _ x hx),
            FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
          conv_lhs =>
            arg 2; ext i
            rw [hu'_eq, map_sum]
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_smul, smul_eq_mul]; ring
        rw [Real.norm_eq_abs, hbilin]
        calc |∑ i : Fin n, ∑ j : Fin n, (v i * u' j) *
                fderiv ℝ (fun z ↦ fderiv ℝ (fun w' ↦ w w' t₀) z (b i)) x (b j)|
            ≤ ∑ i : Fin n, ∑ j : Fin n, |(v i * u' j) *
                fderiv ℝ (fun z ↦ fderiv ℝ (fun w' ↦ w w' t₀) z (b i)) x (b j)| :=
              (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
          _ ≤ ∑ i : Fin n, ∑ j : Fin n, (‖v‖ * ‖u'‖) * Mij i j := by
              refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
              rw [abs_mul, abs_mul]
              have hvi : |v i| ≤ ‖v‖ := by
                simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i
              have huj : |u' j| ≤ ‖u'‖ := by
                simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u' j
              exact mul_le_mul (mul_le_mul hvi huj (abs_nonneg _) (norm_nonneg v))
                (hMij i j x hx) (abs_nonneg _) (by positivity)
          _ = M₂ * ‖v‖ * ‖u'‖ := by
              simp_rw [← Finset.mul_sum]; dsimp only [M₂]; ring
      let M₁ : ℝ := ‖fderiv ℝ (fun z ↦ w z t₀) 0‖ + M₂
      refine ⟨|w 0 t₀| + M₁ + Mt, by positivity, fun x hx t ht ↦ ?_⟩
      have hx_le : ‖x‖ ≤ 1 := (dist_zero_right x).symm.trans_le (Metric.mem_ball.mp hx).le
      have ht_le : |t - t₀| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hMx : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
          ‖fderiv ℝ (fun z ↦ w z t₀) y‖ ≤ M₁ := by
        intro y hy
        have hy_le : ‖y‖ ≤ 1 := (dist_zero_right y).symm.trans_le (Metric.mem_ball.mp hy).le
        have hd : ‖fderiv ℝ (fun z ↦ w z t₀) y - fderiv ℝ (fun z ↦ w z t₀) 0‖ ≤ M₂ * ‖y‖ := by
          refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
          have hdv :=
            (convex_ball (0 : EuclideanSpace ℝ (Fin n)) 1).norm_image_sub_le_of_norm_fderiv_le
              (hDiff_xx t₀ (Set.mem_univ t₀) v) (fun z hz ↦ hM₂_bound z hz v) hx0_mem hy
          rw [sub_zero] at hdv
          calc ‖(fderiv ℝ (fun z ↦ w z t₀) y - fderiv ℝ (fun z ↦ w z t₀) 0) v‖
              = ‖fderiv ℝ (fun z ↦ w z t₀) y v - fderiv ℝ (fun z ↦ w z t₀) 0 v‖ := rfl
            _ ≤ M₂ * ‖v‖ * ‖y‖ := hdv
            _ = M₂ * ‖y‖ * ‖v‖ := by ring
        have htri : ‖fderiv ℝ (fun z ↦ w z t₀) y‖ ≤
            ‖fderiv ℝ (fun z ↦ w z t₀) 0‖ +
              ‖fderiv ℝ (fun z ↦ w z t₀) y - fderiv ℝ (fun z ↦ w z t₀) 0‖ := by
          simpa using norm_add_le (fderiv ℝ (fun z ↦ w z t₀) 0)
            (fderiv ℝ (fun z ↦ w z t₀) y - fderiv ℝ (fun z ↦ w z t₀) 0)
        dsimp only [M₁]
        nlinarith
      have hsp :=
        (convex_ball (0 : EuclideanSpace ℝ (Fin n)) 1).norm_image_sub_le_of_norm_fderiv_le
          (hDiff_x t₀ (Set.mem_univ t₀)) hMx hx0_mem hx
      rw [Real.norm_eq_abs, sub_zero] at hsp
      have hsp_le : |w x t₀ - w 0 t₀| ≤ M₁ :=
        hsp.trans (mul_le_of_le_one_right (by positivity) hx_le)
      have htm := (convex_Icc (t₀ - 1) (t₀ + 1)).norm_image_sub_le_of_norm_deriv_le
        (fun τ _ ↦ hDiff_t x hx τ (Set.mem_univ τ))
        (fun τ hτ ↦ by rw [Real.norm_eq_abs]; exact hMt x hx τ hτ)
        (x := t) (y := t₀) ht ⟨by linarith, by linarith⟩
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm (w x t₀), abs_sub_comm t₀ t] at htm
      have htm_le : |w x t - w x t₀| ≤ Mt := htm.trans (mul_le_of_le_one_right hMt0 ht_le)
      have habs : |w x t| ≤ |w 0 t₀| + |w x t₀ - w 0 t₀| + |w x t - w x t₀| := by
        have h1 : |w x t| ≤ |w x t₀| + |w x t - w x t₀| := by
          simpa [sub_eq_add_neg, add_assoc] using abs_add_le (w x t₀) (w x t - w x t₀)
        have h2 : |w x t₀| ≤ |w 0 t₀| + |w x t₀ - w 0 t₀| := by
          simpa [sub_eq_add_neg, add_assoc] using abs_add_le (w 0 t₀) (w x t₀ - w 0 t₀)
        linarith
      linarith

/-- Symmetric parabolic second-difference bound on the unit ball $B_1(0)$ at any reference
time $t_0 \in \mathbb{R}$ for $u \in C^{2\alpha,\alpha}_{x,t}(B_1(0) \times \mathbb{R})$. -/
theorem parabolic_second_diff_bound_unitBall {n : ℕ} {α : ℝ} (hα : 0 < α)
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu : IsParabolicHolder n α (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) Set.univ u)
    (t₀ : ℝ) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
        ∀ z : EuclideanSpace ℝ (Fin n), ∀ σ : ℝ,
          x - z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 →
          x + z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 →
          0 < σ → σ < 1 →
          |u x t₀ - u x (t₀ - σ)| ≤ C₁ * σ ^ min α 1 ∧
          |2 * u x (t₀ - σ) - u (x - z) (t₀ - σ) - u (x + z) (t₀ - σ)| ≤
            C₂ * ‖z‖ ^ (2 * min α 1) := by
  have hconv : Convex ℝ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := convex_ball 0 1
  rw [IsParabolicHolder_def] at hu
  split_ifs at hu with hhalf hle1
  · obtain ⟨C, hC0, hC⟩ := hu
    rw [min_eq_left (by linarith)]
    refine ⟨C, 2 * C, hC0, by positivity, fun x hx z σ hxm hxp hσ0 _ ↦ ⟨?_, ?_⟩⟩
    · have h1 := hC x hx t₀ (Set.mem_univ t₀) x hx (t₀ - σ) (Set.mem_univ _)
      simp only [sub_self, norm_zero, zero_add, sub_sub_cancel, abs_of_pos hσ0] at h1
      have hsqrt : (Real.sqrt σ) ^ (2 * α) = σ ^ α := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hσ0.le]; congr 1; ring
      rwa [hsqrt] at h1
    · have h1 := hC (x + z) hxp (t₀ - σ) (Set.mem_univ _) x hx (t₀ - σ) (Set.mem_univ _)
      have h2 := hC (x - z) hxm (t₀ - σ) (Set.mem_univ _) x hx (t₀ - σ) (Set.mem_univ _)
      have hs1 : (x + z) - x = z := add_sub_cancel_left x z
      have hs2 : (x - z) - x = -z := by module
      rw [hs1, sub_self, abs_zero, Real.sqrt_zero, add_zero] at h1
      rw [hs2, norm_neg, sub_self, abs_zero, Real.sqrt_zero, add_zero] at h2
      have htri : |2 * u x (t₀ - σ) - u (x - z) (t₀ - σ) - u (x + z) (t₀ - σ)| ≤
          |u (x + z) (t₀ - σ) - u x (t₀ - σ)| + |u (x - z) (t₀ - σ) - u x (t₀ - σ)| := by
        have heq : 2 * u x (t₀ - σ) - u (x - z) (t₀ - σ) - u (x + z) (t₀ - σ) =
            -(u (x + z) (t₀ - σ) - u x (t₀ - σ)) + -(u (x - z) (t₀ - σ) - u x (t₀ - σ)) := by ring
        rw [heq]; exact (abs_add_le _ _).trans (by rw [abs_neg, abs_neg])
      linarith
  · obtain ⟨C, hC0, hCt, hDiff, hDx, _⟩ := hu
    rw [min_eq_left hle1]
    refine ⟨C, (2 : ℝ) ^ (2 * α - 1) * C, hC0, by positivity, fun x hx z σ hxm hxp hσ0 _ ↦ ⟨?_, ?_⟩⟩
    · have h1 := hCt x hx t₀ (Set.mem_univ t₀) (t₀ - σ) (Set.mem_univ _)
      simpa [sub_sub_cancel, abs_of_pos hσ0] using h1
    · let τ := t₀ - σ
      have hline_pos : ∀ θ ∈ Set.Icc (0 : ℝ) 1, x + θ • z ∈ Metric.ball 0 1 := by
        intro θ hθ
        convert hconv hx hxp (by linarith [hθ.2] : 0 ≤ 1 - θ) hθ.1 (by ring) using 1; module
      have hline_neg : ∀ θ ∈ Set.Icc (0 : ℝ) 1, x - θ • z ∈ Metric.ball 0 1 := by
        intro θ hθ
        convert hconv hx hxm (by linarith [hθ.2] : 0 ≤ 1 - θ) hθ.1 (by ring) using 1; module
      let h : ℝ → ℝ := fun θ ↦ u (x + θ • z) τ + u (x - θ • z) τ
      have hh_deriv : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
          HasDerivAt h (fderiv ℝ (fun w ↦ u w τ) (x + θ • z) z -
            fderiv ℝ (fun w ↦ u w τ) (x - θ • z) z) θ := by
        intro θ hθ
        have hp : HasDerivAt (fun s : ℝ ↦ x + s • z) z θ := by
          simpa using ((hasDerivAt_id θ).smul_const z).const_add x
        have hm : HasDerivAt (fun s : ℝ ↦ x - s • z) (-z) θ := by
          simpa [sub_eq_add_neg] using (((hasDerivAt_id θ).smul_const z).neg).const_add x
        have h1 :=
          (hDiff τ (Set.mem_univ τ) (x + θ • z) (hline_pos θ hθ)).hasFDerivAt.comp_hasDerivAt θ hp
        have h2 :=
          (hDiff τ (Set.mem_univ τ) (x - θ • z) (hline_neg θ hθ)).hasFDerivAt.comp_hasDerivAt θ hm
        convert h1.add h2 using 1
        · ext s; simp [h, sub_eq_add_neg]
        · simp [map_neg, sub_eq_add_neg]
      have hh_bound : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
          ‖fderiv ℝ (fun w ↦ u w τ) (x + θ • z) z -
            fderiv ℝ (fun w ↦ u w τ) (x - θ • z) z‖ ≤
          (2 : ℝ) ^ (2 * α - 1) * C * ‖z‖ ^ (2 * α) := by
        intro θ hθ
        have hexp : 0 < 2 * α - 1 := by linarith
        have hdiff_pts : (x + θ • z) - (x - θ • z) = (2 * θ) • z := by module
        have hnorm_pts : ‖(x + θ • z) - (x - θ • z)‖ ≤ 2 * ‖z‖ := by
          rw [hdiff_pts, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hθ.1])]
          nlinarith [norm_nonneg z, hθ.2]
        calc ‖fderiv ℝ (fun w ↦ u w τ) (x + θ • z) z -
                fderiv ℝ (fun w ↦ u w τ) (x - θ • z) z‖
            = ‖(fderiv ℝ (fun w ↦ u w τ) (x + θ • z) -
                fderiv ℝ (fun w ↦ u w τ) (x - θ • z)) z‖ := rfl
          _ ≤ ‖fderiv ℝ (fun w ↦ u w τ) (x + θ • z) -
                fderiv ℝ (fun w ↦ u w τ) (x - θ • z)‖ * ‖z‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (C * ‖(x + θ • z) - (x - θ • z)‖ ^ (2 * α - 1)) * ‖z‖ :=
              mul_le_mul_of_nonneg_right
                (hDx _ (hline_pos θ hθ) _ (hline_neg θ hθ) τ (Set.mem_univ τ)) (norm_nonneg z)
          _ ≤ (C * (2 * ‖z‖) ^ (2 * α - 1)) * ‖z‖ := by gcongr
          _ = (2 : ℝ) ^ (2 * α - 1) * C * (‖z‖ ^ (2 * α - 1) * ‖z‖) := by
              rw [Real.mul_rpow zero_le_two (norm_nonneg z)]; ring
          _ = (2 : ℝ) ^ (2 * α - 1) * C * ‖z‖ ^ (2 * α) := by
              rcases eq_or_lt_of_le (norm_nonneg z) with hz0 | hzpos
              · rw [← hz0, Real.zero_rpow hexp.ne', Real.zero_rpow (by positivity), zero_mul,
                  mul_zero]
              · congr 1
                conv_rhs => rw [show (2 * α : ℝ) = (2 * α - 1) + 1 by ring,
                  Real.rpow_add hzpos, Real.rpow_one]
      have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun θ hθ ↦ (hh_deriv θ hθ).hasDerivWithinAt) hh_bound
        ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
      dsimp only [h] at hmvt
      rw [one_smul, zero_smul, add_zero, sub_zero, zero_sub, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_neg, abs_one, mul_one] at hmvt
      have heq : |2 * u x τ - u (x - z) τ - u (x + z) τ| =
          |u x τ + u x τ - (u (x + z) τ + u (x - z) τ)| := by
        congr 1; ring
      rwa [heq]
  · obtain ⟨hDiff_t, hDiff_x, hDiff_xx, hdt_holder, hdxx_holder⟩ := hu
    have hα_gt : 1 < α := by linarith
    rw [min_eq_right hα_gt.le]
    obtain ⟨Mt, hMt0, hMt⟩ := bounded_on_unitBall_Icc_of_isParabolicHolder
      (Nat.floor (α - 1)) (by linarith) rfl hdt_holder t₀
    let b := EuclideanSpace.basisFun (Fin n) ℝ
    have hcomp : ∀ i j : Fin n, ∃ Mij : ℝ, 0 ≤ Mij ∧
        ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
          ∀ τ ∈ Set.Icc (t₀ - 1) (t₀ + 1),
            |fderiv ℝ (fun z ↦ fderiv ℝ (fun w' ↦ u w' τ) z (b i)) x (b j)| ≤ Mij := by
      intro i j
      exact bounded_on_unitBall_Icc_of_isParabolicHolder
        (Nat.floor (α - 1)) (by linarith) rfl (hdxx_holder (b i) (b j)) t₀
    choose Mij hMij0 hMij using hcomp
    let M₂ : ℝ := ∑ i : Fin n, ∑ j : Fin n, Mij i j
    have hM₂0 : 0 ≤ M₂ := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hMij0 i j
    refine ⟨Mt, 2 * M₂, hMt0, by positivity, fun x hx z σ hxm hxp hσ0 hσ1 ↦ ⟨?_, ?_⟩⟩
    · have htm := (convex_Icc (t₀ - 1) (t₀ + 1)).norm_image_sub_le_of_norm_deriv_le
        (fun τ _ ↦ hDiff_t x hx τ (Set.mem_univ τ))
        (fun τ hτ ↦ by rw [Real.norm_eq_abs]; exact hMt x hx τ hτ)
        (x := t₀) (y := t₀ - σ) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm,
        show |t₀ - σ - t₀| = σ by rw [show t₀ - σ - t₀ = -σ by ring, abs_neg, abs_of_pos hσ0]]
        at htm
      simpa only [Real.rpow_one] using htm
    · let τ := t₀ - σ
      have hτ_mem : τ ∈ Set.Icc (t₀ - 1) (t₀ + 1) := ⟨by linarith, by linarith⟩
      have hM₂_bound : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
          ∀ v : EuclideanSpace ℝ (Fin n),
            ‖fderiv ℝ (fun w ↦ fderiv ℝ (fun w' ↦ u w' τ) w v) y‖ ≤ M₂ * ‖v‖ := by
        intro y hy v
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u' ↦ ?_
        have hv_eq : v = ∑ i : Fin n, v i • b i := (b.sum_repr v).symm
        have hu'_eq : u' = ∑ j : Fin n, u' j • b j := (b.sum_repr u').symm
        have hbilin : fderiv ℝ (fun w ↦ fderiv ℝ (fun w' ↦ u w' τ) w v) y u' =
            ∑ i : Fin n, ∑ j : Fin n, (v i * u' j) *
              fderiv ℝ (fun w ↦ fderiv ℝ (fun w' ↦ u w' τ) w (b i)) y (b j) := by
          have hlin_v : (fun w ↦ fderiv ℝ (fun w' ↦ u w' τ) w v) =
              ∑ i : Fin n, v i • (fun w ↦ fderiv ℝ (fun w' ↦ u w' τ) w (b i)) := by
            ext w
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            conv_lhs => rw [hv_eq, map_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [map_smul, smul_eq_mul]
          rw [hlin_v,
            fderiv_sum (fun i _ ↦ (hDiff_xx τ (Set.mem_univ τ) (b i) y hy).const_smul _)]
          simp only [sum_apply, fderiv_const_smul (hDiff_xx τ (Set.mem_univ τ) _ y hy),
            FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
          conv_lhs =>
            arg 2; ext i
            rw [hu'_eq, map_sum]
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_smul, smul_eq_mul]; ring
        rw [Real.norm_eq_abs, hbilin]
        calc |∑ i : Fin n, ∑ j : Fin n, (v i * u' j) *
                fderiv ℝ (fun w ↦ fderiv ℝ (fun w' ↦ u w' τ) w (b i)) y (b j)|
            ≤ ∑ i : Fin n, ∑ j : Fin n, |(v i * u' j) *
                fderiv ℝ (fun w ↦ fderiv ℝ (fun w' ↦ u w' τ) w (b i)) y (b j)| :=
              (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
          _ ≤ ∑ i : Fin n, ∑ j : Fin n, (‖v‖ * ‖u'‖) * Mij i j := by
              refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
              rw [abs_mul, abs_mul]
              have hvi : |v i| ≤ ‖v‖ := by
                simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i
              have huj : |u' j| ≤ ‖u'‖ := by
                simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u' j
              exact mul_le_mul (mul_le_mul hvi huj (abs_nonneg _) (norm_nonneg v))
                (hMij i j y hy τ hτ_mem) (abs_nonneg _) (by positivity)
          _ = M₂ * ‖v‖ * ‖u'‖ := by simp_rw [← Finset.mul_sum]; dsimp only [M₂]; ring
      have hline_pos : ∀ θ ∈ Set.Icc (0 : ℝ) 1, x + θ • z ∈ Metric.ball 0 1 := by
        intro θ hθ
        convert hconv hx hxp (by linarith [hθ.2] : 0 ≤ 1 - θ) hθ.1 (by ring) using 1; module
      have hline_neg : ∀ θ ∈ Set.Icc (0 : ℝ) 1, x - θ • z ∈ Metric.ball 0 1 := by
        intro θ hθ
        convert hconv hx hxm (by linarith [hθ.2] : 0 ≤ 1 - θ) hθ.1 (by ring) using 1; module
      let h : ℝ → ℝ := fun θ ↦ u (x + θ • z) τ + u (x - θ • z) τ
      have hh_deriv : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
          HasDerivAt h (fderiv ℝ (fun w ↦ u w τ) (x + θ • z) z -
            fderiv ℝ (fun w ↦ u w τ) (x - θ • z) z) θ := by
        intro θ hθ
        have hp : HasDerivAt (fun s : ℝ ↦ x + s • z) z θ := by
          simpa using ((hasDerivAt_id θ).smul_const z).const_add x
        have hm : HasDerivAt (fun s : ℝ ↦ x - s • z) (-z) θ := by
          simpa [sub_eq_add_neg] using (((hasDerivAt_id θ).smul_const z).neg).const_add x
        have h1 :=
          (hDiff_x τ (Set.mem_univ τ) (x + θ • z) (hline_pos θ hθ)).hasFDerivAt.comp_hasDerivAt θ hp
        have h2 :=
          (hDiff_x τ (Set.mem_univ τ) (x - θ • z) (hline_neg θ hθ)).hasFDerivAt.comp_hasDerivAt θ hm
        convert h1.add h2 using 1
        · ext s; simp [h, sub_eq_add_neg]
        · simp [map_neg, sub_eq_add_neg]
      have hh_bound : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
          ‖fderiv ℝ (fun w ↦ u w τ) (x + θ • z) z -
            fderiv ℝ (fun w ↦ u w τ) (x - θ • z) z‖ ≤ 2 * M₂ * ‖z‖ ^ 2 := by
        intro θ hθ
        have hdiff_pts : (x + θ • z) - (x - θ • z) = (2 * θ) • z := by module
        have hnorm_pts : ‖(x + θ • z) - (x - θ • z)‖ ≤ 2 * ‖z‖ := by
          rw [hdiff_pts, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hθ.1])]
          nlinarith [norm_nonneg z, hθ.2]
        have hmvt2 := hconv.norm_image_sub_le_of_norm_fderiv_le
          (hDiff_xx τ (Set.mem_univ τ) z) (fun y hy ↦ hM₂_bound y hy z)
          (hline_neg θ hθ) (hline_pos θ hθ)
        calc ‖fderiv ℝ (fun w ↦ u w τ) (x + θ • z) z - fderiv ℝ (fun w ↦ u w τ) (x - θ • z) z‖
            ≤ M₂ * ‖z‖ * ‖(x + θ • z) - (x - θ • z)‖ := hmvt2
          _ ≤ M₂ * ‖z‖ * (2 * ‖z‖) :=
              mul_le_mul_of_nonneg_left hnorm_pts (by positivity)
          _ = 2 * M₂ * ‖z‖ ^ 2 := by ring
      have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun θ hθ ↦ (hh_deriv θ hθ).hasDerivWithinAt) hh_bound
        ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
      dsimp only [h] at hmvt
      rw [one_smul, zero_smul, add_zero, sub_zero, zero_sub, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_neg, abs_one, mul_one] at hmvt
      have heq : |2 * u x τ - u (x - z) τ - u (x + z) τ| =
          |u x τ + u x τ - (u (x + z) τ + u (x - z) τ)| := by
        congr 1; ring
      rw [mul_one, heq]
      simpa only [Real.rpow_two] using hmvt

end Papers.arxiv_2306_11554

end

