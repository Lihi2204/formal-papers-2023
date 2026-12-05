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

public import Papers.arxiv_2306_11554.BallUniformContinuity

import Papers.arxiv_2306_11554.OperatorProperties
import Papers.arxiv_2306_11554.RegularityIntegrals
import Papers.arxiv_2306_11554.BallBoundaryLimit
import Papers.arxiv_2306_11554.RadialSymmetryHelpers

/-!
# Radial Symmetry and Strict Monotonicity in the Unit Ball (Theorem 1.2)

This module formalizes Section 4.1 and Theorem 1.2 of
Lingwei Ma, Yahong Guo, and Zhenqiu Zhang, *Radial symmetry and Liouville theorem for master
equations* (`arXiv:2306.11554`):

- `Papers.arxiv_2306_11554.radialSymmetry_ball`: any positive bounded parabolic-Hölder solution
  $u \in C^{2s+\varepsilon, s+\varepsilon}_{x,t}(B_1(0) \times \mathbb{R})$ of
  $(\partial_t - \Delta)^s u = f(u)$ in $B_1(0) \times \mathbb{R}$ with $u \equiv 0$ outside
  $B_1(0) \times \mathbb{R}$, where $f \in C^1([0, +\infty))$ satisfies $f(0) \ge 0$ and
  $f'(0) \le 0$, is radially symmetric and strictly decreasing about the origin in $B_1(0)$
  for every $t \in \mathbb{R}$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_11554

open MeasureTheory Metric Set Real Filter Topology

private lemma fderiv_comp_add_right_euc {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (z a : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun y ↦ g (y + a)) z = fderiv ℝ g (z + a) := by
  have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦ g (y + a)) = g ∘ fun y ↦ y + a := rfl
  rw [heq]
  exact @fderiv_comp_add_right ℝ _ (EuclideanSpace ℝ (Fin n)) _ _ ℝ _ _ g z a

private lemma isParabolicHolder_comp_add_space {n : ℕ} :
    ∀ (k : ℕ) {α : ℝ}, 0 < α → Nat.floor α = k →
      ∀ {U : Set (EuclideanSpace ℝ (Fin n))} {I : Set ℝ}
        {w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ},
        IsParabolicHolder n α U I w →
        ∀ a : EuclideanSpace ℝ (Fin n),
          IsParabolicHolder n α ((fun y ↦ y + a) ⁻¹' U) I (fun y t ↦ w (y + a) t)
  | 0, α, hα, hk, U, I, w, hw, a => by
    unfold IsParabolicHolder at hw ⊢
    split_ifs at hw ⊢ with hhalf hle1
    · obtain ⟨C, hC0, hC⟩ := hw
      refine ⟨C, hC0, fun x hx t ht y hy τ hτ ↦ ?_⟩
      simpa [add_sub_add_right_eq_sub] using hC (x + a) hx t ht (y + a) hy τ hτ
    · obtain ⟨C, hC0, hCt, hDiff, hDx, hDt⟩ := hw
      refine ⟨C, hC0, fun x hx t ht τ hτ ↦ hCt (x + a) hx t ht τ hτ, ?_, ?_, ?_⟩
      · intro t ht x hx
        exact (hDiff t ht (x + a) hx).comp x (differentiableAt_id.add (differentiableAt_const a))
      · intro x hx y hy t ht
        rw [fderiv_comp_add_right_euc (fun z ↦ w z t), fderiv_comp_add_right_euc (fun z ↦ w z t)]
        simpa [add_sub_add_right_eq_sub] using hDx (x + a) hx (y + a) hy t ht
      · intro x hx t ht τ hτ
        rw [fderiv_comp_add_right_euc (fun z ↦ w z t), fderiv_comp_add_right_euc (fun z ↦ w z τ)]
        exact hDt (x + a) hx t ht τ hτ
    · have h1 : 1 ≤ Nat.floor α := Nat.le_floor (by exact_mod_cast le_of_lt (not_le.mp hle1))
      omega
  | k + 1, α, hα, hk, U, I, w, hw, a => by
    have ih := fun {α' : ℝ} (hα' : 0 < α') (hk' : Nat.floor α' = k)
        {U' : Set (EuclideanSpace ℝ (Fin n))} {I' : Set ℝ}
        {w' : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
        (hw' : IsParabolicHolder n α' U' I' w') (a' : EuclideanSpace ℝ (Fin n)) ↦
      isParabolicHolder_comp_add_space k hα' hk' hw' a'
    have hα_ge1 : (1 : ℝ) ≤ α := by
      simpa using (Nat.le_floor_iff (n := 1) hα.le).mp (by omega)
    rcases eq_or_lt_of_le hα_ge1 with rfl | hα_gt
    · rw [IsParabolicHolder_def] at hw ⊢
      split_ifs at hw ⊢ with hhalf
      · linarith
      · obtain ⟨C, hC0, hCt, hDiff, hDx, hDt⟩ := hw
        refine ⟨C, hC0, fun x hx t ht τ hτ ↦ hCt (x + a) hx t ht τ hτ, ?_, ?_, ?_⟩
        · intro t ht x hx
          exact (hDiff t ht (x + a) hx).comp x (differentiableAt_id.add (differentiableAt_const a))
        · intro x hx y hy t ht
          rw [fderiv_comp_add_right_euc (fun z ↦ w z t),
            fderiv_comp_add_right_euc (fun z ↦ w z t)]
          simpa [add_sub_add_right_eq_sub] using hDx (x + a) hx (y + a) hy t ht
        · intro x hx t ht τ hτ
          rw [fderiv_comp_add_right_euc (fun z ↦ w z t),
            fderiv_comp_add_right_euc (fun z ↦ w z τ)]
          exact hDt (x + a) hx t ht τ hτ
    · rw [IsParabolicHolder_def] at hw ⊢
      split_ifs at hw ⊢ with hhalf hle1
      · linarith
      · linarith
      obtain ⟨hDiff_t, hDiff_x, hDiff_xx, hdt_holder, hdxx_holder⟩ := hw
      have hk_sub : Nat.floor (α - 1) = k := by rw [Nat.floor_sub_one α, hk]; omega
      refine ⟨fun x hx t ht ↦ hDiff_t (x + a) hx t ht, ?_, ?_, ?_, ?_⟩
      · intro t ht x hx
        exact (hDiff_x t ht (x + a) hx).comp x (differentiableAt_id.add (differentiableAt_const a))
      · intro t ht v x hx
        have heq : (fun z ↦ fderiv ℝ (fun y ↦ w (y + a) t) z v) =
            fun z ↦ fderiv ℝ (fun y ↦ w y t) (z + a) v := by
          ext z; rw [fderiv_comp_add_right_euc (fun y ↦ w y t)]
        rw [heq]
        exact (hDiff_xx t ht v (x + a) hx).comp x
          (differentiableAt_id.add (differentiableAt_const a))
      · exact ih (by linarith) hk_sub hdt_holder a
      · intro v₁ v₂
        have heq_fn :
            (fun x t ↦ fderiv ℝ (fun z ↦ fderiv ℝ (fun y ↦ w (y + a) t) z v₁) x v₂) =
            (fun x t ↦ fderiv ℝ (fun z ↦ fderiv ℝ (fun y ↦ w y t) z v₁) (x + a) v₂) := by
          ext x t
          have heq1 : (fun z ↦ fderiv ℝ (fun y ↦ w (y + a) t) z v₁) =
              fun z ↦ fderiv ℝ (fun y ↦ w y t) (z + a) v₁ := by
            ext z; rw [fderiv_comp_add_right_euc (fun y ↦ w y t)]
          rw [heq1, fderiv_comp_add_right_euc (fun z ↦ (fderiv ℝ (fun y ↦ w y t) z) v₁)]
        rw [heq_fn]
        exact ih (by linarith) hk_sub (hdxx_holder v₁ v₂) a

private lemma isParabolicHolderLoc_comp_add_space {n : ℕ} {α : ℝ} (hα : 0 < α)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {I : Set ℝ}
    {w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hw : IsParabolicHolderLoc n α Ω I w)
    (a : EuclideanSpace ℝ (Fin n)) :
    IsParabolicHolderLoc n α ((fun y ↦ y + a) ⁻¹' Ω) I (fun y t ↦ w (y + a) t) := by
  refine ⟨?_, ?_, ?_⟩
  · intro Kx hKx hKx_sub Kt hKt hKt_sub
    have h_img_comp : IsCompact ((fun y ↦ y + a) '' Kx) :=
      hKx.image (continuous_id.add continuous_const)
    have h_img_sub : (fun y ↦ y + a) '' Kx ⊆ Ω := Set.image_subset_iff.mpr hKx_sub
    have h_on_img := hw.1 _ h_img_comp h_img_sub Kt hKt hKt_sub
    have h_pull := isParabolicHolder_comp_add_space (Nat.floor α) hα rfl h_on_img a
    have hsub_pre : Kx ⊆ (fun y ↦ y + a) ⁻¹' ((fun y ↦ y + a) '' Kx) :=
      fun y hy ↦ ⟨y, hy, rfl⟩
    exact isParabolicHolder_mono hsub_pre (fun _ ht ↦ ht) h_pull
  · intro hα_half t ht x hx
    exact (hw.2.1 hα_half t ht (x + a) hx).comp x
      (differentiableAt_id.add (differentiableAt_const a))
  · intro hα_one x hx t ht
    exact hw.2.2 hα_one (x + a) hx t ht

private lemma zero_at_zero_of_ae_zero_open {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hg : Continuous g)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (hae : ∀ᵐ σ ∂(volume.restrict (Set.Iio (0 : ℝ))),
      ∀ᵐ z ∂(volume.restrict U), g (z, σ) = 0) :
    ∀ y ∈ U, g (y, 0) = 0 := by
  have h_all_lt : ∀ y ∈ U, ∀ τ < (0 : ℝ), g (y, τ) = 0 := by
    intro y hy τ hτ
    by_contra hne
    have h_open : IsOpen {p : EuclideanSpace ℝ (Fin n) × ℝ | p.1 ∈ U ∧ g p ≠ 0} :=
      (hU.preimage continuous_fst).inter (isOpen_ne.preimage hg)
    obtain ⟨U₁, hU₁, U₂, hU₂, hsub⟩ :=
      mem_nhds_prod_iff.mp (h_open.mem_nhds ⟨hy, hne⟩)
    obtain ⟨δ₁, hδ₁0, hδ₁⟩ := Metric.nhds_basis_ball.mem_iff.mp hU₁
    obtain ⟨δ₂, hδ₂0, hδ₂⟩ := Metric.nhds_basis_ball.mem_iff.mp hU₂
    let δ : ℝ := min δ₂ (-τ / 2)
    have hδ0 : 0 < δ := lt_min hδ₂0 (by linarith)
    have h_pos_t : 0 < volume (Metric.ball τ δ ∩ Set.Iio (0 : ℝ)) := by
      have hsub_t : Metric.ball τ δ ⊆ Metric.ball τ δ ∩ Set.Iio (0 : ℝ) := by
        intro σ hσ; refine ⟨hσ, ?_⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hσ
        have hδ_le : δ ≤ -τ / 2 := min_le_right _ _
        rw [Set.mem_Iio]
        linarith
      exact lt_of_lt_of_le (Metric.measure_ball_pos volume τ hδ0) (measure_mono hsub_t)
    have h_ev_t : ∃ σ ∈ Metric.ball τ δ ∩ Set.Iio (0 : ℝ),
        ∀ᵐ z ∂(volume.restrict U), g (z, σ) = 0 := by
      have h_compl : (volume.restrict (Set.Iio (0 : ℝ)))
          {σ | ¬ ∀ᵐ z ∂(volume.restrict U), g (z, σ) = 0} = 0 :=
        ae_iff.mp hae
      by_contra hnone
      have hnone' : ∀ σ ∈ Metric.ball τ δ ∩ Set.Iio (0 : ℝ),
          ¬ ∀ᵐ z ∂(volume.restrict U), g (z, σ) = 0 :=
        fun σ hσ h ↦ hnone ⟨σ, hσ, h⟩
      have hmeas0 : (volume.restrict (Set.Iio (0 : ℝ)))
          (Metric.ball τ δ ∩ Set.Iio (0 : ℝ)) = 0 :=
        measure_mono_null (fun σ hσ ↦ hnone' σ hσ) h_compl
      rw [Measure.restrict_apply' measurableSet_Iio, inter_assoc, inter_self] at hmeas0
      exact h_pos_t.ne' hmeas0
    obtain ⟨σ, hσ_mem, hae_z⟩ := h_ev_t
    have h_pos_z : 0 < (volume.restrict U) (Metric.ball y δ₁) := by
      rw [Measure.restrict_apply' hU.measurableSet]
      exact ((Metric.isOpen_ball (x := y) (ε := δ₁)).inter hU).measure_pos volume
        ⟨y, Metric.mem_ball_self hδ₁0, hy⟩
    have h_ev_z : ∃ z ∈ Metric.ball y δ₁ ∩ U, g (z, σ) = 0 := by
      have h_compl : (volume.restrict U) {z | g (z, σ) ≠ 0} = 0 := ae_iff.mp hae_z
      by_contra hnone; push Not at hnone
      have hmeas0 : (volume.restrict U) (Metric.ball y δ₁ ∩ U) = 0 :=
        measure_mono_null (fun z hz ↦ hnone z hz) h_compl
      rw [Measure.restrict_apply' hU.measurableSet, inter_assoc, inter_self] at hmeas0
      rw [Measure.restrict_apply' hU.measurableSet] at h_pos_z
      exact h_pos_z.ne' hmeas0
    obtain ⟨z, hz_mem, hgz0⟩ := h_ev_z
    exact (hsub (Set.mk_mem_prod (hδ₁ hz_mem.1)
      (hδ₂ (Metric.ball_subset_ball (min_le_left _ _) hσ_mem.1)))).2 hgz0
  intro y hy
  have h_lim_0 :
      Tendsto (fun k : ℕ ↦ g (y, -(1 / ((k : ℝ) + 1)))) atTop (nhds (g (y, 0))) := by
    have h_t : Tendsto (fun k : ℕ ↦ -(1 / ((k : ℝ) + 1))) atTop (nhds 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
    exact (hg.continuousAt (x := (y, 0))).tendsto.comp
      ((tendsto_const_nhds (x := y)).prodMk_nhds h_t)
  have h_zero_seq : ∀ k : ℕ, g (y, -(1 / ((k : ℝ) + 1))) = 0 := fun k ↦
    h_all_lt y hy _ (neg_lt_zero.mpr (by positivity))
  simp_rw [h_zero_seq] at h_lim_0
  exact tendsto_nhds_unique h_lim_0 tendsto_const_nhds

private lemma integrable_mul_fractionalHeatKernel_of_bdd {n : ℕ} {s : ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_meas : Measurable g)
    {B : ℝ} (hg_bdd : ∀ y, |g y| ≤ B)
    (x : EuclideanSpace ℝ (Fin n)) {τ : ℝ} (hτ : τ < 0) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      g y * fractionalHeatKernel n s x 0 y τ) := by
  have hdt : 0 < 0 - τ := sub_pos.mpr hτ
  have ha : 0 < 1 / (4 * (0 - τ)) := by positivity
  have hdom : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      (B / (0 - τ) ^ ((n : ℝ) / 2 + 1 + s)) *
        Real.exp (-(1 / (4 * (0 - τ))) * ‖x - y‖ ^ 2)) :=
    (integrable_gaussian_euclidean n ha x).const_mul _
  simp_rw [fractionalHeatKernel_def, div_eq_mul_inv]
  refine hdom.mono' ((hg_meas.mul
    ((Real.measurable_exp.comp
      (((measurable_const.sub measurable_id).norm.pow_const 2).neg.mul
        (measurable_const (a := (4 * (0 - τ))⁻¹)))).mul_const
      ((0 - τ) ^ ((n : ℝ) / 2 + 1 + s))⁻¹)).aestronglyMeasurable) ?_
  filter_upwards with y
  rw [Real.norm_eq_abs, abs_mul,
    abs_of_pos (mul_pos (Real.exp_pos _) (inv_pos.mpr (Real.rpow_pos_of_pos hdt _)))]
  calc |g y| * (Real.exp (-‖x - y‖ ^ 2 * (4 * (0 - τ))⁻¹) *
          ((0 - τ) ^ ((n : ℝ) / 2 + 1 + s))⁻¹)
      ≤ B * (Real.exp (-‖x - y‖ ^ 2 * (4 * (0 - τ))⁻¹) *
          ((0 - τ) ^ ((n : ℝ) / 2 + 1 + s))⁻¹) :=
        mul_le_mul_of_nonneg_right (hg_bdd y) (by positivity)
    _ = (B / (0 - τ) ^ ((n : ℝ) / 2 + 1 + s)) *
          Real.exp (-(1 / (4 * (0 - τ))) * ‖x - y‖ ^ 2) := by
        simp only [div_eq_mul_inv]; ring_nf

private lemma fractionalHeatOp_space_translate {n : ℕ} (s : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (a x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    fractionalHeatOp n s (fun y τ ↦ u (y + a) τ) x t =
      fractionalHeatOp n s u (x + a) t := by
  simp only [fractionalHeatOp_def]
  congr 1
  refine setIntegral_congr_fun measurableSet_Iio fun τ _ ↦ ?_
  conv_rhs =>
    rw [← (measurePreserving_add_right volume a).integral_comp
      (Homeomorph.addRight a).measurableEmbedding]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  simp only [fractionalHeatKernel_def, add_sub_add_right_eq_sub]

/-! ### Private Moving-Plane Nonnegativity Step on $B_1(0) \times \mathbb{R}$ -/

private theorem moving_plane_ball {n : ℕ} (hn : n ≠ 0) {s ε M C₀_bound C_f : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hε : 0 < ε) (hM0 : 0 ≤ M) (hC₀_pos : 0 < C₀_bound)
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu_hol : IsParabolicHolder n (s + ε) (Metric.ball 0 1) Set.univ u)
    (hu_zero_out : ∀ x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ t : ℝ, u x t = 0)
    (hu_bdd_all : ∀ (x : EuclideanSpace ℝ (Fin n)) (t : ℝ), 0 ≤ u x t ∧ u x t ≤ M)
    (hu_cont : Continuous (Function.uncurry u))
    (hu_unif : UniformContinuous (Function.uncurry u))
    {f : ℝ → ℝ}
    (hu_eq : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ t : ℝ,
      fractionalHeatOp n s u x t = f (u x t))
    (hf_diff : ContDiffOn ℝ 1 f (Set.Ici 0)) (hf0 : 0 ≤ f 0)
    (hf'0 : derivWithin f (Set.Ici 0) 0 ≤ 0)
    (hf_bdd : ∀ y ∈ Set.Icc (0 : ℝ) M, |f y| ≤ C_f)
    (hf_mvt : ∀ a b : ℝ, (0 ≤ a ∧ a ≤ M) → (0 ≤ b ∧ b ≤ M) → a < b →
      ∃ ξ ∈ Set.Ioo a b, f b - f a = derivWithin f (Set.Ici 0) ξ * (b - a))
    {c_fn : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hc_def : ∀ (ν : EuclideanSpace ℝ (Fin n)) (lam : ℝ)
      (x : EuclideanSpace ℝ (Fin n)) (t : ℝ), c_fn ν lam x t =
        if reflectedFn ν lam u x t = u x t then 0
        else (f (reflectedFn ν lam u x t) - f (u x t)) / (reflectedFn ν lam u x t - u x t))
    (hc_bdd : ∀ (ν : EuclideanSpace ℝ (Fin n)) (lam : ℝ)
      (x : EuclideanSpace ℝ (Fin n)) (t : ℝ), |c_fn ν lam x t| ≤ C₀_bound)
    (hw_pde : ∀ {ν : EuclideanSpace ℝ (Fin n)}, ‖ν‖ = 1 → ∀ {lam : ℝ}, lam < 0 →
      ∀ {x : EuclideanSpace ℝ (Fin n)}, x ∈ ballCap ν lam → ∀ (t : ℝ),
      fractionalHeatOp n s (antisymmDiff ν lam u) x t = c_fn ν lam x t * antisymmDiff ν lam u x t)
    (hw_outside_nonneg : ∀ {ν : EuclideanSpace ℝ (Fin n)} {lam : ℝ}
      {x : EuclideanSpace ℝ (Fin n)}, x ∈ leftHalfSpace ν lam \ ballCap ν lam → ∀ (t : ℝ),
      0 ≤ antisymmDiff ν lam u x t)
    {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) :
    ∀ (lam : ℝ), lam ≤ 0 → ∀ x ∈ leftHalfSpace ν lam, ∀ t : ℝ, 0 ≤ antisymmDiff ν lam u x t := by
  classical
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    rw [← Module.finrank_pos_iff (R := ℝ), finrank_euclideanSpace_fin]
    exact Nat.pos_of_ne_zero hn
  have hf_cont : ContinuousOn f (Set.Ici 0) := hf_diff.continuousOn
  have hf'_cont : ContinuousOn (derivWithin f (Set.Ici 0)) (Set.Ici 0) :=
    hf_diff.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl
  let r_hol : ℝ := 1 / 2
  have hr_hol0 : 0 < r_hol := by positivity
  obtain ⟨C₁_hol, C₂_hol, hC₁_hol0, hC₂_hol0, h_diff_ball_raw⟩ :=
    uniform_second_diff_bound_unitBall (by linarith : 0 < s + ε) hM0 hu_hol
      (fun x _ t ↦ abs_le.mpr ⟨by linarith [(hu_bdd_all x t).1], (hu_bdd_all x t).2⟩)
  have h_diff_ball : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ (t₀ : ℝ),
      ∀ (z : EuclideanSpace ℝ (Fin n)) (σ : ℝ),
        ‖z‖ < r_hol → x - z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 →
        x + z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 → 0 < σ → σ < r_hol ^ 2 →
        |u x t₀ - u x (t₀ - σ)| ≤ C₁_hol * σ ^ min (s + ε) 1 ∧
        |2 * u x (t₀ - σ) - u (x - z) (t₀ - σ) - u (x + z) (t₀ - σ)| ≤
          C₂_hol * ‖z‖ ^ (2 * min (s + ε) 1) := by
    intro x hx t₀ z σ _ hxm hxp hσ0 hσr
    have hσ1 : σ < 1 := by
      have : r_hol ^ 2 ≤ 1 := by dsimp only [r_hol]; norm_num
      linarith
    exact h_diff_ball_raw x hx t₀ z σ hxm hxp hσ0 hσ1
  obtain ⟨c_slab, hc_slab0, h_slab⟩ := fractionalHeatConst_mul_reflect_integral_ge hs0 hs1
  obtain ⟨C_eta, hC_eta0, h_cut⟩ := lemma_2_1_marchaud_cutoff_bound hs0 hs1
    (contDiff_timeCutoff.of_le (WithTop.coe_le_coe.mpr le_top)) hasCompactSupport_timeCutoff
  let S_valid : Set ℝ :=
    {lam | lam < 0 ∧ ∀ μ ≤ lam, ∀ x ∈ leftHalfSpace ν μ, ∀ t : ℝ, 0 ≤ antisymmDiff ν μ u x t}
  -- Step 1: Narrow region principle gives a starting point lam_start ∈ (-1, 0)
  obtain ⟨l₀, hl₀0, h_nrp⟩ := narrowRegionPrinciple (n := n) hs0 hs1 hε hν 0 C₀_bound
  let lam_start : ℝ := -1 + min (l₀ / 2) (1 / 2 : ℝ)
  have hlam_start_gt : -1 < lam_start := by
    dsimp only [lam_start]; linarith [lt_min (half_pos hl₀0) (by positivity : (0 : ℝ) < 1 / 2)]
  have hlam_start_lt : lam_start < 0 := by
    dsimp only [lam_start]; linarith [min_le_right (l₀ / 2) (1 / 2 : ℝ)]
  have h_start_valid : lam_start ∈ S_valid := by
    refine ⟨hlam_start_lt, fun μ hμ x hx t ↦ ?_⟩
    by_cases hx_cap : x ∈ ballCap ν μ
    · have hμ_lt : μ < 0 := lt_of_le_of_lt hμ hlam_start_lt
      have hμ_gt : -1 < μ := by
        have hx_b : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx_cap.1
        have hcs : |inner ℝ x ν| ≤ ‖x‖ := by simpa [hν] using abs_real_inner_le_norm x ν
        linarith [(abs_le.mp hcs).1, hx_cap.2]
      let l_μ : ℝ := μ + 1
      have hl_μ0 : 0 < l_μ := by dsimp only [l_μ]; linarith
      have hl_μ_lt : l_μ < l₀ := by
        dsimp only [l_μ, lam_start]; linarith [min_le_left (l₀ / 2) (1 / 2 : ℝ)]
      have hcap_open : IsOpen (ballCap ν μ) := isOpen_ballCap ν μ
      have hcap_bdd : Bornology.IsBounded (ballCap ν μ) :=
        Metric.isBounded_ball.subset (fun _ hy ↦ hy.1)
      have hcap_slab : ∀ y ∈ ballCap ν μ, y ∈ leftHalfSpace ν μ ∧ μ - l_μ < inner ℝ y ν := by
        intro y hy; refine ⟨hy.2, ?_⟩
        have hy_b : ‖y‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hy.1
        have hcs : |inner ℝ y ν| ≤ ‖y‖ := by simpa [hν] using abs_real_inner_le_norm y ν
        dsimp only [l_μ]; linarith [(abs_le.mp hcs).1]
      have hw_loc := isParabolicHolderLoc_antisymmDiff (α := s + ε) hν hμ_lt hu_hol
      let s_sh : EuclideanSpace ℝ (Fin n) := μ • ν
      have hs_sh_inner : inner ℝ s_sh ν = μ := by
        dsimp only [s_sh]
        rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hν, one_pow, mul_one]
      let Ω₀ : Set (EuclideanSpace ℝ (Fin n)) := (fun y ↦ y + s_sh) ⁻¹' ballCap ν μ
      let w₀ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y τ ↦ antisymmDiff ν μ u (y + s_sh) τ
      let c₀ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y τ ↦ c_fn ν μ (y + s_sh) τ
      have hΩ₀_open : IsOpen Ω₀ := hcap_open.preimage (continuous_id.add continuous_const)
      have hΩ₀_bdd : Bornology.IsBounded Ω₀ := by
        refine Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin n)))
          (r := 1 + ‖s_sh‖) |>.subset fun y hy ↦ ?_
        rw [Metric.mem_closedBall, dist_zero_right]
        have hy1 : ‖y + s_sh‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hy.1
        have htri : ‖y‖ ≤ ‖y + s_sh‖ + ‖s_sh‖ := by
          simpa [add_sub_cancel_right] using norm_sub_le (y + s_sh) s_sh
        linarith
      have hΩ₀_slab : ∀ y ∈ Ω₀, y ∈ leftHalfSpace ν 0 ∧ 0 - l_μ < inner ℝ y ν := by
        intro y hy
        obtain ⟨h1, h2⟩ := hcap_slab (y + s_sh) hy
        rw [leftHalfSpace_def, Set.mem_ofPred_eq, inner_add_left, hs_sh_inner] at h1
        rw [inner_add_left, hs_sh_inner] at h2
        exact ⟨by change inner ℝ y ν < 0; linarith, by linarith⟩
      have hw₀_cont : Continuous (Function.uncurry w₀) := by
        have hrefl_cont : Continuous (reflectAcross ν μ) :=
          (isometry_reflectAcross hν μ).continuous
        have heq : Function.uncurry w₀ = fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
            Function.uncurry u (reflectAcross ν μ (p.1 + s_sh), p.2) -
              Function.uncurry u (p.1 + s_sh, p.2) := rfl
        rw [heq]
        have hadd : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦ y + s_sh) :=
          continuous_id.add continuous_const
        exact (hu_cont.comp ((hrefl_cont.comp (hadd.comp continuous_fst)).prodMk
          continuous_snd)).sub (hu_cont.comp ((hadd.comp continuous_fst).prodMk continuous_snd))
      have hw₀_slow : IsSlowlyIncreasing n s w₀ :=
        isSlowlyIncreasing_of_bounded (n := n) hs0 hw₀_cont.measurable.aestronglyMeasurable
          ⟨2 * M, by positivity, fun y τ ↦ by
            have h1 := hu_bdd_all (reflectAcross ν μ (y + s_sh)) τ
            have h2 := hu_bdd_all (y + s_sh) τ
            change |antisymmDiff ν μ u (y + s_sh) τ| ≤ 2 * M
            rw [antisymmDiff_def, reflectedFn_def, abs_le]; exact ⟨by linarith, by linarith⟩⟩
      have h0_le : 0 ≤ w₀ (x - s_sh) t := by
        refine h_nrp hl_μ0 hl_μ_lt hΩ₀_open hΩ₀_bdd hΩ₀_slab
          (isParabolicHolderLoc_comp_add_space (by positivity) hw_loc s_sh)
          hw₀_slow hw₀_cont.measurable.aestronglyMeasurable
          hw₀_cont.continuousOn.lowerSemicontinuousOn
          ⟨-2 * M, fun y _ τ ↦ by
            have h1 := hu_bdd_all (reflectAcross ν μ (y + s_sh)) τ
            have h2 := hu_bdd_all (y + s_sh) τ
            change -2 * M ≤ antisymmDiff ν μ u (y + s_sh) τ
            rw [antisymmDiff_def, reflectedFn_def]; linarith⟩
          (fun y _ τ ↦ (abs_le.mp (hc_bdd ν μ (y + s_sh) τ)).2)
          (fun y hy τ ↦ ?_) (fun y hy τ ↦ ?_) (fun y τ ↦ ?_) (x - s_sh) ?_ t
        · change fractionalHeatOp n s (fun y τ ↦ antisymmDiff ν μ u (y + s_sh) τ) y τ =
            c_fn ν μ (y + s_sh) τ * antisymmDiff ν μ u (y + s_sh) τ
          rw [fractionalHeatOp_space_translate s (antisymmDiff ν μ u) s_sh y τ]
          exact hw_pde hν hμ_lt hy τ
        · refine hw_outside_nonneg ⟨?_, hy.2⟩ τ
          change inner ℝ (y + s_sh) ν < μ
          rw [inner_add_left, hs_sh_inner]
          have hy0 : inner ℝ y ν < 0 := hy.1; linarith
        · have hrefl_shift : reflectAcross ν 0 y + s_sh = reflectAcross ν μ (y + s_sh) := by
            simp only [reflectAcross_def, s_sh, sub_zero, inner_add_left, inner_smul_left,
              RCLike.conj_to_real, real_inner_self_eq_norm_sq, hν, one_pow, mul_one]; module
          rw [hrefl_shift, antisymmDiff_reflectAcross hν μ u (y + s_sh) τ]
        · change inner ℝ (x - s_sh) ν < 0
          rw [inner_sub_left, hs_sh_inner]; have hx0 : inner ℝ x ν < μ := hx; linarith
      simpa [w₀, sub_add_cancel] using h0_le
    · exact hw_outside_nonneg ⟨hx, hx_cap⟩ t
  -- Step 2: Supremum lam₀ = sSup S_valid must be 0
  have hS_ne : S_valid.Nonempty := ⟨lam_start, h_start_valid⟩
  have hS_bdd : BddAbove S_valid := ⟨0, fun _ h ↦ h.1.le⟩
  set lam₀ : ℝ := sSup S_valid
  have hlam₀_gt_neg1 : -1 < lam₀ := lt_of_lt_of_le hlam_start_gt (le_csSup hS_bdd h_start_valid)
  have hlam₀_le_zero : lam₀ ≤ 0 := csSup_le hS_ne fun _ h ↦ h.1.le
  have hw_lam₀_nonneg : ∀ x ∈ leftHalfSpace ν lam₀, ∀ t : ℝ, 0 ≤ antisymmDiff ν lam₀ u x t := by
    intro x hx t
    have hx_lt : inner ℝ x ν < lam₀ := hx
    let μ_seq : ℕ → ℝ := fun k ↦ lam₀ - (lam₀ - inner ℝ x ν) / ((k : ℝ) + 2)
    have hμ_ge : ∀ k : ℕ, 0 ≤ antisymmDiff ν (μ_seq k) u x t := by
      intro k
      have hμk_lt : μ_seq k < lam₀ := by
        dsimp only [μ_seq]
        linarith [div_pos (sub_pos.mpr hx_lt) (by positivity : (0 : ℝ) < (k : ℝ) + 2)]
      have hx_in : inner ℝ x ν < μ_seq k := by
        dsimp only [μ_seq]
        have h1 : (lam₀ - inner ℝ x ν) / ((k : ℝ) + 2) < lam₀ - inner ℝ x ν := by
          rw [div_lt_iff₀ (by positivity)]
          nlinarith [sub_pos.mpr hx_lt, Nat.cast_nonneg (α := ℝ) k]
        linarith
      obtain ⟨lam', hlam'_mem, hμ_le⟩ := exists_lt_of_lt_csSup hS_ne hμk_lt
      exact hlam'_mem.2 (μ_seq k) hμ_le.le x hx_in t
    have hμ_lim : Tendsto μ_seq atTop (nhds lam₀) := by
      have h1 : Tendsto (fun k : ℕ ↦ (lam₀ - inner ℝ x ν) / ((k : ℝ) + 2)) atTop (nhds 0) := by
        have h_inv : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (nhds 0) := by
          refine (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
            fun k ↦ ?_
          simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
        simpa [div_eq_mul_inv, one_div] using
          (tendsto_const_nhds (x := lam₀ - inner ℝ x ν)).mul h_inv
      simpa [μ_seq] using (tendsto_const_nhds (x := lam₀)).sub h1
    have hrefl_lim : Tendsto (fun k ↦ reflectAcross ν (μ_seq k) x) atTop
        (nhds (reflectAcross ν lam₀ x)) := by
      simp only [reflectAcross_def]
      exact tendsto_const_nhds.sub
        ((tendsto_const_nhds.mul (tendsto_const_nhds.sub hμ_lim)).smul tendsto_const_nhds)
    have hw_lim : Tendsto (fun k ↦ antisymmDiff ν (μ_seq k) u x t) atTop
        (nhds (antisymmDiff ν lam₀ u x t)) := by
      simp only [antisymmDiff_def, reflectedFn_def]
      exact ((hu_cont.continuousAt (x := (reflectAcross ν lam₀ x, t))).tendsto.comp
        (hrefl_lim.prodMk_nhds tendsto_const_nhds)).sub tendsto_const_nhds
    exact ge_of_tendsto' hw_lim hμ_ge
  have hlam₀_eq_zero : lam₀ = 0 := by
    by_contra hne0
    have hlam₀_lt0 : lam₀ < 0 := lt_of_le_of_ne hlam₀_le_zero hne0
    have h_exists_lam_k : ∀ k : ℕ, ∃ lam_k : ℝ,
        lam₀ < lam_k ∧ lam_k < 0 ∧ lam_k ≤ lam₀ + (-lam₀) / ((k : ℝ) + 2) ∧
        ∃ x_neg ∈ ballCap ν lam_k, ∃ t_neg : ℝ, antisymmDiff ν lam_k u x_neg t_neg < 0 := by
      intro k
      let hi : ℝ := lam₀ + (-lam₀) / ((k : ℝ) + 2)
      have hhi_gt : lam₀ < hi := by
        dsimp only [hi]
        linarith [div_pos (neg_pos.mpr hlam₀_lt0) (by positivity : (0 : ℝ) < (k : ℝ) + 2)]
      have hhi_lt : hi < 0 := by
        dsimp only [hi]
        have h1 : (-lam₀) / ((k : ℝ) + 2) < -lam₀ := by
          rw [div_lt_iff₀ (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
        linarith
      have hnot_S : hi ∉ S_valid := fun hmem ↦ not_lt_of_ge (le_csSup hS_bdd hmem) hhi_gt
      simp only [S_valid, Set.mem_ofPred_eq, hhi_lt, true_and, not_forall, not_le] at hnot_S
      obtain ⟨μ_k, hμ_le, x_neg, hx_H, t_neg, hw_neg⟩ := hnot_S
      have hx_cap : x_neg ∈ ballCap ν μ_k := by
        refine ⟨?_, hx_H⟩
        by_contra hx_not; linarith [hw_outside_nonneg ⟨hx_H, fun hyb ↦ hx_not hyb.1⟩ t_neg]
      have hμ_gt : lam₀ < μ_k := by
        by_contra hle; push Not at hle
        have hle_lt : μ_k < lam₀ := lt_of_le_of_ne hle fun heq ↦ by
          rw [heq] at hx_H hw_neg; linarith [hw_lam₀_nonneg x_neg hx_H t_neg]
        obtain ⟨lam', hlam'_mem, hμ_le'⟩ := exists_lt_of_lt_csSup hS_ne hle_lt
        linarith [hlam'_mem.2 μ_k hμ_le'.le x_neg hx_H t_neg]
      exact ⟨μ_k, hμ_gt, lt_of_le_of_lt hμ_le hhi_lt, hμ_le, x_neg, hx_cap, t_neg, hw_neg⟩
    choose lam_seq hlam_gt hlam_lt hlam_ub x_init hx_init_cap t_init hw_init_neg
      using h_exists_lam_k
    have hlam_tendsto : Tendsto lam_seq atTop (nhds lam₀) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        ?_ (fun k ↦ (hlam_gt k).le) (fun k ↦ hlam_ub k)
      have h_sub_lim : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (nhds 0) := by
        refine (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
          fun k ↦ ?_
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
        ring
      have h1 : Tendsto (fun k : ℕ ↦ (-lam₀) / ((k : ℝ) + 2)) atTop (nhds ((-lam₀) * 0)) := by
        simpa [div_eq_mul_inv, one_div] using (tendsto_const_nhds (x := -lam₀)).mul h_sub_lim
      simpa using (tendsto_const_nhds (x := lam₀)).add h1
    let m_seq : ℕ → ℝ := fun k ↦
      -sInf {r : ℝ | ∃ x ∈ ballCap ν (lam_seq k), ∃ t : ℝ, antisymmDiff ν (lam_seq k) u x t = r}
    have hm_props : ∀ k : ℕ, 0 < m_seq k ∧
        (∀ x ∈ ballCap ν (lam_seq k), ∀ t : ℝ, -m_seq k ≤ antisymmDiff ν (lam_seq k) u x t) ∧
        ∃ x_k ∈ ballCap ν (lam_seq k), ∃ t_k : ℝ,
          let ε_k : ℝ := min (1 / ((k : ℝ) + 4)) (1 / 4 : ℝ)
          antisymmDiff ν (lam_seq k) u x_k t_k ≤ -m_seq k + ε_k * m_seq k := by
      intro k
      let Sk : Set ℝ :=
        {r : ℝ | ∃ x ∈ ballCap ν (lam_seq k), ∃ t : ℝ, antisymmDiff ν (lam_seq k) u x t = r}
      have hSk_ne : Sk.Nonempty :=
        ⟨antisymmDiff ν (lam_seq k) u (x_init k) (t_init k),
          x_init k, hx_init_cap k, t_init k, rfl⟩
      have hSk_bdd : BddBelow Sk := ⟨-2 * M, by
        rintro r ⟨x, _, t, rfl⟩
        have h1 := hu_bdd_all (reflectAcross ν (lam_seq k) x) t
        have h2 := hu_bdd_all x t
        rw [antisymmDiff_def, reflectedFn_def]
        linarith⟩
      have hinf_lt0 : sInf Sk < 0 :=
        (csInf_le hSk_bdd ⟨x_init k, hx_init_cap k, t_init k, rfl⟩).trans_lt (hw_init_neg k)
      have hmk0 : 0 < m_seq k := by dsimp only [m_seq, Sk]; linarith
      let ε_k : ℝ := min (1 / ((k : ℝ) + 4)) (1 / 4 : ℝ)
      have hεk0 : 0 < ε_k := lt_min (by positivity) (by positivity)
      have hlt : sInf Sk < sInf Sk + ε_k * m_seq k := by
        have : 0 < ε_k * m_seq k := mul_pos hεk0 hmk0
        linarith
      obtain ⟨r, ⟨x_k, hx_k, t_k, rfl⟩, hr⟩ := exists_lt_of_csInf_lt hSk_ne hlt
      refine ⟨hmk0, fun x hx t ↦ ?_, x_k, hx_k, t_k, ?_⟩
      · have h1 := csInf_le hSk_bdd ⟨x, hx, t, rfl⟩
        dsimp only [m_seq, Sk]; linarith
      · dsimp only [m_seq, Sk] at hr ⊢; linarith
    have hm_tendsto : Tendsto m_seq atTop (nhds 0) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨η, hη0, hη⟩ := Metric.uniformContinuous_iff.mp hu_unif (δ / 2) (half_pos hδ)
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlam_tendsto (η / 4) (by positivity)
      refine ⟨N, fun k hk ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_pos (hm_props k).1]
      have hlam_diff : lam_seq k - lam₀ < η / 4 := by
        have h1 := hN k hk
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (hlam_gt k))] at h1
        exact h1
      have h_lb : ∀ x ∈ ballCap ν (lam_seq k), ∀ t : ℝ,
          -(δ / 2) ≤ antisymmDiff ν (lam_seq k) u x t := by
        intro x hx t
        by_cases hx_lam₀ : inner ℝ x ν < lam₀
        · have h_refl_dist : dist (reflectAcross ν (lam_seq k) x, t)
              (reflectAcross ν lam₀ x, t) < η := by
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]
            have hsub : reflectAcross ν (lam_seq k) x - reflectAcross ν lam₀ x =
                (2 * (lam_seq k - lam₀)) • ν := by
              simp only [reflectAcross_def]; module
            rw [hsub, norm_smul, hν, mul_one, Real.norm_eq_abs,
              abs_of_pos (by linarith [hlam_gt k])]
            linarith
          have hu_diff := hη h_refl_dist
          rw [Real.dist_eq, abs_lt] at hu_diff
          dsimp only [Function.uncurry] at hu_diff
          have hw₀ := hw_lam₀_nonneg x hx_lam₀ t
          simp only [antisymmDiff_def, reflectedFn_def] at hw₀ ⊢
          linarith
        · push Not at hx_lam₀
          have hx_lt_lamk : inner ℝ x ν < lam_seq k := hx.2
          have h_refl_dist : dist (reflectAcross ν (lam_seq k) x, t) (x, t) < η := by
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]
            have hsub : reflectAcross ν (lam_seq k) x - x =
                (2 * (lam_seq k - inner ℝ x ν)) • ν := by
              simp only [reflectAcross_def]
              module
            rw [hsub, norm_smul, hν, mul_one, Real.norm_eq_abs,
              abs_of_pos (by linarith)]
            linarith
          have hu_diff := hη h_refl_dist
          rw [Real.dist_eq, abs_lt] at hu_diff
          dsimp only [Function.uncurry] at hu_diff
          simp only [antisymmDiff_def, reflectedFn_def]
          linarith
      let Sk : Set ℝ :=
        {r : ℝ | ∃ x ∈ ballCap ν (lam_seq k), ∃ t : ℝ, antisymmDiff ν (lam_seq k) u x t = r}
      have hSk_ne : Sk.Nonempty :=
        ⟨antisymmDiff ν (lam_seq k) u (x_init k) (t_init k),
          x_init k, hx_init_cap k, t_init k, rfl⟩
      have h_sInf_ge : -(δ / 2) ≤ sInf Sk := le_csInf hSk_ne fun r ⟨x, hx, t, hr⟩ ↦ by
        rw [← hr]; exact h_lb x hx t
      have hmk_le : m_seq k ≤ δ / 2 := by dsimp only [m_seq, Sk]; linarith
      linarith
    let ε_seq : ℕ → ℝ := fun k ↦ min (1 / ((k : ℝ) + 4)) (1 / 4 : ℝ)
    have hε_pos : ∀ k : ℕ, 0 < ε_seq k := fun k ↦ lt_min (by positivity) (by positivity)
    have hε_lt_quarter : ∀ k : ℕ, ε_seq k ≤ 1 / 4 := fun k ↦ min_le_right _ _
    have hε_tendsto : Tendsto ε_seq atTop (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        ?_ (fun k ↦ (hε_pos k).le) (fun k ↦ min_le_left _ _)
      have h_shift :
          Tendsto (fun k : ℕ ↦ (1 : ℝ) * (1 / ((k : ℝ) + 3 + 1))) atTop (nhds 0) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).mul
          ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 3))
      refine h_shift.congr fun k ↦ ?_
      ring
    have hw_cont_k : ∀ k : ℕ, Continuous (Function.uncurry (antisymmDiff ν (lam_seq k) u)) := by
      intro k
      have heq : Function.uncurry (antisymmDiff ν (lam_seq k) u) =
          fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
            Function.uncurry u (reflectAcross ν (lam_seq k) p.1, p.2) - Function.uncurry u p :=
        rfl
      rw [heq]
      exact (hu_cont.comp
        (((isometry_reflectAcross hν (lam_seq k)).continuous.comp continuous_fst).prodMk
          continuous_snd)).sub hu_cont
    have h_min_pt : ∀ k : ℕ, ∃ t_k : ℝ, ∃ x_bar ∈ ballCap ν (lam_seq k), ∃ t_bar : ℝ,
        -m_seq k - ε_seq k * m_seq k ≤
          antisymmDiff ν (lam_seq k) u x_bar t_bar -
            ε_seq k * m_seq k * timeCutoff (t_bar - t_k) ∧
        antisymmDiff ν (lam_seq k) u x_bar t_bar -
            ε_seq k * m_seq k * timeCutoff (t_bar - t_k) ≤ -m_seq k ∧
        ∀ x ∈ ballCap ν (lam_seq k), ∀ t : ℝ,
          antisymmDiff ν (lam_seq k) u x_bar t_bar -
              ε_seq k * m_seq k * timeCutoff (t_bar - t_k) ≤
            antisymmDiff ν (lam_seq k) u x t -
              ε_seq k * m_seq k * timeCutoff (t - t_k) := by
      intro k
      obtain ⟨hmk0, hmk_inf, x_k, hx_k, t_k, hw_xk⟩ := hm_props k
      have hw_cl : ∀ x ∈ closure (ballCap ν (lam_seq k)) \ ballCap ν (lam_seq k), ∀ t : ℝ,
          0 ≤ antisymmDiff ν (lam_seq k) u x t := by
        intro x hx t
        have hcl_sub : closure (ballCap ν (lam_seq k)) ⊆ {z | inner ℝ z ν ≤ lam_seq k} :=
          (isClosed_le (continuous_id.inner continuous_const)
            continuous_const).closure_subset_iff.mpr fun _ hz ↦ hz.2.le
        have hx_le : inner ℝ x ν ≤ lam_seq k := hcl_sub hx.1
        rcases lt_or_eq_of_le hx_le with hlt | heq
        · exact hw_outside_nonneg ⟨hlt, hx.2⟩ t
        · have hrefl_eq : reflectAcross ν (lam_seq k) x = x := by
            simp [reflectAcross_def, heq]
          simp [antisymmDiff_def, reflectedFn_def, hrefl_eq]
      obtain ⟨x_bar, hx_bar, t_bar, _, h1, h2, h3⟩ :=
        exists_min_on_ballCap_slab hmk0 (hε_pos k) (by linarith [hε_lt_quarter k]) hx_k
          (hw_cont_k k) hmk_inf hw_cl hw_xk
      dsimp only at h1 h2 h3
      exact ⟨t_k, x_bar, hx_bar, t_bar, h1, h2, h3⟩
    choose t_k x_bar hx_bar_cap t_bar hW_ge hW_le hW_min using h_min_pt
    have h_step2_ineq : ∀ k : ℕ,
        c_slab * (1 - ε_seq k) ≤
          (max (c_fn ν (lam_seq k) (x_bar k) (t_bar k)) 0 + C_eta * ε_seq k) *
            (lam_seq k - inner ℝ (x_bar k) ν) ^ (2 * s) ∧
        (c_slab / 2 ^ (2 * s)) * (1 - ε_seq k) ≤
          max (c_fn ν (lam_seq k) (x_bar k) (t_bar k)) 0 + C_eta * ε_seq k := by
      intro k
      have hw_slow_k : IsSlowlyIncreasing n s (antisymmDiff ν (lam_seq k) u) :=
        isSlowlyIncreasing_of_bounded (n := n) hs0 (hw_cont_k k).measurable.aestronglyMeasurable
          ⟨2 * M, by positivity, fun y τ ↦ by
            have h1 := hu_bdd_all (reflectAcross ν (lam_seq k) y) τ
            have h2 := hu_bdd_all y τ
            rw [antisymmDiff_def, reflectedFn_def, abs_le]
            exact ⟨by linarith, by linarith⟩⟩
      have h_cut_l : ∀ (t₀ l : ℝ), 0 < l → ∀ (t : ℝ),
          |marchaudLeftDeriv s (fun τ ↦ timeCutoff ((τ - t₀) / l)) t| ≤ C_eta / l ^ s := by
        intro t₀ l hl t
        have h1 := h_cut t₀ (Real.sqrt l) (Real.sqrt_pos.mpr hl) t
        rw [Real.sq_sqrt hl.le] at h1
        have hpow : (Real.sqrt l) ^ (2 * s) = l ^ s := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hl.le]
          congr 1; ring
        rwa [hpow] at h1
      exact step2_C_val_lower_bound hs0 hs1 hε hc_slab0 hC_eta0 h_slab h_cut_l hν
        ((hlam_lt k).le.trans zero_le_one) (hm_props k).1 (hε_pos k) (by linarith [hε_lt_quarter k])
        (isParabolicHolderLoc_antisymmDiff (α := s + ε) hν (hlam_lt k) hu_hol)
        hw_slow_k (hw_cont_k k).measurable.aestronglyMeasurable
        (fun y τ ↦ antisymmDiff_reflectAcross hν (lam_seq k) u y τ)
        (fun x hx t ↦ hw_outside_nonneg hx t)
        (hm_props k).2.1
        (hx_bar_cap k) (t_bar k) (hW_le k) (hW_min k)
        (hw_pde hν (hlam_lt k) (hx_bar_cap k) (t_bar k))
    let C₀_min : ℝ := (c_slab / 2 ^ (2 * s)) / 4
    have hC₀_min_pos : 0 < C₀_min := by
      have : 0 < (2 : ℝ) ^ (2 * s) := Real.rpow_pos_of_pos zero_lt_two _
      dsimp only [C₀_min]; positivity
    have h_lim_coeff : Tendsto
        (fun k : ℕ ↦ (c_slab / 2 ^ (2 * s)) * (1 - ε_seq k) - C_eta * ε_seq k)
        atTop (nhds ((c_slab / 2 ^ (2 * s)) * (1 - 0) - C_eta * 0)) :=
      (tendsto_const_nhds.mul (tendsto_const_nhds.sub hε_tendsto)).sub
        (tendsto_const_nhds.mul hε_tendsto)
    rw [mul_sub, mul_one, mul_zero, sub_zero, mul_zero, sub_zero] at h_lim_coeff
    have hC₀_lt : C₀_min < c_slab / 2 ^ (2 * s) := by
      have hpos : 0 < c_slab / 2 ^ (2 * s) :=
        div_pos hc_slab0 (Real.rpow_pos_of_pos zero_lt_two _)
      dsimp only [C₀_min]; linarith
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
      (h_lim_coeff.eventually (Ioi_mem_nhds hC₀_lt))
    have hc_pos_large : ∀ k ≥ N₀, C₀_min ≤ c_fn ν (lam_seq k) (x_bar k) (t_bar k) := by
      intro k hk
      have h1 := (h_step2_ineq k).2
      have h2 := hN₀ k hk
      have hmax_ge : C₀_min ≤ max (c_fn ν (lam_seq k) (x_bar k) (t_bar k)) 0 := by linarith
      by_contra hlt
      push Not at hlt
      have hmax_lt : max (c_fn ν (lam_seq k) (x_bar k) (t_bar k)) 0 < C₀_min :=
        max_lt hlt hC₀_min_pos
      linarith
    have hf'0_cont : ContinuousWithinAt (derivWithin f (Set.Ici 0)) (Set.Ici 0) 0 :=
      hf'_cont 0 (by simp)
    obtain ⟨c₁, hc₁0, hc₁⟩ :=
      Metric.continuousWithinAt_iff.mp hf'0_cont (C₀_min / 2) (half_pos hC₀_min_pos)
    have hu_bar_pos : ∀ k ≥ N₀, c₁ ≤ u (x_bar k) (t_bar k) := by
      intro k hk
      have hc_ge := hc_pos_large k hk
      have hw_bar_neg : antisymmDiff ν (lam_seq k) u (x_bar k) (t_bar k) < 0 := by
        have h1 := hW_le k
        have hη1 : timeCutoff (t_bar k - t_k k) ≤ 1 := timeCutoff_le_one _
        have hmk0 := (hm_props k).1
        have hεk := hε_lt_quarter k
        have hprod_le :
            ε_seq k * m_seq k * timeCutoff (t_bar k - t_k k) ≤ (1 / 4) * m_seq k := by
          have h1' : ε_seq k * m_seq k ≤ (1 / 4) * m_seq k := by nlinarith
          have h2' : 0 ≤ ε_seq k * m_seq k := mul_nonneg (hε_pos k).le hmk0.le
          nlinarith
        linarith
      have hu_refl_lt :
          reflectedFn ν (lam_seq k) u (x_bar k) (t_bar k) < u (x_bar k) (t_bar k) := by
        rw [antisymmDiff_def] at hw_bar_neg; linarith
      obtain ⟨ξ, hξ, hξ_eq⟩ := hf_mvt _ _
        (hu_bdd_all (reflectAcross ν (lam_seq k) (x_bar k)) (t_bar k))
        (hu_bdd_all (x_bar k) (t_bar k)) hu_refl_lt
      have hc_eq_ξ : c_fn ν (lam_seq k) (x_bar k) (t_bar k) = derivWithin f (Set.Ici 0) ξ := by
        rw [hc_def, ite_eq_right_iff.mpr fun h ↦ absurd h hu_refl_lt.ne]
        have hnum : f (reflectedFn ν (lam_seq k) u (x_bar k) (t_bar k)) -
              f (u (x_bar k) (t_bar k)) =
            derivWithin f (Set.Ici 0) ξ *
              (reflectedFn ν (lam_seq k) u (x_bar k) (t_bar k) - u (x_bar k) (t_bar k)) := by
          dsimp only [reflectedFn_def] at hξ_eq ⊢; linarith
        rw [hnum, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hu_refl_lt.ne)]
      have hξ_nonneg : 0 ≤ ξ :=
        (hu_bdd_all (reflectAcross ν (lam_seq k) (x_bar k)) (t_bar k)).1.trans hξ.1.le
      by_contra hlt_c₁
      push Not at hlt_c₁
      have hξ_lt_c₁ : ξ < c₁ := hξ.2.trans hlt_c₁
      have hdist_ξ : dist ξ 0 < c₁ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hξ_nonneg]; exact hξ_lt_c₁
      have hf'_near := hc₁ hξ_nonneg hdist_ξ
      rw [Real.dist_eq, abs_lt] at hf'_near
      rw [hc_eq_ξ] at hc_ge
      linarith
    -- Arzelà–Ascoli subsequence extraction for translated u_k(x, τ) = u(x, τ + t_bar k)
    let v_u_seq : ℕ → EuclideanSpace ℝ (Fin n) × ℝ → ℝ :=
      fun k p ↦ u p.1 (p.2 + t_bar k)
    have hv_u_cont : ∀ k : ℕ, Continuous (v_u_seq k) := fun k ↦
      hu_cont.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))
    have hv_u_bdd : ∀ k p, |v_u_seq k p| ≤ M := fun k p ↦
      abs_le.mpr ⟨by linarith [(hu_bdd_all p.1 (p.2 + t_bar k)).1],
        (hu_bdd_all p.1 (p.2 + t_bar k)).2⟩
    have hv_u_ue : UniformEquicontinuous v_u_seq := by
      rw [Metric.uniformEquicontinuous_iff]
      intro δ hδ
      obtain ⟨η, hη0, hη⟩ := Metric.uniformContinuous_iff.mp hu_unif δ hδ
      refine ⟨η, hη0, fun p q hpq k ↦
        hη (a := (p.1, p.2 + t_bar k)) (b := (q.1, q.2 + t_bar k)) ?_⟩
      rw [Prod.dist_eq, max_lt_iff] at hpq ⊢
      refine ⟨hpq.1, ?_⟩
      simpa [Real.dist_eq] using hpq.2
    obtain ⟨φ₁, v_u_lim, hφ₁_mono, hv_u_lim_cont, hv_u_lim_bdd, hv_u_lim_unif⟩ :=
      exists_subseq_tendstoUniformlyOn_compact v_u_seq hv_u_cont hv_u_bdd hv_u_ue
    obtain ⟨x₀, hx₀_cl, ψ, hψ_mono, hx_bar_lim⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).tendsto_subseq
        (fun k ↦ Metric.ball_subset_closedBall (hx_bar_cap (φ₁ k)).1)
    let φ : ℕ → ℕ := φ₁ ∘ ψ
    have hφ_mono : StrictMono φ := hφ₁_mono.comp hψ_mono
    let u_lim : EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
      fun x τ ↦ if x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 then v_u_lim (x, τ) else 0
    have hu_lim_zero_out : ∀ x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ τ : ℝ,
        u_lim x τ = 0 := fun x hx _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hx
    have hu_lim_eq_v : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ τ : ℝ,
        u_lim x τ = v_u_lim (x, τ) := fun x hx _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd hx h
    have hv_u_lim_zero_out : ∀ x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ τ : ℝ,
        v_u_lim (x, τ) = 0 := by
      intro x hx τ
      have h_pt : Tendsto (fun k ↦ v_u_seq (φ k) (x, τ)) atTop (nhds (v_u_lim (x, τ))) :=
        ((hv_u_lim_unif {(x, τ)} isCompact_singleton).tendsto_at
          (mem_singleton _)).comp hψ_mono.tendsto_atTop
      have h_zero : ∀ k, v_u_seq (φ k) (x, τ) = 0 := fun k ↦ hu_zero_out x hx _
      simp_rw [h_zero] at h_pt
      exact tendsto_nhds_unique h_pt tendsto_const_nhds
    have hu_lim_eq_v_all :
        ∀ (x : EuclideanSpace ℝ (Fin n)) (τ : ℝ), u_lim x τ = v_u_lim (x, τ) := by
      intro x τ
      by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1
      · exact hu_lim_eq_v x hx τ
      · rw [hu_lim_zero_out x hx τ, hv_u_lim_zero_out x hx τ]
    have hu_lim_cont : Continuous (Function.uncurry u_lim) := by
      have heq : Function.uncurry u_lim = v_u_lim := by
        ext ⟨x, τ⟩; exact hu_lim_eq_v_all x τ
      rw [heq]; exact hv_u_lim_cont
    have hu_lim_nonneg : ∀ (x : EuclideanSpace ℝ (Fin n)) (τ : ℝ), 0 ≤ u_lim x τ := by
      intro x τ
      rw [hu_lim_eq_v_all]
      have h_pt : Tendsto (fun k ↦ v_u_seq (φ k) (x, τ)) atTop (nhds (v_u_lim (x, τ))) :=
        ((hv_u_lim_unif {(x, τ)} isCompact_singleton).tendsto_at
          (mem_singleton _)).comp hψ_mono.tendsto_atTop
      exact ge_of_tendsto' h_pt fun k ↦ (hu_bdd_all x _).1
    have hu_lim_bdd : ∀ (x : EuclideanSpace ℝ (Fin n)) (τ : ℝ), 0 ≤ u_lim x τ ∧ u_lim x τ ≤ M := by
      intro x τ
      refine ⟨hu_lim_nonneg x τ, ?_⟩
      rw [hu_lim_eq_v_all]
      exact (abs_le.mp (hv_u_lim_bdd (x, τ))).2
    have hu_lim_loc : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
        ∀ (z : EuclideanSpace ℝ (Fin n)) (σ : ℝ),
        ‖z‖ < r_hol → x - z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 →
        x + z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 →
        0 < σ → σ < r_hol ^ 2 →
        |u_lim x 0 - u_lim x (-σ)| ≤ C₁_hol * σ ^ min (s + ε) 1 ∧
        |2 * u_lim x (-σ) - u_lim (x - z) (-σ) - u_lim (x + z) (-σ)| ≤
          C₂_hol * ‖z‖ ^ (2 * min (s + ε) 1) := by
      intro x hx z σ hz hxm hxp hσ0 hσr
      have h_pt : ∀ (p : EuclideanSpace ℝ (Fin n) × ℝ),
          Tendsto (fun k ↦ v_u_seq (φ k) p) atTop (nhds (u_lim p.1 p.2)) := by
        intro p; rw [hu_lim_eq_v_all]
        exact ((hv_u_lim_unif {p} isCompact_singleton).tendsto_at
          (mem_singleton _)).comp hψ_mono.tendsto_atTop
      refine ⟨?_, ?_⟩
      · exact le_of_tendsto' (((h_pt (x, 0)).sub (h_pt (x, -σ))).norm) fun k ↦ by
          have h1 := (h_diff_ball x hx (t_bar (φ k)) z σ hz hxm hxp hσ0 hσr).1
          simpa [v_u_seq, Real.norm_eq_abs, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
            using h1
      · exact le_of_tendsto'
          (((((h_pt (x, -σ)).const_mul 2).sub (h_pt (x - z, -σ))).sub (h_pt (x + z, -σ))).norm)
          fun k ↦ by
            have h1 := (h_diff_ball x hx (t_bar (φ k)) z σ hz hxm hxp hσ0 hσr).2
            simpa [v_u_seq, Real.norm_eq_abs, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
              using h1
    have hu_lim_int_at : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
        (∀ τ < (0 : ℝ), Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
          (u_lim x 0 - u_lim y τ) * fractionalHeatKernel n s x 0 y τ)) ∧
        IntegrableOn (fun τ : ℝ ↦ ∫ y : EuclideanSpace ℝ (Fin n),
          (u_lim x 0 - u_lim y τ) * fractionalHeatKernel n s x 0 y τ) (Set.Iio (0 : ℝ)) := by
      have hu_lim_fn : u_lim = fun y τ ↦ v_u_lim (y, τ) :=
        funext fun y ↦ funext fun τ ↦ hu_lim_eq_v_all y τ
      rw [hu_lim_fn]
      intro x hx
      refine ⟨fun τ hτ ↦ integrable_mul_fractionalHeatKernel_of_bdd (B := 2 * M)
        (measurable_const.sub
          (hv_u_lim_cont.measurable.comp (measurable_id.prodMk measurable_const)))
        (fun y ↦ ?_) x hτ, ?_⟩
      · calc |v_u_lim (x, 0) - v_u_lim (y, τ)| ≤ |v_u_lim (x, 0)| + |v_u_lim (y, τ)| := abs_sub _ _
          _ ≤ M + M := add_le_add (hv_u_lim_bdd (x, 0)) (hv_u_lim_bdd (y, τ))
          _ = 2 * M := by ring
      · obtain ⟨r_b, hr_b0, hr_b⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball x hx
        let rx : ℝ := min r_hol (r_b / 2)
        have hrx0 : 0 < rx := lt_min hr_hol0 (by linarith)
        have hrx_le_hol : rx ≤ r_hol := min_le_left _ _
        exact integrableOn_fractionalHeatIntegrand_ball (n := n) (β := min (s + ε) 1)
          (u := fun y τ ↦ v_u_lim (y, τ))
          hs0 (lt_min (lt_add_of_pos_right s hε) hs1) hrx0 hC₁_hol0 hC₂_hol0
          hv_u_lim_cont.measurable
          (fun y τ ↦ hv_u_lim_bdd (y, τ))
          x 0 fun z σ hz hσ0 hσr ↦ by
            have hz_rb : ‖z‖ < r_b := by linarith [min_le_right r_hol (r_b / 2)]
            have hxm : x - z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 :=
              hr_b (by
                rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hz_rb)
            have hxp : x + z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 :=
              hr_b (by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hz_rb)
            have hσ_hol : σ < r_hol ^ 2 :=
              hσr.trans_le (pow_le_pow_left₀ hrx0.le hrx_le_hol 2)
            simpa only [hu_lim_fn, zero_sub] using
              hu_lim_loc x hx z σ (hz.trans_le hrx_le_hol) hxm hxp hσ0 hσ_hol
    -- Limit PDE for u_lim on B_1(0) × ℝ
    have hu_lim_pde_all : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ τ : ℝ,
        fractionalHeatOp n s u_lim y τ = f (u_lim y τ) := by
      intro y hy τ
      obtain ⟨r_b, hr_b0, hr_b⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball y hy
      let r_y : ℝ := min (min r_hol (r_b / 2)) (Real.sqrt (r_hol ^ 2 / 2))
      have hry0 : 0 < r_y :=
        lt_min (lt_min hr_hol0 (by linarith)) (Real.sqrt_pos.mpr (half_pos (sq_pos_of_pos hr_hol0)))
      let v_shift : ℕ → EuclideanSpace ℝ (Fin n) × ℝ → ℝ :=
        fun k p ↦ v_u_seq (φ k) (p.1, p.2 + τ)
      let v_lim_shift : EuclideanSpace ℝ (Fin n) × ℝ → ℝ :=
        fun p ↦ v_u_lim (p.1, p.2 + τ)
      have h_op_lim := fractionalHeatOp_tendsto_ball hs0 hs1
        (lt_min (lt_add_of_pos_right s hε) hs1)
        hry0 hM0 hC₁_hol0 hC₂_hol0
        (v_seq := v_shift) (v_lim := v_lim_shift)
        (fun k ↦ (hv_u_cont (φ k)).comp
          (continuous_fst.prodMk (continuous_snd.add continuous_const)))
        (hv_u_lim_cont.comp (continuous_fst.prodMk (continuous_snd.add continuous_const)))
        (fun k p ↦ hv_u_bdd (φ k) (p.1, p.2 + τ))
        (fun p ↦ hv_u_lim_bdd (p.1, p.2 + τ))
        (fun K hK ↦ by
          have hK' :
              IsCompact ((fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ (p.1, p.2 + τ)) '' K) :=
            hK.image (continuous_fst.prodMk (continuous_snd.add continuous_const))
          have h_u := hv_u_lim_unif _ hK'
          rw [Metric.tendstoUniformlyOn_iff] at h_u ⊢
          intro δ hδ
          obtain ⟨N, hN⟩ := eventually_atTop.mp (h_u δ hδ)
          exact eventually_atTop.mpr ⟨N, fun k hk p hp ↦
            hN (ψ k) (hk.trans (hψ_mono.id_le k)) (p.1, p.2 + τ) ⟨p, hp, rfl⟩⟩)
        hy 0 tendsto_const_nhds tendsto_const_nhds
        (fun k z σ hz hσ0 hσr ↦ by
          have hr_b_le : r_y ≤ r_hol := (min_le_left _ _).trans (min_le_left _ _)
          have hz_rb : ‖z‖ < r_b := by
            have hry_le : r_y ≤ r_b / 2 :=
              (min_le_left _ _).trans (min_le_right r_hol (r_b / 2))
            linarith
          have hym : y - z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 :=
            hr_b (by rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hz_rb)
          have hyp : y + z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 :=
            hr_b (by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hz_rb)
          have hσ_rhol : σ < r_hol ^ 2 := by
            have h1 : σ < (Real.sqrt (r_hol ^ 2 / 2)) ^ 2 :=
              hσr.trans_le (pow_le_pow_left₀ hry0.le (min_le_right _ _) 2)
            rw [Real.sq_sqrt (half_pos (sq_pos_of_pos hr_hol0)).le] at h1
            exact h1.trans (half_lt_self (sq_pos_of_pos hr_hol0))
          have h1 :=
            h_diff_ball y hy (τ + t_bar (φ k)) z σ (hz.trans_le hr_b_le) hym hyp hσ0 hσ_rhol
          have heq1 : v_shift k (y, 0) - v_shift k (y, 0 - σ) =
              u y (τ + t_bar (φ k)) - u y (τ + t_bar (φ k) - σ) := by
            dsimp only [v_shift, v_u_seq]; ring_nf
          have heq2 : 2 * v_shift k (y, 0 - σ) - v_shift k (y - z, 0 - σ) -
                v_shift k (y + z, 0 - σ) =
              2 * u y (τ + t_bar (φ k) - σ) - u (y - z) (τ + t_bar (φ k) - σ) -
                u (y + z) (τ + t_bar (φ k) - σ) := by
            dsimp only [v_shift, v_u_seq]; ring_nf
          rw [heq1, heq2]; exact h1)
      have h_lhs_eq : ∀ k : ℕ,
          fractionalHeatOp n s (fun z σ ↦ if z ∈ Metric.ball 0 1 then v_shift k (z, σ) else 0)
            y 0 = f (u y (τ + t_bar (φ k))) := by
        intro k
        have hfn : (fun z σ ↦ if z ∈ Metric.ball 0 1 then v_shift k (z, σ) else 0) =
            fun z σ ↦ u z (σ + (τ + t_bar (φ k))) := by
          ext z σ
          by_cases hz : z ∈ Metric.ball 0 1
          · simp [hz, v_shift, v_u_seq, add_assoc]
          · simp [hz, hu_zero_out z hz _]
        rw [hfn, fractionalHeatOp_time_translate n s (τ + t_bar (φ k)) u y 0, zero_add]
        exact hu_eq y hy (τ + t_bar (φ k))
      have h_rhs_eq :
          fractionalHeatOp n s (fun z σ ↦ if z ∈ Metric.ball 0 1 then v_lim_shift (z, σ) else 0)
            y 0 = fractionalHeatOp n s u_lim y τ := by
        have hfn : (fun z σ ↦ if z ∈ Metric.ball 0 1 then v_lim_shift (z, σ) else 0) =
            fun z σ ↦ u_lim z (σ + τ) := by
          ext z σ
          by_cases hz : z ∈ Metric.ball 0 1
          · simp [hz, v_lim_shift, hu_lim_eq_v z hz (σ + τ)]
          · simp [hz, hu_lim_zero_out z hz (σ + τ)]
        rw [hfn, fractionalHeatOp_time_translate n s τ u_lim y 0, zero_add]
      simp_rw [h_lhs_eq] at h_op_lim
      rw [h_rhs_eq] at h_op_lim
      have h_f_lim :
          Tendsto (fun k ↦ f (u y (τ + t_bar (φ k)))) atTop (nhds (f (u_lim y τ))) := by
        have hu_pt : Tendsto (fun k ↦ v_u_seq (φ k) (y, τ)) atTop (nhds (u_lim y τ)) := by
          rw [hu_lim_eq_v_all]
          exact ((hv_u_lim_unif {(y, τ)} isCompact_singleton).tendsto_at
            (mem_singleton _)).comp hψ_mono.tendsto_atTop
        exact (hf_cont (u_lim y τ) (hu_lim_bdd y τ).1).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_pt
            (Filter.Eventually.of_forall fun k ↦ (hu_bdd_all y _).1))
      exact tendsto_nhds_unique h_op_lim h_f_lim
    -- Show v_u_lim (x₀, 0) ≥ c₁ > 0, so x₀ ∉ ∂B_1(0) and hence x₀ ∈ B_1(0)
    have h_diag_tendsto :
        ∀ {R : ℝ} {a_seq : ℕ → EuclideanSpace ℝ (Fin n)} {a₀ : EuclideanSpace ℝ (Fin n)},
          Tendsto a_seq atTop (nhds a₀) →
          (∀ k, a_seq k ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) →
          Tendsto (fun k ↦ v_u_seq (φ k) (a_seq k, 0)) atTop (nhds (v_u_lim (a₀, 0))) := by
      intro R a_seq a₀ ha_lim ha_mem
      have h_unif_ball :=
        hv_u_lim_unif (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R ×ˢ {0})
          ((isCompact_closedBall 0 R).prod isCompact_singleton)
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨N₁, hN₁⟩ :=
        eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp h_unif_ball (δ / 2) (half_pos hδ))
      obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp
        ((hv_u_lim_cont.continuousAt (x := (a₀, 0))).tendsto.comp
          (ha_lim.prodMk_nhds tendsto_const_nhds)) (δ / 2) (half_pos hδ)
      refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
      have h1 := hN₁ (ψ k) ((le_of_max_le_left hk).trans (hψ_mono.id_le k))
        (a_seq k, 0) ⟨ha_mem k, mem_singleton 0⟩
      have h2 := hN₂ k (le_of_max_le_right hk)
      rw [Real.dist_eq, abs_sub_comm] at h1
      rw [Real.dist_eq] at h2 ⊢
      calc |v_u_seq (φ k) (a_seq k, 0) - v_u_lim (a₀, 0)|
          ≤ |v_u_seq (φ k) (a_seq k, 0) - v_u_lim (a_seq k, 0)| +
            |v_u_lim (a_seq k, 0) - v_u_lim (a₀, 0)| := abs_sub_le _ _ _
        _ < δ / 2 + δ / 2 := add_lt_add h1 h2
        _ = δ := add_halves δ
    have hv_x₀_pos : c₁ ≤ v_u_lim (x₀, 0) := by
      have h_seq_lim :
          Tendsto (fun k ↦ v_u_seq (φ k) (x_bar (φ k), 0)) atTop (nhds (v_u_lim (x₀, 0))) :=
        h_diag_tendsto hx_bar_lim fun k ↦ Metric.ball_subset_closedBall (hx_bar_cap (φ k)).1
      refine ge_of_tendsto h_seq_lim (eventually_atTop.mpr ⟨N₀, fun k hk ↦ ?_⟩)
      have hφk : N₀ ≤ φ k := hk.trans (hφ_mono.id_le k)
      have h1 := hu_bar_pos (φ k) hφk
      simpa [v_u_seq] using h1
    have hx₀_norm_ne : ‖x₀‖ ≠ 1 := by
      intro hx₀_1
      have hle0 := not_pos_on_sphere_of_ball_eq hs0 hs1 (lt_min (by linarith) hs1)
        hr_hol0 hM0 hC₁_hol0 hC₂_hol0 hv_u_lim_cont hu_lim_eq_v hu_lim_zero_out
        hu_lim_bdd hu_lim_loc (fun y hy ↦ hu_lim_pde_all y hy 0) hf_bdd hx₀_1
      linarith
    have hx₀_ball : x₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right] at hx₀_cl
      rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_le_of_ne hx₀_cl hx₀_norm_ne
    -- Show inner ℝ x₀ ν < lam₀, so x₀ ∈ ballCap ν lam₀
    have hx₀_lt_lam₀ : inner ℝ x₀ ν < lam₀ := by
      have h_lim_dist : Tendsto (fun k ↦ (C₀_bound + C_eta * ε_seq (φ k)) *
          (lam_seq (φ k) - inner ℝ (x_bar (φ k)) ν) ^ (2 * s)) atTop
          (nhds ((C₀_bound + C_eta * 0) * (lam₀ - inner ℝ x₀ ν) ^ (2 * s))) :=
        ((tendsto_const_nhds.add
            (tendsto_const_nhds.mul (hε_tendsto.comp hφ_mono.tendsto_atTop))).mul
          (((hlam_tendsto.comp hφ_mono.tendsto_atTop).sub
            (hx_bar_lim.inner tendsto_const_nhds)).rpow_const (Or.inr (by positivity))))
      have h_lim_lhs : Tendsto (fun k ↦ c_slab * (1 - ε_seq (φ k))) atTop
          (nhds (c_slab * (1 - 0))) :=
        tendsto_const_nhds.mul (tendsto_const_nhds.sub (hε_tendsto.comp hφ_mono.tendsto_atTop))
      have h_ineq_lim :
          c_slab * (1 - 0) ≤ (C₀_bound + C_eta * 0) * (lam₀ - inner ℝ x₀ ν) ^ (2 * s) := by
        refine le_of_tendsto_of_tendsto' h_lim_lhs h_lim_dist fun k ↦ ?_
        have h1 := (h_step2_ineq (φ k)).1
        have hmax_le :
            max (c_fn ν (lam_seq (φ k)) (x_bar (φ k)) (t_bar (φ k))) 0 ≤ C₀_bound :=
          max_le
            ((abs_le.mp (hc_bdd ν (lam_seq (φ k)) (x_bar (φ k)) (t_bar (φ k)))).2) hC₀_pos.le
        have hd_nn : 0 ≤ (lam_seq (φ k) - inner ℝ (x_bar (φ k)) ν) ^ (2 * s) :=
          Real.rpow_nonneg (sub_nonneg.mpr (hx_bar_cap (φ k)).2.le) _
        nlinarith
      simp only [sub_zero, mul_one, mul_zero, add_zero] at h_ineq_lim
      by_contra hge
      push Not at hge
      have hx₀_sub_le : inner ℝ x₀ ν - lam₀ ≤ 0 :=
        le_of_tendsto
          ((hx_bar_lim.inner tendsto_const_nhds).sub (hlam_tendsto.comp hφ_mono.tendsto_atTop))
          (Filter.Eventually.of_forall fun k ↦ sub_nonpos.mpr (hx_bar_cap (φ k)).2.le)
      have hx₀_le : inner ℝ x₀ ν ≤ lam₀ := by linarith
      have heq_inner : inner ℝ x₀ ν = lam₀ := le_antisymm hx₀_le hge
      rw [heq_inner, sub_self, Real.zero_rpow (by positivity), mul_zero] at h_ineq_lim
      linarith
    have hx₀_cap : x₀ ∈ ballCap ν lam₀ := ⟨hx₀_ball, hx₀_lt_lam₀⟩
    -- Properties of w_lim = antisymmDiff ν lam₀ u_lim
    let w_lim : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := antisymmDiff ν lam₀ u_lim
    have hw_lim_cont : Continuous (Function.uncurry w_lim) := by
      have heq : Function.uncurry w_lim =
          fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
            Function.uncurry u_lim (reflectAcross ν lam₀ p.1, p.2) - Function.uncurry u_lim p := rfl
      rw [heq]
      exact (hu_lim_cont.comp
        (((isometry_reflectAcross hν lam₀).continuous.comp continuous_fst).prodMk
          continuous_snd)).sub hu_lim_cont
    have hw_lim_zero_pt : w_lim x₀ 0 = 0 := by
      have hrefl_lim : Tendsto (fun k ↦ reflectAcross ν (lam_seq (φ k)) (x_bar (φ k)))
          atTop (nhds (reflectAcross ν lam₀ x₀)) := by
        simp only [reflectAcross_def]
        refine hx_bar_lim.sub ?_
        have h1 : Tendsto (fun k ↦ 2 * (inner ℝ (x_bar (φ k)) ν - lam_seq (φ k))) atTop
            (nhds (2 * (inner ℝ x₀ ν - lam₀))) :=
          tendsto_const_nhds.mul ((hx_bar_lim.inner tendsto_const_nhds).sub
            (hlam_tendsto.comp hφ_mono.tendsto_atTop))
        exact h1.smul tendsto_const_nhds
      have hw_bar_lim :
          Tendsto (fun k ↦ antisymmDiff ν (lam_seq (φ k)) u (x_bar (φ k)) (t_bar (φ k)))
            atTop (nhds (w_lim x₀ 0)) := by
        have ht1 := h_diag_tendsto hrefl_lim fun k ↦
          Metric.ball_subset_closedBall
            (reflectAcross_mem_ball_of_mem_ballCap hν (hlam_lt (φ k)) (hx_bar_cap (φ k)))
        have ht2 := h_diag_tendsto hx_bar_lim fun k ↦
          Metric.ball_subset_closedBall (hx_bar_cap (φ k)).1
        have heq_lim : w_lim x₀ 0 = v_u_lim (reflectAcross ν lam₀ x₀, 0) - v_u_lim (x₀, 0) := by
          simp only [w_lim, antisymmDiff_def, reflectedFn_def, hu_lim_eq_v_all]
        rw [heq_lim]
        have ht2' : Tendsto (fun k ↦ v_u_seq (φ k) (x_bar (φ k), 0))
            atTop (nhds (v_u_lim (x₀, 0))) := ht2
        simpa only [antisymmDiff_def, reflectedFn_def, v_u_seq, zero_add] using ht1.sub ht2'
      have hw_bar_zero :
          Tendsto (fun k ↦ antisymmDiff ν (lam_seq (φ k)) u (x_bar (φ k)) (t_bar (φ k)))
            atTop (nhds 0) := by
        have h_lo : Tendsto (fun k ↦ -m_seq (φ k)) atTop (nhds 0) := by
          simpa using (hm_tendsto.comp hφ_mono.tendsto_atTop).neg
        have h_hi :
            Tendsto (fun k ↦ -m_seq (φ k) + ε_seq (φ k) * m_seq (φ k)) atTop (nhds 0) := by
          simpa using h_lo.add ((hε_tendsto.comp hφ_mono.tendsto_atTop).mul
            (hm_tendsto.comp hφ_mono.tendsto_atTop))
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le h_lo h_hi
          (fun k ↦ (hm_props (φ k)).2.1 (x_bar (φ k)) (hx_bar_cap (φ k)) (t_bar (φ k)))
          (fun k ↦ ?_)
        have h1 := hW_le (φ k)
        have hprod := mul_le_of_le_one_right
          (mul_nonneg (hε_pos (φ k)).le (hm_props (φ k)).1.le)
          (timeCutoff_le_one (t_bar (φ k) - t_k (φ k)))
        linarith
      exact tendsto_nhds_unique hw_bar_lim hw_bar_zero
    have hw_lim_nonneg : ∀ y ∈ leftHalfSpace ν lam₀, ∀ τ : ℝ, 0 ≤ w_lim y τ := by
      intro y hy τ
      have h_pt1 : Tendsto (fun k ↦ v_u_seq (φ k) (reflectAcross ν lam₀ y, τ))
          atTop (nhds (u_lim (reflectAcross ν lam₀ y) τ)) := by
        rw [hu_lim_eq_v_all]
        exact ((hv_u_lim_unif {(reflectAcross ν lam₀ y, τ)} isCompact_singleton).tendsto_at
          (mem_singleton _)).comp hψ_mono.tendsto_atTop
      have h_pt2 : Tendsto (fun k ↦ v_u_seq (φ k) (y, τ)) atTop (nhds (u_lim y τ)) := by
        rw [hu_lim_eq_v_all]
        exact ((hv_u_lim_unif {(y, τ)} isCompact_singleton).tendsto_at
          (mem_singleton _)).comp hψ_mono.tendsto_atTop
      exact ge_of_tendsto' (h_pt1.sub h_pt2) fun _ ↦ hw_lam₀_nonneg y hy _
    have hrefl_x₀ := reflectAcross_mem_ball_of_mem_ballCap hν hlam₀_lt0 hx₀_cap
    have hu_x₀_int := hu_lim_int_at x₀ hx₀_ball
    have hu_refl_x₀_int := hu_lim_int_at (reflectAcross ν lam₀ x₀) hrefl_x₀
    have hrefl_y : ∀ τ < (0 : ℝ), Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
        (reflectedFn ν lam₀ u_lim x₀ 0 - reflectedFn ν lam₀ u_lim y τ) *
          fractionalHeatKernel n s x₀ 0 y τ) := by
      intro τ hτ
      have hmp := measurePreserving_reflectAcross hν lam₀
      have hemb := measurableEmbedding_reflectAcross hν lam₀
      have h1 := (hmp.integrable_comp_emb hemb).mpr (hu_refl_x₀_int.1 τ hτ)
      refine h1.congr (Filter.Eventually.of_forall fun y ↦ ?_)
      simp only [Function.comp_apply, reflectedFn_def]
      have hdist : ‖reflectAcross ν lam₀ x₀ - reflectAcross ν lam₀ y‖ = ‖x₀ - y‖ := by
        have h := (isometry_reflectAcross hν lam₀).dist_eq x₀ y
        simpa [dist_eq_norm] using h
      simp [fractionalHeatKernel_def, hdist]
    have hrefl_t : IntegrableOn (fun τ : ℝ ↦ ∫ y : EuclideanSpace ℝ (Fin n),
        (reflectedFn ν lam₀ u_lim x₀ 0 - reflectedFn ν lam₀ u_lim y τ) *
          fractionalHeatKernel n s x₀ 0 y τ) (Set.Iio (0 : ℝ)) := by
      refine hu_refl_x₀_int.2.congr_fun (fun τ _ ↦ ?_) measurableSet_Iio
      have hmp := measurePreserving_reflectAcross hν lam₀
      have hemb := measurableEmbedding_reflectAcross hν lam₀
      rw [← hmp.integral_comp hemb]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      simp only [reflectedFn_def]
      have hdist : ‖x₀ - reflectAcross ν lam₀ y‖ = ‖reflectAcross ν lam₀ x₀ - y‖ := by
        have h := (isometry_reflectAcross hν lam₀).dist_eq x₀ (reflectAcross ν lam₀ y)
        simp only [dist_eq_norm, reflectAcross_involutive hν] at h
        exact h.symm
      simp [fractionalHeatKernel_def, hdist, reflectAcross_involutive hν]
    have hw_lim_op_zero : fractionalHeatOp n s w_lim x₀ 0 = 0 := by
      have h1 : fractionalHeatOp n s w_lim x₀ 0 =
          f (u_lim (reflectAcross ν lam₀ x₀) 0) - f (u_lim x₀ 0) := by
        have h_sub := fractionalHeatOp_sub n s (reflectedFn ν lam₀ u_lim) u_lim x₀ 0
          hrefl_y hu_x₀_int.1 hrefl_t hu_x₀_int.2
        have h_refl := fractionalHeatOp_reflectAcross s hν lam₀ u_lim x₀ 0
        have heq : w_lim = fun y τ ↦ reflectedFn ν lam₀ u_lim y τ - u_lim y τ := rfl
        rw [heq, h_sub, h_refl, hu_lim_pde_all _ hrefl_x₀ 0, hu_lim_pde_all x₀ hx₀_ball 0]
      rw [h1]
      have heq_val : u_lim (reflectAcross ν lam₀ x₀) 0 = u_lim x₀ 0 :=
        sub_eq_zero.mp hw_lim_zero_pt
      rw [heq_val, sub_self]
    have hw_split : ∀ (τ : ℝ),
        (fun y : EuclideanSpace ℝ (Fin n) ↦
          (w_lim x₀ 0 - w_lim y τ) * fractionalHeatKernel n s x₀ 0 y τ) =
        (fun y : EuclideanSpace ℝ (Fin n) ↦
          (reflectedFn ν lam₀ u_lim x₀ 0 - reflectedFn ν lam₀ u_lim y τ) *
            fractionalHeatKernel n s x₀ 0 y τ) -
        (fun y : EuclideanSpace ℝ (Fin n) ↦
          (u_lim x₀ 0 - u_lim y τ) * fractionalHeatKernel n s x₀ 0 y τ) := by
      intro τ; ext y; simp only [Pi.sub_apply, w_lim, antisymmDiff_def]; ring
    have hw_y : ∀ τ < (0 : ℝ), Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
        (w_lim x₀ 0 - w_lim y τ) * fractionalHeatKernel n s x₀ 0 y τ) := fun τ hτ ↦ by
      rw [hw_split τ]; exact (hrefl_y τ hτ).sub (hu_x₀_int.1 τ hτ)
    have hw_t : IntegrableOn (fun τ : ℝ ↦ ∫ y : EuclideanSpace ℝ (Fin n),
        (w_lim x₀ 0 - w_lim y τ) * fractionalHeatKernel n s x₀ 0 y τ) (Set.Iio (0 : ℝ)) := by
      refine (hrefl_t.sub hu_x₀_int.2).congr_fun (fun τ hτ ↦ ?_) measurableSet_Iio
      rw [Pi.sub_apply, ← integral_sub (hrefl_y τ hτ) (hu_x₀_int.1 τ hτ)]
      exact integral_congr_ae
        (Filter.Eventually.of_forall fun y ↦ (congr_fun (hw_split τ) y).symm)
    have hw_lim_zero_slice : ∀ y ∈ leftHalfSpace ν lam₀, w_lim y 0 = 0 := by
      have hae := fractionalHeatOp_strict_zero_of_antisymm hs0 hs1 hν lam₀
        (fun z τ ↦ antisymmDiff_reflectAcross hν lam₀ u_lim z τ) hx₀_cap.2 0
        hw_lim_zero_pt (fun z hz τ _ ↦ hw_lim_nonneg z hz τ) hw_lim_op_zero hw_y hw_t
      have hH_open : IsOpen (leftHalfSpace ν lam₀) :=
        isOpen_lt (continuous_id.inner continuous_const) continuous_const
      exact zero_at_zero_of_ae_zero_open hw_lim_cont hH_open hae
    -- Show u_lim x 0 > 0 for all x ∈ B_1(0)
    have hu_lim_pos_ball : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, 0 < u_lim x 0 := by
      intro x_pt hx_pt
      by_contra hle0
      push Not at hle0
      have hu_pt0 : u_lim x_pt 0 = 0 := le_antisymm hle0 (hu_lim_nonneg x_pt 0)
      have hop_ge0 : 0 ≤ fractionalHeatOp n s u_lim x_pt 0 := by
        rw [hu_lim_pde_all x_pt hx_pt 0, hu_pt0]; exact hf0
      have hop_le0 : fractionalHeatOp n s u_lim x_pt 0 ≤ 0 := by
        have hC_pos := fractionalHeatConst_pos n hs0 hs1
        rw [fractionalHeatOp_def]
        refine mul_nonpos_of_nonneg_of_nonpos hC_pos.le ?_
        refine setIntegral_nonpos measurableSet_Iio fun τ hτ ↦ ?_
        refine integral_nonpos fun y ↦ ?_
        rw [hu_pt0, zero_sub]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hu_lim_nonneg y τ))
          (fractionalHeatKernel_pos n s x_pt y hτ).le
      have hop_zero : fractionalHeatOp n s u_lim x_pt 0 = 0 := le_antisymm hop_le0 hop_ge0
      have hu_lim_x₀_zero : u_lim x₀ 0 = 0 := by
        have hC_pos := fractionalHeatConst_pos n hs0 hs1
        have hint_t := (hu_lim_int_at x_pt hx_pt).2
        rw [fractionalHeatOp_def] at hop_zero
        have h_slice_neg : ∀ τ : ℝ, (∫ y : EuclideanSpace ℝ (Fin n),
            (u_lim x_pt 0 - u_lim y τ) * fractionalHeatKernel n s x_pt 0 y τ) =
            -(∫ y : EuclideanSpace ℝ (Fin n),
              u_lim y τ * fractionalHeatKernel n s x_pt 0 y τ) := by
          intro τ; rw [← integral_neg]
          refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
          rw [hu_pt0]; ring
        have hint_eq0 : (∫ τ in Set.Iio (0 : ℝ), ∫ y : EuclideanSpace ℝ (Fin n),
            u_lim y τ * fractionalHeatKernel n s x_pt 0 y τ) = 0 := by
          have h1 : (∫ τ in Set.Iio (0 : ℝ), ∫ y : EuclideanSpace ℝ (Fin n),
              (u_lim x_pt 0 - u_lim y τ) * fractionalHeatKernel n s x_pt 0 y τ) = 0 :=
            (mul_eq_zero.mp hop_zero).resolve_left hC_pos.ne'
          simp_rw [h_slice_neg] at h1
          rw [integral_neg] at h1
          linarith
        have hint_t_pos : IntegrableOn (fun τ : ℝ ↦ ∫ y : EuclideanSpace ℝ (Fin n),
            u_lim y τ * fractionalHeatKernel n s x_pt 0 y τ) (Set.Iio (0 : ℝ)) := by
          refine hint_t.neg.congr ?_
          filter_upwards [ae_restrict_mem measurableSet_Iio] with τ _
          rw [Pi.neg_apply, h_slice_neg, neg_neg]
        have hae_t := (integral_eq_zero_iff_of_nonneg_ae
          (Filter.Eventually.of_forall fun τ ↦ by
            by_cases hτ : τ ∈ Set.Iio (0 : ℝ)
            · rw [Set.indicator_of_mem hτ]
              exact integral_nonneg fun y ↦ mul_nonneg (hu_lim_nonneg y τ)
                (fractionalHeatKernel_pos n s x_pt y hτ).le
            · simp [hτ])
          (hint_t_pos.integrable_indicator measurableSet_Iio)).mp (by
            rw [integral_indicator measurableSet_Iio]; exact hint_eq0)
        have hae_u : ∀ᵐ σ ∂(volume.restrict (Set.Iio (0 : ℝ))),
            ∀ᵐ z ∂(volume.restrict Set.univ), u_lim z σ = 0 := by
          rw [ae_restrict_iff' measurableSet_Iio]
          filter_upwards [hae_t] with σ hσ_ind hσ
          rw [Set.indicator_of_mem hσ] at hσ_ind
          have h_y_int_σ : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦
              u_lim z σ * fractionalHeatKernel n s x_pt 0 z σ) := by
            have hu_lim_fn : u_lim = fun y τ ↦ v_u_lim (y, τ) :=
              funext fun y ↦ funext fun τ ↦ hu_lim_eq_v_all y τ
            rw [hu_lim_fn]
            exact integrable_mul_fractionalHeatKernel_of_bdd
              (hv_u_lim_cont.measurable.comp (measurable_id.prodMk measurable_const))
              (fun z ↦ hv_u_lim_bdd (z, σ)) x_pt hσ
          have hae_z := (integral_eq_zero_iff_of_nonneg_ae
            (Filter.Eventually.of_forall fun z ↦ mul_nonneg (hu_lim_nonneg z σ)
              (fractionalHeatKernel_pos n s x_pt z hσ).le) h_y_int_σ).mp hσ_ind
          rw [Measure.restrict_univ]
          filter_upwards [hae_z] with z hz
          exact (mul_eq_zero.mp hz).resolve_right (fractionalHeatKernel_pos n s x_pt z hσ).ne'
        exact zero_at_zero_of_ae_zero_open hu_lim_cont isOpen_univ hae_u x₀ (Set.mem_univ x₀)
      rw [hu_lim_eq_v_all] at hu_lim_x₀_zero
      linarith
    obtain ⟨y₀, hy₀_H, hy₀_out, hy₀_refl⟩ :=
      exists_exterior_reflection_pair hν hlam₀_gt_neg1 hlam₀_lt0
    have hy₀_not_ball : y₀ ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      rw [Metric.mem_ball, dist_zero_right]; linarith
    have hw_y₀_pos : 0 < w_lim y₀ 0 := by
      simp only [w_lim, antisymmDiff_def, reflectedFn_def,
        hu_lim_zero_out y₀ hy₀_not_ball 0, sub_zero]
      exact hu_lim_pos_ball _ hy₀_refl
    linarith [hw_lim_zero_slice y₀ hy₀_H]
  intro lam hlam x hx t
  rcases lt_or_eq_of_le hlam with hlt | heq
  · rw [← hlam₀_eq_zero] at hlt
    obtain ⟨lam', hlam'_mem, hlam_le⟩ := exists_lt_of_lt_csSup hS_ne hlt
    exact hlam'_mem.2 lam hlam_le.le x hx t
  · subst heq
    rw [← hlam₀_eq_zero] at hx
    conv_rhs => rw [← hlam₀_eq_zero]
    exact hw_lam₀_nonneg x hx t

/-! ### Main Theorem 1.2 -/

/-- **Theorem 1.2** (`\label{Ballsym}`, `arXiv:2306.11554`): every positive bounded parabolic-Hölder
solution $u \in C^{2s+\varepsilon, s+\varepsilon}_{x,t}(B_1(0) \times \mathbb{R})$ of
$(\partial_t - \Delta)^s u = f(u)$ in $B_1(0) \times \mathbb{R}$ with $u \equiv 0$ outside
$B_1(0) \times \mathbb{R}$, where $f \in C^1([0, +\infty))$ satisfies $f(0) \ge 0$ and
$f'(0) \le 0$, is radially symmetric and strictly decreasing about the origin in $B_1(0)$
for every $t \in \mathbb{R}$. -/
theorem radialSymmetry_ball {n : ℕ} {s ε : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hε : 0 < ε)
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu_hol : IsParabolicHolder n (s + ε) (Metric.ball 0 1) Set.univ u)
    (hu_pos : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ t : ℝ, 0 < u x t)
    (hu_bdd : ∃ M : ℝ, ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ t : ℝ, |u x t| ≤ M)
    {f : ℝ → ℝ}
    (hu_eq : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ t : ℝ,
      fractionalHeatOp n s u x t = f (u x t))
    (hu_zero_out : ∀ x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ t : ℝ, u x t = 0)
    (hf_diff : ContDiffOn ℝ 1 f (Set.Ici 0))
    (hf0 : 0 ≤ f 0)
    (hf'0 : derivWithin f (Set.Ici 0) 0 ≤ 0) :
    IsRadiallySymmetricOnBall u ∧ IsStrictlyRadiallyDecreasingOnBall u := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨fun t x _ y _ _ ↦ ?_, fun t x _ y _ hlt ↦ ?_⟩
    · rw [Subsingleton.elim x y]
    · rw [Subsingleton.elim x y] at hlt; exact absurd hlt (lt_irrefl _)
  classical
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    rw [← Module.finrank_pos_iff (R := ℝ), finrank_euclideanSpace_fin]
    exact Nat.pos_of_ne_zero hn
  obtain ⟨M₀, hM₀⟩ := hu_bdd
  let M : ℝ := max M₀ 1
  have hM0 : 0 ≤ M := by positivity
  have hu_bdd_all : ∀ (x : EuclideanSpace ℝ (Fin n)) (t : ℝ), 0 ≤ u x t ∧ u x t ≤ M := by
    intro x t
    by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1
    · exact ⟨(hu_pos x hx t).le, (abs_le.mp (hM₀ x hx t)).2.trans (le_max_left _ _)⟩
    · rw [hu_zero_out x hx t]; exact ⟨le_rfl, hM0⟩
  have hf_cont : ContinuousOn f (Set.Ici 0) := hf_diff.continuousOn
  have hf'_cont : ContinuousOn (derivWithin f (Set.Ici 0)) (Set.Ici 0) :=
    hf_diff.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl
  obtain ⟨C_f0, hCf0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf_cont.mono Set.Icc_subset_Ici_self)
  let C_f : ℝ := max C_f0 1
  have hf_bdd : ∀ y ∈ Set.Icc (0 : ℝ) M, |f y| ≤ C_f := fun y hy ↦
    (hCf0 y hy).trans (le_max_left _ _)
  have hu_cont : Continuous (Function.uncurry u) :=
    continuous_of_isParabolicHolder_ball_pde hs0 hs1 hε hM0 hu_hol hu_bdd_all hu_eq hu_zero_out
      hf_bdd
  have hf_mvt : ∀ a b : ℝ, (0 ≤ a ∧ a ≤ M) → (0 ≤ b ∧ b ≤ M) → a < b →
      ∃ ξ ∈ Set.Ioo a b, f b - f a = derivWithin f (Set.Ici 0) ξ * (b - a) := by
    intro a b ha hb hab
    have hsub : Set.Icc a b ⊆ Set.Ici 0 := fun z hz ↦ ha.1.trans hz.1
    have hderiv : ∀ z ∈ Set.Ioo a b, HasDerivAt f (derivWithin f (Set.Ici 0) z) z := by
      intro z hz
      have hz_pos : 0 < z := lt_of_le_of_lt ha.1 hz.1
      have hdiff_at : DifferentiableAt ℝ f z :=
        (hf_diff.differentiableOn one_ne_zero z (le_of_lt hz_pos)).differentiableAt
          (Ici_mem_nhds hz_pos)
      rw [hdiff_at.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 z (le_of_lt hz_pos))]
      exact hdiff_at.hasDerivAt
    obtain ⟨ξ, hξ, hξ_eq⟩ :=
      exists_hasDerivAt_eq_slope f (derivWithin f (Set.Ici 0)) hab
        (hf_cont.mono hsub) hderiv
    refine ⟨ξ, hξ, ?_⟩
    rw [eq_div_iff (sub_ne_zero.mpr hab.ne')] at hξ_eq
    exact hξ_eq.symm
  let c_fn : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
    fun ν lam x t ↦
      let u₁ := reflectedFn ν lam u x t
      let u₂ := u x t
      if u₁ = u₂ then 0 else (f u₁ - f u₂) / (u₁ - u₂)
  obtain ⟨C_f'0, hCf'0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf'_cont.mono Set.Icc_subset_Ici_self)
  let C₀_bound : ℝ := max C_f'0 1
  have hC₀_pos : 0 < C₀_bound := by positivity
  have hc_bdd : ∀ (ν : EuclideanSpace ℝ (Fin n)) (lam : ℝ)
      (x : EuclideanSpace ℝ (Fin n)) (t : ℝ), |c_fn ν lam x t| ≤ C₀_bound := by
    have h_sec : ∀ a b : ℝ, (0 ≤ a ∧ a ≤ M) → (0 ≤ b ∧ b ≤ M) → a < b →
        |(f b - f a) / (b - a)| ≤ C₀_bound := by
      intro a b ha hb hab
      obtain ⟨ξ, hξ, hξ_eq⟩ := hf_mvt a b ha hb hab
      rw [hξ_eq, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hab.ne')]
      exact (hCf'0 ξ ⟨ha.1.trans hξ.1.le, hξ.2.le.trans hb.2⟩).trans (le_max_left _ _)
    intro ν lam x t
    dsimp only [c_fn]
    split_ifs with heq
    · rw [abs_zero]; exact hC₀_pos.le
    · rcases lt_or_gt_of_ne heq with hlt | hgt
      · have h1 := h_sec (reflectedFn ν lam u x t) (u x t)
          (hu_bdd_all (reflectAcross ν lam x) t) (hu_bdd_all x t) hlt
        have hswap : (f (reflectedFn ν lam u x t) - f (u x t)) /
            (reflectedFn ν lam u x t - u x t) =
            (f (u x t) - f (reflectedFn ν lam u x t)) /
            (u x t - reflectedFn ν lam u x t) := by
          rw [← neg_sub (f (u x t)), ← neg_sub (u x t), neg_div_neg_eq]
        rw [hswap]; exact h1
      · exact h_sec (u x t) (reflectedFn ν lam u x t)
          (hu_bdd_all x t) (hu_bdd_all (reflectAcross ν lam x) t) hgt
  have hw_pde : ∀ {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) {lam : ℝ} (hlam : lam < 0)
      {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ballCap ν lam) (t : ℝ),
      fractionalHeatOp n s (antisymmDiff ν lam u) x t =
        c_fn ν lam x t * antisymmDiff ν lam u x t := by
    intro ν hν lam hlam x hx t
    have hrefl_ball : reflectAcross ν lam x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      reflectAcross_mem_ball_of_mem_ballCap hν hlam hx
    have hu_meas : AEStronglyMeasurable (Function.uncurry u) volume :=
      hu_cont.measurable.aestronglyMeasurable
    have hu_slice : ∀ τ : ℝ,
        AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin n) ↦ u y τ) volume :=
      fun τ ↦
        (hu_cont.comp (continuous_id.prodMk continuous_const)).measurable.aestronglyMeasurable
    have hu_bdd_M : ∃ M' : ℝ, 0 ≤ M' ∧ ∀ (y : EuclideanSpace ℝ (Fin n)) (τ : ℝ), |u y τ| ≤ M' :=
      ⟨M, hM0, fun y τ ↦ abs_le.mpr ⟨by linarith [(hu_bdd_all y τ).1], (hu_bdd_all y τ).2⟩⟩
    have hrefl_cont : Continuous (Function.uncurry (reflectedFn ν lam u)) :=
      hu_cont.comp (((isometry_reflectAcross hν lam).continuous.comp continuous_fst).prodMk
        continuous_snd)
    have hrefl_int := integrable_fractionalHeatIntegrand_of_bdd hs0 hs1 hε
      (isOpen_ballCap ν lam) hx
      (isParabolicHolderLoc_of_isParabolicHolder
        (isParabolicHolder_comp_reflectAcross hν hlam hu_hol))
      hrefl_cont.measurable.aestronglyMeasurable
      (fun τ ↦
        (hrefl_cont.comp (continuous_id.prodMk continuous_const)).measurable.aestronglyMeasurable)
      ⟨M, hM0, fun y τ ↦ abs_le.mpr ⟨by linarith [(hu_bdd_all (reflectAcross ν lam y) τ).1],
        (hu_bdd_all (reflectAcross ν lam y) τ).2⟩⟩ t
    have hu_int := integrable_fractionalHeatIntegrand_of_bdd hs0 hs1 hε
      Metric.isOpen_ball hx.1 (isParabolicHolderLoc_of_isParabolicHolder hu_hol)
      hu_meas hu_slice hu_bdd_M t
    have h_sub := fractionalHeatOp_sub n s (reflectedFn ν lam u) u x t
      (fun τ hτ ↦ hrefl_int.1 τ hτ) (fun τ hτ ↦ hu_int.1 τ hτ) hrefl_int.2 hu_int.2
    have h_refl := fractionalHeatOp_reflectAcross s hν lam u x t
    have heq : antisymmDiff ν lam u = fun y τ ↦ reflectedFn ν lam u y τ - u y τ := rfl
    rw [heq, h_sub, h_refl, hu_eq _ hrefl_ball t, hu_eq x hx.1 t]
    dsimp only [c_fn, antisymmDiff_def, reflectedFn_def]
    split_ifs with h_eq
    · rw [h_eq, sub_self, zero_mul]
    · rw [div_mul_cancel₀ _ (sub_ne_zero.mpr h_eq)]
  have hw_outside_nonneg : ∀ {ν : EuclideanSpace ℝ (Fin n)} {lam : ℝ}
      {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ leftHalfSpace ν lam \ ballCap ν lam) (t : ℝ),
      0 ≤ antisymmDiff ν lam u x t := by
    intro ν lam x hx t
    have hx_not_ball : x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := fun hb ↦
      hx.2 ⟨hb, hx.1⟩
    rw [antisymmDiff_def, reflectedFn_def, hu_zero_out x hx_not_ball t, sub_zero]
    exact (hu_bdd_all (reflectAcross ν lam x) t).1
  have hu_unif : UniformContinuous (Function.uncurry u) :=
    uniformContinuous_of_isParabolicHolder_ball (by linarith) hM0 hu_hol
      (fun x t ↦ abs_le.mpr ⟨by linarith [(hu_bdd_all x t).1], (hu_bdd_all x t).2⟩)
      hu_zero_out hu_cont
  have h_moving_plane : ∀ {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) (lam : ℝ),
      lam ≤ 0 → ∀ x ∈ leftHalfSpace ν lam, ∀ t : ℝ,
        0 ≤ antisymmDiff ν lam u x t :=
    fun hν ↦ moving_plane_ball hn hs0 hs1 hε hM0 hC₀_pos hu_hol hu_zero_out hu_bdd_all
      hu_cont hu_unif hu_eq hf_diff hf0 hf'0 hf_bdd hf_mvt
      (fun _ _ _ _ ↦ rfl) hc_bdd hw_pde hw_outside_nonneg hν
  -- Deduce radial symmetry and strict radial decrease from h_moving_plane
  have h_rad_sym : IsRadiallySymmetricOnBall u := by
    intro t x hx y hy hnorm
    by_cases hxy : x = y
    · rw [hxy]
    · have h_le_of_norm_eq : ∀ {a b : EuclideanSpace ℝ (Fin n)},
          ‖a‖ = ‖b‖ → a ≠ b → u a t ≤ u b t := by
        intro a b hab_norm hab_ne
        obtain ⟨ν, hν, hrefl⟩ := exists_reflection_of_norm_eq hab_norm hab_ne
        by_cases haH : a ∈ leftHalfSpace ν 0
        · have h1 := h_moving_plane hν 0 le_rfl a haH t
          rw [antisymmDiff_def, reflectedFn_def, hrefl] at h1; exact sub_nonneg.mp h1
        · have ha_ge : 0 ≤ inner ℝ a ν := not_lt.mp haH
          have ha_ne0 : inner ℝ a ν ≠ 0 :=
            fun h0 ↦ hab_ne (by simpa [reflectAcross_def, h0] using hrefl)
          have haH_neg : a ∈ leftHalfSpace (-ν) 0 := by
            change inner ℝ a (-ν) < 0; rw [inner_neg_right]
            linarith [lt_of_le_of_ne ha_ge ha_ne0.symm]
          have hrefl_neg : reflectAcross (-ν) 0 a = b := by
            rw [← hrefl]; simp only [reflectAcross_def, inner_neg_right, sub_zero, smul_neg]; module
          have h1 := h_moving_plane (by rw [norm_neg, hν]) 0 le_rfl a haH_neg t
          rw [antisymmDiff_def, reflectedFn_def, hrefl_neg] at h1; exact sub_nonneg.mp h1
      exact le_antisymm (h_le_of_norm_eq hnorm hxy) (h_le_of_norm_eq hnorm.symm (Ne.symm hxy))
  have h_strict_cap : ∀ {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) {lam : ℝ},
      lam ∈ Set.Ioo (-1 : ℝ) 0 → ∀ x ∈ ballCap ν lam, ∀ t : ℝ, 0 < antisymmDiff ν lam u x t := by
    intro ν hν lam hlam x₀ hx₀ t₀
    have hw_nn := h_moving_plane hν lam hlam.2.le x₀ hx₀.2 t₀
    by_contra hnot_pos; push Not at hnot_pos
    have hw0 : antisymmDiff ν lam u x₀ t₀ = 0 := le_antisymm hnot_pos hw_nn
    have hop0 : fractionalHeatOp n s (antisymmDiff ν lam u) x₀ t₀ = 0 := by
      rw [hw_pde hν hlam.2 hx₀ t₀, hw0, mul_zero]
    have hw_cont : Continuous (Function.uncurry (antisymmDiff ν lam u)) := by
      have heq : Function.uncurry (antisymmDiff ν lam u) =
          fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
            Function.uncurry u (reflectAcross ν lam p.1, p.2) - Function.uncurry u p := rfl
      rw [heq]
      exact (hu_cont.comp (((isometry_reflectAcross hν lam).continuous.comp continuous_fst).prodMk
        continuous_snd)).sub hu_cont
    have hw_slow : IsSlowlyIncreasing n s (antisymmDiff ν lam u) :=
      isSlowlyIncreasing_of_bounded (n := n) hs0 hw_cont.measurable.aestronglyMeasurable
        ⟨2 * M, by positivity, fun y τ ↦ by
          have h1 := hu_bdd_all (reflectAcross ν lam y) τ
          have h2 := hu_bdd_all y τ
          rw [antisymmDiff_def, reflectedFn_def, abs_le]; exact ⟨by linarith, by linarith⟩⟩
    have h_all_le := strong_zero_slice_of_antisymm_ballCap hs0 hs1 hε hν lam hw_cont
      (isParabolicHolderLoc_antisymmDiff (α := s + ε) hν hlam.2 hu_hol)
      hw_slow (fun y τ ↦ antisymmDiff_reflectAcross hν lam u y τ)
      hx₀ t₀ hw0 (fun y hy τ _ ↦ h_moving_plane hν lam hlam.2.le y hy τ) hop0
    obtain ⟨y₀, hy₀_H, hy₀_out, hy₀_refl⟩ := exists_exterior_reflection_pair hν hlam.1 hlam.2
    have hy₀_not_ball : y₀ ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      rw [Metric.mem_ball, dist_zero_right]; linarith
    have hw_y₀_pos : 0 < antisymmDiff ν lam u y₀ (t₀ - 1) := by
      simp only [antisymmDiff_def, reflectedFn_def, hu_zero_out y₀ hy₀_not_ball (t₀ - 1), sub_zero]
      exact hu_pos _ hy₀_refl (t₀ - 1)
    linarith [h_all_le y₀ hy₀_H (t₀ - 1) (by linarith)]
  refine ⟨h_rad_sym, fun t x hx y hy hlt ↦ ?_⟩
  obtain ⟨e₀, he₀⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin n)) zero_lt_one.le
  obtain ⟨lam, x', y', hlam, hy'_cap, hrefl', hx'_norm, hy'_norm⟩ :=
    exists_ballCap_pair_of_norm_lt he₀ hx hy hlt
  have hx'_ball : x' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    rw [Metric.mem_ball, dist_zero_right, hx'_norm]
    simpa [Metric.mem_ball, dist_zero_right] using hx
  have h_ux : u x t = u x' t := h_rad_sym t x hx x' hx'_ball hx'_norm.symm
  have h_uy : u y t = u y' t := h_rad_sym t y hy y' hy'_cap.1 hy'_norm.symm
  rw [h_ux, h_uy]
  have hpos_diff := h_strict_cap he₀ hlam y' hy'_cap t
  rw [antisymmDiff_def, reflectedFn_def, hrefl'] at hpos_diff; linarith

end Papers.arxiv_2306_11554

end
