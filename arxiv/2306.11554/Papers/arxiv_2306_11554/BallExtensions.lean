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

public import Papers.arxiv_2306_11554.BallGeometryAndDerivs

/-!
# Uniform Parabolic-Hölder Extensions from $B_1(0) \times \mathbb{R}$

Uniform continuity on $B_1(0) \times \mathbb{R}$ for bounded `IsParabolicHolder` functions of any
order $\alpha > 0$ and global bounded uniformly continuous extension to $\mathbb{R}^n \times
\mathbb{R}$ via dense extension to $\overline{B_1(0)} \times \mathbb{R}$ and radial retraction,
used in Section 4.1 of Lingwei Ma, Yahong Guo, and Zhenqiu Zhang, *Radial symmetry
and Liouville theorem for master equations* (`arXiv:2306.11554`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_11554

open MeasureTheory Metric Set Real Filter Topology

private lemma hasDerivAt_fwdDiff1D :
    ∀ (r : ℕ) {g g' : ℝ → ℝ}, (∀ t : ℝ, HasDerivAt g (g' t) t) →
      ∀ t : ℝ, HasDerivAt (fwdDiff1D r g) (fwdDiff1D r g' t) t
  | 0, _, _, hg, t => hg t
  | r + 1, g, g', hg, t => by
    simp only [fwdDiff1D]
    have h1 : HasDerivAt (fun τ ↦ fwdDiff1D r g (τ + 1)) (fwdDiff1D r g' (t + 1)) t := by
      convert (hasDerivAt_fwdDiff1D r hg (t + 1)).comp t ((hasDerivAt_id t).add_const 1) using 1
      · rfl
      · ring
    exact h1.sub (hasDerivAt_fwdDiff1D r hg t)

private lemma abs_fwdDiff1D_le_on_Icc {M : ℝ} (hM0 : 0 ≤ M) :
    ∀ (k : ℕ) {f : ℝ → ℝ}, (∀ s ∈ Set.Icc (0 : ℝ) (k : ℝ), |f s| ≤ M) →
      |fwdDiff1D k f 0| ≤ (2 : ℝ) ^ k * M
  | 0, f, hf => by simpa [fwdDiff1D] using hf 0 ⟨le_rfl, by simp⟩
  | k + 1, f, hf => by
    simp only [fwdDiff1D, pow_succ']
    have h1 := abs_sub (fwdDiff1D k f 1) (fwdDiff1D k f 0)
    have h0_sub : ∀ s ∈ Set.Icc (0 : ℝ) (k : ℝ), s ∈ Set.Icc (0 : ℝ) ((k + 1 : ℕ) : ℝ) := by
      intro s hs; push_cast; exact ⟨hs.1, by linarith [hs.2]⟩
    have h1_sub : ∀ s ∈ Set.Icc (0 : ℝ) (k : ℝ), s + 1 ∈ Set.Icc (0 : ℝ) ((k + 1 : ℕ) : ℝ) := by
      intro s hs; push_cast; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h2 : |fwdDiff1D k (fun s ↦ f (s + 1)) 0| ≤ (2 : ℝ) ^ k * M :=
      abs_fwdDiff1D_le_on_Icc hM0 k fun s hs ↦ hf (s + 1) (h1_sub s hs)
    have h_shift : ∀ (r : ℕ) (t : ℝ),
        fwdDiff1D r (fun s ↦ f (s + 1)) t = fwdDiff1D r f (t + 1) := by
      intro r
      induction r with
      | zero => intro t; rfl
      | succ r ih =>
        intro t
        simp only [fwdDiff1D_succ, ih (t + 1), ih t]
    rw [h_shift k 0, zero_add] at h2
    have h3 := abs_fwdDiff1D_le_on_Icc hM0 k fun s hs ↦ hf s (h0_sub s hs)
    rw [zero_add]
    linarith

private lemma deriv_bound_of_fwdDiff1D_Icc {k : ℕ} (hk : 1 ≤ k) {M B : ℝ}
    (hM0 : 0 ≤ M) (hB0 : 0 ≤ B)
    {f : ℕ → ℝ → ℝ}
    (hf_bdd : ∀ s ∈ Set.Icc (0 : ℝ) (k : ℝ), |f 0 s| ≤ M)
    (hf_der : ∀ j : ℕ, j < k → ∀ s : ℝ, HasDerivAt (f j) (f (j + 1) s) s)
    (hf_osc : ∀ s ∈ Set.Icc (0 : ℝ) (k : ℝ), ∀ r ∈ Set.Icc (0 : ℝ) 1,
      s + r ∈ Set.Icc (0 : ℝ) (k : ℝ) → |f k (s + r) - f k s| ≤ B) :
    |f 1 0| ≤
      topDerivBound k M ((2 : ℝ) ^ k * M + (4 : ℝ) ^ k * ((k : ℝ) * B) + (k : ℝ) * B) := by
  have h_fk_Icc : ∀ (t s : ℝ), 0 ≤ t → 0 ≤ s → t + s ≤ (k : ℝ) →
      |f k (t + s) - f k t| ≤ (k : ℝ) * B := by
    intro t s ht0 hs0 hts
    have h_nat : ∀ (m : ℕ) (t₀ : ℝ), 0 ≤ t₀ → t₀ + (m : ℝ) ≤ (k : ℝ) →
        |f k (t₀ + (m : ℝ)) - f k t₀| ≤ (m : ℝ) * B := by
      intro m
      induction m with
      | zero => intro t₀ _ _; simp
      | succ m ih =>
        intro t₀ ht₀ htm
        push_cast at htm
        have h1 := ih t₀ ht₀ (by linarith)
        have h2 := hf_osc (t₀ + (m : ℝ)) ⟨by positivity, by linarith⟩ 1
          ⟨zero_le_one, le_rfl⟩ ⟨by positivity, by linarith⟩
        have heq : t₀ + ((m + 1 : ℕ) : ℝ) = (t₀ + (m : ℝ)) + 1 := by push_cast; ring
        rw [heq]
        have htri : |f k ((t₀ + (m : ℝ)) + 1) - f k t₀| ≤
            |f k ((t₀ + (m : ℝ)) + 1) - f k (t₀ + (m : ℝ))| + |f k (t₀ + (m : ℝ)) - f k t₀| :=
          abs_sub_le _ _ _
        push_cast
        linarith
    rcases hs0.eq_or_lt with rfl | hs_pos
    · simp only [add_zero, sub_self, abs_zero, ge_iff_le]; positivity
    · let m : ℕ := Nat.ceil s - 1
      have hceil1 : 1 ≤ Nat.ceil s := Nat.ceil_pos.mpr hs_pos
      have hm_eq : (m : ℝ) = (Nat.ceil s : ℝ) - 1 := by simp [m, Nat.cast_sub hceil1]
      have hm_lt : (m : ℝ) < s := by
        have h1 : (Nat.ceil s : ℝ) < s + 1 := Nat.ceil_lt_add_one hs0
        linarith
      have hm_le : s ≤ (m : ℝ) + 1 := by
        have h1 : s ≤ (Nat.ceil s : ℝ) := Nat.le_ceil s
        linarith
      have hm_lt_k : m < k := Nat.cast_lt.mp (by linarith : (m : ℝ) < (k : ℝ))
      have hm1_le_k : (m : ℝ) + 1 ≤ (k : ℝ) := by
        have hcast : ((m + 1 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hm_lt_k
        push_cast at hcast; exact hcast
      have h1 := h_nat m t ht0 (by linarith)
      have h2 := hf_osc (t + (m : ℝ)) ⟨by positivity, by linarith⟩ (s - (m : ℝ))
        ⟨by linarith, by linarith⟩ ⟨by positivity, by linarith⟩
      have heq : t + s = (t + (m : ℝ)) + (s - (m : ℝ)) := by ring
      rw [← heq] at h2
      have htri : |f k (t + s) - f k t| ≤
          |f k (t + s) - f k (t + (m : ℝ))| +
          |f k (t + (m : ℝ)) - f k t| := abs_sub_le _ _ _
      have hmb : ((m : ℝ) + 1) * B ≤ (k : ℝ) * B := mul_le_mul_of_nonneg_right hm1_le_k hB0
      linarith
  have h_approx : ∀ m : ℕ, m ≤ k → ∀ t : ℝ, 0 ≤ t → t + (m : ℝ) ≤ (k : ℝ) →
      |fwdDiff1D m (f (k - m)) t - f k t| ≤ (4 : ℝ) ^ m * ((k : ℝ) * B) := by
    intro m
    induction m with
    | zero =>
      intro _ t _ _
      simp only [fwdDiff1D_zero, tsub_zero, pow_zero, one_mul, sub_self, abs_zero]
      positivity
    | succ m ih =>
      intro hmk t ht0 htm
      have hmk' : m ≤ k := Nat.le_of_succ_le hmk
      set j : ℕ := k - (m + 1)
      have hj_lt : j < k := by omega
      have hj_succ : j + 1 = k - m := by omega
      have h_der_m : ∀ τ : ℝ, HasDerivAt (fwdDiff1D m (f j)) (fwdDiff1D m (f (k - m)) τ) τ := by
        intro τ
        rw [← hj_succ]
        exact hasDerivAt_fwdDiff1D m (hf_der j hj_lt) τ
      let g : ℝ → ℝ := fun s ↦ fwdDiff1D m (f j) (t + s) - s * fwdDiff1D m (f (k - m)) t
      have hg_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
          HasDerivAt g (fwdDiff1D m (f (k - m)) (t + s) - fwdDiff1D m (f (k - m)) t) s := by
        intro s _
        have h1 : HasDerivAt (fun r : ℝ ↦ fwdDiff1D m (f j) (t + r))
            (fwdDiff1D m (f (k - m)) (t + s)) s := by
          convert (h_der_m (t + s)).comp s ((hasDerivAt_id s).const_add t) using 1
          · rfl
          · ring
        have h2 : HasDerivAt (fun r : ℝ ↦ r * fwdDiff1D m (f (k - m)) t)
            (fwdDiff1D m (f (k - m)) t) s := by
          simpa using (hasDerivAt_id s).mul_const (fwdDiff1D m (f (k - m)) t)
        exact h1.sub h2
      push_cast at htm
      have hg_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1,
          ‖fwdDiff1D m (f (k - m)) (t + s) - fwdDiff1D m (f (k - m)) t‖ ≤
            3 * ((4 : ℝ) ^ m * ((k : ℝ) * B)) := by
        intro s hs
        rw [Real.norm_eq_abs]
        have h1 := ih hmk' (t + s) (by linarith [hs.1]) (by linarith [hs.2])
        have h2 := ih hmk' t ht0 (by linarith)
        have h3 : |f k (t + s) - f k t| ≤ (k : ℝ) * B :=
          h_fk_Icc t s ht0 hs.1 (by linarith [hs.2])
        have hpow_ge1 : (1 : ℝ) ≤ (4 : ℝ) ^ m := one_le_pow₀ (by norm_num)
        have hkb0 : 0 ≤ (k : ℝ) * B := by positivity
        have htri : |fwdDiff1D m (f (k - m)) (t + s) - fwdDiff1D m (f (k - m)) t| ≤
            |fwdDiff1D m (f (k - m)) (t + s) - f k (t + s)| +
            |f k (t + s) - f k t| +
            |f k t - fwdDiff1D m (f (k - m)) t| := by
          calc |fwdDiff1D m (f (k - m)) (t + s) - fwdDiff1D m (f (k - m)) t|
              ≤ |fwdDiff1D m (f (k - m)) (t + s) - f k (t + s)| +
                |f k (t + s) - fwdDiff1D m (f (k - m)) t| :=
                abs_sub_le (fwdDiff1D m (f (k - m)) (t + s)) (f k (t + s))
                  (fwdDiff1D m (f (k - m)) t)
            _ ≤ |fwdDiff1D m (f (k - m)) (t + s) - f k (t + s)| +
                (|f k (t + s) - f k t| + |f k t - fwdDiff1D m (f (k - m)) t|) :=
                add_le_add_right (abs_sub_le (f k (t + s)) (f k t) (fwdDiff1D m (f (k - m)) t)) _
            _ = _ := by ring
        rw [abs_sub_comm (f k t)] at htri
        nlinarith
      have h_mvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s hs ↦ (hg_deriv s hs).hasDerivWithinAt) hg_bound (convex_Icc 0 1)
        (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
      have hg10 : g 1 - g 0 = fwdDiff1D (m + 1) (f j) t - fwdDiff1D m (f (k - m)) t := by
        simp only [g, fwdDiff1D_succ, add_zero, one_mul, zero_mul, sub_zero]; ring
      rw [hg10, Real.norm_eq_abs, sub_zero, norm_one, mul_one] at h_mvt
      have h_ih0 := ih hmk' t ht0 (by linarith)
      have htri2 : |fwdDiff1D (m + 1) (f j) t - f k t| ≤
          |fwdDiff1D (m + 1) (f j) t - fwdDiff1D m (f (k - m)) t| +
          |fwdDiff1D m (f (k - m)) t - f k t| := abs_sub_le _ _ _
      have h4m : (4 : ℝ) ^ (m + 1) * ((k : ℝ) * B) = 4 * ((4 : ℝ) ^ m * ((k : ℝ) * B)) := by
        rw [pow_succ']; ring
      linarith
  have h_fk0 : |f k 0| ≤ (2 : ℝ) ^ k * M + (4 : ℝ) ^ k * ((k : ℝ) * B) := by
    have h1 := abs_fwdDiff1D_le_on_Icc hM0 k hf_bdd
    have h2 := h_approx k le_rfl 0 le_rfl (by simp)
    rw [Nat.sub_self] at h2
    have htri : |f k 0| ≤ |fwdDiff1D k (f 0) 0| + |fwdDiff1D k (f 0) 0 - f k 0| := by
      calc |f k 0| = |(f k 0 - fwdDiff1D k (f 0) 0) + fwdDiff1D k (f 0) 0| := by ring_nf
        _ ≤ |f k 0 - fwdDiff1D k (f 0) 0| + |fwdDiff1D k (f 0) 0| := abs_add_le _ _
        _ = |fwdDiff1D k (f 0) 0| + |fwdDiff1D k (f 0) 0 - f k 0| := by rw [abs_sub_comm]; ring
    linarith
  let Mk : ℝ := (2 : ℝ) ^ k * M + (4 : ℝ) ^ k * ((k : ℝ) * B) + (k : ℝ) * B
  have h_fk_all : ∀ s ∈ Set.Icc (0 : ℝ) (k : ℝ), |f k s| ≤ Mk := by
    intro s hs
    have h1 := h_fk_Icc 0 s le_rfl hs.1 (by linarith [hs.2])
    rw [zero_add] at h1
    have htri : |f k s| ≤ |f k s - f k 0| + |f k 0| := by
      calc |f k s| = |(f k s - f k 0) + f k 0| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    dsimp only [Mk]
    linarith
  exact firstDeriv_bound_on_Icc k hk hM0 (by positivity) hf_bdd
    (fun j hj s _ ↦ hf_der j hj s) h_fk_all

private lemma uniformContinuousOn_ball_univ_of_isParabolicHolder {n : ℕ} {α M : ℝ}
    (hα0 : 0 < α) (hM0 : 0 ≤ M)
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu_hol : IsParabolicHolder n α (Metric.ball 0 1) Set.univ u)
    (hu_bdd : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ t : ℝ, |u x t| ≤ M) :
    UniformContinuousOn (Function.uncurry u)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ Set.univ) := by
  have hu_orig := hu_hol
  rw [IsParabolicHolder_def] at hu_hol
  split_ifs at hu_hol with h_half h_one
  · obtain ⟨C, hC0, hC⟩ := hu_hol
    rw [Metric.uniformContinuousOn_iff]
    intro δ hδ
    let C' : ℝ := C + 1
    let B : ℝ := (δ / (2 * C')) ^ (1 / (2 * α))
    have hB0 : 0 < B := Real.rpow_pos_of_pos (by positivity) _
    let η : ℝ := min (B / 2) (B ^ 2 / 4)
    have hη0 : 0 < η := lt_min (by positivity) (by positivity)
    refine ⟨η, hη0, fun p hp q hq hpq ↦ ?_⟩
    rw [Prod.dist_eq, max_lt_iff] at hpq
    rw [Real.dist_eq]
    have h_sum_lt : ‖p.1 - q.1‖ + Real.sqrt |p.2 - q.2| < B := by
      have h1 : ‖p.1 - q.1‖ < B / 2 := by
        have h_dist : ‖p.1 - q.1‖ < η := by simpa [dist_eq_norm] using hpq.1
        exact lt_of_lt_of_le h_dist (min_le_left _ _)
      have h2 : Real.sqrt |p.2 - q.2| < B / 2 := by
        rw [Real.sqrt_lt' (by positivity)]
        have h_dist : |p.2 - q.2| < η := by simpa [Real.dist_eq] using hpq.2
        have h_dist2 : |p.2 - q.2| < B ^ 2 / 4 := lt_of_lt_of_le h_dist (min_le_right _ _)
        linarith
      linarith
    have hpow_le : (‖p.1 - q.1‖ + Real.sqrt |p.2 - q.2|) ^ (2 * α) ≤ B ^ (2 * α) :=
      Real.rpow_le_rpow (by positivity) h_sum_lt.le (by positivity)
    have hBpow : B ^ (2 * α) = δ / (2 * C') := by
      dsimp only [B]
      rw [← Real.rpow_mul (by positivity)]
      have h2α : 2 * α ≠ 0 := by positivity
      rw [one_div_mul_cancel h2α, Real.rpow_one]
    calc |u p.1 p.2 - u q.1 q.2|
        ≤ C * (‖p.1 - q.1‖ + Real.sqrt |p.2 - q.2|) ^ (2 * α) :=
          hC p.1 hp.1 p.2 trivial q.1 hq.1 q.2 trivial
      _ ≤ C' * (δ / (2 * C')) :=
          mul_le_mul (by linarith) (hpow_le.trans_eq hBpow) (by positivity) (by positivity)
      _ = δ / 2 := by field_simp [(by positivity : C' ≠ 0)]
      _ < δ := half_lt_self hδ
  · obtain ⟨C, hC0, ht_hol, hdx_diff, hdx_hol, _⟩ := hu_hol
    have hdx_inner : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
        ∀ t : ℝ, ‖fderiv ℝ (fun z' ↦ u z' t) z‖ ≤ 8 * M + 4 * C := by
      intro z hz t
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      rcases eq_or_ne v 0 with rfl | hv
      · simp
      · have hv0 : 0 < ‖v‖ := norm_pos_iff.mpr hv
        have hz_norm : ‖z‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hz
        let w : EuclideanSpace ℝ (Fin n) := ((1 / 4 : ℝ) / ‖v‖) • v
        have hw_norm : ‖w‖ = 1 / 4 := by
          dsimp only [w]
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
            div_mul_cancel₀ _ hv0.ne']
        have hseg_in : ∀ s ∈ Set.Icc (0 : ℝ) 1,
            z + s • w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
          intro s hs
          rw [Metric.mem_ball, dist_zero_right]
          calc ‖z + s • w‖ ≤ ‖z‖ + ‖s • w‖ := norm_add_le _ _
            _ = ‖z‖ + |s| * ‖w‖ := by rw [norm_smul, Real.norm_eq_abs]
            _ ≤ ‖z‖ + 1 * (1 / 4) := by rw [abs_of_nonneg hs.1, hw_norm]; nlinarith [hs.2]
            _ < 1 := by linarith
        have h_mvt : |u (z + w) t - u z t - fderiv ℝ (fun z' ↦ u z' t) z w| ≤ C := by
          let g : ℝ → ℝ := fun s ↦ u (z + s • w) t - fderiv ℝ (fun z' ↦ u z' t) z (s • w)
          have hg_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
              HasDerivAt g
                ((fderiv ℝ (fun z' ↦ u z' t) (z + s • w) - fderiv ℝ (fun z' ↦ u z' t) z) w) s := by
            intro s hs
            have h1 : HasDerivAt (fun r : ℝ ↦ z + r • w) w s := by
              simpa using ((hasDerivAt_id s).smul_const w).const_add z
            have h2 : HasDerivAt (fun r : ℝ ↦ u (z + r • w) t)
                (fderiv ℝ (fun z' ↦ u z' t) (z + s • w) w) s := by
              convert (hdx_diff t trivial (z + s • w) (hseg_in s hs)).hasFDerivAt.comp_hasDerivAt
                s h1 using 1
              rfl
            have h3 : HasDerivAt (fun r : ℝ ↦ fderiv ℝ (fun z' ↦ u z' t) z (r • w))
                (fderiv ℝ (fun z' ↦ u z' t) z w) s := by
              have hlin : (fun r : ℝ ↦ fderiv ℝ (fun z' ↦ u z' t) z (r • w)) =
                  fun r ↦ r * fderiv ℝ (fun z' ↦ u z' t) z w := by
                ext r; rw [map_smul, smul_eq_mul]
              rw [hlin]
              simpa using (hasDerivAt_id s).mul_const (fderiv ℝ (fun z' ↦ u z' t) z w)
            exact h2.sub h3
          have hg_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1,
              ‖(fderiv ℝ (fun z' ↦ u z' t) (z + s • w) - fderiv ℝ (fun z' ↦ u z' t) z) w‖ ≤ C := by
            intro s hs
            calc ‖(fderiv ℝ (fun z' ↦ u z' t) (z + s • w) - fderiv ℝ (fun z' ↦ u z' t) z) w‖
                ≤ ‖fderiv ℝ (fun z' ↦ u z' t) (z + s • w) - fderiv ℝ (fun z' ↦ u z' t) z‖ * ‖w‖ :=
                  ContinuousLinearMap.le_opNorm _ _
              _ ≤ (C * ‖(z + s • w) - z‖ ^ (2 * α - 1)) * (1 / 4) := by
                  rw [hw_norm]
                  exact mul_le_mul_of_nonneg_right
                    (hdx_hol (z + s • w) (hseg_in s hs) z
                      (Metric.ball_subset_ball (by norm_num) hz) t trivial) (by positivity)
              _ ≤ (C * 1) * 1 := by
                  have hsub : (z + s • w) - z = s • w := by abel
                  rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1, hw_norm]
                  have hs4_nn : 0 ≤ s * (1 / 4 : ℝ) := mul_nonneg hs.1 (by positivity)
                  have hpow : (s * (1 / 4 : ℝ)) ^ (2 * α - 1) ≤ 1 :=
                    Real.rpow_le_one hs4_nn (by nlinarith [hs.2]) (by linarith)
                  have hp_nn : 0 ≤ (s * (1 / 4 : ℝ)) ^ (2 * α - 1) :=
                    Real.rpow_nonneg hs4_nn (2 * α - 1)
                  nlinarith [mul_nonneg hC0 hp_nn]
              _ = C := by ring
          have h_mvt0 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
            (fun s hs ↦ (hg_deriv s hs).hasDerivWithinAt) hg_bound (convex_Icc 0 1)
            (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
          have heq : u (z + w) t - u z t - fderiv ℝ (fun z' ↦ u z' t) z w =
              u (z + w) t - fderiv ℝ (fun z' ↦ u z' t) z w - u z t := by ring
          rw [heq]
          simpa [g, Real.norm_eq_abs, sub_zero] using h_mvt0
        have h_u_diff : |u (z + w) t - u z t| ≤ 2 * M := by
          have h1 := hu_bdd (z + w) (by simpa using hseg_in 1 (right_mem_Icc.mpr zero_le_one)) t
          have h2 := hu_bdd z (Metric.ball_subset_ball (by norm_num) hz) t
          have h3 := abs_sub (u (z + w) t) (u z t)
          linarith
        have h_fw : |fderiv ℝ (fun z' ↦ u z' t) z w| ≤ 2 * M + C := by
          have h1 := abs_sub (u (z + w) t - u z t)
            (u (z + w) t - u z t - fderiv ℝ (fun z' ↦ u z' t) z w)
          have h2 : (u (z + w) t - u z t) -
              (u (z + w) t - u z t - fderiv ℝ (fun z' ↦ u z' t) z w) =
              fderiv ℝ (fun z' ↦ u z' t) z w := by ring
          rw [h2] at h1
          linarith
        have h_fw_eq : fderiv ℝ (fun z' ↦ u z' t) z w =
            ((1 / 4 : ℝ) / ‖v‖) * fderiv ℝ (fun z' ↦ u z' t) z v := by
          dsimp only [w]; rw [map_smul, smul_eq_mul]
        rw [h_fw_eq, abs_mul, abs_of_pos (by positivity : 0 < (1 / 4 : ℝ) / ‖v‖)] at h_fw
        have h_fw2 : (1 / 4 : ℝ) * |fderiv ℝ (fun z' ↦ u z' t) z v| ≤ (2 * M + C) * ‖v‖ := by
          rw [div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv, div_le_iff₀ hv0] at h_fw
          exact h_fw
        have h4' : |fderiv ℝ (fun z' ↦ u z' t) z v| ≤ 4 * ((2 * M + C) * ‖v‖) := by linarith
        rw [Real.norm_eq_abs]
        linarith [show 4 * ((2 * M + C) * ‖v‖) = (8 * M + 4 * C) * ‖v‖ by ring]
    let L : ℝ := 8 * M + 5 * C + 1
    have hdx_all : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
        ∀ t : ℝ, ‖fderiv ℝ (fun z' ↦ u z' t) x‖ ≤ L := by
      intro x hx t
      have hx_norm : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx
      let z₀ : EuclideanSpace ℝ (Fin n) := (1 / 2 : ℝ) • x
      have hz₀_mem : z₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) := by
        rw [Metric.mem_ball, dist_zero_right]
        dsimp only [z₀]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
        linarith
      have hx_z₀ : ‖x - z₀‖ ≤ 1 := by
        have heq : x - z₀ = (1 / 2 : ℝ) • x := by dsimp only [z₀]; module
        rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
        linarith
      calc ‖fderiv ℝ (fun z' ↦ u z' t) x‖
          ≤ ‖fderiv ℝ (fun z' ↦ u z' t) z₀‖ +
              ‖fderiv ℝ (fun z' ↦ u z' t) x - fderiv ℝ (fun z' ↦ u z' t) z₀‖ :=
            norm_le_insert' _ _
        _ ≤ (8 * M + 4 * C) + C * ‖x - z₀‖ ^ (2 * α - 1) :=
            add_le_add (hdx_inner z₀ hz₀_mem t)
              (hdx_hol x hx z₀ (Metric.ball_subset_ball (by norm_num) hz₀_mem) t trivial)
        _ ≤ (8 * M + 4 * C) + C * 1 := by
            have hpow : ‖x - z₀‖ ^ (2 * α - 1) ≤ 1 :=
              Real.rpow_le_one (norm_nonneg _) hx_z₀ (by linarith)
            nlinarith [mul_nonneg hC0 (Real.rpow_nonneg (norm_nonneg (x - z₀)) (2 * α - 1))]
        _ ≤ L := by dsimp only [L]; linarith
    rw [Metric.uniformContinuousOn_iff]
    intro δ hδ
    let C' : ℝ := C + 1
    let η : ℝ := min (δ / (2 * L)) ((δ / (2 * C')) ^ (1 / α))
    have hη0 : 0 < η := lt_min (by positivity) (Real.rpow_pos_of_pos (by positivity) _)
    refine ⟨η, hη0, fun p hp q hq hpq ↦ ?_⟩
    rw [Prod.dist_eq, max_lt_iff] at hpq
    rw [Real.dist_eq]
    have h_space : |u p.1 p.2 - u q.1 p.2| ≤ L * ‖p.1 - q.1‖ := by
      have hconv : Convex ℝ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := convex_ball 0 1
      simpa [Real.norm_eq_abs, Real.dist_eq] using
        Convex.norm_image_sub_le_of_norm_fderiv_le
          (fun z hz ↦ hdx_diff p.2 trivial z hz)
          (fun z hz ↦ hdx_all z hz p.2) hconv hq.1 hp.1
    have h_time : |u q.1 p.2 - u q.1 q.2| ≤ C * |p.2 - q.2| ^ α :=
      ht_hol q.1 hq.1 p.2 trivial q.2 trivial
    have h_s1 : L * ‖p.1 - q.1‖ < δ / 2 := by
      have h_dist : ‖p.1 - q.1‖ < η := by simpa [dist_eq_norm] using hpq.1
      have hd1 : ‖p.1 - q.1‖ < δ / (2 * L) := lt_of_lt_of_le h_dist (min_le_left _ _)
      calc L * ‖p.1 - q.1‖ < L * (δ / (2 * L)) := mul_lt_mul_of_pos_left hd1 (by positivity)
        _ = δ / 2 := by field_simp [(by positivity : L ≠ 0)]
    have h_t1 : C * |p.2 - q.2| ^ α < δ / 2 := by
      have h_dist : |p.2 - q.2| < η := by simpa [Real.dist_eq] using hpq.2
      have hd2 : |p.2 - q.2| < (δ / (2 * C')) ^ (1 / α) := lt_of_lt_of_le h_dist (min_le_right _ _)
      have hpow : |p.2 - q.2| ^ α ≤ ((δ / (2 * C')) ^ (1 / α)) ^ α :=
        Real.rpow_le_rpow (abs_nonneg _) hd2.le hα0.le
      have hpow_eq : ((δ / (2 * C')) ^ (1 / α)) ^ α = δ / (2 * C') := by
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα0.ne', Real.rpow_one]
      have hC'_pos : 0 < δ / (2 * C') := by dsimp only [C']; positivity
      calc C * |p.2 - q.2| ^ α ≤ C * (δ / (2 * C')) :=
            mul_le_mul_of_nonneg_left (hpow.trans_eq hpow_eq) hC0
        _ < C' * (δ / (2 * C')) :=
            mul_lt_mul_of_pos_right (by dsimp only [C']; linarith) hC'_pos
        _ = δ / 2 := by field_simp [(by positivity : C' ≠ 0)]
    calc |u p.1 p.2 - u q.1 q.2|
        ≤ |u p.1 p.2 - u q.1 p.2| + |u q.1 p.2 - u q.1 q.2| := abs_sub_le _ _ _
      _ < δ / 2 + δ / 2 := add_lt_add (h_space.trans_lt h_s1) (h_time.trans_lt h_t1)
      _ = δ := add_halves δ
  · obtain ⟨_, hdx_diff, _, _, _⟩ := hu_hol
    have hα_gt1 : 1 < α := by linarith
    let m : ℕ := Nat.ceil α - 1
    have hm1 : 1 ≤ m := by
      have h1 : 1 < Nat.ceil α := Nat.one_lt_cast.mp (lt_of_lt_of_le hα_gt1 (Nat.le_ceil α))
      omega
    have hm_lt_α : (m : ℝ) < α := by
      have hm_eq : (m : ℝ) = (Nat.ceil α : ℝ) - 1 := by
        have h1 : 1 ≤ Nat.ceil α := by omega
        simp [m, Nat.cast_sub h1]
      have hceil_lt : (Nat.ceil α : ℝ) < α + 1 := Nat.ceil_lt_add_one hα0.le
      linarith
    have hβ_pos : 0 < α - (m : ℝ) := sub_pos.mpr hm_lt_α
    have hβ_le1 : α - (m : ℝ) ≤ 1 := by
      have hm_eq : (m : ℝ) = (Nat.ceil α : ℝ) - 1 := by
        have h1 : 1 ≤ Nat.ceil α := by omega
        simp [m, Nat.cast_sub h1]
      have hle := Nat.le_ceil α
      linarith
    -- Temporal derivative bound Lt
    obtain ⟨h_dt_hol, h_dt_der⟩ := iterTimeDeriv_props m hm_lt_α hu_orig
    have h_Bt_ex : ∃ Bt : ℝ, 0 ≤ Bt ∧
        ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ t : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) 1,
          |iterTimeDeriv m u x (t + s) - iterTimeDeriv m u x t| ≤ Bt := by
      have hg := h_dt_hol
      rw [IsParabolicHolder_def] at hg
      split_ifs at hg with hb1
      · obtain ⟨C, hC0, hC⟩ := hg
        refine ⟨C, hC0, fun x hx t s hs ↦ ?_⟩
        have h1 := hC x hx (t + s) trivial x hx t trivial
        simp only [sub_self, norm_zero, add_sub_cancel_left, zero_add] at h1
        have hpow : Real.sqrt |s| ^ (2 * (α - (m : ℝ))) ≤ 1 :=
          Real.rpow_le_one (Real.sqrt_nonneg _)
            (by rw [Real.sqrt_le_one, abs_of_nonneg hs.1]; exact hs.2) (by positivity)
        nlinarith [mul_nonneg hC0 (Real.rpow_nonneg (Real.sqrt_nonneg |s|) (2 * (α - (m : ℝ))))]
      · obtain ⟨C, hC0, hgt, _, _, _⟩ := hg
        refine ⟨C, hC0, fun x hx t s hs ↦ ?_⟩
        have h1 := hgt x hx (t + s) trivial t trivial
        simp only [add_sub_cancel_left] at h1
        have hpow : |s| ^ (α - (m : ℝ)) ≤ 1 :=
          Real.rpow_le_one (abs_nonneg _) (by rw [abs_of_nonneg hs.1]; exact hs.2) hβ_pos.le
        nlinarith [mul_nonneg hC0 (Real.rpow_nonneg (abs_nonneg s) (α - (m : ℝ)))]
    obtain ⟨Bt, hBt0, hBt⟩ := h_Bt_ex
    let Lt : ℝ :=
      topDerivBound m M ((2 : ℝ) ^ m * M + (4 : ℝ) ^ m * ((m : ℝ) * Bt) + (m : ℝ) * Bt)
    have hLt0 : 0 ≤ Lt := topDerivBound_nonneg m hM0 (by positivity)
    have h_dt_bound : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
        ∀ t : ℝ, |deriv (fun τ ↦ u x τ) t| ≤ Lt := by
      intro x hx t
      have h1 := deriv_bound_of_fwdDiff1D_Icc (k := m) hm1 hM0 hBt0
        (f := fun j s ↦ iterTimeDeriv j u x (t + s))
        (fun s _ ↦ hu_bdd x hx (t + s))
        (fun j hj s ↦ by
          convert (h_dt_der j hj x hx (t + s)).comp s ((hasDerivAt_id s).const_add t) using 1
          · rfl
          · ring)
        (fun s _ r hr _ ↦ by
          have heq : t + (s + r) = (t + s) + r := by ring
          rw [heq]; exact hBt x hx (t + s) r hr)
      simpa [iterTimeDeriv_def, Lt] using h1
    -- Spatial derivative bound Lx via finite-index downward induction on generalBasisDeriv
    let kx : ℕ := if α - (m : ℝ) ≤ 1 / 2 then 2 * m else 2 * m + 1
    have hkx2 : 2 ≤ kx := by dsimp only [kx]; split_ifs <;> omega
    have hkx_le_2m1 : kx ≤ 2 * m + 1 := by dsimp only [kx]; split_ifs <;> omega
    let h_step : ℝ := 1 / (2 * ((kx : ℝ) + 1))
    have hh_pos : 0 < h_step := by dsimp only [h_step]; positivity
    have hh_le1 : h_step ≤ 1 := by
      dsimp only [h_step]
      rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) kx]
    have h_all_diff : ∀ (d : ℕ), d < kx → ∀ (idx : Fin d → Fin n)
        (z : EuclideanSpace ℝ (Fin n)) (t : ℝ),
        z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 →
        DifferentiableAt ℝ (fun w ↦ generalBasisDeriv d idx u w t) z := by
      intro d hd idx z t hz
      rcases Nat.even_or_odd d with ⟨r, hr⟩ | ⟨r, hr⟩
      · have hr2 : d = 2 * r := by omega
        subst hr2
        have h_gt_half : ¬(α - (r : ℝ) ≤ 1 / 2) := by
          dsimp only [kx] at hd
          split_ifs at hd with h12
          · have hr_le : r + 1 ≤ m := by omega
            have hcast : ((r + 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hr_le
            push_cast at hcast; linarith
          · have hr_le : r ≤ m := by omega
            have hcast : (r : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hr_le
            linarith
        have hr_lt0 : (r : ℝ) < α := by linarith
        obtain ⟨h_ev_hol, _⟩ := iterEvenBasisDeriv_props r idx hr_lt0 hu_orig
        rw [IsParabolicHolder_def] at h_ev_hol
        simp only [h_gt_half, ↓reduceIte] at h_ev_hol
        by_cases h1_r : α - (r : ℝ) ≤ 1
        · simp only [h1_r, ↓reduceIte] at h_ev_hol
          obtain ⟨_, _, _, h_ev_diff, _, _⟩ := h_ev_hol
          have hd1 := h_ev_diff t trivial z hz
          convert hd1 using 1
          ext w; exact generalBasisDeriv_even r idx u w t
        · simp only [h1_r, ↓reduceIte] at h_ev_hol
          obtain ⟨_, h_ev_diff, _, _, _⟩ := h_ev_hol
          have hd1 := h_ev_diff t trivial z hz
          convert hd1 using 1
          ext w; exact generalBasisDeriv_even r idx u w t
      · have hr2 : d = 2 * r + 1 := by omega
        subst hr2
        have hr_lt : (r : ℝ) + 1 < α := by
          have hd_le_2m : 2 * r + 1 ≤ 2 * m := Nat.le_of_lt_succ (hd.trans_le hkx_le_2m1)
          have hr_le : r + 1 ≤ m := by omega
          have hcast : ((r + 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hr_le
          push_cast at hcast; linarith
        have hr_lt0 : (r : ℝ) < α := by linarith
        obtain ⟨_, hd_ex⟩ :=
          iterEvenBasisDeriv_props r (fun l ↦ idx ⟨l.1, by omega⟩) hr_lt0 hu_orig
        have hd2 := (hd_ex hr_lt).2 (idx ⟨2 * r, by omega⟩) z t hz
        convert hd2 using 1
        ext w; exact generalBasisDeriv_odd r idx u w t
    have h_case_even : α - (m : ℝ) ≤ 1 / 2 →
        ∃ B_top : ℝ, 0 ≤ B_top ∧
          ∀ (idx : Fin (2 * m) → Fin n) (x y : EuclideanSpace ℝ (Fin n)) (t : ℝ),
            x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 →
            y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 →
            |generalBasisDeriv (2 * m) idx u y t -
              generalBasisDeriv (2 * m) idx u x t| ≤ B_top := by
      intro h12
      have h_each : ∀ idx : Fin (2 * m) → Fin n, ∃ C_idx : ℝ, 0 ≤ C_idx ∧
          ∀ (x y : EuclideanSpace ℝ (Fin n)) (t : ℝ),
            x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 →
            y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 →
            |generalBasisDeriv (2 * m) idx u y t -
              generalBasisDeriv (2 * m) idx u x t| ≤ C_idx := by
        intro idx
        obtain ⟨hhol, _⟩ := iterEvenBasisDeriv_props m idx hm_lt_α hu_orig
        rw [IsParabolicHolder_def] at hhol
        simp only [h12, ↓reduceIte] at hhol
        obtain ⟨C, hC0, hC⟩ := hhol
        refine ⟨2 * C, by positivity, fun x y t hx hy ↦ ?_⟩
        rw [generalBasisDeriv_even, generalBasisDeriv_even]
        have h1 := hC y hy t trivial x hx t trivial
        simp only [sub_self, abs_zero, Real.sqrt_zero, add_zero] at h1
        have hy_norm : ‖y‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hy
        have hx_norm : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx
        have hyx : ‖y - x‖ ≤ 2 := by
          calc ‖y - x‖ ≤ ‖y‖ + ‖x‖ := norm_sub_le _ _
            _ ≤ 2 := by linarith
        have hpow : ‖y - x‖ ^ (2 * (α - (m : ℝ))) ≤ 2 ^ (2 * (α - (m : ℝ))) :=
          Real.rpow_le_rpow (norm_nonneg _) hyx (by positivity)
        have hpow2 : (2 : ℝ) ^ (2 * (α - (m : ℝ))) ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        rw [Real.rpow_one] at hpow2
        nlinarith [mul_nonneg hC0 (Real.rpow_nonneg (norm_nonneg (y - x)) (2 * (α - (m : ℝ))))]
      choose C_fn hC_fn0 hC_fn using h_each
      refine ⟨∑ idx : Fin (2 * m) → Fin n, C_fn idx,
        Finset.sum_nonneg fun idx _ ↦ hC_fn0 idx, fun idx x y t hx hy ↦ ?_⟩
      exact (hC_fn idx x y t hx hy).trans
        (Finset.single_le_sum (fun i _ ↦ hC_fn0 i) (Finset.mem_univ idx))
    have h_case_odd : ¬(α - (m : ℝ) ≤ 1 / 2) →
        ∃ B_top : ℝ, 0 ≤ B_top ∧
          ∀ (idx : Fin (2 * m + 1) → Fin n) (x y : EuclideanSpace ℝ (Fin n)) (t : ℝ),
            x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 →
            y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 →
            |generalBasisDeriv (2 * m + 1) idx u y t -
              generalBasisDeriv (2 * m + 1) idx u x t| ≤ B_top := by
      intro h12
      have h_each : ∀ idx : Fin (2 * m + 1) → Fin n, ∃ C_idx : ℝ, 0 ≤ C_idx ∧
          ∀ (x y : EuclideanSpace ℝ (Fin n)) (t : ℝ),
            x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 →
            y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 →
            |generalBasisDeriv (2 * m + 1) idx u y t -
              generalBasisDeriv (2 * m + 1) idx u x t| ≤ C_idx := by
        intro idx
        obtain ⟨hhol, _⟩ :=
          iterEvenBasisDeriv_props m (fun l ↦ idx ⟨l.1, by omega⟩) hm_lt_α hu_orig
        rw [IsParabolicHolder_def] at hhol
        simp only [h12, hβ_le1, ↓reduceIte] at hhol
        obtain ⟨C, hC0, _, _, hdx_h, _⟩ := hhol
        refine ⟨2 * C, by positivity, fun x y t hx hy ↦ ?_⟩
        rw [generalBasisDeriv_odd, generalBasisDeriv_odd]
        rw [iterOddBasisDeriv_def, iterOddBasisDeriv_def]
        have h1 := hdx_h y hy x hx t trivial
        have hle_op : |fderiv ℝ
              (fun z ↦ iterEvenBasisDeriv m (fun l ↦ idx ⟨l.1, by omega⟩) u z t) y
              (basisVec n (idx ⟨2 * m, by omega⟩)) -
            fderiv ℝ (fun z ↦ iterEvenBasisDeriv m (fun l ↦ idx ⟨l.1, by omega⟩) u z t) x
              (basisVec n (idx ⟨2 * m, by omega⟩))| ≤
            ‖fderiv ℝ (fun z ↦ iterEvenBasisDeriv m (fun l ↦ idx ⟨l.1, by omega⟩) u z t) y -
              fderiv ℝ (fun z ↦ iterEvenBasisDeriv m (fun l ↦ idx ⟨l.1, by omega⟩) u z t) x‖ *
              ‖basisVec n (idx ⟨2 * m, by omega⟩)‖ := by
          simpa [Real.norm_eq_abs] using
            (fderiv ℝ (fun z ↦ iterEvenBasisDeriv m (fun l ↦ idx ⟨l.1, by omega⟩) u z t) y -
              fderiv ℝ (fun z ↦ iterEvenBasisDeriv m (fun l ↦ idx ⟨l.1, by omega⟩) u z t) x
            ).le_opNorm (basisVec n (idx ⟨2 * m, by omega⟩))
        rw [norm_basisVec, mul_one] at hle_op
        have hy_norm : ‖y‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hy
        have hx_norm : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx
        have hyx : ‖y - x‖ ≤ 2 := by
          calc ‖y - x‖ ≤ ‖y‖ + ‖x‖ := norm_sub_le _ _
            _ ≤ 2 := by linarith
        have hpow : ‖y - x‖ ^ (2 * (α - (m : ℝ)) - 1) ≤ 2 ^ (2 * (α - (m : ℝ)) - 1) :=
          Real.rpow_le_rpow (norm_nonneg _) hyx (by linarith)
        have hpow2 : (2 : ℝ) ^ (2 * (α - (m : ℝ)) - 1) ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        rw [Real.rpow_one] at hpow2
        nlinarith [mul_nonneg hC0 (Real.rpow_nonneg (norm_nonneg (y - x)) (2 * (α - (m : ℝ)) - 1))]
      choose C_fn hC_fn0 hC_fn using h_each
      refine ⟨∑ idx : Fin (2 * m + 1) → Fin n, C_fn idx,
        Finset.sum_nonneg fun idx _ ↦ hC_fn0 idx, fun idx x y t hx hy ↦ ?_⟩
      exact (hC_fn idx x y t hx hy).trans
        (Finset.single_le_sum (fun i _ ↦ hC_fn0 i) (Finset.mem_univ idx))
    have h_top_osc : ∃ B_top : ℝ, 0 ≤ B_top ∧
        ∀ (idx : Fin kx → Fin n) (x y : EuclideanSpace ℝ (Fin n)) (t : ℝ),
          x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 →
          y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 →
          |generalBasisDeriv kx idx u y t - generalBasisDeriv kx idx u x t| ≤ B_top := by
      have h_elim : ∀ (p : Prop) [Decidable p] (a b : ℕ),
          (p → ∃ B : ℝ, 0 ≤ B ∧ ∀ (idx : Fin a → Fin n) (x y : EuclideanSpace ℝ (Fin n)) (t : ℝ),
            x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 →
            y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 →
            |generalBasisDeriv a idx u y t - generalBasisDeriv a idx u x t| ≤ B) →
          (¬p → ∃ B : ℝ, 0 ≤ B ∧ ∀ (idx : Fin b → Fin n) (x y : EuclideanSpace ℝ (Fin n)) (t : ℝ),
            x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 →
            y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 →
            |generalBasisDeriv b idx u y t - generalBasisDeriv b idx u x t| ≤ B) →
          ∃ B : ℝ, 0 ≤ B ∧
            ∀ (idx : Fin (if p then a else b) → Fin n) (x y : EuclideanSpace ℝ (Fin n)) (t : ℝ),
              x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 →
              y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 →
              |generalBasisDeriv (if p then a else b) idx u y t -
                generalBasisDeriv (if p then a else b) idx u x t| ≤ B := by
        intro p _ a b ha hb
        have h_ite : ∀ (q : ℕ), q = (if p then a else b) →
            ∃ B : ℝ, 0 ≤ B ∧
              ∀ (idx : Fin q → Fin n) (x y : EuclideanSpace ℝ (Fin n)) (t : ℝ),
                x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 →
                y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 →
                |generalBasisDeriv q idx u y t - generalBasisDeriv q idx u x t| ≤ B := by
          intro q hq
          by_cases hp : p
          · have hqa : q = a := hq.trans (ite_eq_left_iff.mpr fun h ↦ absurd hp h)
            subst hqa; exact ha hp
          · have hqb : q = b := hq.trans (ite_eq_right_iff.mpr fun h ↦ absurd h hp)
            subst hqb; exact hb hp
        exact h_ite (if p then a else b) rfl
      exact h_elim (α - (m : ℝ) ≤ 1 / 2) (2 * m) (2 * m + 1) h_case_even h_case_odd
    obtain ⟨B_top, hB_top0, hB_top⟩ := h_top_osc
    have h_down_bound : ∀ (rem : ℕ), rem < kx →
        ∃ M_rem : ℝ, 0 ≤ M_rem ∧
          ∀ (idx : Fin (kx - rem) → Fin n) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ),
            x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 →
            |generalBasisDeriv (kx - rem) idx u x t| ≤ M_rem := by
      intro rem
      induction rem with
      | zero =>
        intro _
        rw [Nat.sub_zero]
        let M₀_top : ℝ :=
          ((2 : ℝ) ^ kx * M + (5 : ℝ) ^ kx * h_step * B_top) / h_step ^ kx + B_top
        refine ⟨M₀_top, by positivity, fun idx x t hx ↦ ?_⟩
        have h_small_ball : ∀ z : EuclideanSpace ℝ (Fin n), ‖z‖ ≤ (kx : ℝ) * h_step →
            z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
          intro z hz
          rw [Metric.mem_ball, dist_zero_right]
          have h1 : (kx : ℝ) * h_step < 1 := by
            dsimp only [h_step]
            rw [mul_one_div, div_lt_one (by positivity)]
            linarith
          linarith
        have h_approx := mvdDiff_approx_zero (n := n) hh_pos hh_le1 hB_top0 kx idx t
          (fun j hj jdx z hz ↦ h_all_diff j hj jdx z t (h_small_ball z hz))
          (fun z hz ↦ hB_top idx 0 z t (Metric.mem_ball_self zero_lt_one) (h_small_ball z hz))
        have h_mvd_b := abs_mvdDiff_le (n := n) hM0 hh_pos.le kx idx (f := fun z ↦ u z t)
          (fun z hz ↦ hu_bdd z (h_small_ball z hz) t)
        have h0_le : |generalBasisDeriv kx idx u 0 t| ≤
            ((2 : ℝ) ^ kx * M + (5 : ℝ) ^ kx * h_step * B_top) / h_step ^ kx := by
          rw [le_div_iff₀ (pow_pos hh_pos kx), mul_comm]
          have htri : h_step ^ kx * |generalBasisDeriv kx idx u 0 t| ≤
              |mvdDiff kx idx h_step (fun z ↦ u z t) 0 -
                h_step ^ kx * generalBasisDeriv kx idx u 0 t| +
              |mvdDiff kx idx h_step (fun z ↦ u z t) 0| := by
            rw [← abs_of_pos (pow_pos hh_pos kx), ← abs_mul, abs_sub_comm,
              abs_of_pos (pow_pos hh_pos kx)]
            have heq : h_step ^ kx * generalBasisDeriv kx idx u 0 t =
                (h_step ^ kx * generalBasisDeriv kx idx u 0 t -
                  mvdDiff kx idx h_step (fun z ↦ u z t) 0) +
                mvdDiff kx idx h_step (fun z ↦ u z t) 0 := by ring
            conv_lhs => rw [heq]
            exact abs_add_le _ _
          linarith
        have h_osc_x := hB_top idx 0 x t (Metric.mem_ball_self zero_lt_one) hx
        have htri2 : |generalBasisDeriv kx idx u x t| ≤
            |generalBasisDeriv kx idx u x t - generalBasisDeriv kx idx u 0 t| +
            |generalBasisDeriv kx idx u 0 t| := by
          calc |generalBasisDeriv kx idx u x t| =
                |(generalBasisDeriv kx idx u x t - generalBasisDeriv kx idx u 0 t) +
                  generalBasisDeriv kx idx u 0 t| := by ring_nf
            _ ≤ _ := abs_add_le _ _
        dsimp only [M₀_top]
        linarith
      | succ rem ih =>
        intro hrem_lt
        obtain ⟨M_hi, hM_hi0, h_hi⟩ := ih (Nat.lt_of_succ_lt hrem_lt)
        set d : ℕ := kx - (rem + 1)
        have hd_succ : d + 1 = kx - rem := by omega
        have hd_lt_kx : d < kx := by omega
        let Osc_d : ℝ := (n : ℝ) * M_hi
        have h_osc_d : ∀ (idx : Fin d → Fin n) (x y : EuclideanSpace ℝ (Fin n)) (t : ℝ),
            x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 →
            y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 →
            |generalBasisDeriv d idx u y t - generalBasisDeriv d idx u x t| ≤ 2 * Osc_d := by
          intro idx x y t hx hy
          have h_fder_b : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
              ‖fderiv ℝ (fun w ↦ generalBasisDeriv d idx u w t) z‖ ≤ Osc_d := by
            intro z hz
            refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
            have hv_repr : v = ∑ i : Fin n, v.ofLp i • basisVec n i := by
              simpa [basisVec_def] using ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v).symm
            conv_lhs => rw [hv_repr]
            rw [map_sum, Real.norm_eq_abs]
            calc |∑ i : Fin n, fderiv ℝ (fun w ↦ generalBasisDeriv d idx u w t) z
                    (v.ofLp i • basisVec n i)|
                ≤ ∑ i : Fin n, |v.ofLp i *
                    fderiv ℝ (fun w ↦ generalBasisDeriv d idx u w t) z (basisVec n i)| := by
                  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
                  rw [map_smul, smul_eq_mul]
              _ ≤ ∑ i : Fin n, ‖v‖ * M_hi := by
                  refine Finset.sum_le_sum fun i _ ↦ ?_
                  rw [abs_mul]
                  have hi_b : |fderiv ℝ (fun w ↦ generalBasisDeriv d idx u w t) z (basisVec n i)| ≤
                      M_hi := by
                    have h1 := h_hi (hd_succ ▸ Fin.snoc idx i) z t hz
                    have h2 : generalBasisDeriv (kx - rem) (hd_succ ▸ Fin.snoc idx i) u z t =
                        fderiv ℝ (fun w ↦ generalBasisDeriv d idx u w t) z (basisVec n i) := by
                      have h_cast : ∀ (k : ℕ) (hk : d + 1 = k),
                          generalBasisDeriv k (hk ▸ Fin.snoc idx i) u z t =
                            generalBasisDeriv (d + 1) (Fin.snoc idx i) u z t := by
                        intro k hk; cases hk; rfl
                      rw [h_cast (kx - rem) hd_succ, generalBasisDeriv_succ_outer]
                      simp [Fin.snoc]
                    rwa [h2] at h1
                  exact mul_le_mul (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i)
                    hi_b (abs_nonneg _) (norm_nonneg _)
              _ = Osc_d * ‖v‖ := by
                  simp only [Osc_d, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                    nsmul_eq_mul]
                  ring
          have hy_norm : ‖y‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hy
          have hx_norm : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx
          have h_mvt0 :=
            (convex_ball (0 : EuclideanSpace ℝ (Fin n)) 1).norm_image_sub_le_of_norm_fderiv_le
              (fun z hz ↦ h_all_diff d hd_lt_kx idx z t hz) h_fder_b
              (Metric.mem_ball_self zero_lt_one) hy
          have h_mvt1 :=
            (convex_ball (0 : EuclideanSpace ℝ (Fin n)) 1).norm_image_sub_le_of_norm_fderiv_le
              (fun z hz ↦ h_all_diff d hd_lt_kx idx z t hz) h_fder_b
              (Metric.mem_ball_self zero_lt_one) hx
          simp only [Real.norm_eq_abs, sub_zero] at h_mvt0 h_mvt1
          have htri : |generalBasisDeriv d idx u y t - generalBasisDeriv d idx u x t| ≤
              |generalBasisDeriv d idx u y t - generalBasisDeriv d idx u 0 t| +
              |generalBasisDeriv d idx u x t - generalBasisDeriv d idx u 0 t| := by
            have heq : generalBasisDeriv d idx u y t - generalBasisDeriv d idx u x t =
                (generalBasisDeriv d idx u y t - generalBasisDeriv d idx u 0 t) -
                (generalBasisDeriv d idx u x t - generalBasisDeriv d idx u 0 t) := by ring
            rw [heq]; exact abs_sub _ _
          have hOsc_d0 : 0 ≤ Osc_d := by positivity
          nlinarith
        let M_d : ℝ :=
          ((2 : ℝ) ^ d * M + (5 : ℝ) ^ d * h_step * (2 * Osc_d)) / h_step ^ d + 2 * Osc_d
        refine ⟨M_d, by positivity, fun idx x t hx ↦ ?_⟩
        have h_small_ball : ∀ z : EuclideanSpace ℝ (Fin n), ‖z‖ ≤ (d : ℝ) * h_step →
            z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
          intro z hz
          rw [Metric.mem_ball, dist_zero_right]
          have h1 : (d : ℝ) * h_step < 1 := by
            dsimp only [h_step]
            rw [mul_one_div, div_lt_one (by positivity)]
            have : (d : ℝ) ≤ (kx : ℝ) := Nat.cast_le.mpr hd_lt_kx.le
            linarith
          linarith
        have h_approx := mvdDiff_approx_zero (n := n) hh_pos hh_le1 (by positivity : 0 ≤ 2 * Osc_d)
          d idx t
          (fun j hj jdx z hz ↦ h_all_diff j (hj.trans hd_lt_kx) jdx z t (h_small_ball z hz))
          (fun z hz ↦ h_osc_d idx 0 z t (Metric.mem_ball_self zero_lt_one) (h_small_ball z hz))
        have h_mvd_b := abs_mvdDiff_le (n := n) hM0 hh_pos.le d idx (f := fun z ↦ u z t)
          (fun z hz ↦ hu_bdd z (h_small_ball z hz) t)
        have h0_le : |generalBasisDeriv d idx u 0 t| ≤
            ((2 : ℝ) ^ d * M + (5 : ℝ) ^ d * h_step * (2 * Osc_d)) / h_step ^ d := by
          rw [le_div_iff₀ (pow_pos hh_pos d), mul_comm]
          have htri : h_step ^ d * |generalBasisDeriv d idx u 0 t| ≤
              |mvdDiff d idx h_step (fun z ↦ u z t) 0 -
                h_step ^ d * generalBasisDeriv d idx u 0 t| +
              |mvdDiff d idx h_step (fun z ↦ u z t) 0| := by
            rw [← abs_of_pos (pow_pos hh_pos d), ← abs_mul, abs_sub_comm,
              abs_of_pos (pow_pos hh_pos d)]
            have heq : h_step ^ d * generalBasisDeriv d idx u 0 t =
                (h_step ^ d * generalBasisDeriv d idx u 0 t -
                  mvdDiff d idx h_step (fun z ↦ u z t) 0) +
                mvdDiff d idx h_step (fun z ↦ u z t) 0 := by ring
            conv_lhs => rw [heq]
            exact abs_add_le _ _
          linarith
        have h_osc_x := h_osc_d idx 0 x t (Metric.mem_ball_self zero_lt_one) hx
        have htri2 : |generalBasisDeriv d idx u x t| ≤
            |generalBasisDeriv d idx u x t - generalBasisDeriv d idx u 0 t| +
            |generalBasisDeriv d idx u 0 t| := by
          calc |generalBasisDeriv d idx u x t| =
                |(generalBasisDeriv d idx u x t - generalBasisDeriv d idx u 0 t) +
                  generalBasisDeriv d idx u 0 t| := by ring_nf
            _ ≤ _ := abs_add_le _ _
        dsimp only [M_d]
        linarith
    obtain ⟨M₁, hM₁0, hM₁⟩ := h_down_bound (kx - 1) (by omega)
    have hkx_rem : kx - (kx - 1) = 1 := by omega
    let Lx : ℝ := (n : ℝ) * M₁ + 1
    have hLx0 : 0 < Lx := by positivity
    have hdx_all : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
        ∀ t : ℝ, ‖fderiv ℝ (fun z' ↦ u z' t) x‖ ≤ Lx := by
      intro x hx t
      refine ContinuousLinearMap.opNorm_le_bound _ hLx0.le fun v ↦ ?_
      have hv_repr : v = ∑ i : Fin n, v.ofLp i • basisVec n i := by
        simpa [basisVec_def] using ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v).symm
      conv_lhs => rw [hv_repr]
      rw [map_sum, Real.norm_eq_abs]
      calc |∑ i : Fin n, fderiv ℝ (fun z' ↦ u z' t) x (v.ofLp i • basisVec n i)|
          ≤ ∑ i : Fin n, |v.ofLp i * fderiv ℝ (fun z' ↦ u z' t) x (basisVec n i)| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
            rw [map_smul, smul_eq_mul]
        _ ≤ ∑ i : Fin n, ‖v‖ * M₁ := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [abs_mul]
            have hi_b : |fderiv ℝ (fun z' ↦ u z' t) x (basisVec n i)| ≤ M₁ := by
              let idx₁ : Fin (kx - (kx - 1)) → Fin n := fun _ ↦ i
              have h1 := hM₁ idx₁ x t hx
              have h_gen1 : ∀ (k : ℕ) (hk1 : k = 1) (jdx : Fin k → Fin n),
                  generalBasisDeriv k jdx u x t =
                    fderiv ℝ (fun z' ↦ u z' t) x (basisVec n (jdx ⟨0, by omega⟩)) := by
                rintro _ rfl jdx; rfl
              rw [h_gen1 (kx - (kx - 1)) hkx_rem idx₁] at h1
              exact h1
            exact mul_le_mul (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i)
              hi_b (abs_nonneg _) (norm_nonneg _)
        _ ≤ Lx * ‖v‖ := by
            simp only [Lx, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            nlinarith [norm_nonneg v]
    rw [Metric.uniformContinuousOn_iff]
    intro δ hδ
    let Lt' : ℝ := Lt + 1
    let η : ℝ := min (δ / (2 * Lx)) (δ / (2 * Lt'))
    have hη0 : 0 < η := lt_min (by positivity) (by positivity)
    refine ⟨η, hη0, fun p hp q hq hpq ↦ ?_⟩
    rw [Prod.dist_eq, max_lt_iff] at hpq
    rw [Real.dist_eq]
    have h_space : |u p.1 p.2 - u q.1 p.2| ≤ Lx * ‖p.1 - q.1‖ := by
      have hconv : Convex ℝ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := convex_ball 0 1
      simpa [Real.norm_eq_abs, Real.dist_eq] using
        Convex.norm_image_sub_le_of_norm_fderiv_le
          (fun z hz ↦ hdx_diff p.2 trivial z hz)
          (fun z hz ↦ hdx_all z hz p.2) hconv hq.1 hp.1
    have h_time : |u q.1 p.2 - u q.1 q.2| ≤ Lt * |p.2 - q.2| := by
      have h_mvt_t :=
        convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun τ _ ↦ (h_dt_der 0 (by omega) q.1 hq.1 τ).hasDerivWithinAt)
          (fun τ _ ↦ by rw [Real.norm_eq_abs]; exact h_dt_bound q.1 hq.1 τ)
          (mem_univ q.2) (mem_univ p.2)
      simpa [iterTimeDeriv_def, Real.norm_eq_abs, Real.dist_eq] using h_mvt_t
    have h_s1 : |u p.1 p.2 - u q.1 p.2| < δ / 2 := by
      have h_dist : ‖p.1 - q.1‖ < η := by simpa [dist_eq_norm] using hpq.1
      have hd1 : ‖p.1 - q.1‖ < δ / (2 * Lx) := lt_of_lt_of_le h_dist (min_le_left _ _)
      calc |u p.1 p.2 - u q.1 p.2| ≤ Lx * ‖p.1 - q.1‖ := h_space
        _ < Lx * (δ / (2 * Lx)) := mul_lt_mul_of_pos_left hd1 (by positivity)
        _ = δ / 2 := by field_simp [hLx0.ne']
    have h_t1 : |u q.1 p.2 - u q.1 q.2| < δ / 2 := by
      have h_dist : |p.2 - q.2| < η := by simpa [Real.dist_eq] using hpq.2
      have hd2 : |p.2 - q.2| < δ / (2 * Lt') := lt_of_lt_of_le h_dist (min_le_right _ _)
      calc |u q.1 p.2 - u q.1 q.2| ≤ Lt * |p.2 - q.2| := h_time
        _ ≤ Lt' * |p.2 - q.2| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ < Lt' * (δ / (2 * Lt')) := mul_lt_mul_of_pos_left hd2 (by positivity)
        _ = δ / 2 := by field_simp [(by positivity : Lt' ≠ 0)]
    calc |u p.1 p.2 - u q.1 q.2|
        ≤ |u p.1 p.2 - u q.1 p.2| + |u q.1 p.2 - u q.1 q.2| := abs_sub_le _ _ _
      _ < δ / 2 + δ / 2 := add_lt_add h_s1 h_t1
      _ = δ := add_halves δ

theorem exists_global_extension_of_ball {n : ℕ} {α M : ℝ}
    (hα0 : 0 < α) (hM0 : 0 ≤ M)
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu_hol : IsParabolicHolder n α (Metric.ball 0 1) Set.univ u)
    (hu_bdd : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ t : ℝ, |u x t| ≤ M) :
    ∃ v : EuclideanSpace ℝ (Fin n) × ℝ → ℝ,
      UniformContinuous v ∧
      (∀ p, |v p| ≤ M) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ t : ℝ, v (x, t) = u x t) := by
  have hu_unif_ball :=
    uniformContinuousOn_ball_univ_of_isParabolicHolder hα0 hM0 hu_hol hu_bdd
  rcases eq_or_ne n 0 with rfl | hn
  · have h_all : ∀ x : EuclideanSpace ℝ (Fin 0),
        x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 0)) 1 := by
      intro x
      rw [Metric.mem_ball, dist_zero_right]
      have : x = 0 := Subsingleton.elim x 0
      simp [this]
    refine ⟨Function.uncurry u, ?_, fun p ↦ hu_bdd p.1 (h_all p.1) p.2, fun x _ t ↦ rfl⟩
    rw [← uniformContinuousOn_univ]
    convert hu_unif_ball using 1
    ext p; simp [h_all p.1]
  · have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
      rw [← Module.finrank_pos_iff (R := ℝ)]
      simpa using Nat.pos_of_ne_zero hn
    let Bbar := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1
    let S_in : Set (Bbar × ℝ) := {p | (p.1 : EuclideanSpace ℝ (Fin n)) ∈ Metric.ball 0 1}
    have hS_dense : Dense S_in := by
      have hcb : closure (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) = Bbar :=
        closure_ball 0 one_ne_zero
      intro p
      have hp1 : (p.1 : EuclideanSpace ℝ (Fin n)) ∈ closure (Metric.ball 0 1) := by
        rw [hcb]; exact p.1.2
      rw [mem_closure_iff_seq_limit] at hp1 ⊢
      obtain ⟨xn, hxn_mem, hxn_lim⟩ := hp1
      refine ⟨fun k ↦ ⟨⟨xn k, Metric.ball_subset_closedBall (hxn_mem k)⟩, p.2⟩,
        fun k ↦ hxn_mem k, ?_⟩
      exact (tendsto_subtype_rng.mpr hxn_lim).prodMk_nhds tendsto_const_nhds
    let f_in : S_in → ℝ := fun p ↦ u (p.1.1 : EuclideanSpace ℝ (Fin n)) p.1.2
    have hf_in_unif : UniformContinuous f_in := by
      rw [Metric.uniformContinuous_iff]
      intro ε' hε'
      obtain ⟨δ, hδ0, hδ⟩ := Metric.uniformContinuousOn_iff.mp hu_unif_ball ε' hε'
      refine ⟨δ, hδ0, fun p q hpq ↦ ?_⟩
      rw [Subtype.dist_eq, Prod.dist_eq, max_lt_iff] at hpq
      refine hδ ((p.1.1 : EuclideanSpace ℝ (Fin n)), p.1.2) ⟨p.2, trivial⟩
        ((q.1.1 : EuclideanSpace ℝ (Fin n)), q.1.2) ⟨q.2, trivial⟩ ?_
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨hpq.1, hpq.2⟩
    let g_ext : Bbar × ℝ → ℝ := hS_dense.extend f_in
    have hg_ext_unif : UniformContinuous g_ext := hS_dense.uniformContinuous_extend hf_in_unif
    have hg_ext_eq : ∀ (x : EuclideanSpace ℝ (Fin n))
        (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) (t : ℝ),
        g_ext (⟨x, Metric.ball_subset_closedBall hx⟩, t) = u x t := by
      intro x hx t
      dsimp only [g_ext]
      simpa [f_in] using
        hS_dense.extend_of_ind hf_in_unif ⟨(⟨x, Metric.ball_subset_closedBall hx⟩, t), hx⟩
    have hg_ext_bdd : ∀ q : Bbar × ℝ, |g_ext q| ≤ M := by
      intro q
      have hspec := hS_dense.extend_spec hf_in_unif q
      have hne_bot : (Filter.comap ((↑) : S_in → Bbar × ℝ) (nhds q)).NeBot :=
        mem_closure_iff_comap_neBot.mp (hS_dense q)
      have hev : ∀ᶠ z : S_in in Filter.comap ((↑) : S_in → Bbar × ℝ) (nhds q),
          f_in z ∈ Set.Icc (-M) M :=
        Filter.Eventually.of_forall fun z ↦ abs_le.mp (hu_bdd z.1.1 z.2 z.1.2)
      exact abs_le.mpr (isClosed_Icc.mem_of_tendsto hspec hev)
    let ret : EuclideanSpace ℝ (Fin n) × ℝ → Bbar × ℝ :=
      fun p ↦ (⟨projBall p.1, by
        rw [Metric.mem_closedBall, dist_zero_right]; exact norm_projBall_le_one p.1⟩, p.2)
    have hret_unif : UniformContinuous ret := by
      rw [Metric.uniformContinuous_iff]
      intro δ hδ
      refine ⟨δ, hδ, fun p q hpq ↦ ?_⟩
      rw [Prod.dist_eq, max_lt_iff] at hpq ⊢
      refine ⟨?_, hpq.2⟩
      change dist (projBall p.1) (projBall q.1) < δ
      rw [dist_eq_norm] at hpq ⊢
      exact (norm_projBall_sub_le p.1 q.1).trans_lt hpq.1
    refine ⟨g_ext ∘ ret, hg_ext_unif.comp hret_unif, fun p ↦ hg_ext_bdd (ret p), ?_⟩
    intro x hx t
    have hx_le : ‖x‖ ≤ 1 := by
      rw [Metric.mem_ball, dist_zero_right] at hx; exact hx.le
    have hret_eq : ret (x, t) = (⟨x, Metric.ball_subset_closedBall hx⟩, t) := by
      ext <;> simp [ret, projBall_eq_self_of_norm_le_one hx_le]
    change g_ext (ret (x, t)) = u x t
    rw [hret_eq, hg_ext_eq x hx t]

end Papers.arxiv_2306_11554
