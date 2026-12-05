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

public import Papers.arxiv_2306_11554.RadialSymmetryHelpers

/-!
# Global Uniform Continuity from Unit-Ball Parabolic Hölder Regularity

Auxiliary uniform space-time continuity lemma for bounded parabolic-Hölder solutions on
$B_1(0) \times \mathbb{R}$ vanishing outside $B_1(0) \times \mathbb{R}$, used in Section 4.1 of
Lingwei Ma, Yahong Guo, and Zhenqiu Zhang, *Radial symmetry and Liouville
theorem for master equations* (`arXiv:2306.11554`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_11554

open MeasureTheory Metric Set Real Filter Topology

private lemma uniform_time_holder_unitBall {n : ℕ} :
    ∀ (k : ℕ) {α M L : ℝ}, 0 < α → Nat.floor α = k → 0 ≤ M → 0 < L →
      ∀ {w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ},
        IsParabolicHolder n α (Metric.ball 0 1) Set.univ w →
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ r : ℝ,
          ∃ r₁ ∈ Set.Ioo r (r + L), |w x r₁| ≤ M) →
        ∃ C_t : ℝ, 0 < C_t ∧
          ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ t τ : ℝ, |t - τ| ≤ 1 →
            |w x t - w x τ| ≤ C_t * |t - τ| ^ min α 1
  | 0, α, M, L, hα, hk, hM0, hL, w, hw_hol, _ => by
    have hα_lt1 : α < 1 := by
      by_contra hge; push Not at hge
      have h1 : 1 ≤ Nat.floor α := Nat.le_floor (by exact_mod_cast hge)
      omega
    rw [min_eq_left hα_lt1.le]
    rw [IsParabolicHolder_def] at hw_hol
    split_ifs at hw_hol with hhalf hle1
    · obtain ⟨C, hC0, hC⟩ := hw_hol
      refine ⟨max C 1, by positivity, fun x hx t τ _ ↦ ?_⟩
      have h1 := hC x hx t trivial x hx τ trivial
      simp only [sub_self, norm_zero, zero_add, Real.sqrt_eq_rpow] at h1
      rw [← Real.rpow_mul (abs_nonneg _), show (1 / 2 : ℝ) * (2 * α) = α by ring] at h1
      exact h1.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (abs_nonneg _) _))
    · obtain ⟨C, hC0, hCt, _, _, _⟩ := hw_hol
      refine ⟨max C 1, by positivity, fun x hx t τ _ ↦ ?_⟩
      exact (hCt x hx t trivial τ trivial).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (abs_nonneg _) _))
    · have h1 : 1 ≤ Nat.floor α := Nat.le_floor (by exact_mod_cast le_of_lt (not_le.mp hle1))
      omega
  | k + 1, α, M, L, hα, hk, hM0, hL, w, hw_hol, hw_loc => by
    have hα_ge1 : (1 : ℝ) ≤ α := by
      simpa using (Nat.le_floor_iff (n := 1) hα.le).mp (by omega)
    rw [min_eq_right hα_ge1]
    rcases eq_or_lt_of_le hα_ge1 with rfl | hα_gt
    · rw [IsParabolicHolder_def] at hw_hol
      split_ifs at hw_hol with hhalf
      · linarith
      · obtain ⟨C, hC0, hCt, _, _, _⟩ := hw_hol
        refine ⟨max C 1, by positivity, fun x hx t τ _ ↦ ?_⟩
        exact (hCt x hx t trivial τ trivial).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (abs_nonneg _) _))
    · rw [IsParabolicHolder_def] at hw_hol
      split_ifs at hw_hol with hhalf hle1
      · linarith
      · linarith
      obtain ⟨hDiff_t, _, _, hdt_holder, _⟩ := hw_hol
      have hk_sub : Nat.floor (α - 1) = k := by rw [Nat.floor_sub_one α, hk]; omega
      let g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun z r ↦ deriv (w z) r
      have hg_loc : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
          ∀ r : ℝ, ∃ r₃ ∈ Set.Ioo r (r + (2 * L + 1)), |g x r₃| ≤ 2 * M := by
        intro x hx r
        obtain ⟨r₁, hr₁, hr₁_le⟩ := hw_loc x hx r
        obtain ⟨r₂, hr₂, hr₂_le⟩ := hw_loc x hx (r + L + 1)
        have hr₁₂ : r₁ < r₂ := by linarith [hr₁.2, hr₂.1]
        obtain ⟨r₃, hr₃, hr₃_eq⟩ := exists_hasDerivAt_eq_slope (w x) (g x) hr₁₂
          (fun τ _ ↦ (hDiff_t x hx τ (Set.mem_univ τ)).continuousAt.continuousWithinAt)
          (fun τ _ ↦ (hDiff_t x hx τ (Set.mem_univ τ)).hasDerivAt)
        refine ⟨r₃, ⟨lt_trans hr₁.1 hr₃.1, lt_of_lt_of_le hr₃.2 (by linarith [hr₂.2])⟩, ?_⟩
        rw [hr₃_eq, abs_div, abs_of_pos (sub_pos.mpr hr₁₂)]
        have hden : (1 : ℝ) ≤ r₂ - r₁ := by linarith [hr₁.2, hr₂.1]
        have hnum : |w x r₂ - w x r₁| ≤ 2 * M := by
          rw [abs_le] at hr₁_le hr₂_le ⊢; exact ⟨by linarith, by linarith⟩
        exact (div_le_div_of_nonneg_right hnum zero_le_one).trans_eq (div_one _) |>.trans'
          (div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hden)
      obtain ⟨C_g, hCg0, hg_step⟩ :=
        uniform_time_holder_unitBall k (by linarith) hk_sub (by positivity) (by positivity)
          hdt_holder hg_loc
      let N : ℕ := Nat.ceil (2 * L + 1) + 1
      have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
      let M_dt : ℝ := 2 * M + (N : ℝ) * C_g + 1
      have hg_unif : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
          ∀ r₀ : ℝ, |g x r₀| ≤ M_dt := by
        intro x hx r₀
        obtain ⟨r₁, hr₁, hr₁_le⟩ := hg_loc x hx r₀
        let δ : ℝ := (r₁ - r₀) / (N : ℝ)
        have hδ0 : 0 < δ := div_pos (sub_pos.mpr hr₁.1) hN_pos
        have hδ1 : δ ≤ 1 := by
          rw [div_le_one hN_pos]
          have hceil : 2 * L + 1 ≤ (Nat.ceil (2 * L + 1) : ℝ) := Nat.le_ceil _
          dsimp only [N]; push_cast; linarith [hr₁.2]
        have htele : g x r₁ - g x r₀ =
            ∑ i ∈ Finset.range N, (g x (r₀ + ((i + 1 : ℕ) : ℝ) * δ) - g x (r₀ + (i : ℝ) * δ)) := by
          rw [Finset.sum_range_sub (fun i ↦ g x (r₀ + (i : ℝ) * δ))]
          have hN_end : r₀ + (N : ℝ) * δ = r₁ := by
            dsimp only [δ]; field_simp [hN_pos.ne']; ring
          simp [hN_end]
        have hsum_le : |g x r₁ - g x r₀| ≤ (N : ℝ) * C_g := by
          rw [htele]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          have hterm : ∀ i ∈ Finset.range N,
              |g x (r₀ + ((i + 1 : ℕ) : ℝ) * δ) - g x (r₀ + (i : ℝ) * δ)| ≤ C_g := by
            intro i _
            have hdiff_t : |(r₀ + ((i + 1 : ℕ) : ℝ) * δ) - (r₀ + (i : ℝ) * δ)| = δ := by
              have : (r₀ + ((i + 1 : ℕ) : ℝ) * δ) - (r₀ + (i : ℝ) * δ) = δ := by push_cast; ring
              rw [this, abs_of_pos hδ0]
            calc |g x (r₀ + ((i + 1 : ℕ) : ℝ) * δ) - g x (r₀ + (i : ℝ) * δ)|
                ≤ C_g * |(r₀ + ((i + 1 : ℕ) : ℝ) * δ) - (r₀ + (i : ℝ) * δ)| ^ min (α - 1) 1 :=
                  hg_step x hx _ _ (by rw [hdiff_t]; exact hδ1)
              _ = C_g * δ ^ min (α - 1) 1 := by rw [hdiff_t]
              _ ≤ C_g * 1 := mul_le_mul_of_nonneg_left
                  (Real.rpow_le_one hδ0.le hδ1 (le_min (by linarith) zero_le_one)) hCg0.le
              _ = C_g := mul_one _
          exact (Finset.sum_le_sum hterm).trans (by simp [nsmul_eq_mul])
        rw [abs_le] at hr₁_le hsum_le ⊢
        dsimp only [M_dt]
        exact ⟨by linarith, by linarith⟩
      refine ⟨M_dt, by positivity, fun x hx t τ _ ↦ ?_⟩
      have hmvt := (convex_univ).norm_image_sub_le_of_norm_deriv_le
        (fun r _ ↦ hDiff_t x hx r trivial)
        (fun r _ ↦ by rw [Real.norm_eq_abs]; exact hg_unif x hx r)
        (Set.mem_univ τ) (Set.mem_univ t)
      simpa only [Real.norm_eq_abs, Real.rpow_one] using hmvt

private noncomputable def iterDirDeriv {n : ℕ} :
    ∀ (m : ℕ), (Fin m → EuclideanSpace ℝ (Fin n)) →
      (EuclideanSpace ℝ (Fin n) → ℝ) → EuclideanSpace ℝ (Fin n) → ℝ
  | 0, _, f, x => f x
  | m + 1, vs, f, x =>
      fderiv ℝ (fun z ↦ iterDirDeriv m (Fin.tail vs) f z) x (vs 0)

private noncomputable def iterFwdDiff {n : ℕ} :
    ∀ (m : ℕ), (Fin m → EuclideanSpace ℝ (Fin n)) → ℝ →
      (EuclideanSpace ℝ (Fin n) → ℝ) → EuclideanSpace ℝ (Fin n) → ℝ
  | 0, _, _, f, x => f x
  | m + 1, vs, h, f, x =>
      (iterFwdDiff m (Fin.init vs) h f (x + h • vs (Fin.last m)) -
        iterFwdDiff m (Fin.init vs) h f x) / h

private lemma iterDirDeriv_succ_last {n : ℕ} :
    ∀ (m : ℕ) (vs : Fin (m + 1) → EuclideanSpace ℝ (Fin n))
      (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)),
      iterDirDeriv (m + 1) vs f x =
        iterDirDeriv m (Fin.init vs) (fun z ↦ fderiv ℝ f z (vs (Fin.last m))) x
  | 0, vs, f, x => by
    simp [iterDirDeriv, Fin.last]
  | m + 1, vs, f, x => by
    have heq : (fun z ↦ iterDirDeriv (m + 1) (Fin.tail vs) f z) =
        fun z ↦ iterDirDeriv m (Fin.init (Fin.tail vs))
          (fun w ↦ fderiv ℝ f w (vs (Fin.last (m + 1)))) z := by
      ext z
      exact iterDirDeriv_succ_last m (Fin.tail vs) f z
    have hinit : Fin.tail (Fin.init vs) = Fin.init (Fin.tail vs) := by
      ext i; rfl
    change fderiv ℝ (fun z ↦ iterDirDeriv (m + 1) (Fin.tail vs) f z) x (vs 0) =
      fderiv ℝ (fun z ↦ iterDirDeriv m (Fin.tail (Fin.init vs))
        (fun w ↦ fderiv ℝ f w (vs (Fin.last (m + 1)))) z) x (Fin.init vs 0)
    rw [heq, hinit]
    rfl

private lemma hasDerivAt_iterFwdDiff_line {n : ℕ} :
    ∀ (m : ℕ) (vs : Fin m → EuclideanSpace ℝ (Fin n)) {h : ℝ}, 0 < h →
      ∀ {f : EuclideanSpace ℝ (Fin n) → ℝ},
        DifferentiableOn ℝ f (Metric.ball 0 1) →
        (∀ i : Fin m, ‖vs i‖ ≤ 1) →
        ∀ {x e : EuclideanSpace ℝ (Fin n)} {θ : ℝ},
          ‖x + θ • e‖ + (m : ℝ) * h < 1 →
      HasDerivAt (fun r : ℝ ↦ iterFwdDiff m vs h f (x + r • e))
        (iterFwdDiff m vs h (fun z ↦ fderiv ℝ f z e) (x + θ • e)) θ
  | 0, _, _, _, _, hf_diff, _, x, e, θ, hxθ => by
    simp only [Nat.cast_zero, zero_mul, add_zero] at hxθ
    have hm : x + θ • e ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      simpa [Metric.mem_ball, dist_zero_right] using hxθ
    have hd := ((hf_diff _ hm).differentiableAt (Metric.isOpen_ball.mem_nhds hm)).hasFDerivAt
    simpa [iterFwdDiff, Function.comp_def] using
      hd.comp_hasDerivAt θ (((hasDerivAt_id θ).smul_const e).const_add x)
  | m + 1, vs, h, hh0, f, hf_diff, hvs, x, e, θ, hxθ => by
    have hx0 : ‖x + θ • e‖ + (m : ℝ) * h < 1 := by
      push_cast at hxθ; nlinarith [hh0]
    have hx1 : ‖(x + h • vs (Fin.last m)) + θ • e‖ + (m : ℝ) * h < 1 := by
      push_cast at hxθ
      have h1 : ‖(x + h • vs (Fin.last m)) + θ • e‖ ≤ ‖x + θ • e‖ + h := by
        have heq : (x + h • vs (Fin.last m)) + θ • e = (x + θ • e) + h • vs (Fin.last m) := by abel
        rw [heq]
        calc ‖(x + θ • e) + h • vs (Fin.last m)‖
            ≤ ‖x + θ • e‖ + |h| * ‖vs (Fin.last m)‖ := by
              simpa [norm_smul] using norm_add_le (x + θ • e) (h • vs (Fin.last m))
          _ ≤ ‖x + θ • e‖ + h * 1 := by
              rw [abs_of_pos hh0]; gcongr; exact hvs (Fin.last m)
          _ = ‖x + θ • e‖ + h := by ring
      linarith
    have hd1 := hasDerivAt_iterFwdDiff_line m (Fin.init vs) hh0 hf_diff
      (fun i ↦ hvs (Fin.castSucc i)) (x := x + h • vs (Fin.last m)) (e := e) (θ := θ) hx1
    have hd0 := hasDerivAt_iterFwdDiff_line m (Fin.init vs) hh0 hf_diff
      (fun i ↦ hvs (Fin.castSucc i)) (x := x) (e := e) (θ := θ) hx0
    have heq_fn :
        (fun r : ℝ ↦ (iterFwdDiff m (Fin.init vs) h f ((x + r • e) + h • vs (Fin.last m)) -
          iterFwdDiff m (Fin.init vs) h f (x + r • e)) / h) =
        fun r : ℝ ↦ (iterFwdDiff m (Fin.init vs) h f ((x + h • vs (Fin.last m)) + r • e) -
          iterFwdDiff m (Fin.init vs) h f (x + r • e)) / h := by
      ext r; congr 2; abel_nf
    have heq2 : (x + θ • e) + h • vs (Fin.last m) = (x + h • vs (Fin.last m)) + θ • e := by abel_nf
    simp only [iterFwdDiff]
    rw [heq_fn, heq2]
    exact (hd1.sub hd0).div_const h

private lemma abs_iterFwdDiff_le {n : ℕ} :
    ∀ (m : ℕ) (vs : Fin m → EuclideanSpace ℝ (Fin n)) {h M : ℝ},
      0 < h → 0 ≤ M →
      ∀ {f : EuclideanSpace ℝ (Fin n) → ℝ},
        (∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, |f y| ≤ M) →
        (∀ i : Fin m, ‖vs i‖ ≤ 1) →
        ∀ {x : EuclideanSpace ℝ (Fin n)}, ‖x‖ + (m : ℝ) * h < 1 →
        |iterFwdDiff m vs h f x| ≤ (2 / h) ^ m * M
  | 0, _, _, _, _, _, f, hf, _, x, hx => by
    simp only [Nat.cast_zero, zero_mul, add_zero] at hx
    simpa [iterFwdDiff, pow_zero, one_mul] using
      hf x (by simpa [Metric.mem_ball, dist_zero_right] using hx)
  | m + 1, vs, h, M, hh0, hM0, f, hf, hvs, x, hx => by
    have hx0 : ‖x‖ + (m : ℝ) * h < 1 := by push_cast at hx; nlinarith [hh0]
    have hx1 : ‖x + h • vs (Fin.last m)‖ + (m : ℝ) * h < 1 := by
      push_cast at hx
      have h1 : ‖x + h • vs (Fin.last m)‖ ≤ ‖x‖ + h := by
        calc ‖x + h • vs (Fin.last m)‖
            ≤ ‖x‖ + |h| * ‖vs (Fin.last m)‖ := by
              simpa [norm_smul] using norm_add_le x (h • vs (Fin.last m))
          _ ≤ ‖x‖ + h * 1 := by rw [abs_of_pos hh0]; gcongr; exact hvs (Fin.last m)
          _ = ‖x‖ + h := by ring
      linarith
    have hb1 := abs_iterFwdDiff_le m (Fin.init vs) hh0 hM0 hf (fun i ↦ hvs (Fin.castSucc i)) hx1
    have hb0 := abs_iterFwdDiff_le m (Fin.init vs) hh0 hM0 hf (fun i ↦ hvs (Fin.castSucc i)) hx0
    simp only [iterFwdDiff, abs_div, abs_of_pos hh0]
    rw [abs_le] at hb1 hb0
    have hnum : |iterFwdDiff m (Fin.init vs) h f (x + h • vs (Fin.last m)) -
        iterFwdDiff m (Fin.init vs) h f x| ≤ 2 * ((2 / h) ^ m * M) :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    calc |iterFwdDiff m (Fin.init vs) h f (x + h • vs (Fin.last m)) -
            iterFwdDiff m (Fin.init vs) h f x| / h
        ≤ (2 * ((2 / h) ^ m * M)) / h := div_le_div_of_nonneg_right hnum hh0.le
      _ = (2 / h) ^ (m + 1) * M := by rw [pow_succ']; ring

private lemma exists_iterDirDeriv_eq_iterFwdDiff {n : ℕ} :
    ∀ (m : ℕ) (vs : Fin m → EuclideanSpace ℝ (Fin n)) {h : ℝ}, 0 < h →
      ∀ {f : EuclideanSpace ℝ (Fin n) → ℝ},
        (∀ (j : ℕ), j < m → ∀ (ws : Fin j → EuclideanSpace ℝ (Fin n)),
          DifferentiableOn ℝ (iterDirDeriv j ws f) (Metric.ball 0 1)) →
        (∀ i : Fin m, ‖vs i‖ ≤ 1) →
        ∀ {x : EuclideanSpace ℝ (Fin n)}, ‖x‖ + (m : ℝ) * h < 1 →
        ∃ z_mid ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
          ‖z_mid - x‖ ≤ (m : ℝ) * h ∧ iterDirDeriv m vs f z_mid = iterFwdDiff m vs h f x
  | 0, _, _, _, _, _, _, x, hx => by
    simp only [Nat.cast_zero, zero_mul, add_zero] at hx
    exact ⟨x, by simpa [Metric.mem_ball, dist_zero_right] using hx,
      by simp [iterDirDeriv, iterFwdDiff]⟩
  | m + 1, vs, h, hh0, f, hDiff, hvs, x, hx => by
    have hseg : ∀ θ ∈ Set.Icc (0 : ℝ) h,
        ‖x + θ • vs (Fin.last m)‖ + (m : ℝ) * h < 1 := by
      intro θ hθ
      push_cast at hx
      calc ‖x + θ • vs (Fin.last m)‖ + (m : ℝ) * h
          ≤ ‖x‖ + |θ| * ‖vs (Fin.last m)‖ + (m : ℝ) * h := by
            gcongr; simpa [norm_smul] using norm_add_le x (θ • vs (Fin.last m))
        _ ≤ ‖x‖ + h * 1 + (m : ℝ) * h := by
            rw [abs_of_nonneg hθ.1]
            gcongr
            · exact hθ.2
            · exact hvs (Fin.last m)
        _ < 1 := by linarith
    have hf_diff0 : DifferentiableOn ℝ f (Metric.ball 0 1) :=
      hDiff 0 (Nat.zero_lt_succ m) Fin.elim0
    obtain ⟨θ₀, hθ₀, hθ₀_eq⟩ := exists_hasDerivAt_eq_slope
      (fun r : ℝ ↦ iterFwdDiff m (Fin.init vs) h f (x + r • vs (Fin.last m)))
      (fun θ : ℝ ↦ iterFwdDiff m (Fin.init vs) h
        (fun z ↦ fderiv ℝ f z (vs (Fin.last m))) (x + θ • vs (Fin.last m)))
      hh0
      (fun θ hθ ↦ (hasDerivAt_iterFwdDiff_line m (Fin.init vs) hh0 hf_diff0
        (fun i ↦ hvs (Fin.castSucc i)) (hseg θ hθ)).continuousAt.continuousWithinAt)
      (fun θ hθ ↦ hasDerivAt_iterFwdDiff_line m (Fin.init vs) hh0 hf_diff0
        (fun i ↦ hvs (Fin.castSucc i)) (hseg θ ⟨hθ.1.le, hθ.2.le⟩))
    rw [zero_smul, add_zero, sub_zero] at hθ₀_eq
    have hg_diff : ∀ (j : ℕ) (hj : j < m) (ws : Fin j → EuclideanSpace ℝ (Fin n)),
        DifferentiableOn ℝ (iterDirDeriv j ws (fun z ↦ fderiv ℝ f z (vs (Fin.last m))))
          (Metric.ball 0 1) := by
      intro j hj ws
      have heq : iterDirDeriv j ws (fun z ↦ fderiv ℝ f z (vs (Fin.last m))) =
          iterDirDeriv (j + 1) (Fin.snoc ws (vs (Fin.last m))) f := by
        ext z; rw [iterDirDeriv_succ_last]; simp
      rw [heq]
      exact hDiff (j + 1) (Nat.succ_lt_succ hj) _
    obtain ⟨z_mid, hz_mid, hz_near, hz_eq⟩ := exists_iterDirDeriv_eq_iterFwdDiff m (Fin.init vs)
      hh0 hg_diff (fun i ↦ hvs (Fin.castSucc i)) (hseg θ₀ ⟨hθ₀.1.le, hθ₀.2.le⟩)
    refine ⟨z_mid, hz_mid, ?_, ?_⟩
    · calc ‖z_mid - x‖ ≤ ‖z_mid - (x + θ₀ • vs (Fin.last m))‖ + ‖θ₀ • vs (Fin.last m)‖ := by
              have : z_mid - x = (z_mid - (x + θ₀ • vs (Fin.last m))) + θ₀ • vs (Fin.last m) := by
                abel
              rw [this]; exact norm_add_le _ _
        _ ≤ (m : ℝ) * h + |θ₀| * ‖vs (Fin.last m)‖ := by rw [norm_smul, Real.norm_eq_abs]; gcongr
        _ ≤ (m : ℝ) * h + h * 1 := by
            rw [abs_of_pos hθ₀.1]
            gcongr
            · exact hθ₀.2.le
            · exact hvs (Fin.last m)
        _ = ((m + 1 : ℕ) : ℝ) * h := by push_cast; ring
    · rw [iterDirDeriv_succ_last, hz_eq, hθ₀_eq]
      rfl

private lemma uniform_sup_mid_unitBall {n : ℕ} (hn : n ≠ 0) {α M : ℝ}
    (hα_lo : 1 / 2 < α) (hα_hi : α ≤ 1) (hM0 : 0 ≤ M)
    {w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hw_hol : IsParabolicHolder n α (Metric.ball 0 1) Set.univ w)
    (hw_loc : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2), ∀ t : ℝ,
      ∃ z_mid ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
        ‖z_mid - y‖ ≤ 1 / (16 * ((n : ℝ) + 1)) ∧ |w z_mid t| ≤ M) :
    (∃ M_sup ≥ 0, ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ t : ℝ, |w x t| ≤ M_sup) ∧
    (∃ M_dx ≥ 0, ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ t : ℝ,
      ‖fderiv ℝ (fun z ↦ w z t) x‖ ≤ M_dx) := by
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  rw [IsParabolicHolder_def] at hw_hol
  split_ifs at hw_hol with hhalf
  · linarith
  · obtain ⟨C, hC0, _, hDiff, hDx, _⟩ := hw_hol
    let b := EuclideanSpace.basisFun (Fin n) ℝ
    have hM0_bound : ∀ t : ℝ, ∀ m : Fin n,
        |fderiv ℝ (fun z ↦ w z t) 0 (b m)| ≤ 8 * (2 * M + 4 * C) := by
      intro t
      let vals : Fin n → ℝ := fun m ↦ |fderiv ℝ (fun z ↦ w z t) 0 (b m)|
      let M₀ : ℝ := Finset.univ.sup' Finset.univ_nonempty vals
      have hM₀_nonneg : 0 ≤ M₀ := by
        obtain ⟨m₀⟩ := (inferInstance : Nonempty (Fin n))
        exact (abs_nonneg _).trans (Finset.le_sup' vals (Finset.mem_univ m₀))
      have h_each : ∀ m : Fin n,
          (1 / 4 : ℝ) * vals m ≤ 2 * M + 4 * C + (1 / 8 : ℝ) * M₀ := by
        intro m
        obtain ⟨z₀, hz₀, hz₀_near, hz₀_le⟩ := hw_loc 0 (Metric.mem_ball_self (by norm_num)) t
        rw [sub_zero] at hz₀_near
        let ym : EuclideanSpace ℝ (Fin n) := (1 / 4 : ℝ) • b m
        have hym_ball : ym ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) := by
          rw [Metric.mem_ball, dist_zero_right]
          dsimp only [ym]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
          simp [b]; norm_num
        obtain ⟨zm, hzm, hzm_near, hzm_le⟩ := hw_loc ym hym_ball t
        have hdiff_pts_le2 : ‖zm - z₀‖ ≤ 2 := by
          have h1 : ‖zm‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hzm
          have h2 : ‖z₀‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz₀
          calc ‖zm - z₀‖ ≤ ‖zm‖ + ‖z₀‖ := norm_sub_le _ _
            _ ≤ 2 := by linarith
        have hderiv_seg : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
            HasDerivAt (fun r : ℝ ↦ w ((1 - r) • z₀ + r • zm) t)
              (fderiv ℝ (fun z ↦ w z t) ((1 - θ) • z₀ + θ • zm) (zm - z₀)) θ := by
          intro θ hθ
          have hmem_seg : (1 - θ) • z₀ + θ • zm ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 :=
            (convex_ball (0 : EuclideanSpace ℝ (Fin n)) 1) hz₀ hzm
              (by linarith [hθ.2]) hθ.1 (by ring)
          have hd := (hDiff t trivial _ hmem_seg).hasFDerivAt
          have hc : HasDerivAt (fun r : ℝ ↦ (1 - r) • z₀ + r • zm) (zm - z₀) θ := by
            have h1 := ((hasDerivAt_const θ (1 : ℝ)).sub (hasDerivAt_id θ)).smul_const z₀
            have h2 := (hasDerivAt_id θ).smul_const zm
            have h12 := h1.add h2
            simp only [Pi.sub_apply, id_eq] at h12
            convert h12 using 1
            module
          exact hd.comp_hasDerivAt θ hc
        obtain ⟨θ_m, hθ_m, hθ_m_eq⟩ := exists_hasDerivAt_eq_slope
          (fun r : ℝ ↦ w ((1 - r) • z₀ + r • zm) t)
          (fun θ : ℝ ↦ fderiv ℝ (fun z ↦ w z t) ((1 - θ) • z₀ + θ • zm) (zm - z₀))
          zero_lt_one
          (fun θ hθ ↦ (hderiv_seg θ hθ).continuousAt.continuousWithinAt)
          (fun θ hθ ↦ hderiv_seg θ ⟨hθ.1.le, hθ.2.le⟩)
        simp only [sub_zero, sub_self, zero_smul, one_smul, div_one, zero_add, add_zero] at hθ_m_eq
        let p_m : EuclideanSpace ℝ (Fin n) := (1 - θ_m) • z₀ + θ_m • zm
        have hpm_ball : p_m ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 :=
          (convex_ball (0 : EuclideanSpace ℝ (Fin n)) 1) hz₀ hzm
            (by linarith [hθ_m.2]) hθ_m.1.le (by ring)
        have hpm_norm : ‖p_m‖ ≤ 1 := by
          have h1 : ‖p_m‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hpm_ball
          exact h1.le
        have hdf_diff :
            |fderiv ℝ (fun z ↦ w z t) p_m (zm - z₀) - fderiv ℝ (fun z ↦ w z t) 0 (zm - z₀)| ≤
              4 * C := by
          calc |fderiv ℝ (fun z ↦ w z t) p_m (zm - z₀) - fderiv ℝ (fun z ↦ w z t) 0 (zm - z₀)|
              = ‖(fderiv ℝ (fun z ↦ w z t) p_m - fderiv ℝ (fun z ↦ w z t) 0) (zm - z₀)‖ := by
                  rw [Real.norm_eq_abs]; rfl
            _ ≤ ‖fderiv ℝ (fun z ↦ w z t) p_m - fderiv ℝ (fun z ↦ w z t) 0‖ * ‖zm - z₀‖ :=
                  ContinuousLinearMap.le_opNorm _ _
            _ ≤ (C * ‖p_m - 0‖ ^ (2 * α - 1)) * 2 := by
                  have h1 := hDx p_m hpm_ball 0 (Metric.mem_ball_self zero_lt_one) t trivial
                  gcongr
            _ ≤ (C * 1 ^ (2 * α - 1)) * 2 := by
                  rw [sub_zero]
                  have hp_pow : ‖p_m‖ ^ (2 * α - 1) ≤ (1 : ℝ) ^ (2 * α - 1) :=
                    Real.rpow_le_rpow (norm_nonneg _) hpm_norm (by linarith)
                  gcongr
            _ = 2 * C := by simp; ring
            _ ≤ 4 * C := by linarith [hC0]
        rw [abs_le] at hz₀_le hzm_le hdf_diff
        have hdf0_zm_z₀ : |fderiv ℝ (fun z ↦ w z t) 0 (zm - z₀)| ≤ 2 * M + 4 * C := by
          rw [abs_le]; constructor <;>
            linarith [hz₀_le.1, hz₀_le.2, hzm_le.1, hzm_le.2, hdf_diff.1, hdf_diff.2]
        let r_m : EuclideanSpace ℝ (Fin n) := (zm - ym) - z₀
        have hrm_norm : ‖r_m‖ ≤ 1 / (8 * ((n : ℝ) + 1)) := by
          dsimp only [r_m]
          calc ‖(zm - ym) - z₀‖ ≤ ‖zm - ym‖ + ‖z₀‖ := norm_sub_le _ _
            _ ≤ 1 / (16 * ((n : ℝ) + 1)) + 1 / (16 * ((n : ℝ) + 1)) :=
                add_le_add hzm_near hz₀_near
            _ = 1 / (8 * ((n : ℝ) + 1)) := by field_simp; ring
        have hdf0_rm : |fderiv ℝ (fun z ↦ w z t) 0 r_m| ≤ (1 / 8 : ℝ) * M₀ := by
          have hdecomp : r_m = ∑ j : Fin n, r_m j • b j := (b.sum_repr r_m).symm
          have hmap : fderiv ℝ (fun z ↦ w z t) 0 r_m =
              ∑ j : Fin n, r_m j * fderiv ℝ (fun z ↦ w z t) 0 (b j) := by
            conv_lhs => rw [hdecomp, map_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [map_smul, smul_eq_mul]
          rw [hmap]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          have hterm : ∀ j ∈ Finset.univ,
              |r_m j * fderiv ℝ (fun z ↦ w z t) 0 (b j)| ≤ ‖r_m‖ * M₀ := by
            intro j hj
            rw [abs_mul]
            have hcoord : |r_m j| ≤ ‖r_m‖ := by
              simpa [Real.norm_eq_abs] using PiLp.norm_apply_le r_m j
            have hval : |fderiv ℝ (fun z ↦ w z t) 0 (b j)| ≤ M₀ := Finset.le_sup' vals hj
            exact mul_le_mul hcoord hval (abs_nonneg _) (norm_nonneg _)
          calc ∑ j ∈ Finset.univ, |r_m j * fderiv ℝ (fun z ↦ w z t) 0 (b j)|
              ≤ ∑ _j ∈ (Finset.univ : Finset (Fin n)), ‖r_m‖ * M₀ := Finset.sum_le_sum hterm
            _ = (n : ℝ) * (‖r_m‖ * M₀) := by simp
            _ ≤ (n : ℝ) * ((1 / (8 * ((n : ℝ) + 1))) * M₀) := by gcongr
            _ = ((n : ℝ) / (8 * ((n : ℝ) + 1))) * M₀ := by ring
            _ ≤ (1 / 8 : ℝ) * M₀ := by
                  have hfrac : (n : ℝ) / (8 * ((n : ℝ) + 1)) ≤ 1 / 8 := by
                    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
                    nlinarith [Nat.cast_nonneg (α := ℝ) n]
                  gcongr
        have hzm_split : zm - z₀ = ym + r_m := by dsimp only [r_m]; abel
        have hlin_ym : fderiv ℝ (fun z ↦ w z t) 0 ym =
            (1 / 4 : ℝ) * fderiv ℝ (fun z ↦ w z t) 0 (b m) := by
          dsimp only [ym]; rw [map_smul, smul_eq_mul]
        have hym_abs : |fderiv ℝ (fun z ↦ w z t) 0 ym| = (1 / 4 : ℝ) * vals m := by
          rw [hlin_ym, abs_mul, abs_of_pos (by norm_num)]
        have htri_val : |fderiv ℝ (fun z ↦ w z t) 0 ym| ≤
            |fderiv ℝ (fun z ↦ w z t) 0 (zm - z₀)| + |fderiv ℝ (fun z ↦ w z t) 0 r_m| := by
          have heq : fderiv ℝ (fun z ↦ w z t) 0 ym =
              fderiv ℝ (fun z ↦ w z t) 0 (zm - z₀) - fderiv ℝ (fun z ↦ w z t) 0 r_m := by
            rw [hzm_split, map_add]; ring
          rw [heq]
          have h1 := abs_sub (fderiv ℝ (fun z ↦ w z t) 0 (zm - z₀))
            (fderiv ℝ (fun z ↦ w z t) 0 r_m)
          linarith
        linarith
      obtain ⟨m_max, _, hm_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty vals
      have hM₀_le : M₀ ≤ 8 * (2 * M + 4 * C) := by
        have h1 := h_each m_max
        rw [← hm_max] at h1
        linarith
      intro m
      exact (Finset.le_sup' vals (Finset.mem_univ m)).trans hM₀_le
    let B₀ : ℝ := 8 * (2 * M + 4 * C)
    let M_dx : ℝ := (n : ℝ) * B₀ + C + 1
    have hMdx0 : 0 ≤ M_dx := by positivity
    have hdx_bound : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ t : ℝ,
        ‖fderiv ℝ (fun z ↦ w z t) x‖ ≤ M_dx := by
      intro x hx t
      refine ContinuousLinearMap.opNorm_le_bound _ hMdx0 fun v ↦ ?_
      have hv_eq : v = ∑ j : Fin n, v j • b j := (b.sum_repr v).symm
      have h0_bound : ‖fderiv ℝ (fun z ↦ w z t) 0 v‖ ≤ (n : ℝ) * B₀ * ‖v‖ := by
        have hmap : fderiv ℝ (fun z ↦ w z t) 0 v =
            ∑ j : Fin n, v j * fderiv ℝ (fun z ↦ w z t) 0 (b j) := by
          conv_lhs => rw [hv_eq, map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_smul, smul_eq_mul]
        rw [Real.norm_eq_abs, hmap]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hterm : ∀ j ∈ Finset.univ,
            |v j * fderiv ℝ (fun z ↦ w z t) 0 (b j)| ≤ ‖v‖ * B₀ := by
          intro j _
          rw [abs_mul]
          have hc : |v j| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v j
          exact mul_le_mul hc (hM0_bound t j) (abs_nonneg _) (norm_nonneg _)
        calc ∑ j ∈ Finset.univ, |v j * fderiv ℝ (fun z ↦ w z t) 0 (b j)|
            ≤ ∑ _j ∈ (Finset.univ : Finset (Fin n)), ‖v‖ * B₀ := Finset.sum_le_sum hterm
          _ = (n : ℝ) * B₀ * ‖v‖ := by simp; ring
      have hx_norm : ‖x‖ ≤ 1 := by
        have h1 : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx
        exact h1.le
      have hdiff_bound :
          ‖fderiv ℝ (fun z ↦ w z t) x v - fderiv ℝ (fun z ↦ w z t) 0 v‖ ≤ C * ‖v‖ := by
        calc ‖(fderiv ℝ (fun z ↦ w z t) x - fderiv ℝ (fun z ↦ w z t) 0) v‖
            ≤ ‖fderiv ℝ (fun z ↦ w z t) x - fderiv ℝ (fun z ↦ w z t) 0‖ * ‖v‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ (C * ‖x - 0‖ ^ (2 * α - 1)) * ‖v‖ := by
              have h1 := hDx x hx 0 (Metric.mem_ball_self zero_lt_one) t trivial
              gcongr
          _ ≤ (C * 1 ^ (2 * α - 1)) * ‖v‖ := by
              rw [sub_zero]
              have hp : ‖x‖ ^ (2 * α - 1) ≤ (1 : ℝ) ^ (2 * α - 1) :=
                Real.rpow_le_rpow (norm_nonneg _) hx_norm (by linarith)
              gcongr
          _ = C * ‖v‖ := by simp
      have htri_df : ‖fderiv ℝ (fun z ↦ w z t) x v‖ ≤
          ‖fderiv ℝ (fun z ↦ w z t) x v - fderiv ℝ (fun z ↦ w z t) 0 v‖ +
            ‖fderiv ℝ (fun z ↦ w z t) 0 v‖ := by
        simpa [sub_eq_add_neg, add_assoc] using
          norm_add_le (fderiv ℝ (fun z ↦ w z t) x v - fderiv ℝ (fun z ↦ w z t) 0 v)
            (fderiv ℝ (fun z ↦ w z t) 0 v)
      calc ‖fderiv ℝ (fun z ↦ w z t) x v‖
          ≤ ‖fderiv ℝ (fun z ↦ w z t) x v - fderiv ℝ (fun z ↦ w z t) 0 v‖ +
              ‖fderiv ℝ (fun z ↦ w z t) 0 v‖ := htri_df
        _ ≤ C * ‖v‖ + (n : ℝ) * B₀ * ‖v‖ := add_le_add hdiff_bound h0_bound
        _ ≤ M_dx * ‖v‖ := by dsimp only [M_dx]; nlinarith [norm_nonneg v]
    refine ⟨⟨M + 2 * M_dx, by positivity, fun x hx t ↦ ?_⟩, ⟨M_dx, hMdx0, hdx_bound⟩⟩
    obtain ⟨z₀, hz₀, _, hz₀_le⟩ := hw_loc 0 (Metric.mem_ball_self (by norm_num)) t
    have hmvt := (convex_ball (0 : EuclideanSpace ℝ (Fin n)) 1).norm_image_sub_le_of_norm_fderiv_le
      (hDiff t trivial) (fun y hy ↦ hdx_bound y hy t) hz₀ hx
    rw [Real.norm_eq_abs] at hmvt
    have hdist2 : ‖x - z₀‖ ≤ 2 := by
      have hx1 : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx
      have hm1 : ‖z₀‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz₀
      calc ‖x - z₀‖ ≤ ‖x‖ + ‖z₀‖ := norm_sub_le _ _
        _ ≤ 2 := by linarith
    rw [abs_le] at hz₀_le hmvt ⊢
    have hprod : M_dx * ‖x - z₀‖ ≤ 2 * M_dx := by nlinarith
    exact ⟨by linarith, by linarith⟩

private lemma iterDirDeriv_tower_props {n : ℕ} {α : ℝ}
    {w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hw_hol : IsParabolicHolder n α (Metric.ball 0 1) Set.univ w) :
    ∀ (j : ℕ), ((j : ℝ) < α) →
      (∀ (m : ℕ), m < 2 * j → ∀ (ws : Fin m → EuclideanSpace ℝ (Fin n)) (t : ℝ),
        DifferentiableOn ℝ (iterDirDeriv m ws (fun z ↦ w z t)) (Metric.ball 0 1)) ∧
      (∀ (vs : Fin (2 * j) → EuclideanSpace ℝ (Fin n)),
        IsParabolicHolder n (α - (j : ℝ)) (Metric.ball 0 1) Set.univ
          (fun x t ↦ iterDirDeriv (2 * j) vs (fun z ↦ w z t) x))
  | 0, _ =>
    ⟨fun m hm _ _ ↦ by omega,
     fun vs ↦ by simpa [iterDirDeriv] using hw_hol⟩
  | j + 1, hj => by
    have hj_prev : ((j : ℝ) < α) := by push_cast at hj; linarith
    have ih := iterDirDeriv_tower_props hw_hol j hj_prev
    have hα_sub_gt1 : (1 : ℝ) < α - (j : ℝ) := by
      push_cast at hj
      linarith
    refine ⟨?_, ?_⟩
    · intro m hm ws t
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hm) with hm_lt | rfl
      · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hm_lt) with hm_lt2 | rfl
        · exact ih.1 m hm_lt2 ws t
        · have hhol_j := ih.2 (fun i ↦ ws i)
          rw [IsParabolicHolder_def] at hhol_j
          split_ifs at hhol_j with hh hl
          · linarith
          · linarith
          exact fun x hx ↦ (hhol_j.2.1 t trivial x hx).differentiableWithinAt
      · let ws_init : Fin (2 * j) → EuclideanSpace ℝ (Fin n) := fun i ↦ ws i.succ
        have hhol_j := ih.2 ws_init
        rw [IsParabolicHolder_def] at hhol_j
        split_ifs at hhol_j with hh hl
        · linarith
        · linarith
        exact fun x hx ↦ (hhol_j.2.2.1 t trivial (ws 0) x hx).differentiableWithinAt
    · intro vs
      let vs_tail2 : Fin (2 * j) → EuclideanSpace ℝ (Fin n) := fun i ↦ vs i.succ.succ
      have hhol_j := ih.2 vs_tail2
      rw [IsParabolicHolder_def] at hhol_j
      split_ifs at hhol_j with hh hl
      · linarith
      · linarith
      have hdxx := hhol_j.2.2.2.2 (vs 1) (vs 0)
      have heq_fn : (fun x t ↦ iterDirDeriv (2 * (j + 1)) vs (fun z ↦ w z t) x) =
          fun x t ↦ fderiv ℝ (fun z ↦ fderiv ℝ (fun w' ↦
            iterDirDeriv (2 * j) vs_tail2 (fun y ↦ w y t) w') z (vs 1)) x (vs 0) := by
        ext x t; rfl
      have heq_exp : α - ((j + 1 : ℕ) : ℝ) = (α - (j : ℝ)) - 1 := by push_cast; ring
      rw [heq_fn, heq_exp]
      exact hdxx

private lemma uniform_iterDirDeriv_bound_unitBall {n : ℕ} (hn : n ≠ 0) :
    ∀ (k : ℕ) {α M : ℝ}, 1 < α → Nat.floor α = k + 1 → 0 ≤ M →
      ∀ {w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ},
        IsParabolicHolder n α (Metric.ball 0 1) Set.univ w →
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ t : ℝ, |w x t| ≤ M) →
        ∀ (m : ℕ), 1 ≤ m → m ≤ 2 →
          ∀ (ws : Fin m → EuclideanSpace ℝ (Fin n)), (∀ i, ‖ws i‖ ≤ 1) →
          ∃ M_m ≥ 0, ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ t : ℝ,
            |iterDirDeriv m ws (fun z ↦ w z t) x| ≤ M_m := by
  intro k α M hα hk hM0 w hw_hol hw_bdd m hm1 hm2 ws hws
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hb_norm : ∀ i : Fin n, ‖b i‖ ≤ 1 := fun i ↦ by simp [b]
  have htower := iterDirDeriv_tower_props hw_hol
  have h_top_sup : ∃ (j₀ : ℕ) (hj₀ : 1 ≤ j₀) (hj₀_lt : ((j₀ : ℝ) < α)),
      ∀ (vs : Fin (2 * j₀) → EuclideanSpace ℝ (Fin n)), (∀ i, ‖vs i‖ ≤ 1) →
      ∃ M_top ≥ 0, ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ t : ℝ,
        |iterDirDeriv (2 * j₀) vs (fun z ↦ w z t) x| ≤ M_top := by
    by_cases hα_eq_int : α = ((k + 1 : ℕ) : ℝ)
    · have hk1 : 1 ≤ k := by
        by_contra hlt; push Not at hlt
        have hk0 : k = 0 := by omega
        subst hk0; push_cast at hα_eq_int; linarith
      have hk_lt_α : (k : ℝ) < α := by push_cast at hα_eq_int; linarith
      refine ⟨k, hk1, hk_lt_α, fun vs hvs ↦ ?_⟩
      have hhol_k := (htower k hk_lt_α).2 vs
      have hexp1 : α - (k : ℝ) = 1 := by push_cast at hα_eq_int; linarith
      rw [hexp1] at hhol_k
      let h_s : ℝ := 1 / (32 * ((2 * (k : ℝ) + 1) * ((n : ℝ) + 1)))
      have hh_pos : 0 < h_s := by dsimp only [h_s]; positivity
      have hloc : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2), ∀ t : ℝ,
          ∃ z_mid ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
            ‖z_mid - y‖ ≤ 1 / (16 * ((n : ℝ) + 1)) ∧
            |iterDirDeriv (2 * k) vs (fun z ↦ w z t) z_mid| ≤ (2 / h_s) ^ (2 * k) * M := by
        intro y hy t
        have hy_ball : ‖y‖ + ((2 * k : ℕ) : ℝ) * h_s < 1 := by
          have hy1 : ‖y‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hy
          have hprod : ((2 * k : ℕ) : ℝ) * h_s < 1 / 2 := by
            dsimp only [h_s]
            rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
            push_cast
            nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) n]
          linarith
        obtain ⟨z_mid, hz_mid, hz_near, hz_eq⟩ := exists_iterDirDeriv_eq_iterFwdDiff (2 * k) vs
          hh_pos (fun j hj us ↦ (htower k hk_lt_α).1 j hj us t) hvs hy_ball
        refine ⟨z_mid, hz_mid, hz_near.trans ?_, ?_⟩
        · dsimp only [h_s]
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          push_cast
          nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) n]
        · rw [hz_eq]
          exact abs_iterFwdDiff_le (2 * k) vs hh_pos hM0 (fun z hz ↦ hw_bdd z hz t) hvs hy_ball
      exact (uniform_sup_mid_unitBall hn (by norm_num) le_rfl (by positivity) hhol_k hloc).1
    · have hα_gt_k1 : ((k + 1 : ℕ) : ℝ) < α :=
        lt_of_le_of_ne ((Nat.le_floor_iff (n := k + 1) (by linarith : 0 ≤ α)).mp (by omega))
          (Ne.symm hα_eq_int)
      refine ⟨k + 1, Nat.le_add_left 1 k, hα_gt_k1, fun vs hvs ↦ ?_⟩
      have hhol_k1 := (htower (k + 1) hα_gt_k1).2 vs
      have hα_lt_k2 : α < ((k + 2 : ℕ) : ℝ) := by
        by_contra hge; push Not at hge
        have hfl : k + 2 ≤ Nat.floor α := Nat.le_floor hge
        omega
      have hsub0 : 0 < α - ((k + 1 : ℕ) : ℝ) := sub_pos.mpr hα_gt_k1
      have hsub1 : α - ((k + 1 : ℕ) : ℝ) ≤ 1 := by push_cast at hα_lt_k2 ⊢; linarith
      let h_s : ℝ := 1 / (32 * ((2 * ((k + 1 : ℕ) : ℝ) + 1) * ((n : ℝ) + 1)))
      have hh_pos : 0 < h_s := by dsimp only [h_s]; positivity
      have hloc : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2), ∀ t : ℝ,
          ∃ z_mid ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
            ‖z_mid - y‖ ≤ 1 / (16 * ((n : ℝ) + 1)) ∧
            |iterDirDeriv (2 * (k + 1)) vs (fun z ↦ w z t) z_mid| ≤
              (2 / h_s) ^ (2 * (k + 1)) * M := by
        intro y hy t
        have hy_ball : ‖y‖ + ((2 * (k + 1) : ℕ) : ℝ) * h_s < 1 := by
          have hy1 : ‖y‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hy
          have hprod : ((2 * (k + 1) : ℕ) : ℝ) * h_s < 1 / 2 := by
            dsimp only [h_s]
            rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
            push_cast
            nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) n]
          linarith
        obtain ⟨z_mid, hz_mid, hz_near, hz_eq⟩ := exists_iterDirDeriv_eq_iterFwdDiff
          (2 * (k + 1)) vs hh_pos (fun j hj us ↦ (htower (k + 1) hα_gt_k1).1 j hj us t) hvs
          hy_ball
        refine ⟨z_mid, hz_mid, hz_near.trans ?_, ?_⟩
        · dsimp only [h_s]
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          push_cast
          nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) n]
        · rw [hz_eq]
          exact abs_iterFwdDiff_le (2 * (k + 1)) vs hh_pos hM0 (fun z hz ↦ hw_bdd z hz t)
            hvs hy_ball
      by_cases hsub_half : α - ((k + 1 : ℕ) : ℝ) ≤ 1 / 2
      · rw [IsParabolicHolder_def] at hhol_k1
        simp only [hsub_half, ↓reduceIte] at hhol_k1
        obtain ⟨C, hC0, hC⟩ := hhol_k1
        refine ⟨(2 / h_s) ^ (2 * (k + 1)) * M + C * 2 ^ (2 * (α - ((k + 1 : ℕ) : ℝ))),
          by positivity, fun x hx t ↦ ?_⟩
        obtain ⟨z₀, hz₀, _, hz₀_le⟩ := hloc 0 (Metric.mem_ball_self (by norm_num)) t
        have hdist2 : ‖x - z₀‖ ≤ 2 := by
          have hx1 : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx
          have hm1 : ‖z₀‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz₀
          calc ‖x - z₀‖ ≤ ‖x‖ + ‖z₀‖ := norm_sub_le _ _
            _ ≤ 2 := by linarith
        have hd := hC x hx t trivial z₀ hz₀ t trivial
        simp only [sub_self, abs_zero, Real.sqrt_zero, add_zero] at hd
        have hpow2 : ‖x - z₀‖ ^ (2 * (α - ((k + 1 : ℕ) : ℝ))) ≤
            2 ^ (2 * (α - ((k + 1 : ℕ) : ℝ))) :=
          Real.rpow_le_rpow (norm_nonneg _) hdist2 (by positivity)
        rw [abs_le] at hz₀_le hd ⊢
        have hcmul : C * ‖x - z₀‖ ^ (2 * (α - ((k + 1 : ℕ) : ℝ))) ≤
            C * 2 ^ (2 * (α - ((k + 1 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left hpow2 hC0
        exact ⟨by linarith, by linarith⟩
      · exact (uniform_sup_mid_unitBall hn (lt_of_not_ge hsub_half) hsub1
          (by positivity) hhol_k1 hloc).1
  obtain ⟨j₀, hj₀, hj₀_lt, htop⟩ := h_top_sup
  have h_step_down : ∀ (d r : ℕ), r + d = 2 * j₀ → 1 ≤ r →
      ∀ (us : Fin r → EuclideanSpace ℝ (Fin n)), (∀ i, ‖us i‖ ≤ 1) →
      ∃ M_r ≥ 0, ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ t : ℝ,
        |iterDirDeriv r us (fun z ↦ w z t) x| ≤ M_r := by
    intro d
    induction d with
    | zero =>
      intro r hr _ us hus
      have hr_eq : r = 2 * j₀ := by omega
      subst hr_eq
      exact htop us hus
    | succ d ih_d =>
      intro r hr hr1 us hus
      have h_each_dir : ∀ i : Fin n, ∃ Mi ≥ 0,
          ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ t : ℝ,
            |fderiv ℝ (fun z ↦ iterDirDeriv r us (fun w' ↦ w w' t) z) x (b i)| ≤ Mi := by
        intro i
        let us' : Fin (r + 1) → EuclideanSpace ℝ (Fin n) := Fin.cons (b i) us
        have hus' : ∀ q : Fin (r + 1), ‖us' q‖ ≤ 1 := by
          intro q; refine Fin.cases ?_ (fun q' ↦ ?_) q
          · exact hb_norm i
          · exact hus q'
        obtain ⟨M_next, hMn0, hMn⟩ := ih_d (r + 1) (by omega) (by omega) us' hus'
        refine ⟨M_next, hMn0, fun x hx t ↦ ?_⟩
        simpa [iterDirDeriv, us'] using hMn x hx t
      choose Mi hMi0 hMi using h_each_dir
      let M_grad : ℝ := ∑ i : Fin n, Mi i
      have hMg0 : 0 ≤ M_grad := Finset.sum_nonneg fun i _ ↦ hMi0 i
      have hgrad_le : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ t : ℝ,
          ‖fderiv ℝ (fun z ↦ iterDirDeriv r us (fun w' ↦ w w' t) z) x‖ ≤ M_grad := by
        intro x hx t
        refine ContinuousLinearMap.opNorm_le_bound _ hMg0 fun v ↦ ?_
        have hv_eq : v = ∑ i : Fin n, v i • b i := (b.sum_repr v).symm
        have hmap : fderiv ℝ (fun z ↦ iterDirDeriv r us (fun w' ↦ w w' t) z) x v =
            ∑ i : Fin n, v i *
              fderiv ℝ (fun z ↦ iterDirDeriv r us (fun w' ↦ w w' t) z) x (b i) := by
          conv_lhs => rw [hv_eq, map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_smul, smul_eq_mul]
        rw [Real.norm_eq_abs, hmap]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hterm : ∀ i ∈ Finset.univ,
            |v i * fderiv ℝ (fun z ↦ iterDirDeriv r us (fun w' ↦ w w' t) z) x (b i)| ≤
              Mi i * ‖v‖ := by
          intro i _
          rw [abs_mul, mul_comm]
          have hc : |v i| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i
          exact mul_le_mul (hMi i x hx t) hc (abs_nonneg _) (hMi0 i)
        calc ∑ i ∈ Finset.univ,
                |v i * fderiv ℝ (fun z ↦ iterDirDeriv r us (fun w' ↦ w w' t) z) x (b i)|
            ≤ ∑ i ∈ Finset.univ, Mi i * ‖v‖ := Finset.sum_le_sum hterm
          _ = M_grad * ‖v‖ := by rw [← Finset.sum_mul]
      let h_r : ℝ := 1 / (2 * ((r : ℝ) + 1))
      have hhr0 : 0 < h_r := by dsimp only [h_r]; positivity
      refine ⟨(2 / h_r) ^ r * M + 2 * M_grad, by positivity, fun x hx t ↦ ?_⟩
      have h0_ball : ‖(0 : EuclideanSpace ℝ (Fin n))‖ + (r : ℝ) * h_r < 1 := by
        simp only [norm_zero, zero_add]; dsimp only [h_r]
        rw [mul_one_div, div_lt_one (by positivity)]; linarith
      obtain ⟨z₀, hz₀, _, hz₀_eq⟩ := exists_iterDirDeriv_eq_iterFwdDiff r us hhr0
        (fun j hj vs ↦ (htower j₀ hj₀_lt).1 j (by omega) vs t) hus h0_ball
      have hz₀_le := abs_iterFwdDiff_le r us hhr0 hM0 (fun y hy ↦ hw_bdd y hy t) hus h0_ball
      rw [← hz₀_eq] at hz₀_le
      have hmvt :=
        (convex_ball (0 : EuclideanSpace ℝ (Fin n)) 1).norm_image_sub_le_of_norm_fderiv_le
          (fun y hy ↦ ((htower j₀ hj₀_lt).1 r (by omega) us t y hy).differentiableAt
            (Metric.isOpen_ball.mem_nhds hy))
          (fun y hy ↦ hgrad_le y hy t) hz₀ hx
      rw [Real.norm_eq_abs] at hmvt
      have hdist2 : ‖x - z₀‖ ≤ 2 := by
        have hx1 : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx
        have hm1 : ‖z₀‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz₀
        calc ‖x - z₀‖ ≤ ‖x‖ + ‖z₀‖ := norm_sub_le _ _
          _ ≤ 2 := by linarith
      rw [abs_le] at hz₀_le hmvt ⊢
      have hprod : M_grad * ‖x - z₀‖ ≤ 2 * M_grad := by nlinarith
      exact ⟨by linarith, by linarith⟩
  exact h_step_down (2 * j₀ - m) m (by omega) hm1 ws hws

private lemma uniform_fderiv_bound_unitBall {n : ℕ} (hn : n ≠ 0) :
    ∀ (k : ℕ) {α M : ℝ}, 1 / 2 < α → Nat.floor α = k → 0 ≤ M →
      ∀ {w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ},
        IsParabolicHolder n α (Metric.ball 0 1) Set.univ w →
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ t : ℝ, |w x t| ≤ M) →
        ∃ M_dx ≥ 0,
          ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ t : ℝ,
            ‖fderiv ℝ (fun z ↦ w z t) x‖ ≤ M_dx
  | 0, α, M, hα, _, hM0, w, hw_hol, hw_bdd => by
    have hα_lt1 : α < 1 := by
      by_contra hge; push Not at hge
      have h1 : 1 ≤ Nat.floor α := Nat.le_floor (by exact_mod_cast hge)
      omega
    exact (uniform_sup_mid_unitBall hn hα hα_lt1.le hM0 hw_hol
      (fun y hy t ↦ ⟨y, Metric.ball_subset_ball (by norm_num) hy,
        ⟨by simp only [sub_self, norm_zero]; positivity,
         hw_bdd y (Metric.ball_subset_ball (by norm_num) hy) t⟩⟩)).2
  | k + 1, α, M, hα, hk, hM0, w, hw_hol, hw_bdd => by
    have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    have hα_ge1 : (1 : ℝ) ≤ α := by
      simpa using (Nat.le_floor_iff (n := 1) (by linarith : 0 ≤ α)).mp (by omega)
    rcases eq_or_lt_of_le hα_ge1 with rfl | hα_gt
    · exact (uniform_sup_mid_unitBall hn (by norm_num) le_rfl hM0 hw_hol
        (fun y hy t ↦ ⟨y, Metric.ball_subset_ball (by norm_num) hy,
          ⟨by simp only [sub_self, norm_zero]; positivity,
           hw_bdd y (Metric.ball_subset_ball (by norm_num) hy) t⟩⟩)).2
    · let b := EuclideanSpace.basisFun (Fin n) ℝ
      have hb_norm : ∀ i : Fin n, ‖b i‖ ≤ 1 := fun i ↦ by simp [b]
      have h1_dir : ∀ i : Fin n, ∃ M1i ≥ 0,
          ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ t : ℝ,
            |fderiv ℝ (fun z ↦ w z t) x (b i)| ≤ M1i := by
        intro i
        obtain ⟨M1i, hM1i0, hM1i⟩ := uniform_iterDirDeriv_bound_unitBall hn k hα_gt hk hM0
          hw_hol hw_bdd 1 le_rfl (by omega) (fun _ ↦ b i) (fun _ ↦ hb_norm i)
        refine ⟨M1i, hM1i0, fun x hx t ↦ ?_⟩
        simpa [iterDirDeriv] using hM1i x hx t
      choose M1i hM1i0 hM1i using h1_dir
      let M_dx : ℝ := ∑ i : Fin n, M1i i
      have hMdx0 : 0 ≤ M_dx := Finset.sum_nonneg fun i _ ↦ hM1i0 i
      refine ⟨M_dx, hMdx0, fun x hx t ↦ ?_⟩
      refine ContinuousLinearMap.opNorm_le_bound _ hMdx0 fun v ↦ ?_
      have hv_eq : v = ∑ i : Fin n, v i • b i := (b.sum_repr v).symm
      have hmap : fderiv ℝ (fun z ↦ w z t) x v =
          ∑ i : Fin n, v i * fderiv ℝ (fun z ↦ w z t) x (b i) := by
        conv_lhs => rw [hv_eq, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, smul_eq_mul]
      rw [Real.norm_eq_abs, hmap]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ i ∈ Finset.univ,
          |v i * fderiv ℝ (fun z ↦ w z t) x (b i)| ≤ M1i i * ‖v‖ := by
        intro i _
        rw [abs_mul, mul_comm]
        have hc : |v i| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i
        exact mul_le_mul (hM1i i x hx t) hc (abs_nonneg _) (hM1i0 i)
      calc ∑ i ∈ Finset.univ, |v i * fderiv ℝ (fun z ↦ w z t) x (b i)|
          ≤ ∑ i ∈ Finset.univ, M1i i * ‖v‖ := Finset.sum_le_sum hterm
        _ = M_dx * ‖v‖ := by rw [← Finset.sum_mul]

private lemma uniform_second_fderiv_bound_unitBall {n : ℕ} (hn : n ≠ 0) {α M : ℝ}
    (hα : 1 < α) (hM0 : 0 ≤ M)
    {w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hw_hol : IsParabolicHolder n α (Metric.ball 0 1) Set.univ w)
    (hw_bdd : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ t : ℝ, |w x t| ≤ M) :
    ∃ M₂ ≥ 0,
      ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ (t : ℝ)
        (v₁ v₂ : EuclideanSpace ℝ (Fin n)),
        |fderiv ℝ (fun z ↦ fderiv ℝ (fun w' ↦ w w' t) z v₁) x v₂| ≤ M₂ * ‖v₁‖ * ‖v₂‖ := by
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hb_norm : ∀ i : Fin n, ‖b i‖ ≤ 1 := fun i ↦ by simp [b]
  have h1_fl : 1 ≤ Nat.floor α := Nat.le_floor (by exact_mod_cast hα.le)
  have hk_eq : Nat.floor α = (Nat.floor α - 1) + 1 := by omega
  have hw_copy := hw_hol
  rw [IsParabolicHolder_def] at hw_copy
  split_ifs at hw_copy with hh hl
  · linarith
  · linarith
  have hDiff_xx := hw_copy.2.2.1
  have hcomp : ∀ i j : Fin n, ∃ Mij ≥ 0,
      ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ t : ℝ,
        |fderiv ℝ (fun z ↦ fderiv ℝ (fun w' ↦ w w' t) z (b i)) x (b j)| ≤ Mij := by
    intro i j
    let vs : Fin 2 → EuclideanSpace ℝ (Fin n) := ![b j, b i]
    have hvs : ∀ r : Fin 2, ‖vs r‖ ≤ 1 := fun r ↦ by fin_cases r <;> exact hb_norm _
    obtain ⟨Mij, hMij0, hMij⟩ := uniform_iterDirDeriv_bound_unitBall hn (Nat.floor α - 1)
      hα hk_eq hM0 hw_hol hw_bdd 2 (by omega) le_rfl vs hvs
    refine ⟨Mij, hMij0, fun x hx t ↦ ?_⟩
    simpa [iterDirDeriv, vs] using hMij x hx t
  choose Mij hMij0 hMij using hcomp
  let M₂ : ℝ := ∑ i : Fin n, ∑ j : Fin n, Mij i j
  have hM₂0 : 0 ≤ M₂ := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hMij0 i j
  refine ⟨M₂, hM₂0, fun x hx t v₁ v₂ ↦ ?_⟩
  have hv₁_eq : v₁ = ∑ i : Fin n, v₁ i • b i := (b.sum_repr v₁).symm
  have hv₂_eq : v₂ = ∑ j : Fin n, v₂ j • b j := (b.sum_repr v₂).symm
  have hbilin : fderiv ℝ (fun z ↦ fderiv ℝ (fun w' ↦ w w' t) z v₁) x v₂ =
      ∑ i : Fin n, ∑ j : Fin n, (v₁ i * v₂ j) *
        fderiv ℝ (fun z ↦ fderiv ℝ (fun w' ↦ w w' t) z (b i)) x (b j) := by
    have hlin_v : (fun z ↦ fderiv ℝ (fun w' ↦ w w' t) z v₁) =
        ∑ i : Fin n, v₁ i • (fun z ↦ fderiv ℝ (fun w' ↦ w w' t) z (b i)) := by
      ext z
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      conv_lhs => rw [hv₁_eq, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul]
    rw [hlin_v,
      fderiv_sum (fun i _ ↦ (hDiff_xx t (Set.mem_univ t) (b i) x hx).const_smul _)]
    simp only [sum_apply,
      fderiv_const_smul (hDiff_xx t (Set.mem_univ t) _ x hx),
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    conv_lhs =>
      arg 2; ext i
      rw [hv₂_eq, map_sum]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul]; ring
  rw [hbilin]
  calc |∑ i : Fin n, ∑ j : Fin n, (v₁ i * v₂ j) *
          fderiv ℝ (fun z ↦ fderiv ℝ (fun w' ↦ w w' t) z (b i)) x (b j)|
      ≤ ∑ i : Fin n, ∑ j : Fin n, |(v₁ i * v₂ j) *
          fderiv ℝ (fun z ↦ fderiv ℝ (fun w' ↦ w w' t) z (b i)) x (b j)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, (‖v₁‖ * ‖v₂‖) * Mij i j := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul, abs_mul]
        have hvi : |v₁ i| ≤ ‖v₁‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v₁ i
        have hvj : |v₂ j| ≤ ‖v₂‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v₂ j
        exact mul_le_mul (mul_le_mul hvi hvj (abs_nonneg _) (norm_nonneg v₁))
          (hMij i j x hx t) (abs_nonneg _) (by positivity)
    _ = M₂ * ‖v₁‖ * ‖v₂‖ := by simp_rw [← Finset.mul_sum]; dsimp only [M₂]; ring

/-- Uniform symmetric parabolic second-difference bound on the unit ball $B_1(0) \times \mathbb{R}$
for any bounded $u \in C^{2\alpha, \alpha}_{x,t}(B_1(0) \times \mathbb{R})$ ($\alpha > 0$), with
constants independent of the reference time $t_0 \in \mathbb{R}$. -/
theorem uniform_second_diff_bound_unitBall {n : ℕ} {α M : ℝ}
    (hα : 0 < α) (hM0 : 0 ≤ M)
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu : IsParabolicHolder n α (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) Set.univ u)
    (hu_bdd : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ t : ℝ, |u x t| ≤ M) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ (t₀ : ℝ),
        ∀ (z : EuclideanSpace ℝ (Fin n)) (σ : ℝ),
          x - z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 →
          x + z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 →
          0 < σ → σ < 1 →
          |u x t₀ - u x (t₀ - σ)| ≤ C₁ * σ ^ min α 1 ∧
          |2 * u x (t₀ - σ) - u (x - z) (t₀ - σ) - u (x + z) (t₀ - σ)| ≤
            C₂ * ‖z‖ ^ (2 * min α 1) := by
  have hconv : Convex ℝ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := convex_ball 0 1
  by_cases hn : n = 0
  · subst hn
    obtain ⟨C₁, hC₁0, h_time⟩ := uniform_time_holder_unitBall (Nat.floor α) hα rfl
      hM0 zero_lt_one hu
      (fun x hx r ↦ ⟨r + 1 / 2, ⟨by linarith, by linarith⟩, hu_bdd x hx (r + 1 / 2)⟩)
    refine ⟨C₁, 0, hC₁0.le, le_rfl, fun x hx t₀ z σ _ _ hσ0 hσ1 ↦ ⟨?_, ?_⟩⟩
    · have h1 := h_time x hx t₀ (t₀ - σ) (by rw [sub_sub_cancel, abs_of_pos hσ0]; exact hσ1.le)
      simpa [sub_sub_cancel, abs_of_pos hσ0] using h1
    · have hz0 : z = 0 := Subsingleton.elim _ _
      subst hz0
      simp; ring
  · obtain ⟨C₁, hC₁0, h_time⟩ := uniform_time_holder_unitBall (Nat.floor α) hα rfl
      hM0 zero_lt_one hu
      (fun x hx r ↦ ⟨r + 1 / 2, ⟨by linarith, by linarith⟩, hu_bdd x hx (r + 1 / 2)⟩)
    have h_t_bound : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ (t₀ σ : ℝ),
        0 < σ → σ < 1 → |u x t₀ - u x (t₀ - σ)| ≤ C₁ * σ ^ min α 1 := by
      intro x hx t₀ σ hσ0 hσ1
      have h1 := h_time x hx t₀ (t₀ - σ) (by rw [sub_sub_cancel, abs_of_pos hσ0]; exact hσ1.le)
      simpa [sub_sub_cancel, abs_of_pos hσ0] using h1
    by_cases hα_le1 : α ≤ 1
    · have hu_copy := hu
      rw [IsParabolicHolder_def] at hu_copy
      split_ifs at hu_copy with hhalf
      · obtain ⟨C, hC0, hC⟩ := hu_copy
        rw [min_eq_left hα_le1]
        refine ⟨C₁, 2 * C, hC₁0.le, by positivity, fun x hx t₀ z σ hxm hxp hσ0 hσ1 ↦
          ⟨by simpa [min_eq_left hα_le1] using h_t_bound x hx t₀ σ hσ0 hσ1, ?_⟩⟩
        have h1 := hC (x + z) hxp (t₀ - σ) trivial x hx (t₀ - σ) trivial
        have h2 := hC (x - z) hxm (t₀ - σ) trivial x hx (t₀ - σ) trivial
        have hs1 : (x + z) - x = z := add_sub_cancel_left x z
        have hs2 : (x - z) - x = -z := by module
        rw [hs1, sub_self, abs_zero, Real.sqrt_zero, add_zero] at h1
        rw [hs2, norm_neg, sub_self, abs_zero, Real.sqrt_zero, add_zero] at h2
        have htri : |2 * u x (t₀ - σ) - u (x - z) (t₀ - σ) - u (x + z) (t₀ - σ)| ≤
            |u (x + z) (t₀ - σ) - u x (t₀ - σ)| + |u (x - z) (t₀ - σ) - u x (t₀ - σ)| := by
          have heq : 2 * u x (t₀ - σ) - u (x - z) (t₀ - σ) - u (x + z) (t₀ - σ) =
              -(u (x + z) (t₀ - σ) - u x (t₀ - σ)) + -(u (x - z) (t₀ - σ) - u x (t₀ - σ)) := by
            ring
          rw [heq]
          exact (abs_add_le _ _).trans (by rw [abs_neg, abs_neg])
        linarith
      · obtain ⟨C, hC0, _, hDiff_x, hDx, _⟩ := hu_copy
        rw [min_eq_left hα_le1]
        refine ⟨C₁, C * 2 ^ (2 * α - 1), hC₁0.le, by positivity,
          fun x hx t₀ z σ hxm hxp hσ0 hσ1 ↦
            ⟨by simpa [min_eq_left hα_le1] using h_t_bound x hx t₀ σ hσ0 hσ1, ?_⟩⟩
        let τ := t₀ - σ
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
            (hDiff_x τ trivial (x + θ • z) (hline_pos θ hθ)).hasFDerivAt.comp_hasDerivAt θ hp
          have h2 :=
            (hDiff_x τ trivial (x - θ • z) (hline_neg θ hθ)).hasFDerivAt.comp_hasDerivAt θ hm
          convert h1.add h2 using 1
          · ext s; simp [h, sub_eq_add_neg]
          · simp [map_neg, sub_eq_add_neg]
        have hh_bound : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
            ‖fderiv ℝ (fun w ↦ u w τ) (x + θ • z) z -
              fderiv ℝ (fun w ↦ u w τ) (x - θ • z) z‖ ≤ C * 2 ^ (2 * α - 1) * ‖z‖ ^ (2 * α) := by
          intro θ hθ
          have hdiff_pts : (x + θ • z) - (x - θ • z) = (2 * θ) • z := by module
          have hnorm_pts : ‖(x + θ • z) - (x - θ • z)‖ ≤ 2 * ‖z‖ := by
            rw [hdiff_pts, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hθ.1])]
            nlinarith [norm_nonneg z, hθ.2]
          have hd := hDx (x + θ • z) (hline_pos θ hθ) (x - θ • z) (hline_neg θ hθ) τ trivial
          have hexp : 2 * α - 1 ≥ 0 := by linarith [not_le.mp hhalf]
          have hpow : ‖(x + θ • z) - (x - θ • z)‖ ^ (2 * α - 1) ≤ (2 * ‖z‖) ^ (2 * α - 1) :=
            Real.rpow_le_rpow (norm_nonneg _) hnorm_pts hexp
          have h2pow : (2 * ‖z‖) ^ (2 * α - 1) = 2 ^ (2 * α - 1) * ‖z‖ ^ (2 * α - 1) :=
            Real.mul_rpow zero_le_two (norm_nonneg z)
          calc ‖fderiv ℝ (fun w ↦ u w τ) (x + θ • z) z -
                  fderiv ℝ (fun w ↦ u w τ) (x - θ • z) z‖
              ≤ ‖fderiv ℝ (fun w ↦ u w τ) (x + θ • z) -
                  fderiv ℝ (fun w ↦ u w τ) (x - θ • z)‖ * ‖z‖ :=
                ContinuousLinearMap.le_opNorm
                  (fderiv ℝ (fun w ↦ u w τ) (x + θ • z) - fderiv ℝ (fun w ↦ u w τ) (x - θ • z)) z
            _ ≤ (C * ‖(x + θ • z) - (x - θ • z)‖ ^ (2 * α - 1)) * ‖z‖ :=
                mul_le_mul_of_nonneg_right hd (norm_nonneg z)
            _ ≤ (C * (2 ^ (2 * α - 1) * ‖z‖ ^ (2 * α - 1))) * ‖z‖ := by
                have h1 : C * ‖(x + θ • z) - (x - θ • z)‖ ^ (2 * α - 1) ≤
                    C * (2 ^ (2 * α - 1) * ‖z‖ ^ (2 * α - 1)) :=
                  mul_le_mul_of_nonneg_left (hpow.trans_eq h2pow) hC0
                exact mul_le_mul_of_nonneg_right h1 (norm_nonneg z)
            _ = C * 2 ^ (2 * α - 1) * (‖z‖ ^ (2 * α - 1) * ‖z‖ ^ (1 : ℝ)) := by
                rw [Real.rpow_one]; ring
            _ = C * 2 ^ (2 * α - 1) * ‖z‖ ^ (2 * α) := by
                rw [← Real.rpow_add' (norm_nonneg z)
                  (by linarith [not_le.mp hhalf] : (2 * α - 1) + 1 ≠ 0)]
                ring_nf
        have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun θ hθ ↦ (hh_deriv θ hθ).hasDerivWithinAt) hh_bound
          ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
        dsimp only [h] at hmvt
        rw [one_smul, zero_smul, add_zero, sub_zero, zero_sub, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_neg, abs_one, mul_one] at hmvt
        have heq : |2 * u x τ - u (x - z) τ - u (x + z) τ| =
            |u x τ + u x τ - (u (x + z) τ + u (x - z) τ)| := by
          congr 1; ring
        rw [heq]; exact hmvt
    · push Not at hα_le1
      obtain ⟨M₂, hM₂0, hM₂⟩ := uniform_second_fderiv_bound_unitBall hn hα_le1 hM0 hu hu_bdd
      have hu_copy := hu
      rw [IsParabolicHolder_def] at hu_copy
      split_ifs at hu_copy with hhalf hle1
      · linarith
      · linarith
      obtain ⟨_, hDiff_x, hDiff_xx, _, _⟩ := hu_copy
      rw [min_eq_right hα_le1.le]
      refine ⟨C₁, 2 * M₂, hC₁0.le, by positivity,
        fun x hx t₀ z σ hxm hxp hσ0 hσ1 ↦
          ⟨by simpa [min_eq_right hα_le1.le] using h_t_bound x hx t₀ σ hσ0 hσ1, ?_⟩⟩
      let τ := t₀ - σ
      have hM₂_bound : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
          ∀ v : EuclideanSpace ℝ (Fin n),
            ‖fderiv ℝ (fun w ↦ fderiv ℝ (fun w' ↦ u w' τ) w v) y‖ ≤ M₂ * ‖v‖ := by
        intro y hy v
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u' ↦ ?_
        rw [Real.norm_eq_abs]
        exact hM₂ y hy τ v u'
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
          (hDiff_x τ trivial (x + θ • z) (hline_pos θ hθ)).hasFDerivAt.comp_hasDerivAt θ hp
        have h2 :=
          (hDiff_x τ trivial (x - θ • z) (hline_neg θ hθ)).hasFDerivAt.comp_hasDerivAt θ hm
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
          (hDiff_xx τ trivial z) (fun y hy ↦ hM₂_bound y hy z)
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

/-- Any bounded function $u \in C^{2\alpha, \alpha}_{x,t}(B_1(0) \times \mathbb{R})$ ($\alpha > 0$)
vanishing outside $B_1(0) \times \mathbb{R}$ and continuous on $\mathbb{R}^n \times \mathbb{R}$ is
globally uniformly continuous on $\mathbb{R}^n \times \mathbb{R}$. -/
theorem uniformContinuous_of_isParabolicHolder_ball {n : ℕ} {α M : ℝ}
    (hα : 0 < α) (hM0 : 0 ≤ M)
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu_hol : IsParabolicHolder n α (Metric.ball 0 1) Set.univ u)
    (hu_bdd : ∀ (x : EuclideanSpace ℝ (Fin n)) (t : ℝ), |u x t| ≤ M)
    (hu_zero_out : ∀ x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ t : ℝ, u x t = 0)
    (hu_cont : Continuous (Function.uncurry u)) :
    UniformContinuous (Function.uncurry u) := by
  let γ_t : ℝ := min α 1
  have hγt0 : 0 < γ_t := lt_min hα zero_lt_one
  by_cases hn : n = 0
  · subst hn
    rw [Metric.uniformContinuous_iff]
    intro δ hδ
    obtain ⟨C_t, hCt0, h_time⟩ := uniform_time_holder_unitBall (Nat.floor α) hα rfl hM0 zero_lt_one
      hu_hol (fun x _ r ↦ ⟨r + 1 / 2, ⟨by linarith, by linarith⟩, hu_bdd x (r + 1 / 2)⟩)
    let η : ℝ := min 1 ((δ / (2 * C_t)) ^ (1 / γ_t))
    have hη0 : 0 < η := lt_min zero_lt_one
      (Real.rpow_pos_of_pos (div_pos hδ (mul_pos zero_lt_two hCt0)) (1 / γ_t))
    refine ⟨η, hη0, fun p q hpq ↦ ?_⟩
    have hp1_eq : p.1 = 0 := Subsingleton.elim _ _
    have hq1_eq : q.1 = 0 := Subsingleton.elim _ _
    have ht_lt : |p.2 - q.2| < η := by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq] at hpq; exact hpq.2
    have h0_ball : (0 : EuclideanSpace ℝ (Fin 0)) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 0)) 1 :=
      Metric.mem_ball_self zero_lt_one
    have h1 := h_time 0 h0_ball p.2 q.2 (ht_lt.le.trans (min_le_left _ _))
    have hpow : |p.2 - q.2| ^ γ_t < ((δ / (2 * C_t)) ^ (1 / γ_t)) ^ γ_t :=
      Real.rpow_lt_rpow (abs_nonneg _) (ht_lt.trans_le (min_le_right _ _)) hγt0
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hγt0.ne', Real.rpow_one] at hpow
    have hmul : C_t * |p.2 - q.2| ^ γ_t < δ / 2 := by
      calc C_t * |p.2 - q.2| ^ γ_t < C_t * (δ / (2 * C_t)) :=
            mul_lt_mul_of_pos_left hpow hCt0
        _ = δ / 2 := by field_simp [hCt0.ne']
    change |u p.1 p.2 - u q.1 q.2| < δ
    rw [hp1_eq, hq1_eq]
    linarith
  obtain ⟨C_t, hCt0, h_time_ball⟩ := uniform_time_holder_unitBall (Nat.floor α) hα rfl hM0
    zero_lt_one hu_hol (fun x _ r ↦ ⟨r + 1 / 2, ⟨by linarith, by linarith⟩, hu_bdd x (r + 1 / 2)⟩)
  have h_time_all : ∀ (x : EuclideanSpace ℝ (Fin n)) (t τ : ℝ), |t - τ| ≤ 1 →
      |u x t - u x τ| ≤ C_t * |t - τ| ^ γ_t := by
    intro x t τ htτ
    by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1
    · exact h_time_ball x hx t τ htτ
    · rw [hu_zero_out x hx t, hu_zero_out x hx τ, sub_self, abs_zero]
      positivity
  have h_space_ball : ∃ C_x : ℝ, 0 < C_x ∧ ∃ γ_x : ℝ, 0 < γ_x ∧
      ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ t : ℝ,
        |u x t - u y t| ≤ C_x * ‖x - y‖ ^ γ_x := by
    by_cases hα_half : α ≤ 1 / 2
    · have hu_copy := hu_hol
      rw [IsParabolicHolder_def] at hu_copy
      simp only [hα_half, ↓reduceIte] at hu_copy
      obtain ⟨C, hC0, hC⟩ := hu_copy
      refine ⟨max C 1, by positivity, 2 * α, by positivity, fun x hx y hy t ↦ ?_⟩
      have h1 := hC x hx t trivial y hy t trivial
      simp only [sub_self, abs_zero, Real.sqrt_zero, add_zero] at h1
      exact h1.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (norm_nonneg _) _))
    · have hα_gt_half : 1 / 2 < α := lt_of_not_ge hα_half
      obtain ⟨M_dx, hMdx0, hdx⟩ := uniform_fderiv_bound_unitBall hn (Nat.floor α) hα_gt_half rfl hM0
        hu_hol (fun x _ t ↦ hu_bdd x t)
      refine ⟨M_dx + 1, by positivity, 1, zero_lt_one, fun x hx y hy t ↦ ?_⟩
      have hu_copy := hu_hol
      rw [IsParabolicHolder_def] at hu_copy
      have hDiff_x : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
          DifferentiableAt ℝ (fun w ↦ u w t) z := by
        simp only [hα_half, ↓reduceIte] at hu_copy
        by_cases hl : α ≤ 1
        · simp only [hl, ↓reduceIte] at hu_copy
          obtain ⟨C, hC0, hC⟩ := hu_copy
          exact fun z hz ↦ hC.2.1 t trivial z hz
        · simp only [hl, ↓reduceIte] at hu_copy
          exact fun z hz ↦ hu_copy.2.1 t trivial z hz
      have hmvt :=
        (convex_ball (0 : EuclideanSpace ℝ (Fin n)) 1).norm_image_sub_le_of_norm_fderiv_le
          hDiff_x (fun z hz ↦ hdx z hz t) hy hx
      simp only [Real.norm_eq_abs, Real.rpow_one] at hmvt ⊢
      nlinarith [norm_nonneg (x - y)]
  obtain ⟨C_x, hCx0, γ_x, hγx0, h_sb⟩ := h_space_ball
  have h_space_all : ∀ (x y : EuclideanSpace ℝ (Fin n)) (t : ℝ),
      |u x t - u y t| ≤ C_x * ‖x - y‖ ^ γ_x := by
    have h_ball_to_out : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
        ∀ y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ t : ℝ,
          |u x t - u y t| ≤ C_x * ‖x - y‖ ^ γ_x := by
      intro x hx y hy t
      let g : ℝ → ℝ := fun θ ↦ ‖(1 - θ) • x + θ • y‖ - 1
      have hg_cont : Continuous g :=
        (((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)).norm.sub continuous_const
      have hg0 : g 0 ≤ 0 := by
        dsimp only [g]; simp
        have hx1 : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx
        linarith
      have hg1 : 0 ≤ g 1 := by
        dsimp only [g]; simp
        have hy1 : 1 ≤ ‖y‖ := by
          by_contra hlt; push Not at hlt
          exact hy (by simpa [Metric.mem_ball, dist_zero_right] using hlt)
        linarith
      obtain ⟨θ₀, hθ₀, hθ₀_eq⟩ := intermediate_value_Icc zero_le_one hg_cont.continuousOn ⟨hg0, hg1⟩
      let z₀ : EuclideanSpace ℝ (Fin n) := (1 - θ₀) • x + θ₀ • y
      have hz₀_norm : ‖z₀‖ = 1 := sub_eq_zero.mp hθ₀_eq
      have hz₀_out : z₀ ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
        rw [Metric.mem_ball, dist_zero_right]; linarith
      have hx_z₀_le : ‖x - z₀‖ ≤ ‖x - y‖ := by
        have hsub : x - z₀ = θ₀ • (x - y) := by dsimp only [z₀]; module
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ₀.1]
        exact mul_le_of_le_one_left (norm_nonneg _) hθ₀.2
      let zk : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ (1 - 1 / ((k : ℝ) + 2)) • z₀
      have hzk_ball : ∀ k : ℕ, zk k ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
        intro k
        rw [Metric.mem_ball, dist_zero_right]
        dsimp only [zk]
        have hpos1 : 0 < 1 - 1 / ((k : ℝ) + 2) := by
          have : 1 / ((k : ℝ) + 2) < 1 := by
            rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
          linarith
        rw [norm_smul, hz₀_norm, mul_one, Real.norm_eq_abs, abs_of_pos hpos1]
        have : 0 < 1 / ((k : ℝ) + 2) := by positivity
        linarith
      have hzk_lim : Tendsto zk atTop (nhds z₀) := by
        have h0 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (nhds 0) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ by
            simp only [Function.comp_def, Nat.cast_add, Nat.cast_one]
            ring
        have h1 : Tendsto (fun k : ℕ ↦ (1 - 1 / ((k : ℝ) + 2)) • z₀) atTop
            (nhds ((1 - (0 : ℝ)) • z₀)) :=
          (tendsto_const_nhds.sub h0).smul tendsto_const_nhds
        simpa [zk] using h1
      have hu_zk_lim : Tendsto (fun k : ℕ ↦ |u x t - u (zk k) t|) atTop
          (nhds (|u x t - u z₀ t|)) := by
        have hcont_t : Continuous (fun z : EuclideanSpace ℝ (Fin n) ↦ u z t) :=
          hu_cont.comp (continuous_id.prodMk continuous_const)
        exact (tendsto_const_nhds.sub (hcont_t.continuousAt.tendsto.comp hzk_lim)).norm
      have hrhs_lim : Tendsto (fun k : ℕ ↦ C_x * ‖x - zk k‖ ^ γ_x) atTop
          (nhds (C_x * ‖x - z₀‖ ^ γ_x)) := by
        have hnorm : Tendsto (fun k : ℕ ↦ ‖x + -zk k‖) atTop (nhds ‖x + -z₀‖) :=
          Tendsto.norm (Tendsto.const_add x hzk_lim.neg)
        have hpow := hnorm.rpow_const (Or.inr hγx0.le)
        simpa [sub_eq_add_neg] using Tendsto.const_mul C_x hpow
      have h_ineq : |u x t - u z₀ t| ≤ C_x * ‖x - z₀‖ ^ γ_x :=
        le_of_tendsto_of_tendsto' hu_zk_lim hrhs_lim fun k ↦ h_sb x hx (zk k) (hzk_ball k) t
      rw [hu_zero_out z₀ hz₀_out t] at h_ineq
      rw [hu_zero_out y hy t]
      calc |u x t - 0| ≤ C_x * ‖x - z₀‖ ^ γ_x := h_ineq
        _ ≤ C_x * ‖x - y‖ ^ γ_x :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hx_z₀_le hγx0.le) hCx0.le
    intro x y t
    by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1
    · by_cases hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1
      · exact h_sb x hx y hy t
      · exact h_ball_to_out x hx y hy t
    · by_cases hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1
      · rw [abs_sub_comm, norm_sub_rev]; exact h_ball_to_out y hy x hx t
      · rw [hu_zero_out x hx t, hu_zero_out y hy t, sub_self, abs_zero]; positivity
  rw [Metric.uniformContinuous_iff]
  intro δ hδ
  let η : ℝ := min 1 (min ((δ / (2 * C_x)) ^ (1 / γ_x)) ((δ / (2 * C_t)) ^ (1 / γ_t)))
  have hη0 : 0 < η := lt_min zero_lt_one
    (lt_min (Real.rpow_pos_of_pos (div_pos hδ (mul_pos zero_lt_two hCx0)) (1 / γ_x))
      (Real.rpow_pos_of_pos (div_pos hδ (mul_pos zero_lt_two hCt0)) (1 / γ_t)))
  refine ⟨η, hη0, fun p q hpq ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, Real.dist_eq] at hpq
  have h1 := h_space_all p.1 q.1 p.2
  have h2 := h_time_all q.1 p.2 q.2 (hpq.2.le.trans (min_le_left _ _))
  have hpow_x : ‖p.1 - q.1‖ ^ γ_x < ((δ / (2 * C_x)) ^ (1 / γ_x)) ^ γ_x :=
    Real.rpow_lt_rpow (norm_nonneg _)
      (hpq.1.trans_le ((min_le_right _ _).trans (min_le_left _ _))) hγx0
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hγx0.ne', Real.rpow_one] at hpow_x
  have hpow_t : |p.2 - q.2| ^ γ_t < ((δ / (2 * C_t)) ^ (1 / γ_t)) ^ γ_t :=
    Real.rpow_lt_rpow (abs_nonneg _)
      (hpq.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))) hγt0
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hγt0.ne', Real.rpow_one] at hpow_t
  have hmul_x : C_x * ‖p.1 - q.1‖ ^ γ_x < δ / 2 := by
    calc C_x * ‖p.1 - q.1‖ ^ γ_x < C_x * (δ / (2 * C_x)) :=
          mul_lt_mul_of_pos_left hpow_x hCx0
      _ = δ / 2 := by field_simp [hCx0.ne']
  have hmul_t : C_t * |p.2 - q.2| ^ γ_t < δ / 2 := by
    calc C_t * |p.2 - q.2| ^ γ_t < C_t * (δ / (2 * C_t)) :=
          mul_lt_mul_of_pos_left hpow_t hCt0
      _ = δ / 2 := by field_simp [hCt0.ne']
  change |u p.1 p.2 - u q.1 q.2| < δ
  have htri := abs_sub_le (u p.1 p.2) (u q.1 p.2) (u q.1 q.2)
  linarith

/-- Global space-time continuity on $\mathbb{R}^n \times \mathbb{R}$ for any nonnegative bounded
parabolic-Hölder solution $u \in C^{2s+\varepsilon, s+\varepsilon}_{x,t}(B_1(0) \times \mathbb{R})$
of $(\partial_t - \Delta)^s u = f(u)$ in $B_1(0) \times \mathbb{R}$ vanishing outside
$B_1(0) \times \mathbb{R}$ with $f$ bounded on $[0, M]$. -/
theorem continuous_of_isParabolicHolder_ball_pde {n : ℕ} {s ε M C_f : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hε : 0 < ε) (hM0 : 0 ≤ M)
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu_hol : IsParabolicHolder n (s + ε) (Metric.ball 0 1) Set.univ u)
    (hu_bdd_all : ∀ (x : EuclideanSpace ℝ (Fin n)) (t : ℝ), 0 ≤ u x t ∧ u x t ≤ M)
    {f : ℝ → ℝ}
    (hu_eq : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ t : ℝ,
      fractionalHeatOp n s u x t = f (u x t))
    (hu_zero_out : ∀ x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ t : ℝ, u x t = 0)
    (hf_bdd : ∀ y ∈ Set.Icc (0 : ℝ) M, |f y| ≤ C_f) :
    Continuous (Function.uncurry u) := by
  have hu_bdd_ball : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ t : ℝ, |u x t| ≤ M :=
    fun x _ t ↦ abs_le.mpr ⟨by linarith [(hu_bdd_all x t).1], (hu_bdd_all x t).2⟩
  obtain ⟨v, hv_unif, _, hv_eq⟩ :=
    exists_global_extension_of_ball (by positivity : 0 < s + ε) hM0 hu_hol hu_bdd_ball
  have hv_cont : Continuous v := hv_unif.continuous
  obtain ⟨C₁, C₂, hC₁0, hC₂0, h_diff⟩ :=
    uniform_second_diff_bound_unitBall (by positivity : 0 < s + ε) hM0 hu_hol hu_bdd_ball
  refine continuous_of_ball_eq_and_sphere_zero hv_cont (fun x hx t ↦ (hv_eq x hx t).symm)
    hu_zero_out fun x₀ hx₀ t₀ ↦ ?_
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := ⟨0, x₀, fun h ↦ by simp [← h] at hx₀⟩
  have hx₀_cl : x₀ ∈ closure (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    rw [closure_ball 0 one_ne_zero, Metric.mem_closedBall, dist_zero_right, hx₀]
  obtain ⟨xn, hxn_mem, hxn_lim⟩ := mem_closure_iff_seq_limit.mp hx₀_cl
  have hv_lim : Tendsto (fun k ↦ v (xn k, t₀)) atTop (nhds (v (x₀, t₀))) :=
    hv_cont.continuousAt.tendsto.comp (hxn_lim.prodMk_nhds tendsto_const_nhds)
  have hv_nonneg : 0 ≤ v (x₀, t₀) := ge_of_tendsto' hv_lim fun k ↦ by
    rw [hv_eq (xn k) (hxn_mem k) t₀]
    exact (hu_bdd_all (xn k) t₀).1
  let u_shift : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y τ ↦ u y (τ + t₀)
  let v_shift : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p ↦ v (p.1, p.2 + t₀)
  have hv_le : v_shift (x₀, 0) ≤ 0 :=
    not_pos_on_sphere_of_ball_eq (β := min (s + ε) 1) (u_lim := u_shift) (v_lim := v_shift)
      hs0 hs1 (lt_min (lt_add_of_pos_right s hε) hs1)
      zero_lt_one hM0 hC₁0 hC₂0
      (hv_cont.comp (continuous_fst.prodMk (continuous_snd.add continuous_const)))
      (fun x hx t ↦ (hv_eq x hx (t + t₀)).symm)
      (fun x hx t ↦ hu_zero_out x hx (t + t₀))
      (fun x t ↦ hu_bdd_all x (t + t₀))
      (fun x hx z σ _ hxm hxp hσ0 hσ1 ↦ by
        have h1 := h_diff x hx t₀ z σ hxm hxp hσ0 (by simpa using hσ1)
        simpa [u_shift, sub_eq_add_neg, add_comm] using h1)
      (fun x hx ↦ by
        change fractionalHeatOp n s (fun y τ ↦ u y (τ + t₀)) x 0 = f (u x (0 + t₀))
        rw [fractionalHeatOp_time_translate n s t₀ u x 0]
        exact hu_eq x hx (0 + t₀))
      hf_bdd hx₀
  have hv_le' : v (x₀, t₀) ≤ 0 := by simpa [v_shift] using hv_le
  exact le_antisymm hv_le' hv_nonneg

end Papers.arxiv_2306_11554

end

