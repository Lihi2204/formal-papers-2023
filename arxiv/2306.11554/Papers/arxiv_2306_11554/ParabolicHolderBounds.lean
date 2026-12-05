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

public import Papers.arxiv_2306_11554.Definitions
public import Papers.arxiv_2306_11554.KernelBounds
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Parabolic Hölder Continuity, Symmetric Second Differences, and Shifted Kernel Bounds

This module establishes polynomial-Gaussian absorption (`rpow_mul_exp_neg_le`), joint
continuity (`continuousOn_closedBall_Icc_of_isParabolicHolder`) and symmetric second-difference
estimates (`parabolic_second_diff_bound`) on parabolic cylinders for functions in
$C^{2\alpha,\alpha}_{x,t}$, together with shifted kernel integrability
(`integrableOn_symm_shifted_near`, `integrableOn_shifted_kernel_Ici`) and spatial
symmetrization (`spatialIntegral_symm_shift`).
-/

noncomputable section

namespace Papers.arxiv_2306_11554

open MeasureTheory Set Filter
open scoped Topology

public section

/-! ### Polynomial-Gaussian Absorption Bound -/

/-- For every $\alpha > 0$, there exists $C > 0$ such that
$a^\alpha e^{-a} \le C e^{-a/2}$ for all $a \ge 0$. -/
theorem rpow_mul_exp_neg_le {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a : ℝ}, 0 ≤ a → a ^ α * Real.exp (-a) ≤ C * Real.exp (-a / 2) := by
  let m : ℕ := Nat.ceil α
  have hm : α ≤ (m : ℝ) := Nat.le_ceil α
  have hpow_exp : ∀ {y : ℝ}, 0 ≤ y → y ^ m ≤ (m.factorial : ℝ) * Real.exp y := by
    intro y hy
    have hsum := Real.sum_le_exp_of_nonneg hy (m + 1)
    have hterm : y ^ m / (m.factorial : ℝ) ≤
        ∑ i ∈ Finset.range (m + 1), y ^ i / (i.factorial : ℝ) :=
      Finset.single_le_sum (fun i _ ↦ div_nonneg (pow_nonneg hy i) (Nat.cast_nonneg _))
        (Finset.mem_range.mpr (Nat.lt_succ_self m))
    have hfac : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    exact ((div_le_iff₀ hfac).mp (hterm.trans hsum)).trans_eq (mul_comm _ _)
  let C : ℝ := max 1 ((2 : ℝ) ^ m * (m.factorial : ℝ))
  refine ⟨C, by positivity, fun {a} ha ↦ ?_⟩
  have h1 : a ^ α * Real.exp (-a / 2) ≤ C := by
    rcases le_or_gt a 1 with ha1 | ha1
    · have ha_pow : a ^ α ≤ 1 := Real.rpow_le_one ha ha1 hα.le
      have hexp_le : Real.exp (-a / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      calc a ^ α * Real.exp (-a / 2) ≤ 1 * 1 :=
            mul_le_mul ha_pow hexp_le (Real.exp_pos _).le zero_le_one
        _ = 1 := mul_one 1
        _ ≤ C := le_max_left _ _
    · have ha_pow : a ^ α ≤ a ^ (m : ℝ) := Real.rpow_le_rpow_of_exponent_le ha1.le hm
      rw [Real.rpow_natCast] at ha_pow
      have hhalf : (a / 2) ^ m ≤ (m.factorial : ℝ) * Real.exp (a / 2) :=
        hpow_exp (by linarith)
      have hexp_inv : Real.exp (-a / 2) = (Real.exp (a / 2))⁻¹ := by
        rw [show (-a / 2 : ℝ) = -(a / 2) by ring, Real.exp_neg]
      have ha_m : a ^ m ≤ (2 : ℝ) ^ m * (m.factorial : ℝ) * Real.exp (a / 2) := by
        have h2m : a ^ m = (2 : ℝ) ^ m * (a / 2) ^ m := by
          rw [← mul_pow]; congr 1; ring
        rw [h2m]
        calc (2 : ℝ) ^ m * (a / 2) ^ m
            ≤ (2 : ℝ) ^ m * ((m.factorial : ℝ) * Real.exp (a / 2)) :=
              mul_le_mul_of_nonneg_left hhalf (by positivity)
          _ = (2 : ℝ) ^ m * (m.factorial : ℝ) * Real.exp (a / 2) := by ring
      calc a ^ α * Real.exp (-a / 2)
          ≤ a ^ m * Real.exp (-a / 2) :=
            mul_le_mul_of_nonneg_right ha_pow (Real.exp_pos _).le
        _ ≤ ((2 : ℝ) ^ m * (m.factorial : ℝ) * Real.exp (a / 2)) * (Real.exp (a / 2))⁻¹ := by
            rw [hexp_inv]
            exact mul_le_mul_of_nonneg_right ha_m (inv_nonneg.mpr (Real.exp_pos _).le)
        _ = (2 : ℝ) ^ m * (m.factorial : ℝ) := by
            rw [mul_assoc, mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one]
        _ ≤ C := le_max_right _ _
  calc a ^ α * Real.exp (-a)
      = (a ^ α * Real.exp (-a / 2)) * Real.exp (-a / 2) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2; ring
    _ ≤ C * Real.exp (-a / 2) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le

/-! ### Joint Continuity and Symmetric Second-Difference Bounds on Parabolic Cylinders -/

private lemma cylinder_compact_convex {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) (r t₀ ρ : ℝ) :
    IsCompact (Metric.closedBall x₀ r) ∧ Convex ℝ (Metric.closedBall x₀ r) ∧
      IsCompact (Set.Icc (t₀ - ρ) (t₀ + ρ)) ∧ Convex ℝ (Set.Icc (t₀ - ρ) (t₀ + ρ)) :=
  ⟨isCompact_closedBall x₀ r, convex_closedBall x₀ r, isCompact_Icc, convex_Icc _ _⟩

/-- Any function in $C^{2\alpha,\alpha}_{x,t}(\overline{B}_r(x_0) \times [t_0 - \rho, t_0 + \rho])$
with $r, \rho > 0$ is jointly continuous on
$\overline{B}_r(x_0) \times [t_0 - \rho, t_0 + \rho]$. -/
private theorem continuousOn_of_half_one {n : ℕ} {α : ℝ} (hα : 0 < α) (hhalf : ¬α ≤ 1 / 2)
    (hle1 : α ≤ 1) {x₀ : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    {t₀ ρ : ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu : IsParabolicHolder n α (Metric.closedBall x₀ r) (Set.Icc (t₀ - ρ) (t₀ + ρ)) u) :
    ContinuousOn (Function.uncurry u)
      (Metric.closedBall x₀ r ×ˢ Set.Icc (t₀ - ρ) (t₀ + ρ)) := by
  set Kx := Metric.closedBall x₀ r
  set Kt := Set.Icc (t₀ - ρ) (t₀ + ρ)
  obtain ⟨hKx_comp, hKx_conv, hKt_comp, _⟩ := cylinder_compact_convex x₀ r t₀ ρ
  rw [IsParabolicHolder_def] at hu
  simp only [hhalf, hle1, ↓reduceIte] at hu
  obtain ⟨C, hC0, hCt, hDiff, hDx, hDt_dx⟩ := hu
  have hx₀ : x₀ ∈ Kx := Metric.mem_closedBall_self hr.le
  have hcont_f0 : ContinuousOn (fun t ↦ ‖fderiv ℝ (fun z ↦ u z t) x₀‖) Kt := by
    rw [Metric.continuousOn_iff]
    intro t ht ε hε
    rcases eq_or_lt_of_le hC0 with rfl | hCpos
    · refine ⟨1, zero_lt_one, fun τ hτ _ ↦ ?_⟩
      have hdiff := hDt_dx x₀ hx₀ τ hτ t ht
      simp only [zero_mul] at hdiff
      exact lt_of_le_of_lt ((abs_norm_sub_norm_le _ _).trans hdiff) hε
    · refine ⟨(ε / (2 * C)) ^ (1 / (α - 1 / 2)),
        Real.rpow_pos_of_pos (by positivity) _, fun τ hτ hdist ↦ ?_⟩
      have hexp : 0 < α - 1 / 2 := by linarith
      have hle : |τ - t| ^ (α - 1 / 2) ≤ ε / (2 * C) := by
        calc |τ - t| ^ (α - 1 / 2)
            ≤ ((ε / (2 * C)) ^ (1 / (α - 1 / 2))) ^ (α - 1 / 2) :=
              Real.rpow_le_rpow (abs_nonneg _)
                (by simpa [Real.dist_eq] using hdist.le) hexp.le
          _ = ε / (2 * C) := by
              rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hexp.ne',
                Real.rpow_one]
      calc dist ‖fderiv ℝ (fun z ↦ u z τ) x₀‖ ‖fderiv ℝ (fun z ↦ u z t) x₀‖
          = |‖fderiv ℝ (fun z ↦ u z τ) x₀‖ - ‖fderiv ℝ (fun z ↦ u z t) x₀‖| :=
            Real.dist_eq _ _
        _ ≤ ‖fderiv ℝ (fun z ↦ u z τ) x₀ - fderiv ℝ (fun z ↦ u z t) x₀‖ :=
            abs_norm_sub_norm_le _ _
        _ ≤ C * |τ - t| ^ (α - 1 / 2) := hDt_dx x₀ hx₀ τ hτ t ht
        _ ≤ C * (ε / (2 * C)) := mul_le_mul_of_nonneg_left hle hC0
        _ = ε / 2 := by field_simp [hCpos.ne']
        _ < ε := half_lt_self hε
  obtain ⟨M₀, hM₀⟩ := hKt_comp.exists_bound_of_continuousOn hcont_f0
  let L : ℝ := max 1 (|M₀| + C * r ^ (2 * α - 1))
  have hL0 : 0 < L := by positivity
  have hL : ∀ x ∈ Kx, ∀ y ∈ Kx, ∀ t ∈ Kt, |u x t - u y t| ≤ L * ‖x - y‖ := by
    intro x hx y hy t ht
    have hbound : ∀ z ∈ Kx, ‖fderiv ℝ (fun w ↦ u w t) z‖ ≤ L := by
      intro z hz
      have hz_norm : ‖z - x₀‖ ≤ r := by
        simpa [Kx, Metric.mem_closedBall, dist_eq_norm] using hz
      have hf_x₀ : ‖fderiv ℝ (fun w ↦ u w t) x₀‖ ≤ |M₀| :=
        (le_of_eq (norm_norm _).symm).trans ((hM₀ t ht).trans (le_abs_self M₀))
      calc ‖fderiv ℝ (fun w ↦ u w t) z‖
          ≤ ‖fderiv ℝ (fun w ↦ u w t) x₀‖ +
              ‖fderiv ℝ (fun w ↦ u w t) z - fderiv ℝ (fun w ↦ u w t) x₀‖ :=
            norm_le_insert' _ _
        _ ≤ |M₀| + C * ‖z - x₀‖ ^ (2 * α - 1) :=
            add_le_add hf_x₀ (hDx z hz x₀ hx₀ t ht)
        _ ≤ |M₀| + C * r ^ (2 * α - 1) := by gcongr; linarith
        _ ≤ L := le_max_right _ _
    simpa [Real.norm_eq_abs] using
      hKx_conv.norm_image_sub_le_of_norm_fderiv_le (hDiff t ht) hbound hy hx
  rw [Metric.continuousOn_iff]
  intro p hp ε hε
  let C' : ℝ := max 1 C
  refine ⟨min (ε / (2 * L)) ((ε / (2 * C')) ^ (1 / α)),
    lt_min (by positivity) (Real.rpow_pos_of_pos (by positivity) _), fun q hq hdist ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hdist
  rw [Real.dist_eq, Function.uncurry_apply_pair, Function.uncurry_apply_pair]
  have hx_lt : ‖q.1 - p.1‖ < ε / (2 * L) :=
    (dist_eq_norm q.1 p.1) ▸ lt_of_lt_of_le hdist.1 (min_le_left _ _)
  have ht_lt : |q.2 - p.2| < (ε / (2 * C')) ^ (1 / α) :=
    (Real.dist_eq q.2 p.2) ▸ lt_of_lt_of_le hdist.2 (min_le_right _ _)
  have h1 : |u q.1 q.2 - u p.1 q.2| < ε / 2 :=
    (hL q.1 hq.1 p.1 hp.1 q.2 hq.2).trans_lt ((mul_lt_mul_of_pos_left hx_lt hL0).trans_eq
      (by field_simp [hL0.ne']))
  have h2 : |u p.1 q.2 - u p.1 p.2| ≤ ε / 2 := by
    have hpow : |q.2 - p.2| ^ α ≤ ε / (2 * C') := by
      calc |q.2 - p.2| ^ α
          ≤ ((ε / (2 * C')) ^ (1 / α)) ^ α :=
            Real.rpow_le_rpow (abs_nonneg _) ht_lt.le hα.le
        _ = ε / (2 * C') := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one]
    calc |u p.1 q.2 - u p.1 p.2|
        ≤ C * |q.2 - p.2| ^ α := hCt p.1 hp.1 q.2 hq.2 p.2 hp.2
      _ ≤ C' * |q.2 - p.2| ^ α := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ ≤ C' * (ε / (2 * C')) := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = ε / 2 := by field_simp [(by positivity : (0 : ℝ) < C').ne']
  calc |u q.1 q.2 - u p.1 p.2|
      ≤ |u q.1 q.2 - u p.1 q.2| + |u p.1 q.2 - u p.1 p.2| := abs_sub_le _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le h1 h2
    _ = ε := add_halves ε

/-- Any function in $C^{2\alpha,\alpha}_{x,t}(\overline{B}_r(x_0) \times [t_0 - \rho, t_0 + \rho])$
with $r, \rho > 0$ is jointly continuous on
$\overline{B}_r(x_0) \times [t_0 - \rho, t_0 + \rho]$. -/
theorem continuousOn_closedBall_Icc_of_isParabolicHolder {n : ℕ} :
    ∀ (k : ℕ) {α : ℝ} (_hα : 0 < α) (_hk : Nat.floor α = k)
      {x₀ : EuclideanSpace ℝ (Fin n)} {r : ℝ} (_hr : 0 < r)
      {t₀ ρ : ℝ} (_hρ : 0 < ρ)
      {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ},
      IsParabolicHolder n α (Metric.closedBall x₀ r) (Set.Icc (t₀ - ρ) (t₀ + ρ)) u →
      ContinuousOn (Function.uncurry u)
        (Metric.closedBall x₀ r ×ˢ Set.Icc (t₀ - ρ) (t₀ + ρ)) := by
  intro k
  induction k with
  | zero =>
    intro α hα hk x₀ r hr t₀ ρ hρ u hu
    set Kx := Metric.closedBall x₀ r
    set Kt := Set.Icc (t₀ - ρ) (t₀ + ρ)
    by_cases hhalf : α ≤ 1 / 2
    · rw [IsParabolicHolder_def] at hu
      simp only [hhalf, ↓reduceIte] at hu
      obtain ⟨C, hC0, hC⟩ := hu
      rw [Metric.continuousOn_iff]
      intro p hp ε hε
      rcases eq_or_lt_of_le hC0 with rfl | hCpos
      · refine ⟨1, zero_lt_one, fun q hq _ ↦ ?_⟩
        rw [Real.dist_eq, Function.uncurry_apply_pair, Function.uncurry_apply_pair]
        have hle := hC q.1 hq.1 q.2 hq.2 p.1 hp.1 p.2 hp.2
        simp only [zero_mul] at hle
        exact lt_of_le_of_lt hle hε
      · set δ : ℝ := min 1 ((ε / (2 * C)) ^ (1 / (2 * α)))
        have hδ_pos : 0 < δ := lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) _)
        refine ⟨min (δ / 2) ((δ / 2) ^ 2),
          lt_min (by positivity) (sq_pos_of_pos (by positivity)), fun q hq hdist ↦ ?_⟩
        rw [Prod.dist_eq, max_lt_iff] at hdist
        rw [Real.dist_eq, Function.uncurry_apply_pair, Function.uncurry_apply_pair]
        have hx_lt : ‖q.1 - p.1‖ < δ / 2 :=
          (dist_eq_norm q.1 p.1) ▸ lt_of_lt_of_le hdist.1 (min_le_left _ _)
        have ht_lt : |q.2 - p.2| < (δ / 2) ^ 2 :=
          (Real.dist_eq q.2 p.2) ▸ lt_of_lt_of_le hdist.2 (min_le_right _ _)
        have hsqrt_lt : Real.sqrt |q.2 - p.2| < δ / 2 := by
          rw [Real.sqrt_lt' (by positivity)]
          exact ht_lt
        have hsum_le : ‖q.1 - p.1‖ + Real.sqrt |q.2 - p.2| ≤ (ε / (2 * C)) ^ (1 / (2 * α)) :=
          (by linarith : ‖q.1 - p.1‖ + Real.sqrt |q.2 - p.2| ≤ δ).trans (min_le_right _ _)
        have hpow_le : (‖q.1 - p.1‖ + Real.sqrt |q.2 - p.2|) ^ (2 * α) ≤ ε / (2 * C) := by
          calc (‖q.1 - p.1‖ + Real.sqrt |q.2 - p.2|) ^ (2 * α)
              ≤ ((ε / (2 * C)) ^ (1 / (2 * α))) ^ (2 * α) :=
                Real.rpow_le_rpow (by positivity) hsum_le (by positivity)
            _ = (ε / (2 * C)) ^ ((1 / (2 * α)) * (2 * α)) :=
                (Real.rpow_mul (by positivity) _ _).symm
            _ = ε / (2 * C) := by
                have h2α : 2 * α ≠ 0 := by positivity
                rw [one_div_mul_cancel h2α, Real.rpow_one]
        calc |u q.1 q.2 - u p.1 p.2|
            ≤ C * (‖q.1 - p.1‖ + Real.sqrt |q.2 - p.2|) ^ (2 * α) :=
              hC q.1 hq.1 q.2 hq.2 p.1 hp.1 p.2 hp.2
          _ ≤ C * (ε / (2 * C)) := mul_le_mul_of_nonneg_left hpow_le hC0
          _ = ε / 2 := by field_simp [hCpos.ne']
          _ < ε := half_lt_self hε
    · have hle1 : α ≤ 1 := by
        by_contra hgt
        have h1 : 1 ≤ Nat.floor α := Nat.le_floor (by exact_mod_cast le_of_lt (not_le.mp hgt))
        omega
      exact continuousOn_of_half_one hα hhalf hle1 hr hu
  | succ k ih =>
    intro α hα hk x₀ r hr t₀ ρ hρ u hu
    have hα_ge1 : (1 : ℝ) ≤ α := by
      simpa using (Nat.le_floor_iff (n := 1) hα.le).mp (by omega)
    rcases eq_or_lt_of_le hα_ge1 with rfl | hα_gt
    · exact continuousOn_of_half_one zero_lt_one (by norm_num) le_rfl hr hu
    set Kx := Metric.closedBall x₀ r
    set Kt := Set.Icc (t₀ - ρ) (t₀ + ρ)
    obtain ⟨hKx_comp, hKx_conv, hKt_comp, hKt_conv⟩ := cylinder_compact_convex x₀ r t₀ ρ
    have hα_sub : 0 < α - 1 := by linarith
    have hk_sub : Nat.floor (α - 1) = k := by
      rw [Nat.floor_sub_one α, hk]; omega
    rw [IsParabolicHolder_def] at hu
    split_ifs at hu with hhalf hle1
    · linarith
    · linarith
    obtain ⟨hDiff_t, hDiff_x, hDiff_xx, hdt_holder, hdxx_holder⟩ := hu
    have hdt_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        deriv (fun τ ↦ u p.1 τ) p.2) (Kx ×ˢ Kt) :=
      ih hα_sub hk_sub hr hρ hdt_holder
    obtain ⟨Mt0, hMt0⟩ := (hKx_comp.prod hKt_comp).exists_bound_of_continuousOn hdt_cont
    let Mt : ℝ := max 1 |Mt0|
    have hMt_bound : ∀ x ∈ Kx, ∀ t ∈ Kt, |deriv (fun τ ↦ u x τ) t| ≤ Mt := by
      intro x hx t ht
      have h1 : |deriv (fun τ ↦ u x τ) t| ≤ |Mt0| :=
        (le_of_eq (Real.norm_eq_abs _).symm).trans ((hMt0 (x, t) ⟨hx, ht⟩).trans (le_abs_self Mt0))
      exact h1.trans (le_max_right _ _)
    have htime_lip : ∀ x ∈ Kx, ∀ t ∈ Kt, ∀ τ ∈ Kt, |u x t - u x τ| ≤ Mt * |t - τ| := by
      intro x hx t ht τ hτ
      simpa [Real.norm_eq_abs, Real.dist_eq] using
        Convex.norm_image_sub_le_of_norm_deriv_le (hDiff_t x hx)
          (fun s hs ↦ by rw [Real.norm_eq_abs]; exact hMt_bound x hx s hs) hKt_conv hτ ht
    let b := EuclideanSpace.basisFun (Fin n) ℝ
    have hd2_bound_ex : ∃ M₂ : ℝ, 0 < M₂ ∧
        ∀ t ∈ Kt, ∀ x ∈ Kx, ∀ v : EuclideanSpace ℝ (Fin n),
          ‖fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ u w t) z v) x‖ ≤ M₂ * ‖v‖ := by
      have hcomp : ∀ i j : Fin n, ∃ Mij : ℝ, 0 ≤ Mij ∧
          ∀ p ∈ Kx ×ˢ Kt,
            |fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ u w p.2) z (b i)) p.1 (b j)| ≤ Mij := by
        intro i j
        have hcont_ij := ih hα_sub hk_sub hr hρ (hdxx_holder (b i) (b j))
        obtain ⟨Mij, hMij⟩ := (hKx_comp.prod hKt_comp).exists_bound_of_continuousOn hcont_ij
        refine ⟨|Mij|, abs_nonneg _, fun p hp ↦ ?_⟩
        exact (le_of_eq (Real.norm_eq_abs _).symm).trans ((hMij p hp).trans (le_abs_self Mij))
      choose Mij hMij0 hMij using hcomp
      let M₂ : ℝ := max 1 (∑ i : Fin n, ∑ j : Fin n, Mij i j)
      refine ⟨M₂, by positivity, fun t ht x hx v ↦ ?_⟩
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
      have hv_eq : v = ∑ i : Fin n, v i • b i := (b.sum_repr v).symm
      have hw_eq : w = ∑ j : Fin n, w j • b j := (b.sum_repr w).symm
      have hbilin : fderiv ℝ (fun z ↦ fderiv ℝ (fun w' ↦ u w' t) z v) x w =
          ∑ i : Fin n, ∑ j : Fin n, (v i * w j) *
            fderiv ℝ (fun z ↦ fderiv ℝ (fun w' ↦ u w' t) z (b i)) x (b j) := by
        have hlin_v : (fun z ↦ fderiv ℝ (fun w' ↦ u w' t) z v) =
            ∑ i : Fin n, v i • (fun z ↦ fderiv ℝ (fun w' ↦ u w' t) z (b i)) := by
          ext z
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          conv_lhs => rw [hv_eq, map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_smul, smul_eq_mul]
        rw [hlin_v, fderiv_sum (fun i _ ↦ (hDiff_xx t ht (b i) x hx).const_smul _)]
        simp only [sum_apply, fderiv_const_smul (hDiff_xx t ht _ x hx),
          FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        conv_lhs =>
          arg 2; ext i
          rw [hw_eq, map_sum]
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, smul_eq_mul]; ring
      rw [Real.norm_eq_abs, hbilin]
      calc |∑ i : Fin n, ∑ j : Fin n, (v i * w j) *
              fderiv ℝ (fun z ↦ fderiv ℝ (fun w' ↦ u w' t) z (b i)) x (b j)|
          ≤ ∑ i : Fin n, ∑ j : Fin n, |(v i * w j) *
              fderiv ℝ (fun z ↦ fderiv ℝ (fun w' ↦ u w' t) z (b i)) x (b j)| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ i : Fin n, ∑ j : Fin n, (‖v‖ * ‖w‖) * Mij i j := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul, abs_mul]
            exact mul_le_mul (mul_le_mul (PiLp.norm_apply_le v i) (PiLp.norm_apply_le w j)
              (abs_nonneg _) (norm_nonneg _))
              (hMij i j (x, t) ⟨hx, ht⟩) (abs_nonneg _) (by positivity)
        _ = (∑ i : Fin n, ∑ j : Fin n, Mij i j) * ‖v‖ * ‖w‖ := by
            simp_rw [← Finset.mul_sum]; ring
        _ ≤ M₂ * ‖v‖ * ‖w‖ := by
            gcongr; exact le_max_right _ _
    obtain ⟨M₂, hM₂0, hM₂⟩ := hd2_bound_ex
    have hx₀ : x₀ ∈ Kx := Metric.mem_closedBall_self hr.le
    have ht₀ : t₀ ∈ Kt := ⟨by linarith, by linarith⟩
    have hdx_bound_ex : ∃ Mx : ℝ, 0 < Mx ∧
        ∀ t ∈ Kt, ∀ x ∈ Kx, ‖fderiv ℝ (fun z ↦ u z t) x‖ ≤ Mx := by
      have hcomp0 : ∀ i : Fin n, ∃ Ci : ℝ, 0 ≤ Ci ∧
          ∀ t ∈ Kt, |fderiv ℝ (fun z ↦ u z t) x₀ (b i)| ≤ Ci := by
        intro i
        let Ci : ℝ := (2 * Mt * (2 * ρ) + |u (x₀ + r • b i) t₀ - u x₀ t₀|) / r + M₂ * r
        refine ⟨Ci, by positivity, fun t ht ↦ ?_⟩
        have hbi_norm : ‖b i‖ = 1 := Orthonormal.norm_eq_one b.orthonormal i
        have hstep_mem : ∀ θ ∈ Set.Icc (0 : ℝ) r, x₀ + θ • b i ∈ Kx := by
          intro θ hθ
          simp only [Kx, Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left,
            norm_smul, Real.norm_eq_abs, hbi_norm, mul_one, abs_of_nonneg hθ.1]
          exact hθ.2
        let g : ℝ → ℝ := fun θ ↦ u (x₀ + θ • b i) t - θ * fderiv ℝ (fun z ↦ u z t) x₀ (b i)
        have hg_deriv : ∀ θ ∈ Set.Icc (0 : ℝ) r,
            HasDerivAt g (fderiv ℝ (fun z ↦ u z t) (x₀ + θ • b i) (b i) -
              fderiv ℝ (fun z ↦ u z t) x₀ (b i)) θ := by
          intro θ hθ
          have hline : HasDerivAt (fun s : ℝ ↦ x₀ + s • b i) (b i) θ := by
            simpa using ((hasDerivAt_id θ).smul_const (b i)).const_add x₀
          have h1 :=
            ((hDiff_x t ht (x₀ + θ • b i) (hstep_mem θ hθ)).hasFDerivAt.comp_hasDerivAt θ hline)
          have h2 : HasDerivAt (fun s : ℝ ↦ s * fderiv ℝ (fun z ↦ u z t) x₀ (b i))
              (fderiv ℝ (fun z ↦ u z t) x₀ (b i)) θ := by
            simpa using (hasDerivAt_id θ).mul_const (fderiv ℝ (fun z ↦ u z t) x₀ (b i))
          exact h1.sub h2
        have hg_bound : ∀ θ ∈ Set.Icc (0 : ℝ) r,
            ‖fderiv ℝ (fun z ↦ u z t) (x₀ + θ • b i) (b i) -
              fderiv ℝ (fun z ↦ u z t) x₀ (b i)‖ ≤ M₂ * r := by
          intro θ hθ
          have hlip := hKx_conv.norm_image_sub_le_of_norm_fderiv_le (hDiff_xx t ht (b i))
            (fun z hz ↦ by simpa [hbi_norm] using hM₂ t ht z hz (b i)) hx₀ (hstep_mem θ hθ)
          have hdist_θ : ‖(x₀ + θ • b i) - x₀‖ ≤ r := by
            simpa [Kx, Metric.mem_closedBall, dist_eq_norm] using hstep_mem θ hθ
          exact hlip.trans (mul_le_mul_of_nonneg_left hdist_θ hM₂0.le)
        have hmvt := (convex_Icc (0 : ℝ) r).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun θ hθ ↦ (hg_deriv θ hθ).hasDerivWithinAt) hg_bound
          ⟨le_rfl, hr.le⟩ ⟨hr.le, le_rfl⟩
        simp only [g, sub_zero, zero_smul, add_zero, zero_mul, Real.norm_eq_abs,
          abs_of_pos hr] at hmvt
        have hxr_mem : x₀ + r • b i ∈ Kx := hstep_mem r ⟨hr.le, le_rfl⟩
        have ht_dist : |t - t₀| ≤ 2 * ρ := by
          have ht1 := ht.1; have ht2 := ht.2
          rw [abs_le]; constructor <;> linarith
        have hu_diff : |u (x₀ + r • b i) t - u x₀ t| ≤
            2 * Mt * (2 * ρ) + |u (x₀ + r • b i) t₀ - u x₀ t₀| := by
          have htri : u (x₀ + r • b i) t - u x₀ t =
              (u (x₀ + r • b i) t - u (x₀ + r • b i) t₀) +
              (u (x₀ + r • b i) t₀ - u x₀ t₀) + (u x₀ t₀ - u x₀ t) := by ring
          have ha1 := abs_add_le (u (x₀ + r • b i) t - u (x₀ + r • b i) t₀)
            (u (x₀ + r • b i) t₀ - u x₀ t₀)
          have ha2 := abs_add_le ((u (x₀ + r • b i) t - u (x₀ + r • b i) t₀) +
            (u (x₀ + r • b i) t₀ - u x₀ t₀)) (u x₀ t₀ - u x₀ t)
          have hl1 := htime_lip (x₀ + r • b i) hxr_mem t ht t₀ ht₀
          have hl2 := htime_lip x₀ hx₀ t₀ ht₀ t ht
          rw [abs_sub_comm t₀ t] at hl2
          rw [htri]
          nlinarith [show (0 : ℝ) ≤ Mt by positivity]
        have hr_abs : r * |fderiv ℝ (fun z ↦ u z t) x₀ (b i)| ≤
            |u (x₀ + r • b i) t - u x₀ t| + M₂ * r * r := by
          rw [abs_le] at hmvt
          have h1 : r * fderiv ℝ (fun z ↦ u z t) x₀ (b i) ≤
              |u (x₀ + r • b i) t - u x₀ t| + M₂ * r * r := by
            linarith [le_abs_self (u (x₀ + r • b i) t - u x₀ t)]
          have h2 : -(|u (x₀ + r • b i) t - u x₀ t| + M₂ * r * r) ≤
              r * fderiv ℝ (fun z ↦ u z t) x₀ (b i) := by
            linarith [neg_le_abs (u (x₀ + r • b i) t - u x₀ t)]
          calc r * |fderiv ℝ (fun z ↦ u z t) x₀ (b i)|
              = |r * fderiv ℝ (fun z ↦ u z t) x₀ (b i)| := by rw [abs_mul, abs_of_pos hr]
            _ ≤ |u (x₀ + r • b i) t - u x₀ t| + M₂ * r * r := abs_le.mpr ⟨h2, h1⟩
        dsimp only [Ci]
        rw [div_add' _ _ _ hr.ne', le_div_iff₀ hr, mul_comm]
        exact hr_abs.trans (by linarith)
      choose Ci hCi0 hCi using hcomp0
      let C₀ : ℝ := ∑ i : Fin n, Ci i
      let Mx : ℝ := max 1 (C₀ + M₂ * r)
      refine ⟨Mx, by positivity, fun t ht x hx ↦ ?_⟩
      have hf0 : ‖fderiv ℝ (fun z ↦ u z t) x₀‖ ≤ C₀ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun i _ ↦ hCi0 i) fun w ↦ ?_
        have hw_eq : w = ∑ i : Fin n, w.ofLp i • b i := (b.sum_repr w).symm
        rw [Real.norm_eq_abs]
        conv_lhs => rw [hw_eq, map_sum]
        calc |∑ i : Fin n, fderiv ℝ (fun z ↦ u z t) x₀ (w.ofLp i • b i)|
            ≤ ∑ i : Fin n, |w.ofLp i * fderiv ℝ (fun z ↦ u z t) x₀ (b i)| := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
              rw [map_smul, smul_eq_mul]
          _ ≤ ∑ i : Fin n, ‖w‖ * Ci i := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [abs_mul]
              exact mul_le_mul (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w i)
                (hCi i t ht) (abs_nonneg _) (norm_nonneg _)
          _ = C₀ * ‖w‖ := by simp only [C₀, ← Finset.mul_sum]; ring
      have hx_norm : ‖x - x₀‖ ≤ r := by simpa [Kx, Metric.mem_closedBall, dist_eq_norm] using hx
      have hlip_x : ‖fderiv ℝ (fun z ↦ u z t) x - fderiv ℝ (fun z ↦ u z t) x₀‖ ≤ M₂ * r := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
        rw [sub_apply]
        have hw_lip := hKx_conv.norm_image_sub_le_of_norm_fderiv_le (hDiff_xx t ht w)
          (fun z hz ↦ hM₂ t ht z hz w) hx₀ hx
        calc ‖fderiv ℝ (fun z ↦ u z t) x w - fderiv ℝ (fun z ↦ u z t) x₀ w‖
            ≤ (M₂ * ‖w‖) * ‖x - x₀‖ := hw_lip
          _ ≤ (M₂ * ‖w‖) * r := mul_le_mul_of_nonneg_left hx_norm (by positivity)
          _ = M₂ * r * ‖w‖ := by ring
      calc ‖fderiv ℝ (fun z ↦ u z t) x‖
          ≤ ‖fderiv ℝ (fun z ↦ u z t) x₀‖ +
              ‖fderiv ℝ (fun z ↦ u z t) x - fderiv ℝ (fun z ↦ u z t) x₀‖ := norm_le_insert' _ _
        _ ≤ C₀ + M₂ * r := add_le_add hf0 hlip_x
        _ ≤ Mx := le_max_right _ _
    obtain ⟨Mx, hMx0, hMx⟩ := hdx_bound_ex
    rw [Metric.continuousOn_iff]
    intro p hp ε hε
    refine ⟨min (ε / (2 * Mx)) (ε / (2 * Mt)), lt_min (by positivity) (by positivity),
      fun q hq hdist ↦ ?_⟩
    rw [Prod.dist_eq, max_lt_iff] at hdist
    rw [Real.dist_eq, Function.uncurry_apply_pair, Function.uncurry_apply_pair]
    have hx_lt : ‖q.1 - p.1‖ < ε / (2 * Mx) :=
      (dist_eq_norm q.1 p.1) ▸ lt_of_lt_of_le hdist.1 (min_le_left _ _)
    have ht_lt : |q.2 - p.2| < ε / (2 * Mt) :=
      (Real.dist_eq q.2 p.2) ▸ lt_of_lt_of_le hdist.2 (min_le_right _ _)
    have h1 : |u q.1 q.2 - u p.1 q.2| < ε / 2 := by
      have hlip : |u q.1 q.2 - u p.1 q.2| ≤ Mx * ‖q.1 - p.1‖ := by
        simpa [Real.norm_eq_abs] using
          hKx_conv.norm_image_sub_le_of_norm_fderiv_le (hDiff_x q.2 hq.2) (hMx q.2 hq.2) hp.1 hq.1
      exact hlip.trans_lt ((mul_lt_mul_of_pos_left hx_lt hMx0).trans_eq (by field_simp [hMx0.ne']))
    have h2 : |u p.1 q.2 - u p.1 p.2| < ε / 2 :=
      (htime_lip p.1 hp.1 q.2 hq.2 p.2 hp.2).trans_lt
        ((mul_lt_mul_of_pos_left ht_lt (by positivity : (0 : ℝ) < Mt)).trans_eq
          (by field_simp [(by positivity : (0 : ℝ) < Mt).ne']))
    calc |u q.1 q.2 - u p.1 p.2|
        ≤ |u q.1 q.2 - u p.1 q.2| + |u p.1 q.2 - u p.1 p.2| := abs_sub_le _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := add_halves ε

/-! ### Unified Symmetric Parabolic Second-Difference Bound -/

/-- Unified symmetric parabolic second-difference bound on a parabolic cylinder
$\overline{B}_r(x_0) \times [t_0 - \rho, t_0 + \rho]$ for any $\alpha > 0$, reduced to
$\beta = \min(\alpha, 1) \in (0, 1]$. -/
theorem parabolic_second_diff_bound {n : ℕ} {α : ℝ} (hα : 0 < α)
    {x₀ : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    {t₀ ρ : ℝ} (hρ : 0 < ρ)
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu : IsParabolicHolder n α (Metric.closedBall x₀ r) (Set.Icc (t₀ - ρ) (t₀ + ρ)) u) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      (∀ x ∈ Metric.closedBall x₀ r, ∀ t ∈ Set.Icc (t₀ - ρ) (t₀ + ρ),
        ∀ τ ∈ Set.Icc (t₀ - ρ) (t₀ + ρ), |u x t - u x τ| ≤ C₁ * |t - τ| ^ min α 1) ∧
      (∀ x ∈ Metric.closedBall x₀ r, ∀ v : EuclideanSpace ℝ (Fin n),
        x + v ∈ Metric.closedBall x₀ r → x - v ∈ Metric.closedBall x₀ r →
        ∀ τ ∈ Set.Icc (t₀ - ρ) (t₀ + ρ),
          |u (x + v) τ + u (x - v) τ - 2 * u x τ| ≤ C₂ * ‖v‖ ^ (2 * min α 1)) := by
  set Kx := Metric.closedBall x₀ r
  set Kt := Set.Icc (t₀ - ρ) (t₀ + ρ)
  obtain ⟨hKx_comp, hKx_conv, hKt_comp, hKt_conv⟩ := cylinder_compact_convex x₀ r t₀ ρ
  rw [IsParabolicHolder_def] at hu
  split_ifs at hu with hhalf hle1
  · have hmin : min α 1 = α := min_eq_left (by linarith)
    rw [hmin]
    obtain ⟨C, hC0, hC⟩ := hu
    refine ⟨C, 2 * C, hC0, by positivity, ?_, ?_⟩
    · intro x hx t ht τ hτ
      have h := hC x hx t ht x hx τ hτ
      simp only [sub_self, norm_zero, zero_add] at h
      have hsqrt : (Real.sqrt |t - τ|) ^ (2 * α) = |t - τ| ^ α := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (abs_nonneg _)]
        congr 1; ring
      rwa [hsqrt] at h
    · intro x hx v hxv1 hxv2 τ hτ
      have h1 := hC (x + v) hxv1 τ hτ x hx τ hτ
      have h2 := hC (x - v) hxv2 τ hτ x hx τ hτ
      have hs1 : (x + v) - x = v := add_sub_cancel_left x v
      have hs2 : (x - v) - x = -v := sub_sub_cancel_left x v
      rw [hs1, sub_self τ, abs_zero, Real.sqrt_zero, add_zero] at h1
      rw [hs2, norm_neg, sub_self τ, abs_zero, Real.sqrt_zero, add_zero] at h2
      have htri : u (x + v) τ + u (x - v) τ - 2 * u x τ =
          (u (x + v) τ - u x τ) + (u (x - v) τ - u x τ) := by ring
      rw [htri]
      calc |(u (x + v) τ - u x τ) + (u (x - v) τ - u x τ)|
          ≤ |u (x + v) τ - u x τ| + |u (x - v) τ - u x τ| := abs_add_le _ _
        _ ≤ C * ‖v‖ ^ (2 * α) + C * ‖v‖ ^ (2 * α) := add_le_add h1 h2
        _ = (2 * C) * ‖v‖ ^ (2 * α) := by ring
  · have hmin : min α 1 = α := min_eq_left hle1
    rw [hmin]
    obtain ⟨C, hC0, hCt, hDiff, hDx, _⟩ := hu
    refine ⟨C, (2 : ℝ) ^ (2 * α - 1) * C, hC0, by positivity, hCt, ?_⟩
    intro x hx v hxv1 hxv2 τ hτ
    have hline_pos : ∀ θ ∈ Set.Icc (0 : ℝ) 1, x + θ • v ∈ Kx := by
      intro θ hθ
      have hconv := hKx_conv hx hxv1 (by linarith [hθ.2] : 0 ≤ 1 - θ) hθ.1 (by ring)
      convert hconv using 1; module
    have hline_neg : ∀ θ ∈ Set.Icc (0 : ℝ) 1, x - θ • v ∈ Kx := by
      intro θ hθ
      have hconv := hKx_conv hx hxv2 (by linarith [hθ.2] : 0 ≤ 1 - θ) hθ.1 (by ring)
      convert hconv using 1; module
    let h : ℝ → ℝ := fun θ ↦ u (x + θ • v) τ + u (x - θ • v) τ
    have hh_deriv : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt h (fderiv ℝ (fun z ↦ u z τ) (x + θ • v) v -
          fderiv ℝ (fun z ↦ u z τ) (x - θ • v) v) θ := by
      intro θ hθ
      have hp : HasDerivAt (fun s : ℝ ↦ x + s • v) v θ := by
        simpa using ((hasDerivAt_id θ).smul_const v).const_add x
      have hm : HasDerivAt (fun s : ℝ ↦ x - s • v) (-v) θ := by
        simpa [sub_eq_add_neg] using (((hasDerivAt_id θ).smul_const v).neg).const_add x
      have h1 := ((hDiff τ hτ (x + θ • v) (hline_pos θ hθ)).hasFDerivAt.comp_hasDerivAt θ hp)
      have h2 := ((hDiff τ hτ (x - θ • v) (hline_neg θ hθ)).hasFDerivAt.comp_hasDerivAt θ hm)
      convert h1.add h2 using 1
      · ext s; simp [h, sub_eq_add_neg]
      · simp [map_neg, sub_eq_add_neg]
    have hh_bound : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
        ‖fderiv ℝ (fun z ↦ u z τ) (x + θ • v) v -
          fderiv ℝ (fun z ↦ u z τ) (x - θ • v) v‖ ≤ (2 : ℝ) ^ (2 * α - 1) * C * ‖v‖ ^ (2 * α) := by
      intro θ hθ
      have hexp : 0 < 2 * α - 1 := by linarith
      have hdiff_pts : (x + θ • v) - (x - θ • v) = (2 * θ) • v := by module
      have hnorm_pts : ‖(x + θ • v) - (x - θ • v)‖ ≤ 2 * ‖v‖ := by
        rw [hdiff_pts, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hθ.1])]
        nlinarith [norm_nonneg v, hθ.2]
      calc ‖fderiv ℝ (fun z ↦ u z τ) (x + θ • v) v -
              fderiv ℝ (fun z ↦ u z τ) (x - θ • v) v‖
          = ‖(fderiv ℝ (fun z ↦ u z τ) (x + θ • v) -
              fderiv ℝ (fun z ↦ u z τ) (x - θ • v)) v‖ := rfl
        _ ≤ ‖fderiv ℝ (fun z ↦ u z τ) (x + θ • v) -
              fderiv ℝ (fun z ↦ u z τ) (x - θ • v)‖ * ‖v‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (C * ‖(x + θ • v) - (x - θ • v)‖ ^ (2 * α - 1)) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (hDx _ (hline_pos θ hθ) _ (hline_neg θ hθ) τ hτ)
              (norm_nonneg v)
        _ ≤ (C * (2 * ‖v‖) ^ (2 * α - 1)) * ‖v‖ := by
            gcongr
        _ = (2 : ℝ) ^ (2 * α - 1) * C * (‖v‖ ^ (2 * α - 1) * ‖v‖) := by
            rw [Real.mul_rpow zero_le_two (norm_nonneg v)]; ring
        _ = (2 : ℝ) ^ (2 * α - 1) * C * ‖v‖ ^ (2 * α) := by
            rcases eq_or_lt_of_le (norm_nonneg v) with hv0 | hvpos
            · rw [← hv0, Real.zero_rpow hexp.ne', Real.zero_rpow (by positivity), zero_mul,
                mul_zero]
            · congr 1
              conv_rhs => rw [show (2 * α : ℝ) = (2 * α - 1) + 1 by ring,
                Real.rpow_add hvpos, Real.rpow_one]
    have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun θ hθ ↦ (hh_deriv θ hθ).hasDerivWithinAt) hh_bound
      ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
    dsimp only [h] at hmvt
    rw [one_smul, zero_smul, add_zero, sub_zero, zero_sub, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_neg, abs_one, mul_one] at hmvt
    have heq : |u (x + v) τ + u (x - v) τ - 2 * u x τ| =
        |u x τ + u x τ - (u (x + v) τ + u (x - v) τ)| := by
      rw [← abs_neg]; congr 1; ring
    rwa [heq]
  · have hα_gt : 1 < α := by linarith
    have hmin : min α 1 = 1 := min_eq_right hα_gt.le
    rw [hmin]
    obtain ⟨hDiff_t, hDiff_x, hDiff_xx, hdt_holder, hdxx_holder⟩ := hu
    have hk_sub : Nat.floor (α - 1) = Nat.floor α - 1 := Nat.floor_sub_one α
    have hdt_cont := continuousOn_closedBall_Icc_of_isParabolicHolder
      (Nat.floor α - 1) (by linarith) hk_sub hr hρ hdt_holder
    obtain ⟨Mt0, hMt0⟩ := (hKx_comp.prod hKt_comp).exists_bound_of_continuousOn hdt_cont
    let Mt : ℝ := max 1 |Mt0|
    let b := EuclideanSpace.basisFun (Fin n) ℝ
    have hcomp : ∀ i j : Fin n, ∃ Mij : ℝ, 0 ≤ Mij ∧
        ∀ p ∈ Kx ×ˢ Kt,
          |fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ u w p.2) z (b i)) p.1 (b j)| ≤ Mij := by
      intro i j
      have hcont_ij := continuousOn_closedBall_Icc_of_isParabolicHolder
        (Nat.floor α - 1) (by linarith) hk_sub hr hρ (hdxx_holder (b i) (b j))
      obtain ⟨Mij, hMij⟩ := (hKx_comp.prod hKt_comp).exists_bound_of_continuousOn hcont_ij
      refine ⟨|Mij|, abs_nonneg _, fun p hp ↦ ?_⟩
      exact (le_of_eq (Real.norm_eq_abs _).symm).trans ((hMij p hp).trans (le_abs_self Mij))
    choose Mij hMij0 hMij using hcomp
    let M₂ : ℝ := max 1 (∑ i : Fin n, ∑ j : Fin n, Mij i j)
    have hM₂_bound : ∀ t ∈ Kt, ∀ x ∈ Kx, ∀ v : EuclideanSpace ℝ (Fin n),
        ‖fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ u w t) z v) x‖ ≤ M₂ * ‖v‖ := by
      intro t ht x hx v
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
      have hv_eq : v = ∑ i : Fin n, v i • b i := (b.sum_repr v).symm
      have hw_eq : w = ∑ j : Fin n, w j • b j := (b.sum_repr w).symm
      have hbilin : fderiv ℝ (fun z ↦ fderiv ℝ (fun w' ↦ u w' t) z v) x w =
          ∑ i : Fin n, ∑ j : Fin n, (v i * w j) *
            fderiv ℝ (fun z ↦ fderiv ℝ (fun w' ↦ u w' t) z (b i)) x (b j) := by
        have hlin_v : (fun z ↦ fderiv ℝ (fun w' ↦ u w' t) z v) =
            ∑ i : Fin n, v i • (fun z ↦ fderiv ℝ (fun w' ↦ u w' t) z (b i)) := by
          ext z
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          conv_lhs => rw [hv_eq, map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_smul, smul_eq_mul]
        rw [hlin_v, fderiv_sum (fun i _ ↦ (hDiff_xx t ht (b i) x hx).const_smul _)]
        simp only [sum_apply, fderiv_const_smul (hDiff_xx t ht _ x hx),
          FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        conv_lhs =>
          arg 2; ext i
          rw [hw_eq, map_sum]
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, smul_eq_mul]; ring
      rw [Real.norm_eq_abs, hbilin]
      calc |∑ i : Fin n, ∑ j : Fin n, (v i * w j) *
              fderiv ℝ (fun z ↦ fderiv ℝ (fun w' ↦ u w' t) z (b i)) x (b j)|
          ≤ ∑ i : Fin n, ∑ j : Fin n, |(v i * w j) *
              fderiv ℝ (fun z ↦ fderiv ℝ (fun w' ↦ u w' t) z (b i)) x (b j)| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ i : Fin n, ∑ j : Fin n, (‖v‖ * ‖w‖) * Mij i j := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul, abs_mul]
            exact mul_le_mul (mul_le_mul (PiLp.norm_apply_le v i) (PiLp.norm_apply_le w j)
              (abs_nonneg _) (norm_nonneg _))
              (hMij i j (x, t) ⟨hx, ht⟩) (abs_nonneg _) (by positivity)
        _ = (∑ i : Fin n, ∑ j : Fin n, Mij i j) * ‖v‖ * ‖w‖ := by
            simp_rw [← Finset.mul_sum]; ring
        _ ≤ M₂ * ‖v‖ * ‖w‖ := by
            gcongr; exact le_max_right _ _
    refine ⟨Mt, 2 * M₂, by positivity, by positivity, ?_, ?_⟩
    · intro x hx t ht τ hτ
      rw [Real.rpow_one]
      have hderiv_le : ∀ s ∈ Kt, ‖deriv (fun τ' ↦ u x τ') s‖ ≤ Mt := fun s hs ↦ by
        have h1 : |deriv (fun τ' ↦ u x τ') s| ≤ |Mt0| :=
          (le_of_eq (Real.norm_eq_abs _).symm).trans
            ((hMt0 (x, s) ⟨hx, hs⟩).trans (le_abs_self Mt0))
        rw [Real.norm_eq_abs]
        exact h1.trans (le_max_right _ _)
      simpa [Real.norm_eq_abs, Real.dist_eq] using
        Convex.norm_image_sub_le_of_norm_deriv_le (hDiff_t x hx) hderiv_le hKt_conv hτ ht
    · intro x hx v hxv1 hxv2 τ hτ
      have hline_pos : ∀ θ ∈ Set.Icc (0 : ℝ) 1, x + θ • v ∈ Kx := by
        intro θ hθ
        have hconv := hKx_conv hx hxv1 (by linarith [hθ.2] : 0 ≤ 1 - θ) hθ.1 (by ring)
        convert hconv using 1; module
      have hline_neg : ∀ θ ∈ Set.Icc (0 : ℝ) 1, x - θ • v ∈ Kx := by
        intro θ hθ
        have hconv := hKx_conv hx hxv2 (by linarith [hθ.2] : 0 ≤ 1 - θ) hθ.1 (by ring)
        convert hconv using 1; module
      let h : ℝ → ℝ := fun θ ↦ u (x + θ • v) τ + u (x - θ • v) τ
      have hh_deriv : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
          HasDerivAt h (fderiv ℝ (fun z ↦ u z τ) (x + θ • v) v -
            fderiv ℝ (fun z ↦ u z τ) (x - θ • v) v) θ := by
        intro θ hθ
        have hp : HasDerivAt (fun s : ℝ ↦ x + s • v) v θ := by
          simpa using ((hasDerivAt_id θ).smul_const v).const_add x
        have hm : HasDerivAt (fun s : ℝ ↦ x - s • v) (-v) θ := by
          simpa [sub_eq_add_neg, neg_smul] using ((hasDerivAt_id θ).smul_const (-v)).const_add x
        have h1 := ((hDiff_x τ hτ (x + θ • v) (hline_pos θ hθ)).hasFDerivAt.comp θ hp).hasDerivAt
        have h2 := ((hDiff_x τ hτ (x - θ • v) (hline_neg θ hθ)).hasFDerivAt.comp θ hm).hasDerivAt
        convert h1.add h2 using 1
        · ext s; rfl
        · simp [map_neg]; ring
      have hh_bound : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
          ‖fderiv ℝ (fun z ↦ u z τ) (x + θ • v) v -
            fderiv ℝ (fun z ↦ u z τ) (x - θ • v) v‖ ≤ (2 * M₂) * ‖v‖ ^ ((2 : ℝ) * 1) := by
        intro θ hθ
        have hdiff_pts : (x + θ • v) - (x - θ • v) = (2 * θ) • v := by module
        have hnorm_pts : ‖(x + θ • v) - (x - θ • v)‖ ≤ 2 * ‖v‖ := by
          rw [hdiff_pts, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hθ.1])]
          nlinarith [norm_nonneg v, hθ.2]
        have hlip := hKx_conv.norm_image_sub_le_of_norm_fderiv_le (hDiff_xx τ hτ v)
          (fun z hz ↦ hM₂_bound τ hτ z hz v) (hline_neg θ hθ) (hline_pos θ hθ)
        rw [mul_one, Real.rpow_two]
        calc ‖fderiv ℝ (fun z ↦ u z τ) (x + θ • v) v -
                fderiv ℝ (fun z ↦ u z τ) (x - θ • v) v‖
            ≤ (M₂ * ‖v‖) * ‖(x + θ • v) - (x - θ • v)‖ := hlip
          _ ≤ (M₂ * ‖v‖) * (2 * ‖v‖) :=
              mul_le_mul_of_nonneg_left hnorm_pts (by positivity)
          _ = (2 * M₂) * ‖v‖ ^ 2 := by ring
      have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun θ hθ ↦ (hh_deriv θ hθ).hasDerivWithinAt) hh_bound
        ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
      dsimp only [h] at hmvt
      rw [one_smul, zero_smul, add_zero, sub_zero, zero_sub, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_neg, abs_one, mul_one] at hmvt
      have heq : |u (x + v) τ + u (x - v) τ - 2 * u x τ| =
          |u x τ + u x τ - (u (x + v) τ + u (x - v) τ)| := by
        rw [← abs_neg]; congr 1; ring
      rwa [heq]

/-! ### Local Singular-Integral Well-Definedness of $(\partial_t - \Delta)^s$ -/

/-- Auxiliary shifted Gaussian-power radial bound on $(z, \sigma) \in \mathbb{R}^n \times (0, r^2)$:
for any $\beta > s > 0$, $(|u_t| \le C_1 \sigma^\beta$ and $|u_{xx}| \le C_2 \|z\|^{2\beta})$
implies the symmetrized shifted integrand is dominated by an integrable function on
$\mathbb{R}^n \times (0, r^2)$. -/
theorem integrableOn_symm_shifted_near {n : ℕ} {s β : ℝ} (hs0 : 0 < s) (hsβ : s < β)
    {r C₁ C₂ : ℝ} (hr : 0 < r) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) :
    IntegrableOn
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        (C₁ * p.2 ^ β + (1 / 2 : ℝ) * (C₂ * ‖p.1‖ ^ (2 * β))) *
          (Real.exp (-‖p.1‖ ^ 2 / (4 * p.2)) / p.2 ^ ((n : ℝ) / 2 + 1 + s)))
      (Set.univ ×ˢ Set.Ioo (0 : ℝ) (r ^ 2)) := by
  have hβ0 : 0 < β := lt_trans hs0 hsβ
  obtain ⟨C_abs, hC_abs0, h_abs⟩ := rpow_mul_exp_neg_le hβ0
  let A : ℝ := C₁ + (1 / 2 : ℝ) * C₂ * 4 ^ β * C_abs
  have hA0 : 0 ≤ A := by positivity
  have hdom : IntegrableOn
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        A * Real.exp (-(1 / (8 * p.2)) * ‖(0 : EuclideanSpace ℝ (Fin n)) - p.1‖ ^ 2) *
          p.2 ^ (-((n : ℝ) / 2 + 1 + s - β)))
      (Set.univ ×ˢ Set.Ioo (0 : ℝ) (r ^ 2)) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict,
      Measure.restrict_univ, integrable_prod_iff']
    · refine ⟨?_, ?_⟩
      · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with σ hσ
        have hσ0 : 0 < σ := hσ.1
        have ha : 0 < 1 / (8 * σ) := by positivity
        have h1 := (integrable_gaussian_euclidean n ha 0).const_mul A
        simpa [mul_comm, mul_left_comm, mul_assoc] using
          h1.mul_const (σ ^ (-((n : ℝ) / 2 + 1 + s - β)))
      · have hint_σ : IntegrableOn
            (fun σ : ℝ ↦ A * (8 * Real.pi) ^ ((n : ℝ) / 2) * σ ^ (-1 + (β - s)))
            (Set.Ioo (0 : ℝ) (r ^ 2)) := by
          refine ((intervalIntegral.integrableOn_Ioo_rpow_iff (sq_pos_of_pos hr)).mpr
            (by linarith)).const_mul _
        refine hint_σ.congr_fun (fun σ hσ ↦ ?_) measurableSet_Ioo
        have hσ0 : 0 < σ := hσ.1
        have ha : 0 < 1 / (8 * σ) := by positivity
        have hnorm_in : (∫ x : EuclideanSpace ℝ (Fin n),
            ‖A * Real.exp (-(1 / (8 * (x, σ).2)) *
                ‖(0 : EuclideanSpace ℝ (Fin n)) - (x, σ).1‖ ^ 2) *
              (x, σ).2 ^ (-((n : ℝ) / 2 + 1 + s - β))‖) =
            ∫ y : EuclideanSpace ℝ (Fin n),
              A * Real.exp (-(1 / (8 * σ)) * ‖(0 : EuclideanSpace ℝ (Fin n)) - y‖ ^ 2) *
                σ ^ (-((n : ℝ) / 2 + 1 + s - β)) :=
          integral_congr_ae
            (Filter.Eventually.of_forall fun y ↦ Real.norm_of_nonneg (by positivity))
        rw [hnorm_in, integral_mul_const, integral_const_mul, integral_gaussian_euclidean n ha 0]
        have hpi : Real.pi / (1 / (8 * σ)) = (8 * Real.pi) * σ := by field_simp
        rw [hpi, Real.mul_rpow (by positivity) hσ0.le, Real.rpow_neg hσ0.le]
        have hpow : σ ^ ((n : ℝ) / 2 + 1 + s - β) =
            σ ^ ((n : ℝ) / 2) * σ ^ (1 - (β - s)) := by
          rw [← Real.rpow_add hσ0]; congr 1; ring
        have hneg : σ ^ (-1 + (β - s)) = (σ ^ (1 - (β - s)))⁻¹ := by
          rw [show (-1 + (β - s) : ℝ) = -(1 - (β - s)) by ring, Real.rpow_neg hσ0.le]
        dsimp only
        rw [hpow, hneg]
        have hne : σ ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hσ0 _).ne'
        field_simp
    · simp_rw [div_eq_mul_inv, one_mul]
      exact ((measurable_const.mul (Real.measurable_exp.comp
        ((measurable_inv.comp
          (measurable_const.mul (measurable_snd (α := EuclideanSpace ℝ (Fin n)) (β := ℝ)))).neg.mul
          ((measurable_const.sub measurable_fst).norm.pow_const 2)))).mul
        ((measurable_snd (α := EuclideanSpace ℝ (Fin n)) (β := ℝ)).pow_const
          (-((n : ℝ) / 2 + 1 + s - β)))).aestronglyMeasurable
  have hmeas_lhs : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        (C₁ * p.2 ^ β + (1 / 2 : ℝ) * (C₂ * ‖p.1‖ ^ (2 * β))) *
          (Real.exp (-‖p.1‖ ^ 2 / (4 * p.2)) / p.2 ^ ((n : ℝ) / 2 + 1 + s))) volume := by
    simp_rw [div_eq_mul_inv, one_mul]
    exact (((measurable_const.mul
        ((measurable_snd (α := EuclideanSpace ℝ (Fin n)) (β := ℝ)).pow_const β)).add
      (measurable_const.mul (measurable_const.mul (measurable_fst.norm.pow_const (2 * β))))).mul
      ((Real.measurable_exp.comp ((measurable_fst.norm.pow_const 2).neg.mul
        (measurable_inv.comp (measurable_const.mul
          (measurable_snd (α := EuclideanSpace ℝ (Fin n)) (β := ℝ)))))).mul
        (measurable_inv.comp ((measurable_snd (α := EuclideanSpace ℝ (Fin n)) (β := ℝ)).pow_const
          ((n : ℝ) / 2 + 1 + s))))).aestronglyMeasurable
  refine hdom.mono' hmeas_lhs.restrict ?_
  filter_upwards
    [ae_restrict_mem (MeasurableSet.prod MeasurableSet.univ measurableSet_Ioo)] with p hp
  simp only [mem_prod, mem_univ, true_and, mem_Ioo] at hp
  have hσ0 : 0 < p.2 := hp.1
  rw [Real.norm_of_nonneg (by positivity)]
  have ha0 : 0 ≤ ‖p.1‖ ^ 2 / (4 * p.2) := by positivity
  have hz_pow : ‖p.1‖ ^ (2 * β) = (4 * p.2) ^ β * (‖p.1‖ ^ 2 / (4 * p.2)) ^ β := by
    rw [← Real.mul_rpow (by positivity) ha0, mul_div_cancel₀ _ (by positivity)]
    rw [← Real.rpow_natCast ‖p.1‖ 2, ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat]
  have habs_p := h_abs ha0
  have hexp_half : -‖p.1‖ ^ 2 / (4 * p.2) ≤ -(1 / (8 * p.2)) * ‖p.1‖ ^ 2 := by
    have h1 : ‖p.1‖ ^ 2 / (8 * p.2) ≤ ‖p.1‖ ^ 2 / (4 * p.2) := by gcongr; linarith
    have h2 : (1 / (8 * p.2)) * ‖p.1‖ ^ 2 = ‖p.1‖ ^ 2 / (8 * p.2) := by ring
    rw [neg_div]; linarith
  have hexp_le1 : Real.exp (-‖p.1‖ ^ 2 / (4 * p.2)) ≤
      Real.exp (-(1 / (8 * p.2)) * ‖p.1‖ ^ 2) := Real.exp_le_exp.mpr hexp_half
  have hexp_le2 : -(‖p.1‖ ^ 2 / (4 * p.2)) / 2 = -(1 / (8 * p.2)) * ‖p.1‖ ^ 2 := by ring
  have hbrack : (C₁ * p.2 ^ β + (1 / 2 : ℝ) * (C₂ * ‖p.1‖ ^ (2 * β))) *
      Real.exp (-‖p.1‖ ^ 2 / (4 * p.2)) ≤
      A * p.2 ^ β * Real.exp (-(1 / (8 * p.2)) * ‖p.1‖ ^ 2) := by
    have ht1 : C₁ * p.2 ^ β * Real.exp (-‖p.1‖ ^ 2 / (4 * p.2)) ≤
        C₁ * p.2 ^ β * Real.exp (-(1 / (8 * p.2)) * ‖p.1‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hexp_le1 (by positivity)
    have ht2 : (1 / 2 : ℝ) * (C₂ * ‖p.1‖ ^ (2 * β)) * Real.exp (-‖p.1‖ ^ 2 / (4 * p.2)) ≤
        (1 / 2 : ℝ) * C₂ * 4 ^ β * C_abs * p.2 ^ β * Real.exp (-(1 / (8 * p.2)) * ‖p.1‖ ^ 2) := by
      calc (1 / 2 : ℝ) * (C₂ * ‖p.1‖ ^ (2 * β)) * Real.exp (-‖p.1‖ ^ 2 / (4 * p.2))
          = ((1 / 2 : ℝ) * C₂ * 4 ^ β * p.2 ^ β) *
              ((‖p.1‖ ^ 2 / (4 * p.2)) ^ β * Real.exp (-(‖p.1‖ ^ 2 / (4 * p.2)))) := by
            rw [hz_pow, Real.mul_rpow (by positivity) hσ0.le, neg_div]
            ring
        _ ≤ ((1 / 2 : ℝ) * C₂ * 4 ^ β * p.2 ^ β) *
              (C_abs * Real.exp (-(‖p.1‖ ^ 2 / (4 * p.2)) / 2)) :=
            mul_le_mul_of_nonneg_left habs_p (by positivity)
        _ = (1 / 2 : ℝ) * C₂ * 4 ^ β * C_abs * p.2 ^ β *
              Real.exp (-(1 / (8 * p.2)) * ‖p.1‖ ^ 2) := by
            rw [hexp_le2]; ring
    calc (C₁ * p.2 ^ β + (1 / 2 : ℝ) * (C₂ * ‖p.1‖ ^ (2 * β))) *
            Real.exp (-‖p.1‖ ^ 2 / (4 * p.2))
        = C₁ * p.2 ^ β * Real.exp (-‖p.1‖ ^ 2 / (4 * p.2)) +
            (1 / 2 : ℝ) * (C₂ * ‖p.1‖ ^ (2 * β)) * Real.exp (-‖p.1‖ ^ 2 / (4 * p.2)) := by ring
      _ ≤ C₁ * p.2 ^ β * Real.exp (-(1 / (8 * p.2)) * ‖p.1‖ ^ 2) +
            (1 / 2 : ℝ) * C₂ * 4 ^ β * C_abs * p.2 ^ β *
              Real.exp (-(1 / (8 * p.2)) * ‖p.1‖ ^ 2) := add_le_add ht1 ht2
      _ = A * p.2 ^ β * Real.exp (-(1 / (8 * p.2)) * ‖p.1‖ ^ 2) := by simp only [A]; ring
  have hden_pos : 0 < p.2 ^ ((n : ℝ) / 2 + 1 + s) := Real.rpow_pos_of_pos hσ0 _
  calc (C₁ * p.2 ^ β + (1 / 2 : ℝ) * (C₂ * ‖p.1‖ ^ (2 * β))) *
          (Real.exp (-‖p.1‖ ^ 2 / (4 * p.2)) / p.2 ^ ((n : ℝ) / 2 + 1 + s))
      = ((C₁ * p.2 ^ β + (1 / 2 : ℝ) * (C₂ * ‖p.1‖ ^ (2 * β))) *
          Real.exp (-‖p.1‖ ^ 2 / (4 * p.2))) / p.2 ^ ((n : ℝ) / 2 + 1 + s) := by ring
    _ ≤ (A * p.2 ^ β * Real.exp (-(1 / (8 * p.2)) * ‖p.1‖ ^ 2)) /
          p.2 ^ ((n : ℝ) / 2 + 1 + s) := div_le_div_of_nonneg_right hbrack hden_pos.le
    _ = A * Real.exp (-(1 / (8 * p.2)) * ‖(0 : EuclideanSpace ℝ (Fin n)) - p.1‖ ^ 2) *
          p.2 ^ (-((n : ℝ) / 2 + 1 + s - β)) := by
        simp only [zero_sub, norm_neg]
        rw [Real.rpow_neg hσ0.le]
        have hpow : p.2 ^ ((n : ℝ) / 2 + 1 + s) =
            p.2 ^ β * p.2 ^ ((n : ℝ) / 2 + 1 + s - β) := by
          rw [← Real.rpow_add hσ0]; congr 1; ring
        rw [hpow]
        have hβ_ne : p.2 ^ β ≠ 0 := (Real.rpow_pos_of_pos hσ0 _).ne'
        have hrem_ne : p.2 ^ ((n : ℝ) / 2 + 1 + s - β) ≠ 0 := (Real.rpow_pos_of_pos hσ0 _).ne'
        field_simp

/-- Far-time integrability of the shifted fractional heat kernel on
$\mathbb{R}^n \times [\rho, \infty)$ for any $\rho > 0$ and $s > 0$. -/
theorem integrableOn_shifted_kernel_Ici {n : ℕ} {s ρ : ℝ} (hs0 : 0 < s) (hρ : 0 < ρ) :
    IntegrableOn
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        Real.exp (-‖p.1‖ ^ 2 / (4 * p.2)) / p.2 ^ ((n : ℝ) / 2 + 1 + s))
      (Set.univ ×ˢ Set.Ici ρ) := by
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict,
    Measure.restrict_univ, integrable_prod_iff']
  · refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ici] with σ hσ
      simp only [mem_Ici] at hσ
      have hσ0 : 0 < σ := lt_of_lt_of_le hρ hσ
      have ha : 0 < 1 / (4 * σ) := by positivity
      have h1 := integrable_gaussian_euclidean n ha 0
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
        h1.div_const (σ ^ ((n : ℝ) / 2 + 1 + s))
    · have hint_σ : IntegrableOn (fun σ : ℝ ↦ (4 * Real.pi) ^ ((n : ℝ) / 2) * σ ^ (-1 - s))
          (Set.Ici ρ) :=
        ((integrableOn_Ioi_rpow_of_lt (by linarith) hρ).congr_set_ae
          Ioi_ae_eq_Ici.symm).const_mul _
      refine hint_σ.congr_fun (fun σ hσ ↦ ?_) measurableSet_Ici
      simp only [mem_Ici] at hσ
      have hσ0 : 0 < σ := lt_of_lt_of_le hρ hσ
      have ha : 0 < 1 / (4 * σ) := by positivity
      have hnorm_in : (∫ x : EuclideanSpace ℝ (Fin n),
          ‖Real.exp (-‖(x, σ).1‖ ^ 2 / (4 * (x, σ).2)) /
            (x, σ).2 ^ ((n : ℝ) / 2 + 1 + s)‖) =
          ∫ y : EuclideanSpace ℝ (Fin n),
            Real.exp (-‖y‖ ^ 2 / (4 * σ)) / σ ^ ((n : ℝ) / 2 + 1 + s) :=
        integral_congr_ae
          (Filter.Eventually.of_forall fun y ↦ Real.norm_of_nonneg (by positivity))
      rw [hnorm_in]
      simp_rw [div_eq_mul_inv]
      rw [integral_mul_const]
      have hgauss : (∫ a : EuclideanSpace ℝ (Fin n),
          Real.exp (-‖a‖ ^ 2 * (4 * σ)⁻¹)) = (Real.pi / (1 / (4 * σ))) ^ ((n : ℝ) / 2) := by
        simpa [div_eq_mul_inv, mul_comm] using integral_gaussian_euclidean n ha 0
      rw [hgauss]
      have hpi : Real.pi / (1 / (4 * σ)) = (4 * Real.pi) * σ := by field_simp
      rw [hpi, Real.mul_rpow (by positivity) hσ0.le]
      simp only [div_eq_mul_inv]
      have hpow : σ ^ ((n : ℝ) * 2⁻¹ + 1 + s) = σ ^ ((n : ℝ) * 2⁻¹) * σ ^ (1 + s) := by
        rw [← Real.rpow_add hσ0]; congr 1; ring
      have hneg : σ ^ (-1 - s) = (σ ^ (1 + s))⁻¹ := by
        rw [show (-1 - s : ℝ) = -(1 + s) by ring, Real.rpow_neg hσ0.le]
      rw [hpow, hneg]
      have hne : σ ^ ((n : ℝ) * 2⁻¹) ≠ 0 := (Real.rpow_pos_of_pos hσ0 _).ne'
      field_simp
  · simp_rw [div_eq_mul_inv]
    exact ((Real.measurable_exp.comp
      ((measurable_fst.norm.pow_const 2).neg.mul
        (measurable_inv.comp
          (measurable_const.mul
            (measurable_snd (α := EuclideanSpace ℝ (Fin n)) (β := ℝ)))))).mul
      (measurable_inv.comp
        ((measurable_snd (α := EuclideanSpace ℝ (Fin n)) (β := ℝ)).pow_const
          ((n : ℝ) / 2 + 1 + s)))).aestronglyMeasurable

/-- Shifted-coordinate identity for the inner spatial integral of $(\partial_t - \Delta)^s u(x,t)$:
for any $\tau < t$, symmetrizing around $x$ gives
$\int_{\mathbb{R}^n} (u(x,t) - u(y,\tau)) K_{n,s}(x,t;y,\tau)\,dy =
\int_{\mathbb{R}^n} \big((u(x,t) - u(x,\tau)) +
\frac{1}{2}(2u(x,\tau) - u(x-z,\tau) - u(x+z,\tau))\big)
\frac{e^{-\|z\|^2/(4(t-\tau))}}{(t-\tau)^{n/2+1+s}}\,dz$. -/
theorem spatialIntegral_symm_shift {n : ℕ} (s : ℝ)
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (x : EuclideanSpace ℝ (Fin n)) (t τ : ℝ)
    (hint : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      (u x t - u y τ) * fractionalHeatKernel n s x t y τ)) :
    (∫ y : EuclideanSpace ℝ (Fin n), (u x t - u y τ) * fractionalHeatKernel n s x t y τ) =
    ∫ z : EuclideanSpace ℝ (Fin n),
      ((u x t - u x τ) + (1 / 2 : ℝ) * (2 * u x τ - u (x - z) τ - u (x + z) τ)) *
        (Real.exp (-‖z‖ ^ 2 / (4 * (t - τ))) / (t - τ) ^ ((n : ℝ) / 2 + 1 + s)) := by
  have hshift : (∫ y : EuclideanSpace ℝ (Fin n),
      (u x t - u y τ) * fractionalHeatKernel n s x t y τ) =
      ∫ z : EuclideanSpace ℝ (Fin n),
        (u x t - u (x - z) τ) *
          (Real.exp (-‖z‖ ^ 2 / (4 * (t - τ))) / (t - τ) ^ ((n : ℝ) / 2 + 1 + s)) := by
    have hmp := Measure.measurePreserving_sub_left volume x
    rw [← hmp.integral_comp (Homeomorph.subLeft x).measurableEmbedding]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    simp only [fractionalHeatKernel_def, sub_sub_cancel]
  have hneg : (∫ z : EuclideanSpace ℝ (Fin n),
      (u x t - u (x - z) τ) *
        (Real.exp (-‖z‖ ^ 2 / (4 * (t - τ))) / (t - τ) ^ ((n : ℝ) / 2 + 1 + s))) =
      ∫ z : EuclideanSpace ℝ (Fin n),
        (u x t - u (x + z) τ) *
          (Real.exp (-‖z‖ ^ 2 / (4 * (t - τ))) / (t - τ) ^ ((n : ℝ) / 2 + 1 + s)) := by
    let negE : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
      LinearIsometryEquiv.neg ℝ
    have hmp : MeasurePreserving negE volume volume := negE.measurePreserving
    rw [← hmp.integral_comp negE.toHomeomorph.measurableEmbedding]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    simp only [negE, LinearIsometryEquiv.coe_neg, sub_neg_eq_add, norm_neg]
  have hint_z : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦
      (u x t - u (x - z) τ) *
        (Real.exp (-‖z‖ ^ 2 / (4 * (t - τ))) / (t - τ) ^ ((n : ℝ) / 2 + 1 + s))) := by
    have hmp := Measure.measurePreserving_sub_left volume x
    have h1 := (hmp.integrable_comp_emb (Homeomorph.subLeft x).measurableEmbedding).mpr hint
    refine h1.congr (Filter.Eventually.of_forall fun z ↦ ?_)
    simp only [Function.comp_apply, fractionalHeatKernel_def, sub_sub_cancel]
  have hint_neg : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦
      (u x t - u (x + z) τ) *
        (Real.exp (-‖z‖ ^ 2 / (4 * (t - τ))) / (t - τ) ^ ((n : ℝ) / 2 + 1 + s))) := by
    let negE : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
      LinearIsometryEquiv.neg ℝ
    have hmp : MeasurePreserving negE volume volume := negE.measurePreserving
    have h1 := (hmp.integrable_comp_emb negE.toHomeomorph.measurableEmbedding).mpr hint_z
    refine h1.congr (Filter.Eventually.of_forall fun z ↦ ?_)
    simp only [Function.comp_apply, negE, LinearIsometryEquiv.coe_neg, sub_neg_eq_add, norm_neg]
  rw [hshift]
  have havg : (∫ z : EuclideanSpace ℝ (Fin n),
      (u x t - u (x - z) τ) *
        (Real.exp (-‖z‖ ^ 2 / (4 * (t - τ))) / (t - τ) ^ ((n : ℝ) / 2 + 1 + s))) =
      (1 / 2 : ℝ) * ((∫ z : EuclideanSpace ℝ (Fin n),
        (u x t - u (x - z) τ) *
          (Real.exp (-‖z‖ ^ 2 / (4 * (t - τ))) / (t - τ) ^ ((n : ℝ) / 2 + 1 + s))) +
      (∫ z : EuclideanSpace ℝ (Fin n),
        (u x t - u (x + z) τ) *
          (Real.exp (-‖z‖ ^ 2 / (4 * (t - τ))) / (t - τ) ^ ((n : ℝ) / 2 + 1 + s)))) := by
    rw [← hneg]; ring
  rw [havg, ← integral_add hint_z hint_neg, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  ring

private lemma isParabolicHolder_of_eq_zero_open {n : ℕ} {α : ℝ}
    {Ω Kx : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hKx : Kx ⊆ Ω)
    (Kt : Set ℝ) {w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hw0 : ∀ x ∈ Ω, ∀ t : ℝ, w x t = 0) :
    IsParabolicHolder n α Kx Kt w := by
  induction h_ind : Nat.floor α using Nat.strong_induction_on generalizing α w with
  | ind k ih =>
    have hcongr_x : ∀ (t : ℝ), ∀ x ∈ Ω, (fun z ↦ w z t) =ᶠ[nhds x] (fun _ ↦ (0 : ℝ)) :=
      fun t x hx ↦ Filter.eventuallyEq_of_mem (hΩ.mem_nhds hx) fun z hz ↦ hw0 z hz t
    have hfderiv_zero : ∀ (t : ℝ), ∀ x ∈ Ω, fderiv ℝ (fun z ↦ w z t) x = 0 := fun t x hx ↦
      (hcongr_x t x hx).fderiv_eq.trans (hasFDerivAt_const (0 : ℝ) x).fderiv
    rw [IsParabolicHolder_def]
    split_ifs with hα1 hα2
    · refine ⟨0, le_rfl, fun x hx t _ y hy τ _ ↦ ?_⟩
      rw [hw0 x (hKx hx) t, hw0 y (hKx hy) τ, sub_self, abs_zero, zero_mul]
    · refine ⟨0, le_rfl, fun x hx t _ τ _ ↦ ?_, fun t _ x hx ↦ ?_,
        fun x hx y hy t _ ↦ ?_, fun x hx t _ τ _ ↦ ?_⟩
      · rw [hw0 x (hKx hx) t, hw0 x (hKx hx) τ, sub_self, abs_zero, zero_mul]
      · exact (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq (hcongr_x t x (hKx hx))
      · rw [hfderiv_zero t x (hKx hx), hfderiv_zero t y (hKx hy), sub_self, norm_zero, zero_mul]
      · rw [hfderiv_zero t x (hKx hx), hfderiv_zero τ x (hKx hx), sub_self, norm_zero, zero_mul]
    · have hα_gt : 1 < α := by linarith
      have hk_sub : Nat.floor (α - 1) < k := by
        rw [Nat.floor_sub_one α, ← h_ind]
        have hle : 1 ≤ Nat.floor α := Nat.le_floor (by exact_mod_cast hα_gt.le)
        omega
      have ht_eq : ∀ x ∈ Ω, (fun τ ↦ w x τ) = (fun _ ↦ (0 : ℝ)) :=
        fun x hx ↦ funext fun τ ↦ hw0 x hx τ
      have hdf_eq : ∀ (t : ℝ) (v : EuclideanSpace ℝ (Fin n)), ∀ x ∈ Ω,
          (fun z ↦ fderiv ℝ (fun y ↦ w y t) z v) =ᶠ[nhds x] (fun _ ↦ (0 : ℝ)) :=
        fun t v x hx ↦ Filter.eventuallyEq_of_mem (hΩ.mem_nhds hx) fun z hz ↦ by
          rw [hfderiv_zero t z hz, zero_apply]
      refine ⟨fun x hx t _ ↦ by rw [ht_eq x (hKx hx)]; exact differentiableAt_const 0,
        fun t _ x hx ↦ (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq
          (hcongr_x t x (hKx hx)),
        fun t _ v x hx ↦ (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq
          (hdf_eq t v x (hKx hx)),
        ih (Nat.floor (α - 1)) hk_sub (fun x hx t ↦ by
          rw [ht_eq x hx]; exact (hasDerivAt_const t (0 : ℝ)).deriv) rfl,
        fun v₁ v₂ ↦ ih (Nat.floor (α - 1)) hk_sub (fun x hx t ↦ by
          rw [(hdf_eq t v₁ x hx).fderiv_eq, (hasFDerivAt_const (0 : ℝ) x).fderiv,
            zero_apply]) rfl⟩

/-- Any function vanishing identically on $\Omega \times \mathbb{R}$ for an open set
$\Omega \subseteq \mathbb{R}^n$ belongs to $C^{2\alpha, \alpha}_{x,t,\mathrm{loc}}(\Omega \times
\mathbb{R})$ for every $\alpha \in \mathbb{R}$. -/
theorem isParabolicHolderLoc_of_eq_zero_open {n : ℕ} {α : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hw0 : ∀ x ∈ Ω, ∀ t : ℝ, w x t = 0) :
    IsParabolicHolderLoc n α Ω Set.univ w := by
  refine ⟨fun Kx _ hKx Kt _ _ ↦ isParabolicHolder_of_eq_zero_open hΩ hKx Kt hw0,
    fun _ t _ x hx ↦ (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hΩ.mem_nhds hx) fun z hz ↦ hw0 z hz t),
    fun _ x hx t _ ↦ ?_⟩
  have ht_eq : (fun τ ↦ w x τ) = (fun _ ↦ (0 : ℝ)) := funext fun τ ↦ hw0 x hx τ
  rw [ht_eq]
  exact differentiableAt_const 0

end

end Papers.arxiv_2306_11554

end
