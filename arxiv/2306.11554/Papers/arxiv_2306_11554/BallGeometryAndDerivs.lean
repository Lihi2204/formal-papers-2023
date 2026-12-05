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

public import Papers.arxiv_2306_11554.MaximumPrinciples

/-!
# Moving-Plane Ball Geometry and High-Order Parabolic Derivative Estimates

Geometric lemmas on spherical caps `ballCap`, the global $1$-Lipschitz radial retraction onto
$\overline{B_1(0)}$, monotonicity of `IsParabolicHolder`, and iterated finite-difference /
higher-derivative estimates on $B_1(0) \times \mathbb{R}$ for Section 4.1 of
Lingwei Ma, Yahong Guo, and Zhenqiu Zhang, *Radial symmetry and Liouville theorem for master
equations* (`arXiv:2306.11554`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_11554

open MeasureTheory Metric Set Real Filter Topology

/-! ### Geometric Lemmas for Spherical Caps and Reflections -/

theorem norm_reflectAcross_sq_eq {n : ℕ} {ν : EuclideanSpace ℝ (Fin n)}
    (hν : ‖ν‖ = 1) (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖reflectAcross ν lam x‖ ^ 2 = ‖x‖ ^ 2 - 4 * lam * (inner ℝ x ν - lam) := by
  have h := norm_sub_reflectAcross_sq hν lam 0 x
  simp only [zero_sub, norm_neg, inner_zero_left] at h
  linarith

theorem reflectAcross_mem_ball_of_mem_ballCap {n : ℕ} {ν : EuclideanSpace ℝ (Fin n)}
    (hν : ‖ν‖ = 1) {lam : ℝ} (hlam : lam < 0) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ ballCap ν lam) :
    reflectAcross ν lam x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
  have hx1 : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx.1
  have hx2 : inner ℝ x ν < lam := hx.2
  rw [Metric.mem_ball, dist_zero_right]
  have hsq := norm_reflectAcross_sq_eq hν lam x
  have hpos : 0 < 4 * lam * (inner ℝ x ν - lam) := by
    have h1 : inner ℝ x ν - lam < 0 := sub_neg.mpr hx2
    nlinarith
  have hlt : ‖reflectAcross ν lam x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
  nlinarith [norm_nonneg (reflectAcross ν lam x)]

theorem inner_sub_hyperplane_bounds {n : ℕ} {ν : EuclideanSpace ℝ (Fin n)}
    (hν : ‖ν‖ = 1) {lam : ℝ} (hlam_hi : lam ≤ 1) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ ballCap ν lam) :
    0 < lam - inner ℝ x ν ∧ lam - inner ℝ x ν < 2 := by
  refine ⟨sub_pos.mpr hx.2, ?_⟩
  have hx_ball : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx.1
  have hcs : |inner ℝ x ν| ≤ ‖x‖ := by simpa [hν] using abs_real_inner_le_norm x ν
  have hlow : -1 < inner ℝ x ν := by linarith [(abs_le.mp hcs).1]
  linarith

theorem exists_ballCap_pair_of_norm_lt {n : ℕ} {ν : EuclideanSpace ℝ (Fin n)}
    (hν : ‖ν‖ = 1) {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hxy : ‖x‖ < ‖y‖) :
    ∃ (lam : ℝ) (x' y' : EuclideanSpace ℝ (Fin n)),
      lam ∈ Set.Ioo (-1 : ℝ) 0 ∧ y' ∈ ballCap ν lam ∧
      reflectAcross ν lam y' = x' ∧ ‖x'‖ = ‖x‖ ∧ ‖y'‖ = ‖y‖ := by
  have hx1 : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx
  have hy1 : ‖y‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hy
  have hx0 : 0 ≤ ‖x‖ := norm_nonneg x
  have hy0 : 0 ≤ ‖y‖ := norm_nonneg y
  have hν_inner : inner ℝ ν ν = 1 := by rw [real_inner_self_eq_norm_sq, hν, one_pow]
  refine ⟨-(‖x‖ + ‖y‖) / 2, (-‖x‖) • ν, (-‖y‖) • ν, ⟨by linarith, by linarith⟩, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, norm_smul, hν, mul_one, Real.norm_eq_abs,
        abs_of_nonpos (by linarith)]
      linarith
    · change inner ℝ ((-‖y‖) • ν) ν < -(‖x‖ + ‖y‖) / 2
      rw [inner_smul_left, RCLike.conj_to_real, hν_inner, mul_one]
      linarith
  · simp only [reflectAcross_def, inner_smul_left, RCLike.conj_to_real, hν_inner, mul_one]
    have hcoeff : (-‖y‖) - 2 * (-‖y‖ - -(‖x‖ + ‖y‖) / 2) = -‖x‖ := by ring
    rw [← sub_smul, hcoeff]
  · simp [norm_smul, hν]
  · simp [norm_smul, hν]

theorem exists_reflection_of_norm_eq {n : ℕ}
    {x y : EuclideanSpace ℝ (Fin n)} (hnorm : ‖x‖ = ‖y‖) (hne : x ≠ y) :
    ∃ ν : EuclideanSpace ℝ (Fin n), ‖ν‖ = 1 ∧ reflectAcross ν 0 x = y := by
  have hdiff_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  let ν : EuclideanSpace ℝ (Fin n) := ‖x - y‖⁻¹ • (x - y)
  have hν : ‖ν‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hdiff_pos),
      inv_mul_cancel₀ hdiff_pos.ne']
  have hinner : inner ℝ x (x - y) = (1 / 2 : ℝ) * ‖x - y‖ ^ 2 := by
    have h1 : ‖y‖ ^ 2 = ‖x - (x - y)‖ ^ 2 := by congr 2; abel
    rw [norm_sub_sq_real, hnorm] at h1
    linarith
  refine ⟨ν, hν, ?_⟩
  rw [reflectAcross_def, sub_zero]
  have hix : inner ℝ x ν = (1 / 2 : ℝ) * ‖x - y‖ := by
    dsimp only [ν]
    rw [inner_smul_right, hinner]
    field_simp [hdiff_pos.ne']
  rw [hix]
  dsimp only [ν]
  rw [smul_smul]
  have hc : 2 * ((1 / 2 : ℝ) * ‖x - y‖) * ‖x - y‖⁻¹ = 1 := by field_simp [hdiff_pos.ne']
  rw [hc, one_smul]
  abel

theorem exists_exterior_reflection_pair {n : ℕ} {ν : EuclideanSpace ℝ (Fin n)}
    (hν : ‖ν‖ = 1) {lam : ℝ} (hlam_gt : -1 < lam) (hlam_lt : lam < 0) :
    ∃ y₀ : EuclideanSpace ℝ (Fin n),
      y₀ ∈ leftHalfSpace ν lam ∧
      1 < ‖y₀‖ ∧
      reflectAcross ν lam y₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
  have hν_inner : inner ℝ ν ν = 1 := by rw [real_inner_self_eq_norm_sq, hν, one_pow]
  let a : ℝ := 2 * lam - 1
  let b : ℝ := min (-1 : ℝ) (2 * lam + 1)
  have hab : a < b := by
    dsimp only [a, b]
    rw [lt_min_iff]
    exact ⟨by linarith, by linarith⟩
  let sy : ℝ := (a + b) / 2
  have hsy_gt : a < sy := by dsimp only [sy]; linarith
  have hsy_lt : sy < b := by dsimp only [sy]; linarith
  have hsy_lt_neg1 : sy < -1 := lt_of_lt_of_le hsy_lt (min_le_left _ _)
  have hsy_lt_2lam1 : sy < 2 * lam + 1 := lt_of_lt_of_le hsy_lt (min_le_right _ _)
  refine ⟨sy • ν, ?_, ?_, ?_⟩
  · change inner ℝ (sy • ν) ν < lam
    rw [inner_smul_left, RCLike.conj_to_real, hν_inner, mul_one]
    linarith
  · rw [norm_smul, hν, mul_one, Real.norm_eq_abs, abs_of_neg (by linarith)]
    linarith
  · rw [Metric.mem_ball, dist_zero_right]
    have hrefl : reflectAcross ν lam (sy • ν) = (2 * lam - sy) • ν := by
      simp only [reflectAcross_def, inner_smul_left, RCLike.conj_to_real, hν_inner, mul_one]
      have hc : sy - 2 * (sy - lam) = 2 * lam - sy := by ring
      rw [← sub_smul, hc]
    rw [hrefl, norm_smul, hν, mul_one, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith, by linarith⟩

/-! ### Global Lipschitz Retraction and Monotonicity of Parabolic Hölder Spaces -/

/-- Radial retraction onto the closed unit ball $\overline{B_1(0)} \subset \mathbb{R}^n$. -/
def projBall {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  if ‖x‖ ≤ 1 then x else ‖x‖⁻¹ • x

theorem norm_projBall_le_one {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖projBall x‖ ≤ 1 := by
  dsimp only [projBall]
  split_ifs with h
  · exact h
  · push Not at h
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by linarith)),
      inv_mul_cancel₀ (by linarith)]

theorem projBall_eq_self_of_norm_le_one {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : ‖x‖ ≤ 1) : projBall x = x := by
  dsimp only [projBall]
  split_ifs
  rfl

theorem norm_projBall_sub_le {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    ‖projBall x - projBall y‖ ≤ ‖x - y‖ := by
  have h_one_side : ∀ (a b : EuclideanSpace ℝ (Fin n)), ‖a‖ ≤ 1 → 1 < ‖b‖ →
      ‖a - ‖b‖⁻¹ • b‖ ≤ ‖a - b‖ := by
    intro a b ha hb
    have hb0 : 0 < ‖b‖ := by linarith
    have hcs : inner ℝ a b ≤ ‖b‖ :=
      (real_inner_le_norm a b).trans (mul_le_of_le_one_left hb0.le ha)
    have hsq1 : ‖a - b‖ ^ 2 = ‖a‖ ^ 2 - 2 * inner ℝ a b + ‖b‖ ^ 2 := norm_sub_sq_real a b
    have hsq2 : ‖a - ‖b‖⁻¹ • b‖ ^ 2 =
        ‖a‖ ^ 2 - 2 * ‖b‖⁻¹ * inner ℝ a b + 1 := by
      rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hb0), inv_mul_cancel₀ hb0.ne', one_pow]
      ring
    have hdiff : ‖a - b‖ ^ 2 - ‖a - ‖b‖⁻¹ • b‖ ^ 2 =
        (‖b‖ - 1) * (‖b‖ + 1 - 2 * ‖b‖⁻¹ * inner ℝ a b) := by
      rw [hsq1, hsq2]
      have hmul : ‖b‖ * (2 * ‖b‖⁻¹ * inner ℝ a b) = 2 * inner ℝ a b := by
        field_simp [hb0.ne']
      nlinarith
    have hfac2 : 0 ≤ ‖b‖ + 1 - 2 * ‖b‖⁻¹ * inner ℝ a b := by
      have h1 : ‖b‖ * (2 * ‖b‖⁻¹ * inner ℝ a b) ≤ ‖b‖ * 2 := by
        have : ‖b‖ * (2 * ‖b‖⁻¹ * inner ℝ a b) = 2 * inner ℝ a b := by field_simp [hb0.ne']
        linarith
      have h2 : 2 * ‖b‖⁻¹ * inner ℝ a b ≤ 2 := le_of_mul_le_mul_left h1 hb0
      linarith
    have hnonneg : 0 ≤ ‖a - b‖ ^ 2 - ‖a - ‖b‖⁻¹ • b‖ ^ 2 := by
      rw [hdiff]; exact mul_nonneg (by linarith) hfac2
    nlinarith [norm_nonneg (a - ‖b‖⁻¹ • b), norm_nonneg (a - b)]
  dsimp only [projBall]
  split_ifs with hx hy hy
  · exact le_rfl
  · push Not at hy; exact h_one_side x y hx hy
  · push Not at hx
    rw [norm_sub_rev (‖x‖⁻¹ • x) y, norm_sub_rev x y]
    exact h_one_side y x hy hx
  · push Not at hx hy
    have hx0 : 0 < ‖x‖ := by linarith
    have hy0 : 0 < ‖y‖ := by linarith
    have hsq1 : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * inner ℝ x y + ‖y‖ ^ 2 := norm_sub_sq_real x y
    have hsq2 : ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ^ 2 =
        2 - 2 * (‖x‖ * ‖y‖)⁻¹ * inner ℝ x y := by
      rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hx0), abs_of_pos (inv_pos.mpr hy0),
        inv_mul_cancel₀ hx0.ne', inv_mul_cancel₀ hy0.ne', one_pow,
        inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      ring
    have hprod : ‖x‖ * ‖y‖ * ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ^ 2 =
        2 * ‖x‖ * ‖y‖ - 2 * inner ℝ x y := by
      rw [hsq2]; field_simp [hx0.ne', hy0.ne']
    have hge1 : 1 ≤ ‖x‖ * ‖y‖ := by nlinarith
    have hsq_le : ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
      have h1 : ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ^ 2 ≤
          ‖x‖ * ‖y‖ * ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ^ 2 :=
        le_mul_of_one_le_left (sq_nonneg _) hge1
      have h2 : 2 * ‖x‖ * ‖y‖ ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := by nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
      linarith
    nlinarith [norm_nonneg (‖x‖⁻¹ • x - ‖y‖⁻¹ • y), norm_nonneg (x - y)]

theorem isParabolicHolder_mono {n : ℕ} {α : ℝ}
    {U U' : Set (EuclideanSpace ℝ (Fin n))} (hU : U' ⊆ U)
    {I I' : Set ℝ} (hI : I' ⊆ I)
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu : IsParabolicHolder n α U I u) :
    IsParabolicHolder n α U' I' u := by
  induction h_ind : Nat.floor α using Nat.strong_induction_on generalizing α u with
  | ind k ih =>
    rw [IsParabolicHolder_def] at hu ⊢
    split_ifs at hu ⊢ with hα1 hα2
    · obtain ⟨C, hC0, hC⟩ := hu
      exact ⟨C, hC0, fun x hx t ht y hy τ hτ ↦ hC x (hU hx) t (hI ht) y (hU hy) τ (hI hτ)⟩
    · obtain ⟨C, hC0, ht, hdx, hdt_x, hdt_t⟩ := hu
      exact ⟨C, hC0,
        fun x hx t ht' τ hτ ↦ ht x (hU hx) t (hI ht') τ (hI hτ),
        fun t ht' x hx ↦ hdx t (hI ht') x (hU hx),
        fun x hx y hy t ht' ↦ hdt_x x (hU hx) y (hU hy) t (hI ht'),
        fun x hx t ht' τ hτ ↦ hdt_t x (hU hx) t (hI ht') τ (hI hτ)⟩
    · obtain ⟨h1, h2, h3, h4, h5⟩ := hu
      have hα_gt : 1 < α := by linarith
      have hk_sub : Nat.floor (α - 1) < k := by
        rw [Nat.floor_sub_one α, ← h_ind]
        have hle : 1 ≤ Nat.floor α := Nat.le_floor (by exact_mod_cast hα_gt.le)
        omega
      exact ⟨fun x hx t ht ↦ h1 x (hU hx) t (hI ht),
        fun t ht x hx ↦ h2 t (hI ht) x (hU hx),
        fun t ht v x hx ↦ h3 t (hI ht) v x (hU hx),
        ih (Nat.floor (α - 1)) hk_sub h4 rfl,
        fun v₁ v₂ ↦ ih (Nat.floor (α - 1)) hk_sub (h5 v₁ v₂) rfl⟩

/-! ### Higher-Order Derivatives and Forward Differences on Parabolic Hölder Spaces -/

/-- Forward unit difference operator of order $k$ in one variable. -/
def fwdDiff1D : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, f, t => f t
  | k + 1, f, t => fwdDiff1D k f (t + 1) - fwdDiff1D k f t

theorem fwdDiff1D_def (k : ℕ) (f : ℝ → ℝ) (t : ℝ) :
    fwdDiff1D k f t =
      match k with
      | 0 => f t
      | k + 1 => fwdDiff1D k f (t + 1) - fwdDiff1D k f t := by
  cases k <;> rfl

theorem fwdDiff1D_zero (f : ℝ → ℝ) (t : ℝ) : fwdDiff1D 0 f t = f t := rfl

theorem fwdDiff1D_succ (k : ℕ) (f : ℝ → ℝ) (t : ℝ) :
    fwdDiff1D (k + 1) f t = fwdDiff1D k f (t + 1) - fwdDiff1D k f t := rfl

/-- Iterated temporal derivative $\partial_t^k u(x, t)$. -/
def iterTimeDeriv {n : ℕ} :
    ℕ → (EuclideanSpace ℝ (Fin n) → ℝ → ℝ) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ
  | 0, u, x, t => u x t
  | k + 1, u, x, t => iterTimeDeriv k (fun y τ ↦ deriv (fun s ↦ u y s) τ) x t

theorem iterTimeDeriv_def {n : ℕ} (k : ℕ) (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    iterTimeDeriv k u x t =
      match k with
      | 0 => u x t
      | k + 1 => iterTimeDeriv k (fun y τ ↦ deriv (fun s ↦ u y s) τ) x t := by
  cases k <;> rfl

theorem iterTimeDeriv_props {n : ℕ} :
    ∀ (k : ℕ) {α : ℝ}, (k : ℝ) < α →
      ∀ {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ},
      IsParabolicHolder n α (Metric.ball 0 1) Set.univ u →
      IsParabolicHolder n (α - k) (Metric.ball 0 1) Set.univ (iterTimeDeriv k u) ∧
      ∀ (j : ℕ), j < k → ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ t : ℝ,
        HasDerivAt (fun τ ↦ iterTimeDeriv j u x τ) (iterTimeDeriv (j + 1) u x t) t := by
  intro k
  induction k with
  | zero =>
    intro α _ u hu
    refine ⟨by simpa [iterTimeDeriv] using hu, fun j hj ↦ by omega⟩
  | succ k ih =>
    intro α hα u hu
    have hα1 : 1 < α := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      push_cast at hα
      linarith
    have hu' := hu
    rw [IsParabolicHolder_def] at hu'
    have hnot1 : ¬(α ≤ 1 / 2) := by linarith
    have hnot2 : ¬(α ≤ 1) := by linarith
    simp only [hnot1, hnot2, ↓reduceIte] at hu'
    obtain ⟨hdt_diff, _, _, hdt_hol, _⟩ := hu'
    have hα_sub : (k : ℝ) < α - 1 := by
      push_cast at hα
      linarith
    obtain ⟨h_hol_sub, h_der_sub⟩ := ih hα_sub hdt_hol
    refine ⟨?_, ?_⟩
    · have heq : α - ((k + 1 : ℕ) : ℝ) = (α - 1) - (k : ℝ) := by push_cast; ring
      rw [heq]
      simpa [iterTimeDeriv] using h_hol_sub
    · intro j hj x hx t
      cases j with
      | zero =>
        simpa [iterTimeDeriv] using (hdt_diff x hx t trivial).hasDerivAt
      | succ j =>
        simpa [iterTimeDeriv] using h_der_sub j (Nat.succ_lt_succ_iff.mp hj) x hx t

/-- Standard $i$-th basis vector $e_i \in \mathbb{R}^n$. -/
def basisVec (n : ℕ) (i : Fin n) : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single i 1

theorem basisVec_def (n : ℕ) (i : Fin n) :
    basisVec n i = EuclideanSpace.single i 1 := rfl

theorem norm_basisVec (n : ℕ) (i : Fin n) : ‖basisVec n i‖ = 1 := by
  simp [basisVec]

/-- Iterated even-order spatial coordinate derivative along multi-index `idx`. -/
def iterEvenBasisDeriv {n : ℕ} :
    ∀ (r : ℕ), (Fin (2 * r) → Fin n) → (EuclideanSpace ℝ (Fin n) → ℝ → ℝ) →
      EuclideanSpace ℝ (Fin n) → ℝ → ℝ
  | 0, _, u, x, t => u x t
  | r + 1, idx, u, x, t =>
      iterEvenBasisDeriv r (fun l ↦ idx ⟨l.1 + 2, by omega⟩)
        (fun y τ ↦ fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ u w τ) z (basisVec n (idx ⟨0, by omega⟩)))
          y (basisVec n (idx ⟨1, by omega⟩))) x t

theorem iterEvenBasisDeriv_props {n : ℕ} :
    ∀ (r : ℕ) (idx : Fin (2 * r) → Fin n) {α : ℝ}, (r : ℝ) < α →
      ∀ {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ},
      IsParabolicHolder n α (Metric.ball 0 1) Set.univ u →
      IsParabolicHolder n (α - r) (Metric.ball 0 1) Set.univ (iterEvenBasisDeriv r idx u) ∧
      ((r : ℝ) + 1 < α →
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ t : ℝ,
          DifferentiableAt ℝ (fun z ↦ iterEvenBasisDeriv r idx u z t) x) ∧
        ∀ (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ),
          x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 →
          DifferentiableAt ℝ
            (fun z ↦ fderiv ℝ (fun w ↦ iterEvenBasisDeriv r idx u w t) z (basisVec n i)) x) := by
  intro r
  induction r with
  | zero =>
    intro idx α _ u hu
    refine ⟨by simpa [iterEvenBasisDeriv] using hu, fun hα1 ↦ ?_⟩
    have hu' := hu
    rw [IsParabolicHolder_def] at hu'
    have h1 : ¬(α ≤ 1 / 2) := by linarith
    have h2 : ¬(α ≤ 1) := by linarith
    simp only [h1, h2, ↓reduceIte] at hu'
    obtain ⟨_, hdx_diff, hdxx_diff, _, _⟩ := hu'
    exact ⟨fun x hx t ↦ hdx_diff t trivial x hx,
      fun i x t hx ↦ hdxx_diff t trivial (basisVec n i) x hx⟩
  | succ r ih =>
    intro idx α hα u hu
    have hα1 : 1 < α := by
      have hk0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      push_cast at hα
      linarith
    have hu' := hu
    rw [IsParabolicHolder_def] at hu'
    have h1 : ¬(α ≤ 1 / 2) := by linarith
    have h2 : ¬(α ≤ 1) := by linarith
    simp only [h1, h2, ↓reduceIte] at hu'
    obtain ⟨_, _, _, _, hdxx_hol⟩ := hu'
    have hα_sub : (r : ℝ) < α - 1 := by
      push_cast at hα
      linarith
    obtain ⟨h_hol_sub, h_der_sub⟩ :=
      ih (fun l ↦ idx ⟨l.1 + 2, by omega⟩) hα_sub
        (hdxx_hol (basisVec n (idx ⟨0, by omega⟩)) (basisVec n (idx ⟨1, by omega⟩)))
    refine ⟨?_, fun hα2 ↦ ?_⟩
    · have heq : α - ((r + 1 : ℕ) : ℝ) = (α - 1) - (r : ℝ) := by push_cast; ring
      rw [heq]
      simpa [iterEvenBasisDeriv] using h_hol_sub
    · have hα2' : (r : ℝ) + 1 < α - 1 := by push_cast at hα2; linarith
      obtain ⟨hd1, hd2⟩ := h_der_sub hα2'
      exact ⟨fun x hx t ↦ by simpa [iterEvenBasisDeriv] using hd1 x hx t,
        fun i x t hx ↦ by simpa [iterEvenBasisDeriv] using hd2 i x t hx⟩

/-- Iterated odd-order spatial coordinate derivative of order $2r + 1$. -/
def iterOddBasisDeriv {n : ℕ} (r : ℕ) (idx : Fin (2 * r + 1) → Fin n)
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  fderiv ℝ (fun z ↦ iterEvenBasisDeriv r (fun l ↦ idx ⟨l.1, by omega⟩) u z t) x
    (basisVec n (idx ⟨2 * r, by omega⟩))

theorem iterOddBasisDeriv_def {n : ℕ} (r : ℕ) (idx : Fin (2 * r + 1) → Fin n)
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    iterOddBasisDeriv r idx u x t =
      fderiv ℝ (fun z ↦ iterEvenBasisDeriv r (fun l ↦ idx ⟨l.1, by omega⟩) u z t) x
        (basisVec n (idx ⟨2 * r, by omega⟩)) := rfl

/-- Iterated spatial coordinate derivative of arbitrary order $d$. -/
def generalBasisDeriv {n : ℕ} :
    ∀ (d : ℕ), (Fin d → Fin n) → (EuclideanSpace ℝ (Fin n) → ℝ → ℝ) →
      EuclideanSpace ℝ (Fin n) → ℝ → ℝ
  | 0, _, u, x, t => u x t
  | d + 1, idx, u, x, t =>
      generalBasisDeriv d (Fin.tail idx)
        (fun y τ ↦ fderiv ℝ (fun z ↦ u z τ) y (basisVec n (idx 0))) x t

theorem generalBasisDeriv_even {n : ℕ} :
    ∀ (r : ℕ) (idx : Fin (2 * r) → Fin n) (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
      (x : EuclideanSpace ℝ (Fin n)) (t : ℝ),
      generalBasisDeriv (2 * r) idx u x t = iterEvenBasisDeriv r idx u x t
  | 0, _, _, _, _ => rfl
  | r + 1, idx, u, x, t => by
    have hstep1 : generalBasisDeriv (2 * (r + 1)) idx u x t =
        generalBasisDeriv (2 * r + 1) (Fin.tail idx)
          (fun y τ ↦ fderiv ℝ (fun z ↦ u z τ) y (basisVec n (idx 0))) x t := rfl
    have hstep2 : generalBasisDeriv (2 * r + 1) (Fin.tail idx)
          (fun y τ ↦ fderiv ℝ (fun z ↦ u z τ) y (basisVec n (idx 0))) x t =
        generalBasisDeriv (2 * r) (Fin.tail (Fin.tail idx))
          (fun y τ ↦ fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ u w τ) z (basisVec n (idx 0)))
            y (basisVec n ((Fin.tail idx) 0))) x t := rfl
    rw [hstep1, hstep2]
    have htail : Fin.tail (Fin.tail idx) = fun l : Fin (2 * r) ↦ idx ⟨l.1 + 2, by omega⟩ := by
      ext l; congr 1
    have h0 : idx 0 = idx ⟨0, by omega⟩ := rfl
    have h1 : (Fin.tail idx) 0 = idx ⟨1, by omega⟩ := rfl
    rw [htail, h0, h1, generalBasisDeriv_even r]
    cases r <;> rfl

theorem generalBasisDeriv_succ_outer {n : ℕ} :
    ∀ (d : ℕ) (idx : Fin (d + 1) → Fin n) (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
      (x : EuclideanSpace ℝ (Fin n)) (t : ℝ),
      generalBasisDeriv (d + 1) idx u x t =
        fderiv ℝ (fun z ↦ generalBasisDeriv d (fun l ↦ idx ⟨l.1, by omega⟩) u z t) x
          (basisVec n (idx ⟨d, by omega⟩))
  | 0, _, _, _, _ => rfl
  | d + 1, idx, u, x, t => by
    change generalBasisDeriv (d + 1) (Fin.tail idx)
      (fun y τ ↦ fderiv ℝ (fun z ↦ u z τ) y (basisVec n (idx 0))) x t = _
    rw [generalBasisDeriv_succ_outer d]
    rfl

theorem generalBasisDeriv_odd {n : ℕ} (r : ℕ) (idx : Fin (2 * r + 1) → Fin n)
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    generalBasisDeriv (2 * r + 1) idx u x t = iterOddBasisDeriv r idx u x t := by
  rw [generalBasisDeriv_succ_outer, iterOddBasisDeriv]
  congr 2
  ext z
  exact generalBasisDeriv_even r _ u z t

/-- Multivariate forward finite difference of step $h$ along coordinate multi-index `idx`. -/
def mvdDiff {n : ℕ} :
    ∀ (d : ℕ), (Fin d → Fin n) → ℝ → (EuclideanSpace ℝ (Fin n) → ℝ) →
      EuclideanSpace ℝ (Fin n) → ℝ
  | 0, _, _, f, x => f x
  | d + 1, idx, h, f, x =>
      mvdDiff d (Fin.tail idx) h f (x + h • basisVec n (idx 0)) - mvdDiff d (Fin.tail idx) h f x

theorem abs_mvdDiff_le {n : ℕ} {M h : ℝ} (hM0 : 0 ≤ M) (hh0 : 0 ≤ h) :
    ∀ (d : ℕ) (idx : Fin d → Fin n) {f : EuclideanSpace ℝ (Fin n) → ℝ},
      (∀ z : EuclideanSpace ℝ (Fin n), ‖z‖ ≤ (d : ℝ) * h → |f z| ≤ M) →
      |mvdDiff d idx h f 0| ≤ (2 : ℝ) ^ d * M
  | 0, _, f, hf => by simpa [mvdDiff] using hf 0 (by simp)
  | d + 1, idx, f, hf => by
    simp only [mvdDiff, pow_succ']
    let e₀ := basisVec n (idx 0)
    have he₀ : ‖e₀‖ = 1 := norm_basisVec n (idx 0)
    have h_shift : ∀ (r : ℕ) (jdx : Fin r → Fin n) (g : EuclideanSpace ℝ (Fin n) → ℝ)
        (x : EuclideanSpace ℝ (Fin n)),
        mvdDiff r jdx h g (x + h • e₀) = mvdDiff r jdx h (fun z ↦ g (z + h • e₀)) x := by
      intro r
      induction r with
      | zero => intro _ _ _; rfl
      | succ r ih =>
        intro jdx g x
        simp only [mvdDiff]
        have heq : (x + h • e₀) + h • basisVec n (jdx 0) =
            (x + h • basisVec n (jdx 0)) + h • e₀ := by
          abel
        rw [heq, ih (Fin.tail jdx) g (x + h • basisVec n (jdx 0)), ih (Fin.tail jdx) g x]
    have h0_eq : mvdDiff d (Fin.tail idx) h f (0 + h • basisVec n (idx 0)) =
        mvdDiff d (Fin.tail idx) h (fun z ↦ f (z + h • e₀)) 0 := by
      simpa [e₀] using h_shift d (Fin.tail idx) f 0
    rw [h0_eq]
    have h1 := abs_sub (mvdDiff d (Fin.tail idx) h (fun z ↦ f (z + h • e₀)) 0)
      (mvdDiff d (Fin.tail idx) h f 0)
    have h2 : |mvdDiff d (Fin.tail idx) h (fun z ↦ f (z + h • e₀)) 0| ≤ (2 : ℝ) ^ d * M := by
      refine abs_mvdDiff_le hM0 hh0 d (Fin.tail idx) fun z hz ↦ hf (z + h • e₀) ?_
      push_cast
      calc ‖z + h • e₀‖ ≤ ‖z‖ + ‖h • e₀‖ := norm_add_le _ _
        _ = ‖z‖ + |h| * ‖e₀‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ (d : ℝ) * h + h * 1 := by rw [abs_of_nonneg hh0, he₀]; linarith
        _ = ((d : ℝ) + 1) * h := by ring
    have h3 : |mvdDiff d (Fin.tail idx) h f 0| ≤ (2 : ℝ) ^ d * M := by
      refine abs_mvdDiff_le hM0 hh0 d (Fin.tail idx) fun z hz ↦ hf z ?_
      push_cast
      nlinarith
    linarith

private lemma hasDerivAt_mvdDiff_dir {n : ℕ} {h : ℝ} (hh0 : 0 ≤ h)
    {f df : EuclideanSpace ℝ (Fin n) → ℝ} {e₀ : EuclideanSpace ℝ (Fin n)} :
    ∀ (r : ℕ) (jdx : Fin r → Fin n) (x : EuclideanSpace ℝ (Fin n)) (R : ℝ),
      ‖x‖ + (r : ℝ) * h ≤ R →
      (∀ z : EuclideanSpace ℝ (Fin n), ‖z‖ ≤ R →
        HasDerivAt (fun s : ℝ ↦ f (z + s • e₀)) (df z) 0) →
      HasDerivAt (fun s : ℝ ↦ mvdDiff r jdx h f (x + s • e₀)) (mvdDiff r jdx h df x) 0
  | 0, _, x, R, hR, hdf => by
    simp only [mvdDiff, Nat.cast_zero, zero_mul, add_zero] at hR ⊢
    exact hdf x hR
  | r + 1, jdx, x, R, hR, hdf => by
    simp only [mvdDiff]
    let e₁ := basisVec n (jdx 0)
    have he₁ : ‖e₁‖ = 1 := norm_basisVec n (jdx 0)
    have h1 : HasDerivAt (fun s : ℝ ↦ mvdDiff r (Fin.tail jdx) h f ((x + h • e₁) + s • e₀))
        (mvdDiff r (Fin.tail jdx) h df (x + h • e₁)) 0 := by
      refine hasDerivAt_mvdDiff_dir hh0 r (Fin.tail jdx) (x + h • e₁) R ?_ hdf
      push_cast at hR
      have htri : ‖x + h • e₁‖ ≤ ‖x‖ + |h| * ‖e₁‖ := by
        calc ‖x + h • e₁‖ ≤ ‖x‖ + ‖h • e₁‖ := norm_add_le _ _
          _ = ‖x‖ + |h| * ‖e₁‖ := by rw [norm_smul, Real.norm_eq_abs]
      rw [abs_of_nonneg hh0, he₁] at htri
      linarith
    have h2 : HasDerivAt (fun s : ℝ ↦ mvdDiff r (Fin.tail jdx) h f (x + s • e₀))
        (mvdDiff r (Fin.tail jdx) h df x) 0 := by
      refine hasDerivAt_mvdDiff_dir hh0 r (Fin.tail jdx) x R ?_ hdf
      push_cast at hR
      nlinarith
    have heq_fn : (fun s : ℝ ↦ mvdDiff r (Fin.tail jdx) h f ((x + s • e₀) + h • e₁) -
          mvdDiff r (Fin.tail jdx) h f (x + s • e₀)) =
        (fun s : ℝ ↦ mvdDiff r (Fin.tail jdx) h f ((x + h • e₁) + s • e₀)) -
          (fun s : ℝ ↦ mvdDiff r (Fin.tail jdx) h f (x + s • e₀)) := by
      ext s
      have heq : (x + s • e₀) + h • e₁ = (x + h • e₁) + s • e₀ := by abel
      rw [heq]; rfl
    rw [heq_fn]
    exact h1.sub h2

private lemma fderiv_comp_add_const_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (a x v : E) :
    fderiv ℝ (fun z ↦ f (z + a)) x v = fderiv ℝ f (x + a) v := by
  by_cases hf : DifferentiableAt ℝ f (x + a)
  · have h1 := (hf.hasFDerivAt.comp x ((hasFDerivAt_id x).add_const a)).fderiv
    have h2 : fderiv ℝ (fun z ↦ f (z + a)) x = fderiv ℝ f (x + a) := by
      simpa [Function.comp_def] using h1
    rw [h2]
  · have hnot : ¬ DifferentiableAt ℝ (fun z ↦ f (z + a)) x := by
      intro hd
      have hd' : DifferentiableAt ℝ (fun z ↦ f (z + a)) ((x + a) - a) := by simpa using hd
      have h2 := hd'.comp (x + a) ((differentiableAt_id).sub_const a)
      have heq : ((fun z ↦ f (z + a)) ∘ fun y ↦ id y - a) = f := by
        ext z; simp
      rw [heq] at h2
      exact hf h2
    rw [fderiv_zero_of_not_differentiableAt hf, fderiv_zero_of_not_differentiableAt hnot]

theorem mvdDiff_approx_zero {n : ℕ} {h Osc : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1) (hOsc0 : 0 ≤ Osc) :
    ∀ (d : ℕ) (idx : Fin d → Fin n) {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (t : ℝ),
      (∀ (j : ℕ), j < d → ∀ (jdx : Fin j → Fin n) (z : EuclideanSpace ℝ (Fin n)),
        ‖z‖ ≤ (d : ℝ) * h →
        DifferentiableAt ℝ (fun w ↦ generalBasisDeriv j jdx u w t) z) →
      (∀ z : EuclideanSpace ℝ (Fin n), ‖z‖ ≤ (d : ℝ) * h →
        |generalBasisDeriv d idx u z t - generalBasisDeriv d idx u 0 t| ≤ Osc) →
      |mvdDiff d idx h (fun z ↦ u z t) 0 - h ^ d * generalBasisDeriv d idx u 0 t| ≤
        (5 : ℝ) ^ d * h * Osc
  | 0, _, _, _, _, _ => by
      simp only [mvdDiff, generalBasisDeriv, pow_zero, one_mul, sub_self, abs_zero]
      positivity
  | d + 1, idx, u, t, hdiff, hosc => by
    let e₀ := basisVec n (idx 0)
    have he₀ : ‖e₀‖ = 1 := norm_basisVec n (idx 0)
    let u₁ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
      fun y τ ↦ fderiv ℝ (fun z ↦ u z τ) y e₀
    have hd_sub : (d : ℝ) * h ≤ ((d + 1 : ℕ) : ℝ) * h := by push_cast; nlinarith
    have h_ih0 := mvdDiff_approx_zero (n := n) hh0 hh1 hOsc0 d (Fin.tail idx) (u := u₁) t
      (fun j hj jdx z hz ↦ hdiff (j + 1) (Nat.succ_lt_succ hj) (Fin.cons (idx 0) jdx) z
        (hz.trans hd_sub))
      (fun z hz ↦ hosc z (hz.trans hd_sub))
    have h_line_der : ∀ s ∈ Set.Icc (0 : ℝ) h,
        HasDerivAt (fun r : ℝ ↦ mvdDiff d (Fin.tail idx) h (fun w ↦ u w t) (r • e₀))
          (mvdDiff d (Fin.tail idx) h (fun w ↦ u₁ w t) (s • e₀)) s := by
      intro s hs
      have h0 := hasDerivAt_mvdDiff_dir hh0.le d (Fin.tail idx) (s • e₀) (((d + 1 : ℕ) : ℝ) * h)
        (by
          push_cast
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1, he₀]
          nlinarith [hs.2])
        (fun z hz ↦ by
          have hd0 : HasFDerivAt (fun w ↦ u w t) (fderiv ℝ (fun w ↦ u w t) (z + (0 : ℝ) • e₀))
              (z + (0 : ℝ) • e₀) := by
            simpa [generalBasisDeriv] using
              (hdiff 0 (Nat.zero_lt_succ d) Fin.elim0 z hz).hasFDerivAt
          have hlin : HasDerivAt (fun r : ℝ ↦ z + r • e₀) e₀ 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e₀).const_add z
          exact hd0.comp_hasDerivAt 0 hlin)
      have h0' : HasDerivAt
          (fun s_1 : ℝ ↦ mvdDiff d (Fin.tail idx) h (fun w ↦ u w t) (s • e₀ + s_1 • e₀))
          (mvdDiff d (Fin.tail idx) h (fun w ↦ u₁ w t) (s • e₀)) (s - s) := by
        rw [sub_self]
        simpa [u₁] using h0
      have hlin_s : HasDerivAt (fun r : ℝ ↦ r - s) 1 s := by
        simpa using (hasDerivAt_id s).sub_const s
      have hcomp : HasDerivAt
          (fun r : ℝ ↦ mvdDiff d (Fin.tail idx) h (fun w ↦ u w t) (s • e₀ + (r - s) • e₀))
          (mvdDiff d (Fin.tail idx) h (fun w ↦ u₁ w t) (s • e₀)) s := by
        simpa [Function.comp_def] using HasDerivAt.comp (h := fun r : ℝ ↦ r - s) s h0' hlin_s
      convert hcomp using 1
      ext r
      have heq : s • e₀ + (r - s) • e₀ = r • e₀ := by module
      rw [heq]
    let g : ℝ → ℝ := fun s ↦
      mvdDiff d (Fin.tail idx) h (fun w ↦ u w t) (s • e₀) -
        s * mvdDiff d (Fin.tail idx) h (fun w ↦ u₁ w t) 0
    have hg_deriv : ∀ s ∈ Set.Icc (0 : ℝ) h,
        HasDerivAt g
          (mvdDiff d (Fin.tail idx) h (fun w ↦ u₁ w t) (s • e₀) -
            mvdDiff d (Fin.tail idx) h (fun w ↦ u₁ w t) 0) s := by
      intro s hs
      have h2 : HasDerivAt (fun r : ℝ ↦ r * mvdDiff d (Fin.tail idx) h (fun w ↦ u₁ w t) 0)
          (mvdDiff d (Fin.tail idx) h (fun w ↦ u₁ w t) 0) s := by
        simpa using (hasDerivAt_id s).mul_const (mvdDiff d (Fin.tail idx) h (fun w ↦ u₁ w t) 0)
      exact (h_line_der s hs).sub h2
    have h_shift_s : ∀ (r : ℕ) (jdx : Fin r → Fin n) (φ : EuclideanSpace ℝ (Fin n) → ℝ)
        (x : EuclideanSpace ℝ (Fin n)) (s : ℝ),
        mvdDiff r jdx h φ (x + s • e₀) = mvdDiff r jdx h (fun w ↦ φ (w + s • e₀)) x := by
      intro r
      induction r with
      | zero => intro _ _ _ _; rfl
      | succ r ih =>
        intro jdx φ x s
        simp only [mvdDiff]
        have heq : (x + s • e₀) + h • basisVec n (jdx 0) =
            (x + h • basisVec n (jdx 0)) + s • e₀ := by abel
        rw [heq, ih (Fin.tail jdx) φ (x + h • basisVec n (jdx 0)) s, ih (Fin.tail jdx) φ x s]
    have hg_bound : ∀ s ∈ Set.Icc (0 : ℝ) h,
        ‖mvdDiff d (Fin.tail idx) h (fun w ↦ u₁ w t) (s • e₀) -
          mvdDiff d (Fin.tail idx) h (fun w ↦ u₁ w t) 0‖ ≤
            (5 : ℝ) ^ d * h * (2 * Osc) + Osc + (5 : ℝ) ^ d * h * Osc := by
      intro s hs
      rw [Real.norm_eq_abs]
      let u_sh : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun w τ ↦ u (w + s • e₀) τ
      let u₁_sh : EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
        fun y τ ↦ fderiv ℝ (fun z ↦ u_sh z τ) y e₀
      have hu₁_sh_eq : ∀ y τ, u₁_sh y τ = u₁ (y + s • e₀) τ := by
        intro y τ
        dsimp only [u₁_sh, u₁, u_sh]
        exact fderiv_comp_add_const_apply (fun z ↦ u z τ) (s • e₀) y e₀
      have hgen_sh : ∀ (r : ℕ) (jdx : Fin r → Fin n)
          (v v_sh : EuclideanSpace ℝ (Fin n) → ℝ → ℝ),
          (∀ w τ, v_sh w τ = v (w + s • e₀) τ) →
          ∀ y, generalBasisDeriv r jdx v_sh y t = generalBasisDeriv r jdx v (y + s • e₀) t := by
        intro r
        induction r with
        | zero => intro _ v v_sh hv y; exact hv y t
        | succ r ih =>
          intro jdx v v_sh hv y
          simp only [generalBasisDeriv]
          refine ih (Fin.tail jdx) _ _ (fun w τ ↦ ?_) y
          have hfn : (fun z ↦ v_sh z τ) = fun z ↦ v (z + s • e₀) τ := funext fun z ↦ hv z τ
          rw [hfn]
          exact fderiv_comp_add_const_apply (fun z ↦ v z τ) (s • e₀) w (basisVec n (jdx 0))
      have h_ih_s := mvdDiff_approx_zero (n := n) hh0 hh1 (by positivity : 0 ≤ 2 * Osc)
        d (Fin.tail idx) (u := u₁_sh) t
        (fun j hj jdx z hz ↦ by
          have hz_le : ‖z + s • e₀‖ ≤ ((d + 1 : ℕ) : ℝ) * h := by
            push_cast
            calc ‖z + s • e₀‖ ≤ ‖z‖ + ‖s • e₀‖ := norm_add_le _ _
              _ = ‖z‖ + |s| * ‖e₀‖ := by rw [norm_smul, Real.norm_eq_abs]
              _ ≤ (d : ℝ) * h + h * 1 := by rw [abs_of_nonneg hs.1, he₀]; nlinarith [hs.2]
              _ = ((d : ℝ) + 1) * h := by ring
          have hd_orig := hdiff (j + 1) (Nat.succ_lt_succ hj) (Fin.cons (idx 0) jdx)
            (z + s • e₀) hz_le
          have heq_fn : (fun w ↦ generalBasisDeriv j jdx u₁_sh w t) =
              fun w ↦ generalBasisDeriv (j + 1) (Fin.cons (idx 0) jdx) u (w + s • e₀) t := by
            ext w
            have h1 : generalBasisDeriv j jdx u₁_sh w t =
                generalBasisDeriv (j + 1) (Fin.cons (idx 0) jdx) u_sh w t := by
              simp [generalBasisDeriv, u₁_sh, e₀]
            rw [h1, hgen_sh (j + 1) (Fin.cons (idx 0) jdx) u u_sh (fun _ _ ↦ rfl) w]
          rw [heq_fn]
          have hadd : DifferentiableAt ℝ (fun w ↦ w + s • e₀) z :=
            (differentiableAt_id).add_const (s • e₀)
          exact hd_orig.comp z hadd)
        (fun z hz ↦ by
          have hz_le : ‖z + s • e₀‖ ≤ ((d + 1 : ℕ) : ℝ) * h := by
            push_cast
            calc ‖z + s • e₀‖ ≤ ‖z‖ + ‖s • e₀‖ := norm_add_le _ _
              _ = ‖z‖ + |s| * ‖e₀‖ := by rw [norm_smul, Real.norm_eq_abs]
              _ ≤ (d : ℝ) * h + h * 1 := by rw [abs_of_nonneg hs.1, he₀]; nlinarith [hs.2]
              _ = ((d : ℝ) + 1) * h := by ring
          have hs0_le : ‖s • e₀‖ ≤ ((d + 1 : ℕ) : ℝ) * h := by
            push_cast
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1, he₀]
            nlinarith [hs.2]
          have h1 := hosc (z + s • e₀) hz_le
          have h2 := hosc (s • e₀) hs0_le
          have h3 : generalBasisDeriv d (Fin.tail idx) u₁_sh z t =
              generalBasisDeriv (d + 1) idx u (z + s • e₀) t := by
            have h1' : generalBasisDeriv d (Fin.tail idx) u₁_sh z t =
                generalBasisDeriv (d + 1) idx u_sh z t := by
              simp [generalBasisDeriv, u₁_sh, e₀]
            rw [h1', hgen_sh (d + 1) idx u u_sh (fun _ _ ↦ rfl) z]
          have h4 : generalBasisDeriv d (Fin.tail idx) u₁_sh 0 t =
              generalBasisDeriv (d + 1) idx u (s • e₀) t := by
            have h1' : generalBasisDeriv d (Fin.tail idx) u₁_sh 0 t =
                generalBasisDeriv (d + 1) idx u_sh 0 t := by
              simp [generalBasisDeriv, u₁_sh, e₀]
            rw [h1', hgen_sh (d + 1) idx u u_sh (fun _ _ ↦ rfl) 0, zero_add]
          rw [h3, h4]
          have htri : |generalBasisDeriv (d + 1) idx u (z + s • e₀) t -
                generalBasisDeriv (d + 1) idx u (s • e₀) t| ≤
              |generalBasisDeriv (d + 1) idx u (z + s • e₀) t -
                generalBasisDeriv (d + 1) idx u 0 t| +
              |generalBasisDeriv (d + 1) idx u (s • e₀) t -
                generalBasisDeriv (d + 1) idx u 0 t| := by
            have heq : generalBasisDeriv (d + 1) idx u (z + s • e₀) t -
                  generalBasisDeriv (d + 1) idx u (s • e₀) t =
                (generalBasisDeriv (d + 1) idx u (z + s • e₀) t -
                  generalBasisDeriv (d + 1) idx u 0 t) -
                (generalBasisDeriv (d + 1) idx u (s • e₀) t -
                  generalBasisDeriv (d + 1) idx u 0 t) := by ring
            rw [heq]; exact abs_sub _ _
          linarith [h1, h2, htri])
      have h_mvd_s_eq : mvdDiff d (Fin.tail idx) h (fun w ↦ u₁ w t) (s • e₀) =
          mvdDiff d (Fin.tail idx) h (fun z ↦ u₁_sh z t) 0 := by
        rw [← zero_add (s • e₀), h_shift_s]
        congr 1; ext w; exact (hu₁_sh_eq w t).symm
      have h_gen_s_eq : generalBasisDeriv d (Fin.tail idx) u₁_sh 0 t =
          generalBasisDeriv (d + 1) idx u (s • e₀) t := by
        have h1' : generalBasisDeriv d (Fin.tail idx) u₁_sh 0 t =
            generalBasisDeriv (d + 1) idx u_sh 0 t := by
          simp [generalBasisDeriv, u₁_sh, e₀]
        rw [h1', hgen_sh (d + 1) idx u u_sh (fun _ _ ↦ rfl) 0, zero_add]
      have hs0_le : ‖s • e₀‖ ≤ ((d + 1 : ℕ) : ℝ) * h := by
        push_cast
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1, he₀]
        nlinarith [hs.2]
      have hosc_s := hosc (s • e₀) hs0_le
      have h_hd_le1 : h ^ d ≤ 1 := pow_le_one₀ hh0.le hh1
      have h_mid : |h ^ d * (generalBasisDeriv (d + 1) idx u (s • e₀) t -
            generalBasisDeriv (d + 1) idx u 0 t)| ≤ Osc := by
        rw [abs_mul, abs_of_pos (pow_pos hh0 d)]
        exact (mul_le_of_le_one_left (abs_nonneg _) h_hd_le1).trans hosc_s
      rw [h_mvd_s_eq]
      rw [h_gen_s_eq] at h_ih_s
      have htri1 : |mvdDiff d (Fin.tail idx) h (fun z ↦ u₁_sh z t) 0 -
            mvdDiff d (Fin.tail idx) h (fun w ↦ u₁ w t) 0| ≤
          |mvdDiff d (Fin.tail idx) h (fun z ↦ u₁_sh z t) 0 -
            h ^ d * generalBasisDeriv (d + 1) idx u (s • e₀) t| +
          |h ^ d * (generalBasisDeriv (d + 1) idx u (s • e₀) t -
            generalBasisDeriv (d + 1) idx u 0 t)| +
          |mvdDiff d (Fin.tail idx) h (fun z ↦ u₁ z t) 0 -
            h ^ d * generalBasisDeriv d (Fin.tail idx) u₁ 0 t| := by
        have heq : mvdDiff d (Fin.tail idx) h (fun z ↦ u₁_sh z t) 0 -
              mvdDiff d (Fin.tail idx) h (fun w ↦ u₁ w t) 0 =
            (mvdDiff d (Fin.tail idx) h (fun z ↦ u₁_sh z t) 0 -
              h ^ d * generalBasisDeriv (d + 1) idx u (s • e₀) t) +
            (h ^ d * (generalBasisDeriv (d + 1) idx u (s • e₀) t -
              generalBasisDeriv (d + 1) idx u 0 t)) -
            (mvdDiff d (Fin.tail idx) h (fun z ↦ u₁ z t) 0 -
              h ^ d * generalBasisDeriv d (Fin.tail idx) u₁ 0 t) := by
          dsimp only [generalBasisDeriv, u₁]; ring
        rw [heq]
        have hstep_a : |(mvdDiff d (Fin.tail idx) h (fun z ↦ u₁_sh z t) 0 -
                h ^ d * generalBasisDeriv (d + 1) idx u (s • e₀) t) +
              h ^ d * (generalBasisDeriv (d + 1) idx u (s • e₀) t -
                generalBasisDeriv (d + 1) idx u 0 t)| ≤
            |mvdDiff d (Fin.tail idx) h (fun z ↦ u₁_sh z t) 0 -
              h ^ d * generalBasisDeriv (d + 1) idx u (s • e₀) t| +
            |h ^ d * (generalBasisDeriv (d + 1) idx u (s • e₀) t -
              generalBasisDeriv (d + 1) idx u 0 t)| := abs_add_le _ _
        have hstep_b := abs_sub
          ((mvdDiff d (Fin.tail idx) h (fun z ↦ u₁_sh z t) 0 -
              h ^ d * generalBasisDeriv (d + 1) idx u (s • e₀) t) +
            h ^ d * (generalBasisDeriv (d + 1) idx u (s • e₀) t -
              generalBasisDeriv (d + 1) idx u 0 t))
          (mvdDiff d (Fin.tail idx) h (fun z ↦ u₁ z t) 0 -
            h ^ d * generalBasisDeriv d (Fin.tail idx) u₁ 0 t)
        linarith
      linarith
    have h_mvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs ↦ (hg_deriv s hs).hasDerivWithinAt) hg_bound (convex_Icc 0 h)
      (left_mem_Icc.mpr hh0.le) (right_mem_Icc.mpr hh0.le)
    simp only [sub_zero, Real.norm_eq_abs, abs_of_pos hh0] at h_mvt
    have hg_h0 : g h - g 0 =
        mvdDiff (d + 1) idx h (fun z ↦ u z t) 0 -
          h * mvdDiff d (Fin.tail idx) h (fun w ↦ u₁ w t) 0 := by
      dsimp only [g, mvdDiff, e₀]
      simp only [zero_smul, zero_add]
      ring
    rw [hg_h0] at h_mvt
    have hpow_h : h * ((5 : ℝ) ^ d * h * Osc) ≤ (5 : ℝ) ^ d * h * Osc := by
      have : 0 ≤ (5 : ℝ) ^ d * h * Osc := by positivity
      nlinarith
    have hpow42 : ((5 : ℝ) ^ d * h * (2 * Osc) + Osc + (5 : ℝ) ^ d * h * Osc) +
        (5 : ℝ) ^ d * Osc ≤ (5 : ℝ) ^ (d + 1) * Osc := by
      have h5pos : (1 : ℝ) ≤ (5 : ℝ) ^ d := one_le_pow₀ (by norm_num)
      have hOsc_le : Osc ≤ (5 : ℝ) ^ d * Osc := by nlinarith [h5pos, hOsc0]
      have h5h : (5 : ℝ) ^ d * h * Osc ≤ (5 : ℝ) ^ d * Osc := by
        have : 0 ≤ (5 : ℝ) ^ d * Osc := by positivity
        nlinarith
      have h5h2 : (5 : ℝ) ^ d * h * (2 * Osc) = 2 * ((5 : ℝ) ^ d * h * Osc) := by ring
      rw [h5h2, pow_succ']
      linarith
    have htri : |mvdDiff (d + 1) idx h (fun z ↦ u z t) 0 -
          h ^ (d + 1) * generalBasisDeriv (d + 1) idx u 0 t| ≤
        |mvdDiff (d + 1) idx h (fun z ↦ u z t) 0 -
          h * mvdDiff d (Fin.tail idx) h (fun w ↦ u₁ w t) 0| +
        h * |mvdDiff d (Fin.tail idx) h (fun w ↦ u₁ w t) 0 -
          h ^ d * generalBasisDeriv d (Fin.tail idx) u₁ 0 t| := by
      have heq : mvdDiff (d + 1) idx h (fun z ↦ u z t) 0 -
            h ^ (d + 1) * generalBasisDeriv (d + 1) idx u 0 t =
          (mvdDiff (d + 1) idx h (fun z ↦ u z t) 0 -
            h * mvdDiff d (Fin.tail idx) h (fun w ↦ u₁ w t) 0) +
          h * (mvdDiff d (Fin.tail idx) h (fun w ↦ u₁ w t) 0 -
            h ^ d * generalBasisDeriv d (Fin.tail idx) u₁ 0 t) := by
        dsimp only [generalBasisDeriv, u₁]; rw [pow_succ']; ring
      rw [heq]
      calc _ ≤ |mvdDiff (d + 1) idx h (fun z ↦ u z t) 0 -
                h * mvdDiff d (Fin.tail idx) h (fun w ↦ u₁ w t) 0| +
              |h * (mvdDiff d (Fin.tail idx) h (fun w ↦ u₁ w t) 0 -
                h ^ d * generalBasisDeriv d (Fin.tail idx) u₁ 0 t)| := abs_add_le _ _
        _ = _ := by rw [abs_mul, abs_of_pos hh0]
    have hmul_ih := mul_le_mul_of_nonneg_left h_ih0 hh0.le
    nlinarith

/-- Recursive Landau–Kolmogorov bound on $|f'(0)|$ from bounds on $[0, k]$. -/
def topDerivBound : ℕ → ℝ → ℝ → ℝ
  | 0, _, Mk => Mk
  | 1, _, Mk => Mk
  | k + 2, M₀, Mk => 2 * M₀ + topDerivBound (k + 1) (2 * M₀) Mk

theorem topDerivBound_nonneg :
    ∀ (k : ℕ) {M₀ Mk : ℝ}, 0 ≤ M₀ → 0 ≤ Mk → 0 ≤ topDerivBound k M₀ Mk
  | 0, _, _, _, hMk0 => hMk0
  | 1, _, _, _, hMk0 => hMk0
  | k + 2, M₀, Mk, hM₀0, hMk0 => by
    simp only [topDerivBound]
    have ih := topDerivBound_nonneg (k + 1) (by positivity : 0 ≤ 2 * M₀) hMk0
    positivity

theorem firstDeriv_bound_on_Icc :
    ∀ (k : ℕ), 1 ≤ k → ∀ {M₀ Mk : ℝ}, 0 ≤ M₀ → 0 ≤ Mk →
      ∀ {f : ℕ → ℝ → ℝ},
      (∀ s ∈ Set.Icc (0 : ℝ) (k : ℝ), |f 0 s| ≤ M₀) →
      (∀ j : ℕ, j < k → ∀ s ∈ Set.Icc (0 : ℝ) (k : ℝ), HasDerivAt (f j) (f (j + 1) s) s) →
      (∀ s ∈ Set.Icc (0 : ℝ) (k : ℝ), |f k s| ≤ Mk) →
      |f 1 0| ≤ topDerivBound k M₀ Mk
  | 0, hk, _, _, _, _, _, _, _, _ => by omega
  | 1, _, _, Mk, _, _, f, _, _, hfk => by
    simpa [topDerivBound] using hfk 0 ⟨le_rfl, by norm_num⟩
  | k + 2, _, M₀, Mk, hM₀0, hMk0, f, hf0, hf_der, hfk => by
    have hh_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        ‖f 1 s - f 1 0‖ ≤ topDerivBound (k + 1) (2 * M₀) Mk := by
      intro s hs
      rw [Real.norm_eq_abs]
      let g : ℕ → ℝ → ℝ := fun j r ↦ f j (r + s) - f j r
      have h_sub_Icc : ∀ r ∈ Set.Icc (0 : ℝ) ((k + 1 : ℕ) : ℝ),
          r ∈ Set.Icc (0 : ℝ) ((k + 2 : ℕ) : ℝ) ∧
          r + s ∈ Set.Icc (0 : ℝ) ((k + 2 : ℕ) : ℝ) := by
        intro r hr
        push_cast at hr ⊢
        exact ⟨⟨hr.1, by linarith [hr.2]⟩, ⟨by linarith [hr.1, hs.1], by linarith [hr.2, hs.2]⟩⟩
      have hg0 : ∀ r ∈ Set.Icc (0 : ℝ) ((k + 1 : ℕ) : ℝ), |g 0 r| ≤ 2 * M₀ := by
        intro r hr
        obtain ⟨hr0, hrs⟩ := h_sub_Icc r hr
        dsimp only [g]
        have h1 := abs_sub (f 0 (r + s)) (f 0 r)
        linarith [hf0 (r + s) hrs, hf0 r hr0]
      have hg_der : ∀ j : ℕ, j < k + 1 → ∀ r ∈ Set.Icc (0 : ℝ) ((k + 1 : ℕ) : ℝ),
          HasDerivAt (g j) (g (j + 1) r) r := by
        intro j hj r hr
        obtain ⟨hr0, hrs⟩ := h_sub_Icc r hr
        have h1 : HasDerivAt (fun τ ↦ f j (τ + s)) (f (j + 1) (r + s)) r := by
          have hc := (hf_der j (by omega) (r + s) hrs).comp r ((hasDerivAt_id r).add_const s)
          simpa [Function.comp_def] using hc
        exact h1.sub (hf_der j (by omega) r hr0)
      have hgk : ∀ r ∈ Set.Icc (0 : ℝ) ((k + 1 : ℕ) : ℝ), |g (k + 1) r| ≤ Mk := by
        intro r hr
        obtain ⟨hr0, hrs⟩ := h_sub_Icc r hr
        dsimp only [g]
        have hsub_icc : Set.Icc r (r + s) ⊆ Set.Icc (0 : ℝ) ((k + 2 : ℕ) : ℝ) :=
          fun τ hτ ↦ ⟨hr0.1.trans hτ.1, hτ.2.trans hrs.2⟩
        have h_mvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun τ hτ ↦ (hf_der (k + 1) (by omega) τ (hsub_icc hτ)).hasDerivWithinAt)
          (fun τ hτ ↦ by rw [Real.norm_eq_abs]; exact hfk τ (hsub_icc hτ))
          (convex_Icc r (r + s)) (left_mem_Icc.mpr (by linarith [hs.1]))
          (right_mem_Icc.mpr (by linarith [hs.1]))
        rw [Real.norm_eq_abs] at h_mvt
        have hdist : ‖(r + s) - r‖ = s := by
          rw [add_sub_cancel_left, Real.norm_eq_abs, abs_of_nonneg hs.1]
        rw [hdist] at h_mvt
        nlinarith [hs.2]
      have hLg := firstDeriv_bound_on_Icc (k + 1) (by omega) (by positivity) hMk0 hg0 hg_der hgk
      simpa [g] using hLg
    simp only [topDerivBound]
    let h : ℝ → ℝ := fun s ↦ f 0 s - s * f 1 0
    have hh_sub : ∀ s ∈ Set.Icc (0 : ℝ) 1, s ∈ Set.Icc (0 : ℝ) ((k + 2 : ℕ) : ℝ) := by
      intro s hs
      push_cast
      exact ⟨hs.1, by linarith [hs.2]⟩
    have hh_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt h (f 1 s - f 1 0) s := by
      intro s hs
      have h1 := hf_der 0 (by omega) s (hh_sub s hs)
      have h2 : HasDerivAt (fun r : ℝ ↦ r * f 1 0) (f 1 0) s := by
        simpa using (hasDerivAt_id s).mul_const (f 1 0)
      exact h1.sub h2
    have h_mvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs ↦ (hh_deriv s hs).hasDerivWithinAt) hh_bound (convex_Icc 0 1)
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    have hh10 : h 1 - h 0 = f 0 1 - f 0 0 - f 1 0 := by dsimp only [h]; ring
    rw [hh10] at h_mvt
    simp only [sub_zero, Real.norm_eq_abs, abs_one, mul_one] at h_mvt
    have h1 := abs_sub (f 0 1 - f 0 0) (f 0 1 - f 0 0 - f 1 0)
    have h2 : (f 0 1 - f 0 0) - (f 0 1 - f 0 0 - f 1 0) = f 1 0 := by ring
    rw [h2] at h1
    have h3 := abs_sub (f 0 1) (f 0 0)
    have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) ((k + 2 : ℕ) : ℝ) := ⟨le_rfl, by positivity⟩
    have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) ((k + 2 : ℕ) : ℝ) := hh_sub 1 ⟨zero_le_one, le_rfl⟩
    linarith [hf0 1 h1_mem, hf0 0 h0_mem]

end Papers.arxiv_2306_11554

end
