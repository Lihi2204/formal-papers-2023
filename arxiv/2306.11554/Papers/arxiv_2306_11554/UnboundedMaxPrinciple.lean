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
# Maximum Principle in Unbounded Domains (Theorem 1.3)

Formalizes Section 3.2 (`\label{3.2}`, Theorem 1.3 `\label{MPUB}`) of Lingwei Ma, Yahong Guo,
and Zhenqiu Zhang, *Radial symmetry and Liouville theorem for master equations*
(`arXiv:2306.11554`).

## Main declarations

- `Papers.arxiv_2306_11554.maxPrincipleUnbounded`: Theorem 1.3, proving that any
  function $w \in C^{2s+\epsilon, s+\epsilon}_{x,t,\mathrm{loc}}(\Sigma_{\nu,\lambda} \times
  \mathbb{R}) \cap \mathcal{L}(\mathbb{R}^n \times \mathbb{R})$ that is upper semicontinuous up to
  $T_{\nu,\lambda}$, bounded from above on $\Sigma_{\nu,\lambda} \times \mathbb{R}$, antisymmetric
  across $T_{\nu,\lambda}$, and satisfies $(\partial_t - \Delta)^s w(x,t) \le 0$ wherever
  $w(x,t) > 0$ in $\Sigma_{\nu,\lambda} \times \mathbb{R}$ must satisfy $w \le 0$ on
  $\Sigma_{\nu,\lambda} \times \mathbb{R}$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_11554

open MeasureTheory Metric Set Real Filter

private def baseParabolicCutoff (n : ℕ) (y : EuclideanSpace ℝ (Fin n)) (τ : ℝ) : ℝ :=
  spaceCutoff n y * timeCutoff τ

private lemma contDiff_baseParabolicCutoff (n : ℕ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (Function.uncurry (baseParabolicCutoff n)) := by
  have heq : Function.uncurry (baseParabolicCutoff n) =
      fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ spaceCutoff n p.1 * timeCutoff p.2 := by
    ext ⟨y, τ⟩; rfl
  rw [heq]
  exact ((contDiff_spaceCutoff n).comp contDiff_fst).mul (contDiff_timeCutoff.comp contDiff_snd)

private lemma hasCompactSupport_baseParabolicCutoff (n : ℕ) :
    HasCompactSupport (Function.uncurry (baseParabolicCutoff n)) := by
  have hsub : Function.support (Function.uncurry (baseParabolicCutoff n)) ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by
    rintro ⟨y, τ⟩ hp
    rw [Function.mem_support, Function.uncurry_apply_pair, baseParabolicCutoff] at hp
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hlt
      push Not at hlt
      exact hp (by simp [spaceCutoff_eq_zero hlt.le])
    · rw [Set.mem_Icc]
      by_contra hnot
      rw [not_and_or, not_le, not_le] at hnot
      have h1 : 1 ≤ |τ| := by
        rw [le_abs]
        rcases hnot with h1 | h2
        · right; linarith
        · left; linarith
      exact hp (by simp [timeCutoff_eq_zero h1])
  exact HasCompactSupport.of_support_subset_isCompact
    ((isCompact_closedBall 0 1).prod isCompact_Icc) hsub

private lemma antisymmParabolicCutoff_bound {n : ℕ} {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) :
    ∃ C_cut : ℝ, 0 ≤ C_cut ∧
      ∀ (lam : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (t₀ r : ℝ), 0 < r →
        ∀ (x : EuclideanSpace ℝ (Fin n)) (t : ℝ),
          |fractionalHeatOp n s
            (fun y τ ↦
              spaceCutoff n (r⁻¹ • (y - x₀)) * timeCutoff ((τ - t₀) / r ^ 2) -
              spaceCutoff n (r⁻¹ • (reflectAcross ν lam y - x₀)) * timeCutoff ((τ - t₀) / r ^ 2))
            x t| ≤ C_cut / r ^ (2 * s) := by
  obtain ⟨C₀, hC₀0, hC₀⟩ := lemma_2_2_fractionalHeat_cutoff_bound (n := n) hs0 hs1
    ((contDiff_baseParabolicCutoff n).of_le (WithTop.coe_le_coe.mpr le_top))
    (hasCompactSupport_baseParabolicCutoff n)
  refine ⟨2 * C₀, by positivity, fun lam x₀ t₀ r hr x t ↦ ?_⟩
  let u₁ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
    fun y τ ↦ baseParabolicCutoff n (r⁻¹ • (y - x₀)) ((τ - t₀) / r ^ 2)
  let u₂ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
    fun y τ ↦ u₁ (reflectAcross ν lam y) τ
  have hu₁_diff : ContDiff ℝ 2 (Function.uncurry u₁) := by
    have heq : Function.uncurry u₁ = Function.uncurry (baseParabolicCutoff n) ∘
        fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ (r⁻¹ • (p.1 - x₀), (p.2 - t₀) * (r ^ 2)⁻¹) := by
      ext ⟨y, τ⟩; simp [u₁, div_eq_mul_inv]
    rw [heq]
    refine ((contDiff_baseParabolicCutoff n).of_le (WithTop.coe_le_coe.mpr le_top)).comp ?_
    exact ((contDiff_const (c := r⁻¹)).smul (contDiff_fst.sub contDiff_const)).prodMk
      (ContDiff.mul (contDiff_snd.sub contDiff_const) (contDiff_const (c := (r ^ 2)⁻¹)))
  have hu₁_supp : HasCompactSupport (Function.uncurry u₁) := by
    have hsub : Function.support (Function.uncurry u₁) ⊆
        Metric.closedBall x₀ r ×ˢ Set.Icc (t₀ - r ^ 2) (t₀ + r ^ 2) := by
      rintro ⟨y, τ⟩ hp
      rw [Function.mem_support, Function.uncurry_apply_pair] at hp
      dsimp only [u₁, baseParabolicCutoff] at hp
      have h1 : spaceCutoff n (r⁻¹ • (y - x₀)) ≠ 0 := left_ne_zero_of_mul hp
      have h2 : timeCutoff ((τ - t₀) / r ^ 2) ≠ 0 := right_ne_zero_of_mul hp
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_eq_norm]
        by_contra hlt
        push Not at hlt
        refine h1 (spaceCutoff_eq_zero ?_)
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
        have : 1 ≤ r⁻¹ * r := by rw [inv_mul_cancel₀ hr.ne']
        exact this.trans (mul_le_mul_of_nonneg_left hlt.le (inv_pos.mpr hr).le)
      · rw [Set.mem_Icc]
        by_contra hnot
        rw [not_and_or, not_le, not_le] at hnot
        have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
        have h_abs : 1 ≤ |(τ - t₀) / r ^ 2| := by
          rw [le_abs]
          rcases hnot with ha | hb
          · right; rw [← neg_div, le_div_iff₀ hr2]; linarith
          · left; rw [le_div_iff₀ hr2]; linarith
        exact h2 (timeCutoff_eq_zero h_abs)
    exact HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall x₀ r).prod isCompact_Icc) hsub
  have hu₂_diff : ContDiff ℝ 2 (Function.uncurry u₂) := by
    have heq : Function.uncurry u₂ = Function.uncurry u₁ ∘
        fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ (reflectAcross ν lam p.1, p.2) := by
      ext ⟨y, τ⟩; rfl
    rw [heq]
    refine hu₁_diff.comp (ContDiff.prodMk ?_ contDiff_snd)
    have hrefl_fn : (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ reflectAcross ν lam p.1) =
        fun p ↦ p.1 - (2 * (inner ℝ p.1 ν - lam)) • ν := by
      ext p; simp [reflectAcross_def]
    rw [hrefl_fn]
    have hinner_d : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ inner ℝ p.1 ν) :=
      ContDiff.inner (𝕜 := ℝ) contDiff_fst contDiff_const
    exact contDiff_fst.sub
      ((contDiff_const.mul (hinner_d.sub contDiff_const)).smul contDiff_const)
  have hu₂_supp : HasCompactSupport (Function.uncurry u₂) := by
    have hsub : Function.support (Function.uncurry u₂) ⊆
        Metric.closedBall (reflectAcross ν lam x₀) r ×ˢ Set.Icc (t₀ - r ^ 2) (t₀ + r ^ 2) := by
      rintro ⟨y, τ⟩ hp
      rw [Function.mem_support, Function.uncurry_apply_pair] at hp
      dsimp only [u₂, u₁, baseParabolicCutoff] at hp
      have h1 : spaceCutoff n (r⁻¹ • (reflectAcross ν lam y - x₀)) ≠ 0 := left_ne_zero_of_mul hp
      have h2 : timeCutoff ((τ - t₀) / r ^ 2) ≠ 0 := right_ne_zero_of_mul hp
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_closedBall]
        by_contra hlt
        push Not at hlt
        have hdist : dist (reflectAcross ν lam y) x₀ = dist y (reflectAcross ν lam x₀) := by
          rw [← (isometry_reflectAcross hν lam).dist_eq y (reflectAcross ν lam x₀),
            reflectAcross_involutive hν lam x₀]
        refine h1 (spaceCutoff_eq_zero ?_)
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
        have : 1 ≤ r⁻¹ * r := by rw [inv_mul_cancel₀ hr.ne']
        exact this.trans (mul_le_mul_of_nonneg_left
          (by rw [← dist_eq_norm, hdist]; exact hlt.le) (inv_pos.mpr hr).le)
      · rw [Set.mem_Icc]
        by_contra hnot
        rw [not_and_or, not_le, not_le] at hnot
        have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
        have h_abs : 1 ≤ |(τ - t₀) / r ^ 2| := by
          rw [le_abs]
          rcases hnot with ha | hb
          · right; rw [← neg_div, le_div_iff₀ hr2]; linarith
          · left; rw [le_div_iff₀ hr2]; linarith
        exact h2 (timeCutoff_eq_zero h_abs)
    exact HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall (reflectAcross ν lam x₀) r).prod isCompact_Icc) hsub
  obtain ⟨hu₁_y, hu₁_t⟩ :=
    integrableOn_fractionalHeatIntegrand_of_contDiff hs0 hs1 hu₁_diff hu₁_supp x t
  obtain ⟨hu₂_y, hu₂_t⟩ :=
    integrableOn_fractionalHeatIntegrand_of_contDiff hs0 hs1 hu₂_diff hu₂_supp x t
  have hfn_eq : (fun y τ ↦
      spaceCutoff n (r⁻¹ • (y - x₀)) * timeCutoff ((τ - t₀) / r ^ 2) -
      spaceCutoff n (r⁻¹ • (reflectAcross ν lam y - x₀)) * timeCutoff ((τ - t₀) / r ^ 2)) =
      fun y τ ↦ u₁ y τ - u₂ y τ := rfl
  have hu₂_eq : u₂ = reflectedFn ν lam u₁ := rfl
  rw [hfn_eq, fractionalHeatOp_sub n s u₁ u₂ x t hu₁_y hu₂_y hu₁_t hu₂_t,
    hu₂_eq, fractionalHeatOp_reflectAcross s hν lam u₁ x t]
  have hb1 : |fractionalHeatOp n s u₁ x t| ≤ C₀ / r ^ (2 * s) := hC₀ x₀ t₀ r hr x t
  have hb2 : |fractionalHeatOp n s u₁ (reflectAcross ν lam x) t| ≤ C₀ / r ^ (2 * s) :=
    hC₀ x₀ t₀ r hr (reflectAcross ν lam x) t
  calc |fractionalHeatOp n s u₁ x t - fractionalHeatOp n s u₁ (reflectAcross ν lam x) t|
      ≤ |fractionalHeatOp n s u₁ x t| + |fractionalHeatOp n s u₁ (reflectAcross ν lam x) t| :=
        abs_sub _ _
    _ ≤ C₀ / r ^ (2 * s) + C₀ / r ^ (2 * s) := add_le_add hb1 hb2
    _ = (2 * C₀) / r ^ (2 * s) := by ring

private def antisymmSpatialCutoff {n : ℕ} (ν : EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  spaceCutoff n (ρ⁻¹ • (x - x₀)) - spaceCutoff n (ρ⁻¹ • (reflectAcross ν lam x - x₀))

private lemma continuous_antisymmSpatialCutoff {n : ℕ} {ν : EuclideanSpace ℝ (Fin n)}
    (hν : ‖ν‖ = 1) (lam : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (ρ : ℝ) :
    Continuous (antisymmSpatialCutoff ν lam x₀ ρ) := by
  unfold antisymmSpatialCutoff
  have h1 : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ spaceCutoff n (ρ⁻¹ • (x - x₀))) :=
    (contDiff_spaceCutoff n).continuous.comp
      ((continuous_const (y := ρ⁻¹)).smul (continuous_id.sub continuous_const))
  have h2 : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
      spaceCutoff n (ρ⁻¹ • (reflectAcross ν lam x - x₀))) :=
    (contDiff_spaceCutoff n).continuous.comp
      ((continuous_const (y := ρ⁻¹)).smul
        ((isometry_reflectAcross hν lam).continuous.sub continuous_const))
  exact h1.sub h2

/-- **Theorem 1.3 (`\label{MPUB}`, Maximum Principle in Unbounded Domains)**:
Let $w \in C^{2s+\epsilon, s+\epsilon}_{x,t,\mathrm{loc}}(\Sigma_{\nu,\lambda} \times \mathbb{R})
\cap \mathcal{L}(\mathbb{R}^n \times \mathbb{R})$ be upper semicontinuous up to $T_{\nu,\lambda}$
and bounded from above in $\Sigma_{\nu,\lambda} \times \mathbb{R}$. Suppose that
$(\partial_t - \Delta)^s w(x,t) \le 0$ at every point $(x,t) \in \Sigma_{\nu,\lambda} \times
\mathbb{R}$ where $w(x,t) > 0$, and $w(x^{\nu,\lambda}, t) = -w(x, t)$.
Then $w(x,t) \le 0$ for all $(x,t) \in \Sigma_{\nu,\lambda} \times \mathbb{R}$. -/
theorem maxPrincipleUnbounded {n : ℕ} {s ε : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hε : 0 < ε)
    {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) (lam : ℝ)
    {w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hw_loc : IsParabolicHolderLoc n (s + ε) (leftHalfSpace ν lam) Set.univ w)
    (hw_slow : IsSlowlyIncreasing n s w)
    (hw_meas : AEStronglyMeasurable (Function.uncurry w) volume)
    (hw_usc : UpperSemicontinuousOn (Function.uncurry w)
      (closure (leftHalfSpace ν lam) ×ˢ Set.univ))
    (hw_bdd : ∃ M : ℝ, ∀ x ∈ leftHalfSpace ν lam, ∀ t : ℝ, w x t ≤ M)
    (hw_subsol : ∀ x ∈ leftHalfSpace ν lam, ∀ t : ℝ, 0 < w x t →
      fractionalHeatOp n s w x t ≤ 0)
    (hw_anti : ∀ (x : EuclideanSpace ℝ (Fin n)) (t : ℝ), w (reflectAcross ν lam x) t = -w x t) :
    ∀ x ∈ leftHalfSpace ν lam, ∀ t : ℝ, w x t ≤ 0 := by
  by_contra hnot
  push Not at hnot
  obtain ⟨x₀, hx₀H, t₀, hw₀_pos⟩ := hnot
  obtain ⟨M_up, hM_up⟩ := hw_bdd
  let S : Set ℝ := {r | ∃ x ∈ leftHalfSpace ν lam, ∃ t : ℝ, w x t = r}
  have hS_ne : S.Nonempty := ⟨w x₀ t₀, x₀, hx₀H, t₀, rfl⟩
  have hS_bdd : BddAbove S := ⟨M_up, by rintro r ⟨x, hx, t, rfl⟩; exact hM_up x hx t⟩
  set A : ℝ := sSup S
  have hle_A : ∀ x ∈ leftHalfSpace ν lam, ∀ t : ℝ, w x t ≤ A := fun x hx t ↦
    le_csSup hS_bdd ⟨x, hx, t, rfl⟩
  have hA_pos : 0 < A := lt_of_lt_of_le hw₀_pos (hle_A x₀ hx₀H t₀)
  obtain ⟨C_cut, hC_cut0, h_cut⟩ := antisymmParabolicCutoff_bound (n := n) hs0 hs1 hν
  obtain ⟨c_slab, hc_slab_pos, h_slab⟩ :=
    fractionalHeatConst_mul_reflect_integral_ge (n := n) hs0 hs1
  have h_seq : ∀ k : ℕ, ∃ (xk : EuclideanSpace ℝ (Fin n)) (tk : ℝ),
      xk ∈ leftHalfSpace ν lam ∧ A - A / (2 * ((k : ℝ) + 1)) < w xk tk := by
    intro k
    have hlt : A - A / (2 * ((k : ℝ) + 1)) < A := by
      have : 0 < A / (2 * ((k : ℝ) + 1)) := by positivity
      linarith
    obtain ⟨r, ⟨xk, hxk, tk, rfl⟩, hr⟩ := exists_lt_of_lt_csSup hS_ne hlt
    exact ⟨xk, tk, hxk, hr⟩
  have h_contra_k : ∀ k : ℕ,
      2 * A * (c_slab / (3 / 2 : ℝ) ^ (2 * s)) ≤
        (C_cut * (2 : ℝ) ^ (2 * s)) * (A / (2 * ((k : ℝ) + 1))) := by
    intro k
    obtain ⟨xk, tk, hxkH, hwk_gt⟩ := h_seq k
    set Ak : ℝ := w xk tk
    set εk : ℝ := A - Ak
    have hεk_nonneg : 0 ≤ εk := sub_nonneg.mpr (hle_A xk hxkH tk)
    have hεk_lt : εk < A / (2 * ((k : ℝ) + 1)) := by linarith
    have hεk_half : εk < A / 2 := by
      have hden : (2 : ℝ) ≤ 2 * ((k : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hdiv : A / (2 * ((k : ℝ) + 1)) ≤ A / 2 :=
        div_le_div_of_nonneg_left hA_pos.le zero_lt_two hden
      linarith
    have hAk_pos : 0 < Ak := by linarith
    set rk : ℝ := lam - inner ℝ xk ν
    have hrk_pos : 0 < rk := sub_pos.mpr hxkH
    set ρk : ℝ := rk / 2
    have hρk_pos : 0 < ρk := half_pos hrk_pos
    let Φk : EuclideanSpace ℝ (Fin n) → ℝ := antisymmSpatialCutoff ν lam xk ρk
    let ηk : ℝ → ℝ := fun t ↦ timeCutoff ((t - tk) / ρk ^ 2)
    let Vk : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun x t ↦ w x t + εk * (Φk x * ηk t)
    have hΦk_anti : ∀ x : EuclideanSpace ℝ (Fin n), Φk (reflectAcross ν lam x) = -Φk x := by
      intro x
      dsimp only [Φk, antisymmSpatialCutoff]
      rw [reflectAcross_involutive hν lam x]
      ring
    have hΦk_refl_zero : ∀ x ∈ leftHalfSpace ν lam,
        spaceCutoff n (ρk⁻¹ • (reflectAcross ν lam x - xk)) = 0 := by
      intro x hxH
      refine spaceCutoff_eq_zero ?_
      have hinner_diff : rk < inner ℝ (reflectAcross ν lam x - xk) ν := by
        rw [inner_sub_left, inner_reflectAcross hν]
        have hx1 : inner ℝ x ν < lam := hxH
        linarith
      have hcs : |inner ℝ (reflectAcross ν lam x - xk) ν| ≤ ‖reflectAcross ν lam x - xk‖ := by
        simpa [hν] using abs_real_inner_le_norm (reflectAcross ν lam x - xk) ν
      have hnorm_gt : rk ≤ ‖reflectAcross ν lam x - xk‖ :=
        le_trans hinner_diff.le ((le_abs_self _).trans hcs)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρk_pos)]
      have h1 : 1 ≤ ρk⁻¹ * rk := by
        dsimp only [ρk]
        rw [inv_div]
        have : rk ≠ 0 := hrk_pos.ne'
        field_simp
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_left hnorm_gt (inv_pos.mpr hρk_pos).le)
    have hΦk_nonneg : ∀ x ∈ leftHalfSpace ν lam, 0 ≤ Φk x := by
      intro x hxH
      dsimp only [Φk, antisymmSpatialCutoff]
      rw [hΦk_refl_zero x hxH, sub_zero]
      exact spaceCutoff_nonneg n _
    have hΦk_le_one : ∀ x ∈ leftHalfSpace ν lam, Φk x ≤ 1 := by
      intro x hxH
      dsimp only [Φk, antisymmSpatialCutoff]
      rw [hΦk_refl_zero x hxH, sub_zero]
      exact spaceCutoff_le_one n _
    have hΦk_xk : Φk xk = 1 := by
      dsimp only [Φk, antisymmSpatialCutoff]
      rw [hΦk_refl_zero xk hxkH, sub_zero, sub_self, smul_zero, spaceCutoff_zero]
    have hΦk_outside : ∀ x ∈ leftHalfSpace ν lam, x ∉ Metric.closedBall xk ρk → Φk x = 0 := by
      intro x hxH hx_not
      dsimp only [Φk, antisymmSpatialCutoff]
      rw [hΦk_refl_zero x hxH, sub_zero]
      refine spaceCutoff_eq_zero ?_
      rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hx_not
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρk_pos)]
      have h1 : 1 ≤ ρk⁻¹ * ρk := by
        rw [inv_mul_cancel₀ hρk_pos.ne']
      exact h1.trans (mul_le_mul_of_nonneg_left hx_not.le (inv_pos.mpr hρk_pos).le)
    have hball_sub : Metric.closedBall xk ρk ⊆ leftHalfSpace ν lam := by
      intro x hx
      rw [Metric.mem_closedBall, dist_eq_norm] at hx
      change inner ℝ x ν < lam
      have hcs : |inner ℝ (x - xk) ν| ≤ ‖x - xk‖ := by
        simpa [hν] using abs_real_inner_le_norm (x - xk) ν
      have h1 : inner ℝ x ν - inner ℝ xk ν ≤ ρk := by
        rw [← inner_sub_left]
        exact (le_abs_self _).trans (hcs.trans hx)
      dsimp only [rk, ρk] at h1 ⊢
      linarith
    have hQ_sub : Metric.closedBall xk ρk ×ˢ Set.Icc (tk - ρk ^ 2) (tk + ρk ^ 2) ⊆
        closure (leftHalfSpace ν lam) ×ˢ Set.univ :=
      Set.prod_mono (hball_sub.trans subset_closure) (Set.subset_univ _)
    have hQ_comp : IsCompact
        (Metric.closedBall xk ρk ×ˢ Set.Icc (tk - ρk ^ 2) (tk + ρk ^ 2)) :=
      (isCompact_closedBall xk ρk).prod isCompact_Icc
    have hQ_ne : (Metric.closedBall xk ρk ×ˢ Set.Icc (tk - ρk ^ 2) (tk + ρk ^ 2)).Nonempty :=
      ⟨(xk, tk), Metric.mem_closedBall_self hρk_pos.le,
        ⟨by linarith [sq_nonneg ρk], by linarith [sq_nonneg ρk]⟩⟩
    have hVk_usc : UpperSemicontinuousOn (Function.uncurry Vk)
        (Metric.closedBall xk ρk ×ˢ Set.Icc (tk - ρk ^ 2) (tk + ρk ^ 2)) := by
      have hw_sub := hw_usc.mono hQ_sub
      have hΦ_cont : Continuous Φk := continuous_antisymmSpatialCutoff hν lam xk ρk
      have hη_cont : Continuous ηk :=
        contDiff_timeCutoff.continuous.comp ((continuous_id.sub continuous_const).div_const _)
      have hpert_cont : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
          εk * (Φk p.1 * ηk p.2)) :=
        continuous_const.mul ((hΦ_cont.comp continuous_fst).mul (hη_cont.comp continuous_snd))
      have heq_fn : Function.uncurry Vk =
          fun p ↦ Function.uncurry w p + εk * (Φk p.1 * ηk p.2) := by
        ext ⟨x, t⟩; rfl
      rw [heq_fn]
      exact hw_sub.add (hpert_cont.upperSemicontinuous.upperSemicontinuousOn _)
    obtain ⟨p_bar, hp_bar_mem, hp_bar_max⟩ := hVk_usc.exists_isMaxOn hQ_ne hQ_comp
    set x_bar : EuclideanSpace ℝ (Fin n) := p_bar.1
    set t_bar : ℝ := p_bar.2
    have hx_bar_H : x_bar ∈ leftHalfSpace ν lam := hball_sub hp_bar_mem.1
    have hVk_xk : Vk xk tk = A := by
      have hη0 : ηk tk = 1 := timeCutoff_eq_one (by simp)
      simp only [Vk, hΦk_xk, hη0, mul_one, εk, Ak]
      ring
    have hVk_bar_ge : A ≤ Vk x_bar t_bar := by
      rw [← hVk_xk]
      exact hp_bar_max (a := (xk, tk))
        ⟨Metric.mem_closedBall_self hρk_pos.le,
          ⟨by linarith [sq_nonneg ρk], by linarith [sq_nonneg ρk]⟩⟩
    have hVk_global_max : ∀ y ∈ leftHalfSpace ν lam, ∀ τ : ℝ, Vk y τ ≤ Vk x_bar t_bar := by
      intro y hyH τ
      by_cases hyB : y ∈ Metric.closedBall xk ρk
      · by_cases hτ : τ ∈ Set.Icc (tk - ρk ^ 2) (tk + ρk ^ 2)
        · exact hp_bar_max (a := (y, τ)) ⟨hyB, hτ⟩
        · simp only [Set.mem_Icc, not_and_or, not_le] at hτ
          have hη_zero : ηk τ = 0 := by
            refine timeCutoff_eq_zero ?_
            rw [le_abs]
            have hρ2 : 0 < ρk ^ 2 := sq_pos_of_pos hρk_pos
            rcases hτ with h1 | h2
            · right
              rw [← neg_div, le_div_iff₀ hρ2]
              linarith
            · left
              rw [le_div_iff₀ hρ2]
              linarith
          have hVy : Vk y τ = w y τ := by simp [Vk, hη_zero]
          linarith [hle_A y hyH τ]
      · have hΦy : Φk y = 0 := hΦk_outside y hyH hyB
        have hVy : Vk y τ = w y τ := by simp [Vk, hΦy]
        linarith [hle_A y hyH τ]
    have hw_bar_pos : 0 < w x_bar t_bar := by
      have hΦ_le1 : Φk x_bar ≤ 1 := hΦk_le_one x_bar hx_bar_H
      have hη_le1 : ηk t_bar ≤ 1 := timeCutoff_le_one _
      have hη_nonneg : 0 ≤ ηk t_bar := timeCutoff_nonneg _
      have hΦ_nonneg : 0 ≤ Φk x_bar := hΦk_nonneg x_bar hx_bar_H
      have hprod_le1 : Φk x_bar * ηk t_bar ≤ 1 := by nlinarith
      have hdef : w x_bar t_bar = Vk x_bar t_bar - εk * (Φk x_bar * ηk t_bar) := by
        dsimp [Vk]; ring
      nlinarith
    have hw_bar_sub : fractionalHeatOp n s w x_bar t_bar ≤ 0 :=
      hw_subsol x_bar hx_bar_H t_bar hw_bar_pos
    have hH_open : IsOpen (leftHalfSpace ν lam) :=
      isOpen_lt (continuous_id.inner continuous_const) continuous_const
    obtain ⟨hint_w_y, hint_w_t⟩ :=
      integrable_fractionalHeatIntegrand_of_isSlowlyIncreasing hs0 hs1 hε hH_open hx_bar_H
        hw_loc hw_slow hw_meas t_bar
    let ψk : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y τ ↦ Φk y * ηk τ
    have hψk_diff : ContDiff ℝ 2 (Function.uncurry ψk) := by
      have heq : Function.uncurry ψk = fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ Φk p.1 * ηk p.2 := by
        ext ⟨y, τ⟩; rfl
      rw [heq]
      have hΦ_d : ContDiff ℝ 2 Φk := by
        have h1 : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦
            spaceCutoff n (ρk⁻¹ • (y - xk))) :=
          ((contDiff_spaceCutoff n).of_le (WithTop.coe_le_coe.mpr le_top)).comp
            ((contDiff_const (c := ρk⁻¹)).smul (contDiff_id.sub contDiff_const))
        have h2 : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦
            spaceCutoff n (ρk⁻¹ • (reflectAcross ν lam y - xk))) := by
          refine ((contDiff_spaceCutoff n).of_le (WithTop.coe_le_coe.mpr le_top)).comp ?_
          have hrefl_fn : (fun y : EuclideanSpace ℝ (Fin n) ↦ reflectAcross ν lam y - xk) =
              fun y ↦ (y - (2 * (inner ℝ y ν - lam)) • ν) - xk := by
            ext y; simp [reflectAcross_def]
          refine (contDiff_const (c := ρk⁻¹)).smul ?_
          rw [hrefl_fn]
          have hinner_d : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ inner ℝ y ν) :=
            ContDiff.inner (𝕜 := ℝ) contDiff_id contDiff_const
          exact (contDiff_id.sub
            ((contDiff_const.mul (hinner_d.sub contDiff_const)).smul contDiff_const)).sub
            contDiff_const
        exact h1.sub h2
      have hη_d : ContDiff ℝ 2 ηk := by
        have heq_η : ηk = fun t : ℝ ↦ timeCutoff ((t - tk) * (ρk ^ 2)⁻¹) := by
          ext t; simp [ηk, div_eq_mul_inv]
        rw [heq_η]
        exact (contDiff_timeCutoff.of_le (WithTop.coe_le_coe.mpr le_top)).comp
          (ContDiff.mul (contDiff_id.sub contDiff_const) (contDiff_const (c := (ρk ^ 2)⁻¹)))
      exact (hΦ_d.comp contDiff_fst).mul (hη_d.comp contDiff_snd)
    have hψk_supp : HasCompactSupport (Function.uncurry ψk) := by
      have hsub : Function.support (Function.uncurry ψk) ⊆
          (Metric.closedBall xk ρk ∪ Metric.closedBall (reflectAcross ν lam xk) ρk) ×ˢ
            Set.Icc (tk - ρk ^ 2) (tk + ρk ^ 2) := by
        rintro ⟨y, τ⟩ hp
        rw [Function.mem_support, Function.uncurry_apply_pair] at hp
        have hΦ_ne : Φk y ≠ 0 := left_ne_zero_of_mul hp
        have hη_ne : ηk τ ≠ 0 := right_ne_zero_of_mul hp
        refine ⟨?_, ?_⟩
        · by_contra hnot_mem
          rw [Set.mem_union, not_or, Metric.mem_closedBall, Metric.mem_closedBall,
            not_le, not_le] at hnot_mem
          have h1 : spaceCutoff n (ρk⁻¹ • (y - xk)) = 0 := by
            refine spaceCutoff_eq_zero ?_
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρk_pos)]
            have : 1 ≤ ρk⁻¹ * ρk := by rw [inv_mul_cancel₀ hρk_pos.ne']
            exact this.trans (mul_le_mul_of_nonneg_left
              (by simpa [dist_eq_norm] using hnot_mem.1.le) (inv_pos.mpr hρk_pos).le)
          have h2 : spaceCutoff n (ρk⁻¹ • (reflectAcross ν lam y - xk)) = 0 := by
            refine spaceCutoff_eq_zero ?_
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρk_pos)]
            have hdist : dist (reflectAcross ν lam y) xk = dist y (reflectAcross ν lam xk) := by
              rw [← (isometry_reflectAcross hν lam).dist_eq y (reflectAcross ν lam xk),
                reflectAcross_involutive hν lam xk]
            have : 1 ≤ ρk⁻¹ * ρk := by rw [inv_mul_cancel₀ hρk_pos.ne']
            exact this.trans (mul_le_mul_of_nonneg_left
              (by rw [← dist_eq_norm, hdist]; exact hnot_mem.2.le) (inv_pos.mpr hρk_pos).le)
          exact hΦ_ne (by simp [Φk, antisymmSpatialCutoff, h1, h2])
        · rw [Set.mem_Icc]
          by_contra hnot_t
          rw [not_and_or, not_le, not_le] at hnot_t
          have hρ2 : 0 < ρk ^ 2 := sq_pos_of_pos hρk_pos
          have h1 : 1 ≤ |(τ - tk) / ρk ^ 2| := by
            rw [le_abs]
            rcases hnot_t with h1 | h2
            · right; rw [← neg_div, le_div_iff₀ hρ2]; linarith
            · left; rw [le_div_iff₀ hρ2]; linarith
          exact hη_ne (timeCutoff_eq_zero h1)
      exact HasCompactSupport.of_support_subset_isCompact
        (((isCompact_closedBall xk ρk).union
          (isCompact_closedBall (reflectAcross ν lam xk) ρk)).prod isCompact_Icc) hsub
    obtain ⟨hint_ψ_y, hint_ψ_t⟩ :=
      integrableOn_fractionalHeatIntegrand_of_contDiff hs0 hs1 hψk_diff hψk_supp x_bar t_bar
    have hVk_op_eq : fractionalHeatOp n s Vk x_bar t_bar =
        fractionalHeatOp n s w x_bar t_bar + εk * fractionalHeatOp n s ψk x_bar t_bar := by
      have hcongr_ae : ∀ᵐ τ ∂(volume.restrict (Set.Iio t_bar)),
          (∫ y : EuclideanSpace ℝ (Fin n),
            (Vk x_bar t_bar - Vk y τ) * fractionalHeatKernel n s x_bar t_bar y τ) =
          (∫ y : EuclideanSpace ℝ (Fin n),
            (w x_bar t_bar - w y τ) * fractionalHeatKernel n s x_bar t_bar y τ) +
          εk * ∫ y : EuclideanSpace ℝ (Fin n),
            (ψk x_bar t_bar - ψk y τ) * fractionalHeatKernel n s x_bar t_bar y τ := by
        filter_upwards [hint_w_y, ae_restrict_mem measurableSet_Iio] with τ hw_int hτ
        have hsub_y : (fun y : EuclideanSpace ℝ (Fin n) ↦
            (Vk x_bar t_bar - Vk y τ) * fractionalHeatKernel n s x_bar t_bar y τ) =
            fun y ↦ (w x_bar t_bar - w y τ) * fractionalHeatKernel n s x_bar t_bar y τ +
              εk * ((ψk x_bar t_bar - ψk y τ) * fractionalHeatKernel n s x_bar t_bar y τ) := by
          ext y; dsimp only [Vk, ψk]; ring
        rw [hsub_y, integral_add hw_int ((hint_ψ_y τ hτ).const_mul εk), integral_const_mul]
      rw [fractionalHeatOp_def, setIntegral_congr_ae measurableSet_Iio
        ((ae_restrict_iff' measurableSet_Iio).mp hcongr_ae),
        integral_add hint_w_t (hint_ψ_t.const_mul εk), integral_const_mul,
        fractionalHeatOp_def, fractionalHeatOp_def]
      ring
    have hop_upper : fractionalHeatOp n s Vk x_bar t_bar ≤
        (C_cut * (2 : ℝ) ^ (2 * s)) * εk / rk ^ (2 * s) := by
      have hψ_bound : |fractionalHeatOp n s ψk x_bar t_bar| ≤ C_cut / ρk ^ (2 * s) := by
        have hψ_eq : ψk = fun y τ ↦
            spaceCutoff n (ρk⁻¹ • (y - xk)) * timeCutoff ((τ - tk) / ρk ^ 2) -
            spaceCutoff n (ρk⁻¹ • (reflectAcross ν lam y - xk)) *
              timeCutoff ((τ - tk) / ρk ^ 2) := by
          ext y τ; simp [ψk, Φk, antisymmSpatialCutoff, ηk, sub_mul]
        rw [hψ_eq]
        exact h_cut lam xk tk ρk hρk_pos x_bar t_bar
      have hψ_le : fractionalHeatOp n s ψk x_bar t_bar ≤ C_cut / ρk ^ (2 * s) :=
        (abs_le.mp hψ_bound).2
      have hρ_pow : ρk ^ (2 * s) = rk ^ (2 * s) / (2 : ℝ) ^ (2 * s) := by
        dsimp only [ρk]
        exact Real.div_rpow hrk_pos.le zero_le_two (2 * s)
      have hdiv_eq : C_cut / ρk ^ (2 * s) = (C_cut * (2 : ℝ) ^ (2 * s)) / rk ^ (2 * s) := by
        rw [hρ_pow, div_div_eq_mul_div]
      rw [hVk_op_eq]
      calc fractionalHeatOp n s w x_bar t_bar + εk * fractionalHeatOp n s ψk x_bar t_bar
          ≤ 0 + εk * (C_cut / ρk ^ (2 * s)) :=
            add_le_add hw_bar_sub (mul_le_mul_of_nonneg_left hψ_le hεk_nonneg)
        _ = εk * ((C_cut * (2 : ℝ) ^ (2 * s)) / rk ^ (2 * s)) := by rw [zero_add, hdiv_eq]
        _ = (C_cut * (2 : ℝ) ^ (2 * s)) * εk / rk ^ (2 * s) := by ring
    have hVk_anti : ∀ (y : EuclideanSpace ℝ (Fin n)) (τ : ℝ),
        Vk (reflectAcross ν lam y) τ = -Vk y τ := by
      intro y τ
      dsimp only [Vk]
      rw [hw_anti y τ, hΦk_anti y]
      ring
    have hop_lower : 2 * A * (c_slab / (3 / 2 : ℝ) ^ (2 * s)) / rk ^ (2 * s) ≤
        fractionalHeatOp n s Vk x_bar t_bar := by
      have hC_pos := fractionalHeatConst_pos n hs0 hs1
      have hH_meas : MeasurableSet (leftHalfSpace ν lam) := hH_open.measurableSet
      have hint_Vk_t : IntegrableOn (fun τ : ℝ ↦ ∫ y : EuclideanSpace ℝ (Fin n),
          (Vk x_bar t_bar - Vk y τ) * fractionalHeatKernel n s x_bar t_bar y τ)
          (Set.Iio t_bar) := by
        refine (hint_w_t.add (hint_ψ_t.const_mul εk)).congr ?_
        filter_upwards [hint_w_y, ae_restrict_mem measurableSet_Iio] with τ hw_int hτ
        have hsub_y : (fun y : EuclideanSpace ℝ (Fin n) ↦
            (Vk x_bar t_bar - Vk y τ) * fractionalHeatKernel n s x_bar t_bar y τ) =
            fun y ↦ (w x_bar t_bar - w y τ) * fractionalHeatKernel n s x_bar t_bar y τ +
              εk * ((ψk x_bar t_bar - ψk y τ) * fractionalHeatKernel n s x_bar t_bar y τ) := by
          ext y; dsimp only [Vk, ψk]; ring
        rw [Pi.add_apply, hsub_y, integral_add hw_int ((hint_ψ_y τ hτ).const_mul εk),
          integral_const_mul]
      have hint_rhs := integrableOn_fractionalHeatKernel_reflect_Iio n hs0 hν lam hx_bar_H t_bar
      rw [fractionalHeatOp_def]
      have hstep : (∫ τ in Set.Iio t_bar, ∫ y : EuclideanSpace ℝ (Fin n),
            (Vk x_bar t_bar - Vk y τ) * fractionalHeatKernel n s x_bar t_bar y τ) ≥
          (2 * A) * ∫ τ in Set.Iio t_bar, ∫ y in leftHalfSpace ν lam,
            fractionalHeatKernel n s x_bar t_bar (reflectAcross ν lam y) τ := by
        change (2 * A) * _ ≤ _
        rw [← integral_const_mul]
        refine setIntegral_mono_ae_restrict (hint_rhs.const_mul _) hint_Vk_t ?_
        filter_upwards [hint_w_y, ae_restrict_mem measurableSet_Iio] with τ hw_int hτ
        have hVk_y_int : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
            (Vk x_bar t_bar - Vk y τ) * fractionalHeatKernel n s x_bar t_bar y τ) := by
          have hsub_y : (fun y : EuclideanSpace ℝ (Fin n) ↦
              (Vk x_bar t_bar - Vk y τ) * fractionalHeatKernel n s x_bar t_bar y τ) =
              fun y ↦ (w x_bar t_bar - w y τ) * fractionalHeatKernel n s x_bar t_bar y τ +
                εk * ((ψk x_bar t_bar - ψk y τ) * fractionalHeatKernel n s x_bar t_bar y τ) := by
            ext y; dsimp only [Vk, ψk]; ring
          rw [hsub_y]
          exact hw_int.add ((hint_ψ_y τ hτ).const_mul εk)
        have h_split_y : (∫ y : EuclideanSpace ℝ (Fin n),
              (Vk x_bar t_bar - Vk y τ) * fractionalHeatKernel n s x_bar t_bar y τ) =
            ∫ y in leftHalfSpace ν lam,
              ((Vk x_bar t_bar - Vk y τ) * fractionalHeatKernel n s x_bar t_bar y τ +
               (Vk x_bar t_bar - Vk (reflectAcross ν lam y) τ) *
                 fractionalHeatKernel n s x_bar t_bar (reflectAcross ν lam y) τ) := by
          have huniv : (Set.univ : Set (EuclideanSpace ℝ (Fin n))) =
              leftHalfSpace ν lam ∪
                (hyperplane ν lam ∪ reflectAcross ν lam '' leftHalfSpace ν lam) := by
            ext y
            simp only [mem_univ, mem_union, leftHalfSpace_def, hyperplane_def, mem_image,
              mem_ofPred_eq, true_iff]
            rcases lt_trichotomy (inner ℝ y ν) lam with hlt | heq | hgt
            · exact Or.inl hlt
            · exact Or.inr (Or.inl heq)
            · refine Or.inr (Or.inr ⟨reflectAcross ν lam y, ?_, reflectAcross_involutive hν lam y⟩)
              rw [inner_reflectAcross hν]; linarith
          have hdisj1 : Disjoint (leftHalfSpace ν lam)
              (hyperplane ν lam ∪ reflectAcross ν lam '' leftHalfSpace ν lam) := by
            rw [Set.disjoint_left]
            rintro y hy1 (hy2 | ⟨z, hz, rfl⟩)
            · change inner ℝ y ν < lam at hy1
              change inner ℝ y ν = lam at hy2
              linarith
            · change inner ℝ (reflectAcross ν lam z) ν < lam at hy1
              change inner ℝ z ν < lam at hz
              rw [inner_reflectAcross hν] at hy1
              linarith
          have hdisj2 : Disjoint (hyperplane ν lam)
              (reflectAcross ν lam '' leftHalfSpace ν lam) := by
            rw [Set.disjoint_left]
            rintro _ hy1 ⟨z, hz, rfl⟩
            change inner ℝ (reflectAcross ν lam z) ν = lam at hy1
            change inner ℝ z ν < lam at hz
            rw [inner_reflectAcross hν] at hy1
            linarith
          have hT_meas : MeasurableSet (hyperplane ν lam) :=
            (isClosed_eq (continuous_id.inner continuous_const) continuous_const).measurableSet
          have hR_meas : MeasurableSet (reflectAcross ν lam '' leftHalfSpace ν lam) :=
            (measurableEmbedding_reflectAcross hν lam).measurableSet_image.mpr hH_meas
          rw [← setIntegral_univ, huniv,
            setIntegral_union hdisj1 (hT_meas.union hR_meas) hVk_y_int.integrableOn
              hVk_y_int.integrableOn,
            setIntegral_union hdisj2 hR_meas hVk_y_int.integrableOn hVk_y_int.integrableOn,
            setIntegral_measure_zero _ (volume_hyperplane_eq_zero hν lam), zero_add,
            (measurePreserving_reflectAcross hν lam).setIntegral_image_emb
              (measurableEmbedding_reflectAcross hν lam) _ _,
            ← integral_add
              (f := fun y ↦ (Vk x_bar t_bar - Vk y τ) * fractionalHeatKernel n s x_bar t_bar y τ)
              (g := fun y ↦ (Vk x_bar t_bar - Vk (reflectAcross ν lam y) τ) *
                fractionalHeatKernel n s x_bar t_bar (reflectAcross ν lam y) τ)
              hVk_y_int.integrableOn
              (((measurePreserving_reflectAcross hν lam).integrable_comp_emb
                (measurableEmbedding_reflectAcross hν lam)).mpr hVk_y_int).integrableOn]
        rw [h_split_y, ← integral_const_mul]
        have hint_rhs_y : IntegrableOn
            (fun y : EuclideanSpace ℝ (Fin n) ↦
              (Vk x_bar t_bar - Vk y τ) * fractionalHeatKernel n s x_bar t_bar y τ +
              (Vk x_bar t_bar - Vk (reflectAcross ν lam y) τ) *
                fractionalHeatKernel n s x_bar t_bar (reflectAcross ν lam y) τ)
            (leftHalfSpace ν lam) :=
          hVk_y_int.integrableOn.add
            (((measurePreserving_reflectAcross hν lam).integrable_comp_emb
              (measurableEmbedding_reflectAcross hν lam)).mpr hVk_y_int).integrableOn
        have hK_int := integrableOn_fractionalHeatKernel_reflect s hν lam hx_bar_H hτ
        refine setIntegral_mono_on (hK_int.const_mul _) hint_rhs_y hH_meas fun y hy ↦ ?_
        have hdiff_nonneg : 0 ≤ Vk x_bar t_bar - Vk y τ :=
          sub_nonneg.mpr (hVk_global_max y hy τ)
        have hK_le := (fractionalHeatKernel_reflectAcross_lt s hν hx_bar_H hy hτ).le
        have h1 : (Vk x_bar t_bar - Vk y τ) *
              fractionalHeatKernel n s x_bar t_bar (reflectAcross ν lam y) τ ≤
            (Vk x_bar t_bar - Vk y τ) * fractionalHeatKernel n s x_bar t_bar y τ :=
          mul_le_mul_of_nonneg_left hK_le hdiff_nonneg
        have hsum_Vk : 2 * A ≤ (Vk x_bar t_bar - Vk y τ) +
            (Vk x_bar t_bar - Vk (reflectAcross ν lam y) τ) := by
          have heq_sum : (Vk x_bar t_bar - Vk y τ) +
              (Vk x_bar t_bar - Vk (reflectAcross ν lam y) τ) = 2 * Vk x_bar t_bar := by
            rw [hVk_anti y τ]; ring
          rw [heq_sum]
          linarith
        have hK_pos := (fractionalHeatKernel_pos n s x_bar (reflectAcross ν lam y) hτ).le
        calc (2 * A) * fractionalHeatKernel n s x_bar t_bar (reflectAcross ν lam y) τ
            ≤ ((Vk x_bar t_bar - Vk y τ) +
                (Vk x_bar t_bar - Vk (reflectAcross ν lam y) τ)) *
                fractionalHeatKernel n s x_bar t_bar (reflectAcross ν lam y) τ :=
              mul_le_mul_of_nonneg_right hsum_Vk hK_pos
          _ = (Vk x_bar t_bar - Vk y τ) *
                fractionalHeatKernel n s x_bar t_bar (reflectAcross ν lam y) τ +
              (Vk x_bar t_bar - Vk (reflectAcross ν lam y) τ) *
                fractionalHeatKernel n s x_bar t_bar (reflectAcross ν lam y) τ := by ring
          _ ≤ (Vk x_bar t_bar - Vk y τ) * fractionalHeatKernel n s x_bar t_bar y τ +
              (Vk x_bar t_bar - Vk (reflectAcross ν lam y) τ) *
                fractionalHeatKernel n s x_bar t_bar (reflectAcross ν lam y) τ :=
              add_le_add_left h1 _
      have hx_bar_dist : lam - inner ℝ x_bar ν ≤ (3 / 2 : ℝ) * rk := by
        have hx_ball := hp_bar_mem.1
        rw [Metric.mem_closedBall, dist_eq_norm] at hx_ball
        have hcs : |inner ℝ (xk - x_bar) ν| ≤ ‖xk - x_bar‖ := by
          simpa [hν] using abs_real_inner_le_norm (xk - x_bar) ν
        rw [norm_sub_rev] at hcs
        have h1 : inner ℝ xk ν - inner ℝ x_bar ν ≤ ρk := by
          rw [← inner_sub_left]
          exact (le_abs_self _).trans (hcs.trans hx_ball)
        dsimp only [rk, ρk] at h1 ⊢
        linarith
      have h_slab_bound :=
        h_slab hν lam hx_bar_H (by positivity : 0 < (3 / 2 : ℝ) * rk) hx_bar_dist t_bar
      have hpow_32 : ((3 / 2 : ℝ) * rk) ^ (2 * s) = (3 / 2 : ℝ) ^ (2 * s) * rk ^ (2 * s) :=
        Real.mul_rpow (by positivity) hrk_pos.le
      calc 2 * A * (c_slab / (3 / 2 : ℝ) ^ (2 * s)) / rk ^ (2 * s)
          = (2 * A) * (c_slab / ((3 / 2 : ℝ) * rk) ^ (2 * s)) := by
              rw [hpow_32]; ring
        _ ≤ (2 * A) * (fractionalHeatConst n s *
              ∫ τ in Set.Iio t_bar, ∫ y in leftHalfSpace ν lam,
                fractionalHeatKernel n s x_bar t_bar (reflectAcross ν lam y) τ) :=
              mul_le_mul_of_nonneg_left h_slab_bound (by positivity)
        _ = fractionalHeatConst n s *
              ((2 * A) * ∫ τ in Set.Iio t_bar, ∫ y in leftHalfSpace ν lam,
                fractionalHeatKernel n s x_bar t_bar (reflectAcross ν lam y) τ) := by ring
        _ ≤ fractionalHeatConst n s *
              ∫ τ in Set.Iio t_bar, ∫ y : EuclideanSpace ℝ (Fin n),
                (Vk x_bar t_bar - Vk y τ) * fractionalHeatKernel n s x_bar t_bar y τ :=
              mul_le_mul_of_nonneg_left hstep hC_pos.le
    have h_rk_ineq : 2 * A * (c_slab / (3 / 2 : ℝ) ^ (2 * s)) / rk ^ (2 * s) ≤
        (C_cut * (2 : ℝ) ^ (2 * s)) * εk / rk ^ (2 * s) :=
      le_trans hop_lower hop_upper
    have hrk_pow_pos : 0 < rk ^ (2 * s) := Real.rpow_pos_of_pos hrk_pos _
    have h_cleared : 2 * A * (c_slab / (3 / 2 : ℝ) ^ (2 * s)) ≤
        (C_cut * (2 : ℝ) ^ (2 * s)) * εk := by
      have hmul := mul_le_mul_of_nonneg_right h_rk_ineq hrk_pow_pos.le
      rwa [div_mul_cancel₀ _ hrk_pow_pos.ne', div_mul_cancel₀ _ hrk_pow_pos.ne'] at hmul
    exact h_cleared.trans
      (mul_le_mul_of_nonneg_left hεk_lt.le (by positivity))
  have h_lim_le : 2 * A * (c_slab / (3 / 2 : ℝ) ^ (2 * s)) ≤ 0 := by
    refine le_of_tendsto_of_tendsto (b := (atTop : Filter ℕ))
      tendsto_const_nhds ?_ (Filter.Eventually.of_forall h_contra_k)
    have hden_tendsto : Tendsto (fun k : ℕ ↦ 2 * ((k : ℝ) + 1)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop zero_lt_two
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hzero : Tendsto (fun k : ℕ ↦
        (C_cut * (2 : ℝ) ^ (2 * s)) * (A / (2 * ((k : ℝ) + 1)))) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds.div_atTop hden_tendsto).const_mul (C_cut * (2 : ℝ) ^ (2 * s))
    exact hzero
  have h_pos_lhs : 0 < 2 * A * (c_slab / (3 / 2 : ℝ) ^ (2 * s)) := by positivity
  linarith

end Papers.arxiv_2306_11554

end

end
