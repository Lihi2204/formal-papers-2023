module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert A. Hearn, William Kretschmer, Tomas
   Rokicki, Benjamin Streeter, Eric Vergo, "Two-Disk Compound Symmetry Groups",
   arXiv:2302.12950, https://arxiv.org/abs/2302.12950. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Real.GoldenRatio
public import Papers.arxiv_2302_12950.BasicProperties
public import Papers.arxiv_2302_12950.CrystallographicFinite

/-!
# Infiniteness of Two-Disk Systems for Non-Crystallographic Orders

Formalizes the constructive proof of the sufficiency direction of Theorem 1: whenever $n_1, n_2
\ge 2$ satisfy
$\lcm(n_1, n_2) \notin \{2, 3, 4, 6\}$, there exists a radius $r > 0$ for which
$GG_{n_1, n_2}(r)$ is infinite:

* **Equal-order shrinking polygon/pentagram translations (`n₁ = n₂ = n`)**: for $n \ge 5$ with
  $n \ne 6$ and sufficiently large radius $r$, the commutator words $a^{-m} b^m b^{-k} a^k$
  generate all edge translations $2(\zeta_n^{-k} - \zeta_n^{-m})$ of a regular $n$-gon of
  circumradius $2$. Iteratively taking differences of adjacent edge translations (for $n \ge 7$,
  contraction factor $2\sin(\pi/n) < 1$) or sums of every second edge translation (for $n = 5$,
  pentagram contraction factor $\varphi - 1 < 1$) yields infinitely many distinct points in the
  orbit of $0$.
* **General-order reduction (`n₁ ≠ n₂`)**: when $n_1 \ne n_2$ and $L = \lcm(n_1, n_2) \notin
  \{2, 3, 4, 6\}$, forming $(a^{-1} b^\kappa)^\alpha$ and $(b^\kappa a^{-1})^\alpha$ for
  $\kappa \in \{1, 2\}$ produces local rotations by $-2\pi / q$ ($q \ge 5, q \ne 6$) about two
  distinct centers $c_1 \ne c_2$, reducing via an affine similarity to the equal-order $GG_q(r_0)$
  construction.

## Main declarations

* `Papers.arxiv_2302_12950.exists_radius_infinite_twoDiskGroup_equal`.
* `Papers.arxiv_2302_12950.exists_radius_infinite_twoDiskGroup_of_not_lcm_mem`.
* `Papers.arxiv_2302_12950.exists_radius_infinite_twoDiskGroup_iff`.

## Source correspondence

* Subsection "Infinite Groups":
  `exists_radius_infinite_twoDiskGroup_equal`,
  `exists_radius_infinite_twoDiskGroup_of_not_lcm_mem`,
  `exists_radius_infinite_twoDiskGroup_iff`.

## Formalization Notes

None.
-/

public section

open scoped Real

namespace Papers.arxiv_2302_12950

section CrystallographicInfinite

private noncomputable def primRootC (n : ℕ) : ℂ :=
  Complex.exp ((2 * Real.pi / n : ℝ) * Complex.I)

private lemma norm_primRootC_zpow (n : ℕ) (k : ℤ) : ‖primRootC n ^ k‖ = 1 := by
  rw [norm_zpow, primRootC, Complex.norm_exp_ofReal_mul_I, one_zpow]

private lemma primRootC_zpow_eq_exp (n : ℕ) (k : ℤ) :
    primRootC n ^ k = Complex.exp ((k * (2 * Real.pi / n) : ℝ) * Complex.I) := by
  rw [primRootC, ← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

private lemma primRootC_ne_one {n : ℕ} (hn : 2 ≤ n) : primRootC n ≠ 1 := by
  intro h
  have hre := congrArg Complex.re h
  rw [primRootC, Complex.exp_ofReal_mul_I] at hre
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.one_re] at hre
  have hpi : 0 < Real.pi := Real.pi_pos
  have hn2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hle : 2 * Real.pi / n ≤ Real.pi := by
    calc 2 * Real.pi / n ≤ 2 * Real.pi / 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hn2
      _ = Real.pi := by ring
  have hcos : Real.cos (2 * Real.pi / n) < 1 := by
    simpa using Real.strictAntiOn_cos ⟨le_rfl, hpi.le⟩ ⟨by positivity, hle⟩ (by positivity)
  linarith

private noncomputable def affineSim (c₁ c₂ : ℂ) (w : ℂ) : ℂ :=
  (c₁ + c₂) / 2 + ((c₂ - c₁) / 2) * w

private lemma affineSim_sub_left (c₁ c₂ w : ℂ) :
    affineSim c₁ c₂ w - c₁ = ((c₂ - c₁) / 2) * (w + 1) := by
  dsimp [affineSim]
  ring

private lemma affineSim_sub_right (c₁ c₂ w : ℂ) :
    affineSim c₁ c₂ w - c₂ = ((c₂ - c₁) / 2) * (w - 1) := by
  dsimp [affineSim]
  ring

private lemma affineSim_injective {c₁ c₂ : ℂ} (hc : c₁ ≠ c₂) :
    Function.Injective (affineSim c₁ c₂) := by
  intro w₁ w₂ h
  dsimp [affineSim] at h
  have hhalf : (c₂ - c₁) / 2 ≠ 0 := div_ne_zero (sub_ne_zero.mpr hc.symm) (by norm_num)
  exact mul_left_cancel₀ hhalf (add_left_cancel h)

private lemma local_commutator_trans {G : Subgroup ((Equiv.Perm ℂ)ᵐᵒᵖ)} {q : ℕ}
    {c₁ c₂ : ℂ} {A B_gen : (Equiv.Perm ℂ)ᵐᵒᵖ} (hA : A ∈ G) (hB_gen : B_gen ∈ G)
    {R B r_w : ℝ} (hB : 0 ≤ B) (hrw : 2 * B + 8 ≤ r_w)
    (hR : ‖(c₂ - c₁) / 2‖ * r_w ≤ R)
    (hA_act : ∀ (m : ℤ) (z : ℂ), ‖z - c₁‖ ≤ R →
      leftOpApply (A ^ m) z = c₁ + primRootC q ^ (-m) * (z - c₁))
    (hB_act : ∀ (m : ℤ) (z : ℂ), ‖z - c₂‖ ≤ R →
      leftOpApply (B_gen ^ m) z = c₂ + primRootC q ^ (-m) * (z - c₂))
    {w : ℂ} (hw : ‖w‖ ≤ B) (m k : ℤ) :
    ∃ g ∈ G, leftOpApply g (affineSim c₁ c₂ w) =
      affineSim c₁ c₂ (w + 2 * (primRootC q ^ (-k) - primRootC q ^ (-m))) := by
  refine ⟨A ^ (-m) * B_gen ^ m * B_gen ^ (-k) * A ^ k,
    Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _
      (Subgroup.zpow_mem _ hA _) (Subgroup.zpow_mem _ hB_gen _))
      (Subgroup.zpow_mem _ hB_gen _)) (Subgroup.zpow_mem _ hA _), ?_⟩
  set d : ℂ := (c₂ - c₁) / 2
  have hd_nonneg : 0 ≤ ‖d‖ := norm_nonneg d
  have hstep_A : ∀ (s : ℤ) (u : ℂ), ‖u + 1‖ ≤ r_w →
      leftOpApply (A ^ s) (affineSim c₁ c₂ u) =
        affineSim c₁ c₂ (-1 + primRootC q ^ (-s) * (u + 1)) := by
    intro s u hu
    have hzu : ‖affineSim c₁ c₂ u - c₁‖ ≤ R := by
      rw [affineSim_sub_left, norm_mul]
      exact (mul_le_mul_of_nonneg_left hu hd_nonneg).trans hR
    rw [hA_act s _ hzu, affineSim_sub_left]
    dsimp [affineSim]
    ring
  have hstep_B : ∀ (s : ℤ) (u : ℂ), ‖u - 1‖ ≤ r_w →
      leftOpApply (B_gen ^ s) (affineSim c₁ c₂ u) =
        affineSim c₁ c₂ (1 + primRootC q ^ (-s) * (u - 1)) := by
    intro s u hu
    have hzu : ‖affineSim c₁ c₂ u - c₂‖ ≤ R := by
      rw [affineSim_sub_right, norm_mul]
      exact (mul_le_mul_of_nonneg_left hu hd_nonneg).trans hR
    rw [hB_act s _ hzu, affineSim_sub_right]
    dsimp [affineSim]
    ring
  have hw1_bound : ‖w + 1‖ ≤ B + 1 := (norm_add_le w 1).trans (by norm_num; linarith)
  have hm_a : ‖w + 1‖ ≤ r_w := by linarith
  set w₁ : ℂ := -1 + primRootC q ^ m * (w + 1)
  have h1 : leftOpApply (A ^ (-m)) (affineSim c₁ c₂ w) = affineSim c₁ c₂ w₁ := by
    simpa [w₁] using hstep_A (-m) w hm_a
  have hm_b : ‖w₁ - 1‖ ≤ r_w := by
    have hsub : w₁ - 1 = primRootC q ^ m * (w + 1) - 2 := by dsimp [w₁]; ring
    rw [hsub]
    calc ‖primRootC q ^ m * (w + 1) - 2‖ ≤ ‖primRootC q ^ m * (w + 1)‖ + ‖(2 : ℂ)‖ :=
        norm_sub_le _ _
      _ = ‖primRootC q ^ m‖ * ‖w + 1‖ + 2 := by rw [norm_mul]; norm_num
      _ ≤ 1 * (B + 1) + 2 := by rw [norm_primRootC_zpow]; linarith
      _ ≤ r_w := by linarith
  set w₂ : ℂ := w + 2 * (1 - primRootC q ^ (-m))
  have h2 : leftOpApply (B_gen ^ m) (affineSim c₁ c₂ w₁) = affineSim c₁ c₂ w₂ := by
    rw [hstep_B m w₁ hm_b]
    congr 1
    have hmul : primRootC q ^ (-m) * primRootC q ^ m = 1 := by
      rw [← zpow_add₀ (by rw [primRootC]; exact Complex.exp_ne_zero _), neg_add_cancel, zpow_zero]
    dsimp [w₁, w₂]
    calc 1 + primRootC q ^ (-m) * (-1 + primRootC q ^ m * (w + 1) - 1)
        = (primRootC q ^ (-m) * primRootC q ^ m) * (w + 1) + 1 - 2 * primRootC q ^ (-m) := by ring
      _ = w + 2 * (1 - primRootC q ^ (-m)) := by rw [hmul]; ring
  have hm_b2 : ‖w₂ - 1‖ ≤ r_w := by
    have hsub : w₂ - 1 = (w + 1) - 2 * primRootC q ^ (-m) := by dsimp [w₂]; ring
    rw [hsub]
    calc ‖(w + 1) - 2 * primRootC q ^ (-m)‖ ≤ ‖w + 1‖ + ‖2 * primRootC q ^ (-m)‖ :=
        norm_sub_le _ _
      _ = ‖w + 1‖ + 2 * ‖primRootC q ^ (-m)‖ := by rw [norm_mul]; norm_num
      _ ≤ (B + 1) + 2 * 1 := by rw [norm_primRootC_zpow]; linarith
      _ ≤ r_w := by linarith
  set w₃ : ℂ := 1 + primRootC q ^ k * (w₂ - 1)
  have h3 : leftOpApply (B_gen ^ (-k)) (affineSim c₁ c₂ w₂) = affineSim c₁ c₂ w₃ := by
    simpa [w₃] using hstep_B (-k) w₂ hm_b2
  have hm_a2 : ‖w₃ + 1‖ ≤ r_w := by
    have hadd : w₃ + 1 =
        2 + primRootC q ^ k * (w + 1) - 2 * (primRootC q ^ k * primRootC q ^ (-m)) := by
      dsimp [w₃, w₂]; ring
    rw [hadd, ← zpow_add₀ (by rw [primRootC]; exact Complex.exp_ne_zero _)]
    calc ‖2 + primRootC q ^ k * (w + 1) - 2 * primRootC q ^ (k + -m)‖
        ≤ ‖2 + primRootC q ^ k * (w + 1)‖ + ‖2 * primRootC q ^ (k + -m)‖ := norm_sub_le _ _
      _ ≤ ‖(2 : ℂ)‖ + ‖primRootC q ^ k‖ * ‖w + 1‖ + 2 * ‖primRootC q ^ (k + -m)‖ := by
        have htr := norm_add_le (2 : ℂ) (primRootC q ^ k * (w + 1))
        rw [norm_mul, Complex.norm_ofNat] at htr ⊢
        linarith
      _ ≤ 2 + 1 * (B + 1) + 2 * 1 := by
        rw [norm_primRootC_zpow, norm_primRootC_zpow, Complex.norm_ofNat]
        linarith
      _ ≤ r_w := by linarith
  simp only [leftOpApply_mul]
  rw [h1, h2, h3, hstep_A k w₃ hm_a2]
  congr 1
  have hmul_k : primRootC q ^ (-k) * primRootC q ^ k = 1 := by
    rw [← zpow_add₀ (by rw [primRootC]; exact Complex.exp_ne_zero _), neg_add_cancel, zpow_zero]
  dsimp [w₃, w₂]
  calc -1 + primRootC q ^ (-k) * (1 + primRootC q ^ k * (w + 2 * (1 - primRootC q ^ (-m)) - 1) + 1)
      = (primRootC q ^ (-k) * primRootC q ^ k) * (w + 2 * (1 - primRootC q ^ (-m)) - 1) +
          2 * primRootC q ^ (-k) - 1 := by ring
    _ = w + 2 * (primRootC q ^ (-k) - primRootC q ^ (-m)) := by rw [hmul_k]; ring

private lemma heptagon_factor_norm_lt_one {n : ℕ} (hn : 7 ≤ n) :
    ‖1 - primRootC n ^ (-1 : ℤ)‖ < 1 := by
  have hcos_gt : (1 / 2 : ℝ) < Real.cos (2 * Real.pi / n) := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have hn7 : (7 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    have hlt_pi3 : 2 * Real.pi / n < Real.pi / 3 := by
      have hle : 2 * Real.pi / n ≤ 2 * Real.pi / 7 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hn7
      linarith
    have hcos_pi3 : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
    rw [← hcos_pi3]
    exact Real.strictAntiOn_cos ⟨by positivity, by linarith⟩ ⟨by positivity, by linarith⟩ hlt_pi3
  rw [primRootC_zpow_eq_exp, show ((-1 : ℤ) * (2 * Real.pi / n) : ℝ) = -(2 * Real.pi / n) by
    push_cast; ring, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
  have hsub :
      (1 : ℂ) - (↑(Real.cos (2 * Real.pi / n)) + ↑(-Real.sin (2 * Real.pi / n)) * Complex.I) =
        ↑(1 - Real.cos (2 * Real.pi / n)) + ↑(Real.sin (2 * Real.pi / n)) * Complex.I := by
    push_cast; ring
  rw [hsub, Complex.norm_def, Complex.normSq_add_mul_I, Real.sqrt_lt' zero_lt_one]
  have hcs := Real.sin_sq_add_cos_sq (2 * Real.pi / n)
  nlinarith

private lemma pentagram_factor_norm_lt_one :
    ‖1 + primRootC 5 ^ (-2 : ℤ)‖ < 1 := by
  rw [primRootC_zpow_eq_exp,
    show ((-2 : ℤ) * (2 * Real.pi / (5 : ℕ)) : ℝ) = -(4 * Real.pi / 5) by push_cast; ring,
    Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
  have hcos : Real.cos (4 * Real.pi / 5) = -Real.goldenRatio / 2 := by
    rw [show 4 * Real.pi / 5 = Real.pi - Real.pi / 5 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_five, Real.goldenRatio]
    ring
  have hadd :
      (1 : ℂ) + (↑(Real.cos (4 * Real.pi / 5)) + ↑(-Real.sin (4 * Real.pi / 5)) * Complex.I) =
        ↑(1 + Real.cos (4 * Real.pi / 5)) + ↑(-Real.sin (4 * Real.pi / 5)) * Complex.I := by
    push_cast; ring
  rw [hadd, Complex.norm_def, Complex.normSq_add_mul_I, Real.sqrt_lt' zero_lt_one]
  have hcs := Real.sin_sq_add_cos_sq (4 * Real.pi / 5)
  have hphi := Real.goldenRatio_sq
  have hphi1 := Real.one_lt_goldenRatio
  have hphi2 := Real.goldenRatio_lt_two
  rw [hcos] at hcs ⊢
  nlinarith

private lemma local_contraction_infinite {G : Subgroup ((Equiv.Perm ℂ)ᵐᵒᵖ)} {q : ℕ}
    (hq5 : 5 ≤ q) (hq6 : q ≠ 6) {c₁ c₂ : ℂ} (hc : c₁ ≠ c₂)
    {A B_gen : (Equiv.Perm ℂ)ᵐᵒᵖ} (hA : A ∈ G) (hB_gen : B_gen ∈ G)
    (δ₀ q_fac : ℂ) (hδ₀ : δ₀ = 2 * (1 - primRootC q ^ (-1 : ℤ)))
    (hq_fac_eq : q_fac = if q = 5 then 1 + primRootC 5 ^ (-2 : ℤ) else 1 - primRootC q ^ (-1 : ℤ))
    {R : ℝ} (hR : ‖(c₂ - c₁) / 2‖ * (2 * (8 / (1 - ‖q_fac‖) + 1) + 8) ≤ R)
    (hA_act : ∀ (m : ℤ) (z : ℂ), ‖z - c₁‖ ≤ R →
      leftOpApply (A ^ m) z = c₁ + primRootC q ^ (-m) * (z - c₁))
    (hB_act : ∀ (m : ℤ) (z : ℂ), ‖z - c₂‖ ≤ R →
      leftOpApply (B_gen ^ m) z = c₂ + primRootC q ^ (-m) * (z - c₂)) :
    Infinite G := by
  have hq2 : 2 ≤ q := by omega
  have hδ₀_ne : δ₀ ≠ 0 := by
    rw [hδ₀]
    intro h0
    have h1 : primRootC q ^ (-1 : ℤ) = 1 :=
      (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (by norm_num))).symm
    rw [zpow_neg_one, inv_eq_one] at h1
    exact primRootC_ne_one hq2 h1
  have hq_lt : ‖q_fac‖ < 1 := by
    rw [hq_fac_eq]
    split_ifs with hq5_eq
    · subst hq5_eq
      exact pentagram_factor_norm_lt_one
    · exact heptagon_factor_norm_lt_one (by omega)
  have hq_ne : q_fac ≠ 0 := by
    rw [hq_fac_eq]
    split_ifs with hq5_eq
    · subst hq5_eq
      intro h0
      have h1 : primRootC 5 ^ (-2 : ℤ) = -1 := eq_neg_of_add_eq_zero_right h0
      have h5 : (primRootC 5 ^ (-2 : ℤ)) ^ (5 : ℕ) = 1 := by
        rw [← zpow_natCast, ← zpow_mul, show (-2 : ℤ) * (5 : ℕ) = (5 : ℕ) * (-2 : ℤ) by ring,
          zpow_mul, zpow_natCast, primRootC, ← Complex.exp_nat_mul,
          show (5 : ℕ) * ((2 * Real.pi / (5 : ℕ) : ℝ) * Complex.I) = 2 * ↑Real.pi * Complex.I by
            push_cast; ring, Complex.exp_two_pi_mul_I, one_zpow]
      rw [h1] at h5
      norm_num at h5
    · intro h0
      have h1 : primRootC q ^ (-1 : ℤ) = 1 := (sub_eq_zero.mp h0).symm
      rw [zpow_neg_one, inv_eq_one] at h1
      exact primRootC_ne_one hq2 h1
  have hδ₀_le4 : ‖δ₀‖ ≤ 4 := by
    rw [hδ₀, norm_mul]
    have h1 : ‖1 - primRootC q ^ (-1 : ℤ)‖ ≤ ‖(1 : ℂ)‖ + ‖primRootC q ^ (-1 : ℤ)‖ := norm_sub_le _ _
    rw [norm_primRootC_zpow] at h1
    norm_num at h1 ⊢
    linarith
  have h1q_pos : 0 < 1 - ‖q_fac‖ := sub_pos.mpr hq_lt
  let S : ℝ := 8 / (1 - ‖q_fac‖) + 1
  let r_w : ℝ := 2 * S + 8
  have hrw_R : ‖(c₂ - c₁) / 2‖ * r_w ≤ R := hR
  let budget : ℕ → ℕ → ℝ := fun m j ↦ ∑ i ∈ Finset.Ico j m, 2 * ‖q_fac ^ i * δ₀‖
  have hbudget_nonneg : ∀ m j, 0 ≤ budget m j := fun m j ↦
    Finset.sum_nonneg fun i _ ↦ by positivity
  have hbudget_le_S : ∀ m j, j ≤ m → budget m j ≤ S := by
    intro m j hjm
    have hsub : budget m j ≤ budget m 0 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left (Nat.zero_le j))
        fun i _ _ ↦ by positivity
    have h0 : budget m 0 ≤ 8 / (1 - ‖q_fac‖) := by
      have hsum : budget m 0 = (2 * ‖δ₀‖) * ∑ i ∈ Finset.range m, ‖q_fac‖ ^ i := by
        dsimp [budget]
        rw [Nat.Ico_zero_eq_range, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [norm_mul, norm_pow]
        ring
      have hgeom : (∑ i ∈ Finset.range m, ‖q_fac‖ ^ i) * (1 - ‖q_fac‖) = 1 - ‖q_fac‖ ^ m :=
        geom_sum_mul_neg ‖q_fac‖ m
      have hgeom_le : ∑ i ∈ Finset.range m, ‖q_fac‖ ^ i ≤ 1 / (1 - ‖q_fac‖) := by
        rw [le_div_iff₀ h1q_pos]
        have hp : 0 ≤ ‖q_fac‖ ^ m := pow_nonneg (norm_nonneg _) m
        linarith
      rw [hsum]
      calc (2 * ‖δ₀‖) * ∑ i ∈ Finset.range m, ‖q_fac‖ ^ i
          ≤ 8 * (1 / (1 - ‖q_fac‖)) :=
            mul_le_mul (by linarith) hgeom_le
              (Finset.sum_nonneg fun i _ ↦ by positivity) (by norm_num)
        _ = 8 / (1 - ‖q_fac‖) := by ring
    dsimp [S]
    linarith
  have hbase : ∀ (m : ℕ) (w : ℂ) (_ : ‖w‖ ≤ budget m 0) (k : ℤ),
      ∃ g ∈ G, leftOpApply g (affineSim c₁ c₂ w) =
        affineSim c₁ c₂ (w + primRootC q ^ (-k) * δ₀) := by
    intro m w hw k
    obtain ⟨g, hgG, hg_act⟩ := local_commutator_trans hA hB_gen (hbudget_nonneg m 0)
      (by dsimp [r_w]; linarith [hbudget_le_S m 0 (Nat.zero_le m)]) hrw_R hA_act hB_act hw (k + 1) k
    refine ⟨g, hgG, ?_⟩
    rw [hg_act]
    congr 2
    rw [hδ₀, show -(k + 1) = -k + (-1 : ℤ) by ring,
      zpow_add₀ (by rw [primRootC]; exact Complex.exp_ne_zero _)]
    ring
  have hstep : ∀ (δ : ℂ) (B : ℝ) (_ : 0 ≤ B)
      (_ : ∀ (w : ℂ) (_ : ‖w‖ ≤ B + 2 * ‖δ‖) (k : ℤ),
        ∃ g ∈ G, leftOpApply g (affineSim c₁ c₂ w) =
          affineSim c₁ c₂ (w + primRootC q ^ (-k) * δ))
      (w : ℂ) (_ : ‖w‖ ≤ B) (k : ℤ),
      ∃ g ∈ G, leftOpApply g (affineSim c₁ c₂ w) =
        affineSim c₁ c₂ (w + primRootC q ^ (-k) * (q_fac * δ)) := by
    intro δ B hB ih w hw k
    have hδ_nonneg : 0 ≤ ‖δ‖ := norm_nonneg δ
    obtain ⟨g₁, hg₁G, hg₁⟩ := ih w (by linarith) k
    set w₁ : ℂ := w + primRootC q ^ (-k) * δ
    have hw₁_bound : ‖w₁‖ ≤ B + ‖δ‖ := by
      calc ‖w₁‖ ≤ ‖w‖ + ‖primRootC q ^ (-k) * δ‖ := norm_add_le _ _
        _ = ‖w‖ + ‖primRootC q ^ (-k)‖ * ‖δ‖ := by rw [norm_mul]
        _ ≤ B + 1 * ‖δ‖ := by rw [norm_primRootC_zpow]; linarith
        _ = B + ‖δ‖ := by ring
    rw [hq_fac_eq]
    split_ifs with hq5_eq
    · subst hq5_eq
      obtain ⟨g₂, hg₂G, hg₂⟩ := ih w₁ (by linarith) (k + 2)
      refine ⟨g₁ * g₂, Subgroup.mul_mem _ hg₁G hg₂G, ?_⟩
      simp only [leftOpApply_mul]
      rw [hg₁, hg₂]
      congr 1
      dsimp [w₁]
      rw [show -(k + 2) = -k + (-2 : ℤ) by ring,
        zpow_add₀ (by rw [primRootC]; exact Complex.exp_ne_zero _)]
      ring
    · set w₂ : ℂ := w₁ - primRootC q ^ (-(k + 1)) * δ
      have hw₂_bound : ‖w₂‖ ≤ B + 2 * ‖δ‖ := by
        calc ‖w₂‖ ≤ ‖w₁‖ + ‖primRootC q ^ (-(k + 1)) * δ‖ := norm_sub_le _ _
          _ = ‖w₁‖ + ‖primRootC q ^ (-(k + 1))‖ * ‖δ‖ := by rw [norm_mul]
          _ ≤ (B + ‖δ‖) + 1 * ‖δ‖ := by rw [norm_primRootC_zpow]; linarith
          _ = B + 2 * ‖δ‖ := by ring
      obtain ⟨g₂, hg₂G, hg₂⟩ := ih w₂ hw₂_bound (k + 1)
      have hg₂_inv : leftOpApply g₂⁻¹ (affineSim c₁ c₂ w₁) = affineSim c₁ c₂ w₂ := by
        have hinv : leftOpApply g₂ (affineSim c₁ c₂ w₂) = affineSim c₁ c₂ w₁ := by
          rw [hg₂]
          congr 1
          dsimp [w₂]
          ring
        rw [← hinv, ← leftOpApply_mul, mul_inv_cancel, leftOpApply_one]
      refine ⟨g₁ * g₂⁻¹, Subgroup.mul_mem _ hg₁G (Subgroup.inv_mem _ hg₂G), ?_⟩
      simp only [leftOpApply_mul]
      rw [hg₁, hg₂_inv]
      congr 1
      dsimp [w₂, w₁]
      rw [show -(k + 1) = -k + (-1 : ℤ) by ring,
        zpow_add₀ (by rw [primRootC]; exact Complex.exp_ne_zero _)]
      ring
  have hpow_act : ∀ (m j : ℕ), j ≤ m →
      ∀ (w : ℂ) (_ : ‖w‖ ≤ budget m j) (k : ℤ),
        ∃ g ∈ G, leftOpApply g (affineSim c₁ c₂ w) =
          affineSim c₁ c₂ (w + primRootC q ^ (-k) * (q_fac ^ j * δ₀)) := by
    intro m j
    induction j with
    | zero =>
      intro _ w hw k
      simpa using hbase m w hw k
    | succ j ih =>
      intro hjm w hw k
      have hbudget_step : budget m j = budget m (j + 1) + 2 * ‖q_fac ^ j * δ₀‖ := by
        dsimp [budget]
        rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : j < m)]
        ring
      have hq_eq : q_fac ^ (j + 1) * δ₀ = q_fac * (q_fac ^ j * δ₀) := by ring
      rw [hq_eq]
      refine hstep (q_fac ^ j * δ₀) (budget m (j + 1)) (hbudget_nonneg m (j + 1))
        (fun u hu k' ↦ ih (by omega) u (by linarith) k') w hw k
  have horb_mem :
      ∀ m : ℕ, affineSim c₁ c₂ (q_fac ^ m * δ₀) ∈ leftOpOrbit G (affineSim c₁ c₂ 0) := by
    intro m
    have h0 : ‖(0 : ℂ)‖ ≤ budget m m := by
      dsimp [budget]
      simp
    obtain ⟨g, hgG, hg⟩ := hpow_act m m le_rfl 0 h0 0
    rw [mem_leftOpOrbit_iff]
    refine ⟨g, hgG, ?_⟩
    simpa using hg
  have hinj : Function.Injective (fun m : ℕ ↦ affineSim c₁ c₂ (q_fac ^ m * δ₀)) := by
    intro m₁ m₂ heq
    have hmul := mul_right_cancel₀ hδ₀_ne (affineSim_injective hc heq)
    have hnorm : ‖q_fac‖ ^ m₁ = ‖q_fac‖ ^ m₂ := by
      simpa [norm_pow] using congrArg norm hmul
    rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
    · exact absurd hnorm (ne_of_gt (pow_lt_pow_right_of_lt_one₀ (norm_pos_iff.mpr hq_ne) hq_lt hlt))
    · rfl
    · exact absurd hnorm (ne_of_lt (pow_lt_pow_right_of_lt_one₀ (norm_pos_iff.mpr hq_ne) hq_lt hgt))
  have horb_inf : (leftOpOrbit G (affineSim c₁ c₂ 0)).Infinite :=
    (Set.infinite_range_of_injective hinj).mono (Set.range_subset_iff.mpr horb_mem)
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  refine horb_inf ((Set.finite_range fun g : G ↦ leftOpApply g.1 (affineSim c₁ c₂ 0)).subset ?_)
  rintro z hz
  rcases mem_leftOpOrbit_iff.mp hz with ⟨g, hgG, rfl⟩
  exact ⟨⟨g, hgG⟩, rfl⟩

/-- Constructive proof of Theorem 1 in the equal-order
case $n_1 = n_2 = n$: for any $n \ge 5$ with $n \ne 6$, there exists $r \ge 8$ such that
$GG_{n,n}(r)$ is infinite. -/
theorem exists_radius_infinite_twoDiskGroup_equal {n : ℕ} (hn2 : 2 ≤ n)
    (hn_not : n ∉ ({2, 3, 4, 6} : Set ℕ)) :
    ∃ r : ℝ, 8 ≤ r ∧ Infinite (twoDiskGroup n n r r) := by
  have hn5 : 5 ≤ n := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn_not
    omega
  have hn6 : n ≠ 6 := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn_not
    omega
  let δ₀ : ℂ := 2 * (1 - primRootC n ^ (-1 : ℤ))
  let q_fac : ℂ := if n = 5 then 1 + primRootC 5 ^ (-2 : ℤ) else 1 - primRootC n ^ (-1 : ℤ)
  have hq_lt : ‖q_fac‖ < 1 := by
    dsimp [q_fac]
    split_ifs with h5
    · subst h5; exact pentagram_factor_norm_lt_one
    · exact heptagon_factor_norm_lt_one (by omega)
  have h1q_pos : 0 < 1 - ‖q_fac‖ := sub_pos.mpr hq_lt
  let r₀ : ℝ := 2 * (8 / (1 - ‖q_fac‖) + 1) + 8
  have hr₀ : 8 ≤ r₀ := by
    dsimp [r₀]
    have hpos : 0 ≤ 8 / (1 - ‖q_fac‖) := by positivity
    linarith
  refine ⟨r₀, hr₀, ?_⟩
  rw [infinite_twoDiskGroup_iff_complex]
  have hhalf : ‖((1 : ℂ) - (-1 : ℂ)) / 2‖ = 1 := by
    norm_num
  refine local_contraction_infinite hn5 hn6 (by norm_num : (-1 : ℂ) ≠ 1)
    (complexLeftGen_mem n n r₀ r₀) (complexRightGen_mem n n r₀ r₀) δ₀ q_fac rfl rfl
    (by rw [hhalf, one_mul]) ?_ ?_
  · intro m z hz
    have hm : z ∈ Metric.closedBall (-1 : ℂ) r₀ := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    rw [leftOpApply_complexLeftGen_zpow_of_mem m hm, primRootC_zpow_eq_exp]
    congr 2
    push_cast
    ring
  · intro m z hz
    have hm : z ∈ Metric.closedBall (1 : ℂ) r₀ := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    rw [leftOpApply_complexRightGen_zpow_of_mem m hm, primRootC_zpow_eq_exp]
    congr 2
    push_cast
    ring

private lemma mul_twelve_eq_int_of_den_mem {x : ℚ}
    (hd : x.den ∈ ({1, 2, 3, 4, 6} : Set ℕ)) :
    ∃ k : ℤ, (12 : ℚ) * x = k := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd
  rcases hd with h | h | h | h | h
  · refine ⟨12 * x.num, ?_⟩
    conv_lhs => rw [← Rat.num_div_den x, h]
    push_cast; ring
  · refine ⟨6 * x.num, ?_⟩
    conv_lhs => rw [← Rat.num_div_den x, h]
    push_cast; ring
  · refine ⟨4 * x.num, ?_⟩
    conv_lhs => rw [← Rat.num_div_den x, h]
    push_cast; ring
  · refine ⟨3 * x.num, ?_⟩
    conv_lhs => rw [← Rat.num_div_den x, h]
    push_cast; ring
  · refine ⟨2 * x.num, ?_⟩
    conv_lhs => rw [← Rat.num_div_den x, h]
    push_cast; ring

private lemma non_crystallographic_diff_params {n₁ n₂ : ℕ} (hn₁ : 2 ≤ n₁) (hn₂ : 2 ≤ n₂)
    (hne : n₁ ≠ n₂) (hlcm : Nat.lcm n₁ n₂ ∉ ({2, 3, 4, 6} : Set ℕ)) :
    ∃ (κ : ℕ) (u : ℤ) (q : ℕ) (α t : ℤ),
      (κ = 1 ∨ κ = 2 ∨ κ = 3) ∧ (κ = 2 → 3 ≤ n₂) ∧ (κ = 3 → 4 ≤ n₂) ∧ 5 ≤ q ∧ q ≠ 6 ∧
      (1 : ℚ) / (n₁ : ℚ) - (κ : ℚ) / (n₂ : ℚ) = (u : ℚ) / (q : ℚ) ∧
      α * u + 1 = t * (q : ℤ) := by
  let x₁ : ℚ := (1 : ℚ) / (n₁ : ℚ) - (1 : ℚ) / (n₂ : ℚ)
  let x₂ : ℚ := (1 : ℚ) / (n₁ : ℚ) - (2 : ℚ) / (n₂ : ℚ)
  let x₃ : ℚ := (1 : ℚ) / (n₁ : ℚ) - (3 : ℚ) / (n₂ : ℚ)
  have hnot_all : ¬ (x₁.den ∈ ({1, 2, 3, 4, 6} : Set ℕ) ∧
      x₂.den ∈ ({1, 2, 3, 4, 6} : Set ℕ) ∧ x₃.den ∈ ({1, 2, 3, 4, 6} : Set ℕ)) := by
    rintro ⟨hd₁, hd₂, hd₃⟩
    obtain ⟨k₁, hk₁⟩ := mul_twelve_eq_int_of_den_mem hd₁
    obtain ⟨k₂, hk₂⟩ := mul_twelve_eq_int_of_den_mem hd₂
    have hn₂_pos : (0 : ℚ) < n₂ := Nat.cast_pos.mpr (by omega)
    have hn₁_pos : (0 : ℚ) < n₁ := Nat.cast_pos.mpr (by omega)
    have h12_n₂ : (12 : ℚ) = (k₁ - k₂ : ℤ) * (n₂ : ℚ) := by
      have hdiff : (12 : ℚ) * (x₁ - x₂) = (k₁ - k₂ : ℤ) := by
        push_cast; linarith
      have hx : (12 : ℚ) * (x₁ - x₂) = (12 : ℚ) / n₂ := by
        dsimp [x₁, x₂]; ring
      rw [hx, div_eq_iff hn₂_pos.ne'] at hdiff
      exact hdiff
    have h12_n₁ : (12 : ℚ) = (2 * k₁ - k₂ : ℤ) * (n₁ : ℚ) := by
      have hcomb : (12 : ℚ) * (2 * x₁ - x₂) = (2 * k₁ - k₂ : ℤ) := by
        push_cast; linarith
      have hx : (12 : ℚ) * (2 * x₁ - x₂) = (12 : ℚ) / n₁ := by
        dsimp [x₁, x₂]; ring
      rw [hx, div_eq_iff hn₁_pos.ne'] at hcomb
      exact hcomb
    have hn₂_le12 : n₂ ≤ 12 := by
      have h12z : (12 : ℤ) = (k₁ - k₂) * (n₂ : ℤ) := by exact_mod_cast h12_n₂
      have hpos : 0 < k₁ - k₂ := by nlinarith [show (0 : ℤ) < n₂ by exact_mod_cast hn₂_pos]
      nlinarith
    have hn₁_le12 : n₁ ≤ 12 := by
      have h12z : (12 : ℤ) = (2 * k₁ - k₂) * (n₁ : ℤ) := by exact_mod_cast h12_n₁
      have hpos : 0 < 2 * k₁ - k₂ := by nlinarith [show (0 : ℤ) < n₁ by exact_mod_cast hn₁_pos]
      nlinarith
    dsimp [x₁, x₂, x₃] at hd₁ hd₂ hd₃
    interval_cases n₁ <;> interval_cases n₂ <;>
      solve
      | exact hne rfl
      | exact absurd (by decide : Nat.lcm _ _ ∈ ({2, 3, 4, 6} : Set ℕ)) hlcm
      | norm_num at hd₁
      | norm_num at hd₂
      | norm_num at hd₃
  have hn₂_ge3_of_hd₁ : x₁.den ∈ ({1, 2, 3, 4, 6} : Set ℕ) → 3 ≤ n₂ := by
    intro hd₁
    by_contra hn₂_lt3
    have hn₂_eq2 : n₂ = 2 := by omega
    subst hn₂_eq2
    obtain ⟨k₁, hk₁⟩ := mul_twelve_eq_int_of_den_mem hd₁
    have hn₁_pos : (0 : ℚ) < n₁ := Nat.cast_pos.mpr (by omega)
    have h12_n₁ : (12 : ℚ) = (k₁ + 6 : ℤ) * (n₁ : ℚ) := by
      have hx : (12 : ℚ) * x₁ = (12 : ℚ) / n₁ - 6 := by
        dsimp [x₁]; ring
      rw [hx] at hk₁
      have hdiv : (12 : ℚ) / n₁ = (k₁ + 6 : ℤ) := by push_cast; linarith
      rwa [div_eq_iff hn₁_pos.ne'] at hdiv
    have hn₁_le12 : n₁ ≤ 12 := by
      have h12z : (12 : ℤ) = (k₁ + 6) * (n₁ : ℤ) := by exact_mod_cast h12_n₁
      have hpos : 0 < k₁ + 6 := by nlinarith [show (0 : ℤ) < n₁ by exact_mod_cast hn₁_pos]
      nlinarith
    dsimp [x₁] at hd₁
    interval_cases n₁ <;>
      solve
      | exact hne rfl
      | exact absurd (by decide : Nat.lcm _ _ ∈ ({2, 3, 4, 6} : Set ℕ)) hlcm
      | norm_num at hd₁
  have hex_x : ∃ κ : ℕ, (κ = 1 ∨ κ = 2 ∨ κ = 3) ∧ (κ = 2 → 3 ≤ n₂) ∧ (κ = 3 → 4 ≤ n₂) ∧
      let x : ℚ := (1 : ℚ) / (n₁ : ℚ) - (κ : ℚ) / (n₂ : ℚ)
      x.den ∉ ({1, 2, 3, 4, 6} : Set ℕ) := by
    by_cases hd₁ : x₁.den ∈ ({1, 2, 3, 4, 6} : Set ℕ)
    · by_cases hd₂ : x₂.den ∈ ({1, 2, 3, 4, 6} : Set ℕ)
      · have hd₃ : x₃.den ∉ ({1, 2, 3, 4, 6} : Set ℕ) := fun h ↦ hnot_all ⟨hd₁, hd₂, h⟩
        have hn₂_ge4 : 4 ≤ n₂ := by
          by_contra hn₂_lt4
          have hn₂_eq3 : n₂ = 3 := by have := hn₂_ge3_of_hd₁ hd₁; omega
          subst hn₂_eq3
          obtain ⟨k₁, hk₁⟩ := mul_twelve_eq_int_of_den_mem hd₁
          have hn₁_pos : (0 : ℚ) < n₁ := Nat.cast_pos.mpr (by omega)
          have h12_n₁ : (12 : ℚ) = (k₁ + 4 : ℤ) * (n₁ : ℚ) := by
            have hx : (12 : ℚ) * x₁ = (12 : ℚ) / n₁ - 4 := by
              dsimp [x₁]; ring
            rw [hx] at hk₁
            have hdiv : (12 : ℚ) / n₁ = (k₁ + 4 : ℤ) := by push_cast; linarith
            rwa [div_eq_iff hn₁_pos.ne'] at hdiv
          have hn₁_le12 : n₁ ≤ 12 := by
            have h12z : (12 : ℤ) = (k₁ + 4) * (n₁ : ℤ) := by exact_mod_cast h12_n₁
            have hpos : 0 < k₁ + 4 := by nlinarith [show (0 : ℤ) < n₁ by exact_mod_cast hn₁_pos]
            nlinarith
          dsimp [x₁] at hd₁
          dsimp [x₂] at hd₂
          interval_cases n₁ <;>
            solve
            | exact hne rfl
            | exact absurd (by decide : Nat.lcm _ _ ∈ ({2, 3, 4, 6} : Set ℕ)) hlcm
            | norm_num at hd₁
            | norm_num at hd₂
        exact ⟨3, Or.inr (Or.inr rfl), fun h ↦ by omega, fun _ ↦ hn₂_ge4, by simpa [x₃] using hd₃⟩
      · exact ⟨2, Or.inr (Or.inl rfl), fun _ ↦ hn₂_ge3_of_hd₁ hd₁, fun h ↦ by omega,
          by simpa [x₂] using hd₂⟩
    · exact ⟨1, Or.inl rfl, fun h ↦ by omega, fun h ↦ by omega, by simpa [x₁] using hd₁⟩
  rcases hex_x with ⟨κ, hκ, hκ2, hκ3, hden⟩
  dsimp only at hden
  set x : ℚ := (1 : ℚ) / (n₁ : ℚ) - (κ : ℚ) / (n₂ : ℚ)
  have hq_ne0 : x.den ≠ 0 := x.den_nz
  have hq5 : 5 ≤ x.den := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hden
    omega
  have hq6 : x.den ≠ 6 := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hden
    omega
  have hcop : Nat.Coprime x.num.natAbs x.den := x.reduced
  have hgcd : Int.gcd x.num (x.den : ℤ) = 1 := by
    simpa [Int.gcd] using hcop
  have hbez := Int.gcd_eq_gcd_ab x.num (x.den : ℤ)
  rw [hgcd, Nat.cast_one] at hbez
  refine ⟨κ, x.num, x.den, -Int.gcdA x.num (x.den : ℤ), Int.gcdB x.num (x.den : ℤ),
    hκ, hκ2, hκ3, hq5, hq6, (Rat.num_div_den x).symm, ?_⟩
  linarith

private lemma iterated_local_affine_rot {g : (Equiv.Perm ℂ)ᵐᵒᵖ} {c ω : ℂ}
    (hω_norm : ‖ω‖ = 1) {R_g : ℝ}
    (hg_act : ∀ z : ℂ, ‖z - c‖ ≤ R_g → leftOpApply g z = c + ω * (z - c))
    (s : ℤ) {z : ℂ} (hz : ‖z - c‖ ≤ R_g) :
    leftOpApply (g ^ s) z = c + ω ^ s * (z - c) := by
  have hnat : ∀ (m : ℕ) (u : ℂ), ‖u - c‖ ≤ R_g →
      leftOpApply (g ^ m) u = c + ω ^ m * (u - c) := by
    intro m
    induction m with
    | zero =>
      intro u _
      simp
    | succ m ih =>
      intro u hu
      have hpow_succ : g ^ (m + 1) = g ^ m * g := pow_succ g m
      rw [hpow_succ, leftOpApply_mul, ih u hu]
      have hbound : ‖c + ω ^ m * (u - c) - c‖ ≤ R_g := by
        rw [add_sub_cancel_left, norm_mul, norm_pow, hω_norm, one_pow, one_mul]
        exact hu
      rw [hg_act _ hbound]
      congr 1
      rw [add_sub_cancel_left, pow_succ']
      ring
  rcases Int.eq_nat_or_neg s with ⟨m, rfl | rfl⟩
  · simpa using hnat m z hz
  · set w : ℂ := c + ω ^ (-(m : ℤ)) * (z - c)
    have hw_bound : ‖w - c‖ ≤ R_g := by
      dsimp [w]
      rw [add_sub_cancel_left, norm_mul, norm_zpow, hω_norm, one_zpow, one_mul]
      exact hz
    have hω_ne : ω ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hfwd : leftOpApply (g ^ m) w = z := by
      rw [hnat m w hw_bound]
      dsimp [w]
      rw [add_sub_cancel_left, ← mul_assoc, ← zpow_natCast, ← zpow_add₀ hω_ne, add_neg_cancel,
        zpow_zero, one_mul, add_sub_cancel]
    rw [zpow_neg, zpow_natCast, ← hfwd, ← leftOpApply_mul, mul_inv_cancel, leftOpApply_one]

/-- Full Theorem 1 (, sufficiency direction): whenever
$n_1, n_2 \ge 2$ satisfy $\lcm(n_1, n_2) \notin \{2, 3, 4, 6\}$, there exists $r > 0$ for which
$GG_{n_1, n_2}(r)$ is infinite. -/
theorem exists_radius_infinite_twoDiskGroup_of_not_lcm_mem {n₁ n₂ : ℕ}
    (hn₁ : 2 ≤ n₁) (hn₂ : 2 ≤ n₂) (hlcm : Nat.lcm n₁ n₂ ∉ ({2, 3, 4, 6} : Set ℕ)) :
    ∃ r : ℝ, 0 < r ∧ Infinite (twoDiskGroup n₁ n₂ r r) := by
  by_cases heq : n₁ = n₂
  · subst heq
    rw [Nat.lcm_self] at hlcm
    obtain ⟨r, hr8, hinf⟩ := exists_radius_infinite_twoDiskGroup_equal hn₁ hlcm
    exact ⟨r, by linarith, hinf⟩
  · obtain ⟨κ, u, q, α, t, hκ, hκ2, hκ3, hq5, hq6, hrat, hbez⟩ :=
      non_crystallographic_diff_params hn₁ hn₂ heq hlcm
    have hq2 : 2 ≤ q := by omega
    let θ₁ : ℝ := 2 * Real.pi / n₁
    let θ₂ : ℝ := 2 * Real.pi / n₂
    let ω : ℂ := Complex.exp ((θ₁ - (κ : ℝ) * θ₂ : ℝ) * Complex.I)
    have hω_norm : ‖ω‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    have hω_eq_prim : ω = primRootC q ^ u := by
      rw [primRootC_zpow_eq_exp]
      dsimp [ω, θ₁, θ₂]
      congr 1
      have hratR : (1 : ℝ) / (n₁ : ℝ) - (κ : ℝ) / (n₂ : ℝ) = (u : ℝ) / (q : ℝ) := by
        have hcast := congrArg (Rat.cast : ℚ → ℝ) hrat
        simpa [Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_natCast, Rat.cast_intCast]
          using hcast
      have hlin : 2 * Real.pi / (n₁ : ℝ) - (κ : ℝ) * (2 * Real.pi / (n₂ : ℝ)) =
          (u : ℝ) * (2 * Real.pi / (q : ℝ)) := by
        calc 2 * Real.pi / (n₁ : ℝ) - (κ : ℝ) * (2 * Real.pi / (n₂ : ℝ))
            = 2 * Real.pi * ((1 : ℝ) / (n₁ : ℝ) - (κ : ℝ) / (n₂ : ℝ)) := by ring
          _ = 2 * Real.pi * ((u : ℝ) / (q : ℝ)) := by rw [hratR]
          _ = (u : ℝ) * (2 * Real.pi / (q : ℝ)) := by ring
      rw [hlin]
    have hω_pow_alpha : ω ^ α = primRootC q ^ (-1 : ℤ) := by
      have hqr : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [hω_eq_prim, ← zpow_mul, show u * α = -1 + t * (q : ℤ) by linarith,
        zpow_add₀ (by rw [primRootC]; exact Complex.exp_ne_zero _),
        show t * (q : ℤ) = (q : ℕ) * t by ring, zpow_mul, zpow_natCast,
        primRootC, ← Complex.exp_nat_mul,
        show (q : ℕ) * ((2 * Real.pi / (q : ℕ) : ℝ) * Complex.I) = 2 * ↑Real.pi * Complex.I by
          push_cast; rw [← mul_assoc, mul_div_assoc', mul_div_cancel_left₀ _ hqr],
        Complex.exp_two_pi_mul_I, one_zpow, mul_one]
    have hω_ne_one : ω ≠ 1 := by
      intro h1
      have hpow1 : ω ^ α = 1 := by rw [h1, one_zpow]
      rw [hω_pow_alpha, zpow_neg_one, inv_eq_one] at hpow1
      exact primRootC_ne_one hq2 hpow1
    have h1ω_ne : 1 - ω ≠ 0 := sub_ne_zero.mpr hω_ne_one.symm
    let e₁ : ℂ := Complex.exp (θ₁ * Complex.I)
    let e₂ : ℂ := Complex.exp ((-(κ : ℝ) * θ₂ : ℝ) * Complex.I)
    let c₁ : ℂ := (1 + ω - 2 * e₂) / (1 - ω)
    let c₂ : ℂ := (-1 - ω + 2 * e₁) / (1 - ω)
    have hc_ne : c₁ ≠ c₂ := by
      intro hceq
      have hnum : 1 + ω - 2 * e₂ = -1 - ω + 2 * e₁ :=
        div_left_inj₀ h1ω_ne |>.mp hceq
      have hω_prod : e₁ * e₂ = ω := by
        dsimp [e₁, e₂, ω]
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      have hfac : (e₁ - 1) * (1 - e₂) = 0 := by
        calc (e₁ - 1) * (1 - e₂) = e₁ - e₁ * e₂ - 1 + e₂ := by ring
          _ = e₁ - ω - 1 + e₂ := by rw [hω_prod]
          _ = 0 := by linear_combination - (1 / 2 : ℂ) * hnum
      rcases mul_eq_zero.mp hfac with he1 | he2
      · have he1' : primRootC n₁ = 1 := by
          simpa [primRootC, e₁, θ₁] using sub_eq_zero.mp he1
        exact primRootC_ne_one hn₁ he1'
      · have he2_eq1 : e₂ = 1 := (sub_eq_zero.mp he2).symm
        have hre := congrArg Complex.re he2_eq1
        dsimp [e₂, θ₂] at hre
        rw [Complex.exp_ofReal_mul_I] at hre
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero] at hre
        rw [neg_mul, Real.cos_neg] at hre
        have hpi : 0 < Real.pi := Real.pi_pos
        have hang_pos : 0 < (κ : ℝ) * (2 * Real.pi / n₂) := by
          rcases hκ with rfl | rfl | rfl <;> positivity
        have hang_lt_2pi : (κ : ℝ) * (2 * Real.pi / n₂) < 2 * Real.pi := by
          rcases hκ with rfl | rfl | rfl
          · have hn2_r : (2 : ℝ) ≤ n₂ := Nat.ofNat_le_cast.mpr hn₂
            have hdiv : 2 * Real.pi / n₂ ≤ Real.pi := by
              calc 2 * Real.pi / n₂ ≤ 2 * Real.pi / 2 :=
                  div_le_div_of_nonneg_left (by positivity) (by positivity) hn2_r
                _ = Real.pi := by ring
            linarith
          · have hn3_r : (3 : ℝ) ≤ n₂ := Nat.ofNat_le_cast.mpr (hκ2 rfl)
            have hdiv : 2 * Real.pi / n₂ ≤ 2 * Real.pi / 3 :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hn3_r
            push_cast
            linarith
          · have hn4_r : (4 : ℝ) ≤ n₂ := Nat.ofNat_le_cast.mpr (hκ3 rfl)
            have hdiv : 2 * Real.pi / n₂ ≤ 2 * Real.pi / 4 :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hn4_r
            push_cast
            linarith
        rcases le_or_gt ((κ : ℝ) * (2 * Real.pi / n₂)) Real.pi with hle_pi | hgt_pi
        · have hcos : Real.cos ((κ : ℝ) * (2 * Real.pi / n₂)) < 1 := by
            simpa using Real.strictAntiOn_cos ⟨le_rfl, hpi.le⟩ ⟨hang_pos.le, hle_pi⟩ hang_pos
          linarith
        · have hcos : Real.cos ((κ : ℝ) * (2 * Real.pi / n₂)) < 1 := by
            rw [← Real.cos_two_pi_sub]
            have hsub_pos : 0 < 2 * Real.pi - (κ : ℝ) * (2 * Real.pi / n₂) := by linarith
            have hsub_lt_pi : 2 * Real.pi - (κ : ℝ) * (2 * Real.pi / n₂) < Real.pi := by linarith
            simpa using Real.strictAntiOn_cos ⟨le_rfl, hpi.le⟩
              ⟨hsub_pos.le, hsub_lt_pi.le⟩ hsub_pos
          linarith
    let δ₀ : ℂ := 2 * (1 - primRootC q ^ (-1 : ℤ))
    let q_fac : ℂ := if q = 5 then 1 + primRootC 5 ^ (-2 : ℤ) else 1 - primRootC q ^ (-1 : ℤ)
    have hq_lt : ‖q_fac‖ < 1 := by
      dsimp [q_fac]
      split_ifs with h5
      · subst h5; exact pentagram_factor_norm_lt_one
      · exact heptagon_factor_norm_lt_one (by omega)
    have h1q_pos : 0 < 1 - ‖q_fac‖ := sub_pos.mpr hq_lt
    let R_need : ℝ := ‖(c₂ - c₁) / 2‖ * (2 * (8 / (1 - ‖q_fac‖) + 1) + 8)
    let r : ℝ := R_need + ‖c₁ + 1‖ + ‖c₂ - 1‖ + 8
    have hr_pos : 0 < r := by
      dsimp [r, R_need]
      positivity
    refine ⟨r, hr_pos, ?_⟩
    rw [infinite_twoDiskGroup_iff_complex]
    let a := complexLeftGen r n₁
    let b := complexRightGen r n₂
    have ha : a ∈ twoDiskGroupComplex n₁ n₂ r r := complexLeftGen_mem n₁ n₂ r r
    have hb : b ∈ twoDiskGroupComplex n₁ n₂ r r := complexRightGen_mem n₁ n₂ r r
    let gL : (Equiv.Perm ℂ)ᵐᵒᵖ := a⁻¹ * b ^ κ
    let gR : (Equiv.Perm ℂ)ᵐᵒᵖ := b ^ κ * a⁻¹
    have hgL : gL ∈ twoDiskGroupComplex n₁ n₂ r r :=
      Subgroup.mul_mem _ (Subgroup.inv_mem _ ha) (Subgroup.pow_mem _ hb _)
    have hgR : gR ∈ twoDiskGroupComplex n₁ n₂ r r :=
      Subgroup.mul_mem _ (Subgroup.pow_mem _ hb _) (Subgroup.inv_mem _ ha)
    have hgL_act : ∀ z : ℂ, ‖z - c₁‖ ≤ R_need → leftOpApply gL z = c₁ + ω * (z - c₁) := by
      intro z hz
      have hz_a : z ∈ Metric.closedBall (-1 : ℂ) r := by
        rw [Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add]
        calc ‖z + 1‖ = ‖(z - c₁) + (c₁ + 1)‖ := by ring_nf
          _ ≤ ‖z - c₁‖ + ‖c₁ + 1‖ := norm_add_le _ _
          _ ≤ R_need + ‖c₁ + 1‖ := by linarith
          _ ≤ r := by dsimp [r]; linarith [norm_nonneg (c₂ - 1)]
      have hz₁_eq : leftOpApply a⁻¹ z = -1 + e₁ * (z + 1) := by
        have h := leftOpApply_complexLeftGen_zpow_of_mem (n₁ := n₁) (-1) hz_a
        rw [zpow_neg_one] at h
        rw [h, sub_neg_eq_add]
        dsimp [e₁, θ₁]
        congr 2
        push_cast
        ring
      have hz₁_b : leftOpApply a⁻¹ z ∈ Metric.closedBall (1 : ℂ) r := by
        rw [Metric.mem_closedBall, dist_eq_norm, hz₁_eq]
        have he₁_norm : ‖e₁‖ = 1 := Complex.norm_exp_ofReal_mul_I _
        calc ‖-1 + e₁ * (z + 1) - 1‖ = ‖e₁ * (z + 1) - 2‖ := by ring_nf
          _ ≤ ‖e₁ * (z + 1)‖ + ‖(2 : ℂ)‖ := norm_sub_le _ _
          _ = ‖e₁‖ * ‖z + 1‖ + 2 := by rw [norm_mul]; norm_num
          _ ≤ 1 * (R_need + ‖c₁ + 1‖) + 2 := by
            rw [he₁_norm]
            have hz1 : ‖z + 1‖ ≤ R_need + ‖c₁ + 1‖ := by
              calc ‖z + 1‖ = ‖(z - c₁) + (c₁ + 1)‖ := by ring_nf
                _ ≤ ‖z - c₁‖ + ‖c₁ + 1‖ := norm_add_le _ _
                _ ≤ R_need + ‖c₁ + 1‖ := by linarith
            linarith
          _ ≤ r := by dsimp [r]; linarith [norm_nonneg (c₂ - 1)]
      have hb_pow : leftOpApply (b ^ κ) (leftOpApply a⁻¹ z) =
          1 + e₂ * (leftOpApply a⁻¹ z - 1) := by
        have h := leftOpApply_complexRightGen_zpow_of_mem (n₂ := n₂) (κ : ℤ) hz₁_b
        rw [zpow_natCast] at h
        rw [h]
        dsimp [e₂, θ₂]
        congr 2
        push_cast
        ring
      have he₁₂ : e₂ * e₁ = ω := by
        dsimp [e₁, e₂, ω]
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      dsimp [gL]
      rw [leftOpApply_mul, hb_pow, hz₁_eq]
      have hc₁_fix : 1 + e₂ * (-1 + e₁ * c₁ + e₁ - 1) = c₁ := by
        calc 1 + e₂ * (-1 + e₁ * c₁ + e₁ - 1)
            = (e₂ * e₁) * c₁ + (1 + e₂ * e₁ - 2 * e₂) := by ring
          _ = ω * c₁ + (1 + ω - 2 * e₂) := by rw [he₁₂]
          _ = (ω * (1 + ω - 2 * e₂) + (1 - ω) * (1 + ω - 2 * e₂)) / (1 - ω) := by
            dsimp [c₁]; field_simp [h1ω_ne]
          _ = c₁ := by dsimp [c₁]; congr 1; ring
      calc 1 + e₂ * (-1 + e₁ * (z + 1) - 1)
          = (1 + e₂ * (-1 + e₁ * c₁ + e₁ - 1)) + (e₂ * e₁) * (z - c₁) := by ring
        _ = c₁ + ω * (z - c₁) := by rw [hc₁_fix, he₁₂]
    have hgR_act : ∀ z : ℂ, ‖z - c₂‖ ≤ R_need → leftOpApply gR z = c₂ + ω * (z - c₂) := by
      intro z hz
      have hz_b : z ∈ Metric.closedBall (1 : ℂ) r := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        calc ‖z - 1‖ = ‖(z - c₂) + (c₂ - 1)‖ := by ring_nf
          _ ≤ ‖z - c₂‖ + ‖c₂ - 1‖ := norm_add_le _ _
          _ ≤ R_need + ‖c₂ - 1‖ := by linarith
          _ ≤ r := by dsimp [r]; linarith [norm_nonneg (c₁ + 1)]
      have hz₁_eq : leftOpApply (b ^ κ) z = 1 + e₂ * (z - 1) := by
        have h := leftOpApply_complexRightGen_zpow_of_mem (n₂ := n₂) (κ : ℤ) hz_b
        rw [zpow_natCast] at h
        rw [h]
        dsimp [e₂, θ₂]
        congr 2
        push_cast
        ring
      have hz₁_a : leftOpApply (b ^ κ) z ∈ Metric.closedBall (-1 : ℂ) r := by
        rw [Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add, hz₁_eq]
        have he₂_norm : ‖e₂‖ = 1 := Complex.norm_exp_ofReal_mul_I _
        calc ‖1 + e₂ * (z - 1) + 1‖ = ‖e₂ * (z - 1) + 2‖ := by ring_nf
          _ ≤ ‖e₂ * (z - 1)‖ + ‖(2 : ℂ)‖ := norm_add_le _ _
          _ = ‖e₂‖ * ‖z - 1‖ + 2 := by rw [norm_mul]; norm_num
          _ ≤ 1 * (R_need + ‖c₂ - 1‖) + 2 := by
            rw [he₂_norm]
            have hz1 : ‖z - 1‖ ≤ R_need + ‖c₂ - 1‖ := by
              calc ‖z - 1‖ = ‖(z - c₂) + (c₂ - 1)‖ := by ring_nf
                _ ≤ ‖z - c₂‖ + ‖c₂ - 1‖ := norm_add_le _ _
                _ ≤ R_need + ‖c₂ - 1‖ := by linarith
            linarith
          _ ≤ r := by dsimp [r]; linarith [norm_nonneg (c₁ + 1)]
      have ha_inv : leftOpApply a⁻¹ (leftOpApply (b ^ κ) z) =
          -1 + e₁ * (leftOpApply (b ^ κ) z + 1) := by
        have h := leftOpApply_complexLeftGen_zpow_of_mem (n₁ := n₁) (-1) hz₁_a
        rw [zpow_neg_one] at h
        rw [h, sub_neg_eq_add]
        dsimp [e₁, θ₁]
        congr 2
        push_cast
        ring
      have he₁₂ : e₁ * e₂ = ω := by
        dsimp [e₁, e₂, ω]
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      dsimp [gR]
      rw [leftOpApply_mul, ha_inv, hz₁_eq]
      have hc₂_fix : -1 + e₁ * (1 + e₂ * c₂ - e₂ + 1) = c₂ := by
        calc -1 + e₁ * (1 + e₂ * c₂ - e₂ + 1)
            = (e₁ * e₂) * c₂ + (-1 - e₁ * e₂ + 2 * e₁) := by ring
          _ = ω * c₂ + (-1 - ω + 2 * e₁) := by rw [he₁₂]
          _ = (ω * (-1 - ω + 2 * e₁) + (1 - ω) * (-1 - ω + 2 * e₁)) / (1 - ω) := by
            dsimp [c₂]; field_simp [h1ω_ne]
          _ = c₂ := by dsimp [c₂]; congr 1; ring
      calc -1 + e₁ * (1 + e₂ * (z - 1) + 1)
          = (-1 + e₁ * (1 + e₂ * c₂ - e₂ + 1)) + (e₁ * e₂) * (z - c₂) := by ring
        _ = c₂ + ω * (z - c₂) := by rw [hc₂_fix, he₁₂]
    refine local_contraction_infinite hq5 hq6 hc_ne
      (Subgroup.zpow_mem _ hgL α) (Subgroup.zpow_mem _ hgR α) δ₀ q_fac rfl rfl le_rfl ?_ ?_
    · intro m z hz
      rw [← zpow_mul, mul_comm α m, iterated_local_affine_rot hω_norm hgL_act (m * α) hz,
        mul_comm m α, zpow_mul, hω_pow_alpha, ← zpow_mul]
      congr 2
      ring
    · intro m z hz
      rw [← zpow_mul, mul_comm α m, iterated_local_affine_rot hω_norm hgR_act (m * α) hz,
        mul_comm m α, zpow_mul, hω_pow_alpha, ← zpow_mul]
      congr 2
      ring

/-- Theorem 1: for $n_1, n_2 \ge 2$, there exists a
radius $r > 0$ for which $GG_{n_1, n_2}(r)$ is infinite if and only if
$\lcm(n_1, n_2) \notin \{2, 3, 4, 6\}$. -/
theorem exists_radius_infinite_twoDiskGroup_iff {n₁ n₂ : ℕ} (hn₁ : 2 ≤ n₁) (hn₂ : 2 ≤ n₂) :
    (∃ r : ℝ, 0 < r ∧ Infinite (twoDiskGroup n₁ n₂ r r)) ↔
      Nat.lcm n₁ n₂ ∉ ({2, 3, 4, 6} : Set ℕ) := by
  constructor
  · rintro ⟨r, _, hinf⟩ hmem
    exact not_finite_iff_infinite.mpr hinf
      (finite_twoDiskGroup_of_lcm_mem (by omega) (by omega) (Set.mem_insert_of_mem 1 hmem) r)
  · exact exists_radius_infinite_twoDiskGroup_of_not_lcm_mem hn₁ hn₂

end CrystallographicInfinite

end Papers.arxiv_2302_12950
