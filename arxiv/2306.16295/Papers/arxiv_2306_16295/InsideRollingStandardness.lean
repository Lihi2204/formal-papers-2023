module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alejandro Cholaquidis, Leonardo Moreno, and Beatriz Pateiro-López, "On standardness: estimation of
the standardness constant and decidability aspects" (earlier version: "On standardness and the
non-estimability of certain functionals of a set"), arXiv:2306.16295,
https://arxiv.org/abs/2306.16295. Original paper copyright (c) 2023-2024 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2306_16295/README.md. -/

public import Papers.arxiv_2306_16295.ShapeConstraints

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Interior Ball Rolling, Standardness Theorems, and Planar Separation Witnesses

Repaired standardness theorems under interior rolling-ball conditions and planar separation
witnesses for Section 2.2 and Figure 1(b)–(c) of Cholaquidis, Moreno, and Pateiro-López, *On
standardness: estimation of the standardness constant and decidability aspects* (`arXiv:2306.16295`,
`arxiv_13_09_24.tex`):

- Under the interior rolling-ball condition `IsInsideBallRolling`, every small ball centered in $S$
  captures asymptotically at least half the Euclidean ball volume, yielding standardness with
  respect to Lebesgue measure and with respect to any measure dominating a positive multiple of
  Lebesgue measure restricted to $S$
  (`Papers.arxiv_2306_16295.IsInsideBallRolling.eventually_volume_closedBall_inter_ge`,
  `Papers.arxiv_2306_16295.IsInsideBallRolling.isStandardWith_volume`,
  `Papers.arxiv_2306_16295.IsInsideBallRolling.isStandardWith_of_le_smul_volume`,
  `Papers.arxiv_2306_16295.IsInsideBallRolling.isStandardWith_withDensity`).
- Planar Figure 1(b)–(c) separation witnesses demonstrating that standardness with respect to
  Lebesgue measure does not imply inside rolling
  (`Papers.arxiv_2306_16295.exists_isStandardWith_volume_not_isInsideBallRolling`), interior ball
  rolling does not imply cone-convexity
  (`Papers.arxiv_2306_16295.exists_isInsideBallRolling_not_isConeConvex`), and regular-closed
  outside rolling sets with outward cusps need not be standard
  (`Papers.arxiv_2306_16295.exists_isOutsideRolling_regularClosed_not_isStandardWith_volume`).

## Main declarations

- `Papers.arxiv_2306_16295.IsInsideBallRolling.eventually_volume_closedBall_inter_ge`,
  `Papers.arxiv_2306_16295.IsInsideBallRolling.isStandardWith_volume`,
  `Papers.arxiv_2306_16295.IsInsideBallRolling.isStandardWith_of_le_smul_volume`,
  `Papers.arxiv_2306_16295.IsInsideBallRolling.isStandardWith_withDensity`.
- `Papers.arxiv_2306_16295.exists_isStandardWith_volume_not_isInsideBallRolling`,
  `Papers.arxiv_2306_16295.exists_isInsideBallRolling_not_isConeConvex`,
  `Papers.arxiv_2306_16295.exists_isOutsideRolling_regularClosed_not_isStandardWith_volume`.

## Source correspondence

From `arxiv_13_09_24.tex`:
- Section 2.2, Standardness under inside rolling (lines 230, 244, 256):
  `Papers.arxiv_2306_16295.IsInsideBallRolling.eventually_volume_closedBall_inter_ge`,
  `Papers.arxiv_2306_16295.IsInsideBallRolling.isStandardWith_volume`,
  `Papers.arxiv_2306_16295.IsInsideBallRolling.isStandardWith_of_le_smul_volume`,
  `Papers.arxiv_2306_16295.IsInsideBallRolling.isStandardWith_withDensity`.
- Figure 1(b)–(c) (`fig:stand`, lines 153–175) and Section 2.2 (lines 232–244):
  `Papers.arxiv_2306_16295.exists_isStandardWith_volume_not_isInsideBallRolling`,
  `Papers.arxiv_2306_16295.exists_isInsideBallRolling_not_isConeConvex`,
  `Papers.arxiv_2306_16295.exists_isOutsideRolling_regularClosed_not_isStandardWith_volume`.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_16295

open EuclideanGeometry Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### 1. Asymptotic Half-Ball Bound and Repaired Standardness Theorems -/

section GeneralDimension

variable {d : ℕ}

private lemma one_sub_mul_le_pow {t : ℝ} (ht1 : t ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * t ≤ (1 - t) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hmul : (1 - (k : ℝ) * t) * (1 - t) ≤ (1 - t) ^ k * (1 - t) :=
      mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr ht1)
    rw [pow_succ, Nat.cast_add, Nat.cast_one]; nlinarith [sq_nonneg t]

/-- Asymptotic half-ball lower bound under `IsInsideBallRolling`: for $d \ge 1$, every set
$S \subseteq \mathbb{R}^d$ satisfying `IsInsideBallRolling S r` and every $\eta \in (0, 1 / 2)$
admit a threshold $\lambda > 0$ such that
$\mu(\overline{B}(x, \varepsilon) \cap S) \ge (1 / 2 - \eta) \varepsilon^d \omega_d$ for all
$x \in S$ and $0 < \varepsilon \le \lambda$. -/
theorem IsInsideBallRolling.eventually_volume_closedBall_inter_ge
    [NeZero d] {S : Set (EuclideanSpace ℝ (Fin d))} {r η : ℝ}
    (hS : IsInsideBallRolling S r) (hη : η ∈ Set.Ioo 0 (1 / 2)) :
    ∃ lam > 0, ∀ x ∈ S, ∀ ε : ℝ, 0 < ε → ε ≤ lam →
      (1 / 2 - η) * (ε ^ d * unitBallVol d) ≤ volume.real (Metric.closedBall x ε ∩ S) := by
  rcases isInsideBallRolling_iff.mp hS with ⟨hr, _, -⟩
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  set lam : ℝ := min (r / 6) ((2 * η * r) / (3 * d))
  have hlam_pos : 0 < lam :=
    lt_min (div_pos hr (by norm_num)) (div_pos (by linarith [mul_pos hη.1 hr]) (by positivity))
  refine ⟨lam, hlam_pos, fun x hx ε hε hε_lam ↦ ?_⟩
  have hε_le_r6 : ε ≤ r / 6 := hε_lam.trans (min_le_left _ _)
  have hε_le_η : ε ≤ (2 * η * r) / (3 * d) := hε_lam.trans (min_le_right _ _)
  have hfull : Metric.closedBall x ε ⊆ S →
      (1 / 2 - η) * (ε ^ d * unitBallVol d) ≤ volume.real (Metric.closedBall x ε ∩ S) := by
    intro hsub
    rw [Set.inter_eq_left.mpr hsub, volume_real_closedBall_euclidean x hε.le]
    have hvol_pos : 0 < ε ^ d * unitBallVol d := mul_pos (pow_pos hε d) (unitBallVol_pos d)
    nlinarith [hη.1]
  rcases IsInsideBallRolling.exists_closedBall_subset_and_norm_sub_sq_le hS hx hε with
    hsub | ⟨y, _, hy_sub, hxy_sq⟩
  · exact hfull hsub
  · set L : ℝ := ‖x - y‖
    by_cases hL_le : L ≤ r / 2
    · refine hfull fun z hz ↦ hy_sub ?_
      rw [Metric.mem_closedBall, dist_eq_norm] at hz ⊢
      have htri : ‖z - y‖ ≤ ‖z - x‖ + ‖x - y‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (z - x) (x - y)
      linarith
    · push Not at hL_le
      have hL_pos : 0 < L := (half_pos hr).trans hL_le
      set u : EuclideanSpace ℝ (Fin d) := L⁻¹ • (y - x)
      have hu : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL_pos.le), norm_sub_rev]
        exact inv_mul_cancel₀ hL_pos.ne'
      set δs : ℝ := (3 / r) * ε ^ 2
      set ρ : ℝ := ε - δs
      have ht_le_half : (3 / r) * ε ≤ 1 / 2 :=
        (mul_le_mul_of_nonneg_left hε_le_r6 (by positivity)).trans_eq
          (by field_simp [hr.ne']; norm_num)
      have hδs_pos : 0 < δs := by dsimp [δs]; positivity
      have hδs_le_half_ε : δs ≤ ε / 2 := by
        rw [show δs = ((3 / r) * ε) * ε by dsimp [δs]; ring]; nlinarith [ht_le_half, hε]
      have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith [hδs_le_half_ε, hε]
      set c : EuclideanSpace ℝ (Fin d) := x + δs • u
      let H : Set (EuclideanSpace ℝ (Fin d)) := {w | ‖w‖ ≤ ρ ∧ 0 ≤ ⟪u, w⟫_ℝ}
      have hH_sub_cb : H ⊆ Metric.closedBall 0 ρ := fun w hw ↦ by
        simpa [Metric.mem_closedBall] using hw.1
      have hshift_sub : (-c + ·) ⁻¹' H ⊆ Metric.closedBall x ε ∩ S := by
        intro z ⟨hw_norm, hw_inner⟩
        set w : EuclideanSpace ℝ (Fin d) := -c + z
        have hz_eq : z = x + δs • u + w := by dsimp [w, c]; abel
        refine ⟨?_, hy_sub ?_⟩
        · rw [Metric.mem_closedBall, dist_eq_norm, hz_eq,
            show x + δs • u + w - x = δs • u + w by abel]
          have htri := norm_add_le (δs • u) w
          rw [norm_smul, Real.norm_of_nonneg hδs_pos.le, hu, mul_one] at htri
          dsimp [ρ] at hw_norm; linarith
        · rw [Metric.mem_closedBall, dist_eq_norm]
          have hLu : L • u = y - x := by
            dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hL_pos.ne', one_smul]
          have hzy : z - y = w - (L - δs) • u := by rw [hz_eq, sub_smul, hLu]; ext i; simp; ring
          have hL_gt_δs : δs < L := by linarith [hδs_le_half_ε, hε_le_r6, hL_le, hr]
          have hw_sq : ‖w‖ ^ 2 ≤ ε ^ 2 :=
            (sq_le_sq₀ (norm_nonneg _) hε.le).mpr (hw_norm.trans (sub_le_self ε hδs_pos.le))
          have h2Lδ : 3 * ε ^ 2 ≤ 2 * L * δs := by
            have h2 : 2 * (r / 2) * δs = 3 * ε ^ 2 := by dsimp [δs]; field_simp [hr.ne']
            nlinarith [hL_le.le, hδs_pos, h2]
          have hδs_sq : δs ^ 2 ≤ ε ^ 2 := by nlinarith [hδs_pos, hδs_le_half_ε, hε]
          have hzy_sq : ‖z - y‖ ^ 2 ≤ r ^ 2 := by
            rw [hzy, norm_sub_sq_real, real_inner_smul_right, real_inner_comm, norm_smul,
              Real.norm_of_nonneg (sub_pos.mpr hL_gt_δs).le, hu, mul_one]
            nlinarith [hw_sq, hxy_sq, h2Lδ, hδs_sq, mul_nonneg (sub_pos.mpr hL_gt_δs).le hw_inner]
          exact (sq_le_sq₀ (norm_nonneg _) hr.le).mp hzy_sq
      have hcb_cover : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ ⊆
          H ∪ (Neg.neg ⁻¹' H) := fun w hw ↦ by
        have hw_norm : ‖w‖ ≤ ρ := by simpa [Metric.mem_closedBall] using hw
        rcases le_total 0 ⟪u, w⟫_ℝ with hpos | hneg
        · exact Or.inl ⟨hw_norm, hpos⟩
        · exact Or.inr ⟨by simpa [norm_neg] using hw_norm, by rw [inner_neg_right]; linarith⟩
      have hH_lt_top : volume H < ⊤ :=
        (measure_mono hH_sub_cb).trans_lt measure_closedBall_lt_top
      have hcb_le_two : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ) ≤
          volume H + volume H :=
        calc volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ)
          _ ≤ volume (H ∪ Neg.neg ⁻¹' H) := measure_mono hcb_cover
          _ ≤ volume H + volume (Neg.neg ⁻¹' H) := measure_union_le H (Neg.neg ⁻¹' H)
          _ = volume H + volume H := by rw [volume.measure_preimage_neg H]
      have hreal_half : (1 / 2) * (ρ ^ d * unitBallVol d) ≤ volume.real H := by
        have htoReal := ENNReal.toReal_mono
          (ENNReal.add_lt_top.mpr ⟨hH_lt_top, hH_lt_top⟩).ne hcb_le_two
        rw [ENNReal.toReal_add hH_lt_top.ne hH_lt_top.ne, ← measureReal_def, ← measureReal_def,
          volume_real_closedBall_euclidean 0 hρ_pos.le] at htoReal
        linarith
      have hinter_lt_top : volume (Metric.closedBall x ε ∩ S) < ⊤ :=
        (measure_mono Set.inter_subset_left).trans_lt measure_closedBall_lt_top
      have hH_le_inter : volume.real H ≤ volume.real (Metric.closedBall x ε ∩ S) :=
        ENNReal.toReal_mono hinter_lt_top.ne
          (measure_preimage_add volume (-c) H ▸ measure_mono hshift_sub)
      have hbern : 1 - 2 * η ≤ (1 - (3 / r) * ε) ^ d := by
        have hdt : (d : ℝ) * ((3 / r) * ε) ≤ 2 * η :=
          calc (d : ℝ) * ((3 / r) * ε) = (3 * d / r) * ε := by ring
            _ ≤ (3 * d / r) * ((2 * η * r) / (3 * d)) :=
              mul_le_mul_of_nonneg_left hε_le_η (by positivity)
            _ = 2 * η := by field_simp [hr.ne', hd_pos.ne']
        linarith [one_sub_mul_le_pow (ht_le_half.trans (by norm_num)) d]
      have hρ_pow : ρ ^ d = ε ^ d * (1 - (3 / r) * ε) ^ d := by
        rw [show ρ = ε * (1 - (3 / r) * ε) by dsimp [ρ, δs]; ring, mul_pow]
      have hcoef : (1 / 2 - η) * (ε ^ d * unitBallVol d) ≤ (1 / 2) * (ρ ^ d * unitBallVol d) := by
        rw [hρ_pow]
        have hvol_pos := mul_pos (pow_pos hε d) (unitBallVol_pos d)
        linarith [mul_le_mul_of_nonneg_right hbern hvol_pos.le]
      exact hcoef.trans (hreal_half.trans hH_le_inter)

/-- Repaired standardness theorem for Lebesgue measure: in dimension $d \ge 1$, every set
$S \subseteq \mathbb{R}^d$ satisfying `IsInsideBallRolling S r` is standard with respect to
Lebesgue measure (`IsStandardWith S volume`). -/
theorem IsInsideBallRolling.isStandardWith_volume
    [NeZero d] {S : Set (EuclideanSpace ℝ (Fin d))} {r : ℝ}
    (hS : IsInsideBallRolling S r) :
    IsStandardWith S volume := by
  rcases isInsideBallRolling_iff.mp hS with ⟨_, hclosed, -⟩
  obtain ⟨lam, hlam, hbound⟩ :=
    IsInsideBallRolling.eventually_volume_closedBall_inter_ge hS
      (η := 1 / 4) ⟨by norm_num, by norm_num⟩
  refine isStandardWith_iff.mpr ⟨hclosed.measurableSet, lam, hlam, 1 / 4, by norm_num, ?_⟩
  intro x hx ε hε hε_lam
  have hreal := hbound x hx ε hε hε_lam
  rw [show (1 / 2 - (1 / 4 : ℝ)) = 1 / 4 by norm_num] at hreal
  have hfin : volume (Metric.closedBall x ε ∩ S) ≠ ⊤ :=
    ((measure_mono Set.inter_subset_left).trans_lt measure_closedBall_lt_top).ne
  rw [volume_closedBall_euclidean x hε.le, ← ENNReal.ofReal_mul (by norm_num),
    ← ofReal_measureReal hfin]
  exact ENNReal.ofReal_le_ofReal hreal

/-- Repaired standardness theorem for measures bounded below on $S$: if $d \ge 1$,
`IsInsideBallRolling S r`, $c > 0$, and $\nu \ge c \, \mu|_S$, then `IsStandardWith S ν`. -/
theorem IsInsideBallRolling.isStandardWith_of_le_smul_volume
    [NeZero d] {S : Set (EuclideanSpace ℝ (Fin d))} {r c : ℝ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hS : IsInsideBallRolling S r) (hc : 0 < c)
    (hν : ENNReal.ofReal c • volume.restrict S ≤ ν) :
    IsStandardWith S ν := by
  rcases isStandardWith_iff.mp (IsInsideBallRolling.isStandardWith_volume hS) with
    ⟨hmeas, lam, hlam, δ₀, hδ₀, hvol⟩
  refine isStandardWith_iff.mpr ⟨hmeas, lam, hlam, c * δ₀, mul_pos hc hδ₀, fun x hx ε hε hle ↦ ?_⟩
  calc ENNReal.ofReal (c * δ₀) * volume (Metric.closedBall x ε)
    _ = ENNReal.ofReal c * (ENNReal.ofReal δ₀ * volume (Metric.closedBall x ε)) := by
          rw [ENNReal.ofReal_mul hc.le, mul_assoc]
    _ ≤ ENNReal.ofReal c * volume (Metric.closedBall x ε ∩ S) :=
          mul_le_mul_right (hvol x hx ε hε hle) _
    _ = (ENNReal.ofReal c • volume.restrict S) (Metric.closedBall x ε ∩ S) := by
          rw [smul_apply, smul_eq_mul, Measure.restrict_apply' hmeas,
            Set.inter_assoc, Set.inter_self]
    _ ≤ ν (Metric.closedBall x ε ∩ S) := hν _

/-- Density corollary of `IsInsideBallRolling.isStandardWith_of_le_smul_volume`: if $d \ge 1$,
`IsInsideBallRolling S r`, and $f : \mathbb{R}^d \to [0, \infty]$ satisfies $f(x) \ge c > 0$ for
all $x \in S$, then $S$ is standard with respect to `volume.withDensity f`. -/
theorem IsInsideBallRolling.isStandardWith_withDensity
    [NeZero d] {S : Set (EuclideanSpace ℝ (Fin d))} {r c : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hS : IsInsideBallRolling S r) (hc : 0 < c)
    (hf : ∀ x ∈ S, ENNReal.ofReal c ≤ f x) :
    IsStandardWith S (volume.withDensity f) := by
  rcases isInsideBallRolling_iff.mp hS with ⟨_, hclosed, -⟩
  refine IsInsideBallRolling.isStandardWith_of_le_smul_volume hS hc
    (Measure.le_iff.mpr fun A hA ↦ ?_)
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply' hclosed.measurableSet,
    withDensity_apply f hA]
  calc ENNReal.ofReal c * volume (A ∩ S)
    _ = ∫⁻ _ in A ∩ S, ENNReal.ofReal c ∂volume := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ x in A ∩ S, f x ∂volume :=
          setLIntegral_mono' (hA.inter hclosed.measurableSet) fun x hx ↦ hf x hx.2
    _ ≤ ∫⁻ x in A, f x ∂volume :=
          lintegral_mono' (Measure.restrict_mono Set.inter_subset_left le_rfl) le_rfl

end GeneralDimension

/-! ### 2. Planar Standardness and Rolling Separation Witnesses -/

section PlanarStandardnessWitnesses

private lemma norm_sq_fin_two (p : EuclideanSpace ℝ (Fin 2)) :
    ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]

private lemma inner_fin_two (p q : EuclideanSpace ℝ (Fin 2)) :
    ⟪p, q⟫_ℝ = p 0 * q 0 + p 1 * q 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private lemma eq_of_one_le_norm_of_norm_sub_smul_le
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {u w : V} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hu : ‖u‖ = 1)
    (hw : 1 ≤ ‖w‖) (hdist : ‖w - (1 - r) • u‖ ≤ r) :
    w = u := by
  have hw_sq : 1 ^ 2 ≤ ‖w‖ ^ 2 := (sq_le_sq₀ zero_le_one (norm_nonneg _)).mpr hw
  have hd_sq : ‖w - (1 - r) • u‖ ^ 2 ≤ r ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) hr0.le).mpr hdist
  have hu_sq : ‖u‖ ^ 2 = 1 := by rw [hu, one_pow]
  have hident : (1 - r) * ‖w - u‖ ^ 2 =
      ‖w - (1 - r) • u‖ ^ 2 - r ^ 2 - r * (‖w‖ ^ 2 - 1) := by
    rw [norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg (sub_pos.mpr hr1).le, mul_pow, hu_sq]
    ring
  have hle0 : (1 - r) * ‖w - u‖ ^ 2 ≤ 0 := by nlinarith [hident, hw_sq, hd_sq, hr0]
  have hnorm_sq : ‖w - u‖ ^ 2 ≤ 0 ^ 2 := by
    have hnn := nonpos_of_mul_nonpos_right hle0 (sub_pos.mpr hr1)
    simpa using hnn
  exact sub_eq_zero.mp (norm_le_zero_iff.mp ((sq_le_sq₀ (norm_nonneg _) le_rfl).mp hnorm_sq))

private def unitSquare2 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ Set.Icc 0 1 ∧ p 1 ∈ Set.Icc 0 1}

private lemma isCompact_unitSquare2 : IsCompact unitSquare2 := by
  have hclosed : IsClosed unitSquare2 :=
    (isClosed_Icc.preimage (EuclideanSpace.proj 0).continuous).inter
      (isClosed_Icc.preimage (EuclideanSpace.proj 1).continuous)
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2).of_isClosed_subset hclosed ?_
  intro p ⟨hp0, hp1⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
  rw [norm_sq_fin_two]; nlinarith [hp0.1, hp0.2, hp1.1, hp1.2]

private lemma shifted_coord_abs {a x δ : ℝ} (hδ : 0 < δ) :
    |(if x ≤ 1 / 2 then x + δ else x - δ) - x| = δ ∧
      (x ∈ Set.Icc 0 1 → δ ≤ 1 / 8 → |a - (if x ≤ 1 / 2 then x + δ else x - δ)| ≤ δ →
        a ∈ Set.Icc 0 1) := by
  refine ⟨by split_ifs <;> simp [abs_of_pos hδ], fun hx hδ_le habs ↦ ?_⟩
  rcases abs_le.mp habs with ⟨hL, hR⟩
  split_ifs at hL hR with hx_le
  · exact ⟨by linarith [hx.1, hδ], by linarith [hx_le, hδ_le]⟩
  · exact ⟨by linarith [hx_le, hδ_le], by linarith [hx.2, hδ]⟩

private lemma isStandardWith_volume_unitSquare2 : IsStandardWith unitSquare2 volume := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  refine isStandardWith_iff.mpr ⟨isCompact_unitSquare2.isClosed.measurableSet, 1 / 2, by norm_num,
    1 / 16, by norm_num, fun x hx ε hε hε_lam ↦ ?_⟩
  have hε4 : 0 < ε / 4 := by positivity
  let a₀ : ℝ := if x 0 ≤ 1 / 2 then x 0 + ε / 4 else x 0 - ε / 4
  let a₁ : ℝ := if x 1 ≤ 1 / 2 then x 1 + ε / 4 else x 1 - ε / 4
  let c : EuclideanSpace ℝ (Fin 2) := a₀ • e₀ + a₁ • e₁
  have hc_sub : Metric.closedBall c (ε / 4) ⊆ Metric.closedBall x ε ∩ unitSquare2 := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have hzc_sq : (z 0 - a₀) ^ 2 + (z 1 - a₁) ^ 2 ≤ (ε / 4) ^ 2 := by
      have hsq := (sq_le_sq₀ (norm_nonneg _) hε4.le).mpr hz
      rw [norm_sq_fin_two] at hsq; simpa [c, e₀, e₁] using hsq
    have hz0_abs : |z 0 - a₀| ≤ ε / 4 := (sq_le_sq₀ (abs_nonneg _) hε4.le).mp
      (by nlinarith [sq_abs (z 0 - a₀), sq_nonneg (z 1 - a₁)])
    have hz1_abs : |z 1 - a₁| ≤ ε / 4 := (sq_le_sq₀ (abs_nonneg _) hε4.le).mp
      (by nlinarith [sq_abs (z 1 - a₁), sq_nonneg (z 0 - a₀)])
    obtain ⟨hcx0, hmem0⟩ := shifted_coord_abs (a := z 0) hε4
    obtain ⟨hcx1, hmem1⟩ := shifted_coord_abs (a := z 1) hε4
    refine ⟨?_, ⟨hmem0 hx.1 (by linarith) hz0_abs, hmem1 hx.2 (by linarith) hz1_abs⟩⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    refine (sq_le_sq₀ (norm_nonneg _) hε.le).mp ?_
    rw [norm_sq_fin_two]
    have hd0 : |z 0 - x 0| ≤ ε / 2 := by
      have htri := abs_add_le (z 0 - a₀) (a₀ - x 0)
      rw [sub_add_sub_cancel] at htri; linarith [hz0_abs, hcx0]
    have hd1 : |z 1 - x 1| ≤ ε / 2 := by
      have htri := abs_add_le (z 1 - a₁) (a₁ - x 1)
      rw [sub_add_sub_cancel] at htri; linarith [hz1_abs, hcx1]
    have hs0 := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hd0
    have hs1 := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hd1
    rw [sq_abs] at hs0 hs1
    change (z 0 - x 0) ^ 2 + (z 1 - x 1) ^ 2 ≤ ε ^ 2; nlinarith [hε]
  calc ENNReal.ofReal (1 / 16) * volume (Metric.closedBall x ε)
    _ = ENNReal.ofReal ((ε / 4) ^ 2 * unitBallVol 2) := by
          rw [volume_closedBall_euclidean x hε.le, ← ENNReal.ofReal_mul (by norm_num)]
          congr 1; ring
    _ = volume (Metric.closedBall c (ε / 4)) := (volume_closedBall_euclidean c hε4.le).symm
    _ ≤ volume (Metric.closedBall x ε ∩ unitSquare2) := measure_mono hc_sub

private lemma not_isInsideBallRolling_unitSquare2 (r : ℝ) :
    ¬ IsInsideBallRolling unitSquare2 r := by
  intro hroll
  rcases isInsideBallRolling_iff.mp hroll with ⟨hr, _, hfr_roll⟩
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁, PiLp.norm_single]
  have h0_fr : (0 : EuclideanSpace ℝ (Fin 2)) ∈ frontier unitSquare2 := by
    rw [frontier_eq_closure_inter_closure]
    refine ⟨subset_closure ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩,
      Metric.mem_closure_iff.mpr fun δ hδ ↦ ⟨-(δ / 2) • e₀, fun hm ↦ ?_, ?_⟩⟩
    · have h := hm.1.1; simp [e₀] at h; linarith
    · rw [dist_zero_left, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hδ),
        he₀_norm, mul_one]; exact half_lt_self hδ
  obtain ⟨y, _, h0_y, hy_sub⟩ := hfr_roll 0 h0_fr
  have hy0_ge : r ≤ y 0 := by
    have hmem : y - r • e₀ ∈ unitSquare2 := hy_sub (by
      rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg hr.le, he₀_norm, mul_one])
    have hge := hmem.1.1; simp [e₀] at hge; linarith
  have hy1_ge : r ≤ y 1 := by
    have hmem : y - r • e₁ ∈ unitSquare2 := hy_sub (by
      rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg hr.le, he₁_norm, mul_one])
    have hge := hmem.2.1; simp [e₁] at hge; linarith
  rw [Metric.mem_closedBall, dist_zero_left] at h0_y
  have hsq := (sq_le_sq₀ (norm_nonneg _) hr.le).mpr h0_y
  rw [norm_sq_fin_two] at hsq
  nlinarith [hy0_ge, hy1_ge, sq_pos_of_pos hr]

private lemma not_isInsideRolling_unitSquare2 (r : ℝ) : ¬ IsInsideRolling unitSquare2 r := by
  let U : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 0 ∈ Set.Ioo 0 1 ∧ p 1 ∈ Set.Ioo 0 1}
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁, PiLp.norm_single]
  have hU_open : IsOpen U :=
    (isOpen_Ioo.preimage (EuclideanSpace.proj 0).continuous).inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj 1).continuous)
  have hcl_compl : closure unitSquare2ᶜ = Uᶜ := by
    refine Set.Subset.antisymm
      (IsClosed.closure_subset_iff hU_open.isClosed_compl |>.mpr
        fun p hpS ⟨hp0, hp1⟩ ↦ hpS ⟨⟨hp0.1.le, hp0.2.le⟩, ⟨hp1.1.le, hp1.2.le⟩⟩) fun p hpU ↦ ?_
    by_cases hpS : p ∈ unitSquare2
    · refine Metric.mem_closure_iff.mpr fun δ hδ ↦ ?_
      set t : ℝ := δ / 2
      have ht_pos : 0 < t := half_pos hδ
      have hdist : ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ = 1 → dist (p + t • v) p < δ :=
        fun v hv ↦ by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le, hv,
            mul_one]
          exact half_lt_self hδ
      have hedge : p 0 = 0 ∨ p 0 = 1 ∨ p 1 = 0 ∨ p 1 = 1 := by
        by_contra! hne
        exact hpU ⟨⟨lt_of_le_of_ne hpS.1.1 hne.1.symm, lt_of_le_of_ne hpS.1.2 hne.2.1⟩,
          ⟨lt_of_le_of_ne hpS.2.1 hne.2.2.1.symm, lt_of_le_of_ne hpS.2.2 hne.2.2.2⟩⟩
      rcases hedge with h00 | h01 | h10 | h11
      · exact ⟨p + t • (-e₀), fun hm ↦ by have h := hm.1.1; simp [e₀, h00] at h; linarith,
          by rw [dist_comm]; exact hdist (-e₀) (by rw [norm_neg, he₀_norm])⟩
      · exact ⟨p + t • e₀, fun hm ↦ by have h := hm.1.2; simp [e₀, h01] at h; linarith,
          by rw [dist_comm]; exact hdist e₀ he₀_norm⟩
      · exact ⟨p + t • (-e₁), fun hm ↦ by have h := hm.2.1; simp [e₁, h10] at h; linarith,
          by rw [dist_comm]; exact hdist (-e₁) (by rw [norm_neg, he₁_norm])⟩
      · exact ⟨p + t • e₁, fun hm ↦ by have h := hm.2.2; simp [e₁, h11] at h; linarith,
          by rw [dist_comm]; exact hdist e₁ he₁_norm⟩
    · exact subset_closure hpS
  intro hroll
  rw [isInsideRolling_iff, hcl_compl, isOutsideRolling_iff] at hroll
  rcases hroll with ⟨_, _, hfr_roll⟩
  have h0_frU : (0 : EuclideanSpace ℝ (Fin 2)) ∈ frontier Uᶜ := by
    rw [frontier_compl, frontier_eq_closure_inter_closure]
    refine ⟨Metric.mem_closure_iff.mpr fun δ hδ ↦ ?_, subset_closure fun h0U ↦ lt_irrefl _ h0U.1.1⟩
    set t : ℝ := min (δ / 3) (1 / 2)
    have ht_pos : 0 < t := lt_min (by positivity) (by norm_num)
    have ht_lt1 : t < 1 := (min_le_right _ _).trans_lt (by norm_num)
    refine ⟨t • (e₀ + e₁), ⟨by simp [e₀, e₁, ht_pos, ht_lt1],
      by simp [e₀, e₁, ht_pos, ht_lt1]⟩, ?_⟩
    rw [dist_zero_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
    have hn2 : ‖e₀ + e₁‖ ≤ 2 :=
      (norm_add_le _ _).trans_eq (by rw [he₀_norm, he₁_norm]; norm_num)
    linarith [mul_le_mul (min_le_left (δ / 3) (1 / 2)) hn2 (norm_nonneg _)
      (by linarith : 0 ≤ δ / 3)]
  obtain ⟨x, hx_compl, hinter⟩ := hfr_roll 0 h0_frU
  rw [compl_compl] at hx_compl
  have h0_cb : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Metric.closedBall x r :=
    (hinter.symm ▸ Set.mem_singleton 0).1
  have hx_le_r : ‖x‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_left] using h0_cb
  set t : ℝ := min (1 / 2) (x 0)
  have ht_pos : 0 < t := lt_min (by norm_num) hx_compl.1.1
  have ht_lt1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let q : EuclideanSpace ℝ (Fin 2) := t • e₀
  have hq_ne : q ≠ 0 := fun hq0 ↦ by
    have h0 : q 0 = 0 := by simp [hq0]
    simp [q, e₀] at h0; linarith
  have hq_fr : q ∈ frontier Uᶜ := by
    rw [frontier_compl, frontier_eq_closure_inter_closure]
    refine ⟨Metric.mem_closure_iff.mpr fun δ hδ ↦ ?_,
      subset_closure fun hqU ↦ by have h1 := hqU.2.1; simp [q, e₀] at h1⟩
    set s : ℝ := min (δ / 2) (1 / 2)
    have hs_pos : 0 < s := lt_min (half_pos hδ) (by norm_num)
    have hs_lt1 : s < 1 := (min_le_right _ _).trans_lt (by norm_num)
    refine ⟨q + s • e₁, ⟨by simp [q, e₀, e₁, ht_pos, ht_lt1],
      by simp [q, e₀, e₁, hs_pos, hs_lt1]⟩, ?_⟩
    rw [dist_eq_norm, show q - (q + s • e₁) = -(s • e₁) by abel, norm_neg, norm_smul,
      Real.norm_of_nonneg hs_pos.le, he₁_norm, mul_one]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hq_cb : q ∈ Metric.closedBall x r := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr fun hx0 ↦ by
      have h := hx_compl.1.1; simp [hx0] at h
    have hsq : ‖q - x‖ ^ 2 < ‖x‖ ^ 2 := by
      rw [norm_sq_fin_two, norm_sq_fin_two]
      change (q 0 - x 0) ^ 2 + (q 1 - x 1) ^ 2 < x 0 ^ 2 + x 1 ^ 2
      rw [show q 0 = t by simp [q, e₀], show q 1 = 0 by simp [q, e₀]]
      nlinarith [ht_pos, min_le_right (1 / 2) (x 0)]
    exact ((sq_lt_sq₀ (norm_nonneg _) hx_pos.le).mp hsq).le.trans hx_le_r
  exact hq_ne (Set.mem_singleton_iff.mp (hinter ▸ ⟨hq_cb, hq_fr⟩))

/-- Converse failure for `IsInsideBallRolling.isStandardWith_volume`: in $\mathbb{R}^2$, the unit
square $[0, 1]^2$ is compact, nonempty, and standard with respect to Lebesgue measure, yet fails
both `IsInsideBallRolling S r` and `IsInsideRolling S r` for every $r \in \mathbb{R}$ because of
its right-angled corners. -/
theorem exists_isStandardWith_volume_not_isInsideBallRolling :
    ∃ S : Set (EuclideanSpace ℝ (Fin 2)),
      IsCompact S ∧ S.Nonempty ∧ IsStandardWith S volume ∧
        (∀ r : ℝ, ¬ IsInsideBallRolling S r) ∧ (∀ r : ℝ, ¬ IsInsideRolling S r) :=
  ⟨unitSquare2, isCompact_unitSquare2, ⟨0, ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩⟩,
    isStandardWith_volume_unitSquare2, not_isInsideBallRolling_unitSquare2,
    not_isInsideRolling_unitSquare2⟩

/-- Figure 1(b) planar separation witness: the union of two tangent closed unit disks
$\overline{B}(-e_0, 1) \cup \overline{B}(e_0, 1) \subseteq \mathbb{R}^2$ is compact, nonempty, and
satisfies `IsInsideBallRolling S 1`, yet fails `IsConeConvex S ρ` for every $\rho \in \mathbb{R}$
due to the inward complement cusp at the tangency point $0$. -/
theorem exists_isInsideBallRolling_not_isConeConvex :
    ∃ S : Set (EuclideanSpace ℝ (Fin 2)),
      IsCompact S ∧ S.Nonempty ∧ IsInsideBallRolling S 1 ∧
        ∀ ρ : ℝ, ¬ IsConeConvex S ρ := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁, PiLp.norm_single]
  have he10 : ⟪e₁, e₀⟫_ℝ = 0 := by rw [inner_fin_two]; simp [e₀, e₁]
  let S : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall (-e₀) 1 ∪ Metric.closedBall e₀ 1
  have hS_compact : IsCompact S :=
    (isCompact_closedBall (-e₀) 1).union (isCompact_closedBall e₀ 1)
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ S :=
    Or.inr (by simp [Metric.mem_closedBall, he₀_norm])
  have hS_roll : IsInsideBallRolling S 1 := by
    refine isInsideBallRolling_iff.mpr ⟨zero_lt_one, hS_compact.isClosed, fun s hs ↦ ?_⟩
    rcases (hS_compact.isClosed.closure_eq ▸ frontier_subset_closure hs) with hsL | hsR
    · exact ⟨-e₀, Or.inl (Metric.mem_closedBall_self zero_le_one), hsL, Set.subset_union_left⟩
    · exact ⟨e₀, Or.inr (Metric.mem_closedBall_self zero_le_one), hsR, Set.subset_union_right⟩
  refine ⟨S, hS_compact, ⟨0, h0_mem⟩, hS_roll, fun ρ hcone ↦ ?_⟩
  rcases isConeConvex_iff.mp hcone with ⟨hρ, hfr_cone⟩
  have hnot_cb_e1 : ∀ c : EuclideanSpace ℝ (Fin 2), ‖c‖ = 1 → ⟪e₁, c⟫_ℝ = 0 →
      ∀ {t : ℝ}, 0 < t → t • e₁ ∉ Metric.closedBall c 1 := fun c hc hperp {t} ht hmem ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hmem
    have hsq := (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr hmem
    rw [norm_sub_sq_real, real_inner_smul_left, hperp, norm_smul,
      Real.norm_of_nonneg ht.le, he₁_norm, hc, mul_one] at hsq
    nlinarith [sq_pos_of_pos ht]
  have h0_fr : (0 : EuclideanSpace ℝ (Fin 2)) ∈ frontier S := by
    rw [frontier_eq_closure_inter_closure]
    refine ⟨subset_closure h0_mem, Metric.mem_closure_iff.mpr fun δ hδ ↦
      ⟨(δ / 2) • e₁, fun h ↦ h.elim
        (hnot_cb_e1 (-e₀) (by rw [norm_neg, he₀_norm]) (by rw [inner_neg_right, he10, neg_zero])
          (half_pos hδ))
        (hnot_cb_e1 e₀ he₀_norm he10 (half_pos hδ)), ?_⟩⟩
    rw [dist_zero_left, norm_smul, Real.norm_of_nonneg (half_pos hδ).le, he₁_norm, mul_one]
    exact half_lt_self hδ
  obtain ⟨u, hu, ε, hε_pos, hdisj⟩ := hfr_cone 0 h0_fr
  have hθ_pos : 0 < ρ / 2 := half_pos hρ.1
  have hθ_le : ρ / 2 ≤ Real.pi / 2 := by linarith [hρ.2]
  have hcos_lt1 : Real.cos (ρ / 2) < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨hθ_pos.le, by linarith [Real.pi_pos, hθ_le]⟩ hθ_pos
  have haxial_mem : ∀ {w : EuclideanSpace ℝ (Fin 2)} {t : ℝ}, ‖w‖ = 1 → 0 < t → t < ε →
      Real.cos (ρ / 2) < ⟪u, w⟫_ℝ → t • w ∈ puncturedTruncatedCone 0 u (ρ / 2) ε := by
    intro w t hw ht_pos ht_lt hcos
    rw [mem_puncturedTruncatedCone_iff, sub_zero, norm_smul, Real.norm_of_nonneg ht_pos.le,
      hw, mul_one, real_inner_smul_right]
    exact ⟨ht_pos, ht_lt, mul_lt_mul_of_pos_left hcos ht_pos⟩
  have hmem_cb_unit : ∀ {w c : EuclideanSpace ℝ (Fin 2)} {t : ℝ},
      ‖w‖ = 1 → ‖c‖ = 1 → 0 < t → t ≤ ⟪w, c⟫_ℝ → t • w ∈ Metric.closedBall c 1 := by
    intro w c t hw hc ht hle
    rw [Metric.mem_closedBall, dist_eq_norm]
    refine (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [norm_sub_sq_real, real_inner_smul_left, norm_smul, Real.norm_of_nonneg ht.le, hw, hc,
      mul_one]
    nlinarith
  by_cases hu_zero : u 0 = 0
  · set α : ℝ := ρ / 4
    have hα_pos : 0 < α := div_pos hρ.1 (by norm_num)
    have hα_lt_θ : α < ρ / 2 := by dsimp [α]; linarith [hρ.1]
    have hsin_pos : 0 < Real.sin α :=
      Real.sin_pos_of_pos_of_lt_pi hα_pos (by linarith [Real.pi_pos, hθ_le, hα_lt_θ])
    have hcos_lt : Real.cos (ρ / 2) < Real.cos α :=
      Real.strictAntiOn_cos ⟨hα_pos.le, by linarith [Real.pi_pos, hθ_le, hα_lt_θ]⟩
        ⟨hθ_pos.le, by linarith [Real.pi_pos, hθ_le]⟩ hα_lt_θ
    let v : EuclideanSpace ℝ (Fin 2) := (Real.sin α) • e₀ + (Real.cos α) • u
    have he0u : ⟪e₀, u⟫_ℝ = 0 := by rw [inner_fin_two]; simp [e₀, hu_zero]
    have hv_norm : ‖v‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      dsimp [v]
      rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, he0u, norm_smul,
        norm_smul, he₀_norm, hu, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one, sq_abs,
        sq_abs]
      linarith [Real.sin_sq_add_cos_sq α]
    have huv : ⟪u, v⟫_ℝ = Real.cos α := by
      dsimp [v]
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm e₀ u,
        he0u, real_inner_self_eq_norm_sq, hu]; ring
    have hv0 : ⟪v, e₀⟫_ℝ = Real.sin α := by
      dsimp [v]
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        he₀_norm, real_inner_comm e₀ u, he0u]; ring
    set t : ℝ := min (ε / 2) (Real.sin α)
    have ht_pos : 0 < t := lt_min (half_pos hε_pos) hsin_pos
    have hz_cone := haxial_mem hv_norm ht_pos ((min_le_left _ _).trans_lt (half_lt_self hε_pos))
      (huv ▸ hcos_lt)
    exact Set.disjoint_left.mp hdisj hz_cone
      (Or.inr (hmem_cb_unit hv_norm he₀_norm ht_pos (hv0 ▸ min_le_right _ _)))
  · set t : ℝ := min (ε / 2) |u 0|
    have ht_pos : 0 < t := lt_min (half_pos hε_pos) (abs_pos.mpr hu_zero)
    have hz_cone := haxial_mem hu ht_pos ((min_le_left _ _).trans_lt (half_lt_self hε_pos))
      (by rwa [real_inner_self_eq_norm_sq, hu, one_pow])
    have hue0 : ⟪u, e₀⟫_ℝ = u 0 := by rw [inner_fin_two]; simp [e₀]
    have hz_S : t • u ∈ S := by
      rcases lt_or_gt_of_ne hu_zero with hu_neg | hu_pos
      · refine Or.inl (hmem_cb_unit hu (by rw [norm_neg, he₀_norm]) ht_pos ?_)
        rw [inner_neg_right, hue0, ← abs_of_neg hu_neg]; exact min_le_right _ _
      · refine Or.inr (hmem_cb_unit hu he₀_norm ht_pos ?_)
        rw [hue0, ← abs_of_pos hu_pos]; exact min_le_right _ _
    exact Set.disjoint_left.mp hdisj hz_cone hz_S

private def hornCusp2 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | 0 ≤ p 0 ∧ p 0 ≤ 1 / 2 ∧ |p 1| ≤ 1 / 2 ∧
    1 ≤ ‖p - EuclideanSpace.single 1 1‖ ∧ 1 ≤ ‖p + EuclideanSpace.single 1 1‖}

private def hornCusp2Open : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | 0 < p 0 ∧ p 0 < 1 / 2 ∧ |p 1| < 1 / 2 ∧
    1 < ‖p - EuclideanSpace.single 1 1‖ ∧ 1 < ‖p + EuclideanSpace.single 1 1‖}

private lemma isClosed_hornCusp2 : IsClosed hornCusp2 := by
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hc0 := (EuclideanSpace.proj (0 : Fin 2) (𝕜 := ℝ)).continuous
  have hc1 := (EuclideanSpace.proj (1 : Fin 2) (𝕜 := ℝ)).continuous
  rw [show hornCusp2 = {p | 0 ≤ p 0} ∩ ({p | p 0 ≤ 1 / 2} ∩
      ({p | |p 1| ≤ 1 / 2} ∩ ({p | 1 ≤ ‖p - e₁‖} ∩ {p | 1 ≤ ‖p + e₁‖}))) by
    ext p; simp [hornCusp2, e₁]]
  exact (isClosed_le continuous_const hc0).inter ((isClosed_le hc0 continuous_const).inter
    ((isClosed_le hc1.abs continuous_const).inter
      ((isClosed_le continuous_const (by fun_prop)).inter
        (isClosed_le continuous_const (by fun_prop)))))

private lemma isOpen_hornCusp2Open : IsOpen hornCusp2Open := by
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hc0 := (EuclideanSpace.proj (0 : Fin 2) (𝕜 := ℝ)).continuous
  have hc1 := (EuclideanSpace.proj (1 : Fin 2) (𝕜 := ℝ)).continuous
  rw [show hornCusp2Open = {p | 0 < p 0} ∩ ({p | p 0 < 1 / 2} ∩
      ({p | |p 1| < 1 / 2} ∩ ({p | 1 < ‖p - e₁‖} ∩ {p | 1 < ‖p + e₁‖}))) by
    ext p; simp [hornCusp2Open, e₁]]
  exact (isOpen_lt continuous_const hc0).inter ((isOpen_lt hc0 continuous_const).inter
    ((isOpen_lt hc1.abs continuous_const).inter
      ((isOpen_lt continuous_const (by fun_prop)).inter
        (isOpen_lt continuous_const (by fun_prop)))))

private lemma hornCusp2_quad_bound {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ hornCusp2) :
    2 * |p 1| ≤ p 0 ^ 2 + p 1 ^ 2 := by
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hsq_up := (sq_le_sq₀ zero_le_one (norm_nonneg _)).mpr hp.2.2.2.1
  have hsq_dn := (sq_le_sq₀ zero_le_one (norm_nonneg _)).mpr hp.2.2.2.2
  rw [norm_sq_fin_two, show (p - e₁) 0 = p 0 by simp [e₁],
    show (p - e₁) 1 = p 1 - 1 by simp [e₁]] at hsq_up
  rw [norm_sq_fin_two, show (p + e₁) 0 = p 0 by simp [e₁],
    show (p + e₁) 1 = p 1 + 1 by simp [e₁]] at hsq_dn
  rcases le_total 0 (p 1) with hp1_nn | hp1_np
  · rw [abs_of_nonneg hp1_nn]; linarith
  · rw [abs_of_nonpos hp1_np]; linarith

private lemma hornCusp2_abs_p1_le {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ hornCusp2) :
    |p 1| ≤ 1 / 4 := by
  have hq := hornCusp2_quad_bound hp
  have hp0_sq : p 0 ^ 2 ≤ (1 / 2) ^ 2 := (sq_le_sq₀ hp.1 (by norm_num)).mpr hp.2.1
  have hp1_sq : p 1 ^ 2 ≤ (1 / 2) * |p 1| := by
    rw [← sq_abs]; nlinarith [abs_nonneg (p 1), hp.2.2.1]
  linarith

private lemma hornCusp2_eq_zero_of_p0_eq_zero {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ hornCusp2) (hp0 : p 0 = 0) : p = 0 := by
  have hq := hornCusp2_quad_bound hp
  rw [hp0] at hq
  have hsq : p 1 ^ 2 ≤ (1 / 2) * |p 1| := by
    rw [← sq_abs]; nlinarith [abs_nonneg (p 1), hp.2.2.1]
  have hp1 : p 1 = 0 := abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg _))
  ext i; fin_cases i <;> simp [hp0, hp1]

private lemma isCompact_hornCusp2 : IsCompact hornCusp2 := by
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).of_isClosed_subset
    isClosed_hornCusp2 fun p hp ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [norm_sq_fin_two]
  have hp0_sq : p 0 ^ 2 ≤ (1 / 2) ^ 2 := (sq_le_sq₀ hp.1 (by norm_num)).mpr hp.2.1
  have hp1_sq : p 1 ^ 2 ≤ (1 / 2) ^ 2 := by
    rw [← sq_abs]; exact (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr hp.2.2.1
  linarith

private lemma closure_interior_hornCusp2 : closure (interior hornCusp2) = hornCusp2 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁, PiLp.norm_single]
  have hU_sub_int : hornCusp2Open ⊆ interior hornCusp2 :=
    interior_maximal (fun _ ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1.le, h2.le, h3.le, h4.le, h5.le⟩)
      isOpen_hornCusp2Open
  refine Set.Subset.antisymm
    ((closure_mono interior_subset).trans_eq isClosed_hornCusp2.closure_eq) fun p hp ↦ ?_
  by_cases hp0_eq : p 0 = 0
  · rw [hornCusp2_eq_zero_of_p0_eq_zero hp hp0_eq]
    refine Metric.mem_closure_iff.mpr fun δ hδ ↦ ?_
    set t : ℝ := min (δ / 2) (1 / 4)
    have ht_pos : 0 < t := lt_min (half_pos hδ) (by norm_num)
    have ht_lt : t < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
    refine ⟨t • e₀, hU_sub_int ⟨by simp [e₀, ht_pos], ?_, by simp [e₀], ?_, ?_⟩, ?_⟩
    · change (t • e₀) 0 < 1 / 2; rw [show (t • e₀) 0 = t by simp [e₀]]; exact ht_lt
    · refine (sq_lt_sq₀ zero_le_one (norm_nonneg _)).mp ?_
      rw [norm_sq_fin_two]; simp [e₀]; nlinarith [sq_pos_of_pos ht_pos]
    · refine (sq_lt_sq₀ zero_le_one (norm_nonneg _)).mp ?_
      rw [norm_sq_fin_two]; simp [e₀]; nlinarith [sq_pos_of_pos ht_pos]
    · rw [dist_zero_left, norm_smul, Real.norm_of_nonneg ht_pos.le, he₀_norm, mul_one]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  · have hp0_pos : 0 < p 0 := lt_of_le_of_ne hp.1 (Ne.symm hp0_eq)
    refine Metric.mem_closure_iff.mpr fun δ hδ ↦ ?_
    set η : ℝ := min (1 / 2) (δ / 2)
    have hη_pos : 0 < η := lt_min (by norm_num) (half_pos hδ)
    have hη_lt1 : η < 1 := (min_le_left _ _).trans_lt (by norm_num)
    let q₁ : EuclideanSpace ℝ (Fin 2) := (p 0) • e₀ + ((1 - η) * p 1) • e₁
    have hq1_0 : q₁ 0 = p 0 := by simp [q₁, e₀, e₁]
    have hq1_1 : q₁ 1 = (1 - η) * p 1 := by simp [q₁, e₀, e₁]
    have hq1_abs : |q₁ 1| < 1 / 2 := by
      rw [hq1_1, abs_mul, abs_of_pos (sub_pos.mpr hη_lt1)]
      nlinarith [hornCusp2_abs_p1_le hp, abs_nonneg (p 1), hη_pos]
    have hgt1 : ∀ {y : ℝ}, |y| ≤ 1 / 4 → 1 ≤ p 0 ^ 2 + (y - 1) ^ 2 →
        1 < p 0 ^ 2 + ((1 - η) * y - 1) ^ 2 := by
      intro y hy_abs hy_sq
      rcases lt_trichotomy y 0 with hneg | rfl | hpos
      · have hprod : (1 - η) * y < 0 := mul_neg_of_pos_of_neg (sub_pos.mpr hη_lt1) hneg
        nlinarith [sq_pos_of_pos hp0_pos, sq_nonneg ((1 - η) * y), hprod]
      · nlinarith [sq_pos_of_pos hp0_pos]
      · rw [abs_of_pos hpos] at hy_abs
        have hsq_lt : (1 - y) ^ 2 < (1 - (1 - η) * y) ^ 2 :=
          (sq_lt_sq₀ (by linarith) (by nlinarith [hη_pos, hy_abs, hpos])).mpr
            (by nlinarith [hη_pos, hpos])
        linarith
    have hq1_up : 1 < ‖q₁ - e₁‖ := by
      refine (sq_lt_sq₀ zero_le_one (norm_nonneg _)).mp ?_
      have hup_sq := (sq_le_sq₀ zero_le_one (norm_nonneg _)).mpr hp.2.2.2.1
      rw [norm_sq_fin_two, show (p - e₁) 0 = p 0 by simp [e₁],
        show (p - e₁) 1 = p 1 - 1 by simp [e₁]] at hup_sq
      rw [norm_sq_fin_two, show (q₁ - e₁) 0 = p 0 by simp [e₁, hq1_0],
        show (q₁ - e₁) 1 = (1 - η) * p 1 - 1 by simp [e₁, hq1_1], one_pow]
      exact hgt1 (hornCusp2_abs_p1_le hp) (by linarith)
    have hq1_dn : 1 < ‖q₁ + e₁‖ := by
      refine (sq_lt_sq₀ zero_le_one (norm_nonneg _)).mp ?_
      have hdn_sq := (sq_le_sq₀ zero_le_one (norm_nonneg _)).mpr hp.2.2.2.2
      rw [norm_sq_fin_two, show (p + e₁) 0 = p 0 by simp [e₁],
        show (p + e₁) 1 = p 1 + 1 by simp [e₁]] at hdn_sq
      rw [norm_sq_fin_two, show (q₁ + e₁) 0 = p 0 by simp [e₁, hq1_0],
        show (q₁ + e₁) 1 = (1 - η) * p 1 + 1 by simp [e₁, hq1_1], one_pow]
      have h := hgt1 (y := -p 1) (by simpa using hornCusp2_abs_p1_le hp) (by linarith)
      linarith
    let W_aux : Set (EuclideanSpace ℝ (Fin 2)) :=
      {z | 0 < z 0} ∩ ({z | |z 1| < 1 / 2} ∩ ({z | 1 < ‖z - e₁‖} ∩ {z | 1 < ‖z + e₁‖}))
    have hc0 := (EuclideanSpace.proj (0 : Fin 2) (𝕜 := ℝ)).continuous
    have hc1 := (EuclideanSpace.proj (1 : Fin 2) (𝕜 := ℝ)).continuous
    have hopen_aux : IsOpen W_aux :=
      (isOpen_lt continuous_const hc0).inter ((isOpen_lt hc1.abs continuous_const).inter
        ((isOpen_lt continuous_const (by fun_prop)).inter
          (isOpen_lt continuous_const (by fun_prop))))
    obtain ⟨ρ₀, hρ₀_pos, hball_aux⟩ := Metric.isOpen_iff.mp hopen_aux q₁
      ⟨show 0 < q₁ 0 by rwa [hq1_0], hq1_abs, hq1_up, hq1_dn⟩
    set τ : ℝ := min (p 0 / 2) (min (ρ₀ / 2) (δ / 2))
    have hτ_pos : 0 < τ :=
      lt_min (half_pos hp0_pos) (lt_min (half_pos hρ₀_pos) (half_pos hδ))
    let q₂ : EuclideanSpace ℝ (Fin 2) := q₁ - τ • e₀
    have hq2_ball : q₂ ∈ Metric.ball q₁ ρ₀ := by
      rw [Metric.mem_ball, dist_eq_norm, show q₂ - q₁ = -(τ • e₀) by dsimp [q₂]; abel,
        norm_neg, norm_smul, Real.norm_of_nonneg hτ_pos.le, he₀_norm, mul_one]
      exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hρ₀_pos)
    rcases hball_aux hq2_ball with ⟨hq2_pos, hq2_abs, hq2_up, hq2_dn⟩
    have hq2_lt_half : q₂ 0 < 1 / 2 := by
      have hq2_0 : q₂ 0 = p 0 - τ := by simp [q₂, hq1_0, e₀]
      linarith [hp.2.1, hτ_pos]
    refine ⟨q₂, hU_sub_int ⟨hq2_pos, hq2_lt_half, hq2_abs, hq2_up, hq2_dn⟩, ?_⟩
    rw [dist_eq_norm, show p - q₂ = τ • e₀ + (η * p 1) • e₁ by
      ext i; (fin_cases i <;> simp [q₂, q₁, e₀, e₁]); ring]
    have htri := norm_add_le (τ • e₀) ((η * p 1) • e₁)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hτ_pos.le, Real.norm_eq_abs, abs_mul,
      abs_of_pos hη_pos, he₀_norm, he₁_norm, mul_one, mul_one] at htri
    have hτ_le : τ ≤ δ / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have h1 : η ≤ δ / 2 := min_le_right _ _
    nlinarith [hp.2.2.1, abs_nonneg (p 1), hη_pos]

private lemma isOutsideRolling_hornCusp2 : IsOutsideRolling hornCusp2 (1 / 4) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have hU_sub_int : hornCusp2Open ⊆ interior hornCusp2 :=
    interior_maximal (fun _ ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1.le, h2.le, h3.le, h4.le, h5.le⟩)
      isOpen_hornCusp2Open
  rw [isOutsideRolling_iff]
  refine ⟨by norm_num, isClosed_hornCusp2, fun s hs ↦ ?_⟩
  have hs_mem : s ∈ hornCusp2 := isClosed_hornCusp2.closure_eq ▸ frontier_subset_closure hs
  have hs_not_U : s ∉ hornCusp2Open := fun hsU ↦ hs.2 (hU_sub_int hsU)
  have harc_touch : ∀ {c : EuclideanSpace ℝ (Fin 2)}, ‖s - c‖ = 1 →
      (∀ z ∈ hornCusp2, 1 ≤ ‖z - c‖) →
      ∃ x ∈ hornCusp2ᶜ, Metric.closedBall x (1 / 4) ∩ frontier hornCusp2 = {s} := by
    intro c hsc hge_all
    let x : EuclideanSpace ℝ (Fin 2) := (3 / 4 : ℝ) • s + (1 / 4 : ℝ) • c
    have hxc : x - c = (3 / 4 : ℝ) • (s - c) := by dsimp [x]; ext i; simp; ring
    refine ⟨x, fun hxS ↦ ?_, ?_⟩
    · have hge := hge_all x hxS
      rw [hxc, norm_smul, Real.norm_of_nonneg (by norm_num), hsc, mul_one] at hge; norm_num at hge
    · ext z
      simp only [Set.mem_inter_iff, Metric.mem_closedBall, dist_eq_norm, Set.mem_singleton_iff]
      refine ⟨fun ⟨hz_cb, hz_fr⟩ ↦ ?_, ?_⟩
      · have hz_mem := isClosed_hornCusp2.closure_eq ▸ frontier_subset_closure hz_fr
        have heq := eq_of_one_le_norm_of_norm_sub_smul_le (r := 1 / 4) (by norm_num)
          (by norm_num) hsc (hge_all z hz_mem) (by
            rw [show (1 - (1 / 4 : ℝ)) = 3 / 4 by norm_num, ← hxc, sub_sub_sub_cancel_right]
            exact hz_cb)
        exact sub_left_inj.mp heq
      · rintro rfl; refine ⟨?_, hs⟩
        rw [show z - x = (1 / 4 : ℝ) • (z - c) by dsimp [x]; ext i; simp; ring,
          norm_smul, Real.norm_of_nonneg (by norm_num), hsc, mul_one]
  by_cases hs0 : s 0 = 0
  · rw [hornCusp2_eq_zero_of_p0_eq_zero hs_mem hs0] at hs ⊢
    refine ⟨-((1 / 4 : ℝ) • e₀), fun hm ↦ by have h := hm.1; simp [e₀] at h; linarith, ?_⟩
    ext z
    simp only [Set.mem_inter_iff, Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add,
      Set.mem_singleton_iff]
    refine ⟨fun ⟨hz_cb, hz_fr⟩ ↦ ?_, fun h ↦ ?_⟩
    · have hz_mem := isClosed_hornCusp2.closure_eq ▸ frontier_subset_closure hz_fr
      have hsq := (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mpr hz_cb
      rw [norm_sq_fin_two, show (z + (1 / 4 : ℝ) • e₀) 0 = z 0 + 1 / 4 by simp [e₀],
        show (z + (1 / 4 : ℝ) • e₀) 1 = z 1 by simp [e₀]] at hsq
      exact hornCusp2_eq_zero_of_p0_eq_zero hz_mem
        (by nlinarith [hz_mem.1, sq_nonneg (z 0), sq_nonneg (z 1)])
    · rw [h]; exact ⟨by rw [zero_add, norm_smul, Real.norm_of_nonneg (by norm_num),
        he₀_norm, mul_one], hs⟩
  · by_cases hs_half : s 0 = 1 / 2
    · refine ⟨s + (1 / 4 : ℝ) • e₀, fun hm ↦ by
        have h := hm.2.1; simp [e₀, hs_half] at h; linarith, ?_⟩
      ext z
      simp only [Set.mem_inter_iff, Metric.mem_closedBall, dist_eq_norm, Set.mem_singleton_iff]
      refine ⟨fun ⟨hz_cb, hz_fr⟩ ↦ ?_, ?_⟩
      · have hz_mem := isClosed_hornCusp2.closure_eq ▸ frontier_subset_closure hz_fr
        have hsq := (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mpr hz_cb
        rw [norm_sq_fin_two, show (z - (s + (1 / 4 : ℝ) • e₀)) 0 = z 0 - 3 / 4 by
            simp [e₀, hs_half]; ring,
          show (z - (s + (1 / 4 : ℝ) • e₀)) 1 = z 1 - s 1 by simp [e₀]] at hsq
        have hz0 : z 0 = 1 / 2 := by
          nlinarith [hz_mem.2.1, sq_nonneg (z 0 - 1 / 2), sq_nonneg (z 1 - s 1)]
        have hz1 : z 1 = s 1 := by nlinarith [hz0, sq_nonneg (z 1 - s 1)]
        ext i; fin_cases i <;> simp [hz0, hs_half, hz1]
      · rintro rfl; refine ⟨?_, hs⟩
        rw [show z - (z + (1 / 4 : ℝ) • e₀) = -((1 / 4 : ℝ) • e₀) by abel, norm_neg,
          norm_smul, Real.norm_of_nonneg (by norm_num), he₀_norm, mul_one]
    · have harc : ‖s - e₁‖ = 1 ∨ ‖s + e₁‖ = 1 := by
        by_contra! hne
        exact hs_not_U ⟨lt_of_le_of_ne hs_mem.1 (Ne.symm hs0), lt_of_le_of_ne hs_mem.2.1 hs_half,
          (hornCusp2_abs_p1_le hs_mem).trans_lt (by norm_num),
          lt_of_le_of_ne hs_mem.2.2.2.1 hne.1.symm, lt_of_le_of_ne hs_mem.2.2.2.2 hne.2.symm⟩
      rcases harc with hup_eq | hdn_eq
      · exact harc_touch hup_eq fun _ hz ↦ hz.2.2.2.1
      · exact harc_touch (c := -e₁) (by rwa [sub_neg_eq_add]) fun _ hz ↦ by
          rw [sub_neg_eq_add]; exact hz.2.2.2.2

private lemma not_isStandardWith_volume_hornCusp2 : ¬ IsStandardWith hornCusp2 volume := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁, PiLp.norm_single]
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ hornCusp2 := by
    refine ⟨le_rfl, by norm_num, by simp, ?_, ?_⟩ <;> simp [e₁, he₁_norm]
  intro hstd
  rcases isStandardWith_iff.mp hstd with ⟨_, lam, hlam, δ, hδ, hbound⟩
  set ε : ℝ := min lam (min (1 / 2) (δ / 4))
  have hε_pos : 0 < ε := lt_min hlam (lt_min (by norm_num) (by positivity))
  have hε_lam : ε ≤ lam := min_le_left _ _
  have hε_half : ε ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hε_δ : ε ≤ δ / 4 := (min_le_right _ _).trans (min_le_right _ _)
  let N : ℕ := ⌊1 / ε⌋₊ + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hN_gt : 1 / ε < (N : ℝ) := by
    dsimp [N]; rw [Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one _
  have hN_le : (N : ℝ) ≤ 2 / ε := by
    have hfl : (⌊1 / ε⌋₊ : ℝ) ≤ 1 / ε := Nat.floor_le (by positivity)
    have h1_le : 1 ≤ 1 / ε := by rw [one_le_div hε_pos]; linarith
    have htwo : 1 / ε + 1 / ε = 2 / ε := by ring
    dsimp [N]; rw [Nat.cast_add, Nat.cast_one]; linarith
  have hstep_lt : ε / (N : ℝ) < ε ^ 2 := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hN_pos)]
    have hmul := mul_lt_mul_of_pos_left hN_gt (sq_pos_of_pos hε_pos)
    have hsimp : ε ^ 2 * (1 / ε) = ε := by field_simp [hε_pos.ne']
    linarith
  let c : ℕ → EuclideanSpace ℝ (Fin 2) := fun j ↦ (((j : ℝ) + 1 / 2) * (ε / (N : ℝ))) • e₀
  have hcover : Metric.closedBall 0 ε ∩ hornCusp2 ⊆
      ⋃ j ∈ Finset.range N, Metric.closedBall (c j) (ε ^ 2) := by
    intro z ⟨hz_cb, hzS⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hz_cb
    have hz_nsq : z 0 ^ 2 + z 1 ^ 2 ≤ ε ^ 2 := by
      rw [← norm_sq_fin_two]; exact (sq_le_sq₀ (norm_nonneg _) hε_pos.le).mpr hz_cb
    have hz1_le : |z 1| ≤ ε ^ 2 / 2 := by linarith [hornCusp2_quad_bound hzS, hz_nsq]
    have hz0_le : z 0 ≤ ε :=
      (sq_le_sq₀ hzS.1 hε_pos.le).mp (by nlinarith [hz_nsq, sq_nonneg (z 1)])
    have hstep_pos : 0 < ε / (N : ℝ) := div_pos hε_pos (Nat.cast_pos.mpr hN_pos)
    set q_val : ℝ := z 0 / (ε / (N : ℝ))
    let j : ℕ := min (N - 1) ⌊q_val⌋₊
    have hj_mem : j ∈ Finset.range N :=
      Finset.mem_range.mpr (lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hN_pos zero_lt_one))
    refine Set.mem_iUnion₂.mpr ⟨j, hj_mem, ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [norm_sq_fin_two, show (z - c j) 0 = z 0 - ((j : ℝ) + 1 / 2) * (ε / (N : ℝ)) by simp [c, e₀],
      show (z - c j) 1 = z 1 by simp [c, e₀]]
    have hj_abs : |z 0 - ((j : ℝ) + 1 / 2) * (ε / (N : ℝ))| ≤ ε / (2 * (N : ℝ)) := by
      have hq_nn : 0 ≤ q_val := div_nonneg hzS.1 hstep_pos.le
      have hq_le_N : q_val ≤ N := by
        dsimp [q_val]; rw [div_div_eq_mul_div, div_le_iff₀ hε_pos, mul_comm (N : ℝ) ε]
        exact mul_le_mul_of_nonneg_right hz0_le (Nat.cast_nonneg N)
      have hj_bounds : (j : ℝ) ≤ q_val ∧ q_val ≤ (j : ℝ) + 1 := by
        by_cases hltN : ⌊q_val⌋₊ < N
        · rw [show j = ⌊q_val⌋₊ from min_eq_right (Nat.le_sub_one_of_lt hltN)]
          exact ⟨Nat.floor_le hq_nn, (Nat.lt_floor_add_one q_val).le⟩
        · push Not at hltN
          rw [show j = N - 1 from min_eq_left (by omega), Nat.cast_sub hN_pos, Nat.cast_one]
          have hgeN : (N : ℝ) ≤ q_val := (Nat.cast_le.mpr hltN).trans (Nat.floor_le hq_nn)
          exact ⟨by linarith, by linarith⟩
      have hdiff : |q_val - ((j : ℝ) + 1 / 2)| ≤ 1 / 2 :=
        abs_le.mpr ⟨by linarith [hj_bounds.1], by linarith [hj_bounds.2]⟩
      have hz0_eq : z 0 = q_val * (ε / (N : ℝ)) := (div_mul_cancel₀ _ hstep_pos.ne').symm
      rw [hz0_eq, show q_val * (ε / (N : ℝ)) - ((j : ℝ) + 1 / 2) * (ε / (N : ℝ)) =
        (q_val - ((j : ℝ) + 1 / 2)) * (ε / (N : ℝ)) by ring, abs_mul, abs_of_pos hstep_pos]
      exact (mul_le_mul_of_nonneg_right hdiff hstep_pos.le).trans_eq (by ring)
    have hd0_lt : |z 0 - ((j : ℝ) + 1 / 2) * (ε / (N : ℝ))| ≤ ε ^ 2 / 2 := by
      linarith [show ε / (2 * (N : ℝ)) = (ε / (N : ℝ)) / 2 by ring]
    have hs0 := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hd0_lt
    have hs1 := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hz1_le
    rw [sq_abs] at hs0 hs1
    nlinarith [sq_pos_of_pos hε_pos]
  have hvol_le : volume (Metric.closedBall 0 ε ∩ hornCusp2) ≤
      ENNReal.ofReal ((2 * ε) * (ε ^ 2 * unitBallVol 2)) := by
    calc volume (Metric.closedBall 0 ε ∩ hornCusp2)
      _ ≤ volume (⋃ j ∈ Finset.range N, Metric.closedBall (c j) (ε ^ 2)) := measure_mono hcover
      _ ≤ ∑ j ∈ Finset.range N, volume (Metric.closedBall (c j) (ε ^ 2)) :=
            measure_biUnion_finset_le (Finset.range N) _
      _ = (N : ℝ≥0∞) * ENNReal.ofReal ((ε ^ 2) ^ 2 * unitBallVol 2) := by
            simp_rw [volume_closedBall_euclidean _ (sq_nonneg ε), Finset.sum_const,
              Finset.card_range, nsmul_eq_mul]
      _ = ENNReal.ofReal ((N : ℝ) * ((ε ^ 2) ^ 2 * unitBallVol 2)) := by
            rw [← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
      _ ≤ ENNReal.ofReal ((2 / ε) * ((ε ^ 2) ^ 2 * unitBallVol 2)) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hN_le
              (mul_nonneg (sq_nonneg _) (unitBallVol_pos 2).le))
      _ = ENNReal.ofReal ((2 * ε) * (ε ^ 2 * unitBallVol 2)) := by
            congr 1; field_simp [hε_pos.ne']
  have hstd_0 := hbound 0 h0_mem ε hε_pos hε_lam
  rw [volume_closedBall_euclidean 0 hε_pos.le, ← ENNReal.ofReal_mul hδ.le] at hstd_0
  have hreal_cmp := (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (by positivity) (mul_nonneg (sq_nonneg ε) (unitBallVol_pos 2).le))).mp
    (hstd_0.trans hvol_le)
  have hvol_pos : 0 < ε ^ 2 * unitBallVol 2 := mul_pos (sq_pos_of_pos hε_pos) (unitBallVol_pos 2)
  linarith [le_of_mul_le_mul_right hreal_cmp hvol_pos, hδ, hε_δ]

/-- Figure 1(c) planar cusp witness: there exists a compact, nonempty, regular-closed set
$S \subseteq \mathbb{R}^2$ (`closure (interior S) = S`) satisfying `IsOutsideRolling S (1 / 4)`
that fails `IsStandardWith S volume` due to a quadratic outward horn cusp at the origin. -/
theorem exists_isOutsideRolling_regularClosed_not_isStandardWith_volume :
    ∃ S : Set (EuclideanSpace ℝ (Fin 2)),
      IsCompact S ∧ S.Nonempty ∧ closure (interior S) = S ∧
        IsOutsideRolling S (1 / 4) ∧ ¬ IsStandardWith S volume := by
  have he₁_norm : ‖(EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    simp [PiLp.norm_single]
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ hornCusp2 := by
    refine ⟨le_rfl, by norm_num, by simp, ?_, ?_⟩ <;> simp [he₁_norm]
  exact ⟨hornCusp2, isCompact_hornCusp2, ⟨0, h0_mem⟩, closure_interior_hornCusp2,
    isOutsideRolling_hornCusp2, not_isStandardWith_volume_hornCusp2⟩

end PlanarStandardnessWitnesses

end Papers.arxiv_2306_16295
