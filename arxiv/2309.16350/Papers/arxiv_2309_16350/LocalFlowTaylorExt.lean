module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Manfredini, Stefano Pagliarani,
   Sergio Polidoro, "Intrinsic H\"older spaces for fractional kinetic operators",
   arXiv:2309.16350 (v2), https://arxiv.org/abs/2309.16350, DOI:
   https://doi.org/10.1007/s00028-025-01062-0. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_16350.LocalFlowTaylor
public import Papers.arxiv_2309_16350.IntrinsicTaylorCore

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Compactness.Compact

/-!
# Local Velocity Calculus, Linearity, and Directional Taylor Bounds

Asymmetric 2D Clairaut theorem (`clairaut_2d_ball`), Fréchet differentiability on open subsets of
$\mathbb{R}^d$ (`hasFDerivAt_vecSpace_open`), linearity of $Z_{B, w}$ in $w$
(`ZBDeriv_eq_sum_ZBiDeriv`), iterated local velocity regularity (`localIterZBiDeriv_*`,
`localIterZBDeriv_*`), and local directional velocity Taylor remainder bounds
(`abs_sub_taylorZBi_le`, `abs_expZB_vec_sub_sum_le`, `abs_sub_taylorZBDir_le`) from Section 5 of
`arXiv:2309.16350v2` under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_16350

open Finset Filter KineticTransport Metric Set Topology
open scoped NNReal

variable {d : ℕ}

/-! ### 1. Open-Ball 2D Clairaut, Open-Domain Fréchet Criterion, and $Z_{B, w}$ Linearity -/

private lemma exists_mvt_ball {g g' : ℝ → ℝ} {R t : ℝ} (ht : t ≠ 0) (htR : |t| < R)
    (hg : ∀ r, |r| < R → HasDerivAt g (g' r) r) :
    ∃ r : ℝ, |r| < |t| ∧ g t - g 0 = t * g' r := by
  have hmem : ∀ s ∈ Set.uIcc 0 t, |s| < R := fun s hs ↦ by
    rcases Set.mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have : |s| ≤ |t| := by rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]; exact h2
      exact this.trans_lt htR
    · have : |s| ≤ |t| := by rw [abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]; linarith
      exact this.trans_lt htR
  rcases lt_or_gt_of_ne ht with hneg | hpos
  · obtain ⟨r, hr, heq⟩ := exists_hasDerivAt_eq_slope g g' hneg
      (fun s hs ↦ (hg s (hmem s (Set.Icc_subset_uIcc' hs))).continuousAt.continuousWithinAt)
      (fun s hs ↦ hg s (hmem s (Set.Icc_subset_uIcc' (Set.Ioo_subset_Icc_self hs))))
    refine ⟨r, by rw [abs_of_neg hr.2, abs_of_neg hneg]; linarith [hr.1], ?_⟩
    have := (div_eq_iff (sub_ne_zero.mpr ht.symm)).mp heq.symm; linarith
  · obtain ⟨r, hr, heq⟩ := exists_hasDerivAt_eq_slope g g' hpos
      (fun s hs ↦ (hg s (hmem s (Set.Icc_subset_uIcc hs))).continuousAt.continuousWithinAt)
      (fun s hs ↦ hg s (hmem s (Set.Icc_subset_uIcc (Set.Ioo_subset_Icc_self hs))))
    refine ⟨r, by rw [abs_of_pos hr.1, abs_of_pos hpos]; exact hr.2, ?_⟩
    have := (div_eq_iff (sub_ne_zero.mpr ht)).mp heq.symm; linarith

/-- Asymmetric 2D Schwarz/Clairaut mixed-derivative theorem at `(0, 0)` on a square `(-R, R)²`. -/
theorem clairaut_2d_ball {φ φs φt ψ : ℝ → ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hφt : ∀ s t : ℝ, |s| < R → |t| < R → HasDerivAt (fun r ↦ φ s r) (φt s t) t)
    (hφs : ∀ t : ℝ, |t| < R → HasDerivAt (fun r ↦ φ r t) (φs 0 t) 0)
    (hψ : ∀ s t : ℝ, |s| < R → |t| < R → HasDerivAt (fun r ↦ φt r t) (ψ s t) s)
    (hψ_cont : ContinuousAt (fun p : ℝ × ℝ ↦ ψ p.1 p.2) (0, 0)) :
    HasDerivAt (fun t ↦ φs 0 t) (ψ 0 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.mp hψ_cont (ε / 2) (by positivity)
  refine ⟨min R δ, lt_min hR hδ, fun k hk0 hk_lt ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at hk_lt
  have hk_ne : k ≠ 0 := by simpa using hk0
  have hkR : |k| < R := lt_of_lt_of_le hk_lt (min_le_left _ _)
  have hkδ : |k| < δ := lt_of_lt_of_le hk_lt (min_le_right _ _)
  have hrect : ∀ h : ℝ, h ≠ 0 → |h| < min R δ →
      |((φ h k - φ 0 k) / h - (φ h 0 - φ 0 0) / h) / k - ψ 0 0| < ε / 2 := by
    intro h hh_ne hh_lt
    have hhR : |h| < R := lt_of_lt_of_le hh_lt (min_le_left _ _)
    have hhδ : |h| < δ := lt_of_lt_of_le hh_lt (min_le_right _ _)
    obtain ⟨η, hη_lt, hη_eq⟩ := exists_mvt_ball hk_ne hkR
      (fun t htR ↦ (hφt h t hhR htR).sub (hφt 0 t (by simpa using hR) htR))
    have hηR : |η| < R := hη_lt.trans hkR
    obtain ⟨ξ, hξ_lt, hξ_eq⟩ := exists_mvt_ball hh_ne hhR (fun s hsR ↦ hψ s η hsR hηR)
    have heq_alg : ((φ h k - φ 0 k) / h - (φ h 0 - φ 0 0) / h) / k = ψ ξ η := by
      simp only [Pi.sub_apply] at hη_eq
      have hdiv_k : (φ h k - φ 0 k - (φ h 0 - φ 0 0)) / k = φt h η - φt 0 η :=
        (div_eq_iff hk_ne).mpr (by rw [mul_comm]; exact hη_eq)
      have hdiv_h : (φt h η - φt 0 η) / h = ψ ξ η :=
        (div_eq_iff hh_ne).mpr (by rw [mul_comm]; exact hξ_eq)
      rw [show ((φ h k - φ 0 k) / h - (φ h 0 - φ 0 0) / h) / k =
          ((φ h k - φ 0 k - (φ h 0 - φ 0 0)) / k) / h by ring, hdiv_k, hdiv_h]
    rw [heq_alg]
    have hdist : dist (ξ, η) (0, 0) < δ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, max_lt_iff]
      exact ⟨hξ_lt.trans hhδ, hη_lt.trans hkδ⟩
    simpa [Real.dist_eq] using hδ_ball hdist
  have htend : Tendsto (fun h ↦ |((φ h k - φ 0 k) / h - (φ h 0 - φ 0 0) / h) / k - ψ 0 0|)
      (𝓝[≠] 0) (𝓝 (|((φs 0 k - φs 0 0) / k) - ψ 0 0|)) := by
    have h1 := hasDerivAt_iff_tendsto_slope.mp (hφs k hkR)
    have h2 := hasDerivAt_iff_tendsto_slope.mp (hφs 0 (by simpa using hR))
    rw [show slope (fun r ↦ φ r k) 0 = fun h ↦ (φ h k - φ 0 k) / h from
        funext fun h ↦ by rw [slope_def_field, sub_zero]] at h1
    rw [show slope (fun r ↦ φ r 0) 0 = fun h ↦ (φ h 0 - φ 0 0) / h from
        funext fun h ↦ by rw [slope_def_field, sub_zero]] at h2
    exact (((h1.sub h2).div_const k).sub_const (ψ 0 0)).abs
  have hev : ∀ᶠ h : ℝ in 𝓝[≠] 0,
      |((φ h k - φ 0 k) / h - (φ h 0 - φ 0 0) / h) / k - ψ 0 0| ≤ ε / 2 := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 (lt_min hR hδ)),
      self_mem_nhdsWithin] with h h1 h2
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at h1
    exact (hrect h (by simpa using h2) h1).le
  have hle := le_of_tendsto htend hev
  rw [Real.dist_eq, slope_def_field, sub_zero]; linarith

/-- Basis representation `∑ i, w_i e_i = w` on `EuclideanSpace ℝ (Fin d)`. -/
theorem sum_coordBasis_repr (w : VecSpace d) :
    ∑ i : Fin d, w.ofLp i • coordBasis i = w := by
  have hcb : ∀ i : Fin d, EuclideanSpace.basisFun (Fin d) ℝ i = coordBasis i := fun i ↦ by
    ext j; simp
  simpa [hcb] using (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr w

/-- Unit Euclidean norm of the `i`-th coordinate basis vector `coordBasis i`. -/
theorem norm_coordBasis (i : Fin d) : ‖coordBasis i‖ = 1 := by
  rw [EuclideanSpace.norm_eq]; simp

/-- $\ell^1$-to-$\ell^2$ Cauchy–Schwarz bound $\sum_i |v_i| \le \sqrt{d} \|v\|$ on
`VecSpace d`. -/
theorem sum_abs_ofLp_le_sqrt_mul_norm (v : VecSpace d) :
    ∑ i : Fin d, |v.ofLp i| ≤ Real.sqrt d * ‖v‖ := by
  have hsq := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin d))
    (fun i ↦ |v.ofLp i|) (fun _ ↦ (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, sq_abs] at hsq
  rw [← EuclideanSpace.real_norm_sq_eq v, Real.sqrt_sq (norm_nonneg v)] at hsq
  linarith

private lemma continuous_sum_abs_ofLp (d : ℕ) :
    Continuous fun h : VecSpace d ↦ ∑ j : Fin d, |h.ofLp j| := by
  suffices h : ∀ s : Finset (Fin d), Continuous fun h : VecSpace d ↦ ∑ j ∈ s, |h.ofLp j| from
    h Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    rw [show (fun h : VecSpace d ↦ ∑ j ∈ insert a s, |h.ofLp j|) =
      (fun h ↦ |h.ofLp a|) + (fun h ↦ ∑ j ∈ s, |h.ofLp j|) from
        funext fun h ↦ Finset.sum_insert ha]
    exact (Continuous.abs ((continuous_apply a).comp (PiLp.continuous_ofLp 2 _))).add ih

/-- Continuous directional partial derivatives on an open subset of `VecSpace d` imply total
Fréchet differentiability on `U`. -/
theorem hasFDerivAt_vecSpace_open {U : Set (VecSpace d)} (hU : IsOpen U) {g : VecSpace d → ℝ}
    {gi : Fin d → VecSpace d → ℝ}
    (hder : ∀ (i : Fin d) (x : VecSpace d), x ∈ U →
      HasDerivAt (fun s : ℝ ↦ g (x + s • coordBasis i)) (gi i x) 0)
    (hcont : ∀ i : Fin d, ContinuousOn (gi i) U) {x : VecSpace d} (hx : x ∈ U) :
    HasFDerivAt g
      (∑ i : Fin d, (gi i x) • (EuclideanSpace.proj i : VecSpace d →L[ℝ] ℝ)) x := by
  obtain ⟨R, hR, hR_sub⟩ := Metric.isOpen_iff.mp hU x hx
  have hg_dir : ∀ (i : Fin d) (w : VecSpace d) (r : ℝ),
      w + r • coordBasis i ∈ U →
      HasDerivAt (fun s : ℝ ↦ g (w + s • coordBasis i)) (gi i (w + r • coordBasis i)) r := by
    intro i w r hmem
    have hd : HasDerivAt (fun s : ℝ ↦ (-r) + s) 1 r := by
      simpa using (hasDerivAt_id r).const_add (-r)
    have h0 : HasDerivAt (fun u ↦ g (w + r • coordBasis i + u • coordBasis i))
        (gi i (w + r • coordBasis i)) ((-r) + r) := by
      rw [neg_add_cancel]; exact hder i _ hmem
    exact (h0.comp r hd).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
      simp only [Function.comp_def, add_assoc, ← add_smul, add_neg_cancel_left]) |>.congr_deriv
      (mul_one _)
  have hmvt : ∀ (s : Finset (Fin d)) (v₀ h : VecSpace d),
      ‖v₀ - x‖ + ∑ j ∈ s, |h.ofLp j| < R →
      ∃ pt : Fin d → VecSpace d,
        (∀ i ∈ s, ‖pt i - v₀‖ ≤ ∑ j ∈ s, |h.ofLp j|) ∧
        g (v₀ + ∑ i ∈ s, h.ofLp i • coordBasis i) - g v₀ =
          ∑ i ∈ s, h.ofLp i * gi i (pt i) := by
    intro s; induction s using Finset.induction_on with
    | empty => intro v₀ h _; exact ⟨fun _ ↦ v₀, by simp, by simp⟩
    | insert a s ha ihs =>
      intro v₀ h hrad
      rw [Finset.sum_insert ha] at hrad
      have hrad' : ‖(v₀ + h.ofLp a • coordBasis a) - x‖ + ∑ j ∈ s, |h.ofLp j| < R := by
        have htri : ‖(v₀ + h.ofLp a • coordBasis a) - x‖ ≤ ‖v₀ - x‖ + |h.ofLp a| := by
          rw [show v₀ + h.ofLp a • coordBasis a - x = (v₀ - x) + h.ofLp a • coordBasis a by abel]
          exact (norm_add_le _ _).trans (by
            rw [norm_smul, Real.norm_eq_abs, norm_coordBasis, mul_one])
        linarith
      obtain ⟨pt', hpt', hsum'⟩ := ihs (v₀ + h.ofLp a • coordBasis a) h hrad'
      by_cases hha : h.ofLp a = 0
      · refine ⟨fun i ↦ if i = a then v₀ else pt' i, fun i hi ↦ ?_, ?_⟩
        · rcases Finset.mem_insert.mp hi with rfl | his
          · simp only [↓reduceIte, sub_self, norm_zero]
            exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
          · have hne : i ≠ a := fun hia ↦ ha (hia ▸ his)
            simp only [hne, ↓reduceIte, hha, zero_smul, add_zero] at hpt' ⊢
            rw [Finset.sum_insert ha]
            exact (hpt' i his).trans (le_add_of_nonneg_left (abs_nonneg _))
        · simp only [hha, zero_smul, add_zero] at hsum'
          rw [Finset.sum_insert ha, Finset.sum_insert ha, hha, zero_smul, zero_add,
            zero_mul, zero_add, hsum']
          refine Finset.sum_congr rfl fun i his ↦ ?_
          have hne : i ≠ a := fun hia ↦ ha (hia ▸ his); simp [hne]
      · have hseg_mem : ∀ r ∈ Set.uIcc 0 (h.ofLp a), v₀ + r • coordBasis a ∈ U := by
          intro r hr; refine hR_sub (Metric.mem_ball.mpr ?_)
          rw [dist_eq_norm, show v₀ + r • coordBasis a - x =
            (v₀ - x) + r • coordBasis a by abel]
          have hsum_nn : 0 ≤ ∑ j ∈ s, |h.ofLp j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
          have hr_le : |r| ≤ |h.ofLp a| := by
            rcases Set.mem_uIcc.mp hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]; exact h2
            · rw [abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]; linarith
          calc ‖(v₀ - x) + r • coordBasis a‖
            _ ≤ ‖v₀ - x‖ + |r| := (norm_add_le _ _).trans (by
                rw [norm_smul, Real.norm_eq_abs, norm_coordBasis, mul_one])
            _ ≤ ‖v₀ - x‖ + |h.ofLp a| := add_le_add le_rfl hr_le
            _ < R := by linarith
        have hslope : ∃ ra, |ra| ≤ |h.ofLp a| ∧ g (v₀ + h.ofLp a • coordBasis a) - g v₀ =
            h.ofLp a * gi a (v₀ + ra • coordBasis a) := by
          rcases lt_or_gt_of_ne hha with hneg | hpos
          · obtain ⟨ra, hmem, heq⟩ := exists_hasDerivAt_eq_slope
              (fun r ↦ g (v₀ + r • coordBasis a)) (fun r ↦ gi a (v₀ + r • coordBasis a)) hneg
              (fun r hr ↦ (hg_dir a v₀ r (hseg_mem r (Set.Icc_subset_uIcc' hr))).continuousAt
                |>.continuousWithinAt)
              (fun r hr ↦ hg_dir a v₀ r
                (hseg_mem r (Set.Icc_subset_uIcc' (Set.Ioo_subset_Icc_self hr))))
            simp only [zero_smul, add_zero, zero_sub] at heq
            exact ⟨ra, by rw [abs_of_neg hmem.2, abs_of_neg hneg]; linarith [hmem.1],
              by have := (div_eq_iff (neg_ne_zero.mpr hha)).mp heq.symm; linarith⟩
          · obtain ⟨ra, hmem, heq⟩ := exists_hasDerivAt_eq_slope
              (fun r ↦ g (v₀ + r • coordBasis a)) (fun r ↦ gi a (v₀ + r • coordBasis a)) hpos
              (fun r hr ↦ (hg_dir a v₀ r (hseg_mem r (Set.Icc_subset_uIcc hr))).continuousAt
                |>.continuousWithinAt)
              (fun r hr ↦ hg_dir a v₀ r
                (hseg_mem r (Set.Icc_subset_uIcc (Set.Ioo_subset_Icc_self hr))))
            simp only [zero_smul, add_zero, sub_zero] at heq
            exact ⟨ra, by rw [abs_of_pos hmem.1, abs_of_pos hpos]; exact hmem.2.le,
              ((div_eq_iff hha).mp heq.symm).trans (mul_comm _ _)⟩
        obtain ⟨ra, hra_abs, ha_slope⟩ := hslope
        let pt : Fin d → VecSpace d := fun i ↦ if i = a then v₀ + ra • coordBasis a else pt' i
        refine ⟨pt, fun i hi ↦ ?_, ?_⟩
        · rcases Finset.mem_insert.mp hi with rfl | his
          · simp only [pt, ↓reduceIte, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
              norm_coordBasis, mul_one]
            rw [Finset.sum_insert ha]
            exact hra_abs.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
          · have hne : i ≠ a := fun hia ↦ ha (hia ▸ his)
            simp only [pt, hne, ↓reduceIte]; rw [Finset.sum_insert ha]
            calc ‖pt' i - v₀‖
              _ = ‖(pt' i - (v₀ + h.ofLp a • coordBasis a)) + h.ofLp a • coordBasis a‖ := by
                congr 1; abel
              _ ≤ ‖pt' i - (v₀ + h.ofLp a • coordBasis a)‖ + ‖h.ofLp a • coordBasis a‖ :=
                norm_add_le _ _
              _ ≤ (∑ j ∈ s, |h.ofLp j|) + |h.ofLp a| := by
                rw [norm_smul, Real.norm_eq_abs, norm_coordBasis, mul_one]
                exact add_le_add (hpt' i his) le_rfl
              _ = |h.ofLp a| + ∑ j ∈ s, |h.ofLp j| := add_comm _ _
        · rw [Finset.sum_insert ha, Finset.sum_insert ha, ← add_assoc]
          have hsplit : g (v₀ + h.ofLp a • coordBasis a + ∑ i ∈ s, h.ofLp i • coordBasis i) -
                g v₀ =
              (g (v₀ + h.ofLp a • coordBasis a + ∑ i ∈ s, h.ofLp i • coordBasis i) -
                g (v₀ + h.ofLp a • coordBasis a)) +
              (g (v₀ + h.ofLp a • coordBasis a) - g v₀) := by ring
          rw [hsplit, hsum', ha_slope, add_comm]; simp only [pt, ↓reduceIte]; congr 1
          refine Finset.sum_congr rfl fun i his ↦ ?_
          have hne : i ≠ a := fun hia ↦ ha (hia ▸ his); simp [hne]
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro c hc
  have hcont_i : ∀ i : Fin d,
      ∀ᶠ h : VecSpace d in 𝓝 0,
        ∀ w : VecSpace d, ‖w - x‖ ≤ 2 * ∑ j : Fin d, |h.ofLp j| →
          |gi i w - gi i x| ≤ c / ((d : ℝ) + 1) := fun i ↦ by
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.mp ((hcont i).continuousAt (hU.mem_nhds hx))
      (c / ((d : ℝ) + 1)) (by positivity)
    have hsum_tend : Tendsto (fun h : VecSpace d ↦ 2 * ∑ j : Fin d, |h.ofLp j|) (𝓝 0) (𝓝 0) := by
      have h0 : (2 : ℝ) * ∑ j : Fin d, |(0 : VecSpace d).ofLp j| = 0 := by simp
      rw [← h0]; exact (continuous_const.mul (continuous_sum_abs_ofLp d)).tendsto 0
    filter_upwards [hsum_tend (Metric.ball_mem_nhds 0 hδ)] with h hh w hw
    rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg
      (mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))] at hh
    exact (hδ_ball (lt_of_le_of_lt hw hh)).le
  have hrad_ev : ∀ᶠ h : VecSpace d in 𝓝 0, ∑ j : Fin d, |h.ofLp j| < R := by
    have hsum_tend : Tendsto (fun h : VecSpace d ↦ ∑ j : Fin d, |h.ofLp j|) (𝓝 0) (𝓝 0) := by
      have h0 : ∑ j : Fin d, |(0 : VecSpace d).ofLp j| = 0 := by simp
      rw [← h0]; exact (continuous_sum_abs_ofLp d).tendsto 0
    filter_upwards [hsum_tend (Metric.ball_mem_nhds 0 hR)] with h hh
    rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)] at hh
    exact hh
  filter_upwards [eventually_all.mpr hcont_i, hrad_ev] with h hh hhrad
  obtain ⟨pt, hpt_bd, hpt_eq⟩ := hmvt Finset.univ x h (by simpa)
  rw [sum_coordBasis_repr] at hpt_eq; rw [Real.norm_eq_abs, hpt_eq]
  simp only [sum_apply, smul_apply, PiLp.proj_apply, smul_eq_mul, mul_comm (gi _ x),
    ← Finset.sum_sub_distrib]
  calc |∑ i : Fin d, (h.ofLp i * gi i (pt i) - h.ofLp i * gi i x)|
    _ ≤ ∑ i : Fin d, ‖h‖ * (c / ((d : ℝ) + 1)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [← mul_sub, abs_mul]
      have hbd_i : ‖pt i - x‖ ≤ 2 * ∑ j : Fin d, |h.ofLp j| := by
        have hsum0 : 0 ≤ ∑ j : Fin d, |h.ofLp j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        linarith [hpt_bd i (Finset.mem_univ i)]
      exact mul_le_mul (PiLp.norm_apply_le h i) (hh i (pt i) hbd_i) (abs_nonneg _) (norm_nonneg h)
    _ ≤ c * ‖h‖ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hd_le : (d : ℝ) / ((d : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      exact ((mul_le_mul_of_nonneg_right hd_le (by positivity)).trans_eq
        (one_mul (c * ‖h‖))).trans_eq' (by ring)

/-- Directional differentiability along $Z_{B, w}$ and linearity in $w$ for $u \in C^\alpha(\Omega)$
with $\alpha > 1$ on open $\Omega$ with non-degenerate drift $B$. -/
theorem hasDerivAt_ZBDeriv_zero {B : BlockDrift d} (hB : B.NonDegenerate)
    {Ω : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω) {θ α : ℝ} (hθ : 0 < θ) (hα : 1 < α)
    {u : KolmogorovGroup B.toCLM → ℝ} (hu : InLocalIntrinsicHolder B Ω θ α u)
    (w : VecSpace d) {z : KolmogorovGroup B.toCLM} (hz : z ∈ Ω) :
    HasDerivAt (fun r : ℝ ↦ u (expZB B w r z)) (∑ i : Fin d, w.ofLp i * ZBiDeriv B i u z) 0 := by
  let U : Set (VecSpace d) :=
    {v' : VecSpace d | (⟨z.t, (z.ξ.1, v')⟩ : KolmogorovGroup B.toCLM) ∈ Ω}
  have hmk_cont : Continuous fun v' : VecSpace d ↦
      (⟨z.t, (z.ξ.1, v')⟩ : KolmogorovGroup B.toCLM) := by
    have hcomp : Continuous fun v' : VecSpace d ↦
        (homeomorphProdKolmogorovGroup B.toCLM).symm (z.t, (z.ξ.1, v')) :=
      (homeomorphProdKolmogorovGroup B.toCLM).symm.continuous.comp
        (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    simpa only [homeomorphProdKolmogorovGroup_symm_apply] using hcomp
  have hU_open : IsOpen U := hΩ.preimage hmk_cont
  obtain ⟨hdZ, hZ_reg, _, _⟩ := localStepZBi_of_one_lt hθ hα hu
  have hZ_cont : ∀ i : Fin d, ContinuousOn (fun v' ↦ ZBiDeriv B i u ⟨z.t, (z.ξ.1, v')⟩) U :=
    fun i ↦ (continuousOn_of_inLocalIntrinsicHolder hB hΩ hθ (sub_pos.mpr hα) (hZ_reg i)).comp
      hmk_cont.continuousOn fun _ hv ↦ hv
  have hfd := hasFDerivAt_vecSpace_open hU_open
    (g := fun v' : VecSpace d ↦ u ⟨z.t, (z.ξ.1, v')⟩)
    (gi := fun i v' ↦ ZBiDeriv B i u ⟨z.t, (z.ξ.1, v')⟩)
    (fun i v' hv' ↦ by simpa [expZB_def] using hdZ i ⟨z.t, (z.ξ.1, v')⟩ hv')
    hZ_cont (by simpa [U] using hz)
  have hz_eta : (⟨z.t, (z.ξ.1, z.ξ.2)⟩ : KolmogorovGroup B.toCLM) = z := by ext <;> rfl
  have hfd' : HasFDerivAt (fun v' : VecSpace d ↦ u ⟨z.t, (z.ξ.1, v')⟩)
      (∑ i : Fin d, (ZBiDeriv B i u z) •
        (EuclideanSpace.proj i : VecSpace d →L[ℝ] ℝ)) (z.ξ.2 + (0 : ℝ) • w) := by
    rw [zero_smul, add_zero, ← hz_eta]; exact hfd
  have hline : HasDerivAt (fun r : ℝ ↦ z.ξ.2 + r • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add z.ξ.2
  have hcomp := hfd'.comp_hasDerivAt 0 hline
  simp only [Function.comp_def, sum_apply, smul_apply, PiLp.proj_apply, smul_eq_mul] at hcomp
  simpa only [expZB_def, mul_comm] using hcomp

/-- Linearity $Z_{B, w} u(z) = \sum_{i=1}^d w_i Z_{B, i} u(z)$ on open $\Omega$ for
$\alpha > 1$. -/
theorem ZBDeriv_eq_sum_ZBiDeriv {B : BlockDrift d} (hB : B.NonDegenerate)
    {Ω : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω) {θ α : ℝ} (hθ : 0 < θ) (hα : 1 < α)
    {u : KolmogorovGroup B.toCLM → ℝ} (hu : InLocalIntrinsicHolder B Ω θ α u)
    (w : VecSpace d) {z : KolmogorovGroup B.toCLM} (hz : z ∈ Ω) :
    ZBDeriv B w u z = ∑ i : Fin d, w.ofLp i * ZBiDeriv B i u z := by
  rw [ZBDeriv_def]; exact (hasDerivAt_ZBDeriv_zero hB hΩ hθ hα hu w hz).deriv

/-! ### 2. Iterated Local $Z_B$-Regularity and Taylor Bounds (`abs_sub_taylorZBDir_le`) -/

private lemma localIterZBiDeriv_reg_and_norm {B : BlockDrift d}
    {Ω : Set (KolmogorovGroup B.toCLM)} {θ γ : ℝ} (hθ : 0 < θ) (hγ : 0 < γ) {n : ℕ}
    {u : KolmogorovGroup B.toCLM → ℝ} (hu : InLocalIntrinsicHolder B Ω θ ((n : ℝ) + γ) u)
    (i : Fin d) {j : ℕ} (hj : j ≤ n) :
    InLocalIntrinsicHolder B Ω θ (((n - j : ℕ) : ℝ) + γ) ((ZBiDeriv B i)^[j] u) ∧
      (∀ K, localIntrinsicHolderSeminorm B Ω K θ (((n - j : ℕ) : ℝ) + γ) ((ZBiDeriv B i)^[j] u) ≤
        localIntrinsicHolderSeminorm B Ω K θ ((n : ℝ) + γ) u) ∧
      ∀ K, localInhomogeneousNorm B Ω K θ (((n - j : ℕ) : ℝ) + γ) ((ZBiDeriv B i)^[j] u) ≤
        localInhomogeneousNorm B Ω K θ ((n : ℝ) + γ) u := by
  induction j with
  | zero =>
    simp only [Nat.sub_zero, Function.iterate_zero, id_eq]
    exact ⟨hu, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  | succ j ih =>
    have hj_lt := Nat.lt_of_succ_le hj; obtain ⟨ih_reg, ih_sem, ih_norm⟩ := ih hj_lt.le
    have hα : 1 < ((n - j : ℕ) : ℝ) + γ := by
      have : (1 : ℝ) ≤ ((n - j : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hj_lt
      linarith
    obtain ⟨_, hZ_reg, hZ_sem, hZ_norm⟩ := localStepZBi_of_one_lt hθ hα ih_reg
    have hstep_sem : ∀ K, localIntrinsicHolderSeminorm B Ω K θ (((n - j : ℕ) : ℝ) + γ - 1)
          (ZBiDeriv B i ((ZBiDeriv B i)^[j] u)) ≤
        localIntrinsicHolderSeminorm B Ω K θ (((n - j : ℕ) : ℝ) + γ) ((ZBiDeriv B i)^[j] u) :=
      fun K ↦ (Finset.single_le_sum (fun m _ ↦ localIntrinsicHolderSeminorm_nonneg B Ω K θ
        (((n - j : ℕ) : ℝ) + γ - 1) (ZBiDeriv B m _)) (Finset.mem_univ i)).trans (hZ_sem K)
    have hstep_norm : ∀ K, localInhomogeneousNorm B Ω K θ (((n - j : ℕ) : ℝ) + γ - 1)
          (ZBiDeriv B i ((ZBiDeriv B i)^[j] u)) ≤
        localInhomogeneousNorm B Ω K θ (((n - j : ℕ) : ℝ) + γ) ((ZBiDeriv B i)^[j] u) :=
      fun K ↦ (Finset.single_le_sum (fun m _ ↦ localInhomogeneousNorm_nonneg B Ω K θ
        (((n - j : ℕ) : ℝ) + γ - 1) (ZBiDeriv B m _)) (Finset.mem_univ i)).trans (hZ_norm K)
    have heq : ((n - j : ℕ) : ℝ) + γ - 1 = ((n - (j + 1) : ℕ) : ℝ) + γ := by
      rw [← Nat.sub_sub, Nat.cast_sub (Nat.sub_pos_of_lt hj_lt), Nat.cast_one]; ring
    rw [Function.iterate_succ_apply', ← heq]
    exact ⟨hZ_reg i, fun K ↦ (hstep_sem K).trans (ih_sem K),
      fun K ↦ (hstep_norm K).trans (ih_norm K)⟩

/-- Iterated local coordinate velocity regularity $Z_{B, i}^j u \in C^{n - j + \gamma}(\Omega)$
for $j \le n$. -/
theorem localIterZBiDeriv_inLocalIntrinsicHolder {B : BlockDrift d}
    {Ω : Set (KolmogorovGroup B.toCLM)} {θ γ : ℝ} (hθ : 0 < θ) (hγ : 0 < γ) {n : ℕ}
    {u : KolmogorovGroup B.toCLM → ℝ} (hu : InLocalIntrinsicHolder B Ω θ ((n : ℝ) + γ) u)
    (i : Fin d) {j : ℕ} (hj : j ≤ n) :
    InLocalIntrinsicHolder B Ω θ (((n - j : ℕ) : ℝ) + γ) ((ZBiDeriv B i)^[j] u) :=
  (localIterZBiDeriv_reg_and_norm hθ hγ hu i hj).1

/-- Iterated local coordinate velocity seminorm bound
$\|Z_{B, i}^j u\|_{C^{n - j + \gamma}(K)} \le \|u\|_{C^{n + \gamma}(K)}$ for $j \le n$. -/
theorem localIterZBiDeriv_seminorm_le {B : BlockDrift d}
    {Ω K : Set (KolmogorovGroup B.toCLM)} {θ γ : ℝ} (hθ : 0 < θ) (hγ : 0 < γ) {n : ℕ}
    {u : KolmogorovGroup B.toCLM → ℝ} (hu : InLocalIntrinsicHolder B Ω θ ((n : ℝ) + γ) u)
    (i : Fin d) {j : ℕ} (hj : j ≤ n) :
    localIntrinsicHolderSeminorm B Ω K θ (((n - j : ℕ) : ℝ) + γ) ((ZBiDeriv B i)^[j] u) ≤
      localIntrinsicHolderSeminorm B Ω K θ ((n : ℝ) + γ) u :=
  (localIterZBiDeriv_reg_and_norm hθ hγ hu i hj).2.1 K

/-- Iterated local coordinate velocity inhomogeneous norm bound
$\|Z_{B, i}^j u\|_{\widetilde{C}^{n - j + \gamma}(K)} \le \|u\|_{\widetilde{C}^{n + \gamma}(K)}$
for $j \le n$. -/
theorem localIterZBiDeriv_norm_le {B : BlockDrift d}
    {Ω K : Set (KolmogorovGroup B.toCLM)} {θ γ : ℝ} (hθ : 0 < θ) (hγ : 0 < γ) {n : ℕ}
    {u : KolmogorovGroup B.toCLM → ℝ} (hu : InLocalIntrinsicHolder B Ω θ ((n : ℝ) + γ) u)
    (i : Fin d) {j : ℕ} (hj : j ≤ n) :
    localInhomogeneousNorm B Ω K θ (((n - j : ℕ) : ℝ) + γ) ((ZBiDeriv B i)^[j] u) ≤
      localInhomogeneousNorm B Ω K θ ((n : ℝ) + γ) u :=
  (localIterZBiDeriv_reg_and_norm hθ hγ hu i hj).2.2 K

private lemma localIterZBDeriv_reg_and_norm {B : BlockDrift d} (hB : B.NonDegenerate)
    {Ω : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω) {θ γ : ℝ} (hθ : 0 < θ) (hγ : 0 < γ)
    {n : ℕ} {u : KolmogorovGroup B.toCLM → ℝ}
    (hu : InLocalIntrinsicHolder B Ω θ ((n : ℝ) + γ) u) (w : VecSpace d) {j : ℕ} (hj : j ≤ n) :
    InLocalIntrinsicHolder B Ω θ (((n - j : ℕ) : ℝ) + γ) (iterZBDeriv B w j u) ∧
      (∀ K, IsCompact K → K.Nonempty → K ⊆ Ω →
        localIntrinsicHolderSeminorm B Ω K θ (((n - j : ℕ) : ℝ) + γ) (iterZBDeriv B w j u) ≤
          (∑ i : Fin d, |w.ofLp i|) ^ j *
            localIntrinsicHolderSeminorm B Ω K θ ((n : ℝ) + γ) u) ∧
      ∀ K, IsCompact K → K.Nonempty → K ⊆ Ω →
        localInhomogeneousNorm B Ω K θ (((n - j : ℕ) : ℝ) + γ) (iterZBDeriv B w j u) ≤
          (∑ i : Fin d, |w.ofLp i|) ^ j *
            localInhomogeneousNorm B Ω K θ ((n : ℝ) + γ) u := by
  induction j with
  | zero =>
    rw [iterZBDeriv_zero]
    simp only [Nat.sub_zero, pow_zero, one_mul]
    exact ⟨hu, fun _ _ _ _ ↦ le_rfl, fun _ _ _ _ ↦ le_rfl⟩
  | succ j ih =>
    have hj_lt := Nat.lt_of_succ_le hj; obtain ⟨hcur, ih_sem, ih_norm⟩ := ih hj_lt.le
    have hge : (1 : ℝ) ≤ ((n - j : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hj_lt
    have hα : 1 < ((n - j : ℕ) : ℝ) + γ := by linarith
    obtain ⟨_, hZ, hZsum, hZnorm⟩ := localStepZBi_of_one_lt hθ hα hcur
    have hZ_eq : Set.EqOn (ZBDeriv B w (iterZBDeriv B w j u))
        (∑ i : Fin d, w.ofLp i • ZBiDeriv B i (iterZBDeriv B w j u)) Ω := fun z hz ↦ by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact ZBDeriv_eq_sum_ZBiDeriv hB hΩ hθ hα hcur w hz
    have hsum_le : ∀ s : Finset (Fin d),
        InLocalIntrinsicHolder B Ω θ (((n - j : ℕ) : ℝ) + γ - 1)
          (∑ i ∈ s, w.ofLp i • ZBiDeriv B i (iterZBDeriv B w j u)) ∧
        ∀ K, IsCompact K → K.Nonempty → K ⊆ Ω →
          localIntrinsicHolderSeminorm B Ω K θ (((n - j : ℕ) : ℝ) + γ - 1)
            (∑ i ∈ s, w.ofLp i • ZBiDeriv B i (iterZBDeriv B w j u)) ≤
          (∑ i ∈ s, |w.ofLp i|) *
            localIntrinsicHolderSeminorm B Ω K θ (((n - j : ℕ) : ℝ) + γ)
              (iterZBDeriv B w j u) ∧
          localInhomogeneousNorm B Ω K θ (((n - j : ℕ) : ℝ) + γ - 1)
            (∑ i ∈ s, w.ofLp i • ZBiDeriv B i (iterZBDeriv B w j u)) ≤
          (∑ i ∈ s, |w.ofLp i|) *
            localInhomogeneousNorm B Ω K θ (((n - j : ℕ) : ℝ) + γ)
              (iterZBDeriv B w j u) := by
      intro s; induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty, zero_mul]
        have h0 := inLocalIntrinsicHolder_zero B Ω hθ
          (by linarith : 0 < ((n - j : ℕ) : ℝ) + γ - 1)
        exact ⟨h0.1, fun K _ _ _ ↦ ⟨(h0.2 K).1.le, (h0.2 K).2.le⟩⟩
      | insert a s ha ihs =>
        simp only [Finset.sum_insert ha, add_mul]
        have ha_reg := inLocalIntrinsicHolder_smul hΩ (w.ofLp a) (hZ a)
        refine ⟨inLocalIntrinsicHolder_add hΩ ha_reg ihs.1, fun K hK hKne hKΩ ↦ ?_⟩
        have h1 := localIntrinsicHolderSeminorm_add_le hΩ hK hKne hKΩ ha_reg ihs.1
        rw [localIntrinsicHolderSeminorm_smul hΩ hK hKne hKΩ (w.ofLp a) (hZ a)] at h1
        have h2 := (Finset.single_le_sum (fun m _ ↦ localIntrinsicHolderSeminorm_nonneg B Ω K θ
          (((n - j : ℕ) : ℝ) + γ - 1) (ZBiDeriv B m _)) (Finset.mem_univ a)).trans (hZsum K)
        have h3 := (ihs.2 K hK hKne hKΩ).1
        have h1n := localInhomogeneousNorm_add_le hB hΩ hK hKne hKΩ ha_reg ihs.1
        rw [localInhomogeneousNorm_smul hB hΩ hK hKne hKΩ (w.ofLp a) (hZ a)] at h1n
        have h2n := (Finset.single_le_sum (fun m _ ↦ localInhomogeneousNorm_nonneg B Ω K θ
          (((n - j : ℕ) : ℝ) + γ - 1) (ZBiDeriv B m _)) (Finset.mem_univ a)).trans (hZnorm K)
        have h3n := (ihs.2 K hK hKne hKΩ).2
        exact ⟨by nlinarith [abs_nonneg (w.ofLp a)], by nlinarith [abs_nonneg (w.ofLp a)]⟩
    have heq : ((n - j : ℕ) : ℝ) + γ - 1 = ((n - (j + 1) : ℕ) : ℝ) + γ := by
      rw [← Nat.sub_sub, Nat.cast_sub (Nat.sub_pos_of_lt hj_lt), Nat.cast_one]; ring
    have hrem_pos : 0 < ((n - (j + 1) : ℕ) : ℝ) + γ := by positivity
    rw [iterZBDeriv_succ, ← heq]
    refine ⟨(inLocalIntrinsicHolder_congrOn hΩ hZ_eq).mpr (hsum_le Finset.univ).1,
      fun K hK hKne hKΩ ↦ ?_, fun K hK hKne hKΩ ↦ ?_⟩
    · rw [localIntrinsicHolderSeminorm_congrOn hΩ hKΩ hθ (heq ▸ hrem_pos) hZ_eq, pow_succ']
      exact ((hsum_le Finset.univ).2 K hK hKne hKΩ).1.trans
        (mul_le_mul_of_nonneg_left (ih_sem K hK hKne hKΩ)
          (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)) |>.trans_eq (by ring)
    · rw [localInhomogeneousNorm_congrOn hΩ hKΩ hθ (heq ▸ hrem_pos) hZ_eq, pow_succ']
      exact ((hsum_le Finset.univ).2 K hK hKne hKΩ).2.trans
        (mul_le_mul_of_nonneg_left (ih_norm K hK hKne hKΩ)
          (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)) |>.trans_eq (by ring)

/-- Iterated local directional velocity regularity $Z_{B, w}^j u \in C^{n - j + \gamma}(\Omega)$
for $j \le n$. -/
theorem localIterZBDeriv_inLocalIntrinsicHolder {B : BlockDrift d} (hB : B.NonDegenerate)
    {Ω : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω) {θ γ : ℝ} (hθ : 0 < θ) (hγ : 0 < γ)
    {n : ℕ} {u : KolmogorovGroup B.toCLM → ℝ}
    (hu : InLocalIntrinsicHolder B Ω θ ((n : ℝ) + γ) u) (w : VecSpace d) {j : ℕ} (hj : j ≤ n) :
    InLocalIntrinsicHolder B Ω θ (((n - j : ℕ) : ℝ) + γ) (iterZBDeriv B w j u) :=
  (localIterZBDeriv_reg_and_norm hB hΩ hθ hγ hu w hj).1

/-- Iterated local directional velocity seminorm bound
$\|Z_{B, w}^j u\|_{C^{n - j + \gamma}(K)} \le (\sum_i |w_i|)^j \|u\|_{C^{n + \gamma}(K)}$
for $j \le n$. -/
theorem localIterZBDeriv_seminorm_le {B : BlockDrift d} (hB : B.NonDegenerate)
    {Ω K : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω) (hK : IsCompact K) (hKne : K.Nonempty)
    (hKΩ : K ⊆ Ω) {θ γ : ℝ} (hθ : 0 < θ) (hγ : 0 < γ) {n : ℕ}
    {u : KolmogorovGroup B.toCLM → ℝ} (hu : InLocalIntrinsicHolder B Ω θ ((n : ℝ) + γ) u)
    (w : VecSpace d) {j : ℕ} (hj : j ≤ n) :
    localIntrinsicHolderSeminorm B Ω K θ (((n - j : ℕ) : ℝ) + γ) (iterZBDeriv B w j u) ≤
      (∑ i : Fin d, |w.ofLp i|) ^ j * localIntrinsicHolderSeminorm B Ω K θ ((n : ℝ) + γ) u :=
  (localIterZBDeriv_reg_and_norm hB hΩ hθ hγ hu w hj).2.1 K hK hKne hKΩ

/-- Iterated local directional velocity inhomogeneous norm bound
$\|Z_{B, w}^j u\|_{\widetilde{C}^{n - j + \gamma}(K)} \le
(\sum_i |w_i|)^j \|u\|_{\widetilde{C}^{n + \gamma}(K)}$ for $j \le n$. -/
theorem localIterZBDeriv_norm_le {B : BlockDrift d} (hB : B.NonDegenerate)
    {Ω K : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω) (hK : IsCompact K) (hKne : K.Nonempty)
    (hKΩ : K ⊆ Ω) {θ γ : ℝ} (hθ : 0 < θ) (hγ : 0 < γ) {n : ℕ}
    {u : KolmogorovGroup B.toCLM → ℝ} (hu : InLocalIntrinsicHolder B Ω θ ((n : ℝ) + γ) u)
    (w : VecSpace d) {j : ℕ} (hj : j ≤ n) :
    localInhomogeneousNorm B Ω K θ (((n - j : ℕ) : ℝ) + γ) (iterZBDeriv B w j u) ≤
      (∑ i : Fin d, |w.ofLp i|) ^ j * localInhomogeneousNorm B Ω K θ ((n : ℝ) + γ) u :=
  (localIterZBDeriv_reg_and_norm hB hΩ hθ hγ hu w hj).2.2 K hK hKne hKΩ

/-- Local quantitative Taylor remainder bound along $e^{\tau Z_{B, i}}$ (`abs_sub_taylorZBi_le`). -/
theorem abs_sub_taylorZBi_le {B : BlockDrift d} {Ω K : Set (KolmogorovGroup B.toCLM)}
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hKne : K.Nonempty) (hKΩ : K ⊆ Ω) {θ γ : ℝ}
    (hθ : 0 < θ) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (n : ℕ) {u : KolmogorovGroup B.toCLM → ℝ}
    (hu : InLocalIntrinsicHolder B Ω θ ((n : ℝ) + γ) u) (i : Fin d)
    {z : KolmogorovGroup B.toCLM} (hz : z ∈ K) {τ : ℝ} (hτ : |τ| < domainExitRadius B Ω K) :
    |u (expZB B (coordBasis i) τ z) -
        ∑ k ∈ Finset.range (n + 1), (τ ^ k / (k.factorial : ℝ)) * (ZBiDeriv B i)^[k] u z| ≤
      (1 / (n.factorial : ℝ)) * localIntrinsicHolderSeminorm B Ω K θ ((n : ℝ) + γ) u *
        |τ| ^ ((n : ℝ) + γ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨hzZ0, hsemZ0, _⟩ := localHolder_base_of_le_one hθ hγ hγ1 (by simpa using hu)
    have hb := abs_expZB_sub_le_localZHolderSeminorm hK hKne hKΩ hγ (hzZ0 i) hz hτ
    have hs := (Finset.single_le_sum (fun m _ ↦ localZHolderSeminorm_nonneg B Ω K m γ u)
      (Finset.mem_univ i)).trans (hsemZ0 K)
    simpa using hb.trans (mul_le_mul_of_nonneg_right hs (by positivity))
  · obtain ⟨hzZ, hsemZ, _⟩ := localHolder_base_of_le_one hθ hγ hγ1
      (by simpa using localIterZBiDeriv_inLocalIntrinsicHolder hθ hγ hu i le_rfl)
    have hsem_n : localIntrinsicHolderSeminorm B Ω K θ γ ((ZBiDeriv B i)^[n] u) ≤
        localIntrinsicHolderSeminorm B Ω K θ ((n : ℝ) + γ) u := by
      simpa using localIterZBiDeriv_seminorm_le hθ hγ hu i le_rfl
    have hD : ∀ j < n, ∀ w ∈ Ω, HasDerivAt (fun r ↦ (ZBiDeriv B i)^[j] u
          (expZB B (coordBasis i) r w)) ((ZBiDeriv B i)^[j + 1] u w) 0 := fun j hj w hw ↦ by
      have hα : 1 < ((n - j : ℕ) : ℝ) + γ := by
        have : (1 : ℝ) ≤ ((n - j : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hj
        linarith
      rw [Function.iterate_succ_apply']
      exact (localStepZBi_of_one_lt hθ hα
        (localIterZBiDeriv_inLocalIntrinsicHolder hθ hγ hu i hj.le)).1 i w hw
    have habs_le : ∀ {s τ : ℝ}, s ∈ Set.uIcc 0 τ → |s| ≤ |τ| := fun {s τ} hs ↦ by
      rcases Set.mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]; exact h2
      · rw [abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]; linarith
    obtain ⟨δ, hδ, hrem⟩ := localFlow_lagrange_remainder
      (seq := fun k ↦ (ZBiDeriv B i)^[k] u) hΩ (expZB_zero B _) (expZB_add B _)
      ((continuous_expZB B _).comp (continuous_id.prodMk continuous_const)) hn hD fun s hs ↦
        expZB_mem_of_lt_domainExitRadius hz i (lt_of_le_of_lt (habs_le hs) hτ)
    simp only [Function.iterate_zero, id_eq] at hrem
    rw [hrem, abs_mul, abs_div, abs_pow, Nat.abs_cast]
    have h2 : |δ * τ| ^ γ ≤ |τ| ^ γ := by
      rw [abs_mul, abs_of_pos hδ.1]
      exact Real.rpow_le_rpow (mul_nonneg hδ.1.le (abs_nonneg τ))
        (mul_le_of_le_one_left (abs_nonneg τ) hδ.2.le) hγ.le
    have hδτ : |δ * τ| < domainExitRadius B Ω K := by
      rw [abs_mul, abs_of_pos hδ.1]
      exact (mul_le_of_le_one_left (abs_nonneg τ) hδ.2.le).trans_lt hτ
    have hsem_i : localZHolderSeminorm B Ω K i γ ((ZBiDeriv B i)^[n] u) ≤
        localIntrinsicHolderSeminorm B Ω K θ ((n : ℝ) + γ) u :=
      ((Finset.single_le_sum (fun m _ ↦ localZHolderSeminorm_nonneg B Ω K m γ _)
        (Finset.mem_univ i)).trans (hsemZ K)).trans hsem_n
    have hdiff : |(ZBiDeriv B i)^[n] u (expZB B (coordBasis i) (δ * τ) z) -
          (ZBiDeriv B i)^[n] u z| ≤
        localIntrinsicHolderSeminorm B Ω K θ ((n : ℝ) + γ) u * |τ| ^ γ :=
      (abs_expZB_sub_le_localZHolderSeminorm hK hKne hKΩ hγ (hzZ i) hz hδτ).trans
        (mul_le_mul hsem_i h2 (Real.rpow_nonneg (abs_nonneg _) _)
          (localIntrinsicHolderSeminorm_nonneg _ _ _ _ _ _))
    by_cases hτ0 : τ = 0
    · subst hτ0
      have hexp_pos : 0 < (n : ℝ) + γ := by linarith [Nat.cast_nonneg (α := ℝ) n]
      simp [Nat.pos_iff_ne_zero.mp hn, Real.zero_rpow hexp_pos.ne']
    · have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
      calc (|τ| ^ n / (n.factorial : ℝ)) *
            |(ZBiDeriv B i)^[n] u (expZB B (coordBasis i) (δ * τ) z) - (ZBiDeriv B i)^[n] u z|
        _ ≤ (|τ| ^ n / (n.factorial : ℝ)) *
              (localIntrinsicHolderSeminorm B Ω K θ ((n : ℝ) + γ) u * |τ| ^ γ) :=
          mul_le_mul_of_nonneg_left hdiff (div_nonneg (pow_nonneg (abs_nonneg τ) n) hfac_pos.le)
        _ = (1 / (n.factorial : ℝ)) * localIntrinsicHolderSeminorm B Ω K θ ((n : ℝ) + γ) u *
              |τ| ^ ((n : ℝ) + γ) := by
          rw [Real.rpow_add (abs_pos.mpr hτ0), Real.rpow_natCast]; ring

/-- Base-regime directional increment bound along $e^{s Z_{B, v}}$ in terms of
$\sum_i |v_i|$ and the local $Z_{B,i}$-Hölder seminorms on $K \subseteq \Omega$. -/
theorem abs_expZB_vec_sub_sum_le {B : BlockDrift d} {Ω K : Set (KolmogorovGroup B.toCLM)}
    (hK : IsCompact K) (hKne : K.Nonempty) (hKΩ : K ⊆ Ω) {a : ℝ} (ha0 : 0 < a)
    {u : KolmogorovGroup B.toCLM → ℝ} (hu : ∀ i : Fin d, InLocalZHolder B Ω i a u)
    {z : KolmogorovGroup B.toCLM} {v : VecSpace d} {s : ℝ}
    (hmem : ∀ k ≤ d, (⟨z.t, (z.ξ.1, z.ξ.2 + s • ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦
      i.val < k), (v.ofLp i) • coordBasis i)⟩ : KolmogorovGroup B.toCLM) ∈ K)
    (hs : |s| * ‖v‖ < domainExitRadius B Ω K) :
    |u (expZB B v s z) - u z| ≤
      (∑ i : Fin d, localZHolderSeminorm B Ω K i a u) * (|s| * ∑ i : Fin d, |v.ofLp i|) ^ a := by
  let q : ℕ → KolmogorovGroup B.toCLM := fun k ↦
    ⟨z.t, (z.ξ.1, z.ξ.2 + s • ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < k),
      (v.ofLp i) • coordBasis i)⟩
  have hfilt_d : Finset.univ.filter (fun i : Fin d ↦ i.val < d) = Finset.univ :=
    Finset.filter_true_of_mem fun i _ ↦ i.isLt
  have hqd : q d = expZB B v s z := by
    have hv_sum : ∑ i : Fin d, (v.ofLp i) • coordBasis i = v := sum_coordBasis_repr v
    ext <;> simp [q, hv_sum]
  have hS_le : ‖v‖ ≤ ∑ i : Fin d, |v.ofLp i| := by
    conv_lhs => rw [← sum_coordBasis_repr v]
    exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ by
      rw [norm_smul, Real.norm_eq_abs, norm_coordBasis, mul_one])
  have htel : ∀ m ≤ d, |u (q m) - u z| ≤
      (∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < m),
        localZHolderSeminorm B Ω K i a u) * (|s| * ∑ i : Fin d, |v.ofLp i|) ^ a := by
    intro m hm; induction m with
    | zero =>
      have h0 : q 0 = z := by ext <;> simp [q]
      simp [h0]
    | succ m ih =>
      have hmd : m < d := Nat.lt_of_succ_le hm
      have hfilt : Finset.univ.filter (fun i : Fin d ↦ i.val < m + 1) =
          insert ⟨m, hmd⟩ (Finset.univ.filter (fun i : Fin d ↦ i.val < m)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      have hnot : (⟨m, hmd⟩ : Fin d) ∉ Finset.univ.filter (fun i : Fin d ↦ i.val < m) := by simp
      have hstep : q (m + 1) = expZB B (coordBasis ⟨m, hmd⟩) (s * v.ofLp ⟨m, hmd⟩) (q m) := by
        ext
        · simp [q]
        · simp [q]
        · simp only [q, expZB_ξ, hfilt, Finset.sum_insert hnot, smul_add, smul_smul]; abel_nf
      have hvi_norm : |s * v.ofLp ⟨m, hmd⟩| ≤ |s| * ‖v‖ := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v _) (abs_nonneg s)
      have hvi_sum : |s * v.ofLp ⟨m, hmd⟩| ≤ |s| * ∑ i : Fin d, |v.ofLp i| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun j _ ↦ abs_nonneg (v.ofLp j)) (Finset.mem_univ _))
          (abs_nonneg s)
      have hsingle := abs_expZB_sub_le_localZHolderSeminorm hK hKne hKΩ ha0 (hu ⟨m, hmd⟩)
        (hmem m hmd.le) (lt_of_le_of_lt hvi_norm hs)
      rw [← hstep] at hsingle
      have hpow := Real.rpow_le_rpow (abs_nonneg _) hvi_sum ha0.le
      have htri : |u (q (m + 1)) - u z| ≤ |u (q (m + 1)) - u (q m)| + |u (q m) - u z| := by
        simpa [sub_add_sub_cancel] using abs_add_le (u (q (m + 1)) - u (q m)) (u (q m) - u z)
      have hpow_nn : 0 ≤ (|s| * ∑ i : Fin d, |v.ofLp i|) ^ a := Real.rpow_nonneg (by positivity) a
      have ihm := ih hmd.le
      rw [hfilt, Finset.sum_insert hnot, add_mul]
      nlinarith [localZHolderSeminorm_nonneg B Ω K ⟨m, hmd⟩ a u]
  have hfin := htel d le_rfl; rwa [hqd, hfilt_d] at hfin

/-- Local quantitative directional Taylor remainder bound along $e^{\tau Z_{B, w}}$ for $\gamma \in
(0, 1]$ and $u \in C^{n + \gamma}(\Omega)$ (`abs_sub_taylorZBDir_le`). -/
theorem abs_sub_taylorZBDir_le {B : BlockDrift d} (hB : B.NonDegenerate)
    {Ω K : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω) (hK : IsCompact K) (hKne : K.Nonempty)
    (hKΩ : K ⊆ Ω) {θ γ : ℝ} (hθ : 0 < θ) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (n : ℕ)
    {u : KolmogorovGroup B.toCLM → ℝ} (hu : InLocalIntrinsicHolder B Ω θ ((n : ℝ) + γ) u)
    {z : KolmogorovGroup B.toCLM} (w : VecSpace d) {τ : ℝ}
    (hmemK : ∀ s : ℝ, |s| ≤ |τ| → ∀ k ≤ d,
      (⟨z.t, (z.ξ.1, z.ξ.2 + s • ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < k),
        (w.ofLp i) • coordBasis i)⟩ : KolmogorovGroup B.toCLM) ∈ K)
    (hτ : |τ| * ‖w‖ < domainExitRadius B Ω K) :
    |u (expZB B w τ z) -
        ∑ k ∈ Finset.range (n + 1), (τ ^ k / (k.factorial : ℝ)) * iterZBDeriv B w k u z| ≤
      ((∑ i : Fin d, |w.ofLp i|) ^ ((n : ℝ) + γ) / (n.factorial : ℝ)) *
        localIntrinsicHolderSeminorm B Ω K θ ((n : ℝ) + γ) u * |τ| ^ ((n : ℝ) + γ) := by
  let S : ℝ := ∑ i : Fin d, |w.ofLp i|
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hng : 0 < (n : ℝ) + γ := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hmul_rpow : (|τ| * S) ^ γ = S ^ γ * |τ| ^ γ := by
    rw [mul_comm, Real.mul_rpow hS (abs_nonneg τ)]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨hzZ0, hsemZ0, _⟩ := localHolder_base_of_le_one hθ hγ hγ1 (by simpa using hu)
    have hbd := abs_expZB_vec_sub_sum_le hK hKne hKΩ hγ hzZ0 (hmemK τ le_rfl) hτ
    have hs := hsemZ0 K
    simp only [Nat.cast_zero, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, one_mul, iterZBDeriv_zero]
    calc |u (expZB B w τ z) - u z|
      _ ≤ (∑ i : Fin d, localZHolderSeminorm B Ω K i γ u) * (|τ| * S) ^ γ := hbd
      _ ≤ localIntrinsicHolderSeminorm B Ω K θ γ u * (S ^ γ * |τ| ^ γ) := by
        rw [← hmul_rpow]; exact mul_le_mul_of_nonneg_right hs (by positivity)
      _ = (∑ i : Fin d, |w.ofLp i|) ^ γ * localIntrinsicHolderSeminorm B Ω K θ γ u * |τ| ^ γ := by
        dsimp only [S]; ring
  · have hz_n : InLocalIntrinsicHolder B Ω θ γ (iterZBDeriv B w n u) := by
      simpa using localIterZBDeriv_inLocalIntrinsicHolder hB hΩ hθ hγ hu w le_rfl
    have hsem_n : localIntrinsicHolderSeminorm B Ω K θ γ (iterZBDeriv B w n u) ≤
        S ^ n * localIntrinsicHolderSeminorm B Ω K θ ((n : ℝ) + γ) u := by
      simpa [S] using localIterZBDeriv_seminorm_le hB hΩ hK hKne hKΩ hθ hγ hu w le_rfl
    obtain ⟨hzZ, hsemZ, _⟩ := localHolder_base_of_le_one hθ hγ hγ1 hz_n
    have hD : ∀ j < n, ∀ p ∈ Ω,
        HasDerivAt (fun r ↦ iterZBDeriv B w j u (expZB B w r p))
          (iterZBDeriv B w (j + 1) u p) 0 := fun j hj p hp ↦ by
      have hα : 1 < ((n - j : ℕ) : ℝ) + γ := by
        have : (1 : ℝ) ≤ ((n - j : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hj
        linarith
      rw [iterZBDeriv_succ]
      exact hasDerivAt_ZBDeriv_zero hB hΩ hθ hα
        (localIterZBDeriv_inLocalIntrinsicHolder hB hΩ hθ hγ hu w hj.le) w hp |>.congr_deriv
        (ZBDeriv_eq_sum_ZBiDeriv hB hΩ hθ hα
          (localIterZBDeriv_inLocalIntrinsicHolder hB hΩ hθ hγ hu w hj.le) w hp).symm
    have hmemΩ : ∀ s ∈ Set.uIcc 0 τ, expZB B w s z ∈ Ω := fun s hs ↦ by
      have hs_le : |s| ≤ |τ| := by
        rcases Set.mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]; exact h2
        · rw [abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]; linarith
      have hpt : expZB B w s z = ⟨z.t, (z.ξ.1, z.ξ.2 + s • ∑ i ∈ Finset.univ.filter
          (fun i : Fin d ↦ i.val < d), (w.ofLp i) • coordBasis i)⟩ := by
        have hfilt_d : Finset.univ.filter (fun i : Fin d ↦ i.val < d) = Finset.univ :=
          Finset.filter_true_of_mem fun i _ ↦ i.isLt
        rw [hfilt_d, sum_coordBasis_repr]; rfl
      rw [hpt]; exact hKΩ (hmemK s hs_le d le_rfl)
    obtain ⟨δ, hδ, hrem⟩ := localFlow_lagrange_remainder
      (seq := fun k ↦ iterZBDeriv B w k u) hΩ (expZB_zero B w) (expZB_add B w)
      ((continuous_expZB B w).comp (continuous_id.prodMk continuous_const)) hn hD hmemΩ
    rw [iterZBDeriv_zero] at hrem; rw [hrem, abs_mul, abs_div, abs_pow, Nat.abs_cast]
    have hδτ_le : |δ * τ| ≤ |τ| := by
      rw [abs_mul, abs_of_pos hδ.1]; exact mul_le_of_le_one_left (abs_nonneg τ) hδ.2.le
    have hbd_tail := abs_expZB_vec_sub_sum_le hK hKne hKΩ hγ hzZ (hmemK (δ * τ) hδτ_le)
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_right hδτ_le (norm_nonneg w)) hτ)
    have h2 : |δ * τ| ^ γ ≤ |τ| ^ γ := Real.rpow_le_rpow (abs_nonneg _) hδτ_le hγ.le
    have hdiff : |iterZBDeriv B w n u (expZB B w (δ * τ) z) - iterZBDeriv B w n u z| ≤
        S ^ ((n : ℝ) + γ) * localIntrinsicHolderSeminorm B Ω K θ ((n : ℝ) + γ) u * |τ| ^ γ := by
      have h1 : |iterZBDeriv B w n u (expZB B w (δ * τ) z) - iterZBDeriv B w n u z| ≤
          S ^ γ * localIntrinsicHolderSeminorm B Ω K θ γ (iterZBDeriv B w n u) * |δ * τ| ^ γ := by
        refine hbd_tail.trans ?_
        rw [mul_comm |δ * τ| S, Real.mul_rpow hS (abs_nonneg _)]
        exact (mul_le_mul_of_nonneg_right (hsemZ K) (by positivity)).trans_eq (by ring)
      by_cases hS0 : S = 0
      · have hSr : S ^ ((n : ℝ) + γ) = 0 := by rw [hS0, Real.zero_rpow hng.ne']
        have : S ^ γ = 0 := by rw [hS0, Real.zero_rpow hγ.ne']
        rw [hSr, zero_mul, zero_mul]; simpa [S, this] using h1
      · have hS_pos : 0 < S := lt_of_le_of_ne hS (Ne.symm hS0)
        calc |iterZBDeriv B w n u (expZB B w (δ * τ) z) - iterZBDeriv B w n u z|
          _ ≤ S ^ γ * localIntrinsicHolderSeminorm B Ω K θ γ (iterZBDeriv B w n u) *
                |δ * τ| ^ γ := h1
          _ ≤ S ^ γ * (S ^ n * localIntrinsicHolderSeminorm B Ω K θ ((n : ℝ) + γ) u) * |τ| ^ γ :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsem_n (Real.rpow_nonneg hS γ)) h2
              (Real.rpow_nonneg (abs_nonneg _) _)
              (mul_nonneg (Real.rpow_nonneg hS γ)
                (mul_nonneg (pow_nonneg hS n) (localIntrinsicHolderSeminorm_nonneg _ _ _ _ _ _)))
          _ = S ^ ((n : ℝ) + γ) * localIntrinsicHolderSeminorm B Ω K θ ((n : ℝ) + γ) u *
                |τ| ^ γ := by
            rw [Real.rpow_add hS_pos, Real.rpow_natCast]; ring
    by_cases hτ0 : τ = 0
    · subst hτ0; simp [Nat.pos_iff_ne_zero.mp hn, Real.zero_rpow hng.ne']
    · have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
      calc (|τ| ^ n / (n.factorial : ℝ)) *
            |iterZBDeriv B w n u (expZB B w (δ * τ) z) - iterZBDeriv B w n u z|
        _ ≤ (|τ| ^ n / (n.factorial : ℝ)) *
              (S ^ ((n : ℝ) + γ) * localIntrinsicHolderSeminorm B Ω K θ ((n : ℝ) + γ) u *
                |τ| ^ γ) :=
          mul_le_mul_of_nonneg_left hdiff (div_nonneg (pow_nonneg (abs_nonneg τ) n) hfac_pos.le)
        _ = (S ^ ((n : ℝ) + γ) / (n.factorial : ℝ)) *
              localIntrinsicHolderSeminorm B Ω K θ ((n : ℝ) + γ) u * |τ| ^ ((n : ℝ) + γ) := by
          rw [Real.rpow_add (abs_pos.mpr hτ0), Real.rpow_natCast]; ring

end Papers.arxiv_2309_16350
