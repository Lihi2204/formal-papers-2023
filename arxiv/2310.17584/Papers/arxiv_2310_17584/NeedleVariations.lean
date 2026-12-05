module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristina Cipriani, Alessandro Scagliotti,
   Tobias Wöhrer, "A minimax optimal control approach for robust neural ODEs", arXiv:2310.17584,
   https://arxiv.org/abs/2310.17584. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_17584.Propagator

import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Stacked Multi-Needle Control Variations and Trajectory Stability

Formalization of Lebesgue points, stacked disjoint multi-needle control variations, $L^2$
continuity, and $O(\|c\|)$ trajectory stability used in Section 3.2 (Proposition
`\label{prop:appr_reachable}`) of Cipriani, Scagliotti, and Wöhrer, "A minimax optimal control
approach for robust neural ODEs" (`arXiv:2310.17584`):

1. **Lebesgue points and nonnegative orthant**: `IsEnsembleLebesguePoint`,
   `ae_isEnsembleLebesguePoint`, and `nonnegOrthant`.
2. **Disjoint multi-needle subintervals and piecewise controls**: `needleInterval`,
   `IsValidNeedleScale`, `multiNeedleRaw`, and `multiNeedleControl` (supporting arbitrary
   distinct or repeated Lebesgue times in `(0, T)`).
3. **Stability bounds**: quantitative $L^2$-continuity `dist_multiNeedleControl_le`,
   `continuousOn_multiNeedleControl`, `exists_delta_multiNeedleControl_mem_ball`, and linear
   $O(\|c\|)$ $C^0([0, T])$ state perturbation `norm_ensembleTraj_multiNeedle_sub_le`.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped BigOperators NNReal RealInnerProductSpace

namespace Papers.arxiv_2310_17584

/-! ### 1. Ensemble Lebesgue Points and Nonnegative Orthant -/

section LebesgueAndOrthant

/-- Lebesgue point condition for the ensemble vector field along `(X_bar, u_bar)` at `t ∈ (0, T)`:
`r ↦ ∫ τ in 0..r, ℱ(X_bar(τ), u_bar(τ))` is differentiable at `t` with derivative
`ℱ(X_bar(t), u_bar(t))`. -/
@[expose] def IsEnsembleLebesguePoint {M N d m : ℕ}
    (F : StateVec d → ControlVec m → StateVec d) (T : ℝ) (U : Set (ControlVec m))
    (u_bar : AdmissibleControl T m U) (X_bar : ℝ → EnsembleState M N d) (t : ℝ) : Prop :=
  t ∈ Set.Ioo 0 T ∧
    HasDerivAt (fun r : ℝ ↦ ∫ τ in (0 : ℝ)..r, ensembleField F (X_bar τ) (u_bar.toLp τ))
      (ensembleField F (X_bar t) (u_bar.toLp t)) t

/-- Definitional unfolding of `IsEnsembleLebesguePoint`. -/
theorem isEnsembleLebesguePoint_def {M N d m : ℕ}
    (F : StateVec d → ControlVec m → StateVec d) (T : ℝ) (U : Set (ControlVec m))
    (u_bar : AdmissibleControl T m U) (X_bar : ℝ → EnsembleState M N d) (t : ℝ) :
    IsEnsembleLebesguePoint F T U u_bar X_bar t = (t ∈ Set.Ioo 0 T ∧
      HasDerivAt (fun r : ℝ ↦ ∫ τ in (0 : ℝ)..r, ensembleField F (X_bar τ) (u_bar.toLp τ))
        (ensembleField F (X_bar t) (u_bar.toLp t)) t) := rfl

/-- Characterization of `IsEnsembleLebesguePoint`. -/
@[simp, grind =]
theorem isEnsembleLebesguePoint_iff {M N d m : ℕ}
    (F : StateVec d → ControlVec m → StateVec d) (T : ℝ) (U : Set (ControlVec m))
    (u_bar : AdmissibleControl T m U) (X_bar : ℝ → EnsembleState M N d) (t : ℝ) :
    IsEnsembleLebesguePoint F T U u_bar X_bar t ↔ t ∈ Set.Ioo 0 T ∧
      HasDerivAt (fun r : ℝ ↦ ∫ τ in (0 : ℝ)..r, ensembleField F (X_bar τ) (u_bar.toLp τ))
        (ensembleField F (X_bar t) (u_bar.toLp t)) t := Iff.rfl

/-- Almost every point `t ∈ [0, T]` is an `IsEnsembleLebesguePoint` for `(X_bar, u_bar)`. -/
theorem ae_isEnsembleLebesguePoint {M N d m : ℕ}
    {F : StateVec d → ControlVec m → StateVec d} (hF : IsRegularDynamics F)
    {T : ℝ} (hT : 0 ≤ T) {U : Set (ControlVec m)} (hU : IsCompact U)
    (u_bar : AdmissibleControl T m U) {X_bar : ℝ → EnsembleState M N d}
    (hX : ContinuousOn X_bar (Set.Icc 0 T)) :
    ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) T)),
      IsEnsembleLebesguePoint F T U u_bar X_bar t := by
  obtain ⟨_C, _hC, hcar⟩ := isCaratheodoryLipschitzOn_ensemble (M := M) (N := N) hF hT hU u_bar
  have hint : IntervalIntegrable (fun τ ↦ ensembleField F (X_bar τ) (u_bar.toLp τ)) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr (hcar.integrableOn_comp hX)
  have hne0 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff, measure_singleton]
  have hneT : ∀ᵐ t : ℝ, t ≠ T := by simp [ae_iff, measure_singleton]
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hint.ae_hasDerivAt_integral, hne0, hneT] with t hderiv ht0 htT ht
  exact ⟨⟨ht.1.lt_of_ne' ht0, ht.2.lt_of_ne htT⟩, hderiv (Set.uIcc_of_le hT ▸ ht) 0 left_mem_uIcc⟩

/-- Nonnegative orthant `{c : ℝ^r | ∀ k, 0 ≤ c k}` in `EuclideanSpace ℝ (Fin r)`. -/
@[expose] def nonnegOrthant (r : ℕ) : Set (EuclideanSpace ℝ (Fin r)) :=
  {c : EuclideanSpace ℝ (Fin r) | ∀ k : Fin r, 0 ≤ c k}

/-- Definitional unfolding of `nonnegOrthant`. -/
theorem nonnegOrthant_def (r : ℕ) :
    nonnegOrthant r = {c : EuclideanSpace ℝ (Fin r) | ∀ k : Fin r, 0 ≤ c k} := rfl

/-- Membership characterization for `nonnegOrthant`. -/
@[simp, grind =]
theorem mem_nonnegOrthant_iff {r : ℕ} (c : EuclideanSpace ℝ (Fin r)) :
    c ∈ nonnegOrthant r ↔ ∀ k : Fin r, 0 ≤ c k := Iff.rfl

/-- `0 ∈ nonnegOrthant r`. -/
theorem nonnegOrthant_nonempty (r : ℕ) : (nonnegOrthant r).Nonempty := ⟨0, fun _ ↦ le_rfl⟩

/-- Convexity of `nonnegOrthant r`. -/
theorem convex_nonnegOrthant (r : ℕ) : Convex ℝ (nonnegOrthant r) :=
  fun _ hc₁ _ hc₂ _ _ ha hb _ k ↦ add_nonneg (mul_nonneg ha (hc₁ k)) (mul_nonneg hb (hc₂ k))

/-- Cone invariance of `nonnegOrthant r` under nonnegative scaling. -/
theorem isCone_nonnegOrthant {r : ℕ} {c : EuclideanSpace ℝ (Fin r)}
    (hc : c ∈ nonnegOrthant r) {t : ℝ} (ht : 0 ≤ t) : t • c ∈ nonnegOrthant r :=
  fun k ↦ mul_nonneg ht (hc k)

end LebesgueAndOrthant

/-! ### 2. Stacked Needle Subintervals and Admissible Piecewise Variations -/

section NeedleIntervals

/-- Right cumulative offset `∑_{j < k} c_j` used to stack multi-needle subintervals left of
each base time `t_pts k`. -/
@[expose] def needleRightOffset {r : ℕ} (c : EuclideanSpace ℝ (Fin r)) (k : Fin r) : ℝ :=
  ∑ j ∈ Finset.univ.filter (· < k), c j

/-- Left cumulative offset `∑_{j ≤ k} c_j` for the `k`-th stacked needle subinterval. -/
@[expose] def needleLeftOffset {r : ℕ} (c : EuclideanSpace ℝ (Fin r)) (k : Fin r) : ℝ :=
  ∑ j ∈ Finset.univ.filter (· ≤ k), c j

/-- Decomposition `needleLeftOffset c k = needleRightOffset c k + c k`. -/
theorem needleLeftOffset_eq_rightOffset_add {r : ℕ} (c : EuclideanSpace ℝ (Fin r)) (k : Fin r) :
    needleLeftOffset c k = needleRightOffset c k + c k := by
  have hfilt : Finset.univ.filter (· ≤ k) = insert k (Finset.univ.filter (· < k)) := by
    ext j; simp [Finset.mem_filter, le_iff_eq_or_lt]
  rw [needleLeftOffset, hfilt, Finset.sum_insert (by simp), needleRightOffset, add_comm]

/-- Nonnegativity of `needleRightOffset` on `nonnegOrthant r`. -/
theorem needleRightOffset_nonneg {r : ℕ} {c : EuclideanSpace ℝ (Fin r)}
    (hc : c ∈ nonnegOrthant r) (k : Fin r) : 0 ≤ needleRightOffset c k :=
  Finset.sum_nonneg fun j _ ↦ hc j

/-- Upper bound `needleLeftOffset c k ≤ ∑ j, c j` on `nonnegOrthant r`. -/
theorem needleLeftOffset_le_sum {r : ℕ} {c : EuclideanSpace ℝ (Fin r)}
    (hc : c ∈ nonnegOrthant r) (k : Fin r) : needleLeftOffset c k ≤ ∑ j : Fin r, c j :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ ↦ hc j

/-- Coordinate sum bound `∑ j, c j ≤ r * ‖c‖` on `EuclideanSpace ℝ (Fin r)`. -/
theorem sum_coord_le_norm {r : ℕ} (c : EuclideanSpace ℝ (Fin r)) :
    ∑ j : Fin r, c j ≤ (r : ℝ) * ‖c‖ :=
  (Finset.sum_le_sum fun j _ ↦ (le_abs_self (c j)).trans (PiLp.norm_apply_le c j)).trans_eq
    (by simp [Finset.sum_const, nsmul_eq_mul])

/-- Scaled norm bound `r * ‖c‖ < δ` when `‖c‖ < δ / (r + 1)`. -/
theorem r_mul_norm_lt {r : ℕ} {c : EuclideanSpace ℝ (Fin r)} {δ : ℝ}
    (hc : ‖c‖ < δ / ((r : ℝ) + 1)) : (r : ℝ) * ‖c‖ < δ :=
  (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg c)).trans_lt
    ((mul_lt_mul_of_pos_left hc (by positivity)).trans_eq (mul_div_cancel₀ δ (by positivity)))

/-- Half-open `k`-th stacked needle subinterval
`I_k(c) = (t_k - ∑_{j ≤ k} c_j, t_k - ∑_{j < k} c_j]`. -/
@[expose] def needleInterval {r : ℕ} (t_pts : Fin r → ℝ)
    (c : EuclideanSpace ℝ (Fin r)) (k : Fin r) : Set ℝ :=
  Set.Ioc (t_pts k - needleLeftOffset c k) (t_pts k - needleRightOffset c k)

/-- Definitional unfolding of `needleInterval`. -/
theorem needleInterval_def {r : ℕ} (t_pts : Fin r → ℝ)
    (c : EuclideanSpace ℝ (Fin r)) (k : Fin r) :
    needleInterval t_pts c k =
      Set.Ioc (t_pts k - needleLeftOffset c k) (t_pts k - needleRightOffset c k) := rfl

/-- At `c = 0`, every `needleInterval` is empty. -/
@[simp]
theorem needleInterval_zero {r : ℕ} (t_pts : Fin r → ℝ) (k : Fin r) :
    needleInterval t_pts 0 k = ∅ := by
  simp [needleInterval, needleLeftOffset, needleRightOffset]

/-- Measurability of `needleInterval t_pts c k`. -/
theorem measurableSet_needleInterval {r : ℕ} (t_pts : Fin r → ℝ)
    (c : EuclideanSpace ℝ (Fin r)) (k : Fin r) :
    MeasurableSet (needleInterval t_pts c k) := measurableSet_Ioc

/-- Lebesgue measure of `needleInterval t_pts c k` is `ENNReal.ofReal (c k)`. -/
theorem volume_needleInterval {r : ℕ} (t_pts : Fin r → ℝ)
    (c : EuclideanSpace ℝ (Fin r)) (k : Fin r) :
    volume (needleInterval t_pts c k) = ENNReal.ofReal (c k) := by
  dsimp only [needleInterval]
  rw [Real.volume_Ioc, needleLeftOffset_eq_rightOffset_add]
  congr 1; ring

/-- Finiteness of the restricted Lebesgue measure on `needleInterval t_pts c k`. -/
theorem isFiniteMeasure_restrict_needle {r : ℕ} (t_pts : Fin r → ℝ)
    (c : EuclideanSpace ℝ (Fin r)) (k : Fin r) :
    IsFiniteMeasure (volume.restrict (needleInterval t_pts c k)) :=
  ⟨by rw [Measure.restrict_apply_univ, volume_needleInterval t_pts c k]; simp⟩

/-- Small-scale disjointness, interior containment in `(0, T)`, and endpoint bounds for
`needleInterval t_pts c` over `c ∈ nonnegOrthant r ∩ Metric.ball 0 δ`. -/
@[expose] def IsValidNeedleScale {r : ℕ} (T : ℝ) (t_pts : Fin r → ℝ) (δ : ℝ) : Prop :=
  ∀ c ∈ nonnegOrthant r ∩ Metric.ball 0 δ,
    Pairwise (Disjoint on needleInterval t_pts c) ∧
    (∀ k : Fin r, needleInterval t_pts c k ⊆ Set.Ioo 0 T) ∧
    (∀ k : Fin r, ∀ τ ∈ needleInterval t_pts c k, |τ - t_pts k| ≤ (r : ℝ) * ‖c‖) ∧
    (∀ k : Fin r, 0 < t_pts k - needleLeftOffset c k ∧ t_pts k - needleRightOffset c k < T)

/-- Existence of a positive needle scale `δ > 0` for any finite family of base times in `(0, T)`. -/
theorem needleInterval_disjoint_and_subset {r : ℕ} {T : ℝ}
    (t_pts : Fin r → ℝ) (ht_mem : ∀ k : Fin r, t_pts k ∈ Set.Ioo 0 T) :
    ∃ δ > 0, IsValidNeedleScale T t_pts δ := by
  set pairs : Finset (Fin r × Fin r) :=
    (Finset.univ ×ˢ Finset.univ).filter fun p : Fin r × Fin r ↦ t_pts p.1 < t_pts p.2
  set gaps : Finset ℝ :=
    insert 1 ((Finset.univ.image t_pts) ∪ (pairs.image fun p ↦ t_pts p.2 - t_pts p.1))
  have hg_pos : ∀ g ∈ gaps, 0 < g := fun g hg ↦ by
    rcases Finset.mem_insert.mp hg with rfl | hg1
    · exact zero_lt_one
    · rcases Finset.mem_union.mp hg1 with hg_t | hg_p
      · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hg_t; exact (ht_mem k).1
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hg_p
        exact sub_pos.mpr (Finset.mem_filter.mp hp).2
  set Δ : ℝ := gaps.min' (Finset.insert_nonempty _ _)
  have hΔ_pos : 0 < Δ := (Finset.lt_min'_iff _ _).2 hg_pos
  have hΔ_le_t : ∀ k : Fin r, Δ ≤ t_pts k := fun k ↦ Finset.min'_le gaps (t_pts k)
    (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))))
  have hΔ_le_diff : ∀ j k : Fin r, t_pts j < t_pts k → Δ ≤ t_pts k - t_pts j := fun j k hjk ↦
    let hmem : (j, k) ∈ pairs :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ j, Finset.mem_univ k⟩, hjk⟩
    Finset.min'_le gaps (t_pts k - t_pts j) (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image_of_mem (fun p : Fin r × Fin r ↦ t_pts p.2 - t_pts p.1) hmem)))
  refine ⟨Δ / ((r : ℝ) + 1), div_pos hΔ_pos (by positivity), fun c ⟨hc_nn, hc_ball⟩ ↦ ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at hc_ball
  have hsum_lt : ∑ j : Fin r, c j < Δ := (sum_coord_le_norm c).trans_lt (r_mul_norm_lt hc_ball)
  have hlt_disj : ∀ j k : Fin r, j < k →
      Disjoint (needleInterval t_pts c j) (needleInterval t_pts c k) := by
    intro j k hjk; rcases lt_trichotomy (t_pts j) (t_pts k) with htj | htj | htj
    · refine Set.Ioc_disjoint_Ioc_of_le ?_; have := hΔ_le_diff j k htj
      have := needleLeftOffset_le_sum hc_nn k; have := needleRightOffset_nonneg hc_nn j; linarith
    · refine (Set.Ioc_disjoint_Ioc_of_le ?_).symm
      have h_off : needleLeftOffset c j ≤ needleRightOffset c k :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun m hm ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
                         exact lt_of_le_of_lt hm hjk)
          (fun m _ _ ↦ hc_nn m)
      linarith
    · refine (Set.Ioc_disjoint_Ioc_of_le ?_).symm; have := hΔ_le_diff k j htj
      have := needleLeftOffset_le_sum hc_nn j; have := needleRightOffset_nonneg hc_nn k; linarith
  have hends : ∀ k : Fin r,
      0 < t_pts k - needleLeftOffset c k ∧ t_pts k - needleRightOffset c k < T := fun k ↦ by
    have := hΔ_le_t k
    have := needleLeftOffset_le_sum hc_nn k
    have := needleRightOffset_nonneg hc_nn k
    exact ⟨by linarith, by linarith [(ht_mem k).2]⟩
  refine ⟨fun j k hne ↦ (lt_or_gt_of_ne hne).elim (hlt_disj j k) fun h ↦ (hlt_disj k j h).symm,
    fun k _ hτ ↦ ⟨lt_trans (hends k).1 hτ.1, lt_of_le_of_lt hτ.2 (hends k).2⟩,
    fun k τ ⟨hτ1, hτ2⟩ ↦ ?_, hends⟩
  have := needleLeftOffset_le_sum hc_nn k
  have := needleRightOffset_nonneg hc_nn k
  have := sum_coord_le_norm c
  exact abs_le.2 ⟨by linarith, by linarith⟩

private lemma volume_symmDiff_Ioc_le (a b a' b' : ℝ) :
    volume (symmDiff (Set.Ioc a b) (Set.Ioc a' b')) ≤
      ENNReal.ofReal |a - a'| + ENNReal.ofReal |b - b'| := by
  have hsub : symmDiff (Set.Ioc a b) (Set.Ioc a' b') ⊆
      Set.Ioc (min a a') (max a a') ∪ Set.Ioc (min b b') (max b b') := by
    intro x hx; rcases hx with ⟨⟨hax, hxb⟩, hnot⟩ | ⟨⟨ha'x, hxb'⟩, hnot⟩
    · by_cases hxa' : x ≤ a'
      · exact Or.inl ⟨min_lt_iff.mpr (Or.inl hax), le_max_of_le_right hxa'⟩
      · exact Or.inr ⟨min_lt_iff.mpr (Or.inr
          (by by_contra h; exact hnot ⟨not_le.mp hxa', not_lt.mp h⟩)), le_max_of_le_left hxb⟩
    · by_cases hxa : x ≤ a
      · exact Or.inl ⟨min_lt_iff.mpr (Or.inr ha'x), le_max_of_le_left hxa⟩
      · exact Or.inr ⟨min_lt_iff.mpr (Or.inl
          (by by_contra h; exact hnot ⟨not_le.mp hxa, not_lt.mp h⟩)), le_max_of_le_right hxb'⟩
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans_eq (by
    rw [Real.volume_Ioc, Real.volume_Ioc, max_sub_min_eq_abs, max_sub_min_eq_abs,
      abs_sub_comm a' a, abs_sub_comm b' b]))

private lemma sum_filter_sub_le {r : ℕ} (p : Fin r → Prop) [DecidablePred p]
    (c c' : EuclideanSpace ℝ (Fin r)) :
    |∑ j ∈ Finset.univ.filter p, (c' j - c j)| ≤ (r : ℝ) * ‖c - c'‖ :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦ by
    rw [abs_sub_comm]; exact PiLp.norm_apply_le (c - c') j).trans
    ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ ↦ norm_nonneg _)).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])))

private lemma volume_symmDiff_needleInterval_le {r : ℕ} (t_pts : Fin r → ℝ)
    (c c' : EuclideanSpace ℝ (Fin r)) (k : Fin r) :
    volume (symmDiff (needleInterval t_pts c k) (needleInterval t_pts c' k)) ≤
      ENNReal.ofReal (2 * (r : ℝ) * ‖c - c'‖) := by
  have hL : |(t_pts k - needleLeftOffset c k) - (t_pts k - needleLeftOffset c' k)| ≤
      (r : ℝ) * ‖c - c'‖ := by
    rw [show (t_pts k - needleLeftOffset c k) - (t_pts k - needleLeftOffset c' k) =
      ∑ j ∈ Finset.univ.filter (· ≤ k), (c' j - c j) by
        dsimp only [needleLeftOffset]; rw [sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]]
    exact sum_filter_sub_le _ c c'
  have hR : |(t_pts k - needleRightOffset c k) - (t_pts k - needleRightOffset c' k)| ≤
      (r : ℝ) * ‖c - c'‖ := by
    rw [show (t_pts k - needleRightOffset c k) - (t_pts k - needleRightOffset c' k) =
      ∑ j ∈ Finset.univ.filter (· < k), (c' j - c j) by
        dsimp only [needleRightOffset]; rw [sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]]
    exact sum_filter_sub_le _ c c'
  exact (volume_symmDiff_Ioc_le _ _ _ _).trans ((add_le_add (ENNReal.ofReal_le_ofReal hL)
    (ENNReal.ofReal_le_ofReal hR)).trans_eq (by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf))

private noncomputable def foldPiecewise {m : ℕ} (base : ℝ → ControlVec m) :
    ∀ {n : ℕ}, (Fin n → Set ℝ) → (Fin n → ControlVec m) → ℝ → ControlVec m
  | 0, _, _ => base
  | _ + 1, I, ω => by
      classical
      exact (I 0).piecewise (fun _ ↦ ω 0)
        (foldPiecewise base (fun k ↦ I k.succ) (fun k ↦ ω k.succ))

private lemma aestronglyMeasurable_foldPiecewise {m : ℕ} {μ : Measure ℝ}
    {base : ℝ → ControlVec m} (hbase : AEStronglyMeasurable base μ) :
    ∀ {n : ℕ}, (I : Fin n → Set ℝ) → (∀ k, MeasurableSet (I k)) →
      ∀ (ω : Fin n → ControlVec m), AEStronglyMeasurable (foldPiecewise base I ω) μ
  | 0, _, _, _ => hbase
  | _ + 1, I, hI, ω => by
      classical
      exact AEStronglyMeasurable.piecewise (hI 0).nullMeasurableSet aestronglyMeasurable_const
        ((aestronglyMeasurable_foldPiecewise hbase (fun k ↦ I k.succ) (fun k ↦ hI k.succ)
          (fun k ↦ ω k.succ)).mono_measure Measure.restrict_le_self)

private lemma foldPiecewise_mem {m : ℕ} {U : Set (ControlVec m)} {base : ℝ → ControlVec m} :
    ∀ {n : ℕ} (I : Fin n → Set ℝ) (ω : Fin n → ControlVec m),
      (∀ k, ω k ∈ U) → ∀ τ : ℝ, base τ ∈ U → foldPiecewise base I ω τ ∈ U
  | 0, _, _, _, _, hbase => hbase
  | _ + 1, I, ω, hω, τ, hbase => by
      classical
      dsimp only [foldPiecewise]; by_cases h0 : τ ∈ I 0
      · rw [Set.piecewise_eq_of_mem _ _ _ h0]; exact hω 0
      · rw [Set.piecewise_eq_of_notMem _ _ _ h0]
        exact foldPiecewise_mem (fun k ↦ I k.succ) (fun k ↦ ω k.succ) (fun k ↦ hω k.succ) τ hbase

private lemma foldPiecewise_eq_base_of_empty {m : ℕ} (base : ℝ → ControlVec m) :
    ∀ {n : ℕ} (I : Fin n → Set ℝ) (ω : Fin n → ControlVec m),
      (∀ k, I k = ∅) → ∀ τ : ℝ, foldPiecewise base I ω τ = base τ
  | 0, _, _, _, _ => rfl
  | _ + 1, I, ω, hI, τ => by
      dsimp only [foldPiecewise]; rw [hI 0, Set.piecewise_empty]
      exact foldPiecewise_eq_base_of_empty base (fun k ↦ I k.succ) (fun k ↦ ω k.succ)
        (fun k ↦ hI k.succ) τ

private lemma foldPiecewise_eq_of_mem {m : ℕ} (base : ℝ → ControlVec m) :
    ∀ {n : ℕ} (I : Fin n → Set ℝ) (ω : Fin n → ControlVec m),
      Pairwise (Disjoint on I) → ∀ k : Fin n, ∀ τ ∈ I k, foldPiecewise base I ω τ = ω k
  | 0, _, _, _, k, _, _ => k.elim0
  | _ + 1, I, ω, hdisj, k, τ, hτ => by
      classical
      dsimp only [foldPiecewise]
      refine Fin.cases (fun h0 ↦ Set.piecewise_eq_of_mem _ _ _ h0) (fun k' hk' ↦ ?_) k hτ
      rw [Set.piecewise_eq_of_notMem _ _ _
        (Set.disjoint_right.1 (hdisj (Fin.succ_ne_zero k').symm) hk')]
      exact foldPiecewise_eq_of_mem base (fun j ↦ I j.succ) (fun j ↦ ω j.succ)
        (fun _ _ hne ↦ hdisj (fun h ↦ hne (Fin.succ_inj.mp h))) k' τ hk'

private lemma foldPiecewise_eq_base_of_notMem {m : ℕ} (base : ℝ → ControlVec m) :
    ∀ {n : ℕ} (I : Fin n → Set ℝ) (ω : Fin n → ControlVec m),
      ∀ τ : ℝ, (∀ k : Fin n, τ ∉ I k) → foldPiecewise base I ω τ = base τ
  | 0, _, _, _, _ => rfl
  | _ + 1, I, ω, τ, hnot => by
      classical
      dsimp only [foldPiecewise]; rw [Set.piecewise_eq_of_notMem _ _ _ (hnot 0)]
      exact foldPiecewise_eq_base_of_notMem base (fun k ↦ I k.succ) (fun k ↦ ω k.succ)
        τ (fun k ↦ hnot k.succ)

private lemma foldPiecewise_ne_subset_symmDiff {m : ℕ} (base : ℝ → ControlVec m) :
    ∀ {n : ℕ} (I I' : Fin n → Set ℝ) (ω : Fin n → ControlVec m) (τ : ℝ),
      foldPiecewise base I ω τ ≠ foldPiecewise base I' ω τ →
        τ ∈ ⋃ k : Fin n, symmDiff (I k) (I' k)
  | 0, _, _, _, _, hne => absurd rfl hne
  | _ + 1, I, I', ω, τ, hne => by
      classical
      dsimp only [foldPiecewise] at hne; by_cases h0 : τ ∈ symmDiff (I 0) (I' 0)
      · exact Set.mem_iUnion.mpr ⟨0, h0⟩
      · have hiff : τ ∈ I 0 ↔ τ ∈ I' 0 := by by_contra h; exact h0 (Set.mem_symmDiff.mpr (by tauto))
        have hsub : foldPiecewise base (fun k ↦ I k.succ) (fun k ↦ ω k.succ) τ ≠
            foldPiecewise base (fun k ↦ I' k.succ) (fun k ↦ ω k.succ) τ := by
          by_cases hI0 : τ ∈ I 0
          · rw [Set.piecewise_eq_of_mem _ _ _ hI0,
              Set.piecewise_eq_of_mem _ _ _ (hiff.mp hI0)] at hne; exact absurd rfl hne
          · rw [Set.piecewise_eq_of_notMem _ _ _ hI0,
              Set.piecewise_eq_of_notMem _ _ _ (fun h ↦ hI0 (hiff.mpr h))] at hne; exact hne
        obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (foldPiecewise_ne_subset_symmDiff base
          (fun j ↦ I j.succ) (fun j ↦ I' j.succ) (fun j ↦ ω j.succ) τ hsub)
        exact Set.mem_iUnion.mpr ⟨k.succ, hk⟩

/-- Raw pointwise representative `multiNeedleRaw u_bar t_pts ω c : ℝ → ControlVec m` replacing
`u_bar.toLp` by `ω k` on `needleInterval t_pts c k`. -/
noncomputable def multiNeedleRaw {T : ℝ} {m : ℕ} {U : Set (ControlVec m)}
    (u_bar : AdmissibleControl T m U) {r : ℕ} (t_pts : Fin r → ℝ)
    (ω : Fin r → ControlVec m) (c : EuclideanSpace ℝ (Fin r)) : ℝ → ControlVec m :=
  foldPiecewise u_bar.toLp (needleInterval t_pts c) ω

/-- Almost-everywhere strong measurability of `multiNeedleRaw`. -/
theorem aestronglyMeasurable_multiNeedleRaw {T : ℝ} {m : ℕ} {U : Set (ControlVec m)}
    (u_bar : AdmissibleControl T m U) {r : ℕ} (t_pts : Fin r → ℝ)
    (ω : Fin r → ControlVec m) (c : EuclideanSpace ℝ (Fin r)) :
    AEStronglyMeasurable (multiNeedleRaw u_bar t_pts ω c)
      (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) T)) :=
  aestronglyMeasurable_foldPiecewise (Lp.aestronglyMeasurable u_bar.toLp)
    (needleInterval t_pts c) (measurableSet_needleInterval t_pts c) ω

/-- Membership preservation `multiNeedleRaw ... τ ∈ U` whenever `u_bar.toLp τ ∈ U`. -/
theorem multiNeedleRaw_mem {T : ℝ} {m : ℕ} {U : Set (ControlVec m)}
    (u_bar : AdmissibleControl T m U) {r : ℕ} (t_pts : Fin r → ℝ)
    (ω : Fin r → ControlVec m) (hω : ∀ k, ω k ∈ U) (c : EuclideanSpace ℝ (Fin r))
    {τ : ℝ} (hτ : u_bar.toLp τ ∈ U) :
    multiNeedleRaw u_bar t_pts ω c τ ∈ U :=
  foldPiecewise_mem (needleInterval t_pts c) ω hω τ hτ

/-- Evaluation of `multiNeedleRaw` on `needleInterval t_pts c k` when needle intervals are
pairwise disjoint. -/
theorem multiNeedleRaw_eq_of_mem {T : ℝ} {m : ℕ} {U : Set (ControlVec m)}
    (u_bar : AdmissibleControl T m U) {r : ℕ} (t_pts : Fin r → ℝ)
    (ω : Fin r → ControlVec m) (c : EuclideanSpace ℝ (Fin r))
    (hdisj : Pairwise (Disjoint on needleInterval t_pts c))
    {k : Fin r} {τ : ℝ} (hτ : τ ∈ needleInterval t_pts c k) :
    multiNeedleRaw u_bar t_pts ω c τ = ω k :=
  foldPiecewise_eq_of_mem u_bar.toLp (needleInterval t_pts c) ω hdisj k τ hτ

/-- Evaluation of `multiNeedleRaw` outside all needle intervals equals `u_bar.toLp`. -/
theorem multiNeedleRaw_eq_base_of_notMem {T : ℝ} {m : ℕ} {U : Set (ControlVec m)}
    (u_bar : AdmissibleControl T m U) {r : ℕ} (t_pts : Fin r → ℝ)
    (ω : Fin r → ControlVec m) (c : EuclideanSpace ℝ (Fin r))
    {τ : ℝ} (hnot : ∀ k : Fin r, τ ∉ needleInterval t_pts c k) :
    multiNeedleRaw u_bar t_pts ω c τ = u_bar.toLp τ :=
  foldPiecewise_eq_base_of_notMem u_bar.toLp (needleInterval t_pts c) ω τ hnot

private lemma memLp_multiNeedleRaw {T : ℝ} (_hT : 0 ≤ T) {m : ℕ} {U : Set (ControlVec m)}
    (hU : IsCompact U) (u_bar : AdmissibleControl T m U) {r : ℕ} (t_pts : Fin r → ℝ)
    (ω : Fin r → ControlVec m) (hω : ∀ k, ω k ∈ U) (c : EuclideanSpace ℝ (Fin r)) :
    MemLp (multiNeedleRaw u_bar t_pts ω c) 2
      (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) T)) := by
  have : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) T)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  obtain ⟨R_U, hR_U⟩ := hU.isBounded.exists_norm_le
  refine MemLp.of_bound (aestronglyMeasurable_multiNeedleRaw u_bar t_pts ω c) (max R_U 0) ?_
  filter_upwards [u_bar.ae_mem] with τ hτ
  exact (hR_U _ (multiNeedleRaw_mem u_bar t_pts ω hω c hτ)).trans (le_max_left _ _)

/-- Stacked disjoint multi-needle control variation `c ↦ u_c ∈ AdmissibleControl T m U`
perturbing `u_bar` to `ω k` on disjoint subintervals shrinking to `t_pts k` as `c → 0`. -/
noncomputable def multiNeedleControl {T : ℝ} (hT : 0 ≤ T) {m : ℕ} {U : Set (ControlVec m)}
    (hU : IsCompact U) (u_bar : AdmissibleControl T m U) {r : ℕ} (t_pts : Fin r → ℝ)
    (ω : Fin r → ControlVec m) (hω : ∀ k, ω k ∈ U)
    (c : EuclideanSpace ℝ (Fin r)) : AdmissibleControl T m U where
  toLp := (memLp_multiNeedleRaw hT hU u_bar t_pts ω hω c).toLp
  ae_mem := by
    filter_upwards [(memLp_multiNeedleRaw hT hU u_bar t_pts ω hω c).coeFn_toLp, u_bar.ae_mem]
      with τ hτ1 hτ2
    rw [hτ1]; exact multiNeedleRaw_mem u_bar t_pts ω hω c hτ2

/-- Almost-everywhere equality between `(multiNeedleControl ... c).toLp` and `multiNeedleRaw`. -/
theorem multiNeedleControl_ae_eq_raw {T : ℝ} (hT : 0 ≤ T) {m : ℕ} {U : Set (ControlVec m)}
    (hU : IsCompact U) (u_bar : AdmissibleControl T m U) {r : ℕ} (t_pts : Fin r → ℝ)
    (ω : Fin r → ControlVec m) (hω : ∀ k, ω k ∈ U) (c : EuclideanSpace ℝ (Fin r)) :
    ∀ᵐ τ ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) T)),
      (multiNeedleControl hT hU u_bar t_pts ω hω c).toLp τ =
        multiNeedleRaw u_bar t_pts ω c τ :=
  (memLp_multiNeedleRaw hT hU u_bar t_pts ω hω c).coeFn_toLp

/-- At `c = 0`, `multiNeedleControl` equals the reference control `u_bar`. -/
@[simp, grind =]
theorem multiNeedleControl_zero {T : ℝ} (hT : 0 ≤ T) {m : ℕ} {U : Set (ControlVec m)}
    (hU : IsCompact U) (u_bar : AdmissibleControl T m U) {r : ℕ} (t_pts : Fin r → ℝ)
    (ω : Fin r → ControlVec m) (hω : ∀ k, ω k ∈ U) :
    multiNeedleControl hT hU u_bar t_pts ω hω 0 = u_bar := by
  ext1; refine Lp.ext ?_
  filter_upwards [multiNeedleControl_ae_eq_raw hT hU u_bar t_pts ω hω 0] with τ hτ
  rw [hτ]; exact foldPiecewise_eq_base_of_empty u_bar.toLp _ ω (needleInterval_zero t_pts) τ

end NeedleIntervals

/-! ### 3. Control Continuity and $O(\|c\|)$ Trajectory Stability -/

section NeedleStability

/-- Quantitative `L²` continuity bound for `multiNeedleControl` across all `c, c' ∈ ℝ^r`. -/
theorem dist_multiNeedleControl_le {T : ℝ} (hT : 0 ≤ T) {m : ℕ} {U : Set (ControlVec m)}
    (hU : IsCompact U) (u_bar : AdmissibleControl T m U) {r : ℕ} (t_pts : Fin r → ℝ)
    (ω : Fin r → ControlVec m) (hω : ∀ k, ω k ∈ U) :
    ∃ K ≥ 0, ∀ c c' : EuclideanSpace ℝ (Fin r),
      dist (multiNeedleControl hT hU u_bar t_pts ω hω c)
        (multiNeedleControl hT hU u_bar t_pts ω hω c') ≤ K * Real.sqrt ‖c - c'‖ := by
  obtain ⟨R_U, hR_U⟩ := hU.isBounded.exists_norm_le
  set R_U' : ℝ := max R_U 0; set K : ℝ := Real.sqrt (8 * (r : ℝ) ^ 2 * R_U' ^ 2)
  refine ⟨K, Real.sqrt_nonneg _, fun c c' ↦ ?_⟩; set μ : Measure ℝ := volume.restrict (Set.Icc 0 T)
  have : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  let u := multiNeedleControl hT hU u_bar t_pts ω hω c
  let u' := multiNeedleControl hT hU u_bar t_pts ω hω c'; rw [AdmissibleControl.dist_def]
  let S : Set ℝ := ⋃ k : Fin r, symmDiff (needleInterval t_pts c k) (needleInterval t_pts c' k)
  have hS_meas : MeasurableSet S := MeasurableSet.iUnion fun k ↦
    (measurableSet_needleInterval t_pts c k).symmDiff (measurableSet_needleInterval t_pts c' k)
  have hμS : μ S ≤ ENNReal.ofReal (2 * (r : ℝ) ^ 2 * ‖c - c'‖) :=
    (Measure.restrict_le_self S).trans ((measure_iUnion_fintype_le _ _).trans
      ((Finset.sum_le_sum fun k _ ↦ volume_symmDiff_needleInterval_le t_pts c c' k).trans_eq (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast r, ← ENNReal.ofReal_mul (Nat.cast_nonneg r)]; congr 1; ring)))
  have hdiff_ae : ∀ᵐ τ ∂μ, ‖(u.toLp - u'.toLp) τ‖ ≤ S.indicator (fun _ ↦ 2 * R_U') τ := by
    filter_upwards [Lp.coeFn_sub u.toLp u'.toLp,
      multiNeedleControl_ae_eq_raw hT hU u_bar t_pts ω hω c,
      multiNeedleControl_ae_eq_raw hT hU u_bar t_pts ω hω c', u_bar.ae_mem]
      with τ hsub hu_coe hu'_coe hτ_bar
    rw [hsub, Pi.sub_apply]; dsimp only [u, u']; rw [hu_coe, hu'_coe]
    by_cases hτS : τ ∈ S
    · rw [Set.indicator_of_mem hτS]
      have h1 := (hR_U _ (multiNeedleRaw_mem u_bar t_pts ω hω c hτ_bar)).trans (le_max_left R_U 0)
      have h2 := (hR_U _ (multiNeedleRaw_mem u_bar t_pts ω hω c' hτ_bar)).trans (le_max_left R_U 0)
      exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
    · rw [Set.indicator_of_notMem hτS]
      have heq : multiNeedleRaw u_bar t_pts ω c τ = multiNeedleRaw u_bar t_pts ω c' τ := by
        by_contra hne; exact hτS (foldPiecewise_ne_subset_symmDiff u_bar.toLp
          (needleInterval t_pts c) (needleInterval t_pts c') ω τ hne)
      rw [heq, sub_self, norm_zero]
  have hsq : ‖u.toLp - u'.toLp‖ ^ 2 ≤ (K * Real.sqrt ‖c - c'‖) ^ 2 := by
    have hnorm_eq : ‖u.toLp - u'.toLp‖ ^ 2 = ∫ τ, ‖(u.toLp - u'.toLp) τ‖ ^ 2 ∂μ := by
      rw [Lp.norm_def, (Lp.memLp (u.toLp - u'.toLp)).eLpNorm_eq_integral_rpow_norm
        (p := 2) (by norm_num) ENNReal.coe_ne_top]; simp only [ENNReal.toReal_ofNat]
      have hint_nn : 0 ≤ ∫ τ, ‖(u.toLp - u'.toLp) τ‖ ^ (2 : ℝ) ∂μ :=
        integral_nonneg fun τ ↦ Real.rpow_nonneg (norm_nonneg ((u.toLp - u'.toLp) τ)) 2
      rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hint_nn _), ← Real.rpow_natCast _ 2,
        ← Real.rpow_mul hint_nn]; norm_num
    have hint_diff : Integrable (fun τ ↦ ‖(u.toLp - u'.toLp) τ‖ ^ 2) μ :=
      ((Lp.memLp (u.toLp - u'.toLp)).integrable_norm_rpow (by norm_num) ENNReal.coe_ne_top).congr
        (Eventually.of_forall fun τ ↦ by simp)
    have hint_le : ∫ τ, ‖(u.toLp - u'.toLp) τ‖ ^ 2 ∂μ ≤
        (2 * R_U') ^ 2 * (2 * (r : ℝ) ^ 2 * ‖c - c'‖) := by
      refine (integral_mono_ae hint_diff ((integrable_const ((2 * R_U') ^ 2)).indicator hS_meas)
        ?_).trans ((by rw [integral_indicator hS_meas, setIntegral_const, smul_eq_mul, mul_comm] :
          (∫ τ, S.indicator (fun _ ↦ (2 * R_U') ^ 2) τ ∂μ) = (2 * R_U') ^ 2 * μ.real S) ▸
          mul_le_mul_of_nonneg_left ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hμS).trans_eq
            (ENNReal.toReal_ofReal (by positivity))) (by positivity))
      filter_upwards [hdiff_ae] with τ hτ; by_cases hτS : τ ∈ S
      · simp only [Set.indicator_of_mem hτS] at hτ ⊢; exact pow_le_pow_left₀ (norm_nonneg _) hτ 2
      · simp only [Set.indicator_of_notMem hτS] at hτ ⊢
        rw [norm_le_zero_iff.mp hτ, norm_zero]; norm_num
    rw [hnorm_eq]; refine hint_le.trans_eq ?_; dsimp only [K]; symm
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 8 * (r : ℝ) ^ 2 * R_U' ^ 2),
      Real.sq_sqrt (norm_nonneg _)]; ring
  exact le_of_sq_le_sq hsq (by positivity)

/-- Continuity of `multiNeedleControl` on `nonnegOrthant r ∩ Metric.ball 0 δ` for some `δ > 0`. -/
theorem continuousOn_multiNeedleControl {T : ℝ} (hT : 0 ≤ T) {m : ℕ} {U : Set (ControlVec m)}
    (hU : IsCompact U) (u_bar : AdmissibleControl T m U) {r : ℕ} (t_pts : Fin r → ℝ)
    (ht_mem : ∀ k : Fin r, t_pts k ∈ Set.Ioo 0 T)
    (ω : Fin r → ControlVec m) (hω : ∀ k, ω k ∈ U) :
    ∃ δ > 0, ContinuousOn (multiNeedleControl hT hU u_bar t_pts ω hω)
      (nonnegOrthant r ∩ Metric.ball 0 δ) := by
  obtain ⟨δ, hδ, _⟩ := needleInterval_disjoint_and_subset t_pts ht_mem
  obtain ⟨K, _hK_nn, hdist⟩ := dist_multiNeedleControl_le hT hU u_bar t_pts ω hω
  refine ⟨δ, hδ, Metric.continuousOn_iff.2 fun c _ ε hε ↦
    ⟨ε ^ 2 / (K + 1) ^ 2, by positivity, fun c' _ hc' ↦ ?_⟩⟩
  have h1 : dist (multiNeedleControl hT hU u_bar t_pts ω hω c')
      (multiNeedleControl hT hU u_bar t_pts ω hω c) ≤ K * Real.sqrt (dist c' c) := by
    simpa only [dist_eq_norm] using hdist c' c
  have h2 : K * Real.sqrt (dist c' c) ≤ (K + 1) * Real.sqrt (dist c' c) :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.sqrt_nonneg _)
  have h3 : (K + 1) * Real.sqrt (dist c' c) < (K + 1) * Real.sqrt (ε ^ 2 / (K + 1) ^ 2) :=
    mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt dist_nonneg hc') (by positivity)
  have h4 : (K + 1) * Real.sqrt (ε ^ 2 / (K + 1) ^ 2) = ε := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_sq hε.le, Real.sqrt_sq (by positivity)]
    exact mul_div_cancel₀ ε (by positivity)
  exact (h1.trans h2).trans_lt (h3.trans_eq h4)

/-- For every `ε₀ > 0`, `multiNeedleControl ... c ∈ Metric.ball u_bar ε₀` for `c ∈ ℝ^r_+`
sufficiently small. -/
theorem exists_delta_multiNeedleControl_mem_ball {T : ℝ} (hT : 0 ≤ T) {m : ℕ}
    {U : Set (ControlVec m)} (hU : IsCompact U) (u_bar : AdmissibleControl T m U)
    {r : ℕ} (t_pts : Fin r → ℝ) (ht_mem : ∀ k : Fin r, t_pts k ∈ Set.Ioo 0 T)
    (ω : Fin r → ControlVec m) (hω : ∀ k, ω k ∈ U) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ δ > 0, ∀ c ∈ nonnegOrthant r ∩ Metric.ball 0 δ,
      multiNeedleControl hT hU u_bar t_pts ω hω c ∈ Metric.ball u_bar ε₀ := by
  obtain ⟨δ, hδ, hcont⟩ := continuousOn_multiNeedleControl hT hU u_bar t_pts ht_mem ω hω
  obtain ⟨δ', hδ', hball⟩ :=
    Metric.continuousOn_iff.1 hcont 0 ⟨fun _ ↦ le_rfl, Metric.mem_ball_self hδ⟩ ε₀ hε₀
  refine ⟨min δ δ', lt_min hδ hδ', fun c ⟨hc_nn, hc_ball⟩ ↦ ?_⟩
  simpa only [multiNeedleControl_zero, Metric.mem_ball] using
    hball c ⟨hc_nn, Metric.ball_subset_ball (min_le_left _ _) hc_ball⟩
      (lt_of_lt_of_le (Metric.mem_ball.1 hc_ball) (min_le_right _ _))

/-- Linear $O(\|c\|)$ $C^0([0, T])$ perturbation bound for multi-needle trajectory variations
when `c ∈ nonnegOrthant r ∩ Metric.ball 0 δ` has pairwise disjoint needle subintervals. -/
theorem norm_ensembleTraj_multiNeedle_sub_le {M N d m : ℕ}
    {F : StateVec d → ControlVec m → StateVec d} (hF : IsRegularDynamics F)
    {T : ℝ} (hT : 0 ≤ T) {U : Set (ControlVec m)} (hU : IsCompact U)
    (u_bar : AdmissibleControl T m U) (x₀ : Fin M → StateVec d)
    (α : Fin M → Fin N → StateVec d) {r : ℕ} (t_pts : Fin r → ℝ)
    (ht_mem : ∀ k : Fin r, t_pts k ∈ Set.Ioo 0 T)
    (ω : Fin r → ControlVec m) (hω : ∀ k, ω k ∈ U) :
    ∃ δ > 0, ∃ C₁ ≥ 0, ∀ c ∈ nonnegOrthant r ∩ Metric.ball 0 δ, ∀ t ∈ Set.Icc 0 T,
      ‖ensembleTraj hF hT hU (multiNeedleControl hT hU u_bar t_pts ω hω c) x₀ α t -
        ensembleTraj hF hT hU u_bar x₀ α t‖ ≤ C₁ * ‖c‖ := by
  obtain ⟨δ₁, hδ₁, hdisj_fn⟩ := needleInterval_disjoint_and_subset t_pts ht_mem
  obtain ⟨R, _hR_nn, hR⟩ := norm_ensembleTraj_le_uniform hF hT hU x₀ α
  obtain ⟨C, hC_pos, hLip⟩ := hF.exists_lipschitz_const
  obtain ⟨R_U, hR_U⟩ := hU.isBounded.exists_norm_le
  let R_U' : ℝ := max R_U 0; let k_max : ℝ := C * (R_U' + 1)
  have hk_pos : 0 < k_max := by positivity
  obtain ⟨M_F, hM_F⟩ :=
    ((isCompact_closedBall 0 R).prod hU).exists_bound_of_continuousOn hF.continuous.continuousOn
  let M_F' : ℝ := max M_F 0; let C_ij : ℝ := 2 * M_F' * (r : ℝ) * Real.exp (k_max * T)
  let C₁ : ℝ := ((M * N : ℕ) : ℝ) * C_ij
  refine ⟨δ₁, hδ₁, C₁, by positivity, fun c hc t ht ↦ ?_⟩
  obtain ⟨_hdisj, _hsub_Ioo, _⟩ := hdisj_fn c hc
  let u_c := multiNeedleControl hT hU u_bar t_pts ω hω c
  let X_c := ensembleTraj hF hT hU u_c x₀ α; let X_bar := ensembleTraj hF hT hU u_bar x₀ α
  have hcoord_le : ∀ i j, ‖X_c t i j - X_bar t i j‖ ≤ C_ij * ‖c‖ := by
    intro i j; let γ := particleTraj hF hT hU u_c (x₀ i + α i j)
    let γ_bar := particleTraj hF hT hU u_bar (x₀ i + α i j)
    have hcar_u := (isCaratheodoryLipschitzOn_particle hF hT hU u_c).choose_spec.2
    have hcar_bar := (isCaratheodoryLipschitzOn_particle hF hT hU u_bar).choose_spec.2
    have hcar_const : ODE.IsCaratheodoryLipschitzOn (fun s x ↦ F x (u_c.toLp s)) 0 T
        (fun _ ↦ k_max) := by
      refine (ODE.isCaratheodoryLipschitzOn_iff _ _ _ _).2 ⟨hT,
        integrableOn_const (C := k_max) (hs := measure_Icc_lt_top.ne),
        Eventually.of_forall fun _ ↦ hk_pos.le, hcar_u.aestronglyMeasurable,
        hcar_u.integrableOn_zero, ?_⟩
      filter_upwards [u_c.ae_mem] with s hs x y
      have hωs : ‖u_c.toLp s‖ ≤ R_U' := (hR_U (u_c.toLp s) hs).trans (le_max_left _ _)
      exact (hLip x y (u_c.toLp s)).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) hC_pos.le) (norm_nonneg _))
    have hgr := ODE.norm_sub_le_of_eq_add_intervalIntegral
      (f₁ := fun s x ↦ F x (u_c.toLp s)) (f₂ := fun s x ↦ F x (u_bar.toLp s)) hcar_const
      (continuousOn_particleTraj hF hT hU u_c (x₀ i + α i j))
      (continuousOn_particleTraj hF hT hU u_bar (x₀ i + α i j))
      (hcar_bar.integrableOn_comp (continuousOn_particleTraj hF hT hU u_bar (x₀ i + α i j)))
      (fun s hs ↦ particleTraj_initial _ _ _ _ _ ▸
        particleTraj_eq_add_intervalIntegral hF hT hU u_c _ s hs)
      (fun s hs ↦ particleTraj_initial _ _ _ _ _ ▸
        particleTraj_eq_add_intervalIntegral hF hT hU u_bar _ s hs) t ht
    rw [particleTraj_initial, particleTraj_initial, sub_self, norm_zero, zero_add,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm t k_max] at hgr
    let μ : Measure ℝ := volume.restrict (Set.Icc 0 T)
    have : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
    let diffF : ℝ → ℝ := fun s ↦ ‖F (γ_bar s) (u_c.toLp s) - F (γ_bar s) (u_bar.toLp s)‖
    have hdiff_int : IntegrableOn diffF (Set.Icc 0 T) :=
      ((hcar_u.integrableOn_comp (continuousOn_particleTraj hF hT hU u_bar (x₀ i + α i j))).sub
        (hcar_bar.integrableOn_comp (continuousOn_particleTraj hF hT hU u_bar (x₀ i + α i j)))).norm
    let U_needles : Set ℝ := ⋃ k : Fin r, needleInterval t_pts c k
    have hU_meas : MeasurableSet U_needles :=
      MeasurableSet.iUnion (measurableSet_needleInterval t_pts c)
    have hpt_ae : ∀ᵐ s ∂μ, diffF s ≤ U_needles.indicator (fun _ ↦ 2 * M_F') s := by
      filter_upwards [multiNeedleControl_ae_eq_raw hT hU u_bar t_pts ω hω c,
        u_bar.ae_mem, ae_restrict_mem measurableSet_Icc] with s hs_coe hs_bar hsT
      dsimp only [diffF, u_c]; rw [hs_coe]; by_cases hsU : s ∈ U_needles
      · rw [Set.indicator_of_mem hsU]
        have hγ_mem : γ_bar s ∈ Metric.closedBall 0 R := by
          rw [Metric.mem_closedBall, dist_zero_right]
          exact ((PiLp.norm_apply_le (X_bar s i) j).trans
            (PiLp.norm_apply_le (X_bar s) i)).trans (hR u_bar s hsT)
        have h1 := (hM_F (γ_bar s, multiNeedleRaw u_bar t_pts ω c s)
          ⟨hγ_mem, multiNeedleRaw_mem u_bar t_pts ω hω c hs_bar⟩).trans (le_max_left M_F 0)
        have h2 := (hM_F (γ_bar s, u_bar.toLp s) ⟨hγ_mem, hs_bar⟩).trans (le_max_left M_F 0)
        exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
      · rw [Set.indicator_of_notMem hsU]
        rw [multiNeedleRaw_eq_base_of_notMem u_bar t_pts ω c
          (fun k hk ↦ hsU (Set.mem_iUnion.mpr ⟨k, hk⟩)), sub_self, norm_zero]
    have hint_T : (∫ s in 0..T, diffF s) ≤ 2 * M_F' * (r : ℝ) * ‖c‖ := by
      rw [intervalIntegral.integral_of_le hT, setIntegral_congr_set Ioc_ae_eq_Icc]
      have hm := integral_mono_ae hdiff_int ((integrable_const (2 * M_F')).indicator hU_meas) hpt_ae
      rw [integral_indicator hU_meas, setIntegral_const, Measure.real,
        smul_eq_mul, mul_comm (μ U_needles).toReal] at hm
      have hle_enn : μ U_needles ≤ ENNReal.ofReal ((r : ℝ) * ‖c‖) :=
        (Measure.restrict_le_self U_needles).trans ((measure_iUnion_fintype_le _ _).trans
          ((by simp_rw [volume_needleInterval]; exact (ENNReal.ofReal_sum_of_nonneg
            fun k _ ↦ hc.1 k).symm : ∑ k : Fin r, volume (needleInterval t_pts c k) =
            ENNReal.ofReal (∑ k : Fin r, c k)) ▸ ENNReal.ofReal_le_ofReal (sum_coord_le_norm c)))
      exact hm.trans ((mul_le_mul_of_nonneg_left
        ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn).trans_eq
          (ENNReal.toReal_ofReal (by positivity))) (by positivity)).trans_eq
        (by ring))
    exact hgr.trans ((mul_le_mul ((intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hdiff_int)).trans hint_T)
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 hk_pos.le))
      (Real.exp_nonneg _) (by positivity)).trans_eq (by dsimp only [C_ij]; ring))
  change ‖X_c t - X_bar t‖ ≤ C₁ * ‖c‖
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), PiLp.norm_sq_eq_of_L2]
  have hinner : ∀ i : Fin M,
      ‖(X_c t - X_bar t).ofLp i‖ ^ 2 = ∑ j : Fin N, ‖X_c t i j - X_bar t i j‖ ^ 2 :=
    fun i ↦ by rw [PiLp.norm_sq_eq_of_L2]; rfl
  simp_rw [hinner]
  have hMN : ((M * N : ℕ) : ℝ) ≤ ((M * N : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast Nat.le_self_pow (by norm_num : 2 ≠ 0) (M * N)
  exact (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ sq_le_sq'
    (by linarith [norm_nonneg (X_c t i j - X_bar t i j), show 0 ≤ C_ij * ‖c‖ by positivity])
    (hcoord_le i j)).trans_eq ((by
      simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_mul]; ring :
      ∑ _i : Fin M, ∑ _j : Fin N, (C_ij * ‖c‖) ^ 2 = ((M * N : ℕ) : ℝ) * (C_ij * ‖c‖) ^ 2))
    |>.trans ((mul_le_mul_of_nonneg_right hMN (sq_nonneg (C_ij * ‖c‖))).trans_eq
      (by dsimp only [C₁]; ring))

end NeedleStability

end Papers.arxiv_2310_17584

end
