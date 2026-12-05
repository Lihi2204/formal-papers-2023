module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mumtaz Hussain, Benjamin Ward, "Liminf
   approximation sets for abstract rationals", arXiv:2309.13338,
   https://arxiv.org/abs/2309.13338, DOI: https://doi.org/10.1007/s00209-025-03841-4. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.IntervalMap.AffineCantorSet
public import Papers.arxiv_2309_13338.Defs

/-!
# Hausdorff Dimension Upper Bound for Liminf Approximation Sets

Upper bound on the Hausdorff dimension of weighted liminf approximation sets `liminfApproxSet` and
`eventuallyLiminfApproxSet` on finite products of totally bounded open-ball Ahlfors-regular metric
spaces, requiring only eventual separation (not compactness or maximality).

## Main declarations

- `Papers.arxiv_2309_13338.dimH_liminfApproxSet_shift_le`: Hausdorff dimension upper bound for
  any left-shifted liminf approximation set `liminfApproxSet β P (fun j ↦ S (j + t)) τ`.
- `Papers.arxiv_2309_13338.dimH_liminfApproxSet_le`: Hausdorff dimension upper bound for
  `liminfApproxSet β P S τ`.
- `Papers.arxiv_2309_13338.dimH_eventuallyLiminfApproxSet_le`: Hausdorff dimension upper bound for
  `eventuallyLiminfApproxSet β P S τ`, deduced from countable stability over all left shifts.
- `Papers.arxiv_2309_13338.dimH_liminfApproxSet_le_of_forall_growthRatio_ge`: convenience upper
  bound when `1 < β (S 0)` and `h ≤ growthRatio (β ∘ S) j` hold globally for all `j : ℕ`.

## Source correspondence

- `liminf_approximation.tex`: Section 3.2 (upper bound of
  `\label{main}`), Section 1.3.

## Formalization Notes

- In `\label{main}` and `\label{corollary}` (and Section 3.2), the source writes `liminf` instead of
  `limsup` for the cumulative logarithmic ratio exponent `α_S`; the upper bound holds sharply with
  `Filter.limsup (cumLogRatio (β ∘ S)) Filter.atTop` (with the `limsup` realized along an extracted
  subsequence).
- The iterative rectangle-counting step in Section 3.2 uses `2 * (β (S m)) ^ (-τ i)` as the ball
  radius around each parent center `p i` (accounting for the intersection of open balls of radii
  `(β (S m)) ^ (-τ i)` and `(β (S (m + 1))) ^ (-τ i)` via the triangle inequality) together with the
  Ahlfors scale-horizon condition `3 / 2 * (2 * (β (S m)) ^ (-τ i)) < r₀ i`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace Papers.arxiv_2309_13338

section UpperBoundHelpers

private lemma secondCountableTopology_of_totallyBounded_univ {X : Type*} [MetricSpace X]
    (hTB : TotallyBounded (Set.univ : Set X)) : SecondCountableTopology X := by
  have _ : TopologicalSpace.SeparableSpace X :=
    TopologicalSpace.isSeparable_univ_iff.mp hTB.isSeparable
  exact UniformSpace.secondCountable_of_separable X

private lemma ediam_pi_ball_le {ι : Type*} [Fintype ι] {F : ι → Type*}
    [∀ i, PseudoMetricSpace (F i)] (y : ∀ i, F i) {ρ : ℝ} (hρ : 0 < ρ) :
    Metric.ediam (Set.univ.pi fun i ↦ Metric.ball (y i) ρ) ≤ ENNReal.ofReal (2 * ρ) := by
  refine Metric.ediam_le_of_forall_dist_le fun x₁ hx₁ x₂ hx₂ ↦ ?_
  rw [dist_pi_le_iff (by linarith)]
  intro i
  have h1 : dist (x₁ i) (y i) < ρ := Metric.mem_ball.mp (hx₁ i (Set.mem_univ i))
  have h2 : dist (x₂ i) (y i) < ρ := Metric.mem_ball.mp (hx₂ i (Set.mem_univ i))
  rw [dist_comm] at h2
  linarith [dist_triangle (x₁ i) (y i) (x₂ i)]

private lemma exists_lt_of_forall_lt {ι : Type*} [Finite ι] [Nonempty ι] {τ : ι → ℝ} {h : ℝ}
    (hτ_gt : ∀ i, 1 < τ i) (hτ_lt : ∀ i, τ i < h) :
    ∃ h', 1 < h' ∧ h' < h ∧ ∀ i, τ i < h' := by
  classical
  have _ := Fintype.ofFinite ι
  set M : ℝ := Finset.univ.sup' Finset.univ_nonempty τ
  have hM_gt : 1 < M := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact (hτ_gt i₀).trans_le (Finset.le_sup' τ (Finset.mem_univ i₀))
  have hM_lt : M < h := (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ hτ_lt i
  refine ⟨(M + h) / 2, by linarith, by linarith, fun i ↦ ?_⟩
  exact (Finset.le_sup' τ (Finset.mem_univ i)).trans_lt (by linarith)

private lemma rpow_neg_lt_of_growthRatio_ge {b₁ b₂ τ h' : ℝ}
    (hb₁ : 1 < b₁) (hb₂ : 0 < b₂) (hτh : τ < h')
    (hgrow : h' ≤ Real.log b₂ / Real.log b₁) :
    b₂⁻¹ < b₁ ^ (-τ) := by
  have hlog₁ : 0 < Real.log b₁ := Real.log_pos hb₁
  have hlog₂ : h' * Real.log b₁ ≤ Real.log b₂ := (le_div_iff₀ hlog₁).mp hgrow
  have hlt : τ * Real.log b₁ < Real.log b₂ :=
    (mul_lt_mul_of_pos_right hτh hlog₁).trans_le hlog₂
  have hpow : b₁ ^ τ < b₂ := by
    rw [Real.rpow_def_of_pos (zero_lt_one.trans hb₁), ← Real.exp_log hb₂]
    exact Real.exp_lt_exp.mpr (by linarith)
  rw [Real.rpow_neg (zero_lt_one.trans hb₁).le]
  exact inv_strictAnti₀ (Real.rpow_pos_of_pos (zero_lt_one.trans hb₁) τ) hpow

private lemma tendsto_rpow_neg_zero {b : ℕ → ℝ} {τ : ℝ} (hτ : 0 < τ)
    (hb : Tendsto b atTop atTop) :
    Tendsto (fun j ↦ (b j) ^ (-τ)) atTop (𝓝 0) := by
  have hpow : Tendsto (fun j ↦ (b j) ^ τ) atTop atTop :=
    (tendsto_rpow_atTop hτ).comp hb
  refine (tendsto_inv_atTop_zero.comp hpow).congr' ?_
  filter_upwards [hb.eventually (Filter.eventually_ge_atTop (0 : ℝ))] with j hj
  exact (Real.rpow_neg hj τ).symm

/-- Telescoping identity combining consecutive `β (S (j + 1)) ^ (∑ i, δ i)` and
`β (S j) ^ (-∑ i, τ i * δ i)` factors along `Finset.Ico j₀ m`. -/
private lemma prod_Ico_rpow_telescope {ι : Type*} [Fintype ι] {b : ℕ → ℝ} {δ τ : ι → ℝ} {j₀ m : ℕ}
    (hb_pos : ∀ j ≥ j₀, 0 < b j) (hm : j₀ ≤ m) :
    (b j₀) ^ (∑ i, δ i) *
      (∏ j ∈ Finset.Ico j₀ m, (b (j + 1)) ^ (∑ i, δ i) * (b j) ^ (-∑ i, τ i * δ i)) =
    (b m) ^ (∑ i, δ i) *
      ∏ j ∈ Finset.Ico j₀ m, (b j) ^ (-∑ i, (τ i - 1) * δ i) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction d with
  | zero => simp
  | succ d ih =>
    set m₁ : ℕ := j₀ + d
    have hm₁ : j₀ ≤ m₁ := Nat.le_add_right j₀ d
    have hb₁ : 0 < b m₁ := hb_pos m₁ hm₁
    rw [show j₀ + (d + 1) = m₁ + 1 by omega,
      Finset.prod_Ico_succ_top hm₁, Finset.prod_Ico_succ_top hm₁]
    have hcomb : (b m₁) ^ (∑ i, δ i) * (b m₁) ^ (-∑ i, τ i * δ i) =
        (b m₁) ^ (-∑ i, (τ i - 1) * δ i) := by
      rw [← Real.rpow_add hb₁]
      congr 1
      have hsub : ∑ i, (τ i - 1) * δ i = (∑ i, τ i * δ i) - ∑ i, δ i := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      linarith
    calc (b j₀) ^ (∑ i, δ i) *
          ((∏ j ∈ Finset.Ico j₀ m₁, (b (j + 1)) ^ (∑ i, δ i) * (b j) ^ (-∑ i, τ i * δ i)) *
            ((b (m₁ + 1)) ^ (∑ i, δ i) * (b m₁) ^ (-∑ i, τ i * δ i)))
        = ((b j₀) ^ (∑ i, δ i) *
            ∏ j ∈ Finset.Ico j₀ m₁, (b (j + 1)) ^ (∑ i, δ i) * (b j) ^ (-∑ i, τ i * δ i)) *
            ((b (m₁ + 1)) ^ (∑ i, δ i) * (b m₁) ^ (-∑ i, τ i * δ i)) := by ring
      _ = ((b m₁) ^ (∑ i, δ i) *
            ∏ j ∈ Finset.Ico j₀ m₁, (b j) ^ (-∑ i, (τ i - 1) * δ i)) *
            ((b (m₁ + 1)) ^ (∑ i, δ i) * (b m₁) ^ (-∑ i, τ i * δ i)) := by rw [ih]
      _ = (b (m₁ + 1)) ^ (∑ i, δ i) *
            ((∏ j ∈ Finset.Ico j₀ m₁, (b j) ^ (-∑ i, (τ i - 1) * δ i)) *
              ((b m₁) ^ (∑ i, δ i) * (b m₁) ^ (-∑ i, τ i * δ i))) := by ring
      _ = (b (m₁ + 1)) ^ (∑ i, δ i) *
            ((∏ j ∈ Finset.Ico j₀ m₁, (b j) ^ (-∑ i, (τ i - 1) * δ i)) *
              (b m₁) ^ (-∑ i, (τ i - 1) * δ i)) := by rw [hcomb]

/-- Inductive finite-center cover for `⋂ j ∈ Finset.Icc j₀ m, prodLayer β P (S j) τ` with a
telescoped cardinality bound. -/
private lemma exists_active_centers_le {ι 𝒩 : Type*} [Fintype ι]
    {F : ι → Type*} [∀ i, MetricSpace (F i)] [∀ i, MeasurableSpace (F i)]
    [∀ i, OpensMeasurableSpace (F i)]
    (hTB : ∀ i, TotallyBounded (Set.univ : Set (F i)))
    {μ : ∀ i, Measure (F i)} {δ C r₀ : ι → ℝ}
    (hreg : ∀ i, IsOpenBallAhlforsRegularWith (μ i) (δ i) (C i) (r₀ i))
    {β : 𝒩 → ℝ} {P : ∀ i, 𝒩 → Set (F i)} {S : ℕ → 𝒩} {τ : ι → ℝ} {j₀ : ℕ}
    (hβ_one : ∀ j ≥ j₀, 1 < β (S j))
    (hP_sep : ∀ j ≥ j₀, ∀ i, Metric.IsSeparatedBy (β (S j))⁻¹ (P i (S j)))
    (hstep_rad : ∀ j ≥ j₀, ∀ i, (β (S (j + 1)))⁻¹ ≤ 2 * (β (S j)) ^ (-τ i))
    (hstep_shrink : ∀ j ≥ j₀, ∀ i, (β (S (j + 1))) ^ (-τ i) ≤ (β (S j)) ^ (-τ i))
    (hstep_hor : ∀ j ≥ j₀, ∀ i, 3 * (β (S j)) ^ (-τ i) < r₀ i) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧
      ∀ m ≥ j₀, ∃ A : Finset (∀ i, F i),
        (⋂ j ∈ Finset.Icc j₀ m, prodLayer β P (S j) τ) ⊆
          ⋃ p ∈ A, Set.univ.pi (fun i ↦ Metric.ball (p i) ((β (S m)) ^ (-τ i))) ∧
        (A.card : ℝ) ≤
          C₀ * (∏ i, (C i) ^ 2 * (6 : ℝ) ^ (δ i)) ^ (m - j₀) *
            (β (S m)) ^ (∑ i, δ i) *
            ∏ j ∈ Finset.Ico j₀ m, (β (S j)) ^ (-∑ i, (τ i - 1) * δ i) := by
  classical
  set K : ℝ := ∏ i, (C i) ^ 2 * (6 : ℝ) ^ (δ i)
  have hK_pos : 0 < K := Finset.prod_pos fun i _ ↦
    mul_pos (pow_pos (hreg i).C_pos 2) (Real.rpow_pos_of_pos (by norm_num) (δ i))
  have hfin₀ : ∀ i, (P i (S j₀)).Finite := fun i ↦
    finite_of_isSeparatedBy_totallyBounded (hP_sep j₀ le_rfl i)
      (inv_pos.mpr (zero_lt_one.trans (hβ_one j₀ le_rfl))) (hTB i)
  set A₀ : Finset (∀ i, F i) := Fintype.piFinset fun i ↦ (hfin₀ i).toFinset
  have hstep_ind : ∀ m ≥ j₀, ∃ A : Finset (∀ i, F i),
      (⋂ j ∈ Finset.Icc j₀ m, prodLayer β P (S j) τ) ⊆
        ⋃ p ∈ A, Set.univ.pi (fun i ↦ Metric.ball (p i) ((β (S m)) ^ (-τ i))) ∧
      (A.card : ℝ) ≤
        (A₀.card : ℝ) * K ^ (m - j₀) *
          (∏ j ∈ Finset.Ico j₀ m, (β (S (j + 1))) ^ (∑ i, δ i) *
            (β (S j)) ^ (-∑ i, τ i * δ i)) := by
    intro m hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    clear hm
    rw [Nat.add_sub_cancel_left]
    induction d with
    | zero =>
      refine ⟨A₀, ?_, ?_⟩
      · intro x hx
        have hx₀ : x ∈ prodLayer β P (S j₀) τ :=
          (Set.mem_iInter₂.mp hx) j₀ (Finset.left_mem_Icc.mpr le_rfl)
        rw [prodLayer_eq_biUnion_pi_ball] at hx₀
        obtain ⟨p, hpP, hxp⟩ := Set.mem_iUnion₂.mp hx₀
        refine Set.mem_iUnion₂.mpr ⟨p, Fintype.mem_piFinset.mpr fun i ↦ ?_, hxp⟩
        exact (Set.Finite.mem_toFinset (hfin₀ i)).mpr (hpP i (Set.mem_univ i))
      · simp
    | succ d ih =>
      obtain ⟨A, hA_cov, hA_card⟩ := ih
      set m₁ : ℕ := j₀ + d
      have hm₁ : j₀ ≤ m₁ := Nat.le_add_right j₀ d
      have hm₁_succ : j₀ ≤ m₁ + 1 := hm₁.trans (Nat.le_succ m₁)
      have hβ_pos₁ : 0 < β (S m₁) := zero_lt_one.trans (hβ_one m₁ hm₁)
      have hβ_pos₂ : 0 < β (S (m₁ + 1)) := zero_lt_one.trans (hβ_one (m₁ + 1) hm₁_succ)
      have hchild_fin : ∀ (p : ∀ i, F i) (i : ι),
          (P i (S (m₁ + 1)) ∩ Metric.ball (p i) (2 * (β (S m₁)) ^ (-τ i))).Finite := fun p i ↦
        openBallAhlfors_finite_inter_ball_of_isSeparatedBy (hreg i)
          (hP_sep (m₁ + 1) hm₁_succ i) (p i) (inv_pos.mpr hβ_pos₂) (hstep_rad m₁ hm₁ i)
          (by linarith [hstep_hor m₁ hm₁ i])
      set children : (∀ i, F i) → Finset (∀ i, F i) := fun p ↦
        Fintype.piFinset fun i ↦ (hchild_fin p i).toFinset
      set A' : Finset (∀ i, F i) := A.biUnion children
      refine ⟨A', ?_, ?_⟩
      · intro x hx
        have hx_prev : x ∈ ⋂ j ∈ Finset.Icc j₀ m₁, prodLayer β P (S j) τ := by
          refine Set.mem_iInter₂.mpr fun j hj ↦ (Set.mem_iInter₂.mp hx) j ?_
          have hj' := Finset.mem_Icc.mp hj
          exact Finset.mem_Icc.mpr ⟨hj'.1, by omega⟩
        obtain ⟨p, hpA, hxp⟩ := Set.mem_iUnion₂.mp (hA_cov hx_prev)
        have hx_next : x ∈ prodLayer β P (S (m₁ + 1)) τ :=
          (Set.mem_iInter₂.mp hx) (m₁ + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        rw [prodLayer_eq_biUnion_pi_ball] at hx_next
        obtain ⟨p', hp'P, hxp'⟩ := Set.mem_iUnion₂.mp hx_next
        refine Set.mem_iUnion₂.mpr ⟨p', Finset.mem_biUnion.mpr ⟨p, hpA, ?_⟩, hxp'⟩
        refine Fintype.mem_piFinset.mpr fun i ↦ (Set.Finite.mem_toFinset (hchild_fin p i)).mpr ?_
        refine ⟨hp'P i (Set.mem_univ i), Metric.mem_ball.mpr ?_⟩
        have h1 : dist (x i) (p i) < (β (S m₁)) ^ (-τ i) :=
          Metric.mem_ball.mp (hxp i (Set.mem_univ i))
        have h2 : dist (x i) (p' i) < (β (S (m₁ + 1))) ^ (-τ i) :=
          Metric.mem_ball.mp (hxp' i (Set.mem_univ i))
        rw [dist_comm] at h2
        linarith [dist_triangle (p' i) (x i) (p i), hstep_shrink m₁ hm₁ i]
      · have hchild_card : ∀ p : ∀ i, F i,
            ((children p).card : ℝ) ≤
              K * ((β (S (m₁ + 1))) ^ (∑ i, δ i) * (β (S m₁)) ^ (-∑ i, τ i * δ i)) := fun p ↦ by
          rw [Fintype.card_piFinset, Nat.cast_prod]
          have hcoord : ∀ i, (((hchild_fin p i).toFinset.card : ℕ) : ℝ) ≤
              ((C i) ^ 2 * (6 : ℝ) ^ (δ i)) *
                ((β (S (m₁ + 1))) ^ (δ i) * (β (S m₁)) ^ (-(τ i * δ i))) := fun i ↦ by
            have hle := openBallAhlfors_ncard_inter_ball_le (hreg i)
              (hP_sep (m₁ + 1) hm₁_succ i) (p i) (inv_pos.mpr hβ_pos₂) (hstep_rad m₁ hm₁ i)
              (by linarith [hstep_hor m₁ hm₁ i])
            rw [Set.ncard_eq_toFinset_card _ (hchild_fin p i)] at hle
            refine hle.trans_eq ?_
            have hr_pos : 0 < (β (S m₁)) ^ (-τ i) := Real.rpow_pos_of_pos hβ_pos₁ (-τ i)
            rw [div_inv_eq_mul, mul_assoc (2 : ℝ),
              Real.mul_rpow zero_le_two (mul_pos hr_pos hβ_pos₂).le,
              Real.mul_rpow hr_pos.le hβ_pos₂.le,
              ← Real.rpow_mul hβ_pos₁.le, neg_mul]
            have h32 : (3 : ℝ) ^ (δ i) * (2 : ℝ) ^ (δ i) = (6 : ℝ) ^ (δ i) := by
              rw [← Real.mul_rpow (by norm_num) zero_le_two]; norm_num
            calc (C i) ^ 2 * 3 ^ δ i * (2 ^ δ i * ((β (S m₁)) ^ (-(τ i * δ i)) *
                    (β (S (m₁ + 1))) ^ δ i))
                = (C i) ^ 2 * (3 ^ δ i * 2 ^ δ i) *
                    ((β (S (m₁ + 1))) ^ δ i * (β (S m₁)) ^ (-(τ i * δ i))) := by ring
              _ = (C i) ^ 2 * 6 ^ δ i *
                    ((β (S (m₁ + 1))) ^ δ i * (β (S m₁)) ^ (-(τ i * δ i))) := by rw [h32]
          calc ∏ i, (((hchild_fin p i).toFinset.card : ℕ) : ℝ)
              ≤ ∏ i, ((C i) ^ 2 * (6 : ℝ) ^ (δ i)) *
                  ((β (S (m₁ + 1))) ^ (δ i) * (β (S m₁)) ^ (-(τ i * δ i))) :=
                Finset.prod_le_prod₀ (fun i _ ↦ Nat.cast_nonneg _) fun i _ ↦ hcoord i
            _ = K * ((∏ i, (β (S (m₁ + 1))) ^ (δ i)) *
                  (∏ i, (β (S m₁)) ^ (-(τ i * δ i)))) := by
                rw [Finset.prod_mul_distrib,
                  Finset.prod_mul_distrib (f := fun i ↦ (β (S (m₁ + 1))) ^ (δ i))]
            _ = K * ((β (S (m₁ + 1))) ^ (∑ i, δ i) * (β (S m₁)) ^ (-∑ i, τ i * δ i)) := by
                rw [← Real.rpow_sum_of_pos hβ_pos₂, ← Real.rpow_sum_of_pos hβ_pos₁,
                  Finset.sum_neg_distrib]
        have hbiUnion : (A'.card : ℝ) ≤ ∑ p ∈ A, ((children p).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
        have hsum_le : ∑ p ∈ A, ((children p).card : ℝ) ≤
            (A.card : ℝ) *
              (K * ((β (S (m₁ + 1))) ^ (∑ i, δ i) * (β (S m₁)) ^ (-∑ i, τ i * δ i))) := by
          calc ∑ p ∈ A, ((children p).card : ℝ)
              ≤ ∑ _p ∈ A,
                  (K * ((β (S (m₁ + 1))) ^ (∑ i, δ i) * (β (S m₁)) ^ (-∑ i, τ i * δ i))) :=
                Finset.sum_le_sum fun p _ ↦ hchild_card p
            _ = (A.card : ℝ) *
                  (K * ((β (S (m₁ + 1))) ^ (∑ i, δ i) * (β (S m₁)) ^ (-∑ i, τ i * δ i))) := by
                rw [Finset.sum_const, nsmul_eq_mul]
        have hstep_pos : 0 ≤
            K * ((β (S (m₁ + 1))) ^ (∑ i, δ i) * (β (S m₁)) ^ (-∑ i, τ i * δ i)) :=
          mul_nonneg hK_pos.le (mul_nonneg (Real.rpow_nonneg hβ_pos₂.le _)
            (Real.rpow_nonneg hβ_pos₁.le _))
        refine (hbiUnion.trans hsum_le).trans ?_
        refine (mul_le_mul_of_nonneg_right hA_card hstep_pos).trans_eq ?_
        rw [show j₀ + (d + 1) = m₁ + 1 by omega, Finset.prod_Ico_succ_top hm₁, pow_succ]
        ring
  have hβ₀_pos : 0 < β (S j₀) := zero_lt_one.trans (hβ_one j₀ le_rfl)
  refine ⟨(A₀.card : ℝ) * (β (S j₀)) ^ (-(∑ i, δ i)),
    mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hβ₀_pos.le _), fun m hm ↦ ?_⟩
  obtain ⟨A, hA_cov, hA_card⟩ := hstep_ind m hm
  refine ⟨A, hA_cov, hA_card.trans_eq ?_⟩
  have hinv : (β (S j₀)) ^ (-(∑ i, δ i)) * (β (S j₀)) ^ (∑ i, δ i) = 1 := by
    rw [← Real.rpow_add hβ₀_pos, neg_add_cancel, Real.rpow_zero]
  have htel := prod_Ico_rpow_telescope (b := fun j ↦ β (S j)) (δ := δ) (τ := τ)
    (fun j hj ↦ zero_lt_one.trans (hβ_one j hj)) hm
  calc (A₀.card : ℝ) * K ^ (m - j₀) *
        ∏ j ∈ Finset.Ico j₀ m,
          (β (S (j + 1))) ^ (∑ i, δ i) * (β (S j)) ^ (-∑ i, τ i * δ i)
      = (A₀.card : ℝ) * K ^ (m - j₀) *
          ((β (S j₀)) ^ (-(∑ i, δ i)) *
            ((β (S j₀)) ^ (∑ i, δ i) *
              ∏ j ∈ Finset.Ico j₀ m,
                (β (S (j + 1))) ^ (∑ i, δ i) * (β (S j)) ^ (-∑ i, τ i * δ i))) := by
          rw [← mul_assoc ((β (S j₀)) ^ (-(∑ i, δ i))), hinv, one_mul]
    _ = (A₀.card : ℝ) * K ^ (m - j₀) *
          ((β (S j₀)) ^ (-(∑ i, δ i)) *
            ((β (S m)) ^ (∑ i, δ i) *
              ∏ j ∈ Finset.Ico j₀ m, (β (S j)) ^ (-∑ i, (τ i - 1) * δ i))) := by
          rw [htel]
    _ = (A₀.card : ℝ) * (β (S j₀)) ^ (-(∑ i, δ i)) * K ^ (m - j₀) *
          (β (S m)) ^ (∑ i, δ i) *
          ∏ j ∈ Finset.Ico j₀ m, (β (S j)) ^ (-∑ i, (τ i - 1) * δ i) := by ring

/-- Covering a single product rectangle `∏ i, B_i(p i, b ^ (-τ i))` by product balls of uniform
radius `b ^ (-τ k)`. -/
private lemma exists_rect_ball_cover_le {ι : Type*} [Fintype ι]
    {F : ι → Type*} [∀ i, MetricSpace (F i)] [∀ i, MeasurableSpace (F i)]
    [∀ i, OpensMeasurableSpace (F i)]
    {μ : ∀ i, Measure (F i)} {δ C r₀ : ι → ℝ}
    (hreg : ∀ i, IsOpenBallAhlforsRegularWith (μ i) (δ i) (C i) (r₀ i))
    {τ : ι → ℝ} (k : ι) {b : ℝ} (hb : 1 < b)
    (hhor : ∀ i, 3 / 2 * b ^ (-τ i) < r₀ i) (p : ∀ i, F i) :
    ∃ M : Finset (∀ i, F i),
      (Set.univ.pi fun i ↦ Metric.ball (p i) (b ^ (-τ i))) ⊆
        ⋃ y ∈ M, Set.univ.pi (fun i ↦ Metric.ball (y i) (b ^ (-τ k))) ∧
      (M.card : ℝ) ≤
        (∏ i, (C i) ^ 2 * (3 : ℝ) ^ (δ i)) *
          b ^ (∑ i ∈ Finset.univ.filter (fun i ↦ τ i < τ k), (τ k - τ i) * δ i) := by
  classical
  have hb_pos : 0 < b := zero_lt_one.trans hb
  have hρ_pos : 0 < b ^ (-τ k) := Real.rpow_pos_of_pos hb_pos (-τ k)
  have hcoord : ∀ i : ι, ∃ M : Finset (F i),
      Metric.ball (p i) (b ^ (-τ i)) ⊆ ⋃ y ∈ M, Metric.ball y (b ^ (-τ k)) ∧
      (M.card : ℝ) ≤
        ((C i) ^ 2 * (3 : ℝ) ^ (δ i)) *
          (if τ i < τ k then b ^ ((τ k - τ i) * δ i) else 1) := by
    intro i
    by_cases hlt : τ i < τ k
    · have hρR : b ^ (-τ k) ≤ b ^ (-τ i) :=
        Real.rpow_le_rpow_of_exponent_le hb.le (by linarith)
      obtain ⟨M, hM_cov, hM_card⟩ := exists_finset_ball_cover_of_openBallAhlfors
        (hreg i) (p i) hρ_pos hρR (hhor i)
      refine ⟨M, hM_cov, ?_⟩
      simp only [hlt, ↓reduceIte]
      refine hM_card.trans_eq ?_
      rw [← Real.rpow_sub hb_pos, ← Real.rpow_mul hb_pos.le]
      congr 2; ring
    · refine ⟨{p i}, ?_, ?_⟩
      · intro z hz
        refine Set.mem_iUnion₂.mpr ⟨p i, Finset.mem_singleton_self _, Metric.mem_ball.mpr ?_⟩
        have hle : b ^ (-τ i) ≤ b ^ (-τ k) :=
          Real.rpow_le_rpow_of_exponent_le hb.le (by linarith)
        exact (Metric.mem_ball.mp hz).trans_le hle
      · simp only [hlt, ↓reduceIte, mul_one, Finset.card_singleton, Nat.cast_one]
        have hC1 : (1 : ℝ) ≤ (C i) ^ 2 := by nlinarith [(hreg i).one_le_C]
        have h31 : (1 : ℝ) ≤ (3 : ℝ) ^ (δ i) :=
          Real.one_le_rpow (by norm_num) (hreg i).nonneg_dim
        nlinarith
  choose Mf hMf_cov hMf_card using hcoord
  refine ⟨Fintype.piFinset Mf, ?_, ?_⟩
  · intro x hx
    have hpick : ∀ i, ∃ y ∈ Mf i, x i ∈ Metric.ball y (b ^ (-τ k)) := fun i ↦
      let ⟨y, hyM, hyb⟩ := Set.mem_iUnion₂.mp (hMf_cov i (hx i (Set.mem_univ i)))
      ⟨y, hyM, hyb⟩
    choose y hyM hyb using hpick
    exact Set.mem_iUnion₂.mpr ⟨y, Fintype.mem_piFinset.mpr hyM, fun i _ ↦ hyb i⟩
  · rw [Fintype.card_piFinset, Nat.cast_prod]
    calc ∏ i, ((Mf i).card : ℝ)
        ≤ ∏ i, ((C i) ^ 2 * (3 : ℝ) ^ (δ i)) *
            (if τ i < τ k then b ^ ((τ k - τ i) * δ i) else 1) :=
          Finset.prod_le_prod₀ (fun i _ ↦ Nat.cast_nonneg _) fun i _ ↦ hMf_card i
      _ = (∏ i, (C i) ^ 2 * (3 : ℝ) ^ (δ i)) *
            ∏ i, (if τ i < τ k then b ^ ((τ k - τ i) * δ i) else 1) :=
          Finset.prod_mul_distrib
      _ = (∏ i, (C i) ^ 2 * (3 : ℝ) ^ (δ i)) *
            ∏ i ∈ Finset.univ.filter (fun i ↦ τ i < τ k), b ^ ((τ k - τ i) * δ i) := by
          congr 1; rw [Finset.prod_filter]
      _ = (∏ i, (C i) ^ 2 * (3 : ℝ) ^ (δ i)) *
            b ^ (∑ i ∈ Finset.univ.filter (fun i ↦ τ i < τ k), (τ k - τ i) * δ i) := by
          rw [Real.rpow_sum_of_pos hb_pos]

/-- Exponential-algebraic single-stage covering sum bound `≤ 1` at a good index `m ≥ j₀`. -/
private lemma stage_cover_sum_le_one {b : ℕ → ℝ} {C₀ K K' δ_sum B_sum E_k τ_k s α ε : ℝ}
    {j₀ m : ℕ} (hm : j₀ ≤ m) (hb_pos : ∀ j, 0 < b j) (hbm_one : 1 < b m)
    (hC₀_nn : 0 ≤ C₀) (hK_ge : 1 ≤ K) (hK'_pos : 0 < K') (hB_nn : 0 ≤ B_sum) (hε_pos : 0 < ε)
    (hε_eq : 4 * ε = τ_k * s - (δ_sum - α * B_sum + E_k))
    (hα_m : α - ε / (B_sum + 1) < cumLogRatio b m)
    (hlogC_m : Real.log ((C₀ + 1) * K' * (2 : ℝ) ^ s) / Real.log (b m) < ε)
    (hK_m : ((m : ℝ) / Real.log (b m)) * Real.log K < ε)
    (hpre_m : |B_sum * ((∑ j ∈ Finset.range j₀, Real.log (b j)) / Real.log (b m))| < ε)
    {Ycard Acard : ℝ}
    (hY : Ycard ≤ Acard * (K' * (b m) ^ E_k))
    (hA : Acard ≤ C₀ * K ^ (m - j₀) * (b m) ^ δ_sum *
      ∏ j ∈ Finset.Ico j₀ m, (b j) ^ (-B_sum)) :
    Ycard * (2 * (b m) ^ (-τ_k)) ^ s ≤ 1 := by
  have hbm_pos : 0 < b m := zero_lt_one.trans hbm_one
  have hlogm_pos : 0 < Real.log (b m) := Real.log_pos hbm_one
  have hρ_pos : 0 < (b m) ^ (-τ_k) := Real.rpow_pos_of_pos hbm_pos (-τ_k)
  set C_const : ℝ := (C₀ + 1) * K' * (2 : ℝ) ^ s
  have hC_const_pos : 0 < C_const :=
    mul_pos (mul_pos (by linarith) hK'_pos) (Real.rpow_pos_of_pos zero_lt_two s)
  have hpow_diam : (2 * (b m) ^ (-τ_k)) ^ s = (2 : ℝ) ^ s * (b m) ^ (-(τ_k * s)) := by
    rw [Real.mul_rpow zero_le_two hρ_pos.le, ← Real.rpow_mul hbm_pos.le, neg_mul]
  have hprod_eq : ∏ j ∈ Finset.Ico j₀ m, (b j) ^ (-B_sum) =
      Real.exp (-B_sum * ∑ j ∈ Finset.Ico j₀ m, Real.log (b j)) := by
    rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Real.rpow_def_of_pos (hb_pos j), mul_comm]
  have hprod_nn : 0 ≤ ∏ j ∈ Finset.Ico j₀ m, (b j) ^ (-B_sum) :=
    Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (hb_pos j).le _
  have hstep1 : Acard ≤ (C₀ + 1) * K ^ m * (b m) ^ δ_sum *
      ∏ j ∈ Finset.Ico j₀ m, (b j) ^ (-B_sum) := by
    refine hA.trans ?_
    have h1 : C₀ * K ^ (m - j₀) ≤ (C₀ + 1) * K ^ m :=
      mul_le_mul (by linarith) (pow_le_pow_right₀ hK_ge (Nat.sub_le m j₀))
        (pow_nonneg (zero_le_one.trans hK_ge) _) (by linarith)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hbm_pos.le _)) hprod_nn
  have hfac_nn : 0 ≤ K' * (b m) ^ E_k * (2 * (b m) ^ (-τ_k)) ^ s := by positivity
  have hbound : Ycard * (2 * (b m) ^ (-τ_k)) ^ s ≤
      C_const * K ^ m * (b m) ^ (δ_sum + E_k - τ_k * s) *
        Real.exp (-B_sum * ∑ j ∈ Finset.Ico j₀ m, Real.log (b j)) :=
    calc Ycard * (2 * (b m) ^ (-τ_k)) ^ s
        ≤ Acard * (K' * (b m) ^ E_k) * (2 * (b m) ^ (-τ_k)) ^ s :=
          mul_le_mul_of_nonneg_right hY (Real.rpow_nonneg (by positivity) s)
      _ = Acard * (K' * (b m) ^ E_k * (2 * (b m) ^ (-τ_k)) ^ s) := by ring
      _ ≤ ((C₀ + 1) * K ^ m * (b m) ^ δ_sum * ∏ j ∈ Finset.Ico j₀ m, (b j) ^ (-B_sum)) *
            (K' * (b m) ^ E_k * (2 * (b m) ^ (-τ_k)) ^ s) :=
          mul_le_mul_of_nonneg_right hstep1 hfac_nn
      _ = C_const * K ^ m * ((b m) ^ δ_sum * (b m) ^ E_k * (b m) ^ (-(τ_k * s))) *
            Real.exp (-B_sum * ∑ j ∈ Finset.Ico j₀ m, Real.log (b j)) := by
          rw [hpow_diam, hprod_eq]; simp only [C_const]; ring
      _ = C_const * K ^ m * (b m) ^ (δ_sum + E_k - τ_k * s) *
            Real.exp (-B_sum * ∑ j ∈ Finset.Ico j₀ m, Real.log (b j)) := by
          rw [← Real.rpow_add hbm_pos, ← Real.rpow_add hbm_pos, sub_eq_add_neg]
  refine hbound.trans ?_
  have hrew : C_const * K ^ m * (b m) ^ (δ_sum + E_k - τ_k * s) *
      Real.exp (-B_sum * ∑ j ∈ Finset.Ico j₀ m, Real.log (b j)) =
      Real.exp (Real.log (b m) *
        (Real.log C_const / Real.log (b m) +
          ((m : ℝ) / Real.log (b m)) * Real.log K + (δ_sum + E_k - τ_k * s) -
          B_sum * ((∑ j ∈ Finset.Ico j₀ m, Real.log (b j)) / Real.log (b m)))) := by
    have hK_pos : 0 < K := zero_lt_one.trans_le hK_ge
    have hC_exp : C_const = Real.exp (Real.log C_const) := (Real.exp_log hC_const_pos).symm
    conv_lhs => rw [hC_exp]
    rw [← Real.rpow_natCast K m, Real.rpow_def_of_pos hK_pos, Real.rpow_def_of_pos hbm_pos,
      ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp [hlogm_pos.ne']
    ring
  rw [hrew, Real.exp_le_one_iff]
  refine mul_nonpos_of_nonneg_of_nonpos hlogm_pos.le ?_
  have hIco_eq : (∑ j ∈ Finset.Ico j₀ m, Real.log (b j)) / Real.log (b m) =
      cumLogRatio b m - (∑ j ∈ Finset.range j₀, Real.log (b j)) / Real.log (b m) := by
    rw [cumLogRatio_def, ← Finset.sum_range_add_sum_Ico _ hm, add_div]; ring
  rw [hIco_eq]
  have hB_est : B_sum * (α - ε / (B_sum + 1)) ≤ B_sum * cumLogRatio b m :=
    mul_le_mul_of_nonneg_left hα_m.le hB_nn
  have hB_eps : B_sum * (ε / (B_sum + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  have hpre_bound : B_sum * ((∑ j ∈ Finset.range j₀, Real.log (b j)) / Real.log (b m)) ≤ ε :=
    (le_abs_self _).trans hpre_m.le
  nlinarith

/-- Core Hausdorff dimension upper bound against a single coordinate term `liminfDimTerm δ τ α k`
for any strict majorant `s`. -/
private lemma dimH_liminfApproxSet_shift_le_of_gt {ι 𝒩 : Type*} [Fintype ι] [Nonempty ι]
    {F : ι → Type*} [∀ i, MetricSpace (F i)] [∀ i, MeasurableSpace (F i)]
    [∀ i, BorelSpace (F i)]
    (hTB : ∀ i, TotallyBounded (Set.univ : Set (F i)))
    {μ : ∀ i, Measure (F i)} {δ C r₀ : ι → ℝ}
    (hreg : ∀ i, IsOpenBallAhlforsRegularWith (μ i) (δ i) (C i) (r₀ i))
    {β : 𝒩 → ℝ} {P : ∀ i, 𝒩 → Set (F i)} {S : ℕ → 𝒩} {τ : ι → ℝ} {h : ℝ}
    (hβ_pos : ∀ j, 0 < β (S j))
    (hβ_one : ∀ᶠ j in atTop, 1 < β (S j))
    (hP_sep : ∀ᶠ j in atTop, ∀ i, Metric.IsSeparatedBy (β (S j))⁻¹ (P i (S j)))
    (hτ_gt : ∀ i, 1 < τ i) (hτ_lt : ∀ i, τ i < h)
    (hgrowth : ∀ h' < h, 1 < h' → ∀ᶠ j in atTop, h' ≤ growthRatio (β ∘ S) j)
    (t : ℕ) (k : ι) {s : ℝ}
    (hs_pos : 0 < s)
    (hs_gt : liminfDimTerm δ τ (Filter.limsup (cumLogRatio (β ∘ S)) atTop) k < s) :
    dimH (liminfApproxSet β P (fun j ↦ S (j + t)) τ) ≤ ENNReal.ofReal s := by
  classical
  have hSC : ∀ i, SecondCountableTopology (F i) := fun i ↦
    secondCountableTopology_of_totallyBounded_univ (hTB i)
  have hBorelPi : BorelSpace (∀ i, F i) := Pi.borelSpace
  obtain ⟨h', hh'_one, hh'_lt, hτ_lt_h'⟩ := exists_lt_of_forall_lt hτ_gt hτ_lt
  have hevt_grow : ∀ᶠ j in atTop, 1 < (β ∘ S) j ∧ h' ≤ growthRatio (β ∘ S) j :=
    hβ_one.and (hgrowth h' hh'_lt hh'_one)
  have hβ_atTop : Tendsto (β ∘ S) atTop atTop :=
    tendsto_atTop_of_eventually_growthRatio_ge hh'_one hevt_grow
  have hlog_atTop : Tendsto (fun j ↦ Real.log ((β ∘ S) j)) atTop atTop :=
    tendsto_log_atTop_of_eventually_growthRatio_ge hh'_one hevt_grow
  have hnat_div : Tendsto (fun j : ℕ ↦ (j : ℝ) / Real.log ((β ∘ S) j)) atTop (𝓝 0) :=
    tendsto_nat_div_log_zero_of_eventually_growthRatio_ge hh'_one hevt_grow
  have hτ_pos : ∀ i, 0 < τ i := fun i ↦ zero_lt_one.trans (hτ_gt i)
  have hevt_hor : ∀ᶠ j in atTop, ∀ i, 3 * (β (S j)) ^ (-τ i) < r₀ i := by
    refine Filter.eventually_all.mpr fun i ↦ ?_
    have htend : Tendsto (fun j ↦ 3 * (β (S j)) ^ (-τ i)) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_apply] using
        (tendsto_rpow_neg_zero (hτ_pos i) hβ_atTop).const_mul 3
    exact (tendsto_order.mp htend).2 (r₀ i) (hreg i).r₀_pos
  obtain ⟨j₀, hj₀⟩ := Filter.eventually_atTop.mp
    ((Filter.eventually_ge_atTop t).and (hevt_grow.and (hP_sep.and hevt_hor)))
  have hβ_one_j₀ : ∀ j ≥ j₀, 1 < β (S j) := fun j hj ↦ (hj₀ j hj).2.1.1
  have hstep_hor : ∀ j ≥ j₀, ∀ i, 3 * (β (S j)) ^ (-τ i) < r₀ i :=
    fun j hj ↦ (hj₀ j hj).2.2.2
  have hstep_rad : ∀ j ≥ j₀, ∀ i, (β (S (j + 1)))⁻¹ ≤ 2 * (β (S j)) ^ (-τ i) := fun j hj i ↦ by
    have hlt := rpow_neg_lt_of_growthRatio_ge (hβ_one_j₀ j hj) (hβ_pos (j + 1)) (hτ_lt_h' i)
      (by simpa only [growthRatio_def, Function.comp_apply] using (hj₀ j hj).2.1.2)
    have hpos : 0 < (β (S j)) ^ (-τ i) :=
      Real.rpow_pos_of_pos (zero_lt_one.trans (hβ_one_j₀ j hj)) (-τ i)
    linarith
  have hstep_shrink : ∀ j ≥ j₀, ∀ i, (β (S (j + 1))) ^ (-τ i) ≤ (β (S j)) ^ (-τ i) :=
    fun j hj i ↦ by
      have hlog₁ : 0 < Real.log (β (S j)) := Real.log_pos (hβ_one_j₀ j hj)
      have hgrow : h' * Real.log (β (S j)) ≤ Real.log (β (S (j + 1))) :=
        (le_div_iff₀ hlog₁).mp
          (by simpa only [growthRatio_def, Function.comp_apply] using (hj₀ j hj).2.1.2)
      have hle : β (S j) ≤ β (S (j + 1)) := by
        rw [← Real.exp_log (hβ_pos j), ← Real.exp_log (hβ_pos (j + 1))]
        exact Real.exp_le_exp.mpr (by nlinarith)
      rw [Real.rpow_neg (hβ_pos (j + 1)).le, Real.rpow_neg (hβ_pos j).le]
      exact inv_anti₀ (Real.rpow_pos_of_pos (hβ_pos j) (τ i))
        (Real.rpow_le_rpow (hβ_pos j).le hle (hτ_pos i).le)
  obtain ⟨C₀, hC₀_nn, hA_ex⟩ := exists_active_centers_le hTB hreg hβ_one_j₀
    (fun j hj ↦ (hj₀ j hj).2.2.1) hstep_rad hstep_shrink hstep_hor
  set K : ℝ := ∏ i, (C i) ^ 2 * (6 : ℝ) ^ (δ i)
  set K' : ℝ := ∏ i, (C i) ^ 2 * (3 : ℝ) ^ (δ i)
  have hK_ge_one : 1 ≤ K := Finset.one_le_prod₀ fun i _ ↦
    one_le_mul_of_one_le_of_one_le (by nlinarith [(hreg i).one_le_C])
      (Real.one_le_rpow (by norm_num) (hreg i).nonneg_dim)
  have hK'_pos : 0 < K' := Finset.prod_pos fun i _ ↦
    mul_pos (pow_pos (hreg i).C_pos 2) (Real.rpow_pos_of_pos (by norm_num) (δ i))
  set α : ℝ := Filter.limsup (cumLogRatio (β ∘ S)) atTop
  set δ_sum : ℝ := ∑ i, δ i
  set B_sum : ℝ := ∑ i, (τ i - 1) * δ i
  set E_k : ℝ := ∑ i ∈ Finset.univ.filter (fun i ↦ τ i < τ k), (τ k - τ i) * δ i
  have hB_nn : 0 ≤ B_sum :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (sub_nonneg.mpr (hτ_gt i).le) (hreg i).nonneg_dim
  have hgap_pos : 0 < τ k * s - (δ_sum - α * B_sum + E_k) := by
    rw [liminfDimTerm_eq_lt, one_div, inv_mul_lt_iff₀ (hτ_pos k)] at hs_gt
    linarith
  set ε : ℝ := (τ k * s - (δ_sum - α * B_sum + E_k)) / 4
  have hε_pos : 0 < ε := by positivity
  set C_pre : ℝ := ∑ j ∈ Finset.range j₀, Real.log ((β ∘ S) j)
  set C_const : ℝ := (C₀ + 1) * K' * (2 : ℝ) ^ s
  have hfreq_α : ∃ᶠ m in atTop, α - ε / (B_sum + 1) < cumLogRatio (β ∘ S) m :=
    Filter.frequently_lt_of_lt_limsup (isCoboundedUnder_cumLogRatio hh'_one hevt_grow)
      (by have : 0 < ε / (B_sum + 1) := div_pos hε_pos (by linarith); linarith)
  have hevt_log : ∀ᶠ m in atTop, Real.log C_const / Real.log ((β ∘ S) m) < ε :=
    (tendsto_order.mp (tendsto_const_nhds.div_atTop hlog_atTop)).2 ε hε_pos
  have hevt_K : ∀ᶠ m : ℕ in atTop, ((m : ℝ) / Real.log ((β ∘ S) m)) * Real.log K < ε :=
    (tendsto_order.mp (by simpa only [zero_mul] using hnat_div.mul_const (Real.log K))).2 ε hε_pos
  have hevt_pre : ∀ᶠ m in atTop, |B_sum * (C_pre / Real.log ((β ∘ S) m))| < ε :=
    (tendsto_order.mp (by
      simpa only [mul_zero, abs_zero] using
        ((tendsto_const_nhds.div_atTop hlog_atTop).const_mul B_sum).abs)).2 ε hε_pos
  have hfreq_good : ∃ᶠ m in atTop,
      j₀ ≤ m ∧ α - ε / (B_sum + 1) < cumLogRatio (β ∘ S) m ∧
      Real.log C_const / Real.log ((β ∘ S) m) < ε ∧
      ((m : ℝ) / Real.log ((β ∘ S) m)) * Real.log K < ε ∧
      |B_sum * (C_pre / Real.log ((β ∘ S) m))| < ε :=
    (hfreq_α.and_eventually ((Filter.eventually_ge_atTop j₀).and
      (hevt_log.and (hevt_K.and hevt_pre)))).mono fun _ ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h2, h1, h3, h4, h5⟩
  obtain ⟨φ, hφ_mono, hφ_good⟩ := Filter.extraction_of_frequently_atTop hfreq_good
  have hcov_stage : ∀ n : ℕ, ∃ Y : Finset (∀ i, F i),
      liminfApproxSet β P (fun j ↦ S (j + t)) τ ⊆
        ⋃ y ∈ Y, Set.univ.pi (fun i ↦ Metric.ball (y i) ((β (S (φ n))) ^ (-τ k))) ∧
      (Y.card : ℝ) * (2 * (β (S (φ n))) ^ (-τ k)) ^ s ≤ 1 := by
    intro n
    obtain ⟨hm_ge, hα_m, hlogC_m, hK_m, hpre_m⟩ := hφ_good n
    set m : ℕ := φ n
    have hβm_one : 1 < β (S m) := hβ_one_j₀ m hm_ge
    obtain ⟨A, hA_cov, hA_card⟩ := hA_ex m hm_ge
    have hrect : ∀ p : ∀ i, F i, ∃ M : Finset (∀ i, F i),
        (Set.univ.pi fun i ↦ Metric.ball (p i) ((β (S m)) ^ (-τ i))) ⊆
          ⋃ y ∈ M, Set.univ.pi (fun i ↦ Metric.ball (y i) ((β (S m)) ^ (-τ k))) ∧
        (M.card : ℝ) ≤ K' * (β (S m)) ^ E_k := fun p ↦
      exists_rect_ball_cover_le hreg k hβm_one
        (fun i ↦ by
          linarith [hstep_hor m hm_ge i,
            Real.rpow_pos_of_pos (zero_lt_one.trans hβm_one) (-τ i)]) p
    choose Mf hMf_cov hMf_card using hrect
    set Y : Finset (∀ i, F i) := A.biUnion Mf
    refine ⟨Y, ?_, ?_⟩
    · intro x hx
      have hx_Icc : x ∈ ⋂ j ∈ Finset.Icc j₀ m, prodLayer β P (S j) τ := by
        refine Set.mem_iInter₂.mpr fun j hj ↦ ?_
        have hjt : t ≤ j := (hj₀ j₀ le_rfl).1.trans (Finset.mem_Icc.mp hj).1
        have hmem := (mem_liminfApproxSet_iff.mp hx) (j - t)
        rwa [Nat.sub_add_cancel hjt] at hmem
      obtain ⟨p, hpA, hxp⟩ := Set.mem_iUnion₂.mp (hA_cov hx_Icc)
      obtain ⟨y, hyM, hxy⟩ := Set.mem_iUnion₂.mp (hMf_cov p hxp)
      exact Set.mem_iUnion₂.mpr ⟨y, Finset.mem_biUnion.mpr ⟨p, hpA, hyM⟩, hxy⟩
    · have hY_card : (Y.card : ℝ) ≤ (A.card : ℝ) * (K' * (β (S m)) ^ E_k) := by
        have h1 : (Y.card : ℝ) ≤ ∑ p ∈ A, ((Mf p).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
        calc (Y.card : ℝ) ≤ ∑ p ∈ A, ((Mf p).card : ℝ) := h1
          _ ≤ ∑ _p ∈ A, (K' * (β (S m)) ^ E_k) := Finset.sum_le_sum fun p _ ↦ hMf_card p
          _ = (A.card : ℝ) * (K' * (β (S m)) ^ E_k) := by rw [Finset.sum_const, nsmul_eq_mul]
      exact stage_cover_sum_le_one (b := β ∘ S) hm_ge hβ_pos hβm_one hC₀_nn hK_ge_one hK'_pos
        hB_nn hε_pos (by simp only [ε]; ring) hα_m hlogC_m hK_m hpre_m hY_card hA_card
  choose Y hY_cov hY_sum using hcov_stage
  have hrad_tend : Tendsto (fun n ↦ ENNReal.ofReal (2 * (β (S (φ n))) ^ (-τ k))) atTop (𝓝 0) := by
    have ht : Tendsto (fun n ↦ 2 * (β (S (φ n))) ^ (-τ k)) atTop (𝓝 0) := by
      have h1 := ((tendsto_rpow_neg_zero (hτ_pos k) hβ_atTop).comp
        hφ_mono.tendsto_atTop).const_mul 2
      simpa only [mul_zero, Function.comp_apply] using h1
    have h2 : Tendsto (fun n ↦ ENNReal.ofReal (2 * (β (S (φ n))) ^ (-τ k)))
        atTop (𝓝 (ENNReal.ofReal 0)) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
    simpa only [ENNReal.ofReal_zero] using h2
  refine Dynamics.dimH_le_of_forall_ediam_le_tsum (ι := fun n ↦ {y // y ∈ Y n})
    hs_pos.le hrad_tend
    (fun n y ↦ Set.univ.pi fun i ↦ Metric.ball (y.1 i) ((β (S (φ n))) ^ (-τ k)))
    (M := 1) ENNReal.one_ne_top
    (fun n y ↦ ediam_pi_ball_le y.1
      (Real.rpow_pos_of_pos (zero_lt_one.trans (hβ_one_j₀ (φ n) (hφ_good n).1)) (-τ k)))
    (fun n ↦ (hY_cov n).trans (by
      intro x hx
      obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp hx
      exact Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hxy⟩))
    fun n ↦ ?_
  rw [tsum_fintype]
  have hβn_pos : 0 < β (S (φ n)) := zero_lt_one.trans (hβ_one_j₀ (φ n) (hφ_good n).1)
  have hρn_pos : 0 < (β (S (φ n))) ^ (-τ k) := Real.rpow_pos_of_pos hβn_pos (-τ k)
  calc ∑ y : {y // y ∈ Y n},
        Metric.ediam (Set.univ.pi fun i ↦ Metric.ball (y.1 i) ((β (S (φ n))) ^ (-τ k))) ^ s
      ≤ ∑ _y : {y // y ∈ Y n}, (ENNReal.ofReal (2 * (β (S (φ n))) ^ (-τ k))) ^ s :=
        Finset.sum_le_sum fun y _ ↦
          ENNReal.rpow_le_rpow (ediam_pi_ball_le y.1 hρn_pos) hs_pos.le
    _ = ((Y n).card : ℝ≥0∞) * (ENNReal.ofReal (2 * (β (S (φ n))) ^ (-τ k))) ^ s := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    _ = ENNReal.ofReal (((Y n).card : ℝ) * (2 * (β (S (φ n))) ^ (-τ k)) ^ s) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
          ENNReal.ofReal_rpow_of_pos (by positivity)]
    _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal (hY_sum n)
    _ = 1 := ENNReal.ofReal_one

end UpperBoundHelpers

/-! ### Main Hausdorff Dimension Upper Bounds -/

section MainUpperBounds

variable {ι 𝒩 : Type*} [Fintype ι] [Nonempty ι]
  {F : ι → Type*} [∀ i, MetricSpace (F i)] [∀ i, MeasurableSpace (F i)] [∀ i, BorelSpace (F i)]

/-- Hausdorff dimension upper bound for any left-shifted weighted liminf approximation set
`liminfApproxSet β P (fun j ↦ S (j + t)) τ` on a finite product of totally bounded open-ball
Ahlfors-regular metric spaces, requiring only eventual separation. -/
theorem dimH_liminfApproxSet_shift_le
    (hTB : ∀ i, TotallyBounded (Set.univ : Set (F i)))
    {μ : ∀ i, Measure (F i)} {δ C r₀ : ι → ℝ}
    (hreg : ∀ i, IsOpenBallAhlforsRegularWith (μ i) (δ i) (C i) (r₀ i))
    {β : 𝒩 → ℝ} {P : ∀ i, 𝒩 → Set (F i)} {S : ℕ → 𝒩} {τ : ι → ℝ} {h : ℝ}
    (hβ_pos : ∀ j, 0 < β (S j))
    (hβ_one : ∀ᶠ j in atTop, 1 < β (S j))
    (hP_sep : ∀ᶠ j in atTop, ∀ i, Metric.IsSeparatedBy (β (S j))⁻¹ (P i (S j)))
    (hτ_gt : ∀ i, 1 < τ i) (hτ_lt : ∀ i, τ i < h)
    (hgrowth : ∀ h' < h, 1 < h' → ∀ᶠ j in atTop, h' ≤ growthRatio (β ∘ S) j)
    (t : ℕ) :
    dimH (liminfApproxSet β P (fun j ↦ S (j + t)) τ) ≤
      ENNReal.ofReal (liminfDimFormula δ τ (Filter.limsup (cumLogRatio (β ∘ S)) atTop)) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hh_gt : 1 < h := (hτ_gt i₀).trans (hτ_lt i₀)
  have hα_le : Filter.limsup (cumLogRatio (β ∘ S)) atTop ≤ 1 / (h - 1) :=
    limsup_cumLogRatio_le_inv_sub_one hh_gt hβ_one hgrowth
  have hdim_nn : 0 ≤ liminfDimFormula δ τ (Filter.limsup (cumLogRatio (β ∘ S)) atTop) :=
    liminfDimFormula_nonneg (fun i ↦ (hreg i).nonneg_dim) hτ_gt (fun i ↦ (hτ_lt i).le) hα_le
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (liminfDimTerm δ τ (Filter.limsup (cumLogRatio (β ∘ S)) atTop))
  have hform_eq : liminfDimFormula δ τ (Filter.limsup (cumLogRatio (β ∘ S)) atTop) =
      liminfDimTerm δ τ (Filter.limsup (cumLogRatio (β ∘ S)) atTop) k := by
    rw [liminfDimFormula_def, ← hk]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rcases eq_or_ne ε ⊤ with rfl | hε_top
  · simp
  have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
  set d : ℝ := liminfDimFormula δ τ (Filter.limsup (cumLogRatio (β ∘ S)) atTop)
  have hs_pos : 0 < d + ε.toReal := by linarith
  have hs_gt : liminfDimTerm δ τ (Filter.limsup (cumLogRatio (β ∘ S)) atTop) k < d + ε.toReal := by
    linarith [hform_eq]
  have hle := dimH_liminfApproxSet_shift_le_of_gt hTB hreg hβ_pos hβ_one hP_sep
    hτ_gt hτ_lt hgrowth t k hs_pos hs_gt
  refine hle.trans_eq ?_
  rw [ENNReal.ofReal_add hdim_nn hε_pos.le, ENNReal.ofReal_toReal hε_top]

/-- Hausdorff dimension upper bound for the weighted liminf approximation set
`liminfApproxSet β P S τ` on a finite product of totally bounded open-ball Ahlfors-regular metric
spaces, requiring only eventual separation. -/
theorem dimH_liminfApproxSet_le
    (hTB : ∀ i, TotallyBounded (Set.univ : Set (F i)))
    {μ : ∀ i, Measure (F i)} {δ C r₀ : ι → ℝ}
    (hreg : ∀ i, IsOpenBallAhlforsRegularWith (μ i) (δ i) (C i) (r₀ i))
    {β : 𝒩 → ℝ} {P : ∀ i, 𝒩 → Set (F i)} {S : ℕ → 𝒩} {τ : ι → ℝ} {h : ℝ}
    (hβ_pos : ∀ j, 0 < β (S j))
    (hβ_one : ∀ᶠ j in atTop, 1 < β (S j))
    (hP_sep : ∀ᶠ j in atTop, ∀ i, Metric.IsSeparatedBy (β (S j))⁻¹ (P i (S j)))
    (hτ_gt : ∀ i, 1 < τ i) (hτ_lt : ∀ i, τ i < h)
    (hgrowth : ∀ h' < h, 1 < h' → ∀ᶠ j in atTop, h' ≤ growthRatio (β ∘ S) j) :
    dimH (liminfApproxSet β P S τ) ≤
      ENNReal.ofReal (liminfDimFormula δ τ (Filter.limsup (cumLogRatio (β ∘ S)) atTop)) := by
  simpa only [add_zero] using
    dimH_liminfApproxSet_shift_le hTB hreg hβ_pos hβ_one hP_sep hτ_gt hτ_lt hgrowth 0

/-- Hausdorff dimension upper bound for the eventually-liminf approximation set
`eventuallyLiminfApproxSet β P S τ` on a finite product of totally bounded open-ball
Ahlfors-regular metric spaces, deduced from countable stability over all left shifts. -/
theorem dimH_eventuallyLiminfApproxSet_le
    (hTB : ∀ i, TotallyBounded (Set.univ : Set (F i)))
    {μ : ∀ i, Measure (F i)} {δ C r₀ : ι → ℝ}
    (hreg : ∀ i, IsOpenBallAhlforsRegularWith (μ i) (δ i) (C i) (r₀ i))
    {β : 𝒩 → ℝ} {P : ∀ i, 𝒩 → Set (F i)} {S : ℕ → 𝒩} {τ : ι → ℝ} {h : ℝ}
    (hβ_pos : ∀ j, 0 < β (S j))
    (hβ_one : ∀ᶠ j in atTop, 1 < β (S j))
    (hP_sep : ∀ᶠ j in atTop, ∀ i, Metric.IsSeparatedBy (β (S j))⁻¹ (P i (S j)))
    (hτ_gt : ∀ i, 1 < τ i) (hτ_lt : ∀ i, τ i < h)
    (hgrowth : ∀ h' < h, 1 < h' → ∀ᶠ j in atTop, h' ≤ growthRatio (β ∘ S) j) :
    dimH (eventuallyLiminfApproxSet β P S τ) ≤
      ENNReal.ofReal (liminfDimFormula δ τ (Filter.limsup (cumLogRatio (β ∘ S)) atTop)) := by
  rw [eventuallyLiminfApproxSet_eq_iUnion_shift, dimH_iUnion]
  exact iSup_le fun t ↦
    dimH_liminfApproxSet_shift_le hTB hreg hβ_pos hβ_one hP_sep hτ_gt hτ_lt hgrowth t

/-- Convenience Hausdorff dimension upper bound for `liminfApproxSet β P S τ` when `1 < β (S 0)`
and the uniform growth-ratio lower bound `h ≤ growthRatio (β ∘ S) j` hold for all `j : ℕ`. -/
theorem dimH_liminfApproxSet_le_of_forall_growthRatio_ge
    (hTB : ∀ i, TotallyBounded (Set.univ : Set (F i)))
    {μ : ∀ i, Measure (F i)} {δ C r₀ : ι → ℝ}
    (hreg : ∀ i, IsOpenBallAhlforsRegularWith (μ i) (δ i) (C i) (r₀ i))
    {β : 𝒩 → ℝ} {P : ∀ i, 𝒩 → Set (F i)} {S : ℕ → 𝒩} {τ : ι → ℝ} {h : ℝ}
    (hβ_pos : ∀ j, 0 < β (S j))
    (hβ₀ : 1 < β (S 0))
    (hP_sep : ∀ j i, Metric.IsSeparatedBy (β (S j))⁻¹ (P i (S j)))
    (hτ_gt : ∀ i, 1 < τ i) (hτ_lt : ∀ i, τ i < h)
    (hgrowth : ∀ j, h ≤ growthRatio (β ∘ S) j) :
    dimH (liminfApproxSet β P S τ) ≤
      ENNReal.ofReal (liminfDimFormula δ τ (Filter.limsup (cumLogRatio (β ∘ S)) atTop)) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hh_gt : 1 < h := (hτ_gt i₀).trans (hτ_lt i₀)
  have hβ_one : ∀ᶠ j in atTop, 1 < β (S j) :=
    Filter.Eventually.of_forall fun j ↦
      (pow_mul_log_le_log_of_growthRatio_ge hh_gt hβ₀ (fun m _ ↦ hβ_pos m)
        (fun m _ ↦ hgrowth m) (Nat.zero_le j)).1
  exact dimH_liminfApproxSet_le hTB hreg hβ_pos hβ_one
    (Filter.Eventually.of_forall hP_sep) hτ_gt hτ_lt
    (fun h' hh' _ ↦ Filter.Eventually.of_forall fun j ↦ hh'.le.trans (hgrowth j))

end MainUpperBounds

end Papers.arxiv_2309_13338
