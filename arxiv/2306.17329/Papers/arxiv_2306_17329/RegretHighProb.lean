module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sakshi Arya, Bharath K. Sriperumbudur,
   "Kernel $ε$-Greedy for Multi-Armed Bandits with Covariates", arXiv:2306.17329,
   https://arxiv.org/abs/2306.17329. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Mathlib.Analysis.MeanInequalities
public import Papers.arxiv_2306_17329.EstimationInfinite
public import Papers.arxiv_2306_17329.EstimationFinite

/-!
# High-Probability Cumulative Regret Bounds (Theorems 3 & 4 and Remarks 2 & 3)

Cumulative regret decomposition, Hölder randomization bounds, high-probability cumulative regret
bounds in infinite-dimensional (Theorem 3) and finite-dimensional (Theorem 4) RKHSs, and
exploration-rate balancing analyses (Remarks 2 and 3) from Section 5 and Sections 7.3–7.4 of
Arya and Sriperumbudur, *Kernel $\epsilon$-Greedy for Multi-Armed Bandits with Covariates*,
proved directly from `IsEpsGreedyMABCFiltration` with zero callbacks under standard Lean axioms.

## Formalization notes

In Section 7.3, $P(\hat{a}_t \ne A_t \mid \mathcal{F}_{t-1},
X_t) = \epsilon_t$ rather than $\epsilon_t / (L - 1)$ for $L \ge 3$ (coinciding at $L = 2$).
Theorems 3 and 4 are proved with the sharp $\sqrt{\kappa}$ RKHS evaluation bound (and $\kappa$
corollaries for $\kappa \ge 1$) via $L^2(\mu)$-Minkowski summation of the coercivity-event noise
and coercivity-failure indicator together with Markov's inequality (plus pointwise deterministic
bias), retaining the exact regularization schedules `regParamInfinite ... (δ / L)` and
`regParamFiniteRegret L` with no per-step sample-size constraints and preserving sublinear
polynomial-exploration rates (`theorem3_polynomial_eps_est_sum_le`,
`theorem4_polynomial_eps_est_sum_le`).
-/

public section

open Filter Topology TopologicalSpace MeasureTheory ContinuousLinearMap InnerProductSpace Set
open scoped InnerProductSpace RealInnerProductSpace InnerProduct

namespace Papers.arxiv_2306_17329

private theorem sqrt_le_self_of_one_le {κ : ℝ} (h1 : 1 ≤ κ) : Real.sqrt κ ≤ κ := by
  nlinarith [Real.mul_self_sqrt (by linarith : 0 ≤ κ),
    show 1 ≤ Real.sqrt κ by simpa using Real.sqrt_le_sqrt h1]
private theorem card_filter_lt_le (T t₀ : ℕ) :
    ((Finset.univ.filter (fun t : Fin T ↦ (t : ℕ) < t₀)).card : ℝ) ≤ (t₀ : ℝ) := by
  set S := Finset.univ.filter (fun t : Fin T ↦ (t : ℕ) < t₀)
  have h1 : S.card ≤ (Finset.range t₀).card := by
    rw [← Finset.card_image_of_injective S Fin.val_injective]
    exact Finset.card_le_card fun m hm ↦ by
      rcases Finset.mem_image.mp hm with ⟨t, ht, rfl⟩
      exact Finset.mem_range.mpr (Finset.mem_filter.mp ht).2
  simpa using h1
private theorem integral_mul_le_sqrt_mul_sqrt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : Integrable (fun ω ↦ (f ω) ^ 2) μ)
    (hg : Integrable (fun ω ↦ (g ω) ^ 2) μ) (hfg : Integrable (fun ω ↦ f ω * g ω) μ) :
    (∫ ω, f ω * g ω ∂μ) ≤ Real.sqrt (∫ ω, (f ω) ^ 2 ∂μ) * Real.sqrt (∫ ω, (g ω) ^ 2 ∂μ) := by
  set A := ∫ ω, (f ω) ^ 2 ∂μ; set B := ∫ ω, f ω * g ω ∂μ; set C := ∫ ω, (g ω) ^ 2 ∂μ
  have hA : 0 ≤ A := integral_nonneg fun ω ↦ sq_nonneg (f ω)
  have hC : 0 ≤ C := integral_nonneg fun ω ↦ sq_nonneg (g ω)
  have hquad : ∀ c : ℝ, 0 ≤ A + 2 * c * B + c ^ 2 * C := fun c ↦ by
    have h12 : Integrable (fun ω ↦ (f ω) ^ 2 + (2 * c) * (f ω * g ω)) μ :=
      hf.add (hfg.const_mul (2 * c))
    have hpt : (fun ω ↦ (f ω + c * g ω) ^ 2) =
        fun ω ↦ ((f ω) ^ 2 + (2 * c) * (f ω * g ω)) + c ^ 2 * (g ω) ^ 2 := funext fun ω ↦ by ring
    have hnn : 0 ≤ ∫ ω, (f ω + c * g ω) ^ 2 ∂μ := integral_nonneg fun ω ↦ sq_nonneg _
    rw [hpt, integral_add h12 (hg.const_mul (c ^ 2)), integral_add hf (hfg.const_mul (2 * c)),
      integral_const_mul, integral_const_mul] at hnn; linarith
  rcases eq_or_lt_of_le hC with hC0 | hC_pos
  · have hB0 : B = 0 := by
      by_contra hne
      have h := hquad (-(A + 1) / (2 * B)); rw [← hC0, mul_zero, add_zero] at h
      linarith [show 2 * (-(A + 1) / (2 * B)) * B = -(A + 1) by field_simp [hne]]
    rw [hB0]; exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  · have hB2 : B ^ 2 ≤ A * C := by
      have h := hquad (-B / C)
      rwa [show A + 2 * (-B / C) * B + (-B / C) ^ 2 * C = A - B ^ 2 / C by
        field_simp [hC_pos.ne']; ring, sub_nonneg, div_le_iff₀ hC_pos] at h
    exact (le_abs_self B).trans ((Real.sqrt_sq_eq_abs B).symm.trans_le
      ((Real.sqrt_le_sqrt hB2).trans_eq (Real.sqrt_mul hA C)))
private theorem integral_sq_add_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf_m : AEStronglyMeasurable f μ) (hg_m : AEStronglyMeasurable g μ)
    (hf : Integrable (fun ω ↦ (f ω) ^ 2) μ) (hg : Integrable (fun ω ↦ (g ω) ^ 2) μ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hfa : (∫ ω, (f ω) ^ 2 ∂μ) ≤ a ^ 2) (hgb : (∫ ω, (g ω) ^ 2 ∂μ) ≤ b ^ 2) :
    Integrable (fun ω ↦ (f ω + g ω) ^ 2) μ ∧ (∫ ω, (f ω + g ω) ^ 2 ∂μ) ≤ (a + b) ^ 2 := by
  have hfg : Integrable (fun ω ↦ f ω * g ω) μ :=
    ((hf.add hg).const_mul (1 / 2 : ℝ)).mono' (hf_m.mul hg_m)
      (Filter.Eventually.of_forall fun ω ↦ by
        simp only [Real.norm_eq_abs, abs_mul, Pi.add_apply]
        nlinarith [sq_nonneg (|f ω| - |g ω|), sq_abs (f ω), sq_abs (g ω)])
  have h12 : Integrable (fun ω ↦ (f ω) ^ 2 + 2 * (f ω * g ω)) μ := hf.add (hfg.const_mul 2)
  have hpt : (fun ω ↦ (f ω + g ω) ^ 2) = fun ω ↦ ((f ω) ^ 2 + 2 * (f ω * g ω)) + (g ω) ^ 2 :=
    funext fun ω ↦ by ring
  refine ⟨hpt ▸ h12.add hg, ?_⟩
  rw [hpt, integral_add h12 hg, integral_add hf (hfg.const_mul 2), integral_const_mul]
  have hprod : Real.sqrt (∫ ω, (f ω) ^ 2 ∂μ) * Real.sqrt (∫ ω, (g ω) ^ 2 ∂μ) ≤ a * b :=
    mul_le_mul (by simpa only [Real.sqrt_sq ha] using Real.sqrt_le_sqrt hfa)
      (by simpa only [Real.sqrt_sq hb] using Real.sqrt_le_sqrt hgb) (Real.sqrt_nonneg _) ha
  linarith [integral_mul_le_sqrt_mul_sqrt hf hg hfg,
    show (a + b) ^ 2 = a ^ 2 + 2 * (a * b) + b ^ 2 by ring]
private theorem integral_sq_sum_le_sq_sum {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (S : Finset ι) (f : ι → Ω → ℝ) (a : ι → ℝ)
    (hf_m : ∀ x ∈ S, AEStronglyMeasurable (f x) μ)
    (hf_int : ∀ x ∈ S, Integrable (fun ω ↦ (f x ω) ^ 2) μ)
    (ha_nn : ∀ x ∈ S, 0 ≤ a x) (hbound : ∀ x ∈ S, (∫ ω, (f x ω) ^ 2 ∂μ) ≤ (a x) ^ 2) :
    AEStronglyMeasurable (fun ω ↦ ∑ x ∈ S, f x ω) μ ∧
      Integrable (fun ω ↦ (∑ x ∈ S, f x ω) ^ 2) μ ∧
      (∫ ω, (∑ x ∈ S, f x ω) ^ 2 ∂μ) ≤ (∑ x ∈ S, a x) ^ 2 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨by simpa using aestronglyMeasurable_const, by simp, by simp⟩
  | insert x s hx ih =>
      have hmx := Finset.mem_insert_self x s
      have hsub : ∀ y ∈ s, y ∈ insert x s := fun _ hy ↦ Finset.mem_insert_of_mem hy
      obtain ⟨hs_m, hs_int, hs_le⟩ := ih (fun y hy ↦ hf_m y (hsub y hy))
        (fun y hy ↦ hf_int y (hsub y hy)) (fun y hy ↦ ha_nn y (hsub y hy))
        (fun y hy ↦ hbound y (hsub y hy))
      have heq : (fun ω ↦ ∑ y ∈ insert x s, f y ω) = fun ω ↦ f x ω + ∑ y ∈ s, f y ω :=
        funext fun ω ↦ Finset.sum_insert hx
      have hsq : (fun ω ↦ (∑ y ∈ insert x s, f y ω) ^ 2) = fun ω ↦ (f x ω + ∑ y ∈ s, f y ω) ^ 2 :=
        funext fun ω ↦ by rw [Finset.sum_insert hx]
      obtain ⟨hadd_int, hadd_le⟩ := integral_sq_add_le (hf_m x hmx) hs_m (hf_int x hmx) hs_int
        (ha_nn x hmx) (Finset.sum_nonneg fun y hy ↦ ha_nn y (hsub y hy)) (hbound x hmx) hs_le
      exact ⟨heq ▸ (hf_m x hmx).add hs_m, hsq ▸ hadd_int,
        by rw [hsq, Finset.sum_insert hx]; exact hadd_le⟩
private theorem measureReal_gt_le_of_integral_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {g : Ω → ℝ} (hg_int : Integrable (fun ω ↦ (g ω) ^ 2) μ)
    {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) (hvar : (∫ ω, (g ω) ^ 2 ∂μ) ≤ δ * M ^ 2) :
    μ.real {ω | M < g ω} ≤ δ := by
  rcases eq_or_lt_of_le hM with rfl | hM_pos
  · have hae0 := (integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun ω ↦ sq_nonneg (g ω)) hg_int).mp
      (le_antisymm (by simpa using hvar) (integral_nonneg fun ω ↦ sq_nonneg (g ω)))
    have hnull : μ {ω | 0 < g ω} = 0 :=
      measure_mono_null (fun ω (hω : 0 < g ω) ↦ pow_ne_zero 2 hω.ne') (ae_iff.mp hae0)
    simp [Measure.real, hnull, hδ.le]
  · exact (measureReal_gt_le_integral_sq_div hg_int hM_pos).trans
      ((div_le_iff₀ (sq_pos_of_pos hM_pos)).mpr hvar)
private noncomputable def maxFinL {L : ℕ} (g : Fin L → ℝ) : ℝ :=
  ((((Finset.univ : Finset (Fin L)).sup fun i ↦ Real.toNNReal (g i)) : NNReal) : ℝ)
private theorem maxFinL_nonneg {L : ℕ} (g : Fin L → ℝ) : 0 ≤ maxFinL g := NNReal.coe_nonneg _
private theorem le_maxFinL {L : ℕ} (g : Fin L → ℝ) (i : Fin L) : g i ≤ maxFinL g :=
  ((le_max_left (g i) 0).trans_eq (Real.coe_toNNReal' (g i)).symm).trans (NNReal.coe_le_coe.mpr
    (Finset.le_sup (f := fun j : Fin L ↦ Real.toNNReal (g j)) (Finset.mem_univ i)))
private theorem maxFinL_le_iff {L : ℕ} (g : Fin L → ℝ) {b : ℝ} (hb : 0 ≤ b) :
    maxFinL g ≤ b ↔ ∀ i : Fin L, g i ≤ b :=
  ⟨fun h i ↦ (le_maxFinL g i).trans h, fun h ↦ by
    rw [maxFinL, ← Real.coe_toNNReal b hb, NNReal.coe_le_coe]
    exact Finset.sup_le fun i _ ↦ Real.toNNReal_le_toNNReal (h i)⟩
private theorem measurable_maxFinL {Ω : Type*} [MeasurableSpace Ω] {L : ℕ}
    {g : Fin L → Ω → ℝ} (hg : ∀ i : Fin L, Measurable (g i)) :
    Measurable (fun ω ↦ maxFinL (fun i ↦ g i ω)) := by
  have hgen : ∀ S : Finset (Fin L),
      Measurable (fun ω ↦ (((S.sup fun i ↦ Real.toNNReal (g i ω)) : NNReal) : ℝ)) := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => simp [measurable_const]
    | insert a s _ ih =>
        have heq : (fun ω ↦ ((((insert a s).sup fun i ↦ Real.toNNReal (g i ω)) : NNReal) : ℝ)) =
            fun ω ↦ max (max (g a ω) 0) (((s.sup fun i ↦ Real.toNNReal (g i ω)) : NNReal) : ℝ) :=
          funext fun ω ↦ by rw [Finset.sup_insert, NNReal.coe_max, Real.coe_toNNReal']
        exact heq ▸ ((hg a).max measurable_const).max ih
  exact hgen Finset.univ
private theorem sq_maxFinL_le_sum_sq {L : ℕ} (g : Fin L → ℝ) :
    (maxFinL g) ^ 2 ≤ ∑ i : Fin L, (g i) ^ 2 :=
  (pow_le_pow_left₀ (maxFinL_nonneg g) ((maxFinL_le_iff g (Real.sqrt_nonneg _)).mpr fun i ↦
    ((le_abs_self _).trans_eq (Real.sqrt_sq_eq_abs _).symm).trans (Real.sqrt_le_sqrt
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg (g j)) (Finset.mem_univ i)))) 2).trans_eq
    (Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg (g i)))
private theorem sum_range_sub_self (f : ℕ → ℝ) (T : ℕ) :
    ∑ k ∈ Finset.range T, (f (k + 1) - f k) = f T - f 0 := by
  induction T with | zero => simp | succ n ih => rw [Finset.sum_range_succ, ih]; ring

private theorem sum_rpow_sub_one_le_div {T t₀ : ℕ} (ht₀ : 1 ≤ t₀) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) :
    ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ t₀ ≤ (t : ℕ)), ((t : ℕ) : ℝ) ^ (r - 1) ≤
      (T : ℝ) ^ r / r := by
  set S_post : Finset (Fin T) := Finset.univ.filter (fun t : Fin T ↦ t₀ ≤ (t : ℕ))
  have hstep : ∀ k : ℕ,
      r * ((k + 1 : ℕ) : ℝ) ^ (r - 1) ≤ ((k + 1 : ℕ) : ℝ) ^ r - (k : ℝ) ^ r := fun k ↦ by
    set m : ℝ := ((k + 1 : ℕ) : ℝ); have hm_pos : 0 < m := by positivity
    have ham := Real.geom_mean_le_arith_mean2_weighted hr0.le (by linarith : 0 ≤ 1 - r)
      (div_nonneg (Nat.cast_nonneg k) hm_pos.le) zero_le_one (by ring : r + (1 - r) = 1)
    rw [Real.one_rpow, mul_one, mul_one, Real.div_rpow (Nat.cast_nonneg k) hm_pos.le,
      show r * ((k : ℝ) / m) + (1 - r) = 1 - r / m by
        rw [show (k : ℝ) = m - 1 by dsimp [m]; push_cast; ring]; field_simp [hm_pos.ne']; ring]
      at ham
    have hmul := mul_le_mul_of_nonneg_right ham (Real.rpow_nonneg hm_pos.le r)
    rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hm_pos r).ne',
      show (1 - r / m) * m ^ r = m ^ r - r * m ^ (r - 1) by
        rw [sub_mul, one_mul, div_mul_eq_mul_div, mul_div_assoc, Real.rpow_sub hm_pos,
          Real.rpow_one]] at hmul; linarith
  have hrange_le : ∑ k ∈ Finset.range T, ((k + 1 : ℕ) : ℝ) ^ (r - 1) ≤ (T : ℝ) ^ r / r :=
    (le_div_iff₀ hr0).mpr (by
      rw [mul_comm, Finset.mul_sum]
      exact (Finset.sum_le_sum fun k _ ↦ hstep k).trans_eq
        ((sum_range_sub_self (fun k : ℕ ↦ (k : ℝ) ^ r) T).trans (by
          rw [Nat.cast_zero, Real.zero_rpow hr0.ne', sub_zero])))
  have hinj : Set.InjOn (fun t : Fin T ↦ (t : ℕ) - 1) (S_post : Set (Fin T)) :=
    fun t₁ ht₁ t₂ ht₂ heq ↦ Fin.ext (by
      dsimp only at heq
      have := ht₀.trans (Finset.mem_filter.mp ht₁).2
      have := ht₀.trans (Finset.mem_filter.mp ht₂).2; omega)
  have heq : ∑ t ∈ S_post, ((t : ℕ) : ℝ) ^ (r - 1) =
      ∑ k ∈ S_post.image (fun t : Fin T ↦ (t : ℕ) - 1), ((k + 1 : ℕ) : ℝ) ^ (r - 1) := by
    rw [Finset.sum_image hinj]
    exact Finset.sum_congr rfl fun t ht ↦ by
      rw [Nat.sub_add_cancel (ht₀.trans (Finset.mem_filter.mp ht).2)]
  exact heq.trans_le ((Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ by
      rcases Finset.mem_image.mp hk with ⟨t, _, rfl⟩; exact Finset.mem_range.mpr (by omega))
      (fun _ _ _ ↦ by positivity)).trans hrange_le)

private theorem inv_eps_sum_le_rpow {T : ℕ} {β : ℝ} (hβ0 : 0 < β) (t : Fin T)
    (ht : 1 ≤ (t : ℕ)) :
    (1 / ((t : ℕ) : ℝ) ^ 2) *
        ∑ s : Fin (t : ℕ), 1 / (((Fin.castLE t.isLt.le s : ℕ) + 1 : ℝ) ^ (-β)) ≤
      ((t : ℕ) : ℝ) ^ (β - 1) := by
  have ht_pos : (0 : ℝ) < ((t : ℕ) : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one ht)
  have hsum : (∑ s : Fin (t : ℕ), 1 / (((Fin.castLE t.isLt.le s : ℕ) + 1 : ℝ) ^ (-β))) ≤
      ((t : ℕ) : ℝ) * ((t : ℕ) : ℝ) ^ β :=
    ((Finset.sum_congr rfl fun (s : Fin (t : ℕ)) _ ↦ by
      rw [Fin.val_castLE, Real.rpow_neg (by positivity), one_div, inv_inv]).trans_le
      (Finset.sum_le_sum fun (s : Fin (t : ℕ)) _ ↦ Real.rpow_le_rpow (by positivity)
        (show ((s : ℕ) : ℝ) + 1 ≤ ((t : ℕ) : ℝ) by exact_mod_cast Nat.succ_le_of_lt s.isLt)
        hβ0.le)).trans_eq (by simp)
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq
    ((by field_simp [ht_pos.ne'] : (1 / ((t : ℕ) : ℝ) ^ 2) * (((t : ℕ) : ℝ) * ((t : ℕ) : ℝ) ^ β) =
      ((t : ℕ) : ℝ) ^ β / ((t : ℕ) : ℝ)).trans (by rw [Real.rpow_sub ht_pos, Real.rpow_one]))

/-! ### 1. Regret decomposition, Hölder randomization bound, and Discrepancy 3 -/

section RegretDecompositionAndRandomization

section NormedDefs
variable {H : Type*} [NormedAddCommGroup H]
/-- Maximum pairwise RKHS norm distance $\Lambda = \sup_{a \ne a'} \|f_a - f_{a'}\|_{\mathcal{H}}$.
-/
noncomputable def maxArmPairDist {L : ℕ} (f : Fin L → H) : ℝ :=
  ((((Finset.univ : Finset (Fin L)).offDiag.sup fun p ↦ Real.toNNReal ‖f p.1 - f p.2‖) : NNReal) :
    ℝ)
theorem maxArmPairDist_def {L : ℕ} (f : Fin L → H) : maxArmPairDist f =
    ((((Finset.univ : Finset (Fin L)).offDiag.sup fun p ↦
      Real.toNNReal ‖f p.1 - f p.2‖) : NNReal) : ℝ) := by rfl
theorem maxArmPairDist_nonneg {L : ℕ} (f : Fin L → H) : 0 ≤ maxArmPairDist f := NNReal.coe_nonneg _
theorem norm_sub_le_maxArmPairDist {L : ℕ} (f : Fin L → H) (a a' : Fin L) :
    ‖f a - f a'‖ ≤ maxArmPairDist f := by
  by_cases h : a = a'
  · subst h; rw [sub_self, norm_zero]; exact maxArmPairDist_nonneg f
  · have hmem : (a, a') ∈ (Finset.univ : Finset (Fin L)).offDiag :=
      Finset.mem_offDiag.mpr ⟨Finset.mem_univ a, Finset.mem_univ a', h⟩
    rw [maxArmPairDist_def]
    simpa only [Real.coe_toNNReal _ (norm_nonneg _)] using NNReal.coe_le_coe.mpr
      (Finset.le_sup (f := fun p : Fin L × Fin L ↦ Real.toNNReal ‖f p.1 - f p.2‖) hmem)
theorem maxArmPairDist_eq_sup_univ {L : ℕ} (f : Fin L → H) : maxArmPairDist f =
    ((((Finset.univ : Finset (Fin L × Fin L)).sup fun p ↦
      Real.toNNReal ‖f p.1 - f p.2‖) : NNReal) : ℝ) := by
  rw [maxArmPairDist_def]; congr 1
  refine le_antisymm (Finset.sup_mono (Finset.subset_univ _)) (Finset.sup_le fun p _ ↦ ?_)
  by_cases h : p.1 = p.2
  · simp [h]
  · exact Finset.le_sup (f := fun q : Fin L × Fin L ↦ Real.toNNReal ‖f q.1 - f q.2‖)
      (Finset.mem_offDiag.mpr ⟨Finset.mem_univ p.1, Finset.mem_univ p.2, h⟩)
/-- Post-initialization Hölder randomization regret bound term
$\sqrt{\kappa}\,|S|^{1 - 1/p} \bigl[\sum_{t \in S} \epsilon_t +
(\delta^{-1} \sum_{t \in S} \epsilon_t)^{1/2}\bigr]^{1/p} \Lambda$. -/
noncomputable def postInitRandBound {L T : ℕ} (S : Finset (Fin T)) (κ δ p : ℝ)
    (ε : Fin T → ℝ) (f : Fin L → H) : ℝ :=
  Real.sqrt κ * (S.card : ℝ) ^ (1 - 1 / p) *
    ((∑ t ∈ S, ε t) + ((1 / δ) * ∑ t ∈ S, ε t) ^ (1 / (2 : ℝ))) ^ (1 / p) * maxArmPairDist f
theorem postInitRandBound_def {L T : ℕ} (S : Finset (Fin T)) (κ δ p : ℝ) (ε : Fin T → ℝ)
    (f : Fin L → H) : postInitRandBound S κ δ p ε f = Real.sqrt κ * (S.card : ℝ) ^ (1 - 1 / p) *
      ((∑ t ∈ S, ε t) + ((1 / δ) * ∑ t ∈ S, ε t) ^ (1 / (2 : ℝ))) ^ (1 / p) *
      maxArmPairDist f := by rfl
theorem postInitRandBound_nonneg {L T : ℕ} (S : Finset (Fin T)) (κ : ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (p : ℝ) {ε : Fin T → ℝ} (hε : ∀ t ∈ S, 0 ≤ ε t) (f : Fin L → H) :
    0 ≤ postInitRandBound S κ δ p ε f := by
  rw [postInitRandBound_def]
  have hS := Finset.sum_nonneg hε; have hΛ := maxArmPairDist_nonneg f; positivity
/-- Maximum RKHS norm estimation error $\sup_{a \in \mathcal{A}} \|\hat{f}_a - f_a\|_{\mathcal{H}}$.
-/
noncomputable def maxArmEstimationError {L : ℕ} (fHat f : Fin L → H) : ℝ :=
  ((((Finset.univ : Finset (Fin L)).sup fun a ↦ Real.toNNReal ‖fHat a - f a‖) : NNReal) : ℝ)
theorem maxArmEstimationError_def {L : ℕ} (fHat f : Fin L → H) : maxArmEstimationError fHat f =
    ((((Finset.univ : Finset (Fin L)).sup fun a ↦ Real.toNNReal ‖fHat a - f a‖) : NNReal) : ℝ) := by
  rfl
theorem maxArmEstimationError_nonneg {L : ℕ} (fHat f : Fin L → H) :
    0 ≤ maxArmEstimationError fHat f := NNReal.coe_nonneg _
theorem norm_sub_le_maxArmEstimationError {L : ℕ} (fHat f : Fin L → H) (a : Fin L) :
    ‖fHat a - f a‖ ≤ maxArmEstimationError fHat f := by
  rw [maxArmEstimationError_def]
  simpa only [Real.coe_toNNReal _ (norm_nonneg _)] using NNReal.coe_le_coe.mpr
    (Finset.le_sup (f := fun b : Fin L ↦ Real.toNNReal ‖fHat b - f b‖) (Finset.mem_univ a))
theorem maxArmEstimationError_le_iff {L : ℕ} (fHat f : Fin L → H) {b : ℝ} (hb : 0 ≤ b) :
    maxArmEstimationError fHat f ≤ b ↔ ∀ a : Fin L, ‖fHat a - f a‖ ≤ b :=
  ⟨fun h a ↦ (norm_sub_le_maxArmEstimationError fHat f a).trans h, fun h ↦ by
    rw [maxArmEstimationError_def, ← Real.coe_toNNReal b hb, NNReal.coe_le_coe]
    exact Finset.sup_le fun a _ ↦ Real.toNNReal_le_toNNReal (h a)⟩
end NormedDefs

section PointwiseDecomposition
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {X : Type*} [RKHS ℝ H X ℝ]

/-- Maximum pointwise prediction error $\sup_{a \in \mathcal{A}} |f_a(x) - \hat{f}_a(x)|$. -/
noncomputable def maxPointwiseEstError {L : ℕ} (f fHat : Fin L → H) (x : X) : ℝ :=
  ((((Finset.univ : Finset (Fin L)).sup fun a ↦ Real.toNNReal |f a x - fHat a x|) : NNReal) : ℝ)
theorem maxPointwiseEstError_def {L : ℕ} (f fHat : Fin L → H) (x : X) :
    maxPointwiseEstError f fHat x = ((((Finset.univ : Finset (Fin L)).sup fun a ↦
      Real.toNNReal |f a x - fHat a x|) : NNReal) : ℝ) := by rfl
theorem maxPointwiseEstError_nonneg {L : ℕ} (f fHat : Fin L → H) (x : X) :
    0 ≤ maxPointwiseEstError f fHat x := NNReal.coe_nonneg _
theorem abs_sub_le_maxPointwiseEstError {L : ℕ} (f fHat : Fin L → H) (x : X) (a : Fin L) :
    |f a x - fHat a x| ≤ maxPointwiseEstError f fHat x := by
  rw [maxPointwiseEstError_def]
  simpa only [Real.coe_toNNReal _ (abs_nonneg _)] using NNReal.coe_le_coe.mpr
    (Finset.le_sup (f := fun b : Fin L ↦ Real.toNNReal |f b x - fHat b x|) (Finset.mem_univ a))

/-- Pointwise-to-RKHS estimation error bound ($\sqrt{\kappa}$ form). -/
theorem maxPointwiseEstError_le_sqrt_kappa_mul [CompleteSpace H] {κ : ℝ} (hκ : IsBoundedRKHS H κ)
    {L : ℕ} (f fHat : Fin L → H) (x : X) :
    maxPointwiseEstError f fHat x ≤ Real.sqrt κ * maxArmEstimationError fHat f := by
  rw [maxPointwiseEstError_def, ← Real.coe_toNNReal _
    (mul_nonneg (Real.sqrt_nonneg κ) (maxArmEstimationError_nonneg fHat f)), NNReal.coe_le_coe]
  refine Finset.sup_le fun a _ ↦ Real.toNNReal_le_toNNReal ?_
  rw [abs_sub_comm, show fHat a x - f a x = (fHat a - f a) x by simp]
  exact (hκ.abs_apply_le_sqrt_mul_norm (fHat a - f a) x).trans
    (mul_le_mul_of_nonneg_left (norm_sub_le_maxArmEstimationError fHat f a) (Real.sqrt_nonneg κ))

/-- Pointwise-to-RKHS estimation error bound for $\kappa \ge 1$. -/
theorem maxPointwiseEstError_le_kappa_mul [CompleteSpace H] {κ : ℝ} (hκ : IsBoundedRKHS H κ)
    (h1 : 1 ≤ κ) {L : ℕ} (f fHat : Fin L → H) (x : X) :
    maxPointwiseEstError f fHat x ≤ κ * maxArmEstimationError fHat f :=
  (maxPointwiseEstError_le_sqrt_kappa_mul hκ f fHat x).trans
    (mul_le_mul_of_nonneg_right (sqrt_le_self_of_one_le h1) (maxArmEstimationError_nonneg fHat f))

/-- Greedy arm predicate $\forall a, \hat{f}_a(x) \le \hat{f}_A(x)$. -/
def IsGreedyArm {L : ℕ} (fHat : Fin L → H) (x : X) (A : Fin L) : Prop :=
  ∀ a : Fin L, fHat a x ≤ fHat A x
theorem isGreedyArm_def {L : ℕ} (fHat : Fin L → H) (x : X) (A : Fin L) :
    IsGreedyArm fHat x A ↔ ∀ a : Fin L, fHat a x ≤ fHat A x := Iff.rfl

/-- Cumulative estimation error $\sum_{t=1}^T \sup_{a \in \mathcal{A}} |f_a(X_t) -
\hat{f}_{a,t}(X_t)|$. -/
noncomputable def cumulativeEstimationError {L T : ℕ} (f : Fin L → H)
    (fHat : Fin T → Fin L → H) (X_cov : Fin T → X) : ℝ :=
  ∑ t : Fin T, maxPointwiseEstError f (fHat t) (X_cov t)
theorem cumulativeEstimationError_def {L T : ℕ} (f : Fin L → H) (fHat : Fin T → Fin L → H)
    (X_cov : Fin T → X) : cumulativeEstimationError f fHat X_cov =
      ∑ t : Fin T, maxPointwiseEstError f (fHat t) (X_cov t) := by rfl

/-- Randomization error $\sum_{t=1}^T |f_{A_t}(X_t) - f_{\hat{a}_t}(X_t)|$. -/
noncomputable def randomizationError {L T : ℕ} (f : Fin L → H) (X_cov : Fin T → X)
    (A aHat : Fin T → Fin L) : ℝ := ∑ t : Fin T, |f (A t) (X_cov t) - f (aHat t) (X_cov t)|
theorem randomizationError_def {L T : ℕ} (f : Fin L → H) (X_cov : Fin T → X)
    (A aHat : Fin T → Fin L) : randomizationError f X_cov A aHat =
      ∑ t : Fin T, |f (A t) (X_cov t) - f (aHat t) (X_cov t)| := by rfl

/-- **Instantaneous regret decomposition into estimation error and randomization error.** -/
theorem instantaneousRegret_le_two_mul_maxPointwiseEstError_add {L : ℕ}
    (f fHat : Fin L → H) (x : X) {aStar A aHat : Fin L} (hGreedy : IsGreedyArm fHat x A) :
    instantaneousRegret f x aStar aHat ≤
      2 * maxPointwiseEstError f fHat x + |f A x - f aHat x| := by
  rw [instantaneousRegret_def]
  linarith [(le_abs_self (f aStar x - fHat aStar x)).trans
      (abs_sub_le_maxPointwiseEstError f fHat x aStar),
    sub_nonpos.mpr ((isGreedyArm_def fHat x A).mp hGreedy aStar),
    ((le_abs_self (fHat A x - f A x)).trans_eq (abs_sub_comm _ _)).trans
      (abs_sub_le_maxPointwiseEstError f fHat x A), le_abs_self (f A x - f aHat x)]

/-- **Cumulative regret decomposition ($t_0 = 0$).** -/
theorem cumulativeRegret_le_two_mul_estimation_add_randomization {L T : ℕ}
    (f : Fin L → H) (fHat : Fin T → Fin L → H) (X_cov : Fin T → X) (aStar A aHat : Fin T → Fin L)
    (hGreedy : ∀ t : Fin T, IsGreedyArm (fHat t) (X_cov t) (A t)) :
    cumulativeRegret f X_cov aStar aHat ≤
      2 * cumulativeEstimationError f fHat X_cov + randomizationError f X_cov A aHat := by
  rw [cumulativeRegret_def, cumulativeEstimationError_def, randomizationError_def, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun t _ ↦
    instantaneousRegret_le_two_mul_maxPointwiseEstError_add f (fHat t) (X_cov t) (hGreedy t)

/-- **Sharp $\sqrt{\kappa}$ cumulative regret decomposition with initialization cutoff $t_0$.** -/
theorem cumulativeRegret_le_init_add_estimation_add_randomization_sqrt [CompleteSpace H]
    {κ : ℝ} (hκ : IsBoundedRKHS H κ) {L T : ℕ} (t₀ : ℕ) (f : Fin L → H)
    (fHat : Fin T → Fin L → H) (X_cov : Fin T → X) (aStar A aHat : Fin T → Fin L)
    (hGreedy : ∀ t : Fin T, t₀ ≤ (t : ℕ) → IsGreedyArm (fHat t) (X_cov t) (A t)) :
    cumulativeRegret f X_cov aStar aHat ≤ Real.sqrt κ * maxArmPairDist f * (t₀ : ℝ) +
        2 * (∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ t₀ ≤ (t : ℕ)),
          maxPointwiseEstError f (fHat t) (X_cov t)) +
        ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ t₀ ≤ (t : ℕ)),
          |f (A t) (X_cov t) - f (aHat t) (X_cov t)| := by
  set S_init : Finset (Fin T) := Finset.univ.filter (fun t : Fin T ↦ (t : ℕ) < t₀)
  set S_post : Finset (Fin T) := Finset.univ.filter (fun t : Fin T ↦ t₀ ≤ (t : ℕ))
  have hsplit : cumulativeRegret f X_cov aStar aHat =
      (∑ t ∈ S_init, instantaneousRegret f (X_cov t) (aStar t) (aHat t)) +
        ∑ t ∈ S_post, instantaneousRegret f (X_cov t) (aStar t) (aHat t) := by
    rw [cumulativeRegret_def,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : Fin T ↦ (t : ℕ) < t₀)]
    dsimp [S_init, S_post]; congr 2; ext t; simp
  have hinit : (∑ t ∈ S_init, instantaneousRegret f (X_cov t) (aStar t) (aHat t)) ≤
      Real.sqrt κ * maxArmPairDist f * (t₀ : ℝ) :=
    ((Finset.sum_le_sum fun t _ ↦ (hκ.instantaneousRegret_le f (X_cov t) (aStar t) (aHat t)).trans
      (mul_le_mul_of_nonneg_left (norm_sub_le_maxArmPairDist f _ _)
        (Real.sqrt_nonneg κ))).trans_eq (by simp only [Finset.sum_const, nsmul_eq_mul,
          S_init])).trans
      ((mul_le_mul_of_nonneg_right (card_filter_lt_le T t₀) (mul_nonneg (Real.sqrt_nonneg κ)
        (maxArmPairDist_nonneg f))).trans_eq (by ring))
  have hpost : (∑ t ∈ S_post, instantaneousRegret f (X_cov t) (aStar t) (aHat t)) ≤
      2 * (∑ t ∈ S_post, maxPointwiseEstError f (fHat t) (X_cov t)) +
        ∑ t ∈ S_post, |f (A t) (X_cov t) - f (aHat t) (X_cov t)| := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun t ht ↦ instantaneousRegret_le_two_mul_maxPointwiseEstError_add f
      (fHat t) (X_cov t) (hGreedy t (Finset.mem_filter.mp ht).2)
  linarith

/-- Cumulative regret decomposition with initialization cutoff $t_0$ ($\kappa \ge 1$ form). -/
theorem cumulativeRegret_le_init_add_estimation_add_randomization [CompleteSpace H]
    {κ : ℝ} (hκ : IsBoundedRKHS H κ) (h1 : 1 ≤ κ) {L T : ℕ} (t₀ : ℕ) (f : Fin L → H)
    (fHat : Fin T → Fin L → H) (X_cov : Fin T → X) (aStar A aHat : Fin T → Fin L)
    (hGreedy : ∀ t : Fin T, t₀ ≤ (t : ℕ) → IsGreedyArm (fHat t) (X_cov t) (A t)) :
    cumulativeRegret f X_cov aStar aHat ≤ κ * maxArmPairDist f * (t₀ : ℝ) +
        2 * (∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ t₀ ≤ (t : ℕ)),
          maxPointwiseEstError f (fHat t) (X_cov t)) +
        ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ t₀ ≤ (t : ℕ)),
          |f (A t) (X_cov t) - f (aHat t) (X_cov t)| := by
  linarith [cumulativeRegret_le_init_add_estimation_add_randomization_sqrt hκ t₀ f fHat X_cov
      aStar A aHat hGreedy,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (sqrt_le_self_of_one_le h1)
      (maxArmPairDist_nonneg f)) (Nat.cast_nonneg t₀)]

/-- Pointwise randomization error bound: $|f_A(x) - f_{\hat{a}}(x)| \le \sqrt{\kappa} \,
I\{\hat{a} \ne A\} \, \Lambda$. -/
theorem abs_sub_le_sqrt_kappa_mul_explorationMismatchInd [CompleteSpace H]
    {κ : ℝ} (hκ : IsBoundedRKHS H κ) {L : ℕ} (f : Fin L → H) (x : X) (A aHat : Fin L) :
    |f A x - f aHat x| ≤ Real.sqrt κ * explorationMismatchInd A aHat * maxArmPairDist f := by
  rw [explorationMismatchInd_def]; split_ifs with hne
  · rw [mul_one, show f A x - f aHat x = (f A - f aHat) x by simp]
    exact (hκ.abs_apply_le_sqrt_mul_norm (f A - f aHat) x).trans
      (mul_le_mul_of_nonneg_left (norm_sub_le_maxArmPairDist f A aHat) (Real.sqrt_nonneg κ))
  · push Not at hne; subst hne; simp

/-- **Subset Hölder randomization error bound** for any $S \subseteq \{0, \ldots, T-1\}$ and $p
\ge 1$. -/
theorem randomizationError_subset_le_holder [CompleteSpace H] {κ : ℝ} (hκ : IsBoundedRKHS H κ)
    {L T : ℕ} (S : Finset (Fin T)) (f : Fin L → H) (X_cov : Fin T → X)
    (A aHat : Fin T → Fin L) {p : ℝ} (hp : 1 ≤ p) :
    ∑ t ∈ S, |f (A t) (X_cov t) - f (aHat t) (X_cov t)| ≤
      Real.sqrt κ * (S.card : ℝ) ^ (1 - 1 / p) *
        (∑ t ∈ S, explorationMismatchInd (A t) (aHat t)) ^ (1 / p) * maxArmPairDist f := by
  set M : ℝ := ∑ t ∈ S, explorationMismatchInd (A t) (aHat t)
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun t _ ↦ explorationMismatchInd_nonneg _ _
  have hM_le : M ≤ (S.card : ℝ) :=
    (Finset.sum_le_sum fun t _ ↦ explorationMismatchInd_le_one (A t) (aHat t)).trans_eq (by simp)
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have h1p_nn : 0 ≤ 1 - 1 / p := sub_nonneg.mpr ((div_le_one hp_pos).mpr hp)
  have hM_holder : M ≤ (S.card : ℝ) ^ (1 - 1 / p) * M ^ (1 / p) := by
    by_cases hM0 : M = 0
    · rw [hM0, Real.zero_rpow (one_div_pos.mpr hp_pos).ne', mul_zero]
    · have hM_pos : 0 < M := lt_of_le_of_ne hM_nn (Ne.symm hM0)
      have h1 : M = M ^ (1 - 1 / p) * M ^ (1 / p) := by
        rw [← Real.rpow_add hM_pos, sub_add_cancel, Real.rpow_one]
      exact h1.trans_le (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hM_nn hM_le h1p_nn)
        (Real.rpow_nonneg hM_nn _))
  have hsum_le : ∑ t ∈ S, |f (A t) (X_cov t) - f (aHat t) (X_cov t)| ≤
      Real.sqrt κ * M * maxArmPairDist f := by
    dsimp [M]; rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun t _ ↦
      abs_sub_le_sqrt_kappa_mul_explorationMismatchInd hκ f (X_cov t) (A t) (aHat t)
  exact hsum_le.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM_holder
    (Real.sqrt_nonneg κ)) (maxArmPairDist_nonneg f)).trans_eq (by ring))

/-- **Hölder randomization error bound** over the full horizon (`Real.sqrt κ` form). -/
theorem randomizationError_le_holder [CompleteSpace H] {κ : ℝ} (hκ : IsBoundedRKHS H κ)
    {L T : ℕ} (f : Fin L → H) (X_cov : Fin T → X) (A aHat : Fin T → Fin L) {p : ℝ} (hp : 1 ≤ p) :
    randomizationError f X_cov A aHat ≤ Real.sqrt κ * (T : ℝ) ^ (1 - 1 / p) *
      (explorationMismatchCount A aHat) ^ (1 / p) * maxArmPairDist f := by
  simpa only [randomizationError_def, explorationMismatchCount_def, Finset.card_univ,
    Fintype.card_fin] using randomizationError_subset_le_holder hκ Finset.univ f X_cov A aHat hp

/-- **Hölder randomization error bound in the $\kappa \ge 1$ paper form.** -/
theorem randomizationError_le_holder_of_one_le_kappa [CompleteSpace H]
    {κ : ℝ} (hκ : IsBoundedRKHS H κ) (h1 : 1 ≤ κ) {L T : ℕ} (f : Fin L → H) (X_cov : Fin T → X)
    (A aHat : Fin T → Fin L) {p : ℝ} (hp : 1 ≤ p) :
    randomizationError f X_cov A aHat ≤ κ * (T : ℝ) ^ (1 - 1 / p) *
      (explorationMismatchCount A aHat) ^ (1 / p) * maxArmPairDist f :=
  ((randomizationError_le_holder hκ f X_cov A aHat hp).trans_eq (by ring)).trans
    ((mul_le_mul_of_nonneg_right (sqrt_le_self_of_one_le h1) (mul_nonneg (mul_nonneg
      (Real.rpow_nonneg (Nat.cast_nonneg T) _) (Real.rpow_nonneg
      (explorationMismatchCount_nonneg A aHat) _)) (maxArmPairDist_nonneg f))).trans_eq (by ring))

end PointwiseDecomposition

/-- **High-probability subset randomization error tail bound** directly from
`IsEpsGreedyMABCFiltration` (using `hFilt.measureReal_explorationMismatch_le`). -/
theorem measureReal_randomizationError_subset_gt_le {Ω X H : Type*} [m₀ : MeasurableSpace Ω]
    [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X ℝ] {L T : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Fin (T + 1)) m₀} {X_cov : Fin T → Ω → X} {A aHat : Fin T → Ω → Fin L}
    {ε : Fin T → ℝ} {e : Fin T → Ω → ℝ} {SigmaCov : H →L[ℝ] H} {σSq : ℝ}
    (hFilt : IsEpsGreedyMABCFiltration μ ℱ X_cov A aHat ε e SigmaCov σSq)
    {κ : ℝ} (hκ : IsBoundedRKHS H κ) (S : Finset (Fin T)) (f : Fin L → H) {δ p : ℝ}
    (hδ : 0 < δ) (hp : 1 ≤ p) :
    μ.real {ω | postInitRandBound S κ δ p ε f <
      ∑ t ∈ S, |f (A t ω) (X_cov t ω) - f (aHat t ω) (X_cov t ω)|} ≤ δ := by
  by_cases hS : S.Nonempty
  · have hsub : {ω | postInitRandBound S κ δ p ε f <
          ∑ t ∈ S, |f (A t ω) (X_cov t ω) - f (aHat t ω) (X_cov t ω)|} ⊆
        {ω | (∑ t ∈ S, ε t) + ((1 / δ) * ∑ t ∈ S, ε t) ^ (1 / (2 : ℝ)) <
          ∑ t ∈ S, explorationMismatchInd (A t ω) (aHat t ω)} := by
      intro ω hω; by_contra hnot; rw [Set.mem_ofPred_eq, not_lt] at hnot
      have hrpow := Real.rpow_le_rpow
        (Finset.sum_nonneg fun _ _ ↦ explorationMismatchInd_nonneg _ _) hnot
        (one_div_nonneg.mpr (zero_lt_one.trans_le hp).le)
      rw [postInitRandBound_def] at hω
      exact not_le_of_gt hω ((randomizationError_subset_le_holder hκ S f (fun t ↦ X_cov t ω)
        (fun t ↦ A t ω) (fun t ↦ aHat t ω) hp).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hrpow (mul_nonneg (Real.sqrt_nonneg κ)
            (Real.rpow_nonneg (Nat.cast_nonneg S.card) _))) (maxArmPairDist_nonneg f)))
    exact (measureReal_mono hsub).trans (hFilt.measureReal_explorationMismatch_le S hS hδ)
  · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hS
    have hnn := postInitRandBound_nonneg (∅ : Finset (Fin T)) κ hδ.le p (ε := ε)
      (fun _ ht ↦ absurd ht (Finset.notMem_empty _)) f
    simp only [Finset.sum_empty]
    rw [show {ω : Ω | postInitRandBound (∅ : Finset (Fin T)) κ δ p ε f < 0} = ∅ from
      Set.eq_empty_iff_forall_notMem.mpr fun _ h ↦ not_le_of_gt h hnn, measureReal_empty]
    exact hδ.le

/-- **Discrepancy 3:** for $L \ge 3$ and $\epsilon > 0$,
$\sum_{a \ne A} \pi(a) = \epsilon > \epsilon / (L - 1)$. -/
theorem counterexample_expectation_exploration_mismatch_ne_div {L : ℕ} (hL : 3 ≤ L)
    {ε : ℝ} (hε : 0 < ε) (A : Fin L) :
    ∑ a ∈ Finset.univ.erase A, epsGreedyPropensity L ε A a = ε ∧
      ε / ((L : ℝ) - 1) < ∑ a ∈ Finset.univ.erase A, epsGreedyPropensity L ε A a ∧
      ∑ a ∈ Finset.univ.erase A, epsGreedyPropensity L ε A a ≠ ε / ((L : ℝ) - 1) := by
  have hlt : ε / ((L : ℝ) - 1) < ε :=
    div_lt_self hε (by linarith [show (3 : ℝ) ≤ L by exact_mod_cast hL])
  rw [sum_epsGreedyPropensity_ne_greedy (by omega : 2 ≤ L) ε A]; exact ⟨rfl, hlt, hlt.ne'⟩

/-- For $L \ge 2$ and $\epsilon > 0$, $\sum_{a \ne A} \pi(a) = \epsilon / (L - 1) \iff L = 2$. -/
theorem sum_epsGreedyPropensity_ne_greedy_eq_div_iff_two {L : ℕ} (hL : 2 ≤ L)
    {ε : ℝ} (hε : 0 < ε) (A : Fin L) :
    (∑ a ∈ Finset.univ.erase A, epsGreedyPropensity L ε A a = ε / ((L : ℝ) - 1)) ↔ L = 2 := by
  rw [sum_epsGreedyPropensity_ne_greedy hL ε A]
  have hL_real : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  rw [eq_div_iff (by linarith : (L : ℝ) - 1 ≠ 0)]
  exact ⟨fun h ↦ by exact_mod_cast (by linarith [mul_left_cancel₀ hε.ne' (by linarith :
      ε * ((L : ℝ) - 1) = ε * 1)] : (L : ℝ) = 2), fun h ↦ by subst h; norm_num⟩

/-- **Joint-satisfiability remark for Theorem 4:** the finite-dimensional sample constraint fails
at $t = 1$. -/
theorem not_finite_constraint_at_step_one {L d : ℕ} (hL : 2 ≤ L) (hd : 1 ≤ d)
    {ε₀ δ η κ : ℝ} (hε₀_pos : 0 < ε₀) (hε₀_le : ε₀ ≤ ((L : ℝ) - 1) / (L : ℝ))
    (hδ_le : δ ≤ 1) (hη_pos : 0 < η) (hη_le : η ≤ κ) :
    ¬ ((1 / (1 : ℝ) ^ 2) * (1 / ε₀) ≤ δ * η / (4 * ((L : ℝ) - 1) * (d : ℝ) * κ)) := by
  have hL_real : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hd_real : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hden_pos : 0 < 4 * ((L : ℝ) - 1) * (d : ℝ) * κ :=
    mul_pos (mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)) (hη_pos.trans_le hη_le)
  have hLHS : 1 < (1 / (1 : ℝ) ^ 2) * (1 / ε₀) := by
    rw [one_pow, div_one, one_mul]
    exact (one_lt_div hε₀_pos).mpr (hε₀_le.trans_lt ((div_lt_one (by linarith)).mpr (by linarith)))
  have hRHS : δ * η / (4 * ((L : ℝ) - 1) * (d : ℝ) * κ) ≤ 1 / 4 := by
    rw [div_le_iff₀ hden_pos]; nlinarith [show 1 ≤ ((L : ℝ) - 1) * (d : ℝ) by nlinarith]
  linarith

end RegretDecompositionAndRandomization

/-! ### 2. Infinite-dimensional RKHS regret bound (Theorem 3) and rate analysis (Remark 2) -/

section Theorem3AndRemark2

/-- Normalized inverse-propensity sum $\Delta_t = \frac{L}{\delta t^2} \sum_{s=1}^t
\frac{1}{\epsilon_s}$. -/
noncomputable def regretDeltaInfinite (L : ℕ) (δ : ℝ) {t : ℕ} (ε : Fin t → ℝ) : ℝ :=
  ((L : ℝ) / (δ * (t : ℝ) ^ 2)) * ∑ s : Fin t, 1 / ε s
theorem regretDeltaInfinite_def (L : ℕ) (δ : ℝ) {t : ℕ} (ε : Fin t → ℝ) :
    regretDeltaInfinite L δ ε = ((L : ℝ) / (δ * (t : ℝ) ^ 2)) * ∑ s : Fin t, 1 / ε s := by rfl
private theorem regretDeltaInfinite_nonneg (L : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) {t : ℕ}
    {ε : Fin t → ℝ} (hε : ∀ s, 0 ≤ ε s) : 0 ≤ regretDeltaInfinite L δ ε :=
  mul_nonneg (div_nonneg (Nat.cast_nonneg L) (mul_nonneg hδ (sq_nonneg _)))
    (Finset.sum_nonneg fun s _ ↦ one_div_nonneg.mpr (hε s))

/-- Constant $\Theta = 4\sqrt{2} \max\{C_0, C_{\max}\}$ in Theorem 3. -/
noncomputable def regretThetaInfinite (σSq : ℝ) (L : ℕ) (A1 C_max : ℝ) : ℝ :=
  4 * Real.sqrt 2 * max (estConstZero σSq L A1) C_max
theorem regretThetaInfinite_def (σSq : ℝ) (L : ℕ) (A1 C_max : ℝ) :
    regretThetaInfinite σSq L A1 C_max =
      4 * Real.sqrt 2 * max (estConstZero σSq L A1) C_max := by rfl

theorem estRateExponent_strictMono_gamma {α γ₁ γ₂ : ℝ} (hα : 0 < α) (hγ₁ : 0 < γ₁)
    (hγ : γ₁ < γ₂) : estRateExponent α γ₁ < estRateExponent α γ₂ := by
  have hγ₂ := hγ₁.trans hγ
  rw [estRateExponent_def, estRateExponent_def,
    div_lt_div_iff₀ (by nlinarith) (by nlinarith)]
  nlinarith [mul_pos (mul_pos (sub_pos.mpr hγ) hα) (by linarith : 0 < α + 1)]
theorem estRateExponent_mono_gamma {α γ₁ γ₂ : ℝ} (hα : 0 < α) (hγ₁ : 0 < γ₁) (hγ : γ₁ ≤ γ₂) :
    estRateExponent α γ₁ ≤ estRateExponent α γ₂ :=
  (eq_or_lt_of_le hγ).elim (fun h ↦ h ▸ le_rfl)
    fun h ↦ (estRateExponent_strictMono_gamma hα hγ₁ h).le
theorem rpow_estRateExponent_le_piecewise {α γ_min γ_i γ_max Δ : ℝ} (hα : 0 < α)
    (hγ_min : 0 < γ_min) (hmin : γ_min ≤ γ_i) (hmax : γ_i ≤ γ_max) (hΔ : 0 < Δ) :
    Δ ^ (estRateExponent α γ_i) ≤
      if Δ < 1 then Δ ^ (estRateExponent α γ_min) else Δ ^ (estRateExponent α γ_max) := by
  split_ifs with hlt
  · exact Real.rpow_le_rpow_of_exponent_ge hΔ hlt.le (estRateExponent_mono_gamma hα hγ_min hmin)
  · exact Real.rpow_le_rpow_of_exponent_le (not_lt.mp hlt)
      (estRateExponent_mono_gamma hα (hγ_min.trans_le hmin) hmax)

/-- Online prefix IPWKR estimator $\hat{f}_{i, t}$ built from rounds $0, \ldots, t-1$. -/
noncomputable def onlineIpwkrArmEst {Ω X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {L T : ℕ}
    (X_cov : Fin T → Ω → X) (A aHat : Fin T → Ω → Fin L) (ε : Fin T → ℝ)
    (e : Fin T → Ω → ℝ) (fVec : Fin L → H) {t : ℕ} (ht_le : t ≤ T) (lam : ℝ)
    (i : Fin L) (ω : Ω) : H :=
  ipwkrEstimator H (fun s : Fin t ↦ X_cov (Fin.castLE ht_le s) ω)
    (fun s ↦ ipwWeight (epsGreedyPropensity L (ε (Fin.castLE ht_le s))
      (A (Fin.castLE ht_le s) ω)) (aHat (Fin.castLE ht_le s) ω) i)
    (fun s ↦ banditReward fVec (X_cov (Fin.castLE ht_le s) ω)
      (aHat (Fin.castLE ht_le s) ω) (e (Fin.castLE ht_le s) ω)) lam
theorem onlineIpwkrArmEst_def {Ω X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {L T : ℕ}
    (X_cov : Fin T → Ω → X) (A aHat : Fin T → Ω → Fin L) (ε : Fin T → ℝ)
    (e : Fin T → Ω → ℝ) (fVec : Fin L → H) {t : ℕ} (ht_le : t ≤ T) (lam : ℝ)
    (i : Fin L) (ω : Ω) : onlineIpwkrArmEst X_cov A aHat ε e fVec ht_le lam i ω =
      ipwkrEstimator H (fun s : Fin t ↦ X_cov (Fin.castLE ht_le s) ω)
        (fun s ↦ ipwWeight (epsGreedyPropensity L (ε (Fin.castLE ht_le s))
          (A (Fin.castLE ht_le s) ω)) (aHat (Fin.castLE ht_le s) ω) i)
        (fun s ↦ banditReward fVec (X_cov (Fin.castLE ht_le s) ω)
          (aHat (Fin.castLE ht_le s) ω) (e (Fin.castLE ht_le s) ω)) lam := by rfl

private theorem instantaneousRegret_le_coercivity_split {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {L : ℕ} {κ : ℝ}
    (hκ : IsBoundedRKHS H κ) (fVec fHat : Fin L → H) (x : X) {aStar A aHat : Fin L}
    (hGreedy : IsGreedyArm fHat x A) (normB : Fin L → ℝ) {v_val b_val : ℝ}
    (hv : 0 ≤ v_val) (hb : 0 ≤ b_val)
    (hgood : (∀ i : Fin L, normB i ≤ 1 / 2) →
      2 * Real.sqrt κ * maxArmEstimationError fHat fVec ≤ v_val + b_val) :
    instantaneousRegret fVec x aStar aHat ≤
      ((Real.sqrt κ * maxArmPairDist fVec * if (1 / 2 : ℝ) < maxFinL normB then 1 else 0) +
        v_val) + b_val + |fVec A x - fVec aHat x| := by
  split_ifs with hbad
  · linarith [(hκ.instantaneousRegret_le fVec x aStar aHat).trans (mul_le_mul_of_nonneg_left
      (norm_sub_le_maxArmPairDist fVec _ _) (Real.sqrt_nonneg κ)),
      abs_nonneg (fVec A x - fVec aHat x)]
  · linarith [(mul_le_mul_of_nonneg_left (maxPointwiseEstError_le_sqrt_kappa_mul hκ fVec fHat x)
      zero_le_two).trans ((le_of_eq (by ring)).trans (hgood ((maxFinL_le_iff normB
      (by norm_num)).mp (not_lt.mp hbad)))),
      instantaneousRegret_le_two_mul_maxPointwiseEstError_add fVec fHat x
        (aStar := aStar) (aHat := aHat) hGreedy]

section RegretTailContext
variable {Ω X H : Type*} [m₀ : MeasurableSpace Ω] [MeasurableSpace X] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {L T : ℕ} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration (Fin (T + 1)) m₀} {X_cov : Fin T → Ω → X}
  {A aHat : Fin T → Ω → Fin L} {ε : Fin T → ℝ} {e : Fin T → Ω → ℝ} {SigmaCov : H →L[ℝ] H}
  {σSq : ℝ}

private noncomputable abbrev rB {t : ℕ} (ht : t ≤ T) (X_cov : Fin T → Ω → X)
    (A aHat : Fin T → Ω → Fin L) (ε : Fin T → ℝ) (SigmaCov : H →L[ℝ] H) (lam : ℝ) (i : Fin L)
    (ω : Ω) : H →L[ℝ] H :=
  covDeviationOp (empiricalCovOp H (prefixFin ht (fun s ω' ↦ X_cov s ω') · ω)
    (fun s ↦ ipwWeight (epsGreedyPropensity L (ε (Fin.castLE ht s)) (A (Fin.castLE ht s) ω))
      (aHat (Fin.castLE ht s) ω) i)) SigmaCov lam

private noncomputable abbrev rN {t : ℕ} (ht : t ≤ T) (X_cov : Fin T → Ω → X)
    (A aHat : Fin T → Ω → Fin L) (ε : Fin T → ℝ) (e : Fin T → Ω → ℝ) (SigmaCov : H →L[ℝ] H)
    (lam : ℝ) (i : Fin L) (ω : Ω) : H :=
  resolventSqrt SigmaCov lam (ipwNoiseVec H (prefixFin ht (fun s ω' ↦ X_cov s ω') · ω)
    (fun s ↦ ipwWeight (epsGreedyPropensity L (ε (Fin.castLE ht s)) (A (Fin.castLE ht s) ω))
      (aHat (Fin.castLE ht s) ω) i) (prefixFin ht (fun s ω' ↦ e s ω') · ω))

private theorem measureReal_cumulativeRegret_gt_le_of_sum_tail
    (hFilt : IsEpsGreedyMABCFiltration μ ℱ X_cov A aHat ε e SigmaCov σSq)
    {κ : ℝ} (hκ : IsBoundedRKHS H κ) (fVec : Fin L → H) (aStar : Fin T → Ω → Fin L)
    (t₀ : ℕ) {δ p : ℝ} (hδ : 0 < δ) (hp : 1 ≤ p) (G : Ω → ℝ) {E_bound : ℝ}
    (hpt : ∀ ω, (∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ t₀ ≤ (t : ℕ)),
        instantaneousRegret fVec (X_cov t ω) (aStar t ω) (aHat t ω)) ≤
      G ω + ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ t₀ ≤ (t : ℕ)),
        |fVec (A t ω) (X_cov t ω) - fVec (aHat t ω) (X_cov t ω)|)
    (hG_tail : μ.real {ω | E_bound < G ω} ≤ δ) :
    μ.real {ω | Real.sqrt κ * maxArmPairDist fVec * (t₀ : ℝ) + E_bound +
        postInitRandBound (Finset.univ.filter (fun t : Fin T ↦ t₀ ≤ (t : ℕ))) κ δ p ε fVec <
      cumulativeRegret fVec (fun t ↦ X_cov t ω) (fun t ↦ aStar t ω)
        (fun t ↦ aHat t ω)} ≤ 2 * δ := by
  set S_init : Finset (Fin T) := Finset.univ.filter (fun t : Fin T ↦ (t : ℕ) < t₀)
  set S_post : Finset (Fin T) := Finset.univ.filter (fun t : Fin T ↦ t₀ ≤ (t : ℕ))
  set R_bound : ℝ := postInitRandBound S_post κ δ p ε fVec
  have hsub : {ω | Real.sqrt κ * maxArmPairDist fVec * (t₀ : ℝ) + E_bound + R_bound <
      cumulativeRegret fVec (fun t ↦ X_cov t ω) (fun t ↦ aStar t ω) (fun t ↦ aHat t ω)} ⊆
      {ω | E_bound < G ω} ∪
      {ω | R_bound < ∑ t ∈ S_post, |fVec (A t ω) (X_cov t ω) - fVec (aHat t ω) (X_cov t ω)|} := by
    intro ω hω; by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hω hnot
    have hsplit : cumulativeRegret fVec (fun t ↦ X_cov t ω) (fun t ↦ aStar t ω)
        (fun t ↦ aHat t ω) =
        (∑ t ∈ S_init, instantaneousRegret fVec (X_cov t ω) (aStar t ω) (aHat t ω)) +
          ∑ t ∈ S_post, instantaneousRegret fVec (X_cov t ω) (aStar t ω) (aHat t ω) := by
      rw [cumulativeRegret_def,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : Fin T ↦ (t : ℕ) < t₀)]
      dsimp [S_init, S_post]; congr 2; ext t; simp
    have hinit : (∑ t ∈ S_init, instantaneousRegret fVec (X_cov t ω) (aStar t ω) (aHat t ω)) ≤
        Real.sqrt κ * maxArmPairDist fVec * (t₀ : ℝ) :=
      ((Finset.sum_le_sum fun t _ ↦ (hκ.instantaneousRegret_le fVec (X_cov t ω) (aStar t ω)
        (aHat t ω)).trans (mul_le_mul_of_nonneg_left (norm_sub_le_maxArmPairDist fVec _ _)
        (Real.sqrt_nonneg κ))).trans_eq (by simp only [Finset.sum_const, nsmul_eq_mul,
          S_init])).trans ((mul_le_mul_of_nonneg_right (card_filter_lt_le T t₀)
          (mul_nonneg (Real.sqrt_nonneg κ) (maxArmPairDist_nonneg fVec))).trans_eq (by ring))
    linarith [hpt ω, hnot.1, hnot.2]
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans
    ((add_le_add hG_tail (measureReal_randomizationError_subset_gt_le hFilt hκ S_post fVec hδ
      hp)).trans_eq (two_mul δ).symm)

private theorem coercivity_noise_step_l2 [SeparableSpace H]
    (hFilt : IsEpsGreedyMABCFiltration μ ℱ X_cov A aHat ε e SigmaCov σSq)
    {κ : ℝ} (hκ : IsBoundedRKHS H κ) {t : ℕ} (ht_le : t ≤ T) (lam : Fin L → ℝ)
    {cU cV : ℝ} (w : Fin L → ℝ) {bB bN aU aV : ℝ} (haU : 0 ≤ aU) (haV : 0 ≤ aV)
    (hBle : ∀ i : Fin L, (∫ ω, ‖rB ht_le X_cov A aHat ε SigmaCov (lam i) i ω‖ ^ 2 ∂μ) ≤ bB)
    (hNle : ∀ i : Fin L, (w i) ^ 2 *
      (∫ ω, ‖rN ht_le X_cov A aHat ε e SigmaCov (lam i) i ω‖ ^ 2 ∂μ) ≤ bN)
    (hUeq : 4 * cU ^ 2 * (L : ℝ) * bB = aU ^ 2) (hVeq : cV ^ 2 * (L : ℝ) * bN = aV ^ 2) :
    let U : Ω → ℝ := fun ω ↦ cU *
      if (1 / 2 : ℝ) < maxFinL (fun i ↦ ‖rB ht_le X_cov A aHat ε SigmaCov (lam i) i ω‖) then 1
      else 0
    let V : Ω → ℝ := fun ω ↦
      cV * maxFinL (fun i ↦ w i * ‖rN ht_le X_cov A aHat ε e SigmaCov (lam i) i ω‖)
    AEStronglyMeasurable (fun ω ↦ U ω + V ω) μ ∧ Integrable (fun ω ↦ (U ω + V ω) ^ 2) μ ∧
      (∫ ω, (U ω + V ω) ^ 2 ∂μ) ≤ (aU + aV) ^ 2 := by
  intro U V
  have hBint := fun i ↦ hFilt.integrable_sq_norm_covDeviationOp hκ ht_le i (lam i)
  have hNint := fun i ↦ hFilt.integrable_sq_norm_resolventSqrt_ipwNoiseVec hκ ht_le i (lam i)
  have hUm : Measurable U := measurable_const.mul (Measurable.ite
    ((measurable_maxFinL fun i ↦ ((hFilt.base.stronglyMeasurable_covDeviationOp_prefix ht_le i
      (lam i)).mono (ℱ.le _)).norm.measurable) measurableSet_Ioi) measurable_const measurable_const)
  have hUint : Integrable (fun ω ↦ (U ω) ^ 2) μ := Integrable.of_bound
    (hUm.pow_const 2).aestronglyMeasurable (cU ^ 2) (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp [U]; split_ifs
      · rw [mul_one]
      · rw [mul_zero, zero_pow two_ne_zero]; positivity)
  have hUdom := (integrable_finsetSum Finset.univ fun i _ ↦ hBint i).const_mul (4 * cU ^ 2)
  have hUpt : ∀ ω, (U ω) ^ 2 ≤ 4 * cU ^ 2 * ∑ i : Fin L,
      ‖rB ht_le X_cov A aHat ε SigmaCov (lam i) i ω‖ ^ 2 := fun ω ↦ by
    dsimp [U]; split_ifs with hbad
    · obtain ⟨i₀, hi₀⟩ : ∃ i : Fin L,
          (1 / 2 : ℝ) < ‖rB ht_le X_cov A aHat ε SigmaCov (lam i) i ω‖ := by
        by_contra hall; push Not at hall
        exact not_le_of_gt hbad ((maxFinL_le_iff _ (by norm_num)).mpr hall)
      have h4 : (1 : ℝ) ≤ 4 * ∑ i : Fin L, ‖rB ht_le X_cov A aHat ε SigmaCov (lam i) i ω‖ ^ 2 :=
        (by nlinarith : (1 : ℝ) ≤ 4 * ‖rB ht_le X_cov A aHat ε SigmaCov (lam i₀) i₀ ω‖ ^ 2).trans
          (mul_le_mul_of_nonneg_left (Finset.single_le_sum
            (f := fun j : Fin L ↦ ‖rB ht_le X_cov A aHat ε SigmaCov (lam j) j ω‖ ^ 2)
            (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i₀)) (by norm_num))
      rw [mul_one]
      exact ((mul_one (cU ^ 2)).symm.trans_le (mul_le_mul_of_nonneg_left h4
        (sq_nonneg cU))).trans_eq (by ring)
    · rw [mul_zero, zero_pow two_ne_zero]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hUle : (∫ ω, (U ω) ^ 2 ∂μ) ≤ aU ^ 2 := ((integral_mono hUint hUdom hUpt).trans_eq (by
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hBint i])).trans
    ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hBle i) (by positivity)).trans_eq (by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; linarith))
  have hVm : Measurable V := measurable_const.mul (measurable_maxFinL fun i ↦ measurable_const.mul
    ((resolventSqrt SigmaCov (lam i)).continuous.comp_stronglyMeasurable
      ((hFilt.base.stronglyMeasurable_ipwNoiseVec_prefix ht_le i).mono (ℱ.le _))).norm.measurable)
  have hVdom :=
    (integrable_finsetSum Finset.univ fun i _ ↦ (hNint i).const_mul ((w i) ^ 2)).const_mul (cV ^ 2)
  have hVpt : ∀ ω, (V ω) ^ 2 ≤ cV ^ 2 * ∑ i : Fin L, (w i) ^ 2 *
      ‖rN ht_le X_cov A aHat ε e SigmaCov (lam i) i ω‖ ^ 2 := fun ω ↦ by
    dsimp [V]; rw [mul_pow]
    exact mul_le_mul_of_nonneg_left ((sq_maxFinL_le_sum_sq _).trans_eq
      (Finset.sum_congr rfl fun i _ ↦ mul_pow (w i) _ 2)) (sq_nonneg cV)
  have hVint := hVdom.mono' (hVm.pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ (Real.norm_of_nonneg (sq_nonneg _)).trans_le (hVpt ω))
  have hVle : (∫ ω, (V ω) ^ 2 ∂μ) ≤ aV ^ 2 := ((integral_mono hVint hVdom hVpt).trans_eq (by
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ (hNint i).const_mul _]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _)).trans
    ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hNle i) (sq_nonneg cV)).trans_eq (by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; linarith))
  exact ⟨(hUm.add hVm).aestronglyMeasurable, integral_sq_add_le hUm.aestronglyMeasurable
    hVm.aestronglyMeasurable hUint hVint haU haV hUle hVle⟩

private theorem measureReal_cumulativeRegret_gt_le_of_l2_steps
    (hFilt : IsEpsGreedyMABCFiltration μ ℱ X_cov A aHat ε e SigmaCov σSq)
    {κ : ℝ} (hκ : IsBoundedRKHS H κ) (fVec : Fin L → H) (aStar : Fin T → Ω → Fin L)
    (t₀ : ℕ) {δ p : ℝ} (hδ : 0 < δ) (hp : 1 ≤ p)
    (W : Fin T → Ω → ℝ) (a bias : Fin T → ℝ) {M E_bound : ℝ}
    (hstep : ∀ t ∈ Finset.univ.filter (fun t : Fin T ↦ t₀ ≤ (t : ℕ)),
      (∀ ω, instantaneousRegret fVec (X_cov t ω) (aStar t ω) (aHat t ω) ≤
          W t ω + bias t + |fVec (A t ω) (X_cov t ω) - fVec (aHat t ω) (X_cov t ω)|) ∧
        AEStronglyMeasurable (W t) μ ∧ Integrable (fun ω ↦ (W t ω) ^ 2) μ ∧
        0 ≤ a t ∧ (∫ ω, (W t ω) ^ 2 ∂μ) ≤ (a t) ^ 2)
    (hM_nn : 0 ≤ M)
    (hSum_sq : (∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ t₀ ≤ (t : ℕ)), a t) ^ 2 ≤ δ * M ^ 2)
    (hM_bias : M + ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ t₀ ≤ (t : ℕ)), bias t ≤ E_bound) :
    μ.real {ω | Real.sqrt κ * maxArmPairDist fVec * (t₀ : ℝ) + E_bound +
        postInitRandBound (Finset.univ.filter (fun t : Fin T ↦ t₀ ≤ (t : ℕ))) κ δ p ε fVec <
      cumulativeRegret fVec (fun t ↦ X_cov t ω) (fun t ↦ aStar t ω)
        (fun t ↦ aHat t ω)} ≤ 2 * δ := by
  set S_post : Finset (Fin T) := Finset.univ.filter (fun t : Fin T ↦ t₀ ≤ (t : ℕ))
  obtain ⟨-, hSum_int, hSum_le⟩ := integral_sq_sum_le_sq_sum S_post W a
    (fun t ht ↦ (hstep t ht).2.1) (fun t ht ↦ (hstep t ht).2.2.1)
    (fun t ht ↦ (hstep t ht).2.2.2.1) (fun t ht ↦ (hstep t ht).2.2.2.2)
  let G : Ω → ℝ := fun ω ↦ (∑ t ∈ S_post, W t ω) + ∑ t ∈ S_post, bias t
  exact measureReal_cumulativeRegret_gt_le_of_sum_tail hFilt hκ fVec aStar t₀ hδ hp G
    (fun ω ↦ (Finset.sum_le_sum fun t ht ↦ (hstep t ht).1 ω).trans_eq
      (by simp only [G, S_post, Finset.sum_add_distrib]))
    ((measureReal_mono fun ω (hω : ω ∈ {ω | E_bound < G ω}) ↦ by
        simp only [Set.mem_ofPred_eq, G] at hω ⊢; linarith).trans
      (measureReal_gt_le_of_integral_sq_le hSum_int hM_nn hδ (hSum_le.trans hSum_sq)))

omit [MeasurableSpace X] in
private theorem measureReal_regret_lift_one_le_kappa (S_post : Finset (Fin T)) (t₀ : ℕ)
    (hS : S_post = Finset.univ.filter (fun t : Fin T ↦ t₀ ≤ (t : ℕ)))
    {κ δ p : ℝ} (hκ : IsBoundedRKHS H κ) (h1 : 1 ≤ κ) (hp : 1 ≤ p)
    {ε : Fin T → ℝ} (hε : ∀ t, 0 ≤ ε t) (fVec : Fin L → H) (X_cov : Fin T → Ω → X)
    (aStar aHat : Fin T → Ω → Fin L) {E_sqrt E_kappa : ℝ} (hE_le : E_sqrt ≤ E_kappa)
    (hbound : μ.real {ω | Real.sqrt κ * maxArmPairDist fVec * (t₀ : ℝ) + E_sqrt +
        postInitRandBound S_post κ δ p ε fVec <
      cumulativeRegret fVec (fun t ↦ X_cov t ω) (fun t ↦ aStar t ω)
        (fun t ↦ aHat t ω)} ≤ 2 * δ) (hδ : 0 < δ) :
    μ.real {ω | κ * maxArmPairDist fVec * (t₀ : ℝ) + E_kappa +
        κ * (T : ℝ) ^ (1 - 1 / p) *
          ((∑ t : Fin T, ε t) + ((1 / δ) * ∑ t : Fin T, ε t) ^ (1 / (2 : ℝ))) ^ (1 / p) *
          maxArmPairDist fVec <
      cumulativeRegret fVec (fun t ↦ X_cov t ω) (fun t ↦ aStar t ω)
        (fun t ↦ aHat t ω)} ≤ 2 * δ := by
  have hsqrt := sqrt_le_self_of_one_le h1; have hκ_nn := hκ.kappa_nonneg
  have hcard : (S_post.card : ℝ) ≤ (T : ℝ) := by
    subst hS; exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by simp)
  have h1p : 0 ≤ 1 - 1 / p := sub_nonneg.mpr ((div_le_one (zero_lt_one.trans_le hp)).mpr hp)
  have hε_sum := Finset.sum_le_univ_sum_of_nonneg (s := S_post) hε
  have hε_nn : 0 ≤ ∑ t ∈ S_post, ε t := Finset.sum_nonneg fun t _ ↦ hε t
  have hinner : (∑ t ∈ S_post, ε t) + ((1 / δ) * ∑ t ∈ S_post, ε t) ^ (1 / (2 : ℝ)) ≤
      (∑ t : Fin T, ε t) + ((1 / δ) * ∑ t : Fin T, ε t) ^ (1 / (2 : ℝ)) :=
    add_le_add hε_sum (Real.rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_left hε_sum (by positivity)) (by norm_num))
  have hmon : Real.sqrt κ * maxArmPairDist fVec * (t₀ : ℝ) + E_sqrt +
        postInitRandBound S_post κ δ p ε fVec ≤
      κ * maxArmPairDist fVec * (t₀ : ℝ) + E_kappa + κ * (T : ℝ) ^ (1 - 1 / p) *
          ((∑ t : Fin T, ε t) + ((1 / δ) * ∑ t : Fin T, ε t) ^ (1 / (2 : ℝ))) ^ (1 / p) *
          maxArmPairDist fVec := by
    rw [postInitRandBound_def]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsqrt
      (maxArmPairDist_nonneg _)) (Nat.cast_nonneg _)) hE_le) (mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul hsqrt (Real.rpow_le_rpow (Nat.cast_nonneg _) hcard h1p)
        (by positivity) hκ_nn) (Real.rpow_le_rpow (by positivity) hinner (by positivity))
        (by positivity) (by positivity)) (maxArmPairDist_nonneg _))
  exact (measureReal_mono fun ω hω ↦ hmon.trans_lt hω).trans hbound

end RegretTailContext

section Theorem3Bounds
variable {Ω X H : Type*} [m₀ : MeasurableSpace Ω] [MeasurableSpace X] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {L T : ℕ} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration (Fin (T + 1)) m₀} {X_cov : Fin T → Ω → X}
  {A aHat : Fin T → Ω → Fin L} {ε : Fin T → ℝ} {e : Fin T → Ω → ℝ} {SigmaCov : H →L[ℝ] H}
  {σSq : ℝ}
variable [SeparableSpace H] (hFilt : IsEpsGreedyMABCFiltration μ ℱ X_cov A aHat ε e SigmaCov σSq)
  (hSigma : 0 ≤ SigmaCov) {κ C_bar α : ℝ} (hκ : IsBoundedRKHS H κ)
  (hDecay : HasEigenvalueDecay SigmaCov C_bar α) (fVec : Fin L → H) (aStar : Fin T → Ω → Fin L)
  {γ_arm C_arm : Fin L → ℝ}
  (hf : ∀ i : Fin L, HasSourceSmoothness SigmaCov (fVec i) (γ_arm i) (C_arm i))
  {γ_min γ_max C_max : ℝ} (hγ_min : 0 < γ_min) (hγ_lo : ∀ i : Fin L, γ_min ≤ γ_arm i)
  (hγ_hi : ∀ i : Fin L, γ_arm i ≤ γ_max) (hC_le : ∀ i : Fin L, C_arm i ≤ C_max)
  {t₀ : ℕ} (ht₀ : 1 ≤ t₀) {δ p : ℝ} (hδ : 0 < δ) (hp : 1 ≤ p)
include hFilt hSigma hκ hDecay fVec aStar hf hγ_min hγ_lo hγ_hi hC_le ht₀ hδ hp

/-- **Theorem 3 (Infinite-dimensional RKHS cumulative regret bound)** proved directly from
`IsEpsGreedyMABCFiltration` via $L^2(\mu)$-Minkowski summation and coercivity-event Markov
(with zero callbacks, exact paper regularization `regParamInfinite ... (δ / L)`, and sharp
$\sqrt{\kappa}$ dependence). -/
theorem theorem3_infinite_rkhs_regret_bound
    (hGreedy : ∀ (ω : Ω) (t : Fin T), t₀ ≤ (t : ℕ) → IsGreedyArm (fun i ↦ onlineIpwkrArmEst X_cov A
      aHat ε e fVec t.isLt.le
      (regParamInfinite (prefixFin t.isLt.le ε) (δ / (L : ℝ)) α (γ_arm i)) i ω)
      (X_cov t ω) (A t ω)) :
    let S_post : Finset (Fin T) := Finset.univ.filter (fun t : Fin T ↦ t₀ ≤ (t : ℕ))
    let Δ : Fin T → ℝ := fun t ↦ regretDeltaInfinite L δ (prefixFin t.isLt.le ε)
    μ.real {ω | Real.sqrt κ * maxArmPairDist fVec * (t₀ : ℝ) +
        Real.sqrt κ * (regretThetaInfinite σSq L (effectiveDimConst C_bar α) C_max +
            2 * maxArmPairDist fVec *
              Real.sqrt (((L : ℝ) - 1) * κ * effectiveDimConst C_bar α)) *
          (∑ t ∈ S_post, if Δ t < 1 then (Δ t) ^ (estRateExponent α γ_min)
            else (Δ t) ^ (estRateExponent α γ_max)) +
        postInitRandBound S_post κ δ p ε fVec <
      cumulativeRegret fVec (fun t ↦ X_cov t ω) (fun t ↦ aStar t ω)
        (fun t ↦ aHat t ω)} ≤ 2 * δ := by
  intro S_post Δ
  set A1 := effectiveDimConst C_bar α; set C0 := estConstZero σSq L A1
  set Λ := maxArmPairDist fVec; have hκ_nn := hκ.kappa_nonneg; have hL2 := hFilt.two_le_arms
  have hL1_le : 1 ≤ L := le_trans (by decide) hL2; have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
  have hL1_nn : (0 : ℝ) ≤ (L : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ L by exact_mod_cast hL2]
  have hA1_pos := effectiveDimConst_pos hDecay.c_bar_pos hDecay.one_lt_alpha
  have hΛ_nn := maxArmPairDist_nonneg fVec; have hC0_nn := estConstZero_nonneg σSq L A1
  have hCmax_nn : 0 ≤ C_max := (hf ⟨0, by omega⟩).c_i_nonneg.trans (hC_le ⟨0, by omega⟩)
  let lam : Fin T → Fin L → ℝ := fun t i ↦
    regParamInfinite (prefixFin t.isLt.le ε) (δ / (L : ℝ)) α (γ_arm i)
  let Φ : Fin T → ℝ := fun t ↦
    if Δ t < 1 then (Δ t) ^ (estRateExponent α γ_min) else (Δ t) ^ (estRateExponent α γ_max)
  let U : Fin T → Ω → ℝ := fun t ω ↦ Real.sqrt κ * Λ *
    if (1 / 2 : ℝ) < maxFinL (fun i ↦ ‖rB t.isLt.le X_cov A aHat ε SigmaCov (lam t i) i ω‖)
    then 1 else 0
  let V : Fin T → Ω → ℝ := fun t ω ↦ 2 * Real.sqrt κ * maxFinL (fun i ↦
    (Real.sqrt 2 / Real.sqrt (lam t i)) * ‖rN t.isLt.le X_cov A aHat ε e SigmaCov (lam t i) i ω‖)
  let bias : Fin T → ℝ := fun t ↦ 2 * Real.sqrt 2 * Real.sqrt κ * C_max * Φ t
  let cU : ℝ := 2 * Λ * Real.sqrt (((L : ℝ) - 1) * κ * A1); let cV : ℝ := 2 * Real.sqrt 2 * C0
  let aU : Fin T → ℝ := fun t ↦ Real.sqrt δ * Real.sqrt κ * cU * Φ t
  let aV : Fin T → ℝ := fun t ↦ Real.sqrt δ * Real.sqrt κ * cV * Φ t
  have hΦ_nn : ∀ t : Fin T, 0 ≤ Φ t := fun t ↦ by
    have hΔ_nn : 0 ≤ Δ t := regretDeltaInfinite_nonneg L hδ.le fun s ↦ by
      rw [prefixFin_apply]; exact (hFilt.eps_pos _).le
    dsimp [Φ]; split_ifs <;> exact Real.rpow_nonneg hΔ_nn _
  have hstep : ∀ t ∈ S_post,
      (∀ ω, instantaneousRegret fVec (X_cov t ω) (aStar t ω) (aHat t ω) ≤
          (U t ω + V t ω) + bias t + |fVec (A t ω) (X_cov t ω) - fVec (aHat t ω) (X_cov t ω)|) ∧
        AEStronglyMeasurable (fun ω ↦ U t ω + V t ω) μ ∧
        Integrable (fun ω ↦ (U t ω + V t ω) ^ 2) μ ∧ 0 ≤ aU t + aV t ∧
        (∫ ω, (U t ω + V t ω) ^ 2 ∂μ) ≤ (aU t + aV t) ^ 2 := by
    intro t ht
    have ht_ge := (Finset.mem_filter.mp ht).2; have ht_pos := lt_of_lt_of_le ht₀ ht_ge
    have ht_ne : ((t : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht_pos.ne'
    have hσ := hFilt.base.sigmaSq_nonneg (ht_pos.trans_le t.isLt.le)
    have hε_sub : ∀ s : Fin (t : ℕ), 0 < prefixFin t.isLt.le ε s := fun s ↦ by
      rw [prefixFin_apply]; exact hFilt.eps_pos _
    have hlam_pos : ∀ i : Fin L, 0 < lam t i := fun i ↦
      regParamInfinite_pos ht_pos hε_sub (div_pos hδ hL_pos) α (γ_arm i)
    have hΔ_pos : 0 < Δ t := mul_pos (div_pos hL_pos (mul_pos hδ (sq_pos_of_pos
      (Nat.cast_pos.mpr ht_pos)))) (Finset.sum_pos (fun s _ ↦ one_div_pos.mpr (hε_sub s))
        ⟨⟨0, ht_pos⟩, Finset.mem_univ _⟩)
    have hlam_eq : ∀ i : Fin L, lam t i = (Δ t) ^ (α / (2 * γ_arm i * α + α + 1)) := fun i ↦ by
      dsimp [lam, Δ]; rw [regParamInfinite_def, regretDeltaInfinite_def]; congr 1
      field_simp [hL_pos.ne', hδ.ne', ht_ne]
    have hΦ_ge := fun i ↦
      rpow_estRateExponent_le_piecewise hDecay.alpha_pos hγ_min (hγ_lo i) (hγ_hi i) hΔ_pos
    have hΔ_mul_lam : ∀ i : Fin L, Δ t * (lam t i) ^ (-(1 + 1 / α)) ≤ (Φ t) ^ 2 := fun i ↦ by
      have hden_ne : 2 * γ_arm i * α + α + 1 ≠ 0 := by
        nlinarith [(hf i).gamma_pos, hDecay.alpha_pos]
      have hexp : 1 + (α / (2 * γ_arm i * α + α + 1)) * -(1 + 1 / α) =
          (γ_arm i * α / (2 * γ_arm i * α + α + 1)) * 2 := by
        apply mul_right_cancel₀ hden_ne
        rw [add_mul, one_mul, mul_right_comm (α / _), div_mul_cancel₀ _ hden_ne,
          mul_right_comm (γ_arm i * α / _), div_mul_cancel₀ _ hden_ne]
        field_simp [hDecay.alpha_pos.ne']; ring
      rw [show Δ t * (lam t i) ^ (-(1 + 1 / α)) = ((Δ t) ^ (estRateExponent α (γ_arm i))) ^ 2 by
        rw [hlam_eq i, ← Real.rpow_mul hΔ_pos.le, ← Real.rpow_natCast, ← Real.rpow_mul hΔ_pos.le]
        nth_rw 1 [← Real.rpow_one (Δ t)]
        rw [← Real.rpow_add hΔ_pos, estRateExponent_def, Nat.cast_two]
        exact congrArg (Δ t ^ ·) hexp]
      exact pow_le_pow_left₀ (Real.rpow_nonneg hΔ_pos.le _) (hΦ_ge i) 2
    have hsum_eps : (∑ s : Fin (t : ℕ), ((L : ℝ) - 1) / ε (Fin.castLE t.isLt.le s)) =
        ((L : ℝ) - 1) * ∑ s : Fin (t : ℕ), 1 / prefixFin t.isLt.le ε s := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ by
        rw [prefixFin_apply, div_eq_mul_one_div]
    have hsum_Δ : (1 / ((t : ℕ) : ℝ) ^ 2) * ∑ s : Fin (t : ℕ), 1 / prefixFin t.isLt.le ε s =
        (δ / (L : ℝ)) * Δ t := by
      dsimp [Δ]; rw [regretDeltaInfinite_def]; field_simp [hL_pos.ne', hδ.ne', ht_ne]
    have hsumL_nn : 0 ≤ ∑ s : Fin (t : ℕ), ((L : ℝ) - 1) / ε (Fin.castLE t.isLt.le s) :=
      Finset.sum_nonneg fun _ _ ↦ div_nonneg hL1_nn (hFilt.eps_pos _).le
    have haU_nn : 0 ≤ aU t := mul_nonneg (by dsimp [cU]; positivity) (hΦ_nn t)
    have haV_nn : 0 ≤ aV t := mul_nonneg (by dsimp [cV]; positivity) (hΦ_nn t)
    obtain ⟨hUVm, hUVint, hUVle⟩ := coercivity_noise_step_l2 hFilt hκ t.isLt.le (lam t)
      (cU := Real.sqrt κ * Λ) (cV := 2 * Real.sqrt κ)
      (w := fun i ↦ Real.sqrt 2 / Real.sqrt (lam t i))
      (bB := ((L : ℝ) - 1) * κ * A1 * (δ / (L : ℝ)) * (Φ t) ^ 2)
      (bN := 2 * C0 ^ 2 * (δ / (L : ℝ)) * (Φ t) ^ 2) haU_nn haV_nn
      (fun i ↦ by
        have hli := hlam_pos i
        exact ((hFilt.integral_sq_norm_covDeviationOp_le hSigma hDecay.summable_singularValue hκ
          ht_pos t.isLt.le i hli).trans (mul_le_mul (mul_le_mul_of_nonneg_left
            (effectiveDimOne_le_effectiveDimConst_mul_rpow hDecay hli)
            (mul_nonneg (by positivity) hsumL_nn)) (mul_le_mul_of_nonneg_right
            (norm_resolventOp_le hSigma hli) hκ_nn)
            (mul_nonneg (norm_nonneg _) hκ_nn) (by positivity))).trans
          ((le_of_eq (by
            rw [hsum_eps, show (1 / ((t : ℕ) : ℝ) ^ 2) * (((L : ℝ) - 1) *
                ∑ s : Fin (t : ℕ), 1 / prefixFin t.isLt.le ε s) = ((L : ℝ) - 1) *
                ((1 / ((t : ℕ) : ℝ) ^ 2) * ∑ s : Fin (t : ℕ), 1 / prefixFin t.isLt.le ε s) by ring,
              hsum_Δ, one_div (lam t i), ← Real.rpow_neg_one (lam t i),
              show -(1 + 1 / α) = -(1 / α) + -1 by ring, Real.rpow_add hli]; ring)).trans
            (mul_le_mul_of_nonneg_left (hΔ_mul_lam i) (by positivity))))
      (fun i ↦ by
        have hli := hlam_pos i
        rw [div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hli.le]
        exact ((mul_le_mul_of_nonneg_left ((hFilt.integral_sq_norm_resolventSqrt_ipwNoiseVec_le
          hSigma hDecay.summable_singularValue hκ ht_pos t.isLt.le i hli).trans
          (mul_le_mul_of_nonneg_left (effectiveDimOne_le_effectiveDimConst_mul_rpow hDecay hli)
            (mul_nonneg (div_nonneg hσ (sq_nonneg _)) hsumL_nn)))
          (by positivity)).trans_eq (by
            rw [hsum_eps, show (σSq / ((t : ℕ) : ℝ) ^ 2) * (((L : ℝ) - 1) *
                ∑ s : Fin (t : ℕ), 1 / prefixFin t.isLt.le ε s) = σSq * ((L : ℝ) - 1) *
                ((1 / ((t : ℕ) : ℝ) ^ 2) * ∑ s : Fin (t : ℕ), 1 / prefixFin t.isLt.le ε s) by ring,
              hsum_Δ, estConstZero_sq hσ hL1_le hA1_pos.le, div_eq_mul_inv 2 (lam t i),
              ← Real.rpow_neg_one (lam t i), show -(1 + 1 / α) = -(1 / α) + -1 by ring,
              Real.rpow_add hli]; ring)).trans
          (mul_le_mul_of_nonneg_left (hΔ_mul_lam i) (by positivity)))
      (by dsimp [aU, cU]; simp only [mul_pow, Real.sq_sqrt hδ.le, Real.sq_sqrt hκ_nn,
            Real.sq_sqrt (by positivity : 0 ≤ ((L : ℝ) - 1) * κ * A1)]
          field_simp [hL_pos.ne']; ring)
      (by dsimp [aV, cV]; simp only [mul_pow, Real.sq_sqrt hδ.le, Real.sq_sqrt hκ_nn,
            Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
          field_simp [hL_pos.ne'])
    refine ⟨fun ω ↦ instantaneousRegret_le_coercivity_split hκ fVec (fun i ↦ onlineIpwkrArmEst X_cov
      A aHat ε e fVec t.isLt.le (lam t i) i ω) (X_cov t ω) (hGreedy ω t ht_ge)
      (fun i ↦ ‖rB t.isLt.le X_cov A aHat ε SigmaCov (lam t i) i ω‖)
      (mul_nonneg (by positivity) (maxFinL_nonneg _)) (mul_nonneg (by positivity) (hΦ_nn t))
      fun hB_le ↦ ?_, hUVm, hUVint, add_nonneg haU_nn haV_nn, hUVle⟩
    have herr : maxArmEstimationError (fun i ↦ onlineIpwkrArmEst X_cov A aHat ε e fVec t.isLt.le
        (lam t i) i ω) fVec ≤
        maxFinL (fun i ↦ (Real.sqrt 2 / Real.sqrt (lam t i)) *
          ‖rN t.isLt.le X_cov A aHat ε e SigmaCov (lam t i) i ω‖) +
        Real.sqrt 2 * C_max * Φ t :=
      (maxArmEstimationError_le_iff _ fVec (add_nonneg (maxFinL_nonneg _)
        (mul_nonneg (by positivity) (hΦ_nn t)))).mpr fun i ↦ by
        have hw_nn : ∀ s : Fin (t : ℕ), 0 ≤ ipwWeight (epsGreedyPropensity L
            (ε (Fin.castLE t.isLt.le s)) (A (Fin.castLE t.isLt.le s) ω))
            (aHat (Fin.castLE t.isLt.le s) ω) i := fun s ↦ hFilt.base.ipwWeight_nonneg _ i ω
        have h0 := norm_ipwkrEstimator_sub_le_div_sqrt_lam H
          (fun s : Fin (t : ℕ) ↦ X_cov (Fin.castLE t.isLt.le s) ω) hw_nn
          (fun s ↦ banditReward fVec (X_cov (Fin.castLE t.isLt.le s) ω)
            (aHat (Fin.castLE t.isLt.le s) ω) (e (Fin.castLE t.isLt.le s) ω))
          (fun s ↦ e (Fin.castLE t.isLt.le s) ω) hSigma (hlam_pos i) (fVec i)
          (fun s ↦ ipwWeight_mul_banditReward_eq (H := H) _ fVec _ _ i _)
        rw [← onlineIpwkrArmEst_def] at h0
        have h1 : ‖onlineIpwkrArmEst X_cov A aHat ε e fVec t.isLt.le (lam t i) i ω - fVec i‖ ≤
            (Real.sqrt 2 / Real.sqrt (lam t i)) *
              ‖rN t.isLt.le X_cov A aHat ε e SigmaCov (lam t i) i ω‖ +
              Real.sqrt 2 * C_arm i * (lam t i) ^ (γ_arm i) :=
          (h0.trans (div_le_div_of_nonneg_right (mul_le_mul
            (estScaleFactor_le_sqrt_two_of_norm_le_half (empiricalCovOp_nonneg H _ hw_nn) hSigma
              (hlam_pos i) (by simpa only [rB, prefixFin_apply] using hB_le i))
            (estResidualNorm_le_of_hasSourceSmoothness (hf i) hSigma (hlam_pos i) _)
            (estResidualNorm_nonneg _ _ _ _) (Real.sqrt_nonneg 2)) (Real.sqrt_nonneg _))).trans_eq
            (by dsimp only [rN]; simp only [prefixFin_apply]
                rw [show (lam t i) ^ (γ_arm i + 1 / 2) = (lam t i) ^ (γ_arm i) *
                    Real.sqrt (lam t i) by
                  rw [Real.sqrt_eq_rpow, ← Real.rpow_add (hlam_pos i)]]
                field_simp [(Real.sqrt_pos.mpr (hlam_pos i)).ne'])
        have hpow_le : (lam t i) ^ (γ_arm i) ≤ Φ t :=
          (le_of_eq (by rw [hlam_eq i, ← Real.rpow_mul hΔ_pos.le, estRateExponent_def]
                        congr 1; ring)).trans (hΦ_ge i)
        exact h1.trans (add_le_add (le_maxFinL (fun j ↦ (Real.sqrt 2 / Real.sqrt (lam t j)) *
          ‖rN t.isLt.le X_cov A aHat ε e SigmaCov (lam t j) j ω‖) i)
          (mul_le_mul (mul_le_mul_of_nonneg_left (hC_le i) (Real.sqrt_nonneg 2)) hpow_le
            (Real.rpow_nonneg (hlam_pos i).le _) (by positivity)))
    exact (mul_le_mul_of_nonneg_left herr (by positivity)).trans_eq (by dsimp [V, bias]; ring)
  set M : ℝ := Real.sqrt κ * (cV + cU) * ∑ t ∈ S_post, Φ t
  have hM_nn : 0 ≤ M := mul_nonneg (mul_nonneg (Real.sqrt_nonneg κ)
    (add_nonneg (by dsimp [cV]; positivity) (by dsimp [cU]; positivity)))
      (Finset.sum_nonneg fun t _ ↦ hΦ_nn t)
  have hSum_sq : (∑ t ∈ S_post, (aU t + aV t)) ^ 2 ≤ δ * M ^ 2 := by
    rw [show (∑ t ∈ S_post, (aU t + aV t)) = Real.sqrt δ * M by
      rw [Finset.sum_congr rfl fun t _ ↦ show aU t + aV t =
        (Real.sqrt δ * Real.sqrt κ * (cV + cU)) * Φ t by dsimp [aU, aV]; ring, ← Finset.mul_sum]
      dsimp [M]; ring, mul_pow, Real.sq_sqrt hδ.le]
  have hM_bias : M + ∑ t ∈ S_post, bias t ≤
      Real.sqrt κ * (regretThetaInfinite σSq L A1 C_max + cU) * ∑ t ∈ S_post, Φ t := by
    rw [show (∑ t ∈ S_post, bias t) = Real.sqrt κ * (2 * Real.sqrt 2 * C_max) * ∑ t ∈ S_post, Φ t
      by dsimp [bias]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    have hconst : cV + 2 * Real.sqrt 2 * C_max ≤ regretThetaInfinite σSq L A1 C_max := by
      dsimp [cV]; rw [regretThetaInfinite_def]
      linarith [mul_le_mul_of_nonneg_left (le_max_left C0 C_max) (by positivity : 0 ≤
        2 * Real.sqrt 2),
        mul_le_mul_of_nonneg_left (le_max_right C0 C_max) (by positivity : 0 ≤ 2 * Real.sqrt 2)]
    exact (le_of_eq (by dsimp [M]; ring)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add hconst le_rfl) (Real.sqrt_nonneg κ))
      (Finset.sum_nonneg fun t _ ↦ hΦ_nn t))
  exact measureReal_cumulativeRegret_gt_le_of_l2_steps hFilt hκ fVec aStar t₀ hδ hp
    (fun t ω ↦ U t ω + V t ω) (fun t ↦ aU t + aV t) bias hstep hM_nn hSum_sq hM_bias

/-- **Theorem 3 ($\kappa \ge 1$ paper-multiplier corollary).** -/
theorem theorem3_infinite_rkhs_regret_bound_of_one_le_kappa (h1 : 1 ≤ κ)
    (hGreedy : ∀ (ω : Ω) (t : Fin T), t₀ ≤ (t : ℕ) → IsGreedyArm (fun i ↦ onlineIpwkrArmEst X_cov A
      aHat ε e fVec t.isLt.le
      (regParamInfinite (prefixFin t.isLt.le ε) (δ / (L : ℝ)) α (γ_arm i)) i ω)
      (X_cov t ω) (A t ω)) :
    let S_post : Finset (Fin T) := Finset.univ.filter (fun t : Fin T ↦ t₀ ≤ (t : ℕ))
    let Δ : Fin T → ℝ := fun t ↦ regretDeltaInfinite L δ (prefixFin t.isLt.le ε)
    μ.real {ω | κ * maxArmPairDist fVec * (t₀ : ℝ) +
        κ * (regretThetaInfinite σSq L (effectiveDimConst C_bar α) C_max +
            2 * maxArmPairDist fVec *
              Real.sqrt (((L : ℝ) - 1) * κ * effectiveDimConst C_bar α)) *
          (∑ t ∈ S_post, if Δ t < 1 then (Δ t) ^ (estRateExponent α γ_min)
            else (Δ t) ^ (estRateExponent α γ_max)) +
        κ * (T : ℝ) ^ (1 - 1 / p) *
          ((∑ t : Fin T, ε t) + ((1 / δ) * ∑ t : Fin T, ε t) ^ (1 / (2 : ℝ))) ^ (1 / p) *
          maxArmPairDist fVec <
      cumulativeRegret fVec (fun t ↦ X_cov t ω) (fun t ↦ aStar t ω)
        (fun t ↦ aHat t ω)} ≤ 2 * δ := by
  intro S_post Δ
  have hConst_nn : 0 ≤ regretThetaInfinite σSq L (effectiveDimConst C_bar α) C_max +
      2 * maxArmPairDist fVec * Real.sqrt (((L : ℝ) - 1) * κ * effectiveDimConst C_bar α) := by
    rw [regretThetaInfinite_def]
    exact add_nonneg (mul_nonneg (by positivity) ((estConstZero_nonneg _ _ _).trans
      (le_max_left _ _))) (mul_nonneg (mul_nonneg zero_le_two (maxArmPairDist_nonneg _))
      (Real.sqrt_nonneg _))
  have hSum_nn : 0 ≤ ∑ t ∈ S_post, if Δ t < 1 then (Δ t) ^ (estRateExponent α γ_min)
      else (Δ t) ^ (estRateExponent α γ_max) :=
    Finset.sum_nonneg fun t _ ↦ by
      have hΔ : 0 ≤ Δ t := regretDeltaInfinite_nonneg L hδ.le fun s ↦ by
        rw [prefixFin_apply]; exact (hFilt.eps_pos _).le
      split_ifs <;> exact Real.rpow_nonneg hΔ _
  exact measureReal_regret_lift_one_le_kappa S_post t₀ rfl hκ h1 hp (fun t ↦ (hFilt.eps_pos t).le)
    fVec X_cov aStar aHat (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (sqrt_le_self_of_one_le h1) hConst_nn) hSum_nn)
    (theorem3_infinite_rkhs_regret_bound hFilt hSigma hκ hDecay fVec aStar hf hγ_min
      hγ_lo hγ_hi hC_le ht₀ hδ hp hGreedy) hδ

end Theorem3Bounds

/-- Balanced infinite-dimensional exploration exponent $\beta^* = \frac{\gamma_{\min} \alpha}{3
\gamma_{\min} \alpha + \alpha + 1}$. -/
noncomputable def optimalExplorationBetaInfinite (γ_min α : ℝ) : ℝ :=
  (γ_min * α) / (3 * γ_min * α + α + 1)
theorem optimalExplorationBetaInfinite_def (γ_min α : ℝ) :
    optimalExplorationBetaInfinite γ_min α = (γ_min * α) / (3 * γ_min * α + α + 1) := by rfl
theorem optimalExplorationBetaInfinite_eq_div {γ_min α : ℝ} (hγ : 0 < γ_min) (hα : 0 < α) :
    optimalExplorationBetaInfinite γ_min α =
      estRateExponent α γ_min / (estRateExponent α γ_min + 1) := by
  rw [optimalExplorationBetaInfinite_def, estRateExponent_def]
  have h1 : 2 * γ_min * α + α + 1 ≠ 0 := by nlinarith
  have h2 : 3 * γ_min * α + α + 1 ≠ 0 := by nlinarith
  field_simp [h1, h2]; ring
theorem one_sub_beta_le_one_sub_beta_div_p {β p : ℝ} (hβ : 0 ≤ β) (hp : 1 ≤ p) :
    1 - β ≤ 1 - β / p := sub_le_sub_left (div_le_self hβ hp) 1
theorem remark2_rate_balance_iff {γ_min α β : ℝ} (hγ : 0 < γ_min) (hα : 0 < α) :
    (β - 1) * estRateExponent α γ_min + 1 = 1 - β ↔
      β = optimalExplorationBetaInfinite γ_min α := by
  rw [optimalExplorationBetaInfinite_eq_div hγ hα,
    eq_div_iff (by linarith [estRateExponent_pos hα hγ])]
  constructor <;> intro _ <;> linarith
theorem remark2_estimation_dominates_iff {γ_min α β : ℝ} (hγ : 0 < γ_min) (hα : 0 < α) :
    1 - β < (β - 1) * estRateExponent α γ_min + 1 ↔
      optimalExplorationBetaInfinite γ_min α < β := by
  rw [optimalExplorationBetaInfinite_eq_div hγ hα,
    div_lt_iff₀ (by linarith [estRateExponent_pos hα hγ])]
  constructor <;> intro _ <;> linarith
theorem remark2_randomization_dominates_iff {γ_min α β : ℝ} (hγ : 0 < γ_min) (hα : 0 < α) :
    (β - 1) * estRateExponent α γ_min + 1 < 1 - β ↔
      β < optimalExplorationBetaInfinite γ_min α := by
  rw [optimalExplorationBetaInfinite_eq_div hγ hα,
    lt_div_iff₀ (by linarith [estRateExponent_pos hα hγ])]
  constructor <;> intro _ <;> linarith
theorem optimalExplorationBetaInfinite_lt_one_fifth {γ_min α : ℝ} (hγ0 : 0 < γ_min)
    (hγ1 : γ_min ≤ 1 / 2) (hα : 1 < α) : optimalExplorationBetaInfinite γ_min α < 1 / 5 := by
  rw [optimalExplorationBetaInfinite_def, div_lt_iff₀ (by nlinarith)]; nlinarith
theorem four_fifths_lt_one_sub_optimalExplorationBetaInfinite {γ_min α : ℝ} (hγ0 : 0 < γ_min)
    (hγ1 : γ_min ≤ 1 / 2) (hα : 1 < α) :
    4 / 5 < 1 - optimalExplorationBetaInfinite γ_min α := by
  linarith [optimalExplorationBetaInfinite_lt_one_fifth hγ0 hγ1 hα]

/-- **Remark 2 sublinear polynomial-exploration estimation sum bound:** for
$\epsilon_s = (s + 1)^{-\beta}$ with $0 < \beta < 1$ and $0 < w < 1$,
$\sum_{t \in S_{\mathrm{post}}} \Delta_t^w \le \frac{(L / \delta)^w}{1 + (\beta - 1) w}
T^{(\beta - 1) w + 1}$ with $(\beta - 1) w + 1 < 1$. -/
theorem theorem3_polynomial_eps_est_sum_le {L T t₀ : ℕ} (hL : 0 < L) (ht₀ : 1 ≤ t₀)
    {δ β w : ℝ} (hδ : 0 < δ) (hβ0 : 0 < β) (hβ1 : β < 1) (hw0 : 0 < w) (hw1 : w < 1) :
    let ε : Fin T → ℝ := fun s ↦ ((s : ℕ) + 1 : ℝ) ^ (-β)
    let S_post : Finset (Fin T) := Finset.univ.filter (fun t : Fin T ↦ t₀ ≤ (t : ℕ))
    (∑ t ∈ S_post, (regretDeltaInfinite L δ (prefixFin t.isLt.le ε)) ^ w) ≤
        (((L : ℝ) / δ) ^ w / (1 + (β - 1) * w)) * (T : ℝ) ^ ((β - 1) * w + 1) ∧
      (β - 1) * w + 1 < 1 := by
  intro ε S_post
  have hL_nn : (0 : ℝ) ≤ (L : ℝ) / δ := div_nonneg (Nat.cast_pos.mpr hL).le hδ.le
  have hr0 : 0 < (β - 1) * w + 1 := by nlinarith
  have hr1 : (β - 1) * w + 1 < 1 := by nlinarith
  refine ⟨?_, hr1⟩
  have hterm : ∀ t ∈ S_post, (regretDeltaInfinite L δ (prefixFin t.isLt.le ε)) ^ w ≤
      ((L : ℝ) / δ) ^ w * ((t : ℕ) : ℝ) ^ (((β - 1) * w + 1) - 1) := fun t ht ↦ by
    have hΔ_nn : 0 ≤ regretDeltaInfinite L δ (prefixFin t.isLt.le ε) :=
      regretDeltaInfinite_nonneg L hδ.le fun _ ↦ by
        rw [prefixFin_apply]; exact Real.rpow_nonneg (by positivity) _
    have hΔ_le : regretDeltaInfinite L δ (prefixFin t.isLt.le ε) ≤
        ((L : ℝ) / δ) * ((t : ℕ) : ℝ) ^ (β - 1) := by
      rw [regretDeltaInfinite_def, show ((L : ℝ) / (δ * ((t : ℕ) : ℝ) ^ 2)) *
          ∑ s : Fin (t : ℕ), 1 / prefixFin t.isLt.le ε s = ((L : ℝ) / δ) *
          ((1 / ((t : ℕ) : ℝ) ^ 2) * ∑ s : Fin (t : ℕ),
            1 / (((Fin.castLE t.isLt.le s : ℕ) + 1 : ℝ) ^ (-β))) by
        simp only [prefixFin_apply, ε]; ring]
      exact mul_le_mul_of_nonneg_left (inv_eps_sum_le_rpow hβ0 t
        (ht₀.trans (Finset.mem_filter.mp ht).2)) hL_nn
    exact ((Real.rpow_le_rpow hΔ_nn hΔ_le hw0.le).trans_eq (Real.mul_rpow hL_nn
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))).trans_eq (by
        rw [← Real.rpow_mul (Nat.cast_nonneg _)]; congr 2; ring)
  exact ((Finset.sum_le_sum hterm).trans_eq (Finset.mul_sum _ _ _).symm).trans
    ((mul_le_mul_of_nonneg_left (sum_rpow_sub_one_le_div (T := T) ht₀ hr0 hr1)
      (Real.rpow_nonneg hL_nn _)).trans_eq (by ring))

end Theorem3AndRemark2

/-! ### 3. Finite-dimensional RKHS regret bound (Theorem 4) and rate analysis (Remark 3) -/

section Theorem4AndRemark3

section FiniteDefs
variable {H : Type*} [NormedAddCommGroup H]
/-- Maximum arm-specific bias constant $\tilde{C}_* = \max_{1 \le i \le L} \|f_i\|_{\mathcal{H}}
/ \eta$ in Theorem 4. -/
noncomputable def finiteEstConstMax {L : ℕ} (f : Fin L → H) (η : ℝ) : ℝ :=
  ((((Finset.univ : Finset (Fin L)).sup fun i ↦ Real.toNNReal (finiteEstConstArm (f i) η)) :
    NNReal) : ℝ)
theorem finiteEstConstMax_def {L : ℕ} (f : Fin L → H) (η : ℝ) :
    finiteEstConstMax f η = ((((Finset.univ : Finset (Fin L)).sup fun i ↦
      Real.toNNReal (finiteEstConstArm (f i) η)) : NNReal) : ℝ) := by rfl
theorem finiteEstConstMax_nonneg {L : ℕ} (f : Fin L → H) (η : ℝ) : 0 ≤ finiteEstConstMax f η :=
  NNReal.coe_nonneg _
theorem finiteEstConstArm_le_finiteEstConstMax {L : ℕ} (f : Fin L → H) {η : ℝ} (hη : 0 ≤ η)
    (i : Fin L) : finiteEstConstArm (f i) η ≤ finiteEstConstMax f η := by
  rw [finiteEstConstMax_def]
  simpa only [Real.coe_toNNReal _ (finiteEstConstArm_nonneg (f i) hη)] using NNReal.coe_le_coe.mpr
    (Finset.le_sup (f := fun j : Fin L ↦ Real.toNNReal (finiteEstConstArm (f j) η))
      (Finset.mem_univ i))
end FiniteDefs

/-- Multi-arm finite-dimensional regularization schedule $\left[\frac{L}{t^2} \sum_{s=1}^t
\frac{1}{\epsilon_s}\right]^{1/2}$. -/
noncomputable def regParamFiniteRegret (L : ℕ) {t : ℕ} (ε : Fin t → ℝ) : ℝ :=
  (((L : ℝ) / (t : ℝ) ^ 2) * ∑ s : Fin t, 1 / ε s) ^ (1 / (2 : ℝ))
theorem regParamFiniteRegret_def (L : ℕ) {t : ℕ} (ε : Fin t → ℝ) : regParamFiniteRegret L ε =
    (((L : ℝ) / (t : ℝ) ^ 2) * ∑ s : Fin t, 1 / ε s) ^ (1 / (2 : ℝ)) := by rfl
theorem regParamFiniteRegret_nonneg (L : ℕ) {t : ℕ} (ε : Fin t → ℝ) :
    0 ≤ regParamFiniteRegret L ε := by
  rw [regParamFiniteRegret_def, ← Real.sqrt_eq_rpow]; exact Real.sqrt_nonneg _
theorem regParamFiniteRegret_eq_sqrt_mul (L : ℕ) {t : ℕ} {ε : Fin t → ℝ}
    (hε : ∀ s : Fin t, 0 ≤ ε s) :
    regParamFiniteRegret L ε = Real.sqrt (L : ℝ) * regParamFinite ε := by
  have hsum : 0 ≤ (1 / (t : ℝ) ^ 2) * ∑ s : Fin t, 1 / ε s :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ ↦ one_div_nonneg.mpr (hε s))
  rw [regParamFiniteRegret_def, regParamFinite_def, show ((L : ℝ) / (t : ℝ) ^ 2) *
      ∑ s : Fin t, 1 / ε s = (L : ℝ) * ((1 / (t : ℝ) ^ 2) * ∑ s : Fin t, 1 / ε s) by ring,
    Real.sqrt_eq_rpow, Real.mul_rpow (Nat.cast_nonneg L) hsum]

section Theorem4Bounds
variable {Ω X H : Type*} [m₀ : MeasurableSpace Ω] [MeasurableSpace X] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {L T : ℕ} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration (Fin (T + 1)) m₀} {X_cov : Fin T → Ω → X}
  {A aHat : Fin T → Ω → Fin L} {ε : Fin T → ℝ} {e : Fin T → Ω → ℝ} {SigmaCov : H →L[ℝ] H}
  {σSq : ℝ}
variable [FiniteDimensional ℝ H]
  (hFilt : IsEpsGreedyMABCFiltration μ ℱ X_cov A aHat ε e SigmaCov σSq)
  {κ η : ℝ} (hκ : IsBoundedRKHS H κ) (hSigma : HasMinEigenvalue SigmaCov η)
  (fVec : Fin L → H) (aStar : Fin T → Ω → Fin L) {t₀ : ℕ} (ht₀ : 1 ≤ t₀)
  {δ p : ℝ} (hδ : 0 < δ) (hp : 1 ≤ p)
include hFilt hκ hSigma fVec aStar ht₀ hδ hp

/-- **Theorem 4 (Finite-dimensional RKHS cumulative regret bound)** proved directly from
`IsEpsGreedyMABCFiltration` via $L^2(\mu)$-Minkowski summation and coercivity-event Markov
(with zero callbacks, exact paper regularization `regParamFiniteRegret L`, and sharp
$\sqrt{\kappa}$ dependence). -/
theorem theorem4_finite_rkhs_regret_bound
    (hGreedy : ∀ (ω : Ω) (t : Fin T), t₀ ≤ (t : ℕ) → IsGreedyArm (fun i ↦ onlineIpwkrArmEst X_cov A
      aHat ε e fVec t.isLt.le (regParamFiniteRegret L (prefixFin t.isLt.le ε)) i ω)
      (X_cov t ω) (A t ω)) :
    let S_post : Finset (Fin T) := Finset.univ.filter (fun t : Fin T ↦ t₀ ≤ (t : ℕ))
    μ.real {ω | Real.sqrt κ * maxArmPairDist fVec * (t₀ : ℝ) +
        (1 / Real.sqrt δ) *
          (8 * Real.sqrt κ *
              max (finiteEstConstZero L (Module.finrank ℝ H) σSq η) (finiteEstConstMax fVec η) +
            2 * κ * maxArmPairDist fVec *
              Real.sqrt (((L : ℝ) - 1) * (Module.finrank ℝ H : ℝ) / η)) *
          (∑ t ∈ S_post, regParamFiniteRegret L (prefixFin t.isLt.le ε)) +
        postInitRandBound S_post κ δ p ε fVec <
      cumulativeRegret fVec (fun t ↦ X_cov t ω) (fun t ↦ aStar t ω)
        (fun t ↦ aHat t ω)} ≤ 2 * δ := by
  intro S_post
  by_cases hδ1 : 1 < δ
  · exact (measureReal_mono (Set.subset_univ _)).trans (by rw [probReal_univ]; linarith)
  push Not at hδ1
  set d := Module.finrank ℝ H; set C0 := finiteEstConstZero L d σSq η
  set Cstar := finiteEstConstMax fVec η; set Λ := maxArmPairDist fVec
  have hκ_nn := hκ.kappa_nonneg; have hL2 := hFilt.two_le_arms
  have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
  have hL1_nn : (0 : ℝ) ≤ (L : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ L by exact_mod_cast hL2]
  have hη_pos := hSigma.eta_pos; have hΛ_nn := maxArmPairDist_nonneg fVec
  have hC0_nn := finiteEstConstZero_nonneg L d σSq η
  have hCstar_nn := finiteEstConstMax_nonneg fVec η
  have h1δ : 1 ≤ 1 / Real.sqrt δ :=
    (le_div_iff₀ (Real.sqrt_pos.mpr hδ)).mpr (by simpa using Real.sqrt_le_sqrt hδ1)
  let lam : Fin T → ℝ := fun t ↦ regParamFiniteRegret L (prefixFin t.isLt.le ε)
  let U : Fin T → Ω → ℝ := fun t ω ↦ Real.sqrt κ * Λ *
    if (1 / 2 : ℝ) < maxFinL (fun i ↦ ‖rB t.isLt.le X_cov A aHat ε SigmaCov (lam t) i ω‖)
    then 1 else 0
  let V : Fin T → Ω → ℝ := fun t ω ↦ 4 * Real.sqrt (κ / η) *
    maxFinL (fun i ↦ (1 : ℝ) * ‖rN t.isLt.le X_cov A aHat ε e SigmaCov (lam t) i ω‖)
  let bias : Fin T → ℝ := fun t ↦ 4 * Real.sqrt κ * Cstar * lam t
  let cU : ℝ := 2 * κ * Λ * Real.sqrt (((L : ℝ) - 1) * (d : ℝ) / η)
  let cV : ℝ := 4 * Real.sqrt κ * C0
  let aU : Fin T → ℝ := fun t ↦ cU * lam t; let aV : Fin T → ℝ := fun t ↦ cV * lam t
  have hlam_nn := fun t : Fin T ↦ regParamFiniteRegret_nonneg L (prefixFin t.isLt.le ε)
  have hstep : ∀ t ∈ S_post,
      (∀ ω, instantaneousRegret fVec (X_cov t ω) (aStar t ω) (aHat t ω) ≤
          (U t ω + V t ω) + bias t + |fVec (A t ω) (X_cov t ω) - fVec (aHat t ω) (X_cov t ω)|) ∧
        AEStronglyMeasurable (fun ω ↦ U t ω + V t ω) μ ∧
        Integrable (fun ω ↦ (U t ω + V t ω) ^ 2) μ ∧ 0 ≤ aU t + aV t ∧
        (∫ ω, (U t ω + V t ω) ^ 2 ∂μ) ≤ (aU t + aV t) ^ 2 := by
    intro t ht
    have ht_ge := (Finset.mem_filter.mp ht).2; have ht_pos := lt_of_lt_of_le ht₀ ht_ge
    have hσ := hFilt.base.sigmaSq_nonneg (ht_pos.trans_le t.isLt.le)
    have hlam_pos : 0 < lam t := by
      dsimp [lam]; rw [regParamFiniteRegret_def, ← Real.sqrt_eq_rpow]
      exact Real.sqrt_pos.mpr (mul_pos (div_pos hL_pos (sq_pos_of_pos (Nat.cast_pos.mpr ht_pos)))
        (Finset.sum_pos (fun s _ ↦ by rw [prefixFin_apply]; exact one_div_pos.mpr (hFilt.eps_pos _))
          ⟨⟨0, ht_pos⟩, Finset.mem_univ _⟩))
    have hlam_sq : (lam t) ^ 2 = ((L : ℝ) / ((t : ℕ) : ℝ) ^ 2) *
        ∑ s : Fin (t : ℕ), 1 / ε (Fin.castLE t.isLt.le s) := by
      dsimp [lam]; rw [regParamFiniteRegret_def, ← Real.sqrt_eq_rpow,
        Real.sq_sqrt (mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ ↦ by
          rw [prefixFin_apply]; exact one_div_nonneg.mpr (hFilt.eps_pos _).le))]
      congr 1; exact Finset.sum_congr rfl fun s _ ↦ by rw [prefixFin_apply]
    have hsum_eps : (∑ s : Fin (t : ℕ), ((L : ℝ) - 1) / ε (Fin.castLE t.isLt.le s)) =
        ((L : ℝ) - 1) * ∑ s : Fin (t : ℕ), 1 / ε (Fin.castLE t.isLt.le s) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ div_eq_mul_one_div _ _
    have hsumL_nn : 0 ≤ ∑ s : Fin (t : ℕ), ((L : ℝ) - 1) / ε (Fin.castLE t.isLt.le s) :=
      Finset.sum_nonneg fun _ _ ↦ div_nonneg hL1_nn (hFilt.eps_pos _).le
    have haU_nn : 0 ≤ aU t := mul_nonneg (by dsimp [cU]; positivity) (hlam_nn t)
    have haV_nn : 0 ≤ aV t := mul_nonneg (by dsimp [cV]; positivity) (hlam_nn t)
    obtain ⟨hUVm, hUVint, hUVle⟩ := coercivity_noise_step_l2 hFilt hκ t.isLt.le (fun _ ↦ lam t)
      (cU := Real.sqrt κ * Λ) (cV := 4 * Real.sqrt (κ / η)) (w := fun _ ↦ (1 : ℝ))
      (bB := ((L : ℝ) - 1) * (d : ℝ) * κ / η * ((lam t) ^ 2 / (L : ℝ)))
      (bN := ((L : ℝ) - 1) * (d : ℝ) * σSq * ((lam t) ^ 2 / (L : ℝ))) haU_nn haV_nn
      (fun i ↦ ((hFilt.integral_sq_norm_covDeviationOp_le hSigma.SigmaCov_nonneg
        (summable_singularValue_of_finiteDimensional SigmaCov) hκ ht_pos t.isLt.le i
        hlam_pos).trans (mul_le_mul (mul_le_mul_of_nonneg_left
          (effectiveDimOne_le_finrank SigmaCov hlam_pos) (mul_nonneg (by positivity) hsumL_nn))
          (mul_le_mul_of_nonneg_right (hSigma.norm_resolventOp_le hlam_pos.le) hκ_nn)
          (mul_nonneg (norm_nonneg _) hκ_nn) (by positivity))).trans_eq (by
            rw [hsum_eps, hlam_sq]; field_simp [hL_pos.ne', hη_pos.ne']; ring))
      (fun i ↦ by
        rw [one_pow, one_mul]
        exact ((hFilt.integral_sq_norm_resolventSqrt_ipwNoiseVec_le hSigma.SigmaCov_nonneg
          (summable_singularValue_of_finiteDimensional SigmaCov) hκ ht_pos t.isLt.le i
          hlam_pos).trans (mul_le_mul_of_nonneg_left (effectiveDimOne_le_finrank SigmaCov hlam_pos)
          (mul_nonneg (div_nonneg hσ (sq_nonneg _)) hsumL_nn))).trans_eq (by
            rw [hsum_eps, hlam_sq]; field_simp [hL_pos.ne']; ring))
      (by dsimp [aU, cU]; simp only [mul_pow, Real.sq_sqrt hκ_nn,
            Real.sq_sqrt (by positivity : 0 ≤ ((L : ℝ) - 1) * (d : ℝ) / η)]
          field_simp [hL_pos.ne', hη_pos.ne']; ring)
      (by dsimp [aV, cV, C0]; rw [finiteEstConstZero_def]
          simp only [mul_pow, Real.sq_sqrt (div_nonneg hκ_nn hη_pos.le), Real.sq_sqrt hκ_nn,
            Real.sq_sqrt (by positivity : 0 ≤ ((L : ℝ) - 1) * (d : ℝ) * σSq / η)]
          field_simp [hL_pos.ne', hη_pos.ne'])
    refine ⟨fun ω ↦ instantaneousRegret_le_coercivity_split hκ fVec (fun i ↦ onlineIpwkrArmEst X_cov
      A aHat ε e fVec t.isLt.le (lam t) i ω) (X_cov t ω) (hGreedy ω t ht_ge)
      (fun i ↦ ‖rB t.isLt.le X_cov A aHat ε SigmaCov (lam t) i ω‖)
      (mul_nonneg (by positivity) (maxFinL_nonneg _)) (mul_nonneg (by positivity) (hlam_nn t))
      fun hB_le ↦ ?_, hUVm, hUVint, add_nonneg haU_nn haV_nn, hUVle⟩
    have herr : maxArmEstimationError (fun i ↦ onlineIpwkrArmEst X_cov A aHat ε e fVec t.isLt.le
        (lam t) i ω) fVec ≤
        (2 / Real.sqrt η) * maxFinL (fun i ↦ (1 : ℝ) *
          ‖rN t.isLt.le X_cov A aHat ε e SigmaCov (lam t) i ω‖) + 2 * Cstar * lam t :=
      (maxArmEstimationError_le_iff _ fVec (add_nonneg (mul_nonneg (by positivity)
        (maxFinL_nonneg _)) (mul_nonneg (by positivity) (hlam_nn t)))).mpr fun i ↦ by
        have hw_nn : ∀ s : Fin (t : ℕ), 0 ≤ ipwWeight (epsGreedyPropensity L
            (ε (Fin.castLE t.isLt.le s)) (A (Fin.castLE t.isLt.le s) ω))
            (aHat (Fin.castLE t.isLt.le s) ω) i := fun s ↦ hFilt.base.ipwWeight_nonneg _ i ω
        have h0 := norm_ipwkrEstimator_sub_le_div_sqrt_eta H
          (fun s : Fin (t : ℕ) ↦ X_cov (Fin.castLE t.isLt.le s) ω) hw_nn
          (fun s ↦ banditReward fVec (X_cov (Fin.castLE t.isLt.le s) ω)
            (aHat (Fin.castLE t.isLt.le s) ω) (e (Fin.castLE t.isLt.le s) ω))
          (fun s ↦ e (Fin.castLE t.isLt.le s) ω) hSigma hlam_pos (fVec i)
          (fun s ↦ ipwWeight_mul_banditReward_eq (H := H) _ fVec _ _ i _)
        rw [← onlineIpwkrArmEst_def] at h0
        have h1 : ‖onlineIpwkrArmEst X_cov A aHat ε e fVec t.isLt.le (lam t) i ω - fVec i‖ ≤
            (2 / Real.sqrt η) * ‖rN t.isLt.le X_cov A aHat ε e SigmaCov (lam t) i ω‖ +
              2 * finiteEstConstArm (fVec i) η * lam t :=
          (h0.trans (div_le_div_of_nonneg_right (mul_le_mul
            (estScaleFactor_sq_le_two_of_norm_le_half (empiricalCovOp_nonneg H _ hw_nn)
              hSigma.SigmaCov_nonneg hlam_pos (by simpa only [rB, prefixFin_apply] using hB_le i))
            (hSigma.estResidualNorm_le hlam_pos.le (fVec i) _)
            (estResidualNorm_nonneg _ _ _ _) zero_le_two) (Real.sqrt_nonneg η))).trans_eq
            (by dsimp only [rN]; simp only [prefixFin_apply]; rw [finiteEstConstArm_def]
                field_simp [(Real.sqrt_pos.mpr hη_pos).ne']
                ring_nf; rw [Real.sq_sqrt hη_pos.le]; ring)
        have hmax : ‖rN t.isLt.le X_cov A aHat ε e SigmaCov (lam t) i ω‖ ≤
            maxFinL (fun j ↦ (1 : ℝ) * ‖rN t.isLt.le X_cov A aHat ε e SigmaCov (lam t) j ω‖) := by
          simpa only [one_mul] using
            le_maxFinL (fun j ↦ (1 : ℝ) * ‖rN t.isLt.le X_cov A aHat ε e SigmaCov (lam t) j ω‖) i
        exact h1.trans (add_le_add (mul_le_mul_of_nonneg_left hmax (by positivity))
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (finiteEstConstArm_le_finiteEstConstMax fVec hη_pos.le i) zero_le_two) (hlam_nn t)))
    exact (mul_le_mul_of_nonneg_left herr (by positivity)).trans_eq
      (by dsimp [V, bias]; rw [Real.sqrt_div hκ_nn η]; ring)
  set M : ℝ := (1 / Real.sqrt δ) * (cV + cU) * ∑ t ∈ S_post, lam t
  have hM_nn : 0 ≤ M := mul_nonneg (mul_nonneg (by positivity)
    (add_nonneg (by dsimp [cV]; positivity) (by dsimp [cU]; positivity)))
    (Finset.sum_nonneg fun t _ ↦ hlam_nn t)
  have hSum_sq : (∑ t ∈ S_post, (aU t + aV t)) ^ 2 ≤ δ * M ^ 2 := by
    rw [show (∑ t ∈ S_post, (aU t + aV t)) = Real.sqrt δ * M by
      rw [Finset.sum_congr rfl fun t _ ↦ show aU t + aV t = (cV + cU) * lam t by
          dsimp [aU, aV]; ring,
        ← Finset.mul_sum]; dsimp [M]; field_simp [(Real.sqrt_pos.mpr hδ).ne'],
      mul_pow, Real.sq_sqrt hδ.le]
  have hM_bias : M + ∑ t ∈ S_post, bias t ≤
      (1 / Real.sqrt δ) * (8 * Real.sqrt κ * max C0 Cstar + cU) * ∑ t ∈ S_post, lam t := by
    have hbias_sum : (∑ t ∈ S_post, bias t) ≤
        (1 / Real.sqrt δ) * (4 * Real.sqrt κ * Cstar) * ∑ t ∈ S_post, lam t := by
      rw [show (∑ t ∈ S_post, bias t) = (4 * Real.sqrt κ * Cstar) * ∑ t ∈ S_post, lam t by
        dsimp [bias]; rw [← Finset.mul_sum]]
      exact (le_mul_of_one_le_left (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun t _ ↦ hlam_nn t)) h1δ).trans_eq (by ring)
    have hconst : cV + 4 * Real.sqrt κ * Cstar ≤ 8 * Real.sqrt κ * max C0 Cstar := by
      dsimp [cV]
      linarith [mul_le_mul_of_nonneg_left (le_max_left C0 Cstar) (by positivity : 0 ≤
        4 * Real.sqrt κ),
        mul_le_mul_of_nonneg_left (le_max_right C0 Cstar) (by positivity : 0 ≤ 4 * Real.sqrt κ)]
    exact ((add_le_add le_rfl hbias_sum).trans_eq (by dsimp [M]; ring)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add hconst le_rfl)
        (by positivity)) (Finset.sum_nonneg fun t _ ↦ hlam_nn t))
  exact measureReal_cumulativeRegret_gt_le_of_l2_steps hFilt hκ fVec aStar t₀ hδ hp
    (fun t ω ↦ U t ω + V t ω) (fun t ↦ aU t + aV t) bias hstep hM_nn hSum_sq hM_bias

/-- **Theorem 4 ($\kappa \ge 1$ paper-multiplier corollary).** -/
theorem theorem4_finite_rkhs_regret_bound_of_one_le_kappa (h1 : 1 ≤ κ)
    (hGreedy : ∀ (ω : Ω) (t : Fin T), t₀ ≤ (t : ℕ) → IsGreedyArm (fun i ↦ onlineIpwkrArmEst X_cov A
      aHat ε e fVec t.isLt.le (regParamFiniteRegret L (prefixFin t.isLt.le ε)) i ω)
      (X_cov t ω) (A t ω)) :
    let S_post : Finset (Fin T) := Finset.univ.filter (fun t : Fin T ↦ t₀ ≤ (t : ℕ))
    μ.real {ω | κ * maxArmPairDist fVec * (t₀ : ℝ) +
        (1 / Real.sqrt δ) *
          (8 * κ *
              max (finiteEstConstZero L (Module.finrank ℝ H) σSq η) (finiteEstConstMax fVec η) +
            2 * κ * maxArmPairDist fVec *
              Real.sqrt (((L : ℝ) - 1) * (Module.finrank ℝ H : ℝ) / η)) *
          (∑ t ∈ S_post, regParamFiniteRegret L (prefixFin t.isLt.le ε)) +
        κ * (T : ℝ) ^ (1 - 1 / p) *
          ((∑ t : Fin T, ε t) + ((1 / δ) * ∑ t : Fin T, ε t) ^ (1 / (2 : ℝ))) ^ (1 / p) *
          maxArmPairDist fVec <
      cumulativeRegret fVec (fun t ↦ X_cov t ω) (fun t ↦ aStar t ω)
        (fun t ↦ aHat t ω)} ≤ 2 * δ := by
  intro S_post
  exact measureReal_regret_lift_one_le_kappa S_post t₀ rfl hκ h1 hp (fun t ↦ (hFilt.eps_pos t).le)
    fVec X_cov aStar aHat (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sqrt_le_self_of_one_le h1)
        (by norm_num)) ((finiteEstConstZero_nonneg _ _ _ _).trans (le_max_left _ _))) le_rfl)
      (by positivity)) (Finset.sum_nonneg fun _ _ ↦ regParamFiniteRegret_nonneg _ _))
    (theorem4_finite_rkhs_regret_bound hFilt hκ hSigma fVec aStar ht₀ hδ hp hGreedy) hδ
end Theorem4Bounds
theorem remark3_rate_balance_iff (β : ℝ) :
    ((β + 1) / 2 = 1 - β ↔ β = 1 / 3) ∧
      (((1 / 3 : ℝ) + 1) / 2 = 2 / 3 ∧ 1 - (1 / 3 : ℝ) = 2 / 3) :=
  ⟨⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩, ⟨by norm_num, by norm_num⟩⟩
theorem remark3_estimation_dominates_iff (β : ℝ) : 1 - β < (β + 1) / 2 ↔ 1 / 3 < β :=
  ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩
theorem remark3_randomization_dominates_iff (β : ℝ) : (β + 1) / 2 < 1 - β ↔ β < 1 / 3 :=
  ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩
theorem remark3_min_max_exponent_eq_two_thirds (β : ℝ) :
    2 / 3 ≤ max ((β + 1) / 2) (1 - β) ∧ (max ((β + 1) / 2) (1 - β) = 2 / 3 ↔ β = 1 / 3) :=
  ⟨by by_cases h : (1 : ℝ) / 3 ≤ β
      · exact (by linarith : (2 : ℝ) / 3 ≤ (β + 1) / 2).trans (le_max_left _ _)
      · exact (by linarith : (2 : ℝ) / 3 ≤ 1 - β).trans (le_max_right _ _),
    ⟨fun heq ↦ by linarith [(le_max_left ((β + 1) / 2) (1 - β)).trans_eq heq,
      (le_max_right ((β + 1) / 2) (1 - β)).trans_eq heq], fun hβ ↦ by subst hβ; norm_num⟩⟩
/-- **Remark 3 sublinear polynomial-exploration estimation sum bound:** for
$\epsilon_s = (s + 1)^{-\beta}$ with $0 < \beta < 1$,
$\sum_{t \in S_{\mathrm{post}}} \lambda_t \le \frac{2\sqrt{L}}{\beta + 1} T^{(\beta + 1)/2}$
with $(\beta + 1)/2 < 1$. -/
theorem theorem4_polynomial_eps_est_sum_le {L T t₀ : ℕ} (ht₀ : 1 ≤ t₀)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    let ε : Fin T → ℝ := fun s ↦ ((s : ℕ) + 1 : ℝ) ^ (-β)
    let S_post : Finset (Fin T) := Finset.univ.filter (fun t : Fin T ↦ t₀ ≤ (t : ℕ))
    (∑ t ∈ S_post, regParamFiniteRegret L (prefixFin t.isLt.le ε)) ≤
        (2 * Real.sqrt (L : ℝ) / (β + 1)) * (T : ℝ) ^ ((β + 1) / 2) ∧
      (β + 1) / 2 < 1 := by
  intro ε S_post; have hr0 : 0 < (β + 1) / 2 := by linarith
  have hr1 : (β + 1) / 2 < 1 := by linarith
  refine ⟨?_, hr1⟩
  have hterm : ∀ t ∈ S_post, regParamFiniteRegret L (prefixFin t.isLt.le ε) ≤
      Real.sqrt (L : ℝ) * ((t : ℕ) : ℝ) ^ ((β + 1) / 2 - 1) := fun t ht ↦ by
    have hinner_nn : 0 ≤ (L : ℝ) * ((1 / ((t : ℕ) : ℝ) ^ 2) *
        ∑ s : Fin (t : ℕ), 1 / (((Fin.castLE t.isLt.le s : ℕ) + 1 : ℝ) ^ (-β))) :=
      mul_nonneg (Nat.cast_nonneg L) (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ one_div_nonneg.mpr (Real.rpow_nonneg (by positivity) _)))
    rw [regParamFiniteRegret_def, show ((L : ℝ) / ((t : ℕ) : ℝ) ^ 2) *
        ∑ s : Fin (t : ℕ), 1 / prefixFin t.isLt.le ε s = (L : ℝ) * ((1 / ((t : ℕ) : ℝ) ^ 2) *
          ∑ s : Fin (t : ℕ), 1 / (((Fin.castLE t.isLt.le s : ℕ) + 1 : ℝ) ^ (-β))) by
      simp only [prefixFin_apply, ε]; ring]
    exact ((Real.rpow_le_rpow hinner_nn (mul_le_mul_of_nonneg_left (inv_eps_sum_le_rpow hβ0 t
      (ht₀.trans (Finset.mem_filter.mp ht).2)) (Nat.cast_nonneg L)) (by norm_num)).trans_eq
      (by rw [Real.mul_rpow (Nat.cast_nonneg L) (Real.rpow_nonneg (Nat.cast_nonneg _) _),
        ← Real.sqrt_eq_rpow])).trans_eq (by rw [← Real.rpow_mul (Nat.cast_nonneg _)]; congr 2; ring)
  exact ((Finset.sum_le_sum hterm).trans_eq (Finset.mul_sum _ _ _).symm).trans
    ((mul_le_mul_of_nonneg_left (sum_rpow_sub_one_le_div (T := T) ht₀ hr0 hr1)
      (Real.sqrt_nonneg _)).trans_eq (by rw [div_div_eq_mul_div]; ring))
end Theorem4AndRemark3
end Papers.arxiv_2306_17329
