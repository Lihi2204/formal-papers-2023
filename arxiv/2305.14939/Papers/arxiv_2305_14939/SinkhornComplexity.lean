module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianzhou Luo, Dingchuan Yang, Ke Wei,
   "Improved Complexity Analysis of the Sinkhorn and Greenkhorn Algorithms for Optimal
   Transport", arXiv:2305.14939, https://arxiv.org/abs/2305.14939. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_14939.Defs
public import Papers.arxiv_2305_14939.KantorovichAndPinsker
public import Papers.arxiv_2305_14939.RoundingAndCostBounds
public import Papers.arxiv_2305_14939.DualTransformsAndEquicontinuity
public import Papers.arxiv_2305_14939.SinkhornOneStepAndGap

/-!
# Marginal Lifting Bounds and Vanilla Sinkhorn Complexity

This module formalizes the marginal lifting perturbation bounds (Remark 2.11)
and the improved iteration and `ε`-accuracy arithmetic operation complexity bounds for the vanilla
Sinkhorn algorithm (Theorem 2.12), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2305_14939.lifted_marginals_bounds`: `ℓ₁` perturbation and positive lower
  bounds for lifted marginals (Remark 2.11).
* `Papers.arxiv_2305_14939.sinkhorn_iteration_bound`,
  `Papers.arxiv_2305_14939.sinkhorn_eps_complexity_rect`,
  `Papers.arxiv_2305_14939.sinkhorn_eps_complexity`: iteration and `ε`-accuracy arithmetic
  operation complexity bounds for the vanilla Sinkhorn algorithm (Theorem 2.12).

## Source correspondence

* Section 2: all results in this module.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2305_14939

section LiftingAndComplexity

variable {ι κ : Type*}

/-- Marginal lifting bounds (Remark 2.11): for `a ∈ Δ_n` (`1 ≤ n`) and `0 < δ < 8`, the lifted
marginal `a_tilde i = (1 - δ / 8) * (a i + δ / (n * (8 - δ)))` is a strictly positive probability
vector with `‖a_tilde - a‖₁ ≤ δ / 4` and `δ / (8 * n) ≤ a_tilde i`. -/
theorem lifted_marginals_bounds {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℝ} (ha : IsProbVec a)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ8 : δ < 8) :
    let a_tilde : Fin n → ℝ := fun i ↦ (1 - δ / 8) * (a i + δ / ((n : ℝ) * (8 - δ)))
    IsPosProbVec a_tilde ∧
      l1NormVec (fun i ↦ a_tilde i - a i) ≤ δ / 4 ∧
      ∀ i, δ / (8 * (n : ℝ)) ≤ a_tilde i := by
  intro a_tilde
  obtain ⟨ha_nonneg, ha_sum⟩ := (isProbVec_iff a).1 ha
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h8δ : 0 < 8 - δ := by linarith
  have hprod : (1 - δ / 8) * (δ / ((n : ℝ) * (8 - δ))) = δ / (8 * (n : ℝ)) := by field_simp
  have hentry : ∀ i, a_tilde i = (1 - δ / 8) * a i + δ / (8 * (n : ℝ)) := fun i ↦ by
    dsimp [a_tilde]; rw [mul_add, hprod]
  have hlow : ∀ i, δ / (8 * (n : ℝ)) ≤ a_tilde i := fun i ↦ by
    rw [hentry]; linarith [mul_nonneg (by linarith : 0 ≤ 1 - δ / 8) (ha_nonneg i)]
  have hpos : ∀ i, 0 < a_tilde i := fun i ↦
    lt_of_lt_of_le (div_pos hδ0 (by linarith)) (hlow i)
  have hsum : ∑ i : Fin n, a_tilde i = 1 := by
    calc ∑ i : Fin n, a_tilde i
        = ∑ i : Fin n, ((1 - δ / 8) * a i + δ / (8 * (n : ℝ))) :=
          Finset.sum_congr rfl fun i _ ↦ hentry i
      _ = (1 - δ / 8) * (∑ i : Fin n, a i) + (n : ℝ) * (δ / (8 * (n : ℝ))) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin,
            nsmul_eq_mul]
      _ = (1 - δ / 8) * 1 + δ / 8 := by rw [ha_sum]; congr 1; field_simp
      _ = 1 := by ring
  have hl1 : l1NormVec (fun i ↦ a_tilde i - a i) ≤ δ / 4 := by
    rw [l1NormVec_def]
    calc ∑ i : Fin n, |a_tilde i - a i|
        ≤ ∑ i : Fin n, (δ / (8 * (n : ℝ)) + (δ / 8) * a i) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hsub : a_tilde i - a i = δ / (8 * (n : ℝ)) + -(δ / 8 * a i) := by rw [hentry]; ring
          rw [hsub]
          calc |δ / (8 * (n : ℝ)) + -(δ / 8 * a i)|
              ≤ |δ / (8 * (n : ℝ))| + |-(δ / 8 * a i)| := abs_add_le _ _
            _ = δ / (8 * (n : ℝ)) + (δ / 8) * a i := by
              rw [abs_neg, abs_of_nonneg (div_nonneg hδ0.le (by linarith)),
                abs_of_nonneg (mul_nonneg (by linarith) (ha_nonneg i))]
      _ = (n : ℝ) * (δ / (8 * (n : ℝ))) + (δ / 8) * ∑ i : Fin n, a i := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
            ← Finset.mul_sum]
      _ = δ / 8 + δ / 8 := by rw [ha_sum, mul_one]; congr 1; field_simp
      _ = δ / 4 := by ring
  exact ⟨(isPosProbVec_iff _).2 ⟨hpos, hsum⟩, hl1, hlow⟩

/-- Vanilla Sinkhorn iteration complexity bound (Theorem 2.12): for positive probability vectors
`a`, `b`, nonnegative cost `C`, `γ > 0`, `δ > 0`, and positive initial scalings `u₀, v₀`:
- if `‖C‖_∞ = 0`, then `marginalError P_2 a b = 0`;
- if `0 < ‖C‖_∞`, there exists `2 ≤ k < 2 + 2 * ⌈2 ‖C‖_∞ / (γ δ)⌉ ≤ ⌈4 ‖C‖_∞ / (γ δ)⌉ + 3`
  such that `marginalError P_k a b ≤ δ`. -/
theorem sinkhorn_iteration_bound [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    {a : ι → ℝ} (ha : IsPosProbVec a) {b : κ → ℝ} (hb : IsPosProbVec b)
    {C : Matrix ι κ ℝ} (hC : ∀ i j, 0 ≤ C i j)
    {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ)
    {u₀ : ι → ℝ} (hu₀ : ∀ i, 0 < u₀ i) {v₀ : κ → ℝ} (hv₀ : ∀ j, 0 < v₀ j) :
    (linftyNormMat C = 0 →
        marginalError (sinkhornPlanAt (gibbsKernel C γ) a b u₀ v₀ 2) a b = 0) ∧
    (0 < linftyNormMat C →
        ∃ k, 2 ≤ k ∧ k < 2 + 2 * Nat.ceil (2 * linftyNormMat C / (γ * δ)) ∧
          marginalError (sinkhornPlanAt (gibbsKernel C γ) a b u₀ v₀ k) a b ≤ δ) ∧
    2 + 2 * Nat.ceil (2 * linftyNormMat C / (γ * δ)) ≤
      Nat.ceil (4 * linftyNormMat C / (γ * δ)) + 3 := by
  obtain ⟨fstar, gstar, hopt, _⟩ := exists_entropicDualOptimal ha hb C hγ
  let K := gibbsKernel C γ
  let T : ℕ → ℝ := fun k ↦ entropicDualObj C a b γ fstar gstar -
    entropicDualObj C a b γ (sinkhornDualAt K a b u₀ v₀ γ k).1 (sinkhornDualAt K a b u₀ v₀ γ k).2
  let E : ℕ → ℝ := fun k ↦ marginalError (sinkhornPlanAt K a b u₀ v₀ k) a b
  have hT_nonneg : ∀ k, 0 ≤ T k := fun k ↦ sub_nonneg.mpr (hopt _ _)
  have hT_step : ∀ k, 2 ≤ k → (γ / 2) * E k ^ 2 ≤ T k - T (k + 1) := fun k hk2 ↦ by
    have himp := sinkhorn_dual_one_step_improve C ha hb hγ hu₀ hv₀ hk2
    dsimp [T, E, K] at himp ⊢; linarith
  have hT_gap : ∀ k, 2 ≤ k → T k ≤ linftyNormMat C * E k :=
    fun k hk2 ↦ sinkhorn_dual_gap_le hC ha hb hγ hu₀ hv₀ hopt hk2
  have hceil_bound : 2 + 2 * Nat.ceil (2 * linftyNormMat C / (γ * δ)) ≤
      Nat.ceil (4 * linftyNormMat C / (γ * δ)) + 3 := by
    let x : ℝ := 2 * linftyNormMat C / (γ * δ)
    have hx_nonneg : 0 ≤ x :=
      div_nonneg (mul_nonneg (by norm_num) (linftyNormMat_nonneg C)) (mul_pos hγ hδ).le
    have hlt : (Nat.ceil x : ℝ) < x + 1 := Nat.ceil_lt_add_one hx_nonneg
    have h2x : 2 * x = 4 * linftyNormMat C / (γ * δ) := by dsimp [x]; ring
    have hceil2 : 4 * linftyNormMat C / (γ * δ) ≤
        (Nat.ceil (4 * linftyNormMat C / (γ * δ)) : ℝ) := Nat.le_ceil _
    have hcast : ((2 * Nat.ceil x : ℕ) : ℝ) <
        ((Nat.ceil (4 * linftyNormMat C / (γ * δ)) + 2 : ℕ) : ℝ) := by push_cast; linarith
    have hnat : 2 * Nat.ceil x ≤ Nat.ceil (4 * linftyNormMat C / (γ * δ)) + 1 :=
      Nat.lt_succ_iff.mp (Nat.cast_lt.mp hcast)
    dsimp [x] at hnat
    omega
  refine ⟨?_, ?_, hceil_bound⟩
  · intro hC0
    have hT2_le : T 2 ≤ 0 := by
      calc T 2 ≤ linftyNormMat C * E 2 := hT_gap 2 le_rfl
        _ = 0 := by rw [hC0, zero_mul]
    have hT2_eq : T 2 = 0 := le_antisymm hT2_le (hT_nonneg 2)
    have hstep2 := hT_step 2 le_rfl
    have hE2_sq : (γ / 2) * E 2 ^ 2 ≤ 0 := by linarith [hT_nonneg 3]
    exact sq_eq_zero_iff.mp
      (le_antisymm (nonpos_of_mul_nonpos_right hE2_sq (half_pos hγ)) (sq_nonneg _))
  · intro hCpos
    let M : ℝ := linftyNormMat C
    let m : ℕ := Nat.ceil (2 * M / (γ * δ))
    have hm_pos : 1 ≤ m := Nat.ceil_pos.mpr (div_pos (mul_pos (by norm_num) hCpos) (mul_pos hγ hδ))
    by_contra hno
    push Not at hno
    have hE_gt : ∀ k, 2 ≤ k → k < 2 + 2 * m → δ < E k := fun k hk2 hk ↦ hno k hk2 hk
    have hstep_strict : ∀ k, 2 ≤ k → k < 2 + 2 * m → (γ / 2) * δ ^ 2 < T k - T (k + 1) := by
      intro k hk2 hkm
      have hsq : δ ^ 2 < E k ^ 2 := sq_lt_sq.mpr (by
        rw [abs_of_pos hδ, abs_of_pos (lt_trans hδ (hE_gt k hk2 hkm))]; exact hE_gt k hk2 hkm)
      linarith [hT_step k hk2, mul_lt_mul_of_pos_left hsq (half_pos hγ)]
    have hT_pos : ∀ k, 2 ≤ k → k < 2 + 2 * m → 0 < T k := fun k hk2 hkm ↦ by
      linarith [hstep_strict k hk2 hkm, mul_pos (half_pos hγ) (sq_pos_of_pos hδ), hT_nonneg (k + 1)]
    have hinv_step : ∀ j, 2 ≤ j → j < 2 + m → γ / (2 * M ^ 2) ≤ (T (j + 1))⁻¹ - (T j)⁻¹ := by
      intro j hj2 hjm
      have hTj : 0 < T j := hT_pos j hj2 (by omega)
      have hTj1 : 0 < T (j + 1) := hT_pos (j + 1) (by omega) (by omega)
      have hTj1_le : T (j + 1) ≤ T j := by
        linarith [hstep_strict j hj2 (by omega), mul_pos (half_pos hγ) (sq_pos_of_pos hδ)]
      have hEj_ge : T j / M ≤ E j := (div_le_iff₀' hCpos).mpr (hT_gap j hj2)
      have hquad : (γ / (2 * M ^ 2)) * T j ^ 2 ≤ T j - T (j + 1) := by
        have hsq : (T j / M) ^ 2 ≤ E j ^ 2 := sq_le_sq.mpr (by
          rw [abs_of_pos (div_pos hTj hCpos),
            abs_of_pos (lt_of_lt_of_le (div_pos hTj hCpos) hEj_ge)]
          exact hEj_ge)
        have h1 : (γ / (2 * M ^ 2)) * T j ^ 2 = (γ / 2) * (T j / M) ^ 2 := by
          have hM0 : M ≠ 0 := hCpos.ne'; field_simp
        rw [h1]
        exact (mul_le_mul_of_nonneg_left hsq (half_pos hγ).le).trans (hT_step j hj2)
      have hinv_eq : (T (j + 1))⁻¹ - (T j)⁻¹ = (T j - T (j + 1)) / (T j * T (j + 1)) := by
        have h1 : T j ≠ 0 := hTj.ne'; have h2 : T (j + 1) ≠ 0 := hTj1.ne'; field_simp
      rw [hinv_eq]
      calc γ / (2 * M ^ 2)
          = ((γ / (2 * M ^ 2)) * T j ^ 2) / T j ^ 2 := by have h1 : T j ≠ 0 := hTj.ne'; field_simp
        _ ≤ (T j - T (j + 1)) / T j ^ 2 := div_le_div_of_nonneg_right hquad (sq_nonneg _)
        _ ≤ (T j - T (j + 1)) / (T j * T (j + 1)) := by
            refine div_le_div_of_nonneg_left (by linarith) (mul_pos hTj hTj1) ?_
            rw [sq]; exact mul_le_mul_of_nonneg_left hTj1_le hTj.le
    have htele1 : (m : ℝ) * (γ / (2 * M ^ 2)) ≤ (T (2 + m))⁻¹ - (T 2)⁻¹ := by
      have hsum : ∑ r ∈ Finset.range m, ((T (2 + (r + 1)))⁻¹ - (T (2 + r))⁻¹) =
          (T (2 + m))⁻¹ - (T 2)⁻¹ := by
        induction m with
        | zero => simp
        | succ d ih => rw [Finset.sum_range_succ, ih]; ring
      calc (m : ℝ) * (γ / (2 * M ^ 2))
          = ∑ _r ∈ Finset.range m, (γ / (2 * M ^ 2)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ r ∈ Finset.range m, ((T (2 + (r + 1)))⁻¹ - (T (2 + r))⁻¹) := by
            refine Finset.sum_le_sum fun r hr ↦ ?_
            rw [Finset.mem_range] at hr
            have h := hinv_step (2 + r) (by omega) (by omega)
            have heq : 2 + r + 1 = 2 + (r + 1) := by omega
            rwa [heq] at h
        _ = (T (2 + m))⁻¹ - (T 2)⁻¹ := hsum
    have hTm_lt : T (2 + m) < δ * M := by
      have hT2_pos := hT_pos 2 le_rfl (by omega)
      have hTm_pos := hT_pos (2 + m) (by omega) (by omega)
      have hinv_gt : (δ * M)⁻¹ < (T (2 + m))⁻¹ := by
        have h1 : (δ * M)⁻¹ = (2 * M / (γ * δ)) * (γ / (2 * M ^ 2)) := by
          have hM0 : M ≠ 0 := hCpos.ne'; have hγ0 : γ ≠ 0 := hγ.ne'; have hδ0 : δ ≠ 0 := hδ.ne'
          field_simp
        have h2 : (δ * M)⁻¹ ≤ (m : ℝ) * (γ / (2 * M ^ 2)) := by
          rw [h1]
          exact mul_le_mul_of_nonneg_right (Nat.le_ceil _)
            (div_nonneg hγ.le (mul_nonneg (by norm_num) (sq_nonneg _)))
        linarith [inv_pos.mpr hT2_pos]
      exact (inv_lt_inv₀ (mul_pos hδ hCpos) hTm_pos).mp hinv_gt
    have htele2 : (m : ℝ) * ((γ / 2) * δ ^ 2) < T (2 + m) - T (2 + 2 * m) := by
      have haux : ∀ d, ∑ r ∈ Finset.range d, (T (2 + m + r) - T (2 + m + (r + 1))) =
          T (2 + m) - T (2 + m + d) := fun d ↦ by
        induction d with
        | zero => simp
        | succ d' ih => rw [Finset.sum_range_succ, ih]; ring
      have heq : 2 + m + m = 2 + 2 * m := by omega
      calc (m : ℝ) * ((γ / 2) * δ ^ 2)
          = ∑ _r ∈ Finset.range m, ((γ / 2) * δ ^ 2) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ < ∑ r ∈ Finset.range m, (T (2 + m + r) - T (2 + m + (r + 1))) := by
            refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega))
              fun r hr ↦ ?_
            rw [Finset.mem_range] at hr
            have h := hstep_strict (2 + m + r) (by omega) (by omega)
            have heq2 : 2 + m + r + 1 = 2 + m + (r + 1) := by omega
            rwa [heq2] at h
        _ = T (2 + m) - T (2 + 2 * m) := by rw [haux m, heq]
    have h1 : δ * M = (2 * M / (γ * δ)) * ((γ / 2) * δ ^ 2) := by
      have hγ0 : γ ≠ 0 := hγ.ne'; have hδ0 : δ ≠ 0 := hδ.ne'; field_simp
    have h2 : δ * M ≤ (m : ℝ) * ((γ / 2) * δ ^ 2) := by
      rw [h1]; exact mul_le_mul_of_nonneg_right (Nat.le_ceil _)
        (mul_nonneg (half_pos hγ).le (sq_nonneg _))
    linarith [hT_nonneg (2 + 2 * m)]

/-- Rectangular end-to-end `ε`-accuracy complexity of the vanilla Sinkhorn algorithm supporting
arbitrary nonempty index sets bounded in size by `n` and cost upper bound `M` (used for both
square Theorem 2.12 and positive-support reductions in Remark 2.13). -/
theorem sinkhorn_eps_complexity_rect [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    {a : ι → ℝ} (ha : IsPosProbVec a) {b : κ → ℝ} (hb : IsPosProbVec b)
    {C : Matrix ι κ ℝ} (hC : ∀ i j, 0 ≤ C i j)
    {Pstar : Matrix ι κ ℝ} (hPstar : IsKantorovichOptimal C a b Pstar)
    {u₀ : ι → ℝ} (hu₀ : ∀ i, 0 < u₀ i) {v₀ : κ → ℝ} (hv₀ : ∀ j, 0 < v₀ j)
    {n : ℕ} (hn : 2 ≤ n) (hi : Fintype.card ι ≤ n) (hk : Fintype.card κ ≤ n)
    {M ε γ δ : ℝ} (hM : linftyNormMat C ≤ M) (hMpos : 0 < M) (hε : 0 < ε)
    (hγ_eq : γ = ε / (4 * Real.log n))
    (hδ_eq : δ = ε / (8 * M)) :
    ∃ k, 2 ≤ k ∧ k ≤ Nat.ceil (128 * M ^ 2 * Real.log n / ε ^ 2) + 2 ∧
      IsTransportPlan a b (roundMatrix (sinkhornPlanAt (gibbsKernel C γ) a b u₀ v₀ k) a b) ∧
      matInner C (roundMatrix (sinkhornPlanAt (gibbsKernel C γ) a b u₀ v₀ k) a b) ≤
        matInner C Pstar + ε := by
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hn)
  have hlog_pos : 0 < Real.log n := Real.log_pos hn1
  have hγ_pos : 0 < γ := by rw [hγ_eq]; positivity
  have hδ_pos : 0 < δ := by rw [hδ_eq]; positivity
  obtain ⟨hiter0, hiter, hceil⟩ := sinkhorn_iteration_bound ha hb hC hγ_pos hδ_pos hu₀ hv₀
  have h4eq : 4 * M / (γ * δ) = 128 * M ^ 2 * Real.log n / ε ^ 2 := by
    rw [hγ_eq, hδ_eq]
    have hM0 : M ≠ 0 := hMpos.ne'
    have hlog0 : Real.log n ≠ 0 := hlog_pos.ne'
    have hε0 : ε ≠ 0 := hε.ne'
    field_simp; ring
  obtain ⟨k, hk2, hk_le, hk_err⟩ : ∃ k, 2 ≤ k ∧
      k ≤ Nat.ceil (128 * M ^ 2 * Real.log n / ε ^ 2) + 2 ∧
      marginalError (sinkhornPlanAt (gibbsKernel C γ) a b u₀ v₀ k) a b ≤ δ := by
    rcases eq_or_lt_of_le (linftyNormMat_nonneg C) with hC0 | hCpos
    · refine ⟨2, le_rfl, by omega, ?_⟩
      rw [hiter0 hC0.symm]; exact hδ_pos.le
    · obtain ⟨k, hk2, hk_lt, hk_err⟩ := hiter hCpos
      have hceil_mono : Nat.ceil (4 * linftyNormMat C / (γ * δ)) ≤
          Nat.ceil (4 * M / (γ * δ)) :=
        Nat.ceil_mono (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hM (by norm_num))
          (mul_pos hγ_pos hδ_pos).le)
      have hk_le : k ≤ Nat.ceil (4 * M / (γ * δ)) + 2 := by omega
      exact ⟨k, hk2, h4eq ▸ hk_le, hk_err⟩
  have hk1 : 1 ≤ k := le_trans (by decide) hk2
  let K := gibbsKernel C γ
  let Pk := sinkhornPlanAt K a b u₀ v₀ k
  obtain ⟨ha_pos, ha_sum⟩ := (isPosProbVec_iff a).1 ha
  obtain ⟨hb_pos, hb_sum⟩ := (isPosProbVec_iff b).1 hb
  obtain ⟨hu_k, hv_k⟩ := sinkhornUV_pos (gibbsKernel_pos C γ) ha_pos hb_pos hu₀ hv₀ k
  have hPk_diag :
      diagScalingMat (gibbsKernel C γ) (sinkhornUV K a b u₀ v₀ k).1
        (sinkhornUV K a b u₀ v₀ k).2 = Pk := by
    ext i j; simp [Pk, K, diagScalingMat_apply, sinkhornPlanAt_apply]
  have hPk_l1 : l1NormMat Pk = 1 := by
    rw [l1NormMat_eq_sum_of_nonneg fun i j ↦ by
      simp only [Pk, sinkhornPlanAt_apply]
      exact (mul_pos (mul_pos (hu_k i) (gibbsKernel_pos C γ i j)) (hv_k j)).le]
    exact sinkhornPlanAt_total_sum_eq_one (gibbsKernel_pos C γ) ha hb hu₀ hv₀ hk1
  have hplan := roundMatrix_isTransportPlan (fun i ↦ (ha_pos i).le) (fun j ↦ (hb_pos j).le)
    (ha_sum.trans hb_sum.symm) (P := Pk) fun i j ↦ by
      simp only [Pk, sinkhornPlanAt_apply]
      exact (mul_pos (mul_pos (hu_k i) (gibbsKernel_pos C γ i j)) (hv_k j)).le
  have hbound := diagScaling_rounding_cost_bound_rect ha hb C hγ_pos hPstar hu_k hv_k
  dsimp only at hbound
  rw [hPk_diag, hPk_l1, one_mul] at hbound
  have hcard_prod : (Fintype.card ι : ℝ) * (Fintype.card κ : ℝ) ≤ (n : ℝ) ^ 2 := by
    have hi' : (Fintype.card ι : ℝ) ≤ (n : ℝ) := by exact_mod_cast hi
    have hk' : (Fintype.card κ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk
    nlinarith [show (0 : ℝ) ≤ (Fintype.card ι : ℝ) from Nat.cast_nonneg _,
      show (0 : ℝ) ≤ (Fintype.card κ : ℝ) from Nat.cast_nonneg _]
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) * (Fintype.card κ : ℝ) :=
    mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr Fintype.card_pos)
  have hlog_le : Real.log ((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ)) ≤ 2 * Real.log n := by
    calc Real.log ((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ))
        ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log hcard_pos hcard_prod
      _ = (2 : ℕ) * Real.log n := Real.log_pow _ 2
      _ = 2 * Real.log n := by norm_num
  have hterm1 : γ * Real.log ((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ)) ≤ ε / 2 := by
    calc γ * Real.log ((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ))
        ≤ γ * (2 * Real.log n) := mul_le_mul_of_nonneg_left hlog_le hγ_pos.le
      _ = ε / 2 := by rw [hγ_eq]; field_simp; ring
  have hterm2 : 4 * marginalError Pk a b * linftyNormMat C ≤ ε / 2 := by
    have hM0 : M ≠ 0 := hMpos.ne'
    calc 4 * marginalError Pk a b * linftyNormMat C
        ≤ 4 * δ * M :=
          mul_le_mul (mul_le_mul_of_nonneg_left hk_err (by norm_num)) hM
            (linftyNormMat_nonneg C) (mul_nonneg (by norm_num) hδ_pos.le)
      _ = ε / 2 := by rw [hδ_eq]; field_simp; ring
  refine ⟨k, hk2, hk_le, hplan, ?_⟩
  change matInner C (roundMatrix Pk a b) ≤ matInner C Pstar + ε
  linarith

/-- End-to-end `ε`-accuracy complexity of the vanilla Sinkhorn algorithm (Theorem 2.12):
with `γ = ε / (4 log |ι|)` and `δ = ε / (8 ‖C‖_∞)`, within
`k ≤ ⌈128 ‖C‖_∞^2 log |ι| / ε^2⌉ + 2` iterations (at most
`(⌈128 ‖C‖_∞^2 log |ι| / ε^2⌉ + 2) * |ι|^2` arithmetic operations), the rounded iterate
`roundMatrix P_k a b` is an `ε`-optimal transport plan. -/
theorem sinkhorn_eps_complexity [Fintype ι] [Nonempty ι]
    {a b : ι → ℝ} (ha : IsPosProbVec a) (hb : IsPosProbVec b)
    {C : Matrix ι ι ℝ} (hC : ∀ i j, 0 ≤ C i j) (hCpos : 0 < linftyNormMat C)
    {Pstar : Matrix ι ι ℝ} (hPstar : IsKantorovichOptimal C a b Pstar)
    {u₀ v₀ : ι → ℝ} (hu₀ : ∀ i, 0 < u₀ i) (hv₀ : ∀ j, 0 < v₀ j)
    {ε γ δ : ℝ} (hn : 2 ≤ Fintype.card ι) (hε : 0 < ε)
    (hγ_eq : γ = ε / (4 * Real.log (Fintype.card ι)))
    (hδ_eq : δ = ε / (8 * linftyNormMat C)) :
    ∃ k ≤ Nat.ceil (128 * (linftyNormMat C) ^ 2 * Real.log (Fintype.card ι) / ε ^ 2) + 2,
      IsTransportPlan a b (roundMatrix (sinkhornPlanAt (gibbsKernel C γ) a b u₀ v₀ k) a b) ∧
      matInner C (roundMatrix (sinkhornPlanAt (gibbsKernel C γ) a b u₀ v₀ k) a b) ≤
        matInner C Pstar + ε ∧
      k * (Fintype.card ι) ^ 2 ≤
        (Nat.ceil (128 * (linftyNormMat C) ^ 2 * Real.log (Fintype.card ι) / ε ^ 2) + 2) *
          (Fintype.card ι) ^ 2 := by
  obtain ⟨k, _, hk_le, hplan, hcost⟩ :=
    sinkhorn_eps_complexity_rect ha hb hC hPstar hu₀ hv₀ hn le_rfl le_rfl le_rfl hCpos hε
      hγ_eq hδ_eq
  exact ⟨k, hk_le, hplan, hcost, Nat.mul_le_mul_right _ hk_le⟩

end LiftingAndComplexity

end Papers.arxiv_2305_14939
