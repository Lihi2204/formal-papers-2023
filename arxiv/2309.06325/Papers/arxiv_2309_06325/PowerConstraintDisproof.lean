module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doseon Kim, Sungyoon Cho, Wonjae Shin,
   Jeonghun Park, Dong Ku Kim, "Distributed Precoding for Satellite-Terrestrial Integrated
   Networks Without Sharing CSIT: A Rate-Splitting Approach", arXiv:2309.06325 (v4),
   https://arxiv.org/abs/2309.06325. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_06325.SignalAndRates

import Mathlib.Tactic.Positivity

/-!
# Problem `P₁` Unit-Sphere Power Constraint Repair and Counterexample (`arXiv:2309.06325v4`)

Sharp radial normalization repair and explicit counterexample for Section III-A (line 614) of
`arXiv:2309.06325v4` (relating to Problem `P₁`, lines 504–506) under standard Lean axioms.

In Section III-A (line 614), the paper claims that enforcing both satellite and terrestrial BS
transmit power constraints with equality (`‖f̄‖² = 1 ∧ ‖v̄‖² = 1`) does not affect optimality of
Problem `P₁` (lines 504–506). Joint radial scaling `(f̄, v̄) ↦ (r f̄, r v̄)` (`r ≥ 1`) preserves
feasibility while monotonically increasing `sumRateLbP1` until at least one constraint is active
(`max(‖f̄‖², ‖v̄‖²) = 1`, proved in `sumRateLbP1_exists_max_normSq_eq_one`), whereas enforcing
both equalities simultaneously strictly decreases the optimal value whenever terrestrial BS
interference/error dominates and the satellite common rate is bottlenecked by the satellite link
(`counterexample_p1_equality_constraints_not_optimal`).

## Main declarations

- `sumRateLbP1_exists_max_normSq_eq_one`: sharp radial repair showing every feasible nonzero
  precoder tuple `(f_c, f_p, v)` is dominated by a feasible tuple `(f_c', f_p', v')` attaining
  `max(‖f̄'‖², ‖v̄'‖²) = 1`.
- `counterexample_p1_equality_constraints_not_optimal`: explicit standard-Lean-axioms
  counterexample on `K_s = 1, K_t = 1, M = Fin 1, N = Fin 1` where `(f_c0, f_p0, v0)` with
  `‖f̄₀‖² = 1` and `‖v̄₀‖² = 81/100 ≤ 1` achieves `log₂(81829/8110)`, strictly exceeding
  `log₂(91100/9101)` which upper-bounds every `(f_c, f_p, v)` with `‖f̄‖² = 1` and `‖v̄‖² = 1`.

## Source correspondence

- `main.tex` (`arXiv:2309.06325v4`), Section II-D.2 (Eq. (24), lines 504–506) and Section III-A
  (line 614).
-/

public section

namespace Papers.arxiv_2309_06325

open Finset Matrix
open scoped ComplexOrder

private lemma normSqVec_stackPrecoderSat_real_smul {M : Type*} [Fintype M] {K_s : ℕ} (r : ℝ)
    (f_c : M → ℂ) (f_p : Fin K_s → M → ℂ) :
    normSqVec (stackPrecoderSat ((r : ℂ) • f_c) (fun i ↦ (r : ℂ) • f_p i)) =
      r ^ 2 * normSqVec (stackPrecoderSat f_c f_p) := by
  simp only [normSqVec_stackPrecoderSat, normSqVec_smul, Complex.normSq_ofReal, ← sq,
    ← Finset.mul_sum, ← mul_add]

private lemma normSqVec_stackPrecoderBs_real_smul {N : Type*} [Fintype N] {K_t : ℕ} (r : ℝ)
    (v : Fin K_t → N → ℂ) :
    normSqVec (stackPrecoderBs (fun j ↦ (r : ℂ) • v j)) =
      r ^ 2 * normSqVec (stackPrecoderBs v) := by
  simp only [normSqVec_stackPrecoderBs, normSqVec_smul, Complex.normSq_ofReal, ← sq,
    ← Finset.mul_sum]

/-- Sharp radial normalization repair for Problem `P₁` (Section III-A, line 614): given standing
positivity and PSD covariance hypotheses and any feasible nonzero precoders `(f_c, f_p, v)` with
`‖f̄‖² ≤ 1`, `‖v̄‖² ≤ 1`, and `0 < max(‖f̄‖², ‖v̄‖²)`, joint radial scaling by
`r = (√max(‖f̄‖², ‖v̄‖²))⁻¹ ≥ 1` produces feasible precoders `(f_c', f_p', v')` attaining
`max(‖f̄'‖², ‖v̄'‖²) = 1` with `sumRateLbP1 ... f_c f_p v ≤ sumRateLbP1 ... f_c' f_p' v'`. -/
theorem sumRateLbP1_exists_max_normSq_eq_one {M N : Type*} [Fintype M] [Fintype N] {K_s K_t : ℕ}
    (K_t_int : Finset (Fin K_t))
    (hDec : (commonDecoderFinset (K_s := K_s) K_t_int).Nonempty)
    {P_s P_t σ_sq : ℝ} (hPs : 0 < P_s) (hPt : 0 < P_t) (hσ : 0 < σ_sq)
    (g_hat : Fin K_s → M → ℂ) {Ψ_sat : Fin K_s → Matrix M M ℂ}
    (hΨ : ∀ u, (Ψ_sat u).PosSemidef)
    (z_hat : Fin K_t → M → ℂ) {Φ_sat : Fin K_t → Matrix M M ℂ}
    (hΦ_sat : ∀ k, (Φ_sat k).PosSemidef)
    (h_hat : Fin K_t → N → ℂ) {Φ_bs : Fin K_t → Matrix N N ℂ}
    (hΦ_bs : ∀ k, (Φ_bs k).PosSemidef)
    (f_c : M → ℂ) (f_p : Fin K_s → M → ℂ) (v : Fin K_t → N → ℂ)
    (hf_le : normSqVec (stackPrecoderSat f_c f_p) ≤ 1)
    (hv_le : normSqVec (stackPrecoderBs v) ≤ 1)
    (hmax_pos : 0 < max (normSqVec (stackPrecoderSat f_c f_p)) (normSqVec (stackPrecoderBs v))) :
    ∃ (f_c' : M → ℂ) (f_p' : Fin K_s → M → ℂ) (v' : Fin K_t → N → ℂ),
      normSqVec (stackPrecoderSat f_c' f_p') ≤ 1 ∧
      normSqVec (stackPrecoderBs v') ≤ 1 ∧
      max (normSqVec (stackPrecoderSat f_c' f_p')) (normSqVec (stackPrecoderBs v')) = 1 ∧
      sumRateLbP1 K_t_int hDec P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat h_hat Φ_bs f_c f_p v ≤
        sumRateLbP1 K_t_int hDec P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat h_hat Φ_bs f_c' f_p' v' := by
  set m : ℝ := max (normSqVec (stackPrecoderSat f_c f_p)) (normSqVec (stackPrecoderBs v))
  have hm_le : m ≤ 1 := max_le hf_le hv_le
  have hsqrt_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hmax_pos
  have hsqrt_le : Real.sqrt m ≤ 1 := Real.sqrt_le_one.mpr hm_le
  set r : ℝ := (Real.sqrt m)⁻¹
  have hr : 1 ≤ r := (one_le_inv₀ hsqrt_pos).mpr hsqrt_le
  have hr2 : r ^ 2 = m⁻¹ := by rw [inv_pow, Real.sq_sqrt hmax_pos.le]
  have hm_inv_nonneg : 0 ≤ m⁻¹ := inv_nonneg.mpr hmax_pos.le
  refine ⟨(r : ℂ) • f_c, fun i ↦ (r : ℂ) • f_p i, fun j ↦ (r : ℂ) • v j, ?_, ?_, ?_, ?_⟩
  · rw [normSqVec_stackPrecoderSat_real_smul, hr2]
    calc m⁻¹ * normSqVec (stackPrecoderSat f_c f_p)
        ≤ m⁻¹ * m := mul_le_mul_of_nonneg_left (le_max_left _ _) hm_inv_nonneg
      _ = 1 := inv_mul_cancel₀ hmax_pos.ne'
  · rw [normSqVec_stackPrecoderBs_real_smul, hr2]
    calc m⁻¹ * normSqVec (stackPrecoderBs v)
        ≤ m⁻¹ * m := mul_le_mul_of_nonneg_left (le_max_right _ _) hm_inv_nonneg
      _ = 1 := inv_mul_cancel₀ hmax_pos.ne'
  · rw [normSqVec_stackPrecoderSat_real_smul, normSqVec_stackPrecoderBs_real_smul, hr2,
      ← mul_max_of_nonneg _ _ hm_inv_nonneg]
    exact inv_mul_cancel₀ hmax_pos.ne'
  · exact sumRateLbP1_mono_joint_scale K_t_int hDec hr hPs hPt hσ g_hat hΨ z_hat hΦ_sat h_hat hΦ_bs
      f_c f_p v

private lemma inf'_commonDecoderFinset_fin1
    (hDec : (commonDecoderFinset (K_s := 1) ({0} : Finset (Fin 1))).Nonempty)
    (F : Fin 1 ⊕ Fin 1 → ℝ) :
    (commonDecoderFinset (K_s := 1) ({0} : Finset (Fin 1))).inf' hDec F =
      min (F (Sum.inl 0)) (F (Sum.inr 0)) := by
  refine le_antisymm (le_min ?_ ?_) (Finset.le_inf' hDec _ fun x hx ↦ ?_)
  · exact Finset.inf'_le _ (by simp [commonDecoderFinset_def])
  · exact Finset.inf'_le _ (by simp [commonDecoderFinset_def])
  · rcases x with k | u <;> obtain rfl := Fin.eq_zero ‹_›
    · exact min_le_left _ _
    · exact min_le_right _ _

private lemma norm_sq_dot_const_fin1 (c : ℂ) (x : Fin 1 → ℂ) :
    ‖star (fun _ : Fin 1 ↦ c) ⬝ᵥ x‖ ^ 2 = ‖c‖ ^ 2 * ‖x 0‖ ^ 2 := by
  simp only [dotProduct, Fin.sum_univ_one, Pi.star_apply, norm_mul, norm_star, mul_pow]

private lemma quadForm_smul_one_fin1 (r : ℝ) (x : Fin 1 → ℂ) :
    hermitianQuadForm ((r : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) x = r * ‖x 0‖ ^ 2 := by
  rw [hermitianQuadForm_ofReal_smul, hermitianQuadForm_one, normSqVec_def, Fin.sum_univ_one]

private lemma rateCommonTuLb_fin1_eval (f_c : Fin 1 → ℂ) (f_p : Fin 1 → Fin 1 → ℂ)
    (v : Fin 1 → Fin 1 → ℂ) :
    rateCommonTuLb 1 1 1 (fun _ : Fin 1 ↦ (3 : ℂ)) ((1000 : ℂ) • 1)
        (fun _ : Fin 1 ↦ (90 : ℂ)) 0 f_c f_p v =
      Real.logb 2 (1 + 8100 * ‖f_c 0‖ ^ 2 /
        (1009 * ‖v 0 0‖ ^ 2 + 8100 * ‖f_p 0 0‖ ^ 2 + 1)) := by
  rw [rateCommonTuLb_def, Fin.sum_univ_one, Fin.sum_univ_one,
    show ((1000 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) = ((1000 : ℝ) : ℂ) • 1 from rfl,
    quadForm_smul_one_fin1, norm_sq_dot_const_fin1, norm_sq_dot_const_fin1,
    norm_sq_dot_const_fin1]
  simp_rw [hermitianQuadForm_zero]
  have h3 : ‖(3 : ℂ)‖ ^ 2 = 9 := by norm_num
  have h90 : ‖(90 : ℂ)‖ ^ 2 = 8100 := by norm_num
  rw [h3, h90]
  ring_nf

private lemma rateCommonSuLb_fin1_eval (f_c : Fin 1 → ℂ) (f_p : Fin 1 → Fin 1 → ℂ) :
    rateCommonSuLb 1 1 (fun _ : Fin 1 ↦ (3 : ℂ)) 0 f_c f_p =
      Real.logb 2 (1 + 9 * ‖f_c 0‖ ^ 2 / (9 * ‖f_p 0 0‖ ^ 2 + 1)) := by
  rw [rateCommonSuLb_def, Fin.sum_univ_one, norm_sq_dot_const_fin1, norm_sq_dot_const_fin1]
  simp_rw [hermitianQuadForm_zero]
  have h3 : ‖(3 : ℂ)‖ ^ 2 = 9 := by norm_num
  rw [h3]
  ring_nf

private lemma ratePrivateSuLb_fin1_eval (f_p : Fin 1 → Fin 1 → ℂ) :
    ratePrivateSuLb 1 1 (fun _ : Fin 1 ↦ (3 : ℂ)) 0 f_p 0 =
      Real.logb 2 (1 + 9 * ‖f_p 0 0‖ ^ 2) := by
  rw [ratePrivateSuLb_def, show Finset.univ.erase (0 : Fin 1) = ∅ by decide, Finset.sum_empty,
    hermitianQuadForm_zero, norm_sq_dot_const_fin1]
  have h3 : ‖(3 : ℂ)‖ ^ 2 = 9 := by norm_num
  rw [h3]
  ring_nf

private lemma ratePrivateTuLb_fin1_eval (f_p : Fin 1 → Fin 1 → ℂ) (v : Fin 1 → Fin 1 → ℂ) :
    ratePrivateTuLb 1 1 1 (fun _ : Fin 1 ↦ (3 : ℂ)) ((1000 : ℂ) • 1)
        (fun _ : Fin 1 ↦ (90 : ℂ)) 0 f_p v 0 =
      Real.logb 2 (1 + 9 * ‖v 0 0‖ ^ 2 /
        (8100 * ‖f_p 0 0‖ ^ 2 + 1000 * ‖v 0 0‖ ^ 2 + 1)) := by
  rw [ratePrivateTuLb_def, show Finset.univ.erase (0 : Fin 1) = ∅ by decide, Finset.sum_empty,
    Fin.sum_univ_one,
    show ((1000 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) = ((1000 : ℝ) : ℂ) • 1 from rfl,
    quadForm_smul_one_fin1, norm_sq_dot_const_fin1, norm_sq_dot_const_fin1]
  simp_rw [hermitianQuadForm_zero]
  have h3 : ‖(3 : ℂ)‖ ^ 2 = 9 := by norm_num
  have h90 : ‖(90 : ℂ)‖ ^ 2 = 8100 := by norm_num
  rw [h3, h90]
  ring_nf

/-- Counterexample refuting `main.tex:614` (on Problem `P₁`, constraints at lines 505–506):
enforcing simultaneous equality `‖f̄‖² = 1 ∧ ‖v̄‖² = 1` does not preserve Problem `P₁`
optimality. On `K_s = 1`, `K_t = 1`, `K_t^{int} = {0}`, `M = Fin 1`, `N = Fin 1`,
`P_s = P_t = σ² = 1`, `g_hat = 3`, `z_hat = 90`, `h_hat = 3`, `Ψ_sat = 0`, `Φ_sat = 0`,
`Φ_bs = 1000 • 1`, the feasible precoder tuple `f_c0 = 1`, `f_p0 = 0`, `v0 = 9/10` satisfies
`‖f̄₀‖² = 1` and `‖v̄₀‖² = 81/100 ≤ 1` and achieves `sumRateLbP1 = log₂(81829/8110)`, strictly
greater than `log₂(91100/9101)` which upper-bounds every `(f_c, f_p, v)` satisfying
`‖f̄‖² = 1` and `‖v̄‖² = 1`. -/
theorem counterexample_p1_equality_constraints_not_optimal :
    let K_t_int : Finset (Fin 1) := {0};
    let hDec : (commonDecoderFinset (K_s := 1) K_t_int).Nonempty :=
      ⟨Sum.inl 0, (commonDecoderFinset_def K_t_int).symm ▸
        Finset.mem_union_left _ (Finset.mem_map.mpr ⟨0, Finset.mem_singleton_self 0, rfl⟩)⟩;
    let P_s : ℝ := 1;
    let P_t : ℝ := 1;
    let σ_sq : ℝ := 1;
    let g_hat : Fin 1 → Fin 1 → ℂ := fun _ _ ↦ 3;
    let z_hat : Fin 1 → Fin 1 → ℂ := fun _ _ ↦ 90;
    let h_hat : Fin 1 → Fin 1 → ℂ := fun _ _ ↦ 3;
    let Ψ_sat : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := 0;
    let Φ_sat : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := 0;
    let Φ_bs : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ (1000 : ℂ) • 1;
    let f_c0 : Fin 1 → ℂ := fun _ ↦ 1;
    let f_p0 : Fin 1 → Fin 1 → ℂ := 0;
    let v0 : Fin 1 → Fin 1 → ℂ := fun _ ↦ 9 / 10;
    normSqVec (stackPrecoderSat f_c0 f_p0) = 1 ∧
      normSqVec (stackPrecoderBs v0) ≤ 1 ∧
      ∀ (f_c : Fin 1 → ℂ) (f_p : Fin 1 → Fin 1 → ℂ) (v : Fin 1 → Fin 1 → ℂ),
        normSqVec (stackPrecoderSat f_c f_p) = 1 →
        normSqVec (stackPrecoderBs v) = 1 →
        sumRateLbP1 K_t_int hDec P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat h_hat Φ_bs f_c f_p v <
          sumRateLbP1 K_t_int hDec P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat h_hat Φ_bs
            f_c0 f_p0 v0 := by
  intro K_t_int hDec P_s P_t σ_sq g_hat z_hat h_hat Ψ_sat Φ_sat Φ_bs f_c0 f_p0 v0
  have hf0 : normSqVec (stackPrecoderSat f_c0 f_p0) = 1 := by
    rw [normSqVec_stackPrecoderSat]
    simp [f_c0, f_p0, normSqVec_def]
  have hv0 : normSqVec (stackPrecoderBs v0) ≤ 1 := by
    rw [normSqVec_stackPrecoderBs]
    simp only [v0, normSqVec_def, Fin.sum_univ_one]
    norm_num
  have hval0 :
      sumRateLbP1 K_t_int hDec P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat h_hat Φ_bs f_c0 f_p0 v0 =
        Real.logb 2 (81829 / 8110) := by
    rw [sumRateLbP1_def, inf'_commonDecoderFinset_fin1, Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [Sum.elim_inl, Sum.elim_inr, P_s, P_t, σ_sq, g_hat, z_hat, h_hat, Ψ_sat, Φ_sat,
      Φ_bs, Pi.zero_apply]
    rw [rateCommonTuLb_fin1_eval, rateCommonSuLb_fin1_eval, ratePrivateSuLb_fin1_eval,
      ratePrivateTuLb_fin1_eval]
    have hfc0 : ‖f_c0 0‖ ^ 2 = 1 := by simp [f_c0]
    have hfp0 : ‖f_p0 0 0‖ ^ 2 = 0 := by simp [f_p0]
    have hv0_sq : ‖v0 0 0‖ ^ 2 = 81 / 100 := by
      simp only [v0]; norm_num
    rw [hfc0, hfp0, hv0_sq]
    norm_num
    rw [← Real.logb_mul (by norm_num) (by norm_num)]
    norm_num
  refine ⟨hf0, hv0, fun f_c f_p v hf1 hv1 ↦ ?_⟩
  rw [hval0]
  set a : ℝ := ‖f_c 0‖ ^ 2
  have ha_nonneg : 0 ≤ a := sq_nonneg _
  have hfp_sq : ‖f_p 0 0‖ ^ 2 = 1 - a := by
    rw [normSqVec_stackPrecoderSat, Fin.sum_univ_one, normSqVec_def, normSqVec_def,
      Fin.sum_univ_one, Fin.sum_univ_one] at hf1
    linarith
  have ha_le : a ≤ 1 := by linarith [sq_nonneg ‖f_p 0 0‖]
  have hv_sq : ‖v 0 0‖ ^ 2 = 1 := by
    rw [normSqVec_stackPrecoderBs, Fin.sum_univ_one, normSqVec_def, Fin.sum_univ_one] at hv1
    exact hv1
  have hden1_pos : 0 < 9110 - 8100 * a := by linarith
  have hden2_pos : 0 < 9101 - 8100 * a := by linarith
  have hfac_pos : 0 < 10 - 9 * a := by linarith
  have hle_sum :
      sumRateLbP1 K_t_int hDec P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat h_hat Φ_bs f_c f_p v ≤
        Real.logb 2 (9110 * (10 - 9 * a) / (9101 - 8100 * a)) := by
    have hinf :
        (commonDecoderFinset (K_s := 1) K_t_int).inf' hDec
            (Sum.elim
              (fun k ↦ rateCommonTuLb P_s P_t σ_sq (h_hat k) (Φ_bs k) (z_hat k) (Φ_sat k)
                f_c f_p v)
              (fun u ↦ rateCommonSuLb P_s σ_sq (g_hat u) (Ψ_sat u) f_c f_p)) ≤
          rateCommonTuLb P_s P_t σ_sq (h_hat 0) (Φ_bs 0) (z_hat 0) (Φ_sat 0) f_c f_p v :=
      Finset.inf'_le _ ((commonDecoderFinset_def K_t_int).symm ▸
        Finset.mem_union_left _ (Finset.mem_map.mpr ⟨0, Finset.mem_singleton_self 0, rfl⟩))
    have hsum_le :
        sumRateLbP1 K_t_int hDec P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat h_hat Φ_bs f_c f_p v ≤
          rateCommonTuLb P_s P_t σ_sq (h_hat 0) (Φ_bs 0) (z_hat 0) (Φ_sat 0) f_c f_p v +
            ratePrivateSuLb P_s σ_sq (g_hat 0) (Ψ_sat 0) f_p 0 +
            ratePrivateTuLb P_s P_t σ_sq (h_hat 0) (Φ_bs 0) (z_hat 0) (Φ_sat 0) f_p v 0 := by
      rw [sumRateLbP1_def, Fin.sum_univ_one, Fin.sum_univ_one]
      linarith
    refine hsum_le.trans_eq ?_
    simp only [P_s, P_t, σ_sq, g_hat, z_hat, h_hat, Ψ_sat, Φ_sat, Φ_bs, Pi.zero_apply]
    rw [rateCommonTuLb_fin1_eval, ratePrivateSuLb_fin1_eval, ratePrivateTuLb_fin1_eval, hfp_sq,
      hv_sq]
    have h1 : 1 + 8100 * a / (1009 * 1 + 8100 * (1 - a) + 1) = 9110 / (9110 - 8100 * a) := by
      field_simp
      ring
    have h2 : 1 + 9 * (1 - a) = 10 - 9 * a := by ring
    have h3 : 1 + 9 * 1 / (8100 * (1 - a) + 1000 * 1 + 1) =
        (9110 - 8100 * a) / (9101 - 8100 * a) := by
      field_simp
      ring
    rw [h1, h2, h3, ← Real.logb_mul (by positivity) hfac_pos.ne',
      ← Real.logb_mul (by positivity) (by positivity)]
    congr 1
    field_simp
  have hrat_le : 9110 * (10 - 9 * a) / (9101 - 8100 * a) ≤ 91100 / 9101 := by
    rw [div_le_div_iff₀ hden2_pos (by norm_num)]
    linarith
  have hlog_le :
      Real.logb 2 (9110 * (10 - 9 * a) / (9101 - 8100 * a)) ≤ Real.logb 2 (91100 / 9101) :=
    Real.logb_le_logb_of_le one_lt_two (by positivity) hrat_le
  have hlog_lt : Real.logb 2 (91100 / 9101) < Real.logb 2 (81829 / 8110) :=
    Real.logb_lt_logb one_lt_two (by norm_num) (by norm_num)
  exact lt_of_le_of_lt (hle_sum.trans hlog_le) hlog_lt

end Papers.arxiv_2309_06325
