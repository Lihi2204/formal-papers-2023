/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Migorski, JC. Yao, SD. Zeng, "A class of
   elliptic quasi-variational-hemivariational inequalities with applications", arXiv:2309.04609,
   https://arxiv.org/abs/2309.04609, DOI: https://doi.org/10.1016/j.cam.2022.114871. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_04609.Counterexample

/-!
# Counterexample Theorem for Section 4 Theorem 1 Without `BddAbove (φ '' Q)`

Main theorem `not_exists_isQVHVISol_lp_two_counterexample` completing the `ℓ²(ℕ)` counterexample
constructed in `Papers.arxiv_2309_04609.Counterexample`.

## Main declarations

* `Papers.arxiv_2309_04609.not_exists_isQVHVISol_lp_two_counterexample`.

## Source correspondence

* `main.tex` (`arXiv:2309.04609v1`), Section 4, `Theorem 1`
  (`\label{Theorem1}`, lines 817–832 and 956–967).

## Formalization Notes

* Demonstrates that `Theorem 1` in `arXiv:2309.04609v1` requires the
  additional hypothesis `BddAbove (\varphi '' Q)` (which holds automatically when `closure Q` is
  compact, e.g., `Q = \{0\}` as in Section 5).
-/

@[expose] public section

noncomputable section

open Bornology Filter Function Metric Set Topology
open scoped ENNReal NNReal InnerProductSpace lp

namespace Papers.arxiv_2309_04609

section Counterexample

private lemma not_exists_sol_counterK :
    ¬ ∃ u : LpTwo, IsQVHVISol Set.univ (fun w : LpTwo ↦ innerSL ℝ w)
      (0 : LpTwo →L[ℝ] ℝ) counterPhiSextic
      (0 : ℝ → ℝ) counterK ((4 : ℝ) • innerSL ℝ (eBasis 0)) u := by
  let A₀ : LpTwo → StrongDual ℝ LpTwo := fun u ↦ innerSL ℝ u
  let f₀ : StrongDual ℝ LpTwo := (4 : ℝ) • innerSL ℝ (eBasis 0)
  rintro ⟨u, -, ⟨θ, a, hθ0, hθ1, ha_lo, ha_hi, hu_eq⟩, hvi⟩
  set t : ℝ := ⟪eBasis 0, u⟫_ℝ with ht_def
  set P : LpTwo := counterP t with hP_def
  set ΦP : ℝ := counterPhiSextic P with hΦP_def
  set ΨP : ℝ := counterPhiTail P with hΨP_def
  set R : ℝ := counterScale * (ΨP + counterShift) with hR_def
  clear_value t P ΦP ΨP R
  have hu_eq' : u = a • P + (θ * R) • eBasis 0 := hu_eq
  have hK_mem : ∀ {θ₁ a₁ : ℝ}, 0 ≤ θ₁ → θ₁ ≤ 1 → 1 - (1 / 10 : ℝ) * θ₁ ≤ a₁ → a₁ ≤ 1 →
      a₁ • P + (θ₁ * R) • eBasis 0 ∈ counterK u := by
    intro θ₁ a₁ h1 h2 h3 h4
    refine ⟨θ₁, a₁, h1, h2, h3, h4, ?_⟩
    rw [← ht_def, ← hP_def, ← hΨP_def, ← hR_def]
  have hP_e0 : ⟪eBasis 0, P⟫_ℝ = 0 := by rw [hP_def]; exact inner_e0_counterP t
  have hP_e0' : ⟪P, eBasis 0⟫_ℝ = 0 := by rw [real_inner_comm, hP_e0]
  have ht_eq : t = θ * R := by
    rw [ht_def, hu_eq', inner_add_right, real_inner_smul_right,
      real_inner_smul_right, hP_e0, inner_eBasis_eBasis]
    simp
  have hΨP_nn : 0 ≤ ΨP := by rw [hΨP_def]; exact counterPhiTail_nonneg P
  have hR_ge : counterR0 ≤ R := by
    rw [hR_def, ← counterScale_mul_counterShift]
    exact mul_le_mul_of_nonneg_left (by linarith only [hΨP_nn]) counterScale_pos.le
  have hR_pos : 0 < R := lt_of_lt_of_le counterR0_pos hR_ge
  have ht0 : 0 ≤ t := by rw [ht_eq]; exact mul_nonneg hθ0 hR_pos.le
  have hcoord_slice : ∀ (c d : ℝ) (m : ℕ),
      ((c • P + d • eBasis 0 : LpTwo) : ℕ → ℝ) (m + 1) =
        ((c • P : LpTwo) : ℕ → ℝ) (m + 1) := fun c d m ↦ by
    simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      eBasis_apply]
    have h0 : (if 0 = m + 1 then (1 : ℝ) else 0) = 0 := ite_eq_right (by omega)
    rw [h0]; ring
  have hu_slice : ∀ c d : ℝ,
      counterPhiSextic (c • P + d • eBasis 0) = counterPhiSextic (c • P) :=
    fun c d ↦ by simp only [counterPhiSextic_def, counterSexticTerm_def, hcoord_slice c d]
  have ha_ge_nine_tenths : (9 / 10 : ℝ) ≤ a := by linarith only [ha_lo, hθ1]
  have ha_nonneg : 0 ≤ a := by linarith only [ha_ge_nine_tenths]
  rcases lt_or_ge t 4 with ht_lt4 | ht_ge4
  · -- Case 1 (`t < 4`): test `z_up = a • P + R • eBasis 0` (`θ₁ = 1, a₁ = a`)
    have hzup_mem : a • P + R • eBasis 0 ∈ counterK u := by
      simpa only [one_mul] using
        hK_mem (θ₁ := 1) (a₁ := a) zero_le_one le_rfl (by linarith only [ha_ge_nine_tenths]) ha_hi
    have htest_up := hvi (a • P + R • eBasis 0) hzup_mem
    dsimp only [A₀, f₀] at htest_up
    simp only [sub_apply, innerSL_apply_apply, smul_apply, smul_eq_mul,
      TauCeti.clarkeDirDeriv_zero_left, add_zero] at htest_up
    have hzup_sub : a • P + R • eBasis 0 - u = ((1 - θ) * R) • eBasis 0 := by
      rw [hu_eq']; module
    have hinner_up : ⟪u, a • P + R • eBasis 0 - u⟫_ℝ = t * (1 - θ) * R := by
      rw [hzup_sub, hu_eq', ht_eq]
      simp only [inner_add_left, real_inner_smul_left, real_inner_smul_right,
        hP_e0', inner_eBasis_eBasis]
      simp; ring
    have hf_up : ⟪eBasis 0, a • P + R • eBasis 0 - u⟫_ℝ = (1 - θ) * R := by
      rw [hzup_sub, real_inner_smul_right, inner_eBasis_eBasis]; simp
    have hθ_lt_half : θ < 1 / 2 := by
      rw [counterR0_def] at hR_ge
      have h1 : θ * 1000 ≤ θ * R := mul_le_mul_of_nonneg_left
        (le_trans (by norm_num) hR_ge) hθ0
      linarith only [h1, ht_eq, ht_lt4]
    have hstep_pos : 0 < (1 - θ) * R := mul_pos (by linarith only [hθ_lt_half]) hR_pos
    have hneg : (t - 4) * ((1 - θ) * R) < 0 :=
      mul_neg_of_neg_of_pos (by linarith only [ht_lt4]) hstep_pos
    rw [hinner_up, hf_up, hu_eq', hu_slice, hu_slice] at htest_up
    have hring : t * (1 - θ) * R - 4 * ((1 - θ) * R) = (t - 4) * ((1 - θ) * R) := by ring
    linarith only [htest_up, hring, hneg]
  · -- Case 2 (`4 ≤ t`): test `z₂ = (9 / 10 : ℝ) • P + R • eBasis 0` (`θ₁ = 1, a₁ = 9 / 10`)
    have h1a_le : 1 - a ≤ (1 / 10 : ℝ) * θ := by linarith only [ha_lo]
    have hz2_mem : (9 / 10 : ℝ) • P + R • eBasis 0 ∈ counterK u := by
      simpa only [one_mul] using
        hK_mem (θ₁ := 1) (a₁ := 9 / 10) zero_le_one le_rfl (by norm_num) (by norm_num)
    have htest2 := hvi ((9 / 10 : ℝ) • P + R • eBasis 0) hz2_mem
    dsimp only [A₀, f₀] at htest2
    simp only [sub_apply, innerSL_apply_apply, smul_apply, smul_eq_mul,
      TauCeti.clarkeDirDeriv_zero_left, add_zero] at htest2
    have hz2_sub :
        (9 / 10 : ℝ) • P + R • eBasis 0 - u =
          (9 / 10 - a) • P + (R - t) • eBasis 0 := by
      rw [hu_eq', ht_eq]; module
    have hinner2 :
        ⟪u, (9 / 10 : ℝ) • P + R • eBasis 0 - u⟫_ℝ =
          a * (9 / 10 - a) * ‖P‖ ^ 2 + t * (R - t) := by
      rw [hz2_sub, hu_eq', ht_eq]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_self_eq_norm_sq, hP_e0, hP_e0', norm_eBasis]
      simp; ring
    have hf2 : ⟪eBasis 0, (9 / 10 : ℝ) • P + R • eBasis 0 - u⟫_ℝ = R - t := by
      rw [hz2_sub, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        hP_e0, inner_eBasis_eBasis]; simp
    have hquad2_le : a * (9 / 10 - a) * ‖P‖ ^ 2 ≤ 0 := by
      have h1 : a * (9 / 10 - a) ≤ 0 := by nlinarith only [ha_ge_nine_tenths]
      have h2 : 0 ≤ ‖P‖ ^ 2 := sq_nonneg _
      nlinarith only [h1, h2]
    have hΨ_le : ΨP ≤ 288 * counterWeight * t ^ 2 := by
      rw [hΨP_def, hP_def]; exact counterPhiTail_counterP_le_of_four_le ht_ge4
    have hR_le : R ≤ 288 * (counterScale * counterWeight) * t ^ 2 + counterR0 := by
      rw [hR_def, ← counterScale_mul_counterShift]
      have h1 : counterScale * (ΨP + counterShift) ≤
          counterScale * (288 * counterWeight * t ^ 2 + counterShift) :=
        mul_le_mul_of_nonneg_left (by linarith only [hΨ_le]) counterScale_pos.le
      linarith only [h1]
    have hlin2_le : t * (R - t) - 4 * (R - t) ≤
        288 * (counterScale * counterWeight) * t ^ 3 + counterR0 * t := by
      have h1 : 0 ≤ R - t := by
        rw [ht_eq]
        exact sub_nonneg.2 (mul_le_of_le_one_left hR_pos.le hθ1)
      have h2 : t * (R - t) - 4 * (R - t) ≤ t * R := by nlinarith only [ht_ge4, h1]
      have h3 : t * R ≤ t * (288 * (counterScale * counterWeight) * t ^ 2 + counterR0) :=
        mul_le_mul_of_nonneg_left hR_le ht0
      have hring : t * (288 * (counterScale * counterWeight) * t ^ 2 + counterR0) =
          288 * (counterScale * counterWeight) * t ^ 3 + counterR0 * t := by ring
      linarith only [h2, h3, hring]
    have hnine_tenths_le :
        counterPhiSextic ((9 / 10 : ℝ) • P) ≤ ΦP - (8 / 10 : ℝ) * counterR0 * t ^ 6 := by
      rw [hΦP_def, hP_def]
      linarith only [counterPhiSextic_counterP_sub_nine_tenths_ge ht_ge4]
    have hΦP_nn : 0 ≤ ΦP := by rw [hΦP_def]; exact counterPhiSextic_nonneg P
    have hΦP_le : ΦP ≤ 73728 * counterR0 * t ^ 6 := by
      rw [hΦP_def, hP_def]; exact counterPhiSextic_counterP_le_of_four_le ht_ge4
    have hθ_mul_t_sq : (counterScale * counterWeight) * (θ * t ^ 2) ≤ t := by
      have hsq : counterWeight * t ^ 2 ≤ ΨP + counterShift := by
        rw [hΨP_def, hP_def]; exact counterWeight_mul_sq_le_counterPhiTail_add_shift ht_ge4
      calc (counterScale * counterWeight) * (θ * t ^ 2)
          = θ * (counterScale * (counterWeight * t ^ 2)) := by ring
        _ ≤ θ * (counterScale * (ΨP + counterShift)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hsq counterScale_pos.le) hθ0
        _ = θ * R := by rw [← hR_def]
        _ = t := ht_eq.symm
    have hθ_mul_t : θ * t ≤ (1 / 10000000000000000000000000 : ℝ) := by
      have hinv : (1 / 10000000000000000000000000 : ℝ) * (counterScale * counterWeight) = 1 := by
        rw [counterScale_def, counterWeight_def]; norm_num
      have h1 : θ * t ^ 2 ≤ (1 / 10000000000000000000000000 : ℝ) * t := by
        calc θ * t ^ 2
            = ((1 / 10000000000000000000000000 : ℝ) *
                (counterScale * counterWeight)) * (θ * t ^ 2) := by
              rw [hinv, one_mul]
          _ = (1 / 10000000000000000000000000 : ℝ) *
                ((counterScale * counterWeight) * (θ * t ^ 2)) := by
              ring
          _ ≤ (1 / 10000000000000000000000000 : ℝ) * t :=
              mul_le_mul_of_nonneg_left hθ_mul_t_sq (by norm_num)
      nlinarith only [h1, ht_ge4, hθ0]
    have hΦ_diff :
        ΦP - counterPhiSextic (a • P) ≤
          (128 / 10 : ℝ) *
            ((1 / 10000000000000000000000000 : ℝ) * (73728 * counterR0 * t ^ 5)) := by
      have h1 : ΦP - counterPhiSextic (a • P) ≤ 128 * (1 - a) * ΦP := by
        rw [hΦP_def, hP_def]; exact counterPhiSextic_sub_smul_counterP_le ht_ge4 ha_nonneg ha_hi
      have h2 : 128 * (1 - a) ≤ (128 / 10 : ℝ) * θ := by linarith only [h1a_le]
      have h3 : θ * ΦP ≤ (1 / 10000000000000000000000000 : ℝ) * (73728 * counterR0 * t ^ 5) := by
        have hpos5 : 0 ≤ 73728 * counterR0 * t ^ 5 :=
          mul_nonneg (mul_nonneg (by norm_num) counterR0_pos.le) (pow_nonneg ht0 5)
        calc θ * ΦP ≤ θ * (73728 * counterR0 * t ^ 6) := mul_le_mul_of_nonneg_left hΦP_le hθ0
          _ = (θ * t) * (73728 * counterR0 * t ^ 5) := by ring
          _ ≤ (1 / 10000000000000000000000000 : ℝ) * (73728 * counterR0 * t ^ 5) :=
              mul_le_mul_of_nonneg_right hθ_mul_t hpos5
      calc ΦP - counterPhiSextic (a • P)
          ≤ (128 * (1 - a)) * ΦP := h1
        _ ≤ ((128 / 10 : ℝ) * θ) * ΦP := mul_le_mul_of_nonneg_right h2 hΦP_nn
        _ = (128 / 10 : ℝ) * (θ * ΦP) := by ring
        _ ≤ (128 / 10 : ℝ) * ((1 / 10000000000000000000000000 : ℝ) * (73728 * counterR0 * t ^ 5)) :=
            mul_le_mul_of_nonneg_left h3 (by norm_num)
    have ht5_le : 4 * t ^ 5 ≤ t ^ 6 := by
      calc 4 * t ^ 5 ≤ t * t ^ 5 := mul_le_mul_of_nonneg_right ht_ge4 (by positivity)
        _ = t ^ 6 := by ring
    have ht3_le : 64 * t ^ 3 ≤ t ^ 6 := by
      have ht3 : 64 ≤ t ^ 3 := by
        have h := pow_le_pow_left₀ (by norm_num) ht_ge4 3
        norm_num at h
        exact h
      calc 64 * t ^ 3 ≤ t ^ 3 * t ^ 3 := mul_le_mul_of_nonneg_right ht3 (by positivity)
        _ = t ^ 6 := by ring
    have ht1_le : 1024 * t ≤ t ^ 6 := by
      have ht5 : 1024 ≤ t ^ 5 := by
        have h := pow_le_pow_left₀ (by norm_num) ht_ge4 5
        norm_num at h
        exact h
      calc 1024 * t ≤ t ^ 5 * t := mul_le_mul_of_nonneg_right ht5 (by positivity)
        _ = t ^ 6 := by ring
    rw [hinner2, hf2, hu_eq', hu_slice, hu_slice] at htest2
    rw [counterScale_def, counterWeight_def, counterR0_def] at hlin2_le
    rw [counterR0_def] at hnine_tenths_le hΦ_diff
    norm_num at htest2 hlin2_le hnine_tenths_le hΦ_diff
    ring_nf at htest2 hquad2_le hlin2_le hnine_tenths_le hΦ_diff
    have ht6_pos : 0 < t ^ 6 := by positivity
    linarith only [htest2, hquad2_le, hlin2_le, hnine_tenths_le, hΦ_diff,
      ht5_le, ht3_le, ht1_le, ht6_pos]

/-- **Counterexample in `V = ℓ²(ℕ)` showing `Theorem 1` requires `BddAbove (φ '' Q)`**:
there exist `A`, `φ`, `K`, and `f` on `V = ℓ²(ℕ)` satisfying every literal hypothesis
`H(A)`, `H(C)`, `H(j)`, `H(K)`, `H(M)`, `H(\varphi)`, `H(f)`, and `(H_0)` of `Theorem 1`, yet no
solution exists. -/
theorem not_exists_isQVHVISol_lp_two_counterexample :
    ∃ (A : lp (fun _ : ℕ ↦ ℝ) 2 → StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
      (φ : lp (fun _ : ℕ ↦ ℝ) 2 → ℝ)
      (K : lp (fun _ : ℕ ↦ ℝ) 2 → Set (lp (fun _ : ℕ ↦ ℝ) 2))
      (f : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)),
      let C : Set (lp (fun _ : ℕ ↦ ℝ) 2) := Set.univ
      let M : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] ℝ := 0
      let j : ℝ → ℝ := 0
      let Q : Set (lp (fun _ : ℕ ↦ ℝ) 2) := Metric.closedBall 0 1
      (Surjective (NormedSpace.inclusionInDoubleDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2))) ∧
        (Surjective (NormedSpace.inclusionInDoubleDual ℝ ℝ)) ∧
        (C.Nonempty ∧ IsClosed C ∧ Convex ℝ C) ∧
        (Variational.IsPseudomonotoneDualOp A ∧ Variational.IsStronglyMonotoneDualOp 1 A) ∧
        (IsCompactOperator M) ∧
        (ConvexOn ℝ Set.univ φ ∧ LowerSemicontinuous φ) ∧
        (LocallyLipschitz j ∧ ∀ x : ℝ, ∀ ζ ∈ TauCeti.clarkeSubdiff j x, ‖ζ‖ ≤ 0 + 0 * ‖x‖) ∧
        ((∀ u ∈ C, K u ⊆ C) ∧ (∀ u ∈ C, (K u).Nonempty) ∧ (∀ u ∈ C, IsClosed (K u)) ∧
          (∀ u ∈ C, Convex ℝ (K u)) ∧
          (∀ {v : ℕ → lp (fun _ : ℕ ↦ ℝ) 2} {v₀ : lp (fun _ : ℕ ↦ ℝ) 2},
            (∀ n, v n ∈ C) → v₀ ∈ C →
            Tendsto (fun n ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (v n)) atTop
              (𝓝 (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) v₀)) →
              Variational.SetTendstoMosco (fun n ↦ K (v n)) (K v₀)) ∧
          IsBounded Q ∧ (∀ u ∈ C, (K u ∩ Q).Nonempty)) ∧
        ((0 : ℝ) * ‖M‖ ^ 2 < 1) ∧
        ¬ ∃ u : lp (fun _ : ℕ ↦ ℝ) 2, IsQVHVISol C A M φ j K f u := by
  let A₀ : LpTwo → StrongDual ℝ LpTwo := fun u ↦ innerSL ℝ u
  let f₀ : StrongDual ℝ LpTwo := (4 : ℝ) • innerSL ℝ (eBasis 0)
  have hsm : Variational.IsStronglyMonotoneDualOp 1 A₀ :=
    Variational.isStronglyMonotoneDualOp_iff.2 fun u v ↦ by
      simp only [A₀, ← map_sub, innerSL_apply_apply, real_inner_self_eq_norm_sq, one_mul, le_rfl]
  obtain ⟨hK_cl, hK_conv, hK_mosco⟩ := counterK_closed_convex_mosco
  refine ⟨A₀, counterPhiSextic, counterK, f₀, ?_⟩
  intro C M j Q
  refine ⟨TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace,
    TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace,
    ⟨Set.univ_nonempty, isClosed_univ, convex_univ⟩,
    ⟨(hsm.isMonotoneDualOp zero_le_one).isPseudomonotoneDualOp
        (Variational.isHemicontinuousDualOp_iff.2 fun u v w ↦ by dsimp [A₀]; fun_prop)
        (Variational.isBoundedDualOp_iff.2 fun _ hS ↦ by
          obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hS
          refine isBounded_iff_forall_norm_le.2 ⟨R, ?_⟩
          rintro _ ⟨x, hx, rfl⟩
          simpa [A₀, innerSL_apply_norm ℝ x] using hR x hx), hsm⟩,
    isCompactOperator_zero,
    ⟨convexOn_counterPhiSextic, lowerSemicontinuous_counterPhiSextic⟩,
    ⟨(LipschitzWith.const 0).locallyLipschitz, fun x ζ hζ ↦ ?_⟩,
    ⟨fun _ _ _ _ ↦ mem_univ _, fun u _ ↦ ⟨_, mem_counterK_left u⟩,
      fun u _ ↦ hK_cl u, fun u _ ↦ hK_conv u, fun _ _ hv_weak ↦ hK_mosco hv_weak,
      isBounded_closedBall,
      fun u _ ↦ ⟨counterP ⟪eBasis 0, u⟫_ℝ, mem_counterK_left u,
        mem_closedBall_zero_iff.2 ((norm_counterP_le _).trans (by norm_num))⟩⟩,
    by norm_num, not_exists_sol_counterK⟩
  · have h0 : ζ = 0 := ContinuousLinearMap.ext fun y ↦ by
      have hv := hζ y; have hnv := hζ (-y)
      simp only [j, TauCeti.clarkeDirDeriv_zero_left, map_neg] at hv hnv
      change ζ y = 0; linarith
    simp [h0]

end Counterexample

end Papers.arxiv_2309_04609
