module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominic Gold, Koray Karabina, Francis C.
   Motta, "An Algorithm for Persistent Homology Computation Using Homomorphic Encryption",
   arXiv:2307.01923 (v1), https://arxiv.org/abs/2307.01923v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_01923.CheonComparison
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Continuity Impossibilities for Uniform `MaxIdx` and `Comp` Accuracy

This module proves the helper stability lemmas (`compStep_lt_half_of_lt_half`,
`iterate_compStep_lt_half`) and continuity counterexamples showing that uniform `MaxIdx` accuracy
`< 2 ^ (-α)` (`α > 1`) over `[1 / 2, 3 / 2)^n ∩ D^n` (`erratum_maxidx_universal_alpha_gt_one_fails`)
and uniform `Comp` accuracy `< η` (`η ≤ 1 / 2`) over distinct inputs in `[1 / 2, 3 / 2)`
(`compApprox_universal_eta_le_half_fails`) are unsatisfiable for every `(d, d', m, t : ℕ)`.

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2307_01923

public section

noncomputable section

/-- One `compStep` iteration maps `(0, 1 / 2)` into `(0, 1 / 2)` whenever `1 ≤ m`. -/
lemma compStep_lt_half_of_lt_half {d m : ℕ} (hm : 1 ≤ m) {a : ℝ} (ha0 : 0 < a)
    (ha_half : a < 1 / 2) : compStep d m a ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
  have ha1 : a < 1 := by linarith
  have hmem := compStep_mem_Ioo (d := d) hm ⟨ha0, ha1⟩
  refine ⟨hmem.1, ?_⟩
  rw [compStep_apply]
  have hm_ne : m ≠ 0 := Nat.ne_of_gt hm
  have hba : a < 1 - a := by linarith
  have hpow_lt : a ^ m < (1 - a) ^ m := pow_lt_pow_left₀ hba ha0.le hm_ne
  have hS_pos : 0 < a ^ m + (1 - a) ^ m :=
    add_pos (pow_pos ha0 m) (pow_pos (by linarith) m)
  have hI_le : goldschmidtInv (a ^ m + (1 - a) ^ m) d ≤ (a ^ m + (1 - a) ^ m)⁻¹ :=
    goldschmidtInv_le_inv hS_pos d
  have hmul : a ^ m * goldschmidtInv (a ^ m + (1 - a) ^ m) d ≤
      a ^ m / (a ^ m + (1 - a) ^ m) := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hI_le (pow_nonneg ha0.le m)
  have hdiv_lt : a ^ m / (a ^ m + (1 - a) ^ m) < 1 / 2 := by
    rw [div_lt_div_iff₀ hS_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  exact hmul.trans_lt hdiv_lt

/-- Iterating `compStep` preserves the open interval `(0, 1 / 2)` whenever `1 ≤ m`. -/
lemma iterate_compStep_lt_half {d m : ℕ} (hm : 1 ≤ m) {a₀ : ℝ} (ha0 : 0 < a₀)
    (ha_half : a₀ < 1 / 2) (t : ℕ) :
    Nat.iterate (compStep d m) t a₀ ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
  induction t with
  | zero => exact ⟨ha0, ha_half⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact compStep_lt_half_of_lt_half hm ih.1 ih.2

private lemma continuous_goldschmidtInv (d : ℕ) :
    Continuous (fun x : ℝ ↦ goldschmidtInv x d) := by
  simp only [goldschmidtInv_def, goldschmidtStep_def]
  exact continuous_fst.comp (((by fun_prop : Continuous fun p : ℝ × ℝ ↦
    (p.1 * (1 + p.2 ^ 2), p.2 ^ 2)).iterate d).comp (by fun_prop))

private lemma continuous_compApprox (d d' m t : ℕ) :
    Continuous (fun p : ℝ × ℝ ↦ compApprox p.1 p.2 d d' m t) := by
  simp only [compApprox_def, compStep_def]
  exact (((continuous_id.pow m).mul ((continuous_goldschmidtInv d).comp
    (by fun_prop))).iterate t).comp ((continuous_fst.div_const 2).mul
    ((continuous_goldschmidtInv d').comp (by fun_prop)))

private lemma continuous_maxIdxApprox (n d d' m t : ℕ) :
    Continuous (fun v : Fin n → ℝ ↦ maxIdxApprox v d d' m t) := by
  have hnorm {f : (Fin n → ℝ) → Fin n → ℝ} (hf : ∀ i, Continuous (fun x ↦ f x i)) :
      Continuous fun x (i : Fin n) ↦ if (i : ℕ) < n - 1 then f x i
        else 1 - ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < n - 1), f x j :=
    continuous_pi fun i ↦ by
      by_cases hi : (i : ℕ) < n - 1 <;> simp only [hi, ↓reduceIte]
      exacts [hf i, continuous_const.sub (continuous_finsetSum _ fun j _ ↦ hf j)]
  simp only [maxIdxApprox_def, maxIdxInit_def, maxIdxStep_def]
  have hstep : Continuous fun b : Fin n → ℝ ↦
      fun i : Fin n ↦ if (i : ℕ) < n - 1 then
          b i ^ m * goldschmidtInv (∑ j : Fin n, b j ^ m) d
        else 1 - ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < n - 1),
          b j ^ m * goldschmidtInv (∑ j : Fin n, b j ^ m) d :=
    hnorm fun i ↦ Continuous.mul (Continuous.pow (continuous_apply i) m)
      ((continuous_goldschmidtInv d).comp
        (continuous_finsetSum _ fun j _ ↦ Continuous.pow (continuous_apply j) m))
  have hsum_init : Continuous fun x : Fin n → ℝ ↦ ∑ j : Fin n, x j / (n : ℝ) := by fun_prop
  have hinit : Continuous fun x : Fin n → ℝ ↦
      fun i : Fin n ↦ if (i : ℕ) < n - 1 then
          x i / (n : ℝ) * goldschmidtInv (∑ j : Fin n, x j / (n : ℝ)) d'
        else 1 - ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < n - 1),
          x j / (n : ℝ) * goldschmidtInv (∑ j : Fin n, x j / (n : ℝ)) d' :=
    hnorm fun i ↦ Continuous.mul
      (by fun_prop : Continuous fun x : Fin n → ℝ ↦ x i / (n : ℝ))
      ((continuous_goldschmidtInv d').comp hsum_init)
  exact (hstep.iterate t).comp hinit

/-- Even with `2 ≤ n` and `DistinctCoords x`, the universal `MaxIdx` assumption in
`theorem: lowerror`, `lemma:lowerrorexact`, and `lemma:lowerrorapprox` (`main.tex:686-687, 1527,
1546`) is unsatisfiable for every `α > 1` (`2 ^ (-α) < 1 / 2`). -/
theorem erratum_maxidx_universal_alpha_gt_one_fails {n : ℕ} [NeZero n] (hn : 2 ≤ n) {α : ℝ}
    (hα : 1 < α) (d d' m t : ℕ) :
    ¬ (∀ x : Fin n → ℝ, (∀ i, x i ∈ Set.Ico (1 / 2 : ℝ) (3 / 2)) → DistinctCoords x →
      ‖maxIdxApprox x d d' m t - stdBasis (maxidx x)‖ < (2 : ℝ) ^ (-α)) := by
  intro hall
  have hpow_lt : (2 : ℝ) ^ (-α) < 1 / 2 :=
    (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith : -α < -1)).trans_eq (by norm_num)
  let xPert (s : ℝ) : Fin n → ℝ := fun i ↦
    if (i : ℕ) = 0 then 1 + s else if (i : ℕ) = 1 then 1 - s else 1 / 2 + (i : ℝ) / (8 * n)
  let b0 := maxIdxApprox (xPert 0) d d' m t
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.1
    ((continuous_maxIdxApprox n d d' m t).continuousAt (x := xPert 0))
    (1 / 2 - (2 : ℝ) ^ (-α)) (by linarith)
  let ε : ℝ := min (1 / 4) (δ / 2)
  have hε0 : 0 < ε := lt_min (by norm_num) (half_pos hδ_pos)
  have hε4 : |ε| ≤ 1 / 4 := (abs_of_pos hε0).symm ▸ min_le_left _ _
  have hεd : |ε| < δ := (abs_of_pos hε0).symm ▸ (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
  have htail (i : Fin n) : 0 ≤ (i : ℝ) / (8 * n) ∧ (i : ℝ) / (8 * n) < 1 / 8 :=
    ⟨by positivity, (div_lt_iff₀ (by positivity)).2
      (by have : (i : ℝ) < n := Nat.cast_lt.2 i.isLt; linarith)⟩
  have hmem {s : ℝ} (hs : |s| ≤ 1 / 4) (i : Fin n) : xPert s i ∈ Set.Ico (1 / 2 : ℝ) (3 / 2) := by
    have := abs_le.1 hs; have := htail i; dsimp [xPert]; split_ifs <;> constructor <;> linarith
  have hdist {s : ℝ} (hs0 : s ≠ 0) (hs : |s| ≤ 1 / 4) : DistinctCoords (xPert s) :=
    (distinctCoords_iff _).2 fun i j h ↦ by
      have := abs_le.1 hs; have := htail i; have := htail j
      dsimp [xPert] at h
      split_ifs at h
      · exact Fin.ext (by omega)
      · exact absurd (by linarith : s = 0) hs0
      · exfalso; linarith
      · exact absurd (by linarith : s = 0) hs0
      · exact Fin.ext (by omega)
      · exfalso; linarith
      · exfalso; linarith
      · exfalso; linarith
      · exact Fin.ext (Nat.cast_injective (by
          have h8n : (8 * (n : ℝ)) ≠ 0 := by positivity
          have hdiv : (i : ℝ) / (8 * n) = (j : ℝ) / (8 * n) := by linarith
          exact (div_left_inj₀ h8n).mp hdiv))
  have hnear {s : ℝ} (hs : |s| < δ) :
      |maxIdxApprox (xPert s) d d' m t 0 - b0 0| < 1 / 2 - (2 : ℝ) ^ (-α) := by
    refine (norm_le_pi_norm (maxIdxApprox (xPert s) d d' m t - b0) 0).trans_lt (hδ ?_)
    rw [dist_eq_norm, pi_norm_lt_iff hδ_pos]; intro i
    rw [Pi.sub_apply, Real.norm_eq_abs]
    dsimp [xPert]
    split_ifs
    · simpa using hs
    · simpa using hs
    · simpa using hδ_pos
  have hx0 (s : ℝ) : xPert s 0 = 1 + s := by simp [xPert]
  have hx1 (s : ℝ) : xPert s ⟨1, by omega⟩ = 1 - s := by simp [xPert]
  by_cases hb0 : b0 0 ≤ 1 / 2
  · have hm0 : maxidx (xPert ε) = 0 := eq_maxidx_of_forall_lt fun j hj ↦ by
      have := htail j; have := Fin.val_ne_of_ne hj; simp only [Fin.val_zero] at this
      rw [hx0]; dsimp [xPert]
      split_ifs
      · omega
      · linarith
      · linarith
    have h0 := (norm_le_pi_norm (maxIdxApprox (xPert ε) d d' m t -
      stdBasis (maxidx (xPert ε))) 0).trans_lt (hall (xPert ε) (hmem hε4) (hdist hε0.ne' hε4))
    rw [Pi.sub_apply, Real.norm_eq_abs, hm0, stdBasis_self] at h0
    linarith [(abs_lt.1 (hnear hεd)).2, (abs_lt.1 h0).1]
  · have hm1 : maxidx (xPert (-ε)) = ⟨1, by omega⟩ := eq_maxidx_of_forall_lt fun j hj ↦ by
      have := htail j; have hj1 : (j : ℕ) ≠ 1 := fun h ↦ hj (Fin.ext h)
      rw [hx1]; dsimp [xPert]
      split_ifs
      · linarith
      · linarith
    have h0 := (norm_le_pi_norm (maxIdxApprox (xPert (-ε)) d d' m t -
      stdBasis (maxidx (xPert (-ε)))) 0).trans_lt (hall (xPert (-ε))
      (hmem (abs_neg ε ▸ hε4)) (hdist (neg_ne_zero.2 hε0.ne') (abs_neg ε ▸ hε4)))
    rw [Pi.sub_apply, Real.norm_eq_abs, hm1,
      stdBasis_ne (by simp [Fin.ext_iff] : (0 : Fin n) ≠ ⟨1, by omega⟩), sub_zero] at h0
    linarith [(abs_lt.1 (hnear (abs_neg ε ▸ hεd))).1, (abs_lt.1 h0).2]

/-- By continuity of `compApprox` and the jump of `compExact` at `3 / 4`, no `(d, d', m, t : ℕ)`
satisfies uniform error `< η` for `η ≤ 1 / 2` over all distinct `a, b ∈ [1 / 2, 3 / 2)`, motivating
pointwise `hComp` in `lowcomp_error` (`theorem: lowcomp error`, `main.tex:995-1002`). -/
theorem compApprox_universal_eta_le_half_fails {η : ℝ} (hη : η ≤ 1 / 2) (d d' m t : ℕ) :
    ¬ (∀ a b : ℝ, a ∈ Set.Ico (1 / 2 : ℝ) (3 / 2) → b ∈ Set.Ico (1 / 2 : ℝ) (3 / 2) →
      a ≠ b → |compApprox a b d d' m t - compExact a b| < η) := by
  intro hall
  have hmid : compApprox (3 / 4) (3 / 4) d d' m t < 1 / 2 := by
    have herr := goldschmidtInv_error_eq (3 / 4 : ℝ) d'
    have ha0 : (3 / 4 : ℝ) / 2 * goldschmidtInv (3 / 4) d' ∈ Set.Ioo 0 (1 / 2) :=
      ⟨mul_pos (by norm_num) (goldschmidtInv_pos (by norm_num) (by norm_num) d'),
        by linarith [pow_pos (by norm_num : (0 : ℝ) < 1 - 3 / 4) (2 ^ (d' + 1))]⟩
    rw [compApprox_apply, show ((3 / 4 : ℝ) + 3 / 4) / 2 = 3 / 4 by norm_num]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · cases t with
      | zero => exact ha0.2
      | succ k =>
        rw [Function.iterate_succ_apply', compStep_apply]
        have h2 := goldschmidtInv_mul_eq (2 : ℝ) d
        have he : (-1 : ℝ) ^ (2 ^ (d + 1)) = 1 := by rw [pow_succ', pow_mul]; norm_num
        norm_num at h2 ⊢; linarith
    · exact (iterate_compStep_lt_half hm ha0.1 ha0.2 t).2
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.1 (((continuous_compApprox d d' m t).comp
    (by fun_prop : Continuous fun ε : ℝ ↦ (3 / 4 + ε, 3 / 4 - ε))).continuousAt (x := (0 : ℝ)))
    (1 / 2 - compApprox (3 / 4) (3 / 4) d d' m t) (by linarith)
  let ε : ℝ := min (1 / 8) (δ / 2)
  have hε0 : 0 < ε := lt_min (by norm_num) (half_pos hδ_pos)
  have hnear := hδ (x := ε) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε0]
    exact (min_le_right _ _).trans_lt (half_lt_self hδ_pos))
  rw [Real.dist_eq, Function.comp_apply, Function.comp_apply, add_zero, sub_zero] at hnear
  have herr := hall (3 / 4 + ε) (3 / 4 - ε)
    ⟨by linarith [min_le_left (1 / 8) (δ / 2)], by linarith [min_le_left (1 / 8) (δ / 2)]⟩
    ⟨by linarith [min_le_left (1 / 8) (δ / 2)], by linarith⟩ (by linarith)
  rw [compExact_of_lt (by linarith)] at herr
  linarith [(abs_lt.1 hnear).2, (abs_lt.1 herr).1]

end

end

end Papers.arxiv_2307_01923
