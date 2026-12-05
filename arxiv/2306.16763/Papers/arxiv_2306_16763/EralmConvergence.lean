module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yukuan Hu, Mengyu Li, Xin Liu, Cheng Meng,
   "Sampling-based methods for multi-block optimization problems over transport polytopes",
   arXiv:2306.16763, https://arxiv.org/abs/2306.16763, DOI: https://doi.org/10.1090/mcom/3989.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_16763.Algorithms

/-!
# Non-Asymptotic Convergence of ERALM

Multi-block diameter and outer-product entropy constants, optimal constant step size, and the
non-asymptotic per-iteration and average stationarity residual bounds for the entropy-regularized
alternating linearized minimization (ERALM) method, together with a counterexample demonstrating
that the upper bound fails without unit marginal mass.

## Main declarations

* `maxDiamBound`, `maxNegEntropyOuterProd`, `eralmOptimalStepSize`,
  `eralmOptimalStepSize_mem_Ioc`: multi-block diameter bound `d̄`, entropy error bound `h̄`, and
  optimal constant step size `α`.
* `two_mul_nat_mul_two_sqrt_add_one_lt_sq`, `eralm_step_residual_bound`,
  `eralm_average_residual_bound`, `exists_eralm_average_residual_bound`,
  `eralm_counterexample_nonunit_mass`: per-iteration and average stationarity residual bounds for
  ERALM under unit marginal mass, sequence existence, and counterexample without unit marginal
  mass.

## Source correspondence

From `MBOTP-Sampling.tex` (`arXiv:2306.16763`):

* Section 4, Theorem 1 and Appendix A: `maxDiamBound`, `maxNegEntropyOuterProd`,
  `eralmOptimalStepSize`, `eralm_step_residual_bound`, `eralm_average_residual_bound`,
  `exists_eralm_average_residual_bound`, `eralm_counterexample_nonunit_mass`.

## Formalization Notes

* Section 4, Theorem 1 invokes Appendix A, Lemma 1
  (`\label{lemma:entropy error}`, `0 ≤ ⟨W, T'' - T'⟩ ≤ -λ h(a_i b_iᵀ)`) before Assumption 2(ii)
  introduces the normalization `a_iᵀ 1 = b_iᵀ 1 = 1`.
  Without unit marginal mass, `h̄ = -min_i h(a_i b_iᵀ)` can be strictly negative so the upper bound
  fails; see `eralm_counterexample_nonunit_mass`.
-/

@[expose] public section

open Set
open scoped BigOperators InnerProductSpace Matrix RealInnerProductSpace

namespace Papers.arxiv_2306_16763

/-! ### Multi-block diameter and entropy constants and optimal step size -/

section Constants

variable {N : ℕ} {m n : Fin N → ℕ}

/-- Maximum block radius bound `d̄ = max_{i=1}^N d_i`, equal to `0` when `N = 0`. -/
noncomputable def maxDiamBound (a : ∀ i, Fin (m i) → ℝ) (b : ∀ i, Fin (n i) → ℝ) : ℝ :=
  Finset.univ.fold max 0 (fun i : Fin N ↦ diamBound (a i) (b i))

theorem maxDiamBound_def (a : ∀ i, Fin (m i) → ℝ) (b : ∀ i, Fin (n i) → ℝ) :
    maxDiamBound a b = Finset.univ.fold max 0 (fun i : Fin N ↦ diamBound (a i) (b i)) := rfl

/-- Nonnegativity of `maxDiamBound`. -/
theorem maxDiamBound_nonneg (a : ∀ i, Fin (m i) → ℝ) (b : ∀ i, Fin (n i) → ℝ) :
    0 ≤ maxDiamBound a b :=
  maxDiamBound_def a b ▸ (Finset.le_fold_max (0 : ℝ)).2 (Or.inl le_rfl)

/-- Every block `diamBound (a i) (b i)` is bounded by `maxDiamBound a b`. -/
theorem diamBound_le_maxDiamBound (a : ∀ i, Fin (m i) → ℝ) (b : ∀ i, Fin (n i) → ℝ) (i : Fin N) :
    diamBound (a i) (b i) ≤ maxDiamBound a b :=
  maxDiamBound_def a b ▸
    (Finset.le_fold_max (diamBound (a i) (b i))).2 (Or.inr ⟨i, Finset.mem_univ i, le_rfl⟩)

/-- Upper bound characterization for `maxDiamBound`. -/
theorem maxDiamBound_le_iff {a : ∀ i, Fin (m i) → ℝ} {b : ∀ i, Fin (n i) → ℝ} {c : ℝ}
    (hc : 0 ≤ c) :
    maxDiamBound a b ≤ c ↔ ∀ i, diamBound (a i) (b i) ≤ c := by
  rw [maxDiamBound_def, Finset.fold_max_le]; simp [hc]

/-- When `N ≥ 1` and marginals have unit mass, `maxDiamBound a b > 0`. -/
theorem maxDiamBound_pos {a : ∀ i, Fin (m i) → ℝ} {b : ∀ i, Fin (n i) → ℝ}
    (hN : 0 < N) (ha : ∀ i j, 0 ≤ a i j) (hb : ∀ i k, 0 ≤ b i k)
    (ha1 : ∀ i, ∑ j, a i j = 1) (hb1 : ∀ i, ∑ k, b i k = 1) :
    0 < maxDiamBound a b := by
  let i₀ : Fin N := ⟨0, hN⟩
  refine lt_of_lt_of_le ?_ (diamBound_le_maxDiamBound a b i₀)
  have hm_pos : 0 < m i₀ := by
    by_contra hm0
    have hm_eq : m i₀ = 0 := Nat.eq_zero_of_not_pos hm0
    have hsum := ha1 i₀
    have : (∑ j : Fin (m i₀), a i₀ j) = 0 := Finset.sum_eq_zero fun j _ ↦ Fin.elim0 (hm_eq ▸ j)
    linarith
  have hn_pos : 0 < n i₀ := by
    by_contra hn0
    have hn_eq : n i₀ = 0 := Nat.eq_zero_of_not_pos hn0
    have hsum := hb1 i₀
    have : (∑ k : Fin (n i₀), b i₀ k) = 0 := Finset.sum_eq_zero fun k _ ↦ Fin.elim0 (hn_eq ▸ k)
    linarith
  have ha_inf : 0 < ‖a i₀‖ := by
    by_contra hle; push Not at hle
    have h0 : ∀ j, a i₀ j = 0 := fun j ↦
      le_antisymm ((le_abs_self _).trans
        (Real.norm_eq_abs (a i₀ j) ▸ (norm_le_pi_norm (a i₀) j).trans hle)) (ha i₀ j)
    have hsum := ha1 i₀; simp [h0] at hsum
  have hb_inf : 0 < ‖b i₀‖ := by
    by_contra hle; push Not at hle
    have h0 : ∀ k, b i₀ k = 0 := fun k ↦
      le_antisymm ((le_abs_self _).trans
        (Real.norm_eq_abs (b i₀ k) ▸ (norm_le_pi_norm (b i₀) k).trans hle)) (hb i₀ k)
    have hsum := hb1 i₀; simp [h0] at hsum
  rw [diamBound_def, lt_min_iff]
  exact ⟨mul_pos (Real.sqrt_pos.2 (Nat.cast_pos.2 hm_pos)) ha_inf,
    mul_pos (Real.sqrt_pos.2 (Nat.cast_pos.2 hn_pos)) hb_inf⟩

/-- Maximum negated outer-product negative entropy `h̄ = -min_{i=1}^N h(a_i b_iᵀ) =
max_{i=1}^N (-h(a_i b_iᵀ))` when `N ≥ 1` (and `0` when `N = 0`). -/
noncomputable def maxNegEntropyOuterProd (a : ∀ i, Fin (m i) → ℝ) (b : ∀ i, Fin (n i) → ℝ) : ℝ :=
  if hN : 0 < N then
    Finset.univ.fold max (-negEntropy (outerProd (a ⟨0, hN⟩) (b ⟨0, hN⟩)))
      (fun i : Fin N ↦ -negEntropy (outerProd (a i) (b i)))
  else 0

theorem maxNegEntropyOuterProd_def (a : ∀ i, Fin (m i) → ℝ) (b : ∀ i, Fin (n i) → ℝ) :
    maxNegEntropyOuterProd a b =
      if hN : 0 < N then
        Finset.univ.fold max (-negEntropy (outerProd (a ⟨0, hN⟩) (b ⟨0, hN⟩)))
          (fun i : Fin N ↦ -negEntropy (outerProd (a i) (b i)))
      else 0 := rfl

/-- Every block `-negEntropy (outerProd (a i) (b i))` is bounded by `maxNegEntropyOuterProd a b`. -/
theorem neg_negEntropy_outerProd_le (a : ∀ i, Fin (m i) → ℝ) (b : ∀ i, Fin (n i) → ℝ)
    (i : Fin N) :
    -negEntropy (outerProd (a i) (b i)) ≤ maxNegEntropyOuterProd a b := by
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  simp only [maxNegEntropyOuterProd_def, hN, ↓reduceDIte]
  exact (Finset.le_fold_max (-negEntropy (outerProd (a i) (b i)))).2
    (Or.inr ⟨i, Finset.mem_univ i, le_rfl⟩)

/-- Under unit marginal mass, `0 ≤ maxNegEntropyOuterProd a b` for all `N` (and `1 ≤` for
`N ≥ 1`). -/
theorem maxNegEntropyOuterProd_nonneg {a : ∀ i, Fin (m i) → ℝ} {b : ∀ i, Fin (n i) → ℝ}
    (ha : ∀ i j, 0 ≤ a i j) (hb : ∀ i k, 0 ≤ b i k)
    (ha1 : ∀ i, ∑ j, a i j = 1) (hb1 : ∀ i, ∑ k, b i k = 1) :
    0 ≤ maxNegEntropyOuterProd a b := by
  by_cases hN : 0 < N
  · let i₀ : Fin N := ⟨0, hN⟩
    have hmem := outerProd_mem_transportPolytope (ha i₀) (hb i₀) (ha1 i₀) (hb1 i₀)
    linarith [negEntropy_le_neg_one (ha1 i₀) hmem, neg_negEntropy_outerProd_le a b i₀]
  · simp [maxNegEntropyOuterProd_def, hN]

/-- Optimal constant step size `α`:
`(1 / d̄) * √((f(X₀) - f_low) / (2 * L * N * (2 * √N + 1) * t_max))`. -/
noncomputable def eralmOptimalStepSize (a : ∀ i, Fin (m i) → ℝ) (b : ∀ i, Fin (n i) → ℝ)
    (L fInit fLow : ℝ) (tMax : ℕ) : ℝ :=
  (1 / maxDiamBound a b) *
    Real.sqrt ((fInit - fLow) / (2 * L * (N : ℝ) * (2 * Real.sqrt N + 1) * (tMax : ℝ)))

theorem eralmOptimalStepSize_def (a : ∀ i, Fin (m i) → ℝ) (b : ∀ i, Fin (n i) → ℝ)
    (L fInit fLow : ℝ) (tMax : ℕ) :
    eralmOptimalStepSize a b L fInit fLow tMax =
      (1 / maxDiamBound a b) *
        Real.sqrt ((fInit - fLow) /
          (2 * L * (N : ℝ) * (2 * Real.sqrt N + 1) * (tMax : ℝ))) := rfl

end Constants

/-! ### Non-asymptotic convergence of ERALM -/

section Convergence

variable {N : ℕ} {m n : Fin N → ℕ}

/-- Strict algebraic inequality `2 * N * (2 * √N + 1) < (2 * N + 1) ^ 2` for every `N : ℕ`. -/
theorem two_mul_nat_mul_two_sqrt_add_one_lt_sq (N : ℕ) :
    2 * (N : ℝ) * (2 * Real.sqrt N + 1) < (2 * (N : ℝ) + 1) ^ 2 := by
  have hsqrt : Real.sqrt N ≤ (N : ℝ) := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      calc Real.sqrt N ≤ Real.sqrt ((N : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = (N : ℝ) := Real.sqrt_sq (Nat.cast_nonneg N)
  nlinarith [Real.sqrt_nonneg N]

/-- **Per-iteration ERALM residual bound**: for any constant step size `α ∈ (0, 1]` and constant
regularization `λ > 0`, along a single ERALM step from feasible `X` to `Xnext`,
`totalResidual a b grad X ≤ (f X - f Xnext) / α + N * λ * h̄ +
  2 * d̄^2 * L * N * (2 * √N + 1) * α`. -/
theorem eralm_step_residual_bound {a : ∀ i, Fin (m i) → ℝ} {b : ∀ i, Fin (n i) → ℝ}
    (ha : ∀ i j, 0 ≤ a i j) (hb : ∀ i k, 0 ≤ b i k)
    (ha1 : ∀ i, ∑ j, a i j = 1) (hb1 : ∀ i, ∑ k, b i k = 1)
    {L : ℝ} {f : BlockMatrix m n → ℝ}
    {grad : ∀ i, BlockMatrix m n → Matrix (Fin (m i)) (Fin (n i)) ℝ}
    (hL : HasBlockLipschitzGrad a b L f grad)
    {lam alpha : ℝ} {X Xtilde Xnext : BlockMatrix m n}
    (hX : X ∈ multiTransportPolytope a b)
    (hstep : IsEralmStep a b grad (fun _ ↦ lam) (fun _ ↦ alpha) X Xtilde Xnext) :
    totalResidual a b grad X ≤
      (f X - f Xnext) / alpha + (N : ℝ) * lam * maxNegEntropyOuterProd a b +
        2 * (maxDiamBound a b) ^ 2 * L * (N : ℝ) * (2 * Real.sqrt N + 1) * alpha := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have : IsEmpty (Fin 0) := Fin.isEmpty
    have hXeq : Xnext = X := funext fun i ↦ Fin.elim0 i
    simp [totalResidual_def, hXeq]
  have hlam : 0 < lam := hstep.1 ⟨0, hN⟩
  have halpha : 0 < alpha ∧ alpha ≤ 1 := hstep.2.1 ⟨0, hN⟩
  have hXnext : Xnext ∈ multiTransportPolytope a b := hstep.mem_polytope hX
  let dBar := maxDiamBound a b
  let hBar := maxNegEntropyOuterProd a b
  have hdBar_nn : 0 ≤ dBar := maxDiamBound_nonneg a b
  have hL_nn : 0 ≤ L := hL.1
  have h2d_nn : 0 ≤ 2 * dBar * alpha := mul_nonneg (mul_nonneg zero_le_two hdBar_nn) halpha.1.le
  have hblock_diff : blockNorm (Xnext - X) ≤ 2 * dBar * alpha * Real.sqrt N := by
    refine le_of_sq_le_sq ?_ (mul_nonneg h2d_nn (Real.sqrt_nonneg _))
    rw [blockNorm_sq]
    have hterm : ∀ j : Fin N, (matNorm ((Xnext - X) j)) ^ 2 ≤ (2 * dBar * alpha) ^ 2 := fun j ↦ by
      have hsub_j : (Xnext - X) j = alpha • (Xtilde j - X j) := by
        change Xnext j - X j = alpha • (Xtilde j - X j)
        rw [hstep.2.2.2.2 j, sub_smul, one_smul, smul_sub]; abel
      have hnorm_j : matNorm ((Xnext - X) j) ≤ 2 * dBar * alpha := by
        rw [hsub_j, matNorm_smul, abs_of_nonneg halpha.1.le]
        have hd_j := (matNorm_sub_le_two_mul_diamBound (hstep.2.2.1 j) (hX j)).trans
          (mul_le_mul_of_nonneg_left (diamBound_le_maxDiamBound a b j) zero_le_two)
        nlinarith [halpha.1]
      exact pow_le_pow_left₀ (matNorm_nonneg _) hnorm_j 2
    calc ∑ j : Fin N, (matNorm ((Xnext - X) j)) ^ 2
        ≤ ∑ _j : Fin N, (2 * dBar * alpha) ^ 2 := Finset.sum_le_sum fun j _ ↦ hterm j
      _ = (N : ℝ) * (2 * dBar * alpha) ^ 2 := by simp
      _ = (2 * dBar * alpha * Real.sqrt N) ^ 2 := by
          rw [mul_pow (2 * dBar * alpha) (Real.sqrt N), Real.sq_sqrt (Nat.cast_nonneg N)]; ring
  have hper_block : ∀ i : Fin N,
      alpha * blockResidual a b grad i X ≤
        f (updatePrefix X Xnext i.val) - f (updatePrefix X Xnext (i.val + 1)) +
          alpha * lam * hBar + 2 * dBar ^ 2 * alpha ^ 2 * L * (2 * Real.sqrt N + 1) := fun i ↦ by
    let P_cur := updatePrefix X Xnext i.val
    let P_nxt := updatePrefix X Xnext (i.val + 1)
    have hP_cur_mem : P_cur ∈ multiTransportPolytope a b :=
      updatePrefix_mem_multiTransportPolytope hX hXnext i.val
    have hP_nxt_mem : P_nxt ∈ multiTransportPolytope a b :=
      updatePrefix_mem_multiTransportPolytope hX hXnext (i.val + 1)
    have hP_cur_i : P_cur i = X i := updatePrefix_apply_ge X Xnext le_rfl
    have hP_nxt_i : P_nxt i = Xnext i := updatePrefix_apply_lt X Xnext (Nat.lt_succ_self i.val)
    have hdesc := block_descent_lemma hL hP_cur_mem hP_nxt_mem (i := i)
      (fun j hji ↦ updatePrefix_succ_eq_of_ne X Xnext hji)
    rw [hP_cur_i, hP_nxt_i] at hdesc
    have hstep_i : Xnext i - X i = alpha • (Xtilde i - X i) := by
      rw [hstep.2.2.2.2 i, sub_smul, one_smul, smul_sub]; abel
    have hnorm_step_i : (matNorm (Xnext i - X i)) ^ 2 ≤ 4 * dBar ^ 2 * alpha ^ 2 := by
      have h1 : matNorm (Xnext i - X i) ≤ 2 * dBar * alpha := by
        rw [hstep_i, matNorm_smul, abs_of_nonneg halpha.1.le]
        have hd_i := (matNorm_sub_le_two_mul_diamBound (hstep.2.2.1 i) (hX i)).trans
          (mul_le_mul_of_nonneg_left (diamBound_le_maxDiamBound a b i) zero_le_two)
        nlinarith [halpha.1]
      calc (matNorm (Xnext i - X i)) ^ 2 ≤ (2 * dBar * alpha) ^ 2 :=
            pow_le_pow_left₀ (matNorm_nonneg _) h1 2
        _ = 4 * dBar ^ 2 * alpha ^ 2 := by ring
    obtain ⟨Tbar, hTbar_mem, hTbar_min⟩ :=
      exists_isMinOn_linear_transportPolytope ⟨X i, hX i⟩ (grad i P_cur)
    have hR_cur : blockResidual a b grad i P_cur = matInner (grad i P_cur) (X i - Tbar) := by
      rw [blockResidual_eq_of_isMinOn hTbar_mem hTbar_min, hP_cur_i]
    have hent := (entropy_error_bounds (S := Finset.univ) hlam (ha i) (hb i) (ha1 i) (hb1 i)
      (grad i P_cur) (by rwa [sparseTransportPolytope_univ_eq])
      (by rwa [sparseTransportPolytope_univ_eq])
      (by rw [sparseTransportPolytope_univ_eq]; exact hstep.2.2.1 i)
      (by rw [sparseTransportPolytope_univ_eq]; exact hstep.2.2.2.1 i)).2
    have hinner_step : matInner (grad i P_cur) (Xtilde i - X i) ≤
        -lam * negEntropy (outerProd (a i) (b i)) - blockResidual a b grad i P_cur := by
      have hsplit : matInner (grad i P_cur) (Xtilde i - X i) =
          matInner (grad i P_cur) (Xtilde i - Tbar) - matInner (grad i P_cur) (X i - Tbar) := by
        rw [matInner_sub_right, matInner_sub_right, matInner_sub_right]; ring
      rw [hsplit, ← hR_cur]; linarith
    have hinner_scaled : matInner (grad i P_cur) (Xnext i - X i) ≤
        alpha * (-lam * negEntropy (outerProd (a i) (b i)) - blockResidual a b grad i P_cur) := by
      rw [hstep_i, matInner_smul_right]
      exact mul_le_mul_of_nonneg_left hinner_step halpha.1.le
    have hub1 : alpha * blockResidual a b grad i P_cur ≤
        f P_cur - f P_nxt - alpha * lam * negEntropy (outerProd (a i) (b i)) +
          2 * dBar ^ 2 * alpha ^ 2 * L := by
      have hquad : (L / 2) * (matNorm (Xnext i - X i)) ^ 2 ≤ 2 * dBar ^ 2 * alpha ^ 2 * L := by
        nlinarith
      linarith
    have hP_diff_le : blockNorm (P_cur - X) ≤ blockNorm (Xnext - X) := by
      refine le_of_sq_le_sq ?_ (blockNorm_nonneg _)
      rw [blockNorm_sq, blockNorm_sq]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      change (matNorm (updatePrefix X Xnext i.val j - X j)) ^ 2 ≤ (matNorm (Xnext j - X j)) ^ 2
      by_cases hj : (j : ℕ) < i.val
      · rw [updatePrefix_apply_lt X Xnext hj]
      · rw [updatePrefix_apply_ge X Xnext (not_lt.1 hj), sub_self, matNorm_zero,
          zero_pow two_ne_zero]
        exact sq_nonneg _
    have hres_diff : blockResidual a b grad i X - blockResidual a b grad i P_cur ≤
        4 * dBar ^ 2 * L * alpha * Real.sqrt N := by
      have habs := abs_blockResidual_sub_le hL hX hP_cur_mem hP_cur_i.symm
      have hd_i := diamBound_le_maxDiamBound a b i
      have hbn : blockNorm (X - P_cur) ≤ 2 * dBar * alpha * Real.sqrt N := by
        rw [blockNorm_sub_comm]; exact hP_diff_le.trans hblock_diff
      have h1 : blockResidual a b grad i X - blockResidual a b grad i P_cur ≤
          2 * diamBound (a i) (b i) * L * blockNorm (X - P_cur) := (le_abs_self _).trans habs
      have h2 : 2 * diamBound (a i) (b i) * L * blockNorm (X - P_cur) ≤
          (2 * dBar * L) * (2 * dBar * alpha * Real.sqrt N) :=
        mul_le_mul (by nlinarith [diamBound_nonneg (a i) (b i)]) hbn (blockNorm_nonneg _)
          (mul_nonneg (mul_nonneg zero_le_two hdBar_nn) hL_nn)
      linarith
    have hhBar_i : -negEntropy (outerProd (a i) (b i)) ≤ hBar := neg_negEntropy_outerProd_le a b i
    have hlam_h : -alpha * lam * negEntropy (outerProd (a i) (b i)) ≤ alpha * lam * hBar := by
      rw [show -alpha * lam * negEntropy (outerProd (a i) (b i)) =
        (alpha * lam) * (-negEntropy (outerProd (a i) (b i))) by ring]
      exact mul_le_mul_of_nonneg_left hhBar_i (mul_nonneg halpha.1.le hlam.le)
    nlinarith [halpha.1]
  have hsum_tel : ∑ i : Fin N,
      (f (updatePrefix X Xnext i.val) - f (updatePrefix X Xnext (i.val + 1))) =
      f X - f Xnext := by
    rw [Fin.sum_univ_eq_sum_range
      (fun k ↦ f (updatePrefix X Xnext k) - f (updatePrefix X Xnext (k + 1))) N,
      Finset.sum_range_sub', updatePrefix_zero, updatePrefix_all]
  have hsum_blocks := Finset.sum_le_sum (s := Finset.univ) fun (i : Fin N) _ ↦ hper_block i
  rw [← Finset.mul_sum, ← totalResidual_def] at hsum_blocks
  simp only [Finset.sum_add_distrib, hsum_tel, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum_blocks
  have hdiv := (div_le_div_iff_of_pos_right halpha.1).2 hsum_blocks
  have hsimp_rhs :
      (f X - f Xnext + (N : ℝ) * (alpha * lam * hBar) +
        (N : ℝ) * (2 * dBar ^ 2 * alpha ^ 2 * L * (2 * Real.sqrt N + 1))) / alpha =
      (f X - f Xnext) / alpha + (N : ℝ) * lam * hBar +
        2 * dBar ^ 2 * L * (N : ℝ) * (2 * Real.sqrt N + 1) * alpha := by
    field_simp [halpha.1.ne']
  have hsimp_lhs : alpha * totalResidual a b grad X / alpha = totalResidual a b grad X :=
    mul_div_cancel_left₀ _ halpha.1.ne'
  dsimp only [dBar, hBar] at hsimp_rhs hdiv
  linarith

/-- **Non-asymptotic convergence of the ERALM method**: suppose `f` has block `L`-Lipschitz
gradient (`L > 0`) on `multiTransportPolytope a b`, the marginals `a, b` are nonnegative with unit
total mass (`N ≥ 1`), `fLow` lower-bounds `f` on `multiTransportPolytope a b`, and `X` is
generated by ERALM with constant regularization `lam > 0` and optimal constant step size
`alpha = eralmOptimalStepSize a b L (f (X 0)) fLow tMax` for `tMax > 0` (where `0 < alpha ≤ 1`
holds whenever `fLow < f (X 0)` and `tMax ≥ (f (X 0) - fLow) / (2 * d̄^2 * L * N * (2 * √N + 1))`;
see `eralmOptimalStepSize_mem_Ioc` and `exists_eralm_average_residual_bound`). Then
`0 ≤ (1 / tMax) * ∑_{t < tMax} R(X^{(t)}) ≤
  2 * d̄ * (2 * N + 1) * √(L * (f(X^{(0)}) - fLow) / tMax) + N * lam * h̄`. -/
theorem eralm_average_residual_bound {a : ∀ i, Fin (m i) → ℝ} {b : ∀ i, Fin (n i) → ℝ}
    (hN : 0 < N) (ha : ∀ i j, 0 ≤ a i j) (hb : ∀ i k, 0 ≤ b i k)
    (ha1 : ∀ i, ∑ j, a i j = 1) (hb1 : ∀ i, ∑ k, b i k = 1)
    {L : ℝ} (hL_pos : 0 < L) {f : BlockMatrix m n → ℝ}
    {grad : ∀ i, BlockMatrix m n → Matrix (Fin (m i)) (Fin (n i)) ℝ}
    (hL : HasBlockLipschitzGrad a b L f grad)
    {fLow : ℝ} (hfLow : ∀ Y ∈ multiTransportPolytope a b, fLow ≤ f Y)
    {lam : ℝ} {tMax : ℕ} (htMax_pos : 0 < tMax)
    {X Xtilde : ℕ → BlockMatrix m n}
    (hseq : IsEralmSeq a b grad
      (fun _ _ ↦ lam)
      (fun _ _ ↦ eralmOptimalStepSize a b L (f (X 0)) fLow tMax) X Xtilde) :
    0 ≤ (1 / (tMax : ℝ)) * ∑ t ∈ Finset.range tMax, totalResidual a b grad (X t) ∧
    (1 / (tMax : ℝ)) * ∑ t ∈ Finset.range tMax, totalResidual a b grad (X t) ≤
      2 * maxDiamBound a b * (2 * (N : ℝ) + 1) *
        Real.sqrt (L * (f (X 0) - fLow) / (tMax : ℝ)) +
      (N : ℝ) * lam * maxNegEntropyOuterProd a b := by
  have htMax_r : (0 : ℝ) < (tMax : ℝ) := Nat.cast_pos.2 htMax_pos
  have hnonneg : 0 ≤ (1 / (tMax : ℝ)) * ∑ t ∈ Finset.range tMax, totalResidual a b grad (X t) :=
    mul_nonneg (by positivity)
      (Finset.sum_nonneg fun t _ ↦ totalResidual_nonneg grad (hseq.mem_polytope t))
  refine ⟨hnonneg, ?_⟩
  let alpha := eralmOptimalStepSize a b L (f (X 0)) fLow tMax
  have halpha_pos : 0 < alpha := ((hseq.2 0).2.1 ⟨0, hN⟩).1
  have hdBar_pos : 0 < maxDiamBound a b := maxDiamBound_pos hN ha hb ha1 hb1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
  have h2sq_pos : 0 < 2 * Real.sqrt N + 1 := by positivity
  have hgap_nn : 0 ≤ f (X 0) - fLow := sub_nonneg.2 (hfLow (X 0) hseq.1)
  have hsum_steps : ∑ t ∈ Finset.range tMax, totalResidual a b grad (X t) ≤
      ∑ t ∈ Finset.range tMax,
        ((f (X t) - f (X (t + 1))) / alpha +
          (N : ℝ) * lam * maxNegEntropyOuterProd a b +
          2 * (maxDiamBound a b) ^ 2 * L * (N : ℝ) * (2 * Real.sqrt N + 1) * alpha) :=
    Finset.sum_le_sum fun t _ ↦
      eralm_step_residual_bound ha hb ha1 hb1 hL (hseq.mem_polytope t) (hseq.2 t)
  have htel : ∑ t ∈ Finset.range tMax, (f (X t) - f (X (t + 1))) / alpha =
      (f (X 0) - f (X tMax)) / alpha := by
    rw [← Finset.sum_div, Finset.sum_range_sub']
  simp only [Finset.sum_add_distrib, htel, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    at hsum_steps
  have hf_tMax : fLow ≤ f (X tMax) := hfLow (X tMax) (hseq.mem_polytope tMax)
  have havg : (1 / (tMax : ℝ)) * ∑ t ∈ Finset.range tMax, totalResidual a b grad (X t) ≤
      (f (X 0) - fLow) / ((tMax : ℝ) * alpha) +
        (N : ℝ) * lam * maxNegEntropyOuterProd a b +
        2 * (maxDiamBound a b) ^ 2 * L * (N : ℝ) * (2 * Real.sqrt N + 1) * alpha := by
    have hmul := mul_le_mul_of_nonneg_left hsum_steps (show 0 ≤ 1 / (tMax : ℝ) by positivity)
    have hexpand : (1 / (tMax : ℝ)) * ((f (X 0) - f (X tMax)) / alpha +
        (tMax : ℝ) * ((N : ℝ) * lam * maxNegEntropyOuterProd a b) +
        (tMax : ℝ) * (2 * (maxDiamBound a b) ^ 2 * L * (N : ℝ) * (2 * Real.sqrt N + 1) * alpha)) =
        (f (X 0) - f (X tMax)) / ((tMax : ℝ) * alpha) +
          (N : ℝ) * lam * maxNegEntropyOuterProd a b +
          2 * (maxDiamBound a b) ^ 2 * L * (N : ℝ) * (2 * Real.sqrt N + 1) * alpha := by
      field_simp [htMax_r.ne', halpha_pos.ne']
    have h1 : (f (X 0) - f (X tMax)) / ((tMax : ℝ) * alpha) ≤
        (f (X 0) - fLow) / ((tMax : ℝ) * alpha) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith
  let K : ℝ := 2 * (maxDiamBound a b) ^ 2 * L * (N : ℝ) * (2 * Real.sqrt N + 1)
  have hK_pos : 0 < K := by positivity
  have halpha_eq : alpha = Real.sqrt ((f (X 0) - fLow) / (K * (tMax : ℝ))) := by
    dsimp only [alpha, K]; rw [eralmOptimalStepSize_def]
    have hsq_d : (1 / maxDiamBound a b) = Real.sqrt (1 / (maxDiamBound a b) ^ 2) := by
      rw [one_div, one_div, Real.sqrt_inv, Real.sqrt_sq hdBar_pos.le]
    rw [hsq_d, ← Real.sqrt_mul (by positivity)]; congr 1; field_simp [hdBar_pos.ne']
  have hbal : (f (X 0) - fLow) / ((tMax : ℝ) * alpha) + K * alpha =
      2 * Real.sqrt (K * (f (X 0) - fLow) / (tMax : ℝ)) := by
    have hsq : alpha ^ 2 = (f (X 0) - fLow) / (K * (tMax : ℝ)) := by
      rw [halpha_eq, Real.sq_sqrt (by positivity)]
    have hterm1 : (f (X 0) - fLow) / ((tMax : ℝ) * alpha) = K * alpha := by
      rw [div_eq_iff (by positivity)]
      calc f (X 0) - fLow = alpha ^ 2 * (K * (tMax : ℝ)) := by
            rw [hsq, div_mul_cancel₀ _ (by positivity)]
        _ = K * alpha * ((tMax : ℝ) * alpha) := by ring
    have hKalpha : K * alpha = Real.sqrt (K * (f (X 0) - fLow) / (tMax : ℝ)) := by
      have hK_sq : K = Real.sqrt (K ^ 2) := (Real.sqrt_sq hK_pos.le).symm
      calc K * alpha
          = Real.sqrt (K ^ 2) * Real.sqrt ((f (X 0) - fLow) / (K * (tMax : ℝ))) := by
              rw [← hK_sq, ← halpha_eq]
        _ = Real.sqrt (K ^ 2 * ((f (X 0) - fLow) / (K * (tMax : ℝ)))) :=
              (Real.sqrt_mul (sq_nonneg K) _).symm
        _ = Real.sqrt (K * (f (X 0) - fLow) / (tMax : ℝ)) := by
              congr 1; field_simp [hK_pos.ne']
    linarith
  have hbound_K : Real.sqrt (K * (f (X 0) - fLow) / (tMax : ℝ)) ≤
      maxDiamBound a b * (2 * (N : ℝ) + 1) *
        Real.sqrt (L * (f (X 0) - fLow) / (tMax : ℝ)) := by
    have hlt := two_mul_nat_mul_two_sqrt_add_one_lt_sq N
    have hK_le : K ≤ ((maxDiamBound a b) * (2 * (N : ℝ) + 1)) ^ 2 * L := by
      dsimp only [K]
      have hmul := mul_le_mul_of_nonneg_left hlt.le
        (show 0 ≤ (maxDiamBound a b) ^ 2 * L by positivity)
      linarith
    have h1 : K * (f (X 0) - fLow) / (tMax : ℝ) ≤
        ((maxDiamBound a b) * (2 * (N : ℝ) + 1)) ^ 2 *
          (L * (f (X 0) - fLow) / (tMax : ℝ)) := by
      rw [← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ htMax_r.le
      linarith [mul_le_mul_of_nonneg_right hK_le hgap_nn]
    calc Real.sqrt (K * (f (X 0) - fLow) / (tMax : ℝ))
        ≤ Real.sqrt (((maxDiamBound a b) * (2 * (N : ℝ) + 1)) ^ 2 *
            (L * (f (X 0) - fLow) / (tMax : ℝ))) := Real.sqrt_le_sqrt h1
      _ = maxDiamBound a b * (2 * (N : ℝ) + 1) *
            Real.sqrt (L * (f (X 0) - fLow) / (tMax : ℝ)) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have havg' : (1 / (tMax : ℝ)) * ∑ t ∈ Finset.range tMax, totalResidual a b grad (X t) ≤
      2 * Real.sqrt (K * (f (X 0) - fLow) / (tMax : ℝ)) +
        (N : ℝ) * lam * maxNegEntropyOuterProd a b := by
    dsimp only [K] at hbal ⊢; linarith
  linarith

/-- When `tMax ≥ (fInit - fLow) / (2 * d̄^2 * L * N * (2 * √N + 1))` and `fLow < fInit`, the
optimal constant step size `eralmOptimalStepSize` lies in `(0, 1]`. -/
theorem eralmOptimalStepSize_mem_Ioc {a : ∀ i, Fin (m i) → ℝ} {b : ∀ i, Fin (n i) → ℝ}
    (hN : 0 < N) (ha : ∀ i j, 0 ≤ a i j) (hb : ∀ i k, 0 ≤ b i k)
    (ha1 : ∀ i, ∑ j, a i j = 1) (hb1 : ∀ i, ∑ k, b i k = 1)
    {L fInit fLow : ℝ} (hL_pos : 0 < L) (hgap : fLow < fInit)
    {tMax : ℕ} (htMax_pos : 0 < tMax)
    (htMax_ge : (fInit - fLow) /
      (2 * (maxDiamBound a b) ^ 2 * L * (N : ℝ) * (2 * Real.sqrt N + 1)) ≤ (tMax : ℝ)) :
    0 < eralmOptimalStepSize a b L fInit fLow tMax ∧
      eralmOptimalStepSize a b L fInit fLow tMax ≤ 1 := by
  have hd : 0 < maxDiamBound a b := maxDiamBound_pos hN ha hb ha1 hb1
  have hN_r : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
  have ht_r : (0 : ℝ) < (tMax : ℝ) := Nat.cast_pos.2 htMax_pos
  have hgap_pos : 0 < fInit - fLow := sub_pos.2 hgap
  rw [eralmOptimalStepSize_def]
  refine ⟨mul_pos (one_div_pos.2 hd) (Real.sqrt_pos.2 (by positivity)), ?_⟩
  rw [one_div, inv_mul_le_iff₀ hd, mul_one]
  have hle_sq : (fInit - fLow) /
      (2 * L * (N : ℝ) * (2 * Real.sqrt N + 1) * (tMax : ℝ)) ≤ (maxDiamBound a b) ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at htMax_ge
    linarith
  calc Real.sqrt ((fInit - fLow) / (2 * L * (N : ℝ) * (2 * Real.sqrt N + 1) * (tMax : ℝ)))
      ≤ Real.sqrt ((maxDiamBound a b) ^ 2) := Real.sqrt_le_sqrt hle_sq
    _ = maxDiamBound a b := Real.sqrt_sq hd.le

/-- **Existence and stationarity bound for ERALM**: from any initial point
`X₀ ∈ multiTransportPolytope a b` with `fLow < f X₀` and horizon `tMax > 0` satisfying
`tMax ≥ (f X₀ - fLow) / (2 * d̄^2 * L * N * (2 * √N + 1))`, there exists an exact ERALM sequence
starting at `X₀` with step size `eralmOptimalStepSize` satisfying the non-asymptotic average
residual bound. -/
theorem exists_eralm_average_residual_bound {a : ∀ i, Fin (m i) → ℝ} {b : ∀ i, Fin (n i) → ℝ}
    (hN : 0 < N) (ha : ∀ i j, 0 ≤ a i j) (hb : ∀ i k, 0 ≤ b i k)
    (ha1 : ∀ i, ∑ j, a i j = 1) (hb1 : ∀ i, ∑ k, b i k = 1)
    {L : ℝ} (hL_pos : 0 < L) {f : BlockMatrix m n → ℝ}
    {grad : ∀ i, BlockMatrix m n → Matrix (Fin (m i)) (Fin (n i)) ℝ}
    (hL : HasBlockLipschitzGrad a b L f grad)
    {fLow : ℝ} (hfLow : ∀ Y ∈ multiTransportPolytope a b, fLow ≤ f Y)
    {X₀ : BlockMatrix m n} (hX₀ : X₀ ∈ multiTransportPolytope a b)
    (hgap : fLow < f X₀)
    {lam : ℝ} (hlam : 0 < lam) {tMax : ℕ} (htMax_pos : 0 < tMax)
    (htMax_ge : (f X₀ - fLow) /
        (2 * (maxDiamBound a b) ^ 2 * L * (N : ℝ) * (2 * Real.sqrt N + 1)) ≤ (tMax : ℝ)) :
    ∃ X Xtilde : ℕ → BlockMatrix m n,
      X 0 = X₀ ∧
      IsEralmSeq a b grad (fun _ _ ↦ lam)
        (fun _ _ ↦ eralmOptimalStepSize a b L (f X₀) fLow tMax) X Xtilde ∧
      0 ≤ (1 / (tMax : ℝ)) * ∑ t ∈ Finset.range tMax, totalResidual a b grad (X t) ∧
      (1 / (tMax : ℝ)) * ∑ t ∈ Finset.range tMax, totalResidual a b grad (X t) ≤
        2 * maxDiamBound a b * (2 * (N : ℝ) + 1) *
          Real.sqrt (L * (f X₀ - fLow) / (tMax : ℝ)) +
        (N : ℝ) * lam * maxNegEntropyOuterProd a b := by
  have halpha := eralmOptimalStepSize_mem_Ioc hN ha hb ha1 hb1 hL_pos hgap htMax_pos htMax_ge
  obtain ⟨X, Xtilde, hX0_eq, hseq⟩ :=
    exists_isEralmSeq grad (fun _ _ ↦ hlam) (fun _ _ ↦ halpha) hX₀
  have hseq' : IsEralmSeq a b grad (fun _ _ ↦ lam)
      (fun _ _ ↦ eralmOptimalStepSize a b L (f (X 0)) fLow tMax) X Xtilde := by
    rwa [hX0_eq]
  obtain ⟨hnn, hub⟩ :=
    eralm_average_residual_bound hN ha hb ha1 hb1 hL_pos hL hfLow htMax_pos hseq'
  rw [hX0_eq] at hub
  exact ⟨X, Xtilde, hX0_eq, hseq, hnn, hub⟩

/-- **Counterexample to the ERALM upper bound without unit marginal mass**: for `N = 1`,
`m = n = ![2]`, `a_0 = b_0 = ![2, 2]` (total mass `4`, nonnegative, equal total mass), `f = 0`
(smooth with `L = 1`), `fLow = -1`, `tMax = 1`, `alpha = eralmOptimalStepSize ... ∈ (0, 1]`, and
`lam = 10`, the stationary sequence `X t 0 = 1` is an exact ERALM sequence with `totalResidual = 0`,
yet the average residual upper bound is strictly negative. -/
theorem eralm_counterexample_nonunit_mass :
    let m : Fin 1 → ℕ := fun _ ↦ 2
    let n : Fin 1 → ℕ := fun _ ↦ 2
    let a : ∀ i, Fin (m i) → ℝ := fun _ ↦ ![2, 2]
    let b : ∀ i, Fin (n i) → ℝ := fun _ ↦ ![2, 2]
    let f : BlockMatrix m n → ℝ := fun _ ↦ 0
    let grad : ∀ i, BlockMatrix m n → Matrix (Fin (m i)) (Fin (n i)) ℝ := fun _ _ ↦ 0
    let L : ℝ := 1
    let fLow : ℝ := -1
    let tMax : ℕ := 1
    let lam : ℝ := 10
    let alpha : ℝ := eralmOptimalStepSize a b L 0 fLow tMax
    let X0 : BlockMatrix m n := fun _ ↦ Matrix.of fun _ _ ↦ (1 : ℝ)
    (∀ i j, 0 ≤ a i j) ∧ (∀ i k, 0 ≤ b i k) ∧ (∀ i, ∑ j, a i j = ∑ k, b i k) ∧
      HasBlockLipschitzGrad a b L f grad ∧
      (∀ Y ∈ multiTransportPolytope a b, fLow ≤ f Y) ∧
      (f (X0) - fLow) /
        (2 * (maxDiamBound a b) ^ 2 * L * (1 : ℝ) * (2 * Real.sqrt (1 : ℕ) + 1)) ≤ (tMax : ℝ) ∧
      0 < alpha ∧ alpha ≤ 1 ∧
      IsEralmSeq a b grad (fun _ _ ↦ lam) (fun _ _ ↦ alpha) (fun _ ↦ X0) (fun _ ↦ X0) ∧
      ¬ ((1 / (tMax : ℝ)) * ∑ t ∈ Finset.range tMax, totalResidual a b grad ((fun _ ↦ X0) t) ≤
        2 * maxDiamBound a b * (2 * (1 : ℝ) + 1) *
          Real.sqrt (L * (f X0 - fLow) / (tMax : ℝ)) +
        (1 : ℝ) * lam * maxNegEntropyOuterProd a b) := by
  intro m n a b f grad L fLow tMax lam alpha X0
  obtain ⟨_, ha0, hb0, hab_sum, hT0_sparse, _, hT0_min1, _, _⟩ :=
    lemma_entropy_error_counterexample_nonunit
  have hX0_mem : X0 ∈ multiTransportPolytope a b := fun i ↦ by
    fin_cases i
    exact sparseTransportPolytope_subset_transportPolytope Finset.univ _ _ hT0_sparse
  have hvec2 : ‖(![2, 2] : Fin 2 → ℝ)‖ = 2 := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).2 fun j ↦ ?_) ?_
    · fin_cases j <;> norm_num
    · have := norm_le_pi_norm (![2, 2] : Fin 2 → ℝ) 0; norm_num at this; exact this
  have hdiam : diamBound (a 0) (b 0) = Real.sqrt 2 * 2 := by
    dsimp only [a, b, m, n]; simp [diamBound_def, hvec2]
  have hmaxD : maxDiamBound a b = Real.sqrt 2 * 2 := by
    refine le_antisymm ((maxDiamBound_le_iff (by positivity)).2 fun i ↦ ?_) ?_
    · fin_cases i; exact hdiam.le
    · exact hdiam ▸ diamBound_le_maxDiamBound a b 0
  have hmaxD_sq : (maxDiamBound a b) ^ 2 = 8 := by
    rw [hmaxD, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have htMax_ge : (f X0 - fLow) /
      (2 * (maxDiamBound a b) ^ 2 * L * (1 : ℝ) * (2 * Real.sqrt (1 : ℕ) + 1)) ≤ (tMax : ℝ) := by
    rw [hmaxD_sq]; norm_num [f, fLow, L, tMax]
  have halpha_eq : alpha = 1 / (4 * Real.sqrt 3) := by
    dsimp only [alpha]; rw [eralmOptimalStepSize_def, hmaxD]
    simp only [fLow, L, tMax, Nat.cast_one, Real.sqrt_one]
    have harg : ((0 : ℝ) - -1) / (2 * 1 * 1 * (2 * 1 + 1) * 1) = 1 / 6 := by norm_num
    rw [harg, Real.sqrt_div (by norm_num), Real.sqrt_one,
      show Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 by rw [← Real.sqrt_mul (by norm_num)]; norm_num]
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
    have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
    field_simp [hs2, hs3]; rw [Real.sq_sqrt (by norm_num)]; ring
  have halpha_bounds : 0 < alpha ∧ alpha ≤ 1 := by
    rw [halpha_eq]; refine ⟨by positivity, ?_⟩
    have hs3 : (1 : ℝ) ≤ Real.sqrt 3 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    rw [div_le_one (by positivity)]; linarith
  have hLip : HasBlockLipschitzGrad a b L f grad := by
    refine hasBlockLipschitzGrad_iff.2 ⟨by norm_num [L], fun X _ ↦ ?_, fun _ _ _ _ _ ↦ ?_⟩
    · have hzero_eq : (innerSL ℝ (blockEquivEuclidean (fun i ↦ grad i X))) = 0 := by
        ext v; have hg0 : (fun i ↦ grad i X) = 0 := funext fun _ ↦ rfl; simp [hg0]
      rw [hzero_eq]; exact hasFDerivAt_const (0 : ℝ) (blockEquivEuclidean X)
    · simp only [grad, sub_self, matNorm_zero, L, one_mul]; exact blockNorm_nonneg _
  have hX0_min : ∀ i, IsMinOn (fun T ↦ matInner (grad i X0) T + lam * negEntropy T)
      (transportPolytope (a i) (b i)) (X0 i) := fun i ↦ by
    fin_cases i
    refine isMinOn_iff.2 fun T hT ↦ ?_
    have hT_sp : T ∈ Matrix.sparseTransportPolytope Finset.univ (a 0) (b 0) := by
      rwa [sparseTransportPolytope_univ_eq]
    have h1 := isMinOn_iff.1 hT0_min1 T hT_sp
    simp only [matInner_zero_left, zero_add, one_mul] at h1
    simp only [grad, matInner_zero_left, zero_add, lam]; dsimp only [X0]; linarith
  have hseq : IsEralmSeq a b grad (fun _ _ ↦ lam) (fun _ _ ↦ alpha)
      (fun _ ↦ X0) (fun _ ↦ X0) := by
    refine ⟨hX0_mem, fun _ ↦ ⟨fun _ ↦ by norm_num [lam], fun _ ↦ halpha_bounds, hX0_mem,
      fun i ↦ ?_, fun _ ↦ by rw [sub_smul, one_smul, sub_add_cancel]⟩⟩
    have hup : updatePrefix X0 X0 i.val = X0 := by
      funext j; by_cases h : (j : ℕ) < i.val
      · exact updatePrefix_apply_lt X0 X0 h
      · exact updatePrefix_apply_ge X0 X0 (not_lt.1 h)
    rw [hup]; exact hX0_min i
  have hmaxH : maxNegEntropyOuterProd a b = -negEntropy (outerProd (![2, 2]) (![2, 2])) := by
    refine le_antisymm ?_ (neg_negEntropy_outerProd_le a b 0)
    simp only [maxNegEntropyOuterProd_def, Nat.zero_lt_one, ↓reduceDIte]
    refine (Finset.fold_max_le _).2 ⟨le_rfl, fun i _ ↦ ?_⟩
    fin_cases i; exact le_rfl
  have hlog4_gt : (6 / 5 : ℝ) < Real.log 4 := by
    have hm : (9 / 10 : ℝ) < Real.exp (-1 / 10) := by
      simpa [show (-1 / 10 : ℝ) + 1 = 9 / 10 by norm_num] using
        Real.add_one_lt_exp (show (-1 / 10 : ℝ) ≠ 0 by norm_num)
    have hp_pos : 0 < Real.exp (1 / 10) := Real.exp_pos _
    have hp : Real.exp (1 / 10) < 10 / 9 := by
      have hinv : Real.exp (-1 / 10) = (Real.exp (1 / 10))⁻¹ := by
        rw [show (-1 / 10 : ℝ) = -(1 / 10) by ring, Real.exp_neg]
      rw [hinv] at hm
      have hmul := mul_lt_mul_of_pos_right hm hp_pos
      rw [inv_mul_cancel₀ hp_pos.ne'] at hmul; linarith
    have h12 : Real.exp (6 / 5) < 4 := by
      rw [show Real.exp (6 / 5) = (Real.exp (1 / 10)) ^ 12 by rw [← Real.exp_nat_mul]; norm_num]
      calc (Real.exp (1 / 10)) ^ 12 < (10 / 9 : ℝ) ^ 12 :=
            pow_lt_pow_left₀ hp hp_pos.le (by norm_num)
        _ < 4 := by norm_num
    rw [← Real.log_exp (6 / 5)]; exact Real.log_lt_log (Real.exp_pos _) h12
  have hmaxH_lt : maxNegEntropyOuterProd a b < -16 / 5 := by
    have hval : negEntropy (outerProd (![2, 2]) (![2, 2])) = 16 * (Real.log 4 - 1) := by
      simp only [negEntropy_def, outerProd_apply, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      norm_num; ring
    rw [hmaxH, hval]; linarith
  have hsqrt2_lt : Real.sqrt 2 < 2 := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨fun _ ↦ ha0, fun _ ↦ hb0, fun _ ↦ hab_sum, hLip,
    fun _ _ ↦ by norm_num [f, fLow], htMax_ge, halpha_bounds.1, halpha_bounds.2, hseq, ?_⟩
  have hres_nn : 0 ≤ (1 / (tMax : ℝ)) * ∑ t ∈ Finset.range tMax, totalResidual a b grad X0 :=
    mul_nonneg (by norm_num [tMax])
      (Finset.sum_nonneg fun _ _ ↦ totalResidual_nonneg grad hX0_mem)
  have hrhs_lt : 2 * maxDiamBound a b * (2 * (1 : ℝ) + 1) *
      Real.sqrt (L * (f X0 - fLow) / (tMax : ℝ)) +
      (1 : ℝ) * lam * maxNegEntropyOuterProd a b < 0 := by
    rw [hmaxD, show Real.sqrt (L * (f X0 - fLow) / (tMax : ℝ)) = 1 by norm_num [L, f, fLow, tMax]]
    dsimp only [lam]; linarith
  exact not_le.2 (hrhs_lt.trans_le hres_nn)

end Convergence

end Papers.arxiv_2306_16763
