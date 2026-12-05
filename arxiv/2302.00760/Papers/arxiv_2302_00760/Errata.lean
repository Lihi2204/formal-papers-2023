module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omer Angel, Jacob Richey, Yinon Spinka,
   Amir Yehudayoff, "Random walks on regular trees can not be slowed down", arXiv:2302.00760,
   https://arxiv.org/abs/2302.00760, DOI: https://doi.org/10.1214/24-ejp1109. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_00760/README.md.
-/

public import Papers.arxiv_2302_00760.ExceptionalTimesZ
public import Papers.arxiv_2302_00760.LazyWalk
public import Papers.arxiv_2302_00760.SimpleWalk
public import Papers.arxiv_2302_00760.SimpleWalkTwoRemark

/-!
# Case-1 Disproofs of Inaccurate Remarks and Constants in `arXiv:2302.00760`

Every main theorem of Angel–Richey–Spinka–Yehudayoff (`arXiv:2302.00760`) holds (with the sharp
constant $2 / \sqrt{3}$ in `\label{thm:lazy-bad}` and the corrected proof steps in Sections 3
and 4). This module records standalone standard-Lean-axiom counterexamples refuting four inaccurate
secondary claims or proof formulas in `permuted-RW-20.tex`:

1. `Papers.arxiv_2302_00760.shannonEntropy_lazy_two_lt_permutedLazy_two` and
   `Papers.arxiv_2302_00760.not_forall_shannonEntropy_permutedLazy_le_lazy` (lines 165–166):
   contrary to the prose claim $H(Y_t) \le H(X_t)$, majorization $p_t \succ q_t$ implies the
   reverse inequality $H(X_t) \le H(Y_t)$ (`shannonEntropy_lazy_le_permutedLazy`), and on
   $\mathbb{T}_2 \cong \mathbb{Z}$ at $t = 2$ with $\pi_1 = \mathrm{swap}(1, 3)$,
   $H(X_2) < H(Y_2)$ strictly (by $\frac{1}{3} \log 3 > 0$).
2. `lazyBadPerm_limsup_ne_sqrt_three_div_two` (line 265): on $\mathbb{T}_2 \cong \mathbb{Z}$ for
`lazyBadPerm`, the a.s.
   $\limsup$ in `\label{thm:lazy-bad}` is $2/\sqrt{3}$ (`thm_lazy_bad`), not $\sqrt{3}/2$.
3. `Papers.arxiv_2302_00760.ball_card_le_middle_bound_false_at_zero` (line 670, proof of
   `\label{thm:simple}`): the middle bound $1 + d(d - 1)^n \le |B'_{n+1}|$ fails at $n = 0$ since
   $1 + d(d - 1)^0 = 1 + d > d = |B'_1|$ (`card_ballFinset_le_card_halfBall_succ` bypasses it).
4. `Papers.arxiv_2302_00760.gammaLazy_unnormalized_mix_false` (line 571, Section 3 remark):
   the stated $\gamma$-lazy identity omits the $(1 - \delta)^{-1}$ normalization factor.

## Source correspondence

* `permuted-RW-20.tex`:
  * Lines 165–166: `shannonEntropy_lazy_two_lt_permutedLazy_two`,
    `not_forall_shannonEntropy_permutedLazy_le_lazy`.
  * Line 265: `lazyBadPerm_limsup_ne_sqrt_three_div_two`.
  * Line 571 (Section 3 $\gamma$-lazy remark): `gammaLazy_unnormalized_mix_false`.
  * Line 670 (proof of `\label{thm:simple}`): `ball_card_le_middle_bound_false_at_zero`.
-/

public section

open scoped ENNReal BigOperators
open Filter Finset MeasureTheory ProbabilityTheory SimpleGraph

namespace Papers.arxiv_2302_00760

section EntropyErratum

/-- Permutation sequence on $\mathbb{T}_2 \cong \mathbb{Z}$ that swaps vertices $1$ and $3$ at
time $t = 1$ and acts as the identity at all other times. -/
noncomputable def twoSwapPerm : ℕ → Equiv.Perm (RegularTreeVertex 2) :=
  fun t ↦ if t = 1 then
    Equiv.swap (regularTreeTwoIsoIntLine.symm 1) (regularTreeTwoIsoIntLine.symm 3)
  else Equiv.refl _

private lemma lazyStep_two_symm_apply (a b : ℤ) :
    lazyStep (regularTreeGraph 2) (regularTreeTwoIsoIntLine.symm a)
        (regularTreeTwoIsoIntLine.symm b) =
      if b ∈ ({a - 1, a, a + 1} : Finset ℤ) then (3 : ℝ≥0∞)⁻¹ else 0 := by
  have hmem :
      regularTreeTwoIsoIntLine.symm b ∈
          closedNhd (regularTreeGraph 2) (regularTreeTwoIsoIntLine.symm a) ↔
        b ∈ ({a - 1, a, a + 1} : Finset ℤ) := by
    rw [mem_closedNhd_iff, regularTreeTwoIsoIntLine.symm.injective.eq_iff,
      ← regularTreeTwoIsoIntLine.map_rel_iff, regularTreeTwoIsoIntLine_apply_symm,
      regularTreeTwoIsoIntLine_apply_symm, intLineGraph_adj_iff_eq_add_or_sub]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  simp only [lazyStep_apply, card_closedNhd_of_regular _ (isRegularOfDegree_regularTreeGraph 2),
    hmem]
  norm_num

private lemma lazyStep_two_tsum (f : RegularTreeVertex 2 → ℝ≥0∞) (z : ℤ) :
    ∑' u : RegularTreeVertex 2,
        f u * lazyStep (regularTreeGraph 2) u (regularTreeTwoIsoIntLine.symm z) =
      (3 : ℝ≥0∞)⁻¹ *
        (f (regularTreeTwoIsoIntLine.symm (z - 1)) +
          f (regularTreeTwoIsoIntLine.symm z) +
          f (regularTreeTwoIsoIntLine.symm (z + 1))) := by
  rw [← regularTreeTwoIsoIntLine.symm.tsum_eq]
  simp only [RelIso.coe_fn_toEquiv]
  rw [tsum_eq_sum (s := ({z - 1, z, z + 1} : Finset ℤ)) fun a ha ↦ by
    have hna : z ∉ ({a - 1, a, a + 1} : Finset ℤ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
      omega
    rw [lazyStep_two_symm_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hna), mul_zero]]
  rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), Finset.sum_singleton]
  have h1 : lazyStep (regularTreeGraph 2) (regularTreeTwoIsoIntLine.symm (z - 1))
      (regularTreeTwoIsoIntLine.symm z) = (3 : ℝ≥0∞)⁻¹ := by
    rw [lazyStep_two_symm_apply]; simp
  have h2 : lazyStep (regularTreeGraph 2) (regularTreeTwoIsoIntLine.symm z)
      (regularTreeTwoIsoIntLine.symm z) = (3 : ℝ≥0∞)⁻¹ := by
    rw [lazyStep_two_symm_apply]; simp
  have h3 : lazyStep (regularTreeGraph 2) (regularTreeTwoIsoIntLine.symm (z + 1))
      (regularTreeTwoIsoIntLine.symm z) = (3 : ℝ≥0∞)⁻¹ := by
    rw [lazyStep_two_symm_apply]; simp
  rw [h1, h2, h3]
  ring

private lemma lazy_two_dist_one (z : ℤ) :
    permutedDist (lazyStep (regularTreeGraph 2)) (fun _ ↦ Equiv.refl _) (regularTreeRoot 2) 1
        (regularTreeTwoIsoIntLine.symm z) =
      if z ∈ ({-1, 0, 1} : Finset ℤ) then (3 : ℝ≥0∞)⁻¹ else 0 := by
  rw [permutedDist_succ, permutePMF_apply, Equiv.refl_symm, Equiv.refl_apply, stepDist_apply,
    lazyStep_two_tsum, permutedDist_zero]
  simp only [PMF.pure_apply, ← regularTreeTwoIsoIntLine_symm_zero,
    regularTreeTwoIsoIntLine.symm.injective.eq_iff]
  by_cases hm1 : z = -1
  · subst hm1; simp
  · by_cases h0 : z = 0
    · subst h0; simp
    · by_cases h1 : z = 1
      · subst h1; simp
      · have hne1 : z - 1 ≠ 0 := by omega
        have hne2 : z + 1 ≠ 0 := by omega
        simp [hm1, h0, h1, hne1, hne2]

private lemma permuted_two_dist_one (z : ℤ) :
    permutedDist (lazyStep (regularTreeGraph 2)) twoSwapPerm (regularTreeRoot 2) 1
        (regularTreeTwoIsoIntLine.symm z) =
      if z ∈ ({-1, 0, 3} : Finset ℤ) then (3 : ℝ≥0∞)⁻¹ else 0 := by
  rw [permutedDist_succ, permutePMF_apply]
  have hsw : twoSwapPerm 1 =
      Equiv.swap (regularTreeTwoIsoIntLine.symm 1) (regularTreeTwoIsoIntLine.symm 3) := rfl
  have hswap_apply :
      Equiv.swap (regularTreeTwoIsoIntLine.symm 1) (regularTreeTwoIsoIntLine.symm 3)
          (regularTreeTwoIsoIntLine.symm z) =
        regularTreeTwoIsoIntLine.symm (if z = 1 then 3 else if z = 3 then 1 else z) := by
    split_ifs with h1 h3
    · rw [h1, Equiv.swap_apply_left]
    · rw [h3, Equiv.swap_apply_right]
    · exact Equiv.swap_apply_of_ne_of_ne
        (fun h ↦ h1 (regularTreeTwoIsoIntLine.symm.injective h))
        (fun h ↦ h3 (regularTreeTwoIsoIntLine.symm.injective h))
  rw [hsw, Equiv.symm_swap, hswap_apply, stepDist_apply, lazyStep_two_tsum, permutedDist_zero]
  rw [← regularTreeTwoIsoIntLine_symm_zero]
  simp only [PMF.pure_apply, regularTreeTwoIsoIntLine.symm.injective.eq_iff]
  by_cases hm1 : z = -1
  · subst hm1; simp
  · by_cases h0 : z = 0
    · subst h0; simp
    · by_cases h3 : z = 3
      · subst h3; simp
      · by_cases h1 : z = 1
        · subst h1; simp
        · have hne1 : z - 1 ≠ 0 := by omega
          have hne2 : z + 1 ≠ 0 := by omega
          simp [hm1, h0, h1, h3, hne1, hne2]

private lemma lazy_two_dist_two_eq (z : ℤ) :
    permutedDist (lazyStep (regularTreeGraph 2)) (fun _ ↦ Equiv.refl _) (regularTreeRoot 2) 2
        (regularTreeTwoIsoIntLine.symm z) =
      if z = -2 ∨ z = 2 then (9 : ℝ≥0∞)⁻¹
      else if z = -1 ∨ z = 1 then 2 * (9 : ℝ≥0∞)⁻¹
      else if z = 0 then (3 : ℝ≥0∞)⁻¹
      else 0 := by
  rw [permutedDist_succ, permutePMF_apply, Equiv.refl_symm, Equiv.refl_apply, stepDist_apply,
    lazyStep_two_tsum, lazy_two_dist_one, lazy_two_dist_one, lazy_two_dist_one]
  have h9 : (3 : ℝ≥0∞)⁻¹ * (3 : ℝ≥0∞)⁻¹ = (9 : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]; norm_num
  have h3 : (3 : ℝ≥0∞)⁻¹ * ((3 : ℝ≥0∞)⁻¹ + (3 : ℝ≥0∞)⁻¹ + (3 : ℝ≥0∞)⁻¹) = (3 : ℝ≥0∞)⁻¹ := by
    rw [show (3 : ℝ≥0∞)⁻¹ + (3 : ℝ≥0∞)⁻¹ + (3 : ℝ≥0∞)⁻¹ = 3 * (3 : ℝ≥0∞)⁻¹ by ring,
      ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  by_cases hm2 : z = -2
  · subst hm2; simp [h9]
  · by_cases hm1 : z = -1
    · subst hm1
      suffices (3 : ℝ≥0∞)⁻¹ * (3⁻¹ + 3⁻¹) = 2 * 9⁻¹ by simpa using this
      rw [mul_add, h9, ← two_mul]
    · by_cases h0 : z = 0
      · subst h0; simp [h3]
      · by_cases h1 : z = 1
        · subst h1
          suffices (3 : ℝ≥0∞)⁻¹ * (3⁻¹ + 3⁻¹) = 2 * 9⁻¹ by simpa using this
          rw [mul_add, h9, ← two_mul]
        · by_cases h2 : z = 2
          · subst h2; simp [h9]
          · have ha : z - 1 ∉ ({-1, 0, 1} : Finset ℤ) := by simp; omega
            have hb : z ∉ ({-1, 0, 1} : Finset ℤ) := by simp; omega
            have hc : z + 1 ∉ ({-1, 0, 1} : Finset ℤ) := by simp; omega
            simp [ha, hb, hc, hm2, hm1, h0, h1, h2]

private lemma permuted_two_dist_two_eq (z : ℤ) :
    permutedDist (lazyStep (regularTreeGraph 2)) twoSwapPerm (regularTreeRoot 2) 2
        (regularTreeTwoIsoIntLine.symm z) =
      if z = -2 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 then (9 : ℝ≥0∞)⁻¹
      else if z = -1 ∨ z = 0 then 2 * (9 : ℝ≥0∞)⁻¹
      else 0 := by
  rw [permutedDist_succ, permutePMF_apply]
  have hrefl : twoSwapPerm 2 = Equiv.refl _ := rfl
  rw [hrefl, Equiv.refl_symm, Equiv.refl_apply, stepDist_apply, lazyStep_two_tsum,
    permuted_two_dist_one, permuted_two_dist_one, permuted_two_dist_one]
  have h9 : (3 : ℝ≥0∞)⁻¹ * (3 : ℝ≥0∞)⁻¹ = (9 : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]; norm_num
  by_cases hm2 : z = -2
  · subst hm2; simp [h9]
  · by_cases hm1 : z = -1
    · subst hm1
      suffices (3 : ℝ≥0∞)⁻¹ * (3⁻¹ + 3⁻¹) = 2 * 9⁻¹ by simpa using this
      rw [mul_add, h9, ← two_mul]
    · by_cases h0 : z = 0
      · subst h0
        suffices (3 : ℝ≥0∞)⁻¹ * (3⁻¹ + 3⁻¹) = 2 * 9⁻¹ by simpa using this
        rw [mul_add, h9, ← two_mul]
      · by_cases h1 : z = 1
        · subst h1; simp [h9]
        · by_cases h2 : z = 2
          · subst h2; simp [h9]
          · by_cases h3 : z = 3
            · subst h3; simp [h9]
            · by_cases h4 : z = 4
              · subst h4; simp [h9]
              · have ha : z - 1 ∉ ({-1, 0, 3} : Finset ℤ) := by simp; omega
                have hb : z ∉ ({-1, 0, 3} : Finset ℤ) := by simp; omega
                have hc : z + 1 ∉ ({-1, 0, 3} : Finset ℤ) := by simp; omega
                simp [ha, hb, hc, hm2, hm1, h0, h1, h2, h3, h4]

private lemma shannonEntropy_two_supported_Icc (r : PMF (RegularTreeVertex 2))
    (hr : ∀ z : ℤ, z ∉ Finset.Icc (-2 : ℤ) 4 → r (regularTreeTwoIsoIntLine.symm z) = 0) :
    InformationTheory.shannonEntropy r.toMeasure =
      ENNReal.ofReal (∑ z ∈ Finset.Icc (-2 : ℤ) 4,
        Real.negMulLog (r (regularTreeTwoIsoIntLine.symm z)).toReal) := by
  rw [InformationTheory.shannonEntropy_def]
  simp_rw [Measure.real, r.toMeasure_apply_singleton _ (measurableSet_singleton _)]
  rw [← regularTreeTwoIsoIntLine.symm.tsum_eq]
  simp only [RelIso.coe_fn_toEquiv]
  rw [tsum_eq_sum (s := Finset.Icc (-2 : ℤ) 4) fun z hz ↦ by
    rw [hr z hz, ENNReal.toReal_zero, Real.negMulLog_zero, ENNReal.ofReal_zero]]
  rw [← ENNReal.ofReal_sum_of_nonneg fun z _ ↦ Real.negMulLog_nonneg ENNReal.toReal_nonneg
    (ENNReal.toReal_le_of_le_ofReal zero_le_one (ENNReal.ofReal_one.symm ▸ r.coe_le_one _))]

/-- **Section 1.1 Entropy Erratum Counterexample** (`permuted-RW-20.tex`, lines 165–166):
the paper states that $p_t \succ q_t$ implies $H(Y_t) \le H(X_t)$, whereas majorization reverses
the inequality ($H(X_t) \le H(Y_t)$, proved in `shannonEntropy_lazy_le_permutedLazy`). On
$\mathbb{T}_2 \cong \mathbb{Z}$ at time $t = 2$, swapping vertices $1$ and $3$ at time $t = 1$
produces $H(X_2) < H(Y_2)$ strictly, with gap $\frac{1}{3} \log 3 > 0$. -/
theorem shannonEntropy_lazy_two_lt_permutedLazy_two :
    InformationTheory.shannonEntropy
        ((lazyWalkMeasure (regularTreeGraph 2) (regularTreeRoot 2)).map (fun x ↦ x 2)) <
      InformationTheory.shannonEntropy
        ((permutedLazyWalkMeasure (regularTreeGraph 2) twoSwapPerm
          (regularTreeRoot 2)).map (fun y ↦ y 2)) := by
  rw [map_eval_lazyWalkMeasure, map_eval_permutedLazyWalkMeasure,
    shannonEntropy_two_supported_Icc _ (fun z hz ↦ by
      simp only [Finset.mem_Icc, not_and_or, not_le] at hz
      rw [lazy_two_dist_two_eq]
      split_ifs <;> first | rfl | omega),
    shannonEntropy_two_supported_Icc _ (fun z hz ↦ by
      simp only [Finset.mem_Icc, not_and_or, not_le] at hz
      rw [permuted_two_dist_two_eq]
      split_ifs <;> first | rfl | omega)]
  have hIcc : Finset.Icc (-2 : ℤ) 4 = {-2, -1, 0, 1, 2, 3, 4} := by decide
  have h3r : ((3 : ℝ≥0∞)⁻¹).toReal = 1 / 3 := by simp
  have h9r : ((9 : ℝ≥0∞)⁻¹).toReal = 1 / 9 := by simp
  have h29r : (2 * (9 : ℝ≥0∞)⁻¹).toReal = 2 / 9 := by simp [ENNReal.toReal_mul]; norm_num
  have hX : (∑ z ∈ Finset.Icc (-2 : ℤ) 4, Real.negMulLog
      ((permutedDist (lazyStep (regularTreeGraph 2)) (fun _ ↦ Equiv.refl _)
        (regularTreeRoot 2) 2 (regularTreeTwoIsoIntLine.symm z)).toReal)) =
      2 * Real.negMulLog (1 / 9 : ℝ) + 2 * Real.negMulLog (2 / 9 : ℝ) +
        Real.negMulLog (1 / 3 : ℝ) := by
    rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp_rw [lazy_two_dist_two_eq]
    simp [h3r, h9r, h29r]
    ring
  have hY : (∑ z ∈ Finset.Icc (-2 : ℤ) 4, Real.negMulLog
      ((permutedDist (lazyStep (regularTreeGraph 2)) twoSwapPerm
        (regularTreeRoot 2) 2 (regularTreeTwoIsoIntLine.symm z)).toReal)) =
      5 * Real.negMulLog (1 / 9 : ℝ) + 2 * Real.negMulLog (2 / 9 : ℝ) := by
    rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp_rw [permuted_two_dist_two_eq]
    simp [h9r, h29r]
    ring
  have h19 : Real.negMulLog (1 / 9 : ℝ) = (2 / 9 : ℝ) * Real.log 3 := by
    rw [Real.negMulLog, one_div, Real.log_inv,
      show (9 : ℝ) = (3 : ℝ) ^ 2 by norm_num, Real.log_pow]
    ring
  have h13 : Real.negMulLog (1 / 3 : ℝ) = (1 / 3 : ℝ) * Real.log 3 := by
    rw [Real.negMulLog, one_div, Real.log_inv]
    ring
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hX_nn : 0 ≤ 2 * Real.negMulLog (1 / 9 : ℝ) + 2 * Real.negMulLog (2 / 9 : ℝ) +
      Real.negMulLog (1 / 3 : ℝ) := by
    have ha := Real.negMulLog_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 9) (by norm_num : (1 / 9 : ℝ) ≤ 1)
    have hb := Real.negMulLog_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 9) (by norm_num : (2 / 9 : ℝ) ≤ 1)
    have hc := Real.negMulLog_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 / 3 : ℝ) ≤ 1)
    linarith
  rw [hX, hY, ENNReal.ofReal_lt_ofReal_iff (by linarith [h19, h13, hlog3, hX_nn])]
  linarith [h19, h13, hlog3]

/-- Disproof of the literal Section 1.1 entropy reversal claim
(`permuted-RW-20.tex`, lines 165–166). -/
theorem not_forall_shannonEntropy_permutedLazy_le_lazy :
    ¬ ∀ (π : ℕ → Equiv.Perm (RegularTreeVertex 2)) (t : ℕ),
      InformationTheory.shannonEntropy
          ((permutedLazyWalkMeasure (regularTreeGraph 2) π (regularTreeRoot 2)).map
            (fun y ↦ y t)) ≤
        InformationTheory.shannonEntropy
          ((lazyWalkMeasure (regularTreeGraph 2) (regularTreeRoot 2)).map (fun x ↦ x t)) :=
  fun h ↦ (shannonEntropy_lazy_two_lt_permutedLazy_two).not_ge (h twoSwapPerm 2)

end EntropyErratum

section LILConstantErratum

/-- **Section 1.3 Equation `eq:limsup` Erratum Disproof** (`permuted-RW-20.tex`, line 265):
for the paper's translation sequence `lazyBadPerm` on $\mathbb{T}_2 \cong \mathbb{Z}$, in any
process coupling $(X_t, Y_t)$ the almost sure $\limsup$ is $2/\sqrt{3}$ (`thm_lazy_bad`),
refuting the printed constant $\sqrt{3}/2$. -/
theorem lazyBadPerm_limsup_ne_sqrt_three_div_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℕ → RegularTreeVertex 2}
    (hC : IsProcessCoupling P (lazyWalkMeasure (regularTreeGraph 2) (regularTreeRoot 2))
      (permutedLazyWalkMeasure (regularTreeGraph 2) lazyBadPerm (regularTreeRoot 2)) X Y) :
    ∀ᵐ ω ∂P,
      Filter.limsup (fun t : ℕ ↦
        (((regularTreeGraph 2).dist (regularTreeRoot 2) (X ω t) : ℝ) -
          ((regularTreeGraph 2).dist (regularTreeRoot 2) (Y ω t) : ℝ)) /
          Real.sqrt ((t : ℝ) * Real.log (Real.log (t : ℝ)))) atTop ≠
        Real.sqrt 3 / 2 := by
  filter_upwards [thm_lazy_bad hC] with ω hω heq
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hpos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hmul : (2 / Real.sqrt 3) * (2 * Real.sqrt 3) = (Real.sqrt 3 / 2) * (2 * Real.sqrt 3) := by
    rw [← hω.2.2, heq]
  have h4 : (2 / Real.sqrt 3) * (2 * Real.sqrt 3) = 4 := by
    field_simp [hpos.ne']; ring
  have h3 : (Real.sqrt 3 / 2) * (2 * Real.sqrt 3) = 3 := by
    nlinarith [hsq]
  linarith

end LILConstantErratum

section SimpleWalkProofErratum

/-- **Section 4 Proof of `thm:simple` Inequality Erratum** (`permuted-RW-20.tex`, line 670):
for any $d$-regular tree and any root $v_0$, $|B'_1| \le d < 1 + d(d-1)^0$, refuting the middle
inequality $1 + d(d - 1)^n \le |B'_{n+1}|$ at $n = 0$ (even for $d > 2$). The statement of
`thm:simple` holds by bounding $|B_n| \le |B'_{n+1}|$ directly
(`card_ballFinset_le_card_halfBall_succ`). -/
theorem ball_card_le_middle_bound_false_at_zero {V : Type*} (T : SimpleGraph V) [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hReg : T.IsRegularOfDegree d) (v₀ : V) :
    ¬ (1 + d * (d - 1) ^ 0 ≤ (halfBall T hTree v₀ (1 : ℤ)).card) := by
  have hsub : halfBall T hTree v₀ (1 : ℤ) ⊆ T.neighborFinset v₀ := fun v hv ↦ by
    rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, mem_halfBall_nat_iff] at hv
    have hd1 : T.dist v₀ v = 1 := by omega
    rw [mem_neighborFinset]
    exact T.dist_eq_one_iff_adj.mp hd1
  have hle : (halfBall T hTree v₀ (1 : ℤ)).card ≤ d :=
    (Finset.card_le_card hsub).trans_eq ((T.card_neighborFinset_eq_degree v₀).trans (hReg v₀))
  rw [pow_zero, mul_one]
  omega

end SimpleWalkProofErratum

section GammaLazyRemarkErratum

/-- **Section 3 $\gamma$-Lazy Formula Erratum** (`permuted-RW-20.tex`, line 571): the paper's
formula $q'_\gamma = (\gamma - \delta) q + (1 - \gamma + \delta) q'_\delta$ omits the factor
$(1 - \delta)^{-1}$ (`stepDist_gammaLazyStep_toReal` proves the normalized formula); on
$\mathbb{T}_2$ at $q = \delta_{v_0}$, $\delta = 1/3$, $\gamma = 1/2$, evaluation at $v_0$ yields
$1/2 \ne 4/9$. -/
theorem gammaLazy_unnormalized_mix_false :
    let q : PMF (RegularTreeVertex 2) := PMF.pure (regularTreeRoot 2)
    let q'_half := stepDist
      (gammaLazyStep (regularTreeGraph 2) deg_pos_regularTreeTwo
        (1 / 2) (by norm_num) (by norm_num)) q
    let q'_third := stepDist
      (gammaLazyStep (regularTreeGraph 2) deg_pos_regularTreeTwo
        (1 / 3) (by norm_num) (by norm_num)) q
    (q'_half (regularTreeRoot 2)).toReal ≠
      (1 / 2 - 1 / 3 : ℝ) * (q (regularTreeRoot 2)).toReal +
        (1 - 1 / 2 + 1 / 3 : ℝ) * (q'_third (regularTreeRoot 2)).toReal := by
  dsimp only
  have hstep : ∀ (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1),
      (stepDist (gammaLazyStep (regularTreeGraph 2) deg_pos_regularTreeTwo γ hγ0 hγ1)
        (PMF.pure (regularTreeRoot 2)) (regularTreeRoot 2)).toReal = γ := fun γ hγ0 hγ1 ↦ by
    rw [stepDist_apply,
      tsum_eq_single (regularTreeRoot 2) fun u hu ↦ by
        rw [PMF.pure_apply]; split_ifs with h
        · exact absurd h hu
        · rw [zero_mul],
      ENNReal.toReal_mul, PMF.pure_apply, gammaLazyStep_apply]
    simp only [↓reduceIte, ENNReal.toReal_one, one_mul, ENNReal.toReal_ofReal hγ0]
  rw [hstep (1 / 2) (by norm_num) (by norm_num), hstep (1 / 3) (by norm_num) (by norm_num)]
  simp only [PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one]
  norm_num

end GammaLazyRemarkErratum

end Papers.arxiv_2302_00760
