module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Scagliotti, Piero Colli
   Franzone, "A subgradient method with constant step-size for $\ell_1$-composite optimization",
   arXiv:2302.12105, https://arxiv.org/abs/2302.12105v2, DOI:
   https://doi.org/10.1007/s40574-023-00389-1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_12105.Preliminaries

/-!
# Constant-Step Subgradient Method for $\ell_1$-Composite Optimization

This module formalizes the one-dimensional constant-step subgradient oscillation motivation from
the Introduction and the full constant-step subgradient method and convergence theory of Section 2
for $\ell_1$-penalized convex composite objectives `f x = g x + γ * ∑ i, |x i|` on
`EuclideanSpace ℝ (Fin n)`:

1. **One-dimensional constant-step oscillation on $|\cdot|$**: uniqueness of the subgradient
   `{Real.sign x}` away from `0`, non-hitting of integer multiples `r * h` for
   `absSubgradIter h x₀`, uniform separation `∃ δ > 0, ∀ k, δ ≤ |x_k|`, and eventual strict
   2-periodic sign oscillation whenever `0 < h` and `x₀ ∉ h * ℤ`.
2. **Coordinate sign-crossing subgradient algorithm**: branching identities and finite-step
   exact-zero stabilization contrast theorem on the one-dimensional objective `x ↦ γ |x|` for
   `subgradStep` and `subgradIter`.
3. **Linear convergence analysis**: properties of the contraction factor `subgradRate L μ`, Case 1
   coordinate sign-preserving decrease, Case 2 Phase 1 admissibility and step-fraction bounds,
   Case 2 Phase 2 admissibility, gradient-difference bound, combined Phase 1 + Phase 2 decrease at
   step size `h = 1 / L`, single-step and iterative linear convergence under the nonsmooth
   Polyak–Łojasiewicz inequality, and global linear convergence with unique minimizer under
   $\mu$-strong convexity of `g` and $L$-Lipschitz continuity of `gradient g` (`L > μ > 0`).

## Main declarations

- **1D oscillation**: `Papers.arxiv_2302_12105.absSubgradIter_eq_iterate`,
  `Papers.arxiv_2302_12105.hilbertSubdiff_abs_of_ne_zero`,
  `Papers.arxiv_2302_12105.absSubgradIter_ne_int_mul`,
  `Papers.arxiv_2302_12105.exists_pos_le_abs_absSubgradIter`,
  `Papers.arxiv_2302_12105.eventually_oscillates_absSubgradIter`.
- **Algorithm branching & 1D stabilization**:
  `Papers.arxiv_2302_12105.subgradStep_of_forall_sign_nonneg`,
  `Papers.arxiv_2302_12105.subgradStep_of_exists_sign_neg`,
  `Papers.arxiv_2302_12105.f_subgradStep_eq_min_of_exists_sign_neg`,
  `Papers.arxiv_2302_12105.subgradIter_eq_iterate`,
  `Papers.arxiv_2302_12105.exists_subgradIter_eq_zero_of_one_dim`.
- **Contraction rate & descent bounds**:
  `Papers.arxiv_2302_12105.subgradRate_eq_inv_one_add`,
  `Papers.arxiv_2302_12105.subgradRate_pos`,
  `Papers.arxiv_2302_12105.subgradRate_lt_one`,
  `Papers.arxiv_2302_12105.subgradRate_mem_Ioo`,
  `Papers.arxiv_2302_12105.isAdmissibleDecreaseDir_subgradTemp_sub`,
  `Papers.arxiv_2302_12105.l1Composite_subgradTemp_le`,
  `Papers.arxiv_2302_12105.l1Composite_subgradTemp_inv_le`,
  `Papers.arxiv_2302_12105.phase1StepFrac_mem_Icc`,
  `Papers.arxiv_2302_12105.subgradPhase1Pt_sub_apply_of_mem`,
  `Papers.arxiv_2302_12105.isAdmissibleDecreaseDir_subgradPhase1Pt_sub`,
  `Papers.arxiv_2302_12105.l1Composite_subgradPhase1Pt_le`,
  `Papers.arxiv_2302_12105.isAdmissibleDecreaseDir_subgradPhase2Dir`,
  `Papers.arxiv_2302_12105.subgradPhase2Dir_add_smul_minNormSubgrad_apply`,
  `Papers.arxiv_2302_12105.norm_subgradPhase2Dir_add_smul_sq_le`,
  `Papers.arxiv_2302_12105.l1Composite_subgradPhase2Pt_inv_le`.
- **Convergence theorems**:
  `Papers.arxiv_2302_12105.l1Composite_subgradStep_sub_le_of_pl`,
  `Papers.arxiv_2302_12105.l1Composite_subgradIter_sub_le_of_pl`,
  `Papers.arxiv_2302_12105.l1Composite_subgradStep_sub_le`,
  `Papers.arxiv_2302_12105.l1Composite_subgradIter_sub_le`,
  `Papers.arxiv_2302_12105.existsUnique_isMinOn_and_subgradIter_lin_conv`.

## Source correspondence

Anchored to `sub_arxiv_2.tex` (`arXiv:2302.12105v2`, Introduction
lines 90–103 and Section 2 , lines 386–736):

-  and 1D oscillation example (lines 91–102):
  `Papers.arxiv_2302_12105.absSubgradStep`, `Papers.arxiv_2302_12105.absSubgradIter`,
  `Papers.arxiv_2302_12105.hilbertSubdiff_abs_of_ne_zero`,
  `Papers.arxiv_2302_12105.absSubgradIter_ne_int_mul`,
  `Papers.arxiv_2302_12105.exists_pos_le_abs_absSubgradIter`,
  `Papers.arxiv_2302_12105.eventually_oscillates_absSubgradIter`.
- , , ,
  , ,  (lines 408–522):
  `Papers.arxiv_2302_12105.subgradTemp`, `Papers.arxiv_2302_12105.signCrossCoords`,
  `Papers.arxiv_2302_12105.subgradPhase1Pt`, `Papers.arxiv_2302_12105.subgradPhase2Dir`,
  `Papers.arxiv_2302_12105.subgradPhase2Pt`, `Papers.arxiv_2302_12105.subgradStep`,
  `Papers.arxiv_2302_12105.subgradIter`,
  `Papers.arxiv_2302_12105.exists_subgradIter_eq_zero_of_one_dim`.
- Case 1 & Phase 1 / Phase 2 estimates , ,
  , , ,
   (lines 457–695):
  `Papers.arxiv_2302_12105.isAdmissibleDecreaseDir_subgradTemp_sub`,
  `Papers.arxiv_2302_12105.l1Composite_subgradTemp_le`,
  `Papers.arxiv_2302_12105.l1Composite_subgradTemp_inv_le`,
  `Papers.arxiv_2302_12105.phase1StepFrac`, `Papers.arxiv_2302_12105.phase1StepFrac_mem_Icc`,
  `Papers.arxiv_2302_12105.isAdmissibleDecreaseDir_subgradPhase1Pt_sub`,
  `Papers.arxiv_2302_12105.l1Composite_subgradPhase1Pt_le`,
  `Papers.arxiv_2302_12105.isAdmissibleDecreaseDir_subgradPhase2Dir`,
  `Papers.arxiv_2302_12105.subgradPhase2Dir_add_smul_minNormSubgrad_apply`,
  `Papers.arxiv_2302_12105.norm_subgradPhase2Dir_add_smul_sq_le`,
  `Papers.arxiv_2302_12105.l1Composite_subgradPhase2Pt_inv_le`.
- ,  (lines 440–446, 696–730) and the PL
  relaxation remark (lines 732–735): `Papers.arxiv_2302_12105.subgradRate`,
  `Papers.arxiv_2302_12105.l1Composite_subgradStep_sub_le_of_pl`,
  `Papers.arxiv_2302_12105.l1Composite_subgradIter_sub_le_of_pl`,
  `Papers.arxiv_2302_12105.l1Composite_subgradStep_sub_le`,
  `Papers.arxiv_2302_12105.l1Composite_subgradIter_sub_le`,
  `Papers.arxiv_2302_12105.existsUnique_isMinOn_and_subgradIter_lin_conv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_12105

open Filter Set
open scoped InnerProductSpace

/-! ### 1. One-dimensional constant-step subgradient oscillation on $|\cdot|$ -/

section OneDimOscillation

/-- Iteration form of `Papers.arxiv_2302_12105.absSubgradIter` in terms of `Function.iterate`. -/
theorem absSubgradIter_eq_iterate (h x₀ : ℝ) (k : ℕ) :
    absSubgradIter h x₀ k = (absSubgradStep h)^[k] x₀ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [absSubgradIter_succ, Function.iterate_succ_apply', ih]

/-- Away from `0`, the Hilbert subdifferential of `fun t : ℝ ↦ |t|` is the singleton
`{Real.sign x}`. -/
theorem hilbertSubdiff_abs_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    Optimization.hilbertSubdiff (fun t : ℝ ↦ |t|) x = {Real.sign x} := by
  ext p
  rw [Optimization.mem_hilbertSubdiff_iff, Set.mem_singleton_iff]
  simp only [RCLike.inner_apply, conj_trivial]
  constructor
  · intro hp
    have h0 := hp 0
    have h2 := hp (2 * x)
    simp only [abs_zero, zero_sub] at h0
    rw [show 2 * x - x = x by ring, abs_mul, abs_two] at h2
    have hpx : p * x = |x| := by linarith
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · rw [Real.sign_of_neg hlt]; rw [abs_of_neg hlt] at hpx
      exact mul_right_cancel₀ hlt.ne (by linarith)
    · rw [Real.sign_of_pos hgt]; rw [abs_of_pos hgt] at hpx
      exact mul_right_cancel₀ hgt.ne' (by linarith)
  · rintro rfl y
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · rw [Real.sign_of_neg hlt, abs_of_neg hlt]; linarith [neg_le_abs y]
    · rw [Real.sign_of_pos hgt, abs_of_pos hgt]; linarith [le_abs_self y]

/-- If `x₀` is not an integer multiple of `h`, then no iterate `absSubgradIter h x₀ k` equals an
integer multiple of `h` (and in particular every iterate is nonzero). -/
theorem absSubgradIter_ne_int_mul {h x₀ : ℝ} (hx₀ : ∀ r : ℤ, x₀ ≠ r * h) (k : ℕ) (r : ℤ) :
    absSubgradIter h x₀ k ≠ r * h := by
  induction k generalizing r with
  | zero => exact hx₀ r
  | succ k ih =>
    intro heq
    have hne : absSubgradIter h x₀ k ≠ 0 := by simpa using ih 0
    rw [absSubgradIter_succ, absSubgradStep_apply] at heq
    rcases Real.sign_apply_eq_of_ne_zero _ hne with hs | hs
    · rw [hs] at heq; exact ih (r - 1) (by push_cast; linarith)
    · rw [hs] at heq; exact ih (r + 1) (by push_cast; linarith)

private lemma absSubgradIter_exists_int_shift {h x₀ : ℝ} (k : ℕ) :
    ∃ m : ℤ, absSubgradIter h x₀ k = x₀ + m * h := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨m, hm⟩ := ih
    rw [absSubgradIter_succ, absSubgradStep_apply]
    rcases lt_trichotomy (absSubgradIter h x₀ k) 0 with hlt | heq | hgt
    · rw [Real.sign_of_neg hlt, hm]; exact ⟨m + 1, by push_cast; ring⟩
    · rw [heq] at hm; rw [heq, Real.sign_zero]; exact ⟨m, by linarith⟩
    · rw [Real.sign_of_pos hgt, hm]; exact ⟨m - 1, by push_cast; ring⟩

/-- When `0 < h` and `x₀` is not an integer multiple of `h`, the sequence `absSubgradIter h x₀`
remains uniformly separated from `0`. -/
theorem exists_pos_le_abs_absSubgradIter {h x₀ : ℝ} (hh : 0 < h)
    (hx₀ : ∀ r : ℤ, x₀ ≠ r * h) :
    ∃ δ > 0, ∀ k : ℕ, δ ≤ |absSubgradIter h x₀ k| := by
  set r₀ : ℤ := ⌊x₀ / h⌋
  have hr₀_lt : (r₀ : ℝ) * h < x₀ :=
    lt_of_le_of_ne ((le_div_iff₀ hh).mp (Int.floor_le (x₀ / h))) (hx₀ r₀).symm
  have hlt_r₀ : x₀ < ((r₀ : ℝ) + 1) * h := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (x₀ / h))
  refine ⟨min (x₀ - (r₀ : ℝ) * h) (((r₀ : ℝ) + 1) * h - x₀),
    lt_min (sub_pos.mpr hr₀_lt) (sub_pos.mpr hlt_r₀), fun k ↦ ?_⟩
  obtain ⟨m, hm⟩ := absSubgradIter_exists_int_shift (h := h) (x₀ := x₀) k
  rw [hm]
  rcases le_or_gt (-m) r₀ with hle | hgt
  · have hm_le : ((-m : ℤ) : ℝ) * h ≤ (r₀ : ℝ) * h :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hle) hh.le
    push_cast at hm_le
    exact (min_le_left _ _).trans
      ((by linarith : x₀ - (r₀ : ℝ) * h ≤ x₀ + m * h).trans (le_abs_self _))
  · have hm_le : ((r₀ : ℝ) + 1) * h ≤ ((-m : ℤ) : ℝ) * h :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Int.add_one_le_of_lt hgt) hh.le
    push_cast at hm_le
    exact (min_le_right _ _).trans
      ((by linarith : ((r₀ : ℝ) + 1) * h - x₀ ≤ -(x₀ + m * h)).trans (neg_le_abs _))

private lemma absSubgradStep_oscillates_of_abs_lt {h x : ℝ} (hx_ne : x ≠ 0) (hx_lt : |x| < h) :
    absSubgradStep h x * x < 0 ∧ absSubgradStep h (absSubgradStep h x) = x ∧
      |absSubgradStep h x| < h ∧ absSubgradStep h x ≠ 0 := by
  have hx_bounds := abs_lt.mp hx_lt
  rcases lt_or_gt_of_ne hx_ne with hneg | hpos
  · have hx1 : absSubgradStep h x = x + h := by
      rw [absSubgradStep_apply, Real.sign_of_neg hneg]; ring
    have hx1_pos : 0 < absSubgradStep h x := by linarith
    refine ⟨mul_neg_of_pos_of_neg hx1_pos hneg,
      by rw [absSubgradStep_apply, Real.sign_of_pos hx1_pos, hx1]; ring,
      by rw [abs_of_pos hx1_pos, hx1]; linarith, hx1_pos.ne'⟩
  · have hx1 : absSubgradStep h x = x - h := by
      rw [absSubgradStep_apply, Real.sign_of_pos hpos]; ring
    have hx1_neg : absSubgradStep h x < 0 := by linarith
    refine ⟨mul_neg_of_neg_of_pos hx1_neg hpos,
      by rw [absSubgradStep_apply, Real.sign_of_neg hx1_neg, hx1]; ring,
      by rw [abs_of_neg hx1_neg, hx1]; linarith, hx1_neg.ne⟩

/-- When `0 < h` and `x₀` is not an integer multiple of `h`, the sequence `absSubgradIter h x₀`
eventually enters `(-h, h)` and alternates sign with strict 2-periodicity. -/
theorem eventually_oscillates_absSubgradIter {h x₀ : ℝ} (hh : 0 < h)
    (hx₀ : ∀ r : ℤ, x₀ ≠ r * h) :
    ∃ N : ℕ, ∀ k ≥ N,
      absSubgradIter h x₀ (k + 1) * absSubgradIter h x₀ k < 0 ∧
        absSubgradIter h x₀ (k + 2) = absSubgradIter h x₀ k := by
  have hstep_ge : ∀ x : ℝ, h ≤ |x| → |absSubgradStep h x| = |x| - h := fun x hx ↦ by
    rcases le_total 0 x with hx_nn | hx_np
    · have hx_pos : 0 < x := hh.trans_le (by simpa [abs_of_nonneg hx_nn] using hx)
      rw [absSubgradStep_apply, Real.sign_of_pos hx_pos, mul_one, abs_of_pos hx_pos]
      rw [abs_of_pos hx_pos] at hx; rw [abs_of_nonneg (by linarith)]
    · have hx_neg : x < 0 := by linarith [show h ≤ -x by simpa [abs_of_nonpos hx_np] using hx]
      rw [absSubgradStep_apply, Real.sign_of_neg hx_neg, mul_neg_one, sub_neg_eq_add,
        abs_of_neg hx_neg]
      rw [abs_of_neg hx_neg] at hx; rw [abs_of_nonpos (by linarith)]; ring
  have hex : ∃ N : ℕ, |absSubgradIter h x₀ N| < h := by
    by_contra hnone; push Not at hnone
    have hnorm : ∀ k : ℕ, |absSubgradIter h x₀ k| = |x₀| - k * h := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [absSubgradIter_succ, hstep_ge _ (hnone k), ih]; push_cast; ring
    obtain ⟨M, hM⟩ := exists_nat_gt (|x₀| / h)
    linarith [hnorm M, abs_nonneg (absSubgradIter h x₀ M), (div_lt_iff₀ hh).mp hM]
  obtain ⟨N, hN⟩ := hex
  have hosc_add : ∀ m : ℕ,
      |absSubgradIter h x₀ (N + m)| < h ∧
        absSubgradIter h x₀ (N + m + 1) * absSubgradIter h x₀ (N + m) < 0 ∧
        absSubgradIter h x₀ (N + m + 2) = absSubgradIter h x₀ (N + m) := fun m ↦ by
    induction m with
    | zero =>
      have hne : absSubgradIter h x₀ N ≠ 0 := by simpa using absSubgradIter_ne_int_mul hx₀ N 0
      obtain ⟨hmul, hper, _, _⟩ := absSubgradStep_oscillates_of_abs_lt hne hN
      exact ⟨hN, by simpa using hmul, by simpa using hper⟩
    | succ m ih =>
      have hne : absSubgradIter h x₀ (N + m) ≠ 0 := by
        simpa using absSubgradIter_ne_int_mul hx₀ (N + m) 0
      obtain ⟨_, _, hm1_lt, hm1_ne⟩ := absSubgradStep_oscillates_of_abs_lt hne ih.1
      have hm1_lt' : |absSubgradIter h x₀ (N + (m + 1))| < h := by
        simpa only [← Nat.add_assoc, absSubgradIter_succ] using hm1_lt
      have hm1_ne' : absSubgradIter h x₀ (N + (m + 1)) ≠ 0 := by
        simpa only [← Nat.add_assoc, absSubgradIter_succ] using hm1_ne
      obtain ⟨hmul, hper, _, _⟩ := absSubgradStep_oscillates_of_abs_lt hm1_ne' hm1_lt'
      exact ⟨hm1_lt', by simpa only [absSubgradIter_succ] using hmul,
        by simpa only [absSubgradIter_succ] using hper⟩
  exact ⟨N, fun k hk ↦ by
    obtain ⟨_, hmul, hper⟩ := hosc_add (k - N)
    rw [Nat.add_sub_of_le hk] at hmul hper; exact ⟨hmul, hper⟩⟩

end OneDimOscillation

/-! ### 2. Constant-step subgradient algorithm for $\ell_1$-composite optimization -/

section Algorithm1

variable {n : ℕ}

/-- When no coordinate strictly changes sign along the provisional step, `subgradStep` returns
`subgradTemp f h x`. -/
theorem subgradStep_of_forall_sign_nonneg {f : EuclideanSpace ℝ (Fin n) → ℝ} {h : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : ∀ i : Fin n, 0 ≤ Real.sign (subgradTemp f h x i * x i)) :
    subgradStep f h x = subgradTemp f h x := by rw [subgradStep_def]; exact ite_eq_left hx

/-- When some coordinate strictly changes sign along the provisional step, `subgradStep` chooses the
Phase 1 or Phase 2 candidate with smaller objective value. -/
theorem subgradStep_of_exists_sign_neg {f : EuclideanSpace ℝ (Fin n) → ℝ} {h : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : ∃ i : Fin n, Real.sign (subgradTemp f h x i * x i) < 0) :
    subgradStep f h x =
      if f (subgradPhase1Pt f h x) < f (subgradPhase2Pt f h x) then
        subgradPhase1Pt f h x
      else subgradPhase2Pt f h x := by
  rw [subgradStep_def]
  exact ite_eq_right fun hfa ↦ let ⟨i, hi⟩ := hx; not_lt_of_ge (hfa i) hi

/-- Objective value identity in Case 2: when some coordinate strictly changes sign,
`f (subgradStep f h x) = min (f (subgradPhase1Pt f h x)) (f (subgradPhase2Pt f h x))`. -/
theorem f_subgradStep_eq_min_of_exists_sign_neg {f : EuclideanSpace ℝ (Fin n) → ℝ} {h : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : ∃ i : Fin n, Real.sign (subgradTemp f h x i * x i) < 0) :
    f (subgradStep f h x) = min (f (subgradPhase1Pt f h x)) (f (subgradPhase2Pt f h x)) := by
  rw [subgradStep_of_exists_sign_neg hx]
  by_cases hlt : f (subgradPhase1Pt f h x) < f (subgradPhase2Pt f h x)
  · rw [ite_eq_left hlt, min_eq_left hlt.le]
  · rw [ite_eq_right hlt, min_eq_right (not_lt.mp hlt)]

/-- Iteration form of `Papers.arxiv_2302_12105.subgradIter` in terms of `Function.iterate`. -/
theorem subgradIter_eq_iterate (f : EuclideanSpace ℝ (Fin n) → ℝ) (h : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    subgradIter f h x₀ k = (subgradStep f h)^[k] x₀ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [subgradIter_succ, Function.iterate_succ_apply', ih]

end Algorithm1

/-- Contrast with the oscillating one-dimensional subgradient example: on
`EuclideanSpace ℝ (Fin 1)` with objective `l1Composite (fun _ ↦ 0) γ` (`0 < γ`) and any constant
step size `0 < h`, every trajectory of `subgradIter` stabilizes at `0` in finitely many steps. -/
theorem exists_subgradIter_eq_zero_of_one_dim {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h)
    (x₀ : EuclideanSpace ℝ (Fin 1)) :
    ∃ N : ℕ, ∀ k ≥ N, subgradIter (l1Composite (fun _ ↦ 0) γ) h x₀ k = 0 := by
  set g : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 0
  set f : EuclideanSpace ℝ (Fin 1) → ℝ := l1Composite g γ
  have hg_conv : ConvexOn ℝ Set.univ g := convexOn_const 0 convex_univ
  have hg_diff : Differentiable ℝ g := differentiable_const 0
  have hgrad0 : ∀ x : EuclideanSpace ℝ (Fin 1), gradient g x = 0 := fun x ↦
    (hasGradientAt_const x (0 : ℝ)).gradient
  have hmin_zero : minNormSubgrad f 0 0 = 0 := by
    rw [minNormSubgrad_l1Composite_of_eq_zero hg_conv hg_diff hγ.le (by simp), hgrad0]; simp
  have htemp_ne : ∀ (x : EuclideanSpace ℝ (Fin 1)), x 0 ≠ 0 →
      subgradTemp f h x 0 = x 0 - h * (γ * Real.sign (x 0)) ∧
        subgradTemp f h x 0 * x 0 = |x 0| * (|x 0| - h * γ) := fun x hzero ↦ by
    have ht : subgradTemp f h x 0 = x 0 - h * (γ * Real.sign (x 0)) := by
      rw [subgradTemp_apply, minNormSubgrad_l1Composite_of_ne_zero hg_conv hg_diff hγ.le hzero,
        hgrad0]; simp
    refine ⟨ht, ?_⟩
    rw [ht]
    rcases lt_or_gt_of_ne hzero with hlt | hgt
    · rw [Real.sign_of_neg hlt, abs_of_neg hlt]; ring
    · rw [Real.sign_of_pos hgt, abs_of_pos hgt]; ring
  have hstep_le : ∀ x : EuclideanSpace ℝ (Fin 1), |x 0| ≤ h * γ → subgradStep f h x = 0 := by
    intro x hx
    by_cases hzero : x 0 = 0
    · have hx0 : x = 0 := by ext i; rw [Fin.eq_zero i, hzero]; rfl
      have htemp0 : subgradTemp f h 0 = 0 := by
        ext i; rw [Fin.eq_zero i, subgradTemp_apply, hmin_zero]; simp
      have hcond : ∀ i : Fin 1,
          0 ≤ Real.sign (subgradTemp f h 0 i * (0 : EuclideanSpace ℝ (Fin 1)) i) :=
        fun i ↦ by simp [htemp0]
      rw [hx0, subgradStep_of_forall_sign_nonneg hcond, htemp0]
    · obtain ⟨_, hprod⟩ := htemp_ne x hzero
      rcases hx.eq_or_lt with heq | hlt
      · have htemp0 : subgradTemp f h x 0 = 0 :=
          ((mul_eq_zero.mp (by rw [hprod, heq, sub_self, mul_zero])).resolve_right hzero)
        have hcond : ∀ i : Fin 1, 0 ≤ Real.sign (subgradTemp f h x i * x i) := fun i ↦ by
          rw [Fin.eq_zero i, htemp0, zero_mul, Real.sign_zero]
        rw [subgradStep_of_forall_sign_nonneg hcond]; ext i; rw [Fin.eq_zero i, htemp0]; rfl
      · have hprod_neg : subgradTemp f h x 0 * x 0 < 0 :=
          hprod ▸ mul_neg_of_pos_of_neg (abs_pos.mpr hzero) (sub_neg.mpr hlt)
        have hneg : ∃ i : Fin 1, Real.sign (subgradTemp f h x i * x i) < 0 :=
          ⟨0, by rw [Real.sign_of_neg hprod_neg]; norm_num⟩
        have hcross0 : (0 : Fin 1) ∈ signCrossCoords f h x := by
          rw [mem_signCrossCoords_iff, Real.sign_of_neg hprod_neg]; norm_num
        have hp1 : subgradPhase1Pt f h x = 0 := by
          ext i; rw [Fin.eq_zero i, subgradPhase1Pt_apply, ite_eq_left hcross0]; rfl
        have hp2 : subgradPhase2Pt f h x = 0 := by
          ext i; rw [Fin.eq_zero i, subgradPhase2Pt_apply, subgradPhase2Dir_apply,
            ite_eq_left hcross0, hp1]; simp [hmin_zero]
        rw [subgradStep_of_exists_sign_neg hneg, hp1, hp2, ite_self]
  have hstep_gt : ∀ x : EuclideanSpace ℝ (Fin 1), h * γ < |x 0| →
      |(subgradStep f h x) 0| = |x 0| - h * γ := fun x hx ↦ by
    have hzero : x 0 ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hx; linarith [mul_pos hh hγ]
    obtain ⟨htemp_val, hprod⟩ := htemp_ne x hzero
    have hprod_pos : 0 < subgradTemp f h x 0 * x 0 :=
      hprod ▸ mul_pos (abs_pos.mpr hzero) (sub_pos.mpr hx)
    have hcond : ∀ i : Fin 1, 0 ≤ Real.sign (subgradTemp f h x i * x i) := fun i ↦ by
      rw [Fin.eq_zero i, Real.sign_of_pos hprod_pos]; norm_num
    rw [subgradStep_of_forall_sign_nonneg hcond, htemp_val]
    rcases lt_or_gt_of_ne hzero with hlt | hgt
    · rw [abs_of_neg hlt] at hx
      rw [Real.sign_of_neg hlt, abs_of_neg hlt,
        show x 0 - h * (γ * (-1)) = x 0 + h * γ by ring, abs_of_nonpos (by linarith)]; ring
    · rw [abs_of_pos hgt] at hx
      rw [Real.sign_of_pos hgt, abs_of_pos hgt, mul_one, abs_of_nonneg (by linarith)]
  have hhit : ∃ N : ℕ, |subgradIter f h x₀ N 0| ≤ h * γ := by
    by_contra hnone; push Not at hnone
    have hnorm : ∀ k : ℕ, |subgradIter f h x₀ k 0| = |x₀ 0| - k * (h * γ) := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [subgradIter_succ, hstep_gt _ (hnone k), ih]; push_cast; ring
    obtain ⟨M, hM⟩ := exists_nat_gt (|x₀ 0| / (h * γ))
    linarith [hnorm M, abs_nonneg (subgradIter f h x₀ M 0), (div_lt_iff₀ (mul_pos hh hγ)).mp hM]
  obtain ⟨N, hN⟩ := hhit
  have hzero_from : ∀ m : ℕ, subgradIter f h x₀ (N + 1 + m) = 0 := fun m ↦ by
    induction m with
    | zero => rw [Nat.add_zero, subgradIter_succ]; exact hstep_le _ hN
    | succ m ih =>
      rw [← Nat.add_assoc, subgradIter_succ, ih]; exact hstep_le 0 (by simp [(mul_pos hh hγ).le])
  exact ⟨N + 1, fun k hk ↦ by rw [← Nat.add_sub_of_le hk]; exact hzero_from (k - (N + 1))⟩

/-! ### 3. Linear contraction rate, descent estimates, and convergence theorem -/

section Rate

/-- For `0 < μ` and `0 < L`, `subgradRate L μ` simplifies to `(1 + μ / L)⁻¹`. -/
theorem subgradRate_eq_inv_one_add {L μ : ℝ} (hμ : 0 < μ) (hL : 0 < L) :
    subgradRate L μ = (1 + μ / L)⁻¹ := by
  rw [subgradRate_def, max_eq_right]
  have ht : 0 < μ / L := div_pos hμ hL
  rw [← one_div, le_div_iff₀ (by positivity)]
  nlinarith

/-- The contraction factor `subgradRate L μ` is strictly positive for all `L, μ : ℝ`. -/
theorem subgradRate_pos (L μ : ℝ) : 0 < subgradRate L μ := by
  rw [subgradRate_def]
  rcases le_or_gt (μ / L) 0 with hle | hgt
  · exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
  · exact lt_of_lt_of_le (inv_pos.mpr (by linarith)) (le_max_right _ _)

/-- For `0 < μ` and `0 < L`, `subgradRate L μ` is strictly less than `1`. -/
theorem subgradRate_lt_one {L μ : ℝ} (hμ : 0 < μ) (hL : 0 < L) :
    subgradRate L μ < 1 := by
  rw [subgradRate_eq_inv_one_add hμ hL]
  exact inv_lt_one_of_one_lt₀ (by linarith [div_pos hμ hL])

/-- For `0 < μ` and `0 < L`, `subgradRate L μ` lies in the open unit interval `(0, 1)`. -/
theorem subgradRate_mem_Ioo {L μ : ℝ} (hμ : 0 < μ) (hL : 0 < L) :
    subgradRate L μ ∈ Set.Ioo 0 1 :=
  ⟨subgradRate_pos L μ, subgradRate_lt_one hμ hL⟩

end Rate

section ConvergenceAnalysis

variable {n : ℕ}

private lemma pos_of_real_sign_pos {a : ℝ} (ha : 0 < Real.sign a) : 0 < a :=
  lt_of_not_ge fun hle ↦ by
    rcases hle.lt_or_eq with hneg | rfl
    · rw [Real.sign_of_neg hneg] at ha; linarith
    · rw [Real.sign_zero] at ha; linarith

private lemma nonneg_of_real_sign_nonneg {a : ℝ} (ha : 0 ≤ Real.sign a) : 0 ≤ a := by
  by_contra hlt; push Not at hlt; rw [Real.sign_of_neg hlt] at ha; linarith

private lemma nonpos_of_real_sign_nonpos {a : ℝ} (ha : Real.sign a ≤ 0) : a ≤ 0 := by
  by_contra hgt; push Not at hgt; rw [Real.sign_of_pos hgt] at ha; linarith

/-- Case 1 admissibility: when `0 ≤ h` and no coordinate strictly changes sign along the provisional
step `subgradTemp f h x`, the displacement `-h • minNormSubgrad f x` is an admissible decrease
direction at `x`. -/
theorem isAdmissibleDecreaseDir_subgradTemp_sub {f : EuclideanSpace ℝ (Fin n) → ℝ} {h : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hh : 0 ≤ h)
    (hx : ∀ i : Fin n, 0 ≤ Real.sign (subgradTemp f h x i * x i)) :
    IsAdmissibleDecreaseDir f x (-h • minNormSubgrad f x) := by
  rw [isAdmissibleDecreaseDir_iff]
  have hprod : ∀ i : Fin n, 0 ≤ subgradTemp f h x i * x i :=
    fun i ↦ nonneg_of_real_sign_nonneg (hx i)
  have hadd : ∀ i : Fin n, x i + (-h • minNormSubgrad f x) i = subgradTemp f h x i :=
    fun i ↦ by simp [subgradTemp_apply, sub_eq_add_neg]
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun i _ hm ↦ ?_, fun i _ hm ↦ ?_, fun i _ hm ↦ ?_⟩
  · rw [hadd i]; exact nonneg_of_mul_nonneg_left (hprod i) (mem_posCoords_iff.mp hi)
  · rw [hadd i]; nlinarith [hprod i, mem_negCoords_iff.mp hi]
  · simp [hm]
  · simp only [PiLp.smul_apply, neg_smul, PiLp.neg_apply, smul_eq_mul]; nlinarith
  · simp only [PiLp.smul_apply, neg_smul, PiLp.neg_apply, smul_eq_mul]; nlinarith

/-- Case 1 quadratic decrease bound for arbitrary step size `0 ≤ h` when no coordinate strictly
changes sign along `subgradTemp (l1Composite g γ) h x`. -/
theorem l1Composite_subgradTemp_le {g : EuclideanSpace ℝ (Fin n) → ℝ} {γ L h : ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g)
    (hγ : 0 ≤ γ) (hL : 0 ≤ L) (hg_lip : LipschitzWith L.toNNReal (gradient g))
    (hh : 0 ≤ h) {x : EuclideanSpace ℝ (Fin n)}
    (hx : ∀ i : Fin n, 0 ≤ Real.sign (subgradTemp (l1Composite g γ) h x i * x i)) :
    l1Composite g γ (subgradTemp (l1Composite g γ) h x) ≤
      l1Composite g γ x - (h - h ^ 2 / 2 * L) * ‖minNormSubgrad (l1Composite g γ) x‖ ^ 2 := by
  have hdec := l1Composite_add_le_of_isAdmissibleDecreaseDir hg_conv hg_diff hγ hL hg_lip
    (isAdmissibleDecreaseDir_subgradTemp_sub hh hx)
  rw [show x + (-h • minNormSubgrad (l1Composite g γ) x) =
      subgradTemp (l1Composite g γ) h x by rw [subgradTemp_def, sub_eq_add_neg, neg_smul],
    inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, norm_neg,
    Real.norm_of_nonneg hh, mul_pow] at hdec
  linarith

/-- Case 1 decrease bound at step size `h = 1 / L` (`0 < L`): when no coordinate strictly changes
sign along `subgradTemp (l1Composite g γ) (1 / L) x`, the objective drops by at least
`1 / (2 * L) * ‖minNormSubgrad (l1Composite g γ) x‖ ^ 2`. -/
theorem l1Composite_subgradTemp_inv_le {g : EuclideanSpace ℝ (Fin n) → ℝ} {γ L : ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g)
    (hγ : 0 ≤ γ) (hL : 0 < L) (hg_lip : LipschitzWith L.toNNReal (gradient g))
    {x : EuclideanSpace ℝ (Fin n)}
    (hx : ∀ i : Fin n, 0 ≤ Real.sign (subgradTemp (l1Composite g γ) (1 / L) x i * x i)) :
    l1Composite g γ (subgradTemp (l1Composite g γ) (1 / L) x) ≤
      l1Composite g γ x - 1 / (2 * L) * ‖minNormSubgrad (l1Composite g γ) x‖ ^ 2 := by
  have hdec := l1Composite_subgradTemp_le hg_conv hg_diff hγ hL.le hg_lip (by positivity) hx
  rwa [show (1 / L - (1 / L) ^ 2 / 2 * L) = 1 / (2 * L) by field_simp [hL.ne']; ring] at hdec

/-- On every coordinate `i ∈ signCrossCoords f h x`, the Phase 1 fraction `phase1StepFrac f h x i`
belongs to `[0, 1]`. -/
theorem phase1StepFrac_mem_Icc {f : EuclideanSpace ℝ (Fin n) → ℝ} {h : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {i : Fin n} (hi : i ∈ signCrossCoords f h x) :
    phase1StepFrac f h x i ∈ Set.Icc 0 1 := by
  rw [phase1StepFrac_def]
  by_cases hzero : h = 0 ∨ minNormSubgrad f x i = 0
  · simp [hzero]
  · rw [ite_eq_right hzero]; push Not at hzero
    have hprod := nonpos_of_real_sign_nonpos (mem_signCrossCoords_iff.mp hi)
    rw [subgradTemp_apply] at hprod
    set b : ℝ := h * minNormSubgrad f x i
    have hb_ne : b ≠ 0 := mul_ne_zero hzero.1 hzero.2
    have hfrac_sq : (x i / b) ^ 2 ≤ x i / b := by
      rw [div_pow, show x i / b = (x i * b) / b ^ 2 by field_simp [hb_ne]]
      exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg b)
    exact ⟨by by_contra hlt; push Not at hlt; linarith [sq_nonneg (x i / b)],
      by by_contra hgt; push Not at hgt; nlinarith⟩

/-- Phase 1 coordinate displacement identity on `i ∈ signCrossCoords f h x`:
`subgradPhase1Pt f h x i - x i = -(phase1StepFrac f h x i * h * minNormSubgrad f x i)`. -/
theorem subgradPhase1Pt_sub_apply_of_mem {f : EuclideanSpace ℝ (Fin n) → ℝ} {h : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {i : Fin n} (hi : i ∈ signCrossCoords f h x) :
    subgradPhase1Pt f h x i - x i = -(phase1StepFrac f h x i * h * minNormSubgrad f x i) := by
  rw [subgradPhase1Pt_apply, ite_eq_left hi, zero_sub, phase1StepFrac_def]
  by_cases hzero : h = 0 ∨ minNormSubgrad f x i = 0
  · rw [ite_eq_left hzero, zero_mul, zero_mul, neg_zero]
    have hprod := nonpos_of_real_sign_nonpos (mem_signCrossCoords_iff.mp hi)
    rw [subgradTemp_apply] at hprod
    have hmul0 : h * minNormSubgrad f x i = 0 := by rcases hzero with rfl | hm <;> simp [*]
    have hx_sq : x i ^ 2 ≤ 0 := (show x i ^ 2 = (x i - h * minNormSubgrad f x i) * x i by
      rw [hmul0]; ring) ▸ hprod
    rw [sq_eq_zero_iff.mp (le_antisymm hx_sq (sq_nonneg _)), neg_zero]
  · rw [ite_eq_right hzero]; push Not at hzero; field_simp [hzero.1, hzero.2]

/-- Phase 1 admissibility: the displacement `subgradPhase1Pt f h x - x` is always an admissible
decrease direction at `x`. -/
theorem isAdmissibleDecreaseDir_subgradPhase1Pt_sub (f : EuclideanSpace ℝ (Fin n) → ℝ) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    IsAdmissibleDecreaseDir f x (subgradPhase1Pt f h x - x) := by
  rw [isAdmissibleDecreaseDir_iff]
  have hzero_mem : ∀ i ∈ zeroCoords x, i ∈ signCrossCoords f h x := fun i hi ↦ by
    rw [mem_signCrossCoords_iff, mem_zeroCoords_iff.mp hi, mul_zero, Real.sign_zero]
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi _ ↦ ?_, fun i hi _ ↦ ?_, fun i hi _ ↦ ?_⟩
  · rw [show x i + (subgradPhase1Pt f h x - x) i = subgradPhase1Pt f h x i by simp,
      subgradPhase1Pt_apply]
    split_ifs <;> [exact le_rfl; exact (mem_posCoords_iff.mp hi).le]
  · rw [show x i + (subgradPhase1Pt f h x - x) i = subgradPhase1Pt f h x i by simp,
      subgradPhase1Pt_apply]
    split_ifs <;> [exact le_rfl; exact (mem_negCoords_iff.mp hi).le]
  · simp [subgradPhase1Pt_apply, mem_zeroCoords_iff.mp hi]
  · simp [subgradPhase1Pt_apply, mem_zeroCoords_iff.mp hi]
  · simp [subgradPhase1Pt_apply, mem_zeroCoords_iff.mp hi]

private lemma norm_subgradPhase1Pt_sub_sq (f : EuclideanSpace ℝ (Fin n) → ℝ) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖subgradPhase1Pt f h x - x‖ ^ 2 =
      h ^ 2 * ∑ i ∈ signCrossCoords f h x,
        phase1StepFrac f h x i ^ 2 * minNormSubgrad f x i ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ signCrossCoords f h x)]
  have hout : ∑ i ∈ Finset.univ.filter (· ∉ signCrossCoords f h x),
      (subgradPhase1Pt f h x - x) i ^ 2 = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      change (subgradPhase1Pt f h x i - x i) ^ 2 = 0
      rw [subgradPhase1Pt_apply, ite_eq_right (Finset.mem_filter.mp hi).2, sub_self,
        zero_pow two_ne_zero]
  rw [hout, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hdiff : (subgradPhase1Pt f h x - x) i =
      -(phase1StepFrac f h x i * h * minNormSubgrad f x i) := by
    change subgradPhase1Pt f h x i - x i = _; exact subgradPhase1Pt_sub_apply_of_mem hi
  rw [hdiff]; ring

/-- Phase 1 objective decrease bound in terms of the coordinate fractions `phase1StepFrac`. -/
theorem l1Composite_subgradPhase1Pt_le {g : EuclideanSpace ℝ (Fin n) → ℝ} {γ L h : ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g)
    (hγ : 0 ≤ γ) (hL : 0 ≤ L) (hg_lip : LipschitzWith L.toNNReal (gradient g))
    (x : EuclideanSpace ℝ (Fin n)) :
    l1Composite g γ (subgradPhase1Pt (l1Composite g γ) h x) ≤
      l1Composite g γ x -
        ∑ i ∈ signCrossCoords (l1Composite g γ) h x,
          (h * phase1StepFrac (l1Composite g γ) h x i -
            h ^ 2 * phase1StepFrac (l1Composite g γ) h x i ^ 2 * (L / 2)) *
            minNormSubgrad (l1Composite g γ) x i ^ 2 := by
  set f : EuclideanSpace ℝ (Fin n) → ℝ := l1Composite g γ
  set v' : EuclideanSpace ℝ (Fin n) := subgradPhase1Pt f h x - x
  have hdec := l1Composite_add_le_of_isAdmissibleDecreaseDir hg_conv hg_diff hγ hL hg_lip
    (isAdmissibleDecreaseDir_subgradPhase1Pt_sub f h x)
  rw [add_sub_cancel] at hdec
  have hinner : ⟪minNormSubgrad f x, v'⟫_ℝ =
      -∑ i ∈ signCrossCoords f h x, h * phase1StepFrac f h x i * minNormSubgrad f x i ^ 2 := by
    rw [PiLp.inner_apply, ← Finset.sum_neg_distrib]
    simp only [RCLike.inner_apply, conj_trivial]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ signCrossCoords f h x)]
    have hout : ∑ i ∈ Finset.univ.filter (· ∉ signCrossCoords f h x),
        v' i * minNormSubgrad f x i = 0 := Finset.sum_eq_zero fun i hi ↦ by
      have h0 : v' i = 0 := by
        change subgradPhase1Pt f h x i - x i = 0
        rw [subgradPhase1Pt_apply, ite_eq_right (Finset.mem_filter.mp hi).2, sub_self]
      rw [h0, zero_mul]
    rw [hout, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [show v' i = -(phase1StepFrac f h x i * h * minNormSubgrad f x i) from
      subgradPhase1Pt_sub_apply_of_mem hi]; ring
  rw [hinner, norm_subgradPhase1Pt_sub_sq f h x, Finset.mul_sum, Finset.mul_sum] at hdec
  have hcomb : -∑ i ∈ signCrossCoords f h x,
        h * phase1StepFrac f h x i * minNormSubgrad f x i ^ 2 +
      ∑ i ∈ signCrossCoords f h x,
        1 / 2 * L * (h ^ 2 * (phase1StepFrac f h x i ^ 2 * minNormSubgrad f x i ^ 2)) =
      -∑ i ∈ signCrossCoords f h x, (h * phase1StepFrac f h x i -
        h ^ 2 * phase1StepFrac f h x i ^ 2 * (L / 2)) * minNormSubgrad f x i ^ 2 := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith [hcomb]

private lemma not_mem_signCrossCoords_sign_eq {f : EuclideanSpace ℝ (Fin n) → ℝ} {h : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {i : Fin n} (hi : i ∉ signCrossCoords f h x) :
    0 < subgradTemp f h x i * x i ∧ x i ≠ 0 ∧ subgradPhase1Pt f h x i = x i ∧
      (0 < x i → 0 < subgradTemp f h x i) ∧ (x i < 0 → subgradTemp f h x i < 0) := by
  have hprod : 0 < subgradTemp f h x i * x i :=
    pos_of_real_sign_pos (by simpa [mem_signCrossCoords_iff] using hi)
  exact ⟨hprod, fun hx0 ↦ by simp [hx0] at hprod, by simp [subgradPhase1Pt_apply, hi],
    fun hx_pos ↦ pos_of_mul_pos_left hprod hx_pos.le,
    fun hx_neg ↦ neg_of_mul_pos_left hprod hx_neg.le⟩

/-- Phase 2 admissibility: for `0 ≤ h`, the Phase 2 direction `subgradPhase2Dir f h x` is an
admissible decrease direction from `subgradPhase1Pt f h x`. -/
theorem isAdmissibleDecreaseDir_subgradPhase2Dir {f : EuclideanSpace ℝ (Fin n) → ℝ} {h : ℝ}
    (hh : 0 ≤ h) (x : EuclideanSpace ℝ (Fin n)) :
    IsAdmissibleDecreaseDir f (subgradPhase1Pt f h x) (subgradPhase2Dir f h x) := by
  rw [isAdmissibleDecreaseDir_iff]
  set x' := subgradPhase1Pt f h x
  set v'' := subgradPhase2Dir f h x
  have hnot_mem : ∀ i : Fin n, x' i ≠ 0 → i ∉ signCrossCoords f h x := fun i hne hmem ↦
    hne (by simp [x', subgradPhase1Pt_apply, hmem])
  have hmem_zero : ∀ i ∈ zeroCoords x', i ∈ signCrossCoords f h x := fun i hi ↦ by
    by_contra hnot
    obtain ⟨_, hne, hx', _, _⟩ := not_mem_signCrossCoords_sign_eq hnot
    exact hne (hx' ▸ mem_zeroCoords_iff.mp hi)
  have hval : ∀ i, i ∉ signCrossCoords f h x → x' i + v'' i = subgradTemp f h x i :=
    fun i hnot ↦ by simp [x', v'', hnot, sub_eq_add_neg]
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi hm ↦ ?_, fun i hi hm ↦ ?_, fun i hi hm ↦ ?_⟩
  · have hpos : 0 < x' i := mem_posCoords_iff.mp hi
    have hnot := hnot_mem i hpos.ne'
    obtain ⟨_, _, hx', htemp_pos, _⟩ := not_mem_signCrossCoords_sign_eq hnot
    rw [hval i hnot]; exact (htemp_pos (hx' ▸ hpos)).le
  · have hneg : x' i < 0 := mem_negCoords_iff.mp hi
    have hnot := hnot_mem i hneg.ne
    obtain ⟨_, _, hx', _, htemp_neg⟩ := not_mem_signCrossCoords_sign_eq hnot
    rw [hval i hnot]; exact (htemp_neg (hx' ▸ hneg)).le
  · dsimp only [v'', x'] at hm ⊢
    rw [subgradPhase2Dir_apply, ite_eq_left (hmem_zero i hi), hm, mul_zero]
  · simp only [v'', subgradPhase2Dir_apply, ite_eq_left (hmem_zero i hi)]; nlinarith
  · simp only [v'', subgradPhase2Dir_apply, ite_eq_left (hmem_zero i hi)]; nlinarith

/-- Coordinatewise identity for the Phase 2 gradient mismatch vector
`subgradPhase2Dir f h x + h • minNormSubgrad f (subgradPhase1Pt f h x)` for `f = l1Composite g γ`:
it vanishes on `signCrossCoords` and equals `h * (gradient g x' i - gradient g x i)` outside it. -/
theorem subgradPhase2Dir_add_smul_minNormSubgrad_apply {g : EuclideanSpace ℝ (Fin n) → ℝ} {γ : ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g) (hγ : 0 ≤ γ)
    (h : ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (subgradPhase2Dir (l1Composite g γ) h x +
      h • minNormSubgrad (l1Composite g γ) (subgradPhase1Pt (l1Composite g γ) h x)) i =
      if i ∈ signCrossCoords (l1Composite g γ) h x then 0
      else h * (gradient g (subgradPhase1Pt (l1Composite g γ) h x) i - gradient g x i) := by
  set f : EuclideanSpace ℝ (Fin n) → ℝ := l1Composite g γ
  set x' : EuclideanSpace ℝ (Fin n) := subgradPhase1Pt f h x
  rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, subgradPhase2Dir_apply]
  by_cases hi : i ∈ signCrossCoords f h x
  · rw [ite_eq_left hi, ite_eq_left hi]; ring
  · rw [ite_eq_right hi, ite_eq_right hi]
    obtain ⟨_, hne, hx', _, _⟩ := not_mem_signCrossCoords_sign_eq hi
    dsimp only [f, x'] at hne hx' ⊢
    rw [minNormSubgrad_l1Composite_of_ne_zero hg_conv hg_diff hγ hne,
      minNormSubgrad_l1Composite_of_ne_zero hg_conv hg_diff hγ (hx'.symm ▸ hne), hx']; ring

/-- Lipschitz estimate for the Phase 2 gradient mismatch vector in terms of the Phase 1
step fractions `phase1StepFrac`. -/
theorem norm_subgradPhase2Dir_add_smul_sq_le {g : EuclideanSpace ℝ (Fin n) → ℝ} {γ L : ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g)
    (hγ : 0 ≤ γ) (hL : 0 ≤ L) (hg_lip : LipschitzWith L.toNNReal (gradient g))
    (h : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖subgradPhase2Dir (l1Composite g γ) h x +
      h • minNormSubgrad (l1Composite g γ) (subgradPhase1Pt (l1Composite g γ) h x)‖ ^ 2 ≤
      h ^ 4 * L ^ 2 *
        ∑ i ∈ signCrossCoords (l1Composite g γ) h x,
          phase1StepFrac (l1Composite g γ) h x i ^ 2 *
            minNormSubgrad (l1Composite g γ) x i ^ 2 := by
  set f : EuclideanSpace ℝ (Fin n) → ℝ := l1Composite g γ
  set x' : EuclideanSpace ℝ (Fin n) := subgradPhase1Pt f h x
  set e : EuclideanSpace ℝ (Fin n) := subgradPhase2Dir f h x + h • minNormSubgrad f x'
  have he_sq : ‖e‖ ^ 2 ≤ h ^ 2 * ‖gradient g x' - gradient g x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [subgradPhase2Dir_add_smul_minNormSubgrad_apply hg_conv hg_diff hγ h x i]
    by_cases hi : i ∈ signCrossCoords f h x
    · rw [ite_eq_left hi, zero_pow two_ne_zero]; exact mul_nonneg (sq_nonneg h) (sq_nonneg _)
    · rw [ite_eq_right hi, mul_pow]; rfl
  have hgrad_lip : ‖gradient g x' - gradient g x‖ ^ 2 ≤ L ^ 2 * ‖x' - x‖ ^ 2 := by
    have hdist : ‖gradient g x' - gradient g x‖ ≤ L * ‖x' - x‖ := by
      simpa only [dist_eq_norm, Real.coe_toNNReal L hL] using hg_lip.dist_le_mul x' x
    simpa only [mul_pow] using
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL (norm_nonneg _))).mpr hdist
  have hmul := mul_le_mul_of_nonneg_left hgrad_lip (sq_nonneg h)
  rw [norm_subgradPhase1Pt_sub_sq f h x] at hmul
  exact he_sq.trans (hmul.trans_eq (by ring))

private lemma inner_add_half_mul_norm_sq_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L : ℝ} (hL : L ≠ 0) (p v : E) :
    ⟪p, v⟫_ℝ + 1 / 2 * L * ‖v‖ ^ 2 =
      -(1 / (2 * L)) * ‖p‖ ^ 2 + L / 2 * ‖v + (1 / L) • p‖ ^ 2 := by
  have hsq : ‖v + (1 / L) • p‖ ^ 2 =
      ‖v‖ ^ 2 + 2 * (1 / L) * ⟪p, v⟫_ℝ + (1 / L) ^ 2 * ‖p‖ ^ 2 := by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_comm v p]; ring
  rw [hsq]; field_simp [hL]; ring

/-- Combined Phase 1 and Phase 2 decrease bound at step size `h = 1 / L` (`0 < L`):
`l1Composite g γ (subgradPhase2Pt (l1Composite g γ) (1 / L) x) ≤
l1Composite g γ x - 1 / (2 * L) * ‖minNormSubgrad (l1Composite g γ) (subgradPhase1Pt ...)‖ ^ 2`. -/
theorem l1Composite_subgradPhase2Pt_inv_le {g : EuclideanSpace ℝ (Fin n) → ℝ} {γ L : ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g)
    (hγ : 0 ≤ γ) (hL : 0 < L) (hg_lip : LipschitzWith L.toNNReal (gradient g))
    (x : EuclideanSpace ℝ (Fin n)) :
    l1Composite g γ (subgradPhase2Pt (l1Composite g γ) (1 / L) x) ≤
      l1Composite g γ x -
        1 / (2 * L) *
          ‖minNormSubgrad (l1Composite g γ)
            (subgradPhase1Pt (l1Composite g γ) (1 / L) x)‖ ^ 2 := by
  set f : EuclideanSpace ℝ (Fin n) → ℝ := l1Composite g γ
  set x' : EuclideanSpace ℝ (Fin n) := subgradPhase1Pt f (1 / L) x
  set v'' : EuclideanSpace ℝ (Fin n) := subgradPhase2Dir f (1 / L) x
  set p' : EuclideanSpace ℝ (Fin n) := minNormSubgrad f x'
  set S1 : ℝ := ∑ i ∈ signCrossCoords f (1 / L) x,
    phase1StepFrac f (1 / L) x i * minNormSubgrad f x i ^ 2
  set S2 : ℝ := ∑ i ∈ signCrossCoords f (1 / L) x,
    phase1StepFrac f (1 / L) x i ^ 2 * minNormSubgrad f x i ^ 2
  have hp2_dec := l1Composite_add_le_of_isAdmissibleDecreaseDir hg_conv hg_diff hγ hL.le hg_lip
    (isAdmissibleDecreaseDir_subgradPhase2Dir (f := f) (h := 1 / L) (by positivity) x)
  rw [← subgradPhase2Pt_def, add_assoc, inner_add_half_mul_norm_sq_eq hL.ne'] at hp2_dec
  have he_scaled : L / 2 * ‖v'' + (1 / L) • p'‖ ^ 2 ≤ 1 / (2 * L) * S2 := by
    have he_bound := norm_subgradPhase2Dir_add_smul_sq_le hg_conv hg_diff hγ hL.le hg_lip (1 / L) x
    have hcoef : L / 2 * ((1 / L) ^ 4 * L ^ 2) = 1 / (2 * L) := by field_simp [hL.ne']
    calc L / 2 * ‖v'' + (1 / L) • p'‖ ^ 2
        ≤ L / 2 * ((1 / L) ^ 4 * L ^ 2 * S2) := mul_le_mul_of_nonneg_left he_bound (by positivity)
      _ = 1 / (2 * L) * S2 := by rw [← mul_assoc, hcoef]
  have hp1_dec := l1Composite_subgradPhase1Pt_le hg_conv hg_diff hγ hL.le hg_lip (h := 1 / L) x
  have hp1_rewritten :
      ∑ i ∈ signCrossCoords f (1 / L) x,
        ((1 / L) * phase1StepFrac f (1 / L) x i -
          (1 / L) ^ 2 * phase1StepFrac f (1 / L) x i ^ 2 * (L / 2)) *
          minNormSubgrad f x i ^ 2 = 1 / L * S1 - 1 / (2 * L) * S2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; field_simp [hL.ne']
  have hS_le : S2 ≤ S1 := Finset.sum_le_sum fun i hi ↦ by
    obtain ⟨h0, h1⟩ := phase1StepFrac_mem_Icc hi
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  have hcomb_S : 1 / (2 * L) * S2 ≤ 1 / L * S1 - 1 / (2 * L) * S2 := by
    have hmul := mul_le_mul_of_nonneg_left hS_le (by positivity : 0 ≤ 1 / L)
    have h12 : 1 / L * S2 = 2 * (1 / (2 * L) * S2) := by field_simp [hL.ne']
    linarith [hmul, h12]
  dsimp only [f, x', v'', p', S1, S2] at hp2_dec he_scaled hp1_dec hp1_rewritten hcomb_S ⊢
  rw [hp1_rewritten] at hp1_dec
  linarith [hp2_dec, he_scaled, hp1_dec, hcomb_S]

/-- Single-step contraction of `subgradStep` under a global nonsmooth Polyak–Łojasiewicz
inequality at a minimizer `xstar`. -/
theorem l1Composite_subgradStep_sub_le_of_pl {g : EuclideanSpace ℝ (Fin n) → ℝ} {γ L μ : ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g)
    (hγ : 0 ≤ γ) (hL : 0 < L) (hg_lip : LipschitzWith L.toNNReal (gradient g))
    (hμ : 0 < μ) {xstar : EuclideanSpace ℝ (Fin n)}
    (hxstar : IsMinOn (l1Composite g γ) Set.univ xstar)
    (hPL : ∀ z : EuclideanSpace ℝ (Fin n),
      l1Composite g γ z - l1Composite g γ xstar ≤
        1 / (2 * μ) * ‖minNormSubgrad (l1Composite g γ) z‖ ^ 2)
    (x : EuclideanSpace ℝ (Fin n)) :
    l1Composite g γ (subgradStep (l1Composite g γ) (1 / L) x) - l1Composite g γ xstar ≤
      subgradRate L μ * (l1Composite g γ x - l1Composite g γ xstar) := by
  set f : EuclideanSpace ℝ (Fin n) → ℝ := l1Composite g γ
  have hgap_nn : 0 ≤ f x - f xstar := sub_nonneg.mpr (hxstar (Set.mem_univ x))
  have hscale_pl : ∀ z : EuclideanSpace ℝ (Fin n),
      μ / L * (f z - f xstar) ≤ 1 / (2 * L) * ‖minNormSubgrad f z‖ ^ 2 := fun z ↦ by
    have hmul := mul_le_mul_of_nonneg_left (hPL z) (div_nonneg hμ.le hL.le)
    have hc : μ / L * (1 / (2 * μ)) = 1 / (2 * L) := by field_simp [hμ.ne', hL.ne']
    rwa [← mul_assoc, hc] at hmul
  by_cases hx : ∀ i : Fin n, 0 ≤ Real.sign (subgradTemp f (1 / L) x i * x i)
  · rw [subgradStep_of_forall_sign_nonneg hx]
    have hdec := l1Composite_subgradTemp_inv_le hg_conv hg_diff hγ hL hg_lip hx
    have hpl := hscale_pl x
    refine (by linarith :
        f (subgradTemp f (1 / L) x) - f xstar ≤ (1 - μ / L) * (f x - f xstar)).trans
      (mul_le_mul_of_nonneg_right (by rw [subgradRate_def]; exact le_max_left _ _) hgap_nn)
  · push Not at hx
    have hmin := f_subgradStep_eq_min_of_exists_sign_neg hx
    have hle1 : f (subgradStep f (1 / L) x) ≤ f (subgradPhase1Pt f (1 / L) x) :=
      hmin ▸ min_le_left _ _
    have hle2 : f (subgradStep f (1 / L) x) ≤ f (subgradPhase2Pt f (1 / L) x) :=
      hmin ▸ min_le_right _ _
    have hdec := l1Composite_subgradPhase2Pt_inv_le hg_conv hg_diff hγ hL hg_lip x
    have hpl := hscale_pl (subgradPhase1Pt f (1 / L) x)
    have hmul_le := mul_le_mul_of_nonneg_left (sub_le_sub_right hle1 (f xstar))
      (div_nonneg hμ.le hL.le)
    have hcomb : (1 + μ / L) * (f (subgradStep f (1 / L) x) - f xstar) ≤ f x - f xstar := by
      linarith
    have hpos_den : 0 < 1 + μ / L := by positivity
    have hinv : f (subgradStep f (1 / L) x) - f xstar ≤ (1 + μ / L)⁻¹ * (f x - f xstar) := by
      rw [← one_div, div_mul_eq_mul_div, le_div_iff₀ hpos_den]; linarith
    exact hinv.trans
      (mul_le_mul_of_nonneg_right (by rw [subgradRate_def]; exact le_max_right _ _) hgap_nn)

/-- Global linear convergence of `subgradIter` under convexity of `g`, $C^1$ regularity,
$L$-Lipschitz gradient, existence of a global minimizer `xstar`, and a nonsmooth
Polyak–Łojasiewicz inequality. -/
theorem l1Composite_subgradIter_sub_le_of_pl {g : EuclideanSpace ℝ (Fin n) → ℝ} {γ L μ : ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_c1 : ContDiff ℝ 1 g)
    (hγ : 0 < γ) (hL : 0 < L) (hg_lip : LipschitzWith L.toNNReal (gradient g))
    (hμ : 0 < μ) {xstar : EuclideanSpace ℝ (Fin n)}
    (hxstar : IsMinOn (l1Composite g γ) Set.univ xstar)
    (hPL : ∀ z : EuclideanSpace ℝ (Fin n),
      l1Composite g γ z - l1Composite g γ xstar ≤
        1 / (2 * μ) * ‖minNormSubgrad (l1Composite g γ) z‖ ^ 2)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    l1Composite g γ (subgradIter (l1Composite g γ) (1 / L) x₀ k) - l1Composite g γ xstar ≤
      (subgradRate L μ) ^ k * (l1Composite g γ x₀ - l1Composite g γ xstar) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [subgradIter_succ]
    have hstep := l1Composite_subgradStep_sub_le_of_pl hg_conv hg_c1.differentiable_one hγ.le hL
      hg_lip hμ hxstar hPL (subgradIter (l1Composite g γ) (1 / L) x₀ k)
    have hmul := mul_le_mul_of_nonneg_left ih (subgradRate_pos L μ).le
    rw [← mul_assoc, ← pow_succ'] at hmul; exact hstep.trans hmul

/-- Single-step contraction of `subgradStep` when `g` is $\mu$-strongly convex and $C^1$ with
$L$-Lipschitz gradient (`L > μ > 0`). -/
theorem l1Composite_subgradStep_sub_le {g : EuclideanSpace ℝ (Fin n) → ℝ} {γ L μ : ℝ}
    (hγ : 0 < γ) (hμ : 0 < μ) (hμL : μ < L)
    (hg_c1 : ContDiff ℝ 1 g) (hg_strong : StrongConvexOn Set.univ μ g)
    (hg_lip : LipschitzWith L.toNNReal (gradient g))
    {xstar : EuclideanSpace ℝ (Fin n)} (hxstar : IsMinOn (l1Composite g γ) Set.univ xstar)
    (x : EuclideanSpace ℝ (Fin n)) :
    l1Composite g γ (subgradStep (l1Composite g γ) (1 / L) x) - l1Composite g γ xstar ≤
      subgradRate L μ * (l1Composite g γ x - l1Composite g γ xstar) :=
  l1Composite_subgradStep_sub_le_of_pl (strongConvexOn_zero.mp (hg_strong.mono hμ.le))
    hg_c1.differentiable_one hγ.le (hμ.trans hμL) hg_lip hμ hxstar
    (fun z ↦ sub_le_div_two_mul_norm_minNormSubgrad_sq hμ
      (strongConvexOn_l1Composite hg_strong hγ.le) z xstar) x

/-- Iterative linear convergence bound for `subgradIter` at step size `1 / L` when `g` is
$\mu$-strongly convex and $C^1$ with $L$-Lipschitz gradient (`L > μ > 0`). -/
theorem l1Composite_subgradIter_sub_le {g : EuclideanSpace ℝ (Fin n) → ℝ} {γ L μ : ℝ}
    (hγ : 0 < γ) (hμ : 0 < μ) (hμL : μ < L)
    (hg_c1 : ContDiff ℝ 1 g) (hg_strong : StrongConvexOn Set.univ μ g)
    (hg_lip : LipschitzWith L.toNNReal (gradient g))
    {xstar : EuclideanSpace ℝ (Fin n)} (hxstar : IsMinOn (l1Composite g γ) Set.univ xstar)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    l1Composite g γ (subgradIter (l1Composite g γ) (1 / L) x₀ k) - l1Composite g γ xstar ≤
      (subgradRate L μ) ^ k * (l1Composite g γ x₀ - l1Composite g γ xstar) :=
  l1Composite_subgradIter_sub_le_of_pl (strongConvexOn_zero.mp (hg_strong.mono hμ.le))
    hg_c1 hγ (hμ.trans hμL) hg_lip hμ hxstar
    (fun z ↦ sub_le_div_two_mul_norm_minNormSubgrad_sq hμ
      (strongConvexOn_l1Composite hg_strong hγ.le) z xstar) x₀ k

/-- Global linear convergence theorem for the constant-step subgradient method on $\ell_1$-composite
strongly convex objectives: `subgradRate L μ ∈ (0, 1)`, `l1Composite g γ` admits a unique global
minimizer `xstar`, and from every initial guess `x₀`,
`l1Composite g γ (subgradIter (l1Composite g γ) (1 / L) x₀ k) - l1Composite g γ xstar ≤
(subgradRate L μ) ^ k * (l1Composite g γ x₀ - l1Composite g γ xstar)`. -/
theorem existsUnique_isMinOn_and_subgradIter_lin_conv {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {γ L μ : ℝ} (hγ : 0 < γ) (hμ : 0 < μ) (hμL : μ < L)
    (hg_c1 : ContDiff ℝ 1 g) (hg_strong : StrongConvexOn Set.univ μ g)
    (hg_lip : LipschitzWith L.toNNReal (gradient g)) :
    subgradRate L μ ∈ Set.Ioo 0 1 ∧
      ∃! xstar : EuclideanSpace ℝ (Fin n), IsMinOn (l1Composite g γ) Set.univ xstar ∧
        ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ),
          l1Composite g γ (subgradIter (l1Composite g γ) (1 / L) x₀ k) -
            l1Composite g γ xstar ≤
            (subgradRate L μ) ^ k * (l1Composite g γ x₀ - l1Composite g γ xstar) := by
  have hL : 0 < L := hμ.trans hμL
  have hf_strong : StrongConvexOn Set.univ μ (l1Composite g γ) :=
    strongConvexOn_l1Composite hg_strong hγ.le
  obtain ⟨xstar, ⟨hxstar_min, _⟩, hxstar_uniq⟩ := existsUnique_isMinOn_and_nonSmoothPL hμ hf_strong
  refine ⟨subgradRate_mem_Ioo hμ hL, xstar,
    ⟨hxstar_min, fun x₀ k ↦ l1Composite_subgradIter_sub_le hγ hμ hμL hg_c1 hg_strong hg_lip
      hxstar_min x₀ k⟩,
    fun z hz ↦ hxstar_uniq z ⟨hz.1, fun _ _ hy ↦
      sub_le_div_two_mul_norm_sq_of_mem_hilbertSubdiff hμ hf_strong hy z,
      fun x ↦ sub_le_div_two_mul_norm_minNormSubgrad_sq hμ hf_strong x z⟩⟩

end ConvergenceAnalysis

end Papers.arxiv_2302_12105
