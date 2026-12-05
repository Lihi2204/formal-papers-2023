module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiheng Wei, Linlin Zhao, Xuan Zhao, Jinde
   Cao, "On some analytic properties of nabla tempered fractional calculus", arXiv:2302.04674
   (v1), https://arxiv.org/abs/2302.04674. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2302_04674.BasicRelationship
import Mathlib.Topology.Algebra.Polynomial

/-!
# Order Continuity, Boundary Limits, and Uniform Convergence for Tempered Nabla Operators

This module formalizes the order-continuity properties, integer-order unilateral limits, and
uniform-convergence stability of `w`-tempered nabla fractional sums and differences from
Section 3.1 of Yiheng Wei, Linlin Zhao, Xuan Zhao, and Jinde Cao, *"On some analytic properties of
nabla tempered fractional calculus"* (`arXiv:2302.04674v1`).

## Main declarations

* `Papers.arxiv_2302_04674.ringChoose_eq_eval_descPochhammer_div_factorial`,
  `Papers.arxiv_2302_04674.continuous_ringChoose`,
  `Papers.arxiv_2302_04674.continuous_grunwaldNabla`,
  `Papers.arxiv_2302_04674.continuous_temperedGrunwaldNabla`: polynomial representation and
  global continuity in the fractional order `α : ℝ` for generalized binomial coefficients and
  Grünwald--Letnikov operators.
* `Papers.arxiv_2302_04674.temperedGrunwaldNabla_neg_eq_raySum_backwardDiff_add`,
  `Papers.arxiv_2302_04674.continuous_temperedGrunwaldNabla_neg`,
  `Papers.arxiv_2302_04674.continuousOn_temperedGrunwaldNabla_neg`,
  `Papers.arxiv_2302_04674.tendsto_temperedGrunwaldNabla_neg_nhds_zero`,
  `Papers.arxiv_2302_04674.tendsto_temperedGrunwaldNabla_neg_zero`,
  `Papers.arxiv_2302_04674.temperedGrunwaldNabla_neg_continuousOn_and_tendsto`: continuity and
  zero-order limit of `w`-tempered Grünwald--Letnikov fractional sums.
* `Papers.arxiv_2302_04674.grunwaldNabla_natCast_eq_iter_backwardDiff`,
  `Papers.arxiv_2302_04674.temperedGrunwaldNabla_natCast_eq_temperedNablaDiff`,
  `Papers.arxiv_2302_04674.continuousOn_temperedCaputoNabla`,
  `Papers.arxiv_2302_04674.continuousOn_temperedRLNabla`,
  `Papers.arxiv_2302_04674.tendsto_temperedCaputoNabla_left_nat`,
  `Papers.arxiv_2302_04674.tendsto_temperedCaputoNabla_right_sub_one`,
  `Papers.arxiv_2302_04674.tendsto_temperedRLNabla_left_nat`,
  `Papers.arxiv_2302_04674.tendsto_temperedRLNabla_right_sub_one`,
  `Papers.arxiv_2302_04674.tempered_order_continuity_and_limits`: continuity on `(n - 1, n)` and
  endpoint limits at `n` and `n - 1` for `w`-tempered Caputo and Riemann--Liouville differences.
* `Papers.arxiv_2302_04674.abs_temperedGrunwaldNabla_neg_sub_le`,
  `Papers.arxiv_2302_04674.tendsto_temperedGrunwaldNabla_neg_of_tendstoUniformlyOn`:
  uniform-error bound and convergence under uniform sequence limits on `discreteInterval (a + 1) b`.

## Source correspondence

* `TEquation.tex` (`arXiv:2302.04674v1`):
  - `\label{Theorem3.3}`, `\label{Eq3.18}`:
    `temperedGrunwaldNabla_neg_eq_raySum_backwardDiff_add`,
    `continuous_temperedGrunwaldNabla_neg`, `continuousOn_temperedGrunwaldNabla_neg`,
    `tendsto_temperedGrunwaldNabla_neg_nhds_zero`, `tendsto_temperedGrunwaldNabla_neg_zero`,
    `temperedGrunwaldNabla_neg_continuousOn_and_tendsto`.
  - `\label{Theorem3.4}`, `\label{Eq3.20}`--`\label{Eq3.23}`:
    `continuousOn_temperedCaputoNabla`, `continuousOn_temperedRLNabla`,
    `tendsto_temperedCaputoNabla_left_nat`, `tendsto_temperedCaputoNabla_right_sub_one`,
    `tendsto_temperedRLNabla_left_nat`, `tendsto_temperedRLNabla_right_sub_one`,
    `tempered_order_continuity_and_limits`.
  - `\label{Theorem3.5}`, `\label{Eq3.31}`:
    `abs_temperedGrunwaldNabla_neg_sub_le`,
    `tendsto_temperedGrunwaldNabla_neg_of_tendstoUniformlyOn`.

## Formalization Notes

None in this module (compiled equation `(3.21)` divides by `w(a)` inside the initial-value term
`[\nabla^{n-1, w(k)} x(k)]_{k=a}`, so the tacit nonvanishing condition `w a ≠ 0` at the basepoint
is included explicitly alongside `k ∈ discreteRay (a + 1)`).
-/

public section

namespace Papers.arxiv_2302_04674

open DiscreteFractional Polynomial

/-! ### Polynomial continuity of generalized binomial coefficients and Grünwald--Letnikov sums -/

/-- For every `i : ℕ` and `α : ℝ`, the generalized binomial coefficient `Ring.choose α i` equals
the falling-factorial polynomial `(descPochhammer ℝ i).eval α` divided by `i!`. -/
theorem ringChoose_eq_eval_descPochhammer_div_factorial (α : ℝ) (i : ℕ) :
    Ring.choose α i = (descPochhammer ℝ i).eval α / (i.factorial : ℝ) := by
  rw [Ring.choose_eq_smul, ← Polynomial.aeval_eq_smeval, Polynomial.aeval_def,
    ← Polynomial.eval_map, descPochhammer_map, smul_eq_mul, inv_mul_eq_div]

/-- Continuity of `α ↦ Ring.choose α i` on `ℝ` for every `i : ℕ`. -/
theorem continuous_ringChoose (i : ℕ) :
    Continuous fun α : ℝ ↦ Ring.choose α i := by
  have h : (fun α : ℝ ↦ Ring.choose α i) =
      fun α : ℝ ↦ (descPochhammer ℝ i).eval α * ((i.factorial : ℝ))⁻¹ := by
    ext α
    rw [ringChoose_eq_eval_descPochhammer_div_factorial, div_eq_mul_inv]
  rw [h]
  exact (descPochhammer ℝ i).continuous.mul continuous_const

/-- Global continuity of `α ↦ grunwaldNabla a α x k` on `ℝ` for fixed `a k : ℝ` and `x : ℝ → ℝ`. -/
theorem continuous_grunwaldNabla (a : ℝ) (x : ℝ → ℝ) (k : ℝ) :
    Continuous fun α : ℝ ↦ grunwaldNabla a α x k := by
  by_cases hk : a + 1 ≤ k
  · have h : (fun α : ℝ ↦ grunwaldNabla a α x k) =
        fun α : ℝ ↦ ∑ i ∈ Finset.range (Nat.floor (k - (a + 1)) + 1),
          (-1 : ℝ) ^ i * Ring.choose α i * x (k - (i : ℝ)) := by
      ext α
      simp [grunwaldNabla_def, hk]
    rw [h]
    have hsum : ∀ n : ℕ, Continuous fun α : ℝ ↦
        ∑ i ∈ Finset.range n, (-1 : ℝ) ^ i * Ring.choose α i * x (k - (i : ℝ)) := by
      intro n
      induction n with
      | zero =>
        simpa using (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℝ))
      | succ n ih =>
        have hstep : (fun α : ℝ ↦
            ∑ i ∈ Finset.range (n + 1), (-1 : ℝ) ^ i * Ring.choose α i * x (k - (i : ℝ))) =
            fun α : ℝ ↦
              (∑ i ∈ Finset.range n, (-1 : ℝ) ^ i * Ring.choose α i * x (k - (i : ℝ))) +
                (-1 : ℝ) ^ n * Ring.choose α n * x (k - (n : ℝ)) := by
          ext α
          exact Finset.sum_range_succ _ n
        rw [hstep]
        exact ih.add ((continuous_const.mul (continuous_ringChoose n)).mul continuous_const)
    exact hsum _
  · have h : (fun α : ℝ ↦ grunwaldNabla a α x k) = fun _ : ℝ ↦ 0 := by
      ext α
      simp [grunwaldNabla_def, hk]
    rw [h]
    exact continuous_const

/-- Global continuity of `α ↦ temperedGrunwaldNabla a α w x k` on `ℝ`. -/
theorem continuous_temperedGrunwaldNabla (a : ℝ) (w x : ℝ → ℝ) (k : ℝ) :
    Continuous fun α : ℝ ↦ temperedGrunwaldNabla a α w x k := by
  have h : (fun α : ℝ ↦ temperedGrunwaldNabla a α w x k) =
      fun α : ℝ ↦ (w k)⁻¹ * grunwaldNabla a α (fun m ↦ w m * x m) k := by
    ext α
    exact temperedGrunwaldNabla_def a α w x k
  rw [h]
  exact continuous_const.mul (continuous_grunwaldNabla a (fun m ↦ w m * x m) k)

/-! ### Continuity and zero-order limit of tempered Grünwald--Letnikov sums -/

/-- Summation-by-parts decomposition of `temperedGrunwaldNabla a (-α) w x k` for `0 < α` and
`k ∈ discreteRay (a + 1)` into a backward-difference `raySum` and an initial term at `a`. -/
theorem temperedGrunwaldNabla_neg_eq_raySum_backwardDiff_add {a α k : ℝ} (hα : 0 < α)
    (hk : k ∈ discreteRay (a + 1)) (w x : ℝ → ℝ) :
    temperedGrunwaldNabla a (-α) w x k =
      (w k)⁻¹ *
        raySum (a + 1) k
          (fun j ↦
            Real.risingPow (k - j + 1) α / Real.Gamma (α + 1) *
              backwardDiff (1 : ℝ) (fun m ↦ w m * x m) j) +
        Real.risingPow (k - a) α / Real.Gamma (α + 1) * (w a / w k) * x a := by
  have hk_grid : k ∈ discreteGrid a := discreteRay_succ_subset_discreteGrid a hk
  let z : ℝ → ℝ := fun m ↦ w m * x m
  have htay :
      grunwaldNabla a (-α) z k =
        grunwaldNabla a (-α)
          (fun j ↦
            (∑ i ∈ Finset.range 1,
              (ascPochhammer ℝ i).eval (j - a) / (i.factorial : ℝ) *
                (backwardDiff (1 : ℝ))^[i] z a) +
              grunwaldNabla a (-(1 : ℕ)) ((backwardDiff (1 : ℝ))^[1] z) j) k := by
    refine grunwaldNabla_congr hk_grid fun j hj _ ↦ ?_
    exact nablaTaylor_initial_grunwald 1 hj z
  have hgam1 : Real.Gamma ((0 : ℕ) - -α + 1) ≠ 0 := by
    have hpos : 0 < ((0 : ℕ) : ℝ) - -α + 1 := by simp; linarith
    exact (Real.Gamma_pos_of_pos hpos).ne'
  have hgam2 : Real.Gamma (-(-α + -1)) ≠ 0 := by
    have hpos : 0 < -(-α + -1) := by linarith
    exact (Real.Gamma_pos_of_pos hpos).ne'
  rw [temperedGrunwaldNabla_def]
  change (w k)⁻¹ * grunwaldNabla a (-α) z k = _
  rw [htay, grunwaldNabla_add, grunwaldNabla_finset_sum, Finset.sum_range_one]
  simp only [Nat.cast_one, Function.iterate_zero_apply, Function.iterate_one]
  have hconst :
      (fun j ↦ (ascPochhammer ℝ 0).eval (j - a) / ((0 : ℕ).factorial : ℝ) * z a) =
        fun j ↦ z a * ((ascPochhammer ℝ 0).eval (j - a) / ((0 : ℕ).factorial : ℝ)) := by
    ext j; ring
  rw [hconst, grunwaldNabla_const_mul, grunwaldNabla_ascPochhammer_div_factorial hk 0 hgam1,
    grunwaldNabla_comp hk_grid, grunwaldNabla_eq_raySum_risingPow hgam2 hk]
  have hexp1 : ((0 : ℕ) : ℝ) - -α = α := by simp
  have hexp3 : -(-α + -1) - 1 = α := by ring
  have hexp4 : -(-α + -1) = α + 1 := by ring
  simp_rw [hexp1, hexp3, hexp4]
  rw [div_eq_mul_inv]
  dsimp [z]
  ring

/-- Global continuity of `α ↦ temperedGrunwaldNabla a (-α) w x k` on `ℝ`. -/
theorem continuous_temperedGrunwaldNabla_neg (a : ℝ) (w x : ℝ → ℝ) (k : ℝ) :
    Continuous fun α : ℝ ↦ temperedGrunwaldNabla a (-α) w x k :=
  (continuous_temperedGrunwaldNabla a w x k).comp continuous_neg

/-- Continuity of `α ↦ temperedGrunwaldNabla a (-α) w x k` on `(0, +∞)`. -/
theorem continuousOn_temperedGrunwaldNabla_neg (a : ℝ) (w x : ℝ → ℝ) (k : ℝ) :
    ContinuousOn (fun α : ℝ ↦ temperedGrunwaldNabla a (-α) w x k) (Set.Ioi 0) :=
  (continuous_temperedGrunwaldNabla_neg a w x k).continuousOn

/-- Two-sided zero-order limit `lim_{α → 0} {}_a^{\mathrm{G}}\nabla_k^{-α, w} x(k) = x(k)` for
`k ∈ discreteRay (a + 1)` and nonvanishing weight `w` on `discreteRay (a + 1)`. -/
theorem tendsto_temperedGrunwaldNabla_neg_nhds_zero {a k : ℝ} {w : ℝ → ℝ}
    (hw : ∀ m ∈ discreteRay (a + 1), w m ≠ 0) (hk : k ∈ discreteRay (a + 1)) (x : ℝ → ℝ) :
    Filter.Tendsto (fun α : ℝ ↦ temperedGrunwaldNabla a (-α) w x k) (nhds 0) (nhds (x k)) := by
  have hcont := (continuous_temperedGrunwaldNabla_neg a w x k).continuousAt (x := (0 : ℝ)).tendsto
  have hval : temperedGrunwaldNabla a (-(0 : ℝ)) w x k = x k := by
    rw [neg_zero, temperedGrunwaldNabla_def, grunwaldNabla_zero_order hk,
      inv_mul_cancel_left₀ (hw k hk)]
  rwa [hval] at hcont

/-- Right-hand zero-order limit `lim_{α → 0⁺} {}_a^{\mathrm{G}}\nabla_k^{-α, w} x(k) = x(k)` on
`(0, +∞)` for `k ∈ discreteRay (a + 1)` and nonvanishing weight `w` on `discreteRay (a + 1)`. -/
theorem tendsto_temperedGrunwaldNabla_neg_zero {a k : ℝ} {w : ℝ → ℝ}
    (hw : ∀ m ∈ discreteRay (a + 1), w m ≠ 0) (hk : k ∈ discreteRay (a + 1)) (x : ℝ → ℝ) :
    Filter.Tendsto (fun α : ℝ ↦ temperedGrunwaldNabla a (-α) w x k)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (x k)) :=
  (tendsto_temperedGrunwaldNabla_neg_nhds_zero hw hk x).mono_left nhdsWithin_le_nhds

/-- Combined order-continuity on `(0, +∞)` and right-hand limit as `α → 0⁺` for `w`-tempered
Grünwald--Letnikov fractional sums. -/
theorem temperedGrunwaldNabla_neg_continuousOn_and_tendsto {a k : ℝ} {w : ℝ → ℝ}
    (hw : ∀ m ∈ discreteRay (a + 1), w m ≠ 0) (hk : k ∈ discreteRay (a + 1)) (x : ℝ → ℝ) :
    ContinuousOn (fun α : ℝ ↦ temperedGrunwaldNabla a (-α) w x k) (Set.Ioi 0) ∧
      Filter.Tendsto (fun α : ℝ ↦ temperedGrunwaldNabla a (-α) w x k)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (x k)) :=
  ⟨continuousOn_temperedGrunwaldNabla_neg a w x k,
    tendsto_temperedGrunwaldNabla_neg_zero hw hk x⟩

/-! ### Integer-order truncation, continuity on `(n - 1, n)`, and unilateral endpoint limits -/

/-- At any nonnegative integer order `m : ℕ` and grid point `k ∈ discreteRay (a + m + 1)`,
`grunwaldNabla a m z k` agrees with the `m`-th backward difference `(backwardDiff 1)^[m] z k`. -/
theorem grunwaldNabla_natCast_eq_iter_backwardDiff (m : ℕ) {a k : ℝ}
    (hk : k ∈ discreteRay (a + (m : ℝ) + 1)) (z : ℝ → ℝ) :
    grunwaldNabla a (m : ℝ) z k = (backwardDiff (1 : ℝ))^[m] z k := by
  rcases (mem_discreteRay_iff (a + (m : ℝ) + 1) k).mp hk with ⟨r, rfl⟩
  have hshift : a + (m : ℝ) + 1 + (r : ℝ) = a + 1 + ((m + r : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hshift, grunwaldNabla_add_one_add_natCast, backwardDiff_iter_eq_sum_range_ring]
  have hsub :
      (∑ i ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ i * Ring.choose (m : ℝ) i * z (a + 1 + ((m + r : ℕ) : ℝ) - (i : ℝ))) =
      ∑ i ∈ Finset.range (m + r + 1),
        (-1 : ℝ) ^ i * Ring.choose (m : ℝ) i * z (a + 1 + ((m + r : ℕ) : ℝ) - (i : ℝ)) := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi ↦ ?_
    have hlt : m < i := by
      simp only [Finset.mem_range, not_lt] at hi
      omega
    rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt hlt]
    simp
  rw [← hsub]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Ring.choose_natCast, mul_one]

/-- At any nonnegative integer order `m : ℕ` and grid point `k ∈ discreteRay (a + m + 1)`,
`temperedGrunwaldNabla a m w x k` agrees with `temperedNablaDiff m w x k`. -/
theorem temperedGrunwaldNabla_natCast_eq_temperedNablaDiff (m : ℕ) {a k : ℝ}
    (hk : k ∈ discreteRay (a + (m : ℝ) + 1)) (w x : ℝ → ℝ) :
    temperedGrunwaldNabla a (m : ℝ) w x k = temperedNablaDiff m w x k := by
  rw [temperedGrunwaldNabla_def, temperedNablaDiff_def,
    grunwaldNabla_natCast_eq_iter_backwardDiff m hk]

/-- Order continuity of `α ↦ temperedCaputoNabla a α w x k` on `(n - 1, n)` for `1 ≤ n` and
`k ∈ discreteRay (a + 1)`. -/
theorem continuousOn_temperedCaputoNabla {a k : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hk : k ∈ discreteRay (a + 1)) (w x : ℝ → ℝ) :
    ContinuousOn (fun α : ℝ ↦ temperedCaputoNabla a α w x k) (Set.Ioo ((n : ℝ) - 1) (n : ℝ)) := by
  have hk_grid : k ∈ discreteGrid a := discreteRay_succ_subset_discreteGrid a hk
  have hcont :
      Continuous fun α : ℝ ↦
        (w k)⁻¹ *
          grunwaldNabla a (α - (n : ℝ)) ((backwardDiff (1 : ℝ))^[n] (fun m ↦ w m * x m)) k :=
    continuous_const.mul
      ((continuous_grunwaldNabla a _ k).comp (continuous_id.sub continuous_const))
  refine hcont.continuousOn.congr fun α hα ↦ ?_
  rw [temperedCaputoNabla_def, nablaCaputoDiff_eq_grunwaldNabla_iter_backwardDiff hn hα hk_grid]

/-- Order continuity of `α ↦ temperedRLNabla a α w x k` on `(n - 1, n)` for `1 ≤ n` and any
`k ∈ discreteRay (a + 1)`. -/
theorem continuousOn_temperedRLNabla_of_mem_succ {a k : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hk : k ∈ discreteRay (a + 1)) (w x : ℝ → ℝ) :
    ContinuousOn (fun α : ℝ ↦ temperedRLNabla a α w x k) (Set.Ioo ((n : ℝ) - 1) (n : ℝ)) := by
  refine (continuous_temperedGrunwaldNabla a w x k).continuousOn.congr fun α hα ↦ ?_
  exact temperedRLNabla_eq_temperedGrunwaldNabla hn hα hk w x

/-- Order continuity of `α ↦ temperedRLNabla a α w x k` on `(n - 1, n)` for `1 ≤ n` and
`k ∈ discreteRay (a + n + 1)`. -/
theorem continuousOn_temperedRLNabla {a k : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hk : k ∈ discreteRay (a + (n : ℝ) + 1)) (w x : ℝ → ℝ) :
    ContinuousOn (fun α : ℝ ↦ temperedRLNabla a α w x k) (Set.Ioo ((n : ℝ) - 1) (n : ℝ)) := by
  have hk' : k ∈ discreteRay (a + 1) := by
    have hshift : a + (n : ℝ) + 1 = (a + 1) + (n : ℝ) := by ring
    rw [hshift] at hk
    exact discreteRay_add_natCast_subset (a + 1) n hk
  exact continuousOn_temperedRLNabla_of_mem_succ hn hk' w x

/-- Left-hand endpoint limit `lim_{α → n⁻} {}_a^{\mathrm{C}}\nabla_k^{α, w} x(k) =
\nabla^{n, w} x(k)` on `(n - 1, n)` for `1 ≤ n` and `k ∈ discreteRay (a + 1)`. -/
theorem tendsto_temperedCaputoNabla_left_nat {a k : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hk : k ∈ discreteRay (a + 1)) (w x : ℝ → ℝ) :
    Filter.Tendsto (fun α : ℝ ↦ temperedCaputoNabla a α w x k)
      (nhdsWithin (n : ℝ) (Set.Ioo ((n : ℝ) - 1) (n : ℝ)))
      (nhds (temperedNablaDiff n w x k)) := by
  have hk_grid : k ∈ discreteGrid a := discreteRay_succ_subset_discreteGrid a hk
  let F : ℝ → ℝ := fun α ↦
    (w k)⁻¹ * grunwaldNabla a (α - (n : ℝ)) ((backwardDiff (1 : ℝ))^[n] (fun m ↦ w m * x m)) k
  have hcont : Continuous F :=
    continuous_const.mul
      ((continuous_grunwaldNabla a _ k).comp (continuous_id.sub continuous_const))
  have htend :
      Filter.Tendsto F (nhdsWithin (n : ℝ) (Set.Ioo ((n : ℝ) - 1) (n : ℝ))) (nhds (F (n : ℝ))) :=
    (hcont.continuousAt (x := (n : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hval : F (n : ℝ) = temperedNablaDiff n w x k := by
    dsimp [F]
    rw [sub_self, grunwaldNabla_zero_order hk, temperedNablaDiff_def]
  rw [hval] at htend
  refine tendsto_nhdsWithin_congr (fun α hα ↦ ?_) htend
  dsimp [F]
  rw [temperedCaputoNabla_def, nablaCaputoDiff_eq_grunwaldNabla_iter_backwardDiff hn hα hk_grid]

/-- Right-hand endpoint limit as `α → (n - 1)⁺` on `(n - 1, n)` for `w`-tempered Caputo
fractional differences with `1 ≤ n`, `w a ≠ 0`, and `k ∈ discreteRay (a + 1)`. -/
theorem tendsto_temperedCaputoNabla_right_sub_one {a k : ℝ} {n : ℕ} (hn : 1 ≤ n)
    {w : ℝ → ℝ} (hwa : w a ≠ 0) (hk : k ∈ discreteRay (a + 1)) (x : ℝ → ℝ) :
    Filter.Tendsto
      (fun α : ℝ ↦
        temperedCaputoNabla a α w x k + (w a / w k) * temperedNablaDiff (n - 1) w x a)
      (nhdsWithin ((n : ℝ) - 1) (Set.Ioo ((n : ℝ) - 1) (n : ℝ)))
      (nhds (temperedNablaDiff (n - 1) w x k)) := by
  have hk_grid : k ∈ discreteGrid a := discreteRay_succ_subset_discreteGrid a hk
  have hk_ray : k ∈ discreteRay a := discreteRay_add_one_subset a hk
  let z : ℝ → ℝ := fun m ↦ w m * x m
  let F : ℝ → ℝ := fun α ↦
    (w k)⁻¹ * grunwaldNabla a (α - (n : ℝ)) ((backwardDiff (1 : ℝ))^[n] z) k +
      (w a / w k) * temperedNablaDiff (n - 1) w x a
  have hcont : Continuous F :=
    (continuous_const.mul
      ((continuous_grunwaldNabla a _ k).comp (continuous_id.sub continuous_const))).add
      continuous_const
  have htend :
      Filter.Tendsto F (nhdsWithin ((n : ℝ) - 1) (Set.Ioo ((n : ℝ) - 1) (n : ℝ)))
        (nhds (F ((n : ℝ) - 1))) :=
    (hcont.continuousAt (x := (n : ℝ) - 1)).tendsto.mono_left nhdsWithin_le_nhds
  have hval : F ((n : ℝ) - 1) = temperedNablaDiff (n - 1) w x k := by
    dsimp [F]
    have hsub : (n : ℝ) - 1 - (n : ℝ) = -(1 : ℝ) := by ring
    have hg1 : Real.Gamma (1 : ℝ) ≠ 0 := by
      rw [Real.Gamma_one]
      exact one_ne_zero
    have hiter : (backwardDiff (1 : ℝ))^[n] z =
        backwardDiff (1 : ℝ) ((backwardDiff (1 : ℝ))^[n - 1] z) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn]
      exact Function.iterate_succ_apply' (backwardDiff (1 : ℝ)) (n - 1) z
    rw [hsub, hiter, grunwaldNabla_neg_eq_nablaFracSum hg1 hk_grid, nablaFracSum_one,
      raySum_backwardDiff_eq_sub hk_ray, temperedNablaDiff_def, temperedNablaDiff_def]
    have hw_cancel : w a * (w a)⁻¹ = 1 := mul_inv_cancel₀ hwa
    calc
      (w k)⁻¹ * ((backwardDiff 1)^[n - 1] z k - (backwardDiff 1)^[n - 1] z a) +
          w a / w k * ((w a)⁻¹ * (backwardDiff 1)^[n - 1] z a) =
          (w k)⁻¹ * (backwardDiff 1)^[n - 1] z k - (w k)⁻¹ * (backwardDiff 1)^[n - 1] z a +
            (w a * (w a)⁻¹) * ((w k)⁻¹ * (backwardDiff 1)^[n - 1] z a) := by
              rw [div_eq_mul_inv]; ring
      _ = (w k)⁻¹ * (backwardDiff 1)^[n - 1] z k := by
            rw [hw_cancel]; ring
  rw [hval] at htend
  refine tendsto_nhdsWithin_congr (fun α hα ↦ ?_) htend
  dsimp [F, z]
  rw [temperedCaputoNabla_def, nablaCaputoDiff_eq_grunwaldNabla_iter_backwardDiff hn hα hk_grid]

/-- Left-hand endpoint limit `lim_{α → n⁻} {}_a^{\mathrm{R}}\nabla_k^{α, w} x(k) =
\nabla^{n, w} x(k)` on `(n - 1, n)` for `1 ≤ n` and `k ∈ discreteRay (a + n + 1)`. -/
theorem tendsto_temperedRLNabla_left_nat {a k : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hk : k ∈ discreteRay (a + (n : ℝ) + 1)) (w x : ℝ → ℝ) :
    Filter.Tendsto (fun α : ℝ ↦ temperedRLNabla a α w x k)
      (nhdsWithin (n : ℝ) (Set.Ioo ((n : ℝ) - 1) (n : ℝ)))
      (nhds (temperedNablaDiff n w x k)) := by
  have hk' : k ∈ discreteRay (a + 1) := by
    have hshift : a + (n : ℝ) + 1 = (a + 1) + (n : ℝ) := by ring
    rw [hshift] at hk
    exact discreteRay_add_natCast_subset (a + 1) n hk
  have htend :
      Filter.Tendsto (fun α : ℝ ↦ temperedGrunwaldNabla a α w x k)
        (nhdsWithin (n : ℝ) (Set.Ioo ((n : ℝ) - 1) (n : ℝ)))
        (nhds (temperedGrunwaldNabla a (n : ℝ) w x k)) :=
    ((continuous_temperedGrunwaldNabla a w x k).continuousAt (x := (n : ℝ))).tendsto.mono_left
      nhdsWithin_le_nhds
  rw [temperedGrunwaldNabla_natCast_eq_temperedNablaDiff n hk w x] at htend
  exact tendsto_nhdsWithin_congr
    (fun α hα ↦ (temperedRLNabla_eq_temperedGrunwaldNabla hn hα hk' w x).symm) htend

/-- Right-hand endpoint limit `lim_{α → (n - 1)⁺} {}_a^{\mathrm{R}}\nabla_k^{α, w} x(k) =
\nabla^{n - 1, w} x(k)` on `(n - 1, n)` for `1 ≤ n` and `k ∈ discreteRay (a + n)`. -/
theorem tendsto_temperedRLNabla_right_sub_one {a k : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hk : k ∈ discreteRay (a + (n : ℝ))) (w x : ℝ → ℝ) :
    Filter.Tendsto (fun α : ℝ ↦ temperedRLNabla a α w x k)
      (nhdsWithin ((n : ℝ) - 1) (Set.Ioo ((n : ℝ) - 1) (n : ℝ)))
      (nhds (temperedNablaDiff (n - 1) w x k)) := by
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  have hk_pred : k ∈ discreteRay (a + ((n - 1 : ℕ) : ℝ) + 1) := by
    have hshift : a + ((n - 1 : ℕ) : ℝ) + 1 = a + (n : ℝ) := by
      rw [hcast]; ring
    rwa [hshift]
  have hk' : k ∈ discreteRay (a + 1) := by
    have hshift : a + ((n - 1 : ℕ) : ℝ) + 1 = (a + 1) + ((n - 1 : ℕ) : ℝ) := by ring
    rw [hshift] at hk_pred
    exact discreteRay_add_natCast_subset (a + 1) (n - 1) hk_pred
  have htend :
      Filter.Tendsto (fun α : ℝ ↦ temperedGrunwaldNabla a α w x k)
        (nhdsWithin ((n : ℝ) - 1) (Set.Ioo ((n : ℝ) - 1) (n : ℝ)))
        (nhds (temperedGrunwaldNabla a ((n : ℝ) - 1) w x k)) :=
    ((continuous_temperedGrunwaldNabla a w x k).continuousAt (x := (n : ℝ) - 1)).tendsto.mono_left
      nhdsWithin_le_nhds
  rw [← hcast, temperedGrunwaldNabla_natCast_eq_temperedNablaDiff (n - 1) hk_pred w x] at htend
  rw [hcast] at htend
  exact tendsto_nhdsWithin_congr
    (fun α hα ↦ (temperedRLNabla_eq_temperedGrunwaldNabla hn hα hk' w x).symm) htend

/-- Combined continuity on `(n - 1, n)` and unilateral endpoint limits at `n` and `n - 1` for
`w`-tempered Caputo and Riemann--Liouville fractional differences. -/
theorem tempered_order_continuity_and_limits {a : ℝ} {n : ℕ} (hn : 1 ≤ n)
    {w : ℝ → ℝ} (hwa : w a ≠ 0) (x : ℝ → ℝ) :
    (∀ k ∈ discreteRay (a + 1),
      ContinuousOn (fun α : ℝ ↦ temperedCaputoNabla a α w x k) (Set.Ioo ((n : ℝ) - 1) (n : ℝ))) ∧
      (∀ k ∈ discreteRay (a + (n : ℝ) + 1),
        ContinuousOn (fun α : ℝ ↦ temperedRLNabla a α w x k) (Set.Ioo ((n : ℝ) - 1) (n : ℝ))) ∧
      (∀ k ∈ discreteRay (a + 1),
        Filter.Tendsto (fun α : ℝ ↦ temperedCaputoNabla a α w x k)
          (nhdsWithin (n : ℝ) (Set.Ioo ((n : ℝ) - 1) (n : ℝ)))
          (nhds (temperedNablaDiff n w x k))) ∧
      (∀ k ∈ discreteRay (a + 1),
        Filter.Tendsto
          (fun α : ℝ ↦
            temperedCaputoNabla a α w x k + (w a / w k) * temperedNablaDiff (n - 1) w x a)
          (nhdsWithin ((n : ℝ) - 1) (Set.Ioo ((n : ℝ) - 1) (n : ℝ)))
          (nhds (temperedNablaDiff (n - 1) w x k))) ∧
      (∀ k ∈ discreteRay (a + (n : ℝ) + 1),
        Filter.Tendsto (fun α : ℝ ↦ temperedRLNabla a α w x k)
          (nhdsWithin (n : ℝ) (Set.Ioo ((n : ℝ) - 1) (n : ℝ)))
          (nhds (temperedNablaDiff n w x k))) ∧
      (∀ k ∈ discreteRay (a + (n : ℝ)),
        Filter.Tendsto (fun α : ℝ ↦ temperedRLNabla a α w x k)
          (nhdsWithin ((n : ℝ) - 1) (Set.Ioo ((n : ℝ) - 1) (n : ℝ)))
          (nhds (temperedNablaDiff (n - 1) w x k))) :=
  ⟨fun _ hk ↦ continuousOn_temperedCaputoNabla hn hk w x,
    fun _ hk ↦ continuousOn_temperedRLNabla hn hk w x,
    fun _ hk ↦ tendsto_temperedCaputoNabla_left_nat hn hk w x,
    fun _ hk ↦ tendsto_temperedCaputoNabla_right_sub_one hn hwa hk x,
    fun _ hk ↦ tendsto_temperedRLNabla_left_nat hn hk w x,
    fun _ hk ↦ tendsto_temperedRLNabla_right_sub_one hn hk w x⟩

/-! ### Uniform convergence of sequences for tempered Grünwald--Letnikov fractional sums -/

private lemma risingPow_succ_natCast_div_gamma_pos {α : ℝ} (hα : 0 < α) (r : ℕ) :
    0 < Real.risingPow ((r : ℝ) + 1) (α - 1) / Real.Gamma α := by
  rw [Real.risingPow_def]
  have h1 : 0 < (r : ℝ) + 1 + (α - 1) := by
    have : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    linarith
  have h2 : 0 < (r : ℝ) + 1 := by
    have : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    linarith
  exact div_pos (div_pos (Real.Gamma_pos_of_pos h1) (Real.Gamma_pos_of_pos h2))
    (Real.Gamma_pos_of_pos hα)

private lemma one_le_temperedGrunwaldNabla_neg_abs_const_one {a α k : ℝ} (hα : 0 < α)
    {w : ℝ → ℝ} (hw : ∀ m ∈ discreteRay (a + 1), w m ≠ 0) (hk : k ∈ discreteRay (a + 1)) :
    1 ≤ temperedGrunwaldNabla a (-α) (fun m ↦ |w m|) (fun _ ↦ 1) k := by
  have hgam : Real.Gamma (- -α) ≠ 0 := by
    rw [neg_neg]
    exact (Real.Gamma_pos_of_pos hα).ne'
  rcases (mem_discreteRay_iff (a + 1) k).mp hk with ⟨m, rfl⟩
  rw [temperedGrunwaldNabla_def, grunwaldNabla_eq_raySum_risingPow hgam hk, raySum_add_natCast,
    neg_neg, Finset.sum_range_succ]
  have hnonneg :
      0 ≤ ∑ j ∈ Finset.range m,
        Real.risingPow (a + 1 + (m : ℝ) - (a + 1 + (j : ℝ)) + 1) (α - 1) / Real.Gamma α *
          (|w (a + 1 + (j : ℝ))| * 1) := by
    refine Finset.sum_nonneg fun j hj ↦ ?_
    have hj' : j ≤ m := Nat.le_of_lt (Finset.mem_range.mp hj)
    have harg : a + 1 + (m : ℝ) - (a + 1 + (j : ℝ)) + 1 = ((m - j : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub hj']; ring
    rw [harg]
    exact mul_nonneg (risingPow_succ_natCast_div_gamma_pos hα (m - j)).le (by positivity)
  have hlast :
      Real.risingPow (a + 1 + (m : ℝ) - (a + 1 + (m : ℝ)) + 1) (α - 1) / Real.Gamma α *
        (|w (a + 1 + (m : ℝ))| * 1) = |w (a + 1 + (m : ℝ))| := by
    have harg : a + 1 + (m : ℝ) - (a + 1 + (m : ℝ)) + 1 = 1 := by ring
    rw [harg, Real.risingPow_def]
    have hadd : (1 : ℝ) + (α - 1) = α := by ring
    rw [hadd, Real.Gamma_one, div_one, div_self (Real.Gamma_pos_of_pos hα).ne', one_mul, mul_one]
  have hw_pos : 0 < |w (a + 1 + (m : ℝ))| := abs_pos.mpr (hw _ hk)
  rw [hlast, mul_add, inv_mul_cancel₀ hw_pos.ne']
  have hmul_nonneg :
      0 ≤ |w (a + 1 + (m : ℝ))|⁻¹ *
        ∑ j ∈ Finset.range m,
          Real.risingPow (a + 1 + (m : ℝ) - (a + 1 + (j : ℝ)) + 1) (α - 1) / Real.Gamma α *
            (|w (a + 1 + (j : ℝ))| * 1) :=
    mul_nonneg (inv_nonneg.mpr hw_pos.le) hnonneg
  linarith

/-- Quantitative stability estimate bounding `|temperedGrunwaldNabla a (-α) w y k -
temperedGrunwaldNabla a (-α) w x k|` on `discreteInterval (a + 1) b` by `δ` times the
`|w|`-tempered fractional sum of `1` whenever `|y j - x j| ≤ δ` across `discreteInterval (a + 1) b`.
-/
theorem abs_temperedGrunwaldNabla_neg_sub_le {y x : ℝ → ℝ} {a b α k δ : ℝ}
    (hdiff : ∀ j ∈ discreteInterval (a + 1) b, |y j - x j| ≤ δ) (hα : 0 < α)
    (w : ℝ → ℝ) (hk : k ∈ discreteInterval (a + 1) b) :
    |temperedGrunwaldNabla a (-α) w y k - temperedGrunwaldNabla a (-α) w x k| ≤
      δ * temperedGrunwaldNabla a (-α) (fun m ↦ |w m|) (fun _ ↦ 1) k := by
  rcases (mem_discreteInterval_iff).mp hk with ⟨hk_ray, hk_le⟩
  have hgam : Real.Gamma (- -α) ≠ 0 := by
    rw [neg_neg]
    exact (Real.Gamma_pos_of_pos hα).ne'
  rw [temperedGrunwaldNabla_def, temperedGrunwaldNabla_def, ← mul_sub, ← grunwaldNabla_sub,
    grunwaldNabla_eq_raySum_risingPow hgam hk_ray, temperedGrunwaldNabla_def,
    grunwaldNabla_eq_raySum_risingPow hgam hk_ray]
  rcases (mem_discreteRay_iff (a + 1) k).mp hk_ray with ⟨m, rfl⟩
  rw [raySum_add_natCast, raySum_add_natCast, abs_mul, abs_inv, neg_neg]
  calc
    |w (a + 1 + (m : ℝ))|⁻¹ *
        |∑ j ∈ Finset.range (m + 1),
          Real.risingPow (a + 1 + (m : ℝ) - (a + 1 + (j : ℝ)) + 1) (α - 1) / Real.Gamma α *
            (w (a + 1 + (j : ℝ)) * y (a + 1 + (j : ℝ)) -
              w (a + 1 + (j : ℝ)) * x (a + 1 + (j : ℝ)))| ≤
        |w (a + 1 + (m : ℝ))|⁻¹ *
          ∑ j ∈ Finset.range (m + 1),
            |Real.risingPow (a + 1 + (m : ℝ) - (a + 1 + (j : ℝ)) + 1) (α - 1) / Real.Gamma α *
              (w (a + 1 + (j : ℝ)) * (y (a + 1 + (j : ℝ)) - x (a + 1 + (j : ℝ))))| := by
      gcongr
      refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← mul_sub]
    _ ≤ |w (a + 1 + (m : ℝ))|⁻¹ *
          ∑ j ∈ Finset.range (m + 1),
            Real.risingPow (a + 1 + (m : ℝ) - (a + 1 + (j : ℝ)) + 1) (α - 1) / Real.Gamma α *
              (|w (a + 1 + (j : ℝ))| * δ) := by
      gcongr with j hj
      have hj' : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have harg : a + 1 + (m : ℝ) - (a + 1 + (j : ℝ)) + 1 = ((m - j : ℕ) : ℝ) + 1 := by
        rw [Nat.cast_sub hj']; ring
      have hpos :
          0 ≤ Real.risingPow (a + 1 + (m : ℝ) - (a + 1 + (j : ℝ)) + 1) (α - 1) / Real.Gamma α := by
        rw [harg]
        exact (risingPow_succ_natCast_div_gamma_pos hα (m - j)).le
      have hj_mem : a + 1 + (j : ℝ) ∈ discreteInterval (a + 1) b := by
        rw [mem_discreteInterval_iff]
        refine ⟨(mem_discreteRay_iff (a + 1) _).mpr ⟨j, rfl⟩, ?_⟩
        have hle_jm : (j : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hj'
        linarith
      rw [abs_mul, abs_mul, abs_of_nonneg hpos]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hdiff _ hj_mem) (abs_nonneg _)) hpos
    _ = δ *
          (|w (a + 1 + (m : ℝ))|⁻¹ *
            ∑ j ∈ Finset.range (m + 1),
              Real.risingPow (a + 1 + (m : ℝ) - (a + 1 + (j : ℝ)) + 1) (α - 1) / Real.Gamma α *
                (|w (a + 1 + (j : ℝ))| * 1)) := by
      have hsum :
          (∑ j ∈ Finset.range (m + 1),
            Real.risingPow (a + 1 + (m : ℝ) - (a + 1 + (j : ℝ)) + 1) (α - 1) / Real.Gamma α *
              (|w (a + 1 + (j : ℝ))| * δ)) =
          δ * ∑ j ∈ Finset.range (m + 1),
            Real.risingPow (a + 1 + (m : ℝ) - (a + 1 + (j : ℝ)) + 1) (α - 1) / Real.Gamma α *
              (|w (a + 1 + (j : ℝ))| * 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hsum]
      ring

/-- If `xSeq` converges uniformly to `x` on `discreteInterval (a + 1) b`, then for every `0 < α`,
nonvanishing weight `w` on `discreteRay (a + 1)`, and `k ∈ discreteInterval (a + 1) b`, the
`w`-tempered Grünwald--Letnikov fractional sums `temperedGrunwaldNabla a (-α) w (xSeq i) k`
converge to `temperedGrunwaldNabla a (-α) w x k` as `i → +∞`. -/
theorem tendsto_temperedGrunwaldNabla_neg_of_tendstoUniformlyOn {xSeq : ℕ → ℝ → ℝ} {x : ℝ → ℝ}
    {a b α k : ℝ} (hunif : TendstoUniformlyOn xSeq x Filter.atTop (discreteInterval (a + 1) b))
    (hα : 0 < α) {w : ℝ → ℝ} (hw : ∀ m ∈ discreteRay (a + 1), w m ≠ 0)
    (hk : k ∈ discreteInterval (a + 1) b) :
    Filter.Tendsto (fun i : ℕ ↦ temperedGrunwaldNabla a (-α) w (xSeq i) k)
      Filter.atTop (nhds (temperedGrunwaldNabla a (-α) w x k)) := by
  let κ : ℝ := temperedGrunwaldNabla a (-α) (fun m ↦ |w m|) (fun _ ↦ 1) k
  have hκ_ge : 1 ≤ κ :=
    one_le_temperedGrunwaldNabla_neg_abs_const_one hα hw ((mem_discreteInterval_iff.mp hk).1)
  have hκ_pos : 0 < κ := by linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hδ_pos : 0 < ε / (2 * κ) := div_pos hε (by positivity)
  have hev := (Metric.tendstoUniformlyOn_iff.mp hunif) (ε / (2 * κ)) hδ_pos
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨N, hN⟩
  refine ⟨N, fun i hi ↦ ?_⟩
  rw [Real.dist_eq]
  have hbound : ∀ j ∈ discreteInterval (a + 1) b, |xSeq i j - x j| ≤ ε / (2 * κ) := by
    intro j hj
    have hlt := hN i hi j hj
    rw [Real.dist_eq, abs_sub_comm] at hlt
    exact hlt.le
  have hle := abs_temperedGrunwaldNabla_neg_sub_le hbound hα w hk
  have hcalc : ε / (2 * κ) * κ = ε / 2 := by
    field_simp [hκ_pos.ne']
  change |temperedGrunwaldNabla a (-α) w (xSeq i) k -
    temperedGrunwaldNabla a (-α) w x k| < ε
  have hle' :
      |temperedGrunwaldNabla a (-α) w (xSeq i) k - temperedGrunwaldNabla a (-α) w x k| ≤ ε / 2 :=
    hle.trans_eq hcalc
  linarith

end Papers.arxiv_2302_04674
