module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ankit Bisain, Alan Edelman, and John Urschel,
   "A New Upper Bound For the Growth Factor in Gaussian Elimination with Complete Pivoting",
   arXiv:2312.00994, https://arxiv.org/abs/2312.00994 (DOI: https://doi.org/10.1112/blms.70034).
   Original paper copyright (c) 2023-2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Wilkinson's Linear Program and the Improved Optimization Hierarchy

Formalization of the pivot optimization problems, linear programming relaxations, duality bounds,
and asymptotic constant identities for complete-pivoting growth factors in Gaussian elimination.

## Main declarations

- Wilkinson's optimization problem and LP: `IsWilkinsonOptFeasible`,
  `IsWilkinsonLPFeasible`, `wilkinsonLPBound`, `geomMeanLPBound`,
  `wilkinson_lp_le`, `exists_isWilkinsonLPFeasible_eq`, `geomMean_lp_le`,
  `geomMeanLPBound_le`, `exp_wilkinsonLPBound_eq`, `exp_wilkinsonLPBound_le`,
  `prod_div_rpow_inv_le_of_isWilkinsonOptFeasible`.
- Improved optimization problem, LP relaxation, and equivalence: `IsImprovedOptFeasible`,
  `IsImprovedLPFeasible`, `improvedOptVal`, `improvedLPVal`,
  `rpow_inv_mul_rpow_inv_le_sqrt_two`, `one_add_two_div_sqrt_eleven_rpow_le`,
  `improvedOpt_relaxed_bound`, `isImprovedLPFeasible_log_of_isImprovedOptFeasible`,
  `isImprovedOptFeasible_pow_three_halves_mul_exp`, `bddAbove_improvedLP_objectives`,
  `bddAbove_improvedOpt_objectives`, `improvedOptVal_mem_Icc`,
  `asymptotic_const_at_sqrt_two_sub_one`.

## Source correspondence (`main.tex`)

- `eqn:wilk`: `exp_wilkinsonLPBound_eq`, `exp_wilkinsonLPBound_le`
- `prog:wilko`, `prog:wilkl`: `IsWilkinsonOptFeasible`, `IsWilkinsonLPFeasible`,
  `wilkinsonLPBound`, `wilkinson_lp_le`, `exists_isWilkinsonLPFeasible_eq`
- `prog:geomean`, `ineq:avg_bound`: `geomMeanLPBound`, `geomMean_lp_le`,
  `geomMeanLPBound_le`, `prod_div_rpow_inv_le_of_isWilkinsonOptFeasible`
- `prog:improvedo`, `ineq:r`, `prog:lin`: `IsImprovedOptFeasible`,
  `IsImprovedLPFeasible`, `rpow_inv_mul_rpow_inv_le_sqrt_two`,
  `one_add_two_div_sqrt_eleven_rpow_le`, `improvedOpt_relaxed_bound`,
  `isImprovedLPFeasible_log_of_isImprovedOptFeasible`
- Section 3.3 Proposition: `improvedOptVal`, `improvedLPVal`,
  `isImprovedOptFeasible_pow_three_halves_mul_exp`, `improvedOptVal_mem_Icc`
- Section 4.1 (`sub:tight`): `asymptotic_const_at_sqrt_two_sub_one`
-/

public section

namespace Papers.arxiv_2312_00994

/-! ### Private Calculus and Sum Helpers -/

private lemma monotoneOn_of_hasDerivAt_nonneg {f : ℝ → ℝ} (f' : ℝ → ℝ) {s : Set ℝ}
    (hs : Convex ℝ s) (hf : ∀ x ∈ s, HasDerivAt f (f' x) x)
    (hpos : ∀ x ∈ interior s, 0 ≤ f' x) : MonotoneOn f s :=
  monotoneOn_of_deriv_nonneg hs (fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hf x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by rw [(hf x (interior_subset hx)).deriv]; exact hpos x hx)

private lemma antitoneOn_of_hasDerivAt_nonpos {f : ℝ → ℝ} (f' : ℝ → ℝ) {s : Set ℝ}
    (hs : Convex ℝ s) (hf : ∀ x ∈ s, HasDerivAt f (f' x) x)
    (hneg : ∀ x ∈ interior s, f' x ≤ 0) : AntitoneOn f s :=
  antitoneOn_of_deriv_nonpos hs (fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hf x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by rw [(hf x (interior_subset hx)).deriv]; exact hneg x hx)

private lemma sum_Icc_succ (a : ℕ) (f : ℕ → ℝ) {k : ℕ} (hk : a ≤ k + 1) :
    ∑ i ∈ Finset.Icc a (k + 1), f i = (∑ i ∈ Finset.Icc a k, f i) + f (k + 1) := by
  have h : Finset.Icc a (k + 1) = insert (k + 1) (Finset.Icc a k) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [h, Finset.sum_insert (by simp), add_comm]

private lemma prod_rpow_eq_rpow_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (y : ℝ) : (∏ i ∈ s, f i ^ y) = (∏ i ∈ s, f i) ^ y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

/-! ### Wilkinson's Optimization Problem and Linear Program -/

/-- Feasibility for Wilkinson's pivot optimization problem on `n` steps: all pivots `p k` for
`1 ≤ k ≤ n` are positive and satisfy `∏ i ∈ [1, k], p i ≤ k ^ (k / 2) * (p k) ^ k`. -/
def IsWilkinsonOptFeasible (n : ℕ) (p : ℕ → ℝ) : Prop :=
  (∀ k ∈ Finset.Icc 1 n, 0 < p k) ∧
    (∀ k ∈ Finset.Icc 1 n,
      (∏ i ∈ Finset.Icc 1 k, p i) ≤ (k : ℝ) ^ ((k : ℝ) / 2) * (p k) ^ k)

/-- Feasibility for Wilkinson's logarithmic linear program on `n` steps:
`∑ i ∈ [1, k], q i ≤ (k / 2) * log k + k * q k` for all `1 ≤ k ≤ n`. -/
def IsWilkinsonLPFeasible (n : ℕ) (q : ℕ → ℝ) : Prop :=
  ∀ k ∈ Finset.Icc 1 n,
    (∑ i ∈ Finset.Icc 1 k, q i) ≤ (k : ℝ) / 2 * Real.log k + (k : ℝ) * q k

/-- The exact optimal value of Wilkinson's linear program on `n` steps. -/
noncomputable def wilkinsonLPBound (n : ℕ) : ℝ :=
  (1 / 2) * (Real.log n + ∑ k ∈ Finset.Icc 2 n, Real.log k / ((k : ℝ) - 1))

/-- The exact optimal value of the geometric-mean growth linear program on `n` steps. -/
noncomputable def geomMeanLPBound (n : ℕ) : ℝ :=
  (1 / 2) * ∑ k ∈ Finset.Icc 2 n, Real.log k / ((k : ℝ) - 1)

theorem isWilkinsonOptFeasible_def (n : ℕ) (p : ℕ → ℝ) :
    IsWilkinsonOptFeasible n p ↔ (∀ k ∈ Finset.Icc 1 n, 0 < p k) ∧
      (∀ k ∈ Finset.Icc 1 n,
        (∏ i ∈ Finset.Icc 1 k, p i) ≤ (k : ℝ) ^ ((k : ℝ) / 2) * (p k) ^ k) := Iff.rfl

theorem isWilkinsonLPFeasible_def (n : ℕ) (q : ℕ → ℝ) :
    IsWilkinsonLPFeasible n q ↔ ∀ k ∈ Finset.Icc 1 n,
      (∑ i ∈ Finset.Icc 1 k, q i) ≤ (k : ℝ) / 2 * Real.log k + (k : ℝ) * q k := Iff.rfl

theorem wilkinsonLPBound_def (n : ℕ) :
    wilkinsonLPBound n =
      (1 / 2) * (Real.log n + ∑ k ∈ Finset.Icc 2 n, Real.log k / ((k : ℝ) - 1)) := by rfl

theorem geomMeanLPBound_def (n : ℕ) :
    geomMeanLPBound n = (1 / 2) * ∑ k ∈ Finset.Icc 2 n, Real.log k / ((k : ℝ) - 1) := by rfl

@[simp]
theorem wilkinsonLPBound_one : wilkinsonLPBound 1 = 0 := by simp [wilkinsonLPBound]

@[simp]
theorem geomMeanLPBound_one : geomMeanLPBound 1 = 0 := by simp [geomMeanLPBound]

/-- Taking logarithms maps every feasible point of Wilkinson's optimization problem to a feasible
point of Wilkinson's linear program. -/
theorem isWilkinsonLPFeasible_log_of_isWilkinsonOptFeasible {n : ℕ} {p : ℕ → ℝ}
    (hp : IsWilkinsonOptFeasible n p) : IsWilkinsonLPFeasible n (fun k ↦ Real.log (p k)) := by
  intro k hk
  have hk_pos : (0 : ℝ) < k := by have := (Finset.mem_Icc.mp hk).1; positivity
  have hsub := Finset.Icc_subset_Icc_right (a := 1) (Finset.mem_Icc.mp hk).2
  have hle := Real.log_le_log (Finset.prod_pos fun i hi ↦ hp.1 i (hsub hi)) (hp.2 k hk)
  rwa [Real.log_prod fun i hi ↦ (hp.1 i (hsub hi)).ne',
    Real.log_mul (Real.rpow_pos_of_pos hk_pos _).ne' (pow_pos (hp.1 k hk) _).ne',
    Real.log_rpow hk_pos, Real.log_pow] at hle

/-- The identically zero sequence is feasible for Wilkinson's linear program. -/
theorem isWilkinsonLPFeasible_zero (n : ℕ) : IsWilkinsonLPFeasible n (fun _ ↦ 0) := by
  intro k hk
  have hlog : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast (Finset.mem_Icc.mp hk).1)
  simp only [Finset.sum_const_zero, mul_zero, add_zero]; positivity

/-- The identically one sequence is feasible for Wilkinson's optimization problem. -/
theorem isWilkinsonOptFeasible_one (n : ℕ) : IsWilkinsonOptFeasible n (fun _ ↦ 1) := by
  refine ⟨fun _ _ ↦ zero_lt_one, fun k hk ↦ ?_⟩
  simp only [Finset.prod_const_one, one_pow, mul_one]
  exact Real.one_le_rpow (by exact_mod_cast (Finset.mem_Icc.mp hk).1) (by positivity)

/-- Restricting a feasible point of Wilkinson's LP from `n` steps to `m ≤ n` steps preserves
feasibility. -/
theorem isWilkinsonLPFeasible_of_le {m n : ℕ} (hmn : m ≤ n) {q : ℕ → ℝ}
    (hq : IsWilkinsonLPFeasible n q) : IsWilkinsonLPFeasible m q :=
  fun k hk ↦ hq k (Finset.Icc_subset_Icc_right hmn hk)

private lemma sum_Icc_add_const (q : ℕ → ℝ) (k : ℕ) (c : ℝ) :
    (∑ i ∈ Finset.Icc 1 k, (q i + c)) = (∑ i ∈ Finset.Icc 1 k, q i) + (k : ℝ) * c := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc]; simp

/-- Feasibility for Wilkinson's LP is invariant under adding a constant shift. -/
theorem isWilkinsonLPFeasible_shift {n : ℕ} {q : ℕ → ℝ}
    (hq : IsWilkinsonLPFeasible n q) (c : ℝ) :
    IsWilkinsonLPFeasible n (fun k ↦ q k + c) := fun k hk ↦ by
  dsimp only; rw [sum_Icc_add_const]; linarith [hq k hk]

private lemma avg_diff_eq (q : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc 1 n, (q 1 - q k) =
      q 1 - (∑ i ∈ Finset.Icc 1 n, q i) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc]
  simp only [Nat.add_sub_cancel, nsmul_eq_mul]; field_simp [hn_pos.ne']

private lemma telescoping_geomMean (q : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    q 1 - (∑ i ∈ Finset.Icc 1 n, q i) / (n : ℝ) =
      ∑ k ∈ Finset.Icc 2 n,
        ((∑ i ∈ Finset.Icc 1 k, q i) - (k : ℝ) * q k) / ((k : ℝ) * ((k : ℝ) - 1)) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [sum_Icc_succ 2 _ (by omega), ← ih, sum_Icc_succ 1 _ (by omega)]
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
    push_cast; field_simp [hm_pos.ne', (show (m : ℝ) + 1 ≠ 0 by positivity)]; ring

/-- Geometric-mean growth LP duality: every feasible point of Wilkinson's LP on `n ≥ 1` steps
satisfies `(1 / n) * ∑ k ∈ [1, n], (q 1 - q k) ≤ geomMeanLPBound n`. -/
theorem geomMean_lp_le {n : ℕ} (hn : 1 ≤ n) {q : ℕ → ℝ} (hq : IsWilkinsonLPFeasible n q) :
    (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc 1 n, (q 1 - q k) ≤ geomMeanLPBound n := by
  rw [avg_diff_eq q hn, telescoping_geomMean q hn, geomMeanLPBound_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
  have hk_pos : (0 : ℝ) < k := by positivity
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    linarith [show (2 : ℝ) ≤ k by exact_mod_cast hk2]
  have hsub : (∑ i ∈ Finset.Icc 1 k, q i) - (k : ℝ) * q k ≤ (k : ℝ) / 2 * Real.log k := by
    linarith [hq k (Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hk).2⟩)]
  calc ((∑ i ∈ Finset.Icc 1 k, q i) - (k : ℝ) * q k) / ((k : ℝ) * ((k : ℝ) - 1))
      ≤ ((k : ℝ) / 2 * Real.log k) / ((k : ℝ) * ((k : ℝ) - 1)) :=
        div_le_div_of_nonneg_right hsub (mul_pos hk_pos hk1_pos).le
    _ = 1 / 2 * (Real.log k / ((k : ℝ) - 1)) := by field_simp [hk_pos.ne', hk1_pos.ne']

/-- Wilkinson's LP duality bound: every feasible point of Wilkinson's LP on `n ≥ 1` steps
satisfies `q 1 - q n ≤ wilkinsonLPBound n`. -/
theorem wilkinson_lp_le {n : ℕ} (hn : 1 ≤ n) {q : ℕ → ℝ}
    (hq : IsWilkinsonLPFeasible n q) : q 1 - q n ≤ wilkinsonLPBound n := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have havg := geomMean_lp_le hn hq; rw [avg_diff_eq q hn] at havg
  have hlast : (∑ i ∈ Finset.Icc 1 n, q i) / (n : ℝ) - q n ≤ Real.log n / 2 := by
    rw [sub_le_iff_le_add, div_le_iff₀ hn_pos]
    linarith [hq n (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩)]
  rw [wilkinsonLPBound_def, geomMeanLPBound_def] at *; linarith

private lemma sum_neg_wilkinsonLPBound {k : ℕ} (hk : 1 ≤ k) :
    ∑ i ∈ Finset.Icc 1 k, (-wilkinsonLPBound i) = -(k : ℝ) * geomMeanLPBound k := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [sum_Icc_succ 1 _ (by omega), ih, wilkinsonLPBound_def, geomMeanLPBound_def,
      geomMeanLPBound_def, sum_Icc_succ 2 _ (by omega)]
    have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    rw [show ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) by push_cast; ring]
    push_cast; field_simp [hm_ne]; ring

/-- Exact attainment of Wilkinson's LP bound: for every `n ≥ 1`, there exists a feasible point of
Wilkinson's LP achieving `q 1 - q n = wilkinsonLPBound n`. -/
theorem exists_isWilkinsonLPFeasible_eq {n : ℕ} (hn : 1 ≤ n) :
    ∃ q : ℕ → ℝ, IsWilkinsonLPFeasible n q ∧ q 1 - q n = wilkinsonLPBound n := by
  refine ⟨fun k ↦ if k ≤ n then -wilkinsonLPBound k else 0, fun k hk ↦ ?_, by simp [hn]⟩
  have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
  have hsum : (∑ i ∈ Finset.Icc 1 k, if i ≤ n then -wilkinsonLPBound i else 0) =
      ∑ i ∈ Finset.Icc 1 k, (-wilkinsonLPBound i) :=
    Finset.sum_congr rfl fun i hi ↦ by simp [le_trans (Finset.mem_Icc.mp hi).2 hkn]
  dsimp only; simp only [hsum, hkn, ↓reduceIte]
  rw [sum_neg_wilkinsonLPBound (Finset.mem_Icc.mp hk).1, wilkinsonLPBound_def, geomMeanLPBound_def]
  ring_nf; exact le_rfl

private lemma log_div_antitoneOn : AntitoneOn (fun t : ℝ ↦ Real.log t / t) (Set.Ici 3) := by
  refine antitoneOn_of_hasDerivAt_nonpos (fun t ↦ (1 - Real.log t) / t ^ 2)
    (convex_Ici 3) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · have ht0 : t ≠ 0 := by linarith [Set.mem_Ici.mp ht]
    convert (Real.hasDerivAt_log ht0).div (hasDerivAt_id t) ht0 using 1
    · ext x; rfl
    · simp only [id_eq]; field_simp [ht0]
  · rw [interior_Ici] at ht
    have hlog_ge : 1 ≤ Real.log t := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_three.le.trans (Set.mem_Ioi.mp ht).le)
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg t)

private lemma log_div_le_sq_log_diff {k : ℕ} (hk : 4 ≤ k) :
    Real.log k / (k : ℝ) ≤ ((Real.log k) ^ 2 - (Real.log ((k - 1 : ℕ) : ℝ)) ^ 2) / 2 := by
  rw [show ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 by rw [Nat.cast_sub (by omega), Nat.cast_one]]
  have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast hk
  let g : ℝ → ℝ := fun t ↦ (Real.log t) ^ 2 / 2 - (Real.log k / (k : ℝ)) * t
  have hmono : MonotoneOn g (Set.Icc ((k : ℝ) - 1) k) := by
    refine monotoneOn_of_hasDerivAt_nonneg (fun t ↦ Real.log t / t - Real.log k / (k : ℝ))
      (convex_Icc _ _) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · have ht0 : t ≠ 0 := by linarith [ht.1]
      exact (by convert ((Real.hasDerivAt_log ht0).pow 2).div_const 2 using 1; ring :
        HasDerivAt (fun x : ℝ ↦ (Real.log x) ^ 2 / 2) (Real.log t / t) t).sub
        (by simpa using (hasDerivAt_id t).const_mul (Real.log k / (k : ℝ)))
    · rw [interior_Icc] at ht
      linarith [log_div_antitoneOn (by linarith [ht.1] : (3 : ℝ) ≤ t)
        (by linarith : (3 : ℝ) ≤ k) ht.2.le]
  have hle := hmono (Set.left_mem_Icc.mpr (by linarith)) (Set.right_mem_Icc.mpr (by linarith))
    (by linarith)
  dsimp only [g] at hle; linarith

private lemma log_div_mul_sub_one_le {k : ℕ} (hk : 6 ≤ k) :
    Real.log k / ((k : ℝ) * ((k : ℝ) - 1)) ≤
      (Real.log ((k - 1 : ℕ) : ℝ) + 6 / 5) / ((k : ℝ) - 1) -
        (Real.log k + 6 / 5) / (k : ℝ) := by
  rw [show ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 by rw [Nat.cast_sub (by omega), Nat.cast_one]]
  have hk6 : (6 : ℝ) ≤ k := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < k := by linarith
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hk1_pos hk_pos)
  rw [Real.log_div hk1_pos.ne' hk_pos.ne', inv_div] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog hk_pos.le
  have hsimp : (k : ℝ) * (1 - (k : ℝ) / ((k : ℝ) - 1)) = -((k : ℝ) / ((k : ℝ) - 1)) := by
    field_simp [hk1_pos.ne']; ring
  have h2 : (k : ℝ) / ((k : ℝ) - 1) ≤ 6 / 5 := by rw [div_le_iff₀ hk1_pos]; linarith
  have hnum : 0 ≤ (k : ℝ) * (Real.log ((k : ℝ) - 1) - Real.log k) + 6 / 5 := by linarith
  have hid : (Real.log ((k : ℝ) - 1) + 6 / 5) / ((k : ℝ) - 1) -
      (Real.log k + 6 / 5) / (k : ℝ) - Real.log k / ((k : ℝ) * ((k : ℝ) - 1)) =
      ((k : ℝ) * (Real.log ((k : ℝ) - 1) - Real.log k) + 6 / 5) /
        ((k : ℝ) * ((k : ℝ) - 1)) := by field_simp [hk_pos.ne', hk1_pos.ne']; ring
  linarith [div_nonneg hnum (mul_pos hk_pos hk1_pos).le]

private lemma sum_log_div_sub_one_le_potential {n : ℕ} (hn : 5 ≤ n) :
    ∑ k ∈ Finset.Icc 2 n, Real.log k / ((k : ℝ) - 1) ≤
      (Real.log n) ^ 2 / 2 + 2 * Real.log 2 - (Real.log n + 6 / 5) / (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [show ∑ k ∈ Finset.Icc (2 : ℕ) 5, Real.log k / ((k : ℝ) - 1) =
        Real.log 2 + Real.log 3 / 2 + Real.log 4 / 3 + Real.log 5 / 4 by
      rw [show Finset.Icc (2 : ℕ) 5 = {2, 3, 4, 5} by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton]; ring]
    have h4 := Real.log_four_eq
    nlinarith [Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_three_lt_d9,
      Real.log_five_gt_d9, Real.log_five_lt_d9]
  | succ m hm ih =>
    rw [sum_Icc_succ 2 _ (by omega)]
    have h1 := log_div_le_sq_log_diff (k := m + 1) (by omega)
    have h2 := log_div_mul_sub_one_le (k := m + 1) (by omega)
    have hcast : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
    rw [show ((m + 1 - 1 : ℕ) : ℝ) = (m : ℝ) by simp] at h1 h2; rw [hcast] at h2
    have hm_pos : (0 : ℝ) < m := by positivity
    have hm1_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
    have hsplit : Real.log (m + 1 : ℕ) / (((m + 1 : ℕ) : ℝ) - 1) =
        Real.log (m + 1 : ℕ) / ((m + 1 : ℕ) : ℝ) +
          Real.log (m + 1 : ℕ) / (((m + 1 : ℕ) : ℝ) * (m : ℝ)) := by
      rw [hcast]; field_simp [hm_pos.ne', hm1_pos.ne']; push_cast; ring
    linarith

/-- Harmonic-logarithmic upper bound for the geometric-mean LP value:
`geomMeanLPBound n ≤ (log n) ^ 2 / 4 + log 2` for every `n ≥ 1`. -/
theorem geomMeanLPBound_le {n : ℕ} (hn : 1 ≤ n) :
    geomMeanLPBound n ≤ (Real.log n) ^ 2 / 4 + Real.log 2 := by
  rw [geomMeanLPBound_def]
  suffices h : ∑ k ∈ Finset.Icc 2 n, Real.log k / ((k : ℝ) - 1) ≤
      (Real.log n) ^ 2 / 2 + 2 * Real.log 2 by linarith
  by_cases hn5 : 5 ≤ n
  · have hlog_nonneg : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
    linarith [sum_log_div_sub_one_le_potential hn5,
      show 0 ≤ (Real.log n + 6 / 5) / (n : ℝ) by positivity]
  · obtain rfl | rfl | rfl | rfl : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
    · simp only [Finset.Icc_eq_empty_of_lt (by omega : 1 < 2), Finset.sum_empty, Nat.cast_one,
        Real.log_one]; linarith [Real.log_two_gt_d9]
    · simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_ofNat]
      nlinarith [Real.log_two_gt_d9]
    · rw [show Finset.Icc (2 : ℕ) 3 = {2, 3} by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton]
      nlinarith [Real.log_two_gt_d9, Real.log_three_gt_d9, Real.log_three_lt_d9]
    · rw [show Finset.Icc (2 : ℕ) 4 = {2, 3, 4} by decide]
      norm_num [Finset.sum_insert, Finset.sum_singleton]
      have h4 := Real.log_four_eq
      nlinarith [Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_three_lt_d9]

/-- Exponential form of Wilkinson's exact LP bound for `n ≥ 1`. -/
theorem exp_wilkinsonLPBound_eq {n : ℕ} (hn : 1 ≤ n) :
    Real.exp (wilkinsonLPBound n) =
      Real.sqrt n *
        (∏ k ∈ Finset.Icc 2 n, (k : ℝ) ^ (1 / ((k : ℝ) - 1))) ^ ((1 : ℝ) / 2) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hterm_pos : ∀ k ∈ Finset.Icc 2 n, 0 < (k : ℝ) ^ (1 / ((k : ℝ) - 1)) := fun k hk ↦
    Real.rpow_pos_of_pos (by have := (Finset.mem_Icc.mp hk).1; positivity) _
  rw [wilkinsonLPBound_def, mul_add, Real.exp_add]; congr 1
  · rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hn_pos, mul_comm]
  · rw [Real.rpow_def_of_pos (Finset.prod_pos hterm_pos),
      Real.log_prod fun k hk ↦ (hterm_pos k hk).ne', mul_comm]
    congr 2; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Real.log_rpow (by have := (Finset.mem_Icc.mp hk).1; positivity)]; ring

/-- Wilkinson's crude exponential upper bound for `n ≥ 1`:
`exp (wilkinsonLPBound n) ≤ 2 * √n * n ^ (log n / 4)`. -/
theorem exp_wilkinsonLPBound_le {n : ℕ} (hn : 1 ≤ n) :
    Real.exp (wilkinsonLPBound n) ≤ 2 * Real.sqrt n * (n : ℝ) ^ (Real.log n / 4) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hle : wilkinsonLPBound n ≤ Real.log 2 + Real.log n / 2 + (Real.log n) ^ 2 / 4 := by
    have h1 := geomMeanLPBound_le hn; rw [wilkinsonLPBound_def, geomMeanLPBound_def] at *; linarith
  refine (Real.exp_le_exp.mpr hle).trans_eq ?_
  rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2),
    Real.sqrt_eq_rpow, Real.rpow_def_of_pos hn_pos, Real.rpow_def_of_pos hn_pos]
  congr 2 <;> congr 1 <;> ring

/-- Geometric-mean pivot growth bound: every feasible point of Wilkinson's optimization problem
on `n ≥ 1` steps satisfies `(∏ k ∈ [1, n], p 1 / p k) ^ (1 / n) ≤ 2 * n ^ (log n / 4)`. -/
theorem prod_div_rpow_inv_le_of_isWilkinsonOptFeasible {n : ℕ} (hn : 1 ≤ n) {p : ℕ → ℝ}
    (hp : IsWilkinsonOptFeasible n p) :
    (∏ k ∈ Finset.Icc 1 n, (p 1 / p k)) ^ ((1 : ℝ) / n) ≤
      2 * (n : ℝ) ^ (Real.log n / 4) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hp1_pos : 0 < p 1 := hp.1 1 (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩)
  have hprod_pos : 0 < ∏ k ∈ Finset.Icc 1 n, (p 1 / p k) :=
    Finset.prod_pos fun k hk ↦ div_pos hp1_pos (hp.1 k hk)
  have hbound := (geomMean_lp_le hn (isWilkinsonLPFeasible_log_of_isWilkinsonOptFeasible hp)).trans
    (geomMeanLPBound_le hn)
  have hlog_eq : Real.log ((∏ k ∈ Finset.Icc 1 n, (p 1 / p k)) ^ ((1 : ℝ) / n)) =
      (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc 1 n, (Real.log (p 1) - Real.log (p k)) := by
    rw [Real.log_rpow hprod_pos, Real.log_prod fun k hk ↦ (div_pos hp1_pos (hp.1 k hk)).ne']
    congr 1; exact Finset.sum_congr rfl fun k hk ↦ Real.log_div hp1_pos.ne' (hp.1 k hk).ne'
  rw [← Real.exp_log (Real.rpow_pos_of_pos hprod_pos _), hlog_eq]
  refine (Real.exp_le_exp.mpr hbound).trans_eq ?_
  rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2),
    Real.rpow_def_of_pos hn_pos, mul_comm]; congr 2; ring

/-! ### Improved Optimization Problem and Improved Linear Program -/

/-- Feasibility for the improved pivot optimization problem on `n` steps, combining Wilkinson's
constraints with the low-rank Hadamard determinant constraints indexed by `2 ≤ k ≤ n - 1` and
`1 ≤ ℓ ≤ min (k - 1) (n - k)`. -/
def IsImprovedOptFeasible (n : ℕ) (p : ℕ → ℝ) : Prop :=
  IsWilkinsonOptFeasible n p ∧
    ∀ k ∈ Finset.Icc 2 (n - 1), ∀ ℓ ∈ Finset.Icc 1 (min (k - 1) (n - k)),
      (∏ i ∈ Finset.Icc 1 k, p i) ≤
        (k : ℝ) ^ k * (p (k + ℓ)) ^ (k - ℓ) * (p k + p (k + ℓ)) ^ ℓ /
          (((k - ℓ : ℕ) : ℝ) ^ (((k - ℓ : ℕ) : ℝ) / 2) *
            (ℓ : ℝ) ^ ((ℓ : ℝ) / 2))

/-- Feasibility for the improved linear program on `n` steps, combining Wilkinson's LP constraints
with the linearized long-range constraints. -/
def IsImprovedLPFeasible (n : ℕ) (q : ℕ → ℝ) : Prop :=
  IsWilkinsonLPFeasible n q ∧
    ∀ k ∈ Finset.Icc 2 (n - 1), ∀ ℓ ∈ Finset.Icc 1 (min (k - 1) (n - k)),
      (∑ i ∈ Finset.Icc 1 k, q i) ≤
        (k : ℝ) / 2 * Real.log ((11 : ℝ) / 4 * k) +
          ((k - ℓ : ℕ) : ℝ) * q (k + ℓ) + (ℓ : ℝ) * q k

/-- The optimal value (supremum of `p 1 / p n`) of the improved optimization problem. -/
noncomputable def improvedOptVal (n : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ p, IsImprovedOptFeasible n p ∧ r = p 1 / p n}

/-- The optimal value (supremum of `q 1 - q n`) of the improved linear program. -/
noncomputable def improvedLPVal (n : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ q, IsImprovedLPFeasible n q ∧ r = q 1 - q n}

theorem isImprovedOptFeasible_def (n : ℕ) (p : ℕ → ℝ) :
    IsImprovedOptFeasible n p ↔ IsWilkinsonOptFeasible n p ∧
      ∀ k ∈ Finset.Icc 2 (n - 1), ∀ ℓ ∈ Finset.Icc 1 (min (k - 1) (n - k)),
        (∏ i ∈ Finset.Icc 1 k, p i) ≤
          (k : ℝ) ^ k * (p (k + ℓ)) ^ (k - ℓ) * (p k + p (k + ℓ)) ^ ℓ /
            (((k - ℓ : ℕ) : ℝ) ^ (((k - ℓ : ℕ) : ℝ) / 2) *
              (ℓ : ℝ) ^ ((ℓ : ℝ) / 2)) := Iff.rfl

theorem isImprovedLPFeasible_def (n : ℕ) (q : ℕ → ℝ) :
    IsImprovedLPFeasible n q ↔ IsWilkinsonLPFeasible n q ∧
      ∀ k ∈ Finset.Icc 2 (n - 1), ∀ ℓ ∈ Finset.Icc 1 (min (k - 1) (n - k)),
        (∑ i ∈ Finset.Icc 1 k, q i) ≤ (k : ℝ) / 2 * Real.log ((11 : ℝ) / 4 * k) +
          ((k - ℓ : ℕ) : ℝ) * q (k + ℓ) + (ℓ : ℝ) * q k := Iff.rfl

theorem improvedOptVal_def (n : ℕ) :
    improvedOptVal n = sSup {r : ℝ | ∃ p, IsImprovedOptFeasible n p ∧ r = p 1 / p n} := by rfl

theorem improvedLPVal_def (n : ℕ) :
    improvedLPVal n = sSup {r : ℝ | ∃ q, IsImprovedLPFeasible n q ∧ r = q 1 - q n} := by rfl

private lemma denom_le_rpow_half {k ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓk : ℓ ≤ k - 1) :
    ((k - ℓ : ℕ) : ℝ) ^ (((k - ℓ : ℕ) : ℝ) / 2) * (ℓ : ℝ) ^ ((ℓ : ℝ) / 2) ≤
      (k : ℝ) ^ ((k : ℝ) / 2) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  calc ((k - ℓ : ℕ) : ℝ) ^ (((k - ℓ : ℕ) : ℝ) / 2) * (ℓ : ℝ) ^ ((ℓ : ℝ) / 2)
      ≤ (k : ℝ) ^ (((k - ℓ : ℕ) : ℝ) / 2) * (k : ℝ) ^ ((ℓ : ℝ) / 2) :=
        mul_le_mul
          (Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.sub_le k ℓ) (by positivity))
          (Real.rpow_le_rpow (by positivity) (by exact_mod_cast (show ℓ ≤ k by omega))
            (by positivity)) (by positivity) (by positivity)
    _ = (k : ℝ) ^ ((k : ℝ) / 2) := by
        rw [← Real.rpow_add hk_pos]; congr 1
        linarith [show ((k - ℓ : ℕ) : ℝ) + (ℓ : ℝ) = (k : ℝ) by
          exact_mod_cast Nat.sub_add_cancel (by omega : ℓ ≤ k)]

/-- The identically one sequence is feasible for the improved optimization problem. -/
theorem isImprovedOptFeasible_one (n : ℕ) : IsImprovedOptFeasible n (fun _ ↦ 1) := by
  refine ⟨isWilkinsonOptFeasible_one n, fun k hk ℓ hℓ ↦ ?_⟩
  have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
  have hℓ1 : 1 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
  have hℓk : ℓ ≤ k - 1 := le_trans (Finset.mem_Icc.mp hℓ).2 (min_le_left _ _)
  have hkl1 : 1 ≤ k - ℓ := by omega
  have hden_pos : 0 < ((k - ℓ : ℕ) : ℝ) ^ (((k - ℓ : ℕ) : ℝ) / 2) *
      (ℓ : ℝ) ^ ((ℓ : ℝ) / 2) := by positivity
  simp only [Finset.prod_const_one, one_pow, mul_one]; rw [le_div_iff₀ hden_pos, one_mul]
  have hk_pow : (k : ℝ) ^ ((k : ℝ) / 2) ≤ (k : ℝ) ^ k := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ k by omega)) (by linarith)
  exact (denom_le_rpow_half hℓ1 hℓk).trans (hk_pow.trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))))

/-- The identically zero sequence is feasible for the improved linear program. -/
theorem isImprovedLPFeasible_zero (n : ℕ) : IsImprovedLPFeasible n (fun _ ↦ 0) := by
  refine ⟨isWilkinsonLPFeasible_zero n, fun k hk ℓ _ ↦ ?_⟩
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
  have hlog : 0 ≤ Real.log ((11 : ℝ) / 4 * k) := Real.log_nonneg (by linarith)
  simp only [Finset.sum_const_zero, mul_zero, add_zero]; positivity

/-- Feasibility for the improved linear program is invariant under adding a constant shift. -/
theorem isImprovedLPFeasible_shift {n : ℕ} {q : ℕ → ℝ}
    (hq : IsImprovedLPFeasible n q) (c : ℝ) :
    IsImprovedLPFeasible n (fun k ↦ q k + c) := by
  refine ⟨isWilkinsonLPFeasible_shift hq.1 c, fun k hk ℓ hℓ ↦ ?_⟩
  have hℓk : ℓ ≤ k := by have := le_trans (Finset.mem_Icc.mp hℓ).2 (min_le_left _ _); omega
  have hadd : ((k - ℓ : ℕ) : ℝ) + (ℓ : ℝ) = (k : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hℓk
  have hc : ((k - ℓ : ℕ) : ℝ) * c + (ℓ : ℝ) * c = (k : ℝ) * c := by rw [← add_mul, hadd]
  dsimp only; rw [sum_Icc_add_const]; linarith [hq.2 k hk ℓ hℓ]

/-- Restricting a feasible point of the improved LP from `n` steps to `m ≤ n` steps preserves
feasibility. -/
theorem isImprovedLPFeasible_of_le {m n : ℕ} (hmn : m ≤ n) {q : ℕ → ℝ}
    (hq : IsImprovedLPFeasible n q) : IsImprovedLPFeasible m q :=
  ⟨isWilkinsonLPFeasible_of_le hmn hq.1, fun k hk ℓ hℓ ↦ hq.2 k
    (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
      by have := (Finset.mem_Icc.mp hk).2; omega⟩) ℓ
    (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hℓ).1,
      le_trans (Finset.mem_Icc.mp hℓ).2 (min_le_min_left _ (Nat.sub_le_sub_right hmn k))⟩)⟩

/-! ### Relaxation from the Improved Optimization Problem to the Improved LP -/

private lemma mul_log_inv_sub_log_two_le {x : ℝ} (hx : 0 < x) :
    x * (Real.log (1 / x) - Real.log 2) ≤ 1 / 2 - x := by
  have h := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (by positivity : 0 < 1 / (2 * x))) hx.le
  rw [show (1 : ℝ) / (2 * x) = (1 / x) / 2 by field_simp [hx.ne'],
    Real.log_div (by positivity) (by norm_num)] at h
  linarith [show x * ((1 / x) / 2 - 1) = 1 / 2 - x by field_simp [hx.ne']]

/-- Binary-entropy inequality in exponential form:
`(1 / t) ^ (t / 2) * (1 / (1 - t)) ^ ((1 - t) / 2) ≤ √2` for all `t ∈ (0, 1)`. -/
theorem rpow_inv_mul_rpow_inv_le_sqrt_two {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (1 / t) ^ (t / 2) * (1 / (1 - t)) ^ ((1 - t) / 2) ≤ Real.sqrt 2 := by
  have ht0 : 0 < t := ht.1
  have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
  have hsum : t / 2 * Real.log (1 / t) + (1 - t) / 2 * Real.log (1 / (1 - t)) ≤
      Real.log 2 / 2 := by
    linarith [mul_log_inv_sub_log_two_le ht0, mul_log_inv_sub_log_two_le ht1]
  calc (1 / t) ^ (t / 2) * (1 / (1 - t)) ^ ((1 - t) / 2)
      = Real.exp (t / 2 * Real.log (1 / t) + (1 - t) / 2 * Real.log (1 / (1 - t))) := by
        rw [Real.rpow_def_of_pos (by positivity), Real.rpow_def_of_pos (by positivity),
          ← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (Real.log 2 / 2) := Real.exp_le_exp.mpr hsum
    _ = Real.sqrt 2 := by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; congr 1; ring

private lemma one_add_mul_log_div_monotoneOn :
    MonotoneOn (fun x : ℝ ↦ (1 + x) * Real.log (1 + x) / x) (Set.Ioi 0) := by
  refine monotoneOn_of_hasDerivAt_nonneg (fun x ↦ (x - Real.log (1 + x)) / x ^ 2)
    (convex_Ioi 0) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · have hx0 : (0 : ℝ) < x := Set.mem_Ioi.mp hx
    have h1x : (1 + x : ℝ) ≠ 0 := by linarith
    have hadd : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 x := by
      simpa using (hasDerivAt_id x).const_add 1
    have hnum : HasDerivAt (fun y : ℝ ↦ (1 + y) * Real.log (1 + y))
        (Real.log (1 + x) + 1) x := by convert hadd.mul (hadd.log h1x) using 1; field_simp [h1x]
    convert hnum.div (hasDerivAt_id x) hx0.ne' using 1
    · ext y; rfl
    · simp only [id_eq]; ring
  · rw [interior_Ioi] at hx
    have hle : Real.log (1 + x) ≤ x := by
      simpa using Real.log_le_sub_one_of_pos (by linarith [Set.mem_Ioi.mp hx] : (0 : ℝ) < 1 + x)
    exact div_nonneg (by linarith) (sq_nonneg x)

private lemma hasDerivAt_aux_g {s : ℝ} (hs : 1 < s) :
    let r : ℝ := 2 / Real.sqrt 11
    HasDerivAt (fun u : ℝ ↦ (1 - 1 / u) * Real.log (1 + r ^ u))
      ((r ^ s / (s ^ 2 * (1 + r ^ s))) *
        ((1 + r ^ s) * Real.log (1 + r ^ s) / r ^ s + s * (s - 1) * Real.log r)) s := by
  intro r
  have hr_pos : 0 < r := by positivity
  have hs0 : s ≠ 0 := by linarith
  have hrs_pos : 0 < r ^ s := Real.rpow_pos_of_pos hr_pos s
  have h1rs_pos : 0 < 1 + r ^ s := by linarith
  have h1 : HasDerivAt (fun u : ℝ ↦ 1 - 1 / u) (1 / s ^ 2) s := by
    convert (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_inv hs0) using 1
    · ext u; simp [one_div]
    · ring
  have hrpow : HasDerivAt (fun u : ℝ ↦ r ^ u) (r ^ s * Real.log r) s := by
    simpa [mul_comm] using (hasDerivAt_id s).const_rpow hr_pos
  have hlog : HasDerivAt (fun u : ℝ ↦ Real.log (1 + r ^ u))
      (r ^ s * Real.log r / (1 + r ^ s)) s := by
    convert (hrpow.const_add 1).log h1rs_pos.ne' using 1
  convert h1.mul hlog using 1; field_simp [hs0, hrs_pos.ne', h1rs_pos.ne']

/-- Key numerical bound for relaxing the improved nonlinear constraint to the improved LP:
`(1 + (2 / √11) ^ (1 / (1 - t))) ^ t ≤ √(11 / 8)` for all `t ∈ (0, 1)`. -/
theorem one_add_two_div_sqrt_eleven_rpow_le {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (1 + (2 / Real.sqrt 11) ^ (1 / (1 - t))) ^ t ≤ Real.sqrt (11 / 8) := by
  let r : ℝ := 2 / Real.sqrt 11
  have hr_pos : 0 < r := by positivity
  have hr_sq : r ^ 2 = 4 / 11 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hr_lt_one : r < 1 := by nlinarith [hr_sq]
  have hr2 : r ^ (2 : ℝ) = 4 / 11 := by rw [Real.rpow_two, hr_sq]
  have hlogr : Real.log r = -Real.log (11 / 4) / 2 := by
    have h1 : 2 * Real.log r = Real.log (4 / 11) := by rw [← hr_sq, Real.log_pow]; norm_num
    have h2 : Real.log (4 / 11) = -Real.log (11 / 4) := by
      rw [show (4 : ℝ) / 11 = (11 / 4)⁻¹ by norm_num, Real.log_inv]
    linarith
  have h1_lt : (1 : ℝ) < Real.log (11 / 4) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (Real.exp_one_lt_d9.trans (by norm_num))
  have hlogr_neg : Real.log r < 0 := by linarith
  let g : ℝ → ℝ := fun s ↦ (1 - 1 / s) * Real.log (1 + r ^ s)
  let h : ℝ → ℝ := fun s ↦
    (1 + r ^ s) * Real.log (1 + r ^ s) / r ^ s + s * (s - 1) * Real.log r
  have h_anti : AntitoneOn h (Set.Ici 1) := fun a ha b hb hab ↦ by
    have h1 := one_add_mul_log_div_monotoneOn (Real.rpow_pos_of_pos hr_pos b)
      (Real.rpow_pos_of_pos hr_pos a) (Real.rpow_le_rpow_of_exponent_ge hr_pos hr_lt_one.le hab)
    have h2 : b * (b - 1) * Real.log r ≤ a * (a - 1) * Real.log r :=
      mul_le_mul_of_nonpos_right (by have : 1 ≤ a := ha; nlinarith) hlogr_neg.le
    dsimp only [h]; linarith
  have hh2_eq : h 2 = (15 / 4) * Real.log (15 / 11) - Real.log (11 / 4) := by
    dsimp only [h]; rw [hr2, hlogr]; norm_num; ring
  have hh2_pos : 0 < h 2 := by
    rw [hh2_eq]
    have hlog := Real.log_lt_log (by positivity)
      (by norm_num : ((11 : ℝ) / 4) ^ 4 < ((15 : ℝ) / 11) ^ 15)
    rw [Real.log_pow, Real.log_pow] at hlog; push_cast at hlog; linarith
  have hh2_upper : h 2 ≤ 19 / 80 := by
    rw [hh2_eq]
    have h1 := Real.log_le_log (by norm_num) (by norm_num : (15 : ℝ) / 11 ≤ (111 / 100) ^ 3)
    rw [Real.log_pow] at h1; push_cast at h1
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 111 / 100)]
  have hh94_neg : h (9 / 4) ≤ 0 := by
    have h1 := one_add_mul_log_div_monotoneOn (Real.rpow_pos_of_pos hr_pos _)
      (Real.rpow_pos_of_pos hr_pos _)
      (Real.rpow_le_rpow_of_exponent_ge hr_pos hr_lt_one.le (by norm_num : (2 : ℝ) ≤ 9 / 4))
    rw [hr2] at h1
    have hlog15 : Real.log (1 + 4 / 11) ≤ 4 / 11 := by
      simpa using Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 + 4 / 11)
    have hfirst : (1 + r ^ ((9 : ℝ) / 4)) * Real.log (1 + r ^ ((9 : ℝ) / 4)) /
        r ^ ((9 : ℝ) / 4) ≤ 15 / 11 := calc
      _ ≤ (1 + 4 / 11) * Real.log (1 + 4 / 11) / (4 / 11) := h1
      _ ≤ (1 + 4 / 11) * (4 / 11) / (4 / 11) := by gcongr
      _ = 15 / 11 := by norm_num
    dsimp only [h]; rw [hlogr]; linarith
  have hg2_eq : g 2 = Real.log (15 / 11) / 2 := by dsimp only [g]; rw [hr2]; norm_num; ring
  have hgap : Real.log (15 / 11) / 2 + h 2 / 60 ≤ Real.log (11 / 8) / 2 := by
    have h121 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 121 / 120)
    have hsplit : Real.log (11 / 8) - Real.log (15 / 11) = Real.log (121 / 120) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
    linarith
  have hmid : ∀ s ∈ Set.Icc (2 : ℝ) (9 / 4), g s ≤ Real.log (15 / 11) / 2 + h 2 / 60 := by
    let φ : ℝ → ℝ := fun u ↦ g u - (h 2 / 15) * u
    have hφ_anti : AntitoneOn φ (Set.Icc 2 (9 / 4)) := by
      refine antitoneOn_of_hasDerivAt_nonpos
        (fun u ↦ r ^ u / (u ^ 2 * (1 + r ^ u)) * h u - h 2 / 15) (convex_Icc _ _)
        (fun u hu ↦ (hasDerivAt_aux_g (s := u) (by linarith [hu.1])).sub
          (by simpa using (hasDerivAt_id u).const_mul (h 2 / 15))) (fun u hu ↦ ?_)
      rw [interior_Icc] at hu
      have hru : r ^ u ≤ 4 / 11 :=
        (Real.rpow_le_rpow_of_exponent_ge hr_pos hr_lt_one.le hu.1.le).trans_eq hr2
      have hru_pos : 0 < r ^ u := Real.rpow_pos_of_pos hr_pos u
      have hfrac : r ^ u / (1 + r ^ u) ≤ 4 / 15 := by rw [div_le_iff₀ (by positivity)]; linarith
      have hcoeff : r ^ u / (u ^ 2 * (1 + r ^ u)) ≤ 1 / 15 := calc
        r ^ u / (u ^ 2 * (1 + r ^ u)) = (r ^ u / (1 + r ^ u)) / u ^ 2 := by
          rw [mul_comm, div_mul_eq_div_div]
        _ ≤ (4 / 15) / 4 := div_le_div₀ (by norm_num) hfrac (by norm_num) (by nlinarith [hu.1])
        _ = 1 / 15 := by norm_num
      have hhu : h u ≤ h 2 := h_anti (by norm_num) (Set.mem_Ici.mpr (by linarith [hu.1])) hu.1.le
      by_cases hsign : 0 ≤ h u
      · linarith [mul_le_mul hcoeff hhu hsign (by norm_num)]
      · linarith [mul_nonpos_of_nonneg_of_nonpos
          (by positivity : 0 ≤ r ^ u / (u ^ 2 * (1 + r ^ u))) (le_of_not_ge hsign)]
    intro s hs
    have hle := hφ_anti (Set.left_mem_Icc.mpr (by norm_num)) hs hs.1
    dsimp only [φ] at hle; rw [hg2_eq] at hle; nlinarith [hs.2]
  have hg_bound : ∀ s ∈ Set.Ioi (1 : ℝ), g s ≤ Real.log (11 / 8) / 2 := fun s hs ↦ by
    have hs1 : 1 < s := Set.mem_Ioi.mp hs
    by_cases hs2 : s ≤ 2
    · have hmono : MonotoneOn g (Set.Ioc 1 2) := by
        refine monotoneOn_of_hasDerivAt_nonneg (fun u ↦ r ^ u / (u ^ 2 * (1 + r ^ u)) * h u)
          (convex_Ioc 1 2) (fun u hu ↦ hasDerivAt_aux_g (s := u) hu.1) (fun u hu ↦ ?_)
        rw [interior_Ioc] at hu
        exact mul_nonneg (by positivity)
          (by linarith [h_anti (le_of_lt hu.1) (by norm_num) hu.2.le])
      have hgs := hmono ⟨hs1, hs2⟩ ⟨by norm_num, le_rfl⟩ hs2; rw [hg2_eq] at hgs; linarith
    · push Not at hs2
      by_cases hs94 : s ≤ 9 / 4
      · exact (hmid s ⟨hs2.le, hs94⟩).trans hgap
      · push Not at hs94
        have hanti : AntitoneOn g (Set.Ici (9 / 4)) := by
          refine antitoneOn_of_hasDerivAt_nonpos (fun u ↦ r ^ u / (u ^ 2 * (1 + r ^ u)) * h u)
            (convex_Ici (9 / 4))
            (fun u hu ↦ hasDerivAt_aux_g (s := u) (by linarith [Set.mem_Ici.mp hu]))
            (fun u hu ↦ ?_)
          rw [interior_Ici] at hu; have hu94 : (9 / 4 : ℝ) < u := Set.mem_Ioi.mp hu
          exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
            ((h_anti (by norm_num) (Set.mem_Ici.mpr (by linarith)) hu94.le).trans hh94_neg)
        exact (hanti Set.self_mem_Ici hs94.le hs94.le).trans
          ((hmid (9 / 4) ⟨by norm_num, le_rfl⟩).trans hgap)
  have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
  rw [show (1 + r ^ (1 / (1 - t))) ^ t = Real.exp (g (1 / (1 - t))) by
    rw [Real.rpow_def_of_pos (by positivity)]; dsimp only [g]
    rw [show 1 - 1 / (1 / (1 - t)) = t by field_simp [ht1.ne']; ring, mul_comm]]
  refine (Real.exp_le_exp.mpr (hg_bound _ ((one_lt_div ht1).mpr (by linarith [ht.1])))).trans_eq ?_
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 11 / 8)]; congr 1; ring

/-- Every feasible point of the improved optimization problem satisfies the relaxed multiplicative
bound `∏ i ∈ [1, k], p i ≤ (11 / 4 * k) ^ (k / 2) * p (k + ℓ) ^ (k - ℓ) * p k ^ ℓ`. -/
theorem improvedOpt_relaxed_bound {n : ℕ} {p : ℕ → ℝ} (hp : IsImprovedOptFeasible n p)
    {k ℓ : ℕ} (hk : k ∈ Finset.Icc 2 (n - 1))
    (hℓ : ℓ ∈ Finset.Icc 1 (min (k - 1) (n - k))) :
    (∏ i ∈ Finset.Icc 1 k, p i) ≤
      ((11 : ℝ) / 4 * k) ^ ((k : ℝ) / 2) * (p (k + ℓ)) ^ (k - ℓ) * (p k) ^ ℓ := by
  have ⟨hk2, hkn⟩ := Finset.mem_Icc.mp hk
  have ⟨hℓ1, hℓm⟩ := Finset.mem_Icc.mp hℓ
  have hℓk : ℓ ≤ k - 1 := le_trans hℓm (min_le_left _ _)
  have hℓn : ℓ ≤ n - k := le_trans hℓm (min_le_right _ _)
  have hkl1 : 1 ≤ k - ℓ := by omega
  have hpk_pos : 0 < p k := hp.1.1 k (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hpkl_pos : 0 < p (k + ℓ) := hp.1.1 (k + ℓ) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hk_pos : (0 : ℝ) < k := by positivity
  have hℓ_pos : (0 : ℝ) < ℓ := by positivity
  have hkl_pos : (0 : ℝ) < ((k - ℓ : ℕ) : ℝ) := by positivity
  by_cases hcase : p k ≤ (Real.sqrt 11 / 2) ^ ((k : ℝ) / ((k - ℓ : ℕ) : ℝ)) * p (k + ℓ)
  · have hsq11 : Real.sqrt 11 / 2 = ((11 : ℝ) / 4) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hpow : (p k) ^ (k - ℓ) ≤
        ((11 : ℝ) / 4) ^ ((k : ℝ) / 2) * (p (k + ℓ)) ^ (k - ℓ) := by
      refine (pow_le_pow_left₀ hpk_pos.le hcase _).trans_eq ?_
      rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        div_mul_cancel₀ _ hkl_pos.ne', hsq11, ← Real.rpow_mul (by norm_num)]; congr 2; ring
    have hsplit : (p k) ^ k = (p k) ^ (k - ℓ) * (p k) ^ ℓ := by
      rw [← pow_add, Nat.sub_add_cancel (by omega : ℓ ≤ k)]
    calc (∏ i ∈ Finset.Icc 1 k, p i) ≤ (k : ℝ) ^ ((k : ℝ) / 2) * (p k) ^ k :=
        hp.1.2 k (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      _ = (k : ℝ) ^ ((k : ℝ) / 2) * (p k) ^ (k - ℓ) * (p k) ^ ℓ := by rw [hsplit]; ring
      _ ≤ (k : ℝ) ^ ((k : ℝ) / 2) *
            (((11 : ℝ) / 4) ^ ((k : ℝ) / 2) * (p (k + ℓ)) ^ (k - ℓ)) *
            (p k) ^ ℓ := by gcongr
      _ = ((11 : ℝ) / 4 * k) ^ ((k : ℝ) / 2) * (p (k + ℓ)) ^ (k - ℓ) * (p k) ^ ℓ := by
        rw [Real.mul_rpow (by norm_num) hk_pos.le]; ring
  · push Not at hcase
    let t : ℝ := (ℓ : ℝ) / (k : ℝ)
    have ht : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨div_pos hℓ_pos hk_pos,
      (div_lt_one hk_pos).mpr (by exact_mod_cast (show ℓ < k by omega))⟩
    have ht0 : 0 < t := ht.1; have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
    have hkl_sum : ((k - ℓ : ℕ) : ℝ) + (ℓ : ℝ) = (k : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel (by omega : ℓ ≤ k)
    have h1t : 1 - t = ((k - ℓ : ℕ) : ℝ) / (k : ℝ) := by
      dsimp only [t]; field_simp [hk_pos.ne']; linarith
    have hinv1t : 1 / (1 - t) = (k : ℝ) / ((k - ℓ : ℕ) : ℝ) := by rw [h1t, one_div_div]
    let A : ℝ := (1 / t) ^ (t / 2) * (1 / (1 - t)) ^ ((1 - t) / 2)
    let B : ℝ := (1 + (2 / Real.sqrt 11) ^ (1 / (1 - t))) ^ t
    let d : ℝ :=
      ((k - ℓ : ℕ) : ℝ) ^ (((k - ℓ : ℕ) : ℝ) / 2) * (ℓ : ℝ) ^ ((ℓ : ℝ) / 2)
    have hA_nonneg : 0 ≤ A := by positivity
    have hB_nonneg : 0 ≤ B := by positivity
    have hratio : p (k + ℓ) / p k ≤ (2 / Real.sqrt 11) ^ (1 / (1 - t)) := by
      rw [hinv1t, div_le_iff₀ hpk_pos]
      have hinv : (2 / Real.sqrt 11) ^ ((k : ℝ) / ((k - ℓ : ℕ) : ℝ)) *
          (Real.sqrt 11 / 2) ^ ((k : ℝ) / ((k - ℓ : ℕ) : ℝ)) = 1 := by
        rw [← Real.mul_rpow (by positivity) (by positivity),
          show (2 / Real.sqrt 11) * (Real.sqrt 11 / 2) = 1 by
            field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 11)).ne'], Real.one_rpow]
      have hmul := mul_le_mul_of_nonneg_left hcase.le
        (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2 / Real.sqrt 11)
          ((k : ℝ) / ((k - ℓ : ℕ) : ℝ)))
      rw [← mul_assoc, hinv, one_mul] at hmul; linarith
    have hadd_pow : (p k + p (k + ℓ)) ^ ℓ ≤ (p k) ^ ℓ * B ^ (k : ℝ) := by
      rw [show p k + p (k + ℓ) = p k * (1 + p (k + ℓ) / p k) by field_simp [hpk_pos.ne'],
        mul_pow]
      dsimp only [B]
      rw [← Real.rpow_mul (by positivity), div_mul_cancel₀ _ hk_pos.ne', Real.rpow_natCast]
      gcongr
    have hcoeff_eq : (k : ℝ) ^ k / d = (k : ℝ) ^ ((k : ℝ) / 2) * A ^ (k : ℝ) := by
      dsimp only [A, d]
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
        ← Real.rpow_mul (by positivity),
        show t / 2 * (k : ℝ) = (ℓ : ℝ) / 2 by dsimp only [t]; field_simp [hk_pos.ne'],
        show (1 - t) / 2 * (k : ℝ) = ((k - ℓ : ℕ) : ℝ) / 2 by
          rw [h1t]; field_simp [hk_pos.ne'],
        show (1 : ℝ) / t = (k : ℝ) / (ℓ : ℝ) by dsimp only [t]; exact one_div_div _ _,
        hinv1t, Real.div_rpow hk_pos.le hℓ_pos.le, Real.div_rpow hk_pos.le hkl_pos.le]
      have hnum : (k : ℝ) ^ ((k : ℝ) / 2) * ((k : ℝ) ^ ((ℓ : ℝ) / 2) *
          (k : ℝ) ^ (((k - ℓ : ℕ) : ℝ) / 2)) = (k : ℝ) ^ k := by
        rw [← Real.rpow_add hk_pos, ← Real.rpow_add hk_pos, ← Real.rpow_natCast]
        congr 1; linarith
      field_simp [(Real.rpow_pos_of_pos hℓ_pos _).ne', (Real.rpow_pos_of_pos hkl_pos _).ne']
      linarith
    have hprod_le : A * B ≤ Real.sqrt (11 / 4) := calc
      A * B ≤ Real.sqrt 2 * Real.sqrt (11 / 8) :=
        mul_le_mul (rpow_inv_mul_rpow_inv_le_sqrt_two ht)
          (one_add_two_div_sqrt_eleven_rpow_le ht) hB_nonneg (by positivity)
      _ = Real.sqrt (11 / 4) := by rw [← Real.sqrt_mul (by norm_num)]; norm_num
    calc (∏ i ∈ Finset.Icc 1 k, p i)
        ≤ ((k : ℝ) ^ k / d) * (p (k + ℓ)) ^ (k - ℓ) * (p k + p (k + ℓ)) ^ ℓ := by
          simpa [d, mul_div_right_comm] using hp.2 k hk ℓ hℓ
      _ ≤ ((k : ℝ) ^ ((k : ℝ) / 2) * A ^ (k : ℝ)) * (p (k + ℓ)) ^ (k - ℓ) *
            ((p k) ^ ℓ * B ^ (k : ℝ)) := by rw [hcoeff_eq]; gcongr
      _ = (k : ℝ) ^ ((k : ℝ) / 2) * (A * B) ^ (k : ℝ) *
            (p (k + ℓ)) ^ (k - ℓ) * (p k) ^ ℓ := by
          rw [Real.mul_rpow hA_nonneg hB_nonneg]; ring
      _ ≤ (k : ℝ) ^ ((k : ℝ) / 2) * (Real.sqrt (11 / 4)) ^ (k : ℝ) *
            (p (k + ℓ)) ^ (k - ℓ) * (p k) ^ ℓ := by gcongr
      _ = ((11 : ℝ) / 4 * k) ^ ((k : ℝ) / 2) * (p (k + ℓ)) ^ (k - ℓ) * (p k) ^ ℓ := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num),
            Real.mul_rpow (by norm_num) hk_pos.le,
            show (1 : ℝ) / 2 * (k : ℝ) = (k : ℝ) / 2 by ring]; ring

/-- Taking logarithms maps every feasible point of the improved optimization problem to a feasible
point of the improved linear program. -/
theorem isImprovedLPFeasible_log_of_isImprovedOptFeasible {n : ℕ} {p : ℕ → ℝ}
    (hp : IsImprovedOptFeasible n p) : IsImprovedLPFeasible n (fun k ↦ Real.log (p k)) := by
  refine ⟨isWilkinsonLPFeasible_log_of_isWilkinsonOptFeasible hp.1, fun k hk ℓ hℓ ↦ ?_⟩
  have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1; have hkn : k ≤ n - 1 := (Finset.mem_Icc.mp hk).2
  have hℓn : ℓ ≤ n - k := le_trans (Finset.mem_Icc.mp hℓ).2 (min_le_right _ _)
  have hpk_pos : 0 < p k := hp.1.1 k (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hpkl_pos : 0 < p (k + ℓ) := hp.1.1 (k + ℓ) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hk_pos : (0 : ℝ) < k := by positivity
  have hle := Real.log_le_log
    (Finset.prod_pos fun i hi ↦ hp.1.1 i (Finset.Icc_subset_Icc_right (by omega) hi))
    (improvedOpt_relaxed_bound hp hk hℓ)
  rwa [Real.log_prod fun i hi ↦ (hp.1.1 i (Finset.Icc_subset_Icc_right (by omega) hi)).ne',
    Real.log_mul (mul_pos (Real.rpow_pos_of_pos (by positivity) _) (pow_pos hpkl_pos _)).ne'
      (pow_pos hpk_pos _).ne',
    Real.log_mul (Real.rpow_pos_of_pos (by positivity) _).ne' (pow_pos hpkl_pos _).ne',
    Real.log_rpow (by positivity), Real.log_pow, Real.log_pow] at hle

/-! ### Asymptotic Equivalence of the Improved Optimization Problem and LP -/

private lemma prod_Icc_one_natCast (k : ℕ) :
    ∏ i ∈ Finset.Icc 1 k, (i : ℝ) = (k.factorial : ℝ) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.prod_insert (by simp), ih, Nat.factorial_succ, Nat.cast_mul]

private lemma factorial_cube_mul_pow_le {k : ℕ} (hk : 2 ≤ k) :
    ((k.factorial : ℝ) ^ 3) * ((11 : ℝ) / 4) ^ k ≤ (k : ℝ) ^ (3 * k) := by
  induction k, hk using Nat.le_induction with
  | base => simp only [Nat.factorial_two, Nat.cast_ofNat]; norm_num
  | succ m hm ih =>
    have hm_pos : (0 : ℝ) < m := by positivity
    have hbern : 2 * (m : ℝ) ^ m ≤ ((m + 1 : ℕ) : ℝ) ^ m := by
      have h1 := one_add_mul_le_pow
        (by linarith [div_pos zero_lt_one hm_pos] : (-2 : ℝ) ≤ 1 / m) m
      have hmul := mul_le_mul_of_nonneg_right
        (by linarith [mul_one_div_cancel hm_pos.ne'] : (2 : ℝ) ≤ (1 + 1 / (m : ℝ)) ^ m)
        (pow_nonneg hm_pos.le m)
      rw [← mul_pow] at hmul
      rwa [show (1 + 1 / (m : ℝ)) * (m : ℝ) = ((m + 1 : ℕ) : ℝ) by
        push_cast; field_simp [hm_pos.ne']] at hmul
    have hcube : 8 * (m : ℝ) ^ (3 * m) ≤ ((m + 1 : ℕ) : ℝ) ^ (3 * m) := calc
      8 * (m : ℝ) ^ (3 * m) = (2 * (m : ℝ) ^ m) ^ 3 := by rw [mul_pow, ← pow_mul]; ring
      _ ≤ (((m + 1 : ℕ) : ℝ) ^ m) ^ 3 := pow_le_pow_left₀ (by positivity) hbern 3
      _ = ((m + 1 : ℕ) : ℝ) ^ (3 * m) := by rw [← pow_mul, mul_comm]
    rw [Nat.factorial_succ, Nat.cast_mul, mul_pow, pow_succ]
    calc ((m + 1 : ℕ) : ℝ) ^ 3 * (m.factorial : ℝ) ^ 3 * (((11 : ℝ) / 4) ^ m * (11 / 4))
        ≤ ((m + 1 : ℕ) : ℝ) ^ 3 * (11 / 4) * (m : ℝ) ^ (3 * m) := by
          nlinarith [show 0 ≤ ((m + 1 : ℕ) : ℝ) ^ 3 * (11 / 4) by positivity]
      _ ≤ ((m + 1 : ℕ) : ℝ) ^ 3 * ((m + 1 : ℕ) : ℝ) ^ (3 * m) := by
          nlinarith [show 0 ≤ ((m + 1 : ℕ) : ℝ) ^ 3 * (m : ℝ) ^ (3 * m) by positivity,
            show 0 ≤ ((m + 1 : ℕ) : ℝ) ^ 3 by positivity]
      _ = ((m + 1 : ℕ) : ℝ) ^ (3 * (m + 1)) := by rw [← pow_add]; congr 1; omega

/-- Lifting any feasible point `q` of the improved linear program by `p k = k ^ (3 / 2) * exp (q k)`
yields a feasible point of the improved optimization problem. -/
theorem isImprovedOptFeasible_pow_three_halves_mul_exp {n : ℕ} {q : ℕ → ℝ}
    (hq : IsImprovedLPFeasible n q) :
    IsImprovedOptFeasible n (fun k ↦ (k : ℝ) ^ ((3 : ℝ) / 2) * Real.exp (q k)) := by
  let p : ℕ → ℝ := fun k ↦ (k : ℝ) ^ ((3 : ℝ) / 2) * Real.exp (q k)
  have hprod_p : ∀ k, ∏ i ∈ Finset.Icc 1 k, p i =
      (k.factorial : ℝ) ^ ((3 : ℝ) / 2) * Real.exp (∑ i ∈ Finset.Icc 1 k, q i) := by
    intro k; dsimp only [p]; rw [Finset.prod_mul_distrib, Real.exp_sum,
      prod_rpow_eq_rpow_prod _ _ (fun i _ ↦ Nat.cast_nonneg i), prod_Icc_one_natCast]
  refine ⟨⟨fun k hk ↦ mul_pos (Real.rpow_pos_of_pos
    (by have := (Finset.mem_Icc.mp hk).1; positivity) _) (Real.exp_pos _),
    fun k hk ↦ ?_⟩, fun k hk ℓ hℓ ↦ ?_⟩
  · have hk_pos : (0 : ℝ) < k := by have := (Finset.mem_Icc.mp hk).1; positivity
    rw [hprod_p k]; have hlp := Real.exp_le_exp.mpr (hq.1 k hk)
    rw [Real.exp_add, show (k : ℝ) / 2 * Real.log k = Real.log k * ((k : ℝ) / 2) by ring,
      ← Real.rpow_def_of_pos hk_pos, Real.exp_nat_mul] at hlp
    have hfac : (k.factorial : ℝ) ^ ((3 : ℝ) / 2) ≤ ((k : ℝ) ^ ((3 : ℝ) / 2)) ^ k := by
      refine (Real.rpow_le_rpow (Nat.cast_nonneg _)
        (by exact_mod_cast Nat.factorial_le_pow k : (k.factorial : ℝ) ≤ (k : ℝ) ^ k)
        (by norm_num)).trans_eq ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le, ← Real.rpow_natCast,
        ← Real.rpow_mul hk_pos.le, mul_comm]
    calc (k.factorial : ℝ) ^ ((3 : ℝ) / 2) * Real.exp (∑ i ∈ Finset.Icc 1 k, q i)
        ≤ ((k : ℝ) ^ ((3 : ℝ) / 2)) ^ k *
            ((k : ℝ) ^ ((k : ℝ) / 2) * (Real.exp (q k)) ^ k) :=
          mul_le_mul hfac hlp (Real.exp_nonneg _) (by positivity)
      _ = (k : ℝ) ^ ((k : ℝ) / 2) * (p k) ^ k := by dsimp only [p]; rw [mul_pow]; ring
  · have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    have ⟨hℓ1, hℓm⟩ := Finset.mem_Icc.mp hℓ
    have hℓk : ℓ ≤ k - 1 := le_trans hℓm (min_le_left _ _)
    have hkl1 : 1 ≤ k - ℓ := by omega
    have hk_pos : (0 : ℝ) < k := by positivity
    rw [hprod_p k]; have hlp := Real.exp_le_exp.mpr (hq.2 k hk ℓ hℓ)
    rw [Real.exp_add, Real.exp_add, show (k : ℝ) / 2 * Real.log ((11 : ℝ) / 4 * k) =
        Real.log ((11 : ℝ) / 4 * k) * ((k : ℝ) / 2) by ring,
      ← Real.rpow_def_of_pos (by positivity), Real.exp_nat_mul, Real.exp_nat_mul,
      Real.mul_rpow (by norm_num) hk_pos.le] at hlp
    have hfac_bound : (k.factorial : ℝ) ^ ((3 : ℝ) / 2) * ((11 : ℝ) / 4) ^ ((k : ℝ) / 2) ≤
        ((k : ℝ) ^ ((3 : ℝ) / 2)) ^ k := by
      have hroot := Real.rpow_le_rpow (by positivity) (factorial_cube_mul_pow_le hk2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (k.factorial : ℝ),
        ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_natCast ((11 : ℝ) / 4),
        ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast (k : ℝ),
        ← Real.rpow_mul hk_pos.le, show ((3 : ℕ) : ℝ) * (1 / 2) = 3 / 2 by norm_num,
        show (k : ℝ) * (1 / 2) = (k : ℝ) / 2 by ring,
        show ((3 * k : ℕ) : ℝ) * (1 / 2) = (3 / 2) * (k : ℝ) by push_cast; ring] at hroot
      rwa [← Real.rpow_natCast ((k : ℝ) ^ ((3 : ℝ) / 2)), ← Real.rpow_mul hk_pos.le]
    have hpow_le : ((k : ℝ) ^ ((3 : ℝ) / 2)) ^ k ≤
        (((k + ℓ : ℕ) : ℝ) ^ ((3 : ℝ) / 2)) ^ (k - ℓ) *
          ((k : ℝ) ^ ((3 : ℝ) / 2)) ^ ℓ := by
      rw [show ((k : ℝ) ^ ((3 : ℝ) / 2)) ^ k = ((k : ℝ) ^ ((3 : ℝ) / 2)) ^ (k - ℓ) *
        ((k : ℝ) ^ ((3 : ℝ) / 2)) ^ ℓ by
          rw [← pow_add, Nat.sub_add_cancel (by omega : ℓ ≤ k)]]
      gcongr; exact_mod_cast Nat.le_add_right k ℓ
    have hstep1 :
        (k.factorial : ℝ) ^ ((3 : ℝ) / 2) * Real.exp (∑ i ∈ Finset.Icc 1 k, q i) ≤
          (k : ℝ) ^ ((k : ℝ) / 2) * (p (k + ℓ)) ^ (k - ℓ) * (p k) ^ ℓ := calc
      (k.factorial : ℝ) ^ ((3 : ℝ) / 2) * Real.exp (∑ i ∈ Finset.Icc 1 k, q i)
          ≤ ((k.factorial : ℝ) ^ ((3 : ℝ) / 2) * ((11 : ℝ) / 4) ^ ((k : ℝ) / 2)) *
              ((k : ℝ) ^ ((k : ℝ) / 2) * (Real.exp (q (k + ℓ))) ^ (k - ℓ) *
                (Real.exp (q k)) ^ ℓ) := by
            linarith [mul_le_mul_of_nonneg_left hlp
              (by positivity : 0 ≤ (k.factorial : ℝ) ^ ((3 : ℝ) / 2))]
      _ ≤ ((((k + ℓ : ℕ) : ℝ) ^ ((3 : ℝ) / 2)) ^ (k - ℓ) *
            ((k : ℝ) ^ ((3 : ℝ) / 2)) ^ ℓ) * ((k : ℝ) ^ ((k : ℝ) / 2) *
              (Real.exp (q (k + ℓ))) ^ (k - ℓ) * (Real.exp (q k)) ^ ℓ) :=
          mul_le_mul_of_nonneg_right (hfac_bound.trans hpow_le) (by positivity)
      _ = (k : ℝ) ^ ((k : ℝ) / 2) * (p (k + ℓ)) ^ (k - ℓ) * (p k) ^ ℓ := by
          dsimp only [p]; rw [mul_pow, mul_pow]; ring
    let d : ℝ :=
      ((k - ℓ : ℕ) : ℝ) ^ (((k - ℓ : ℕ) : ℝ) / 2) * (ℓ : ℝ) ^ ((ℓ : ℝ) / 2)
    have hden_pos : 0 < d := by positivity
    have hpk_le : (p k) ^ ℓ ≤ (p k + p (k + ℓ)) ^ ℓ :=
      pow_le_pow_left₀ (by positivity) (by linarith [show 0 ≤ p (k + ℓ) by positivity]) ℓ
    refine hstep1.trans ?_; rw [le_div_iff₀ hden_pos]
    calc (k : ℝ) ^ ((k : ℝ) / 2) * (p (k + ℓ)) ^ (k - ℓ) * (p k) ^ ℓ * d
        ≤ (k : ℝ) ^ ((k : ℝ) / 2) * (p (k + ℓ)) ^ (k - ℓ) * (p k + p (k + ℓ)) ^ ℓ *
            (k : ℝ) ^ ((k : ℝ) / 2) :=
          mul_le_mul (by gcongr) (denom_le_rpow_half hℓ1 hℓk) hden_pos.le (by positivity)
      _ = (k : ℝ) ^ k * (p (k + ℓ)) ^ (k - ℓ) * (p k + p (k + ℓ)) ^ ℓ := by
          rw [show (k : ℝ) ^ k = (k : ℝ) ^ ((k : ℝ) / 2) * (k : ℝ) ^ ((k : ℝ) / 2) by
            rw [← Real.rpow_add hk_pos, add_halves, Real.rpow_natCast]]; ring

/-- Objective values `q 1 - q n` of the improved LP are bounded above for `n ≥ 1`. -/
theorem bddAbove_improvedLP_objectives {n : ℕ} (hn : 1 ≤ n) :
    BddAbove {r : ℝ | ∃ q, IsImprovedLPFeasible n q ∧ r = q 1 - q n} :=
  ⟨wilkinsonLPBound n, by rintro r ⟨q, hq, rfl⟩; exact wilkinson_lp_le hn hq.1⟩

/-- Objective values `p 1 / p n` of the improved optimization problem are bounded above for
`n ≥ 1`. -/
theorem bddAbove_improvedOpt_objectives {n : ℕ} (hn : 1 ≤ n) :
    BddAbove {r : ℝ | ∃ p, IsImprovedOptFeasible n p ∧ r = p 1 / p n} := by
  refine ⟨Real.exp (wilkinsonLPBound n), ?_⟩; rintro r ⟨p, hp, rfl⟩
  rw [← Real.exp_log (hp.1.1 1 (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩)),
    ← Real.exp_log (hp.1.1 n (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩)), ← Real.exp_sub]
  exact Real.exp_le_exp.mpr
    (wilkinson_lp_le hn (isImprovedLPFeasible_log_of_isImprovedOptFeasible hp).1)

/-- The optimal value of the improved optimization problem on `n ≥ 1` steps lies in
`[n ^ (-3 / 2) * exp (improvedLPVal n), exp (improvedLPVal n)]`. -/
theorem improvedOptVal_mem_Icc {n : ℕ} (hn : 1 ≤ n) :
    improvedOptVal n ∈ Set.Icc ((n : ℝ) ^ (-(3 : ℝ) / 2) * Real.exp (improvedLPVal n))
      (Real.exp (improvedLPVal n)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hbdd_lp := bddAbove_improvedLP_objectives hn
  have hbdd_opt := bddAbove_improvedOpt_objectives hn
  have hopt_pos : 0 < improvedOptVal n := lt_of_lt_of_le zero_lt_one (by
    rw [improvedOptVal_def]
    exact le_csSup hbdd_opt ⟨fun _ ↦ 1, isImprovedOptFeasible_one n, by norm_num⟩)
  constructor
  · have hlp_le :
        improvedLPVal n ≤ Real.log ((n : ℝ) ^ ((3 : ℝ) / 2) * improvedOptVal n) := by
      rw [improvedLPVal_def]
      refine csSup_le ⟨0, fun _ ↦ 0, isImprovedLPFeasible_zero n, by ring⟩ ?_
      rintro r ⟨q, hq, rfl⟩
      have hmem : ((1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) * Real.exp (q 1) /
          ((n : ℝ) ^ ((3 : ℝ) / 2) * Real.exp (q n)) ≤ improvedOptVal n := by
        rw [improvedOptVal_def]
        exact le_csSup hbdd_opt ⟨_, isImprovedOptFeasible_pow_three_halves_mul_exp hq, rfl⟩
      simp only [Nat.cast_one, Real.one_rpow, one_mul] at hmem
      have hexp : Real.exp (q 1 - q n) ≤ (n : ℝ) ^ ((3 : ℝ) / 2) * improvedOptVal n := by
        rw [Real.exp_sub]
        have hdiv : Real.exp (q 1) / Real.exp (q n) / (n : ℝ) ^ ((3 : ℝ) / 2) ≤
            improvedOptVal n := by simpa [div_div, mul_comm] using hmem
        rwa [div_le_iff₀ (Real.rpow_pos_of_pos hn_pos _), mul_comm] at hdiv
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hexp
    have hexp_le := Real.exp_le_exp.mpr hlp_le
    rw [Real.exp_log (mul_pos (Real.rpow_pos_of_pos hn_pos _) hopt_pos)] at hexp_le
    calc (n : ℝ) ^ (-(3 : ℝ) / 2) * Real.exp (improvedLPVal n)
        ≤ (n : ℝ) ^ (-(3 : ℝ) / 2) * ((n : ℝ) ^ ((3 : ℝ) / 2) * improvedOptVal n) :=
          mul_le_mul_of_nonneg_left hexp_le (Real.rpow_nonneg hn_pos.le _)
      _ = improvedOptVal n := by rw [← mul_assoc, ← Real.rpow_add hn_pos]; norm_num
  · rw [improvedOptVal_def]
    refine csSup_le ⟨1, fun _ ↦ 1, isImprovedOptFeasible_one n, by norm_num⟩ ?_
    rintro r ⟨p, hp, rfl⟩
    rw [← Real.exp_log (hp.1.1 1 (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩)),
      ← Real.exp_log (hp.1.1 n (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩)), ← Real.exp_sub]
    exact Real.exp_le_exp.mpr (by
      rw [improvedLPVal_def]
      exact le_csSup hbdd_lp ⟨_, isImprovedLPFeasible_log_of_isImprovedOptFeasible hp, rfl⟩)

/-! ### Section 4.1 Optimality Constant Identity -/

/-- Evaluation of the continuous asymptotic exponent denominator at `t = √2 - 1`. -/
theorem asymptotic_const_at_sqrt_two_sub_one :
    1 / (4 * (1 + (1 - (Real.sqrt 2 - 1)) * Real.log (1 + (Real.sqrt 2 - 1)))) =
      1 / (2 * (2 + (2 - Real.sqrt 2) * Real.log 2)) := by
  rw [show 1 + (Real.sqrt 2 - 1) = Real.sqrt 2 by ring, Real.log_sqrt (by norm_num)]; ring

end Papers.arxiv_2312_00994

end
