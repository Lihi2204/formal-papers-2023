module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Braverman and Han L. Gan,
   "Steady-state Dirichlet approximation of the Wright-Fisher model using the prelimit generator
   comparison approach of Stein's method", arXiv:2312.10831 (v1), https://arxiv.org/abs/2312.10831.
   Original paper copyright (c) 2023 Anton Braverman and Han L. Gan, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2312_10831.Interpolator

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.ComputeDegree

/-!
# Partial Derivatives and Derivative-Difference Bounds for the Hermite Spline Interpolator

Exact partial-derivative formulas up to order $3$, single-coordinate slice representations, and
uniform fourth-order derivative-difference bounds for the one-dimensional and multivariate
degree-7 Hermite spline interpolation operators (`arXiv:2312.10831v1`,
`Prelimit_WF.tex`), proved entirely under standard Lean axioms.

## Main declarations

- **Forward-difference polynomial basis** (`\label{eq:pplus}`): `diffBasisPoly`,
  `eval_deriv_diffBasisPoly_zero`, `foldl_cons_comm`, `iterate_stepFwdDiff_cons`,
  `multiFwdDiff_cons`, `tensorPolyDeriv_eq_sum_multiFwdDiff`.
- **1D and multivariate partial derivative formulas** (`\label{thm:interpolant_def}`):
  `iteratedDeriv_interp1D_eq_sum`, `abs_deriv_four_interp1D_le`,
  `multiPartDeriv_interpOp_eq_sum_of_le_three`, `multiPartDeriv_interpOp_eq_sum`,
  `multiPartDeriv_interpOp_update_eq_deriv_interp1D`,
  `partDeriv_multiPartDeriv_interpOp_of_le_two`, `partDeriv_multiPartDeriv_interpOp_of_eq_three`.
- **Derivative-difference bounds** (`\label{eq:multibound2}`):
  `exists_bound_multiPartDeriv_interpOp`, `exists_bound_multiPartDeriv_interpOp_sSup`,
  `exists_bound_multiPartDeriv_interpOp_exists`, `exists_bound_deriv_interp1D`.

## Source correspondence

- `Prelimit_WF.tex` (`arXiv:2312.10831v1`): Appendix A
  (`\label{thm:interpolant_def}`, `\label{eq:multibound2}`, `\label{eq:pplus}`).
-/

public section

noncomputable section

open Set

namespace Papers.arxiv_2312_10831

/-! ### Forward-difference polynomial basis -/

/-- Forward-difference basis polynomials $q_r(t)$ ($r \in \{0,1,2,3,4\}$) satisfying
$\sum_{i=0}^4 \alpha_i(t) v_i = \sum_{r=0}^4 q_r(t) \Delta^r v_0$. -/
def diffBasisPoly : Fin 5 → Polynomial ℝ
  | ⟨0, _⟩ => Polynomial.C 1
  | ⟨1, _⟩ => Polynomial.X
  | ⟨2, _⟩ => Polynomial.C (-1 / 2) * Polynomial.X + Polynomial.C (1 / 2) * Polynomial.X ^ 2
  | ⟨3, _⟩ => Polynomial.C (1 / 3) * Polynomial.X + Polynomial.C (-1 / 2) * Polynomial.X ^ 2 +
      Polynomial.C (1 / 6) * Polynomial.X ^ 3
  | ⟨4, _⟩ => Polynomial.C (-23 / 3) * Polynomial.X ^ 4 + Polynomial.C (41 / 2) * Polynomial.X ^ 5 +
      Polynomial.C (-55 / 3) * Polynomial.X ^ 6 + Polynomial.C (11 / 2) * Polynomial.X ^ 7

private def fin5Diff (v : Fin 5 → ℝ) : Fin 5 → ℝ
  | ⟨0, _⟩ => v 0
  | ⟨1, _⟩ => v 1 - v 0
  | ⟨2, _⟩ => v 2 - 2 * v 1 + v 0
  | ⟨3, _⟩ => v 3 - 3 * v 2 + 3 * v 1 - v 0
  | ⟨4, _⟩ => v 4 - 4 * v 3 + 6 * v 2 - 4 * v 1 + v 0

private lemma natDegree_diffBasisPoly_le (r : Fin 5) (hr : r.1 ≤ 3) :
    (diffBasisPoly r).natDegree ≤ r.1 := by
  fin_cases r
  · dsimp [diffBasisPoly]; compute_degree!
  · dsimp [diffBasisPoly]; compute_degree!
  · dsimp [diffBasisPoly]; compute_degree!
  · dsimp [diffBasisPoly]; compute_degree!
  · exact absurd hr (by decide)

private lemma sum_deriv_interpBasisPoly_eq_diff (v : Fin 5 → ℝ) (m : ℕ) (t : ℝ) :
    ∑ i : Fin 5, (Polynomial.derivative^[m] (interpBasisPoly i)).eval t * v i =
      ∑ r : Fin 5, (Polynomial.derivative^[m] (diffBasisPoly r)).eval t * fin5Diff v r := by
  have heval_sum : ∀ (S : Finset (Fin 5)) (Q : Fin 5 → Polynomial ℝ) (x : ℝ),
      (∑ i ∈ S, Q i).eval x = ∑ i ∈ S, (Q i).eval x := fun S Q x ↦
    map_sum (Polynomial.evalRingHom x) Q S
  have hpoly : ∑ i : Fin 5, Polynomial.C (v i) * interpBasisPoly i =
      ∑ r : Fin 5, Polynomial.C (fin5Diff v r) * diffBasisPoly r := by
    apply Polynomial.funext; intro s
    simp only [heval_sum, Polynomial.eval_mul, Polynomial.eval_C]
    rw [show (∑ i : Fin 5, v i * (interpBasisPoly i).eval s) =
        ∑ i : Fin 5, (interpBasisPoly i).eval s * v i from
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _, sum_interpBasisPoly_mul_eq, Fin.sum_univ_five]
    simp only [fin5Diff, diffBasisPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow]; ring
  have hiter : ∀ (s : Finset (Fin 5)) (c : Fin 5 → ℝ) (P : Fin 5 → Polynomial ℝ) (k : ℕ),
      Polynomial.derivative^[k] (∑ i ∈ s, Polynomial.C (c i) * P i) =
        ∑ i ∈ s, Polynomial.C (c i) * Polynomial.derivative^[k] (P i) := fun s c P k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Polynomial.derivative_C_mul, Function.iterate_succ_apply']
  have h := congrArg (fun p : Polynomial ℝ ↦ (Polynomial.derivative^[m] p).eval t) hpoly
  rw [hiter, hiter] at h
  simp only [heval_sum, Polynomial.eval_mul, Polynomial.eval_C] at h
  simpa [mul_comm] using h

/-- Values of the derivatives of order $m \le 3$ of the forward-difference basis polynomials
$q_r(t)$ at $t = 0$. -/
theorem eval_deriv_diffBasisPoly_zero (m : ℕ) (hm : m ≤ 3) (r : Fin 5) :
    (Polynomial.derivative^[m] (diffBasisPoly r)).eval 0 = match m, r.1 with
      | 0, 0 => 1 | 1, 1 => 1 | 1, 2 => -1 / 2 | 1, 3 => 1 / 3
      | 2, 2 => 1 | 2, 3 => -1 | 3, 3 => 1 | _, _ => 0 := by
  interval_cases m <;> fin_cases r <;>
    simp [diffBasisPoly, Function.iterate_succ_apply', Polynomial.derivative_add,
      Polynomial.derivative_pow]
  norm_num

/-! ### Partial derivatives of `interp1D` and `interpOp` -/

private lemma floor_div_eq_of_mem_Ico {δ : ℝ} (hδ : 0 < δ) {k : ℤ} {x : ℝ}
    (hx1 : δ * (k : ℝ) ≤ x) (hx2 : x < δ * ((k : ℝ) + 1)) : ⌊x / δ⌋ = k :=
  Int.floor_eq_iff.mpr ⟨(le_div_iff₀ hδ).mpr (by linarith), (div_lt_iff₀ hδ).mpr (by linarith)⟩

private lemma iteratedDeriv_cellPoly1D (δ : ℝ) (g : ℝ → ℝ) (k : ℤ) (m : ℕ) (x : ℝ) :
    (deriv^[m] (cellPoly1D δ g k)) x =
      ∑ i : Fin 5, (deriv^[m] (interpWeight δ k i)) x * g (δ * ((k + (i : ℤ)) : ℝ)) := by
  induction m generalizing x with
  | zero => simp [cellPoly1D_def]
  | succ m ih =>
    have hd : ∀ i : Fin 5, DifferentiableAt ℝ (deriv^[m] (interpWeight δ k i)) x := fun i ↦ by
      have hcd := contDiff_interpWeight δ k i (m + 1 : ℕ)
      rw [← iteratedDeriv_eq_iterate]
      exact (hcd.differentiable_iteratedDeriv m (by exact_mod_cast Nat.lt_succ_self m)) x
    rw [Function.iterate_succ_apply', show deriv^[m] (cellPoly1D δ g k) = _ from funext ih,
      deriv_fun_sum fun i _ ↦ (hd i).mul_const _]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [deriv_mul_const (hd i), Function.iterate_succ_apply']

/-- Exact derivative formula for the one-dimensional spline up to order $3$ at every point
$x \in \mathbb{R}$. -/
theorem iteratedDeriv_interp1D_eq_sum {δ : ℝ} (hδ : 0 < δ) (g : ℝ → ℝ) {m : ℕ} (hm : m ≤ 3)
    (x : ℝ) :
    (deriv^[m] (interp1D δ g)) x =
      ∑ i : Fin 5, (deriv^[m] (interpWeight δ ⌊x / δ⌋ i)) x *
        g (δ * ((⌊x / δ⌋ + (i : ℤ)) : ℝ)) := by
  let k : ℤ := ⌊x / δ⌋
  rw [← iteratedDeriv_cellPoly1D δ g k m x]
  have hEqOn : Set.EqOn (deriv^[m] (interp1D δ g)) (deriv^[m] (cellPoly1D δ g k))
      (Set.Ioo (δ * (k : ℝ)) (δ * ((k : ℝ) + 1))) := fun y hy ↦ by
    have hEv : interp1D δ g =ᶠ[nhds y] cellPoly1D δ g k :=
      Filter.eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) fun z hz ↦ by
        rw [interp1D_def, floor_div_eq_of_mem_Ico hδ hz.1.le hz.2, cellPoly1D_def]
    rw [← iteratedDeriv_eq_iterate, ← iteratedDeriv_eq_iterate]
    exact Filter.EventuallyEq.iteratedDeriv_eq m hEv
  have hcd2 : ContDiff ℝ 3 (cellPoly1D δ g k) := contDiff_cellPoly1D δ g k 3
  have hc1 : Continuous (deriv^[m] (interp1D δ g)) := by
    rw [← iteratedDeriv_eq_iterate]
    exact (contDiff_three_interp1D hδ g).continuous_iteratedDeriv m (by exact_mod_cast hm)
  have hc2 : Continuous (deriv^[m] (cellPoly1D δ g k)) := by
    rw [← iteratedDeriv_eq_iterate]; exact hcd2.continuous_iteratedDeriv m (by exact_mod_cast hm)
  have hx_mem : x ∈ closure (Set.Ioo (δ * (k : ℝ)) (δ * ((k : ℝ) + 1))) := by
    rw [closure_Ioo (by linarith : δ * (k : ℝ) ≠ δ * ((k : ℝ) + 1))]
    exact ⟨by rw [mul_comm, ← le_div_iff₀ hδ]; exact Int.floor_le _,
      (by rw [mul_comm, ← div_lt_iff₀ hδ]; exact Int.lt_floor_add_one _ : x < _).le⟩
  exact hEqOn.closure hc1 hc2 hx_mem

/-- Pointwise fourth-derivative bound for the one-dimensional spline in terms of the local
cell polynomial fourth derivative. -/
theorem abs_deriv_four_interp1D_le {δ : ℝ} (hδ : 0 < δ) (g : ℝ → ℝ) (x : ℝ) :
    |(deriv^[4] (interp1D δ g)) x| ≤
      |∑ i : Fin 5, (deriv^[4] (interpWeight δ ⌊x / δ⌋ i)) x *
        g (δ * ((⌊x / δ⌋ + (i : ℤ)) : ℝ))| := by
  let k : ℤ := ⌊x / δ⌋
  rw [← iteratedDeriv_cellPoly1D δ g k 4 x]
  by_cases hdiff : DifferentiableAt ℝ (deriv^[3] (interp1D δ g)) x
  · have hEqOn : Set.EqOn (deriv^[3] (interp1D δ g)) (deriv^[3] (cellPoly1D δ g k))
        (Set.Ico (δ * (k : ℝ)) (δ * ((k : ℝ) + 1))) := fun y hy ↦ by
      rw [iteratedDeriv_interp1D_eq_sum hδ g le_rfl y, floor_div_eq_of_mem_Ico hδ hy.1 hy.2,
        iteratedDeriv_cellPoly1D]
    have hx_mem : x ∈ Set.Ico (δ * (k : ℝ)) (δ * ((k : ℝ) + 1)) :=
      ⟨by rw [mul_comm, ← le_div_iff₀ hδ]; exact Int.floor_le _,
       by rw [mul_comm, ← div_lt_iff₀ hδ]; exact Int.lt_floor_add_one _⟩
    have hd1 : HasDerivWithinAt (deriv^[3] (interp1D δ g)) ((deriv^[4] (interp1D δ g)) x)
        (Set.Ico (δ * (k : ℝ)) (δ * ((k : ℝ) + 1))) x := by
      rw [Function.iterate_succ_apply']; exact hdiff.hasDerivAt.hasDerivWithinAt
    have hd2 : HasDerivWithinAt (deriv^[3] (cellPoly1D δ g k)) ((deriv^[4] (cellPoly1D δ g k)) x)
        (Set.Ico (δ * (k : ℝ)) (δ * ((k : ℝ) + 1))) x := by
      have hcd : ContDiff ℝ 4 (cellPoly1D δ g k) := contDiff_cellPoly1D δ g k 4
      have hd3 : Differentiable ℝ (deriv^[3] (cellPoly1D δ g k)) := by
        rw [← iteratedDeriv_eq_iterate]
        exact hcd.differentiable_iteratedDeriv 3 (by norm_num)
      rw [Function.iterate_succ_apply']; exact (hd3 x).hasDerivAt.hasDerivWithinAt
    rw [UniqueDiffWithinAt.eq_deriv _
      (uniqueDiffOn_Ico (δ * (k : ℝ)) (δ * ((k : ℝ) + 1)) x hx_mem)
      (hd1.congr hEqOn.symm (hEqOn hx_mem).symm) hd2]
  · rw [Function.iterate_succ_apply', deriv_zero_of_not_differentiableAt hdiff, abs_zero]
    exact abs_nonneg _

private def cellDerivSum {d : ℕ} (δ : ℝ) (a : Fin d → ℕ) (f : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) : ℝ :=
  ∑ idx : Fin d → Fin 5,
    (∏ j : Fin d, (deriv^[a j] (interpWeight δ (gridFloor δ x j) (idx j))) (x j)) *
      f (gridPoint δ (gridFloor δ x + fun j ↦ (idx j : ℤ)))

private lemma cellSum_piSplitAt {d : ℕ} (δ : ℝ) (W : Fin d → Fin 5 → ℝ)
    (f : (Fin d → ℝ) → ℝ) (k : Fin d → ℤ) (j : Fin d) :
    ∑ idx : Fin d → Fin 5, (∏ l : Fin d, W l (idx l)) * f (gridPoint δ (k + fun l ↦ (idx l : ℤ))) =
      ∑ i₀ : Fin 5, W j i₀ *
        ∑ idx' : {l : Fin d // l ≠ j} → Fin 5,
          (∏ l : {l : Fin d // l ≠ j}, W l.1 (idx' l)) *
          f (Function.update
              (gridPoint δ fun l ↦ k l + if h : l = j then 0 else (idx' ⟨l, h⟩ : ℤ))
              j (δ * ((k j + (i₀ : ℤ)) : ℝ))) := by
  classical
  symm
  let e := (Equiv.piSplitAt j fun _ : Fin d ↦ Fin 5).symm
  simp_rw [Finset.mul_sum]; rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv e _ _ fun p ↦ ?_
  rw [← mul_assoc]; congr 1
  · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    have hhead : W j (e p j) = W j p.1 := by simp [e, Equiv.piSplitAt]
    rw [hhead]; congr 1
    rw [Finset.prod_subtype (Finset.univ.erase j) (p := fun l ↦ l ≠ j) (fun l ↦ by simp)]
    exact Finset.prod_congr rfl fun l _ ↦ by simp [e, Equiv.piSplitAt, l.2]
  · congr 1; ext l; by_cases hlj : l = j
    · subst hlj; simp [e, Equiv.piSplitAt, gridPoint_apply]
    · simp [e, Equiv.piSplitAt, hlj, gridPoint_apply]

private lemma cellDerivSum_update_eq_interp1D {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (a : Fin d → ℕ) (f : (Fin d → ℝ) → ℝ) (j : Fin d) (ha : a j ≤ 3) (x : Fin d → ℝ) (t : ℝ) :
    cellDerivSum δ a f (Function.update x j t) =
      (deriv^[a j] (interp1D δ fun u ↦
        ∑ idx' : {l : Fin d // l ≠ j} → Fin 5,
          (∏ l : {l : Fin d // l ≠ j},
            (deriv^[a l.1] (interpWeight δ (gridFloor δ x l.1) (idx' l))) (x l.1)) *
          f (Function.update
              (gridPoint δ fun l ↦ gridFloor δ x l +
                if h : l = j then 0 else (idx' ⟨l, h⟩ : ℤ)) j u))) t := by
  classical
  rw [iteratedDeriv_interp1D_eq_sum hδ _ ha t, cellDerivSum,
    cellSum_piSplitAt δ
      (fun l i ↦ (deriv^[a l] (interpWeight δ (gridFloor δ (Function.update x j t) l) i))
        (Function.update x j t l)) f (gridFloor δ (Function.update x j t)) j]
  refine Finset.sum_congr rfl fun i₀ _ ↦ ?_
  have hjfl : gridFloor δ (Function.update x j t) j = ⌊t / δ⌋ := by simp [gridFloor_apply]
  rw [hjfl, Function.update_self]; congr 1
  refine Finset.sum_congr rfl fun idx' _ ↦ ?_
  have hprod : ∏ l : {l : Fin d // l ≠ j},
      (deriv^[a l.1] (interpWeight δ (gridFloor δ (Function.update x j t) l.1) (idx' l)))
        (Function.update x j t l.1) =
      ∏ l : {l : Fin d // l ≠ j},
        (deriv^[a l.1] (interpWeight δ (gridFloor δ x l.1) (idx' l))) (x l.1) :=
    Finset.prod_congr rfl fun l _ ↦ by simp [gridFloor_apply, l.2]
  rw [hprod]; congr 2; ext l; by_cases hlj : l = j
  · subst hlj; simp
  · simp [hlj, gridFloor_apply, gridPoint_apply]

private lemma fin_foldl_eq_of_step {α : Type*} {d : ℕ} (F : α → Fin d → α) (S : ℕ → α)
    (hstep : ∀ (m : ℕ) (hm : m < d), F (S m) ⟨m, hm⟩ = S (m + 1)) :
    Fin.foldl d F (S 0) = S d := by
  induction d generalizing S with
  | zero => rfl
  | succ d ih =>
    rw [Fin.foldl_succ, show F (S 0) 0 = S 1 from hstep 0 (Nat.succ_pos d)]
    exact ih (fun acc j ↦ F acc j.succ) (fun m ↦ S (m + 1))
      fun m hm ↦ hstep (m + 1) (Nat.succ_lt_succ hm)

/-- Exact term-by-term partial derivative formula for `interpOp` whenever every coordinate
differentiation order satisfies $a_j \le 3$. -/
theorem multiPartDeriv_interpOp_eq_sum_of_le_three {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (f : (Fin d → ℝ) → ℝ) {a : Fin d → ℕ} (ha : ∀ j, a j ≤ 3) (x : Fin d → ℝ) :
    multiPartDeriv a (interpOp δ f) x =
      ∑ idx : Fin d → Fin 5,
        (∏ j : Fin d, (deriv^[a j] (interpWeight δ (gridFloor δ x j) (idx j))) (x j)) *
          f (gridPoint δ (gridFloor δ x + fun j ↦ (idx j : ℤ))) := by
  let S : ℕ → (Fin d → ℝ) → ℝ := fun m ↦ cellDerivSum δ (fun l ↦ if l.1 < m then a l else 0) f
  have hS0 : S 0 = interpOp δ f := by ext y; simp [S, cellDerivSum, interpOp_def]
  have hSd : S d = cellDerivSum δ a f := by ext y; simp [S, cellDerivSum, Fin.is_lt]
  have hfold := fin_foldl_eq_of_step (fun g (i : Fin d) ↦ (partDeriv i)^[a i] g) S fun m hm ↦ by
    ext y; let i : Fin d := ⟨m, hm⟩; let a_m : Fin d → ℕ := fun l ↦ if l.1 < m then a l else 0
    have ha_succ : (fun l : Fin d ↦ if l.1 < m + 1 then a l else 0) =
        Function.update a_m i (a i) := by
      ext l; by_cases hli : l = i
      · subst hli; simp [i]
      · have hne : l.1 ≠ m := fun h ↦ hli (Fin.ext h)
        have hiff : (l.1 < m + 1) ↔ (l.1 < m) :=
          ⟨fun h ↦ lt_of_le_of_ne (Nat.lt_succ_iff.mp h) hne, Nat.lt_succ_of_lt⟩
        simp [a_m, hli, hiff]
    rw [iterate_partDeriv_eq_iteratedDeriv, iteratedDeriv_eq_iterate,
      show (fun t ↦ S m (Function.update y i t)) = _ from funext fun t ↦ by
        simpa [S, a_m, i] using cellDerivSum_update_eq_interp1D hδ a_m f i (by simp [a_m, i]) y t]
    have hrhs := cellDerivSum_update_eq_interp1D hδ (Function.update a_m i (a i)) f i
      (by simpa using ha i) y (y i)
    rw [Function.update_eq_self, Function.update_self] at hrhs
    simp only [S, ha_succ]; rw [hrhs]
    refine congrArg (fun g ↦ (deriv^[a i] (interp1D δ g)) (y i)) (funext fun u ↦ ?_)
    refine Finset.sum_congr rfl fun idx' _ ↦ ?_; congr 1
    · exact Finset.prod_congr rfl fun l _ ↦ by
        rw [Function.update_of_ne (show l.1 ≠ i from l.2)]; simp [a_m, gridFloor_apply]
    · simp only [gridFloor_apply]; rfl
  rw [multiPartDeriv_def, ← hS0]; exact congrFun (hfold.trans hSd) x

/-- Exact term-by-term partial derivative formula for `interpOp` for every multi-index of order
$|\bm{a}|_1 \le 3$. -/
theorem multiPartDeriv_interpOp_eq_sum {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (f : (Fin d → ℝ) → ℝ) {a : Fin d → ℕ} (ha : multiIdxOrder a ≤ 3) (x : Fin d → ℝ) :
    multiPartDeriv a (interpOp δ f) x =
      ∑ idx : Fin d → Fin 5,
        (∏ j : Fin d, (deriv^[a j] (interpWeight δ (gridFloor δ x j) (idx j))) (x j)) *
          f (gridPoint δ (gridFloor δ x + fun j ↦ (idx j : ℤ))) :=
  multiPartDeriv_interpOp_eq_sum_of_le_three hδ f
    (fun j ↦ (apply_le_multiIdxOrder a j).trans ha) x

/-- Single-coordinate slice representation of $D^{\bm{a}} Af$ as the $a_j$-th derivative of a
one-dimensional spline whenever all $a_l \le 3$. -/
theorem multiPartDeriv_interpOp_update_eq_deriv_interp1D {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (f : (Fin d → ℝ) → ℝ) {a : Fin d → ℕ} (ha : ∀ l, a l ≤ 3) (j : Fin d) (x : Fin d → ℝ)
    (t : ℝ) :
    multiPartDeriv a (interpOp δ f) (Function.update x j t) =
      (deriv^[a j] (interp1D δ fun u ↦
        ∑ idx' : {l : Fin d // l ≠ j} → Fin 5,
          (∏ l : {l : Fin d // l ≠ j},
            (deriv^[a l.1] (interpWeight δ (gridFloor δ x l.1) (idx' l))) (x l.1)) *
          f (Function.update
              (gridPoint δ fun l ↦ gridFloor δ x l +
                if h : l = j then 0 else (idx' ⟨l, h⟩ : ℤ)) j u))) t := by
  rw [multiPartDeriv_interpOp_eq_sum_of_le_three hδ f ha]
  exact cellDerivSum_update_eq_interp1D hδ a f j (ha j) x t

/-- Taking one extra partial derivative $\partial_j$ of $D^{\bm{a}} Af$ when $a_j \le 2$
differentiates the $j$-th weight factor in the sum representation. -/
theorem partDeriv_multiPartDeriv_interpOp_of_le_two {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (f : (Fin d → ℝ) → ℝ) {a : Fin d → ℕ} (ha : ∀ l, a l ≤ 3) {j : Fin d} (haj : a j ≤ 2)
    (x : Fin d → ℝ) :
    partDeriv j (multiPartDeriv a (interpOp δ f)) x =
      ∑ idx : Fin d → Fin 5,
        (∏ l : Fin d,
          (deriv^[(a + Pi.single (M := fun _ ↦ ℕ) j 1) l]
            (interpWeight δ (gridFloor δ x l) (idx l))) (x l)) *
          f (gridPoint δ (gridFloor δ x + fun l ↦ (idx l : ℤ))) := by
  classical
  let a' : Fin d → ℕ := a + Pi.single j 1
  have ha' : ∀ l, a' l ≤ 3 := fun l ↦ by
    by_cases hlj : l = j
    · subst hlj; simp only [a', Pi.add_apply, Pi.single_eq_same]; omega
    · simp only [a', Pi.add_apply, Pi.single_eq_of_ne hlj, add_zero]; exact ha l
  have ha'j : a' j = a j + 1 := by simp [a']
  rw [partDeriv_def, show (fun t ↦ multiPartDeriv a (interpOp δ f) (Function.update x j t)) = _
    from funext (multiPartDeriv_interpOp_update_eq_deriv_interp1D hδ f ha j x),
    ← Function.iterate_succ_apply' deriv (a j)]
  have hrhs := multiPartDeriv_interpOp_update_eq_deriv_interp1D hδ f ha' j x (x j)
  rw [Function.update_eq_self, multiPartDeriv_interpOp_eq_sum_of_le_three hδ f ha'] at hrhs
  rw [hrhs, ha'j]
  refine congrArg (fun g ↦ (deriv^[a j + 1] (interp1D δ g)) (x j)) (funext fun u ↦ ?_)
  refine Finset.sum_congr rfl fun idx' _ ↦ ?_; congr 1
  exact Finset.prod_congr rfl fun l _ ↦ by simp [a', l.2]

/-- Taking $\partial_j$ of $D^{3\bm{e}_j} Af$ applies `deriv` to the third derivative of the
one-dimensional spline along coordinate $j$. -/
theorem partDeriv_multiPartDeriv_interpOp_of_eq_three {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (f : (Fin d → ℝ) → ℝ) {a : Fin d → ℕ} (ha : multiIdxOrder a = 3) {j : Fin d}
    (haj : a j = 3) (x : Fin d → ℝ) :
    partDeriv j (multiPartDeriv a (interpOp δ f)) x =
      (deriv^[4] (interp1D δ fun u ↦
        ∑ idx' : {l : Fin d // l ≠ j} → Fin 5,
          (∏ l : {l : Fin d // l ≠ j},
            interpWeight δ (gridFloor δ x l.1) (idx' l) (x l.1)) *
          f (Function.update
              (gridPoint δ fun l ↦ gridFloor δ x l +
                if h : l = j then 0 else (idx' ⟨l, h⟩ : ℤ)) j u))) (x j) := by
  have ha_le : ∀ l, a l ≤ 3 := fun l ↦ (apply_le_multiIdxOrder a l).trans_eq ha
  have ha_zero : ∀ l : {l : Fin d // l ≠ j}, a l.1 = 0 := fun l ↦ by
    have hsum : a j + a l.1 ≤ multiIdxOrder a := by
      rw [multiIdxOrder_def, ← Finset.sum_pair l.2.symm]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    omega
  rw [partDeriv_def, show (fun t ↦ multiPartDeriv a (interpOp δ f) (Function.update x j t)) = _
    from funext (multiPartDeriv_interpOp_update_eq_deriv_interp1D hδ f ha_le j x),
    haj, ← Function.iterate_succ_apply' deriv 3]
  refine congrArg (fun g ↦ (deriv^[4] (interp1D δ g)) (x j)) (funext fun u ↦ ?_)
  refine Finset.sum_congr rfl fun idx' _ ↦ ?_; congr 1
  exact Finset.prod_congr rfl fun l _ ↦ by simp [ha_zero l]

/-! ### Tensor basis conversion and fourth-order derivative-difference bounds -/

/-- Intertwining lemma for `Fin.foldl` acting on functions sliced along coordinate $0$. -/
theorem foldl_cons_comm {d n : ℕ} (u : ℝ)
    (op : Fin n → ((Fin (d + 1) → ℝ) → ℝ) → ((Fin (d + 1) → ℝ) → ℝ))
    (op' : Fin n → ((Fin d → ℝ) → ℝ) → ((Fin d → ℝ) → ℝ))
    (hcomm : ∀ i h z, op i h (Fin.cons u z) = op' i (fun w ↦ h (Fin.cons u w)) z)
    (h : (Fin (d + 1) → ℝ) → ℝ) (z : Fin d → ℝ) :
    Fin.foldl n (fun g i ↦ op i g) h (Fin.cons u z) =
      Fin.foldl n (fun g i ↦ op' i g) (fun w ↦ h (Fin.cons u w)) z := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    rw [Fin.foldl_succ, Fin.foldl_succ]
    exact (ih (fun i ↦ op i.succ) (fun i ↦ op' i.succ) (fun i ↦ hcomm i.succ) (op 0 h)).trans
      (congrArg (fun φ ↦ Fin.foldl n (fun g i ↦ op' i.succ g) φ z) (funext (hcomm 0 h)))

/-- Slicing an iterated forward difference in a tail coordinate commutes with `Fin.cons`. -/
theorem iterate_stepFwdDiff_cons {d : ℕ} (δ : ℝ) (j : Fin d) (m : ℕ) (u : ℝ)
    (h : (Fin (d + 1) → ℝ) → ℝ) (z : Fin d → ℝ) :
    (stepFwdDiff δ j.succ)^[m] h (Fin.cons u z) =
      (stepFwdDiff δ j)^[m] (fun w ↦ h (Fin.cons u w)) z := by
  induction m generalizing z with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', stepFwdDiff_def,
      stepFwdDiff_def]
    have hpt : Fin.cons u z + δ • Pi.single j.succ (1 : ℝ) =
        Fin.cons u (z + δ • Pi.single j (1 : ℝ) : Fin d → ℝ) := by
      ext l; refine Fin.cases (by simp) (fun i ↦ by by_cases hij : i = j <;> simp [hij]) l
    rw [hpt, ih, ih]

/-- Coordinate-peeling identity for `multiFwdDiff` along coordinate $0$. -/
theorem multiFwdDiff_cons {d : ℕ} (δ : ℝ) (a : Fin (d + 1) → ℕ)
    (f : (Fin (d + 1) → ℝ) → ℝ) (u : ℝ) (y : Fin d → ℝ) :
    multiFwdDiff δ a f (Fin.cons u y) =
      multiFwdDiff δ (Fin.tail a) (fun z ↦ (stepFwdDiff δ 0)^[a 0] f (Fin.cons u z)) y := by
  rw [multiFwdDiff_def, Fin.foldl_succ, multiFwdDiff_def]
  exact foldl_cons_comm u (fun j ↦ (stepFwdDiff δ j.succ)^[a j.succ])
    (fun j ↦ (stepFwdDiff δ j)^[Fin.tail a j]) (fun j h z ↦ iterate_stepFwdDiff_cons δ j _ u h z)
    ((stepFwdDiff δ 0)^[a 0] f) y

/-- Change-of-basis identity rewriting the tensor spline-basis derivative sum in terms of the
forward-difference basis `diffBasisPoly` and `multiFwdDiff`. -/
theorem tensorPolyDeriv_eq_sum_multiFwdDiff {d : ℕ} (δ : ℝ) (a : Fin d → ℕ)
    (f : (Fin d → ℝ) → ℝ) (k : Fin d → ℤ) (t : Fin d → ℝ) :
    ∑ idx : Fin d → Fin 5,
      (∏ j : Fin d, (Polynomial.derivative^[a j] (interpBasisPoly (idx j))).eval (t j)) *
        f (gridPoint δ (k + fun j ↦ (idx j : ℤ))) =
    ∑ r : Fin d → Fin 5,
      (∏ j : Fin d, (Polynomial.derivative^[a j] (diffBasisPoly (r j))).eval (t j)) *
        multiFwdDiff δ (fun j ↦ (r j : ℕ)) f (gridPoint δ k) := by
  induction d with
  | zero =>
    have huniv : (Finset.univ : Finset (Fin 0 → Fin 5)) = {0} := by ext g; simp [funext_iff]
    rw [huniv, Finset.sum_singleton, Finset.sum_singleton,
      show (fun j : Fin 0 ↦ ((0 : Fin 0 → Fin 5) j : ℕ)) = 0 from funext fun j ↦ Fin.elim0 j,
      multiFwdDiff_zero]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    congr 2; exact funext fun j ↦ Fin.elim0 j
  | succ d ih =>
    have hL : ∑ idx : Fin (d + 1) → Fin 5,
        (∏ j : Fin (d + 1), (Polynomial.derivative^[a j] (interpBasisPoly (idx j))).eval (t j)) *
          f (gridPoint δ (k + fun j ↦ (idx j : ℤ))) =
        ∑ i₀ : Fin 5, (Polynomial.derivative^[a 0] (interpBasisPoly i₀)).eval (t 0) *
          ∑ r' : Fin d → Fin 5,
            (∏ j : Fin d, (Polynomial.derivative^[Fin.tail a j]
              (diffBasisPoly (r' j))).eval (Fin.tail t j)) *
            multiFwdDiff δ (fun j ↦ (r' j : ℕ))
              (fun z ↦ f (Fin.cons (δ * ((k 0 + (i₀ : ℤ)) : ℝ)) z)) (gridPoint δ (Fin.tail k)) := by
      rw [← Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (d + 1) ↦ Fin 5)
        (fun p ↦ (Polynomial.derivative^[a 0] (interpBasisPoly p.1)).eval (t 0) *
          ((∏ j : Fin d, (Polynomial.derivative^[a j.succ]
            (interpBasisPoly (p.2 j))).eval (t j.succ)) *
          f (Fin.cons (δ * ((k 0 + (p.1 : ℤ)) : ℝ))
            (gridPoint δ (Fin.tail k + fun j ↦ (p.2 j : ℤ)))))) _ fun p ↦ by
          rw [Fin.prod_univ_succ, mul_assoc]; congr 1; congr 1; congr 1
          ext l; refine Fin.cases ?_ (fun j ↦ ?_) l <;> simp [Fin.tail, gridPoint_apply]]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i₀ _ ↦ ?_
      dsimp only
      rw [← Finset.mul_sum]
      exact congrArg _ (ih (Fin.tail a)
        (fun z ↦ f (Fin.cons (δ * ((k 0 + (i₀ : ℤ)) : ℝ)) z)) (Fin.tail k) (Fin.tail t))
    rw [hL]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ r' : Fin d → Fin 5,
        ∑ i₀ : Fin 5, (Polynomial.derivative^[a 0] (interpBasisPoly i₀)).eval (t 0) *
          ((∏ j : Fin d, (Polynomial.derivative^[Fin.tail a j]
              (diffBasisPoly (r' j))).eval (Fin.tail t j)) *
            multiFwdDiff δ (fun j ↦ (r' j : ℕ))
              (fun z ↦ f (Fin.cons (δ * ((k 0 + (i₀ : ℤ)) : ℝ)) z)) (gridPoint δ (Fin.tail k))) =
        ∑ r₀ : Fin 5,
          ((Polynomial.derivative^[a 0] (diffBasisPoly r₀)).eval (t 0) *
            ∏ j : Fin d, (Polynomial.derivative^[a j.succ]
              (diffBasisPoly (r' j))).eval (t j.succ)) *
          multiFwdDiff δ (fun l ↦ ((Fin.cons (α := fun _ ↦ Fin 5) r₀ r' l : Fin 5) : ℕ))
            f (gridPoint δ k) := fun r' ↦ by
      have hfactor : ∀ i₀ : Fin 5,
          (Polynomial.derivative^[a 0] (interpBasisPoly i₀)).eval (t 0) *
            ((∏ j : Fin d, (Polynomial.derivative^[Fin.tail a j]
                (diffBasisPoly (r' j))).eval (Fin.tail t j)) *
              multiFwdDiff δ (fun j ↦ (r' j : ℕ))
                (fun z ↦ f (Fin.cons (δ * ((k 0 + (i₀ : ℤ)) : ℝ)) z)) (gridPoint δ (Fin.tail k))) =
          (∏ j : Fin d, (Polynomial.derivative^[Fin.tail a j]
              (diffBasisPoly (r' j))).eval (Fin.tail t j)) *
            ((Polynomial.derivative^[a 0] (interpBasisPoly i₀)).eval (t 0) *
              multiFwdDiff δ (fun j ↦ (r' j : ℕ))
                (fun z ↦ f (Fin.cons (δ * ((k 0 + (i₀ : ℤ)) : ℝ)) z)) (gridPoint δ (Fin.tail k))) :=
        fun _ ↦ by ring
      simp_rw [hfactor]; rw [← Finset.mul_sum, sum_deriv_interpBasisPoly_eq_diff, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r₀ _ ↦ ?_
      have hgp : gridPoint δ k = Fin.cons (δ * (k 0 : ℝ)) (gridPoint δ (Fin.tail k)) := by
        ext l; refine Fin.cases ?_ (fun j ↦ ?_) l <;> simp [Fin.tail]
      have hlin : fin5Diff (fun i₀ : Fin 5 ↦ multiFwdDiff δ (fun j ↦ (r' j : ℕ))
            (fun z ↦ f (Fin.cons (δ * ((k 0 + (i₀ : ℤ)) : ℝ)) z)) (gridPoint δ (Fin.tail k))) r₀ =
          multiFwdDiff δ (fun l ↦ ((Fin.cons (α := fun _ ↦ Fin 5) r₀ r' l : Fin 5) : ℕ))
            f (gridPoint δ k) := by
        rw [hgp, multiFwdDiff_cons,
          show Fin.tail (fun l : Fin (d + 1) ↦
            ((Fin.cons (α := fun _ ↦ Fin 5) r₀ r' l : Fin 5) : ℕ)) =
          fun j ↦ (r' j : ℕ) from funext fun j ↦ by simp [Fin.tail]]
        have hfn : (fun z ↦ (stepFwdDiff δ 0)^[((Fin.cons (α := fun _ ↦ Fin 5) r₀ r' 0 : Fin 5) :
              ℕ)] f (Fin.cons (δ * (k 0 : ℝ)) z)) =
            fun z ↦ fin5Diff (fun i₀ : Fin 5 ↦ f (Fin.cons (δ * ((k 0 + (i₀ : ℤ)) : ℝ)) z)) r₀ := by
          ext z
          have harg : ∀ (i₀ : Fin 5),
              δ * ((k 0 + (i₀ : ℤ)) : ℝ) = δ * (k 0 : ℝ) + (i₀.1 : ℝ) * δ := fun i₀ ↦ by
            push_cast; ring
          simp_rw [harg]
          have hs : ∀ (n : ℕ) (z' : Fin d → ℝ),
              Fin.cons (δ * (k 0 : ℝ) + (n : ℝ) * δ) z' +
                  δ • Pi.single (0 : Fin (d + 1)) (1 : ℝ) =
                Fin.cons (δ * (k 0 : ℝ) + ((n + 1 : ℕ) : ℝ) * δ) z' := fun n z' ↦ by
            ext l; refine Fin.cases (by push_cast; simp; ring) (fun j ↦ by simp) l
          have h0 : δ * (k 0 : ℝ) = δ * (k 0 : ℝ) + ((0 : ℕ) : ℝ) * δ := by simp
          rw [h0]
          fin_cases r₀ <;>
            simp only [fin5Diff, Function.iterate_zero_apply, Function.iterate_succ_apply',
              stepFwdDiff_def, hs, Fin.cons_zero] <;> norm_num <;> ring
        rw [hfn]; fin_cases r₀ <;>
          simp only [fin5Diff, multiFwdDiff_fun_add, multiFwdDiff_fun_sub,
            multiFwdDiff_const_mul]
      rw [hlin]; simp only [Fin.tail]; ring
    simp_rw [hinner]; rw [Finset.sum_comm, ← Fintype.sum_prod_type']
    exact Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (d + 1) ↦ Fin 5) _ _ fun p ↦ by
      rw [Fin.prod_univ_succ]; rfl

private lemma abs_multiPartDeriv_interpOp_le_cellDerivSum {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (f : (Fin d → ℝ) → ℝ) {a : Fin d → ℕ} (ha : multiIdxOrder a ≤ 4) (x : Fin d → ℝ) :
    |multiPartDeriv a (interpOp δ f) x| ≤ |cellDerivSum δ a f x| := by
  by_cases hall : ∀ j, a j ≤ 3
  · rw [multiPartDeriv_interpOp_eq_sum_of_le_three hδ f hall x]; rfl
  · push Not at hall; obtain ⟨j, hj⟩ := hall
    have haj : a j = 4 := le_antisymm ((apply_le_multiIdxOrder a j).trans ha) (by omega)
    have ha_single : a = Pi.single j 4 := by
      classical
      ext l; by_cases hlj : l = j
      · subst hlj; simp [haj]
      · simp only [Pi.single_eq_of_ne hlj]
        have hsum : a j + a l ≤ multiIdxOrder a := by
          rw [multiIdxOrder_def, ← Finset.sum_pair (Ne.symm hlj)]
          exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
        omega
    rw [ha_single, multiPartDeriv_single, iterate_partDeriv_eq_iteratedDeriv,
      iteratedDeriv_eq_iterate, show (fun t ↦ interpOp δ f (Function.update x j t)) = _ from
        funext fun t ↦ by
          simpa [cellDerivSum, interpOp_def] using
            cellDerivSum_update_eq_interp1D hδ 0 f j (by simp) x t]
    refine (abs_deriv_four_interp1D_le hδ _ (x j)).trans_eq ?_
    congr 1
    rw [cellDerivSum, cellSum_piSplitAt δ
      (fun l i ↦ (deriv^[Pi.single (M := fun _ ↦ ℕ) j 4 l]
        (interpWeight δ (gridFloor δ x l) i)) (x l))
      f (gridFloor δ x) j]
    refine Finset.sum_congr rfl fun i₀ _ ↦ ?_
    simp only [Pi.single_eq_same, gridFloor_apply]; congr 1
    exact Finset.sum_congr rfl fun idx' _ ↦ by
      congr 1; exact Finset.prod_congr rfl fun l _ ↦ by simp [l.2]

/-- Derivative-difference bound for the multivariate spline interpolator: for every multi-index
$|\bm{a}|_1 \le 4$ and every upper bound $M \ge 0$ on the local forward differences
$|\Delta^{\bm{a}} f(\delta(\bm{k}(\bm{x}) + \bm{i}))|$ over $0 \le \bm{i} \le 4\bm{e} - \bm{a}$,
$|D^{\bm{a}} Af(\bm{x})| \le C(d)\,\delta^{-|\bm{a}|_1} M$. -/
theorem exists_bound_multiPartDeriv_interpOp (d : ℕ) :
    ∃ C > 0, ∀ {δ : ℝ}, 0 < δ → ∀ (f : (Fin d → ℝ) → ℝ) (a : Fin d → ℕ),
      multiIdxOrder a ≤ 4 → ∀ (x : Fin d → ℝ) {M : ℝ}, 0 ≤ M →
      (∀ idx : Fin d → ℕ, (∀ j, idx j + a j ≤ 4) →
        |multiFwdDiff δ a f (gridPoint δ (gridFloor δ x + fun j ↦ (idx j : ℤ)))| ≤ M) →
      |multiPartDeriv a (interpOp δ f) x| ≤ C * δ⁻¹ ^ multiIdxOrder a * M := by
  obtain ⟨B, hB, hBbound⟩ := exists_poly_family_bound_Icc
    (fun p : Fin 5 × Fin 5 ↦ Polynomial.derivative^[p.1.1] (diffBasisPoly p.2))
  refine ⟨(5 * 16 * B) ^ d, by positivity, fun {δ} hδ f a ha x {M} hM hbound ↦ ?_⟩
  let k := gridFloor δ x
  let t : Fin d → ℝ := fun j ↦ (x j - δ * (k j : ℝ)) / δ
  have ht : ∀ j, t j ∈ Set.Icc (0 : ℝ) 1 := fun j ↦
    ⟨div_nonneg (sub_mul_gridFloor_nonneg hδ x j) hδ.le,
     (div_le_one hδ).mpr (sub_mul_gridFloor_lt hδ x j).le⟩
  have hcell : cellDerivSum δ a f x =
      δ⁻¹ ^ multiIdxOrder a * ∑ r : Fin d → Fin 5,
        (∏ j : Fin d, (Polynomial.derivative^[a j] (diffBasisPoly (r j))).eval (t j)) *
          multiFwdDiff δ (fun j ↦ (r j : ℕ)) f (gridPoint δ k) := by
    rw [cellDerivSum, ← tensorPolyDeriv_eq_sum_multiFwdDiff δ a f k t, Finset.mul_sum]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    simp_rw [iteratedDeriv_interpWeight, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, ← multiIdxOrder_def]
    rw [mul_assoc]
  calc |multiPartDeriv a (interpOp δ f) x|
      ≤ |cellDerivSum δ a f x| := abs_multiPartDeriv_interpOp_le_cellDerivSum hδ f ha x
    _ = δ⁻¹ ^ multiIdxOrder a * |∑ r : Fin d → Fin 5,
          (∏ j : Fin d, (Polynomial.derivative^[a j] (diffBasisPoly (r j))).eval (t j)) *
            multiFwdDiff δ (fun j ↦ (r j : ℕ)) f (gridPoint δ k)| := by
        rw [hcell, abs_mul, abs_of_nonneg (by positivity)]
    _ ≤ δ⁻¹ ^ multiIdxOrder a * ∑ r : Fin d → Fin 5,
          |(∏ j : Fin d, (Polynomial.derivative^[a j] (diffBasisPoly (r j))).eval (t j)) *
            multiFwdDiff δ (fun j ↦ (r j : ℕ)) f (gridPoint δ k)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ δ⁻¹ ^ multiIdxOrder a * ∑ _r : Fin d → Fin 5, (B ^ d * (16 ^ d * M)) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ ?_) (by positivity)
        by_cases hlt : ∃ j, (r j).1 < a j
        · obtain ⟨j, hj⟩ := hlt
          have haj := (apply_le_multiIdxOrder a j).trans ha
          have hz : Polynomial.derivative^[a j] (diffBasisPoly (r j)) = 0 :=
            Polynomial.iterate_derivative_eq_zero
              ((natDegree_diffBasisPoly_le (r j) (by omega)).trans_lt hj)
          rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hz]), zero_mul, abs_zero]
          positivity
        · push Not at hlt; rw [abs_mul, Finset.abs_prod]
          have hp : ∏ j : Fin d, |(Polynomial.derivative^[a j]
              (diffBasisPoly (r j))).eval (t j)| ≤ B ^ d :=
            (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦
              hBbound (⟨a j, by have := (apply_le_multiIdxOrder a j).trans ha; omega⟩, r j)
                (t j) (ht j)).trans_eq (by simp)
          let s : Fin d → ℕ := fun j ↦ (r j).1 - a j
          have hrs : (fun j ↦ (r j).1) = s + a := funext fun j ↦ by
            simp only [s, Pi.add_apply]; have := hlt j; omega
          have hd : |multiFwdDiff δ (fun j ↦ (r j).1) f (gridPoint δ k)| ≤ 16 ^ d * M := by
            rw [hrs, multiFwdDiff_add]
            have h2 := abs_multiFwdDiff_le_two_pow_mul (d := d) (δ := δ) (a := s)
              (f := multiFwdDiff δ a f) (x := gridPoint δ k) (M := M) fun b hb ↦ by
                have hpt : gridPoint δ k + (fun j ↦ δ * (b j : ℝ)) =
                    gridPoint δ (k + fun j ↦ (b j : ℤ)) := by
                  ext j; simp [gridPoint_apply, mul_add]
                rw [hpt]; exact hbound b fun j ↦ by
                  have hbj : b j ≤ (r j).1 - a j := hb j
                  have := hlt j; have := (r j).2; omega
            have hs_ord : multiIdxOrder s ≤ 4 * d := by
              rw [multiIdxOrder_def]
              exact (Finset.sum_le_sum (g := fun _ : Fin d ↦ 4) fun j _ ↦ by
                have := (r j).2; change (r j).1 - a j ≤ 4; omega).trans_eq
                (by simp [mul_comm])
            have hpow : (2 : ℝ) ^ multiIdxOrder s ≤ 16 ^ d :=
              (pow_le_pow_right₀ (by norm_num) hs_ord).trans_eq
                (by rw [pow_mul]; norm_num)
            exact h2.trans (mul_le_mul_of_nonneg_right hpow hM)
          exact mul_le_mul hp hd (abs_nonneg _) (by positivity)
    _ = (5 * 16 * B) ^ d * δ⁻¹ ^ multiIdxOrder a * M := by
        simp [Finset.sum_const, Fintype.card_fin, mul_pow]; ring

/-- Supremum form of the multivariate derivative-difference bound matching
$\max_{0 \le \bm{i} \le 4\bm{e} - \bm{a}} |\Delta^{\bm{a}} f(\delta(\bm{k}(\bm{x})+\bm{i}))|$. -/
theorem exists_bound_multiPartDeriv_interpOp_sSup (d : ℕ) :
    ∃ C > 0, ∀ {δ : ℝ}, 0 < δ → ∀ (f : (Fin d → ℝ) → ℝ) (a : Fin d → ℕ),
      multiIdxOrder a ≤ 4 → ∀ (x : Fin d → ℝ),
      |multiPartDeriv a (interpOp δ f) x| ≤
        C * δ⁻¹ ^ multiIdxOrder a *
          sSup {|multiFwdDiff δ a f (gridPoint δ (gridFloor δ x + fun j ↦ (idx j : ℤ)))| |
            (idx : Fin d → ℕ) (_ : ∀ j, idx j + a j ≤ 4)} := by
  obtain ⟨C, hC, hbound⟩ := exists_bound_multiPartDeriv_interpOp d
  refine ⟨C, hC, fun {δ} hδ f a ha x ↦ ?_⟩
  let S : Set ℝ := {|multiFwdDiff δ a f (gridPoint δ (gridFloor δ x + fun j ↦ (idx j : ℤ)))| |
    (idx : Fin d → ℕ) (_ : ∀ j, idx j + a j ≤ 4)}
  have hS_fin : S.Finite := ((Set.Finite.pi fun _ : Fin d ↦ Set.finite_Iic (4 : ℕ)).image
    fun idx : Fin d → ℕ ↦
      |multiFwdDiff δ a f (gridPoint δ (gridFloor δ x + fun j ↦ (idx j : ℤ)))|).subset
    fun _ ⟨idx, hidx, hr⟩ ↦ ⟨idx, fun j _ ↦ Set.mem_Iic.mpr (Nat.le_of_add_right_le (hidx j)), hr⟩
  exact hbound hδ f a ha x (Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ abs_nonneg _)
    fun idx hidx ↦ le_csSup hS_fin.bddAbove ⟨idx, hidx, rfl⟩

/-- Witness form of the multivariate derivative-difference bound exhibiting a single local stencil
offset $\bm{i}$ with $\bm{i} + \bm{a} \le 4\bm{e}$ achieving the bound. -/
theorem exists_bound_multiPartDeriv_interpOp_exists (d : ℕ) :
    ∃ C > 0, ∀ {δ : ℝ}, 0 < δ → ∀ (f : (Fin d → ℝ) → ℝ) (a : Fin d → ℕ),
      multiIdxOrder a ≤ 4 → ∀ (x : Fin d → ℝ),
      ∃ idx : Fin d → ℕ, (∀ j, idx j + a j ≤ 4) ∧
        |multiPartDeriv a (interpOp δ f) x| ≤
          C * δ⁻¹ ^ multiIdxOrder a *
            |multiFwdDiff δ a f (gridPoint δ (gridFloor δ x + fun j ↦ (idx j : ℤ)))| := by
  obtain ⟨C, hC, hbound⟩ := exists_bound_multiPartDeriv_interpOp d
  refine ⟨C, hC, fun {δ} hδ f a ha x ↦ ?_⟩
  let I : Finset (Fin d → Fin 5) := Finset.univ.filter fun idx ↦ ∀ j, (idx j).1 + a j ≤ 4
  have hI : I.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ by
    simpa using (apply_le_multiIdxOrder a j).trans ha⟩⟩
  obtain ⟨idx₀, hidx₀, hmax⟩ := I.exists_max_image (fun idx : Fin d → Fin 5 ↦
    |multiFwdDiff δ a f (gridPoint δ (gridFloor δ x + fun j ↦ (idx j : ℤ)))|) hI
  refine ⟨fun j ↦ (idx₀ j).1, (Finset.mem_filter.mp hidx₀).2,
    hbound hδ f a ha x (abs_nonneg _) fun idx hidx ↦
      hmax (fun j ↦ ⟨idx j, by have := hidx j; omega⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidx⟩)⟩

/-- Uniform derivative bound for the one-dimensional spline of orders $m \le 4$ in terms of the
local forward differences of order $m$. -/
theorem exists_bound_deriv_interp1D :
    ∃ C > 0, ∀ {δ : ℝ}, 0 < δ → ∀ (g : ℝ → ℝ) {m : ℕ}, m ≤ 4 → ∀ (x : ℝ) {M : ℝ}, 0 ≤ M →
      (∀ j : ℕ, j + m ≤ 4 →
        |(fun h z ↦ h (z + δ) - h z)^[m] g (δ * ((⌊x / δ⌋ + (j : ℤ)) : ℝ))| ≤ M) →
      |(deriv^[m] (interp1D δ g)) x| ≤ C * δ⁻¹ ^ m * M := by
  obtain ⟨C, hC, hbound⟩ := exists_bound_multiPartDeriv_interpOp 1
  refine ⟨C, hC, fun {δ} hδ g {m} hm x {M} hM hg ↦ ?_⟩
  let F : (Fin 1 → ℝ) → ℝ := fun y ↦ g (y 0)
  have hiter_diff : ∀ (n : ℕ) (y : Fin 1 → ℝ),
      (stepFwdDiff δ 0)^[n] F y = (fun h z ↦ h (z + δ) - h z)^[n] g (y 0) := fun n ↦ by
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro y; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', stepFwdDiff_def,
        ih, ih]; simp
  have hderiv : (deriv^[m] (interp1D δ g)) x =
      multiPartDeriv (fun _ : Fin 1 ↦ m) (interpOp δ F) (fun _ ↦ x) := by
    rw [show (fun _ : Fin 1 ↦ m) = Pi.single 0 m from by ext j; fin_cases j; simp,
      multiPartDeriv_single, iterate_partDeriv_eq_iteratedDeriv, iteratedDeriv_eq_iterate]
    refine congrArg (fun φ ↦ (deriv^[m] φ) x) (funext fun t ↦ ?_)
    simpa [show Function.update (fun _ : Fin 1 ↦ x) 0 t = fun _ ↦ t from by
      ext j; fin_cases j; simp] using interp1D_eq_interpOp_one δ g t
  rw [hderiv]
  simpa [multiIdxOrder_def] using hbound hδ F (fun _ ↦ m) (by simpa [multiIdxOrder_def] using hm)
    (fun _ ↦ x) hM fun idx hidx ↦ by
      rw [show (fun _ : Fin 1 ↦ m) = Pi.single 0 m from by ext j; fin_cases j; simp,
        multiFwdDiff_single, hiter_diff]
      simpa [gridPoint_apply, gridFloor_apply] using hg (idx 0) (hidx 0)

end Papers.arxiv_2312_10831
