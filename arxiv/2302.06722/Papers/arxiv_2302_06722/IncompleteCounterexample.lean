module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javad Mashreghi, Thomas Ransford,
   "Asymptotically equicontinuous sequences of operators and a Banach-Steinhaus type theorem",
   arXiv:2302.06722, https://arxiv.org/abs/2302.06722v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Papers.arxiv_2302_06722.AsymptoticEquicontinuity

/-!
# Incomplete Domain Counterexample (`c₀₀` with the Sup-Norm)

This module formalizes the first separating example from Section 1 (*Introduction*) and
Section 2 (*Asymptotic equicontinuity*) of Mashreghi and Ransford, *Asymptotically
equicontinuous sequences of operators and a Banach–Steinhaus type theorem* (`arXiv:2302.06722`):

* On the incomplete normed space $c_{00}$ (`c00Real`) of finitely supported real sequences
  equipped with the $\ell^\infty$ sup-norm, the scaled coordinate functionals $T_n x = n x_n$
  (`incompleteOperators`) vanish for all sufficiently large $n$ at each $x \in c_{00}$
  (`incompleteOperators_eventually_zero`), converge pointwise to $0$ everywhere
  (`incompleteOperators_tendsto_zero`), and form an asymptotically equicontinuous sequence, yet
  $\|T_n\| = n$ is unbounded above (`not_bddAbove_norm_incompleteOperators`) and $(T_n)$ is
  neither equicontinuous at zero nor equicontinuous (`incompleteOperators_counterexample`).

## Main declarations

* `Papers.arxiv_2302_06722.c00Submodule`, `Papers.arxiv_2302_06722.c00Real`: the normed
  subspace $c_{00} \subset \ell^\infty$ of finitely supported real sequences with the sup-norm.
* `Papers.arxiv_2302_06722.not_completeSpace_c00Real`: proof that $c_{00}$ is not complete.
* `Papers.arxiv_2302_06722.c00BasisVec`, `Papers.arxiv_2302_06722.c00CoordFunctional`,
  `Papers.arxiv_2302_06722.incompleteOperators`: the standard basis vectors $e_n$, coordinate
  functionals $\pi_n$, and operators $T_n = n \pi_n$ on $c_{00}$.
* `Papers.arxiv_2302_06722.incompleteOperators_counterexample`: full summary of the separation
  properties of $(T_n)$ on $c_{00}$.

## Source correspondence

* `main.tex`:
  - Example 1.2 (, lines 93–105) and lines 217–220:
    `c00Submodule`, `c00Real`, `not_completeSpace_c00Real`, `c00BasisVec`,
    `c00CoordFunctional`, `incompleteOperators`, `norm_incompleteOperators`,
    `incompleteOperators_eventually_zero`, `incompleteOperators_tendsto_zero`,
    `not_bddAbove_norm_incompleteOperators`, `incompleteOperators_asymptotic_not_equicontinuous`,
    `incompleteOperators_counterexample`.
-/

public section

open Filter Set Topology
open scoped ENNReal

namespace Papers.arxiv_2302_06722

section IncompleteC00

/-- The normed subspace `c₀₀` of finitely supported real sequences inside `ℓ^∞` (`lp _ ∞`),
equipped with the induced sup-norm. -/
def c00Submodule : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞) where
  carrier := { x | (Function.support (x : ℕ → ℝ)).Finite }
  add_mem' {x y} hx hy := (hx.union hy).subset (Function.support_add (x : ℕ → ℝ) (y : ℕ → ℝ))
  zero_mem' := by
    change (Function.support ((0 : lp (fun _ : ℕ ↦ ℝ) ∞) : ℕ → ℝ)).Finite
    rw [lp.coeFn_zero, Function.support_zero]
    exact Set.finite_empty
  smul_mem' c {x} hx := hx.subset (Function.support_const_smul_subset c (x : ℕ → ℝ))

/-- The incomplete normed space `c₀₀` of finitely supported real sequences with the sup-norm. -/
abbrev c00Real : Type := ↥c00Submodule

/-- Canonical embedding of the `n`-th standard basis vector `e_n` into `c00Real`. -/
noncomputable def c00BasisVec (n : ℕ) : c00Real :=
  ⟨lp.single ∞ n (1 : ℝ), by
    change (Function.support (lp.single (E := fun _ : ℕ ↦ ℝ) ∞ n (1 : ℝ) : ℕ → ℝ)).Finite
    refine (Set.finite_singleton n).subset fun k hk ↦ ?_
    by_contra hkn
    simp at hkn
    simp [hkn] at hk⟩

/-- Evaluation of `c00BasisVec n` at coordinate `k`. -/
@[simp]
theorem c00BasisVec_apply (n k : ℕ) :
    ((c00BasisVec n).1 : ℕ → ℝ) k = if k = n then 1 else 0 := by
  change (lp.single (E := fun _ : ℕ ↦ ℝ) ∞ n (1 : ℝ) : ℕ → ℝ) k = if k = n then 1 else 0
  split_ifs with h
  · subst h
    simp
  · simp [h]

/-- The sup-norm of `c00BasisVec n` equals `1`. -/
theorem norm_c00BasisVec (n : ℕ) : ‖c00BasisVec n‖ = 1 := by
  change ‖lp.single (E := fun _ : ℕ ↦ ℝ) ∞ n (1 : ℝ)‖ = 1
  rw [lp.norm_single ENNReal.zero_lt_top, Real.norm_eq_abs, abs_one]

/-- The `n`-th coordinate functional `π_n : c₀₀ →L[ℝ] ℝ`, `x ↦ x n`. -/
noncomputable def c00CoordFunctional (n : ℕ) : c00Real →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ (x.1 : ℕ → ℝ) n
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    fun x ↦ by
      rw [one_mul]
      exact lp.norm_apply_le_norm ENNReal.top_ne_zero x.1 n

/-- Evaluation formula for `c00CoordFunctional`. -/
@[simp]
theorem c00CoordFunctional_apply (n : ℕ) (x : c00Real) :
    c00CoordFunctional n x = (x.1 : ℕ → ℝ) n := by
  rfl

/-- The operator norm of `c00CoordFunctional n` equals `1`. -/
@[simp]
theorem norm_c00CoordFunctional (n : ℕ) : ‖c00CoordFunctional n‖ = 1 := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul, c00CoordFunctional_apply]
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero x.1 n
  · have h := ContinuousLinearMap.le_opNorm (c00CoordFunctional n) (c00BasisVec n)
    simp only [c00CoordFunctional_apply, c00BasisVec_apply, ↓reduceIte, norm_c00BasisVec,
      mul_one, Real.norm_eq_abs, abs_one] at h
    exact h

private noncomputable def c00GeomPartialSum (N : ℕ) : c00Real :=
  ∑ k ∈ Finset.range N, ((2 : ℝ) ^ (-(k : ℤ))) • c00BasisVec k

private theorem c00GeomPartialSum_apply (N i : ℕ) :
    ((c00GeomPartialSum N).1 : ℕ → ℝ) i = if i < N then (2 : ℝ) ^ (-(i : ℤ)) else 0 := by
  induction N with
  | zero =>
    simp [c00GeomPartialSum]
  | succ N ih =>
    simp only [c00GeomPartialSum, Finset.sum_range_succ, Submodule.coe_add,
      Submodule.coe_smul_of_tower, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, c00BasisVec_apply] at ih ⊢
    rw [ih]
    by_cases hlt : i < N
    · have hne : i ≠ N := by omega
      have hlt' : i < N + 1 := by omega
      simp [hlt, hne, hlt']
    · by_cases heq : i = N
      · subst heq
        simp
      · have hlt' : ¬ i < N + 1 := by omega
        simp [hlt, heq, hlt']

private theorem cauchySeq_c00GeomPartialSum : CauchySeq c00GeomPartialSum := by
  refine cauchySeq_of_le_geometric (1 / 2 : ℝ) 1 (by norm_num) fun n ↦ ?_
  rw [dist_eq_norm, one_mul]
  have hnonneg : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
  change ‖(c00GeomPartialSum n - c00GeomPartialSum (n + 1)).1‖ ≤ (1 / 2 : ℝ) ^ n
  refine lp.norm_le_of_forall_le hnonneg fun i ↦ ?_
  simp only [Submodule.coe_sub, lp.coeFn_sub, Pi.sub_apply, c00GeomPartialSum_apply]
  by_cases hi : i = n
  · subst hi
    simp only [lt_irrefl, ↓reduceIte, lt_add_iff_pos_right, zero_lt_one, zero_sub, norm_neg,
      Real.norm_eq_abs, one_div, inv_pow, zpow_neg, zpow_natCast]
    rw [abs_of_pos (by positivity)]
  · have hiff : i < n ↔ i < n + 1 := by omega
    by_cases hlt : i < n
    · have hlt' : i < n + 1 := hiff.mp hlt
      simp [hlt, hlt']
    · have hlt' : ¬ i < n + 1 := mt hiff.mpr hlt
      simp [hlt, hlt']

/-- The normed space `c00Real` is not complete: the partial sums `∑_{k < N} 2^{-k} e_k` form a
Cauchy sequence whose coordinatewise limit `(2^{-k})_{k ∈ ℕ}` has infinite support. -/
theorem not_completeSpace_c00Real : ¬ CompleteSpace c00Real := by
  intro hcomp
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete cauchySeq_c00GeomPartialSum
  have hcoord : ∀ k : ℕ, ((y.1 : ℕ → ℝ) k) = (2 : ℝ) ^ (-(k : ℤ)) := by
    intro k
    have ht1 : Tendsto (fun N ↦ c00CoordFunctional k (c00GeomPartialSum N)) atTop
        (𝓝 (c00CoordFunctional k y)) :=
      ((c00CoordFunctional k).continuous.tendsto y).comp hy
    have ht2 : Tendsto (fun N ↦ c00CoordFunctional k (c00GeomPartialSum N)) atTop
        (𝓝 ((2 : ℝ) ^ (-(k : ℤ)))) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (k + 1)] with N hN
      simp [c00CoordFunctional_apply, c00GeomPartialSum_apply,
        Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hN]
    exact tendsto_nhds_unique ht1 ht2
  have hsupp : Function.support (y.1 : ℕ → ℝ) = Set.univ := by
    ext k
    simp [Function.mem_support, hcoord k]
  have hfin : (Set.univ : Set ℕ).Finite := hsupp ▸ y.2
  exact Set.infinite_univ.not_finite hfin

/-- The sequence of operators `T_n := n • π_n` on `c00Real`. -/
noncomputable def incompleteOperators (n : ℕ) : c00Real →L[ℝ] ℝ :=
  (n : ℝ) • c00CoordFunctional n

/-- Evaluation formula for `incompleteOperators`. -/
@[simp]
theorem incompleteOperators_apply (n : ℕ) (x : c00Real) :
    incompleteOperators n x = (n : ℝ) * (x.1 : ℕ → ℝ) n := by
  simp only [incompleteOperators, smul_apply, c00CoordFunctional_apply, smul_eq_mul]

/-- Exact operator norm formula `‖T_n‖ = n` for `incompleteOperators n`. -/
@[simp]
theorem norm_incompleteOperators (n : ℕ) : ‖incompleteOperators n‖ = (n : ℝ) := by
  simp only [incompleteOperators, norm_smul, Real.norm_eq_abs, Nat.abs_cast,
    norm_c00CoordFunctional, mul_one]

/-- For every `x ∈ c00Real`, `T_n x = 0` for all sufficiently large `n`. -/
theorem incompleteOperators_eventually_zero (x : c00Real) :
    ∃ N : ℕ, ∀ n ≥ N, incompleteOperators n x = 0 := by
  have hfin : (Function.support (x.1 : ℕ → ℝ)).Finite := x.2
  by_cases hne : (Function.support (x.1 : ℕ → ℝ)).Nonempty
  · refine ⟨hfin.toFinset.sup id + 1, fun n hn ↦ ?_⟩
    have hx0 : (x.1 : ℕ → ℝ) n = 0 := by
      by_contra hx0
      have hmem : n ∈ hfin.toFinset := hfin.mem_toFinset.mpr hx0
      have hle : n ≤ hfin.toFinset.sup id := Finset.le_sup (f := id) hmem
      omega
    simp only [incompleteOperators_apply, hx0, mul_zero]
  · refine ⟨0, fun n _ ↦ ?_⟩
    rw [Set.not_nonempty_iff_eq_empty, Function.support_eq_empty_iff] at hne
    simp only [incompleteOperators_apply, congrFun hne n, Pi.zero_apply, mul_zero]

/-- On `c00Real`, `T_n x → 0` for every `x`. -/
theorem incompleteOperators_tendsto_zero (x : c00Real) :
    Tendsto (fun n ↦ incompleteOperators n x) atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ := incompleteOperators_eventually_zero x
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  simp only [hN n hn]

/-- The sequence of operator norms `‖T_n‖ = n` is unbounded above. -/
theorem not_bddAbove_norm_incompleteOperators :
    ¬ BddAbove (Set.range fun n ↦ ‖incompleteOperators n‖) := by
  rintro ⟨C, hC⟩
  obtain ⟨N, hN⟩ := exists_nat_gt C
  have hle : (N : ℝ) ≤ C := by
    simpa only [norm_incompleteOperators] using hC ⟨N, rfl⟩
  linarith

/-- On `c00Real`, `incompleteOperators` is asymptotically equicontinuous yet fails both
equicontinuity at zero and equicontinuity. -/
theorem incompleteOperators_asymptotic_not_equicontinuous :
    IsAsymptoticallyEquicontinuousSeq incompleteOperators ∧
      ¬ LocallyConvex.IsEquicontinuousAtZero (fun n x ↦ incompleteOperators n x) ∧
        ¬ Equicontinuous (fun n (x : c00Real) ↦ incompleteOperators n x) := by
  have hasymp : IsAsymptoticallyEquicontinuousSeq incompleteOperators :=
    isAsymptoticallyEquicontinuousSeq_of_forall_tendsto_zero incompleteOperators_tendsto_zero
  have hnot0 : ¬ LocallyConvex.IsEquicontinuousAtZero (fun n x ↦ incompleteOperators n x) := by
    intro heq
    obtain ⟨U, hU, hTU⟩ := heq (Metric.ball (0 : ℝ) 1) (Metric.ball_mem_nhds 0 one_pos)
    obtain ⟨r, hr_pos, hrU⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / r)
    let e : c00Real := (r / 2) • c00BasisVec N
    have he_norm : ‖e‖ = r / 2 := by
      simp only [e, norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hr_pos),
        norm_c00BasisVec, mul_one]
    have he_mem : e ∈ U :=
      hrU (by simp only [Metric.mem_ball, dist_zero_right, he_norm]; linarith)
    have hlt : |incompleteOperators N e| < 1 := by
      simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hTU e he_mem N
    have he_val : incompleteOperators N e = (N : ℝ) * (r / 2) := by
      simp only [e, incompleteOperators_apply, Submodule.coe_smul_of_tower, lp.coeFn_smul,
        Pi.smul_apply, smul_eq_mul, c00BasisVec_apply, ↓reduceIte, mul_one]
    rw [he_val, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity))] at hlt
    have hNgt : 2 < (N : ℝ) * r := (div_lt_iff₀ hr_pos).mp hN
    linarith
  have hnoteq : ¬ Equicontinuous (fun n (x : c00Real) ↦ incompleteOperators n x) := by
    intro heq
    have heq' : Equicontinuous (fun n (x : c00Real) ↦ (incompleteOperators n).toAddMonoidHom x) :=
      heq
    rw [← LocallyConvex.isEquicontinuousAtZero_iff_equicontinuous] at heq'
    exact hnot0 heq'
  exact ⟨hasymp, hnot0, hnoteq⟩

/-- Full summary of the incomplete-domain counterexample on `c00Real`: `c00Real` is not complete,
`T_n x → 0` pointwise everywhere, `‖T_n‖ = n` is unbounded, and `(T_n)` is asymptotically
equicontinuous yet neither equicontinuous at zero nor equicontinuous. -/
theorem incompleteOperators_counterexample :
    ¬ CompleteSpace c00Real ∧
      (∀ x, Tendsto (fun n ↦ incompleteOperators n x) atTop (𝓝 0)) ∧
      (∀ n, ‖incompleteOperators n‖ = (n : ℝ)) ∧
      ¬ BddAbove (Set.range fun n ↦ ‖incompleteOperators n‖) ∧
      IsAsymptoticallyEquicontinuousSeq incompleteOperators ∧
      ¬ LocallyConvex.IsEquicontinuousAtZero (fun n x ↦ incompleteOperators n x) ∧
      ¬ Equicontinuous (fun n (x : c00Real) ↦ incompleteOperators n x) :=
  ⟨not_completeSpace_c00Real, incompleteOperators_tendsto_zero, norm_incompleteOperators,
    not_bddAbove_norm_incompleteOperators, incompleteOperators_asymptotic_not_equicontinuous⟩

end IncompleteC00

end Papers.arxiv_2302_06722
