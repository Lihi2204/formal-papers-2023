module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timo Kreimeier, Sebastian Pokutta, Andrea
   Walther, Zev Woodstock, "On a Frank-Wolfe Approach for Abs-smooth Functions",
   arXiv:2303.09881, https://arxiv.org/abs/2303.09881. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Nonconvex.AbsSmooth.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# MAXQ and Chained LQ Benchmark Problems (`arXiv:2303.09881v2`)

Formalizes the scalable convex and structured benchmark optimization problems from Sections 4.2.1
and 4.2.2 of Kreimeier, Pokutta, Walther, and Woodstock, *On a Frank-Wolfe Approach for
Abs-smooth Functions* (`arXiv:2303.09881v2`).

## Main declarations

- `Papers.arxiv_2303_09881.maxqFun`, `Papers.arxiv_2303_09881.isAbsSmooth_maxqFun`,
  `Papers.arxiv_2303_09881.convexOn_maxqFun`, `Papers.arxiv_2303_09881.maxqInit`,
  `Papers.arxiv_2303_09881.maxqSet1`, `Papers.arxiv_2303_09881.maxqSet2`,
  `Papers.arxiv_2303_09881.maxqSet3`, `Papers.arxiv_2303_09881.maxqOpt3`,
  `Papers.arxiv_2303_09881.isMinOn_maxqFun_maxqSet1`,
  `Papers.arxiv_2303_09881.isMinOn_maxqFun_maxqSet2`,
  `Papers.arxiv_2303_09881.isMinOn_maxqFun_maxqSet3`:
  Section 4.2.1 MAXQ problem and exact global minimizers on the three feasible polyhedra `C_1`,
  `C_2`, and `C_3`.
- `Papers.arxiv_2303_09881.chainedLQFun`, `Papers.arxiv_2303_09881.chainedLQFun_eq_abs_form`,
  `Papers.arxiv_2303_09881.chainedLQForm`, `Papers.arxiv_2303_09881.chainedLQForm_switchVec`,
  `Papers.arxiv_2303_09881.chainedLQForm_eval`,
  `Papers.arxiv_2303_09881.isAbsSmooth_chainedLQFun`,
  `Papers.arxiv_2303_09881.chainedLQAbsLinearize`,
  `Papers.arxiv_2303_09881.chainedLQForm_absLinearize`,
  `Papers.arxiv_2303_09881.convexOn_chainedLQAbsLinearize`,
  `Papers.arxiv_2303_09881.convexOn_chainedLQForm_absLinearize`:
  Section 4.2.2 Chained LQ problem, its explicit abs-smooth form, and convexity of its
  abs-linearization.

## Source correspondence

Corresponds to `arXiv:2303.09881v2`:
- Section 4.2.1 (MAXQ problem): `maxqFun`, `isAbsSmooth_maxqFun`, `convexOn_maxqFun`,
  `maxqInit`, `maxqSet1`, `maxqSet2`, `maxqSet3`, `maxqOpt3`, `isMinOn_maxqFun_maxqSet1`,
  `isMinOn_maxqFun_maxqSet2`, `isMinOn_maxqFun_maxqSet3`.
- Section 4.2.2 (Chained LQ problem): `chainedLQFun`, `chainedLQFun_eq_abs_form`,
  `chainedLQForm`, `chainedLQForm_switchVec`, `chainedLQForm_eval`, `isAbsSmooth_chainedLQFun`,
  `chainedLQAbsLinearize`, `chainedLQForm_absLinearize`, `convexOn_chainedLQAbsLinearize`,
  `convexOn_chainedLQForm_absLinearize`.
-/

public section

open Filter Metric Set Topology
open scoped Matrix NNReal

namespace Papers.arxiv_2303_09881

open PaperLib.Optimization PaperLib.Optimization.AbsSmoothForm

/-! ### Private algebraic and smoothness helpers -/

section Helpers

private lemma convexOn_abs_affine {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin n) ↦ |inner ℝ a x + c|) := by
  refine ⟨convex_univ, fun x _ y _ u v hu hv huv ↦ ?_⟩
  change |inner ℝ a (u • x + v • y) + c| ≤
    u * |inner ℝ a x + c| + v * |inner ℝ a y + c|
  have hlin : inner ℝ a (u • x + v • y) + c =
      u * (inner ℝ a x + c) + v * (inner ℝ a y + c) := by
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    calc
      u * inner ℝ a x + v * inner ℝ a y + c
        = u * inner ℝ a x + v * inner ℝ a y + (u + v) * c := by rw [huv, one_mul]
      _ = u * (inner ℝ a x + c) + v * (inner ℝ a y + c) := by ring
  rw [hlin]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv]

private lemma convexOn_affine {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin n) ↦ inner ℝ a x + c) := by
  refine ⟨convex_univ, fun x _ y _ u v hu hv huv ↦ ?_⟩
  change inner ℝ a (u • x + v • y) + c ≤
    u * (inner ℝ a x + c) + v * (inner ℝ a y + c)
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  refine le_of_eq ?_
  calc
    u * inner ℝ a x + v * inner ℝ a y + c
      = u * inner ℝ a x + v * inner ℝ a y + (u + v) * c := by rw [huv, one_mul]
    _ = u * (inner ℝ a x + c) + v * (inner ℝ a y + c) := by ring

private lemma contDiff_coord {d n : ℕ} (i : Fin n) :
    ContDiff ℝ d (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

private lemma sum_ite_ofLp_apply {m : ℕ} (g : Fin m → ℝ) (j : Fin m) :
    (∑ k : Fin m, WithLp.toLp 2 (fun l : Fin m ↦ if l = k then g k else 0)).ofLp j = g j := by
  suffices h : ∀ s : Finset (Fin m),
      (∑ k ∈ s, WithLp.toLp 2 (fun l : Fin m ↦ if l = k then g k else 0)).ofLp j =
        ∑ k ∈ s, if j = k then g k else 0 by
    rw [h Finset.univ, Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      exact ite_eq_right_iff.mpr fun hjk ↦ absurd hjk.symm hkj
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, PiLp.toLp_apply, ih]

private lemma contDiff_toLp_of_coord {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {d m : ℕ} {f : Fin m → α → ℝ} (hf : ∀ k : Fin m, ContDiff ℝ d (f k)) :
    ContDiff ℝ d (fun p : α ↦ WithLp.toLp 2 (fun k : Fin m ↦ f k p)) := by
  let L : Fin m → (ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) := fun k ↦
    { toFun := fun r ↦ WithLp.toLp 2 (fun j : Fin m ↦ if j = k then r else 0)
      map_add' := fun u v ↦ by
        ext j
        simp only [PiLp.add_apply]
        split_ifs <;> ring
      map_smul' := fun c u ↦ by
        ext j
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }
  have hsum :
      (fun p : α ↦ WithLp.toLp 2 (fun k : Fin m ↦ f k p)) =
      fun p ↦ ∑ k : Fin m, (L k).toContinuousLinearMap (f k p) := by
    ext p j
    exact (sum_ite_ofLp_apply (fun k ↦ f k p) j).symm
  rw [hsum]
  exact ContDiff.sum fun k _ ↦ (L k).toContinuousLinearMap.contDiff.comp (hf k)

end Helpers

/-! ### Section 4.2.1: MAXQ benchmark problem and exact global minimizers -/

section MaxQ

/-- The MAXQ objective `f(x) = max_{0 ≤ i < n} x_i^2` on `EuclideanSpace ℝ (Fin n)` for `n ≥ 1`
(Section 4.2.1). -/
@[nolint defsWithUnderscore]
noncomputable def maxqFun (n : ℕ) [NeZero n] (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i : Fin n ↦ (x i) ^ 2)

/-- The MAXQ objective is $C^d$ abs-smooth for all `1 ≤ d` and `n ≥ 1`. -/
theorem isAbsSmooth_maxqFun {d n : ℕ} [NeZero n] (hd : 1 ≤ d) :
    IsAbsSmooth d (maxqFun n) := by
  suffices h : ∀ (s : Finset (Fin n)) (hs : s.Nonempty),
      IsAbsSmooth d (fun x : EuclideanSpace ℝ (Fin n) ↦ s.sup' hs (fun i ↦ (x i) ^ 2)) from
    h Finset.univ Finset.univ_nonempty
  intro s hs
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i =>
      have hsing :
          (fun x : EuclideanSpace ℝ (Fin n) ↦
            ({i} : Finset (Fin n)).sup' (Finset.singleton_nonempty i) (fun j ↦ (x j) ^ 2)) =
          fun x ↦ (x i) ^ 2 := by
        ext x; simp
      rw [hsing]
      exact IsAbsSmooth.of_contDiff hd ((contDiff_coord i).pow 2)
  | cons a s ha hs ih =>
      have hcons :
          (fun x : EuclideanSpace ℝ (Fin n) ↦
            (Finset.cons a s ha).sup' (Finset.cons_nonempty ha) (fun j ↦ (x j) ^ 2)) =
          fun x ↦ max ((x a) ^ 2) (s.sup' hs (fun j ↦ (x j) ^ 2)) := by
        ext x
        exact Finset.sup'_cons (f := fun j : Fin n ↦ (x j) ^ 2) hs
      rw [hcons]
      exact (IsAbsSmooth.of_contDiff hd ((contDiff_coord a).pow 2)).max hd ih

/-- The MAXQ objective is globally convex on `ℝ^n` for `n ≥ 1` (Section 4.2.1, line 1317). -/
theorem convexOn_maxqFun (n : ℕ) [NeZero n] :
    ConvexOn ℝ Set.univ (maxqFun n) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [maxqFun, smul_eq_mul, Finset.sup'_le_iff, Finset.mem_univ, forall_true_left]
  intro i
  have hsq : ((a • x + b • y) i) ^ 2 ≤ a * (x i) ^ 2 + b * (y i) ^ 2 := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hdiff : a * (x i) ^ 2 + b * (y i) ^ 2 - (a * x i + b * y i) ^ 2 =
        a * b * (x i - y i) ^ 2 := by
      calc
        a * (x i) ^ 2 + b * (y i) ^ 2 - (a * x i + b * y i) ^ 2
          = a * (1 - a) * (x i) ^ 2 + b * (1 - b) * (y i) ^ 2 - 2 * a * b * x i * y i := by
              ring
        _ = a * b * (x i) ^ 2 + b * a * (y i) ^ 2 - 2 * a * b * x i * y i := by
              have h1a : 1 - a = b := by linarith
              have h1b : 1 - b = a := by linarith
              rw [h1a, h1b]
        _ = a * b * (x i - y i) ^ 2 := by ring
    have hnonneg : 0 ≤ a * b * (x i - y i) ^ 2 := by positivity
    linarith
  have hxi : (x i) ^ 2 ≤ Finset.univ.sup' Finset.univ_nonempty (fun j : Fin n ↦ (x j) ^ 2) :=
    Finset.le_sup' (fun j : Fin n ↦ (x j) ^ 2) (Finset.mem_univ i)
  have hyi : (y i) ^ 2 ≤ Finset.univ.sup' Finset.univ_nonempty (fun j : Fin n ↦ (y j) ^ 2) :=
    Finset.le_sup' (fun j : Fin n ↦ (y j) ^ 2) (Finset.mem_univ i)
  nlinarith

/-- Standard initial point `x_0` for MAXQ (Section 4.2.1). -/
@[nolint defsWithUnderscore]
noncomputable def maxqInit (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦
    if i.1 + 1 ≤ n / 2 then ((i.1 + 1 : ℕ) : ℝ) else -((i.1 + 1 : ℕ) : ℝ)

/-- First MAXQ feasible box `C_1`, for which constraints are inactive at `0` (line 1340). -/
@[nolint defsWithUnderscore]
def maxqSet1 (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n,
    if i.1 + 1 ≤ n / 2 then -5 ≤ x i ∧ x i ≤ 2 * (i.1 : ℝ)
    else -(2 * (i.1 : ℝ)) ≤ x i ∧ x i ≤ 5}

/-- Second MAXQ feasible box `C_2`, for which constraints are active at `0` (line 1343). -/
@[nolint defsWithUnderscore]
def maxqSet2 (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n,
    if i.1 + 1 ≤ n / 2 then 0 ≤ x i ∧ x i ≤ 2 * (i.1 : ℝ)
    else -(2 * (i.1 : ℝ)) ≤ x i ∧ x i ≤ 0}

/-- Third MAXQ feasible box `C_3` with nonzero global minimizer (line 1347). -/
@[nolint defsWithUnderscore]
def maxqSet3 (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n,
    if i.1 + 1 ≤ n / 2 then 1 ≤ x i ∧ x i ≤ 2 * (i.1 : ℝ) + 1
    else -(2 * (i.1 : ℝ) + 1) ≤ x i ∧ x i ≤ -1}

/-- Exact global minimizer `x_*` on `C_3` with `(x_*)_i = 1` for `i.1 + 1 ≤ n / 2` and `-1`
otherwise (lines 1355–1360). -/
@[nolint defsWithUnderscore]
noncomputable def maxqOpt3 (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦ if i.1 + 1 ≤ n / 2 then (1 : ℝ) else -1

/-- `0` lies in `maxqSet1 n` for every `n` (Section 4.2.1, line 1352). -/
theorem zero_mem_maxqSet1 (n : ℕ) : (0 : EuclideanSpace ℝ (Fin n)) ∈ maxqSet1 n := by
  intro i
  simp only [PiLp.zero_apply]
  split_ifs
  · exact ⟨by norm_num, by positivity⟩
  · exact ⟨by linarith [(Nat.cast_nonneg i.1 : (0 : ℝ) ≤ i.1)], by norm_num⟩

/-- `0` is a global minimizer of `maxqFun n` over `maxqSet1 n` (`n ≥ 1`). -/
theorem isMinOn_maxqFun_maxqSet1 (n : ℕ) [NeZero n] :
    IsMinOn (maxqFun n) (maxqSet1 n) 0 := by
  intro x _
  have h0 : maxqFun n 0 = 0 := by simp [maxqFun]
  rw [h0]
  exact le_trans (sq_nonneg (x 0))
    (Finset.le_sup' (fun i : Fin n ↦ (x i) ^ 2) (Finset.mem_univ (0 : Fin n)))

/-- `0` lies in `maxqSet2 n` for every `n` (Section 4.2.1, line 1352). -/
theorem zero_mem_maxqSet2 (n : ℕ) : (0 : EuclideanSpace ℝ (Fin n)) ∈ maxqSet2 n := by
  intro i
  simp only [PiLp.zero_apply]
  split_ifs
  · exact ⟨le_rfl, by positivity⟩
  · exact ⟨by linarith [(Nat.cast_nonneg i.1 : (0 : ℝ) ≤ i.1)], le_rfl⟩

/-- `0` is a global minimizer of `maxqFun n` over `maxqSet2 n` (`n ≥ 1`). -/
theorem isMinOn_maxqFun_maxqSet2 (n : ℕ) [NeZero n] :
    IsMinOn (maxqFun n) (maxqSet2 n) 0 := by
  intro x _
  have h0 : maxqFun n 0 = 0 := by simp [maxqFun]
  rw [h0]
  exact le_trans (sq_nonneg (x 0))
    (Finset.le_sup' (fun i : Fin n ↦ (x i) ^ 2) (Finset.mem_univ (0 : Fin n)))

/-- `maxqOpt3 n` lies in `maxqSet3 n` for every `n` (Section 4.2.1, lines 1353–1360). -/
theorem maxqOpt3_mem_maxqSet3 (n : ℕ) : maxqOpt3 n ∈ maxqSet3 n := by
  intro i
  simp only [maxqOpt3, PiLp.toLp_apply]
  split_ifs
  · exact ⟨le_rfl, by linarith [(Nat.cast_nonneg i.1 : (0 : ℝ) ≤ i.1)]⟩
  · exact ⟨by linarith [(Nat.cast_nonneg i.1 : (0 : ℝ) ≤ i.1)], le_rfl⟩

/-- The MAXQ objective evaluates to `1` at `maxqOpt3 n` (`n ≥ 1`). -/
theorem maxqFun_maxqOpt3 (n : ℕ) [NeZero n] : maxqFun n (maxqOpt3 n) = 1 := by
  refine le_antisymm ?_ ?_
  · simp only [maxqFun, Finset.sup'_le_iff, Finset.mem_univ, forall_true_left,
      maxqOpt3, PiLp.toLp_apply]
    intro i
    split_ifs <;> norm_num
  · have h0 : (maxqOpt3 n 0) ^ 2 = 1 := by
      simp only [maxqOpt3, PiLp.toLp_apply]
      split_ifs <;> norm_num
    rw [← h0]
    exact Finset.le_sup' (fun i : Fin n ↦ (maxqOpt3 n i) ^ 2) (Finset.mem_univ (0 : Fin n))

/-- `maxqOpt3 n` is a global minimizer of `maxqFun n` over `maxqSet3 n` (`n ≥ 1`,
Section 4.2.1, lines 1353–1360). -/
theorem isMinOn_maxqFun_maxqSet3 (n : ℕ) [NeZero n] :
    IsMinOn (maxqFun n) (maxqSet3 n) (maxqOpt3 n) := by
  intro x hx
  rw [maxqFun_maxqOpt3 n]
  have hx0 := hx (0 : Fin n)
  have h1 : 1 ≤ (x 0) ^ 2 := by
    split_ifs at hx0 with hle
    · nlinarith [hx0.1]
    · nlinarith [hx0.2]
  exact h1.trans (Finset.le_sup' (fun i : Fin n ↦ (x i) ^ 2) (Finset.mem_univ (0 : Fin n)))

end MaxQ

/-! ### Section 4.2.2: Chained LQ objective, abs-smooth form, and abs-linearization -/

section ChainedLQ

/-- The Chained LQ objective
`∑_{i=1}^{n-1} max(-x_i - x_{i+1}, -x_i - x_{i+1} + x_i^2 + x_{i+1}^2 - 1)`
(Section 4.2.2). -/
@[nolint defsWithUnderscore]
noncomputable def chainedLQFun (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin (n - 1),
    let i₀ : Fin n := ⟨i.1, by omega⟩
    let i₁ : Fin n := ⟨i.1 + 1, by omega⟩
    max (-x i₀ - x i₁) (-x i₀ - x i₁ + x i₀ ^ 2 + x i₁ ^ 2 - 1)

/-- Equivalence of the max-formulation and the absolute-value formulation of Chained LQ
(Section 4.2.2). -/
theorem chainedLQFun_eq_abs_form (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    chainedLQFun n x =
      ∑ i : Fin (n - 1),
        let i₀ : Fin n := ⟨i.1, by omega⟩
        let i₁ : Fin n := ⟨i.1 + 1, by omega⟩
        (1 / 2 : ℝ) *
          (-2 * x i₀ - 2 * x i₁ + x i₀ ^ 2 + x i₁ ^ 2 - 1 + |x i₀ ^ 2 + x i₁ ^ 2 - 1|) := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only
  set q : ℝ := x ⟨i.1, by omega⟩ ^ 2 + x ⟨i.1 + 1, by omega⟩ ^ 2 - 1
  cases le_total 0 q with
  | inl hq =>
      rw [max_eq_right (by linarith), abs_of_nonneg hq]
      ring
  | inr hq =>
      rw [max_eq_left (by linarith), abs_of_nonpos hq]
      ring

/-- Explicit $C^d$ abs-smooth form on `EuclideanSpace ℝ (Fin n)` with `(n - 1) + (n - 1)`
switching variables representing `chainedLQFun n` via its absolute-value formulation
(Section 4.2.2). -/
@[nolint defsWithUnderscore]
noncomputable def chainedLQForm (d n : ℕ) : AbsSmoothForm d n ((n - 1) + (n - 1)) where
  switchFun p :=
    WithLp.toLp 2 fun k : Fin ((n - 1) + (n - 1)) ↦
      Sum.elim
        (fun i : Fin (n - 1) ↦
          p.1 ⟨i.1, by omega⟩ ^ 2 + p.1 ⟨i.1 + 1, by omega⟩ ^ 2 - 1)
        (fun i : Fin (n - 1) ↦
          p.2.2 (finSumFinEquiv (Sum.inl i)))
        (finSumFinEquiv.symm k)
  outFun p :=
    ∑ i : Fin (n - 1),
      (1 / 2 : ℝ) *
        (-2 * p.1 ⟨i.1, by omega⟩ - 2 * p.1 ⟨i.1 + 1, by omega⟩ +
          p.2 (finSumFinEquiv (Sum.inl i)) + p.2 (finSumFinEquiv (Sum.inr i)))
  contDiff_switchFun := by
    refine contDiff_toLp_of_coord fun k ↦ ?_
    rcases finSumFinEquiv.symm k with i | i
    · have hfn :
          (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin ((n - 1) + (n - 1))) ×
            EuclideanSpace ℝ (Fin ((n - 1) + (n - 1))) ↦
            Sum.elim
              (fun j : Fin (n - 1) ↦
                p.1 ⟨j.1, by omega⟩ ^ 2 + p.1 ⟨j.1 + 1, by omega⟩ ^ 2 - 1)
              (fun j : Fin (n - 1) ↦ p.2.2 (finSumFinEquiv (Sum.inl j)))
              (Sum.inl i)) =
          fun p ↦ p.1 ⟨i.1, by omega⟩ ^ 2 + p.1 ⟨i.1 + 1, by omega⟩ ^ 2 - 1 := rfl
      rw [hfn]
      have hx0 : ContDiff ℝ d
          (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin ((n - 1) + (n - 1))) ×
            EuclideanSpace ℝ (Fin ((n - 1) + (n - 1))) ↦ p.1 ⟨i.1, by omega⟩) :=
        (contDiff_coord ⟨i.1, by omega⟩).comp contDiff_fst
      have hx1 : ContDiff ℝ d
          (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin ((n - 1) + (n - 1))) ×
            EuclideanSpace ℝ (Fin ((n - 1) + (n - 1))) ↦ p.1 ⟨i.1 + 1, by omega⟩) :=
        (contDiff_coord ⟨i.1 + 1, by omega⟩).comp contDiff_fst
      exact ((hx0.pow 2).add (hx1.pow 2)).sub contDiff_const
    · have hfn :
          (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin ((n - 1) + (n - 1))) ×
            EuclideanSpace ℝ (Fin ((n - 1) + (n - 1))) ↦
            Sum.elim
              (fun j : Fin (n - 1) ↦
                p.1 ⟨j.1, by omega⟩ ^ 2 + p.1 ⟨j.1 + 1, by omega⟩ ^ 2 - 1)
              (fun j : Fin (n - 1) ↦ p.2.2 (finSumFinEquiv (Sum.inl j)))
              (Sum.inr i)) =
          fun p ↦ p.2.2 (finSumFinEquiv (Sum.inl i)) := rfl
      rw [hfn]
      exact (contDiff_coord (finSumFinEquiv (Sum.inl i))).comp (contDiff_snd.comp contDiff_snd)
  contDiff_outFun := by
    refine ContDiff.sum fun i _ ↦ ?_
    have hx0 : ContDiff ℝ d
        (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin ((n - 1) + (n - 1))) ↦
          p.1 ⟨i.1, by omega⟩) :=
      (contDiff_coord ⟨i.1, by omega⟩).comp contDiff_fst
    have hx1 : ContDiff ℝ d
        (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin ((n - 1) + (n - 1))) ↦
          p.1 ⟨i.1 + 1, by omega⟩) :=
      (contDiff_coord ⟨i.1 + 1, by omega⟩).comp contDiff_fst
    have hzl : ContDiff ℝ d
        (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin ((n - 1) + (n - 1))) ↦
          p.2 (finSumFinEquiv (Sum.inl i))) :=
      (contDiff_coord (finSumFinEquiv (Sum.inl i))).comp contDiff_snd
    have hzr : ContDiff ℝ d
        (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin ((n - 1) + (n - 1))) ↦
          p.2 (finSumFinEquiv (Sum.inr i))) :=
      (contDiff_coord (finSumFinEquiv (Sum.inr i))).comp contDiff_snd
    exact contDiff_const.mul
      ((((contDiff_const.mul hx0).sub (contDiff_const.mul hx1)).add hzl).add hzr)
  strictLowerTriangular k x z z' w w' h := by
    rcases hk : finSumFinEquiv.symm k with i | i
    · simp only [hk]
      rfl
    · simp only [hk, Sum.elim_inr]
      have hkeq : k = finSumFinEquiv (Sum.inr i) := finSumFinEquiv.symm_apply_eq.mp hk
      have hlt : finSumFinEquiv (Sum.inl i) < k := by
        rw [hkeq]
        have hn : 0 < n - 1 := Nat.zero_lt_of_lt i.2
        exact Fin.lt_def.mpr (by simp; omega)
      exact (h (finSumFinEquiv (Sum.inl i)) hlt).2

/-- Explicit switching coordinates of `chainedLQForm d n`. -/
theorem chainedLQForm_switchVec (d n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin (n - 1)) :
    (chainedLQForm d n).switchVec x (finSumFinEquiv (Sum.inl i)) =
      x ⟨i.1, by omega⟩ ^ 2 + x ⟨i.1 + 1, by omega⟩ ^ 2 - 1 ∧
    (chainedLQForm d n).switchVec x (finSumFinEquiv (Sum.inr i)) =
      |x ⟨i.1, by omega⟩ ^ 2 + x ⟨i.1 + 1, by omega⟩ ^ 2 - 1| := by
  have hzl : (chainedLQForm d n).switchVec x (finSumFinEquiv (Sum.inl i)) =
      x ⟨i.1, by omega⟩ ^ 2 + x ⟨i.1 + 1, by omega⟩ ^ 2 - 1 := by
    rw [(chainedLQForm d n).switchVec_eq x]
    change Sum.elim _ _ (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  have hzr : (chainedLQForm d n).switchVec x (finSumFinEquiv (Sum.inr i)) =
      |x ⟨i.1, by omega⟩ ^ 2 + x ⟨i.1 + 1, by omega⟩ ^ 2 - 1| := by
    rw [(chainedLQForm d n).switchVec_eq x]
    change Sum.elim _ _ (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr i))) = _
    rw [Equiv.symm_apply_apply]
    change |(chainedLQForm d n).switchVec x (finSumFinEquiv (Sum.inl i))| = _
    rw [hzl]
  exact ⟨hzl, hzr⟩

/-- Scalar evaluation of `chainedLQForm d n` equals `chainedLQFun n`. -/
theorem chainedLQForm_eval (d n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    (chainedLQForm d n).eval x = chainedLQFun n x := by
  rw [chainedLQFun_eq_abs_form, AbsSmoothForm.eval_apply]
  change ∑ i : Fin (n - 1), (1 / 2 : ℝ) *
      (-2 * x ⟨i.1, by omega⟩ - 2 * x ⟨i.1 + 1, by omega⟩ +
        (chainedLQForm d n).switchVec x (finSumFinEquiv (Sum.inl i)) +
        (chainedLQForm d n).switchVec x (finSumFinEquiv (Sum.inr i))) = _
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  obtain ⟨hzl, hzr⟩ := chainedLQForm_switchVec d n x i
  rw [hzl, hzr]
  ring

/-- The Chained LQ objective is $C^d$ abs-smooth for all `1 ≤ d` and `n : ℕ`. -/
theorem isAbsSmooth_chainedLQFun {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    IsAbsSmooth d (chainedLQFun n) := by
  rw [← funext (chainedLQForm_eval d n)]
  exact (chainedLQForm d n).isAbsSmooth hd

/-- Closed-form incremental abs-linearization `\Delta f(x̄; Δx)` of Chained LQ
(lines 1458–1461). -/
@[nolint defsWithUnderscore]
noncomputable def chainedLQAbsLinearize (n : ℕ) (xBar dx : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin (n - 1),
    let i₀ : Fin n := ⟨i.1, by omega⟩
    let i₁ : Fin n := ⟨i.1 + 1, by omega⟩
    (-dx i₀ - dx i₁ + xBar i₀ * dx i₀ + xBar i₁ * dx i₁ +
      (1 / 2 : ℝ) *
        |xBar i₀ ^ 2 + xBar i₁ ^ 2 - 1 + 2 * xBar i₀ * dx i₀ + 2 * xBar i₁ * dx i₁| -
      (1 / 2 : ℝ) * |xBar i₀ ^ 2 + xBar i₁ ^ 2 - 1|)

/-- For every base point `xBar`, the Chained LQ abs-linearization
`dx ↦ chainedLQAbsLinearize n xBar dx` is globally convex on `ℝ^n`
(Section 4.2.2, line 1462). -/
theorem convexOn_chainedLQAbsLinearize (n : ℕ) (xBar : EuclideanSpace ℝ (Fin n)) :
    ConvexOn ℝ Set.univ (chainedLQAbsLinearize n xBar) := by
  suffices h : ∀ s : Finset (Fin (n - 1)),
      ConvexOn ℝ Set.univ (fun dx : EuclideanSpace ℝ (Fin n) ↦
        ∑ i ∈ s,
          let i₀ : Fin n := ⟨i.1, by omega⟩
          let i₁ : Fin n := ⟨i.1 + 1, by omega⟩
          (-dx i₀ - dx i₁ + xBar i₀ * dx i₀ + xBar i₁ * dx i₁ +
            (1 / 2 : ℝ) *
              |xBar i₀ ^ 2 + xBar i₁ ^ 2 - 1 + 2 * xBar i₀ * dx i₀ + 2 * xBar i₁ * dx i₁| -
            (1 / 2 : ℝ) * |xBar i₀ ^ 2 + xBar i₁ ^ 2 - 1|)) from
    h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
      simpa using (convexOn_const (0 : ℝ) convex_univ :
        ConvexOn ℝ Set.univ (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ)))
  | insert i s hi ih =>
      have hsplit :
          (fun dx : EuclideanSpace ℝ (Fin n) ↦
            ∑ j ∈ insert i s,
              let j₀ : Fin n := ⟨j.1, by omega⟩
              let j₁ : Fin n := ⟨j.1 + 1, by omega⟩
              (-dx j₀ - dx j₁ + xBar j₀ * dx j₀ + xBar j₁ * dx j₁ +
                (1 / 2 : ℝ) *
                  |xBar j₀ ^ 2 + xBar j₁ ^ 2 - 1 + 2 * xBar j₀ * dx j₀ + 2 * xBar j₁ * dx j₁| -
                (1 / 2 : ℝ) * |xBar j₀ ^ 2 + xBar j₁ ^ 2 - 1|)) =
          (fun dx : EuclideanSpace ℝ (Fin n) ↦
            let i₀ : Fin n := ⟨i.1, by omega⟩
            let i₁ : Fin n := ⟨i.1 + 1, by omega⟩
            (-dx i₀ - dx i₁ + xBar i₀ * dx i₀ + xBar i₁ * dx i₁ +
              (1 / 2 : ℝ) *
                |xBar i₀ ^ 2 + xBar i₁ ^ 2 - 1 + 2 * xBar i₀ * dx i₀ + 2 * xBar i₁ * dx i₁| -
              (1 / 2 : ℝ) * |xBar i₀ ^ 2 + xBar i₁ ^ 2 - 1|)) +
          (fun dx : EuclideanSpace ℝ (Fin n) ↦
            ∑ j ∈ s,
              let j₀ : Fin n := ⟨j.1, by omega⟩
              let j₁ : Fin n := ⟨j.1 + 1, by omega⟩
              (-dx j₀ - dx j₁ + xBar j₀ * dx j₀ + xBar j₁ * dx j₁ +
                (1 / 2 : ℝ) *
                  |xBar j₀ ^ 2 + xBar j₁ ^ 2 - 1 + 2 * xBar j₀ * dx j₀ + 2 * xBar j₁ * dx j₁| -
                (1 / 2 : ℝ) * |xBar j₀ ^ 2 + xBar j₁ ^ 2 - 1|)) := by
        ext dx
        exact Finset.sum_insert hi
      rw [hsplit]
      refine ConvexOn.add ?_ ih
      let i₀ : Fin n := ⟨i.1, by omega⟩
      let i₁ : Fin n := ⟨i.1 + 1, by omega⟩
      let aLin : EuclideanSpace ℝ (Fin n) :=
        (-1 + xBar i₀) • EuclideanSpace.single i₀ 1 +
          (-1 + xBar i₁) • EuclideanSpace.single i₁ 1
      let cLin : ℝ := -((1 / 2 : ℝ) * |xBar i₀ ^ 2 + xBar i₁ ^ 2 - 1|)
      let aAbs : EuclideanSpace ℝ (Fin n) :=
        (2 * xBar i₀) • EuclideanSpace.single i₀ 1 +
          (2 * xBar i₁) • EuclideanSpace.single i₁ 1
      let cAbs : ℝ := xBar i₀ ^ 2 + xBar i₁ ^ 2 - 1
      have hterm :
          (fun dx : EuclideanSpace ℝ (Fin n) ↦
            (-dx i₀ - dx i₁ + xBar i₀ * dx i₀ + xBar i₁ * dx i₁ +
              (1 / 2 : ℝ) *
                |xBar i₀ ^ 2 + xBar i₁ ^ 2 - 1 + 2 * xBar i₀ * dx i₀ + 2 * xBar i₁ * dx i₁| -
              (1 / 2 : ℝ) * |xBar i₀ ^ 2 + xBar i₁ ^ 2 - 1|)) =
          (fun dx ↦ inner ℝ aLin dx + cLin) +
            (1 / 2 : ℝ) • (fun dx ↦ |inner ℝ aAbs dx + cAbs|) := by
        ext dx
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, aLin, aAbs,
          inner_add_left, inner_smul_left, EuclideanSpace.inner_single_left,
          RCLike.conj_to_real, one_mul]
        dsimp only [i₀, i₁, cLin, cAbs]
        ring_nf
      rw [hterm]
      exact (convexOn_affine aLin cLin).add ((convexOn_abs_affine aAbs cAbs).smul (by norm_num))

/-- The incremental abs-linearization of `chainedLQForm d n` equals `chainedLQAbsLinearize n`
(Section 4.2.2, lines 1458–1461). -/
theorem chainedLQForm_absLinearize (d n : ℕ) (xBar dx : EuclideanSpace ℝ (Fin n)) :
    (chainedLQForm d n).absLinearize xBar dx = chainedLQAbsLinearize n xBar dx := by
  let s := (n - 1) + (n - 1)
  let zBar := (chainedLQForm d n).switchVec xBar
  let p₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin s) × EuclideanSpace ℝ (Fin s) :=
    (xBar, zBar, euclidAbs zBar)
  let e : Fin s → EuclideanSpace ℝ (Fin s) := fun k ↦
    WithLp.toLp 2 (fun j : Fin s ↦ if j = k then (1 : ℝ) else 0)
  let dc : Fin s →
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin s) × EuclideanSpace ℝ (Fin s)) →L[ℝ] ℝ :=
    fun k ↦ Sum.elim
      (fun i : Fin (n - 1) ↦
        let cx0 := (EuclideanSpace.proj (𝕜 := ℝ) (⟨i.1, by omega⟩ : Fin n)).comp
          (ContinuousLinearMap.fst ℝ _ _)
        let cx1 := (EuclideanSpace.proj (𝕜 := ℝ) (⟨i.1 + 1, by omega⟩ : Fin n)).comp
          (ContinuousLinearMap.fst ℝ _ _)
        (((2 : ℕ) • cx0 p₀ ^ (2 - 1)) • cx0) +
          (((2 : ℕ) • cx1 p₀ ^ (2 - 1)) • cx1))
      (fun i : Fin (n - 1) ↦
        (EuclideanSpace.proj (𝕜 := ℝ) (finSumFinEquiv (Sum.inl i))).comp
          ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))
      (finSumFinEquiv.symm k)
  let Df : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin s) × EuclideanSpace ℝ (Fin s)) →L[ℝ]
      EuclideanSpace ℝ (Fin s) :=
    ∑ k : Fin s, (dc k).smulRight (e k)
  have hF : HasFDerivAt (chainedLQForm d n).switchFun Df p₀ := by
    have hsw : (chainedLQForm d n).switchFun =
        fun p ↦ ∑ k : Fin s,
          (Sum.elim
            (fun i : Fin (n - 1) ↦
              p.1 ⟨i.1, by omega⟩ ^ 2 + p.1 ⟨i.1 + 1, by omega⟩ ^ 2 - 1)
            (fun i : Fin (n - 1) ↦ p.2.2 (finSumFinEquiv (Sum.inl i)))
            (finSumFinEquiv.symm k)) • e k := by
      ext p j
      have hsmul : ∀ k : Fin s,
          ((Sum.elim
            (fun i : Fin (n - 1) ↦
              p.1 ⟨i.1, by omega⟩ ^ 2 + p.1 ⟨i.1 + 1, by omega⟩ ^ 2 - 1)
            (fun i : Fin (n - 1) ↦ p.2.2 (finSumFinEquiv (Sum.inl i)))
            (finSumFinEquiv.symm k)) • e k) =
          WithLp.toLp 2 (fun l : Fin s ↦ if l = k then
            Sum.elim
              (fun i : Fin (n - 1) ↦
                p.1 ⟨i.1, by omega⟩ ^ 2 + p.1 ⟨i.1 + 1, by omega⟩ ^ 2 - 1)
              (fun i : Fin (n - 1) ↦ p.2.2 (finSumFinEquiv (Sum.inl i)))
              (finSumFinEquiv.symm k) else 0) := by
        intro k
        ext l
        simp only [e, PiLp.smul_apply, smul_eq_mul]
        split_ifs <;> ring
      simp_rw [hsmul]
      exact (sum_ite_ofLp_apply _ j).symm
    rw [hsw]
    refine HasFDerivAt.fun_sum fun k _ ↦ ?_
    rcases hk : finSumFinEquiv.symm k with i | i
    · have hdc : dc k =
          (((2 : ℕ) • (xBar ⟨i.1, by omega⟩) ^ (2 - 1)) •
            ((EuclideanSpace.proj (𝕜 := ℝ) (⟨i.1, by omega⟩ : Fin n)).comp
              (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n))
                (EuclideanSpace ℝ (Fin s) × EuclideanSpace ℝ (Fin s))))) +
          (((2 : ℕ) • (xBar ⟨i.1 + 1, by omega⟩) ^ (2 - 1)) •
            ((EuclideanSpace.proj (𝕜 := ℝ) (⟨i.1 + 1, by omega⟩ : Fin n)).comp
              (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n))
                (EuclideanSpace ℝ (Fin s) × EuclideanSpace ℝ (Fin s))))) := by
        simp [dc, hk, p₀]
      simp only [Sum.elim_inl]
      rw [hdc]
      have hx0 : HasFDerivAt
          (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin s) × EuclideanSpace ℝ (Fin s) ↦
            p.1 ⟨i.1, by omega⟩)
          ((EuclideanSpace.proj (𝕜 := ℝ) (⟨i.1, by omega⟩ : Fin n)).comp
            (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n))
              (EuclideanSpace ℝ (Fin s) × EuclideanSpace ℝ (Fin s)))) p₀ :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (⟨i.1, by omega⟩ : Fin n)).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n))
            (EuclideanSpace ℝ (Fin s) × EuclideanSpace ℝ (Fin s)))).hasFDerivAt
      have hx1 : HasFDerivAt
          (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin s) × EuclideanSpace ℝ (Fin s) ↦
            p.1 ⟨i.1 + 1, by omega⟩)
          ((EuclideanSpace.proj (𝕜 := ℝ) (⟨i.1 + 1, by omega⟩ : Fin n)).comp
            (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n))
              (EuclideanSpace ℝ (Fin s) × EuclideanSpace ℝ (Fin s)))) p₀ :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (⟨i.1 + 1, by omega⟩ : Fin n)).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n))
            (EuclideanSpace ℝ (Fin s) × EuclideanSpace ℝ (Fin s)))).hasFDerivAt
      exact (((hx0.pow 2).add (hx1.pow 2)).sub_const 1).smul_const (e k)
    · have hdc : dc k =
          (EuclideanSpace.proj (𝕜 := ℝ) (finSumFinEquiv (Sum.inl i))).comp
            ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin s))
              (EuclideanSpace ℝ (Fin (n - 1 + (n - 1))))).comp
              (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n))
                (EuclideanSpace ℝ (Fin s) × EuclideanSpace ℝ (Fin (n - 1 + (n - 1)))))) := by
        dsimp only [dc]; rw [hk]; rfl
      simp only [Sum.elim_inr]
      rw [hdc]
      exact ((EuclideanSpace.proj (𝕜 := ℝ) (finSumFinEquiv (Sum.inl i))).comp
        ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin s))
          (EuclideanSpace ℝ (Fin (n - 1 + (n - 1))))).comp
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n))
            (EuclideanSpace ℝ (Fin s) ×
              EuclideanSpace ℝ (Fin (n - 1 + (n - 1))))))).hasFDerivAt.smul_const
        (e k)
  let zLin := ((chainedLQForm d n).absLinearizeForm xBar).switchVec dx
  have hsub := (chainedLQForm d n).absLinearizeForm_switchVec_sub_eq_fderiv xBar dx
  rw [hF.fderiv, ← (chainedLQForm d n).switchVec_eq xBar] at hsub
  have hDf_apply : ∀ (dir : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin s) ×
      EuclideanSpace ℝ (Fin s)) (j : Fin s),
      Df dir j = dc j dir := by
    intro dir j
    simp only [Df, sum_apply, ContinuousLinearMap.smulRight_apply]
    have hsmul : ∀ k : Fin s,
        (dc k dir • e k) = WithLp.toLp 2 (fun l : Fin s ↦ if l = k then dc k dir else 0) := by
      intro k
      ext l
      simp only [e, PiLp.smul_apply, smul_eq_mul]
      split_ifs <;> ring
    simp_rw [hsmul]
    exact sum_ite_ofLp_apply (fun k ↦ dc k dir) j
  have hzLin : ∀ i : Fin (n - 1),
      zLin (finSumFinEquiv (Sum.inl i)) =
        xBar ⟨i.1, by omega⟩ ^ 2 + xBar ⟨i.1 + 1, by omega⟩ ^ 2 - 1 +
          2 * xBar ⟨i.1, by omega⟩ * dx ⟨i.1, by omega⟩ +
          2 * xBar ⟨i.1 + 1, by omega⟩ * dx ⟨i.1 + 1, by omega⟩ ∧
      zLin (finSumFinEquiv (Sum.inr i)) =
        |xBar ⟨i.1, by omega⟩ ^ 2 + xBar ⟨i.1 + 1, by omega⟩ ^ 2 - 1 +
          2 * xBar ⟨i.1, by omega⟩ * dx ⟨i.1, by omega⟩ +
          2 * xBar ⟨i.1 + 1, by omega⟩ * dx ⟨i.1 + 1, by omega⟩| := by
    intro i
    have hl0 := congrFun (congrArg WithLp.ofLp hsub) (finSumFinEquiv (Sum.inl i))
    change ((chainedLQForm d n).absLinearizeForm xBar).switchVec dx (finSumFinEquiv (Sum.inl i)) =
      ((chainedLQForm d n).switchVec xBar) (finSumFinEquiv (Sum.inl i)) +
        Df (dx, zLin - zBar, euclidAbs zLin - euclidAbs zBar) (finSumFinEquiv (Sum.inl i)) at hl0
    rw [(chainedLQForm_switchVec d n xBar i).1, hDf_apply] at hl0
    simp only [dc, Equiv.symm_apply_apply, Sum.elim_inl, add_apply, smul_apply,
      ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_fst',
      smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one, p₀] at hl0
    change zLin (finSumFinEquiv (Sum.inl i)) =
      xBar ⟨i.1, by omega⟩ ^ 2 + xBar ⟨i.1 + 1, by omega⟩ ^ 2 - 1 +
        (2 * xBar ⟨i.1, by omega⟩ * dx ⟨i.1, by omega⟩ +
          2 * xBar ⟨i.1 + 1, by omega⟩ * dx ⟨i.1 + 1, by omega⟩) at hl0
    have hl : zLin (finSumFinEquiv (Sum.inl i)) =
        xBar ⟨i.1, by omega⟩ ^ 2 + xBar ⟨i.1 + 1, by omega⟩ ^ 2 - 1 +
          2 * xBar ⟨i.1, by omega⟩ * dx ⟨i.1, by omega⟩ +
          2 * xBar ⟨i.1 + 1, by omega⟩ * dx ⟨i.1 + 1, by omega⟩ := by
      linarith
    have hr0 := congrFun (congrArg WithLp.ofLp hsub) (finSumFinEquiv (Sum.inr i))
    rw [PiLp.add_apply] at hr0
    change ((chainedLQForm d n).absLinearizeForm xBar).switchVec dx (finSumFinEquiv (Sum.inr i)) =
      ((chainedLQForm d n).switchVec xBar) (finSumFinEquiv (Sum.inr i)) +
        Df (dx, zLin - zBar, euclidAbs zLin - euclidAbs zBar) (finSumFinEquiv (Sum.inr i)) at hr0
    rw [(chainedLQForm_switchVec d n xBar i).2, hDf_apply] at hr0
    simp only [dc, Equiv.symm_apply_apply, Sum.elim_inr, ContinuousLinearMap.coe_comp,
      Function.comp_apply, ContinuousLinearMap.coe_snd'] at hr0
    change zLin (finSumFinEquiv (Sum.inr i)) =
      |xBar ⟨i.1, by omega⟩ ^ 2 + xBar ⟨i.1 + 1, by omega⟩ ^ 2 - 1| +
        (|zLin (finSumFinEquiv (Sum.inl i))| -
          |((chainedLQForm d n).switchVec xBar) (finSumFinEquiv (Sum.inl i))|) at hr0
    rw [(chainedLQForm_switchVec d n xBar i).1, hl] at hr0
    exact ⟨hl, by linarith⟩
  let Dg : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin s)) →L[ℝ] ℝ :=
    ∑ i : Fin (n - 1),
      (1 / 2 : ℝ) •
        ((-2 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) (⟨i.1, by omega⟩ : Fin n)).comp
            (ContinuousLinearMap.fst ℝ _ _)) +
          ((-2 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) (⟨i.1 + 1, by omega⟩ : Fin n)).comp
              (ContinuousLinearMap.fst ℝ _ _)) +
            (((EuclideanSpace.proj (𝕜 := ℝ) (finSumFinEquiv (Sum.inl i))).comp
                (ContinuousLinearMap.snd ℝ _ _)) +
              ((EuclideanSpace.proj (𝕜 := ℝ) (finSumFinEquiv (Sum.inr i))).comp
                (ContinuousLinearMap.snd ℝ _ _)))))
  have hG : HasFDerivAt (chainedLQForm d n).outFun Dg (xBar, zBar) := by
    have hout : (chainedLQForm d n).outFun = Dg := by
      ext q
      simp only [chainedLQForm, Dg, sum_apply, smul_apply, add_apply,
        ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change 1 / 2 * (-2 * q.1 ⟨i.1, by omega⟩ - 2 * q.1 ⟨i.1 + 1, by omega⟩ +
          q.2 (finSumFinEquiv (Sum.inl i)) + q.2 (finSumFinEquiv (Sum.inr i))) =
        1 / 2 * (-2 * q.1 ⟨i.1, by omega⟩ + (-2 * q.1 ⟨i.1 + 1, by omega⟩ +
          (q.2 (finSumFinEquiv (Sum.inl i)) + q.2 (finSumFinEquiv (Sum.inr i)))))
      ring
    rw [hout]
    exact Dg.hasFDerivAt
  rw [(chainedLQForm d n).absLinearize_eq_fderiv_outFun xBar dx, hG.fderiv]
  change Dg (dx, zLin - zBar) = chainedLQAbsLinearize n xBar dx
  simp only [Dg, chainedLQAbsLinearize, sum_apply, smul_apply, add_apply,
    ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  obtain ⟨hb0, hb1⟩ := chainedLQForm_switchVec d n xBar i
  obtain ⟨hl, hr⟩ := hzLin i
  change 1 / 2 * (-2 * dx ⟨i.1, by omega⟩ + (-2 * dx ⟨i.1 + 1, by omega⟩ +
      ((zLin (finSumFinEquiv (Sum.inl i)) - (chainedLQForm d n).switchVec xBar
        (finSumFinEquiv (Sum.inl i))) +
      (zLin (finSumFinEquiv (Sum.inr i)) - (chainedLQForm d n).switchVec xBar
        (finSumFinEquiv (Sum.inr i)))))) = _
  rw [hb0, hb1, hl, hr]
  ring

/-- Global convexity of `(chainedLQForm d n).absLinearize xBar` on `ℝ^n` (Section 4.2.2,
line 1462). -/
theorem convexOn_chainedLQForm_absLinearize (d n : ℕ) (xBar : EuclideanSpace ℝ (Fin n)) :
    ConvexOn ℝ Set.univ ((chainedLQForm d n).absLinearize xBar) := by
  rw [funext (chainedLQForm_absLinearize d n xBar)]
  exact convexOn_chainedLQAbsLinearize n xBar

end ChainedLQ

end Papers.arxiv_2303_09881
