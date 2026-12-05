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

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Cheon Comparison and Maximum-Index Primitives

This module formalizes the homomorphic-encryption-compatible comparison and maximum-index
approximation primitives of Cheon, Kim, and Kim (2019) used for approximate low-index extraction
and comparison:

- Goldschmidt multiplicative inversion (`goldschmidtInv`), with exact algebraic remainder identity
  and positive-domain error bounds;
- distinct-coordinate vectors (`DistinctCoords`), unique argmax extraction (`maxidx`), standard
  basis indicator vectors (`stdBasis`), and exact comparison (`compExact`) with the limit theorem
  `tendsto_compRatio`;
- iterative comparison (`compApprox` via `compStep`) and maximum-index indicator (`maxIdxApprox`
  via `maxIdxInit` and `maxIdxStep`);
- direct proofs under standard Lean axioms of the repaired parameter-selection error bounds
  `compApprox_error_bound` and `maxIdxApprox_error_bound`.
-/

namespace Papers.arxiv_2307_01923

public section

noncomputable section

/-! ### Goldschmidt Multiplicative Inverse -/

/-- One iteration step `(a, b) ↦ (a * (1 + b ^ 2), b ^ 2)` of Goldschmidt's multiplicative
inverse iteration. -/
def goldschmidtStep (p : ℝ × ℝ) : ℝ × ℝ := (p.1 * (1 + p.2 ^ 2), p.2 ^ 2)

theorem goldschmidtStep_def :
    goldschmidtStep = fun p : ℝ × ℝ ↦ (p.1 * (1 + p.2 ^ 2), p.2 ^ 2) := by rfl

@[simp] theorem goldschmidtStep_apply (p : ℝ × ℝ) :
    goldschmidtStep p = (p.1 * (1 + p.2 ^ 2), p.2 ^ 2) := by rfl

/-- Goldschmidt multiplicative inverse approximation obtained by iterating `goldschmidtStep`
starting from `(2 - x, 1 - x)` and returning the first coordinate. -/
def goldschmidtInv (x : ℝ) (d : ℕ) : ℝ :=
  (Nat.iterate goldschmidtStep d (2 - x, 1 - x)).1

theorem goldschmidtInv_def :
    goldschmidtInv = fun x d ↦ (Nat.iterate goldschmidtStep d (2 - x, 1 - x)).1 := by rfl

@[simp] theorem goldschmidtInv_zero (x : ℝ) : goldschmidtInv x 0 = 2 - x := by rfl

private theorem goldschmidtStep_iterate_spec (x : ℝ) (d : ℕ) :
    x * (Nat.iterate goldschmidtStep d (2 - x, 1 - x)).1 = 1 - (1 - x) ^ (2 ^ (d + 1)) ∧
      (Nat.iterate goldschmidtStep d (2 - x, 1 - x)).2 = (1 - x) ^ (2 ^ d) := by
  induction d with
  | zero => simp [pow_zero]; ring
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with ⟨ih1, ih2⟩
    have hpow : ((1 - x) ^ (2 ^ d)) ^ 2 = (1 - x) ^ (2 ^ (d + 1)) := by
      rw [← pow_mul, ← pow_succ]
    have hpow2 : ((1 - x) ^ (2 ^ (d + 1))) ^ 2 = (1 - x) ^ (2 ^ (d + 1 + 1)) := by
      rw [← pow_mul, ← pow_succ]
    simp only [goldschmidtStep_apply]
    refine ⟨?_, by rw [ih2, hpow]⟩
    rw [ih2, hpow, ← mul_assoc, ih1, ← hpow2]; ring

/-- Exact remainder identity for Goldschmidt inversion: `x * goldschmidtInv x d` equals
`1 - (1 - x) ^ (2 ^ (d + 1))` for all real `x`. -/
theorem goldschmidtInv_mul_eq (x : ℝ) (d : ℕ) :
    x * goldschmidtInv x d = 1 - (1 - x) ^ (2 ^ (d + 1)) :=
  (goldschmidtStep_iterate_spec x d).1

/-- Exact inversion error identity `1 - x * goldschmidtInv x d = (1 - x) ^ (2 ^ (d + 1))`. -/
theorem goldschmidtInv_error_eq (x : ℝ) (d : ℕ) :
    1 - x * goldschmidtInv x d = (1 - x) ^ (2 ^ (d + 1)) := by
  rw [goldschmidtInv_mul_eq]; ring

/-- The inversion error `1 - x * goldschmidtInv x d` is always nonnegative. -/
theorem goldschmidtInv_error_nonneg (x : ℝ) (d : ℕ) : 0 ≤ 1 - x * goldschmidtInv x d := by
  rw [goldschmidtInv_error_eq, pow_succ, pow_mul]; exact sq_nonneg _

/-- Upper bound `1 - x * goldschmidtInv x d ≤ (1 - x) ^ (2 ^ (d + 1))`. -/
theorem goldschmidtInv_error_le (x : ℝ) (d : ℕ) :
    1 - x * goldschmidtInv x d ≤ (1 - x) ^ (2 ^ (d + 1)) :=
  le_of_eq (goldschmidtInv_error_eq x d)

/-- On the open interval `(0, 2)`, the Goldschmidt inversion error is strictly less than `1`. -/
theorem goldschmidtInv_error_lt_one {x : ℝ} (hx0 : 0 < x) (hx2 : x < 2) (d : ℕ) :
    1 - x * goldschmidtInv x d < 1 := by
  rw [goldschmidtInv_error_eq]
  have habs : |1 - x| < 1 := abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
  calc
    (1 - x) ^ (2 ^ (d + 1)) ≤ |(1 - x) ^ (2 ^ (d + 1))| := le_abs_self _
    _ = |1 - x| ^ (2 ^ (d + 1)) := abs_pow _ _
    _ < 1 ^ (2 ^ (d + 1)) := pow_lt_pow_left₀ habs (abs_nonneg _) (by positivity)
    _ = 1 := one_pow _

/-- On `(0, 2)`, `goldschmidtInv x d` is strictly positive. -/
theorem goldschmidtInv_pos {x : ℝ} (hx0 : 0 < x) (hx2 : x < 2) (d : ℕ) :
    0 < goldschmidtInv x d :=
  pos_of_mul_pos_right (by linarith [goldschmidtInv_error_lt_one hx0 hx2 d]) hx0.le

/-- For every real `x` and `d`, `x * goldschmidtInv x d ≤ 1`. -/
theorem mul_goldschmidtInv_le_one (x : ℝ) (d : ℕ) : x * goldschmidtInv x d ≤ 1 := by
  linarith [goldschmidtInv_error_nonneg x d]

/-- On `(0, 2)`, `x * goldschmidtInv x d` lies in `(0, 1]`. -/
theorem mul_goldschmidtInv_mem_Ioc {x : ℝ} (hx0 : 0 < x) (hx2 : x < 2) (d : ℕ) :
    x * goldschmidtInv x d ∈ Set.Ioc 0 1 :=
  ⟨by linarith [goldschmidtInv_error_lt_one hx0 hx2 d], mul_goldschmidtInv_le_one x d⟩

/-- For positive `x`, `goldschmidtInv x d ≤ x⁻¹`. -/
theorem goldschmidtInv_le_inv {x : ℝ} (hx0 : 0 < x) (d : ℕ) : goldschmidtInv x d ≤ x⁻¹ := by
  rw [inv_eq_one_div, le_div_iff₀ hx0, mul_comm]; exact mul_goldschmidtInv_le_one x d

/-! ### Distinct-Coordinate Vectors, Argmax, Basis Vectors, and Exact Comparison -/

/-- A real vector has pairwise distinct coordinates. -/
def DistinctCoords {n : ℕ} (v : Fin n → ℝ) : Prop := Function.Injective v

theorem distinctCoords_def {n : ℕ} (v : Fin n → ℝ) :
    DistinctCoords v ↔ Function.Injective v := by rfl

@[simp] theorem distinctCoords_iff {n : ℕ} (v : Fin n → ℝ) :
    DistinctCoords v ↔ Function.Injective v := by rfl

/-- An index achieving the maximum coordinate of `v : Fin n → ℝ` (unique when `v` has
distinct coordinates). -/
def maxidx {n : ℕ} [NeZero n] (v : Fin n → ℝ) : Fin n :=
  (Finset.exists_max_image (Finset.univ : Finset (Fin n)) v Finset.univ_nonempty).choose

theorem maxidx_def {n : ℕ} [NeZero n] :
    (maxidx : (Fin n → ℝ) → Fin n) =
      fun v ↦ (Finset.exists_max_image Finset.univ v Finset.univ_nonempty).choose := by rfl

/-- Every coordinate of `v` is at most `v (maxidx v)`. -/
theorem le_maxidx {n : ℕ} [NeZero n] (v : Fin n → ℝ) (j : Fin n) : v j ≤ v (maxidx v) :=
  (Finset.exists_max_image (Finset.univ : Finset (Fin n)) v
    Finset.univ_nonempty).choose_spec.2 j (Finset.mem_univ j)

/-- For a vector with distinct coordinates, `v (maxidx v)` strictly exceeds every other
coordinate. -/
theorem maxidx_spec {n : ℕ} [NeZero n] {v : Fin n → ℝ} (hv : DistinctCoords v)
    {j : Fin n} (hj : j ≠ maxidx v) : v j < v (maxidx v) :=
  lt_of_le_of_ne (le_maxidx v j) fun h ↦ hj (hv h)

/-- If coordinate `k` strictly exceeds all other coordinates, then `maxidx v = k`. -/
theorem eq_maxidx_of_forall_lt {n : ℕ} [NeZero n] {v : Fin n → ℝ} {k : Fin n}
    (hk : ∀ j ≠ k, v j < v k) : maxidx v = k := by
  by_contra hne; exact not_lt_of_ge (le_maxidx v k) (hk (maxidx v) hne)

/-- The `k`-th standard basis vector `e_k` in `ℝ ^ n`. -/
def stdBasis {n : ℕ} (k : Fin n) : Fin n → ℝ := fun i ↦ if i = k then 1 else 0

theorem stdBasis_def {n : ℕ} (k : Fin n) :
    stdBasis k = fun i ↦ if i = k then 1 else 0 := by rfl

@[simp] theorem stdBasis_apply {n : ℕ} (k i : Fin n) :
    stdBasis k i = if i = k then 1 else 0 := by rfl

theorem stdBasis_self {n : ℕ} (k : Fin n) : stdBasis k k = 1 := by simp

theorem stdBasis_ne {n : ℕ} {k i : Fin n} (h : i ≠ k) : stdBasis k i = 0 := by simp [h]

/-- Exact real comparison function returning `1` for `b < a`, `1 / 2` for `a = b`, and `0` for
`a < b`. -/
def compExact (a b : ℝ) : ℝ := if b < a then 1 else if a = b then 1 / 2 else 0

theorem compExact_def :
    compExact = fun a b ↦ if b < a then 1 else if a = b then 1 / 2 else 0 := by rfl

@[simp] theorem compExact_apply (a b : ℝ) :
    compExact a b = if b < a then 1 else if a = b then 1 / 2 else 0 := by rfl

theorem compExact_of_lt {a b : ℝ} (h : b < a) : compExact a b = 1 := by simp [h]

theorem compExact_self (a : ℝ) : compExact a a = 1 / 2 := by simp

theorem compExact_of_gt {a b : ℝ} (h : a < b) : compExact a b = 0 := by
  simp [not_lt.2 h.le, h.ne]

/-- Symmetry identity `compExact a b + compExact b a = 1`. -/
theorem compExact_symm_add (a b : ℝ) : compExact a b + compExact b a = 1 := by
  rcases lt_trichotomy a b with h | rfl | h
  · rw [compExact_of_gt h, compExact_of_lt h, zero_add]
  · rw [compExact_self]; norm_num
  · rw [compExact_of_lt h, compExact_of_gt h, add_zero]

/-- For positive `a, b > 0`, the ratio `a ^ k / (a ^ k + b ^ k)` converges to `compExact a b`
as `k → ∞`. -/
theorem tendsto_compRatio {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Filter.Tendsto (fun k : ℕ ↦ a ^ k / (a ^ k + b ^ k)) Filter.atTop
      (nhds (compExact a b)) := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · rw [compExact_of_gt hlt]
    have hlim : Filter.Tendsto (fun k : ℕ ↦ (a / b) ^ k) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg ha.le hb.le) ((div_lt_one hb).2 hlt)
    have heq : (fun k : ℕ ↦ a ^ k / (a ^ k + b ^ k)) =
        fun k : ℕ ↦ (a / b) ^ k / ((a / b) ^ k + 1) := by
      ext k; have hbk : b ^ k ≠ 0 := (pow_pos hb k).ne'
      have hden : a ^ k + b ^ k ≠ 0 := (add_pos (pow_pos ha k) (pow_pos hb k)).ne'
      rw [div_pow]; field_simp [hbk, hden]
    rw [heq]
    simpa [Pi.div_def] using
      Filter.Tendsto.div hlim (hlim.add tendsto_const_nhds) (by norm_num : (0 : ℝ) + 1 ≠ 0)
  · rw [compExact_self]
    have heq : (fun k : ℕ ↦ a ^ k / (a ^ k + a ^ k)) = fun _ : ℕ ↦ (1 / 2 : ℝ) := by
      ext k; have hak : a ^ k ≠ 0 := (pow_pos ha k).ne'; field_simp [hak]; ring
    rw [heq]; exact tendsto_const_nhds
  · rw [compExact_of_lt hgt]
    have hlim : Filter.Tendsto (fun k : ℕ ↦ (b / a) ^ k) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hb.le ha.le) ((div_lt_one ha).2 hgt)
    have heq : (fun k : ℕ ↦ a ^ k / (a ^ k + b ^ k)) =
        fun k : ℕ ↦ 1 / (1 + (b / a) ^ k) := by
      ext k; have hak : a ^ k ≠ 0 := (pow_pos ha k).ne'
      have hden : a ^ k + b ^ k ≠ 0 := (add_pos (pow_pos ha k) (pow_pos hb k)).ne'
      rw [div_pow]; field_simp [hak, hden]
    rw [heq]
    simpa [Pi.div_def] using Filter.Tendsto.div (tendsto_const_nhds (x := (1 : ℝ)))
      (tendsto_const_nhds.add hlim) (by norm_num : (1 : ℝ) + 0 ≠ 0)

/-! ### Iterative Approximate Comparison (`Comp`) and Maximum Index (`MaxIdx`) -/

/-- One iteration step of the approximate comparison algorithm, updating `a` using
Goldschmidt inversion on `a ^ m + (1 - a) ^ m`. -/
def compStep (d m : ℕ) (a : ℝ) : ℝ :=
  let b := 1 - a
  a ^ m * goldschmidtInv (a ^ m + b ^ m) d

theorem compStep_def (d m : ℕ) :
    compStep d m = fun a ↦ a ^ m * goldschmidtInv (a ^ m + (1 - a) ^ m) d := by rfl

@[simp] theorem compStep_apply (d m : ℕ) (a : ℝ) :
    compStep d m a = a ^ m * goldschmidtInv (a ^ m + (1 - a) ^ m) d := by rfl

/-- Approximate comparison circuit `Comp(a, b; d, d', m, t)`. -/
def compApprox (a b : ℝ) (d d' m t : ℕ) : ℝ :=
  let I₀ := goldschmidtInv ((a + b) / 2) d'
  let a₀ := a / 2 * I₀
  Nat.iterate (compStep d m) t a₀

theorem compApprox_def :
    compApprox = fun a b d d' m t ↦
      Nat.iterate (compStep d m) t (a / 2 * goldschmidtInv ((a + b) / 2) d') := by rfl

@[simp] theorem compApprox_apply (a b : ℝ) (d d' m t : ℕ) :
    compApprox a b d d' m t =
      Nat.iterate (compStep d m) t (a / 2 * goldschmidtInv ((a + b) / 2) d') := by rfl

/-- `compStep d m` maps `(0, 1)` into `(0, 1)` whenever `1 ≤ m`. -/
theorem compStep_mem_Ioo {d m : ℕ} (hm : 1 ≤ m) {a : ℝ} (ha : a ∈ Set.Ioo 0 1) :
    compStep d m a ∈ Set.Ioo 0 1 := by
  rcases ha with ⟨ha0, ha1⟩
  have hm_ne : m ≠ 0 := Nat.ne_of_gt hm
  have hb0 : 0 < 1 - a := sub_pos.2 ha1
  have ham : 0 < a ^ m := pow_pos ha0 m
  have hbm : 0 < (1 - a) ^ m := pow_pos hb0 m
  have ha_le : a ^ m ≤ a := pow_le_of_le_one ha0.le ha1.le hm_ne
  have hb_le : (1 - a) ^ m ≤ 1 - a := pow_le_of_le_one hb0.le (by linarith) hm_ne
  have hIpos : 0 < goldschmidtInv (a ^ m + (1 - a) ^ m) d :=
    goldschmidtInv_pos (add_pos ham hbm) (by linarith) d
  rw [compStep_apply]
  refine ⟨mul_pos ham hIpos, ?_⟩
  exact (mul_lt_mul_of_pos_right (lt_add_of_pos_right _ hbm) hIpos).trans_le
    (mul_goldschmidtInv_le_one _ d)

/-- `compApprox x y d d' m t` lies strictly in `(0, 1)` for positive `x, y` with `x + y < 4`
and `1 ≤ m`. -/
theorem compApprox_mem_Ioo_of_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x + y < 4)
    (d d' : ℕ) {m : ℕ} (hm : 1 ≤ m) (t : ℕ) :
    compApprox x y d d' m t ∈ Set.Ioo 0 1 := by
  rw [compApprox_apply]
  have hI0 : 0 < goldschmidtInv ((x + y) / 2) d' :=
    goldschmidtInv_pos (by linarith) (by linarith) d'
  have ha0 : x / 2 * goldschmidtInv ((x + y) / 2) d' ∈ Set.Ioo 0 1 :=
    ⟨mul_pos (by linarith) hI0,
      (mul_lt_mul_of_pos_right (by linarith) hI0).trans_le (mul_goldschmidtInv_le_one _ d')⟩
  induction t with
  | zero => simpa using ha0
  | succ t ih => rw [Function.iterate_succ_apply']; exact compStep_mem_Ioo hm ih

/-- `compApprox x y d d' m t` lies strictly in `(0, 1)` on `[1 / 2, 3 / 2)` for `1 ≤ m`. -/
theorem compApprox_mem_Ioo {x y : ℝ} (hx : x ∈ Set.Ico (1 / 2 : ℝ) (3 / 2))
    (hy : y ∈ Set.Ico (1 / 2 : ℝ) (3 / 2)) (d d' : ℕ) {m : ℕ} (hm : 1 ≤ m) (t : ℕ) :
    compApprox x y d d' m t ∈ Set.Ioo 0 1 :=
  compApprox_mem_Ioo_of_pos (by linarith [hx.1]) (by linarith [hy.1])
    (by linarith [hx.2, hy.2]) d d' hm t

/-- Initialization step of the approximate maximum-index algorithm `MaxIdx`. -/
def maxIdxInit {n : ℕ} (v : Fin n → ℝ) (d' : ℕ) : Fin n → ℝ :=
  let I₀ := goldschmidtInv (∑ j : Fin n, v j / (n : ℝ)) d'
  fun i ↦
    if (i : ℕ) < n - 1 then v i / (n : ℝ) * I₀
    else 1 - ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < n - 1),
      v j / (n : ℝ) * I₀

theorem maxIdxInit_def {n : ℕ} :
    (maxIdxInit : (Fin n → ℝ) → ℕ → Fin n → ℝ) = fun (v : Fin n → ℝ) (d' : ℕ) ↦
      let I₀ := goldschmidtInv (∑ j : Fin n, v j / (n : ℝ)) d'
      fun (i : Fin n) ↦
        if (i : ℕ) < n - 1 then v i / (n : ℝ) * I₀
        else 1 - ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < n - 1),
          v j / (n : ℝ) * I₀ := by rfl

@[simp] theorem maxIdxInit_apply {n : ℕ} (v : Fin n → ℝ) (d' : ℕ) (i : Fin n) :
    maxIdxInit v d' i =
      if (i : ℕ) < n - 1 then
        v i / (n : ℝ) * goldschmidtInv (∑ j : Fin n, v j / (n : ℝ)) d'
      else
        1 - ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < n - 1),
          v j / (n : ℝ) * goldschmidtInv (∑ j : Fin n, v j / (n : ℝ)) d' := by rfl

/-- One iterative power-normalization step of `MaxIdx`. -/
def maxIdxStep {n : ℕ} (d m : ℕ) (b : Fin n → ℝ) : Fin n → ℝ :=
  let I := goldschmidtInv (∑ j : Fin n, b j ^ m) d
  fun i ↦
    if (i : ℕ) < n - 1 then b i ^ m * I
    else 1 - ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < n - 1), b j ^ m * I

theorem maxIdxStep_def {n : ℕ} (d m : ℕ) :
    (maxIdxStep d m : (Fin n → ℝ) → Fin n → ℝ) = fun (b : Fin n → ℝ) ↦
      let I := goldschmidtInv (∑ j : Fin n, b j ^ m) d
      fun (i : Fin n) ↦
        if (i : ℕ) < n - 1 then b i ^ m * I
        else 1 - ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < n - 1),
          b j ^ m * I := by rfl

@[simp] theorem maxIdxStep_apply {n : ℕ} (d m : ℕ) (b : Fin n → ℝ) (i : Fin n) :
    maxIdxStep d m b i =
      if (i : ℕ) < n - 1 then b i ^ m * goldschmidtInv (∑ j : Fin n, b j ^ m) d
      else 1 - ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < n - 1),
        b j ^ m * goldschmidtInv (∑ j : Fin n, b j ^ m) d := by rfl

/-- Approximate maximum-index indicator algorithm `MaxIdx(v; d, d', m, t)`. -/
def maxIdxApprox {n : ℕ} (v : Fin n → ℝ) (d d' m t : ℕ) : Fin n → ℝ :=
  Nat.iterate (maxIdxStep d m) t (maxIdxInit v d')

theorem maxIdxApprox_def {n : ℕ} :
    (maxIdxApprox : (Fin n → ℝ) → ℕ → ℕ → ℕ → ℕ → Fin n → ℝ) =
      fun v d d' m t ↦ Nat.iterate (maxIdxStep d m) t (maxIdxInit v d') := by rfl

@[simp] theorem maxIdxApprox_apply {n : ℕ} (v : Fin n → ℝ) (d d' m t : ℕ) :
    maxIdxApprox v d d' m t = Nat.iterate (maxIdxStep d m) t (maxIdxInit v d') := by rfl

private def normalizeLast {n : ℕ} (f : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦
    if (i : ℕ) < n - 1 then f i
    else 1 - ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < n - 1), f j

private lemma finset_univ_insert_last {n : ℕ} [NeZero n] :
    ∃ (last : Fin n), (last : ℕ) = n - 1 ∧
      last ∉ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < n - 1) ∧
      Finset.univ = insert last (Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < n - 1)) := by
  refine ⟨⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) Nat.zero_lt_one⟩, rfl, ?_, ?_⟩
  · simp
  · ext j
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
    by_cases hj : (j : ℕ) < n - 1
    · exact Or.inr hj
    · left; apply Fin.ext; dsimp; have := j.isLt; omega

private lemma normalizeLast_sum {n : ℕ} [NeZero n] (f : Fin n → ℝ) :
    ∑ i : Fin n, normalizeLast f i = 1 := by
  rcases finset_univ_insert_last (n := n) with ⟨last, hval, hnot, huniv⟩
  rw [huniv, Finset.sum_insert hnot]
  have hS : ∑ i ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < n - 1), normalizeLast f i =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < n - 1), f j :=
    Finset.sum_congr rfl fun i hi ↦ by simp [normalizeLast, (Finset.mem_filter.1 hi).2]
  have hlast : normalizeLast f last =
      1 - ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < n - 1), f j := by
    simp [normalizeLast, hval]
  rw [hS, hlast]; ring

private lemma normalizeLast_eq_add {n : ℕ} [NeZero n] (f : Fin n → ℝ) (i : Fin n) :
    normalizeLast f i = f i + if (i : ℕ) = n - 1 then 1 - ∑ j : Fin n, f j else 0 := by
  rcases finset_univ_insert_last (n := n) with ⟨last, hval, hnot, huniv⟩
  by_cases hi : (i : ℕ) < n - 1
  · simp [normalizeLast, hi, ne_of_lt hi]
  · have heq : (i : ℕ) = n - 1 := by have := i.isLt; omega
    have hsum : ∑ j : Fin n, f j = f i +
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < n - 1), f j := by
      nth_rw 1 [huniv, Finset.sum_insert hnot, ← Fin.ext (heq.trans hval.symm)]
    have hlhs : normalizeLast f i =
        1 - ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < n - 1), f j := by
      simp [normalizeLast, hi]
    rw [hlhs, hsum]; simp [heq]; ring

private lemma normalizeLast_pos {n : ℕ} [NeZero n] {f : Fin n → ℝ} (hf0 : ∀ i, 0 < f i)
    (hf1 : ∑ i : Fin n, f i ≤ 1) (i : Fin n) : 0 < normalizeLast f i := by
  rw [normalizeLast_eq_add]; split_ifs <;> linarith [hf0 i]

/-- The coordinates of `maxIdxInit v d'` sum to `1` whenever `n ≠ 0`. -/
theorem maxIdxInit_sum_eq_one {n : ℕ} [NeZero n] (v : Fin n → ℝ) (d' : ℕ) :
    ∑ i : Fin n, maxIdxInit v d' i = 1 :=
  normalizeLast_sum _

/-- The coordinates of `maxIdxStep d m b` sum to `1` whenever `n ≠ 0`. -/
theorem maxIdxStep_sum_eq_one {n : ℕ} [NeZero n] (d m : ℕ) (b : Fin n → ℝ) :
    ∑ i : Fin n, maxIdxStep d m b i = 1 :=
  normalizeLast_sum _

/-- The coordinates of `maxIdxApprox v d d' m t` sum to `1` whenever `n ≠ 0`. -/
theorem maxIdxApprox_sum_eq_one {n : ℕ} [NeZero n] (v : Fin n → ℝ) (d d' m t : ℕ) :
    ∑ i : Fin n, maxIdxApprox v d d' m t i = 1 := by
  cases t with
  | zero => exact maxIdxInit_sum_eq_one v d'
  | succ t =>
    rw [maxIdxApprox_apply, Function.iterate_succ_apply']
    exact maxIdxStep_sum_eq_one d m _

/-- Coordinates of `maxIdxInit v d'` are strictly positive for `v` with positive entries and
average `< 2`. -/
theorem maxIdxInit_pos {n : ℕ} [NeZero n] {v : Fin n → ℝ} (hv0 : ∀ i, 0 < v i)
    (havg : ∑ j : Fin n, v j / (n : ℝ) < 2) (d' : ℕ) (i : Fin n) :
    0 < maxIdxInit v d' i := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  have havg0 : 0 < ∑ j : Fin n, v j / (n : ℝ) :=
    Finset.sum_pos (fun j _ ↦ div_pos (hv0 j) hn) Finset.univ_nonempty
  have hI0 : 0 < goldschmidtInv (∑ j : Fin n, v j / (n : ℝ)) d' :=
    goldschmidtInv_pos havg0 havg d'
  have hsum_le : ∑ j : Fin n, v j / (n : ℝ) *
      goldschmidtInv (∑ k : Fin n, v k / (n : ℝ)) d' ≤ 1 := by
    rw [← Finset.sum_mul]; exact mul_goldschmidtInv_le_one _ d'
  exact normalizeLast_pos (fun j ↦ mul_pos (div_pos (hv0 j) hn) hI0) hsum_le i

private lemma fin_exists_ne_of_two_le {n : ℕ} (hn : 2 ≤ n) (j : Fin n) : ∃ k : Fin n, k ≠ j := by
  refine ⟨if (j : ℕ) = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩, ?_⟩
  by_cases hj0 : (j : ℕ) = 0 <;> simp [hj0, Fin.ext_iff, Ne.symm]

private lemma sum_eq_one_lt_one {n : ℕ} (hn : 2 ≤ n) {b : Fin n → ℝ}
    (hb0 : ∀ i, 0 < b i) (hb1 : ∑ i : Fin n, b i = 1) (j : Fin n) : b j < 1 := by
  rcases fin_exists_ne_of_two_le hn j with ⟨k, hk⟩
  have hk_le : b k ≤ ∑ x ∈ Finset.univ.erase j, b x :=
    Finset.single_le_sum (fun x _ ↦ (hb0 x).le) (Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩)
  have hsum : b j + ∑ x ∈ Finset.univ.erase j, b x = 1 := by
    rw [← hb1]; exact Finset.add_sum_erase Finset.univ b (Finset.mem_univ j)
  linarith [hb0 k]

/-- `maxIdxStep d m` preserves positivity and unit sum when `2 ≤ n` and `1 ≤ m`. -/
theorem maxIdxStep_pos {n : ℕ} [NeZero n] (hn : 2 ≤ n) (d : ℕ) {m : ℕ} (hm : 1 ≤ m)
    {b : Fin n → ℝ} (hb0 : ∀ i, 0 < b i) (hb1 : ∑ i : Fin n, b i = 1) (i : Fin n) :
    0 < maxIdxStep d m b i := by
  have hlt1 := sum_eq_one_lt_one hn hb0 hb1
  have hS0 : 0 < ∑ j : Fin n, b j ^ m :=
    Finset.sum_pos (fun j _ ↦ pow_pos (hb0 j) m) Finset.univ_nonempty
  have hS1 : ∑ j : Fin n, b j ^ m ≤ 1 := by
    refine (Finset.sum_le_sum fun j _ ↦ ?_).trans_eq hb1
    exact pow_le_of_le_one (hb0 j).le (hlt1 j).le (Nat.ne_of_gt hm)
  have hIpos : 0 < goldschmidtInv (∑ j : Fin n, b j ^ m) d :=
    goldschmidtInv_pos hS0 (by linarith) d
  have hsum_le : ∑ j : Fin n, b j ^ m * goldschmidtInv (∑ k : Fin n, b k ^ m) d ≤ 1 := by
    rw [← Finset.sum_mul]; exact mul_goldschmidtInv_le_one _ d
  exact normalizeLast_pos (fun j ↦ mul_pos (pow_pos (hb0 j) m) hIpos) hsum_le i

private lemma sum_const_div_fin {n : ℕ} (hn_pos : (0 : ℝ) < n) (c : ℝ) :
    ∑ _j : Fin n, c / (n : ℝ) = c := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn_pos.ne']

/-- Every coordinate of `maxIdxApprox v d d' m t` lies in `(0, 1)` for `v` in `[1 / 2, 3 / 2)`,
`2 ≤ n`, and `1 ≤ m`. -/
theorem maxIdxApprox_mem_Ioo {n : ℕ} [NeZero n] (hn : 2 ≤ n) {v : Fin n → ℝ}
    (hv : ∀ i, v i ∈ Set.Ico (1 / 2 : ℝ) (3 / 2)) (d d' : ℕ) {m : ℕ} (hm : 1 ≤ m)
    (t : ℕ) (i : Fin n) :
    maxIdxApprox v d d' m t i ∈ Set.Ioo 0 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have havg : ∑ j : Fin n, v j / (n : ℝ) < 2 := by
    have hlt : ∑ j : Fin n, v j / (n : ℝ) < ∑ _j : Fin n, (3 / 2 : ℝ) / (n : ℝ) :=
      Finset.sum_lt_sum (fun j _ ↦ div_le_div_of_nonneg_right (hv j).2.le hn_pos.le)
        ⟨⟨0, by omega⟩, Finset.mem_univ _, div_lt_div_of_pos_right (hv ⟨0, by omega⟩).2 hn_pos⟩
    rw [sum_const_div_fin hn_pos] at hlt; linarith
  have hpos_all : ∀ k, ∀ j, 0 < Nat.iterate (maxIdxStep d m) k (maxIdxInit v d') j := by
    intro k
    induction k with
    | zero => exact maxIdxInit_pos (fun j ↦ by linarith [(hv j).1]) havg d'
    | succ k ih =>
      intro j; rw [Function.iterate_succ_apply']
      exact maxIdxStep_pos hn d hm ih (maxIdxApprox_sum_eq_one v d d' m k) j
  exact ⟨hpos_all t i, sum_eq_one_lt_one hn (hpos_all t) (maxIdxApprox_sum_eq_one v d d' m t) i⟩

/-! ### Elementary Exponential, Logarithm, and Recurrence Helpers -/

private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have h1 : (1 / 2 : ℝ) < Real.exp (-1 / 2) := by
    linarith [Real.add_one_lt_exp (by norm_num : (-1 / 2 : ℝ) ≠ 0)]
  have h2 : Real.exp (1 / 2) < 2 := by
    rw [show (1 / 2 : ℝ) = -(-1 / 2) by ring, Real.exp_neg]
    exact (inv_strictAnti₀ (by positivity) h1).trans_eq (by norm_num)
  exact (Real.lt_log_iff_exp_lt (by norm_num)).2 h2

private lemma log_two_lt_one : Real.log 2 < 1 :=
  (Real.log_lt_iff_lt_exp (by norm_num)).2
    (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])

private lemma exp_neg_le_two_rpow_neg {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) ≤ (2 : ℝ) ^ (-u) := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact Real.exp_le_exp.2 (by linarith [mul_le_mul_of_nonneg_right log_two_lt_one.le hu])

private lemma exp_le_two_rpow_two_mul {u : ℝ} (hu : 0 ≤ u) :
    Real.exp u ≤ (2 : ℝ) ^ (2 * u) := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact Real.exp_le_exp.2
    (by linarith [mul_le_mul_of_nonneg_right half_lt_log_two.le (by linarith : 0 ≤ 2 * u)])

private lemma rpow_two_mul_add_two_le {α : ℝ} (hα : 0 ≤ α) :
    (α + 2) * (2 : ℝ) ^ (-α) ≤ 2 := by
  have hexp2 : 1 + α / 2 ≤ (2 : ℝ) ^ α := by
    have h1 : 1 + α / 2 ≤ Real.exp (α / 2) := by linarith [Real.add_one_le_exp (α / 2)]
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact h1.trans (Real.exp_le_exp.2
      (by linarith [mul_le_mul_of_nonneg_right half_lt_log_two.le hα]))
  calc
    (α + 2) * (2 : ℝ) ^ (-α) ≤ (2 * (2 : ℝ) ^ α) * (2 : ℝ) ^ (-α) := by gcongr; linarith
    _ = 2 * ((2 : ℝ) ^ α * (2 : ℝ) ^ (-α)) := by ring
    _ = 2 := by rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero, mul_one]

private lemma two_rpow_neg_add_eq (a k r : ℝ) (hk : (2 : ℝ) ^ (-k) = r) :
    (2 : ℝ) ^ (-(a + k)) = r * (2 : ℝ) ^ (-a) := by
  rw [← hk, show -(a + k) = -k + -a by ring, Real.rpow_add (by norm_num)]

private lemma two_rpow_neg_le_mul {a b k r : ℝ} (hab : b + k ≤ a) (hk : (2 : ℝ) ^ (-k) ≤ r) :
    (2 : ℝ) ^ (-a) ≤ r * (2 : ℝ) ^ (-b) := by
  calc
    (2 : ℝ) ^ (-a) ≤ (2 : ℝ) ^ (-k + -b) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = (2 : ℝ) ^ (-k) * (2 : ℝ) ^ (-b) := Real.rpow_add (by norm_num) (-k) (-b)
    _ ≤ r * (2 : ℝ) ^ (-b) := mul_le_mul_of_nonneg_right hk (by positivity)

private lemma two_rpow_neg_le_of_le {a k r : ℝ} (hk_le : k ≤ a) (hk : (2 : ℝ) ^ (-k) ≤ r) :
    (2 : ℝ) ^ (-a) ≤ r :=
  (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans hk

private lemma logb_two_lt_two {c : ℝ} (hc0 : 0 < c) (hc3 : c < 3) : Real.logb 2 c < 2 := by
  rw [Real.logb_lt_iff_lt_rpow (by norm_num) hc0]
  have h22 : (2 : ℝ) ^ (2 : ℝ) = 4 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  linarith

private lemma logb_two_nat_lt {n : ℕ} (hn : 1 ≤ n) : Real.logb 2 n < n := by
  rw [Real.logb_lt_iff_lt_rpow (by norm_num) (Nat.cast_pos.2 hn), Real.rpow_natCast]
  exact_mod_cast Nat.lt_two_pow_self

private lemma inv_one_sub_le {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 4) :
    (1 - δ)⁻¹ ≤ 1 + (4 / 3) * δ := by
  rw [inv_eq_one_div, div_le_iff₀ (by linarith)]; nlinarith

private lemma exp_small_le_three_halves {η : ℝ} (hη : η ≤ 1 / 64) : Real.exp η ≤ 3 / 2 := by
  calc
    Real.exp η ≤ Real.exp (1 / 64) := Real.exp_le_exp.2 hη
    _ = (Real.exp (-1 / 64))⁻¹ := by rw [← Real.exp_neg]; ring_nf
    _ ≤ (1 - 1 / 64 : ℝ)⁻¹ :=
          inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (-1 / 64 : ℝ)])
    _ ≤ 3 / 2 := by norm_num

private lemma mt_logb_ge {A c : ℝ} {m t : ℕ} (hA : 0 < A) (hc1 : 1 < c) (hm : 2 ≤ m)
    (ht : (t : ℝ) ≥ (Real.logb 2 A - Real.logb 2 (Real.logb 2 c)) / Real.logb 2 m) :
    A ≤ (m : ℝ) ^ t * Real.logb 2 c := by
  have hlogc_pos : 0 < Real.logb 2 c := Real.logb_pos (by norm_num) hc1
  have hm1 : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
  have h1 : Real.logb 2 A - Real.logb 2 (Real.logb 2 c) ≤ (t : ℝ) * Real.logb 2 m := by
    rwa [ge_iff_le, div_le_iff₀ (Real.logb_pos (by norm_num) hm1)] at ht
  have h2 : Real.logb 2 (A / Real.logb 2 c) ≤ Real.logb 2 ((m : ℝ) ^ t) := by
    rw [Real.logb_div hA.ne' hlogc_pos.ne', Real.logb_pow]; exact h1
  exact (div_le_iff₀ hlogc_pos).1
    ((Real.logb_le_logb (by norm_num) (div_pos hA hlogc_pos) (by positivity)).1 h2)

private lemma le_two_pow_mul_rpow {B S : ℝ} {d : ℕ} (hB : 0 < B)
    (hd : Real.logb 2 B ≤ (d : ℝ) + 1 - S) :
    B ≤ ((2 ^ (d + 1) : ℕ) : ℝ) * (2 : ℝ) ^ (-S) := by
  refine ((Real.logb_le_iff_le_rpow (by norm_num) hB).1 hd).trans_eq ?_
  rw [sub_eq_add_neg, Real.rpow_add (by norm_num), ← Nat.cast_one (R := ℝ), ← Nat.cast_add,
    Real.rpow_natCast]
  push_cast; rfl

private lemma two_rpow_neg_min_bound {A E c : ℝ} (hc1 : 1 < c)
    (hE : A + max 0 (-Real.logb 2 (Real.logb 2 c)) ≤ E) :
    (2 : ℝ) ^ (-E) ≤ (2 : ℝ) ^ (-A) * min 1 (Real.logb 2 c) := by
  have hlogc_pos : 0 < Real.logb 2 c := Real.logb_pos (by norm_num) hc1
  rw [mul_min_of_nonneg _ _ (Real.rpow_nonneg (by norm_num) _)]
  refine le_min ?_ ?_
  · exact (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by linarith [le_max_left (0 : ℝ) (-Real.logb 2 (Real.logb 2 c))])).trans_eq
      (mul_one _).symm
  · calc
      (2 : ℝ) ^ (-E) ≤ (2 : ℝ) ^ (-(A - Real.logb 2 (Real.logb 2 c))) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (by linarith [le_max_right (0 : ℝ) (-Real.logb 2 (Real.logb 2 c))])
      _ = (2 : ℝ) ^ (-A) * (2 : ℝ) ^ (Real.logb 2 (Real.logb 2 c)) := by
            rw [← Real.rpow_add (by norm_num)]; ring_nf
      _ = (2 : ℝ) ^ (-A) * Real.logb 2 c := by
            rw [Real.rpow_logb (by norm_num) (by norm_num) hlogc_pos]

private lemma sum_pow_ge_card_rpow {n : ℕ} (hn : 1 ≤ n) {b : Fin n → ℝ}
    (hb0 : ∀ i, 0 ≤ b i) (hb1 : ∑ i : Fin n, b i = 1) (m : ℕ) :
    (n : ℝ) ^ (1 - (m : ℝ)) ≤ ∑ i : Fin n, b i ^ m := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hw1 : ∑ _i ∈ (Finset.univ : Finset (Fin n)), (n : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hn_pos.ne']
  have hmean := Real.pow_arith_mean_le_arith_mean_pow Finset.univ (fun _ ↦ (n : ℝ)⁻¹) b
    (fun _ _ ↦ inv_nonneg.2 hn_pos.le) hw1 (fun i _ ↦ hb0 i) m
  rw [← Finset.mul_sum, hb1, mul_one, ← Finset.mul_sum] at hmean
  have hmul := mul_le_mul_of_nonneg_left hmean hn_pos.le
  rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at hmul
  have hrpow : (n : ℝ) ^ (1 - (m : ℝ)) = (n : ℝ) * ((n : ℝ)⁻¹) ^ m := by
    rw [Real.rpow_sub hn_pos, Real.rpow_one, Real.rpow_natCast, div_eq_mul_inv, inv_pow]
  exact hrpow ▸ hmul

private lemma two_rpow_le_add_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (m : ℕ) : (2 : ℝ) ^ (1 - (m : ℝ)) ≤ a ^ m + b ^ m := by
  let f : Fin 2 → ℝ := fun i ↦ if i = 0 then a else b
  have hb0 : ∀ i : Fin 2, 0 ≤ f i := fun i ↦ by fin_cases i <;> simp [f, ha, hb]
  simpa [f, Fin.sum_univ_two] using
    sum_pow_ge_card_rpow (b := f) (by decide : 1 ≤ 2) hb0 (by simp [f, Fin.sum_univ_two, hab]) m

private lemma one_sub_mul_goldschmidtInv_le_abs {u : ℝ} (hu : |1 - u| ≤ 1 / 2) (d' : ℕ) :
    1 - u * goldschmidtInv u d' ≤ (2 : ℝ) ^ (-((2 ^ (d' + 1) : ℕ) : ℝ)) := by
  rw [goldschmidtInv_error_eq]
  calc
    (1 - u) ^ (2 ^ (d' + 1)) ≤ |(1 - u) ^ (2 ^ (d' + 1))| := le_abs_self _
    _ = |1 - u| ^ (2 ^ (d' + 1)) := abs_pow _ _
    _ ≤ (1 / 2 : ℝ) ^ (2 ^ (d' + 1)) := pow_le_pow_left₀ (abs_nonneg _) hu _
    _ = (2 : ℝ) ^ (-((2 ^ (d' + 1) : ℕ) : ℝ)) := by
        rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]

private lemma one_sub_mul_goldschmidtInv_le_two_rpow {S L : ℝ} (hL : 0 < L)
    (hLS : L ≤ S) (hS1 : S ≤ 1) (d : ℕ) :
    1 - S * goldschmidtInv S d ≤ (2 : ℝ) ^ (-(((2 ^ (d + 1) : ℕ) : ℝ) * L)) := by
  rw [goldschmidtInv_error_eq]
  calc
    (1 - S) ^ (2 ^ (d + 1)) ≤ (1 - L) ^ (2 ^ (d + 1)) :=
      pow_le_pow_left₀ (sub_nonneg.2 hS1) (by linarith) _
    _ ≤ (Real.exp (-L)) ^ (2 ^ (d + 1)) :=
      pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-L)]) _
    _ = Real.exp (-(((2 ^ (d + 1) : ℕ) : ℝ) * L)) := by rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ (2 : ℝ) ^ (-(((2 ^ (d + 1) : ℕ) : ℝ) * L)) :=
        exp_neg_le_two_rpow_neg (mul_nonneg (Nat.cast_nonneg _) hL.le)

private lemma sum_range_pow_succ (m : ℝ) (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), m ^ i = 1 + m * ∑ i ∈ Finset.range k, m ^ i := by
  rw [Finset.sum_range_succ', pow_zero, add_comm, Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun x _ ↦ pow_succ' _ _

private lemma geom_sum_le_pow_sub_one {m : ℕ} (hm : 2 ≤ m) (k : ℕ) :
    ∑ i ∈ Finset.range k, (m : ℝ) ^ i ≤ (m : ℝ) ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    rw [sum_range_pow_succ, pow_succ']; nlinarith

private lemma c_neg_rpow_eq {c A : ℝ} (hc : 0 < c) :
    c ^ (-A) = (2 : ℝ) ^ (-A * Real.logb 2 c) := by
  conv_lhs => rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hc]
  rw [← Real.rpow_mul (by norm_num)]; ring_nf

private lemma c_neg_pow_mul_exp_le {c A B : ℝ} (hc_pos : 0 < c) (hB : 0 ≤ B) :
    c ^ (-A) * Real.exp B ≤ (2 : ℝ) ^ (-A * Real.logb 2 c + 2 * B) := by
  rw [c_neg_rpow_eq hc_pos, Real.rpow_add (by norm_num)]
  exact mul_le_mul_of_nonneg_left (exp_le_two_rpow_two_mul hB) (Real.rpow_nonneg (by norm_num) _)

private lemma m_big_collapse_le {c η₀ η₁ : ℝ} {m k : ℕ} (hc_pos : 0 < c) (hm : 2 ≤ m)
    (hη₀ : 0 ≤ η₀) (hη₁ : 0 ≤ η₁) :
    c ^ (-((m : ℝ) ^ k)) *
        Real.exp ((m : ℝ) ^ k * η₀ + (∑ i ∈ Finset.range k, (m : ℝ) ^ i) * η₁) ≤
      (2 : ℝ) ^ (-((m : ℝ) ^ k) * Real.logb 2 c + 2 * ((m : ℝ) ^ k * (η₀ + η₁))) := by
  have hsum_le : ∑ i ∈ Finset.range k, (m : ℝ) ^ i ≤ (m : ℝ) ^ k := by
    linarith [geom_sum_le_pow_sub_one hm k]
  have hexp_le : (m : ℝ) ^ k * η₀ + (∑ i ∈ Finset.range k, (m : ℝ) ^ i) * η₁ ≤
      (m : ℝ) ^ k * (η₀ + η₁) := by linarith [mul_le_mul_of_nonneg_right hsum_le hη₁]
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp_le) (by positivity)).trans
    (c_neg_pow_mul_exp_le hc_pos (by positivity))

private lemma m_big_le_one_of_two_eta {c η₀ η₁ : ℝ} {m k : ℕ} (hc_pos : 0 < c) (hm : 2 ≤ m)
    (hη₀ : 0 ≤ η₀) (hη₁ : 0 ≤ η₁) (h2η : 2 * (η₀ + η₁) ≤ Real.logb 2 c) :
    c ^ (-((m : ℝ) ^ k)) *
      Real.exp ((m : ℝ) ^ k * η₀ + (∑ i ∈ Finset.range k, (m : ℝ) ^ i) * η₁) ≤ 1 := by
  have hexp_neg : -((m : ℝ) ^ k) * Real.logb 2 c + 2 * ((m : ℝ) ^ k * (η₀ + η₁)) ≤ 0 := by
    linarith [mul_le_mul_of_nonneg_left h2η (pow_nonneg (Nat.cast_nonneg m) k)]
  exact (m_big_collapse_le hc_pos hm hη₀ hη₁).trans
    (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) hexp_neg)

private lemma small_step_of_split {rnext T η₁ : ℝ} {m : ℕ} (hm : 2 ≤ m) (hT : 1 ≤ T)
    (hη₁ : η₁ ≤ 1 / 64)
    (hstep : rnext ≤ (2 : ℝ) ^ (-T) ∨ rnext ≤ ((2 : ℝ) ^ (-T)) ^ m * Real.exp η₁) :
    rnext ≤ (2 : ℝ) ^ (-T) := by
  rcases hstep with hL | hR
  · exact hL
  · have hpow : ((2 : ℝ) ^ (-T)) ^ m ≤ (2 : ℝ) ^ (-(T + 1)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (-(T + 1)) := Real.rpow_nonneg (by norm_num) _
    calc
      rnext ≤ ((2 : ℝ) ^ (-T)) ^ m * Real.exp η₁ := hR
      _ ≤ (2 : ℝ) ^ (-(T + 1)) * (3 / 2) :=
            mul_le_mul hpow (exp_small_le_three_halves hη₁) (Real.exp_pos _).le hpos
      _ ≤ (2 : ℝ) ^ (-(T + 1)) * 2 := by linarith
      _ = (2 : ℝ) ^ (-T) := by
            rw [← Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring

private lemma iter_ratio_recurrence {r : ℕ → ℝ} {M_small η₀ η₁ c : ℝ} {m : ℕ}
    (hc_pos : 0 < c) (hr0 : r 0 ≤ c⁻¹ * Real.exp η₀)
    (hM_big_le1 : ∀ k, c ^ (-((m : ℝ) ^ k)) *
      Real.exp ((m : ℝ) ^ k * η₀ + (∑ i ∈ Finset.range k, (m : ℝ) ^ i) * η₁) ≤ 1)
    (hsmall_step : ∀ k, r k ≤ M_small → r (k + 1) ≤ M_small)
    (hsplit : ∀ (k : ℕ) (M : ℝ), 0 ≤ M → M ≤ 1 → r k ≤ M →
      r (k + 1) ≤ M_small ∨ r (k + 1) ≤ M ^ m * Real.exp η₁) :
    ∀ k, r k ≤ M_small ∨ r k ≤ c ^ (-((m : ℝ) ^ k)) *
      Real.exp ((m : ℝ) ^ k * η₀ + (∑ i ∈ Finset.range k, (m : ℝ) ^ i) * η₁) := by
  intro k; induction k with
  | zero => right; simpa [Real.rpow_neg_one] using hr0
  | succ k ih =>
    rcases ih with ih_small | ih_big
    · exact Or.inl (hsmall_step k ih_small)
    · let M := c ^ (-((m : ℝ) ^ k)) *
        Real.exp ((m : ℝ) ^ k * η₀ + (∑ i ∈ Finset.range k, (m : ℝ) ^ i) * η₁)
      rcases hsplit k M (by dsimp [M]; positivity) (hM_big_le1 k) ih_big with hL | hR
      · exact Or.inl hL
      · right; refine hR.trans_eq ?_; dsimp [M]
        rw [mul_pow, ← Real.rpow_natCast (c ^ _), ← Real.rpow_mul hc_pos.le,
          ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
        congr 1
        · congr 1; rw [pow_succ]; ring
        · congr 1; rw [sum_range_pow_succ, pow_succ]; ring

private lemma final_exponent_le {A ε η₀ η₁ c : ℝ} {m t : ℕ}
    (hA_mt : A + 1 ≤ (m : ℝ) ^ t * Real.logb 2 c) (h2η : 2 * (η₀ + η₁) ≤ ε * Real.logb 2 c)
    (hε1 : ε ≤ 1) (hdrop : (A + 1) * ε ≤ 1) :
    -((m : ℝ) ^ t) * Real.logb 2 c + 2 * ((m : ℝ) ^ t * (η₀ + η₁)) ≤ -A := by
  have h1 := mul_le_mul_of_nonneg_left h2η (pow_nonneg (Nat.cast_nonneg m) t)
  have h2 := mul_le_mul_of_nonneg_right hA_mt (sub_nonneg.2 hε1)
  linarith

/-! ### Repaired Error Bound for `compApprox` -/

private lemma comp_init_ratios {x y : ℝ} (hx0 : 0 < x) (d' : ℕ) (hxy0 : x + y ≠ 0) :
    let I₀ := goldschmidtInv ((x + y) / 2) d'
    let ε₀ := 1 - (x + y) / 2 * I₀
    let a₀ := x / 2 * I₀
    a₀ / (1 - a₀) = x * (1 - ε₀) / (y + x * ε₀) ∧
      (1 - a₀) / a₀ = (y / x + ε₀) / (1 - ε₀) := by
  intro I₀ ε₀ a₀
  have hI0 : I₀ = (1 - ε₀) / ((x + y) / 2) := by dsimp [ε₀]; field_simp [hxy0]; ring
  have ha0 : a₀ = x / (x + y) * (1 - ε₀) := by dsimp [a₀]; rw [hI0]; field_simp [hxy0]
  have h1a0 : 1 - a₀ = (y + x * ε₀) / (x + y) := by rw [ha0]; field_simp [hxy0]; ring
  rw [h1a0, ha0]
  exact ⟨by field_simp [hxy0], by field_simp [hxy0, hx0.ne']⟩

private lemma compStep_ratios {d m : ℕ} {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    let S := a ^ m + (1 - a) ^ m
    let δ := 1 - S * goldschmidtInv S d
    (1 - compStep d m a) / compStep d m a = (((1 - a) / a) ^ m + δ) / (1 - δ) ∧
      compStep d m a / (1 - compStep d m a) ≤ (a / (1 - a)) ^ m := by
  intro S δ
  have hb0 : 0 < 1 - a := sub_pos.2 ha.2
  have hS0 : 0 < S := add_pos (pow_pos ha.1 m) (pow_pos hb0 m)
  have hδ0 : 0 ≤ δ := goldschmidtInv_error_nonneg S d
  have hIeq : goldschmidtInv S d = (1 - δ) / S := by dsimp [δ]; field_simp [hS0.ne']; ring
  have hcomp_eq : compStep d m a = a ^ m / S * (1 - δ) := by
    rw [compStep_apply]; change a ^ m * goldschmidtInv S d = _; rw [hIeq]; ring
  have h1comp_eq : 1 - compStep d m a = ((1 - a) ^ m + a ^ m * δ) / S := by
    rw [hcomp_eq]; field_simp [hS0.ne']; change S - a ^ m * (1 - δ) = _; dsimp [S]; ring
  have hr_eq : (1 - compStep d m a) / compStep d m a = (((1 - a) / a) ^ m + δ) / (1 - δ) := by
    rw [h1comp_eq, hcomp_eq]
    have ham : a ^ m ≠ 0 := (pow_pos ha.1 m).ne'
    field_simp [hS0.ne', ham]; rw [div_pow]; field_simp [ham]
  refine ⟨hr_eq, ?_⟩
  rw [h1comp_eq, hcomp_eq, div_pow]
  have hnum_le : a ^ m / S * (1 - δ) ≤ a ^ m / S :=
    mul_le_of_le_one_right (div_nonneg (pow_nonneg ha.1.le m) hS0.le) (by linarith)
  have hden_ge : (1 - a) ^ m / S ≤ ((1 - a) ^ m + a ^ m * δ) / S :=
    div_le_div_of_nonneg_right (by linarith [mul_nonneg (pow_nonneg ha.1.le m) hδ0]) hS0.le
  calc
    a ^ m / S * (1 - δ) / (((1 - a) ^ m + a ^ m * δ) / S)
        ≤ (a ^ m / S) / ((1 - a) ^ m / S) :=
          div_le_div₀ (div_nonneg (pow_nonneg ha.1.le m) hS0.le) hnum_le
            (div_pos (pow_pos hb0 m) hS0) hden_ge
    _ = a ^ m / (1 - a) ^ m := by field_simp [hS0.ne']

private lemma compApprox_error_bound_lt {x y c α : ℝ} {d d' m t : ℕ}
    (hx : x ∈ Set.Ico (1 / 2 : ℝ) (3 / 2)) (hy : y ∈ Set.Ico (1 / 2 : ℝ) (3 / 2))
    (hlt : x < y) (hc : c ∈ Set.Ioo (1 : ℝ) 3) (hcr : c ≤ max x y / min x y)
    (hα : 0 < α) (hm : 2 ≤ m)
    (ht : (t : ℝ) ≥ (Real.logb 2 (α + 2) - Real.logb 2 (Real.logb 2 c)) / Real.logb 2 m) :
    |compApprox x y d d' m t - compExact x y| < (2 : ℝ) ^ (-α) := by
  rw [compExact_of_gt hlt]
  have hc_pos : 0 < c := by linarith [hc.1]
  have hmt_bound : α + 2 ≤ (m : ℝ) ^ t * Real.logb 2 c := mt_logb_ge (by linarith) hc.1 hm ht
  have hmem : ∀ k, Nat.iterate (compStep d m) k
      (x / 2 * goldschmidtInv ((x + y) / 2) d') ∈ Set.Ioo 0 1 :=
    fun k ↦ compApprox_mem_Ioo hx hy d d' (by omega) k
  have hyx : c ≤ y / x := by simpa [max_eq_right hlt.le, min_eq_left hlt.le] using hcr
  have hx_pos : 0 < x := by linarith [hx.1]
  have hy_pos : 0 < y := by linarith [hy.1]
  have h0_ratio : (x / 2 * goldschmidtInv ((x + y) / 2) d') /
      (1 - x / 2 * goldschmidtInv ((x + y) / 2) d') ≤ c⁻¹ := by
    have hε0_nn := goldschmidtInv_error_nonneg ((x + y) / 2) d'
    have hε0_lt := goldschmidtInv_error_lt_one (x := (x + y) / 2)
      (by linarith) (by linarith [hx.2, hy.2]) d'
    rw [(comp_init_ratios hx_pos d' (by linarith)).1]
    calc
      x * (1 - (1 - (x + y) / 2 * goldschmidtInv ((x + y) / 2) d')) /
          (y + x * (1 - (x + y) / 2 * goldschmidtInv ((x + y) / 2) d'))
          ≤ x / y := div_le_div₀ (by nlinarith)
            (mul_le_of_le_one_right hx_pos.le (by linarith)) hy_pos (by nlinarith)
      _ = (y / x)⁻¹ := by rw [inv_div]
      _ ≤ c⁻¹ := inv_anti₀ hc_pos hyx
  have hiter_ratio : ∀ k,
      let ak := Nat.iterate (compStep d m) k (x / 2 * goldschmidtInv ((x + y) / 2) d')
      ak / (1 - ak) ≤ c⁻¹ ^ (m ^ k) := fun k ↦ by
    induction k with
    | zero => simpa using h0_ratio
    | succ k ih =>
      dsimp only at ih ⊢; rw [Function.iterate_succ_apply']
      have hnn := div_nonneg (hmem k).1.le (sub_pos.2 (hmem k).2).le
      exact (compStep_ratios (d := d) (m := m) (hmem k)).2.trans
        ((pow_le_pow_left₀ hnn ih m).trans_eq (by rw [← pow_mul, ← pow_succ]))
  have hat_pos : 0 < compApprox x y d d' m t := by simpa [compApprox_apply] using (hmem t).1
  have hat_lt1 : compApprox x y d d' m t < 1 := by simpa [compApprox_apply] using (hmem t).2
  have hcomp_lt : compApprox x y d d' m t <
      compApprox x y d d' m t / (1 - compApprox x y d d' m t) :=
    (lt_div_iff₀ (sub_pos.2 hat_lt1)).2 (mul_lt_of_lt_one_right hat_pos (by linarith))
  have hpow_le : c⁻¹ ^ (m ^ t) ≤ (2 : ℝ) ^ (-α) := by
    rw [← Real.rpow_natCast, inv_eq_one_div, one_div, Real.inv_rpow hc_pos.le,
      ← Real.rpow_neg hc_pos.le, Nat.cast_pow, c_neg_rpow_eq hc_pos]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hrat : compApprox x y d d' m t / (1 - compApprox x y d d' m t) ≤ c⁻¹ ^ (m ^ t) := by
    simpa [compApprox_apply] using hiter_ratio t
  rw [sub_zero, abs_of_pos hat_pos]
  exact hcomp_lt.trans_le (hrat.trans hpow_le)

private lemma comp_step_split {c α M : ℝ} {d m : ℕ} (hc : c ∈ Set.Ioo (1 : ℝ) 3) (hα : 0 < α)
    (hδ_le : ∀ a ∈ Set.Ioo (0 : ℝ) 1,
      1 - (a ^ m + (1 - a) ^ m) * goldschmidtInv (a ^ m + (1 - a) ^ m) d ≤
        (2 : ℝ) ^ (-(2 * α + 10)) * min 1 (Real.logb 2 c))
    {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hrM : (1 - a) / a ≤ M) :
    (1 - compStep d m a) / compStep d m a ≤ (2 : ℝ) ^ (-(α + 1)) ∨
      (1 - compStep d m a) / compStep d m a ≤
        M ^ m * Real.exp ((2 : ℝ) ^ (-(α + 7)) * Real.logb 2 c) := by
  have hlogc_pos : 0 < Real.logb 2 c := Real.logb_pos (by norm_num) hc.1
  have hlogc_lt2 : Real.logb 2 c < 2 := logb_two_lt_two (by linarith [hc.1]) hc.2
  set S := a ^ m + (1 - a) ^ m
  set δ := 1 - S * goldschmidtInv S d
  have hδ0 : 0 ≤ δ := goldschmidtInv_error_nonneg S d
  have hδ_bound := hδ_le a ha
  have hδ_1 : δ ≤ (2 : ℝ) ^ (-(2 * α + 10)) :=
    (hδ_bound.trans (mul_le_mul_of_nonneg_left (min_le_left 1 _) (by positivity))).trans_eq
      (mul_one _)
  have hδ_tiny : δ ≤ 1 / 4 := hδ_1.trans (two_rpow_neg_le_of_le (k := 10) (r := 1 / 4)
    (by linarith) (by rw [Real.rpow_neg (by norm_num)]; norm_num))
  have hM_le : (1 - compStep d m a) / compStep d m a ≤ (M ^ m + δ) / (1 - δ) := by
    rw [(compStep_ratios (d := d) (m := m) ha).1]
    have hpow := pow_le_pow_left₀ (div_nonneg (sub_pos.2 ha.2).le ha.1.le) hrM m
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  by_cases hsmall : M ^ m ≤ (2 : ℝ) ^ (-(α + 2))
  · left
    have h1 : (2 : ℝ) ^ (-(2 * α + 10)) ≤ (1 / 256 : ℝ) * (2 : ℝ) ^ (-(α + 2)) :=
      two_rpow_neg_le_mul (k := 8) (by linarith) (by rw [Real.rpow_neg (by norm_num)]; norm_num)
    calc
      (1 - compStep d m a) / compStep d m a ≤ (M ^ m + δ) / (1 - δ) := hM_le
      _ ≤ ((2 : ℝ) ^ (-(α + 2)) * (1 + 1 / 256)) / (3 / 4) :=
            div_le_div₀ (by positivity) (by linarith) (by norm_num) (by linarith)
      _ ≤ (2 : ℝ) ^ (-(α + 2)) * 2 := by
            linarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(α + 2))]
      _ = (2 : ℝ) ^ (-(α + 1)) := by
            rw [← Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring
  · right; push Not at hsmall
    have hMm_pos : 0 < M ^ m := lt_trans (by positivity) hsmall
    have hδ_log : δ ≤ (2 : ℝ) ^ (-(2 * α + 10)) * Real.logb 2 c :=
      hδ_bound.trans (mul_le_mul_of_nonneg_left (min_le_right 1 _) (by positivity))
    set u : ℝ := (2 : ℝ) ^ (-(α + 8)) * Real.logb 2 c
    have hu_nn : 0 ≤ u := by dsimp [u]; positivity
    have hu_le : u ≤ 1 / 128 := by
      have h8 : (2 : ℝ) ^ (-(α + 8)) ≤ 1 / 256 := two_rpow_neg_le_of_le (k := 8) (by linarith)
        (by rw [Real.rpow_neg (by norm_num)]; norm_num)
      dsimp [u]; linarith [mul_le_mul h8 hlogc_lt2.le hlogc_pos.le (by norm_num)]
    have hδ_div : δ / M ^ m ≤ u := by
      rw [div_le_iff₀ hMm_pos]
      have hpow : (2 : ℝ) ^ (-(2 * α + 10)) = (2 : ℝ) ^ (-(α + 8)) * (2 : ℝ) ^ (-(α + 2)) := by
        rw [← Real.rpow_add (by norm_num)]; congr 1; ring
      have h1 : (2 : ℝ) ^ (-(2 * α + 10)) * Real.logb 2 c = u * (2 : ℝ) ^ (-(α + 2)) := by
        rw [hpow]; dsimp [u]; ring
      exact hδ_log.trans (h1 ▸ mul_le_mul_of_nonneg_left hsmall.le hu_nn)
    have hδ_u3 : (4 / 3 : ℝ) * δ ≤ u / 3 := by
      have h1 : (2 : ℝ) ^ (-(2 * α + 10)) ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ (-(α + 8)) :=
        two_rpow_neg_le_mul (k := 2) (by linarith) (by rw [Real.rpow_neg (by norm_num)]; norm_num)
      have hmul := mul_le_mul_of_nonneg_right h1 hlogc_pos.le
      dsimp [u]; linarith
    have hinv : (1 - δ)⁻¹ ≤ 1 + u / 3 := (inv_one_sub_le hδ0 hδ_tiny).trans (by linarith)
    have hprod : (1 + δ / M ^ m) * (1 - δ)⁻¹ ≤ 1 + 2 * u := by
      have hp := mul_le_mul (by linarith : 1 + δ / M ^ m ≤ 1 + u) hinv
        (inv_nonneg.2 (by linarith)) (by linarith)
      nlinarith
    have hη1_eq : (2 : ℝ) ^ (-(α + 7)) * Real.logb 2 c = 2 * u := by
      dsimp [u]; rw [show -(α + 7) = -(α + 8) + 1 by ring, Real.rpow_add_one (by norm_num)]; ring
    calc
      (1 - compStep d m a) / compStep d m a ≤ (M ^ m + δ) / (1 - δ) := hM_le
      _ = M ^ m * ((1 + δ / M ^ m) * (1 - δ)⁻¹) := by
            rw [← div_eq_mul_inv]; field_simp [hMm_pos.ne']
      _ ≤ M ^ m * Real.exp ((2 : ℝ) ^ (-(α + 7)) * Real.logb 2 c) :=
            mul_le_mul_of_nonneg_left
              (hprod.trans (by rw [hη1_eq]; linarith [Real.add_one_le_exp (2 * u)])) hMm_pos.le

private lemma compApprox_error_bound_gt {x y c α : ℝ} {d d' m t : ℕ}
    (hx : x ∈ Set.Ico (1 / 2 : ℝ) (3 / 2)) (hy : y ∈ Set.Ico (1 / 2 : ℝ) (3 / 2))
    (hgt : y < x) (hc : c ∈ Set.Ioo (1 : ℝ) 3) (hcr : c ≤ max x y / min x y)
    (hα : 0 < α) (hm : 2 ≤ m)
    (ht : (t : ℝ) ≥ (Real.logb 2 (α + 2) - Real.logb 2 (Real.logb 2 c)) / Real.logb 2 m)
    (hd' : (d' : ℝ) ≥ Real.logb 2 (α + 6 + max 0 (-Real.logb 2 (Real.logb 2 c))) - 1)
    (hd : (d : ℝ) ≥ Real.logb 2 (2 * α + 10 + max 0 (-Real.logb 2 (Real.logb 2 c))) + m - 2) :
    |compApprox x y d d' m t - compExact x y| < (2 : ℝ) ^ (-α) := by
  rw [compExact_of_lt hgt]
  have hc_pos : 0 < c := by linarith [hc.1]
  have hlogc_pos : 0 < Real.logb 2 c := Real.logb_pos (by norm_num) hc.1
  have hlogc_lt2 : Real.logb 2 c < 2 := logb_two_lt_two hc_pos hc.2
  have hmt_bound : α + 2 ≤ (m : ℝ) ^ t * Real.logb 2 c := mt_logb_ge (by linarith) hc.1 hm ht
  have hxy_r : c ≤ x / y := by simpa [max_eq_left hgt.le, min_eq_right hgt.le] using hcr
  have hε0_bound : 1 - (x + y) / 2 * goldschmidtInv ((x + y) / 2) d' ≤
      (2 : ℝ) ^ (-(α + 6)) * min 1 (Real.logb 2 c) := by
    set B' := α + 6 + max 0 (-Real.logb 2 (Real.logb 2 c))
    have hpow := le_two_pow_mul_rpow (B := B') (S := 0) (by positivity) (by linarith)
    rw [neg_zero, Real.rpow_zero, mul_one] at hpow
    have hu_abs : |1 - (x + y) / 2| ≤ 1 / 2 :=
      abs_sub_le_iff.2 ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩
    exact (one_sub_mul_goldschmidtInv_le_abs hu_abs d').trans (two_rpow_neg_min_bound hc.1 hpow)
  have hδ_le : ∀ a ∈ Set.Ioo (0 : ℝ) 1,
      1 - (a ^ m + (1 - a) ^ m) * goldschmidtInv (a ^ m + (1 - a) ^ m) d ≤
        (2 : ℝ) ^ (-(2 * α + 10)) * min 1 (Real.logb 2 c) := fun a ha ↦ by
    have hS1 : a ^ m + (1 - a) ^ m ≤ 1 := by
      have ha1 := pow_le_of_le_one ha.1.le ha.2.le (by omega : m ≠ 0)
      have hb1 := pow_le_of_le_one (sub_nonneg.2 ha.2.le) (by linarith [ha.1]) (by omega : m ≠ 0)
      linarith
    have hSL := two_rpow_le_add_pow ha.1.le (sub_nonneg.2 ha.2.le) (by ring : a + (1 - a) = 1) m
    set B := 2 * α + 10 + max 0 (-Real.logb 2 (Real.logb 2 c))
    have h2d := le_two_pow_mul_rpow (B := B) (S := (m : ℝ) - 1) (by positivity) (by linarith)
    rw [show -((m : ℝ) - 1) = 1 - (m : ℝ) by ring] at h2d
    exact (one_sub_mul_goldschmidtInv_le_two_rpow (Real.rpow_pos_of_pos (by norm_num) _)
      hSL hS1 d).trans (two_rpow_neg_min_bound hc.1 h2d)
  set η₀ : ℝ := 5 * (2 : ℝ) ^ (-(α + 6)) * Real.logb 2 c
  set η₁ : ℝ := (2 : ℝ) ^ (-(α + 7)) * Real.logb 2 c
  have hmem : ∀ k, Nat.iterate (compStep d m) k
      (x / 2 * goldschmidtInv ((x + y) / 2) d') ∈ Set.Ioo 0 1 :=
    fun k ↦ compApprox_mem_Ioo hx hy d d' (by omega) k
  let r : ℕ → ℝ := fun k ↦
    let ak := Nat.iterate (compStep d m) k (x / 2 * goldschmidtInv ((x + y) / 2) d')
    (1 - ak) / ak
  have hr0 : r 0 ≤ c⁻¹ * Real.exp η₀ := by
    set ε₀ := 1 - (x + y) / 2 * goldschmidtInv ((x + y) / 2) d'
    have hε0_nn : 0 ≤ ε₀ := goldschmidtInv_error_nonneg _ d'
    have hε0_1 := (hε0_bound.trans (mul_le_mul_of_nonneg_left (min_le_left 1 _)
      (by positivity))).trans_eq (mul_one _)
    have hε0_small : ε₀ ≤ 1 / 64 := hε0_1.trans (two_rpow_neg_le_of_le (k := 6) (by linarith)
      (by rw [Real.rpow_neg (by norm_num)]; norm_num))
    have hε0_log : ε₀ ≤ (2 : ℝ) ^ (-(α + 6)) * Real.logb 2 c :=
      hε0_bound.trans (mul_le_mul_of_nonneg_left (min_le_right 1 _) (by positivity))
    change (1 - (x / 2 * goldschmidtInv ((x + y) / 2) d')) /
      (x / 2 * goldschmidtInv ((x + y) / 2) d') ≤ c⁻¹ * Real.exp η₀
    rw [(comp_init_ratios (by linarith [hx.1]) d' (by linarith [hx.1, hy.1])).2]
    have hyx_le : y / x ≤ c⁻¹ := by
      rw [div_le_iff₀ (by linarith [hx.1]), inv_eq_one_div, one_div_mul_eq_div,
        le_div_iff₀ hc_pos, mul_comm]
      exact (le_div_iff₀ (by linarith [hy.1])).1 hxy_r
    have h1 : (y / x + ε₀) / (1 - ε₀) ≤ c⁻¹ * ((1 + c * ε₀) / (1 - ε₀)) := by
      have hnum : y / x + ε₀ ≤ c⁻¹ * (1 + c * ε₀) := by
        have : c⁻¹ * (1 + c * ε₀) = c⁻¹ + ε₀ := by field_simp [hc_pos.ne']
        linarith
      rw [mul_div_assoc']; exact div_le_div_of_nonneg_right hnum (by linarith)
    have h2 : (1 + c * ε₀) / (1 - ε₀) ≤ 1 + 5 * ε₀ := by
      rw [div_le_iff₀ (by linarith)]; nlinarith [mul_le_mul_of_nonneg_right hc.2.le hε0_nn]
    have h3 : 1 + 5 * ε₀ ≤ Real.exp η₀ :=
      (by linarith [Real.add_one_le_exp (5 * ε₀)] : 1 + 5 * ε₀ ≤ Real.exp (5 * ε₀)).trans
        (Real.exp_le_exp.2 (by dsimp [η₀]; linarith))
    exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3) (inv_nonneg.2 hc_pos.le))
  have hstep_split : ∀ (k : ℕ) (M : ℝ), 0 ≤ M → M ≤ 1 → r k ≤ M →
      r (k + 1) ≤ (2 : ℝ) ^ (-(α + 1)) ∨ r (k + 1) ≤ M ^ m * Real.exp η₁ := fun k M _ _ hrM ↦ by
    have hstep := Function.iterate_succ_apply' (compStep d m) k
      (x / 2 * goldschmidtInv ((x + y) / 2) d')
    dsimp only [r, η₁]; rw [hstep]; exact comp_step_split hc hα hδ_le (hmem k) hrM
  have h2η : 2 * (η₀ + η₁) ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ (-α) * Real.logb 2 c := by
    dsimp [η₀, η₁]
    rw [two_rpow_neg_add_eq α 6 (1 / 64) (by rw [Real.rpow_neg (by norm_num)]; norm_num),
      two_rpow_neg_add_eq α 7 (1 / 128) (by rw [Real.rpow_neg (by norm_num)]; norm_num)]
    linarith [mul_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-α)) hlogc_pos.le]
  have hM_big_le1 : ∀ k, c ^ (-((m : ℝ) ^ k)) *
      Real.exp ((m : ℝ) ^ k * η₀ + (∑ i ∈ Finset.range k, (m : ℝ) ^ i) * η₁) ≤ 1 := fun k ↦ by
    have hle1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num : (1 : ℝ) ≤ 2)
      (by linarith : -α ≤ 0)
    exact m_big_le_one_of_two_eta hc_pos hm (by positivity) (by positivity) (by nlinarith)
  have hsmall_step : ∀ k, r k ≤ (2 : ℝ) ^ (-(α + 1)) → r (k + 1) ≤ (2 : ℝ) ^ (-(α + 1)) := by
    intro k hrk
    have h7 : (2 : ℝ) ^ (-(α + 7)) ≤ 1 / 128 := two_rpow_neg_le_of_le (k := 7) (by linarith)
      (by rw [Real.rpow_neg (by norm_num)]; norm_num)
    have hη1_le : η₁ ≤ 1 / 64 := by
      dsimp [η₁]; linarith [mul_le_mul h7 hlogc_lt2.le hlogc_pos.le (by norm_num)]
    exact small_step_of_split hm (by linarith) hη1_le
      (hstep_split k ((2 : ℝ) ^ (-(α + 1))) (Real.rpow_nonneg (by norm_num) _)
        (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)) hrk)
  have hiter := iter_ratio_recurrence hc_pos hr0 hM_big_le1 hsmall_step hstep_split t
  have hat_pos : 0 < compApprox x y d d' m t := by simpa [compApprox_apply] using (hmem t).1
  have hat_lt1 : compApprox x y d d' m t < 1 := by simpa [compApprox_apply] using (hmem t).2
  have h1sub_lt_ratio : 1 - compApprox x y d d' m t < r t := by
    dsimp [r]; rw [← compApprox_apply, lt_div_iff₀ hat_pos]
    exact mul_lt_of_lt_one_right (sub_pos.2 hat_lt1) hat_lt1
  have hrt_le : r t ≤ (2 : ℝ) ^ (-α) := by
    rcases hiter with hsmall | hbig
    · exact hsmall.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
    · have hle1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num : (1 : ℝ) ≤ 2)
        (by linarith : -α ≤ 0)
      have ha2 := rpow_two_mul_add_two_le hα.le
      have hpos : 0 ≤ (2 : ℝ) ^ (-α) := Real.rpow_nonneg (by norm_num) _
      exact hbig.trans ((m_big_collapse_le hc_pos hm (by positivity) (by positivity)).trans
        (Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (final_exponent_le (by linarith) h2η (by linarith) (by nlinarith))))
  rw [abs_sub_comm, abs_of_pos (sub_pos.2 hat_lt1)]
  exact h1sub_lt_ratio.trans_le hrt_le

/-- Repaired error bound for `compApprox` (Cheon et al., 2019): on distinct inputs
`x, y ∈ [1 / 2, 3 / 2)` with separation ratio `c ≤ max x y / min x y` (`c ∈ (1, 3)`),
for `0 < α` and `2 ≤ m`, sufficient iteration counts `t`, `d'`, `d` guarantee
`|compApprox x y d d' m t - compExact x y| < 2 ^ (-α)`. -/
theorem compApprox_error_bound {x y c α : ℝ} {d d' m t : ℕ}
    (hx : x ∈ Set.Ico (1 / 2 : ℝ) (3 / 2)) (hy : y ∈ Set.Ico (1 / 2 : ℝ) (3 / 2))
    (hxy : x ≠ y) (hc : c ∈ Set.Ioo (1 : ℝ) 3) (hcr : c ≤ max x y / min x y)
    (hα : 0 < α) (hm : 2 ≤ m)
    (ht : (t : ℝ) ≥ (Real.logb 2 (α + 2) - Real.logb 2 (Real.logb 2 c)) / Real.logb 2 m)
    (hd' : (d' : ℝ) ≥ Real.logb 2 (α + 6 + max 0 (-Real.logb 2 (Real.logb 2 c))) - 1)
    (hd : (d : ℝ) ≥ Real.logb 2 (2 * α + 10 + max 0 (-Real.logb 2 (Real.logb 2 c))) + m - 2) :
    |compApprox x y d d' m t - compExact x y| < (2 : ℝ) ^ (-α) := by
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · exact compApprox_error_bound_lt hx hy hlt hc hcr hα hm ht
  · exact compApprox_error_bound_gt hx hy hgt hc hcr hα hm ht hd' hd

/-! ### Repaired Error Bound for `maxIdxApprox` -/

private lemma nat_mul_rpow_neg_three {n : ℕ} (hn_pos : (0 : ℝ) < n) :
    (n : ℝ) * (n : ℝ) ^ (-3 : ℝ) = (n : ℝ)⁻¹ * (n : ℝ)⁻¹ := by
  nth_rw 1 [← Real.rpow_one (n : ℝ)]
  rw [← Real.rpow_add hn_pos, show (1 : ℝ) + -3 = -((2 : ℕ) : ℝ) by norm_num,
    Real.rpow_neg hn_pos.le, Real.rpow_natCast, sq, mul_inv]

private lemma inv_nat_le_half {n : ℕ} (hn : 2 ≤ n) : (n : ℝ)⁻¹ ≤ 1 / 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  rw [inv_le_comm₀ hn_pos (by norm_num)]; norm_num; exact_mod_cast hn

private lemma two_rpow_neg_logb_add_two {n : ℕ} (hn_pos : (0 : ℝ) < n) (α : ℝ) :
    (2 : ℝ) ^ (-(α + Real.logb 2 n + 2)) = (n : ℝ)⁻¹ * (2 : ℝ) ^ (-(α + 2)) := by
  rw [show -(α + Real.logb 2 n + 2) = -Real.logb 2 n + -(α + 2) by ring,
    Real.rpow_add (by norm_num), Real.rpow_neg (by norm_num),
    Real.rpow_logb (by norm_num) (by norm_num) hn_pos]

private lemma six_mul_nat_rpow_neg_three_le {n : ℕ} (hn : 2 ≤ n) {α c : ℝ} (hα : 0 < α)
    (hc1 : 1 < c) {ε₀ : ℝ}
    (hε₀ : ε₀ ≤ (n : ℝ) ^ (-3 : ℝ) * (2 : ℝ) ^ (-(2 * α + 10)) * Real.logb 2 c) :
    6 * (n : ℝ) * ε₀ ≤ (n : ℝ)⁻¹ * (2 : ℝ) ^ (-(α + 7)) * Real.logb 2 c := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hlogc_pos : 0 < Real.logb 2 c := Real.logb_pos (by norm_num) hc1
  have hninv := inv_nat_le_half hn
  have h2pow : (2 : ℝ) ^ (-(2 * α + 10)) ≤ (1 / 8 : ℝ) * (2 : ℝ) ^ (-(α + 7)) :=
    two_rpow_neg_le_mul (k := 3) (by linarith) (by rw [Real.rpow_neg (by norm_num)]; norm_num)
  have hpos : 0 ≤ (n : ℝ)⁻¹ * (2 : ℝ) ^ (-(α + 7)) * Real.logb 2 c := by positivity
  have h1 : 6 * (n : ℝ) * ε₀ ≤
      6 * ((n : ℝ)⁻¹ * (n : ℝ)⁻¹) * (2 : ℝ) ^ (-(2 * α + 10)) * Real.logb 2 c := by
    rw [← nat_mul_rpow_neg_three hn_pos]
    linarith [mul_le_mul_of_nonneg_left hε₀ (by positivity : 0 ≤ 6 * (n : ℝ))]
  have h2 : 6 * ((n : ℝ)⁻¹ * (n : ℝ)⁻¹) * (2 : ℝ) ^ (-(2 * α + 10)) * Real.logb 2 c ≤
      6 * ((1 / 2 : ℝ) * (n : ℝ)⁻¹) * ((1 / 8 : ℝ) * (2 : ℝ) ^ (-(α + 7))) * Real.logb 2 c := by
    gcongr
  linarith

private lemma four_thirds_nat_rpow_neg_three_le_small {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : 0 < α)
    {δ : ℝ} (hδ : δ ≤ (n : ℝ) ^ (-3 : ℝ) * (2 : ℝ) ^ (-(2 * α + 10))) :
    (4 / 3 : ℝ) * (n : ℝ) * δ ≤ (2 : ℝ) ^ (-(α + Real.logb 2 n + 2)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hninv := inv_nat_le_half hn
  have h8 : (2 : ℝ) ^ (-(2 * α + 10)) ≤ (1 / 256 : ℝ) * (2 : ℝ) ^ (-(α + 2)) :=
    two_rpow_neg_le_mul (k := 8) (by linarith) (by rw [Real.rpow_neg (by norm_num)]; norm_num)
  have hpos : 0 ≤ (n : ℝ)⁻¹ * (2 : ℝ) ^ (-(α + 2)) := by positivity
  have h1 : (4 / 3 : ℝ) * (n : ℝ) * δ ≤
      (4 / 3 : ℝ) * ((n : ℝ)⁻¹ * (n : ℝ)⁻¹ * (2 : ℝ) ^ (-(2 * α + 10))) := by
    rw [← nat_mul_rpow_neg_three hn_pos]
    linarith [mul_le_mul_of_nonneg_left hδ (by positivity : 0 ≤ (4 / 3 : ℝ) * (n : ℝ))]
  have h2 : (4 / 3 : ℝ) * ((n : ℝ)⁻¹ * (n : ℝ)⁻¹ * (2 : ℝ) ^ (-(2 * α + 10))) ≤
      (4 / 3 : ℝ) * ((1 / 2 : ℝ) * (n : ℝ)⁻¹ * ((1 / 256 : ℝ) * (2 : ℝ) ^ (-(α + 2)))) := by
    gcongr
  rw [two_rpow_neg_logb_add_two hn_pos]; linarith

private lemma four_thirds_nat_rpow_neg_three_le_big {n : ℕ} (hn : 2 ≤ n) {α c Mm : ℝ}
    (hc1 : 1 < c) (hsmall : (2 : ℝ) ^ (-(α + Real.logb 2 n + 2)) < Mm)
    {δ : ℝ} (hδ : δ ≤ (n : ℝ) ^ (-3 : ℝ) * (2 : ℝ) ^ (-(2 * α + 10)) * Real.logb 2 c) :
    (4 / 3 : ℝ) * (n : ℝ) * δ ≤ Mm * ((n : ℝ)⁻¹ * (2 : ℝ) ^ (-(α + 7)) * Real.logb 2 c) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hlogc_pos : 0 < Real.logb 2 c := Real.logb_pos (by norm_num) hc1
  have h2pow : (2 : ℝ) ^ (-(2 * α + 10)) =
      (2 : ℝ) ^ (-(α + 2)) * ((1 / 2 : ℝ) * (2 : ℝ) ^ (-(α + 7))) := by
    rw [← two_rpow_neg_add_eq (α + 7) 1 (1 / 2) (by rw [Real.rpow_neg (by norm_num)]; norm_num),
      ← Real.rpow_add (by norm_num)]; congr 1; ring
  have hnn : 0 ≤ (n : ℝ)⁻¹ * (2 : ℝ) ^ (-(α + 7)) * Real.logb 2 c := by positivity
  have h1 : (4 / 3 : ℝ) * (n : ℝ) * δ ≤ (4 / 3 : ℝ) * ((n : ℝ) * (n : ℝ) ^ (-3 : ℝ)) *
      (2 : ℝ) ^ (-(2 * α + 10)) * Real.logb 2 c := by
    linarith [mul_le_mul_of_nonneg_left hδ (by positivity : 0 ≤ (4 / 3 : ℝ) * (n : ℝ))]
  have h2 : (4 / 3 : ℝ) * ((n : ℝ) * (n : ℝ) ^ (-3 : ℝ)) *
        (2 : ℝ) ^ (-(2 * α + 10)) * Real.logb 2 c =
      (2 / 3 : ℝ) * (2 : ℝ) ^ (-(α + Real.logb 2 n + 2)) *
        ((n : ℝ)⁻¹ * (2 : ℝ) ^ (-(α + 7)) * Real.logb 2 c) := by
    rw [nat_mul_rpow_neg_three hn_pos, two_rpow_neg_logb_add_two hn_pos, h2pow]; ring
  have h3 : (2 / 3 : ℝ) * (2 : ℝ) ^ (-(α + Real.logb 2 n + 2)) ≤ Mm := by
    linarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(α + Real.logb 2 n + 2))]
  exact (h1.trans_eq h2).trans (mul_le_mul_of_nonneg_right h3 hnn)

private lemma maxIdx_final_exponent_le {n m t : ℕ} (hn : 2 ≤ n) {α c : ℝ} (hα : 0 < α)
    (hc1 : 1 < c) (hmt : α + Real.logb 2 n + 2 ≤ (m : ℝ) ^ t * Real.logb 2 c) :
    -((m : ℝ) ^ t) * Real.logb 2 c +
        2 * ((m : ℝ) ^ t * ((n : ℝ)⁻¹ * (2 : ℝ) ^ (-(α + 7)) * Real.logb 2 c +
          (n : ℝ)⁻¹ * (2 : ℝ) ^ (-(α + 7)) * Real.logb 2 c)) ≤
      -(α + Real.logb 2 n + 1) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hlogc_pos : 0 < Real.logb 2 c := Real.logb_pos (by norm_num) hc1
  have h7 : (2 : ℝ) ^ (-(α + 7)) = (1 / 4 : ℝ) * (2 : ℝ) ^ (-(α + 5)) := by
    rw [show -(α + 7) = -((α + 5) + 2) by ring]
    exact two_rpow_neg_add_eq (α + 5) 2 (1 / 4) (by rw [Real.rpow_neg (by norm_num)]; norm_num)
  have h2η : 2 * ((n : ℝ)⁻¹ * (2 : ℝ) ^ (-(α + 7)) * Real.logb 2 c +
      (n : ℝ)⁻¹ * (2 : ℝ) ^ (-(α + 7)) * Real.logb 2 c) ≤
      (n : ℝ)⁻¹ * (2 : ℝ) ^ (-(α + 5)) * Real.logb 2 c := by rw [h7]; linarith
  have hninv := inv_nat_le_half hn
  have h5_le : (2 : ℝ) ^ (-(α + 5)) ≤ 1 / 32 := two_rpow_neg_le_of_le (k := 5) (by linarith)
    (by rw [Real.rpow_neg (by norm_num)]; norm_num)
  have hε1 : (n : ℝ)⁻¹ * (2 : ℝ) ^ (-(α + 5)) ≤ 1 := by nlinarith [inv_nonneg.2 hn_pos.le]
  have h5_eq := two_rpow_neg_add_eq α 5 (1 / 32) (by rw [Real.rpow_neg (by norm_num)]; norm_num)
  have hterm1 : (α + 2) * ((n : ℝ)⁻¹ * (2 : ℝ) ^ (-(α + 5))) ≤ 1 / 32 := by
    have hmul := mul_le_mul (rpow_two_mul_add_two_le hα.le) hninv (inv_nonneg.2 hn_pos.le)
      (by norm_num)
    rw [h5_eq]; nlinarith [mul_le_mul_of_nonneg_right hmul (by norm_num : (0 : ℝ) ≤ 1 / 32)]
  have hterm2 : Real.logb 2 n * ((n : ℝ)⁻¹ * (2 : ℝ) ^ (-(α + 5))) ≤ 1 / 32 := by
    have hln_n : Real.logb 2 n * (n : ℝ)⁻¹ ≤ 1 := by
      rw [mul_comm, ← div_eq_inv_mul, div_le_one hn_pos]; exact (logb_two_nat_lt (by omega)).le
    linarith [mul_le_mul hln_n h5_le (Real.rpow_nonneg (by norm_num) _) (by norm_num)]
  exact final_exponent_le (by linarith) h2η hε1 (by linarith)

private lemma nat_rpow_neg_three_mul_le {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : 0 < α) :
    (n : ℝ) ^ (-3 : ℝ) * (2 : ℝ) ^ (-(2 * α + 10)) ≤ 1 / 1024 := by
  have hn1 : (n : ℝ) ^ (-3 : ℝ) ≤ 1 := by
    rw [Real.rpow_neg (Nat.cast_nonneg n), inv_le_one_iff₀]
    exact Or.inr (Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num))
  have h210 : (2 : ℝ) ^ (-(2 * α + 10)) ≤ 1 / 1024 := two_rpow_neg_le_of_le (k := 10)
    (by linarith) (by rw [Real.rpow_neg (by norm_num)]; norm_num)
  linarith [show (n : ℝ) ^ (-3 : ℝ) * (2 : ℝ) ^ (-(2 * α + 10)) ≤ 1 * (1 / 1024 : ℝ) by gcongr]

private lemma maxIdx_init_ratio_le {n : ℕ} [NeZero n] (hn : 2 ≤ n) {v : Fin n → ℝ}
    (hv0 : ∀ j, 0 < v j) {k : Fin n} {c α : ℝ} (hc : c ∈ Set.Ioo (1 : ℝ) 3)
    (hcr : ∀ j ≠ k, c * v j ≤ v k) (hα : 0 < α) {d' : ℕ}
    (hvk_gt_u0 : ∑ j : Fin n, v j / (n : ℝ) < v k)
    (havg_mem : ∑ j : Fin n, v j / (n : ℝ) ∈ Set.Ico (1 / 2 : ℝ) (3 / 2))
    (hε0_bound : 1 - (∑ j : Fin n, v j / (n : ℝ)) *
      goldschmidtInv (∑ j : Fin n, v j / (n : ℝ)) d' ≤
      (n : ℝ) ^ (-3 : ℝ) * (2 : ℝ) ^ (-(2 * α + 10)) * min 1 (Real.logb 2 c)) :
    ∀ j ≠ k, maxIdxInit v d' j / maxIdxInit v d' k ≤
      c⁻¹ * Real.exp ((n : ℝ)⁻¹ * (2 : ℝ) ^ (-(α + 7)) * Real.logb 2 c) := by
  intro j hj
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hc_pos : 0 < c := by linarith [hc.1]
  set u₀ := ∑ i : Fin n, v i / (n : ℝ)
  set I₀ := goldschmidtInv u₀ d'
  set ε₀ := 1 - u₀ * I₀
  have hε0_nn : 0 ≤ ε₀ := goldschmidtInv_error_nonneg u₀ d'
  have hI0_pos : 0 < I₀ :=
    goldschmidtInv_pos (by linarith [havg_mem.1]) (by linarith [havg_mem.2]) d'
  have hε0_small : ε₀ ≤ 1 / 1024 :=
    ((hε0_bound.trans (mul_le_mul_of_nonneg_left (min_le_left 1 _)
      (by positivity))).trans_eq (mul_one _)).trans (nat_rpow_neg_three_mul_le hn hα)
  have hvkI0_ge : (1 / 2 : ℝ) ≤ v k * I₀ := by
    have h1 : 1 - ε₀ = u₀ * I₀ := by dsimp [ε₀]; ring
    nlinarith [mul_le_mul_of_nonneg_right hvk_gt_u0.le hI0_pos.le]
  have hinit_eq : ∀ i : Fin n, maxIdxInit v d' i =
      v i / (n : ℝ) * I₀ + if (i : ℕ) = n - 1 then ε₀ else 0 := fun i ↦ by
    change normalizeLast (fun x ↦ v x / (n : ℝ) * I₀) i = _
    rw [normalizeLast_eq_add,
      show ∑ x : Fin n, v x / (n : ℝ) * I₀ = u₀ * I₀ by rw [← Finset.sum_mul]]
  have hj_le : maxIdxInit v d' j ≤ v j / (n : ℝ) * I₀ + ε₀ := by
    rw [hinit_eq j]; split_ifs <;> linarith
  have hk_ge : v k / (n : ℝ) * I₀ ≤ maxIdxInit v d' k := by
    rw [hinit_eq k]; split_ifs <;> linarith
  have hdiv1 := div_le_div₀ (by have := hv0 j; positivity) hj_le
    (mul_pos (div_pos (hv0 k) hn_pos) hI0_pos) hk_ge
  have hsplit : (v j / (n : ℝ) * I₀ + ε₀) / (v k / (n : ℝ) * I₀) =
      v j / v k + (n : ℝ) * ε₀ / (v k * I₀) := by
    field_simp [hn_pos.ne', (hv0 k).ne', hI0_pos.ne']
  have hvjk : v j / v k ≤ c⁻¹ := by
    rw [div_le_iff₀ (hv0 k), inv_eq_one_div, one_div_mul_eq_div, le_div_iff₀ hc_pos, mul_comm]
    exact hcr j hj
  have hterm2 : (n : ℝ) * ε₀ / (v k * I₀) ≤ 2 * (n : ℝ) * ε₀ := by
    rw [div_le_iff₀ (by linarith)]; nlinarith [mul_nonneg hn_pos.le hε0_nn]
  have h6_le := six_mul_nat_rpow_neg_three_le hn hα hc.1
    (hε0_bound.trans (mul_le_mul_of_nonneg_left (min_le_right 1 _) (by positivity)))
  have hc_inv : 1 / 3 ≤ c⁻¹ := by
    rw [one_div, inv_le_inv₀ (by norm_num) hc_pos]; exact hc.2.le
  have hadd : c⁻¹ + 2 * (n : ℝ) * ε₀ ≤ c⁻¹ * (1 + 6 * (n : ℝ) * ε₀) := by
    nlinarith [mul_nonneg hn_pos.le hε0_nn]
  have hexp : 1 + 6 * (n : ℝ) * ε₀ ≤
      Real.exp ((n : ℝ)⁻¹ * (2 : ℝ) ^ (-(α + 7)) * Real.logb 2 c) :=
    (by linarith [Real.add_one_le_exp (6 * (n : ℝ) * ε₀)] :
      1 + 6 * (n : ℝ) * ε₀ ≤ Real.exp (6 * (n : ℝ) * ε₀)).trans (Real.exp_le_exp.2 h6_le)
  have hle1 : maxIdxInit v d' j / maxIdxInit v d' k ≤ c⁻¹ * (1 + 6 * (n : ℝ) * ε₀) := by
    linarith [hdiv1, hsplit]
  exact hle1.trans (mul_le_mul_of_nonneg_left hexp (inv_nonneg.2 hc_pos.le))

private lemma maxIdx_step_ratio_split {n : ℕ} [NeZero n] (hn : 2 ≤ n) {k : Fin n}
    {c α M : ℝ} (hc : c ∈ Set.Ioo (1 : ℝ) 3) (hα : 0 < α) {d m : ℕ}
    {b : Fin n → ℝ} (hb0 : ∀ i, 0 < b i) (hM1 : M ≤ 1) (hrM : ∀ j ≠ k, b j / b k ≤ M)
    (hδ_bound : 1 - (∑ x : Fin n, b x ^ m) * goldschmidtInv (∑ x : Fin n, b x ^ m) d ≤
      (n : ℝ) ^ (-3 : ℝ) * (2 : ℝ) ^ (-(2 * α + 10)) * min 1 (Real.logb 2 c)) :
    (∀ j ≠ k, maxIdxStep d m b j / maxIdxStep d m b k ≤
      (2 : ℝ) ^ (-(α + Real.logb 2 n + 1))) ∨
      (∀ j ≠ k, maxIdxStep d m b j / maxIdxStep d m b k ≤
        M ^ m * Real.exp ((n : ℝ)⁻¹ * (2 : ℝ) ^ (-(α + 7)) * Real.logb 2 c)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hble_bk : ∀ x : Fin n, b x ≤ b k := fun x ↦ by
    by_cases hxk : x = k
    · subst hxk; exact le_rfl
    · exact ((div_le_iff₀ (hb0 k)).1 (hrM x hxk)).trans (mul_le_of_le_one_left (hb0 k).le hM1)
  set S := ∑ x : Fin n, b x ^ m
  have hS0 : 0 < S := Finset.sum_pos (fun x _ ↦ pow_pos (hb0 x) m) Finset.univ_nonempty
  have hS_le_n : S ≤ (n : ℝ) * b k ^ m :=
    (Finset.sum_le_sum fun x _ ↦ pow_le_pow_left₀ (hb0 x).le (hble_bk x) m).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  set I := goldschmidtInv S d
  set δ := 1 - S * I
  have hδ0 : 0 ≤ δ := goldschmidtInv_error_nonneg S d
  have hδ_tiny : δ ≤ 1 / 4 :=
    (((hδ_bound.trans (mul_le_mul_of_nonneg_left (min_le_left 1 _)
      (by positivity))).trans_eq (mul_one _)).trans (nat_rpow_neg_three_mul_le hn hα)).trans
      (by norm_num)
  have hIeq : I = (1 - δ) / S := by dsimp [δ]; field_simp [hS0.ne']; ring
  have hstep_eq : ∀ x : Fin n, maxIdxStep d m b x =
      b x ^ m / S * (1 - δ) + if (x : ℕ) = n - 1 then δ else 0 := fun x ↦ by
    change normalizeLast (fun y ↦ b y ^ m * I) x = _
    rw [normalizeLast_eq_add, show ∑ y : Fin n, b y ^ m * I = S * I by rw [← Finset.sum_mul],
      hIeq]
    have heq1 : b x ^ m * ((1 - δ) / S) = b x ^ m / S * (1 - δ) := by ring
    have heq2 : 1 - S * ((1 - δ) / S) = δ := by field_simp [hS0.ne']; ring
    rw [heq1, heq2]
  have hratio_step : ∀ j ≠ k, maxIdxStep d m b j / maxIdxStep d m b k ≤
      M ^ m + (4 / 3 : ℝ) * (n : ℝ) * δ := fun j hj ↦ by
    have hj_le : maxIdxStep d m b j ≤ b j ^ m / S * (1 - δ) + δ := by
      rw [hstep_eq j]; split_ifs <;> linarith
    have hk_ge : b k ^ m / S * (1 - δ) ≤ maxIdxStep d m b k := by
      rw [hstep_eq k]; split_ifs <;> linarith
    have hnum_nn : 0 ≤ b j ^ m / S * (1 - δ) + δ :=
      add_nonneg (mul_nonneg (div_nonneg (pow_nonneg (hb0 j).le m) hS0.le) (by linarith)) hδ0
    have h1 := div_le_div₀ hnum_nn hj_le
      (mul_pos (div_pos (pow_pos (hb0 k) m) hS0) (by linarith)) hk_ge
    have h2 : (b j ^ m / S * (1 - δ) + δ) / (b k ^ m / S * (1 - δ)) =
        (b j / b k) ^ m + (S / b k ^ m) * δ / (1 - δ) := by
      have hbk : b k ^ m ≠ 0 := (pow_pos (hb0 k) m).ne'
      field_simp [hS0.ne', hbk, (by linarith : 1 - δ ≠ 0)]; rw [div_pow]; field_simp [hbk]
    have h3 : (b j / b k) ^ m ≤ M ^ m :=
      pow_le_pow_left₀ (div_nonneg (hb0 j).le (hb0 k).le) (hrM j hj) m
    have hSbk : S / b k ^ m ≤ n := (div_le_iff₀ (pow_pos (hb0 k) m)).2 (by linarith)
    have h4 : (S / b k ^ m) * δ / (1 - δ) ≤ (4 / 3 : ℝ) * (n : ℝ) * δ :=
      (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hSbk hδ0)
        (by norm_num : (0 : ℝ) < 3 / 4) (by linarith)).trans_eq (by ring)
    linarith
  have htarget_eq1 : (2 : ℝ) ^ (-(α + Real.logb 2 n + 1)) =
      2 * (2 : ℝ) ^ (-(α + Real.logb 2 n + 2)) := by
    rw [mul_comm, ← Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring
  by_cases hsmall : M ^ m ≤ (2 : ℝ) ^ (-(α + Real.logb 2 n + 2))
  · left; intro j hj
    have h43 := four_thirds_nat_rpow_neg_three_le_small hn hα
      ((hδ_bound.trans (mul_le_mul_of_nonneg_left (min_le_left 1 _) (by positivity))).trans_eq
        (mul_one _))
    linarith [hratio_step j hj]
  · right; push Not at hsmall
    have hMm_pos : 0 < M ^ m := lt_trans (by positivity) hsmall
    have h43 := four_thirds_nat_rpow_neg_three_le_big hn hc.1 hsmall
      (hδ_bound.trans (mul_le_mul_of_nonneg_left (min_le_right 1 _) (by positivity)))
    intro j hj
    set η₁ := (n : ℝ)⁻¹ * (2 : ℝ) ^ (-(α + 7)) * Real.logb 2 c
    have hle : maxIdxStep d m b j / maxIdxStep d m b k ≤ M ^ m * (1 + η₁) := by
      linarith [hratio_step j hj]
    exact hle.trans (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp η₁]) hMm_pos.le)

private lemma maxIdx_norm_of_ratio_le {n : ℕ} (hn : 2 ≤ n) {k : Fin n} {α : ℝ}
    {b : Fin n → ℝ} (hb_mem : ∀ i, b i ∈ Set.Ioo (0 : ℝ) 1) (hb1 : ∑ i : Fin n, b i = 1)
    (hbt_ratio : ∀ j ≠ k, b j / b k ≤ (2 : ℝ) ^ (-(α + Real.logb 2 n + 1))) :
    ‖b - stdBasis k‖ < (2 : ℝ) ^ (-α) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  set M_small : ℝ := (2 : ℝ) ^ (-(α + Real.logb 2 n + 1))
  have hsum_erase : 1 - b k = ∑ j ∈ Finset.univ.erase k, b j := by
    linarith [Finset.add_sum_erase Finset.univ b (Finset.mem_univ k)]
  have h1_sub_bk : 1 - b k < (2 : ℝ) ^ (-α) := by
    have hle_sum : ∑ j ∈ Finset.univ.erase k, b j ≤ ∑ _j ∈ Finset.univ.erase k, M_small :=
      Finset.sum_le_sum fun j hj ↦
        ((div_le_iff₀ (hb_mem k).1).1 (hbt_ratio j (Finset.mem_erase.1 hj).1)).trans
          (mul_le_of_le_one_right (Real.rpow_nonneg (by norm_num) _) (hb_mem k).2.le)
    have hcard_lt : ((Finset.univ.erase k : Finset (Fin n)).card : ℝ) < n := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
      exact_mod_cast (by omega : n - 1 < n)
    have hprod_lt := mul_lt_mul_of_pos_right hcard_lt
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-(α + Real.logb 2 n + 1)))
    have hn_Msmall : (n : ℝ) * M_small = (2 : ℝ) ^ (-(α + 1)) := by
      dsimp [M_small]
      nth_rw 1 [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hn_pos]
      rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    have h2lt : (2 : ℝ) ^ (-(α + 1)) < (2 : ℝ) ^ (-α) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    rw [Finset.sum_const, nsmul_eq_mul] at hle_sum; linarith
  rw [pi_norm_lt_iff (Real.rpow_pos_of_pos (by norm_num) (-α))]
  intro i; rw [Pi.sub_apply, Real.norm_eq_abs]
  by_cases hik : i = k
  · subst hik; rw [stdBasis_self, abs_sub_comm, abs_of_pos (sub_pos.2 (hb_mem i).2)]
    exact h1_sub_bk
  · rw [stdBasis_ne hik, sub_zero, abs_of_pos (hb_mem i).1]
    have hle_sum : b i ≤ ∑ j ∈ Finset.univ.erase k, b j :=
      Finset.single_le_sum (fun j _ ↦ (hb_mem j).1.le)
        (Finset.mem_erase.2 ⟨hik, Finset.mem_univ i⟩)
    linarith

/-- Repaired error bound for `maxIdxApprox` (Cheon et al., 2019): for `2 ≤ n`, vector
`v : Fin n → ℝ` with distinct coordinates in `[1 / 2, 3 / 2)` and maximum-to-other ratio at
least `c ∈ (1, 3)` (`∀ j ≠ k, c * v j ≤ v k` where `k = maxidx v`), sufficient parameters
`t` and `min d d'` guarantee `‖maxIdxApprox v d d' m t - stdBasis k‖ < 2 ^ (-α)`. -/
theorem maxIdxApprox_error_bound {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {v : Fin n → ℝ} (hv : ∀ i, v i ∈ Set.Ico (1 / 2 : ℝ) (3 / 2))
    (hdist : DistinctCoords v) {k : Fin n} (hk : k = maxidx v)
    {c α : ℝ} (hc : c ∈ Set.Ioo (1 : ℝ) 3) (hcr : ∀ j ≠ k, c * v j ≤ v k)
    (hα : 0 < α) {d d' m t : ℕ} (hm : 2 ≤ m)
    (ht : (t : ℝ) ≥ (Real.logb 2 (α + Real.logb 2 n + 2) - Real.logb 2 (Real.logb 2 c)) /
      Real.logb 2 m)
    (hd_min : min (d : ℝ) (d' : ℝ) ≥
      Real.logb 2 (2 * α + 10 + 3 * Real.logb 2 n + max 0 (-Real.logb 2 (Real.logb 2 c))) +
        ((m : ℝ) - 1) * Real.logb 2 n - 1) :
    ‖maxIdxApprox v d d' m t - stdBasis k‖ < (2 : ℝ) ^ (-α) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hlogn_ge1 : 1 ≤ Real.logb 2 n := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact (Real.logb_le_logb (by norm_num) (by norm_num) hn_pos).2 (by exact_mod_cast hn)
  have hc_pos : 0 < c := by linarith [hc.1]
  have hlogc_pos : 0 < Real.logb 2 c := Real.logb_pos (by norm_num) hc.1
  have hm_ge1 : 1 ≤ m := by omega
  have hmt_bound : α + Real.logb 2 n + 2 ≤ (m : ℝ) ^ t * Real.logb 2 c :=
    mt_logb_ge (by linarith) hc.1 hm ht
  set B := 2 * α + 10 + 3 * Real.logb 2 n + max 0 (-Real.logb 2 (Real.logb 2 c))
  have hB_pos : 0 < B := by positivity
  have hd_ge : (d : ℝ) ≥ Real.logb 2 B + ((m : ℝ) - 1) * Real.logb 2 n - 1 :=
    (min_le_left (d : ℝ) (d' : ℝ)).trans' hd_min
  have hd'_ge : (d' : ℝ) ≥ Real.logb 2 B + ((m : ℝ) - 1) * Real.logb 2 n - 1 :=
    (min_le_right (d : ℝ) (d' : ℝ)).trans' hd_min
  have hn_rpow_eq : ∀ s : ℝ, (2 : ℝ) ^ (s * Real.logb 2 n) = (n : ℝ) ^ s := fun s ↦ by
    rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hn_pos]
  have h3n : (2 : ℝ) ^ (-(2 * α + 10 + 3 * Real.logb 2 n)) =
      (n : ℝ) ^ (-3 : ℝ) * (2 : ℝ) ^ (-(2 * α + 10)) := by
    rw [show -(2 * α + 10 + 3 * Real.logb 2 n) = (-3 : ℝ) * Real.logb 2 n + -(2 * α + 10) by ring,
      Real.rpow_add (by norm_num), hn_rpow_eq]
  have hε0_bound_aux : B ≤ ((2 ^ (d' + 1) : ℕ) : ℝ) := by
    have : 0 ≤ ((m : ℝ) - 1) * Real.logb 2 n := by
      have : (2 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith
    simpa [Real.rpow_zero] using
      le_two_pow_mul_rpow (B := B) (S := 0) (d := d') hB_pos (by linarith)
  have hδ_bound_aux : B ≤ ((2 ^ (d + 1) : ℕ) : ℝ) * (n : ℝ) ^ (1 - (m : ℝ)) := by
    have hpow := le_two_pow_mul_rpow (B := B) (S := ((m : ℝ) - 1) * Real.logb 2 n) (d := d)
      hB_pos (by linarith)
    rwa [show -(((m : ℝ) - 1) * Real.logb 2 n) = (1 - (m : ℝ)) * Real.logb 2 n by ring,
      hn_rpow_eq] at hpow
  have hv0 : ∀ j, 0 < v j := fun j ↦ by linarith [(hv j).1]
  have havg_mem : ∑ j : Fin n, v j / (n : ℝ) ∈ Set.Ico (1 / 2 : ℝ) (3 / 2) := by
    refine ⟨?_, ?_⟩
    · rw [← sum_const_div_fin hn_pos (1 / 2)]
      exact Finset.sum_le_sum fun j _ ↦ div_le_div_of_nonneg_right (hv j).1 hn_pos.le
    · rw [← sum_const_div_fin hn_pos (3 / 2)]
      exact Finset.sum_lt_sum (fun j _ ↦ div_le_div_of_nonneg_right (hv j).2.le hn_pos.le)
        ⟨k, Finset.mem_univ k, div_lt_div_of_pos_right (hv k).2 hn_pos⟩
  have hu0_abs : |1 - ∑ j : Fin n, v j / (n : ℝ)| ≤ 1 / 2 :=
    abs_sub_le_iff.2 ⟨by linarith [havg_mem.1], by linarith [havg_mem.2]⟩
  have hε0_bound : 1 - (∑ j : Fin n, v j / (n : ℝ)) *
      goldschmidtInv (∑ j : Fin n, v j / (n : ℝ)) d' ≤
      (n : ℝ) ^ (-3 : ℝ) * (2 : ℝ) ^ (-(2 * α + 10)) * min 1 (Real.logb 2 c) :=
    (one_sub_mul_goldschmidtInv_le_abs hu0_abs d').trans
      ((two_rpow_neg_min_bound hc.1 hε0_bound_aux).trans_eq (by rw [h3n]))
  have hvk_gt_u0 : ∑ j : Fin n, v j / (n : ℝ) < v k := by
    have hlt_all : ∀ j ≠ k, v j < v k := fun j hj ↦ by subst hk; exact maxidx_spec hdist hj
    rcases fin_exists_ne_of_two_le hn k with ⟨j₀, hj₀⟩
    rw [← sum_const_div_fin hn_pos (v k)]
    refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨j₀, Finset.mem_univ j₀,
      div_lt_div_of_pos_right (hlt_all j₀ hj₀) hn_pos⟩
    by_cases hjk : j = k
    · subst hjk; exact le_rfl
    · exact div_le_div_of_nonneg_right (hlt_all j hjk).le hn_pos.le
  let r : ℕ → ℝ := fun i ↦
    let bi := maxIdxApprox v d d' m i
    Finset.sup' (Finset.univ.erase k) ⟨(fin_exists_ne_of_two_le hn k).choose,
      Finset.mem_erase.2 ⟨(fin_exists_ne_of_two_le hn k).choose_spec, Finset.mem_univ _⟩⟩
      fun j ↦ bi j / bi k
  have hr_eq_le : ∀ (i : ℕ) (M : ℝ), (∀ j ≠ k, maxIdxApprox v d d' m i j /
      maxIdxApprox v d d' m i k ≤ M) ↔ r i ≤ M := fun i M ↦
    ⟨fun h ↦ Finset.sup'_le _ _ fun j hj ↦ h j (Finset.mem_erase.1 hj).1,
     fun h j hj ↦ (Finset.le_sup' (fun x ↦ maxIdxApprox v d d' m i x / maxIdxApprox v d d' m i k)
       (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)).trans h⟩
  set η : ℝ := (n : ℝ)⁻¹ * (2 : ℝ) ^ (-(α + 7)) * Real.logb 2 c
  have hη_nn : 0 ≤ η := by positivity
  have hη_le : η ≤ (1 / 256 : ℝ) * Real.logb 2 c := by
    have h7 : (2 : ℝ) ^ (-(α + 7)) ≤ 1 / 128 := two_rpow_neg_le_of_le (k := 7) (by linarith)
      (by rw [Real.rpow_neg (by norm_num)]; norm_num)
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul (inv_nat_le_half hn) h7 (by positivity) (by norm_num)) hlogc_pos.le
    dsimp [η]; linarith
  have hr0 : r 0 ≤ c⁻¹ * Real.exp η :=
    (hr_eq_le 0 _).1 (maxIdx_init_ratio_le hn hv0 hc hcr hα hvk_gt_u0 havg_mem hε0_bound)
  set M_small : ℝ := (2 : ℝ) ^ (-(α + Real.logb 2 n + 1))
  have hstep_split : ∀ (i : ℕ) (M : ℝ), 0 ≤ M → M ≤ 1 → r i ≤ M →
      r (i + 1) ≤ M_small ∨ r (i + 1) ≤ M ^ m * Real.exp η := fun i M _ hM1 hrM ↦ by
    set b := maxIdxApprox v d d' m i
    have hb0 : ∀ j, 0 < b j := fun j ↦ (maxIdxApprox_mem_Ioo hn hv d d' hm_ge1 i j).1
    have hb1 : ∑ j : Fin n, b j = 1 := maxIdxApprox_sum_eq_one v d d' m i
    have hS1 : ∑ x : Fin n, b x ^ m ≤ 1 := (Finset.sum_le_sum fun x _ ↦
      pow_le_of_le_one (hb0 x).le (sum_eq_one_lt_one hn hb0 hb1 x).le (by omega)).trans_eq hb1
    have hSL : (n : ℝ) ^ (1 - (m : ℝ)) ≤ ∑ x : Fin n, b x ^ m :=
      sum_pow_ge_card_rpow (by omega) (fun x ↦ (hb0 x).le) hb1 m
    have hδ_bound : 1 - (∑ x : Fin n, b x ^ m) * goldschmidtInv (∑ x : Fin n, b x ^ m) d ≤
        (n : ℝ) ^ (-3 : ℝ) * (2 : ℝ) ^ (-(2 * α + 10)) * min 1 (Real.logb 2 c) :=
      (one_sub_mul_goldschmidtInv_le_two_rpow (Real.rpow_pos_of_pos hn_pos _) hSL hS1 d).trans
        ((two_rpow_neg_min_bound hc.1 hδ_bound_aux).trans_eq (by rw [h3n]))
    have hstep : maxIdxApprox v d d' m (i + 1) = maxIdxStep d m b := by
      rw [maxIdxApprox_apply, Function.iterate_succ_apply']; rfl
    rcases maxIdx_step_ratio_split hn hc hα hb0 hM1 ((hr_eq_le i M).2 hrM) hδ_bound with hL | hR
    · exact Or.inl ((hr_eq_le (i + 1) _).1 fun j hj ↦ by rw [hstep]; exact hL j hj)
    · exact Or.inr ((hr_eq_le (i + 1) _).1 fun j hj ↦ by rw [hstep]; exact hR j hj)
  have hM_big_le1 : ∀ i, c ^ (-((m : ℝ) ^ i)) *
      Real.exp ((m : ℝ) ^ i * η + (∑ s ∈ Finset.range i, (m : ℝ) ^ s) * η) ≤ 1 := fun i ↦
    m_big_le_one_of_two_eta hc_pos hm hη_nn hη_nn (by linarith)
  have hsmall_step : ∀ i, r i ≤ M_small → r (i + 1) ≤ M_small := fun i hri ↦ by
    have hlogc_lt2 : Real.logb 2 c < 2 := logb_two_lt_two hc_pos hc.2
    exact small_step_of_split hm (by linarith [hlogn_ge1])
      (by linarith [mul_le_mul_of_nonneg_right hlogc_lt2.le (by norm_num : (0 : ℝ) ≤ 1 / 256)])
      (hstep_split i M_small (Real.rpow_nonneg (by norm_num) _)
        (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)) hri)
  have hbt_ratio : ∀ j ≠ k, maxIdxApprox v d d' m t j / maxIdxApprox v d d' m t k ≤ M_small := by
    rw [hr_eq_le]
    rcases iter_ratio_recurrence hc_pos hr0 hM_big_le1 hsmall_step hstep_split t with
      hsmall | hbig
    · exact hsmall
    · exact hbig.trans ((m_big_collapse_le hc_pos hm hη_nn hη_nn).trans
        (Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (maxIdx_final_exponent_le (m := m) (t := t) hn hα hc.1 hmt_bound)))
  exact maxIdx_norm_of_ratio_le hn (fun i ↦ maxIdxApprox_mem_Ioo hn hv d d' hm_ge1 t i)
    (maxIdxApprox_sum_eq_one v d d' m t) hbt_ratio

end

end

end Papers.arxiv_2307_01923
