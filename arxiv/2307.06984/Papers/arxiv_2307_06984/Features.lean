module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tereso del Rio, Matthew England, "Data
   Augmentation for Mathematical Objects", arXiv:2307.06984, https://arxiv.org/abs/2307.06984.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_06984.CADSymmetry
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Florescu–England Polynomial-Set Features and Symmetry Laws

This module formalizes the algorithmic polynomial-set feature representation used in
Tereso del Rio and Matthew England, *Data Augmentation for Mathematical Objects*
(`arXiv:2307.06984`, Section 2.2, following Florescu & England 2019), together with its
exact behavior under variable permutations and variable negations.

## Main definitions

* `MonomialMetric`: base monomial metrics (`deg` = variable degree, `sv` = total monomial degree
  if the variable appears in the monomial and `0` otherwise).
* `AggOp`: list/multiset aggregation operations (`max`, `sum`, `avg`, `avgNonzero`).
* `FeatureSpec n`: specification of a feature for `n`-variable polynomial sets
  (cardinality `128 * n`, giving `384` features for `n = 3`).
* `polyFeature`, `evalFeature`: evaluation of a feature on a polynomial and on a finite set of
  polynomials.

## Main results

* `card_featureSpec_three`: there are `384` generated features for three-variable polynomial sets
  (Section 2.2).
* `evalFeature_renamePolySet`: permuting variables by `σ` acts equivariantly on the feature vector
  by permuting the variable index via `σ` (Sections 2.2 & 3).
* `evalFeature_negatePolySet`: substituting any subset of variables with their negatives leaves
  all degree-based features unchanged (Sections 2.2 & 5.3).
* `evalFeature_containsVarSpec`: the sum across polynomials of the sign of the sum of `x_i`-degrees
  equals the number of polynomials containing `x_i` (Section 2.2).
* `evalFeature_signBase_sv_eq_deg`, `evalFeature_signInner_eq`: exact algebraic redundancies
  explaining why many of the `384` generated features collapse identically.
-/

public section

open Function Set MvPolynomial

namespace Papers.arxiv_2307_06984

/-! ### Monomial metrics and aggregation operations -/

/-- Base per-monomial metric for a variable `x_i` (`arXiv:2307.06984`, Section 2.2):
* `deg`: degree of `x_i` in the monomial.
* `sv`: total degree of the monomial if `x_i` appears with positive degree, and `0` otherwise. -/
inductive MonomialMetric
  | deg
  | sv
  deriving DecidableEq

/-- Aggregation operation reducing a multiset of real values to a single scalar
(`arXiv:2307.06984`, Section 2.2). -/
inductive AggOp
  | max
  | sum
  | avg
  | avgNonzero
  deriving DecidableEq

/-- Canonical equivalence `MonomialMetric ≃ Fin 2`. -/
def monomialMetricEquivFin2 : MonomialMetric ≃ Fin 2 where
  toFun
    | .deg => 0
    | .sv => 1
  invFun
    | ⟨0, _⟩ => .deg
    | ⟨1, _⟩ => .sv
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by
    intro i
    fin_cases i <;> rfl

/-- Canonical equivalence `AggOp ≃ Fin 4`. -/
def aggOpEquivFin4 : AggOp ≃ Fin 4 where
  toFun
    | .max => 0
    | .sum => 1
    | .avg => 2
    | .avgNonzero => 3
  invFun
    | ⟨0, _⟩ => .max
    | ⟨1, _⟩ => .sum
    | ⟨2, _⟩ => .avg
    | ⟨3, _⟩ => .avgNonzero
  left_inv := by rintro (_ | _ | _ | _) <;> rfl
  right_inv := by
    intro i
    fin_cases i <;> rfl

instance : Fintype MonomialMetric :=
  Fintype.ofEquiv (Fin 2) monomialMetricEquivFin2.symm

instance : Fintype AggOp :=
  Fintype.ofEquiv (Fin 4) aggOpEquivFin4.symm

theorem card_monomialMetric : Fintype.card MonomialMetric = 2 := by
  rw [Fintype.card_congr monomialMetricEquivFin2, Fintype.card_fin]

theorem card_aggOp : Fintype.card AggOp = 4 := by
  rw [Fintype.card_congr aggOpEquivFin4, Fintype.card_fin]

/-- Evaluates a `MonomialMetric` on a monomial exponent vector `m : Fin n →₀ ℕ` at variable `i`. -/
def monomialMetricValue {n : ℕ} (metric : MonomialMetric) (i : Fin n)
    (m : Fin n →₀ ℕ) : ℕ :=
  match metric with
  | .deg => m i
  | .sv => if 0 < m i then m.sum (fun _ d ↦ d) else 0

@[simp]
theorem monomialMetricValue_deg {n : ℕ} (i : Fin n) (m : Fin n →₀ ℕ) :
    monomialMetricValue .deg i m = m i := by
  rfl

@[simp]
theorem monomialMetricValue_sv {n : ℕ} (i : Fin n) (m : Fin n →₀ ℕ) :
    monomialMetricValue .sv i m = if 0 < m i then m.sum (fun _ d ↦ d) else 0 := by
  rfl

/-- Both `deg` and `sv` are positive on a monomial `m` iff variable `i` appears in `m`. -/
theorem monomialMetricValue_pos_iff {n : ℕ} (metric : MonomialMetric) (i : Fin n)
    (m : Fin n →₀ ℕ) :
    0 < monomialMetricValue metric i m ↔ 0 < m i := by
  cases metric with
  | deg => rfl
  | sv =>
    simp only [monomialMetricValue_sv]
    split_ifs with h
    · refine ⟨fun _ ↦ h, fun _ ↦ ?_⟩
      have hmem : i ∈ m.support := Finsupp.mem_support_iff.mpr (Nat.pos_iff_ne_zero.mp h)
      have hle : m i ≤ m.sum (fun _ d ↦ d) :=
        Finset.single_le_sum (f := fun j ↦ m j) (fun _ _ ↦ Nat.zero_le _) hmem
      omega
    · simp [h]

/-- Both `deg` and `sv` transform equivariantly under variable permutation `σ`. -/
theorem monomialMetricValue_mapDomain {n : ℕ} (metric : MonomialMetric)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) (m : Fin n →₀ ℕ) :
    monomialMetricValue metric (σ i) (Finsupp.mapDomain σ m) =
      monomialMetricValue metric i m := by
  have hval : (Finsupp.mapDomain σ m) (σ i) = m i :=
    Finsupp.mapDomain_apply_of_injective σ.injective m i
  cases metric with
  | deg => exact hval
  | sv =>
    simp only [monomialMetricValue_sv, hval]
    split_ifs with h
    · rw [Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
    · rfl

/-- Real sign function returning `1` for positive reals, `-1` for negative reals, and `0`
for `0`. -/
noncomputable def realSign (r : ℝ) : ℝ :=
  if 0 < r then 1 else if r < 0 then -1 else 0

/-- Optionally applies `realSign` according to a boolean flag. -/
noncomputable def applySign (useSign : Bool) (r : ℝ) : ℝ :=
  if useSign then realSign r else r

@[simp]
theorem realSign_zero : realSign 0 = 0 := by
  simp [realSign]

theorem realSign_of_pos {r : ℝ} (hr : 0 < r) : realSign r = 1 := by
  simp [realSign, hr]

theorem realSign_of_neg {r : ℝ} (hr : r < 0) : realSign r = -1 := by
  simp [realSign, hr, not_lt.mpr hr.le]

theorem realSign_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ realSign r := by
  unfold realSign
  split_ifs with h1 h2
  · norm_num
  · linarith
  · norm_num

theorem realSign_eq_ite_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    realSign r = if 0 < r then 1 else 0 := by
  unfold realSign
  split_ifs with h1 h2
  · rfl
  · linarith
  · rfl

@[simp]
theorem applySign_false (r : ℝ) : applySign false r = r := by
  rfl

@[simp]
theorem applySign_true (r : ℝ) : applySign true r = realSign r := by
  rfl

theorem applySign_nonneg {useSign : Bool} {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ applySign useSign r := by
  cases useSign
  · exact hr
  · exact realSign_nonneg hr

/-- Applies an aggregation operation (`max`, `sum`, `avg`, or `avgNonzero`) to a finite multiset
of real numbers. On the empty multiset (or when no nonzero entries exist for `avgNonzero`), the
convention returns `0`. -/
noncomputable def applyAggOp (op : AggOp) (M : Multiset ℝ) : ℝ := by
  classical
  exact match op with
  | .max => if h : M.toFinset.Nonempty then M.toFinset.max' h else 0
  | .sum => M.sum
  | .avg => M.sum / (M.card : ℝ)
  | .avgNonzero =>
    let M' := M.filter (· ≠ 0)
    M'.sum / (M'.card : ℝ)

@[simp]
theorem applyAggOp_sum (M : Multiset ℝ) : applyAggOp .sum M = M.sum := by
  rfl

@[simp]
theorem applyAggOp_avg (M : Multiset ℝ) : applyAggOp .avg M = M.sum / (M.card : ℝ) := by
  rfl

/-- For a multiset of nonnegative reals, `applyAggOp op M` is nonnegative. -/
theorem applyAggOp_nonneg (op : AggOp) {M : Multiset ℝ} (hM : ∀ x ∈ M, 0 ≤ x) :
    0 ≤ applyAggOp op M := by
  classical
  cases op with
  | max =>
    simp only [applyAggOp]
    split_ifs with hne
    · exact hM _ (Multiset.mem_toFinset.mp (Finset.max'_mem M.toFinset hne))
    · rfl
  | sum =>
    exact Multiset.sum_nonneg hM
  | avg =>
    exact div_nonneg (Multiset.sum_nonneg hM) (Nat.cast_nonneg _)
  | avgNonzero =>
    simp only [applyAggOp]
    exact div_nonneg
      (Multiset.sum_nonneg fun x hx ↦ hM x (Multiset.mem_of_mem_filter hx))
      (Nat.cast_nonneg _)

private theorem sum_pos_iff_exists_pos {M : Multiset ℝ} (hM : ∀ x ∈ M, 0 ≤ x) :
    0 < M.sum ↔ ∃ x ∈ M, 0 < x := by
  constructor
  · intro hpos
    by_contra h
    push Not at h
    have hall : ∀ x ∈ M, x = 0 := fun x hx ↦ le_antisymm (h x hx) (hM x hx)
    have hzero : M.sum = 0 := Multiset.sum_eq_zero hall
    linarith
  · rintro ⟨x, hx, hpos⟩
    have hsum : M.sum = x + (M.erase x).sum := by
      rw [← Multiset.sum_cons, Multiset.cons_erase hx]
    rw [hsum]
    have hrest : 0 ≤ (M.erase x).sum :=
      Multiset.sum_nonneg fun y hy ↦ hM y (Multiset.mem_of_mem_erase hy)
    linarith

/-- For a multiset of nonnegative reals, `applyAggOp op M > 0` iff `M` contains a strictly
positive element, uniformly across all four aggregation operations. -/
theorem applyAggOp_pos_iff_exists_pos (op : AggOp) {M : Multiset ℝ} (hM : ∀ x ∈ M, 0 ≤ x) :
    0 < applyAggOp op M ↔ ∃ x ∈ M, 0 < x := by
  classical
  cases op with
  | max =>
    simp only [applyAggOp]
    split_ifs with hne
    · constructor
      · intro hpos
        exact ⟨_, Multiset.mem_toFinset.mp (Finset.max'_mem M.toFinset hne), hpos⟩
      · rintro ⟨x, hx, hpos⟩
        exact lt_of_lt_of_le hpos (Finset.le_max' M.toFinset x (Multiset.mem_toFinset.mpr hx))
    · constructor
      · intro h; exact (lt_irrefl 0 h).elim
      · rintro ⟨x, hx, _⟩
        exact (hne ⟨x, Multiset.mem_toFinset.mpr hx⟩).elim
  | sum =>
    exact sum_pos_iff_exists_pos hM
  | avg =>
    simp only [applyAggOp_avg]
    constructor
    · intro hpos
      by_cases hcard : M.card = 0
      · simp [hcard] at hpos
      · have hc : (0 : ℝ) < (M.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard)
        have hsum : 0 < M.sum := (div_pos_iff_of_pos_right hc).mp hpos
        exact (sum_pos_iff_exists_pos hM).mp hsum
    · rintro ⟨x, hx, hpos⟩
      have hc : (0 : ℝ) < (M.card : ℝ) :=
        Nat.cast_pos.mpr (Multiset.card_pos_iff_exists_mem.mpr ⟨x, hx⟩)
      have hsum : 0 < M.sum := (sum_pos_iff_exists_pos hM).mpr ⟨x, hx, hpos⟩
      exact div_pos hsum hc
  | avgNonzero =>
    simp only [applyAggOp]
    set M' := M.filter (· ≠ 0)
    have hM' : ∀ x ∈ M', 0 ≤ x := fun x hx ↦ hM x (Multiset.mem_of_mem_filter hx)
    constructor
    · intro hpos
      by_cases hcard : M'.card = 0
      · simp [hcard] at hpos
      · have hc : (0 : ℝ) < (M'.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard)
        have hsum : 0 < M'.sum := (div_pos_iff_of_pos_right hc).mp hpos
        obtain ⟨x, hx', hxpos⟩ := (sum_pos_iff_exists_pos hM').mp hsum
        exact ⟨x, Multiset.mem_of_mem_filter hx', hxpos⟩
    · rintro ⟨x, hx, hpos⟩
      have hx' : x ∈ M' := Multiset.mem_filter.mpr ⟨hx, ne_of_gt hpos⟩
      have hc : (0 : ℝ) < (M'.card : ℝ) :=
        Nat.cast_pos.mpr (Multiset.card_pos_iff_exists_mem.mpr ⟨x, hx'⟩)
      have hsum : 0 < M'.sum := (sum_pos_iff_exists_pos hM').mpr ⟨x, hx', hpos⟩
      exact div_pos hsum hc

/-! ### Feature specifications and cardinality (`384` features for `n = 3`) -/

/-- Specification of a Florescu–England polynomial-set feature for `n` variables
(`arXiv:2307.06984`, Section 2.2):
1. Choose variable `var : Fin n` and base monomial metric `metric ∈ {deg, sv}`.
2. Optionally apply `sign` (`signBase`).
3. Aggregate across monomials of each polynomial using `innerOp`.
4. Optionally apply `sign` (`signInner`).
5. Aggregate across polynomials in the set using `outerOp`. -/
@[ext]
structure FeatureSpec (n : ℕ) where
  /-- Variable index `x_i`. -/
  var : Fin n
  /-- Base monomial metric (`deg` or `sv`). -/
  metric : MonomialMetric
  /-- Whether to apply `sign` to the monomial metric before inner aggregation. -/
  signBase : Bool
  /-- Inner aggregation across the monomials of a single polynomial. -/
  innerOp : AggOp
  /-- Whether to apply `sign` after inner aggregation. -/
  signInner : Bool
  /-- Outer aggregation across the polynomials in the set. -/
  outerOp : AggOp
  deriving DecidableEq

/-- Canonical product equivalence for `FeatureSpec n`. -/
def featureSpecEquivProd (n : ℕ) :
    FeatureSpec n ≃ Fin n × MonomialMetric × Bool × AggOp × Bool × AggOp where
  toFun s := (s.var, s.metric, s.signBase, s.innerOp, s.signInner, s.outerOp)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (n : ℕ) : Fintype (FeatureSpec n) :=
  Fintype.ofEquiv _ (featureSpecEquivProd n).symm

/-- For `n` variables, the feature specification space has `128 * n` features. -/
theorem card_featureSpec (n : ℕ) : Fintype.card (FeatureSpec n) = 128 * n := by
  rw [Fintype.card_congr (featureSpecEquivProd n)]
  simp only [Fintype.card_prod, Fintype.card_fin, card_monomialMetric, Fintype.card_bool,
    card_aggOp]
  ring

/-- For three-variable polynomial sets, the feature generator produces `384` features
(`arXiv:2307.06984`, Section 2.2, `main.tex:165`). -/
theorem card_featureSpec_three : Fintype.card (FeatureSpec 3) = 384 := by
  rw [card_featureSpec]

/-- Permuting the variable index of a feature specification by `σ : Equiv.Perm (Fin n)`. -/
def FeatureSpec.rename {n : ℕ} (σ : Equiv.Perm (Fin n)) (spec : FeatureSpec n) :
    FeatureSpec n :=
  { spec with var := σ spec.var }

@[simp]
theorem FeatureSpec.rename_one {n : ℕ} (spec : FeatureSpec n) :
    spec.rename (1 : Equiv.Perm (Fin n)) = spec := by
  cases spec
  rfl

theorem FeatureSpec.rename_mul {n : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin n)) (spec : FeatureSpec n) :
    spec.rename (σ₁ * σ₂) = (spec.rename σ₂).rename σ₁ := by
  cases spec
  rfl

/-- Evaluates the inner (per-polynomial) stage of feature `spec` on a polynomial `p`. -/
noncomputable def polyFeature {n : ℕ} (spec : FeatureSpec n)
    (p : MvPolynomial (Fin n) ℝ) : ℝ :=
  applySign spec.signInner <|
    applyAggOp spec.innerOp <|
      p.support.val.map fun m ↦
        applySign spec.signBase (monomialMetricValue spec.metric spec.var m : ℝ)

/-- Evaluates feature `spec` on a finite set of polynomials `F`. -/
noncomputable def evalFeature {n : ℕ} (F : Finset (MvPolynomial (Fin n) ℝ))
    (spec : FeatureSpec n) : ℝ :=
  applyAggOp spec.outerOp (F.val.map (polyFeature spec))

/-- When the outer aggregation is `sum`, `evalFeature` is the `Finset.sum` of `polyFeature` over
all polynomials in `F`. -/
theorem evalFeature_outerOp_sum {n : ℕ} (F : Finset (MvPolynomial (Fin n) ℝ))
    (spec : FeatureSpec n) (h : spec.outerOp = .sum) :
    evalFeature F spec = ∑ p ∈ F, polyFeature spec p := by
  unfold evalFeature
  rw [h, applyAggOp_sum]
  rfl

/-- Per-polynomial sum of `x_i`-degrees across monomials in `p.support`. -/
theorem polyFeature_deg_sum {n : ℕ} (i : Fin n) (outerOp : AggOp)
    (p : MvPolynomial (Fin n) ℝ) :
    polyFeature ⟨i, .deg, false, .sum, false, outerOp⟩ p = ∑ m ∈ p.support, (m i : ℝ) := by
  unfold polyFeature
  simp only [applySign_false, applyAggOp_sum, monomialMetricValue_deg]
  rfl

/-- Per-polynomial average of `x_i`-degrees across monomials in `p.support`. -/
theorem polyFeature_deg_avg {n : ℕ} (i : Fin n) (outerOp : AggOp)
    (p : MvPolynomial (Fin n) ℝ) :
    polyFeature ⟨i, .deg, false, .avg, false, outerOp⟩ p =
      (∑ m ∈ p.support, (m i : ℝ)) / (p.support.card : ℝ) := by
  unfold polyFeature
  simp only [applySign_false, applyAggOp_avg, monomialMetricValue_deg, Multiset.card_map]
  rfl

/-! ### Symmetry under variable permutation and negation -/

private theorem support_rename_eq_map {n : ℕ} (σ : Equiv.Perm (Fin n))
    (p : MvPolynomial (Fin n) ℝ) :
    (MvPolynomial.rename σ p).support =
      p.support.map ⟨Finsupp.mapDomain σ, Finsupp.mapDomain_injective σ.injective⟩ := by
  classical
  rw [MvPolynomial.support_rename_of_injective σ.injective]
  ext m
  simp

/-- The per-polynomial feature transforms equivariantly under variable permutation `σ`. -/
theorem polyFeature_rename {n : ℕ} (σ : Equiv.Perm (Fin n)) (spec : FeatureSpec n)
    (p : MvPolynomial (Fin n) ℝ) :
    polyFeature (spec.rename σ) (MvPolynomial.rename σ p) = polyFeature spec p := by
  unfold polyFeature
  have hsi : (spec.rename σ).signInner = spec.signInner := rfl
  have hiop : (spec.rename σ).innerOp = spec.innerOp := rfl
  have hsb : (spec.rename σ).signBase = spec.signBase := rfl
  have hm : (spec.rename σ).metric = spec.metric := rfl
  have hv : (spec.rename σ).var = σ spec.var := rfl
  rw [hsi, hiop, hsb, hm, hv, support_rename_eq_map σ p, Finset.map_val, Multiset.map_map]
  apply congrArg (applySign spec.signInner)
  apply congrArg (applyAggOp spec.innerOp)
  refine Multiset.map_congr rfl fun m _ ↦ ?_
  simp only [Function.comp_apply, Function.Embedding.coeFn_mk]
  rw [monomialMetricValue_mapDomain]

/-- **Equivariance of polynomial-set features under variable permutation** (`arXiv:2307.06984`,
Sections 2.2 & 3): permuting the variables in `F` by `σ` permutes the feature vector by moving
variable-`i` features to variable-`σ i` features. -/
theorem evalFeature_renamePolySet {n : ℕ} (σ : Equiv.Perm (Fin n))
    (F : Finset (MvPolynomial (Fin n) ℝ)) (spec : FeatureSpec n) :
    evalFeature (renamePolySet σ F) (spec.rename σ) = evalFeature F spec := by
  unfold evalFeature
  have ho : (spec.rename σ).outerOp = spec.outerOp := rfl
  rw [ho, renamePolySet_val, Multiset.map_map]
  apply congrArg (applyAggOp spec.outerOp)
  refine Multiset.map_congr rfl fun p _ ↦ ?_
  exact polyFeature_rename σ spec p

/-- Contravariant form of `evalFeature_renamePolySet`: evaluating `spec` on `renamePolySet σ F`
equals evaluating `spec.rename σ⁻¹` on `F`. -/
theorem evalFeature_renamePolySet_eq {n : ℕ} (σ : Equiv.Perm (Fin n))
    (F : Finset (MvPolynomial (Fin n) ℝ)) (spec : FeatureSpec n) :
    evalFeature (renamePolySet σ F) spec = evalFeature F (spec.rename σ⁻¹) := by
  have h : (spec.rename σ⁻¹).rename σ = spec := by
    rw [← FeatureSpec.rename_mul, mul_inv_cancel, FeatureSpec.rename_one]
  conv_lhs => rw [← h]
  exact evalFeature_renamePolySet σ F (spec.rename σ⁻¹)

/-- Every degree-based per-polynomial feature is invariant under variable negation. -/
theorem polyFeature_negatePolyHom {n : ℕ} (s : Fin n → Bool) (spec : FeatureSpec n)
    (p : MvPolynomial (Fin n) ℝ) :
    polyFeature spec (negatePolyHom s p) = polyFeature spec p := by
  unfold polyFeature
  rw [support_negatePolyHom]

/-- **Invariance of Florescu–England features under variable negation** (`arXiv:2307.06984`,
Sections 2.2 & 5.3): because the feature generator uses only monomial degrees (not coefficients),
substituting variables with their negatives preserves every generated feature identically. -/
theorem evalFeature_negatePolySet {n : ℕ} (s : Fin n → Bool)
    (F : Finset (MvPolynomial (Fin n) ℝ)) (spec : FeatureSpec n) :
    evalFeature (negatePolySet s F) spec = evalFeature F spec := by
  unfold evalFeature
  rw [negatePolySet_val, Multiset.map_map]
  apply congrArg (applyAggOp spec.outerOp)
  refine Multiset.map_congr rfl fun p _ ↦ ?_
  exact polyFeature_negatePolyHom s spec p

/-! ### Feature simplification and redundancy identities (Section 2.2) -/

/-- Whether a polynomial `p` contains variable `x_i` (i.e. some monomial in its support has
positive `x_i`-degree). -/
def polyContainsVar {n : ℕ} (i : Fin n) (p : MvPolynomial (Fin n) ℝ) : Prop :=
  ∃ m ∈ p.support, 0 < m i

theorem polyContainsVar_iff {n : ℕ} (i : Fin n) (p : MvPolynomial (Fin n) ℝ) :
    polyContainsVar i p ↔ ∃ m ∈ p.support, 0 < m i := by
  rfl

instance instDecidablePolyContainsVar {n : ℕ} (i : Fin n) (p : MvPolynomial (Fin n) ℝ) :
    Decidable (polyContainsVar i p) :=
  decidable_of_iff (∃ m ∈ p.support, 0 < m i) (polyContainsVar_iff i p).symm

/-- Whenever `signInner = true`, `polyFeature spec p` reduces to the `{0, 1}` indicator of whether
`p` contains variable `spec.var`, independently of `metric`, `signBase`, and `innerOp`. -/
theorem polyFeature_signInner_true {n : ℕ} (spec : FeatureSpec n) (hsi : spec.signInner = true)
    (p : MvPolynomial (Fin n) ℝ) :
    polyFeature spec p = if polyContainsVar spec.var p then 1 else 0 := by
  unfold polyFeature
  rw [hsi, applySign_true]
  set M := p.support.val.map fun m ↦
    applySign spec.signBase (monomialMetricValue spec.metric spec.var m : ℝ)
  have hM : ∀ x ∈ M, 0 ≤ x := by
    intro x hx
    rcases Multiset.mem_map.mp hx with ⟨m, _, rfl⟩
    exact applySign_nonneg (Nat.cast_nonneg _)
  have hnn : 0 ≤ applyAggOp spec.innerOp M := applyAggOp_nonneg spec.innerOp hM
  rw [realSign_eq_ite_of_nonneg hnn]
  have hiff : 0 < applyAggOp spec.innerOp M ↔ polyContainsVar spec.var p := by
    rw [applyAggOp_pos_iff_exists_pos spec.innerOp hM, polyContainsVar_iff]
    constructor
    · rintro ⟨x, hx, hpos⟩
      rcases Multiset.mem_map.mp hx with ⟨m, hm, rfl⟩
      refine ⟨m, hm, (monomialMetricValue_pos_iff spec.metric spec.var m).mp ?_⟩
      cases hsb : spec.signBase
      · rw [hsb, applySign_false] at hpos
        exact Nat.cast_pos.mp hpos
      · rw [hsb, applySign_true, realSign_eq_ite_of_nonneg (Nat.cast_nonneg _)] at hpos
        split_ifs at hpos with hgt
        · exact Nat.cast_pos.mp hgt
        · linarith
    · rintro ⟨m, hm, hmi⟩
      refine ⟨applySign spec.signBase (monomialMetricValue spec.metric spec.var m : ℝ),
        Multiset.mem_map.mpr ⟨m, hm, rfl⟩, ?_⟩
      have hmv : (0 : ℝ) < (monomialMetricValue spec.metric spec.var m : ℝ) :=
        Nat.cast_pos.mpr ((monomialMetricValue_pos_iff spec.metric spec.var m).mpr hmi)
      cases hsb : spec.signBase
      · simpa [hsb] using hmv
      · simp [realSign_of_pos hmv]
  by_cases hp : polyContainsVar spec.var p
  · simp [hp, hiff.mpr hp]
  · simp [hp, mt hiff.mp hp]

/-- The Section 2.2 feature: sum across polynomials of the sign of the sum of the degree of `x_i`
across monomials. -/
def containsVarSpec {n : ℕ} (i : Fin n) : FeatureSpec n :=
  ⟨i, .deg, false, .sum, true, .sum⟩

/-- **Section 2.2 simplification claim** (`arXiv:2307.06984`, `main.tex:163`): the sum across
polynomials of the sign of the sum of the degree of `x_i` across the monomials equals the number
of polynomials in `F` that contain variable `x_i`. -/
theorem evalFeature_containsVarSpec {n : ℕ} (F : Finset (MvPolynomial (Fin n) ℝ)) (i : Fin n) :
    evalFeature F (containsVarSpec i) = ((F.filter (polyContainsVar i)).card : ℝ) := by
  unfold evalFeature
  simp only [containsVarSpec, applyAggOp_sum]
  have hmap : F.val.map (polyFeature ⟨i, .deg, false, .sum, true, .sum⟩) =
      F.val.map (fun p ↦ if polyContainsVar i p then (1 : ℝ) else 0) :=
    Multiset.map_congr rfl fun p _ ↦ polyFeature_signInner_true _ rfl p
  rw [hmap]
  change ∑ p ∈ F, (if polyContainsVar i p then (1 : ℝ) else 0) = _
  simp [Finset.sum_boole]

/-- Whenever `signBase = true`, the `sv` and `deg` base metrics produce identical features on every
polynomial set `F` (accounting for systematic feature redundancies in Section 2.2). -/
theorem evalFeature_signBase_sv_eq_deg {n : ℕ} (F : Finset (MvPolynomial (Fin n) ℝ))
    (i : Fin n) (innerOp outerOp : AggOp) (signInner : Bool) :
    evalFeature F ⟨i, .sv, true, innerOp, signInner, outerOp⟩ =
      evalFeature F ⟨i, .deg, true, innerOp, signInner, outerOp⟩ := by
  unfold evalFeature polyFeature
  apply congrArg (applyAggOp outerOp)
  refine Multiset.map_congr rfl fun p _ ↦ ?_
  apply congrArg (applySign signInner)
  apply congrArg (applyAggOp innerOp)
  refine Multiset.map_congr rfl fun m _ ↦ ?_
  simp only [applySign_true, realSign_eq_ite_of_nonneg (Nat.cast_nonneg _), Nat.cast_pos,
    monomialMetricValue_pos_iff]

/-- Whenever `signInner = true`, all `16` combinations of `(metric, signBase, innerOp)` produce
identical features on every polynomial set `F`. -/
theorem evalFeature_signInner_eq {n : ℕ} (F : Finset (MvPolynomial (Fin n) ℝ))
    (spec₁ spec₂ : FeatureSpec n)
    (hvar : spec₁.var = spec₂.var) (houter : spec₁.outerOp = spec₂.outerOp)
    (hsi₁ : spec₁.signInner = true) (hsi₂ : spec₂.signInner = true) :
    evalFeature F spec₁ = evalFeature F spec₂ := by
  unfold evalFeature
  rw [houter]
  apply congrArg (applyAggOp spec₂.outerOp)
  refine Multiset.map_congr rfl fun p _ ↦ ?_
  rw [polyFeature_signInner_true spec₁ hsi₁ p, polyFeature_signInner_true spec₂ hsi₂ p, hvar]

end Papers.arxiv_2307_06984
