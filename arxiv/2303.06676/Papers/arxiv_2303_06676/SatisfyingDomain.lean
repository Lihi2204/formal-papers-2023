module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bohan Li, Shaowei Cai, "Local Search For
   SMT On Linear and Multilinear Real Arithmetic", arXiv:2303.06676,
   https://arxiv.org/abs/2303.06676. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06676.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Satisfying Domains for Linear and Multilinear Real Arithmetic (`arXiv:2303.06676`, Section 3.1)

Formalizes the affine specialization of linear and multilinear polynomials, literal and clause
satisfying domains `SD_l(x, ℓ)` and `SD_c(x, c)`, critical move threshold properties, and
upper/lower ray bounds `UB(x, c)` and `LB(x, c)` from Section 3.1 of Bohan Li and Shaowei Cai,
*Local Search For SMT On Linear and Multilinear Real Arithmetic* (`arXiv:2303.06676`,
`main.tex`).

## Main definitions

* `Papers.arxiv_2303_06676.polySlope`, `polyIntercept`: affine coefficients when fixing all
  variables except `x` (`main.tex:208`).
* `Papers.arxiv_2303_06676.litSatDomain`, `clauseSatDomain`: satisfying domains `SD_l(x, ℓ)`
  and `SD_c(x, c)` (Definition 4, `main.tex:216-220`).
* `Papers.arxiv_2303_06676.litUB`, `litLB`, `clauseUB`, `clauseLB`: symbolic upper and lower
  bounds `UB(x, c)` and `LB(x, c)` (`main.tex:222-223`).

## Main results

* `Papers.arxiv_2303_06676.evalReal_update_eq_affine`: any polynomial of degree at most `1` in
  `x` (in particular every linear or multilinear polynomial) becomes affine in `x` once all
  other variables are fixed (`main.tex:208`).
* `Papers.arxiv_2303_06676.criticalMove_satisfies_nonstrict` and
  `strict_literal_no_threshold`: threshold satisfaction for non-strict inequalities and absence
  of a threshold for strict inequalities (`main.tex:174-176, 204`).
* `Papers.arxiv_2303_06676.clauseSatDomain_eq_rays`: exact decomposition of `SD_c(x, c)` into
  `lowerRay (clauseUB α x c)` and `upperRay (clauseLB α x c)` for any falsified multilinear
  non-equality clause (`main.tex:222-223`).
* `Papers.arxiv_2303_06676.clauseUB_lt_current` and `current_lt_clauseLB`: every upper bound
  lies strictly below `α(x)` and every lower bound lies strictly above `α(x)` in `InfBound`.
* `Papers.arxiv_2303_06676.equality_not_ray_counterexample`: counterexample showing that a
  positive equality literal `(x = 5)` has singleton satisfying domain `{5}` and does not
  decompose into upper/lower rays (`main.tex:133, 222`).
-/

public section

namespace Papers.arxiv_2303_06676

/-! ### Multilinear Affine Specialization (`main.tex:208`) -/

/-- Affine slope `A(p, x, α) = p(α[x ↦ 1]) - p(α[x ↦ 0])` of polynomial `p` in variable `x`
with all other variables fixed by `α` (`main.tex:208`). -/
noncomputable def polySlope {X : Type*} [DecidableEq X] (p : MvPolynomial X ℚ) (x : X)
    (α : X → ℝ) : ℝ :=
  evalReal (Function.update α x 1) p - evalReal (Function.update α x 0) p

/-- Evaluation formula for `polySlope`. -/
theorem polySlope_eq {X : Type*} [DecidableEq X] (p : MvPolynomial X ℚ) (x : X) (α : X → ℝ) :
    polySlope p x α = evalReal (Function.update α x 1) p - evalReal (Function.update α x 0) p := by
  unfold polySlope; rfl

/-- Affine intercept `B(p, x, α) = p(α[x ↦ 0])` of polynomial `p` in variable `x` with all
other variables fixed by `α` (`main.tex:208`). -/
noncomputable def polyIntercept {X : Type*} [DecidableEq X] (p : MvPolynomial X ℚ) (x : X)
    (α : X → ℝ) : ℝ :=
  evalReal (Function.update α x 0) p

/-- Evaluation formula for `polyIntercept`. -/
theorem polyIntercept_eq {X : Type*} [DecidableEq X] (p : MvPolynomial X ℚ) (x : X) (α : X → ℝ) :
    polyIntercept p x α = evalReal (Function.update α x 0) p := by
  unfold polyIntercept; rfl

/-- Rational slope when the assignment is rational. -/
def polySlopeRat {X : Type*} [DecidableEq X] (p : MvPolynomial X ℚ) (x : X) (α : X → ℚ) : ℚ :=
  MvPolynomial.eval (Function.update α x 1) p - MvPolynomial.eval (Function.update α x 0) p

/-- Rational intercept when the assignment is rational. -/
def polyInterceptRat {X : Type*} [DecidableEq X] (p : MvPolynomial X ℚ) (x : X) (α : X → ℚ) : ℚ :=
  MvPolynomial.eval (Function.update α x 0) p

/-- On a rational assignment, `polyIntercept` equals the real cast of `polyInterceptRat`. -/
theorem polyIntercept_ratCast {X : Type*} [DecidableEq X] (p : MvPolynomial X ℚ) (x : X)
    (α : X → ℚ) :
    polyIntercept p x (fun y ↦ (α y : ℝ)) = (polyInterceptRat p x α : ℝ) := by
  unfold polyIntercept polyInterceptRat
  have hfn : Function.update (fun y ↦ (α y : ℝ)) x (0 : ℝ) =
      fun y ↦ ((Function.update α x (0 : ℚ) y : ℚ) : ℝ) := by
    funext y
    by_cases hy : y = x <;> simp [hy]
  rw [hfn, evalReal_comp_ratCast]

/-- On a rational assignment, `polySlope` equals the real cast of `polySlopeRat`. -/
theorem polySlope_ratCast {X : Type*} [DecidableEq X] (p : MvPolynomial X ℚ) (x : X)
    (α : X → ℚ) :
    polySlope p x (fun y ↦ (α y : ℝ)) = (polySlopeRat p x α : ℝ) := by
  unfold polySlope polySlopeRat
  have hfn1 : Function.update (fun y ↦ (α y : ℝ)) x (1 : ℝ) =
      fun y ↦ ((Function.update α x (1 : ℚ) y : ℚ) : ℝ) := by
    funext y
    by_cases hy : y = x <;> simp [hy]
  have hfn0 : Function.update (fun y ↦ (α y : ℝ)) x (0 : ℝ) =
      fun y ↦ ((Function.update α x (0 : ℚ) y : ℚ) : ℝ) := by
    funext y
    by_cases hy : y = x <;> simp [hy]
  rw [hfn1, hfn0, evalReal_comp_ratCast, evalReal_comp_ratCast, Rat.cast_sub]

private theorem monomial_update_affine {X : Type*} [DecidableEq X] (m : X →₀ ℕ) (c : ℚ)
    (x : X) (hm : m x ≤ 1) (α : X → ℝ) (v : ℝ) :
    evalReal (Function.update α x v) (MvPolynomial.monomial m c) =
      (evalReal (Function.update α x 1) (MvPolynomial.monomial m c) -
        evalReal (Function.update α x 0) (MvPolynomial.monomial m c)) * v +
      evalReal (Function.update α x 0) (MvPolynomial.monomial m c) := by
  simp only [evalReal_monomial, Finsupp.prod]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with h0 | h1
  · have hx : x ∉ m.support := by simp [Finsupp.mem_support_iff, h0]
    have hprod : ∀ w : ℝ, ∏ y ∈ m.support, Function.update α x w y ^ m y =
        ∏ y ∈ m.support, α y ^ m y := fun w ↦
      Finset.prod_congr rfl fun y hy ↦ by
        have hne : y ≠ x := fun h ↦ hx (h ▸ hy)
        simp [hne]
    rw [hprod v, hprod 1, hprod 0]
    ring
  · have hx : x ∈ m.support := by simp [Finsupp.mem_support_iff, h1]
    have hprod : ∀ w : ℝ, ∏ y ∈ m.support, Function.update α x w y ^ m y =
        w * ∏ y ∈ m.support.erase x, α y ^ m y := fun w ↦ by
      rw [← Finset.mul_prod_erase m.support _ hx]
      simp only [Function.update_self, h1, pow_one]
      congr 1
      refine Finset.prod_congr rfl fun y hy ↦ ?_
      have hne : y ≠ x := (Finset.mem_erase.mp hy).1
      simp [hne]
    rw [hprod v, hprod 1, hprod 0]
    ring

/-- Key structural fact (`main.tex:208`): if `p.degreeOf x ≤ 1` (in particular for any linear
or multilinear polynomial), then fixing all variables other than `x` makes `p` an affine
function `polySlope p x α * v + polyIntercept p x α` of `v`. -/
theorem evalReal_update_eq_affine {X : Type*} [DecidableEq X] {p : MvPolynomial X ℚ} {x : X}
    (hdeg : p.degreeOf x ≤ 1) (α : X → ℝ) (v : ℝ) :
    evalReal (Function.update α x v) p = polySlope p x α * v + polyIntercept p x α := by
  conv_lhs => rw [p.as_sum]
  unfold polySlope polyIntercept
  conv_rhs => rw [p.as_sum]
  simp only [evalReal_sum]
  rw [← Finset.sum_sub_distrib, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  exact monomial_update_affine m (p.coeff m) x (MvPolynomial.degreeOf_le_iff.mp hdeg m hm) α v

/-- Corollary of `evalReal_update_eq_affine` for multilinear polynomials (`main.tex:208`). -/
theorem evalReal_update_eq_affine_of_multilinear {X : Type*} [DecidableEq X]
    {p : MvPolynomial X ℚ} (hmul : IsMultilinearPoly p) (x : X) (α : X → ℝ) (v : ℝ) :
    evalReal (Function.update α x v) p = polySlope p x α * v + polyIntercept p x α :=
  evalReal_update_eq_affine (hmul.degreeOf_le_one x) α v

/-- If `x` does not appear in `p.vars`, updating `x` does not change `evalReal`. -/
theorem evalReal_update_of_not_mem_vars {X : Type*} [DecidableEq X] {p : MvPolynomial X ℚ}
    {x : X} (hx : x ∉ p.vars) (α : X → ℝ) (v : ℝ) :
    evalReal (Function.update α x v) p = evalReal α p := by
  refine evalReal_congr_vars fun y hy ↦ ?_
  have hne : y ≠ x := fun h ↦ hx (h ▸ hy)
  simp [hne]

/-- If `p` has degree at most `1` in `x` and zero slope at `α`, updating `x` leaves `evalReal`
constant and equal to `evalReal α p`. -/
theorem evalReal_update_of_slope_zero {X : Type*} [DecidableEq X] {p : MvPolynomial X ℚ}
    {x : X} (hdeg : p.degreeOf x ≤ 1) {α : X → ℝ} (hA : polySlope p x α = 0) (v : ℝ) :
    evalReal (Function.update α x v) p = evalReal α p := by
  have h1 := evalReal_update_eq_affine hdeg α v
  have h2 := evalReal_update_eq_affine hdeg α (α x)
  rw [Function.update_eq_self] at h2
  rw [hA, zero_mul, zero_add] at h1 h2
  exact h1.trans h2.symm

/-! ### Satisfying Domains (`main.tex:207-228`, Definition 4) -/

/-- Variable `x`'s satisfying domain to literal `ℓ` under assignment `α`:
`SD_l(x, ℓ) = {v : ℝ | ℓ holds under α[x ↦ v]}` (Definition 4, `main.tex:217`). -/
def litSatDomain {X P : Type*} [DecidableEq X] (α : Assignment X P) (x : X)
    (l : Literal X P) : Set ℝ :=
  {v : ℝ | l.Holds (α.updateReal x v)}

/-- Variable `x`'s satisfying domain to clause `c` under assignment `α`:
`SD_c(x, c) = ⋃_{ℓ ∈ c} SD_l(x, ℓ)` (Definition 4, `main.tex:218`). -/
def clauseSatDomain {X P : Type*} [DecidableEq X] (α : Assignment X P) (x : X)
    (c : Clause X P) : Set ℝ :=
  ⋃ l ∈ c, litSatDomain α x l

/-- Membership characterization of `litSatDomain`. -/
theorem mem_litSatDomain_iff {X P : Type*} [DecidableEq X] (α : Assignment X P) (x : X)
    (l : Literal X P) (v : ℝ) :
    v ∈ litSatDomain α x l ↔ l.Holds (α.updateReal x v) := Iff.rfl

/-- Membership characterization of `clauseSatDomain`: `v ∈ SD_c(x, c)` iff assigning `x ↦ v`
satisfies clause `c`. -/
theorem mem_clauseSatDomain_iff {X P : Type*} [DecidableEq X] (α : Assignment X P) (x : X)
    (c : Clause X P) (v : ℝ) :
    v ∈ clauseSatDomain α x c ↔ c.Holds (α.updateReal x v) := by
  simp [clauseSatDomain, litSatDomain, Clause.holds_iff]

/-- If literal `l` is falsified under `α` and `x` does not appear in `l`, its satisfying domain
in `x` is empty. -/
theorem litSatDomain_eq_empty_of_not_containsRealVar {X P : Type*} [DecidableEq X]
    {α : Assignment X P} {x : X} {l : Literal X P}
    (hf : ¬ l.Holds α) (hx : ¬ l.containsRealVar x) :
    litSatDomain α x l = ∅ := by
  ext v
  simp only [mem_litSatDomain_iff, Set.mem_empty_iff_false, iff_false]
  cases l with
  | prop p s =>
    simpa [Literal.holds_prop, Assignment.updateReal_boolVal] using hf
  | arith a s =>
    simp only [Literal.containsRealVar_arith] at hx
    have hev : evalReal (α.updateReal x v).realVal a.poly = evalReal α.realVal a.poly := by
      rw [Assignment.updateReal_realVal]
      exact evalReal_update_of_not_mem_vars hx α.realVal v
    cases s with
    | true =>
      simpa [Literal.holds_arith_true, Atom.holds_iff, hev] using hf
    | false =>
      simpa [Literal.holds_arith_false, Atom.holds_iff, hev] using hf

/-- For a falsified clause `c`, taking the union of `SD_l(x, ℓ)` over all literals `ℓ ∈ c`
agrees with restricting to literals in `c` where `x` appears (`main.tex:217-218`). -/
theorem clauseSatDomain_eq_biUnion_containsRealVar {X P : Type*} [DecidableEq X]
    {α : Assignment X P} {x : X} {c : Clause X P} (hf : ¬ c.Holds α) :
    clauseSatDomain α x c = ⋃ l ∈ c, ⋃ (_ : l.containsRealVar x), litSatDomain α x l := by
  ext v
  simp only [clauseSatDomain, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨l, hl, hv⟩
    refine ⟨l, hl, ?_, hv⟩
    by_contra hnx
    have hlf : ¬ l.Holds α := fun h ↦ hf ((Clause.holds_iff α c).mpr ⟨l, hl, h⟩)
    have hempty := litSatDomain_eq_empty_of_not_containsRealVar hlf hnx
    rw [hempty] at hv
    exact hv
  · rintro ⟨l, hl, _, hv⟩
    exact ⟨l, hl, hv⟩

/-! ### Critical Move Thresholds (`main.tex:174-176, 204`) -/

/-- Threshold value `(k - B) / A` where the affine specialization `A * v + B` of atom `a` in
variable `x` equals `a.rhs` (`main.tex:174-176, 204`). -/
noncomputable def atomThreshold {X : Type*} [DecidableEq X] (a : Atom X) (x : X)
    (α : X → ℝ) : ℝ :=
  ((a.rhs : ℝ) - polyIntercept a.poly x α) / polySlope a.poly x α

/-- Evaluation formula for `atomThreshold`. -/
theorem atomThreshold_eq {X : Type*} [DecidableEq X] (a : Atom X) (x : X) (α : X → ℝ) :
    atomThreshold a x α = ((a.rhs : ℝ) - polyIntercept a.poly x α) / polySlope a.poly x α := by
  unfold atomThreshold; rfl

/-- At the threshold value `atomThreshold a x α` (with nonzero slope), a multilinear polynomial
evaluates to `a.rhs`. -/
theorem evalReal_update_atomThreshold {X : Type*} [DecidableEq X] {a : Atom X} {x : X}
    (hmul : a.IsMultilinear) {α : X → ℝ} (hA : polySlope a.poly x α ≠ 0) :
    evalReal (Function.update α x (atomThreshold a x α)) a.poly = (a.rhs : ℝ) := by
  rw [evalReal_update_eq_affine_of_multilinear (Atom.isMultilinear_iff.mp hmul) x α, atomThreshold]
  field_simp [hA]
  ring

/-- Critical move soundness for non-strict inequalities and equalities (`main.tex:174-176, 204`):
assigning `x` to `atomThreshold a x α.realVal` satisfies any multilinear atom with `op ∈ {=, ≤, ≥}`
and nonzero slope. -/
theorem criticalMove_satisfies_nonstrict {X P : Type*} [DecidableEq X] {a : Atom X} {x : X}
    (hmul : a.IsMultilinear) {α : Assignment X P} (hA : polySlope a.poly x α.realVal ≠ 0)
    (hop : a.op = .eq ∨ a.op = .le ∨ a.op = .ge) :
    (Literal.arith a true).Holds (α.updateReal x (atomThreshold a x α.realVal)) := by
  rw [Literal.holds_arith_true, Atom.holds_iff, Assignment.updateReal_realVal,
    evalReal_update_atomThreshold hmul hA]
  rcases hop with h | h | h <;> rw [h] <;> simp

/-- Strict-inequality threshold failure (`main.tex:204`): for a strict multilinear inequality
(`op ∈ {<, >}`) with nonzero slope, the threshold value does NOT satisfy the literal, and
`litSatDomain` is an open ray with neither a maximum (when pointing left) nor a minimum (when
pointing right). -/
theorem strict_literal_no_threshold {X P : Type*} [DecidableEq X] {a : Atom X} {x : X}
    (hmul : a.IsMultilinear) {α : Assignment X P} (hA : polySlope a.poly x α.realVal ≠ 0)
    (hop : a.op = .lt ∨ a.op = .gt) :
    ¬ (Literal.arith a true).Holds (α.updateReal x (atomThreshold a x α.realVal)) ∧
      ((∀ v ∈ litSatDomain α x (.arith a true),
          ∃ w ∈ litSatDomain α x (.arith a true), v < w) ∨
       (∀ v ∈ litSatDomain α x (.arith a true),
          ∃ w ∈ litSatDomain α x (.arith a true), w < v)) := by
  have hmul' : IsMultilinearPoly a.poly := Atom.isMultilinear_iff.mp hmul
  constructor
  · rw [Literal.holds_arith_true, Atom.holds_iff, Assignment.updateReal_realVal,
      evalReal_update_atomThreshold hmul hA]
    rcases hop with h | h <;> rw [h] <;> simp
  · set A := polySlope a.poly x α.realVal
    set B := polyIntercept a.poly x α.realVal
    rcases lt_or_gt_of_ne hA with hneg | hpos
    · rcases hop with h | h
      · left
        intro v hv
        refine ⟨v + 1, ?_, by linarith⟩
        rw [mem_litSatDomain_iff, Literal.holds_arith_true, Atom.holds_iff, h,
          Assignment.updateReal_realVal, evalReal_update_eq_affine_of_multilinear hmul'] at hv ⊢
        simp only [RelOp.eval_lt] at hv ⊢
        nlinarith
      · right
        intro v hv
        refine ⟨v - 1, ?_, by linarith⟩
        rw [mem_litSatDomain_iff, Literal.holds_arith_true, Atom.holds_iff, h,
          Assignment.updateReal_realVal, evalReal_update_eq_affine_of_multilinear hmul'] at hv ⊢
        simp only [RelOp.eval_gt] at hv ⊢
        nlinarith
    · rcases hop with h | h
      · right
        intro v hv
        refine ⟨v - 1, ?_, by linarith⟩
        rw [mem_litSatDomain_iff, Literal.holds_arith_true, Atom.holds_iff, h,
          Assignment.updateReal_realVal, evalReal_update_eq_affine_of_multilinear hmul'] at hv ⊢
        simp only [RelOp.eval_lt] at hv ⊢
        nlinarith
      · left
        intro v hv
        refine ⟨v + 1, ?_, by linarith⟩
        rw [mem_litSatDomain_iff, Literal.holds_arith_true, Atom.holds_iff, h,
          Assignment.updateReal_realVal, evalReal_update_eq_affine_of_multilinear hmul'] at hv ⊢
        simp only [RelOp.eval_gt] at hv ⊢
        nlinarith

/-- For a positive multilinear equality literal with nonzero slope, `SD_l(x, ℓ)` is the
singleton `{atomThreshold a x α.realVal}`. -/
theorem litSatDomain_eq_singleton {X P : Type*} [DecidableEq X] {a : Atom X} {x : X}
    (hmul : a.IsMultilinear) (hop : a.op = .eq) {α : Assignment X P}
    (hA : polySlope a.poly x α.realVal ≠ 0) :
    litSatDomain α x (.arith a true) = {atomThreshold a x α.realVal} := by
  ext v
  rw [mem_litSatDomain_iff, Literal.holds_arith_true, Atom.holds_iff,
    Assignment.updateReal_realVal,
    evalReal_update_eq_affine_of_multilinear (Atom.isMultilinear_iff.mp hmul), hop,
    RelOp.eval_eq, Set.mem_singleton_iff, atomThreshold]
  constructor
  · intro hv
    field_simp [hA]
    linarith
  · intro hv
    rw [hv]
    field_simp [hA]
    ring

/-! ### Exact Upper and Lower Bounds `UB(x, c)` and `LB(x, c)` (`main.tex:222-223`) -/

/-- Set represented by an optional upper bound (`none ↦ ∅`, `some u ↦ lowerRay u`). -/
def optLowerRay : Option InfBound → Set ℝ
  | none => ∅
  | some u => lowerRay u

/-- Set represented by an optional lower bound (`none ↦ ∅`, `some l ↦ upperRay l`). -/
def optUpperRay : Option InfBound → Set ℝ
  | none => ∅
  | some l => upperRay l

/-- Combining two optional upper bounds by taking their maximum (union of lower rays). -/
noncomputable def mergeUB : Option InfBound → Option InfBound → Option InfBound
  | none, b => b
  | a, none => a
  | some u₁, some u₂ => some (max u₁ u₂)

/-- Combining two optional lower bounds by taking their minimum (union of upper rays). -/
noncomputable def mergeLB : Option InfBound → Option InfBound → Option InfBound
  | none, b => b
  | a, none => a
  | some l₁, some l₂ => some (min l₁ l₂)

/-- `mergeUB` with `none` on the left. -/
@[simp] theorem mergeUB_none_left (b : Option InfBound) : mergeUB none b = b := by
  cases b <;> unfold mergeUB <;> rfl

/-- `mergeUB` with `none` on the right. -/
@[simp] theorem mergeUB_none_right (a : Option InfBound) : mergeUB a none = a := by
  cases a <;> unfold mergeUB <;> rfl

/-- `mergeUB` of two `some` values takes their maximum. -/
@[simp] theorem mergeUB_some (u₁ u₂ : InfBound) :
    mergeUB (some u₁) (some u₂) = some (max u₁ u₂) := by
  unfold mergeUB; rfl

/-- `mergeLB` with `none` on the left. -/
@[simp] theorem mergeLB_none_left (b : Option InfBound) : mergeLB none b = b := by
  cases b <;> unfold mergeLB <;> rfl

/-- `mergeLB` with `none` on the right. -/
@[simp] theorem mergeLB_none_right (a : Option InfBound) : mergeLB a none = a := by
  cases a <;> unfold mergeLB <;> rfl

/-- `mergeLB` of two `some` values takes their minimum. -/
@[simp] theorem mergeLB_some (l₁ l₂ : InfBound) :
    mergeLB (some l₁) (some l₂) = some (min l₁ l₂) := by
  unfold mergeLB; rfl

/-- `optLowerRay` maps `mergeUB` to set union. -/
theorem optLowerRay_mergeUB (a b : Option InfBound) :
    optLowerRay (mergeUB a b) = optLowerRay a ∪ optLowerRay b := by
  cases a <;> cases b <;> simp [mergeUB, optLowerRay, lowerRay_union]

/-- `optUpperRay` maps `mergeLB` to set union. -/
theorem optUpperRay_mergeLB (a b : Option InfBound) :
    optUpperRay (mergeLB a b) = optUpperRay a ∪ optUpperRay b := by
  cases a <;> cases b <;> simp [mergeLB, optUpperRay, upperRay_union]

/-- `mergeUB` preserves `InfBound.IsUpperBound`. -/
theorem mergeUB_isUpperBound {a b : Option InfBound}
    (ha : ∀ u, a = some u → u.IsUpperBound) (hb : ∀ u, b = some u → u.IsUpperBound) :
    ∀ u, mergeUB a b = some u → u.IsUpperBound := by
  cases a with
  | none => exact hb
  | some u₁ =>
    cases b with
    | none => exact ha
    | some u₂ =>
      intro u hu
      simp only [mergeUB, Option.some.injEq] at hu
      subst hu
      rcases max_choice u₁ u₂ with hmax | hmax <;> rw [hmax]
      · exact ha u₁ rfl
      · exact hb u₂ rfl

/-- `mergeLB` preserves `InfBound.IsLowerBound`. -/
theorem mergeLB_isLowerBound {a b : Option InfBound}
    (ha : ∀ l, a = some l → l.IsLowerBound) (hb : ∀ l, b = some l → l.IsLowerBound) :
    ∀ l, mergeLB a b = some l → l.IsLowerBound := by
  cases a with
  | none => exact hb
  | some l₁ =>
    cases b with
    | none => exact ha
    | some l₂ =>
      intro l hl
      simp only [mergeLB, Option.some.injEq] at hl
      subst hl
      rcases min_choice l₁ l₂ with hmin | hmin <;> rw [hmin]
      · exact ha l₁ rfl
      · exact hb l₂ rfl

/-- Symbolic upper bound `UB_l(x, ℓ)` for a multilinear ray literal (`main.tex:222-223`). -/
noncomputable def litUB {X P : Type*} [DecidableEq X] (α : Assignment X P) (x : X) :
    Literal X P → Option InfBound
  | .prop _ _ => none
  | .arith a sign =>
    let A := polySlope a.poly x α.realVal
    let t := atomThreshold a x α.realVal
    if A > 0 then
      match a.op, sign with
      | .le, true => some ⟨t, .zero⟩
      | .gt, false => some ⟨t, .zero⟩
      | .lt, true => some ⟨t, .neg⟩
      | .ge, false => some ⟨t, .neg⟩
      | .eq, false => some ⟨t, .neg⟩
      | _, _ => none
    else if A < 0 then
      match a.op, sign with
      | .ge, true => some ⟨t, .zero⟩
      | .lt, false => some ⟨t, .zero⟩
      | .gt, true => some ⟨t, .neg⟩
      | .le, false => some ⟨t, .neg⟩
      | .eq, false => some ⟨t, .neg⟩
      | _, _ => none
    else none

/-- Symbolic lower bound `LB_l(x, ℓ)` for a multilinear ray literal (`main.tex:222-223`). -/
noncomputable def litLB {X P : Type*} [DecidableEq X] (α : Assignment X P) (x : X) :
    Literal X P → Option InfBound
  | .prop _ _ => none
  | .arith a sign =>
    let A := polySlope a.poly x α.realVal
    let t := atomThreshold a x α.realVal
    if A > 0 then
      match a.op, sign with
      | .ge, true => some ⟨t, .zero⟩
      | .lt, false => some ⟨t, .zero⟩
      | .gt, true => some ⟨t, .pos⟩
      | .le, false => some ⟨t, .pos⟩
      | .eq, false => some ⟨t, .pos⟩
      | _, _ => none
    else if A < 0 then
      match a.op, sign with
      | .le, true => some ⟨t, .zero⟩
      | .gt, false => some ⟨t, .zero⟩
      | .lt, true => some ⟨t, .pos⟩
      | .ge, false => some ⟨t, .pos⟩
      | .eq, false => some ⟨t, .pos⟩
      | _, _ => none
    else none

/-- Every upper bound returned by `litUB` is a valid upper bound (`sign ≠ .pos`). -/
theorem litUB_isUpperBound {X P : Type*} [DecidableEq X] (α : Assignment X P) (x : X)
    (l : Literal X P) : ∀ u, litUB α x l = some u → u.IsUpperBound := by
  intro u hu
  cases l with
  | prop _ _ => simp [litUB] at hu
  | arith a sign =>
    dsimp only [litUB] at hu
    split_ifs at hu with hpos hneg
    · cases hop : a.op <;> cases sign <;>
        simp only [hop, Option.some.injEq, reduceCtorEq] at hu <;> subst hu <;> simp
    · cases hop : a.op <;> cases sign <;>
        simp only [hop, Option.some.injEq, reduceCtorEq] at hu <;> subst hu <;> simp

/-- Every lower bound returned by `litLB` is a valid lower bound (`sign ≠ .neg`). -/
theorem litLB_isLowerBound {X P : Type*} [DecidableEq X] (α : Assignment X P) (x : X)
    (l : Literal X P) : ∀ b, litLB α x l = some b → b.IsLowerBound := by
  intro b hb
  cases l with
  | prop _ _ => simp [litLB] at hb
  | arith a sign =>
    dsimp only [litLB] at hb
    split_ifs at hb with hpos hneg
    · cases hop : a.op <;> cases sign <;>
        simp only [hop, Option.some.injEq, reduceCtorEq] at hb <;> subst hb <;> simp
    · cases hop : a.op <;> cases sign <;>
        simp only [hop, Option.some.injEq, reduceCtorEq] at hb <;> subst hb <;> simp

/-- Positive equality literals produce no upper ray bound (`litUB = none`). -/
@[simp]
theorem litUB_arith_eq_true {X P : Type*} [DecidableEq X] (α : Assignment X P) (x : X)
    (a : Atom X) (hop : a.op = .eq) :
    litUB α x (.arith a true) = none := by
  dsimp only [litUB]
  split_ifs <;> simp [hop]

/-- Positive equality literals produce no lower ray bound (`litLB = none`). -/
@[simp]
theorem litLB_arith_eq_true {X P : Type*} [DecidableEq X] (α : Assignment X P) (x : X)
    (a : Atom X) (hop : a.op = .eq) :
    litLB α x (.arith a true) = none := by
  dsimp only [litLB]
  split_ifs <;> simp [hop]

/-- `litUB` of a positive `≤` literal with positive slope is `some ⟨t, .zero⟩`. -/
theorem litUB_arith_le_of_pos {X P : Type*} [DecidableEq X] {α : Assignment X P} {x : X}
    {a : Atom X} (hop : a.op = .le) (hA : 0 < polySlope a.poly x α.realVal) :
    litUB α x (.arith a true) = some ⟨atomThreshold a x α.realVal, .zero⟩ := by
  simp [litUB, hA, hop]

/-- `litLB` of a positive `≤` literal with positive slope is `none`. -/
theorem litLB_arith_le_of_pos {X P : Type*} [DecidableEq X] {α : Assignment X P} {x : X}
    {a : Atom X} (hop : a.op = .le) (hA : 0 < polySlope a.poly x α.realVal) :
    litLB α x (.arith a true) = none := by
  simp [litLB, hA, hop]

/-- `litUB` of a positive `≥` literal with positive slope is `none`. -/
theorem litUB_arith_ge_of_pos {X P : Type*} [DecidableEq X] {α : Assignment X P} {x : X}
    {a : Atom X} (hop : a.op = .ge) (hA : 0 < polySlope a.poly x α.realVal) :
    litUB α x (.arith a true) = none := by
  simp [litUB, hA, hop]

/-- `litLB` of a positive `≥` literal with positive slope is `some ⟨t, .zero⟩`. -/
theorem litLB_arith_ge_of_pos {X P : Type*} [DecidableEq X] {α : Assignment X P} {x : X}
    {a : Atom X} (hop : a.op = .ge) (hA : 0 < polySlope a.poly x α.realVal) :
    litLB α x (.arith a true) = some ⟨atomThreshold a x α.realVal, .zero⟩ := by
  simp [litLB, hA, hop]

/-- `litUB` of a positive `>` literal with positive slope is `none`. -/
theorem litUB_arith_gt_of_pos {X P : Type*} [DecidableEq X] {α : Assignment X P} {x : X}
    {a : Atom X} (hop : a.op = .gt) (hA : 0 < polySlope a.poly x α.realVal) :
    litUB α x (.arith a true) = none := by
  simp [litUB, hA, hop]

/-- `litLB` of a positive `>` literal with positive slope is `some ⟨t, .pos⟩`. -/
theorem litLB_arith_gt_of_pos {X P : Type*} [DecidableEq X] {α : Assignment X P} {x : X}
    {a : Atom X} (hop : a.op = .gt) (hA : 0 < polySlope a.poly x α.realVal) :
    litLB α x (.arith a true) = some ⟨atomThreshold a x α.realVal, .pos⟩ := by
  simp [litLB, hA, hop]

/-- `litUB` of a positive `≤` literal with negative slope is `none`. -/
theorem litUB_arith_le_of_neg {X P : Type*} [DecidableEq X] {α : Assignment X P} {x : X}
    {a : Atom X} (hop : a.op = .le) (hA : polySlope a.poly x α.realVal < 0) :
    litUB α x (.arith a true) = none := by
  simp [litUB, not_lt_of_gt hA, hA, hop]

/-- `litLB` of a positive `≤` literal with negative slope is `some ⟨t, .zero⟩`. -/
theorem litLB_arith_le_of_neg {X P : Type*} [DecidableEq X] {α : Assignment X P} {x : X}
    {a : Atom X} (hop : a.op = .le) (hA : polySlope a.poly x α.realVal < 0) :
    litLB α x (.arith a true) = some ⟨atomThreshold a x α.realVal, .zero⟩ := by
  simp [litLB, not_lt_of_gt hA, hA, hop]

private theorem affine_le_iff_of_pos {A B k v : ℝ} (hA : 0 < A) :
    A * v + B ≤ k ↔ v ≤ (k - B) / A := by
  rw [le_div_iff₀ hA]
  constructor <;> intro h <;> linarith

private theorem affine_lt_iff_of_pos {A B k v : ℝ} (hA : 0 < A) :
    A * v + B < k ↔ v < (k - B) / A := by
  rw [lt_div_iff₀ hA]
  constructor <;> intro h <;> linarith

private theorem affine_ge_iff_of_pos {A B k v : ℝ} (hA : 0 < A) :
    A * v + B ≥ k ↔ (k - B) / A ≤ v := by
  rw [div_le_iff₀ hA]
  constructor <;> intro h <;> linarith

private theorem affine_gt_iff_of_pos {A B k v : ℝ} (hA : 0 < A) :
    A * v + B > k ↔ (k - B) / A < v := by
  rw [div_lt_iff₀ hA]
  constructor <;> intro h <;> linarith

private theorem affine_le_iff_of_neg {A B k v : ℝ} (hA : A < 0) :
    A * v + B ≤ k ↔ (k - B) / A ≤ v := by
  rw [div_le_iff_of_neg hA]
  constructor <;> intro h <;> linarith

private theorem affine_lt_iff_of_neg {A B k v : ℝ} (hA : A < 0) :
    A * v + B < k ↔ (k - B) / A < v := by
  rw [div_lt_iff_of_neg hA]
  constructor <;> intro h <;> linarith

private theorem affine_ge_iff_of_neg {A B k v : ℝ} (hA : A < 0) :
    A * v + B ≥ k ↔ v ≤ (k - B) / A := by
  rw [le_div_iff_of_neg hA]
  constructor <;> intro h <;> linarith

private theorem affine_gt_iff_of_neg {A B k v : ℝ} (hA : A < 0) :
    A * v + B > k ↔ v < (k - B) / A := by
  rw [lt_div_iff_of_neg hA]
  constructor <;> intro h <;> linarith

private theorem affine_ne_iff {A B k v : ℝ} (hA : A ≠ 0) :
    A * v + B ≠ k ↔ v < (k - B) / A ∨ (k - B) / A < v := by
  rw [← ne_iff_lt_or_gt]
  constructor
  · intro h heq
    apply h
    rw [heq]
    field_simp [hA]
    ring
  · intro h heq
    apply h
    field_simp [hA]
    linarith

/-- Exact ray decomposition of `litSatDomain` for any falsified multilinear ray literal
(`main.tex:208, 222-223`). -/
theorem litSatDomain_eq_rays {X P : Type*} [DecidableEq X] {α : Assignment X P} {x : X}
    {l : Literal X P} (hmul : l.IsMultilinear) (hray : l.IsRayLiteral) (hf : ¬ l.Holds α) :
    litSatDomain α x l = optLowerRay (litUB α x l) ∪ optUpperRay (litLB α x l) := by
  cases l with
  | prop p s =>
    ext v
    simp only [mem_litSatDomain_iff, Literal.holds_prop, Assignment.updateReal_boolVal,
      litUB, litLB, optLowerRay, optUpperRay, Set.union_empty, Set.mem_empty_iff_false, iff_false]
    simpa [Literal.holds_prop] using hf
  | arith a sign =>
    have hmul' : IsMultilinearPoly a.poly :=
      Atom.isMultilinear_iff.mp ((Literal.isMultilinear_arith a sign).mp hmul)
    set A := polySlope a.poly x α.realVal
    set B := polyIntercept a.poly x α.realVal
    have hA_cases : A > 0 ∨ A < 0 ∨ A = 0 := by
      rcases lt_trichotomy A 0 with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
    rcases hA_cases with hpos | hneg | hzero
    · ext v
      have hev : evalReal (α.updateReal x v).realVal a.poly = A * v + B := by
        rw [Assignment.updateReal_realVal]
        exact evalReal_update_eq_affine_of_multilinear hmul' x α.realVal v
      have hne : A ≠ 0 := ne_of_gt hpos
      cases hop : a.op <;> cases sign
      · simp [litSatDomain, Literal.holds_arith_false, Atom.holds_iff, hev, hop, litUB, litLB,
          A, hpos, optLowerRay, optUpperRay, lowerRay_neg, upperRay_pos, affine_ne_iff hne,
          atomThreshold, B]
      · exfalso
        exact (Atom.isInequality_iff.mp ((Literal.isRayLiteral_arith_true a).mp hray)) hop
      · simp [litSatDomain, Literal.holds_arith_false, Atom.holds_iff, hev, hop, litUB, litLB,
          A, hpos, optLowerRay, optUpperRay, upperRay_pos, not_le, affine_gt_iff_of_pos hpos,
          atomThreshold, B]
      · simp [litSatDomain, Literal.holds_arith_true, Atom.holds_iff, hev, hop, litUB, litLB,
          A, hpos, optLowerRay, optUpperRay, lowerRay_zero, affine_le_iff_of_pos hpos,
          atomThreshold, B]
      · simp [litSatDomain, Literal.holds_arith_false, Atom.holds_iff, hev, hop, litUB, litLB,
          A, hpos, optLowerRay, optUpperRay, upperRay_zero, not_lt, affine_ge_iff_of_pos hpos,
          atomThreshold, B]
      · simp [litSatDomain, Literal.holds_arith_true, Atom.holds_iff, hev, hop, litUB, litLB,
          A, hpos, optLowerRay, optUpperRay, lowerRay_neg, affine_lt_iff_of_pos hpos,
          atomThreshold, B]
      · simp [litSatDomain, Literal.holds_arith_false, Atom.holds_iff, hev, hop, litUB, litLB,
          A, hpos, optLowerRay, optUpperRay, lowerRay_neg, not_le, affine_lt_iff_of_pos hpos,
          atomThreshold, B]
      · simp [litSatDomain, Literal.holds_arith_true, Atom.holds_iff, hev, hop, litUB, litLB,
          A, hpos, optLowerRay, optUpperRay, upperRay_zero, affine_ge_iff_of_pos hpos,
          atomThreshold, B]
      · simp [litSatDomain, Literal.holds_arith_false, Atom.holds_iff, hev, hop, litUB, litLB,
          A, hpos, optLowerRay, optUpperRay, lowerRay_zero, not_lt, affine_le_iff_of_pos hpos,
          atomThreshold, B]
      · simp [litSatDomain, Literal.holds_arith_true, Atom.holds_iff, hev, hop, litUB, litLB,
          A, hpos, optLowerRay, optUpperRay, upperRay_pos, affine_gt_iff_of_pos hpos,
          atomThreshold, B]
    · ext v
      have hev : evalReal (α.updateReal x v).realVal a.poly = A * v + B := by
        rw [Assignment.updateReal_realVal]
        exact evalReal_update_eq_affine_of_multilinear hmul' x α.realVal v
      have hne : A ≠ 0 := ne_of_lt hneg
      have hnotpos : ¬ A > 0 := not_lt_of_gt hneg
      cases hop : a.op <;> cases sign
      · simp [litSatDomain, Literal.holds_arith_false, Atom.holds_iff, hev, hop, litUB, litLB,
          A, hnotpos, hneg, optLowerRay, optUpperRay, lowerRay_neg, upperRay_pos,
          affine_ne_iff hne, atomThreshold, B]
      · exfalso
        exact (Atom.isInequality_iff.mp ((Literal.isRayLiteral_arith_true a).mp hray)) hop
      · simp [litSatDomain, Literal.holds_arith_false, Atom.holds_iff, hev, hop, litUB, litLB,
          A, hnotpos, hneg, optLowerRay, optUpperRay, lowerRay_neg, not_le,
          affine_gt_iff_of_neg hneg, atomThreshold, B]
      · simp [litSatDomain, Literal.holds_arith_true, Atom.holds_iff, hev, hop, litUB, litLB,
          A, hnotpos, hneg, optLowerRay, optUpperRay, upperRay_zero,
          affine_le_iff_of_neg hneg, atomThreshold, B]
      · simp [litSatDomain, Literal.holds_arith_false, Atom.holds_iff, hev, hop, litUB, litLB,
          A, hnotpos, hneg, optLowerRay, optUpperRay, lowerRay_zero, not_lt,
          affine_ge_iff_of_neg hneg, atomThreshold, B]
      · simp [litSatDomain, Literal.holds_arith_true, Atom.holds_iff, hev, hop, litUB, litLB,
          A, hnotpos, hneg, optLowerRay, optUpperRay, upperRay_pos,
          affine_lt_iff_of_neg hneg, atomThreshold, B]
      · simp [litSatDomain, Literal.holds_arith_false, Atom.holds_iff, hev, hop, litUB, litLB,
          A, hnotpos, hneg, optLowerRay, optUpperRay, upperRay_pos, not_le,
          affine_lt_iff_of_neg hneg, atomThreshold, B]
      · simp [litSatDomain, Literal.holds_arith_true, Atom.holds_iff, hev, hop, litUB, litLB,
          A, hnotpos, hneg, optLowerRay, optUpperRay, lowerRay_zero,
          affine_ge_iff_of_neg hneg, atomThreshold, B]
      · simp [litSatDomain, Literal.holds_arith_false, Atom.holds_iff, hev, hop, litUB, litLB,
          A, hnotpos, hneg, optLowerRay, optUpperRay, upperRay_zero, not_lt,
          affine_le_iff_of_neg hneg, atomThreshold, B]
      · simp [litSatDomain, Literal.holds_arith_true, Atom.holds_iff, hev, hop, litUB, litLB,
          A, hnotpos, hneg, optLowerRay, optUpperRay, lowerRay_neg,
          affine_gt_iff_of_neg hneg, atomThreshold, B]
    · ext v
      have hev : evalReal (α.updateReal x v).realVal a.poly = evalReal α.realVal a.poly := by
        rw [Assignment.updateReal_realVal]
        exact evalReal_update_of_slope_zero (hmul'.degreeOf_le_one x) hzero v
      have h1 : ¬ A > 0 := by rw [hzero]; exact lt_irrefl 0
      have h2 : ¬ A < 0 := by rw [hzero]; exact lt_irrefl 0
      simp only [mem_litSatDomain_iff, litUB, litLB, A, h1, h2, ↓reduceIte, optLowerRay,
        optUpperRay, Set.union_empty, Set.mem_empty_iff_false, iff_false]
      cases sign with
      | true => simpa [Literal.holds_arith_true, Atom.holds_iff, hev] using hf
      | false => simpa [Literal.holds_arith_false, Atom.holds_iff, hev] using hf

/-- Clause upper bound `UB(x, c)` obtained by merging `litUB` across literals in `c`
(`main.tex:222`). -/
noncomputable def clauseUB {X P : Type*} [DecidableEq X] (α : Assignment X P) (x : X) :
    Clause X P → Option InfBound
  | [] => none
  | l :: ls => mergeUB (litUB α x l) (clauseUB α x ls)

/-- Clause lower bound `LB(x, c)` obtained by merging `litLB` across literals in `c`
(`main.tex:222`). -/
noncomputable def clauseLB {X P : Type*} [DecidableEq X] (α : Assignment X P) (x : X) :
    Clause X P → Option InfBound
  | [] => none
  | l :: ls => mergeLB (litLB α x l) (clauseLB α x ls)

/-- `clauseUB` on the empty clause is `none`. -/
@[simp]
theorem clauseUB_nil {X P : Type*} [DecidableEq X] (α : Assignment X P) (x : X) :
    clauseUB α x ([] : Clause X P) = none := by
  unfold clauseUB; rfl

/-- `clauseUB` on `l :: ls` merges `litUB α x l` with `clauseUB α x ls`. -/
@[simp]
theorem clauseUB_cons {X P : Type*} [DecidableEq X] (α : Assignment X P) (x : X)
    (l : Literal X P) (ls : Clause X P) :
    clauseUB α x (l :: ls) = mergeUB (litUB α x l) (clauseUB α x ls) := by
  simp [clauseUB]

/-- `clauseLB` on the empty clause is `none`. -/
@[simp]
theorem clauseLB_nil {X P : Type*} [DecidableEq X] (α : Assignment X P) (x : X) :
    clauseLB α x ([] : Clause X P) = none := by
  simp [clauseLB]

/-- `clauseLB` on `l :: ls` merges `litLB α x l` with `clauseLB α x ls`. -/
@[simp]
theorem clauseLB_cons {X P : Type*} [DecidableEq X] (α : Assignment X P) (x : X)
    (l : Literal X P) (ls : Clause X P) :
    clauseLB α x (l :: ls) = mergeLB (litLB α x l) (clauseLB α x ls) := by
  simp [clauseLB]

/-- Every upper bound returned by `clauseUB` is a valid upper bound (`sign ≠ .pos`). -/
theorem clauseUB_isUpperBound {X P : Type*} [DecidableEq X] (α : Assignment X P) (x : X) :
    ∀ (c : Clause X P) (u : InfBound), clauseUB α x c = some u → u.IsUpperBound
  | [], _, hu => by simp [clauseUB] at hu
  | l :: ls, u, hu =>
    mergeUB_isUpperBound (litUB_isUpperBound α x l) (clauseUB_isUpperBound α x ls) u hu

/-- Every lower bound returned by `clauseLB` is a valid lower bound (`sign ≠ .neg`). -/
theorem clauseLB_isLowerBound {X P : Type*} [DecidableEq X] (α : Assignment X P) (x : X) :
    ∀ (c : Clause X P) (b : InfBound), clauseLB α x c = some b → b.IsLowerBound
  | [], _, hb => by simp [clauseLB] at hb
  | l :: ls, b, hb =>
    mergeLB_isLowerBound (litLB_isLowerBound α x l) (clauseLB_isLowerBound α x ls) b hb

/-- Exact clause satisfying domain decomposition (`main.tex:222-223`): for any falsified
multilinear ray clause `c`, `SD_c(x, c)` equals `optLowerRay (clauseUB α x c) ∪
optUpperRay (clauseLB α x c)`. -/
theorem clauseSatDomain_eq_rays {X P : Type*} [DecidableEq X] {α : Assignment X P} {x : X} :
    ∀ {c : Clause X P}, c.IsMultilinear → c.IsRayClause → ¬ c.Holds α →
      clauseSatDomain α x c = optLowerRay (clauseUB α x c) ∪ optUpperRay (clauseLB α x c)
  | [], _, _, _ => by
    simp [clauseSatDomain, clauseUB, clauseLB, optLowerRay, optUpperRay]
  | l :: ls, hmul, hray, hf => by
    have hmul_all := Clause.isMultilinear_iff.mp hmul
    have hray_all := Clause.isRayClause_iff.mp hray
    have hlmul : l.IsMultilinear := hmul_all l (List.mem_cons_self ..)
    have hlsmul : Clause.IsMultilinear ls :=
      Clause.isMultilinear_iff.mpr fun l' hl' ↦ hmul_all l' (List.mem_cons_of_mem _ hl')
    have hlray : l.IsRayLiteral := hray_all l (List.mem_cons_self ..)
    have hlsray : Clause.IsRayClause ls :=
      Clause.isRayClause_iff.mpr fun l' hl' ↦ hray_all l' (List.mem_cons_of_mem _ hl')
    have hlf : ¬ l.Holds α := fun h ↦ hf ((Clause.holds_cons α l ls).mpr (Or.inl h))
    have hlsf : ¬ Clause.Holds α ls := fun h ↦ hf ((Clause.holds_cons α l ls).mpr (Or.inr h))
    have hhead := litSatDomain_eq_rays (x := x) hlmul hlray hlf
    have htail := clauseSatDomain_eq_rays (x := x) hlsmul hlsray hlsf
    have hunion : clauseSatDomain α x (l :: ls) = litSatDomain α x l ∪ clauseSatDomain α x ls := by
      ext v
      simp [mem_clauseSatDomain_iff, mem_litSatDomain_iff, Clause.holds_cons]
    rw [hunion, hhead, htail, clauseUB, clauseLB, optLowerRay_mergeUB, optUpperRay_mergeLB]
    ext v
    simp only [Set.mem_union]
    tauto

/-- Satisfaction of a falsified multilinear ray clause after updating `x ↦ v`, expressed directly
in terms of `clauseUB` and `clauseLB` (`main.tex:222-223`). -/
theorem clause_holds_updateReal_iff_bounds {X P : Type*} [DecidableEq X] {α : Assignment X P}
    {x : X} {c : Clause X P} (hmul : c.IsMultilinear) (hray : c.IsRayClause) (hf : ¬ c.Holds α)
    (v : ℝ) :
    c.Holds (α.updateReal x v) ↔
      (∃ u, clauseUB α x c = some u ∧ InfBound.ofReal v ≤ u) ∨
      (∃ b, clauseLB α x c = some b ∧ b ≤ InfBound.ofReal v) := by
  rw [← mem_clauseSatDomain_iff, clauseSatDomain_eq_rays hmul hray hf]
  cases hu : clauseUB α x c <;> cases hl : clauseLB α x c <;>
    simp [optLowerRay, optUpperRay, mem_lowerRay_iff, mem_upperRay_iff]

/-- Every clause upper bound `UB(x, c)` of a falsified multilinear ray clause lies strictly below
`α(x)` in `InfBound` (key ingredient of Footnote 1, `main.tex:263`). -/
theorem clauseUB_lt_current {X P : Type*} [DecidableEq X] {α : Assignment X P} {x : X}
    {c : Clause X P} (hmul : c.IsMultilinear) (hray : c.IsRayClause) (hf : ¬ c.Holds α)
    {u : InfBound} (hu : clauseUB α x c = some u) :
    u < InfBound.ofReal (α.realVal x) := by
  by_contra hnot
  have hle : InfBound.ofReal (α.realVal x) ≤ u := not_lt.mp hnot
  have hholds : c.Holds (α.updateReal x (α.realVal x)) :=
    (clause_holds_updateReal_iff_bounds hmul hray hf (α.realVal x)).mpr (Or.inl ⟨u, hu, hle⟩)
  rw [Assignment.updateReal_self] at hholds
  exact hf hholds

/-- Every clause lower bound `LB(x, c)` of a falsified multilinear ray clause lies strictly above
`α(x)` in `InfBound` (key ingredient of Footnote 1, `main.tex:263`). -/
theorem current_lt_clauseLB {X P : Type*} [DecidableEq X] {α : Assignment X P} {x : X}
    {c : Clause X P} (hmul : c.IsMultilinear) (hray : c.IsRayClause) (hf : ¬ c.Holds α)
    {b : InfBound} (hb : clauseLB α x c = some b) :
    InfBound.ofReal (α.realVal x) < b := by
  by_contra hnot
  have hle : b ≤ InfBound.ofReal (α.realVal x) := not_lt.mp hnot
  have hholds : c.Holds (α.updateReal x (α.realVal x)) :=
    (clause_holds_updateReal_iff_bounds hmul hray hf (α.realVal x)).mpr (Or.inr ⟨b, hb, hle⟩)
  rw [Assignment.updateReal_self] at hholds
  exact hf hholds

/-- On a rational assignment, every endpoint returned by `litUB` has rational coordinate. -/
theorem litUB_val_rational {X P : Type*} [DecidableEq X] {α : Assignment X P} {αq : X → ℚ}
    (hα : α.realVal = fun y ↦ (αq y : ℝ)) (x : X) (l : Literal X P) {u : InfBound}
    (hu : litUB α x l = some u) : ∃ q : ℚ, u.val = (q : ℝ) := by
  cases l with
  | prop _ _ => simp [litUB] at hu
  | arith a sign =>
    have ht : ∃ q : ℚ, atomThreshold a x α.realVal = (q : ℝ) := by
      refine ⟨(a.rhs - polyInterceptRat a.poly x αq) / polySlopeRat a.poly x αq, ?_⟩
      rw [atomThreshold, hα, polyIntercept_ratCast, polySlope_ratCast]
      push_cast
      rfl
    dsimp only [litUB] at hu
    split_ifs at hu with hpos hneg
    · cases hop : a.op <;> cases sign <;>
        simp only [hop, Option.some.injEq, reduceCtorEq] at hu <;> subst hu <;> exact ht
    · cases hop : a.op <;> cases sign <;>
        simp only [hop, Option.some.injEq, reduceCtorEq] at hu <;> subst hu <;> exact ht

/-- On a rational assignment, every endpoint returned by `litLB` has rational coordinate. -/
theorem litLB_val_rational {X P : Type*} [DecidableEq X] {α : Assignment X P} {αq : X → ℚ}
    (hα : α.realVal = fun y ↦ (αq y : ℝ)) (x : X) (l : Literal X P) {b : InfBound}
    (hb : litLB α x l = some b) : ∃ q : ℚ, b.val = (q : ℝ) := by
  cases l with
  | prop _ _ => simp [litLB] at hb
  | arith a sign =>
    have ht : ∃ q : ℚ, atomThreshold a x α.realVal = (q : ℝ) := by
      refine ⟨(a.rhs - polyInterceptRat a.poly x αq) / polySlopeRat a.poly x αq, ?_⟩
      rw [atomThreshold, hα, polyIntercept_ratCast, polySlope_ratCast]
      push_cast
      rfl
    dsimp only [litLB] at hb
    split_ifs at hb with hpos hneg
    · cases hop : a.op <;> cases sign <;>
        simp only [hop, Option.some.injEq, reduceCtorEq] at hb <;> subst hb <;> exact ht
    · cases hop : a.op <;> cases sign <;>
        simp only [hop, Option.some.injEq, reduceCtorEq] at hb <;> subst hb <;> exact ht

/-- On a rational assignment, `clauseUB` has rational coordinate. -/
theorem clauseUB_val_rational {X P : Type*} [DecidableEq X] {α : Assignment X P} {αq : X → ℚ}
    (hα : α.realVal = fun y ↦ (αq y : ℝ)) (x : X) :
    ∀ (c : Clause X P) {u : InfBound}, clauseUB α x c = some u → ∃ q : ℚ, u.val = (q : ℝ)
  | [], _, hu => by simp [clauseUB] at hu
  | l :: ls, u, hu => by
    dsimp only [clauseUB] at hu
    cases h1 : litUB α x l with
    | none =>
      rw [h1] at hu
      simp only [mergeUB] at hu
      exact clauseUB_val_rational hα x ls hu
    | some u₁ =>
      cases h2 : clauseUB α x ls with
      | none =>
        rw [h1, h2] at hu
        simp only [mergeUB, Option.some.injEq] at hu
        subst hu
        exact litUB_val_rational hα x l h1
      | some u₂ =>
        rw [h1, h2] at hu
        simp only [mergeUB, Option.some.injEq] at hu
        subst hu
        rcases max_choice u₁ u₂ with hmax | hmax <;> rw [hmax]
        · exact litUB_val_rational hα x l h1
        · exact clauseUB_val_rational hα x ls h2

/-- On a rational assignment, `clauseLB` has rational coordinate. -/
theorem clauseLB_val_rational {X P : Type*} [DecidableEq X] {α : Assignment X P} {αq : X → ℚ}
    (hα : α.realVal = fun y ↦ (αq y : ℝ)) (x : X) :
    ∀ (c : Clause X P) {b : InfBound}, clauseLB α x c = some b → ∃ q : ℚ, b.val = (q : ℝ)
  | [], _, hb => by simp [clauseLB] at hb
  | l :: ls, b, hb => by
    dsimp only [clauseLB] at hb
    cases h1 : litLB α x l with
    | none =>
      rw [h1] at hb
      simp only [mergeLB] at hb
      exact clauseLB_val_rational hα x ls hb
    | some b₁ =>
      cases h2 : clauseLB α x ls with
      | none =>
        rw [h1, h2] at hb
        simp only [mergeLB, Option.some.injEq] at hb
        subst hb
        exact litLB_val_rational hα x l h1
      | some b₂ =>
        rw [h1, h2] at hb
        simp only [mergeLB, Option.some.injEq] at hb
        subst hb
        rcases min_choice b₁ b₂ with hmin | hmin <;> rw [hmin]
        · exact litLB_val_rational hα x l h1
        · exact clauseLB_val_rational hα x ls h2

/-- Counterexample for positive equality constraints in ray-based satisfying domains
(`main.tex:133, 222`): on the falsified LRA equality clause `c = (x = 5)` at `α(x) = 0`,
`SD_c(x, c) = {5}` cannot be written as `optLowerRay u ∪ optUpperRay l` for any `u, l`. -/
theorem equality_not_ray_counterexample :
    let c : Clause Unit Empty := [Literal.arith ⟨MvPolynomial.X (), .eq, 5⟩ true]
    let α : Assignment Unit Empty := ⟨fun _ ↦ 0, Empty.elim⟩
    c.IsLinear ∧ ¬ c.Holds α ∧
      clauseSatDomain α () c = {5} ∧
      ∀ (u l : Option InfBound), clauseSatDomain α () c ≠ optLowerRay u ∪ optUpperRay l := by
  dsimp only
  set c : Clause Unit Empty := [Literal.arith ⟨MvPolynomial.X (), .eq, 5⟩ true]
  set α : Assignment Unit Empty := ⟨fun _ ↦ 0, Empty.elim⟩
  have hlin : c.IsLinear := by
    rw [Clause.isLinear_iff]
    intro lit hlit
    simp only [c, List.mem_singleton] at hlit
    subst hlit
    rw [Literal.isLinear_arith, Atom.isLinear_iff, isLinearPoly_iff, MvPolynomial.totalDegree_X]
  have hf : ¬ c.Holds α := by
    simp [c, α, Clause.holds_iff, Literal.holds_arith_true, Atom.holds_iff]
  have hdom : clauseSatDomain α () c = {5} := by
    ext v
    simp [c, α, mem_clauseSatDomain_iff, Clause.holds_iff, Literal.holds_arith_true,
      Atom.holds_iff]
  refine ⟨hlin, hf, hdom, ?_⟩
  intro u l heq
  rw [hdom] at heq
  cases u with
  | none =>
    cases l with
    | none =>
      have h5 : (5 : ℝ) ∈ ({5} : Set ℝ) := Set.mem_singleton 5
      simp [optLowerRay, optUpperRay, heq] at h5
    | some b =>
      have h5 : (5 : ℝ) ∈ upperRay b := by
        have : (5 : ℝ) ∈ ({5} : Set ℝ) := Set.mem_singleton 5
        simpa [optLowerRay, optUpperRay, heq] using this
      have h6 : (6 : ℝ) ∈ upperRay b :=
        mem_upperRay_iff.mpr (le_trans (mem_upperRay_iff.mp h5)
          (InfBound.ofReal_le_ofReal.mpr (by norm_num)))
      have h6_mem : (6 : ℝ) ∈ ({5} : Set ℝ) := by
        rw [heq]
        exact Or.inr h6
      simp only [Set.mem_singleton_iff] at h6_mem
      norm_num at h6_mem
  | some a =>
    have hle : InfBound.ofReal (a.val - 1) ≤ a := by
      rw [InfBound.le_iff]
      left
      simp
    have hmem : a.val - 1 ∈ ({5} : Set ℝ) := by
      have : a.val - 1 ∈ optLowerRay (some a) ∪ optUpperRay l :=
        Or.inl (mem_lowerRay_iff.mpr hle)
      rwa [← heq] at this
    have hmem2 : a.val - 2 ∈ ({5} : Set ℝ) := by
      have hle2 : InfBound.ofReal (a.val - 2) ≤ a := by
        rw [InfBound.le_iff]
        left
        simp
      have : a.val - 2 ∈ optLowerRay (some a) ∪ optUpperRay l :=
        Or.inl (mem_lowerRay_iff.mpr hle2)
      rwa [← heq] at this
    simp only [Set.mem_singleton_iff] at hmem hmem2
    linarith

end Papers.arxiv_2303_06676
