module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Molinari, "A global accuracy
   characterisation of trust", arXiv:2304.11166 (v1), https://arxiv.org/abs/2304.11166. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.Algebra.Monoid.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Global Accuracy Characterisation of Trust

This module formalizes the foundational definitions of finite-world gambles, coherent previsions,
conditional previsions, local and global Total Trust, local strict propriety, desirable gamble
sets, error sets, Konek's global inaccuracy measure, and Almost Everywhere Trust from
`globalAccTrust.tex` (`arXiv:2304.11166v1`).

## Main declarations

* `Papers.arxiv_2304_11166.Prevision`, `Papers.arxiv_2304_11166.expOfPMF`,
  `Papers.arxiv_2304_11166.probOfPMF`, `Papers.arxiv_2304_11166.IsCoherentPrevision`,
  `Papers.arxiv_2304_11166.condPrevision`: finite-world previsions, coherence via probability
  mass functions, and conditional previsions.
* `Papers.arxiv_2304_11166.expertGeEvent`, `Papers.arxiv_2304_11166.expertLtEvent`,
  `Papers.arxiv_2304_11166.TotallyTrustsWRT`, `Papers.arxiv_2304_11166.TotallyTrusts`,
  `Papers.arxiv_2304_11166.IsLocallyStrictlyProper`: local and global Total Trust and repaired
  local strict propriety.
* `Papers.arxiv_2304_11166.desirableSet`, `Papers.arxiv_2304_11166.worldDesirableSet`,
  `Papers.arxiv_2304_11166.typeOneErrorSet`, `Papers.arxiv_2304_11166.typeTwoErrorSet`,
  `Papers.arxiv_2304_11166.IsGlobalInaccuracyMeasure`,
  `Papers.arxiv_2304_11166.globalInaccuracy`,
  `Papers.arxiv_2304_11166.IsGloballyStrictlyProper`,
  `Papers.arxiv_2304_11166.AlmostEverywhereTrusts`: desirable gamble sets, type 1 and type 2
  error sets, Konek's global inaccuracy score, global strict propriety, and Almost Everywhere Trust.
* `Papers.arxiv_2304_11166.stdGaussianProductMeasure`: canonical Gaussian product witness
  establishing joint non-vacuity of the global inaccuracy measure axioms.

## Source correspondence

* Section 1 (`globalAccTrust.tex:115-149`): `Prevision`, `expOfPMF`, `probOfPMF`,
  `IsCoherentPrevision`, `condPrevision`.
* Section 2 (`globalAccTrust.tex:151-202`): `expertGeEvent`, `expertLtEvent`,
  `TotallyTrustsWRT`, `TotallyTrusts`, `IsLocallyStrictlyProper`.
* Section 3 (`globalAccTrust.tex:223-269`): `desirableSet`, `worldDesirableSet`,
  `typeOneErrorSet`, `typeTwoErrorSet`, `IsGlobalInaccuracyMeasure`, `globalInaccuracy`,
  `IsGloballyStrictlyProper`, `AlmostEverywhereTrusts`.

## Formalization Notes

* In `globalAccTrust.tex:162-164`, local Total Trust with respect to `X` states only the upper
  threshold `π(X | [P(X) ≥ t]) ≥ t` without the symmetric lower threshold `π(X | [P(X) ≤ t]) ≤ t`
  from Dorst et al. (2021). `TotallyTrustsWRT` includes both clauses; see
  `Papers/arxiv-2304.11166/Errata.lean` for a two-world counterexample to the one-sided form.
* In `globalAccTrust.tex:199`, strict propriety of a local inaccuracy measure `I_X` is written
  with `q(I_X(q, ·))` on the right-hand side instead of `p(I_X(q, ·))`. `IsLocallyStrictlyProper`
  uses the repaired Dorst et al. (2021) condition `p(I_X(p, ·)) ≤ p(I_X(q, ·))`; see
  `Papers/arxiv-2304.11166/Errata.lean` for a counterexample to the literal formula.
-/

@[expose] public section

open MeasureTheory Set ProbabilityTheory
open scoped Pointwise

namespace Papers.arxiv_2304_11166

/-! ### 1. Finite-world gambles, coherent previsions, and conditional previsions -/

/-- A prevision on real-valued gambles `W → ℝ`. -/
abbrev Prevision (W : Type*) := (W → ℝ) → ℝ

section FinitePrevisions

variable {W : Type*} [Fintype W]

/-- Expectation functional induced by a probability mass function `p : PMF W` on gambles
`X : W → ℝ`. -/
noncomputable def expOfPMF (p : PMF W) (X : W → ℝ) : ℝ :=
  ∑ w : W, (p w).toReal * X w

/-- Unapplied definition of `expOfPMF`. -/
theorem expOfPMF_def (p : PMF W) :
    expOfPMF p = fun X : W → ℝ ↦ ∑ w : W, (p w).toReal * X w := rfl

/-- Pointwise evaluation of `expOfPMF`. -/
@[simp] theorem expOfPMF_apply (p : PMF W) (X : W → ℝ) :
    expOfPMF p X = ∑ w : W, (p w).toReal * X w := rfl

/-- Probability of an event `A : Set W` induced by a probability mass function `p : PMF W`. -/
noncomputable def probOfPMF (p : PMF W) (A : Set W) : ℝ :=
  ∑ w : W, A.indicator (fun w ↦ (p w).toReal) w

/-- Unapplied definition of `probOfPMF`. -/
theorem probOfPMF_def (p : PMF W) :
    probOfPMF p = fun A : Set W ↦ ∑ w : W, A.indicator (fun w ↦ (p w).toReal) w := rfl

/-- Pointwise evaluation of `probOfPMF`. -/
@[simp] theorem probOfPMF_apply (p : PMF W) (A : Set W) :
    probOfPMF p A = ∑ w : W, A.indicator (fun w ↦ (p w).toReal) w := rfl

/-- The induced probability of an event `A` equals the expectation of its indicator gamble
`A.indicator 1`. -/
theorem probOfPMF_eq_expOfPMF (p : PMF W) (A : Set W) :
    probOfPMF p A = expOfPMF p (A.indicator 1) := by
  classical
  simp only [probOfPMF_apply, expOfPMF_apply, Set.indicator_apply, Pi.one_apply, mul_ite, mul_one,
    mul_zero]

/-- A prevision `p : (W → ℝ) → ℝ` is coherent iff it is the expectation functional of some
probability mass function on `W`. -/
def IsCoherentPrevision (p : Prevision W) : Prop :=
  ∃ μ : PMF W, ∀ X : W → ℝ, p X = expOfPMF μ X

/-- Unapplied definition of `IsCoherentPrevision`. -/
theorem isCoherentPrevision_def (p : Prevision W) :
    IsCoherentPrevision p = ∃ μ : PMF W, ∀ X : W → ℝ, p X = expOfPMF μ X := rfl

/-- Unfolding characterization of `IsCoherentPrevision`. -/
@[simp] theorem isCoherentPrevision_iff {p : Prevision W} :
    IsCoherentPrevision p ↔ ∃ μ : PMF W, ∀ X : W → ℝ, p X = expOfPMF μ X := Iff.rfl

/-- Every expectation functional of a `PMF W` is a coherent prevision. -/
theorem isCoherentPrevision_expOfPMF (μ : PMF W) : IsCoherentPrevision (expOfPMF μ) :=
  ⟨μ, fun _ ↦ rfl⟩

/-- Existence of a coherent prevision implies the world space `W` is nonempty. -/
theorem IsCoherentPrevision.nonempty {p : Prevision W} (hp : IsCoherentPrevision p) :
    Nonempty W := by
  rcases hp with ⟨μ, _⟩
  exact μ.isProbDist_toProbDist.nonempty

/-- Every coherent prevision is additive. -/
theorem IsCoherentPrevision.map_add {p : Prevision W} (hp : IsCoherentPrevision p)
    (X Y : W → ℝ) : p (X + Y) = p X + p Y := by
  rcases hp with ⟨μ, hμ⟩
  simp only [hμ, expOfPMF_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Every coherent prevision is positively and negatively homogeneous. -/
theorem IsCoherentPrevision.map_smul {p : Prevision W} (hp : IsCoherentPrevision p)
    (c : ℝ) (X : W → ℝ) : p (c • X) = c * p X := by
  rcases hp with ⟨μ, hμ⟩
  simp only [hμ, expOfPMF_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  ring

/-- Every coherent prevision maps `0` to `0`. -/
theorem IsCoherentPrevision.map_zero {p : Prevision W} (hp : IsCoherentPrevision p) :
    p 0 = 0 := by
  have h := hp.map_smul 0 0
  simpa using h

/-- Every coherent prevision commutes with negation. -/
theorem IsCoherentPrevision.map_neg {p : Prevision W} (hp : IsCoherentPrevision p)
    (X : W → ℝ) : p (-X) = -p X := by
  have h := hp.map_smul (-1) X
  simpa using h

/-- Every coherent prevision commutes with subtraction. -/
theorem IsCoherentPrevision.map_sub {p : Prevision W} (hp : IsCoherentPrevision p)
    (X Y : W → ℝ) : p (X - Y) = p X - p Y := by
  rw [sub_eq_add_neg, hp.map_add, hp.map_neg, sub_eq_add_neg]

/-- Every coherent prevision evaluates the unit gamble `1` to `1`. -/
theorem IsCoherentPrevision.apply_one {p : Prevision W} (hp : IsCoherentPrevision p) :
    p 1 = 1 := by
  rcases hp with ⟨μ, hμ⟩
  rw [hμ, expOfPMF_apply]
  simpa [PMF.toProbDist_apply] using μ.isProbDist_toProbDist.sum_eq_one

/-- Every coherent prevision evaluates the constant gamble `fun _ ↦ c` to `c`. -/
theorem IsCoherentPrevision.apply_const {p : Prevision W} (hp : IsCoherentPrevision p)
    (c : ℝ) : p (fun _ ↦ c) = c := by
  have h1 : (fun _ : W ↦ c) = c • (1 : W → ℝ) := by ext; simp
  rw [h1, hp.map_smul, hp.apply_one, mul_one]

/-- Every coherent prevision maps pointwise nonnegative gambles to nonnegative reals. -/
theorem IsCoherentPrevision.map_nonneg {p : Prevision W} (hp : IsCoherentPrevision p)
    {X : W → ℝ} (hX : ∀ w, 0 ≤ X w) : 0 ≤ p X := by
  rcases hp with ⟨μ, hμ⟩
  rw [hμ, expOfPMF_apply]
  exact Finset.sum_nonneg fun w _ ↦ mul_nonneg ENNReal.toReal_nonneg (hX w)

/-- Every coherent prevision is monotone. -/
theorem IsCoherentPrevision.monotone {p : Prevision W} (hp : IsCoherentPrevision p) :
    Monotone p := by
  intro X Y hXY
  have h : 0 ≤ p (Y - X) := hp.map_nonneg (fun w ↦ sub_nonneg.mpr (hXY w))
  rw [hp.map_sub] at h
  linarith

/-- Every coherent prevision is bounded below by any uniform lower bound on `X`. -/
theorem IsCoherentPrevision.le_of_forall_le {p : Prevision W} (hp : IsCoherentPrevision p)
    {X : W → ℝ} {c : ℝ} (hc : ∀ w, c ≤ X w) : c ≤ p X := by
  have h := hp.monotone hc
  rwa [hp.apply_const] at h

/-- Every coherent prevision is bounded above by any uniform upper bound on `X`. -/
theorem IsCoherentPrevision.of_forall_le {p : Prevision W} (hp : IsCoherentPrevision p)
    {X : W → ℝ} {c : ℝ} (hc : ∀ w, X w ≤ c) : p X ≤ c := by
  have h := hp.monotone hc
  rwa [hp.apply_const] at h

/-- Every coherent prevision is continuous with respect to the product topology on `W → ℝ`. -/
theorem IsCoherentPrevision.continuous {p : Prevision W} (hp : IsCoherentPrevision p) :
    Continuous p := by
  classical
  rcases hp with ⟨μ, hμ⟩
  have heq : p = fun X : W → ℝ ↦ ∑ w : W, (μ w).toReal * X w := funext fun X ↦ hμ X
  rw [heq]
  induction (Finset.univ : Finset W) using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (continuous_const.mul (continuous_apply a)).add ih

/-- The point-mass (Dirac) prevision at `w₀ : W` is coherent. -/
theorem isCoherentPrevision_eval (w₀ : W) :
    IsCoherentPrevision (fun X : W → ℝ ↦ X w₀) := by
  classical
  refine ⟨PMF.pure w₀, fun X ↦ ?_⟩
  rw [expOfPMF_apply, Finset.sum_eq_single w₀]
  · simp [PMF.pure_apply]
  · intro w _ hw
    simp [PMF.pure_apply, hw]
  · intro h
    exact absurd (Finset.mem_univ w₀) h

/-- A convex combination of two coherent previsions is coherent. -/
theorem IsCoherentPrevision.convex_combo {p₁ p₂ : Prevision W}
    (hp₁ : IsCoherentPrevision p₁) (hp₂ : IsCoherentPrevision p₂)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    IsCoherentPrevision (fun X ↦ (1 - α) * p₁ X + α * p₂ X) := by
  rcases hp₁ with ⟨μ₁, hμ₁⟩
  rcases hp₂ with ⟨μ₂, hμ₂⟩
  let q : W → ℝ := fun w ↦ (1 - α) * (μ₁ w).toReal + α * (μ₂ w).toReal
  have hq : IsProbDist q := by
    rw [isProbDist_iff]
    refine ⟨fun w ↦ add_nonneg (mul_nonneg (sub_nonneg.mpr hα1) ENNReal.toReal_nonneg)
      (mul_nonneg hα0 ENNReal.toReal_nonneg), ?_⟩
    simp only [q, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hs₁ : ∑ w : W, (μ₁ w).toReal = 1 := μ₁.isProbDist_toProbDist.sum_eq_one
    have hs₂ : ∑ w : W, (μ₂ w).toReal = 1 := μ₂.isProbDist_toProbDist.sum_eq_one
    rw [hs₁, hs₂]
    ring
  refine ⟨hq.toPMF, fun X ↦ ?_⟩
  simp only [hμ₁, hμ₂, expOfPMF_apply, hq.toReal_toPMF_apply, q, add_mul, Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ ?_ <;>
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    ring

end FinitePrevisions

section ConditionalAndTrust

variable {W : Type*}

/-- Conditional prevision `p(X | A) = p(I_A · X) / p(I_A)` of `X` given event `A`. -/
noncomputable def condPrevision (p : Prevision W) (A : Set W) (X : W → ℝ) : ℝ :=
  p (A.indicator X) / p (A.indicator 1)

/-- Unapplied definition of `condPrevision`. -/
theorem condPrevision_def (p : Prevision W) (A : Set W) :
    condPrevision p A = fun X : W → ℝ ↦ p (A.indicator X) / p (A.indicator 1) := rfl

/-- Pointwise evaluation of `condPrevision`. -/
@[simp] theorem condPrevision_apply (p : Prevision W) (A : Set W) (X : W → ℝ) :
    condPrevision p A X = p (A.indicator X) / p (A.indicator 1) := rfl

/-- Conditional prevision is additive in the gamble `X`. -/
theorem condPrevision_add [Fintype W] {p : Prevision W} (hp : IsCoherentPrevision p) (A : Set W)
    (X Y : W → ℝ) : condPrevision p A (X + Y) = condPrevision p A X + condPrevision p A Y := by
  have hind : A.indicator (X + Y) = A.indicator X + A.indicator Y := by
    ext w
    by_cases hw : w ∈ A <;> simp [hw]
  simp only [condPrevision_apply, hind, hp.map_add, add_div]

/-- Conditional prevision commutes with scalar multiplication in the gamble `X`. -/
theorem condPrevision_smul [Fintype W] {p : Prevision W} (hp : IsCoherentPrevision p) (A : Set W)
    (c : ℝ) (X : W → ℝ) : condPrevision p A (c • X) = c * condPrevision p A X := by
  have hind : A.indicator (c • X) = c • A.indicator X := by
    ext w
    by_cases hw : w ∈ A <;> simp [hw]
  simp only [condPrevision_apply, hind, hp.map_smul, mul_div_assoc]

/-- Conditional prevision of a constant gamble `fun _ ↦ c` equals `c` whenever `p(A) ≠ 0`. -/
theorem condPrevision_const [Fintype W] {p : Prevision W} (hp : IsCoherentPrevision p) {A : Set W}
    (hA : p (A.indicator 1) ≠ 0) (c : ℝ) : condPrevision p A (fun _ ↦ c) = c := by
  have hind : A.indicator (fun _ : W ↦ c) = c • A.indicator 1 := by
    ext w
    by_cases hw : w ∈ A <;> simp [hw]
  simp only [condPrevision_apply, hind, hp.map_smul]
  field_simp [hA]

/-- Conditional prevision is monotone whenever `p(A) ≠ 0`. -/
theorem condPrevision_monotone [Fintype W] {p : Prevision W} (hp : IsCoherentPrevision p)
    {A : Set W} (hA : p (A.indicator 1) ≠ 0) : Monotone (condPrevision p A) := by
  intro X Y hXY
  have hpos : 0 < p (A.indicator 1) :=
    lt_of_le_of_ne (hp.map_nonneg fun w ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) w) hA.symm
  simp only [condPrevision_apply]
  refine div_le_div_of_nonneg_right (hp.monotone fun w ↦ ?_) hpos.le
  by_cases hw : w ∈ A <;> simp [hw, hXY w]

/-- Conditional prevision is bounded above by any uniform upper bound on `X`. -/
theorem condPrevision_le_of_forall_le [Fintype W] {p : Prevision W} (hp : IsCoherentPrevision p)
    {A : Set W} (hA : p (A.indicator 1) ≠ 0) {X : W → ℝ} {c : ℝ} (hc : ∀ w, X w ≤ c) :
    condPrevision p A X ≤ c := by
  have h := condPrevision_monotone hp hA hc
  rwa [condPrevision_const hp hA] at h

/-- Conditional prevision is bounded below by any uniform lower bound on `X`. -/
theorem le_condPrevision_of_forall_le [Fintype W] {p : Prevision W} (hp : IsCoherentPrevision p)
    {A : Set W} (hA : p (A.indicator 1) ≠ 0) {X : W → ℝ} {c : ℝ} (hc : ∀ w, c ≤ X w) :
    c ≤ condPrevision p A X := by
  have h := condPrevision_monotone hp hA hc
  rwa [condPrevision_const hp hA] at h

/-! ### 2. Local and global Total Trust and local strict propriety -/

/-- The event `[P(X) ≥ t] = {w ∈ W | t ≤ P w X}` where the expert's prevision is at least `t`. -/
def expertGeEvent (P : W → Prevision W) (X : W → ℝ) (t : ℝ) : Set W :=
  {w : W | t ≤ P w X}

/-- Membership in `expertGeEvent P X t`. -/
@[simp] theorem mem_expertGeEvent {P : W → Prevision W} {X : W → ℝ} {t : ℝ} {w : W} :
    w ∈ expertGeEvent P X t ↔ t ≤ P w X := Iff.rfl

/-- The event `[P(X) < t] = {w ∈ W | P w X < t}` where the expert's prevision is below `t`. -/
def expertLtEvent (P : W → Prevision W) (X : W → ℝ) (t : ℝ) : Set W :=
  {w : W | P w X < t}

/-- Membership in `expertLtEvent P X t`. -/
@[simp] theorem mem_expertLtEvent {P : W → Prevision W} {X : W → ℝ} {t : ℝ} {w : W} :
    w ∈ expertLtEvent P X t ↔ P w X < t := Iff.rfl

/-- Complement of `expertGeEvent P X t` equals `expertLtEvent P X t`. -/
@[simp] theorem compl_expertGeEvent (P : W → Prevision W) (X : W → ℝ) (t : ℝ) :
    (expertGeEvent P X t)ᶜ = expertLtEvent P X t := by
  ext w
  simp [not_le]

/-- The event `[P(X) ≤ t] = {w ∈ W | P w X ≤ t}` where the expert's prevision is at most `t`. -/
def expertLeEvent (P : W → Prevision W) (X : W → ℝ) (t : ℝ) : Set W :=
  {w : W | P w X ≤ t}

/-- Membership in `expertLeEvent P X t`. -/
@[simp] theorem mem_expertLeEvent {P : W → Prevision W} {X : W → ℝ} {t : ℝ} {w : W} :
    w ∈ expertLeEvent P X t ↔ P w X ≤ t := Iff.rfl

/-- Agent `π` **totally trusts** expert `P` with respect to gamble `X` iff
`π(X | [P(X) ≥ t]) ≥ t` and `π(X | [P(X) ≤ t]) ≤ t` for every `t : ℝ` where the respective
conditional prevision is defined. -/
def TotallyTrustsWRT (π : Prevision W) (P : W → Prevision W) (X : W → ℝ) : Prop :=
  (∀ t : ℝ, π ((expertGeEvent P X t).indicator 1) ≠ 0 →
    t ≤ condPrevision π (expertGeEvent P X t) X) ∧
  (∀ t : ℝ, π ((expertLeEvent P X t).indicator 1) ≠ 0 →
    condPrevision π (expertLeEvent P X t) X ≤ t)

/-- Unfolding characterization of `TotallyTrustsWRT`. -/
@[simp] theorem totallyTrustsWRT_iff {π : Prevision W} {P : W → Prevision W} {X : W → ℝ} :
    TotallyTrustsWRT π P X ↔
      (∀ t : ℝ, π ((expertGeEvent P X t).indicator 1) ≠ 0 →
        t ≤ condPrevision π (expertGeEvent P X t) X) ∧
      (∀ t : ℝ, π ((expertLeEvent P X t).indicator 1) ≠ 0 →
        condPrevision π (expertLeEvent P X t) X ≤ t) := Iff.rfl

/-- Agent `π` **totally trusts** expert `P` (globally) iff `π` totally trusts `P` with respect
to every gamble `X : W → ℝ`. -/
def TotallyTrusts (π : Prevision W) (P : W → Prevision W) : Prop :=
  ∀ X : W → ℝ, TotallyTrustsWRT π P X

/-- Unfolding characterization of `TotallyTrusts`. -/
@[simp] theorem totallyTrusts_iff {π : Prevision W} {P : W → Prevision W} :
    TotallyTrusts π P ↔ ∀ X : W → ℝ, TotallyTrustsWRT π P X := Iff.rfl

/-- A local inaccuracy score `I_X : Prevision W → W → ℝ` relative to `X` is **strictly proper**
iff every coherent prevision `p` uniquely minimizes its expected inaccuracy `p(I_X(q, ·))` among
all previsions `q` having the same expectation `q(X) = p(X)`. -/
def IsLocallyStrictlyProper [Fintype W] (X : W → ℝ) (I_X : Prevision W → W → ℝ) : Prop :=
  ∀ (p q : Prevision W), IsCoherentPrevision p →
    p (fun w ↦ I_X p w) ≤ p (fun w ↦ I_X q w) ∧
      (p (fun w ↦ I_X p w) = p (fun w ↦ I_X q w) ↔ p X = q X)

/-- Unfolding characterization of `IsLocallyStrictlyProper`. -/
@[simp] theorem isLocallyStrictlyProper_iff [Fintype W] {X : W → ℝ}
    {I_X : Prevision W → W → ℝ} :
    IsLocallyStrictlyProper X I_X ↔
      ∀ (p q : Prevision W), IsCoherentPrevision p →
        p (fun w ↦ I_X p w) ≤ p (fun w ↦ I_X q w) ∧
          (p (fun w ↦ I_X p w) = p (fun w ↦ I_X q w) ↔ p X = q X) := Iff.rfl

/-! ### 3. Desirable gambles, error sets, Konek's global inaccuracy, and AE trust -/

/-- Set `D_p = {X : W → ℝ | 0 ≤ p X}` of almost-desirable gambles according to prevision `p`. -/
def desirableSet (p : Prevision W) : Set (W → ℝ) :=
  {X : W → ℝ | 0 ≤ p X}

/-- Membership in `desirableSet p`. -/
@[simp] theorem mem_desirableSet {p : Prevision W} {X : W → ℝ} :
    X ∈ desirableSet p ↔ 0 ≤ p X := Iff.rfl

/-- Set `D_{w} = {X : W → ℝ | 0 ≤ X w}` of gambles almost-desirable at world `w`. -/
def worldDesirableSet (w : W) : Set (W → ℝ) :=
  {X : W → ℝ | 0 ≤ X w}

/-- Membership in `worldDesirableSet w`. -/
@[simp] theorem mem_worldDesirableSet {w : W} {X : W → ℝ} :
    X ∈ worldDesirableSet w ↔ 0 ≤ X w := Iff.rfl

/-- Type 1 error set `F^p_w = D_p \ D_w`: gambles `p` finds almost-desirable that pay `< 0`
at world `w`. -/
def typeOneErrorSet (p : Prevision W) (w : W) : Set (W → ℝ) :=
  desirableSet p \ worldDesirableSet w

/-- Membership in `typeOneErrorSet p w`. -/
@[simp] theorem mem_typeOneErrorSet {p : Prevision W} {w : W} {X : W → ℝ} :
    X ∈ typeOneErrorSet p w ↔ 0 ≤ p X ∧ X w < 0 := by
  simp [typeOneErrorSet]

/-- Type 2 error set `S^p_w = D_w \ D_p`: gambles paying `≥ 0` at world `w` that `p` does not
find almost-desirable. -/
def typeTwoErrorSet (p : Prevision W) (w : W) : Set (W → ℝ) :=
  worldDesirableSet w \ desirableSet p

/-- Membership in `typeTwoErrorSet p w`. -/
@[simp] theorem mem_typeTwoErrorSet {p : Prevision W} {w : W} {X : W → ℝ} :
    X ∈ typeTwoErrorSet p w ↔ 0 ≤ X w ∧ p X < 0 := by
  simp [typeTwoErrorSet]

/-- Admissibility conditions on a Borel measure `μ` on `W → ℝ` defining Konek's global
inaccuracy score:
1. `μ ≪ volume` (absolutely continuous with respect to product Lebesgue measure),
2. `μ` assigns strictly positive measure to every nonempty open set,
3. `μ` is symmetric under gamble negation (`μ.map Neg.neg = μ`, so `μ(-A) = μ(A)` for all
   `A : Set (W → ℝ)`), and
4. every coordinate `X ↦ X w` is `μ`-integrable (which is necessary and sufficient for
   `globalInaccuracy μ p w` to be a finite integral for every `p : Prevision W` and `w : W`). -/
def IsGlobalInaccuracyMeasure [Fintype W] (μ : Measure (W → ℝ)) : Prop :=
  (μ ≪ (volume : Measure (W → ℝ))) ∧
    (∀ U : Set (W → ℝ), IsOpen U → U.Nonempty → 0 < μ U) ∧
    (μ.map Neg.neg = μ) ∧
    (∀ w : W, Integrable (fun X : W → ℝ ↦ X w) μ)

/-- Unfolding characterization of `IsGlobalInaccuracyMeasure`. -/
@[simp] theorem isGlobalInaccuracyMeasure_iff [Fintype W] {μ : Measure (W → ℝ)} :
    IsGlobalInaccuracyMeasure μ ↔
      (μ ≪ (volume : Measure (W → ℝ))) ∧
        (∀ U : Set (W → ℝ), IsOpen U → U.Nonempty → 0 < μ U) ∧
        (μ.map Neg.neg = μ) ∧
        (∀ w : W, Integrable (fun X : W → ℝ ↦ X w) μ) := Iff.rfl

/-- Negation invariance `μ(-A) = μ(A)` for every subset `A : Set (W → ℝ)`. -/
theorem IsGlobalInaccuracyMeasure.measure_neg [Fintype W] {μ : Measure (W → ℝ)}
    (hμ : IsGlobalInaccuracyMeasure μ) (A : Set (W → ℝ)) :
    μ (-A) = μ A := by
  have hmap : μ.map (MeasurableEquiv.neg (W → ℝ)) = μ := hμ.2.2.1
  have happ := congrArg (fun m : Measure (W → ℝ) ↦ m A) hmap
  rw [MeasurableEquiv.map_apply] at happ
  simpa using happ

/-- Konek's global inaccuracy score `I(p, w) = ∫_{F^p_w} |X(w)| dμ + ∫_{S^p_w} |X(w)| dμ`. -/
noncomputable def globalInaccuracy (μ : Measure (W → ℝ)) (p : Prevision W) (w : W) : ℝ :=
  (∫ X in typeOneErrorSet p w, |X w| ∂μ) + ∫ X in typeTwoErrorSet p w, |X w| ∂μ

/-- Unapplied definition of `globalInaccuracy`. -/
theorem globalInaccuracy_def (μ : Measure (W → ℝ)) (p : Prevision W) :
    globalInaccuracy μ p = fun w : W ↦
      (∫ X in typeOneErrorSet p w, |X w| ∂μ) + ∫ X in typeTwoErrorSet p w, |X w| ∂μ := rfl

/-- Pointwise evaluation of `globalInaccuracy`. -/
@[simp] theorem globalInaccuracy_apply (μ : Measure (W → ℝ)) (p : Prevision W) (w : W) :
    globalInaccuracy μ p w =
      (∫ X in typeOneErrorSet p w, |X w| ∂μ) + ∫ X in typeTwoErrorSet p w, |X w| ∂μ := rfl

/-- A global inaccuracy score `I : Prevision W → W → ℝ` is **strictly proper** (over coherent
previsions) iff every coherent prevision `p` uniquely minimizes its expected global inaccuracy
`p(I(q, ·))` among all coherent previsions `q`. -/
def IsGloballyStrictlyProper [Fintype W] (I : Prevision W → W → ℝ) : Prop :=
  ∀ p q : Prevision W, IsCoherentPrevision p → IsCoherentPrevision q →
    p (fun w ↦ I p w) ≤ p (fun w ↦ I q w) ∧
      (p (fun w ↦ I p w) = p (fun w ↦ I q w) ↔ p = q)

/-- Unapplied definition of `IsGloballyStrictlyProper`. -/
theorem isGloballyStrictlyProper_def [Fintype W] (I : Prevision W → W → ℝ) :
    IsGloballyStrictlyProper I =
      ∀ p q : Prevision W, IsCoherentPrevision p → IsCoherentPrevision q →
        p (fun w ↦ I p w) ≤ p (fun w ↦ I q w) ∧
          (p (fun w ↦ I p w) = p (fun w ↦ I q w) ↔ p = q) := rfl

/-- Unfolding characterization of `IsGloballyStrictlyProper`. -/
@[simp] theorem isGloballyStrictlyProper_iff [Fintype W] {I : Prevision W → W → ℝ} :
    IsGloballyStrictlyProper I ↔
      ∀ p q : Prevision W, IsCoherentPrevision p → IsCoherentPrevision q →
        p (fun w ↦ I p w) ≤ p (fun w ↦ I q w) ∧
          (p (fun w ↦ I p w) = p (fun w ↦ I q w) ↔ p = q) := Iff.rfl

/-- Agent `π` **almost everywhere trusts** expert `P` iff the set of gambles `X : W → ℝ` where
`π(· | [P(X) ≥ 0])` is defined and `π(X | [P(X) ≥ 0]) < 0` has product Lebesgue measure zero. -/
def AlmostEverywhereTrusts [Fintype W] (π : Prevision W) (P : W → Prevision W) : Prop :=
  (volume : Measure (W → ℝ)) {X : W → ℝ |
    π ((expertGeEvent P X 0).indicator 1) ≠ 0 ∧
      condPrevision π (expertGeEvent P X 0) X < 0} = 0

/-- Unfolding characterization of `AlmostEverywhereTrusts`. -/
@[simp] theorem almostEverywhereTrusts_iff [Fintype W] {π : Prevision W} {P : W → Prevision W} :
    AlmostEverywhereTrusts π P ↔
      (volume : Measure (W → ℝ)) {X : W → ℝ |
        π ((expertGeEvent P X 0).indicator 1) ≠ 0 ∧
          condPrevision π (expertGeEvent P X 0) X < 0} = 0 := Iff.rfl

/-! ### 4. Intended-domain non-vacuity witness -/

/-- Canonical standard product Gaussian measure on `W → ℝ`, witnessing that
`IsGlobalInaccuracyMeasure` is non-vacuous on every finite world space `W`. -/
noncomputable def stdGaussianProductMeasure (W : Type*) [Fintype W] : Measure (W → ℝ) :=
  Measure.pi fun _ : W ↦ gaussianReal 0 1

/-- Unapplied definition of `stdGaussianProductMeasure`. -/
theorem stdGaussianProductMeasure_def (W : Type*) [Fintype W] :
    stdGaussianProductMeasure W = Measure.pi fun _ : W ↦ gaussianReal 0 1 := rfl

end ConditionalAndTrust

end Papers.arxiv_2304_11166
