module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domingos Djinja, Sergei Silvestrov, Alex
   Behakanira Tumwesigye, "Representations of polynomial covariance type commutation relations
   by piecewise function multiplication and composition operators", arXiv:2305.10454,
   https://arxiv.org/abs/2305.10454v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Topology.Order.IntermediateValue

/-!
# Piecewise Function Multiplication Operators on `Lp` Spaces

This module formalizes under standard Lean axioms the theory of bounded multiplication operators
and piecewise indicator multiplication operators on `MeasureTheory.Lp ℝ p μ` (`1 ≤ p ≤ ∞`)
satisfying polynomial covariance commutation relations `A * B = B * F(A)` from Section 3 and
Proposition 5.1 of Djinja, Silvestrov, and Tumwesigye (`arXiv:2305.10454v1`).

Operators are modeled as genuine continuous linear endomorphisms `Lp ℝ p μ →L[ℝ] Lp ℝ p μ` and
polynomial operator evaluations `F(A)` via `Polynomial.aeval A F`.

## Main declarations

* `Papers.arxiv_2305_10454.mulLpOp`: bounded multiplication operator `(A x)(t) = a(t) x(t)` on
  `Lp ℝ p μ` induced by `ha : MemLp a ∞ μ`.
* `Papers.arxiv_2305_10454.mulLpOp_eq_iff_ae_eq`: injectivity of `mulLpOp` up to `μ`-almost
  everywhere equality on any `σ`-finite measure space.
* `Papers.arxiv_2305_10454.mulLpOp_comm_aeval_iff` and
  `Papers.arxiv_2305_10454.mulLpOp_comm_aeval_real_iff`: characterization of `A * B = B * F(A)`
  for multiplication operators via `μ (support b ∩ support (a - F ∘ a)) = 0`.
* `Papers.arxiv_2305_10454.piecewiseMulFun` and `Papers.arxiv_2305_10454.piecewiseMulLpOp`:
  piecewise indicator multiplication symbol `∑ i, α i * a(t) * I_{G i}(t)` and the associated
  bounded operator on `Lp ℝ p μ`.
* `Papers.arxiv_2305_10454.piecewiseMulLpOp_comm_aeval_iff` and
  `Papers.arxiv_2305_10454.piecewiseMulLpOp_comm_aeval_real_iff`: almost-everywhere symbol
  characterization of `A * B = B * (δ₀ + F(A))` when `F(0) = 0`.
* `Papers.arxiv_2305_10454.ex32_comm_iff_eqns`, `Papers.arxiv_2305_10454.ex32_comm_iff_cases`,
  and `Papers.arxiv_2305_10454.ex32_fix_nonempty`: explicit `L_p([1, 3])` example for
  `F(z) = δ₀ + δ₃ z^3` and full four-branch parameter classification.
* `Papers.arxiv_2305_10454.piecewiseMulLpOp_comm_same_partition_iff` and
  `Papers.arxiv_2305_10454.piecewiseMulLpOp_comm_same_partition_real_iff`: specialization to a
  common family of pairwise null-overlapping measurable sets.
* `Papers.arxiv_2305_10454.cor_const_monomial_counterexample`,
  `Papers.arxiv_2305_10454.piecewiseMulLpOp_comm_const_iff`, and
  `Papers.arxiv_2305_10454.piecewiseMulLpOp_comm_const_iff_of_ae_cover`: counterexample to the
  unstated-covering case of the constant-polynomial corollary and sharp unconditional and
  almost-everywhere-covering characterizations.
* `Papers.arxiv_2305_10454.piecewiseMulLpOp_comm_indicator_iff` and
  `Papers.arxiv_2305_10454.piecewiseMulLpOp_comm_indicator_real_iff`: single-piece indicator
  operator `B` supported on `G k`.
* `Papers.arxiv_2305_10454.ex36_comm_pow_iff`: explicit `L_p([0, 1])` monomial example reducing
  `A * B = B * A^n` to `β^n = β`.

## Source correspondence

* Proposition 5.1: `mulLpOp_comm_aeval_iff`,
  `mulLpOp_comm_aeval_real_iff`.
* Proposition 3.1: `piecewiseMulLpOp_comm_aeval_iff`,
  `piecewiseMulLpOp_comm_aeval_real_iff` (generalized by omitting the unused null-overlap assumption
  on `H`).
* Example 3.2: `ex32OpA`, `ex32OpB`,
  `ex32_comm_iff_eqns`, `ex32_comm_iff_cases`, `ex32_fix_nonempty`.
* Corollary 3.3:
  `piecewiseMulLpOp_comm_same_partition_iff`, `piecewiseMulLpOp_comm_same_partition_real_iff`.
* Corollary 3.4: `cor_const_monomial_counterexample`, `piecewiseMulLpOp_comm_const_iff`,
  `piecewiseMulLpOp_comm_const_iff_of_ae_cover`.
* Corollary 3.5:
  `piecewiseMulLpOp_comm_indicator_iff`, `piecewiseMulLpOp_comm_indicator_real_iff` (generalized to
  arbitrary polynomials `F : Polynomial ℝ`).
* Example 3.6: `ex36OpA`, `ex36OpB`, `ex36_comm_pow_iff`.

## Formalization Notes

* **Corollary 3.4 (`arXiv:2305.10454v1`, Section 3)**: In `arXiv:2305.10454v1`, Corollary 3.4
  considers operators `A` and `B` from equation `(5)`
  with `β_j ≠ 0` for all `j` and constant polynomial `F₁(z) = δ₀`, asserting that `A B = B F₁(A)`
  holds if and only if `supp(α_i a - δ₀) ∩ supp b ∩ (G_i ∩ H_j)` has Lebesgue measure zero for all
  `i, j`. Because `(5)` does not require `⋃_i G_i` to cover `H_j` up to measure zero, `(A B x)(t)`
  vanishes on `H_j \ ⋃_i G_i` whereas `(B F₁(A) x)(t) = δ₀ β_j b(t) x(t)` almost everywhere on
  `H_j \ ⋃_i G_i`. When `δ₀ ≠ 0` and `supp b ∩ (H_j \ ⋃_i G_i)` has positive measure, the support
  condition on `G_i ∩ H_j` can hold while `A B ≠ B F₁(A)` (witnessed on `L_2(ℝ)` in
  `cor_const_monomial_counterexample`). The sharp equivalence adds
  `δ₀ = 0 ∨ ∀ j, μ (support b ∩ (H j \ ⋃ i, G i)) = 0` (`piecewiseMulLpOp_comm_const_iff`), and
  recovers the stated condition under `∀ j, μ (H j \ ⋃ i, G i) = 0`
  (`piecewiseMulLpOp_comm_const_iff_of_ae_cover`).
-/

public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace Papers.arxiv_2305_10454

/-! ### General `Lp` multiplication operators and diagonal polynomial commutation -/

section MulLpOp

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Bounded linear multiplication operator `(A x)(t) = a(t) x(t)` on `MeasureTheory.Lp ℝ p μ`
associated with an essentially bounded symbol `a`. -/
@[expose]
def mulLpOp (p : ℝ≥0∞) [Fact (1 ≤ p)] {a : Ω → ℝ} (ha : MemLp a ∞ μ) :
    Lp ℝ p μ →L[ℝ] Lp ℝ p μ :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL μ ∞ p p (ha.toLp a)

lemma mulLpOp_def (p : ℝ≥0∞) [Fact (1 ≤ p)] {a : Ω → ℝ} (ha : MemLp a ∞ μ) :
    mulLpOp p ha = (ContinuousLinearMap.mul ℝ ℝ).holderL μ ∞ p p (ha.toLp a) :=
  rfl

lemma coeFn_mulLpOp (p : ℝ≥0∞) [Fact (1 ≤ p)] {a : Ω → ℝ} (ha : MemLp a ∞ μ)
    (x : Lp ℝ p μ) :
    mulLpOp p ha x =ᵐ[μ] fun t ↦ a t * x t := by
  rw [mulLpOp_def, ContinuousLinearMap.holderL_apply_apply]
  filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := p) (ha.toLp a) x,
    ha.coeFn_toLp] with t ht ha_t
  simpa [ha_t] using ht

private lemma clm_lp_ext_of_ae {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {T₁ T₂ : Lp ℝ p μ →L[ℝ] Lp ℝ p μ} (h : ∀ x : Lp ℝ p μ, T₁ x =ᵐ[μ] T₂ x) :
    T₁ = T₂ :=
  ContinuousLinearMap.ext fun x ↦ Lp.ext_iff.mpr (h x)

lemma mulLpOp_congr_ae (p : ℝ≥0∞) [Fact (1 ≤ p)] {a b : Ω → ℝ}
    (ha : MemLp a ∞ μ) (hb : MemLp b ∞ μ) (hab : a =ᵐ[μ] b) :
    mulLpOp p ha = mulLpOp p hb := by
  rw [mulLpOp_def, mulLpOp_def, MemLp.toLp_congr ha hb hab]

@[simp, grind =]
lemma mulLpOp_zero (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    mulLpOp p (MemLp.zero : MemLp (0 : Ω → ℝ) ∞ μ) = 0 := by
  refine clm_lp_ext_of_ae fun x ↦ ?_
  rw [zero_apply]
  filter_upwards [coeFn_mulLpOp p (MemLp.zero : MemLp (0 : Ω → ℝ) ∞ μ) x,
    Lp.coeFn_zero ℝ p μ] with t ht h0
  rw [ht, h0]
  simp

@[simp, grind =]
lemma mulLpOp_one (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    mulLpOp p (memLp_top_const (1 : ℝ) : MemLp (fun _ : Ω ↦ (1 : ℝ)) ∞ μ) = 1 := by
  refine clm_lp_ext_of_ae fun x ↦ ?_
  filter_upwards [coeFn_mulLpOp p (memLp_top_const (1 : ℝ)) x] with t ht
  simpa using ht

lemma mulLpOp_const (p : ℝ≥0∞) [Fact (1 ≤ p)] (c : ℝ) :
    mulLpOp p (memLp_top_const c : MemLp (fun _ : Ω ↦ c) ∞ μ) =
      algebraMap ℝ (Lp ℝ p μ →L[ℝ] Lp ℝ p μ) c := by
  refine clm_lp_ext_of_ae fun x ↦ ?_
  change mulLpOp p (memLp_top_const c) x =ᵐ[μ] (c • (1 : Lp ℝ p μ →L[ℝ] Lp ℝ p μ)) x
  filter_upwards [coeFn_mulLpOp p (memLp_top_const c) x, Lp.coeFn_smul c x] with t ht hs
  simpa [hs] using ht

lemma mulLpOp_add (p : ℝ≥0∞) [Fact (1 ≤ p)] {a b : Ω → ℝ}
    (ha : MemLp a ∞ μ) (hb : MemLp b ∞ μ) :
    mulLpOp p (ha.add hb) = mulLpOp p ha + mulLpOp p hb := by
  rw [mulLpOp_def, mulLpOp_def, mulLpOp_def, MemLp.toLp_add, map_add]

lemma mulLpOp_sub (p : ℝ≥0∞) [Fact (1 ≤ p)] {a b : Ω → ℝ}
    (ha : MemLp a ∞ μ) (hb : MemLp b ∞ μ) :
    mulLpOp p (ha.sub hb) = mulLpOp p ha - mulLpOp p hb := by
  rw [mulLpOp_def, mulLpOp_def, mulLpOp_def, MemLp.toLp_sub, map_sub]

lemma mulLpOp_smul (p : ℝ≥0∞) [Fact (1 ≤ p)] (c : ℝ) {a : Ω → ℝ} (ha : MemLp a ∞ μ) :
    mulLpOp p (ha.const_smul c) = c • mulLpOp p ha := by
  rw [mulLpOp_def, mulLpOp_def, MemLp.toLp_const_smul, map_smul]

lemma mulLpOp_mul (p : ℝ≥0∞) [Fact (1 ≤ p)] {a b : Ω → ℝ}
    (ha : MemLp a ∞ μ) (hb : MemLp b ∞ μ) :
    mulLpOp p ha * mulLpOp p hb = mulLpOp p (ha.mul hb) := by
  refine clm_lp_ext_of_ae fun x ↦ ?_
  change mulLpOp p ha (mulLpOp p hb x) =ᵐ[μ] mulLpOp p (ha.mul hb) x
  filter_upwards [coeFn_mulLpOp p ha (mulLpOp p hb x), coeFn_mulLpOp p hb x,
    coeFn_mulLpOp p (ha.mul hb) x] with t h1 h2 h3
  rw [h1, h2, h3]
  simp [Pi.mul_apply, mul_assoc]

lemma coeFn_mulLpOp_mul (p : ℝ≥0∞) [Fact (1 ≤ p)] {a b : Ω → ℝ}
    (ha : MemLp a ∞ μ) (hb : MemLp b ∞ μ) (x : Lp ℝ p μ) :
    (mulLpOp p ha * mulLpOp p hb) x =ᵐ[μ] fun t ↦ a t * b t * x t := by
  rw [mulLpOp_mul]
  exact coeFn_mulLpOp p (ha.mul hb) x

lemma coeFn_mulLpOp_pow (p : ℝ≥0∞) [Fact (1 ≤ p)] {a : Ω → ℝ}
    (ha : MemLp a ∞ μ) (n : ℕ) (x : Lp ℝ p μ) :
    (mulLpOp p ha ^ n) x =ᵐ[μ] fun t ↦ a t ^ n * x t := by
  induction n generalizing x with
  | zero =>
    filter_upwards with t
    simp
  | succ n ih =>
    rw [pow_succ']
    change mulLpOp p ha ((mulLpOp p ha ^ n) x) =ᵐ[μ] fun t ↦ a t ^ (n + 1) * x t
    filter_upwards [coeFn_mulLpOp p ha ((mulLpOp p ha ^ n) x), ih x] with t h1 h2
    rw [h1, h2, pow_succ', mul_assoc]

/-- Evaluating a real polynomial at an `L_∞`-symbol `a` preserves `MemLp _ ∞ μ`. -/
lemma memLp_top_polynomial_eval {a : Ω → ℝ} (ha : MemLp a ∞ μ) (F : Polynomial ℝ) :
    MemLp (fun t ↦ F.eval (a t)) ∞ μ := by
  induction F using Polynomial.induction_on with
  | C c =>
    simpa [Polynomial.eval_C] using (memLp_top_const c : MemLp (fun _ : Ω ↦ c) ∞ μ)
  | add P Q hP hQ =>
    convert hP.add hQ using 1
    ext t
    simp
  | monomial n c _ =>
    have hpow : ∀ k : ℕ, MemLp (fun t ↦ a t ^ k) ∞ μ := by
      intro k
      induction k with
      | zero => simpa using (memLp_top_const (1 : ℝ) : MemLp (fun _ : Ω ↦ (1 : ℝ)) ∞ μ)
      | succ k ihk =>
        have hm : MemLp ((fun t ↦ a t ^ k) * a) ∞ μ := ihk.mul ha
        convert hm using 1
        ext t
        simp [pow_succ]
    convert (hpow (n + 1)).const_smul c using 1
    ext t
    simp

/-- Polynomial functional calculus `Polynomial.aeval (mulLpOp p ha) F` acts as multiplication by
`t ↦ F.eval (a t)`. -/
theorem coeFn_aeval_mulLpOp (p : ℝ≥0∞) [Fact (1 ≤ p)] {a : Ω → ℝ}
    (ha : MemLp a ∞ μ) (F : Polynomial ℝ) (x : Lp ℝ p μ) :
    (Polynomial.aeval (mulLpOp p ha) F) x =ᵐ[μ] fun t ↦ F.eval (a t) * x t := by
  induction F using Polynomial.induction_on with
  | C c =>
    rw [Polynomial.aeval_C, ← mulLpOp_const p c]
    simpa [Polynomial.eval_C] using coeFn_mulLpOp p (memLp_top_const c) x
  | add P Q hP hQ =>
    rw [map_add, add_apply]
    filter_upwards [Lp.coeFn_add ((Polynomial.aeval (mulLpOp p ha) P) x)
      ((Polynomial.aeval (mulLpOp p ha) Q) x), hP, hQ] with t hadd htP htQ
    exact hadd.trans (by rw [Pi.add_apply, htP, htQ, Polynomial.eval_add, add_mul])
  | monomial n c _ =>
    rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
    change (algebraMap ℝ (Lp ℝ p μ →L[ℝ] Lp ℝ p μ) c * (mulLpOp p ha ^ (n + 1))) x =ᵐ[μ] _
    have hsmul :
        (algebraMap ℝ (Lp ℝ p μ →L[ℝ] Lp ℝ p μ) c * (mulLpOp p ha ^ (n + 1))) x =
          c • ((mulLpOp p ha ^ (n + 1)) x) := by
      rw [Algebra.algebraMap_eq_smul_one]
      rfl
    rw [hsmul]
    filter_upwards [Lp.coeFn_smul c ((mulLpOp p ha ^ (n + 1)) x),
      coeFn_mulLpOp_pow p ha (n + 1) x] with t hs hpow
    simp [hs, hpow, mul_assoc]

lemma aeval_mulLpOp_eq_mulLpOp (p : ℝ≥0∞) [Fact (1 ≤ p)] {a : Ω → ℝ}
    (ha : MemLp a ∞ μ) (F : Polynomial ℝ) :
    Polynomial.aeval (mulLpOp p ha) F = mulLpOp p (memLp_top_polynomial_eval ha F) := by
  refine clm_lp_ext_of_ae fun x ↦ ?_
  exact (coeFn_aeval_mulLpOp p ha F x).trans
    (coeFn_mulLpOp p (memLp_top_polynomial_eval ha F) x).symm

/-- On a `σ`-finite measure space, two bounded multiplication operators on `Lp ℝ p μ` are equal if
and only if their symbols agree `μ`-almost everywhere. -/
theorem mulLpOp_eq_iff_ae_eq [SigmaFinite μ] (p : ℝ≥0∞) [Fact (1 ≤ p)] {f g : Ω → ℝ}
    (hf : MemLp f ∞ μ) (hg : MemLp g ∞ μ) :
    mulLpOp p hf = mulLpOp p hg ↔ f =ᵐ[μ] g := by
  refine ⟨fun h ↦ ?_, mulLpOp_congr_ae p hf hg⟩
  let f' : Ω → ℝ := hf.aestronglyMeasurable.mk f
  let g' : Ω → ℝ := hg.aestronglyMeasurable.mk g
  have hf' : f =ᵐ[μ] f' := hf.aestronglyMeasurable.ae_eq_mk
  have hg' : g =ᵐ[μ] g' := hg.aestronglyMeasurable.ae_eq_mk
  have hs_meas : MeasurableSet {t | f' t ≠ g' t} := by
    have hsub_meas : Measurable (fun t ↦ f' t - g' t) :=
      hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable.sub
        hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have heq_set : {t | f' t ≠ g' t} = (fun t ↦ f' t - g' t) ⁻¹' {(0 : ℝ)}ᶜ := by
      ext t
      simp [sub_eq_zero]
    rw [heq_set]
    exact hsub_meas (measurableSet_singleton (0 : ℝ)).compl
  have hs_null : μ {t | f' t ≠ g' t} = 0 := by
    by_contra hne
    obtain ⟨E, hE_meas, hEs, hE_pos, hE_lt⟩ :=
      Measure.exists_subset_measure_lt_top hs_meas (pos_iff_ne_zero.mpr hne)
    let x : Lp ℝ p μ := indicatorConstLp p hE_meas hE_lt.ne (1 : ℝ)
    have hx_eq : mulLpOp p hf x = mulLpOp p hg x := congrArg (fun T ↦ T x) h
    have hx_coe : (x : Ω → ℝ) =ᵐ[μ] E.indicator (fun _ ↦ (1 : ℝ)) := indicatorConstLp_coeFn
    have hae : ∀ᵐ t ∂μ, f' t * E.indicator (1 : Ω → ℝ) t = g' t * E.indicator (1 : Ω → ℝ) t := by
      filter_upwards [(coeFn_mulLpOp p hf x).symm.trans
          ((Lp.ext_iff.mp hx_eq).trans (coeFn_mulLpOp p hg x)),
        hx_coe, hf', hg'] with t hmul hE hft hgt
      rw [← hft, ← hgt]
      change f t * E.indicator (fun _ ↦ (1 : ℝ)) t = g t * E.indicator (fun _ ↦ (1 : ℝ)) t
      rw [← hE]
      exact hmul
    have hsub : E ⊆ {t | f' t * E.indicator (1 : Ω → ℝ) t ≠ g' t * E.indicator (1 : Ω → ℝ) t} := by
      intro t ht
      simp only [Set.mem_ofPred_eq, Set.indicator_of_mem ht, Pi.one_apply, mul_one]
      exact hEs ht
    exact hE_pos.ne' (measure_mono_null hsub (ae_iff.mp hae))
  have hfg' : f' =ᵐ[μ] g' := by
    rw [Filter.EventuallyEq, ae_iff]
    simpa using hs_null
  exact hf'.trans (hfg'.trans hg'.symm)

/-- General `σ`-finite characterization of the polynomial covariance relation `A * B = B * F(A)`
for multiplication operators on `Lp ℝ p μ`. -/
theorem mulLpOp_comm_aeval_iff [SigmaFinite μ] (p : ℝ≥0∞) [Fact (1 ≤ p)] {a b : Ω → ℝ}
    (ha : MemLp a ∞ μ) (hb : MemLp b ∞ μ) (F : Polynomial ℝ) :
    mulLpOp p ha * mulLpOp p hb = mulLpOp p hb * Polynomial.aeval (mulLpOp p ha) F ↔
      μ (Function.support b ∩ Function.support (fun t ↦ a t - F.eval (a t))) = 0 := by
  rw [mulLpOp_mul, aeval_mulLpOp_eq_mulLpOp, mulLpOp_mul, mulLpOp_eq_iff_ae_eq]
  change (∀ᵐ t ∂μ, a t * b t = b t * F.eval (a t)) ↔ _
  rw [ae_iff]
  suffices {t | ¬ a t * b t = b t * F.eval (a t)} =
      Function.support b ∩ Function.support (fun t ↦ a t - F.eval (a t)) by
    rw [this]
  ext t
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Function.mem_support, sub_ne_zero]
  constructor
  · intro hne
    refine ⟨fun hb0 ↦ hne (by simp [hb0]), fun haF ↦ hne ?_⟩
    linear_combination b t * haF
  · rintro ⟨hb0, haF⟩ heq
    apply haF
    exact mul_right_cancel₀ hb0 (heq.trans (mul_comm _ _))

/-- Characterization of `A * B = B * F(A)` for multiplication operators `(A x)(t) = a(t) x(t)` and
`(B x)(t) = b(t) x(t)` on `Lp ℝ p (volume : Measure ℝ)` (`1 ≤ p ≤ ∞`). -/
theorem mulLpOp_comm_aeval_real_iff (p : ℝ≥0∞) [Fact (1 ≤ p)] {a b : ℝ → ℝ}
    (ha : MemLp a ∞ (volume : Measure ℝ)) (hb : MemLp b ∞ (volume : Measure ℝ))
    (F : Polynomial ℝ) :
    mulLpOp p ha * mulLpOp p hb = mulLpOp p hb * Polynomial.aeval (mulLpOp p ha) F ↔
      volume (Function.support b ∩ Function.support (fun t ↦ a t - F.eval (a t))) = 0 :=
  mulLpOp_comm_aeval_iff p ha hb F

end MulLpOp

/-! ### Piecewise indicator multiplication operators and general two-family commutation -/

section PiecewiseMulFun

variable {Ω : Type*}

/-- Piecewise indicator symbol `t ↦ ∑ i, α i * a(t) * I_{G i}(t)` associated with scalar weights
`α`, base function `a`, and family of sets `G`. -/
@[expose]
def piecewiseMulFun {l : ℕ} (α : Fin l → ℝ) (a : Ω → ℝ) (G : Fin l → Set Ω) : Ω → ℝ :=
  fun t ↦ ∑ i : Fin l, α i * a t * (G i).indicator 1 t

lemma piecewiseMulFun_def {l : ℕ} (α : Fin l → ℝ) (a : Ω → ℝ) (G : Fin l → Set Ω) :
    piecewiseMulFun α a G = fun t ↦ ∑ i : Fin l, α i * a t * (G i).indicator 1 t :=
  rfl

@[simp, grind =]
lemma piecewiseMulFun_apply {l : ℕ} (α : Fin l → ℝ) (a : Ω → ℝ) (G : Fin l → Set Ω) (t : Ω) :
    piecewiseMulFun α a G t = ∑ i : Fin l, α i * a t * (G i).indicator 1 t :=
  rfl

private lemma piecewiseMulFun_eq_at_of_unique {l : ℕ} (α : Fin l → ℝ) (a : Ω → ℝ)
    (G : Fin l → Set Ω) {t : Ω} {i₀ : Fin l} (hti₀ : t ∈ G i₀)
    (huniq : ∀ i j : Fin l, i ≠ j → ¬ (t ∈ G i ∧ t ∈ G j)) :
    piecewiseMulFun α a G t = α i₀ * a t := by
  rw [piecewiseMulFun_apply, Finset.sum_eq_single i₀]
  · simp [Set.indicator_of_mem hti₀]
  · intro i _ hi
    have hnot : t ∉ G i := fun hti ↦ huniq i i₀ hi ⟨hti, hti₀⟩
    simp [Set.indicator_of_notMem hnot]
  · simp

private lemma piecewiseMulFun_eq_zero_of_forall_not_mem {l : ℕ} (α : Fin l → ℝ) (a : Ω → ℝ)
    (G : Fin l → Set Ω) {t : Ω} (hnot : ∀ i : Fin l, t ∉ G i) :
    piecewiseMulFun α a G t = 0 := by
  rw [piecewiseMulFun_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  simp [Set.indicator_of_notMem (hnot i)]

private lemma indicator_mul_indicator_one (E F : Set Ω) (t : Ω) :
    E.indicator (1 : Ω → ℝ) t * F.indicator (1 : Ω → ℝ) t = (E ∩ F).indicator (1 : Ω → ℝ) t := by
  by_cases hE : t ∈ E <;> by_cases hF : t ∈ F <;> simp [hE, hF]

lemma piecewiseMulFun_mul_eq {l m : ℕ} (α : Fin l → ℝ) (β : Fin m → ℝ)
    (a b : Ω → ℝ) (G : Fin l → Set Ω) (H : Fin m → Set Ω) (t : Ω) :
    piecewiseMulFun α a G t * piecewiseMulFun β b H t =
      ∑ i : Fin l, ∑ j : Fin m, α i * β j * a t * b t * (G i ∩ H j).indicator 1 t := by
  rw [piecewiseMulFun_apply, piecewiseMulFun_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← indicator_mul_indicator_one]
  ring

end PiecewiseMulFun

section PiecewiseMulLpOp

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- If `a` is essentially bounded on the union of the nonzero-coefficient pieces `G i` (with each
`G i` measurable), then `piecewiseMulFun α a G` is essentially bounded on `μ`. -/
lemma memLp_top_piecewiseMulFun_of_restrict {l : ℕ} (α : Fin l → ℝ) {G : Fin l → Set Ω}
    (hG : ∀ i, MeasurableSet (G i)) {a : Ω → ℝ}
    (ha : MemLp a ∞ (μ.restrict (⋃ i ∈ Finset.univ.filter (fun i ↦ α i ≠ 0), G i))) :
    MemLp (piecewiseMulFun α a G) ∞ μ := by
  have hterm : ∀ i : Fin l, MemLp (fun t ↦ α i * a t * (G i).indicator 1 t) ∞ μ := by
    intro i
    by_cases hαi : α i = 0
    · simp only [hαi, zero_mul]
      exact MemLp.zero
    · have hsub : G i ⊆ ⋃ j ∈ Finset.univ.filter (fun j ↦ α j ≠ 0), G j :=
        Set.subset_biUnion_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hαi⟩)
      have ha_i : MemLp a ∞ (μ.restrict (G i)) :=
        ha.mono_measure (Measure.restrict_mono hsub le_rfl)
      have hind_mem : MemLp ((G i).indicator a) ∞ μ :=
        (memLp_indicator_iff_restrict (hG i).nullMeasurableSet).mpr ha_i
      have hind_eq :
          (fun t ↦ α i * a t * (G i).indicator 1 t) = fun t ↦ α i • (G i).indicator a t := by
        ext t
        by_cases ht : t ∈ G i <;> simp [ht]
      rw [hind_eq]
      exact hind_mem.const_smul (α i)
  have hsum :
      MemLp (∑ i ∈ (Finset.univ : Finset (Fin l)), fun t ↦ α i * a t * (G i).indicator 1 t) ∞ μ :=
    Finset.sum_induction (fun i t ↦ α i * a t * (G i).indicator 1 t) (fun f ↦ MemLp f ∞ μ)
      (fun _ _ hf hg ↦ hf.add hg) MemLp.zero fun i _ ↦ hterm i
  have heq :
      (∑ i ∈ (Finset.univ : Finset (Fin l)), fun t ↦ α i * a t * (G i).indicator 1 t) =
        piecewiseMulFun α a G := by
    ext t
    simp [piecewiseMulFun_apply]
  rwa [heq] at hsum

/-- If `a` is essentially bounded on each nonzero-coefficient measurable piece `G i`, then
`piecewiseMulFun α a G` is essentially bounded on `μ`. -/
lemma memLp_top_piecewiseMulFun_of_forall_restrict {l : ℕ} (α : Fin l → ℝ) {G : Fin l → Set Ω}
    (hG : ∀ i, MeasurableSet (G i)) {a : Ω → ℝ}
    (ha : ∀ i : Fin l, α i ≠ 0 → MemLp a ∞ (μ.restrict (G i))) :
    MemLp (piecewiseMulFun α a G) ∞ μ := by
  have hterm : ∀ i : Fin l, MemLp (fun t ↦ α i * a t * (G i).indicator 1 t) ∞ μ := by
    intro i
    by_cases hαi : α i = 0
    · simp only [hαi, zero_mul]
      exact MemLp.zero
    · have ha_i := ha i hαi
      have hind_mem : MemLp ((G i).indicator a) ∞ μ :=
        (memLp_indicator_iff_restrict (hG i).nullMeasurableSet).mpr ha_i
      have hind_eq :
          (fun t ↦ α i * a t * (G i).indicator 1 t) = fun t ↦ α i • (G i).indicator a t := by
        ext t
        by_cases ht : t ∈ G i <;> simp [ht]
      rw [hind_eq]
      exact hind_mem.const_smul (α i)
  have hsum :
      MemLp (∑ i ∈ (Finset.univ : Finset (Fin l)), fun t ↦ α i * a t * (G i).indicator 1 t) ∞ μ :=
    Finset.sum_induction (fun i t ↦ α i * a t * (G i).indicator 1 t) (fun f ↦ MemLp f ∞ μ)
      (fun _ _ hf hg ↦ hf.add hg) MemLp.zero fun i _ ↦ hterm i
  have heq :
      (∑ i ∈ (Finset.univ : Finset (Fin l)), fun t ↦ α i * a t * (G i).indicator 1 t) =
        piecewiseMulFun α a G := by
    ext t
    simp [piecewiseMulFun_apply]
  rwa [heq] at hsum

/-- If `a` is essentially bounded and each `G i` is measurable, `piecewiseMulFun α a G` is
essentially bounded. -/
lemma memLp_top_piecewiseMulFun {l : ℕ} (α : Fin l → ℝ) {G : Fin l → Set Ω}
    (hG : ∀ i, MeasurableSet (G i)) {a : Ω → ℝ} (ha : MemLp a ∞ μ) :
    MemLp (piecewiseMulFun α a G) ∞ μ :=
  memLp_top_piecewiseMulFun_of_restrict α hG (ha.restrict _)

private lemma ae_not_mem_inter_of_pairwise_null {l : ℕ} {G : Fin l → Set Ω}
    (hG_disj : Pairwise fun i j ↦ μ (G i ∩ G j) = 0) :
    ∀ᵐ t ∂μ, ∀ i j : Fin l, i ≠ j → ¬ (t ∈ G i ∧ t ∈ G j) := by
  have hnull : μ (⋃ i : Fin l, ⋃ j : Fin l, if i = j then ∅ else G i ∩ G j) = 0 := by
    refine measure_iUnion_null fun i ↦ measure_iUnion_null fun j ↦ ?_
    split_ifs with hij
    · simp
    · exact hG_disj hij
  rw [ae_iff]
  refine measure_mono_null (fun t ht ↦ ?_) hnull
  push Not at ht
  rcases ht with ⟨i, j, hij, hti, htj⟩
  exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, by simp [hij, hti, htj]⟩⟩

/-- For pairwise `μ`-null-overlapping measurable sets `G i`, `piecewiseMulFun α a G` is in
`L_∞(μ)` if and only if `a` is in `L_∞` on the union of the nonzero-coefficient sets `G i`. -/
lemma memLp_top_piecewiseMulFun_iff_of_pairwise_null {l : ℕ} (α : Fin l → ℝ)
    {G : Fin l → Set Ω} (hG : ∀ i, MeasurableSet (G i))
    (hG_disj : Pairwise fun i j ↦ μ (G i ∩ G j) = 0) {a : Ω → ℝ} :
    MemLp (piecewiseMulFun α a G) ∞ μ ↔
      MemLp a ∞ (μ.restrict (⋃ i ∈ Finset.univ.filter (fun i ↦ α i ≠ 0), G i)) := by
  constructor
  · intro hmem
    have h_each : ∀ i : Fin l, α i ≠ 0 → MemLp a ∞ (μ.restrict (G i)) := by
      intro i hαi
      have hae_i :
          (fun t ↦ (α i)⁻¹ * piecewiseMulFun α a G t) =ᵐ[μ.restrict (G i)] a := by
        filter_upwards [ae_restrict_mem (hG i),
          ae_restrict_of_ae (ae_not_mem_inter_of_pairwise_null hG_disj)] with t hti huniq
        rw [piecewiseMulFun_eq_at_of_unique α a G hti huniq, inv_mul_cancel_left₀ hαi]
      exact ((hmem.restrict (G i)).const_smul (α i)⁻¹).ae_eq hae_i
    have hU_meas : MeasurableSet (⋃ i ∈ Finset.univ.filter (fun i ↦ α i ≠ 0), G i) :=
      Finset.measurableSet_biUnion _ fun i _ ↦ hG i
    have h_ind_each :
        ∀ i ∈ Finset.univ.filter (fun i ↦ α i ≠ 0),
          MemLp ((G i).indicator a) ∞ μ := fun i hi ↦
      (memLp_indicator_iff_restrict (hG i).nullMeasurableSet).mpr
        (h_each i (Finset.mem_filter.mp hi).2)
    have hU_eq :
        MemLp ((⋃ i ∈ Finset.univ.filter (fun i ↦ α i ≠ 0), G i).indicator a) ∞ μ := by
      let S := Finset.univ.filter (fun i ↦ α i ≠ 0)
      have hae_U :
          (fun t ↦ ∑ i ∈ S, (G i).indicator a t) =ᵐ[μ]
            (⋃ i ∈ S, G i).indicator a := by
        filter_upwards [ae_not_mem_inter_of_pairwise_null hG_disj] with t huniq
        by_cases hex : ∃ i ∈ S, t ∈ G i
        · rcases hex with ⟨i₀, hi₀, hti₀⟩
          rw [Set.indicator_of_mem (Set.mem_iUnion₂.mpr ⟨i₀, hi₀, hti₀⟩), Finset.sum_eq_single i₀]
          · simp [Set.indicator_of_mem hti₀]
          · intro j _ hji
            simp [Set.indicator_of_notMem (fun htj ↦ huniq j i₀ hji ⟨htj, hti₀⟩)]
          · intro hi₀_not
            exact False.elim (hi₀_not hi₀)
        · push Not at hex
          have hnotU : t ∉ ⋃ i ∈ S, G i := by
            simp only [Set.mem_iUnion, exists_prop, not_exists, not_and]
            exact hex
          rw [Set.indicator_of_notMem hnotU]
          exact Finset.sum_eq_zero fun i hi ↦ by simp [Set.indicator_of_notMem (hex i hi)]
      have hsum_fn : MemLp (∑ i ∈ S, (G i).indicator a) ∞ μ :=
        Finset.sum_induction (fun i ↦ (G i).indicator a) (fun f ↦ MemLp f ∞ μ)
          (fun _ _ hf hg ↦ hf.add hg) MemLp.zero fun i hi ↦ h_ind_each i hi
      have heq_fn : (∑ i ∈ S, (G i).indicator a) = fun t ↦ ∑ i ∈ S, (G i).indicator a t := by
        ext t
        simp
      rw [heq_fn] at hsum_fn
      exact hsum_fn.ae_eq hae_U
    exact (memLp_indicator_iff_restrict hU_meas.nullMeasurableSet).mp hU_eq
  · exact memLp_top_piecewiseMulFun_of_restrict α hG

/-- Bounded linear operator `(A x)(t) = (∑ i, α i * a(t) * I_{G i}(t)) x(t)` on `Lp ℝ p μ`,
under the exact `L_∞` boundedness condition `MemLp (piecewiseMulFun α a G) ∞ μ`. -/
@[expose]
def piecewiseMulLpOp (p : ℝ≥0∞) [Fact (1 ≤ p)] {l : ℕ} (α : Fin l → ℝ)
    {a : Ω → ℝ} {G : Fin l → Set Ω}
    (ha : MemLp (piecewiseMulFun α a G) ∞ μ) : Lp ℝ p μ →L[ℝ] Lp ℝ p μ :=
  mulLpOp p ha

lemma piecewiseMulLpOp_def (p : ℝ≥0∞) [Fact (1 ≤ p)] {l : ℕ} (α : Fin l → ℝ)
    {a : Ω → ℝ} {G : Fin l → Set Ω}
    (ha : MemLp (piecewiseMulFun α a G) ∞ μ) :
    piecewiseMulLpOp p α ha = mulLpOp p ha :=
  rfl

lemma coeFn_piecewiseMulLpOp (p : ℝ≥0∞) [Fact (1 ≤ p)] {l : ℕ} (α : Fin l → ℝ)
    {a : Ω → ℝ} {G : Fin l → Set Ω}
    (ha : MemLp (piecewiseMulFun α a G) ∞ μ) (x : Lp ℝ p μ) :
    piecewiseMulLpOp p α ha x =ᵐ[μ]
      fun t ↦ (∑ i : Fin l, α i * a t * (G i).indicator 1 t) * x t :=
  coeFn_mulLpOp p ha x

lemma piecewiseMulFun_pow_ae {l : ℕ} (α : Fin l → ℝ) (a : Ω → ℝ) {G : Fin l → Set Ω}
    (hG_disj : Pairwise fun i j ↦ μ (G i ∩ G j) = 0) {r : ℕ} (hr : 1 ≤ r) :
    (fun t ↦ piecewiseMulFun α a G t ^ r) =ᵐ[μ]
      fun t ↦ ∑ i : Fin l, α i ^ r * a t ^ r * (G i).indicator 1 t := by
  have hr0 : r ≠ 0 := Nat.one_le_iff_ne_zero.mp hr
  filter_upwards [ae_not_mem_inter_of_pairwise_null hG_disj] with t huniq
  by_cases hex : ∃ i : Fin l, t ∈ G i
  · rcases hex with ⟨i₀, hti₀⟩
    rw [piecewiseMulFun_eq_at_of_unique α a G hti₀ huniq, mul_pow, Finset.sum_eq_single i₀]
    · simp [Set.indicator_of_mem hti₀]
    · intro i _ hi
      have hnot : t ∉ G i := fun hti ↦ huniq i i₀ hi ⟨hti, hti₀⟩
      simp [Set.indicator_of_notMem hnot]
    · simp
  · push Not at hex
    rw [piecewiseMulFun_eq_zero_of_forall_not_mem α a G hex, zero_pow hr0]
    symm
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp [Set.indicator_of_notMem (hex i)]

lemma coeFn_piecewiseMulLpOp_pow (p : ℝ≥0∞) [Fact (1 ≤ p)] {l : ℕ} (α : Fin l → ℝ)
    {G : Fin l → Set Ω} (hG_disj : Pairwise fun i j ↦ μ (G i ∩ G j) = 0) {a : Ω → ℝ}
    (ha : MemLp (piecewiseMulFun α a G) ∞ μ) {r : ℕ} (hr : 1 ≤ r) (x : Lp ℝ p μ) :
    (piecewiseMulLpOp p α ha ^ r) x =ᵐ[μ]
      fun t ↦ (∑ i : Fin l, α i ^ r * a t ^ r * (G i).indicator 1 t) * x t := by
  rw [piecewiseMulLpOp_def]
  filter_upwards [coeFn_mulLpOp_pow p ha r x,
    piecewiseMulFun_pow_ae α a hG_disj hr] with t hpow hsym
  rw [hpow, hsym]

lemma eval_piecewiseMulFun_ae {l : ℕ} (α : Fin l → ℝ) (a : Ω → ℝ) {G : Fin l → Set Ω}
    (hG_disj : Pairwise fun i j ↦ μ (G i ∩ G j) = 0) (δ₀ : ℝ) {F : Polynomial ℝ}
    (hF : F.eval 0 = 0) :
    (fun t ↦ (Polynomial.C δ₀ + F).eval (piecewiseMulFun α a G t)) =ᵐ[μ]
      fun t ↦ δ₀ + ∑ i : Fin l, (G i).indicator 1 t * F.eval (a t * α i) := by
  filter_upwards [ae_not_mem_inter_of_pairwise_null hG_disj] with t huniq
  simp only [Polynomial.eval_add, Polynomial.eval_C]
  congr 1
  by_cases hex : ∃ i : Fin l, t ∈ G i
  · rcases hex with ⟨i₀, hti₀⟩
    rw [piecewiseMulFun_eq_at_of_unique α a G hti₀ huniq, mul_comm (α i₀) (a t),
      Finset.sum_eq_single i₀]
    · simp [Set.indicator_of_mem hti₀]
    · intro i _ hi
      have hnot : t ∉ G i := fun hti ↦ huniq i i₀ hi ⟨hti, hti₀⟩
      simp [Set.indicator_of_notMem hnot]
    · simp
  · push Not at hex
    rw [piecewiseMulFun_eq_zero_of_forall_not_mem α a G hex, hF]
    symm
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp [Set.indicator_of_notMem (hex i)]

/-- General `σ`-finite characterization of `A * B = B * (δ₀ + F(A))` for piecewise indicator
multiplication operators `A` and `B` on `Lp ℝ p μ` when `F(0) = 0` and the sets `G i` have
pairwise `μ`-null intersections. -/
theorem piecewiseMulLpOp_comm_aeval_iff [SigmaFinite μ] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {l m : ℕ} (α : Fin l → ℝ) (β : Fin m → ℝ)
    {G : Fin l → Set Ω} (hG_disj : Pairwise fun i j ↦ μ (G i ∩ G j) = 0)
    (H : Fin m → Set Ω) {a b : Ω → ℝ}
    (ha : MemLp (piecewiseMulFun α a G) ∞ μ) (hb : MemLp (piecewiseMulFun β b H) ∞ μ)
    (δ₀ : ℝ) {F : Polynomial ℝ} (hF : F.eval 0 = 0) :
    piecewiseMulLpOp p α ha * piecewiseMulLpOp p β hb =
        piecewiseMulLpOp p β hb *
          Polynomial.aeval (piecewiseMulLpOp p α ha) (Polynomial.C δ₀ + F) ↔
      (fun t ↦ ∑ i : Fin l, ∑ j : Fin m, α i * β j * a t * b t * (G i ∩ H j).indicator 1 t) =ᵐ[μ]
        (fun t ↦ (∑ j : Fin m, δ₀ * β j * b t * (H j).indicator 1 t) +
          ∑ i : Fin l, ∑ j : Fin m, β j * b t * (G i ∩ H j).indicator 1 t *
            F.eval (a t * α i)) := by
  rw [piecewiseMulLpOp_def, piecewiseMulLpOp_def, mulLpOp_mul, aeval_mulLpOp_eq_mulLpOp,
    mulLpOp_mul, mulLpOp_eq_iff_ae_eq]
  have hrhs :
      (fun t ↦ piecewiseMulFun β b H t * (Polynomial.C δ₀ + F).eval (piecewiseMulFun α a G t))
        =ᵐ[μ]
      (fun t ↦ (∑ j : Fin m, δ₀ * β j * b t * (H j).indicator 1 t) +
        ∑ i : Fin l, ∑ j : Fin m, β j * b t * (G i ∩ H j).indicator 1 t *
          F.eval (a t * α i)) := by
    filter_upwards [eval_piecewiseMulFun_ae α a hG_disj δ₀ hF] with t ht
    rw [ht, mul_add, piecewiseMulFun_apply]
    congr 1
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    · rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hind := indicator_mul_indicator_one (G i) (H j) t
      calc
        β j * b t * (H j).indicator 1 t * ((G i).indicator 1 t * F.eval (a t * α i))
            = β j * b t * ((G i).indicator 1 t * (H j).indicator 1 t) * F.eval (a t * α i) := by
              ring
        _ = β j * b t * (G i ∩ H j).indicator 1 t * F.eval (a t * α i) := by rw [hind]
  have hlhs :
      (fun t ↦ piecewiseMulFun α a G t * piecewiseMulFun β b H t) =
        fun t ↦ ∑ i : Fin l, ∑ j : Fin m, α i * β j * a t * b t * (G i ∩ H j).indicator 1 t := by
    ext t
    exact piecewiseMulFun_mul_eq α β a b G H t
  change (fun t ↦ piecewiseMulFun α a G t * piecewiseMulFun β b H t) =ᵐ[μ]
    (fun t ↦ piecewiseMulFun β b H t * (Polynomial.C δ₀ + F).eval (piecewiseMulFun α a G t)) ↔ _
  rw [hlhs]
  exact ⟨fun h ↦ h.trans hrhs, fun h ↦ h.trans hrhs.symm⟩

/-- Characterization of `A * B = B * (δ₀ + F(A))` on `Lp ℝ p (volume : Measure ℝ)` (`1 ≤ p ≤ ∞`)
for piecewise indicator multiplication operators when `F(0) = 0`. -/
theorem piecewiseMulLpOp_comm_aeval_real_iff (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {l m : ℕ} (α : Fin l → ℝ) (β : Fin m → ℝ)
    {G : Fin l → Set ℝ} (hG_disj : Pairwise fun i j ↦ volume (G i ∩ G j) = 0)
    (H : Fin m → Set ℝ) {a b : ℝ → ℝ}
    (ha : MemLp (piecewiseMulFun α a G) ∞ (volume : Measure ℝ))
    (hb : MemLp (piecewiseMulFun β b H) ∞ (volume : Measure ℝ))
    (δ₀ : ℝ) {F : Polynomial ℝ} (hF : F.eval 0 = 0) :
    piecewiseMulLpOp p α ha * piecewiseMulLpOp p β hb =
        piecewiseMulLpOp p β hb *
          Polynomial.aeval (piecewiseMulLpOp p α ha) (Polynomial.C δ₀ + F) ↔
      (fun t ↦ ∑ i : Fin l, ∑ j : Fin m, α i * β j * a t * b t * (G i ∩ H j).indicator 1 t)
        =ᵐ[volume]
        (fun t ↦ (∑ j : Fin m, δ₀ * β j * b t * (H j).indicator 1 t) +
          ∑ i : Fin l, ∑ j : Fin m, β j * b t * (G i ∩ H j).indicator 1 t *
            F.eval (a t * α i)) :=
  piecewiseMulLpOp_comm_aeval_iff p α β hG_disj H ha hb δ₀ hF

end PiecewiseMulLpOp

/-! ### Explicit three-piece interval example on `L_p([1, 3])` -/

section Example32

/-- First partition `G_1 = [1, 3/2)`, `G_2 = [3/2, 2]`, `G_3 = (2, 3]` of `[1, 3]`. -/
def ex32SetG : Fin 3 → Set ℝ
  | 0 => Set.Ico 1 (3 / 2)
  | 1 => Set.Icc (3 / 2) 2
  | 2 => Set.Ioc 2 3

/-- Second partition `H_1 = [1, 2]`, `H_2 = (2, 5/2]`, `H_3 = (5/2, 3]` of `[1, 3]`. -/
def ex32SetH : Fin 3 → Set ℝ
  | 0 => Set.Icc 1 2
  | 1 => Set.Ioc 2 (5 / 2)
  | 2 => Set.Ioc (5 / 2) 3

lemma measurableSet_ex32SetG (i : Fin 3) : MeasurableSet (ex32SetG i) := by
  fin_cases i
  · exact measurableSet_Ico
  · exact measurableSet_Icc
  · exact measurableSet_Ioc

lemma measurableSet_ex32SetH (j : Fin 3) : MeasurableSet (ex32SetH j) := by
  fin_cases j
  · exact measurableSet_Icc
  · exact measurableSet_Ioc
  · exact measurableSet_Ioc

/-- Operator `(A x)(t) = ∑_{i=1}^3 α_i I_{G_i}(t) x(t)` on `Lp ℝ p (volume.restrict [1, 3])`. -/
def ex32OpA (p : ℝ≥0∞) [Fact (1 ≤ p)] (α : Fin 3 → ℝ) :
    Lp ℝ p (volume.restrict (Set.Icc (1 : ℝ) 3)) →L[ℝ]
      Lp ℝ p (volume.restrict (Set.Icc (1 : ℝ) 3)) :=
  piecewiseMulLpOp p α
    (memLp_top_piecewiseMulFun α measurableSet_ex32SetG
      (memLp_top_const (1 : ℝ) : MemLp (fun _ : ℝ ↦ (1 : ℝ)) ∞
        (volume.restrict (Set.Icc (1 : ℝ) 3))))

/-- Operator `(B x)(t) = ∑_{j=1}^3 β_j I_{H_j}(t) x(t)` on `Lp ℝ p (volume.restrict [1, 3])`. -/
def ex32OpB (p : ℝ≥0∞) [Fact (1 ≤ p)] (β : Fin 3 → ℝ) :
    Lp ℝ p (volume.restrict (Set.Icc (1 : ℝ) 3)) →L[ℝ]
      Lp ℝ p (volume.restrict (Set.Icc (1 : ℝ) 3)) :=
  piecewiseMulLpOp p β
    (memLp_top_piecewiseMulFun β measurableSet_ex32SetH
      (memLp_top_const (1 : ℝ) : MemLp (fun _ : ℝ ↦ (1 : ℝ)) ∞
        (volume.restrict (Set.Icc (1 : ℝ) 3))))

/-- Cubic polynomial `F(z) = δ₀ + δ₃ z^3`. -/
def ex32Poly (δ₀ δ₃ : ℝ) : Polynomial ℝ :=
  Polynomial.C δ₀ + Polynomial.C δ₃ * Polynomial.X ^ 3

@[simp, grind =]
lemma ex32Poly_eval (δ₀ δ₃ z : ℝ) :
    (ex32Poly δ₀ δ₃).eval z = δ₀ + δ₃ * z ^ 3 := by
  simp [ex32Poly]

private lemma piecewiseMulFun_fin3_eq {α : Fin 3 → ℝ} {S : Fin 3 → Set ℝ} {t : ℝ} {i : Fin 3}
    (hi : t ∈ S i) (hne : ∀ j : Fin 3, j ≠ i → t ∉ S j) :
    piecewiseMulFun α (fun _ ↦ 1) S t = α i := by
  rw [piecewiseMulFun_apply, Finset.sum_eq_single i]
  · simp [Set.indicator_of_mem hi]
  · intro j _ hj
    simp [Set.indicator_of_notMem (hne j hj)]
  · simp

private lemma ex32SetG_eq (α : Fin 3 → ℝ) {t : ℝ} :
    (t ∈ Set.Ico (1 : ℝ) (3 / 2) → piecewiseMulFun α (fun _ ↦ 1) ex32SetG t = α 0) ∧
      (t ∈ Set.Icc (3 / 2 : ℝ) 2 → piecewiseMulFun α (fun _ ↦ 1) ex32SetG t = α 1) ∧
      (t ∈ Set.Ioc (2 : ℝ) 3 → piecewiseMulFun α (fun _ ↦ 1) ex32SetG t = α 2) := by
  refine ⟨fun ht ↦ piecewiseMulFun_fin3_eq (i := 0) ht fun j hj ↦ ?_,
    fun ht ↦ piecewiseMulFun_fin3_eq (i := 1) ht fun j hj ↦ ?_,
    fun ht ↦ piecewiseMulFun_fin3_eq (i := 2) ht fun j hj ↦ ?_⟩
  · fin_cases j <;> simp only [ex32SetG, Set.mem_Icc, Set.mem_Ioc]
    · exact False.elim (hj rfl)
    · intro h; linarith [ht.2, h.1]
    · intro h; linarith [ht.2, h.1]
  · fin_cases j <;> simp only [ex32SetG, Set.mem_Ico, Set.mem_Ioc]
    · intro h; linarith [ht.1, h.2]
    · exact False.elim (hj rfl)
    · intro h; linarith [ht.2, h.1]
  · fin_cases j <;> simp only [ex32SetG, Set.mem_Ico, Set.mem_Icc]
    · intro h; linarith [ht.1, h.2]
    · intro h; linarith [ht.1, h.2]
    · exact False.elim (hj rfl)

private lemma ex32SetH_eq (β : Fin 3 → ℝ) {t : ℝ} :
    (t ∈ Set.Icc (1 : ℝ) 2 → piecewiseMulFun β (fun _ ↦ 1) ex32SetH t = β 0) ∧
      (t ∈ Set.Ioc (2 : ℝ) (5 / 2) → piecewiseMulFun β (fun _ ↦ 1) ex32SetH t = β 1) ∧
      (t ∈ Set.Ioc (5 / 2 : ℝ) 3 → piecewiseMulFun β (fun _ ↦ 1) ex32SetH t = β 2) := by
  refine ⟨fun ht ↦ piecewiseMulFun_fin3_eq (i := 0) ht fun j hj ↦ ?_,
    fun ht ↦ piecewiseMulFun_fin3_eq (i := 1) ht fun j hj ↦ ?_,
    fun ht ↦ piecewiseMulFun_fin3_eq (i := 2) ht fun j hj ↦ ?_⟩
  · fin_cases j <;> simp only [ex32SetH, Set.mem_Ioc]
    · exact False.elim (hj rfl)
    · intro h; linarith [ht.2, h.1]
    · intro h; linarith [ht.2, h.1]
  · fin_cases j <;> simp only [ex32SetH, Set.mem_Icc, Set.mem_Ioc]
    · intro h; linarith [ht.1, h.2]
    · exact False.elim (hj rfl)
    · intro h; linarith [ht.2, h.1]
  · fin_cases j <;> simp only [ex32SetH, Set.mem_Icc, Set.mem_Ioc]
    · intro h; linarith [ht.1, h.2]
    · intro h; linarith [ht.1, h.2]
    · exact False.elim (hj rfl)

private lemma ex32_eq_on_subinterval (E : Set ℝ) (hEs : E ⊆ Set.Icc (1 : ℝ) 3)
    (hvol : volume E ≠ 0) {α β : Fin 3 → ℝ} {δ₀ δ₃ : ℝ} {i j : Fin 3}
    (hfg : (fun t ↦ piecewiseMulFun α (fun _ ↦ 1) ex32SetG t *
        piecewiseMulFun β (fun _ ↦ 1) ex32SetH t) =ᵐ[volume.restrict (Set.Icc (1 : ℝ) 3)]
      fun t ↦ piecewiseMulFun β (fun _ ↦ 1) ex32SetH t *
        (ex32Poly δ₀ δ₃).eval (piecewiseMulFun α (fun _ ↦ 1) ex32SetG t))
    (hG : ∀ t ∈ E, piecewiseMulFun α (fun _ ↦ 1) ex32SetG t = α i)
    (hH : ∀ t ∈ E, piecewiseMulFun β (fun _ ↦ 1) ex32SetH t = β j) :
    (ex32Poly δ₀ δ₃).eval (α i) * β j = α i * β j := by
  by_contra hne
  have hnull : volume.restrict (Set.Icc (1 : ℝ) 3)
      {t | piecewiseMulFun α (fun _ ↦ 1) ex32SetG t *
          piecewiseMulFun β (fun _ ↦ 1) ex32SetH t ≠
        piecewiseMulFun β (fun _ ↦ 1) ex32SetH t *
          (ex32Poly δ₀ δ₃).eval (piecewiseMulFun α (fun _ ↦ 1) ex32SetG t)} = 0 :=
    ae_iff.mp hfg
  have hsub : E ⊆ {t | piecewiseMulFun α (fun _ ↦ 1) ex32SetG t *
      piecewiseMulFun β (fun _ ↦ 1) ex32SetH t ≠
    piecewiseMulFun β (fun _ ↦ 1) ex32SetH t *
      (ex32Poly δ₀ δ₃).eval (piecewiseMulFun α (fun _ ↦ 1) ex32SetG t)} := by
    intro t ht
    simp only [Set.mem_ofPred_eq, hG t ht, hH t ht]
    intro heq
    exact hne (by linarith)
  have hE0 : volume.restrict (Set.Icc (1 : ℝ) 3) E = 0 := measure_mono_null hsub hnull
  rw [Measure.restrict_apply' measurableSet_Icc, Set.inter_eq_self_of_subset_left hEs] at hE0
  exact hvol hE0

/-- Equivalence of `A * B = B * F(A)` on `Lp ℝ p (volume.restrict [1, 3])` with the four scalar
fixed-point equations on `(α, β)`. -/
theorem ex32_comm_iff_eqns (p : ℝ≥0∞) [Fact (1 ≤ p)] (α β : Fin 3 → ℝ) (δ₀ δ₃ : ℝ) :
    ex32OpA p α * ex32OpB p β = ex32OpB p β * Polynomial.aeval (ex32OpA p α) (ex32Poly δ₀ δ₃) ↔
      (ex32Poly δ₀ δ₃).eval (α 0) * β 0 = α 0 * β 0 ∧
        (ex32Poly δ₀ δ₃).eval (α 1) * β 0 = α 1 * β 0 ∧
        (ex32Poly δ₀ δ₃).eval (α 2) * β 1 = α 2 * β 1 ∧
        (ex32Poly δ₀ δ₃).eval (α 2) * β 2 = α 2 * β 2 := by
  rw [ex32OpA, ex32OpB, piecewiseMulLpOp_def, piecewiseMulLpOp_def, mulLpOp_mul,
    aeval_mulLpOp_eq_mulLpOp, mulLpOp_mul, mulLpOp_eq_iff_ae_eq]
  constructor
  · intro hfg
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact ex32_eq_on_subinterval (Set.Ico 1 (3 / 2)) (fun t ht ↦ ⟨ht.1, by linarith [ht.2]⟩)
        (by rw [Real.volume_Ico]; norm_num) hfg
        (fun t ht ↦ (ex32SetG_eq α).1 ht)
        (fun t ht ↦ (ex32SetH_eq β).1 ⟨ht.1, by linarith [ht.2]⟩)
    · exact ex32_eq_on_subinterval (Set.Icc (3 / 2) 2)
        (fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        (by rw [Real.volume_Icc]; norm_num) hfg
        (fun t ht ↦ (ex32SetG_eq α).2.1 ht)
        (fun t ht ↦ (ex32SetH_eq β).1 ⟨by linarith [ht.1], ht.2⟩)
    · exact ex32_eq_on_subinterval (Set.Ioc 2 (5 / 2))
        (fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        (by rw [Real.volume_Ioc]; norm_num) hfg
        (fun t ht ↦ (ex32SetG_eq α).2.2 ⟨ht.1, by linarith [ht.2]⟩)
        (fun t ht ↦ (ex32SetH_eq β).2.1 ht)
    · exact ex32_eq_on_subinterval (Set.Ioc (5 / 2) 3)
        (fun t ht ↦ ⟨by linarith [ht.1], ht.2⟩)
        (by rw [Real.volume_Ioc]; norm_num) hfg
        (fun t ht ↦ (ex32SetG_eq α).2.2 ⟨by linarith [ht.1], ht.2⟩)
        (fun t ht ↦ (ex32SetH_eq β).2.2 ht)
  · rintro ⟨h00, h10, h21, h22⟩
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc]
    refine Filter.Eventually.of_forall fun t ht ↦ ?_
    simp only [Pi.mul_apply]
    by_cases ht1 : t < 3 / 2
    · rw [(ex32SetG_eq α).1 ⟨ht.1, ht1⟩, (ex32SetH_eq β).1 ⟨ht.1, by linarith⟩]
      linarith
    · by_cases ht2 : t ≤ 2
      · rw [(ex32SetG_eq α).2.1 ⟨by linarith, ht2⟩, (ex32SetH_eq β).1 ⟨ht.1, ht2⟩]
        linarith
      · by_cases ht3 : t ≤ 5 / 2
        · rw [(ex32SetG_eq α).2.2 ⟨by linarith, ht.2⟩, (ex32SetH_eq β).2.1 ⟨by linarith, ht3⟩]
          linarith
        · rw [(ex32SetG_eq α).2.2 ⟨by linarith, ht.2⟩, (ex32SetH_eq β).2.2 ⟨by linarith, ht.2⟩]
          linarith

/-- Complete four-case parameter classification for `A * B = B * F(A)` on `L_p([1, 3])` in terms of
the fixed-point locus `{z : ℝ | (ex32Poly δ₀ δ₃).eval z = z}`. -/
theorem ex32_comm_iff_cases (p : ℝ≥0∞) [Fact (1 ≤ p)] (α β : Fin 3 → ℝ) (δ₀ δ₃ : ℝ) :
    ex32OpA p α * ex32OpB p β = ex32OpB p β * Polynomial.aeval (ex32OpA p α) (ex32Poly δ₀ δ₃) ↔
      let fixF := {z : ℝ | (ex32Poly δ₀ δ₃).eval z = z}
      (β 0 = 0 ∧ (β 1 ≠ 0 ∨ β 2 ≠ 0) ∧ α 2 ∈ fixF) ∨
        (β 0 ≠ 0 ∧ (β 1 ≠ 0 ∨ β 2 ≠ 0) ∧ α 0 ∈ fixF ∧ α 1 ∈ fixF ∧ α 2 ∈ fixF) ∨
        (β 0 ≠ 0 ∧ β 1 = 0 ∧ β 2 = 0 ∧ α 0 ∈ fixF ∧ α 1 ∈ fixF) ∨
        (β 0 = 0 ∧ β 1 = 0 ∧ β 2 = 0) := by
  rw [ex32_comm_iff_eqns]
  dsimp only [Set.mem_ofPred_eq]
  have hmul_eq : ∀ u v w : ℝ, u * w = v * w ↔ w = 0 ∨ u = v := fun u v w ↦ by
    rw [← sub_eq_zero, ← sub_mul, mul_eq_zero, sub_eq_zero, or_comm]
  rw [hmul_eq, hmul_eq, hmul_eq, hmul_eq]
  by_cases hb0 : β 0 = 0 <;> by_cases hb1 : β 1 = 0 <;> by_cases hb2 : β 2 = 0 <;>
    simp [hb0, hb1, hb2]

private lemma cubic_bound_of_pos {c : ℝ} (hc : 0 < c) (δ₀ : ℝ) :
    ∃ M : ℝ, -M ≤ M ∧ M + |δ₀| ≤ c * M ^ 3 := by
  let M : ℝ := max 1 ((1 + |δ₀|) / c)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM0 : 0 ≤ M := by linarith
  refine ⟨M, by linarith, ?_⟩
  have h1 : 1 + |δ₀| ≤ M * c := (div_le_iff₀ hc).mp (le_max_right _ _)
  have h2 : (1 + |δ₀|) * M ≤ M * c * M := mul_le_mul_of_nonneg_right h1 hM0
  have h3 : M * c * M ≤ M * c * M * M :=
    le_mul_of_one_le_right (mul_nonneg (mul_nonneg hM0 hc.le) hM0) hM1
  have h4 : |δ₀| ≤ |δ₀| * M := le_mul_of_one_le_right (abs_nonneg δ₀) hM1
  nlinarith

/-- The real fixed-point set `{z : ℝ | δ₀ + δ₃ * z ^ 3 = z}` is nonempty for every `δ₀, δ₃ ∈ ℝ`. -/
theorem ex32_fix_nonempty (δ₀ δ₃ : ℝ) :
    {z : ℝ | (ex32Poly δ₀ δ₃).eval z = z}.Nonempty := by
  rcases lt_trichotomy δ₃ 0 with hneg | rfl | hpos
  · obtain ⟨M, hMM, hbound⟩ := cubic_bound_of_pos (neg_pos.mpr hneg) δ₀
    let g : ℝ → ℝ := fun z ↦ δ₀ + δ₃ * z ^ 3 - z
    have hcont : ContinuousOn g (Set.Icc (-M) M) := by fun_prop
    have hg_pos : g M ≤ 0 := by dsimp [g]; linarith [le_abs_self δ₀]
    have hg_neg : 0 ≤ g (-M) := by dsimp [g]; nlinarith [neg_abs_le δ₀]
    obtain ⟨z, _, hz⟩ := intermediate_value_Icc' hMM hcont ⟨hg_pos, hg_neg⟩
    exact ⟨z, by simp only [Set.mem_ofPred_eq, ex32Poly_eval]; linarith⟩
  · exact ⟨δ₀, by simp [ex32Poly_eval]⟩
  · obtain ⟨M, hMM, hbound⟩ := cubic_bound_of_pos hpos δ₀
    let g : ℝ → ℝ := fun z ↦ δ₀ + δ₃ * z ^ 3 - z
    have hcont : ContinuousOn g (Set.Icc (-M) M) := by fun_prop
    have hg_neg : g (-M) ≤ 0 := by dsimp [g]; nlinarith [le_abs_self δ₀]
    have hg_pos : 0 ≤ g M := by dsimp [g]; linarith [neg_abs_le δ₀]
    obtain ⟨z, _, hz⟩ := intermediate_value_Icc hMM hcont ⟨hg_neg, hg_pos⟩
    exact ⟨z, by simp only [Set.mem_ofPred_eq, ex32Poly_eval]; linarith⟩

end Example32

/-! ### Same-partition corollary, constant-polynomial analysis, and single-piece corollary -/

private lemma sum_indicator_eq_at_of_unique {Ω : Type*} {m : ℕ} (c : Fin m → ℝ)
    (H : Fin m → Set Ω) {t : Ω} {j₀ : Fin m} (htj₀ : t ∈ H j₀)
    (huniqH : ∀ i j : Fin m, i ≠ j → ¬ (t ∈ H i ∧ t ∈ H j)) :
    (∑ j : Fin m, c j * (H j).indicator 1 t) = c j₀ := by
  rw [Finset.sum_eq_single j₀]
  · simp [Set.indicator_of_mem htj₀]
  · intro j _ hj
    have hnot : t ∉ H j := fun h ↦ huniqH j j₀ hj ⟨h, htj₀⟩
    simp [Set.indicator_of_notMem hnot]
  · simp

private lemma double_sum_indicator_eq_at_of_unique {Ω : Type*} {l m : ℕ} (α : Fin l → ℝ)
    (β : Fin m → ℝ) (a b : Ω → ℝ) (G : Fin l → Set Ω) (H : Fin m → Set Ω) {t : Ω}
    {i₀ : Fin l} {j₀ : Fin m} (hti₀ : t ∈ G i₀) (htj₀ : t ∈ H j₀)
    (huniqG : ∀ i j : Fin l, i ≠ j → ¬ (t ∈ G i ∧ t ∈ G j))
    (huniqH : ∀ i j : Fin m, i ≠ j → ¬ (t ∈ H i ∧ t ∈ H j)) :
    (∑ i : Fin l, ∑ j : Fin m, α i * β j * a t * b t * (G i ∩ H j).indicator 1 t) =
      α i₀ * β j₀ * a t * b t := by
  have htGH : t ∈ G i₀ ∩ H j₀ := ⟨hti₀, htj₀⟩
  rw [Finset.sum_eq_single i₀]
  · rw [Finset.sum_eq_single j₀]
    · simp [Set.indicator_of_mem htGH]
    · intro j _ hj
      have hnot : t ∉ G i₀ ∩ H j := fun h ↦ huniqH j j₀ hj ⟨h.2, htj₀⟩
      simp [Set.indicator_of_notMem hnot]
    · simp
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hnot : t ∉ G i ∩ H j := fun h ↦ huniqG i i₀ hi ⟨h.1, hti₀⟩
    simp [Set.indicator_of_notMem hnot]
  · simp

section Corollaries

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- When `A` and `B` act on the same pairwise `μ`-null-overlapping family `G`, the polynomial
covariance relation `A * B = B * F₁(A)` reduces to a single-sum almost-everywhere identity. -/
theorem piecewiseMulLpOp_comm_same_partition_iff [SigmaFinite μ] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {l : ℕ} (α β : Fin l → ℝ)
    {G : Fin l → Set Ω} (hG_disj : Pairwise fun i j ↦ μ (G i ∩ G j) = 0)
    {a b : Ω → ℝ} (ha : MemLp (piecewiseMulFun α a G) ∞ μ)
    (hb : MemLp (piecewiseMulFun β b G) ∞ μ) (F₁ : Polynomial ℝ) :
    piecewiseMulLpOp p α ha * piecewiseMulLpOp p β hb =
        piecewiseMulLpOp p β hb * Polynomial.aeval (piecewiseMulLpOp p α ha) F₁ ↔
      (fun t ↦ ∑ i : Fin l, α i * β i * a t * b t * (G i).indicator 1 t) =ᵐ[μ]
        (fun t ↦ ∑ i : Fin l, b t * F₁.eval (a t * α i) * β i * (G i).indicator 1 t) := by
  let δ₀ : ℝ := F₁.eval 0
  let F : Polynomial ℝ := F₁ - Polynomial.C δ₀
  have hF0 : F.eval 0 = 0 := by simp [F, δ₀]
  have hF₁_eq : F₁ = Polynomial.C δ₀ + F := by simp [F]
  rw [hF₁_eq, piecewiseMulLpOp_comm_aeval_iff p α β hG_disj G ha hb δ₀ hF0]
  have hlhs :
      (fun t ↦ ∑ i : Fin l, ∑ j : Fin l, α i * β j * a t * b t * (G i ∩ G j).indicator 1 t) =ᵐ[μ]
        fun t ↦ ∑ i : Fin l, α i * β i * a t * b t * (G i).indicator 1 t := by
    filter_upwards [ae_not_mem_inter_of_pairwise_null hG_disj] with t huniq
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have hnot : t ∉ G i ∩ G j := fun ht ↦ huniq i j (Ne.symm hji) ht
      simp [Set.indicator_of_notMem hnot]
    · simp
  have hrhs :
      (fun t ↦ (∑ j : Fin l, δ₀ * β j * b t * (G j).indicator 1 t) +
          ∑ i : Fin l, ∑ j : Fin l, β j * b t * (G i ∩ G j).indicator 1 t *
            F.eval (a t * α i)) =ᵐ[μ]
        fun t ↦ ∑ i : Fin l, b t * (Polynomial.C δ₀ + F).eval (a t * α i) * β i *
          (G i).indicator 1 t := by
    filter_upwards [ae_not_mem_inter_of_pairwise_null hG_disj] with t huniq
    have h_collapse :
        (∑ i : Fin l, ∑ j : Fin l, β j * b t * (G i ∩ G j).indicator 1 t * F.eval (a t * α i)) =
          ∑ i : Fin l, β i * b t * (G i).indicator 1 t * F.eval (a t * α i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        have hnot : t ∉ G i ∩ G j := fun ht ↦ huniq i j (Ne.symm hji) ht
        simp [Set.indicator_of_notMem hnot]
      · simp
    rw [h_collapse, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Polynomial.eval_add, Polynomial.eval_C]
    ring
  constructor
  · intro h
    have h' := hlhs.symm.trans (h.trans hrhs)
    simpa [← hF₁_eq] using h'
  · intro h
    have h' :
        (fun t ↦ ∑ i : Fin l, α i * β i * a t * b t * (G i).indicator 1 t) =ᵐ[μ]
          (fun t ↦ ∑ i : Fin l, b t * (Polynomial.C δ₀ + F).eval (a t * α i) * β i *
            (G i).indicator 1 t) := by
      simpa [← hF₁_eq] using h
    exact hlhs.trans (h'.trans hrhs.symm)

/-- Specialization of `piecewiseMulLpOp_comm_same_partition_iff` to `volume : Measure ℝ`. -/
theorem piecewiseMulLpOp_comm_same_partition_real_iff (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {l : ℕ} (α β : Fin l → ℝ)
    {G : Fin l → Set ℝ} (hG_disj : Pairwise fun i j ↦ volume (G i ∩ G j) = 0)
    {a b : ℝ → ℝ} (ha : MemLp (piecewiseMulFun α a G) ∞ (volume : Measure ℝ))
    (hb : MemLp (piecewiseMulFun β b G) ∞ (volume : Measure ℝ)) (F₁ : Polynomial ℝ) :
    piecewiseMulLpOp p α ha * piecewiseMulLpOp p β hb =
        piecewiseMulLpOp p β hb * Polynomial.aeval (piecewiseMulLpOp p α ha) F₁ ↔
      (fun t ↦ ∑ i : Fin l, α i * β i * a t * b t * (G i).indicator 1 t) =ᵐ[volume]
        (fun t ↦ ∑ i : Fin l, b t * F₁.eval (a t * α i) * β i * (G i).indicator 1 t) :=
  piecewiseMulLpOp_comm_same_partition_iff p α β hG_disj ha hb F₁

/-- Sharp unconditional characterization of `A * B = B * F₁(A)` for a constant polynomial
`F₁ = Polynomial.C δ₀` when `β j ≠ 0` for all `j`. -/
theorem piecewiseMulLpOp_comm_const_iff [SigmaFinite μ] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {l m : ℕ} (α : Fin l → ℝ) {β : Fin m → ℝ} (hβ : ∀ j, β j ≠ 0)
    {G : Fin l → Set Ω} (hG_disj : Pairwise fun i j ↦ μ (G i ∩ G j) = 0)
    {H : Fin m → Set Ω} (hH_disj : Pairwise fun i j ↦ μ (H i ∩ H j) = 0)
    {a b : Ω → ℝ} (ha : MemLp (piecewiseMulFun α a G) ∞ μ)
    (hb : MemLp (piecewiseMulFun β b H) ∞ μ) (δ₀ : ℝ) :
    piecewiseMulLpOp p α ha * piecewiseMulLpOp p β hb =
        piecewiseMulLpOp p β hb *
          Polynomial.aeval (piecewiseMulLpOp p α ha) (Polynomial.C δ₀) ↔
      (∀ i j,
          μ (Function.support (fun t ↦ α i * a t - δ₀) ∩ Function.support b ∩ (G i ∩ H j)) = 0) ∧
        (δ₀ = 0 ∨ ∀ j, μ (Function.support b ∩ (H j \ ⋃ i, G i)) = 0) := by
  have hC : (Polynomial.C δ₀ : Polynomial ℝ) = Polynomial.C δ₀ + 0 := by simp
  rw [hC, piecewiseMulLpOp_comm_aeval_iff p α β hG_disj H ha hb δ₀ Polynomial.eval_zero]
  constructor
  · intro hae
    have hnull := ae_iff.mp (hae.and ((ae_not_mem_inter_of_pairwise_null hG_disj).and
      (ae_not_mem_inter_of_pairwise_null hH_disj)))
    refine ⟨fun i₀ j₀ ↦ measure_mono_null (fun t ht ↦ ?_) hnull, ?_⟩
    · rcases ht with ⟨⟨hα_ne, hb_ne⟩, hti₀, htj₀⟩
      intro ⟨heq, huniqG, huniqH⟩
      dsimp only at heq
      simp only [Polynomial.eval_zero, mul_zero, Finset.sum_const_zero, add_zero] at heq
      rw [double_sum_indicator_eq_at_of_unique α β a b G H hti₀ htj₀ huniqG huniqH,
        sum_indicator_eq_at_of_unique (fun j ↦ δ₀ * β j * b t) H htj₀ huniqH] at heq
      apply hα_ne
      simp only [Function.mem_support, ne_eq] at *
      have hmul : (α i₀ * a t - δ₀) * (β j₀ * b t) = 0 := by linear_combination heq
      exact (mul_eq_zero.mp hmul).resolve_right (mul_ne_zero (hβ j₀) hb_ne)
    · by_cases hδ₀ : δ₀ = 0
      · exact Or.inl hδ₀
      · refine Or.inr fun j₀ ↦ measure_mono_null (fun t ht ↦ ?_) hnull
        rcases ht with ⟨hb_ne, htj₀, ht_notG⟩
        intro ⟨heq, _, huniqH⟩
        dsimp only at heq
        simp only [Polynomial.eval_zero, mul_zero, Finset.sum_const_zero, add_zero] at heq
        have hlhs :
            (∑ i : Fin l, ∑ j : Fin m, α i * β j * a t * b t * (G i ∩ H j).indicator 1 t) = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
          have hnot : t ∉ G i ∩ H j := fun h ↦ ht_notG (Set.mem_iUnion.mpr ⟨i, h.1⟩)
          simp [Set.indicator_of_notMem hnot]
        rw [hlhs, sum_indicator_eq_at_of_unique (fun j ↦ δ₀ * β j * b t) H htj₀ huniqH] at heq
        exact mul_ne_zero (mul_ne_zero hδ₀ (hβ j₀)) hb_ne heq.symm
  · rintro ⟨hinter, hrem⟩
    have hae_inter : ∀ᵐ t ∂μ, ∀ i j,
        t ∉ Function.support (fun t ↦ α i * a t - δ₀) ∩ Function.support b ∩ (G i ∩ H j) := by
      have hU := measure_iUnion_null fun i ↦ measure_iUnion_null fun j ↦ hinter i j
      rw [ae_iff]
      refine measure_mono_null (fun t ht ↦ ?_) hU
      push Not at ht
      rcases ht with ⟨i, j, hij⟩
      exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, hij⟩⟩
    have hae_rem : ∀ᵐ t ∂μ, δ₀ = 0 ∨ ∀ j, t ∉ Function.support b ∩ (H j \ ⋃ i, G i) := by
      rcases hrem with rfl | hrem'
      · exact Filter.Eventually.of_forall fun _ ↦ Or.inl rfl
      · rw [ae_iff]
        refine measure_mono_null (fun t ht ↦ ?_) (measure_iUnion_null hrem')
        push Not at ht
        rcases ht with ⟨_, j, hj⟩
        exact Set.mem_iUnion.mpr ⟨j, hj⟩
    filter_upwards [ae_not_mem_inter_of_pairwise_null hG_disj,
      ae_not_mem_inter_of_pairwise_null hH_disj, hae_inter, hae_rem] with t huniqG huniqH hinter_t
      hrem_t
    simp only [Polynomial.eval_zero, mul_zero, Finset.sum_const_zero, add_zero]
    by_cases hexH : ∃ j : Fin m, t ∈ H j
    · rcases hexH with ⟨j₀, htj₀⟩
      rw [sum_indicator_eq_at_of_unique (fun j ↦ δ₀ * β j * b t) H htj₀ huniqH]
      by_cases hexG : ∃ i : Fin l, t ∈ G i
      · rcases hexG with ⟨i₀, hti₀⟩
        rw [double_sum_indicator_eq_at_of_unique α β a b G H hti₀ htj₀ huniqG huniqH]
        by_cases hb0 : b t = 0
        · simp [hb0]
        · have hα : α i₀ * a t - δ₀ = 0 := by
            by_contra hα_ne
            exact hinter_t i₀ j₀ ⟨⟨hα_ne, hb0⟩, hti₀, htj₀⟩
          linear_combination β j₀ * b t * hα
      · have ht_notUG : t ∉ ⋃ i : Fin l, G i := by rw [Set.mem_iUnion]; exact hexG
        push Not at hexG
        have hlhs :
            (∑ i : Fin l, ∑ j : Fin m, α i * β j * a t * b t * (G i ∩ H j).indicator 1 t) = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
          simp [Set.indicator_of_notMem (fun h : t ∈ G i ∩ H j ↦ hexG i h.1)]
        rw [hlhs]
        rcases hrem_t with rfl | hrem_j
        · simp
        · by_cases hb0 : b t = 0
          · simp [hb0]
          · exact False.elim (hrem_j j₀ ⟨hb0, htj₀, ht_notUG⟩)
    · push Not at hexH
      have hlhs :
          (∑ i : Fin l, ∑ j : Fin m, α i * β j * a t * b t * (G i ∩ H j).indicator 1 t) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        simp [Set.indicator_of_notMem (fun h : t ∈ G i ∩ H j ↦ hexH j h.2)]
      have hrhs : (∑ j : Fin m, δ₀ * β j * b t * (H j).indicator 1 t) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by simp [Set.indicator_of_notMem (hexH j)]
      rw [hlhs, hrhs]

/-- Under the almost-everywhere covering condition `∀ j, μ (H j \ ⋃ i, G i) = 0`, the constant
polynomial relation `A * B = B * F₁(A)` (`F₁ = Polynomial.C δ₀`) is equivalent to the pairwise
intersection support condition. -/
theorem piecewiseMulLpOp_comm_const_iff_of_ae_cover [SigmaFinite μ] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {l m : ℕ} (α : Fin l → ℝ) {β : Fin m → ℝ} (hβ : ∀ j, β j ≠ 0)
    {G : Fin l → Set Ω} (hG_disj : Pairwise fun i j ↦ μ (G i ∩ G j) = 0)
    {H : Fin m → Set Ω} (hH_disj : Pairwise fun i j ↦ μ (H i ∩ H j) = 0)
    (hcover : ∀ j, μ (H j \ ⋃ i, G i) = 0)
    {a b : Ω → ℝ} (ha : MemLp (piecewiseMulFun α a G) ∞ μ)
    (hb : MemLp (piecewiseMulFun β b H) ∞ μ) (δ₀ : ℝ) :
    piecewiseMulLpOp p α ha * piecewiseMulLpOp p β hb =
        piecewiseMulLpOp p β hb *
          Polynomial.aeval (piecewiseMulLpOp p α ha) (Polynomial.C δ₀) ↔
      ∀ i j,
        μ (Function.support (fun t ↦ α i * a t - δ₀) ∩ Function.support b ∩ (G i ∩ H j)) = 0 := by
  rw [piecewiseMulLpOp_comm_const_iff p α hβ hG_disj hH_disj ha hb δ₀]
  exact ⟨fun h ↦ h.1, fun h ↦
    ⟨h, Or.inr fun j ↦ measure_mono_null Set.inter_subset_right (hcover j)⟩⟩

/-- Disjoint two-interval family `G_1 = [0, 1]`, `G_2 = [3, 4]` for the constant-polynomial
counterexample on `L_2(ℝ)`. -/
def cor34CounterSetG : Fin 2 → Set ℝ
  | 0 => Set.Icc 0 1
  | 1 => Set.Icc 3 4

/-- Disjoint two-interval family `H_1 = [0, 2]`, `H_2 = [3, 4]` for the constant-polynomial
counterexample on `L_2(ℝ)`. -/
def cor34CounterSetH : Fin 2 → Set ℝ
  | 0 => Set.Icc 0 2
  | 1 => Set.Icc 3 4

lemma measurableSet_cor34CounterSetG (i : Fin 2) : MeasurableSet (cor34CounterSetG i) := by
  fin_cases i <;> exact measurableSet_Icc

lemma measurableSet_cor34CounterSetH (j : Fin 2) : MeasurableSet (cor34CounterSetH j) := by
  fin_cases j <;> exact measurableSet_Icc

private lemma pairwise_null_two_Icc {S : Fin 2 → Set ℝ} {b₀ a₁ : ℝ} (hba : b₀ < a₁)
    (h0 : S 0 = Set.Icc 0 b₀) (h1 : S 1 = Set.Icc a₁ 4) :
    Pairwise fun i j ↦ volume (S i ∩ S j) = 0 := by
  intro i j hij
  have hempty : S i ∩ S j = ∅ := by
    ext t
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · change t ∈ S 0 ∩ S 1 ↔ t ∈ ∅
      rw [h0, h1]
      simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨_, ht0⟩, ⟨ht1, _⟩⟩
      linarith
    · change t ∈ S 1 ∩ S 0 ↔ t ∈ ∅
      rw [h0, h1]
      simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨ht1, _⟩, ⟨_, ht0⟩⟩
      linarith
    · exact False.elim (hij rfl)
  simp [hempty]

lemma pairwise_null_cor34CounterSetG :
    Pairwise fun i j ↦ volume (cor34CounterSetG i ∩ cor34CounterSetG j) = 0 :=
  pairwise_null_two_Icc (by norm_num) rfl rfl

lemma pairwise_null_cor34CounterSetH :
    Pairwise fun i j ↦ volume (cor34CounterSetH i ∩ cor34CounterSetH j) = 0 :=
  pairwise_null_two_Icc (by norm_num) rfl rfl

/-- Concrete `L_2(ℝ)` counterexample showing that when `δ₀ = 1` and `H_1 \ (G_1 ∪ G_2) = (1, 2]`
has positive Lebesgue measure, all pairwise intersection support sets
`support (α_i a - δ₀) ∩ support b ∩ (G_i ∩ H_j)` have measure zero while
`A * B ≠ B * F₁(A)`. -/
theorem cor_const_monomial_counterexample :
    let α : Fin 2 → ℝ := fun _ ↦ 1
    let β : Fin 2 → ℝ := fun _ ↦ 1
    let ha : MemLp (piecewiseMulFun α (fun _ : ℝ ↦ (1 : ℝ)) cor34CounterSetG) ∞
        (volume : Measure ℝ) :=
      memLp_top_piecewiseMulFun α measurableSet_cor34CounterSetG (memLp_top_const 1)
    let hb : MemLp (piecewiseMulFun β (fun _ : ℝ ↦ (1 : ℝ)) cor34CounterSetH) ∞
        (volume : Measure ℝ) :=
      memLp_top_piecewiseMulFun β measurableSet_cor34CounterSetH (memLp_top_const 1)
    let A := piecewiseMulLpOp 2 α ha
    let B := piecewiseMulLpOp 2 β hb
    (∀ j, β j ≠ 0) ∧
      (∀ i j,
        volume (Function.support (fun _ : ℝ ↦ α i * 1 - (1 : ℝ)) ∩
          Function.support (fun _ : ℝ ↦ (1 : ℝ)) ∩
          (cor34CounterSetG i ∩ cor34CounterSetH j)) = 0) ∧
      A * B ≠ B * Polynomial.aeval A (Polynomial.C (1 : ℝ)) := by
  dsimp only
  let ha : MemLp (piecewiseMulFun (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ : ℝ ↦ (1 : ℝ))
      cor34CounterSetG) ∞ (volume : Measure ℝ) :=
    memLp_top_piecewiseMulFun _ measurableSet_cor34CounterSetG (memLp_top_const 1)
  let hb : MemLp (piecewiseMulFun (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ : ℝ ↦ (1 : ℝ))
      cor34CounterSetH) ∞ (volume : Measure ℝ) :=
    memLp_top_piecewiseMulFun _ measurableSet_cor34CounterSetH (memLp_top_const 1)
  refine ⟨fun _ ↦ one_ne_zero, fun i j ↦ by simp, ?_⟩
  rw [ne_eq, piecewiseMulLpOp_comm_const_iff 2 (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ one_ne_zero)
    pairwise_null_cor34CounterSetG pairwise_null_cor34CounterSetH ha hb 1]
  rintro ⟨_, hzero | hrem⟩
  · exact one_ne_zero hzero
  · have hsub : Set.Ioc (1 : ℝ) 2 ⊆
        Function.support (fun _ : ℝ ↦ (1 : ℝ)) ∩
          (cor34CounterSetH 0 \ ⋃ i : Fin 2, cor34CounterSetG i) := by
      intro t ht
      refine ⟨one_ne_zero, ⟨by linarith [ht.1], ht.2⟩, ?_⟩
      rw [Set.mem_iUnion]
      rintro ⟨i, hti⟩
      fin_cases i
      · simp only [cor34CounterSetG, Set.mem_Icc] at hti
        linarith [ht.1, hti.2]
      · simp only [cor34CounterSetG, Set.mem_Icc] at hti
        linarith [ht.2, hti.1]
    have hvol0 : volume (Set.Ioc (1 : ℝ) 2) = 0 := measure_mono_null hsub (hrem 0)
    rw [Real.volume_Ioc] at hvol0
    norm_num at hvol0

omit [MeasurableSpace Ω] in
private lemma indicator_eq_piecewiseMulFun_single {l : ℕ} (G : Fin l → Set Ω)
    (b : Ω → ℝ) (k : Fin l) :
    (G k).indicator b = piecewiseMulFun (Pi.single k (1 : ℝ)) b G := by
  ext t
  rw [piecewiseMulFun_apply, Finset.sum_eq_single k]
  · by_cases ht : t ∈ G k <;> simp [ht]
  · intro i _ hik
    simp [Pi.single_eq_of_ne hik]
  · simp

lemma memLp_top_piecewiseMulFun_single {l : ℕ} {G : Fin l → Set Ω}
    {b : Ω → ℝ} {k : Fin l} (hb : MemLp ((G k).indicator b) ∞ μ) :
    MemLp (piecewiseMulFun (Pi.single k (1 : ℝ)) b G) ∞ μ := by
  rwa [← indicator_eq_piecewiseMulFun_single G b k]

/-- Expressing a single-piece multiplication operator `(B x)(t) = I_{G k}(t) b(t) x(t)` as a
`piecewiseMulLpOp` with unit weight at index `k`. -/
lemma mulLpOp_indicator_eq_piecewiseMulLpOp (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {l : ℕ} (G : Fin l → Set Ω) {b : Ω → ℝ} {k : Fin l}
    (hb : MemLp ((G k).indicator b) ∞ μ) :
    mulLpOp p hb =
      piecewiseMulLpOp p (Pi.single k (1 : ℝ)) (memLp_top_piecewiseMulFun_single hb) := by
  rw [piecewiseMulLpOp_def]
  exact mulLpOp_congr_ae p _ _
    (Filter.Eventually.of_forall fun t ↦ by rw [indicator_eq_piecewiseMulFun_single G b k])

/-- Single-piece projection-type corollary: when `(A x)(t) = ∑ i, α i * a(t) * I_{G i}(t) * x(t)`
with pairwise `μ`-null-overlapping `G i` and `(B x)(t) = I_{G k}(t) b(t) x(t)`, the polynomial
covariance relation `A * B = B * F(A)` holds for any `F : Polynomial ℝ` if and only if
`support b ∩ support (α k * a - F ∘ (α k * a)) ∩ G k` has `μ`-measure zero. -/
theorem piecewiseMulLpOp_comm_indicator_iff [SigmaFinite μ] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {l : ℕ} (α : Fin l → ℝ)
    {G : Fin l → Set Ω} (hG_disj : Pairwise fun i j ↦ μ (G i ∩ G j) = 0)
    {a b : Ω → ℝ} (ha : MemLp (piecewiseMulFun α a G) ∞ μ)
    (k : Fin l) (hb : MemLp ((G k).indicator b) ∞ μ) (F : Polynomial ℝ) :
    piecewiseMulLpOp p α ha * mulLpOp p hb =
        mulLpOp p hb * Polynomial.aeval (piecewiseMulLpOp p α ha) F ↔
      μ (Function.support b ∩
          Function.support (fun t ↦ α k * a t - F.eval (α k * a t)) ∩ G k) = 0 := by
  let β : Fin l → ℝ := Pi.single k 1
  rw [mulLpOp_indicator_eq_piecewiseMulLpOp p G hb,
    piecewiseMulLpOp_comm_same_partition_iff p α β hG_disj ha
      (memLp_top_piecewiseMulFun_single hb) F]
  have hlhs :
      (fun t ↦ ∑ i : Fin l, α i * β i * a t * b t * (G i).indicator 1 t) =
        fun t ↦ α k * a t * b t * (G k).indicator 1 t := by
    ext t
    rw [Finset.sum_eq_single k]
    · simp [β]
    · intro i _ hik
      simp [β, Pi.single_eq_of_ne hik]
    · simp
  have hrhs :
      (fun t ↦ ∑ i : Fin l, b t * F.eval (a t * α i) * β i *
          (G i).indicator 1 t) =
        fun t ↦ b t * F.eval (α k * a t) * (G k).indicator 1 t := by
    ext t
    rw [Finset.sum_eq_single k]
    · simp [β, mul_comm (a t) (α k)]
    · intro i _ hik
      simp [β, Pi.single_eq_of_ne hik]
    · simp
  rw [hlhs, hrhs]
  change (∀ᵐ t ∂μ, α k * a t * b t * (G k).indicator 1 t =
      b t * F.eval (α k * a t) * (G k).indicator 1 t) ↔ _
  rw [ae_iff]
  suffices {t | ¬ α k * a t * b t * (G k).indicator 1 t =
        b t * F.eval (α k * a t) * (G k).indicator 1 t} =
      Function.support b ∩
        Function.support (fun t ↦ α k * a t - F.eval (α k * a t)) ∩ G k by
    rw [this]
  ext t
  by_cases htk : t ∈ G k
  · simp only [Set.mem_ofPred_eq, Set.indicator_of_mem htk, Pi.one_apply, mul_one,
      Set.mem_inter_iff, htk, and_true, Function.mem_support, sub_ne_zero]
    constructor
    · intro hne
      refine ⟨fun hb0 ↦ hne (by simp [hb0]), fun haF ↦ hne ?_⟩
      linear_combination b t * haF
    · rintro ⟨hb0, haF⟩ heq
      apply haF
      exact mul_right_cancel₀ hb0 (heq.trans (mul_comm _ _))
  · simp [htk]

/-- Specialization of `piecewiseMulLpOp_comm_indicator_iff` to `volume : Measure ℝ`. -/
theorem piecewiseMulLpOp_comm_indicator_real_iff (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {l : ℕ} (α : Fin l → ℝ)
    {G : Fin l → Set ℝ} (hG_disj : Pairwise fun i j ↦ volume (G i ∩ G j) = 0)
    {a b : ℝ → ℝ} (ha : MemLp (piecewiseMulFun α a G) ∞ (volume : Measure ℝ))
    (k : Fin l) (hb : MemLp ((G k).indicator b) ∞ (volume : Measure ℝ)) (F : Polynomial ℝ) :
    piecewiseMulLpOp p α ha * mulLpOp p hb =
        mulLpOp p hb * Polynomial.aeval (piecewiseMulLpOp p α ha) F ↔
      volume (Function.support b ∩
          Function.support (fun t ↦ α k * a t - F.eval (α k * a t)) ∩ G k) = 0 :=
  piecewiseMulLpOp_comm_indicator_iff p α hG_disj ha k hb F

end Corollaries

/-! ### Explicit three-piece interval example on `L_p([0, 1])` -/

section Example36

/-- Three-piece interval family `G_1 = [0, 1/3]`, `G_2 = (1/3, 1/2)`, `G_3 = (1/2, 1]` on `[0, 1]`.
-/
def ex36SetG : Fin 3 → Set ℝ
  | 0 => Set.Icc 0 (1 / 3)
  | 1 => Set.Ioo (1 / 3) (1 / 2)
  | 2 => Set.Ioc (1 / 2) 1

/-- Three-tuple of real weights `(α, β, γ)`. -/
def ex36Coeff (α β γ : ℝ) : Fin 3 → ℝ
  | 0 => α
  | 1 => β
  | 2 => γ

lemma measurableSet_ex36SetG (i : Fin 3) : MeasurableSet (ex36SetG i) := by
  fin_cases i
  · exact measurableSet_Icc
  · exact measurableSet_Ioo
  · exact measurableSet_Ioc

lemma pairwise_null_ex36SetG :
    Pairwise fun i j ↦
      volume.restrict (Set.Icc (0 : ℝ) 1) (ex36SetG i ∩ ex36SetG j) = 0 := by
  intro i j hij
  have hempty : ex36SetG i ∩ ex36SetG j = ∅ := by
    ext t
    fin_cases i <;> fin_cases j <;>
      simp only [ex36SetG, Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ioo, Set.mem_Ioc,
        Set.mem_empty_iff_false, iff_false]
    · exact False.elim (hij rfl)
    · rintro ⟨⟨_, h1⟩, ⟨h2, _⟩⟩; linarith
    · rintro ⟨⟨_, h1⟩, ⟨h2, _⟩⟩; linarith
    · rintro ⟨⟨h1, _⟩, ⟨_, h2⟩⟩; linarith
    · exact False.elim (hij rfl)
    · rintro ⟨⟨_, h1⟩, ⟨h2, _⟩⟩; linarith
    · rintro ⟨⟨h1, _⟩, ⟨_, h2⟩⟩; linarith
    · rintro ⟨⟨h1, _⟩, ⟨_, h2⟩⟩; linarith
    · exact False.elim (hij rfl)
  simp [hempty]

/-- Operator `(A x)(t) = (α I_{[0, 1/3]}(t) + β I_{(1/3, 1/2)}(t) + γ I_{(1/2, 1]}(t)) x(t)` on
`Lp ℝ p (volume.restrict [0, 1])`. -/
def ex36OpA (p : ℝ≥0∞) [Fact (1 ≤ p)] (α β γ : ℝ) :
    Lp ℝ p (volume.restrict (Set.Icc (0 : ℝ) 1)) →L[ℝ]
      Lp ℝ p (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  piecewiseMulLpOp p (ex36Coeff α β γ)
    (memLp_top_piecewiseMulFun (ex36Coeff α β γ) measurableSet_ex36SetG
      (memLp_top_const (1 : ℝ) : MemLp (fun _ : ℝ ↦ (1 : ℝ)) ∞
        (volume.restrict (Set.Icc (0 : ℝ) 1))))

/-- Operator `(B x)(t) = I_{(1/3, 1/2)}(t) x(t)` on `Lp ℝ p (volume.restrict [0, 1])`. -/
def ex36OpB (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℝ p (volume.restrict (Set.Icc (0 : ℝ) 1)) →L[ℝ]
      Lp ℝ p (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  mulLpOp p ((memLp_top_const (1 : ℝ) :
    MemLp (fun _ : ℝ ↦ (1 : ℝ)) ∞ (volume.restrict (Set.Icc (0 : ℝ) 1))).indicator
      (measurableSet_ex36SetG 1).nullMeasurableSet)

/-- On `Lp ℝ p (volume.restrict [0, 1])`, the monomial commutation relation `A * B = B * A ^ n`
holds if and only if `β ^ n = β`. -/
theorem ex36_comm_pow_iff (p : ℝ≥0∞) [Fact (1 ≤ p)] (α β γ : ℝ) (n : ℕ) :
    ex36OpA p α β γ * ex36OpB p = ex36OpB p * (ex36OpA p α β γ ^ n) ↔ β ^ n = β := by
  have haeval :
      ex36OpA p α β γ ^ n =
        Polynomial.aeval (ex36OpA p α β γ) (Polynomial.X ^ n : Polynomial ℝ) := by
    simp
  rw [haeval, ex36OpA, ex36OpB,
    piecewiseMulLpOp_comm_indicator_iff p (ex36Coeff α β γ) pairwise_null_ex36SetG
      (memLp_top_piecewiseMulFun (ex36Coeff α β γ) measurableSet_ex36SetG
        (memLp_top_const (1 : ℝ))) 1 _ (Polynomial.X ^ n : Polynomial ℝ)]
  have hsupp1 : Function.support (fun _ : ℝ ↦ (1 : ℝ)) = Set.univ :=
    Function.support_const one_ne_zero
  have hcoeff : ex36Coeff α β γ 1 = β := rfl
  simp only [hsupp1, hcoeff, mul_one, Polynomial.eval_pow, Polynomial.eval_X, Set.univ_inter]
  by_cases hβ : β ^ n = β
  · simp [hβ]
  · have hne : β - β ^ n ≠ 0 := sub_ne_zero.mpr (Ne.symm hβ)
    rw [Function.support_const hne, Set.univ_inter, Measure.restrict_apply' measurableSet_Icc]
    have hsub : ex36SetG 1 ⊆ Set.Icc (0 : ℝ) 1 := by
      intro t ht
      simp only [ex36SetG, Set.mem_Ioo] at ht
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [Set.inter_eq_self_of_subset_left hsub]
    have hvol : volume (ex36SetG 1) ≠ 0 := by
      change volume (Set.Ioo (1 / 3 : ℝ) (1 / 2)) ≠ 0
      rw [Real.volume_Ioo]
      norm_num
    exact ⟨fun h0 ↦ False.elim (hvol h0), fun h ↦ False.elim (hβ h)⟩

end Example36

end Papers.arxiv_2305_10454
