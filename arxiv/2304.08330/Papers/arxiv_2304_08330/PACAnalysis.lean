module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Liu, Andrea Turrini, Moritz Hahn, Bai
   Xue, Lijun Zhang, "Scenario Approach for Parametric Markov Models", arXiv:2304.08330,
   https://arxiv.org/abs/2304.08330. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Papers.arxiv_2304_08330.Models
public import Papers.arxiv_2304_08330.ScenarioDefs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Bochner.VitaliCaratheodory
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Instances.Real.Lemmas
import Papers.arxiv_2304_08330.ScenarioApproach
import TauCeti.MeasureTheory.Measure.AtomlessStandardBorel.Transport

/-!
# PAC Approximation Synthesis and PRCTL Property Analysis

This module formalizes Sections 3.1, 3.3, and 3.4 of Liu, Turrini, Hahn, Xue, and Zhang,
*"Scenario Approach for Parametric Markov Models"* (`arXiv:2304.08330`):

- **Section 3.1 (Definition 5, `main.tex:432-440`)**: `IsPACApprox`, PAC polynomial
  approximation with `(ε, η)`-guarantee and error margin `λ`.
- **Section 3.3 (Equations (3)–(4), `main.tex:499-543`)**: degree-`d` monomial basis count
  `card_monomialIdx : Fintype.card (MonomialIdx n d) = Nat.choose (n + d) n`, the polynomial
  approximation LP, and `polynomial_scenario_isPACApprox` instantiating Theorem 1
  (`scenario_pac_sample_bound`) with `m = C(n + d, n) + 1`.
- **Section 3.4 (Definition 7, Equation (5), Lemma 1, `main.tex:553-576`)**: safe points and
  safe regions, unique sample-maximum optimality `zero_approximation_opt_unique`, PAC safety
  guarantee `zero_approximation_safe`, and explicit unsafe witness
  `zero_approximation_unsafe_witness`.
- **Section 3.4.1 (Lemma 2, `main.tex:589-594`, proof `main.tex:914-954`)**:
  `linear_approximation_safe` and `linear_approximation_counterexample`.
- **Section 3.4.2 (Definition 8, Equation (6), Lemma 3, `main.tex:630-647`, proof
  `main.tex:956-977`)**: `lpNormOn`, `IsNearInLp`, `polyUpperBound`, and
  `near_margin_lp_bound` proved via atomless measure splitting and Minkowski's inequality.
- **Section 3.4.3 (Definition 9, Equations (7)–(8), Lemma 4, `main.tex:676-696`, proof
  `main.tex:979-1003`)**: `ReachesRewardLevel`, counterexamples
  `reward_model_literal_counterexample_small_vol` and
  `reward_model_literal_counterexample_large_vol` showing that the extra Lebesgue volume factor
  `|X|` in literal Eq. (8) makes the inequality fail for both `|X| < 1` and `|X| > 1`, the
  sharp repaired bound `reward_model_lower_bound` (without `|X|`, valid for any probability
  measure `P` supported on `X` and any sign of `max_{v ∈ X} (f̃(v) - λ)`), and the unit-volume
  specialization `reward_model_literal_of_volume_one`.

## Main definitions

* `Papers.arxiv_2304_08330.IsPACApprox`: `(ε, η)`-PAC polynomial approximation (Definition 5).
* `Papers.arxiv_2304_08330.MonomialIdx`, `Papers.arxiv_2304_08330.polyOfCoeffs`,
  `Papers.arxiv_2304_08330.polyLPConstraint`: polynomial synthesis LP (Section 3.3, Eqs. (3)–(4)).
* `Papers.arxiv_2304_08330.IsSafePoint`, `Papers.arxiv_2304_08330.IsSafeRegion`: safe region
  definitions (Definition 7).
* `Papers.arxiv_2304_08330.lpNormOn`, `Papers.arxiv_2304_08330.IsNearInLp`,
  `Papers.arxiv_2304_08330.polyUpperBound`: `L_p`-nearness definitions (Definition 8, Eq. (6)).
* `Papers.arxiv_2304_08330.ReachesRewardLevel`, `Papers.arxiv_2304_08330.polyMarginMax`:
  expected reward threshold definitions (Definition 9, Eqs. (7)–(8)).

## Main results

* `Papers.arxiv_2304_08330.card_monomialIdx`: `|MonomialIdx n d| = C(n + d, n)`.
* `Papers.arxiv_2304_08330.polynomial_scenario_isPACApprox`: scenario LP polynomial synthesis
  yields an `(ε, η)`-PAC approximation (Section 3.3, Eq. (4)).
* `Papers.arxiv_2304_08330.zero_approximation_safe`,
  `Papers.arxiv_2304_08330.zero_approximation_unsafe_witness`: Lemma 1.
* `Papers.arxiv_2304_08330.linear_approximation_safe`,
  `Papers.arxiv_2304_08330.linear_approximation_counterexample`: Lemma 2.
* `Papers.arxiv_2304_08330.near_margin_lp_bound`: Lemma 3.
* `Papers.arxiv_2304_08330.reward_model_literal_counterexample_small_vol`,
  `Papers.arxiv_2304_08330.reward_model_literal_counterexample_large_vol`,
  `Papers.arxiv_2304_08330.reward_model_lower_bound`,
  `Papers.arxiv_2304_08330.reward_model_literal_of_volume_one`,
  `Papers.arxiv_2304_08330.not_reward_model_literal`: Lemma 4 counterexamples, direct disproof,
  sharp repair, and unit-volume corollary.
-/

public section

open scoped BigOperators ENNReal
open MeasureTheory

namespace Papers.arxiv_2304_08330

/-! ### Section 3.1: Probably Approximately Correct Models (Definition 5) -/

/-- PAC polynomial approximation with `(ε, η)`-guarantee and error margin `λ`
(Definition 5, `main.tex:432-440`). On a sample probability space `(𝒮, ℙ)`, the synthesized
random polynomial `fTilde : 𝒮 → MvPolynomial V ℝ` and nonnegative margin `lam : 𝒮 → ℝ` satisfy
`P({v ∈ X | |f̃(v) - f(v)| ≤ λ}) ≥ 1 - ε` with confidence at least `1 - η`. -/
@[expose] def IsPACApprox {V 𝒮 : Type*} [MeasurableSpace 𝒮]
    (X : ParameterDomain V) (P : Measure (V → ℝ)) (ℙ : Measure 𝒮)
    (f : (V → ℝ) → ℝ) (fTilde : 𝒮 → MvPolynomial V ℝ) (lam : 𝒮 → ℝ)
    (ε η : ℝ) : Prop :=
  0 < ε ∧ ε ≤ 1 ∧ 0 < η ∧ η ≤ 1 ∧
    (∀ ω, 0 ≤ lam ω) ∧
    ENNReal.ofReal (1 - η) ≤
      ℙ {ω : 𝒮 | ENNReal.ofReal (1 - ε) ≤
        P {v ∈ X.boxSet | |MvPolynomial.eval v (fTilde ω) - f v| ≤ lam ω}}

/-! ### Section 3.3: Monomial Basis Count and Polynomial LP Synthesis (Eqs. (3)–(4)) -/

/-- Multi-indices `α : Fin n → ℕ` of total degree `∑ i, α i ≤ d` (`main.tex:513-516`). -/
@[expose] def MonomialIdx (n d : ℕ) : Type :=
  {α : Fin n → ℕ // ∑ i : Fin n, α i ≤ d}

/-- Explicit finite set of multi-indices `α : Fin n → ℕ` with `∑ i, α i ≤ d`. -/
def monomialFinset (n d : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n => Finset.range (d + 1)).filter fun α => ∑ i : Fin n, α i ≤ d

theorem mem_monomialFinset_iff {n d : ℕ} {α : Fin n → ℕ} :
    α ∈ monomialFinset n d ↔ ∑ i : Fin n, α i ≤ d := by
  simp only [monomialFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro h i
  have hle : α i ≤ ∑ j : Fin n, α j :=
    Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- Canonical `Fintype` instance on `MonomialIdx n d`. -/
noncomputable instance instFintypeMonomialIdx (n d : ℕ) : Fintype (MonomialIdx n d) :=
  Fintype.subtype (monomialFinset n d) fun _ => mem_monomialFinset_iff

private theorem card_monomialFinset : ∀ n d : ℕ, (monomialFinset n d).card = (n + d).choose n := by
  intro n
  induction n with
  | zero =>
      intro d
      have heq : monomialFinset 0 d = {Fin.elim0} := by
        ext α
        simp only [mem_monomialFinset_iff, Fin.sum_univ_zero, Nat.zero_le, Finset.mem_singleton,
          true_iff]
        exact Subsingleton.elim _ _
      rw [heq, Finset.card_singleton, Nat.zero_add, Nat.choose_zero_right]
  | succ n ihn =>
      intro d
      induction d with
      | zero =>
          have heq : monomialFinset (n + 1) 0 = {fun _ => 0} := by
            ext α
            simp only [mem_monomialFinset_iff, Nat.le_zero, Finset.sum_eq_zero_iff,
              Finset.mem_univ, true_implies, Finset.mem_singleton]
            exact ⟨fun h => funext h, fun h i => by rw [h]⟩
          rw [heq, Finset.card_singleton, Nat.add_zero, Nat.choose_self]
      | succ d ihd =>
          let S0 := (monomialFinset (n + 1) (d + 1)).filter fun α => α (Fin.last n) = 0
          let S1 := (monomialFinset (n + 1) (d + 1)).filter fun α => α (Fin.last n) ≠ 0
          have hpart : (monomialFinset (n + 1) (d + 1)).card = S0.card + S1.card := by
            rw [Finset.card_filter_add_card_filter_not (s := monomialFinset (n + 1) (d + 1))
              (p := fun α => α (Fin.last n) = 0)]
          have hS0 : S0.card = (monomialFinset n (d + 1)).card := by
            refine Finset.card_bij (fun α _ => fun i : Fin n => α i.castSucc) ?_ ?_ ?_
            · intro α hα
              simp only [S0, Finset.mem_filter, mem_monomialFinset_iff] at hα
              rw [mem_monomialFinset_iff]
              have hsum := Fin.sum_univ_castSucc α
              omega
            · intro α₁ hα₁ α₂ hα₂ heq
              simp only [S0, Finset.mem_filter] at hα₁ hα₂
              ext i
              refine Fin.lastCases ?_ (fun j => congrFun heq j) i
              rw [hα₁.2, hα₂.2]
            · intro β hβ
              rw [mem_monomialFinset_iff] at hβ
              refine ⟨Fin.snoc β 0, ?_, ?_⟩
              · simp only [S0, Finset.mem_filter, mem_monomialFinset_iff, Fin.sum_univ_castSucc,
                  Fin.snoc_castSucc, Fin.snoc_last, add_zero, and_true]
                exact hβ
              · ext j; simp
          have hS1 : S1.card = (monomialFinset (n + 1) d).card := by
            refine Finset.card_bij
              (fun α _ => Function.update α (Fin.last n) (α (Fin.last n) - 1)) ?_ ?_ ?_
            · intro α hα
              simp only [S1, Finset.mem_filter, mem_monomialFinset_iff] at hα
              rw [mem_monomialFinset_iff]
              have h1 := Fin.sum_univ_castSucc
                (Function.update α (Fin.last n) (α (Fin.last n) - 1))
              have h2 := Fin.sum_univ_castSucc α
              have h3 : ∑ i : Fin n,
                  Function.update α (Fin.last n) (α (Fin.last n) - 1) i.castSucc =
                    ∑ i : Fin n, α i.castSucc :=
                Finset.sum_congr rfl fun i _ =>
                  Function.update_of_ne (Fin.castSucc_ne_last i) _ _
              simp only [Function.update_self] at h1
              omega
            · intro α₁ hα₁ α₂ hα₂ heq
              simp only [S1, Finset.mem_filter] at hα₁ hα₂
              ext i
              refine Fin.lastCases ?_ (fun j => ?_) i
              · have h := congrFun heq (Fin.last n)
                simp only [Function.update_self] at h
                omega
              · have h := congrFun heq j.castSucc
                simp only [Function.update_of_ne (Fin.castSucc_ne_last j)] at h
                exact h
            · intro β hβ
              rw [mem_monomialFinset_iff] at hβ
              refine ⟨Function.update β (Fin.last n) (β (Fin.last n) + 1), ?_, ?_⟩
              · simp only [S1, Finset.mem_filter, mem_monomialFinset_iff, Function.update_self]
                have h1 := Fin.sum_univ_castSucc
                  (Function.update β (Fin.last n) (β (Fin.last n) + 1))
                have h2 := Fin.sum_univ_castSucc β
                have h3 : ∑ i : Fin n,
                    Function.update β (Fin.last n) (β (Fin.last n) + 1) i.castSucc =
                      ∑ i : Fin n, β i.castSucc :=
                  Finset.sum_congr rfl fun i _ =>
                    Function.update_of_ne (Fin.castSucc_ne_last i) _ _
                simp only [Function.update_self] at h1
                exact ⟨by omega, Nat.succ_ne_zero _⟩
              · ext i
                refine Fin.lastCases ?_ (fun j => ?_) i
                · simp
                · simp [Fin.castSucc_ne_last j]
          rw [hpart, hS0, hS1, ihn (d + 1), ihd]
          have hchoose : (n + 1 + (d + 1)).choose (n + 1) =
              (n + (d + 1)).choose n + (n + 1 + d).choose (n + 1) := by
            have h1 : n + 1 + (d + 1) = (n + d + 1) + 1 := by omega
            have h2 : n + (d + 1) = n + d + 1 := by omega
            have h3 : n + 1 + d = n + d + 1 := by omega
            rw [h1, h2, h3, Nat.choose_succ_succ]
          omega

/-- Number of monomials of degree at most `d` in `n` parameters equals `C(n + d, n)`
(`main.tex:516`). -/
theorem card_monomialIdx (n d : ℕ) : Fintype.card (MonomialIdx n d) = (n + d).choose n := by
  let : Fintype {α : Fin n → ℕ // ∑ i : Fin n, α i ≤ d} := instFintypeMonomialIdx n d
  rw [show Fintype.card (MonomialIdx n d) = Fintype.card {α : Fin n → ℕ // ∑ i : Fin n, α i ≤ d}
      from rfl,
    Fintype.card_of_subtype (monomialFinset n d) (fun _ => mem_monomialFinset_iff),
    card_monomialFinset]

/-- Symmetry form `C(n + d, n) = C(n + d, d)` matching `main.tex:516` and `main.tex:538`. -/
theorem card_monomialIdx_eq_choose_deg (n d : ℕ) :
    Fintype.card (MonomialIdx n d) = (n + d).choose d := by
  rw [card_monomialIdx, Nat.choose_symm_add]

/-- Canonical enumeration of degree-`≤ d` multi-indices by `Fin (Nat.choose (n + d) n)`. -/
noncomputable def monomialEquiv (n d : ℕ) : Fin ((n + d).choose n) ≃ MonomialIdx n d :=
  (Fintype.equivFinOfCardEq (card_monomialIdx n d)).symm

/-- Multivariate polynomial of total degree `≤ d` assembled from coefficient vector
`c : Fin (C(n + d, n)) → ℝ` (`main.tex:514-516`). -/
noncomputable def polyOfCoeffs (n d : ℕ) (c : Fin ((n + d).choose n) → ℝ) :
    MvPolynomial (Fin n) ℝ :=
  ∑ j : Fin ((n + d).choose n),
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (monomialEquiv n d j).1) (c j)

theorem eval_polyOfCoeffs (n d : ℕ) (c : Fin ((n + d).choose n) → ℝ) (v : Fin n → ℝ) :
    MvPolynomial.eval v (polyOfCoeffs n d c) =
      ∑ j : Fin ((n + d).choose n), c j * ∏ i : Fin n, v i ^ ((monomialEquiv n d j).1 i) := by
  unfold polyOfCoeffs
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [MvPolynomial.eval_monomial]
  congr 1
  rw [Finsupp.prod_fintype]
  · refine Finset.prod_congr rfl fun i _ => rfl
  · intro i; exact pow_zero _

theorem totalDegree_polyOfCoeffs_le (n d : ℕ) (c : Fin ((n + d).choose n) → ℝ) :
    (polyOfCoeffs n d c).totalDegree ≤ d := by
  unfold polyOfCoeffs
  classical
  have hsum : ∀ s : Finset (Fin ((n + d).choose n)),
      (∑ j ∈ s, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (monomialEquiv n d j).1)
        (c j)).totalDegree ≤ d := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ih)
        refine le_trans (MvPolynomial.totalDegree_monomial_le _ _) ?_
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
        exact (monomialEquiv n d a).2
  exact hsum Finset.univ

/-- Decision domain `Θ = {(c, λ) ∈ ℝ^{C(n+d,n)+1} | λ ≥ 0}` for the polynomial approximation LP
(Eqs. (3)–(4), `main.tex:525, 538`). -/
@[expose] def polyLPDomain (n d : ℕ) : Set (Fin ((n + d).choose n + 1) → ℝ) :=
  {θ | 0 ≤ θ (Fin.last ((n + d).choose n))}

/-- Objective vector `a` selecting the margin `λ = θ (Fin.last (C(n + d, n)))`
(Eqs. (3)–(4), `main.tex:523, 536`). -/
@[expose] def polyLPObj (n d : ℕ) : Fin ((n + d).choose n + 1) → ℝ :=
  fun i => if i = Fin.last ((n + d).choose n) then 1 else 0

theorem linObj_polyLPObj (n d : ℕ) (θ : Fin ((n + d).choose n + 1) → ℝ) :
    linObj (polyLPObj n d) θ = θ (Fin.last ((n + d).choose n)) := by
  rw [linObj_eq_sum]
  unfold polyLPObj
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.castSucc_ne_last, ↓reduceIte, zero_mul, Finset.sum_const_zero, zero_add, one_mul]

/-- Constraint function `|f(v) - c · m(v)| - λ` encoding
`-λ ≤ f(v) - c · m(v) ≤ λ` (Eqs. (3)–(4), `main.tex:524, 537`). -/
@[expose] noncomputable def polyLPConstraint (n d : ℕ) (f : (Fin n → ℝ) → ℝ)
    (v : Fin n → ℝ) (θ : Fin ((n + d).choose n + 1) → ℝ) : ℝ :=
  |f v - MvPolynomial.eval v (polyOfCoeffs n d (fun j => θ j.castSucc))| -
    θ (Fin.last ((n + d).choose n))

theorem polyLPConstraint_le_zero_iff (n d : ℕ) (f : (Fin n → ℝ) → ℝ)
    (v : Fin n → ℝ) (θ : Fin ((n + d).choose n + 1) → ℝ) :
    polyLPConstraint n d f v θ ≤ 0 ↔
      -(θ (Fin.last ((n + d).choose n))) ≤
          f v - MvPolynomial.eval v (polyOfCoeffs n d (fun j => θ j.castSucc)) ∧
        f v - MvPolynomial.eval v (polyOfCoeffs n d (fun j => θ j.castSucc)) ≤
          θ (Fin.last ((n + d).choose n)) := by
  unfold polyLPConstraint
  rw [sub_nonpos, abs_le]

private theorem convexOn_polyLPConstraint (n d : ℕ) (f : (Fin n → ℝ) → ℝ) (v : Fin n → ℝ) :
    ConvexOn ℝ (polyLPDomain n d) (polyLPConstraint n d f v) := by
  have hconv : Convex ℝ (polyLPDomain n d) := by
    intro x hx y hy a b ha hb _
    simp only [polyLPDomain, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *
    nlinarith
  refine ⟨hconv, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [polyLPConstraint, eval_polyOfCoeffs, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hlin :
      f v - ∑ j : Fin ((n + d).choose n),
          (a * x j.castSucc + b * y j.castSucc) * ∏ i : Fin n, v i ^ ((monomialEquiv n d j).1 i) =
        a * (f v - ∑ j : Fin ((n + d).choose n),
            x j.castSucc * ∏ i : Fin n, v i ^ ((monomialEquiv n d j).1 i)) +
          b * (f v - ∑ j : Fin ((n + d).choose n),
            y j.castSucc * ∏ i : Fin n, v i ^ ((monomialEquiv n d j).1 i)) := by
    have hsum :
        ∑ j : Fin ((n + d).choose n),
            (a * x j.castSucc + b * y j.castSucc) *
              ∏ i : Fin n, v i ^ ((monomialEquiv n d j).1 i) =
          a * (∑ j : Fin ((n + d).choose n),
              x j.castSucc * ∏ i : Fin n, v i ^ ((monomialEquiv n d j).1 i)) +
            b * (∑ j : Fin ((n + d).choose n),
              y j.castSucc * ∏ i : Fin n, v i ^ ((monomialEquiv n d j).1 i)) := by
      simp_rw [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsum]
    have hf : a * f v + b * f v = f v := by rw [← add_mul, hab, one_mul]
    linarith
  rw [hlin]
  have htri := abs_add_le
    (a * (f v - ∑ j : Fin ((n + d).choose n),
      x j.castSucc * ∏ i : Fin n, v i ^ ((monomialEquiv n d j).1 i)))
    (b * (f v - ∑ j : Fin ((n + d).choose n),
      y j.castSucc * ∏ i : Fin n, v i ^ ((monomialEquiv n d j).1 i)))
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at htri
  linarith

/-- Section 3.3 main synthesis guarantee (`main.tex:531-543`, Eq. (4)):
solving the sampled polynomial LP (Eq. (4)) with
`l ≥ (2 / ε) * (ln (1 / η) + C(n + d, n) + 1)` i.i.d. samples from a probability measure `P`
supported on `X` yields an `(ε, η)`-PAC polynomial approximation of `f` (Definition 5). -/
theorem polynomial_scenario_isPACApprox {n d l : ℕ}
    (X : ParameterDomain (Fin n)) (P : Measure (Fin n → ℝ)) [IsProbabilityMeasure P]
    (hP_supp : P X.boxSetᶜ = 0)
    (f : (Fin n → ℝ) → ℝ) (hf_meas : Measurable f)
    (θStar : (Fin l → (Fin n → ℝ)) → Fin ((n + d).choose n + 1) → ℝ)
    (hUnique : ∀ vs : Fin l → (Fin n → ℝ),
      IsUniqueScenarioOpt (polyLPDomain n d) (polyLPObj n d) (polyLPConstraint n d f) vs
        (θStar vs))
    {ε η : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hl : (2 / ε) * (Real.log (1 / η) + ((n + d).choose n + 1 : ℕ)) ≤ (l : ℝ)) :
    IsPACApprox X P (Measure.pi fun _ : Fin l => P) f
      (fun vs => polyOfCoeffs n d (fun j => θStar vs j.castSucc))
      (fun vs => θStar vs (Fin.last ((n + d).choose n))) ε η := by
  have hΘ_conv : Convex ℝ (polyLPDomain n d) := (convexOn_polyLPConstraint n d f 0).1
  have hΘ_closed : IsClosed (polyLPDomain n d) :=
    isClosed_le continuous_const (continuous_apply (Fin.last ((n + d).choose n)))
  have hf_cont : ∀ v, ContinuousOn (polyLPConstraint n d f v) (polyLPDomain n d) := fun v => by
    refine Continuous.continuousOn ?_
    have heq : polyLPConstraint n d f v = fun θ =>
        |f v - ∑ j : Fin ((n + d).choose n),
          θ j.castSucc * ∏ i : Fin n, v i ^ ((monomialEquiv n d j).1 i)| -
          θ (Fin.last ((n + d).choose n)) := by
      ext θ; simp only [polyLPConstraint, eval_polyOfCoeffs]
    rw [heq]
    fun_prop
  have hf_m : ∀ θ ∈ polyLPDomain n d, Measurable (fun v => polyLPConstraint n d f v θ) :=
    fun θ _ => by
      have heq : (fun v => polyLPConstraint n d f v θ) = fun v =>
          |f v - MvPolynomial.eval v (polyOfCoeffs n d (fun j => θ j.castSucc))| -
            θ (Fin.last ((n + d).choose n)) := rfl
      rw [heq]
      have hpoly_meas :
          Measurable (fun v => MvPolynomial.eval v (polyOfCoeffs n d (fun j => θ j.castSucc))) :=
        (MvPolynomial.continuous_eval _).measurable
      exact (continuous_abs.measurable.comp (hf_meas.sub hpoly_meas)).sub measurable_const
  have hpac := scenario_pac_sample_bound (m := (n + d).choose n + 1) (l := l) P
    hΘ_conv hΘ_closed (polyLPObj n d) (polyLPConstraint n d f)
    (convexOn_polyLPConstraint n d f) hf_cont hf_m θStar hUnique hε0 hε1 hη0 hη1 hl
  refine ⟨hε0, hε1, hη0, hη1, fun vs => (hUnique vs).1.1.1, ?_⟩
  refine le_trans hpac (measure_mono fun vs hvs => ?_)
  simp only [Set.mem_ofPred_eq, violationProb_eq_measure] at hvs ⊢
  let p := polyOfCoeffs n d (fun j => θStar vs j.castSucc)
  let lam := θStar vs (Fin.last ((n + d).choose n))
  have hmeas_viol : MeasurableSet {v : Fin n → ℝ | 0 < polyLPConstraint n d f v (θStar vs)} :=
    measurableSet_lt measurable_const (hf_m (θStar vs) (hUnique vs).1.1.1)
  have hcompl :
      {v : Fin n → ℝ | |MvPolynomial.eval v p - f v| ≤ lam} =
        {v : Fin n → ℝ | 0 < polyLPConstraint n d f v (θStar vs)}ᶜ := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_lt, polyLPConstraint, sub_nonpos, p, lam]
    rw [abs_sub_comm]
  have hae : {v ∈ X.boxSet | |MvPolynomial.eval v p - f v| ≤ lam} =ᵐ[P]
      {v : Fin n → ℝ | |MvPolynomial.eval v p - f v| ≤ lam} := by
    filter_upwards [ae_iff.mpr hP_supp] with v hv
    exact ⟨fun h => h.2, fun h => ⟨hv, h⟩⟩
  rw [measure_congr hae, hcompl, prob_compl_eq_one_sub hmeas_viol]
  rw [ENNReal.ofReal_sub 1 hε0.le, ENNReal.ofReal_one]
  exact tsub_le_tsub_left (le_of_lt hvs) 1

/-! ### Section 3.4: Safe Regions and Zero-Degree Approximation (Definition 7, Eq. (5), Lemma 1) -/

/-- A parameter point `v` is `ζ`-safe for `f` iff `f(v) < ζ` (Definition 7, `main.tex:556`). -/
@[expose] def IsSafePoint {V : Type*} (f : (V → ℝ) → ℝ) (ζ : ℝ) (v : V → ℝ) : Prop :=
  f v < ζ

/-- A parameter domain `X` is `ζ`-safe for `f` iff every `v ∈ X` is `ζ`-safe
(Definition 7, `main.tex:557`). -/
@[expose] def IsSafeRegion {V : Type*} (X : ParameterDomain V) (f : (V → ℝ) → ℝ) (ζ : ℝ) : Prop :=
  ∀ v ∈ X.boxSet, IsSafePoint f ζ v

/-- Sample maximum `λ* = max_{i ∈ Fin l} f(v_i)` solving Eq. (5) (`main.tex:563-570`). -/
noncomputable def sampleMax {V : Type*} {l : ℕ} (hl : 0 < l)
    (f : (V → ℝ) → ℝ) (vs : Fin l → (V → ℝ)) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hl⟩, Finset.mem_univ _⟩ fun i => f (vs i)

/-- The sample maximum `λ* = max_{i} f(v_i)` is the unique optimal solution of the 1-dimensional
scenario optimization problem Eq. (5) (`main.tex:563-570`). -/
theorem zero_approximation_opt_unique {V : Type*} {l : ℕ} (hl : 0 < l)
    (f : (V → ℝ) → ℝ) (vs : Fin l → (V → ℝ)) :
    IsUniqueScenarioOpt (Set.univ : Set (Fin 1 → ℝ)) (fun _ => (1 : ℝ))
      (fun v θ => f v - θ 0) vs (fun _ => sampleMax hl f vs) := by
  have : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
  have hfeas : IsScenarioFeasible (Set.univ : Set (Fin 1 → ℝ)) (fun v θ => f v - θ 0) vs
      (fun _ => sampleMax hl f vs) := by
    refine ⟨Set.mem_univ _, fun i => ?_⟩
    have hle : f (vs i) ≤ sampleMax hl f vs := by
      unfold sampleMax
      exact Finset.le_sup' (fun j : Fin l => f (vs j)) (Finset.mem_univ i)
    linarith
  have hopt : ∀ θ', IsScenarioFeasible (Set.univ : Set (Fin 1 → ℝ)) (fun v θ => f v - θ 0) vs θ' →
      linObj (m := 1) (fun _ => (1 : ℝ)) (fun _ => sampleMax hl f vs) ≤
        linObj (m := 1) (fun _ => (1 : ℝ)) θ' := by
    intro θ' hθ'
    simp only [linObj_one_eq_apply, one_mul]
    unfold sampleMax
    exact Finset.sup'_le _ _ fun i _ => by linarith [hθ'.2 i]
  refine ⟨⟨hfeas, hopt⟩, fun θ' hθ' => ?_⟩
  have hle1 : sampleMax hl f vs ≤ θ' 0 := by
    have h := hopt θ' hθ'.1
    simpa [linObj_one_eq_apply] using h
  have hle2 : θ' 0 ≤ sampleMax hl f vs := by
    have h := hθ'.2 (fun _ => sampleMax hl f vs) hfeas
    simpa [linObj_one_eq_apply] using h
  ext i
  rw [Subsingleton.elim i 0]
  exact le_antisymm hle2 hle1

/-- Lemma 1, Part 1 (`lem:zeroApproximation`, `main.tex:572-576`):
with `l ≥ (2 / ε) * (ln (1 / η) + 1)` i.i.d. samples from `P` (supported on `X`), the event
`λ* < ζ → P({v ∈ X | f(v) < ζ}) ≥ 1 - ε` holds with confidence at least `1 - η`, where `λ*` is
the unique optimal value `sampleMax hl f vs` of Eq. (5). -/
theorem zero_approximation_safe {V : Type*} {l : ℕ} (hl_pos : 0 < l)
    (X : ParameterDomain V) (P : Measure (V → ℝ)) [IsProbabilityMeasure P]
    (hP_supp : P X.boxSetᶜ = 0)
    (f : (V → ℝ) → ℝ) (hf_meas : Measurable f) (ζ : ℝ)
    {ε η : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hl : (2 / ε) * (Real.log (1 / η) + 1) ≤ (l : ℝ)) :
    ENNReal.ofReal (1 - η) ≤
      (Measure.pi fun _ : Fin l => P)
        {vs : Fin l → (V → ℝ) | sampleMax hl_pos f vs < ζ →
          ENNReal.ofReal (1 - ε) ≤ P {v ∈ X.boxSet | IsSafePoint f ζ v}} := by
  have hconv : ∀ v : V → ℝ, ConvexOn ℝ (Set.univ : Set (Fin 1 → ℝ)) (fun θ => f v - θ 0) :=
    fun v => ⟨convex_univ, fun x _ y _ a b _ _ hab => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hf : a * f v + b * f v = f v := by rw [← add_mul, hab, one_mul]
      linarith⟩
  have hcont : ∀ v : V → ℝ, ContinuousOn (fun θ : Fin 1 → ℝ => f v - θ 0) Set.univ := fun v =>
    (continuous_const.sub (continuous_apply 0)).continuousOn
  have hm : ∀ θ ∈ (Set.univ : Set (Fin 1 → ℝ)), Measurable (fun v => f v - θ 0) := fun _ _ =>
    hf_meas.sub measurable_const
  have hpac := scenario_pac_sample_bound (m := 1) (l := l) P convex_univ isClosed_univ
    (fun _ => (1 : ℝ)) (fun v θ => f v - θ 0) hconv hcont hm
    (fun vs _ => sampleMax hl_pos f vs) (zero_approximation_opt_unique hl_pos f)
    hε0 hε1 hη0 hη1 (by simpa using hl)
  refine le_trans hpac (measure_mono fun vs hvs hlt => ?_)
  simp only [Set.mem_ofPred_eq, violationProb_eq_measure] at hvs
  have hmeas_viol : MeasurableSet {v : V → ℝ | 0 < f v - sampleMax hl_pos f vs} :=
    measurableSet_lt measurable_const (hf_meas.sub measurable_const)
  have hcompl : {v : V → ℝ | f v ≤ sampleMax hl_pos f vs} =
      {v : V → ℝ | 0 < f v - sampleMax hl_pos f vs}ᶜ := by
    ext v; simp [sub_pos, not_lt]
  have hge : ENNReal.ofReal (1 - ε) ≤ P {v : V → ℝ | f v ≤ sampleMax hl_pos f vs} := by
    rw [hcompl, prob_compl_eq_one_sub hmeas_viol, ENNReal.ofReal_sub 1 hε0.le, ENNReal.ofReal_one]
    exact tsub_le_tsub_left (le_of_lt hvs) 1
  have hae : {v ∈ X.boxSet | f v ≤ sampleMax hl_pos f vs} =ᵐ[P]
      {v : V → ℝ | f v ≤ sampleMax hl_pos f vs} := by
    filter_upwards [ae_iff.mpr hP_supp] with v hv
    exact ⟨fun h => h.2, fun h => ⟨hv, h⟩⟩
  rw [← measure_congr hae] at hge
  refine le_trans hge (measure_mono fun v hv => ⟨hv.1, lt_of_le_of_lt hv.2 hlt⟩)

/-- Lemma 1, Part 2 (`lem:zeroApproximation`, `main.tex:575`):
if the optimal value `λ* = sampleMax hl f vs` of Eq. (5) satisfies `λ* ≥ ζ`, then the maximizing
sample point `v* = vs i` is unsafe (`¬ IsSafePoint f ζ (vs i)`). -/
theorem zero_approximation_unsafe_witness {V : Type*} {l : ℕ} (hl : 0 < l)
    (f : (V → ℝ) → ℝ) (vs : Fin l → (V → ℝ)) (ζ : ℝ)
    (hge : ζ ≤ sampleMax hl f vs) :
    ∃ i : Fin l, f (vs i) = sampleMax hl f vs ∧ ¬ IsSafePoint f ζ (vs i) := by
  have : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j : Fin l => f (vs j))
  exact ⟨i, hi.symm, not_lt.mpr (hi ▸ hge)⟩

/-! ### Section 3.4.1: Linear PAC Approximation and Counterexamples (Lemma 2) -/

/-- Pointwise core of Lemma 2, Part 1 (`lem:linearApproximation`, `main.tex:592`). -/
theorem linear_approximation_safe_pointwise {V : Type*}
    (X : ParameterDomain V) (P : Measure (V → ℝ))
    (f : (V → ℝ) → ℝ) (p : MvPolynomial V ℝ) (lam ζ ε : ℝ)
    (hgood : ENNReal.ofReal (1 - ε) ≤ P {v ∈ X.boxSet | |MvPolynomial.eval v p - f v| ≤ lam})
    (hupper : ∀ v ∈ X.boxSet, MvPolynomial.eval v p + lam < ζ) :
    ENNReal.ofReal (1 - ε) ≤ P {v ∈ X.boxSet | f v < ζ} := by
  refine le_trans hgood (measure_mono fun v hv => ?_)
  refine ⟨hv.1, ?_⟩
  have h1 : f v - MvPolynomial.eval v p ≤ lam := by
    have habs := (abs_le.mp hv.2).1
    linarith
  linarith [hupper v hv.1]

/-- Lemma 2, Part 1 (`lem:linearApproximation`, `main.tex:589-592`):
given an `(ε, η)`-PAC approximation `f̃` of `f`, if `f̃(v) + λ < ζ` for all `v ∈ X`, then
`P(f(v) < ζ) ≥ 1 - ε` holds with confidence `1 - η`. -/
theorem linear_approximation_safe {V 𝒮 : Type*} [MeasurableSpace 𝒮]
    (X : ParameterDomain V) (P : Measure (V → ℝ)) (ℙ : Measure 𝒮)
    (f : (V → ℝ) → ℝ) (fTilde : 𝒮 → MvPolynomial V ℝ) (lam : 𝒮 → ℝ)
    (ε η ζ : ℝ)
    (hpac : IsPACApprox X P ℙ f fTilde lam ε η) :
    ENNReal.ofReal (1 - η) ≤
      ℙ {ω : 𝒮 | (∀ v ∈ X.boxSet, MvPolynomial.eval v (fTilde ω) + lam ω < ζ) →
        ENNReal.ofReal (1 - ε) ≤ P {v ∈ X.boxSet | f v < ζ}} := by
  refine le_trans hpac.2.2.2.2.2 (measure_mono fun ω hω hupper => ?_)
  exact linear_approximation_safe_pointwise X P f (fTilde ω) (lam ω) ζ ε hω hupper

/-- Pointwise core of Lemma 2, Part 2 (`lem:linearApproximation`, `main.tex:593`):
if `P({v ∈ X | |f̃(v) - f(v)| ≤ λ}) ≥ 1 - ε` and `P({v ∈ X | f̃(v) - λ > ζ}) > ε`, then there
exists `v ∈ X` with `f(v) > ζ`. -/
theorem linear_approximation_counterexample_pointwise {V : Type*} [Countable V]
    (X : ParameterDomain V) (P : Measure (V → ℝ)) [IsProbabilityMeasure P]
    (f : (V → ℝ) → ℝ) (p : MvPolynomial V ℝ) (lam ζ ε : ℝ)
    (hε0 : 0 < ε)
    (hgood : ENNReal.ofReal (1 - ε) ≤ P {v ∈ X.boxSet | |MvPolynomial.eval v p - f v| ≤ lam})
    (hbad : ENNReal.ofReal ε < P {v ∈ X.boxSet | ζ < MvPolynomial.eval v p - lam}) :
    ∃ v ∈ X.boxSet, ζ < f v := by
  by_contra hno
  push Not at hno
  let A : Set (V → ℝ) := {v ∈ X.boxSet | |MvPolynomial.eval v p - f v| ≤ lam}
  let B : Set (V → ℝ) := {v ∈ X.boxSet | ζ < MvPolynomial.eval v p - lam}
  have hB_meas : MeasurableSet B := by
    have hpm : Measurable (fun v : V → ℝ => MvPolynomial.eval v p - lam) :=
      (MvPolynomial.continuous_eval p).measurable.sub measurable_const
    exact X.measurableSet_boxSet.inter (measurableSet_lt measurable_const hpm)
  have hsub : A ⊆ Bᶜ := by
    intro v hvA hvB
    have h1 : MvPolynomial.eval v p - f v ≤ lam := (abs_le.mp hvA.2).2
    have h2 : f v ≤ ζ := hno v hvA.1
    linarith [hvB.2]
  have hle : ENNReal.ofReal (1 - ε) ≤ P Bᶜ := le_trans hgood (measure_mono hsub)
  rw [prob_compl_eq_one_sub hB_meas, ENNReal.ofReal_sub 1 hε0.le, ENNReal.ofReal_one] at hle
  have hPB_le1 : P B ≤ 1 := by
    calc
      P B ≤ P Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  have hlt : 1 - P B < 1 - ENNReal.ofReal ε := by
    have hε_lt1 : ENNReal.ofReal ε < 1 := lt_of_lt_of_le hbad hPB_le1
    have hsub1 : (1 - P B) + P B = 1 := tsub_add_cancel_of_le hPB_le1
    have hsub2 : (1 - ENNReal.ofReal ε) + ENNReal.ofReal ε = 1 :=
      tsub_add_cancel_of_le (le_of_lt hε_lt1)
    by_contra hge
    push Not at hge
    have hsum : (1 : ℝ≥0∞) < 1 := by
      calc
        (1 : ℝ≥0∞) = (1 - ENNReal.ofReal ε) + ENNReal.ofReal ε := hsub2.symm
        _ < (1 - P B) + P B := ENNReal.add_lt_add_of_le_of_lt (by finiteness) hge hbad
        _ = 1 := hsub1
    exact lt_irrefl _ hsum
  exact not_lt_of_ge hle hlt

/-- Lemma 2, Part 2 (`lem:linearApproximation`, `main.tex:589-594`):
given an `(ε, η)`-PAC approximation `f̃` of `f`, if `P({v ∈ X | f̃(v) - λ > ζ}) > ε`, then
there exists `v ∈ X` with `f(v) > ζ`, with confidence at least `1 - η`. -/
theorem linear_approximation_counterexample {V 𝒮 : Type*} [Countable V] [MeasurableSpace 𝒮]
    (X : ParameterDomain V) (P : Measure (V → ℝ)) [IsProbabilityMeasure P] (ℙ : Measure 𝒮)
    (f : (V → ℝ) → ℝ) (fTilde : 𝒮 → MvPolynomial V ℝ) (lam : 𝒮 → ℝ)
    (ε η ζ : ℝ)
    (hpac : IsPACApprox X P ℙ f fTilde lam ε η) :
    ENNReal.ofReal (1 - η) ≤
      ℙ {ω : 𝒮 | ENNReal.ofReal ε <
          P {v ∈ X.boxSet | ζ < MvPolynomial.eval v (fTilde ω) - lam ω} →
        ∃ v ∈ X.boxSet, ζ < f v} := by
  refine le_trans hpac.2.2.2.2.2 (measure_mono fun ω hω hbad => ?_)
  exact linear_approximation_counterexample_pointwise X P f (fTilde ω) (lam ω) ζ ε
    hpac.1 hω hbad

/-! ### Section 3.4.2: Polynomial PAC Approximation in `L_p` (Definition 8, Eq. (6), Lemma 3) -/

/-- The `L_p` norm `‖g‖_p = (∫_X |g(v)|^p dv)^{1/p}` on parameter domain `X` (`main.tex:626`). -/
@[expose] noncomputable def lpNormOn {V : Type*} [Fintype V]
    (X : ParameterDomain V) (p : ℝ) (g : (V → ℝ) → ℝ) : ℝ :=
  (∫ v in X.boxSet, |g v| ^ p) ^ (1 / p)

/-- Integral formula for `lpNormOn X p g`. -/
theorem lpNormOn_eq_rpow_integral {V : Type*} [Fintype V]
    (X : ParameterDomain V) (p : ℝ) (g : (V → ℝ) → ℝ) :
    lpNormOn X p g = (∫ v in X.boxSet, |g v| ^ p) ^ (1 / p) := rfl

/-- `f` is near `β` within safety level `ζ` in the `L_p` norm on `X`
(Definition 8, `main.tex:630-633`). -/
@[expose] def IsNearInLp {V : Type*} [Fintype V]
    (X : ParameterDomain V) (p : ℝ) (f : (V → ℝ) → ℝ) (β ζ : ℝ) : Prop :=
  lpNormOn X p (fun v => f v - β) < ζ

/-- Certified `L_p` upper bound expression from Equation (6) (`main.tex:644`). -/
@[expose] noncomputable def polyUpperBound {V : Type*} [Fintype V]
    (X : ParameterDomain V) (p : ℝ) (fTilde : MvPolynomial V ℝ) (lam ε M β : ℝ) : ℝ :=
  ((lam * ((1 - ε) * X.volume) ^ (1 / p) +
      lpNormOn X p (fun v => MvPolynomial.eval v fTilde - β)) ^ p +
    ε * X.volume * max (|M - β| ^ p) (β ^ p)) ^ (1 / p)

/-- Explicit formula for `polyUpperBound`. -/
theorem polyUpperBound_eq_rpow {V : Type*} [Fintype V]
    (X : ParameterDomain V) (p : ℝ) (fTilde : MvPolynomial V ℝ) (lam ε M β : ℝ) :
    polyUpperBound X p fTilde lam ε M β =
      ((lam * ((1 - ε) * X.volume) ^ (1 / p) +
          lpNormOn X p (fun v => MvPolynomial.eval v fTilde - β)) ^ p +
        ε * X.volume * max (|M - β| ^ p) (β ^ p)) ^ (1 / p) := rfl

/-- Helper connecting `eLpNorm` on a restricted Lebesgue measure to the Bochner `L_p` integral. -/
private theorem eLpNorm_restrict_eq_ofReal_rpow {V : Type*} [Fintype V]
    {s : Set (V → ℝ)} {p : ℝ} (hp : 1 ≤ p)
    {g : (V → ℝ) → ℝ} (hg_meas : AEStronglyMeasurable g (volume.restrict s))
    (hg_int : IntegrableOn (fun v => |g v| ^ p) s volume) :
    eLpNorm g (ENNReal.ofReal p) (volume.restrict s) =
      ENNReal.ofReal ((∫ v in s, |g v| ^ p) ^ (1 / p)) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hpE0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hpEtop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpE0 hpEtop hg_meas,
    ENNReal.toReal_ofReal hp0.le]
  have hl_eq : ∫⁻ v in s, ‖g v‖ₑ ^ p ∂volume =
      ENNReal.ofReal (∫ v in s, |g v| ^ p) := by
    rw [ofReal_integral_eq_lintegral_ofReal hg_int
      (Filter.Eventually.of_forall fun v => Real.rpow_nonneg (abs_nonneg _) p)]
    refine lintegral_congr fun v => ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
  have hint_nn : 0 ≤ ∫ v in s, |g v| ^ p :=
    setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun _ =>
      Real.rpow_nonneg (abs_nonneg _) _)
  rw [hl_eq, ENNReal.ofReal_rpow_of_nonneg hint_nn (by positivity)]

/-- Pointwise core of Lemma 3 (`lem:nearMargin`, Eq. (6), `main.tex:635-647`):
under the standing uniform measure `X.uniformMeasure` on a positive-volume box `X`, if
`X.uniformMeasure({v ∈ X | |f̃(v) - f(v)| ≤ λ}) ≥ 1 - ε`, then `‖f - β‖_p ≤ polyUpperBound`. -/
theorem near_margin_lp_bound_pointwise {V : Type*} [Fintype V] [Nonempty V]
    (X : ParameterDomain V) (hXpos : ∀ v, X.lower v < X.upper v)
    (f : (V → ℝ) → ℝ) (hf_meas : Measurable f)
    (hf_nonneg : ∀ v ∈ X.boxSet, 0 ≤ f v)
    {M : ℝ} (hf_le : ∀ v ∈ X.boxSet, f v ≤ M)
    {β p : ℝ} (hβ : 0 ≤ β) (hp : 1 ≤ p)
    (q : MvPolynomial V ℝ) {lam ε : ℝ} (hlam : 0 ≤ lam) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hgood : ENNReal.ofReal (1 - ε) ≤
      X.uniformMeasure {v ∈ X.boxSet | |MvPolynomial.eval v q - f v| ≤ lam}) :
    lpNormOn X p (fun v => f v - β) ≤ polyUpperBound X p q lam ε M β := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hvol_pos : 0 < X.volume := X.volume_pos hXpos
  have := X.isProbabilityMeasure_uniformMeasure hXpos
  have := X.nullSingletonClass_uniformMeasure
  have hq_meas : Measurable (fun v : V → ℝ => MvPolynomial.eval v q) :=
    (MvPolynomial.continuous_eval q).measurable
  let S : Set (V → ℝ) := {v ∈ X.boxSet | |MvPolynomial.eval v q - f v| ≤ lam}
  have hS_meas : MeasurableSet S := by
    change MeasurableSet (X.boxSet ∩ {v : V → ℝ | |MvPolynomial.eval v q - f v| ≤ lam})
    exact X.measurableSet_boxSet.inter
      (measurableSet_le (continuous_abs.measurable.comp (hq_meas.sub hf_meas)) measurable_const)
  -- Extract measurable `X₁ ⊆ S` with exact uniform measure `1 - ε` (using atomlessness of `P`).
  obtain ⟨X₁, hX₁_sub, hX₁_meas, hX₁_unif⟩ :=
    MeasureTheory.Measure.exists_subset_measure_eq_of_nullSingleton X.uniformMeasure hS_meas
      (measure_ne_top _ _) hgood
  have hX₁_box : X₁ ⊆ X.boxSet := fun v hv => (hX₁_sub hv).1
  let X₂ : Set (V → ℝ) := X.boxSet \ X₁
  have hX₂_meas : MeasurableSet X₂ := X.measurableSet_boxSet.diff hX₁_meas
  -- Compute exact Lebesgue volumes of `X₁` and `X₂`.
  have hvol_X₁ : (volume : Measure (V → ℝ)) X₁ = ENNReal.ofReal ((1 - ε) * X.volume) := by
    have hu := X.uniformMeasure_apply X₁
    rw [hX₁_unif, Set.inter_eq_left.mpr hX₁_box] at hu
    have hne0 : ENNReal.ofReal X.volume ≠ 0 := (ENNReal.ofReal_pos.mpr hvol_pos).ne'
    have hmul := congrArg (ENNReal.ofReal X.volume * ·) hu
    rw [← mul_assoc, ENNReal.mul_inv_cancel hne0 ENNReal.ofReal_ne_top, one_mul,
      ← ENNReal.ofReal_mul hvol_pos.le, mul_comm] at hmul
    exact hmul.symm
  have hvol_X₂ : (volume : Measure (V → ℝ)) X₂ = ENNReal.ofReal (ε * X.volume) := by
    have hunion : X₁ ∪ X₂ = X.boxSet := Set.union_sdiff_cancel hX₁_box
    have hadd : (volume : Measure (V → ℝ)) X₁ + volume X₂ = volume X.boxSet := by
      rw [← measure_union disjoint_sdiff_self_right hX₂_meas, hunion]
    rw [hvol_X₁, X.measure_boxSet_eq] at hadd
    have hsplit : ENNReal.ofReal X.volume =
        ENNReal.ofReal ((1 - ε) * X.volume) + ENNReal.ofReal (ε * X.volume) := by
      rw [← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr hε1) hvol_pos.le)
        (mul_nonneg hε0.le hvol_pos.le)]
      congr 1; ring
    rw [hsplit] at hadd
    exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).mp hadd
  -- Pointwise bound on `|f v - β| ^ p` over `X.boxSet`.
  let K : ℝ := max (|M - β| ^ p) (β ^ p)
  have hK_nn : 0 ≤ K := le_trans (Real.rpow_nonneg hβ p) (le_max_right _ _)
  have hfb_le_K : ∀ v ∈ X.boxSet, |f v - β| ^ p ≤ K := fun v hv => by
    have h0 := hf_nonneg v hv
    have hM := hf_le v hv
    by_cases hcmp : β ≤ f v
    · have habs : |f v - β| ≤ |M - β| := by
        rw [abs_of_nonneg (sub_nonneg.mpr hcmp), abs_of_nonneg (by linarith)]
        linarith
      exact le_trans (Real.rpow_le_rpow (abs_nonneg _) habs hp0.le) (le_max_left _ _)
    · have habs : |f v - β| ≤ β := by
        rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge hcmp))]
        linarith
      exact le_trans (Real.rpow_le_rpow (abs_nonneg _) habs hp0.le) (le_max_right _ _)
  have hbox_fin : (volume : Measure (V → ℝ)) X.boxSet ≠ ∞ := by
    rw [X.measure_boxSet_eq]; exact ENNReal.ofReal_ne_top
  have hfb_int : IntegrableOn (fun v => |f v - β| ^ p) X.boxSet volume := by
    have hmeas_fb : Measurable (fun v => |f v - β| ^ p) :=
      (continuous_abs.measurable.comp (hf_meas.sub measurable_const)).pow_const p
    refine MeasureTheory.Measure.integrableOn_of_bounded hbox_fin
      hmeas_fb.aestronglyMeasurable (M := K) ?_
    refine (ae_restrict_iff' X.measurableSet_boxSet).mpr
      (Filter.Eventually.of_forall fun v hv => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
    exact hfb_le_K v hv
  have hfb_int₁ : IntegrableOn (fun v => |f v - β| ^ p) X₁ volume := hfb_int.mono_set hX₁_box
  have hfb_int₂ : IntegrableOn (fun v => |f v - β| ^ p) X₂ volume :=
    hfb_int.mono_set Set.sdiff_subset
  -- Split `∫_X |f - β|^p = ∫_{X₁} |f - β|^p + ∫_{X₂} |f - β|^p`.
  have hint_split : ∫ v in X.boxSet, |f v - β| ^ p =
      (∫ v in X₁, |f v - β| ^ p) + ∫ v in X₂, |f v - β| ^ p := by
    rw [← Set.union_sdiff_cancel hX₁_box]
    exact setIntegral_union disjoint_sdiff_self_right hX₂_meas hfb_int₁ hfb_int₂
  -- Bound the `X₁` integral via Minkowski (`eLpNorm_add_le`).
  have hq_cont : Continuous (fun v : V → ℝ => |MvPolynomial.eval v q - β| ^ p) :=
    (((MvPolynomial.continuous_eval (p := q)).sub continuous_const).abs).rpow_const
      fun _ => Or.inr hp0.le
  have hq_int : IntegrableOn (fun v => |MvPolynomial.eval v q - β| ^ p) X.boxSet volume :=
    hq_cont.continuousOn.integrableOn_compact X.isCompact_boxSet
  have hdiff_int₁ : IntegrableOn (fun v => |f v - MvPolynomial.eval v q| ^ p) X₁ volume := by
    refine MeasureTheory.Measure.integrableOn_of_bounded
      (by rw [hvol_X₁]; exact ENNReal.ofReal_ne_top)
      (((continuous_abs.measurable.comp (hf_meas.sub hq_meas)).pow_const p).aestronglyMeasurable)
      (M := lam ^ p) ?_
    refine (ae_restrict_iff' hX₁_meas).mpr (Filter.Eventually.of_forall fun v hv => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
    have hle : |f v - MvPolynomial.eval v q| ≤ lam := by
      rw [abs_sub_comm]; exact (hX₁_sub hv).2
    exact Real.rpow_le_rpow (abs_nonneg _) hle hp0.le
  have hX₁_bound : ∫ v in X₁, |f v - β| ^ p ≤
      (lam * ((1 - ε) * X.volume) ^ (1 / p) +
        lpNormOn X p (fun v => MvPolynomial.eval v q - β)) ^ p := by
    let pE := ENNReal.ofReal p
    have hpE1 : 1 ≤ pE := by
      simpa [pE] using ENNReal.ofReal_le_ofReal hp
    have hfun_eq : (fun v => f v - β) =
        (fun v => f v - MvPolynomial.eval v q) + (fun v => MvPolynomial.eval v q - β) := by
      ext v; simp [Pi.add_apply]
    have hmink := MeasureTheory.eLpNorm_add_le
      (f := fun v => f v - MvPolynomial.eval v q)
      (g := fun v => MvPolynomial.eval v q - β)
      (p := pE) (μ := volume.restrict X₁) hpE1
    rw [← hfun_eq] at hmink
    -- Bound the first term `eLpNorm (f - q) pE (volume.restrict X₁)`.
    have hterm1 : eLpNorm (fun v => f v - MvPolynomial.eval v q) pE (volume.restrict X₁) ≤
        ENNReal.ofReal (lam * ((1 - ε) * X.volume) ^ (1 / p)) := by
      rw [show pE = ENNReal.ofReal p from rfl,
        eLpNorm_restrict_eq_ofReal_rpow (g := fun v => f v - MvPolynomial.eval v q) hp
          (hf_meas.sub hq_meas).aestronglyMeasurable hdiff_int₁]
      refine ENNReal.ofReal_le_ofReal ?_
      have hint_le : ∫ v in X₁, |f v - MvPolynomial.eval v q| ^ p ≤
          lam ^ p * ((1 - ε) * X.volume) := by
        have hconst : ∫ _ in X₁, (lam ^ p : ℝ) = lam ^ p * ((1 - ε) * X.volume) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, hvol_X₁,
            ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr hε1) hvol_pos.le), mul_comm]
        rw [← hconst]
        refine setIntegral_mono_on hdiff_int₁
          (integrableOn_const (by rw [hvol_X₁]; exact ENNReal.ofReal_ne_top))
          hX₁_meas fun v hv => ?_
        have hle : |f v - MvPolynomial.eval v q| ≤ lam := by
          rw [abs_sub_comm]; exact (hX₁_sub hv).2
        exact Real.rpow_le_rpow (abs_nonneg _) hle hp0.le
      calc
        (∫ v in X₁, |f v - MvPolynomial.eval v q| ^ p) ^ (1 / p)
          ≤ (lam ^ p * ((1 - ε) * X.volume)) ^ (1 / p) :=
              Real.rpow_le_rpow
                (setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun _ =>
                  Real.rpow_nonneg (abs_nonneg _) _))
                hint_le (by positivity)
        _ = (lam ^ p) ^ (1 / p) * ((1 - ε) * X.volume) ^ (1 / p) :=
              Real.mul_rpow (Real.rpow_nonneg hlam p)
                (mul_nonneg (sub_nonneg.mpr hε1) hvol_pos.le)
        _ = lam * ((1 - ε) * X.volume) ^ (1 / p) := by
              rw [← Real.rpow_mul hlam, mul_one_div_cancel hp0.ne', Real.rpow_one]
    -- Bound the second term by monotonicity `volume.restrict X₁ ≤ volume.restrict X.boxSet`.
    have hterm2 : eLpNorm (fun v => MvPolynomial.eval v q - β) pE (volume.restrict X₁) ≤
        ENNReal.ofReal (lpNormOn X p (fun v => MvPolynomial.eval v q - β)) := by
      have hmono := MeasureTheory.eLpNorm_mono_measure (p := pE)
        (μ := volume.restrict X.boxSet) (ν := volume.restrict X₁)
        (fun v => MvPolynomial.eval v q - β) (Measure.restrict_mono hX₁_box le_rfl)
      rw [show pE = ENNReal.ofReal p from rfl,
        eLpNorm_restrict_eq_ofReal_rpow (g := fun v => MvPolynomial.eval v q - β) hp
          (hq_meas.sub measurable_const).aestronglyMeasurable hq_int] at hmono
      exact hmono
    rw [show pE = ENNReal.ofReal p from rfl,
      eLpNorm_restrict_eq_ofReal_rpow (g := fun v => f v - β) hp
        (hf_meas.sub measurable_const).aestronglyMeasurable hfb_int₁] at hmink
    have hlp_nn : 0 ≤ lpNormOn X p (fun v => MvPolynomial.eval v q - β) :=
      Real.rpow_nonneg (setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun _ =>
        Real.rpow_nonneg (abs_nonneg _) _)) _
    have hcomb : ENNReal.ofReal ((∫ v in X₁, |f v - β| ^ p) ^ (1 / p)) ≤
        ENNReal.ofReal (lam * ((1 - ε) * X.volume) ^ (1 / p) +
          lpNormOn X p (fun v => MvPolynomial.eval v q - β)) := by
      rw [ENNReal.ofReal_add
        (mul_nonneg hlam (Real.rpow_nonneg (mul_nonneg (sub_nonneg.mpr hε1) hvol_pos.le) _))
        hlp_nn]
      exact le_trans hmink (add_le_add hterm1 hterm2)
    have hreal : (∫ v in X₁, |f v - β| ^ p) ^ (1 / p) ≤
        lam * ((1 - ε) * X.volume) ^ (1 / p) +
          lpNormOn X p (fun v => MvPolynomial.eval v q - β) := by
      have hnn : 0 ≤ lam * ((1 - ε) * X.volume) ^ (1 / p) +
          lpNormOn X p (fun v => MvPolynomial.eval v q - β) :=
        add_nonneg
          (mul_nonneg hlam (Real.rpow_nonneg (mul_nonneg (sub_nonneg.mpr hε1) hvol_pos.le) _))
          hlp_nn
      exact (ENNReal.ofReal_le_ofReal_iff hnn).mp hcomb
    have hint1_nn : 0 ≤ ∫ v in X₁, |f v - β| ^ p :=
      setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun _ =>
        Real.rpow_nonneg (abs_nonneg _) _)
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hint1_nn _) hreal hp0.le
    rwa [← Real.rpow_mul hint1_nn, one_div_mul_cancel hp0.ne', Real.rpow_one] at hpow
  -- Bound the `X₂` integral.
  have hX₂_bound : ∫ v in X₂, |f v - β| ^ p ≤ ε * X.volume * K := by
    have hconst : ∫ _ in X₂, (K : ℝ) = ε * X.volume * K := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, hvol_X₂,
        ENNReal.toReal_ofReal (mul_nonneg hε0.le hvol_pos.le)]
    rw [← hconst]
    refine setIntegral_mono_on hfb_int₂
      (integrableOn_const (by rw [hvol_X₂]; exact ENNReal.ofReal_ne_top))
      hX₂_meas fun v hv => hfb_le_K v hv.1
  -- Combine both bounds and take the `p`-th root.
  unfold lpNormOn polyUpperBound
  refine Real.rpow_le_rpow
    (setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun _ =>
      Real.rpow_nonneg (abs_nonneg _) _))
    ?_ (by positivity)
  rw [hint_split]
  exact add_le_add hX₁_bound hX₂_bound

/-- Lemma 3 (`lem:nearMargin`, Eq. (6), `main.tex:635-647`):
under the standing uniform measure `X.uniformMeasure` on a positive-volume parameter box `X`,
given an `(ε, η)`-PAC approximation `f̃` of a measurable function `f : X → [0, M]`, if
`polyUpperBound X p f̃ λ ε M β < ζ`, then `IsNearInLp X p f β ζ` (`‖f - β‖_p < ζ`) holds with
confidence at least `1 - η`. -/
theorem near_margin_lp_bound {V 𝒮 : Type*} [Fintype V] [Nonempty V] [MeasurableSpace 𝒮]
    (X : ParameterDomain V) (hXpos : ∀ v, X.lower v < X.upper v)
    (ℙ : Measure 𝒮)
    (f : (V → ℝ) → ℝ) (hf_meas : Measurable f)
    (hf_nonneg : ∀ v ∈ X.boxSet, 0 ≤ f v)
    {M : ℝ} (hf_le : ∀ v ∈ X.boxSet, f v ≤ M)
    {β p ζ : ℝ} (hβ : 0 ≤ β) (hp : 1 ≤ p)
    (fTilde : 𝒮 → MvPolynomial V ℝ) (lam : 𝒮 → ℝ) (ε η : ℝ)
    (hpac : IsPACApprox X X.uniformMeasure ℙ f fTilde lam ε η) :
    ENNReal.ofReal (1 - η) ≤
      ℙ {ω : 𝒮 | polyUpperBound X p (fTilde ω) (lam ω) ε M β < ζ →
        IsNearInLp X p f β ζ} := by
  refine le_trans hpac.2.2.2.2.2 (measure_mono fun ω hω hlt => ?_)
  exact lt_of_le_of_lt
    (near_margin_lp_bound_pointwise X hXpos f hf_meas hf_nonneg hf_le hβ hp (fTilde ω)
      (hpac.2.2.2.2.1 ω) hpac.1 hpac.2.1 hω)
    hlt

/-! ### Section 3.4.3: Expected Reward Thresholds (Definition 9, Eqs. (7)–(8), Lemma 4) -/

/-- The expectation of `f` on `X` with respect to `P` reaches reward level `ρ` iff
`∫_X f(v) dP(v) > ρ` (Definition 9, Eq. (7), `main.tex:676-683`). -/
@[expose] def ReachesRewardLevel {V : Type*} (X : ParameterDomain V) (P : Measure (V → ℝ))
    (f : (V → ℝ) → ℝ) (ρ : ℝ) : Prop :=
  ρ < ∫ v in X.boxSet, f v ∂P

/-- Maximum `max_{v ∈ X} (f̃(v) - λ)` of the shifted polynomial over the compact box `X`
(`main.tex:693`). -/
@[expose] noncomputable def polyMarginMax {V : Type*}
    (X : ParameterDomain V) (fTilde : MvPolynomial V ℝ) (lam : ℝ) : ℝ :=
  sSup ((fun v => MvPolynomial.eval v fTilde - lam) '' X.boxSet)

/-- `polyMarginMax X fTilde lam` is attained on `X.boxSet` and bounds `f̃(v) - λ` from above on
`X.boxSet`. -/
theorem isMaxOn_polyMarginMax {V : Type*}
    (X : ParameterDomain V) (fTilde : MvPolynomial V ℝ) (lam : ℝ) :
    ∃ v₀ ∈ X.boxSet,
      MvPolynomial.eval v₀ fTilde - lam = polyMarginMax X fTilde lam ∧
      ∀ v ∈ X.boxSet, MvPolynomial.eval v fTilde - lam ≤ polyMarginMax X fTilde lam := by
  have hcont : Continuous (fun v : V → ℝ => MvPolynomial.eval v fTilde - lam) :=
    (MvPolynomial.continuous_eval (p := fTilde)).sub continuous_const
  obtain ⟨v₀, hv₀, hmax⟩ := X.isCompact_boxSet.exists_isMaxOn X.boxSet_nonempty hcont.continuousOn
  have hbda : BddAbove ((fun v => MvPolynomial.eval v fTilde - lam) '' X.boxSet) :=
    ⟨MvPolynomial.eval v₀ fTilde - lam, by rintro _ ⟨v, hv, rfl⟩; exact hmax hv⟩
  have heq : MvPolynomial.eval v₀ fTilde - lam = polyMarginMax X fTilde lam := by
    apply le_antisymm
    · exact le_csSup hbda ⟨v₀, hv₀, rfl⟩
    · refine csSup_le (X.boxSet_nonempty.image _) ?_
      rintro _ ⟨v, hv, rfl⟩
      exact hmax hv
  exact ⟨v₀, hv₀, heq, fun v hv => heq ▸ hmax hv⟩

theorem polyMarginMax_const {V : Type*} (X : ParameterDomain V) (c lam : ℝ) :
    polyMarginMax X (MvPolynomial.C c) lam = c - lam := by
  obtain ⟨v₀, _, heq, _⟩ := isMaxOn_polyMarginMax X (MvPolynomial.C c) lam
  simpa [MvPolynomial.eval_C] using heq.symm

/-- Pointwise core of the repaired Lemma 4 (`lem:RewardModel`, `main.tex:686-696`):
removing the spurious Lebesgue volume factor `|X|` from Eq. (8) gives the sharp probability-measure
lower bound valid for every probability measure `P` supported on `X`, every `ε ∈ (0, 1]`, and
every sign of `max_{v ∈ X} (f̃(v) - λ)`. -/
theorem reward_model_lower_bound_pointwise {V : Type*} [Countable V]
    (X : ParameterDomain V) (P : Measure (V → ℝ)) [IsProbabilityMeasure P]
    (hP_supp : P X.boxSetᶜ = 0)
    (f : (V → ℝ) → ℝ) (hf_int : IntegrableOn f X.boxSet P)
    (hf_nonneg : ∀ v ∈ X.boxSet, 0 ≤ f v)
    (q : MvPolynomial V ℝ) (lam : ℝ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hgood : ENNReal.ofReal (1 - ε) ≤ P {v ∈ X.boxSet | |MvPolynomial.eval v q - f v| ≤ lam}) :
    (∫ v in X.boxSet, (MvPolynomial.eval v q - lam) ∂P) - ε * polyMarginMax X q lam ≤
      ∫ v in X.boxSet, f v ∂P := by
  have hP_box : P X.boxSet = 1 := by
    have h := measure_add_measure_compl (μ := P) X.measurableSet_boxSet
    rw [hP_supp, add_zero, measure_univ] at h
    exact h
  have hq_cont : Continuous (fun v : V → ℝ => MvPolynomial.eval v q - lam) :=
    (MvPolynomial.continuous_eval (p := q)).sub continuous_const
  obtain ⟨_, _, _, hmax_le⟩ := isMaxOn_polyMarginMax X q lam
  have hq_int : IntegrableOn (fun v => MvPolynomial.eval v q - lam) X.boxSet P :=
    hq_cont.continuousOn.integrableOn_compact X.isCompact_boxSet
  by_cases hM_nn : 0 ≤ polyMarginMax X q lam
  · have hres_eq : P.restrict X.boxSet = P :=
      Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hP_supp)
    let g : (V → ℝ) → ℝ := hf_int.aestronglyMeasurable.mk f
    have hg_meas : Measurable g := hf_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hfg_ae : f =ᵐ[P] g := by
      have h := hf_int.aestronglyMeasurable.ae_eq_mk
      rw [← hres_eq]
      exact h
    have hq_meas : Measurable (fun v : V → ℝ => MvPolynomial.eval v q) :=
      (MvPolynomial.continuous_eval q).measurable
    let X₁ : Set (V → ℝ) := {v ∈ X.boxSet | |MvPolynomial.eval v q - g v| ≤ lam}
    let X₂ : Set (V → ℝ) := X.boxSet \ X₁
    have hX₁_sub : X₁ ⊆ X.boxSet := fun _ h => h.1
    have hX₁_meas : MeasurableSet X₁ := by
      change MeasurableSet (X.boxSet ∩ {v : V → ℝ | |MvPolynomial.eval v q - g v| ≤ lam})
      exact X.measurableSet_boxSet.inter
        (measurableSet_le (continuous_abs.measurable.comp (hq_meas.sub hg_meas)) measurable_const)
    have hX₂_meas : MeasurableSet X₂ := X.measurableSet_boxSet.diff hX₁_meas
    have hX₁_ae : X₁ =ᵐ[P] {v ∈ X.boxSet | |MvPolynomial.eval v q - f v| ≤ lam} := by
      filter_upwards [hfg_ae] with v hv
      simp only [X₁, Set.mem_ofPred_eq, hv]
    have hP_X₁ : ENNReal.ofReal (1 - ε) ≤ P X₁ := by
      rwa [measure_congr hX₁_ae]
    have hP_add : P X₁ + P X₂ = 1 := by
      rw [← measure_union disjoint_sdiff_self_right hX₂_meas, Set.union_sdiff_cancel hX₁_sub,
        hP_box]
    have hP_X₂_le : P X₂ ≤ ENNReal.ofReal ε := by
      have h1 : ENNReal.ofReal (1 - ε) + P X₂ ≤ ENNReal.ofReal (1 - ε) + ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (sub_nonneg.mpr hε1) hε0.le, sub_add_cancel, ENNReal.ofReal_one,
          ← hP_add]
        exact add_le_add hP_X₁ le_rfl
      exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp h1
    have hP_X₂_real : (P X₂).toReal ≤ ε :=
      ENNReal.toReal_le_of_le_ofReal hε0.le hP_X₂_le
    have hq_int₁ : IntegrableOn (fun v => MvPolynomial.eval v q - lam) X₁ P :=
      hq_int.mono_set hX₁_sub
    have hq_int₂ : IntegrableOn (fun v => MvPolynomial.eval v q - lam) X₂ P :=
      hq_int.mono_set Set.sdiff_subset
    have hf_int₁ : IntegrableOn f X₁ P := hf_int.mono_set hX₁_sub
    have hf_int₂ : IntegrableOn f X₂ P := hf_int.mono_set Set.sdiff_subset
    have hg_int₁ : IntegrableOn g X₁ P :=
      hf_int₁.congr_fun_ae (ae_restrict_of_ae hfg_ae)
    have hq_split : ∫ v in X.boxSet, (MvPolynomial.eval v q - lam) ∂P =
        (∫ v in X₁, (MvPolynomial.eval v q - lam) ∂P) +
          ∫ v in X₂, (MvPolynomial.eval v q - lam) ∂P := by
      rw [← Set.union_sdiff_cancel hX₁_sub]
      exact setIntegral_union disjoint_sdiff_self_right hX₂_meas hq_int₁ hq_int₂
    have hf_split : ∫ v in X.boxSet, f v ∂P =
        (∫ v in X₁, f v ∂P) + ∫ v in X₂, f v ∂P := by
      rw [← Set.union_sdiff_cancel hX₁_sub]
      exact setIntegral_union disjoint_sdiff_self_right hX₂_meas hf_int₁ hf_int₂
    have h1 : ∫ v in X₁, (MvPolynomial.eval v q - lam) ∂P ≤ ∫ v in X₁, f v ∂P := by
      have hle_g : ∫ v in X₁, (MvPolynomial.eval v q - lam) ∂P ≤ ∫ v in X₁, g v ∂P :=
        setIntegral_mono_on hq_int₁ hg_int₁ hX₁_meas fun v hv => by
          have habs := (abs_le.mp hv.2).2
          linarith
      have heq_fg : ∫ v in X₁, f v ∂P = ∫ v in X₁, g v ∂P :=
        setIntegral_congr_ae hX₁_meas (hfg_ae.mono fun v hv _ => hv)
      linarith
    have h2 : 0 ≤ ∫ v in X₂, f v ∂P :=
      setIntegral_nonneg hX₂_meas fun v hv => hf_nonneg v hv.1
    have h3 : ∫ v in X₂, (MvPolynomial.eval v q - lam) ∂P ≤ ε * polyMarginMax X q lam := by
      have hconst : ∫ _ in X₂, (polyMarginMax X q lam) ∂P =
          (P X₂).toReal * polyMarginMax X q lam := by
        rw [setIntegral_const, smul_eq_mul, Measure.real]
      have hle_c : ∫ v in X₂, (MvPolynomial.eval v q - lam) ∂P ≤
          (P X₂).toReal * polyMarginMax X q lam := by
        rw [← hconst]
        exact setIntegral_mono_on hq_int₂ (integrableOn_const (measure_ne_top P X₂)) hX₂_meas
          fun v hv => hmax_le v hv.1
      exact le_trans hle_c (mul_le_mul_of_nonneg_right hP_X₂_real hM_nn)
    linarith
  · -- When `M_X < 0`, `∫_X (f̃ - λ) dP ≤ M_X`, giving `(1 - ε) M_X ≤ 0 ≤ ∫_X f dP`.
    have hleM : ∫ v in X.boxSet, (MvPolynomial.eval v q - lam) ∂P ≤ polyMarginMax X q lam := by
      have hconst : ∫ _ in X.boxSet, (polyMarginMax X q lam) ∂P = polyMarginMax X q lam := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, hP_box, ENNReal.toReal_one, one_mul]
      rw [← hconst]
      exact setIntegral_mono_on hq_int
        (integrableOn_const (by rw [hP_box]; exact ENNReal.one_ne_top))
        X.measurableSet_boxSet hmax_le
    have hfn : 0 ≤ ∫ v in X.boxSet, f v ∂P :=
      setIntegral_nonneg X.measurableSet_boxSet hf_nonneg
    have hneg : (1 - ε) * polyMarginMax X q lam ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hε1) (le_of_not_ge hM_nn)
    linarith

/-- Repaired Lemma 4 (`lem:RewardModel`, `main.tex:686-696`):
removing the spurious Lebesgue volume factor `|X|` from Eq. (8), if `f̃` is an `(ε, η)`-PAC
approximation of an integrable nonnegative function `f : X → ℝ≥0` under a probability measure
`P` supported on `X`, then
`∫_X (f̃(v) - λ) dP(v) - ε · max_{v ∈ X} (f̃(v) - λ) > ρ → ReachesRewardLevel X P f ρ`
holds with confidence at least `1 - η`. -/
theorem reward_model_lower_bound {V 𝒮 : Type*} [Countable V] [MeasurableSpace 𝒮]
    (X : ParameterDomain V) (P : Measure (V → ℝ)) [IsProbabilityMeasure P]
    (hP_supp : P X.boxSetᶜ = 0) (ℙ : Measure 𝒮)
    (f : (V → ℝ) → ℝ) (hf_int : IntegrableOn f X.boxSet P)
    (hf_nonneg : ∀ v ∈ X.boxSet, 0 ≤ f v)
    (fTilde : 𝒮 → MvPolynomial V ℝ) (lam : 𝒮 → ℝ) (ε η ρ : ℝ)
    (hpac : IsPACApprox X P ℙ f fTilde lam ε η) :
    ENNReal.ofReal (1 - η) ≤
      ℙ {ω : 𝒮 |
        ρ < (∫ v in X.boxSet, (MvPolynomial.eval v (fTilde ω) - lam ω) ∂P) -
            ε * polyMarginMax X (fTilde ω) (lam ω) →
          ReachesRewardLevel X P f ρ} := by
  refine le_trans hpac.2.2.2.2.2 (measure_mono fun ω hω hlt => ?_)
  exact lt_of_lt_of_le hlt
    (reward_model_lower_bound_pointwise X P hP_supp f hf_int hf_nonneg (fTilde ω) (lam ω)
      hpac.1 hpac.2.1 hω)

/-- Unit-volume specialization of Lemma 4 (`main.tex:693`): when `|X| = 1`, literal Eq. (8)
coincides with the sharp repaired bound and holds with confidence `1 - η`. -/
theorem reward_model_literal_of_volume_one {V 𝒮 : Type*} [Fintype V] [MeasurableSpace 𝒮]
    (X : ParameterDomain V) (hvol : X.volume = 1)
    (P : Measure (V → ℝ)) [IsProbabilityMeasure P] (hP_supp : P X.boxSetᶜ = 0) (ℙ : Measure 𝒮)
    (f : (V → ℝ) → ℝ) (hf_int : IntegrableOn f X.boxSet P)
    (hf_nonneg : ∀ v ∈ X.boxSet, 0 ≤ f v)
    (fTilde : 𝒮 → MvPolynomial V ℝ) (lam : 𝒮 → ℝ) (ε η ρ : ℝ)
    (hpac : IsPACApprox X P ℙ f fTilde lam ε η) :
    ENNReal.ofReal (1 - η) ≤
      ℙ {ω : 𝒮 |
        ρ < (∫ v in X.boxSet, (MvPolynomial.eval v (fTilde ω) - lam ω) ∂P) -
            ε * X.volume * polyMarginMax X (fTilde ω) (lam ω) →
          ReachesRewardLevel X P f ρ} := by
  simpa [hvol] using reward_model_lower_bound X P hP_supp ℙ f hf_int hf_nonneg fTilde lam ε η ρ hpac

/-- Counterexample 1 to literal Eq. (8) of Lemma 4 (`main.tex:693`) for `|X| < 1` and
`max_{v ∈ X} (f̃(v) - λ) > 0`:
on `X = [0, 1/10]` (`|X| = 1/10`) with uniform distribution `P`, `f(v) = 1 - 100 v₀²` (a
nonnegative polynomial on `X` taking values in `[0, 1]`), `f̃ ≡ 1`, `λ = 1/4`, `ε = 1/2`, `η = 1/2`,
`ρ = 7/10`, all standing hypotheses of Definition 9 and Lemma 4 hold, and literal Eq. (8) holds
strictly (`57/80 > 7/10`), yet `∫_X f dP = 2/3 < 7/10`, so `ReachesRewardLevel X P f ρ` fails
deterministically. -/
theorem reward_model_literal_counterexample_small_vol :
    ∃ (X : ParameterDomain (Fin 1)) (f : (Fin 1 → ℝ) → ℝ)
      (fTilde : Unit → MvPolynomial (Fin 1) ℝ) (lam : Unit → ℝ) (ε η ρ : ℝ),
      (∀ v, X.lower v < X.upper v) ∧
      η < 1 ∧ 0 ≤ ρ ∧
      (∀ v ∈ X.boxSet, 0 ≤ f v) ∧
      IntegrableOn f X.boxSet X.uniformMeasure ∧
      IsPACApprox X X.uniformMeasure (Measure.dirac ()) f fTilde lam ε η ∧
      (∀ ω : Unit,
        ρ < (∫ v in X.boxSet, (MvPolynomial.eval v (fTilde ω) - lam ω) ∂X.uniformMeasure) -
          ε * X.volume * polyMarginMax X (fTilde ω) (lam ω)) ∧
      ¬ ReachesRewardLevel X X.uniformMeasure f ρ := by
  let X : ParameterDomain (Fin 1) :=
    { lower := fun _ => 0, upper := fun _ => 1 / 10, lower_le_upper := fun _ => by norm_num }
  let f : (Fin 1 → ℝ) → ℝ := fun v => 1 - 100 * (v 0) ^ 2
  let fTilde : Unit → MvPolynomial (Fin 1) ℝ := fun _ => MvPolynomial.C 1
  let lam : Unit → ℝ := fun _ => 1 / 4
  have hXpos : ∀ v : Fin 1, X.lower v < X.upper v := fun _ => by
    change (0 : ℝ) < 1 / 10; norm_num
  have hvol : X.volume = 1 / 10 := by
    simp [ParameterDomain.volume_eq_prod, X]
  have := X.isProbabilityMeasure_uniformMeasure hXpos
  have hf_nn : ∀ v ∈ X.boxSet, 0 ≤ f v := fun v hv => by
    have h0 := (X.mem_boxSet_iff v).mp hv 0
    change 0 ≤ v 0 ∧ v 0 ≤ 1 / 10 at h0
    dsimp only [f]
    nlinarith [h0.1, h0.2]
  have hf_cont : Continuous f := by unfold f; fun_prop
  have hf_int : IntegrableOn f X.boxSet X.uniformMeasure :=
    hf_cont.continuousOn.integrableOn_compact X.isCompact_boxSet
  have hP_box : X.uniformMeasure X.boxSet = 1 := by
    have h := measure_add_measure_compl (μ := X.uniformMeasure) X.measurableSet_boxSet
    rw [X.uniformMeasure_boxSet_compl, add_zero, measure_univ] at h
    exact h
  -- Compute `X.uniformMeasure {v ∈ X.boxSet | |1 - f v| ≤ 1/4} ≥ 1/2`.
  have hgood : ENNReal.ofReal (1 - (1 / 2 : ℝ)) ≤
      X.uniformMeasure {v ∈ X.boxSet | |MvPolynomial.eval v (fTilde ()) - f v| ≤ lam ()} := by
    let subBox : Set (Fin 1 → ℝ) := Set.univ.pi fun _ : Fin 1 => Set.Icc (0 : ℝ) (1 / 20)
    have hsub : subBox ⊆ {v ∈ X.boxSet | |MvPolynomial.eval v (fTilde ()) - f v| ≤ lam ()} := by
      intro v hv
      have hv0 : 0 ≤ v 0 ∧ v 0 ≤ 1 / 20 := by
        simpa [subBox, Set.mem_univ_pi] using hv 0
      refine ⟨(X.mem_boxSet_iff v).mpr fun i => by
        rw [Subsingleton.elim i 0]
        change 0 ≤ v 0 ∧ v 0 ≤ 1 / 10
        exact ⟨hv0.1, by linarith [hv0.2]⟩, ?_⟩
      simp only [fTilde, lam, f, MvPolynomial.eval_C]
      have hsq : 100 * (v 0) ^ 2 ≤ 1 / 4 := by nlinarith [hv0.1, hv0.2]
      have hnn : 0 ≤ 100 * (v 0) ^ 2 := by positivity
      have heq : 1 - (1 - 100 * (v 0) ^ 2) = 100 * (v 0) ^ 2 := by ring
      rw [heq, abs_of_nonneg hnn]
      exact hsq
    have hmeas_sub : X.uniformMeasure subBox = ENNReal.ofReal (1 / 2) := by
      have hinter : subBox ∩ X.boxSet = subBox := Set.inter_eq_left.mpr fun v hv =>
        (X.mem_boxSet_iff v).mpr fun i => by
          have hi : 0 ≤ v i ∧ v i ≤ 1 / 20 := by simpa [subBox] using hv i (Set.mem_univ i)
          change 0 ≤ v i ∧ v i ≤ 1 / 10
          exact ⟨hi.1, by linarith [hi.2]⟩
      rw [X.uniformMeasure_apply, hinter, hvol]
      have hvol_sub : (volume : Measure (Fin 1 → ℝ)) subBox = ENNReal.ofReal (1 / 20) := by
        dsimp only [subBox]
        rw [MeasureTheory.volume_pi_pi]
        simp [Real.volume_Icc]
      rw [hvol_sub, ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 1 / 10),
        ← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [h12, ← hmeas_sub]
    exact measure_mono hsub
  have hpac : IsPACApprox X X.uniformMeasure (Measure.dirac ()) f fTilde lam (1 / 2) (1 / 2) := by
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, fun _ => by norm_num, ?_⟩
    rw [Measure.dirac_apply' _ (MeasurableSet.of_discrete)]
    have hmem : () ∈ {ω : Unit | ENNReal.ofReal (1 - (1 / 2 : ℝ)) ≤
        X.uniformMeasure {v ∈ X.boxSet | |MvPolynomial.eval v (fTilde ω) - f v| ≤ lam ω}} := hgood
    rw [Set.indicator_of_mem hmem]
    exact ENNReal.ofReal_le_one.mpr (by norm_num)
  -- Literal Eq. (8) LHS equals `3/4 - (1/2) * (1/10) * (3/4) = 57/80 > 7/10`.
  have hlit : ∀ ω : Unit, (7 / 10 : ℝ) <
      (∫ v in X.boxSet, (MvPolynomial.eval v (fTilde ω) - lam ω) ∂X.uniformMeasure) -
        (1 / 2 : ℝ) * X.volume * polyMarginMax X (fTilde ω) (lam ω) := fun ω => by
    have hconst : ∫ v in X.boxSet, (MvPolynomial.eval v (fTilde ω) - lam ω) ∂X.uniformMeasure =
        (3 / 4 : ℝ) := by
      have heq : (fun v : Fin 1 → ℝ => MvPolynomial.eval v (fTilde ω) - lam ω) =
          fun _ => (3 / 4 : ℝ) := by
        ext v; simp [fTilde, lam]; norm_num
      rw [heq, setIntegral_const, smul_eq_mul, Measure.real, hP_box, ENNReal.toReal_one, one_mul]
    rw [hconst, hvol, polyMarginMax_const]
    norm_num [lam]
  -- Compute exact expectation `∫_X f dP = 2/3 < 7/10`.
  have hint_eq : ∫ v in X.boxSet, f v ∂X.uniformMeasure = 2 / 3 := by
    have hsmul : ∫ v in X.boxSet, f v ∂X.uniformMeasure =
        (1 / 10 : ℝ)⁻¹ * ∫ v in X.boxSet, f v ∂volume := by
      rw [X.setIntegral_uniformMeasure, hvol]
    rw [hsmul]
    let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
    have hmp : MeasurePreserving e (volume : Measure (Fin 1 → ℝ)) volume :=
      MeasureTheory.measurePreserving_funUnique (volume : Measure ℝ) (Fin 1)
    have hbox_pre : X.boxSet = e ⁻¹' Set.Icc (0 : ℝ) (1 / 10) := by
      ext v
      simp only [X.mem_boxSet_iff, Set.mem_preimage, Set.mem_Icc, e, MeasurableEquiv.funUnique]
      exact ⟨fun h => h 0, fun h i => by rw [Subsingleton.elim i 0]; exact h⟩
    have hf_comp : f = (fun t : ℝ => 1 - 100 * t ^ 2) ∘ e := by
      ext v
      simp [f, e, MeasurableEquiv.funUnique]
    have hvol_int : ∫ v in X.boxSet, f v ∂volume =
        ∫ t in Set.Icc (0 : ℝ) (1 / 10), (1 - 100 * t ^ 2) := by
      rw [hbox_pre, hf_comp, ← hmp.setIntegral_preimage_emb e.measurableEmbedding]
      rfl
    rw [hvol_int, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 10)]
    have hcalc : ∫ t in (0 : ℝ)..(1 / 10 : ℝ), (1 - 100 * t ^ 2) = 1 / 15 := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const
        (((continuous_pow 2).const_mul (100 : ℝ)).intervalIntegrable _ _),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_pow]
      norm_num
    rw [hcalc]
    norm_num
  refine ⟨X, f, fTilde, lam, 1 / 2, 1 / 2, 7 / 10, hXpos, by norm_num, by norm_num, hf_nn, hf_int,
    hpac, hlit, ?_⟩
  simp only [ReachesRewardLevel, hint_eq]
  norm_num

/-- Counterexample 2 to literal Eq. (8) of Lemma 4 (`main.tex:693`) for `|X| > 1` and
`max_{v ∈ X} (f̃(v) - λ) < 0`:
on `X = [0, 10]` (`|X| = 10`) with uniform distribution `P`, `f ≡ 0`, `f̃ ≡ 0`, `λ = 1`,
`ε = 1/2`, `η = 1/2`, `ρ = 1`, literal Eq. (8) gives `-1 - (1/2) * 10 * (-1) = 4 > 1`, yet
`∫_X f dP = 0 ≯ 1`. -/
theorem reward_model_literal_counterexample_large_vol :
    ∃ (X : ParameterDomain (Fin 1)) (f : (Fin 1 → ℝ) → ℝ)
      (fTilde : Unit → MvPolynomial (Fin 1) ℝ) (lam : Unit → ℝ) (ε η ρ : ℝ),
      (∀ v, X.lower v < X.upper v) ∧
      η < 1 ∧ 0 ≤ ρ ∧
      (∀ v ∈ X.boxSet, 0 ≤ f v) ∧
      IntegrableOn f X.boxSet X.uniformMeasure ∧
      IsPACApprox X X.uniformMeasure (Measure.dirac ()) f fTilde lam ε η ∧
      (∀ ω : Unit,
        ρ < (∫ v in X.boxSet, (MvPolynomial.eval v (fTilde ω) - lam ω) ∂X.uniformMeasure) -
          ε * X.volume * polyMarginMax X (fTilde ω) (lam ω)) ∧
      ¬ ReachesRewardLevel X X.uniformMeasure f ρ := by
  let X : ParameterDomain (Fin 1) :=
    { lower := fun _ => 0, upper := fun _ => 10, lower_le_upper := fun _ => by norm_num }
  let f : (Fin 1 → ℝ) → ℝ := fun _ => 0
  let fTilde : Unit → MvPolynomial (Fin 1) ℝ := fun _ => MvPolynomial.C 0
  let lam : Unit → ℝ := fun _ => 1
  have hXpos : ∀ v : Fin 1, X.lower v < X.upper v := fun _ => by
    change (0 : ℝ) < 10; norm_num
  have hvol : X.volume = 10 := by simp [ParameterDomain.volume_eq_prod, X]
  have := X.isProbabilityMeasure_uniformMeasure hXpos
  have hP_box : X.uniformMeasure X.boxSet = 1 := by
    have h := measure_add_measure_compl (μ := X.uniformMeasure) X.measurableSet_boxSet
    rw [X.uniformMeasure_boxSet_compl, add_zero, measure_univ] at h
    exact h
  have hpac : IsPACApprox X X.uniformMeasure (Measure.dirac ()) f fTilde lam (1 / 2) (1 / 2) := by
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, fun _ => by norm_num, ?_⟩
    rw [Measure.dirac_apply' _ MeasurableSet.of_discrete]
    have hmem : () ∈ {ω : Unit | ENNReal.ofReal (1 - (1 / 2 : ℝ)) ≤
        X.uniformMeasure {v ∈ X.boxSet | |MvPolynomial.eval v (fTilde ω) - f v| ≤ lam ω}} := by
      dsimp only [Set.mem_ofPred_eq]
      have heq : {v ∈ X.boxSet | |MvPolynomial.eval v (fTilde ()) - f v| ≤ lam ()} = X.boxSet := by
        ext v; simp [fTilde, f, lam]
      rw [heq, hP_box]
      exact ENNReal.ofReal_le_one.mpr (by norm_num)
    rw [Set.indicator_of_mem hmem]
    exact ENNReal.ofReal_le_one.mpr (by norm_num)
  have hlit : ∀ ω : Unit, (1 : ℝ) <
      (∫ v in X.boxSet, (MvPolynomial.eval v (fTilde ω) - lam ω) ∂X.uniformMeasure) -
        (1 / 2 : ℝ) * X.volume * polyMarginMax X (fTilde ω) (lam ω) := fun ω => by
    have hconst : ∫ v in X.boxSet, (MvPolynomial.eval v (fTilde ω) - lam ω) ∂X.uniformMeasure =
        (-1 : ℝ) := by
      have heq : (fun v : Fin 1 → ℝ => MvPolynomial.eval v (fTilde ω) - lam ω) =
          fun _ => (-1 : ℝ) := by
        ext v; simp [fTilde, lam]
      rw [heq, setIntegral_const, smul_eq_mul, Measure.real, hP_box, ENNReal.toReal_one, one_mul]
    rw [hconst, hvol, polyMarginMax_const]
    norm_num [lam]
  refine ⟨X, f, fTilde, lam, 1 / 2, 1 / 2, 1, hXpos, by norm_num, by norm_num,
    fun _ _ => le_rfl, integrableOn_zero, hpac, hlit, ?_⟩
  simp [ReachesRewardLevel, f]

/-- Direct disproof of the literal Eq. (8) statement of Lemma 4 (`main.tex:686-696`) even when
restricted to positive-volume boxes `X`, the standing uniform distribution `X.uniformMeasure`,
nonnegative integrable functions `f`, and nonnegative thresholds `ρ`. -/
theorem not_reward_model_literal :
    ¬ (∀ (X : ParameterDomain (Fin 1)) (_ : ∀ v, X.lower v < X.upper v)
        (f : (Fin 1 → ℝ) → ℝ) (_ : ∀ v ∈ X.boxSet, 0 ≤ f v)
        (_ : IntegrableOn f X.boxSet X.uniformMeasure)
        (fTilde : Unit → MvPolynomial (Fin 1) ℝ) (lam : Unit → ℝ) (ε η ρ : ℝ),
        0 ≤ ρ →
        IsPACApprox X X.uniformMeasure (Measure.dirac ()) f fTilde lam ε η →
        ENNReal.ofReal (1 - η) ≤
          (Measure.dirac ()) {ω : Unit |
            ρ < (∫ v in X.boxSet, (MvPolynomial.eval v (fTilde ω) - lam ω) ∂X.uniformMeasure) -
                ε * X.volume * polyMarginMax X (fTilde ω) (lam ω) →
              ReachesRewardLevel X X.uniformMeasure f ρ}) := by
  intro hAll
  obtain ⟨X, f, fTilde, lam, ε, η, ρ, hXpos, hηlt, hρnn, hf_nn, hf_int, hpac, hlit, hnot⟩ :=
    reward_model_literal_counterexample_small_vol
  have hbound := hAll X hXpos f hf_nn hf_int fTilde lam ε η ρ hρnn hpac
  have hempty : {ω : Unit |
      ρ < (∫ v in X.boxSet, (MvPolynomial.eval v (fTilde ω) - lam ω) ∂X.uniformMeasure) -
          ε * X.volume * polyMarginMax X (fTilde ω) (lam ω) →
        ReachesRewardLevel X X.uniformMeasure f ρ} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_imp]
    exact ⟨hlit ω, hnot⟩
  rw [hempty, measure_empty] at hbound
  have h1m : (1 : ℝ) - η ≤ 0 := ENNReal.ofReal_eq_zero.mp (nonpos_iff_eq_zero.mp hbound)
  linarith

end Papers.arxiv_2304_08330

