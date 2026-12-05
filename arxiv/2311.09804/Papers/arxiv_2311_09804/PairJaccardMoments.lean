module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qunqiang Feng, Shuai Guo, Zhishui Hu,
   "Average Jaccard index of random graphs", arXiv:2311.09804, https://arxiv.org/abs/2311.09804,
   DOI: https://doi.org/10.1017/jpr.2023.112. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.Filter.Defs
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2311_09804.Basic
public import Papers.arxiv_2311_09804.InverseMoments

import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Basic
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.DegreeExtremum
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Combinatorics.SimpleGraph.Measurable
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Moments.Chebyshev

/-!
# Moments and Law-of-Large-Numbers Convergence of the Pairwise Jaccard Index

This module formalizes the exact support-conditioning decomposition, conditional expectation and
variance, exact unconditional mean and variance, and convergence in probability of the pairwise
Jaccard index $J_{ij}^{(n)}$ in the Erdős–Rényi random graph $G(\mathrm{Fin}\; n, p)$, proved in
standard Lean axioms.

## Main declarations

- **Conditional parameter and union-support decomposition**: `pCond` ($p / (2 - p)$),
  `unionSupport`
  ($U_{ij}(G) = \{k \ne i, j : G.\mathrm{Adj}\; i\; k \lor G.\mathrm{Adj}\; j\; k\}$),
  `binomialRandom_zero`, `pairUnionCount_eq_zero_ae_binomialRandom_zero`,
  `binomialRandom_real_unionSupport_eq`, `cond_real_commonAdj_given_unionAdj`,
  `hasLaw_commonAdj_pi_cond_unionSupport`, `iIndepFun_commonAdj_cond_unionSupport`, and
  `hasLaw_pairCommonCount_cond_unionSupport`.
- **Joint and union-count conditioned laws**: `integral_pairCommonCount_pairUnionCount`,
  `binomialRandom_real_pairCommonCount_and_pairUnionCount`,
  `hasLaw_pairCommonCount_cond_pairUnionCount`, `integral_pairCommonCount_cond_pairUnionCount`,
  `variance_pairCommonCount_cond_pairUnionCount`, and
  `integral_pairJaccardIndex_cond_pairUnionCount`.
- **Unconditional mean and variance of $J_{ij}^{(n)}$**: `integral_pairJaccardIndex`,
  `integral_sq_pairJaccardIndex_sub_eq`, and `variance_pairJaccardIndex_eq`.
- **Proposition 1**: `proposition1_expectation`, `inv_moment_pUnion_asymptotic`,
  `proposition1_variance_asymptotic`, and `proposition1_tendstoInProbability`.

## Source correspondence

`main.tex` (Section 2.1):
- Single-slot and support-conditioned binomial laws: `cond_real_commonAdj_given_unionAdj`,
  `hasLaw_commonAdj_pi_cond_unionSupport`, `iIndepFun_commonAdj_cond_unionSupport`,
  `hasLaw_pairCommonCount_cond_pairUnionCount`.
- Eqs. `(3)`, `(4)`, and
  `(5)`: `integral_pairCommonCount_cond_pairUnionCount`,
  `variance_pairCommonCount_cond_pairUnionCount`, `integral_pairJaccardIndex_cond_pairUnionCount`.
- Eq. `(7)`: `inv_moment_pUnion_asymptotic`.
- Eq. `(6)`: `variance_pairJaccardIndex_eq`.
- Proposition 1: `proposition1_expectation`,
  `proposition1_variance_asymptotic`, `proposition1_tendstoInProbability`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_09804

open Asymptotics Filter MeasureTheory Measure ProbabilityTheory SimpleGraph unitInterval
open scoped ENNReal Finset ProbabilityTheory SimpleGraph Topology

/-! ### 1. Conditional probability parameter and union support -/

section SupportParameter

/-- The conditional common-neighbor probability $p / (2 - p)$ given union adjacency, valued in
`unitInterval`. -/
noncomputable def pCond (p : unitInterval) : unitInterval :=
  ⟨(p : ℝ) / (2 - (p : ℝ)),
    div_nonneg p.2.1 (by linarith [p.2.2]),
    (div_le_one (by linarith [p.2.2])).2 (by linarith [p.2.2])⟩

theorem pCond_def (p : unitInterval) :
    (pCond p : ℝ) = (p : ℝ) / (2 - (p : ℝ)) := rfl

@[simp, grind =]
theorem coe_pCond (p : unitInterval) :
    ((pCond p : unitInterval) : ℝ) = (p : ℝ) / (2 - (p : ℝ)) := rfl

theorem one_sub_coe_pCond (p : unitInterval) :
    1 - ((pCond p : unitInterval) : ℝ) = 2 * (1 - (p : ℝ)) / (2 - (p : ℝ)) := by
  have hp2 : 2 - (p : ℝ) ≠ 0 := by linarith [p.2.2]
  rw [coe_pCond]
  field_simp [hp2]
  ring

theorem coe_pUnion_mul_coe_pCond (p : unitInterval) :
    (pUnion p : ℝ) * (pCond p : ℝ) = (p : ℝ) ^ 2 := by
  have hp2 : 2 - (p : ℝ) ≠ 0 := by linarith [p.2.2]
  rw [coe_pUnion, coe_pCond]
  field_simp [hp2]

theorem coe_pUnion_mul_one_sub_coe_pCond (p : unitInterval) :
    (pUnion p : ℝ) * (1 - (pCond p : ℝ)) = 2 * (p : ℝ) * (1 - (p : ℝ)) := by
  have hp2 : 2 - (p : ℝ) ≠ 0 := by linarith [p.2.2]
  rw [coe_pUnion, one_sub_coe_pCond]
  field_simp [hp2]

theorem coe_pCond_mul_one_sub_coe_pCond (p : unitInterval) :
    (pCond p : ℝ) * (1 - (pCond p : ℝ)) =
      2 * (p : ℝ) * (1 - (p : ℝ)) / (2 - (p : ℝ)) ^ 2 := by
  have hp2 : 2 - (p : ℝ) ≠ 0 := by linarith [p.2.2]
  rw [one_sub_coe_pCond, coe_pCond]
  field_simp [hp2]

/-- The active union-neighbor subset $U_{ij}(G)$ inside `{k : Fin n // k ≠ i ∧ k ≠ j}`,
consisting of slots `k` adjacent to at least one of `i` or `j`. -/
noncomputable def unionSupport {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) :
    Finset {k : Fin n // k ≠ i ∧ k ≠ j} :=
  let _ := Classical.decRel G.Adj
  Finset.univ.filter fun k ↦ G.Adj i k.1 ∨ G.Adj j k.1

theorem unionSupport_def {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) [DecidableRel G.Adj] :
    unionSupport G i j = Finset.univ.filter fun k ↦ G.Adj i k.1 ∨ G.Adj j k.1 := by
  classical
  ext k
  simp [unionSupport]

@[simp, grind =]
theorem mem_unionSupport {n : ℕ} {G : SimpleGraph (Fin n)} {i j : Fin n}
    {k : {k : Fin n // k ≠ i ∧ k ≠ j}} :
    k ∈ unionSupport G i j ↔ G.Adj i k.1 ∨ G.Adj j k.1 := by
  classical
  simp [unionSupport]

theorem card_unionSupport {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) :
    (unionSupport G i j).card = pairUnionCount G i j := by
  rw [pairUnionCount_def]
  refine Finset.card_bij (fun k _ ↦ k.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
  · intro k hk
    rw [mem_unionSupport] at hk
    exact mem_unionNeighborFinset.mpr ⟨k.2.1, k.2.2, hk⟩
  · intro k hk
    rw [mem_unionNeighborFinset] at hk
    exact ⟨⟨k, hk.1, hk.2.1⟩, mem_unionSupport.mpr hk.2.2, rfl⟩

@[fun_prop]
theorem measurable_unionSupport {n : ℕ} (i j : Fin n) :
    Measurable (fun G : SimpleGraph (Fin n) ↦ unionSupport G i j) :=
  SimpleGraph.measurable_of_fintype_simpleGraph _

/-- At `p = 0`, `G(Fin n, 0)` is the Dirac point mass at the edgeless graph `⊥`. -/
theorem binomialRandom_zero (n : ℕ) :
    G(Fin n, 0) = Measure.dirac ⊥ := by
  rw [← SimpleGraph.binomialRandomMeasure_eq_binomialRandom,
    SimpleGraph.binomialRandomMeasure_zero]

/-- At `p = 0`, `pairUnionCount G i j = 0` almost surely under `G(Fin n, 0)`. -/
theorem pairUnionCount_eq_zero_ae_binomialRandom_zero (n : ℕ) (i j : Fin n) :
    ∀ᵐ G ∂G(Fin n, 0), pairUnionCount G i j = 0 := by
  rw [binomialRandom_zero, ae_dirac_iff ((Set.toFinite _).measurableSet),
    pairUnionCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro k hk
  rw [mem_unionNeighborFinset] at hk
  exact hk.2.2.elim id id

end SupportParameter

/-! ### 2. Finite product factorization and support conditioning -/

section Factorization

private noncomputable def propToBool (q : Prop) : Bool :=
  let _ := Classical.propDecidable
  decide q

private lemma propToBool_true : propToBool True = true := by
  classical
  simp [propToBool]

private lemma propToBool_false : propToBool False = false := by
  classical
  simp [propToBool]

private lemma propToBool_eq_true_iff (q : Prop) : propToBool q = true ↔ q := by
  classical
  simp [propToBool]

private lemma measurable_propToBool : Measurable propToBool :=
  measurable_of_countable propToBool

private noncomputable def pairCode {n : ℕ} (i j : Fin n) (G : SimpleGraph (Fin n))
    (k : {k : Fin n // k ≠ i ∧ k ≠ j}) : Bool × Bool :=
  (propToBool (G.Adj i k.1), propToBool (G.Adj j k.1))

private lemma measurable_pairCode {n : ℕ} (i j : Fin n) :
    Measurable (pairCode i j (n := n)) :=
  SimpleGraph.measurable_of_fintype_simpleGraph _

private lemma hasLaw_pairCode {n : ℕ} (p : unitInterval) {i j : Fin n} (hij : i ≠ j) :
    HasLaw (pairCode i j)
      (Measure.pi fun _ : {k : Fin n // k ≠ i ∧ k ≠ j} ↦
        Ber(true, false, p).prod Ber(true, false, p))
      G(Fin n, p) := by
  let W := {k : Fin n // k ≠ i ∧ k ≠ j}
  let ψ : Prop × Prop → Bool × Bool := Prod.map propToBool propToBool
  have hmψ : Measurable ψ := measurable_propToBool.prodMap measurable_propToBool
  have hber_map : (Ber(True, False, p).prod Ber(True, False, p)).map ψ =
      Ber(true, false, p).prod Ber(true, false, p) := by
    rw [← Measure.map_prod_map _ _ measurable_propToBool measurable_propToBool,
      map_bernoulliMeasure' True False measurable_propToBool p, propToBool_true, propToBool_false]
  have hcoord : ∀ k : W,
      HasLaw (fun G : SimpleGraph (Fin n) ↦ pairCode i j G k)
        (Ber(true, false, p).prod Ber(true, false, p)) G(Fin n, p) := by
    intro k
    have hcomp : (fun G : SimpleGraph (Fin n) ↦ pairCode i j G k) =
        ψ ∘ fun G : SimpleGraph (Fin n) ↦ (G.Adj i k.1, G.Adj j k.1) := rfl
    rw [hcomp, ← hber_map]
    exact (hasLaw_map hmψ.aemeasurable).comp (hasLaw_edge_pair_binomialRandom p hij k)
  have hind : iIndepFun (fun (k : W) (G : SimpleGraph (Fin n)) ↦ pairCode i j G k)
      G(Fin n, p) := by
    have hcomp : (fun (k : W) (G : SimpleGraph (Fin n)) ↦ pairCode i j G k) =
        fun k ↦ ψ ∘ fun G : SimpleGraph (Fin n) ↦ (G.Adj i k.1, G.Adj j k.1) := rfl
    rw [hcomp]
    exact (iIndepFun_edge_pair_binomialRandom p i j).comp (fun _ ↦ ψ) (fun _ ↦ hmψ)
  exact hind.hasLaw_pi hcoord

private def pairWeight (p : unitInterval) : Bool × Bool → ℝ
  | (true, true) => (p : ℝ) ^ 2
  | (true, false) => (p : ℝ) * (1 - (p : ℝ))
  | (false, true) => (1 - (p : ℝ)) * (p : ℝ)
  | (false, false) => (1 - (p : ℝ)) ^ 2

private lemma prod_bernoulli_real_singleton (p : unitInterval) (x : Bool × Bool) :
    (Ber(true, false, p).prod Ber(true, false, p)).real {x} = pairWeight p x := by
  have hs : ({x} : Set (Bool × Bool)) = {x.1} ×ˢ {x.2} := by
    ext ⟨a, b⟩
    simp [Prod.ext_iff]
  rw [measureReal_def, hs, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
    ← measureReal_def]
  rcases x with ⟨b1, b2⟩
  cases b1 <;> cases b2 <;> simp [pairWeight, sq]

private lemma pi_pairWeight_real_singleton {W : Type*} [Fintype W] (p : unitInterval)
    (ω : W → Bool × Bool) :
    (Measure.pi fun _ : W ↦ Ber(true, false, p).prod Ber(true, false, p)).real {ω} =
      ∏ k : W, pairWeight p (ω k) := by
  have hs : ({ω} : Set (W → Bool × Bool)) = Set.univ.pi fun k : W ↦ {ω k} := by
    ext η
    simp [funext_iff]
  rw [measureReal_def, hs, Measure.pi_pi, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [← measureReal_def, prod_bernoulli_real_singleton]

private def codeUnionSet {W : Type*} [Fintype W] (ω : W → Bool × Bool) : Finset W :=
  Finset.univ.filter fun k ↦ (ω k).1 || (ω k).2

private def codeCommonCount {W : Type*} [Fintype W] (ω : W → Bool × Bool) : ℕ :=
  (Finset.univ.filter fun k ↦ (ω k).1 && (ω k).2).card

private def codeUnionCount {W : Type*} [Fintype W] (ω : W → Bool × Bool) : ℕ :=
  (codeUnionSet ω).card

private lemma codeUnionSet_pairCode {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) :
    codeUnionSet (pairCode i j G) = unionSupport G i j := by
  ext k
  dsimp only [codeUnionSet]
  rw [Finset.mem_filter]
  simp [pairCode, mem_unionSupport, Bool.or_eq_true, propToBool_eq_true_iff]

private lemma codeUnionCount_pairCode {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) :
    codeUnionCount (pairCode i j G) = pairUnionCount G i j := by
  rw [codeUnionCount, codeUnionSet_pairCode, card_unionSupport]

private lemma codeCommonCount_pairCode {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) :
    codeCommonCount (pairCode i j G) = pairCommonCount G i j := by
  rw [codeCommonCount, pairCommonCount_def]
  refine Finset.card_bij (fun k _ ↦ k.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
  · intro k hk
    rw [Finset.mem_filter] at hk
    exact mem_commonNeighborFinset.mpr
      (by simpa [pairCode, Bool.and_eq_true, propToBool_eq_true_iff] using hk.2)
  · intro k hk
    rw [mem_commonNeighborFinset] at hk
    refine ⟨⟨k, (G.ne_of_adj hk.1).symm, (G.ne_of_adj hk.2).symm⟩, ?_, rfl⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by simp [pairCode, propToBool_eq_true_iff, hk]⟩

private lemma integral_comp_pairCode {n : ℕ} (p : unitInterval) {i j : Fin n} (hij : i ≠ j)
    (F : ({k : Fin n // k ≠ i ∧ k ≠ j} → Bool × Bool) → ℝ) :
    ∫ G : SimpleGraph (Fin n), F (pairCode i j G) ∂G(Fin n, p) =
      ∑ ω : {k : Fin n // k ≠ i ∧ k ≠ j} → Bool × Bool,
        (∏ k, pairWeight p (ω k)) * F ω := by
  let μ : Measure ({k : Fin n // k ≠ i ∧ k ≠ j} → Bool × Bool) :=
    Measure.pi fun _ ↦ Ber(true, false, p).prod Ber(true, false, p)
  have hlaw : HasLaw (pairCode i j) μ G(Fin n, p) := hasLaw_pairCode p hij
  change ∫ G : SimpleGraph (Fin n), (F ∘ pairCode i j) G ∂G(Fin n, p) = _
  rw [hlaw.integral_comp Measurable.of_discrete.stronglyMeasurable.aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [smul_eq_mul, pi_pairWeight_real_singleton]

private noncomputable def condWeight (p : unitInterval) (b : Bool) : ℝ :=
  if b then (pCond p : ℝ) else 1 - (pCond p : ℝ)

private def condFiber (b : Bool) : Finset (Bool × Bool) :=
  if b then {(true, true)} else {(true, false), (false, true)}

private lemma mem_condFiber {b : Bool} {x : Bool × Bool} :
    x ∈ condFiber b ↔ (x.1 || x.2) = true ∧ (x.1 && x.2) = b := by
  rcases x with ⟨x1, x2⟩
  cases b <;> cases x1 <;> cases x2 <;> decide

private lemma sum_condFiber_pairWeight (p : unitInterval) (b : Bool) :
    ∑ x ∈ condFiber b, pairWeight p x = (pUnion p : ℝ) * condWeight p b := by
  cases b
  · have hne : ((true, false) : Bool × Bool) ≠ (false, true) := by decide
    simp only [condFiber, Bool.false_eq_true, ↓reduceIte, Finset.sum_pair hne, pairWeight,
      condWeight]
    rw [coe_pUnion_mul_one_sub_coe_pCond]
    ring
  · simp only [condFiber, ↓reduceIte, Finset.sum_singleton, pairWeight, condWeight]
    rw [coe_pUnion_mul_coe_pCond]

private lemma sum_pairWeight_fiber_eq {W : Type*} [Fintype W] [DecidableEq W]
    (p : unitInterval) (U : Finset W) (g : (U → Bool) → ℝ) :
    ∑ ω ∈ Finset.univ.filter (fun ω : W → Bool × Bool ↦ codeUnionSet ω = U),
        (∏ k : W, pairWeight p (ω k)) * g (fun k : U ↦ (ω k.1).1 && (ω k.1).2) =
      (pUnion p : ℝ) ^ U.card * (1 - (pUnion p : ℝ)) ^ (Fintype.card W - U.card) *
        ∑ c : U → Bool, (∏ k : U, condWeight p (c k)) * g c := by
  let S : Finset (W → Bool × Bool) := Finset.univ.filter fun ω ↦ codeUnionSet ω = U
  let proj : (W → Bool × Bool) → U → Bool := fun ω k ↦ (ω k.1).1 && (ω k.1).2
  rw [← Finset.sum_fiberwise (s := S) (g := proj)]
  have hterm : ∀ c : U → Bool,
      ∑ ω ∈ S.filter (fun ω ↦ proj ω = c),
          (∏ k : W, pairWeight p (ω k)) * g (proj ω) =
        (pUnion p : ℝ) ^ U.card * (1 - (pUnion p : ℝ)) ^ (Fintype.card W - U.card) *
          ((∏ k : U, condWeight p (c k)) * g c) := by
    intro c
    have hconst :
        ∑ ω ∈ S.filter (fun ω ↦ proj ω = c),
            (∏ k : W, pairWeight p (ω k)) * g (proj ω) =
          (∑ ω ∈ S.filter (fun ω ↦ proj ω = c), ∏ k : W, pairWeight p (ω k)) * g c := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun ω hω ↦ ?_
      rw [(Finset.mem_filter.mp hω).2]
    rw [hconst]
    let A : W → Finset (Bool × Bool) :=
      fun k ↦ if hk : k ∈ U then condFiber (c ⟨k, hk⟩) else {(false, false)}
    have hfib : S.filter (fun ω ↦ proj ω = c) = Fintype.piFinset A := by
      ext ω
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, A]
      constructor
      · rintro ⟨hU, hproj⟩ k
        by_cases hk : k ∈ U
        · simp only [hk, ↓reduceDIte, mem_condFiber]
          have hmem : k ∈ codeUnionSet ω := hU ▸ hk
          simp only [codeUnionSet, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          have hc := congrFun hproj ⟨k, hk⟩
          exact ⟨hmem, hc⟩
        · simp only [hk, ↓reduceDIte, Finset.mem_singleton]
          have hnot : k ∉ codeUnionSet ω := hU ▸ hk
          simp only [codeUnionSet, Finset.mem_filter, Finset.mem_univ, true_and,
            Bool.not_eq_true, Bool.or_eq_false_iff] at hnot
          exact Prod.ext hnot.1 hnot.2
      · intro hA
        refine ⟨?_, ?_⟩
        · ext k
          simp only [codeUnionSet, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hk : k ∈ U
          · have hkA := hA k
            simp only [hk, ↓reduceDIte, mem_condFiber] at hkA
            simp [hk, hkA.1]
          · have hkA := hA k
            simp only [hk, ↓reduceDIte, Finset.mem_singleton] at hkA
            simp [hk, hkA]
        · ext ⟨k, hk⟩
          have hkA := hA k
          simp only [hk, ↓reduceDIte, mem_condFiber] at hkA
          exact hkA.2
    rw [hfib, ← Finset.prod_univ_sum]
    have hprod_split :
        ∏ k : W, ∑ x ∈ A k, pairWeight p x =
          (pUnion p : ℝ) ^ U.card * (1 - (pUnion p : ℝ)) ^ (Fintype.card W - U.card) *
            ∏ k : U, condWeight p (c k) := by
      have hfactor : ∀ k : W,
          ∑ x ∈ A k, pairWeight p x =
            if hk : k ∈ U then (pUnion p : ℝ) * condWeight p (c ⟨k, hk⟩)
            else 1 - (pUnion p : ℝ) := by
        intro k
        by_cases hk : k ∈ U
        · simp only [A, hk, ↓reduceDIte]
          exact sum_condFiber_pairWeight p (c ⟨k, hk⟩)
        · simp only [A, hk, ↓reduceDIte, Finset.sum_singleton, pairWeight]
          rw [one_sub_coe_pUnion]
      simp_rw [hfactor]
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k : W ↦ k ∈ U)]
      have h1 :
          (∏ k ∈ Finset.univ.filter (fun k : W ↦ k ∈ U),
              if hk : k ∈ U then (pUnion p : ℝ) * condWeight p (c ⟨k, hk⟩)
              else 1 - (pUnion p : ℝ)) =
            (pUnion p : ℝ) ^ U.card * ∏ k : U, condWeight p (c k) := by
        calc
          _ = ∏ k : U, (pUnion p : ℝ) * condWeight p (c k) := by
                refine (Finset.prod_bij (fun k _ ↦ k.1)
                  (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩)
                  (fun _ _ _ _ h ↦ Subtype.ext h)
                  (fun k hk ↦ ⟨⟨k, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, rfl⟩)
                  fun k _ ↦ ?_).symm
                simp only [k.2, ↓reduceDIte]
          _ = (pUnion p : ℝ) ^ U.card * ∏ k : U, condWeight p (c k) := by
                rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
      have h2 :
          (∏ k ∈ Finset.univ.filter (fun k : W ↦ k ∉ U),
              if hk : k ∈ U then (pUnion p : ℝ) * condWeight p (c ⟨k, hk⟩)
              else 1 - (pUnion p : ℝ)) =
            (1 - (pUnion p : ℝ)) ^ (Fintype.card W - U.card) := by
        have hsdiff : Finset.univ.filter (fun k : W ↦ k ∉ U) = Finset.univ \ U := by
          ext k
          simp
        rw [hsdiff]
        calc
          _ = ∏ _k ∈ Finset.univ \ U, (1 - (pUnion p : ℝ)) :=
              Finset.prod_congr rfl fun k hk ↦ by
                have hnot : k ∉ U := (Finset.mem_sdiff.mp hk).2
                simp [hnot]
          _ = (1 - (pUnion p : ℝ)) ^ (Fintype.card W - U.card) := by
              rw [Finset.prod_const, Finset.card_sdiff_of_subset (Finset.subset_univ U),
                Finset.card_univ]
      rw [h1, h2]
      ring
    rw [hprod_split, mul_assoc]
  rw [Finset.sum_congr rfl fun c _ ↦ hterm c, ← Finset.mul_sum]

private lemma card_subtype_ne_ne' {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    Fintype.card {k : Fin n // k ≠ i ∧ k ≠ j} = n - 2 := by
  let e : {k : Fin n // k ≠ i ∧ k ≠ j} ≃
      {k : Fin n // k ∈ Finset.univ.filter fun k : Fin n ↦ k ≠ i ∧ k ≠ j} :=
    { toFun := fun k ↦ ⟨k.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩⟩
      invFun := fun k ↦ ⟨k.1, (Finset.mem_filter.mp k.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, card_filter_ne_ne hij]

private lemma sum_condWeight_eq_one {U : Type*} [Fintype U] [DecidableEq U] (p : unitInterval) :
    ∑ c : U → Bool, ∏ k : U, condWeight p (c k) = 1 := by
  have h := Finset.prod_univ_sum (t := fun _ : U ↦ (Finset.univ : Finset Bool))
    (f := fun _ b ↦ condWeight p b)
  rw [Fintype.piFinset_univ] at h
  rw [← h]
  refine Finset.prod_eq_one fun _ _ ↦ ?_
  have hb : (Finset.univ : Finset Bool) = {true, false} := by decide
  rw [hb, Finset.sum_pair (by decide), condWeight, condWeight]
  simp

private lemma pi_condWeight_real_singleton {U : Type*} [Fintype U] (p : unitInterval)
    (c : U → Bool) :
    (Measure.pi fun _ : U ↦ Ber(true, false, pCond p)).real {c} =
      ∏ k : U, condWeight p (c k) := by
  have hs : ({c} : Set (U → Bool)) = Set.univ.pi fun k : U ↦ {c k} := by
    ext η
    simp [funext_iff]
  rw [measureReal_def, hs, Measure.pi_pi, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [← measureReal_def]
  cases c k <;> simp [condWeight]

private lemma sum_condWeight_count_eq_integral_binomial {U : Type*} [Fintype U] [DecidableEq U]
    (p : unitInterval) (h : ℕ → ℝ) :
    ∑ c : U → Bool,
        (∏ k : U, condWeight p (c k)) *
          h (Finset.univ.filter fun k : U ↦ c k = true).card =
      ∫ s : ℕ, h s ∂Bin(Fintype.card U, pCond p) := by
  let μU : Measure (U → Bool) := Measure.pi fun _ : U ↦ Ber(true, false, pCond p)
  let X : U → (U → Bool) → ℕ := fun k c ↦ if c k = true then 1 else 0
  have hind : iIndepFun X μU := by
    let φ : Bool → ℕ := fun b ↦ if b = true then 1 else 0
    have hcomp : X = fun k ↦ φ ∘ fun c : U → Bool ↦ c k := rfl
    rw [hcomp]
    exact (iIndepFun_pi (μ := fun _ : U ↦ Ber(true, false, pCond p))
      (fun _ ↦ aemeasurable_id)).comp (fun _ ↦ φ) (fun _ ↦ Measurable.of_discrete)
  have hber : ∀ k : U, HasLaw (X k) Ber((1 : ℕ), 0, pCond p) μU := by
    intro k
    have hcomp : X k = (fun b : Bool ↦ if b = true then (1 : ℕ) else 0) ∘ fun c : U → Bool ↦ c k :=
      rfl
    have hmap : HasLaw (fun b : Bool ↦ if b = true then (1 : ℕ) else 0)
        Ber((1 : ℕ), 0, pCond p) Ber(true, false, pCond p) := by
      refine ⟨Measurable.of_discrete.aemeasurable, ?_⟩
      rw [map_bernoulliMeasure' true false Measurable.of_discrete (pCond p)]
      simp
    rw [hcomp]
    exact hmap.comp (measurePreserving_eval (fun _ : U ↦ Ber(true, false, pCond p)) k).hasLaw
  have hsum : HasLaw (fun c : U → Bool ↦ ∑ k : U, X k c) Bin(Fintype.card U, pCond p) μU :=
    TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hind hber
  have hcard : (fun c : U → Bool ↦ ∑ k : U, X k c) =
      fun c ↦ (Finset.univ.filter fun k : U ↦ c k = true).card := by
    ext c
    rw [Finset.card_filter]
  rw [hcard] at hsum
  rw [← hsum.integral_comp Measurable.of_discrete.stronglyMeasurable.aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [smul_eq_mul, pi_condWeight_real_singleton]
  simp only [Function.comp_apply]

end Factorization

/-! ### 3. Support-conditioning laws -/

section SupportConditioning

private lemma binomialRandom_real_unionSupport_inter_eq {n : ℕ} (p : unitInterval) {i j : Fin n}
    (hij : i ≠ j) (U : Finset {k : Fin n // k ≠ i ∧ k ≠ j})
    (g : (U → Bool) → ℝ) :
    ∫ G : SimpleGraph (Fin n),
        (if unionSupport G i j = U then 1 else 0) *
          g (fun k : U ↦ propToBool (G.Adj i k.1.1 ∧ G.Adj j k.1.1)) ∂G(Fin n, p) =
      (pUnion p : ℝ) ^ U.card * (1 - (pUnion p : ℝ)) ^ ((n - 2) - U.card) *
        ∑ c : U → Bool, (∏ k : U, condWeight p (c k)) * g c := by
  classical
  let W := {k : Fin n // k ≠ i ∧ k ≠ j}
  let F : (W → Bool × Bool) → ℝ := fun ω ↦
    (if codeUnionSet ω = U then 1 else 0) * g (fun k : U ↦ (ω k.1).1 && (ω k.1).2)
  have hcomp : (fun G : SimpleGraph (Fin n) ↦
      (if unionSupport G i j = U then (1 : ℝ) else 0) *
        g (fun k : U ↦ propToBool (G.Adj i k.1.1 ∧ G.Adj j k.1.1))) =
      fun G ↦ F (pairCode i j G) := by
    ext G
    have hprop : (fun k : U ↦ propToBool (G.Adj i k.1.1 ∧ G.Adj j k.1.1)) =
        fun k : U ↦ (pairCode i j G k.1).1 && (pairCode i j G k.1).2 := by
      ext k
      by_cases h1 : G.Adj i k.1.1 <;> by_cases h2 : G.Adj j k.1.1 <;>
        simp [pairCode, propToBool, h1, h2]
    rw [← codeUnionSet_pairCode, hprop]
  rw [hcomp, integral_comp_pairCode p hij F]
  have hfilt : (∑ ω : W → Bool × Bool, (∏ k : W, pairWeight p (ω k)) * F ω) =
      ∑ ω ∈ Finset.univ.filter (fun ω : W → Bool × Bool ↦ codeUnionSet ω = U),
        (∏ k : W, pairWeight p (ω k)) * g (fun k : U ↦ (ω k.1).1 && (ω k.1).2) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases hU : codeUnionSet ω = U <;> simp [F, hU]
  rw [hfilt, sum_pairWeight_fiber_eq p U g, card_subtype_ne_ne' hij]

/-- Exact probability of realizing a given union-neighbor support `U` under `G(Fin n, p)`. -/
theorem binomialRandom_real_unionSupport_eq {n : ℕ} (p : unitInterval) {i j : Fin n}
    (hij : i ≠ j) (U : Finset {k : Fin n // k ≠ i ∧ k ≠ j}) :
    (G(Fin n, p)).real {G : SimpleGraph (Fin n) | unionSupport G i j = U} =
      (pUnion p : ℝ) ^ U.card * (1 - (pUnion p : ℝ)) ^ ((n - 2) - U.card) := by
  have h := binomialRandom_real_unionSupport_inter_eq p hij U (fun _ ↦ (1 : ℝ))
  simp only [mul_one] at h
  rw [sum_condWeight_eq_one, mul_one] at h
  rw [← h]
  have hind : (fun G : SimpleGraph (Fin n) ↦
      if unionSupport G i j = U then (1 : ℝ) else 0) =
      ({G : SimpleGraph (Fin n) | unionSupport G i j = U} : Set (SimpleGraph (Fin n))).indicator
        (fun _ ↦ (1 : ℝ)) := by
    ext G
    by_cases hG : unionSupport G i j = U <;> simp [hG]
  rw [hind, integral_indicator ((Set.toFinite _).measurableSet), setIntegral_const, smul_eq_mul,
    mul_one]

/-- Every union-neighbor support `U` has strictly positive probability under `G(Fin n, p)` when
`0 < p < 1`. -/
theorem binomialRandom_unionSupport_ne_zero_of_pos {n : ℕ} {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) {i j : Fin n} (hij : i ≠ j)
    (U : Finset {k : Fin n // k ≠ i ∧ k ≠ j}) :
    G(Fin n, p) {G : SimpleGraph (Fin n) | unionSupport G i j = U} ≠ 0 := by
  have hpU0 : 0 < (pUnion p : ℝ) := by
    rw [coe_pUnion]
    exact mul_pos hp0 (by linarith)
  have hpU1 : 0 < 1 - (pUnion p : ℝ) := by
    rw [one_sub_coe_pUnion]
    exact sq_pos_of_pos (sub_pos.mpr hp1)
  have hreal : 0 < (G(Fin n, p)).real {G : SimpleGraph (Fin n) | unionSupport G i j = U} := by
    rw [binomialRandom_real_unionSupport_eq p hij U]
    exact mul_pos (pow_pos hpU0 _) (pow_pos hpU1 _)
  intro h0
  simp [measureReal_def, h0] at hreal

/-- For `0 < p` and any vertex `k` distinct from `i` and `j`, the conditional probability of
common adjacency `G.Adj i k ∧ G.Adj j k` given union adjacency `G.Adj i k ∨ G.Adj j k` equals
`p / (2 - p)`. -/
theorem cond_real_commonAdj_given_unionAdj {n : ℕ} {p : unitInterval} (hp0 : 0 < (p : ℝ))
    {i j k : Fin n} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) :
    ((G(Fin n, p))[|{G : SimpleGraph (Fin n) | G.Adj i k ∨ G.Adj j k}]).real
        {G : SimpleGraph (Fin n) | G.Adj i k ∧ G.Adj j k} =
      (p : ℝ) / (2 - (p : ℝ)) := by
  let A : Set (SimpleGraph (Fin n)) := {G | G.Adj i k ∨ G.Adj j k}
  let B : Set (SimpleGraph (Fin n)) := {G | G.Adj i k ∧ G.Adj j k}
  let v : {v : Fin n // v ≠ i ∧ v ≠ j} := ⟨k, hki, hkj⟩
  have hmA : MeasurableSet A := (Set.toFinite A).measurableSet
  have hlaw := hasLaw_edge_pair_binomialRandom p hij v
  have hsing : ∀ x y : Prop,
      (Ber(True, False, p).prod Ber(True, False, p)).real {z | z = (x, y)} =
        Ber(True, False, p).real {x} * Ber(True, False, p).real {y} := fun x y ↦ by
    have hs : {z : Prop × Prop | z = (x, y)} = {x} ×ˢ {y} := by
      ext ⟨a, b⟩; simp [Prod.ext_iff]
    rw [measureReal_def, hs, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
      ← measureReal_def]
  have hB : (G(Fin n, p)).real B = (p : ℝ) ^ 2 := by
    have hpre : B = {G : SimpleGraph (Fin n) | (G.Adj i v.1, G.Adj j v.1) = (True, True)} := by
      ext G; simp [B, v]
    rw [hpre, hlaw.measureReal_eq (measurableSet_singleton _), hsing]; simp [sq]
  have hA : (G(Fin n, p)).real A = (p : ℝ) * (2 - (p : ℝ)) := by
    have hpre : Aᶜ =
        {G : SimpleGraph (Fin n) | (G.Adj i v.1, G.Adj j v.1) = (False, False)} := by
      ext G; simp [A, v, not_or]
    have hAc : (G(Fin n, p)).real Aᶜ = (1 - (p : ℝ)) ^ 2 := by
      rw [hpre, hlaw.measureReal_eq (measurableSet_singleton _), hsing]; simp [sq]
    rw [measureReal_compl hmA, probReal_univ] at hAc; linarith
  have hAB : A ∩ B = B := Set.inter_eq_right.mpr fun _ h ↦ Or.inl h.1
  rw [measureReal_def, cond_apply hmA, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← measureReal_def, ← measureReal_def, hAB, hB, hA, ← div_eq_inv_mul]
  have hp2 : 2 - (p : ℝ) ≠ 0 := by linarith [unitInterval.le_one p]
  field_simp [hp0.ne', hp2]

private noncomputable def boolEquivProp : Bool ≃ᵐ Prop where
  toFun := fun b ↦ b = true
  invFun := propToBool
  left_inv := fun b ↦ by cases b <;> simp [propToBool]
  right_inv := fun q ↦ propext (propToBool_eq_true_iff q)
  measurable_toFun := Measurable.of_discrete
  measurable_invFun := measurable_propToBool

private lemma map_boolEquivProp_bernoulli (p : unitInterval) :
    Ber(true, false, p).map boolEquivProp = Ber(True, False, p) := by
  rw [map_bernoulliMeasure' true false boolEquivProp.measurable p]
  simp [boolEquivProp]

/-- Conditional on `{G | unionSupport G i j = U}`, the common-neighbor indicators
`(k : U) ↦ (G.Adj i k.1.1 ∧ G.Adj j k.1.1)` have the i.i.d. `Ber(True, False, pCond p)` product
law. -/
theorem hasLaw_commonAdj_pi_cond_unionSupport {n : ℕ} (p : unitInterval) {i j : Fin n}
    (hij : i ≠ j) {U : Finset {k : Fin n // k ≠ i ∧ k ≠ j}}
    (hU : G(Fin n, p) {G : SimpleGraph (Fin n) | unionSupport G i j = U} ≠ 0) :
    HasLaw (fun G (k : U) ↦ G.Adj i k.1.1 ∧ G.Adj j k.1.1)
      (Measure.pi fun _ : U ↦ Ber(True, False, pCond p))
      ((G(Fin n, p))[|{G : SimpleGraph (Fin n) | unionSupport G i j = U}]) := by
  classical
  let A : Set (SimpleGraph (Fin n)) := {G | unionSupport G i j = U}
  have hmA : MeasurableSet A := (Set.toFinite A).measurableSet
  have hm_f : Measurable (fun G : SimpleGraph (Fin n) ↦
      fun k : U ↦ propToBool (G.Adj i k.1.1 ∧ G.Adj j k.1.1)) :=
    SimpleGraph.measurable_of_fintype_simpleGraph _
  have hrealA : 0 < (G(Fin n, p)).real A := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos hU (measure_ne_top _ _)
  let μBool : Measure (U → Bool) := Measure.pi fun _ : U ↦ Ber(true, false, pCond p)
  have hlaw_bool : HasLaw
      (fun G : SimpleGraph (Fin n) ↦ fun k : U ↦ propToBool (G.Adj i k.1.1 ∧ G.Adj j k.1.1))
      μBool ((G(Fin n, p))[|A]) := by
    refine ⟨hm_f.aemeasurable, ?_⟩
    have : IsProbabilityMeasure ((G(Fin n, p))[|A]) := cond_isProbabilityMeasure hU
    refine Measure.ext_of_singleton fun c ↦ ?_
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _),
      ← ENNReal.ofReal_toReal (measure_ne_top μBool {c})]
    congr 1
    change (Measure.map (fun G ↦ fun k : U ↦ propToBool (G.Adj i k.1.1 ∧ G.Adj j k.1.1))
      ((G(Fin n, p))[|A])).real {c} = μBool.real {c}
    rw [map_measureReal_apply hm_f (measurableSet_singleton c),
      measureReal_def, cond_apply hmA, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ← measureReal_def, ← measureReal_def, Set.inter_comm A, ← div_eq_inv_mul]
    have hinter_int : (G(Fin n, p)).real
        ((fun G (k : U) ↦ propToBool (G.Adj i k.1.1 ∧ G.Adj j k.1.1)) ⁻¹' {c} ∩ A) =
        ∫ G : SimpleGraph (Fin n),
          (if unionSupport G i j = U then (1 : ℝ) else 0) *
            (if (fun k : U ↦ propToBool (G.Adj i k.1.1 ∧ G.Adj j k.1.1)) = c then 1 else 0)
          ∂G(Fin n, p) := by
      have hind : (fun G : SimpleGraph (Fin n) ↦
          (if unionSupport G i j = U then (1 : ℝ) else 0) *
            (if (fun k : U ↦ propToBool (G.Adj i k.1.1 ∧ G.Adj j k.1.1)) = c then 1 else 0)) =
          (((fun G (k : U) ↦ propToBool (G.Adj i k.1.1 ∧ G.Adj j k.1.1)) ⁻¹' {c} ∩ A) :
            Set (SimpleGraph (Fin n))).indicator (fun _ ↦ (1 : ℝ)) := by
        ext G
        by_cases h1 : (fun k : U ↦ propToBool (G.Adj i k.1.1 ∧ G.Adj j k.1.1)) = c <;>
          by_cases h2 : unionSupport G i j = U <;> simp [A, h1, h2]
      rw [hind, integral_indicator ((hm_f (measurableSet_singleton c)).inter hmA),
        setIntegral_const, smul_eq_mul, mul_one]
    have hA_eq : (G(Fin n, p)).real A =
        (pUnion p : ℝ) ^ U.card * (1 - (pUnion p : ℝ)) ^ ((n - 2) - U.card) :=
      binomialRandom_real_unionSupport_eq p hij U
    rw [hinter_int, binomialRandom_real_unionSupport_inter_eq p hij U
        (fun c' ↦ if c' = c then 1 else 0),
      ← hA_eq]
    have hsum_c : (∑ c' : U → Bool, (∏ k : U, condWeight p (c' k)) * if c' = c then 1 else 0) =
        ∏ k : U, condWeight p (c k) := by
      rw [Finset.sum_eq_single c]
      · simp
      · intro c' _ hne
        simp [hne]
      · intro hc
        exact False.elim (hc (Finset.mem_univ c))
    rw [hsum_c, pi_condWeight_real_singleton, mul_div_cancel_left₀ _ hrealA.ne']
  let eU : (U → Bool) ≃ᵐ (U → Prop) := MeasurableEquiv.piCongrRight fun _ ↦ boolEquivProp
  have heq_map : μBool.map eU = Measure.pi fun _ : U ↦ Ber(True, False, pCond p) := by
    change μBool.map (fun x k ↦ boolEquivProp (x k)) = _
    rw [Measure.pi_map_pi fun _ ↦ boolEquivProp.measurable.aemeasurable]
    simp_rw [map_boolEquivProp_bernoulli]
  have hcomp : (fun (G : SimpleGraph (Fin n)) (k : U) ↦ G.Adj i k.1.1 ∧ G.Adj j k.1.1) =
      (eU : (U → Bool) → (U → Prop)) ∘
        fun (G : SimpleGraph (Fin n)) (k : U) ↦ propToBool (G.Adj i k.1.1 ∧ G.Adj j k.1.1) := by
    ext G k
    exact (propToBool_eq_true_iff _).symm
  rw [hcomp, ← heq_map]
  exact (hasLaw_map (P := μBool) eU.measurable.aemeasurable).comp hlaw_bool

/-- Conditional on `{G | unionSupport G i j = U}`, the common-neighbor events
`(k : U) ↦ (G.Adj i k.1.1 ∧ G.Adj j k.1.1)` are mutually independent. -/
theorem iIndepFun_commonAdj_cond_unionSupport {n : ℕ} (p : unitInterval) {i j : Fin n}
    (hij : i ≠ j) {U : Finset {k : Fin n // k ≠ i ∧ k ≠ j}}
    (hU : G(Fin n, p) {G : SimpleGraph (Fin n) | unionSupport G i j = U} ≠ 0) :
    iIndepFun (fun (k : U) (G : SimpleGraph (Fin n)) ↦ G.Adj i k.1.1 ∧ G.Adj j k.1.1)
      ((G(Fin n, p))[|{G : SimpleGraph (Fin n) | unionSupport G i j = U}]) := by
  have : IsProbabilityMeasure
      ((G(Fin n, p))[|{G : SimpleGraph (Fin n) | unionSupport G i j = U}]) :=
    cond_isProbabilityMeasure hU
  have hpi := hasLaw_commonAdj_pi_cond_unionSupport p hij hU
  have hcoord : ∀ k : U,
      HasLaw (fun G : SimpleGraph (Fin n) ↦ G.Adj i k.1.1 ∧ G.Adj j k.1.1)
        Ber(True, False, pCond p)
        ((G(Fin n, p))[|{G : SimpleGraph (Fin n) | unionSupport G i j = U}]) := fun k ↦
    (measurePreserving_eval (fun _ : U ↦ Ber(True, False, pCond p)) k).hasLaw.comp hpi
  exact (iIndepFun_iff_hasLaw_pi_pi hcoord).mpr hpi

/-- Conditional on `{G | unionSupport G i j = U}`, each common-neighbor event
`G.Adj i k.1.1 ∧ G.Adj j k.1.1` for `k ∈ U` follows `Ber(True, False, pCond p)`. -/
theorem hasLaw_commonAdj_cond_unionSupport {n : ℕ} (p : unitInterval) {i j : Fin n}
    (hij : i ≠ j) {U : Finset {k : Fin n // k ≠ i ∧ k ≠ j}}
    (hU : G(Fin n, p) {G : SimpleGraph (Fin n) | unionSupport G i j = U} ≠ 0) (k : U) :
    HasLaw (fun G : SimpleGraph (Fin n) ↦ G.Adj i k.1.1 ∧ G.Adj j k.1.1)
      Ber(True, False, pCond p)
      ((G(Fin n, p))[|{G : SimpleGraph (Fin n) | unionSupport G i j = U}]) :=
  (measurePreserving_eval (fun _ : U ↦ Ber(True, False, pCond p)) k).hasLaw.comp
    (hasLaw_commonAdj_pi_cond_unionSupport p hij hU)

/-- Conditional on `{G | unionSupport G i j = U}`, `pairCommonCount G i j` has exact law
`Bin(U.card, pCond p)`. -/
theorem hasLaw_pairCommonCount_cond_unionSupport {n : ℕ} (p : unitInterval) {i j : Fin n}
    (hij : i ≠ j) {U : Finset {k : Fin n // k ≠ i ∧ k ≠ j}}
    (hU : G(Fin n, p) {G : SimpleGraph (Fin n) | unionSupport G i j = U} ≠ 0) :
    HasLaw (fun G : SimpleGraph (Fin n) ↦ pairCommonCount G i j)
      Bin(U.card, pCond p)
      ((G(Fin n, p))[|{G : SimpleGraph (Fin n) | unionSupport G i j = U}]) := by
  classical
  let μcond := (G(Fin n, p))[|{G : SimpleGraph (Fin n) | unionSupport G i j = U}]
  have : IsProbabilityMeasure μcond := cond_isProbabilityMeasure hU
  let X : U → SimpleGraph (Fin n) → ℕ :=
    fun k G ↦ if G.Adj i k.1.1 ∧ G.Adj j k.1.1 then 1 else 0
  have hind : iIndepFun X μcond := by
    let φ : Prop → ℕ := fun q ↦ let _ := Classical.propDecidable; if q then 1 else 0
    have hcomp : X = fun k ↦ φ ∘ fun G : SimpleGraph (Fin n) ↦ G.Adj i k.1.1 ∧ G.Adj j k.1.1 := by
      ext k G
      simp [X, φ]
    rw [hcomp]
    exact (iIndepFun_commonAdj_cond_unionSupport p hij hU).comp (fun _ ↦ φ)
      (fun _ ↦ Measurable.of_discrete)
  have hber : ∀ k : U, HasLaw (X k) Ber((1 : ℕ), 0, pCond p) μcond := by
    intro k
    have hcomp : X k = (fun q : Prop ↦ let _ := Classical.propDecidable; if q then (1 : ℕ) else 0) ∘
        fun G : SimpleGraph (Fin n) ↦ G.Adj i k.1.1 ∧ G.Adj j k.1.1 := by
      ext G
      simp [X]
    have hmap : HasLaw (fun q : Prop ↦ let _ := Classical.propDecidable; if q then (1 : ℕ) else 0)
        Ber((1 : ℕ), 0, pCond p) Ber(True, False, pCond p) := by
      refine ⟨Measurable.of_discrete.aemeasurable, ?_⟩
      rw [map_bernoulliMeasure' True False Measurable.of_discrete (pCond p)]
      simp
    rw [hcomp]
    exact hmap.comp (hasLaw_commonAdj_cond_unionSupport p hij hU k)
  have hsum := TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hind hber
  rw [Fintype.card_coe] at hsum
  have hae : (fun G : SimpleGraph (Fin n) ↦ ∑ k : U, X k G) =ᵐ[μcond]
      fun G ↦ pairCommonCount G i j := by
    have hae_mem : ∀ᵐ G ∂μcond, G ∈ {G : SimpleGraph (Fin n) | unionSupport G i j = U} :=
      ae_cond_mem ((Set.toFinite _).measurableSet)
    filter_upwards [hae_mem] with G hGU
    change unionSupport G i j = U at hGU
    rw [pairCommonCount_def]
    have hcard_sum : (∑ k : U, X k G) =
        (U.attach.filter fun k : U ↦ G.Adj i k.1.1 ∧ G.Adj j k.1.1).card := by
      rw [Finset.card_filter, ← Finset.univ_eq_attach]
    rw [hcard_sum]
    refine Finset.card_bij (fun k _ ↦ k.1.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext (Subtype.ext h)) ?_
    · intro k hk
      rw [Finset.mem_filter] at hk
      exact mem_commonNeighborFinset.mpr hk.2
    · intro v hv
      rw [mem_commonNeighborFinset] at hv
      have hkU : (⟨v, (G.ne_of_adj hv.1).symm, (G.ne_of_adj hv.2).symm⟩ :
          {k : Fin n // k ≠ i ∧ k ≠ j}) ∈ U := by
        rw [← hGU, mem_unionSupport]
        exact Or.inl hv.1
      refine ⟨⟨⟨v, (G.ne_of_adj hv.1).symm, (G.ne_of_adj hv.2).symm⟩, hkU⟩, ?_, rfl⟩
      simp [hv]
  exact hsum.congr hae.symm

end SupportConditioning

/-! ### 4. Joint law and conditioning on `pairUnionCount` -/

section ConditionalPairCount

/-- Exact bivariate expectation identity for any function of
`(pairCommonCount G i j, pairUnionCount G i j)` under `G(Fin n, p)`. -/
theorem integral_pairCommonCount_pairUnionCount {n : ℕ} (p : unitInterval) {i j : Fin n}
    (hij : i ≠ j) (f : ℕ → ℕ → ℝ) :
    ∫ G : SimpleGraph (Fin n), f (pairCommonCount G i j) (pairUnionCount G i j) ∂G(Fin n, p) =
      ∑ m ∈ Finset.Iic (n - 2),
        (Bin(n - 2, pUnion p)).real {m} * ∫ s : ℕ, f s m ∂Bin(m, pCond p) := by
  classical
  let W := {k : Fin n // k ≠ i ∧ k ≠ j}
  let F : (W → Bool × Bool) → ℝ := fun ω ↦ f (codeCommonCount ω) (codeUnionCount ω)
  have hcomp : (fun G : SimpleGraph (Fin n) ↦
      f (pairCommonCount G i j) (pairUnionCount G i j)) = fun G ↦ F (pairCode i j G) := by
    ext G
    rw [← codeCommonCount_pairCode G i j, ← codeUnionCount_pairCode G i j]
  rw [hcomp, integral_comp_pairCode p hij F]
  rw [← Finset.sum_fiberwise (s := (Finset.univ : Finset (W → Bool × Bool)))
    (g := codeUnionSet)]
  have hU_term : ∀ U : Finset W,
      ∑ ω ∈ Finset.univ.filter (fun ω : W → Bool × Bool ↦ codeUnionSet ω = U),
          (∏ k : W, pairWeight p (ω k)) * F ω =
        (pUnion p : ℝ) ^ U.card * (1 - (pUnion p : ℝ)) ^ ((n - 2) - U.card) *
          ∫ s : ℕ, f s U.card ∂Bin(U.card, pCond p) := by
    intro U
    let g : (U → Bool) → ℝ :=
      fun c ↦ f (Finset.univ.filter fun k : U ↦ c k = true).card U.card
    have heq_summand : ∀ ω ∈ Finset.univ.filter (fun ω : W → Bool × Bool ↦ codeUnionSet ω = U),
        (∏ k : W, pairWeight p (ω k)) * F ω =
          (∏ k : W, pairWeight p (ω k)) * g (fun k : U ↦ (ω k.1).1 && (ω k.1).2) := by
      intro ω hω
      have hU : codeUnionSet ω = U := (Finset.mem_filter.mp hω).2
      have hcard_c : codeCommonCount ω =
          (Finset.univ.filter fun k : U ↦ ((ω k.1).1 && (ω k.1).2) = true).card := by
        rw [codeCommonCount]
        refine Finset.card_bij (fun k hk ↦ ⟨k, by
          have hmem : k ∈ codeUnionSet ω := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true] at hk
            simp [codeUnionSet, hk.1]
          exact hU ▸ hmem⟩) ?_ (fun _ _ _ _ h ↦ congrArg Subtype.val h) ?_
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
          exact hk
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          exact ⟨k.1, by simpa using hk, Subtype.eta k k.2⟩
      dsimp only [F, g]
      rw [codeUnionCount, hU, hcard_c]
    rw [Finset.sum_congr rfl heq_summand, sum_pairWeight_fiber_eq p U g, card_subtype_ne_ne' hij]
    congr 1
    simpa [g, Fintype.card_coe] using
      sum_condWeight_count_eq_integral_binomial (U := U) p (f · U.card)
  rw [Finset.sum_congr rfl fun U _ ↦ hU_term U]
  rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Finset W)))
      (t := Finset.Iic (n - 2)) (g := Finset.card)
      (fun U _ ↦ by
        rw [Finset.mem_Iic, ← card_subtype_ne_ne' hij]
        exact Finset.card_le_univ U)
      (fun U : Finset W ↦
        (pUnion p : ℝ) ^ U.card * (1 - (pUnion p : ℝ)) ^ ((n - 2) - U.card) *
          ∫ s : ℕ, f s U.card ∂Bin(U.card, pCond p))]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hcard_m : ∀ U ∈ Finset.univ.filter (fun U : Finset W ↦ U.card = m),
      (pUnion p : ℝ) ^ U.card * (1 - (pUnion p : ℝ)) ^ ((n - 2) - U.card) *
          ∫ s : ℕ, f s U.card ∂Bin(U.card, pCond p) =
        (pUnion p : ℝ) ^ m * (1 - (pUnion p : ℝ)) ^ ((n - 2) - m) *
          ∫ s : ℕ, f s m ∂Bin(m, pCond p) := by
    intro U hU
    rw [(Finset.mem_filter.mp hU).2]
  rw [Finset.sum_congr rfl hcard_m, Finset.sum_const, nsmul_eq_mul]
  have hpowerset :
      (Finset.univ.filter (fun U : Finset W ↦ U.card = m)).card = (n - 2).choose m := by
    have hfilter : Finset.univ.filter (fun U : Finset W ↦ U.card = m) =
        (Finset.univ : Finset W).powersetCard m := by
      ext U
      simp [Finset.mem_powersetCard]
    rw [hfilter, Finset.card_powersetCard, Finset.card_univ, card_subtype_ne_ne' hij]
  rw [hpowerset, ← mul_assoc, binomial_real_singleton]
  ring

/-- Exact joint point-mass probability for `(pairCommonCount G i j, pairUnionCount G i j)` under
`G(Fin n, p)`. -/
theorem binomialRandom_real_pairCommonCount_and_pairUnionCount {n : ℕ} (p : unitInterval)
    {i j : Fin n} (hij : i ≠ j) (s m : ℕ) :
    (G(Fin n, p)).real
        {G : SimpleGraph (Fin n) | pairCommonCount G i j = s ∧ pairUnionCount G i j = m} =
      (Bin(n - 2, pUnion p)).real {m} * (Bin(m, pCond p)).real {s} := by
  classical
  let f : ℕ → ℕ → ℝ := fun a b ↦ if a = s ∧ b = m then 1 else 0
  have h := integral_pairCommonCount_pairUnionCount p hij f
  have hind : (fun G : SimpleGraph (Fin n) ↦ f (pairCommonCount G i j) (pairUnionCount G i j)) =
      ({G : SimpleGraph (Fin n) | pairCommonCount G i j = s ∧ pairUnionCount G i j = m} :
        Set (SimpleGraph (Fin n))).indicator (fun _ ↦ (1 : ℝ)) := by
    ext G
    by_cases hG : pairCommonCount G i j = s ∧ pairUnionCount G i j = m <;> simp [f, hG]
  rw [hind, integral_indicator ((Set.toFinite _).measurableSet), setIntegral_const, smul_eq_mul,
    mul_one] at h
  rw [h]
  have hterm : ∀ k ∈ Finset.Iic (n - 2),
      (Bin(n - 2, pUnion p)).real {k} * ∫ a : ℕ, f a k ∂Bin(k, pCond p) =
        if k = m then (Bin(n - 2, pUnion p)).real {m} * (Bin(m, pCond p)).real {s} else 0 := by
    intro k _
    by_cases hk : k = m
    · subst hk
      simp only [↓reduceIte]
      congr 1
      have hind_s : (fun a : ℕ ↦ f a k) =
          ({s} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) := by
        ext a
        by_cases ha : a = s <;> simp [f, ha]
      rw [hind_s, integral_indicator (measurableSet_singleton s), setIntegral_const, smul_eq_mul,
        mul_one]
    · simp only [hk, ↓reduceIte, f, and_false, ↓reduceIte, integral_zero, mul_zero]
  rw [Finset.sum_congr rfl hterm]
  by_cases hm : m ≤ n - 2
  · simp [hm]
  · have hbin0 : (Bin(n - 2, pUnion p)).real {m} = 0 := by
      rw [binomial_real_singleton, Nat.choose_eq_zero_of_lt (lt_of_not_ge hm)]
      simp
    simp [hbin0]

/-- Nonvanishing of `G(Fin n, p) {G | pairUnionCount G i j = m}` in terms of `Bin(n - 2, pUnion p)`.
-/
theorem binomialRandom_pairUnionCount_ne_zero_iff {n : ℕ} (p : unitInterval) {i j : Fin n}
    (hij : i ≠ j) (m : ℕ) :
    G(Fin n, p) {G : SimpleGraph (Fin n) | pairUnionCount G i j = m} ≠ 0 ↔
      (Bin(n - 2, pUnion p)).real {m} ≠ 0 := by
  have hreal : (G(Fin n, p)).real {G : SimpleGraph (Fin n) | pairUnionCount G i j = m} =
      (Bin(n - 2, pUnion p)).real {m} := by
    exact (hasLaw_pairUnionCount_binomial p hij).measureReal_eq (measurableSet_singleton m)
  constructor
  · intro h0
    rw [← hreal, measureReal_def]
    exact (ENNReal.toReal_pos h0 (measure_ne_top _ _)).ne'
  · intro hbin h0
    apply hbin
    rw [← hreal, measureReal_def, h0, ENNReal.toReal_zero]

/-- For `0 < p < 1` and `m ≤ n - 2`, `{G | pairUnionCount G i j = m}` has nonzero probability under
`G(Fin n, p)`. -/
theorem binomialRandom_pairUnionCount_ne_zero {n : ℕ} {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) {i j : Fin n} (hij : i ≠ j) {m : ℕ} (hm : m ≤ n - 2) :
    G(Fin n, p) {G : SimpleGraph (Fin n) | pairUnionCount G i j = m} ≠ 0 := by
  rw [binomialRandom_pairUnionCount_ne_zero_iff p hij m, binomial_real_singleton]
  have hpU0 : 0 < (pUnion p : ℝ) := by
    rw [coe_pUnion]
    exact mul_pos hp0 (by linarith)
  have hpU1 : 0 < 1 - (pUnion p : ℝ) := by
    rw [one_sub_coe_pUnion]
    exact sq_pos_of_pos (sub_pos.mpr hp1)
  exact (mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hm)) (pow_pos hpU0 m))
    (pow_pos hpU1 _)).ne'

/-- Conditional on `{G | pairUnionCount G i j = m}`, `pairCommonCount G i j` follows
`Bin(m, pCond p)`. -/
theorem hasLaw_pairCommonCount_cond_pairUnionCount {n : ℕ} (p : unitInterval) {i j : Fin n}
    (hij : i ≠ j) {m : ℕ}
    (hm : G(Fin n, p) {G : SimpleGraph (Fin n) | pairUnionCount G i j = m} ≠ 0) :
    HasLaw (fun G : SimpleGraph (Fin n) ↦ pairCommonCount G i j) Bin(m, pCond p)
      ((G(Fin n, p))[|{G : SimpleGraph (Fin n) | pairUnionCount G i j = m}]) := by
  let A : Set (SimpleGraph (Fin n)) := {G | pairUnionCount G i j = m}
  have hmA : MeasurableSet A := (Set.toFinite A).measurableSet
  have hrealA : (G(Fin n, p)).real A ≠ 0 := by
    rw [measureReal_def]
    exact (ENNReal.toReal_pos hm (measure_ne_top _ _)).ne'
  have hrealA_eq : (G(Fin n, p)).real A = (Bin(n - 2, pUnion p)).real {m} :=
    (hasLaw_pairUnionCount_binomial p hij).measureReal_eq (measurableSet_singleton m)
  refine ⟨(measurable_pairCommonCount i j).aemeasurable, ?_⟩
  have : IsProbabilityMeasure ((G(Fin n, p))[|A]) := cond_isProbabilityMeasure hm
  refine Measure.ext_of_singleton fun s ↦ ?_
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _),
    ← ENNReal.ofReal_toReal (measure_ne_top Bin(m, pCond p) {s})]
  congr 1
  change (Measure.map (fun G ↦ pairCommonCount G i j) ((G(Fin n, p))[|A])).real {s} =
    Bin(m, pCond p).real {s}
  rw [map_measureReal_apply (measurable_pairCommonCount i j) (measurableSet_singleton s),
    measureReal_def, cond_apply hmA, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← measureReal_def, ← measureReal_def, Set.inter_comm A, ← div_eq_inv_mul]
  have hinter : ((fun G : SimpleGraph (Fin n) ↦ pairCommonCount G i j) ⁻¹' {s} ∩ A) =
      {G : SimpleGraph (Fin n) | pairCommonCount G i j = s ∧ pairUnionCount G i j = m} := by
    ext G
    simp [A]
  rw [hinter, binomialRandom_real_pairCommonCount_and_pairUnionCount p hij s m, hrealA_eq,
    mul_div_cancel_left₀ _ (hrealA_eq ▸ hrealA)]

/-- Conditional expectation of `pairCommonCount G i j` given `pairUnionCount G i j = m`. -/
theorem integral_pairCommonCount_cond_pairUnionCount {n : ℕ} (p : unitInterval) {i j : Fin n}
    (hij : i ≠ j) {m : ℕ}
    (hm : G(Fin n, p) {G : SimpleGraph (Fin n) | pairUnionCount G i j = m} ≠ 0) :
    ∫ G : SimpleGraph (Fin n), (pairCommonCount G i j : ℝ)
        ∂((G(Fin n, p))[|{G : SimpleGraph (Fin n) | pairUnionCount G i j = m}]) =
      (m : ℝ) * (p : ℝ) / (2 - (p : ℝ)) := by
  have hcast : HasLaw (fun G : SimpleGraph (Fin n) ↦ (pairCommonCount G i j : ℝ))
      Bin(ℝ, m, pCond p)
      ((G(Fin n, p))[|{G : SimpleGraph (Fin n) | pairUnionCount G i j = m}]) :=
    (⟨Measurable.of_discrete.aemeasurable, rfl⟩ :
      HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, m, pCond p) Bin(m, pCond p)).comp
      (hasLaw_pairCommonCount_cond_pairUnionCount p hij hm)
  rw [integral_of_hasLaw_binomial hcast, coe_pCond]
  ring

/-- Conditional variance of `pairCommonCount G i j` given `pairUnionCount G i j = m`. -/
theorem variance_pairCommonCount_cond_pairUnionCount {n : ℕ} (p : unitInterval) {i j : Fin n}
    (hij : i ≠ j) {m : ℕ}
    (hm : G(Fin n, p) {G : SimpleGraph (Fin n) | pairUnionCount G i j = m} ≠ 0) :
    Var[fun G : SimpleGraph (Fin n) ↦ (pairCommonCount G i j : ℝ);
        (G(Fin n, p))[|{G : SimpleGraph (Fin n) | pairUnionCount G i j = m}]] =
      2 * (m : ℝ) * (p : ℝ) * (1 - (p : ℝ)) / (2 - (p : ℝ)) ^ 2 := by
  have hcast : HasLaw (fun G : SimpleGraph (Fin n) ↦ (pairCommonCount G i j : ℝ))
      Bin(ℝ, m, pCond p)
      ((G(Fin n, p))[|{G : SimpleGraph (Fin n) | pairUnionCount G i j = m}]) :=
    (⟨Measurable.of_discrete.aemeasurable, rfl⟩ :
      HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, m, pCond p) Bin(m, pCond p)).comp
      (hasLaw_pairCommonCount_cond_pairUnionCount p hij hm)
  rw [TauCeti.Probability.variance_of_hasLaw_binomial hcast, coe_pCond_mul_one_sub_coe_pCond]
  ring

/-- Conditional expectation of `pairJaccardIndex p G i j` given `pairUnionCount G i j = m` equals
`p / (2 - p)` for every realizable count `m`. -/
theorem integral_pairJaccardIndex_cond_pairUnionCount {n : ℕ} (p : unitInterval) {i j : Fin n}
    (hij : i ≠ j) {m : ℕ}
    (hm : G(Fin n, p) {G : SimpleGraph (Fin n) | pairUnionCount G i j = m} ≠ 0) :
    ∫ G : SimpleGraph (Fin n), pairJaccardIndex p G i j
        ∂((G(Fin n, p))[|{G : SimpleGraph (Fin n) | pairUnionCount G i j = m}]) =
      (p : ℝ) / (2 - (p : ℝ)) := by
  let μcond := (G(Fin n, p))[|{G : SimpleGraph (Fin n) | pairUnionCount G i j = m}]
  have : IsProbabilityMeasure μcond := cond_isProbabilityMeasure hm
  have hae_mem : ∀ᵐ G ∂μcond, pairUnionCount G i j = m :=
    ae_cond_mem ((Set.toFinite _).measurableSet)
  by_cases hm0 : m = 0
  · subst hm0
    have hae : (fun G : SimpleGraph (Fin n) ↦ pairJaccardIndex p G i j) =ᵐ[μcond]
        fun _ ↦ (p : ℝ) / (2 - (p : ℝ)) := by
      filter_upwards [hae_mem] with G hG
      exact pairJaccardIndex_of_pairUnionCount_eq_zero p hG
    rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
  · have hae : (fun G : SimpleGraph (Fin n) ↦ pairJaccardIndex p G i j) =ᵐ[μcond]
        fun G ↦ (pairCommonCount G i j : ℝ) / (m : ℝ) := by
      filter_upwards [hae_mem] with G hG
      rw [pairJaccardIndex_of_pairUnionCount_ne_zero p (hG ▸ hm0), hG]
    rw [integral_congr_ae hae, integral_div, integral_pairCommonCount_cond_pairUnionCount p hij hm]
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
    field_simp [hm_ne]

end ConditionalPairCount

/-! ### 5. Exact expectation and variance of `pairJaccardIndex` -/

section ExactMoments

/-- Exact expectation of `pairJaccardIndex p G i j` under `G(Fin n, p)` for all distinct
`i ≠ j` in `Fin n` (which entails `2 ≤ n`) and `p : unitInterval`. -/
theorem integral_pairJaccardIndex {n : ℕ} (p : unitInterval) {i j : Fin n}
    (hij : i ≠ j) :
    ∫ G : SimpleGraph (Fin n), pairJaccardIndex p G i j ∂G(Fin n, p) =
      (p : ℝ) / (2 - (p : ℝ)) := by
  let f : ℕ → ℕ → ℝ :=
    fun s m ↦ if m = 0 then (p : ℝ) / (2 - (p : ℝ)) else (s : ℝ) / (m : ℝ)
  have hfun : (fun G : SimpleGraph (Fin n) ↦ pairJaccardIndex p G i j) =
      fun G ↦ f (pairCommonCount G i j) (pairUnionCount G i j) := by
    ext G
    rfl
  rw [hfun, integral_pairCommonCount_pairUnionCount p hij f]
  have hterm : ∀ m ∈ Finset.Iic (n - 2),
      (Bin(n - 2, pUnion p)).real {m} * ∫ s : ℕ, f s m ∂Bin(m, pCond p) =
        (Bin(n - 2, pUnion p)).real {m} * ((p : ℝ) / (2 - (p : ℝ))) := by
    intro m _
    congr 1
    by_cases hm0 : m = 0
    · subst hm0
      simp only [f, ↓reduceIte, integral_const, probReal_univ, one_smul]
    · simp only [f, hm0, ↓reduceIte, integral_div]
      have hcast : HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, m, pCond p) Bin(m, pCond p) :=
        ⟨Measurable.of_discrete.aemeasurable, rfl⟩
      rw [integral_of_hasLaw_binomial hcast, coe_pCond]
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
      field_simp [hm_ne]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  have hprob : ∑ m ∈ Finset.Iic (n - 2), (Bin(n - 2, pUnion p)).real {m} = 1 := by
    have h1 := integral_binomial (n := n - 2) (p := pUnion p) (fun _ : ℕ ↦ (1 : ℝ))
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h1
    simp_rw [binomial_real_singleton]
    exact h1.symm
  rw [hprob, one_mul]

/-- Exact second central moment of `pairJaccardIndex p G i j` around `p / (2 - p)` under
`G(Fin n, p)` for distinct `i ≠ j` in `Fin n` (which entails `2 ≤ n`). -/
theorem integral_sq_pairJaccardIndex_sub_eq {n : ℕ} (p : unitInterval) {i j : Fin n}
    (hij : i ≠ j) :
    ∫ G : SimpleGraph (Fin n),
        (pairJaccardIndex p G i j - (p : ℝ) / (2 - (p : ℝ))) ^ 2 ∂G(Fin n, p) =
      (2 * (p : ℝ) * (1 - (p : ℝ)) / (2 - (p : ℝ)) ^ 2) *
        ∑ m ∈ Finset.Icc 1 (n - 2), (1 / (m : ℝ)) * (Bin(n - 2, pUnion p)).real {m} := by
  let f : ℕ → ℕ → ℝ := fun s m ↦
    if m = 0 then 0 else ((s : ℝ) / (m : ℝ) - (p : ℝ) / (2 - (p : ℝ))) ^ 2
  have hfun : (fun G : SimpleGraph (Fin n) ↦
      (pairJaccardIndex p G i j - (p : ℝ) / (2 - (p : ℝ))) ^ 2) =
      fun G ↦ f (pairCommonCount G i j) (pairUnionCount G i j) := by
    ext G
    by_cases hT : pairUnionCount G i j = 0
    · simp [f, hT]
    · simp [f, pairJaccardIndex_of_pairUnionCount_ne_zero p hT, hT]
  rw [hfun, integral_pairCommonCount_pairUnionCount p hij f]
  have hsplit : Finset.Iic (n - 2) = insert 0 (Finset.Icc 1 (n - 2)) := by
    ext m
    simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have h0 : (Bin(n - 2, pUnion p)).real {0} * ∫ s : ℕ, f s 0 ∂Bin(0, pCond p) = 0 := by
    simp [f]
  rw [h0, zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_pos : 0 < m := (Finset.mem_Icc.mp hm).1
  have hm0 : m ≠ 0 := hm_pos.ne'
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
  have hint_m : ∫ s : ℕ, f s m ∂Bin(m, pCond p) =
      (2 * (p : ℝ) * (1 - (p : ℝ)) / (2 - (p : ℝ)) ^ 2) * (1 / (m : ℝ)) := by
    have hcast : HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, m, pCond p) Bin(m, pCond p) :=
      ⟨Measurable.of_discrete.aemeasurable, rfl⟩
    have hpt : (fun s : ℕ ↦ f s m) =
        fun s : ℕ ↦ (1 / (m : ℝ) ^ 2) * ((s : ℝ) - (m : ℝ) * (pCond p : ℝ)) ^ 2 := by
      ext s
      simp only [f, hm0, ↓reduceIte, coe_pCond]
      field_simp [hm_ne]
    rw [hpt, integral_const_mul]
    have hvar_int : ∫ s : ℕ, ((s : ℝ) - (m : ℝ) * (pCond p : ℝ)) ^ 2 ∂Bin(m, pCond p) =
        (pCond p : ℝ) * (1 - (pCond p : ℝ)) * (m : ℝ) := by
      have hmeas : Measurable (fun x : ℝ ↦ (x - (m : ℝ) * (pCond p : ℝ)) ^ 2) :=
        (measurable_id.sub measurable_const).pow_const 2
      have hmap :
          ∫ s : ℕ, ((s : ℝ) - (m : ℝ) * (pCond p : ℝ)) ^ 2 ∂Bin(m, pCond p) =
            ∫ x : ℝ, (x - (m : ℝ) * (pCond p : ℝ)) ^ 2 ∂Bin(ℝ, m, pCond p) :=
        hcast.integral_comp hmeas.stronglyMeasurable.aestronglyMeasurable
      have hmean : ∫ x : ℝ, x ∂Bin(ℝ, m, pCond p) = (m : ℝ) * (pCond p : ℝ) := by
        simpa only [id_eq, mul_comm] using
          integral_of_hasLaw_binomial (HasLaw.id (μ := Bin(ℝ, m, pCond p)))
      have hvar := variance_eq_integral (μ := Bin(ℝ, m, pCond p)) aemeasurable_id
      simp only [id_eq, hmean] at hvar
      rw [hmap, ← hvar]
      exact TauCeti.Probability.variance_id_map_cast_binomial m (pCond p)
    rw [hvar_int, coe_pCond_mul_one_sub_coe_pCond]
    field_simp [hm_ne]
  rw [hint_m]
  ring

/-- Exact variance of `pairJaccardIndex p G i j` under `G(Fin n, p)` for distinct `i ≠ j` in
`Fin n` (which entails `2 ≤ n`) and `p : unitInterval`. -/
theorem variance_pairJaccardIndex_eq {n : ℕ} (p : unitInterval) {i j : Fin n} (hij : i ≠ j) :
    Var[fun G : SimpleGraph (Fin n) ↦ pairJaccardIndex p G i j; G(Fin n, p)] =
      (2 * (p : ℝ) * (1 - (p : ℝ)) / (2 - (p : ℝ)) ^ 2) *
        ∑ m ∈ Finset.Icc 1 (n - 2), (1 / (m : ℝ)) * (Bin(n - 2, pUnion p)).real {m} := by
  rw [variance_eq_integral (measurable_pairJaccardIndex p i j).aemeasurable,
    integral_pairJaccardIndex p hij, integral_sq_pairJaccardIndex_sub_eq p hij]

end ExactMoments

/-! ### 6. Proposition 1: expectation, variance asymptotic, and convergence in probability -/

section Proposition1

/-- Exact expectation of `pairJaccardIndex p G i j`: for distinct `i ≠ j` in `Fin n` (which
entails `2 ≤ n`) and `p : unitInterval`, `E[J_{ij}^{(n)}] = p / (2 - p)`. -/
theorem proposition1_expectation {n : ℕ} (p : unitInterval) {i j : Fin n} (hij : i ≠ j) :
    ∫ G : SimpleGraph (Fin n), pairJaccardIndex p G i j ∂G(Fin n, p) =
      (p : ℝ) / (2 - (p : ℝ)) :=
  integral_pairJaccardIndex p hij

private lemma tendsto_natCast_of_tendsto_mul_unitInterval {p : ℕ → unitInterval}
    (hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) atTop atTop) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := by
  refine tendsto_atTop_mono (fun n ↦ ?_) hp
  exact mul_le_of_le_one_right (Nat.cast_nonneg n) (unitInterval.le_one (p n))

private lemma tendsto_sub_two_mul_pUnion {p : ℕ → unitInterval}
    (hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) atTop atTop) :
    Tendsto (fun n : ℕ ↦ ((n - 2 : ℕ) : ℝ) * (pUnion (p n) : ℝ)) atTop atTop := by
  have hn_top := tendsto_natCast_of_tendsto_mul_unitInterval hp
  have hhalf : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * ((n : ℝ) * (p n : ℝ))) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num) hp
  refine tendsto_atTop_mono' atTop ?_ hhalf
  filter_upwards [hn_top.eventually_ge_atTop 4] with n hn4
  have hn4' : (4 : ℕ) ≤ n := by exact_mod_cast hn4
  have hn2 : 2 ≤ n := by omega
  have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := Nat.cast_sub hn2
  have hhalf_n : (1 / 2 : ℝ) * (n : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := by
    rw [hcast]
    linarith
  have hpU_ge : (p n : ℝ) ≤ (pUnion (p n) : ℝ) := by
    rw [coe_pUnion]
    have h2sub : 1 ≤ 2 - (p n : ℝ) := by linarith [unitInterval.le_one (p n)]
    exact le_mul_of_one_le_right (unitInterval.nonneg (p n)) h2sub
  have hp_nn : 0 ≤ (p n : ℝ) := unitInterval.nonneg (p n)
  calc
    (1 / 2 : ℝ) * ((n : ℝ) * (p n : ℝ)) = ((1 / 2 : ℝ) * (n : ℝ)) * (p n : ℝ) := by ring
    _ ≤ ((n - 2 : ℕ) : ℝ) * (p n : ℝ) := mul_le_mul_of_nonneg_right hhalf_n hp_nn
    _ ≤ ((n - 2 : ℕ) : ℝ) * (pUnion (p n) : ℝ) :=
        mul_le_mul_of_nonneg_left hpU_ge (Nat.cast_nonneg _)

/-- Asymptotic expansion of the first inverse moment of `Bin(n - 2, pUnion (p n))` as
`n * p n → ∞`. -/
theorem inv_moment_pUnion_asymptotic {p : ℕ → unitInterval}
    (hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) atTop atTop) :
    (fun n : ℕ ↦
        (∑ m ∈ Finset.Icc 1 (n - 2), (1 / (m : ℝ)) * (Bin(n - 2, pUnion (p n))).real {m}) -
          1 / ((n : ℝ) * (p n : ℝ) * (2 - (p n : ℝ)))) =O[atTop]
      (fun n : ℕ ↦ 1 / ((n : ℝ) * (p n : ℝ)) ^ 2) := by
  have hsub_top := tendsto_sub_two_mul_pUnion hp
  have hn_top := tendsto_natCast_of_tendsto_mul_unitInterval hp
  have hbin := binomial_inv_moment_asymptotic_seq (m := fun n ↦ n - 2) (p := fun n ↦ pUnion (p n))
    hsub_top
  have hbin' :
      (fun n : ℕ ↦
          (∑ m ∈ Finset.Icc 1 (n - 2), (1 / (m : ℝ)) * (Bin(n - 2, pUnion (p n))).real {m}) -
            1 / (((n - 2 : ℕ) : ℝ) * (pUnion (p n) : ℝ))) =O[atTop]
        (fun n : ℕ ↦ 1 / ((n : ℝ) * (p n : ℝ)) ^ 2) := by
    refine hbin.trans (Asymptotics.isBigO_iff.mpr ⟨4, ?_⟩)
    filter_upwards [hn_top.eventually_ge_atTop 4, hp.eventually_gt_atTop 0] with n hn4 hnp0
    have hn4' : (4 : ℕ) ≤ n := by exact_mod_cast hn4
    have hn2 : 2 ≤ n := by omega
    have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := Nat.cast_sub hn2
    have hhalf_n : (1 / 2 : ℝ) * (n : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := by
      rw [hcast]
      linarith
    have hpU_ge : (p n : ℝ) ≤ (pUnion (p n) : ℝ) := by
      rw [coe_pUnion]
      exact le_mul_of_one_le_right (unitInterval.nonneg (p n))
        (by linarith [unitInterval.le_one (p n)])
    have hden_ge : (1 / 2 : ℝ) * ((n : ℝ) * (p n : ℝ)) ≤
        ((n - 2 : ℕ) : ℝ) * (pUnion (p n) : ℝ) := by
      calc
        (1 / 2 : ℝ) * ((n : ℝ) * (p n : ℝ)) = ((1 / 2 : ℝ) * (n : ℝ)) * (p n : ℝ) := by ring
        _ ≤ ((n - 2 : ℕ) : ℝ) * (p n : ℝ) :=
            mul_le_mul_of_nonneg_right hhalf_n (unitInterval.nonneg (p n))
        _ ≤ ((n - 2 : ℕ) : ℝ) * (pUnion (p n) : ℝ) :=
            mul_le_mul_of_nonneg_left hpU_ge (Nat.cast_nonneg _)
    have hsq_le : ((1 / 2 : ℝ) * ((n : ℝ) * (p n : ℝ))) ^ 2 ≤
        (((n - 2 : ℕ) : ℝ) * (pUnion (p n) : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hden_ge 2
    have hpos_left : 0 < ((1 / 2 : ℝ) * ((n : ℝ) * (p n : ℝ))) ^ 2 := by positivity
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have hinv := one_div_le_one_div_of_le hpos_left hsq_le
    calc
      1 / (((n - 2 : ℕ) : ℝ) * (pUnion (p n) : ℝ)) ^ 2
          ≤ 1 / ((1 / 2 : ℝ) * ((n : ℝ) * (p n : ℝ))) ^ 2 := hinv
      _ = 4 * (1 / ((n : ℝ) * (p n : ℝ)) ^ 2) := by ring
  have hshift :
      (fun n : ℕ ↦
          1 / (((n - 2 : ℕ) : ℝ) * (pUnion (p n) : ℝ)) -
            1 / ((n : ℝ) * (p n : ℝ) * (2 - (p n : ℝ)))) =O[atTop]
        (fun n : ℕ ↦ 1 / ((n : ℝ) * (p n : ℝ)) ^ 2) := by
    refine Asymptotics.isBigO_iff.mpr ⟨4, ?_⟩
    filter_upwards [hn_top.eventually_ge_atTop 4, hp.eventually_gt_atTop 0] with n hn4 hnp0
    have hn4' : (4 : ℕ) ≤ n := by exact_mod_cast hn4
    have hn2 : 2 ≤ n := by omega
    have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := Nat.cast_sub hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hp_pos : (0 : ℝ) < (p n : ℝ) := (mul_pos_iff_of_pos_left hn_pos).mp hnp0
    have h2p_ge : 1 ≤ 2 - (p n : ℝ) := by linarith [unitInterval.le_one (p n)]
    have hm2_ge : (n : ℝ) / 2 ≤ (n : ℝ) - 2 := by linarith
    have hm2_pos : 0 < (n : ℝ) - 2 := by linarith
    have hdiff_eq :
        1 / (((n - 2 : ℕ) : ℝ) * (pUnion (p n) : ℝ)) -
          1 / ((n : ℝ) * (p n : ℝ) * (2 - (p n : ℝ))) =
        2 / ((n : ℝ) * ((n : ℝ) - 2) * (p n : ℝ) * (2 - (p n : ℝ))) := by
      rw [hcast, coe_pUnion]
      field_simp [hn_pos.ne', hm2_pos.ne', hp_pos.ne', (by positivity : 2 - (p n : ℝ) ≠ 0)]
      ring
    rw [hdiff_eq, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have hp_sq : (p n : ℝ) ^ 2 ≤ (p n : ℝ) := by
      nlinarith [unitInterval.nonneg (p n), unitInterval.le_one (p n)]
    have hden_ge :
        ((n : ℝ) * (p n : ℝ)) ^ 2 / 2 ≤
          (n : ℝ) * ((n : ℝ) - 2) * (p n : ℝ) * (2 - (p n : ℝ)) := by
      have h1 : ((n : ℝ) / 2) * (p n : ℝ) ^ 2 ≤ ((n : ℝ) - 2) * (p n : ℝ) :=
        mul_le_mul hm2_ge hp_sq (sq_nonneg _) (by positivity)
      calc
        ((n : ℝ) * (p n : ℝ)) ^ 2 / 2
            = (n : ℝ) * (((n : ℝ) / 2) * (p n : ℝ) ^ 2) * 1 := by ring
        _ ≤ (n : ℝ) * (((n : ℝ) - 2) * (p n : ℝ)) * (2 - (p n : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 hn_pos.le) h2p_ge zero_le_one (by positivity)
        _ = (n : ℝ) * ((n : ℝ) - 2) * (p n : ℝ) * (2 - (p n : ℝ)) := by ring
    have hinv := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by positivity) hden_ge
    calc
      2 / ((n : ℝ) * ((n : ℝ) - 2) * (p n : ℝ) * (2 - (p n : ℝ)))
          ≤ 2 / (((n : ℝ) * (p n : ℝ)) ^ 2 / 2) := hinv
      _ = 4 * (1 / ((n : ℝ) * (p n : ℝ)) ^ 2) := by ring
  simpa using hbin'.add hshift

/-- Asymptotic variance formula for `pairJaccardIndex`: as `n * p n → ∞`,
`Var[J_{ij}^{(n)}] = 2 * (1 - p n) / (n * (2 - p n) ^ 3) * (1 + O(1 / (n * p n)))`. -/
theorem proposition1_variance_asymptotic {p : ℕ → unitInterval}
    (hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) atTop atTop)
    {i j : ∀ {n : ℕ}, 2 ≤ n → Fin n} (hij : ∀ {n} (hn : 2 ≤ n), i hn ≠ j hn) :
    (fun n : ℕ ↦
        if hn : 2 ≤ n then
          Var[fun G : SimpleGraph (Fin n) ↦ pairJaccardIndex (p n) G (i hn) (j hn);
              G(Fin n, p n)] -
            2 * (1 - (p n : ℝ)) / ((n : ℝ) * (2 - (p n : ℝ)) ^ 3)
        else 0) =O[atTop]
      (fun n : ℕ ↦
        (2 * (1 - (p n : ℝ)) / ((n : ℝ) * (2 - (p n : ℝ)) ^ 3)) /
          ((n : ℝ) * (p n : ℝ))) := by
  have hn_top := tendsto_natCast_of_tendsto_mul_unitInterval hp
  obtain ⟨C, hC⟩ := (inv_moment_pUnion_asymptotic hp).bound
  have hCnn : 0 ≤ C := by
    obtain ⟨n, hn⟩ := (hC.and (hp.eventually_gt_atTop 0)).exists
    have hpos : 0 < ‖1 / ((n : ℝ) * (p n : ℝ)) ^ 2‖ := by
      rw [Real.norm_of_nonneg (by positivity)]
      exact div_pos one_pos (sq_pos_of_pos hn.2)
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hn.1) hpos
  refine Asymptotics.isBigO_iff.mpr ⟨2 * C, ?_⟩
  filter_upwards [hC, hn_top.eventually_ge_atTop 2, hp.eventually_gt_atTop 0] with n hCn hn2 hnp0
  have hn2' : 2 ≤ n := by exact_mod_cast hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hp_pos : (0 : ℝ) < (p n : ℝ) := (mul_pos_iff_of_pos_left hn_pos).mp hnp0
  have h2p_pos : 0 < 2 - (p n : ℝ) := by linarith [unitInterval.le_one (p n)]
  have h2p_le : 2 - (p n : ℝ) ≤ 2 := by linarith [unitInterval.nonneg (p n)]
  have h1p_nn : 0 ≤ 1 - (p n : ℝ) := sub_nonneg.mpr (unitInterval.le_one (p n))
  simp only [hn2', ↓reduceDIte]
  rw [variance_pairJaccardIndex_eq (p n) (hij hn2')]
  let c : ℝ := 2 * (p n : ℝ) * (1 - (p n : ℝ)) / (2 - (p n : ℝ)) ^ 2
  have hc_nn : 0 ≤ c := by positivity
  have hlead : 2 * (1 - (p n : ℝ)) / ((n : ℝ) * (2 - (p n : ℝ)) ^ 3) =
      c * (1 / ((n : ℝ) * (p n : ℝ) * (2 - (p n : ℝ)))) := by
    dsimp only [c]
    field_simp [hn_pos.ne', hp_pos.ne', h2p_pos.ne']
  have hrhs_nn : 0 ≤ (2 * (1 - (p n : ℝ)) / ((n : ℝ) * (2 - (p n : ℝ)) ^ 3)) /
      ((n : ℝ) * (p n : ℝ)) := by positivity
  conv_lhs => rw [hlead, ← mul_sub, norm_mul, Real.norm_of_nonneg hc_nn]
  rw [Real.norm_of_nonneg hrhs_nn]
  have hcn_le : c * (1 / ((n : ℝ) * (p n : ℝ)) ^ 2) ≤
      2 * ((2 * (1 - (p n : ℝ)) / ((n : ℝ) * (2 - (p n : ℝ)) ^ 3)) / ((n : ℝ) * (p n : ℝ))) := by
    have heq_rhs :
        c * (1 / ((n : ℝ) * (p n : ℝ)) ^ 2) =
          (2 - (p n : ℝ)) *
            ((2 * (1 - (p n : ℝ)) / ((n : ℝ) * (2 - (p n : ℝ)) ^ 3)) / ((n : ℝ) * (p n : ℝ))) := by
      dsimp only [c]
      field_simp [hn_pos.ne', hp_pos.ne', h2p_pos.ne']
    rw [heq_rhs]
    exact mul_le_mul_of_nonneg_right h2p_le hrhs_nn
  have hnorm_rhs : ‖1 / ((n : ℝ) * (p n : ℝ)) ^ 2‖ = 1 / ((n : ℝ) * (p n : ℝ)) ^ 2 :=
    Real.norm_of_nonneg (by positivity)
  rw [hnorm_rhs] at hCn
  calc
    c * ‖(∑ m ∈ Finset.Icc 1 (n - 2), (1 / (m : ℝ)) * (Bin(n - 2, pUnion (p n))).real {m}) -
          1 / ((n : ℝ) * (p n : ℝ) * (2 - (p n : ℝ)))‖
        ≤ c * (C * (1 / ((n : ℝ) * (p n : ℝ)) ^ 2)) :=
          mul_le_mul_of_nonneg_left hCn hc_nn
    _ = C * (c * (1 / ((n : ℝ) * (p n : ℝ)) ^ 2)) := by ring
    _ ≤ C * (2 * ((2 * (1 - (p n : ℝ)) / ((n : ℝ) * (2 - (p n : ℝ)) ^ 3)) /
          ((n : ℝ) * (p n : ℝ)))) :=
          mul_le_mul_of_nonneg_left hcn_le hCnn
    _ = 2 * C * ((2 * (1 - (p n : ℝ)) / ((n : ℝ) * (2 - (p n : ℝ)) ^ 3)) /
          ((n : ℝ) * (p n : ℝ))) := by ring

/-- Convergence in probability of `pairJaccardIndex`: as `n * p n → ∞`,
`pairJaccardIndex (p n) G - p n / (2 - p n)` converges to `0` in probability under `G(Fin n, p n)`.
-/
theorem proposition1_tendstoInProbability {p : ℕ → unitInterval}
    (hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) atTop atTop)
    {i j : ∀ {n : ℕ}, 2 ≤ n → Fin n} (hij : ∀ {n} (hn : 2 ≤ n), i hn ≠ j hn)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦
        (G(Fin n, p n)).real {G : SimpleGraph (Fin n) |
          ∃ hn : 2 ≤ n,
            ε < |pairJaccardIndex (p n) G (i hn) (j hn) - (p n : ℝ) / (2 - (p n : ℝ))|})
      atTop (𝓝 0) := by
  have hn_top := tendsto_natCast_of_tendsto_mul_unitInterval hp
  let v : ℕ → ℝ := fun n ↦
    if hn : 2 ≤ n then
      Var[fun G : SimpleGraph (Fin n) ↦ pairJaccardIndex (p n) G (i hn) (j hn); G(Fin n, p n)]
    else 0
  have hv_tend : Tendsto v atTop (𝓝 0) := by
    have hlead0 : Tendsto (fun n : ℕ ↦
        2 * (1 - (p n : ℝ)) / ((n : ℝ) * (2 - (p n : ℝ)) ^ 3)) atTop (𝓝 0) := by
      have h2n : Tendsto (fun n : ℕ ↦ (2 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hn_top
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2n
        (Eventually.of_forall fun n ↦ by
          have h1p : 0 ≤ 1 - (p n : ℝ) := sub_nonneg.mpr (unitInterval.le_one (p n))
          have h2p : 0 ≤ 2 - (p n : ℝ) := by linarith [unitInterval.le_one (p n)]
          positivity)
        ?_
      filter_upwards [hn_top.eventually_gt_atTop 0] with n hn0
      have h1p_le : 1 - (p n : ℝ) ≤ 1 := sub_le_self 1 (unitInterval.nonneg (p n))
      have h2p_ge : 1 ≤ (2 - (p n : ℝ)) ^ 3 :=
        one_le_pow₀ (by linarith [unitInterval.le_one (p n)])
      calc
        2 * (1 - (p n : ℝ)) / ((n : ℝ) * (2 - (p n : ℝ)) ^ 3)
            ≤ 2 * 1 / ((n : ℝ) * 1) := by
              gcongr
        _ = 2 / (n : ℝ) := by ring
    let diff : ℕ → ℝ := fun n ↦
      if hn : 2 ≤ n then
        Var[fun G : SimpleGraph (Fin n) ↦ pairJaccardIndex (p n) G (i hn) (j hn); G(Fin n, p n)] -
          2 * (1 - (p n : ℝ)) / ((n : ℝ) * (2 - (p n : ℝ)) ^ 3)
      else 0
    have hrem0 : Tendsto diff atTop (𝓝 0) := by
      have hbound0 : Tendsto (fun n : ℕ ↦
          (2 * (1 - (p n : ℝ)) / ((n : ℝ) * (2 - (p n : ℝ)) ^ 3)) /
            ((n : ℝ) * (p n : ℝ))) atTop (𝓝 0) := by
        simpa using hlead0.div_atTop hp
      exact (proposition1_variance_asymptotic hp hij).trans_tendsto hbound0
    have hev : ∀ᶠ n in atTop,
        diff n + 2 * (1 - (p n : ℝ)) / ((n : ℝ) * (2 - (p n : ℝ)) ^ 3) = v n := by
      filter_upwards [hn_top.eventually_ge_atTop 2] with n hn2
      have hn2' : 2 ≤ n := by exact_mod_cast hn2
      simp [diff, v, hn2']
    simpa using (hrem0.add hlead0).congr' hev
  have hdiv_tend : Tendsto (fun n : ℕ ↦ v n / ε ^ 2) atTop (𝓝 0) := by
    simpa using hv_tend.div_const (ε ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiv_tend
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hn_top.eventually_ge_atTop 2] with n hn2
  have hn2' : 2 ≤ n := by exact_mod_cast hn2
  let Y : SimpleGraph (Fin n) → ℝ :=
    fun G ↦ pairJaccardIndex (p n) G (i hn2') (j hn2') - (p n : ℝ) / (2 - (p n : ℝ))
  have hsub : {G : SimpleGraph (Fin n) |
      ∃ hn : 2 ≤ n,
        ε < |pairJaccardIndex (p n) G (i hn) (j hn) - (p n : ℝ) / (2 - (p n : ℝ))|} ⊆
      {G : SimpleGraph (Fin n) | ε ≤ ‖Y G‖} := by
    intro G ⟨hn, hG⟩
    exact hG.le.trans (by simp [Y, Real.norm_eq_abs])
  have hcheb := TauCeti.meas_ge_le_integral_norm_sq_div_sq
    (integrable_binomialRandom_fun (p n) (fun G ↦ ‖Y G‖ ^ 2)) hε
  have hint_eq : ∫ G : SimpleGraph (Fin n), ‖Y G‖ ^ 2 ∂G(Fin n, p n) = v n := by
    have hsq : (fun G : SimpleGraph (Fin n) ↦ ‖Y G‖ ^ 2) =
        fun G ↦ (pairJaccardIndex (p n) G (i hn2') (j hn2') - (p n : ℝ) / (2 - (p n : ℝ))) ^ 2 := by
      ext G
      simp [Y, Real.norm_eq_abs, sq_abs]
    rw [hsq, integral_sq_pairJaccardIndex_sub_eq (p n) (hij hn2'),
      ← variance_pairJaccardIndex_eq (p n) (hij hn2')]
    simp [v, hn2']
  have hcheb_real :
      (G(Fin n, p n)).real {G : SimpleGraph (Fin n) | ε ≤ ‖Y G‖} ≤ v n / ε ^ 2 := by
    have hnn : 0 ≤ v n / ε ^ 2 := by
      rw [← hint_eq]
      exact div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg ε)
    have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
    rwa [← measureReal_def, hint_eq, ENNReal.toReal_ofReal hnn] at htoReal
  exact (measureReal_mono hsub).trans hcheb_real

end Proposition1

end Papers.arxiv_2311_09804
