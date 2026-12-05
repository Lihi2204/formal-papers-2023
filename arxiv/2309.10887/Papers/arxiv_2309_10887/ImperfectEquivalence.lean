module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wilfred Salmon, Sergii Strelchuk, Tom Gur,
   "Provable Advantage in Quantum PAC Learning", arXiv:2309.10887,
   https://arxiv.org/abs/2309.10887. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_10887.Defs
public import Papers.arxiv_2309_10887.GroverSubroutine
public import Mathlib.Probability.ProbabilityMassFunction.Basic
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.Product
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4: PAC Learning with Imperfect Equivalence Queries

Formalization of Section 4 of Salmon–Strelchuk–Gur (arXiv:2309.10887):

- **Definition 4.1** (`idealEquivQuery`): ideal equivalence query oracle.
- **Definition 4.2** (`IsImperfectEquivOracle`): imperfect equivalence query oracle, plus the bridge
  `groverIEQ_isImperfectEquivOracle` instantiating it from Algorithm 1 (Theorem 3.2).
- **Definition 4.3** (`weightedMajorityVote`): weighted majority vote classifier.
- **Definition 4.4** (`Transcript`, `Transcript.timeSpentDist`, `Transcript.feasibleSet`,
  `Transcript.infeasibleSet`): transcript, time-spent distribution, and feasible/infeasible sets.
- **Algorithm 2** (`EqQueryTree`, `runIdealEq`, `runImperfectEqTrace`, `runImperfectEqAlg`):
  simulation of an ideal equivalence-query learner using repeated imperfect equivalence queries and
  a weighted majority vote fallback.
- **Lemma 4.5** (`imperfectEq_feasible_queries_le`, `lem:feasible_bound`): at most
  `2 T_E / p + (1 / (2 p²)) log (1 / δ)` imperfect queries are spent on feasible hypotheses with
  probability at least `1 - δ`.
- **Lemma 4.6** (`classifierDist_weightedMajorityVote_lt`, `lem:maj_vote_good`): if at least
  `2 R / 3` imperfect queries are spent on infeasible hypotheses, the weighted majority vote has
  error strictly less than `4 ε`.
- **Theorem 4.7** (`imperfectEq_pac_guarantee`): with imperfect query budget
  `R = 3 * ⌈2 T_E / p + (1 / (2 p²)) log (1 / δ)⌉₊`, Algorithm 2 outputs a `4 ε`-approximately
  correct hypothesis with probability at least `(1 - δ)² ≥ 1 - 2 δ`.
-/

public section

namespace Papers.arxiv_2309_10887

open scoped ENNReal
open Finset Cslib.Probability.PMF

section IdealAndImperfectOracle

variable {X : Type*} [Fintype X]

/-- `ℝ≥0∞`-valued disagreement mass `D({x | h x ≠ c x})`. -/
noncomputable def disagreeMass (D : PMF X) (h c : X → Bool) : ℝ≥0∞ :=
  D.toOuterMeasure {x | h x ≠ c x}

omit [Fintype X] in
theorem disagreeMass_eq_toOuterMeasure (D : PMF X) (h c : X → Bool) :
    disagreeMass D h c = D.toOuterMeasure {x | h x ≠ c x} := by
  rfl

omit [Fintype X] in
theorem disagreeMass_ne_top (D : PMF X) (h c : X → Bool) :
    disagreeMass D h c ≠ ⊤ :=
  toOuterMeasure_ne_top D _

omit [Fintype X] in
theorem disagreeMass_le_one (D : PMF X) (h c : X → Bool) :
    disagreeMass D h c ≤ 1 :=
  toOuterMeasure_le_one D _

private theorem classifierDist_eq_sum (D : PMF X) (h c : X → Bool) :
    classifierDist D h c = ∑ x : X, if h x ≠ c x then (D x).toReal else 0 := by
  classical
  rw [← ENNReal.toReal_ofReal (classifierDist_nonneg D h c), classifierDist_eq_toOuterMeasure,
    toOuterMeasure_apply_toReal]
  refine sum_congr rfl fun x _ => by simp

theorem disagreeMass_toReal (D : PMF X) (h c : X → Bool) :
    (disagreeMass D h c).toReal = classifierDist D h c := by
  classical
  rw [disagreeMass, toOuterMeasure_apply_toReal, classifierDist_eq_sum]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : h x ≠ c x <;> simp [hx]

theorem disagreeMass_eq_ofReal (D : PMF X) (h c : X → Bool) :
    disagreeMass D h c = ENNReal.ofReal (classifierDist D h c) := by
  rw [← disagreeMass_toReal, ENNReal.ofReal_toReal (disagreeMass_ne_top D h c)]

theorem disagreeMass_eq_zero_iff (D : PMF X) (h c : X → Bool) :
    disagreeMass D h c = 0 ↔ classifierDist D h c = 0 := by
  rw [← disagreeMass_toReal, ENNReal.toReal_eq_zero_iff]
  simp [disagreeMass_ne_top]

/-- **Definition 4.1**: ideal equivalence query oracle. Returns `none` ("YES") when
`classifierDist D h c = 0` (in particular whenever `h = c`), and otherwise returns a labelled
counterexample `some (x, c x)` with `h x ≠ c x` drawn with probability `D x / D({y | h y ≠ c y})`.
-/
noncomputable def idealEquivQuery (D : PMF X) (c h : X → Bool) : PMF (Option (X × Bool)) := by
  classical
  exact if h0 : disagreeMass D h c = 0 then
    PMF.pure none
  else
    PMF.ofFintype
      (fun o => match o with
        | none => 0
        | some (x, b) => if b = c x ∧ h x ≠ c x then D x / disagreeMass D h c else 0)
      (by
        rw [Fintype.sum_option, zero_add, Fintype.sum_prod_type]
        have hinner : ∀ x : X,
            ∑ b : Bool, (if b = c x ∧ h x ≠ c x then D x / disagreeMass D h c else 0) =
              if h x ≠ c x then D x / disagreeMass D h c else 0 := by
          intro x
          rw [Fintype.sum_bool]
          cases h x <;> cases c x <;> simp
        simp_rw [hinner, div_eq_mul_inv]
        have hite : ∀ x : X,
            (if h x ≠ c x then D x * (disagreeMass D h c)⁻¹ else 0) =
              (if h x ≠ c x then D x else 0) * (disagreeMass D h c)⁻¹ := by
          intro x; by_cases hx : h x ≠ c x <;> simp [hx]
        simp_rw [hite, ← sum_mul, ← div_eq_mul_inv]
        have hnum : (∑ x : X, if h x ≠ c x then D x else 0) = disagreeMass D h c := by
          rw [disagreeMass, PMF.toOuterMeasure_apply_fintype]
          refine sum_congr rfl fun x _ => ?_
          by_cases hx : h x ≠ c x <;> simp [hx]
        rw [hnum, ENNReal.div_self h0 (disagreeMass_ne_top D h c)])

theorem idealEquivQuery_of_dist_zero (D : PMF X) (c h : X → Bool)
    (h0 : classifierDist D h c = 0) :
    idealEquivQuery D c h = PMF.pure none := by
  classical
  have hd0 : disagreeMass D h c = 0 := (disagreeMass_eq_zero_iff D h c).mpr h0
  simp [idealEquivQuery, hd0]

theorem idealEquivQuery_none_of_dist_pos (D : PMF X) (c h : X → Bool)
    (hpos : 0 < classifierDist D h c) :
    idealEquivQuery D c h none = 0 := by
  classical
  have hd0 : disagreeMass D h c ≠ 0 := by
    rw [ne_eq, disagreeMass_eq_zero_iff]; exact hpos.ne'
  simp [idealEquivQuery, hd0]

theorem idealEquivQuery_some_apply (D : PMF X) (c h : X → Bool) (x : X) (b : Bool) :
    idealEquivQuery D c h (some (x, b)) =
      if b = c x ∧ h x ≠ c x then D x / disagreeMass D h c else 0 := by
  classical
  by_cases hd0 : disagreeMass D h c = 0
  · simp only [idealEquivQuery, hd0, ↓reduceDIte, PMF.pure_apply, reduceCtorEq, ↓reduceIte]
    split_ifs with hcond
    · have hDx0 : D x = 0 := by
        have hle : D x ≤ disagreeMass D h c := by
          rw [disagreeMass, PMF.toOuterMeasure_apply_fintype]
          have hmem : x ∈ (univ : Finset X) := mem_univ x
          calc D x = ({y : X | h y ≠ c y}).indicator D x := by simp [hcond.2]
            _ ≤ ∑ y : X, ({y : X | h y ≠ c y}).indicator D y :=
              single_le_sum (f := fun y => ({y : X | h y ≠ c y}).indicator D y)
                (fun _ _ => zero_le) hmem
        exact le_antisymm (hle.trans hd0.le) zero_le
      simp [hDx0]
    · rfl
  · simp [idealEquivQuery, hd0]

theorem idealEquivQuery_support_some (D : PMF X) (c h : X → Bool) {x : X} {b : Bool}
    (hmem : some (x, b) ∈ (idealEquivQuery D c h).support) :
    b = c x ∧ h x ≠ c x ∧ x ∈ D.support := by
  rw [PMF.mem_support_iff, idealEquivQuery_some_apply] at hmem
  by_cases hcond : b = c x ∧ h x ≠ c x
  · refine ⟨hcond.1, hcond.2, ?_⟩
    rw [PMF.mem_support_iff]
    intro hDx
    simp [hcond, hDx] at hmem
  · simp [hcond] at hmem

/-- Probability that an imperfect equivalence query oracle `IEQ` returns a counterexample to `h`. -/
noncomputable def imperfectSuccessProb (IEQ : (X → Bool) → PMF (X × Bool)) (h : X → Bool) :
    ℝ≥0∞ :=
  (IEQ h).toOuterMeasure {q | q.2 ≠ h q.1}

omit [Fintype X] in
theorem imperfectSuccessProb_le_one (IEQ : (X → Bool) → PMF (X × Bool)) (h : X → Bool) :
    imperfectSuccessProb IEQ h ≤ 1 :=
  toOuterMeasure_le_one _ _

omit [Fintype X] in
theorem imperfectSuccessProb_ne_top (IEQ : (X → Bool) → PMF (X × Bool)) (h : X → Bool) :
    imperfectSuccessProb IEQ h ≠ ⊤ :=
  toOuterMeasure_ne_top _ _

/-- **Definition 4.2**: `IEQ` is an `(ε, p)`-imperfect equivalence query oracle for `(D, c)` if:
1. every returned sample `(x, b)` in its support satisfies `b = c x`;
2. conditional on returning a counterexample (`h x ≠ b`), the output distribution agrees with the
   ideal equivalence query `idealEquivQuery D c h`; and
3. whenever `classifierDist D h c ≥ ε`, it returns a counterexample with probability at least `p`.
-/
structure IsImperfectEquivOracle (D : PMF X) (c : X → Bool) (ε p : ℝ)
    (IEQ : (X → Bool) → PMF (X × Bool)) : Prop where
  support_labeled : ∀ h x b, (x, b) ∈ (IEQ h).support → b = c x
  cond_eq_ideal : ∀ h x, h x ≠ c x →
    IEQ h (x, c x) = imperfectSuccessProb IEQ h * idealEquivQuery D c h (some (x, c x))
  success_ge : ∀ h, ε ≤ classifierDist D h c → ENNReal.ofReal p ≤ imperfectSuccessProb IEQ h

theorem IsImperfectEquivOracle.success_eq_zero_of_dist_zero {D : PMF X} {c : X → Bool}
    {ε p : ℝ} {IEQ : (X → Bool) → PMF (X × Bool)}
    (hIEQ : IsImperfectEquivOracle D c ε p IEQ) {h : X → Bool}
    (h0 : classifierDist D h c = 0) :
    imperfectSuccessProb IEQ h = 0 := by
  classical
  rw [imperfectSuccessProb, PMF.toOuterMeasure_apply_fintype, Fintype.sum_prod_type]
  refine sum_eq_zero fun x _ => sum_eq_zero fun b _ => ?_
  by_cases hne : b ≠ h x
  · by_cases hbc : b = c x
    · subst hbc
      have hcond := hIEQ.cond_eq_ideal h x (Ne.symm hne)
      rw [idealEquivQuery_of_dist_zero D c h h0] at hcond
      simp [hne, hcond]
    · have hzero : IEQ h (x, b) = 0 := by
        by_contra hnz
        exact hbc (hIEQ.support_labeled h x b (by rwa [PMF.mem_support_iff]))
      simp [hne, hzero]
  · simp [hne]

/-- The imperfect equivalence query oracle induced by Algorithm 1 (`groverCircuit`) with target
good set `G_h = {(x, b) | b ≠ h x}`. -/
noncomputable def groverIEQ {Anc : Type*} [Fintype Anc] [DecidableEq X]
    (inState : EuclideanSpace ℂ ((X × Bool) × Anc)) (hin : ‖inState‖ = 1)
    (ε : ℝ)
    (Q : EuclideanSpace ℂ ((X × Bool) × Anc) ≃ₗᵢ[ℂ] EuclideanSpace ℂ ((X × Bool) × Anc))
    (h : X → Bool) : PMF (X × Bool) :=
  (groverCircuit inState hin (univ.filter fun p : X × Bool => p.2 ≠ h p.1) ε).outputPMF Q

theorem groverIEQ_eq {Anc : Type*} [Fintype Anc] [DecidableEq X]
    (inState : EuclideanSpace ℂ ((X × Bool) × Anc)) (hin : ‖inState‖ = 1) (ε : ℝ)
    (Q : EuclideanSpace ℂ ((X × Bool) × Anc) ≃ₗᵢ[ℂ] EuclideanSpace ℂ ((X × Bool) × Anc))
    (h : X → Bool) :
    groverIEQ inState hin ε Q h =
      (groverCircuit inState hin (univ.filter fun p : X × Bool => p.2 ≠ h p.1) ε).outputPMF Q := by
  rfl

private theorem goodProb_disagree_eq (D : PMF X) (c h : X → Bool) :
    goodProb D c (univ.filter fun p : X × Bool => p.2 ≠ h p.1) = classifierDist D h c := by
  classical
  rw [goodProb_eq_measureProb, measureProb_quantumSample, toOuterMeasure_apply_toReal,
    classifierDist_eq_sum]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : h x ≠ c x
  · have hx' : c x ≠ h x := Ne.symm hx
    simp [hx, hx']
  · push Not at hx
    simp [hx]

/-- Bridge from Section 3 (**Theorem 3.2**) to Section 4 (**Definition 4.2**): Algorithm 1
implements an `(ε, 1/4)`-imperfect equivalence query oracle for any state-preparation oracle `Q`.
-/
theorem groverIEQ_isImperfectEquivOracle {Anc : Type*} [Fintype Anc] [DecidableEq X]
    {D : PMF X} {c : X → Bool}
    {inState : EuclideanSpace ℂ ((X × Bool) × Anc)} (hin : ‖inState‖ = 1)
    {anc0 : EuclideanSpace ℂ Anc} (hanc : ‖anc0‖ = 1)
    {Q : EuclideanSpace ℂ ((X × Bool) × Anc) ≃ₗᵢ[ℂ] EuclideanSpace ℂ ((X × Bool) × Anc)}
    (hQ : IsStatePrepOracle D c inState anc0 Q)
    {ε : ℝ} (hε : 0 < ε) :
    IsImperfectEquivOracle D c ε (1 / 4) (groverIEQ inState hin ε Q) where
  support_labeled := by
    intro h x b hmem
    rw [PMF.mem_support_iff, groverIEQ, groverCircuit_outputPMF_apply hin hanc hQ] at hmem
    by_contra hne
    apply hmem
    have hzero : ∀ j ∈ range (groverRange ε),
        ‖((groverOp (quantumSample D c) (norm_quantumSample D c)
            (univ.filter fun p : X × Bool => p.2 ≠ h p.1) ^ j)
          (quantumSample D c)).ofLp (x, b)‖ ^ 2 = 0 := by
      intro j _
      rw [norm_sq_groverOp_pow_quantumSample]
      simp [hne]
    rw [sum_eq_zero hzero, zero_div, ENNReal.ofReal_zero]
  cond_eq_ideal := by
    intro h x hx
    set G := univ.filter fun p : X × Bool => p.2 ≠ h p.1
    have hGset : (G : Set (X × Bool)) = {q | q.2 ≠ h q.1} := by
      ext q; simp [G]
    have hgp : goodProb D c G = classifierDist D h c := goodProb_disagree_eq D c h
    rcases eq_or_lt_of_le (classifierDist_nonneg D h c) with h0 | hpos
    · have hgp0 : goodProb D c G = 0 := by linarith
      have hDx0 : D x = 0 := by
        have hle : D x ≤ disagreeMass D h c := by
          rw [disagreeMass, PMF.toOuterMeasure_apply_fintype]
          calc D x = ({y : X | h y ≠ c y}).indicator D x := by simp [hx]
            _ ≤ ∑ y : X, ({y : X | h y ≠ c y}).indicator D y :=
              single_le_sum (f := fun y => ({y : X | h y ≠ c y}).indicator D y)
                (fun _ _ => zero_le) (mem_univ x)
        have hd0 : disagreeMass D h c = 0 := (disagreeMass_eq_zero_iff D h c).mpr h0.symm
        exact le_antisymm (hle.trans hd0.le) zero_le
      have hlhs : groverIEQ inState hin ε Q h (x, c x) = 0 := by
        rw [groverIEQ, groverCircuit_outputPMF_apply hin hanc hQ]
        have hzero : ∀ j ∈ range (groverRange ε),
            ‖((groverOp (quantumSample D c) (norm_quantumSample D c) G ^ j)
              (quantumSample D c)).ofLp (x, c x)‖ ^ 2 = 0 := by
          intro j _
          rw [norm_sq_groverOp_pow_quantumSample]
          simp [hgp0, G, Ne.symm hx]
        rw [sum_eq_zero hzero, zero_div, ENNReal.ofReal_zero]
      rw [hlhs, idealEquivQuery_some_apply, hDx0]
      simp
    · have hgp_pos : 0 < goodProb D c G := by linarith
      have hmemG : (x, c x) ∈ G := by simp [G, Ne.symm hx]
      obtain ⟨hspos, hcond⟩ := groverCircuit_cond_prob hin hanc hQ G ε hgp_pos
      have hcondx := hcond x hmemG
      have hsucc_eq : imperfectSuccessProb (groverIEQ inState hin ε Q) h =
          ((groverCircuit inState hin G ε).outputPMF Q).toOuterMeasure (G : Set (X × Bool)) := by
        rw [imperfectSuccessProb, groverIEQ, hGset]
      have hreal : (groverIEQ inState hin ε Q h (x, c x)).toReal =
          (imperfectSuccessProb (groverIEQ inState hin ε Q) h).toReal *
            (idealEquivQuery D c h (some (x, c x))).toReal := by
        rw [hsucc_eq, idealEquivQuery_some_apply, ite_eq_left ⟨rfl, hx⟩, ENNReal.toReal_div,
          disagreeMass_toReal, ← hgp]
        have hsne : (((groverCircuit inState hin G ε).outputPMF Q).toOuterMeasure
            (G : Set (X × Bool))).toReal ≠ 0 := hspos.ne'
        rw [← hcondx]
        exact (mul_div_cancel₀ _ hsne).symm
      rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _)
        (ENNReal.mul_ne_top (imperfectSuccessProb_ne_top _ _) (PMF.apply_ne_top _ _)),
        ENNReal.toReal_mul]
      exact hreal
  success_ge := by
    intro h hdist
    set G := univ.filter fun p : X × Bool => p.2 ≠ h p.1
    have hGset : (G : Set (X × Bool)) = {q | q.2 ≠ h q.1} := by
      ext q; simp [G]
    rw [imperfectSuccessProb, groverIEQ, ← hGset]
    exact groverCircuit_success_prob_ge_quarter hin hanc hQ G hε
      (by rw [goodProb_disagree_eq]; exact hdist)

/-- Paper-constant form of `groverIEQ_isImperfectEquivOracle` (`p = 9/100`). -/
theorem groverIEQ_isImperfectEquivOracle_paper {Anc : Type*} [Fintype Anc] [DecidableEq X]
    {D : PMF X} {c : X → Bool}
    {inState : EuclideanSpace ℂ ((X × Bool) × Anc)} (hin : ‖inState‖ = 1)
    {anc0 : EuclideanSpace ℂ Anc} (hanc : ‖anc0‖ = 1)
    {Q : EuclideanSpace ℂ ((X × Bool) × Anc) ≃ₗᵢ[ℂ] EuclideanSpace ℂ ((X × Bool) × Anc)}
    (hQ : IsStatePrepOracle D c inState anc0 Q)
    {ε : ℝ} (hε : 0 < ε) :
    IsImperfectEquivOracle D c ε (9 / 100) (groverIEQ inState hin ε Q) := by
  have hq := groverIEQ_isImperfectEquivOracle hin hanc hQ hε
  exact ⟨hq.support_labeled, hq.cond_eq_ideal, fun h hd =>
    (ENNReal.ofReal_le_ofReal (by norm_num)).trans (hq.success_ge h hd)⟩

end IdealAndImperfectOracle

/-! ### Weighted majority vote and transcripts (Definitions 4.3 & 4.4, Lemma 4.6) -/

section MajorityVote

variable {X : Type*} [Fintype X]

/-- **Definition 4.3**: weighted majority vote `M(H, ρ)` of a family of classifiers
`hyp : H → X → Bool` under a distribution `ρ : PMF H`, choosing for each `x` the bit maximizing
`P_{i ∼ ρ}[hyp i x = y]`. -/
noncomputable def weightedMajorityVote {H : Type*} (hyp : H → X → Bool) (ρ : PMF H) :
    X → Bool := by
  classical
  exact fun x =>
    decide (ρ.toOuterMeasure {i | hyp i x = false} < ρ.toOuterMeasure {i | hyp i x = true})

omit [Fintype X] in
theorem weightedMajorityVote_maximizes {H : Type*} (hyp : H → X → Bool) (ρ : PMF H)
    (x : X) (y : Bool) :
    ρ.toOuterMeasure {i | hyp i x = y} ≤
      ρ.toOuterMeasure {i | hyp i x = weightedMajorityVote hyp ρ x} := by
  classical
  dsimp only [weightedMajorityVote]
  by_cases hlt : ρ.toOuterMeasure {i | hyp i x = false} < ρ.toOuterMeasure {i | hyp i x = true}
  · simp only [hlt, decide_true]
    cases y
    · exact hlt.le
    · exact le_rfl
  · simp only [hlt, decide_false]
    cases y
    · exact le_rfl
    · exact not_lt.mp hlt

omit [Fintype X] in
theorem weightedMajorityVote_eq_of_gt_half {H : Type*} (hyp : H → X → Bool) (ρ : PMF H)
    {x : X} {y : Bool}
    (hgt : (1 / 2 : ℝ) < (ρ.toOuterMeasure {i | hyp i x = y}).toReal) :
    weightedMajorityVote hyp ρ x = y := by
  classical
  have hcomp : {i : H | hyp i x = !y} = {i : H | hyp i x = y}ᶜ := by
    ext i; cases hyp i x <;> cases y <;> simp
  have hsum := toOuterMeasure_toReal_add_compl ρ {i : H | hyp i x = y}
  rw [← hcomp] at hsum
  have hlt_real : (ρ.toOuterMeasure {i | hyp i x = !y}).toReal <
      (ρ.toOuterMeasure {i | hyp i x = y}).toReal := by linarith
  have hlt : ρ.toOuterMeasure {i | hyp i x = !y} < ρ.toOuterMeasure {i | hyp i x = y} :=
    (ENNReal.toReal_lt_toReal (toOuterMeasure_ne_top _ _) (toOuterMeasure_ne_top _ _)).mp hlt_real
  dsimp only [weightedMajorityVote]
  cases y
  · have hnot : ¬ ρ.toOuterMeasure {i | hyp i x = false} <
        ρ.toOuterMeasure {i | hyp i x = true} := not_lt.mpr hlt.le
    simp [hnot]
  · simp only [Bool.not_true] at hlt
    simp [hlt]

/-- **Definition 4.4**: transcript of a run of Algorithm 2, recording the queried hypotheses `hyps`
and the strictly positive number of imperfect equivalence queries `counts` spent on each. -/
structure Transcript (X : Type*) where
  /-- Number of distinct hypotheses queried during the run. -/
  len : ℕ
  /-- Sequence of queried hypotheses `h_0, ..., h_{len-1}`. -/
  hyps : Fin len → (X → Bool)
  /-- Positive number of imperfect equivalence queries spent on each hypothesis. -/
  counts : Fin len → ℕ
  counts_pos : ∀ i, 0 < counts i
  nonempty : 0 < len

namespace Transcript

/-- Total number of imperfect equivalence queries in the transcript. -/
def totalQueries (tr : Transcript X) : ℕ :=
  ∑ i : Fin tr.len, tr.counts i

omit [Fintype X] in
theorem totalQueries_pos (tr : Transcript X) : 0 < tr.totalQueries := by
  let i0 : Fin tr.len := ⟨0, tr.nonempty⟩
  have hle : tr.counts i0 ≤ tr.totalQueries :=
    single_le_sum (f := tr.counts) (fun _ _ => Nat.zero_le _) (mem_univ i0)
  exact (tr.counts_pos i0).trans_le hle

/-- **Definition 4.4**: time-spent distribution `ρ(i) = n_i / ∑_j n_j`. -/
noncomputable def timeSpentDist (tr : Transcript X) : PMF (Fin tr.len) :=
  PMF.ofFintype
    (fun i => (tr.counts i : ℝ≥0∞) / (tr.totalQueries : ℝ≥0∞))
    (by
      simp_rw [div_eq_mul_inv]
      rw [← sum_mul, ← Nat.cast_sum, ← div_eq_mul_inv]
      exact ENNReal.div_self
        (Nat.cast_ne_zero.mpr tr.totalQueries_pos.ne') (ENNReal.natCast_ne_top _))

omit [Fintype X] in
theorem timeSpentDist_apply_toReal (tr : Transcript X) (i : Fin tr.len) :
    (tr.timeSpentDist i).toReal = (tr.counts i : ℝ) / (tr.totalQueries : ℝ) := by
  rw [timeSpentDist, PMF.ofFintype_apply, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast]

/-- **Definition 4.4**: feasible set `F = {i | d(h_i, c) ≥ ε}`. -/
def feasibleSet (tr : Transcript X) (D : PMF X) (c : X → Bool) (ε : ℝ) : Set (Fin tr.len) :=
  {i | ε ≤ classifierDist D (tr.hyps i) c}

/-- **Definition 4.4**: infeasible set `I = {i | d(h_i, c) < ε}`. -/
def infeasibleSet (tr : Transcript X) (D : PMF X) (c : X → Bool) (ε : ℝ) : Set (Fin tr.len) :=
  {i | classifierDist D (tr.hyps i) c < ε}

/-- Total imperfect queries spent on feasible hypotheses in the transcript. -/
noncomputable def feasibleQueries (tr : Transcript X) (D : PMF X) (c : X → Bool) (ε : ℝ) : ℕ := by
  classical
  exact ∑ i : Fin tr.len, if i ∈ tr.feasibleSet D c ε then tr.counts i else 0

/-- Total imperfect queries spent on infeasible hypotheses in the transcript. -/
noncomputable def infeasibleQueries (tr : Transcript X) (D : PMF X) (c : X → Bool) (ε : ℝ) :
    ℕ := by
  classical
  exact ∑ i : Fin tr.len, if i ∈ tr.infeasibleSet D c ε then tr.counts i else 0

theorem feasibleQueries_add_infeasibleQueries (tr : Transcript X) (D : PMF X) (c : X → Bool)
    (ε : ℝ) :
    tr.feasibleQueries D c ε + tr.infeasibleQueries D c ε = tr.totalQueries := by
  classical
  rw [feasibleQueries, infeasibleQueries, totalQueries, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : ε ≤ classifierDist D (tr.hyps i) c
  · have hnot : ¬ classifierDist D (tr.hyps i) c < ε := not_lt.mpr h
    simp [feasibleSet, infeasibleSet, h, hnot]
  · have hlt : classifierDist D (tr.hyps i) c < ε := not_le.mp h
    simp [feasibleSet, infeasibleSet, h, hlt]

/-- Weighted majority vote of the transcript under its time-spent distribution. -/
noncomputable def majorityVote (tr : Transcript X) : X → Bool :=
  weightedMajorityVote tr.hyps tr.timeSpentDist

/-- Construct a unit-weight transcript from a nonempty list of queried hypotheses. -/
def ofList (hist : List (X → Bool)) (hne : 0 < hist.length) : Transcript X where
  len := hist.length
  hyps := fun i => hist.get i
  counts := fun _ => 1
  counts_pos := fun _ => Nat.one_pos
  nonempty := hne

omit [Fintype X] in
theorem ofList_totalQueries (hist : List (X → Bool)) (hne : 0 < hist.length) :
    (ofList hist hne).totalQueries = hist.length := by
  unfold totalQueries ofList
  simp only [sum_const, smul_eq_mul, mul_one]
  exact Fintype.card_fin hist.length

end Transcript

/-- **Lemma 4.6** (`lem:maj_vote_good`): if at least `2/3` of the imperfect queries in a transcript
are spent on infeasible hypotheses (`d(h_i, c) < ε`), then the weighted majority vote `M` of the
transcript under the time-spent distribution satisfies `classifierDist D M c < 4 * ε`. -/
theorem classifierDist_weightedMajorityVote_lt (tr : Transcript X) (D : PMF X) (c : X → Bool)
    (ε : ℝ)
    (hinf : (2 : ℝ) / 3 * (tr.totalQueries : ℝ) ≤ (tr.infeasibleQueries D c ε : ℝ)) :
    classifierDist D tr.majorityVote c < 4 * ε := by
  classical
  set R : ℝ := (tr.totalQueries : ℝ)
  set N_I : ℝ := (tr.infeasibleQueries D c ε : ℝ)
  have hRpos : 0 < R := Nat.cast_pos.mpr tr.totalQueries_pos
  have hNI_pos : 0 < N_I := by linarith
  have hinf_sum : (∑ i : Fin tr.len,
      if i ∈ tr.infeasibleSet D c ε then (tr.counts i : ℝ) else 0) = N_I := by
    dsimp only [N_I]
    unfold Transcript.infeasibleQueries
    rw [Nat.cast_sum]
    refine sum_congr rfl fun i _ => by split_ifs <;> simp
  have hpointwise : ∀ x : X,
      (if tr.majorityVote x ≠ c x then (1 : ℝ) else 0) ≤
        4 * ((∑ i : Fin tr.len,
          if i ∈ tr.infeasibleSet D c ε ∧ tr.hyps i x ≠ c x then (tr.counts i : ℝ) else 0) /
          N_I) := by
    intro x
    by_cases hne : tr.majorityVote x ≠ c x
    · rw [ite_eq_left hne]
      have hnot_gt : ¬ (1 / 2 : ℝ) <
          (tr.timeSpentDist.toOuterMeasure {i | tr.hyps i x = c x}).toReal := by
        intro hgt
        exact hne (weightedMajorityVote_eq_of_gt_half tr.hyps tr.timeSpentDist hgt)
      have hle_half : (tr.timeSpentDist.toOuterMeasure {i | tr.hyps i x = c x}).toReal ≤ 1 / 2 :=
        not_lt.mp hnot_gt
      have hagree_le : (∑ i : Fin tr.len,
          if i ∈ tr.infeasibleSet D c ε ∧ tr.hyps i x = c x then (tr.counts i : ℝ) else 0) / R ≤
          1 / 2 := by
        calc (∑ i : Fin tr.len,
              if i ∈ tr.infeasibleSet D c ε ∧ tr.hyps i x = c x then (tr.counts i : ℝ) else 0) / R
            = ∑ i : Fin tr.len,
              if i ∈ tr.infeasibleSet D c ε ∧ tr.hyps i x = c x then
                (tr.timeSpentDist i).toReal else 0 := by
              rw [sum_div]
              refine sum_congr rfl fun i _ => ?_
              split_ifs <;> simp [Transcript.timeSpentDist_apply_toReal, R]
          _ ≤ ∑ i : Fin tr.len, if tr.hyps i x = c x then (tr.timeSpentDist i).toReal else 0 := by
              refine sum_le_sum fun i _ => ?_
              by_cases h1 : i ∈ tr.infeasibleSet D c ε <;> by_cases h2 : tr.hyps i x = c x <;>
                simp [h1, h2, ENNReal.toReal_nonneg]
          _ = (tr.timeSpentDist.toOuterMeasure {i | tr.hyps i x = c x}).toReal := by
              rw [toOuterMeasure_apply_toReal]
              refine sum_congr rfl fun i _ => by simp
          _ ≤ 1 / 2 := hle_half
      have hagree_bound : (∑ i : Fin tr.len,
          if i ∈ tr.infeasibleSet D c ε ∧ tr.hyps i x = c x then (tr.counts i : ℝ) else 0) ≤
          R / 2 := by
        have := (div_le_iff₀ hRpos).mp hagree_le; linarith
      have hsplit : (∑ i : Fin tr.len,
          if i ∈ tr.infeasibleSet D c ε ∧ tr.hyps i x = c x then (tr.counts i : ℝ) else 0) +
          (∑ i : Fin tr.len,
            if i ∈ tr.infeasibleSet D c ε ∧ tr.hyps i x ≠ c x then (tr.counts i : ℝ) else 0) =
          N_I := by
        rw [← sum_add_distrib, ← hinf_sum]
        refine sum_congr rfl fun i _ => ?_
        by_cases h1 : i ∈ tr.infeasibleSet D c ε <;> by_cases h2 : tr.hyps i x = c x <;>
          simp [h1, h2]
      have hdis_ge : N_I / 4 ≤ ∑ i : Fin tr.len,
          if i ∈ tr.infeasibleSet D c ε ∧ tr.hyps i x ≠ c x then (tr.counts i : ℝ) else 0 := by
        linarith
      rw [mul_div_assoc', le_div_iff₀ hNI_pos]
      linarith
    · simp only [hne, ↓reduceIte]
      have hnum_nn : 0 ≤ ∑ i : Fin tr.len,
          if i ∈ tr.infeasibleSet D c ε ∧ tr.hyps i x ≠ c x then (tr.counts i : ℝ) else 0 :=
        sum_nonneg fun i _ => by split_ifs <;> positivity
      positivity
  have hdist_le : classifierDist D tr.majorityVote c ≤
      4 * ((∑ i : Fin tr.len,
        if i ∈ tr.infeasibleSet D c ε then
          (tr.counts i : ℝ) * classifierDist D (tr.hyps i) c
        else 0) / N_I) := by
    rw [classifierDist_eq_sum]
    calc (∑ x : X, if tr.majorityVote x ≠ c x then (D x).toReal else 0)
        = ∑ x : X, (D x).toReal * (if tr.majorityVote x ≠ c x then (1 : ℝ) else 0) := by
          refine sum_congr rfl fun x _ => by split_ifs <;> ring
      _ ≤ ∑ x : X, (D x).toReal *
          (4 * ((∑ i : Fin tr.len,
            if i ∈ tr.infeasibleSet D c ε ∧ tr.hyps i x ≠ c x then (tr.counts i : ℝ) else 0) /
            N_I)) :=
          sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpointwise x) ENNReal.toReal_nonneg
      _ = 4 * ((∑ x : X, ∑ i : Fin tr.len,
            if i ∈ tr.infeasibleSet D c ε ∧ tr.hyps i x ≠ c x then
              (D x).toReal * (tr.counts i : ℝ) else 0) / N_I) := by
          rw [sum_div, mul_sum]
          refine sum_congr rfl fun x _ => ?_
          rw [mul_div_assoc', mul_div_assoc', ← mul_assoc, mul_comm (D x).toReal 4, mul_assoc,
            mul_sum, mul_div_assoc]
          exact congrArg (fun s => 4 * (s / N_I)) (sum_congr rfl fun i _ => by split_ifs <;> ring)
      _ = 4 * ((∑ i : Fin tr.len,
            if i ∈ tr.infeasibleSet D c ε then
              (tr.counts i : ℝ) * classifierDist D (tr.hyps i) c
            else 0) / N_I) := by
          rw [sum_comm]
          congr 2
          refine sum_congr rfl fun i _ => ?_
          by_cases hi : i ∈ tr.infeasibleSet D c ε
          · simp only [hi, true_and, ↓reduceIte, classifierDist_eq_sum, mul_sum]
            refine sum_congr rfl fun x _ => by split_ifs <;> ring
          · simp [hi]
  have hstrict : (∑ i : Fin tr.len,
      if i ∈ tr.infeasibleSet D c ε then
        (tr.counts i : ℝ) * classifierDist D (tr.hyps i) c
      else 0) < N_I * ε := by
    have hex : ∃ i : Fin tr.len, i ∈ tr.infeasibleSet D c ε := by
      by_contra hnone
      push Not at hnone
      have hzero : N_I = 0 := by
        rw [← hinf_sum]
        exact sum_eq_zero fun i _ => by simp [hnone i]
      linarith
    rw [← hinf_sum, sum_mul]
    refine sum_lt_sum (fun i _ => ?_) ?_
    · by_cases hi : i ∈ tr.infeasibleSet D c ε
      · simp only [hi, ↓reduceIte]
        exact mul_le_mul_of_nonneg_left (le_of_lt hi) (Nat.cast_nonneg _)
      · simp [hi]
    · obtain ⟨i0, hi0⟩ := hex
      refine ⟨i0, mem_univ i0, ?_⟩
      simp only [hi0, ↓reduceIte]
      exact mul_lt_mul_of_pos_left hi0 (Nat.cast_pos.mpr (tr.counts_pos i0))
  have hdiv_lt : (∑ i : Fin tr.len,
      if i ∈ tr.infeasibleSet D c ε then
        (tr.counts i : ℝ) * classifierDist D (tr.hyps i) c
      else 0) / N_I < ε := (div_lt_iff₀ hNI_pos).mpr (by linarith)
  linarith

/-- Weighted majority vote of a query history list (defaulting to `fun _ => false` if empty). -/
noncomputable def listMajorityVote (hist : List (X → Bool)) : X → Bool :=
  if hne : 0 < hist.length then (Transcript.ofList hist hne).majorityVote else fun _ => false

/-- Number of feasible hypotheses (`classifierDist D h c ≥ ε`) in a history list. -/
noncomputable def feasibleCount (D : PMF X) (c : X → Bool) (ε : ℝ)
    (hist : List (X → Bool)) : ℕ := by
  classical
  exact (hist.filter fun h => decide (ε ≤ classifierDist D h c)).length

private theorem feasibleCount_cons (D : PMF X) (c : X → Bool) (ε : ℝ)
    (h : X → Bool) (hist : List (X → Bool)) :
    feasibleCount D c ε (h :: hist) =
      feasibleCount D c ε hist + if ε ≤ classifierDist D h c then 1 else 0 := by
  classical
  unfold feasibleCount
  by_cases hf : ε ≤ classifierDist D h c
  · simp [hf, add_comm]
  · simp [hf]

private theorem feasibleCount_eq_transcript (D : PMF X) (c : X → Bool) (ε : ℝ)
    (hist : List (X → Bool)) (hne : 0 < hist.length) :
    feasibleCount D c ε hist = (Transcript.ofList hist hne).feasibleQueries D c ε := by
  classical
  unfold feasibleCount Transcript.feasibleQueries Transcript.ofList Transcript.feasibleSet
  simp only
  induction hist with
  | nil => simp at hne
  | cons a tl ih =>
      simp only [List.length_cons, List.get_eq_getElem]
      rw [Fin.sum_univ_succ]
      simp only [Set.mem_ofPred_eq, Fin.val_zero, List.getElem_cons_zero, Fin.val_succ,
        List.getElem_cons_succ, List.filter_cons]
      by_cases htl : 0 < tl.length
      · have hih := ih htl
        simp only [List.get_eq_getElem, Set.mem_ofPred_eq] at hih
        rw [← hih]
        by_cases ha : ε ≤ classifierDist D a c <;> simp [ha, add_comm]
      · have htl0 : tl = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst htl0
        by_cases ha : ε ≤ classifierDist D a c <;> simp [ha]

/-- Corollary of **Lemma 4.6** for history lists: if at most `hist.length / 3` entries in a
nonempty history list are feasible, then `listMajorityVote hist` has error `< 4 * ε`. -/
theorem classifierDist_listMajorityVote_lt (D : PMF X) (c : X → Bool) (ε : ℝ)
    (hist : List (X → Bool)) (hne : 0 < hist.length)
    (hfeas : 3 * feasibleCount D c ε hist ≤ hist.length) :
    classifierDist D (listMajorityVote hist) c < 4 * ε := by
  classical
  simp only [listMajorityVote, hne, ↓reduceDIte]
  apply classifierDist_weightedMajorityVote_lt
  set tr := Transcript.ofList hist hne
  have htot : tr.totalQueries = hist.length := Transcript.ofList_totalQueries hist hne
  have hsum := tr.feasibleQueries_add_infeasibleQueries D c ε
  have hf : tr.feasibleQueries D c ε = feasibleCount D c ε hist :=
    (feasibleCount_eq_transcript D c ε hist hne).symm
  have hinf_nat : 2 * tr.totalQueries ≤ 3 * tr.infeasibleQueries D c ε := by omega
  have hinf_real : (2 : ℝ) * (tr.totalQueries : ℝ) ≤ 3 * (tr.infeasibleQueries D c ε : ℝ) := by
    exact_mod_cast hinf_nat
  linarith

end MajorityVote

/-! ### Binomial lower tail and Hoeffding bound -/

section BinomialTail

/-- Exact lower-tail probability `P[Bin(m, p) < k]` defined via the Pascal recurrence. -/
def binomTail (p : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | _ + 1, 0 => 1
  | k + 1, m + 1 => p * binomTail p k m + (1 - p) * binomTail p (k + 1) m

theorem binomTail_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k m : ℕ) :
    0 ≤ binomTail p k m := by
  induction m generalizing k with
  | zero => cases k <;> simp [binomTail]
  | succ m ih =>
      cases k with
      | zero => simp [binomTail]
      | succ k =>
          simp only [binomTail]
          exact add_nonneg (mul_nonneg hp0 (ih k)) (mul_nonneg (by linarith) (ih (k + 1)))

theorem binomTail_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k m : ℕ) :
    binomTail p k m ≤ 1 := by
  induction m generalizing k with
  | zero => cases k <;> simp [binomTail]
  | succ m ih =>
      cases k with
      | zero => simp [binomTail]
      | succ k =>
          simp only [binomTail]
          nlinarith [ih k, ih (k + 1)]

theorem binomTail_mono_left {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) (m : ℕ) :
    binomTail p k₁ m ≤ binomTail p k₂ m := by
  induction m generalizing k₁ k₂ with
  | zero =>
      cases k₁ with
      | zero => cases k₂ <;> simp [binomTail]
      | succ k₁ =>
          cases k₂ with
          | zero => omega
          | succ k₂ => simp [binomTail]
  | succ m ih =>
      cases k₁ with
      | zero => simpa [binomTail] using binomTail_nonneg hp0 hp1 k₂ (m + 1)
      | succ k₁ =>
          cases k₂ with
          | zero => omega
          | succ k₂ =>
              simp only [binomTail]
              exact add_le_add
                (mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le_succ hk)) hp0)
                (mul_le_mul_of_nonneg_left (ih hk) (by linarith))

theorem binomTail_step_le {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hpq : p ≤ q) (k m : ℕ) :
    q * binomTail p k m + (1 - q) * binomTail p (k + 1) m ≤ binomTail p (k + 1) (m + 1) := by
  simp only [binomTail]
  have hmono : binomTail p k m ≤ binomTail p (k + 1) m :=
    binomTail_mono_left hp0 hp1 (Nat.le_succ k) m
  nlinarith

/-- Bernoulli distribution on `Bool` with `P(true) = p`. -/
noncomputable def bernoulliPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  PMF.ofFintype
    (fun b => if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p))
    (by
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [← ENNReal.ofReal_add hp0 (by linarith)]
      norm_num)

theorem bernoulliPMF_true_toReal {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliPMF p hp0 hp1 true).toReal = p := by
  simp [bernoulliPMF, ENNReal.toReal_ofReal hp0]

theorem bernoulliPMF_false_toReal {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliPMF p hp0 hp1 false).toReal = 1 - p := by
  simp [bernoulliPMF, ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - p)]

private theorem binomTail_eq_pi_prob {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k m : ℕ) :
    binomTail p k m =
      ((pi fun _ : Fin m => bernoulliPMF p hp0 hp1).toOuterMeasure
        {v : Fin m → Bool | (univ.filter fun i => v i = true).card < k}).toReal := by
  classical
  induction m generalizing k with
  | zero =>
      cases k with
      | zero =>
          simp [binomTail]
      | succ k =>
          rw [binomTail, toOuterMeasure_apply_toReal]
          have huniv : ({v : Fin 0 → Bool |
              (univ.filter fun i => v i = true).card < k + 1} : Set (Fin 0 → Bool)) = Set.univ := by
            ext v; simp
          rw [huniv]
          simp [pi_apply]
  | succ m ih =>
      cases k with
      | zero =>
          simp [binomTail]
      | succ k =>
          rw [binomTail, ih k, ih (k + 1)]
          simp_rw [toOuterMeasure_apply_toReal]
          let e : (Fin (m + 1) → Bool) ≃ Bool × (Fin m → Bool) :=
            { toFun := fun v => (v 0, fun i => v i.succ)
              invFun := fun q => Fin.cons (α := fun _ => Bool) q.1 q.2
              left_inv := fun v => by
                ext i
                refine Fin.cases ?_ ?_ i <;> simp
              right_inv := fun q => by
                ext <;> simp }
          rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Fintype.sum_bool]
          have hcard : ∀ (b : Bool) (w : Fin m → Bool),
              (univ.filter fun i : Fin (m + 1) =>
                  Fin.cons (α := fun _ => Bool) b w i = true).card =
                (if b = true then 1 else 0) + (univ.filter fun i : Fin m => w i = true).card := by
            intro b w
            have h1 : (univ.filter fun i : Fin (m + 1) =>
                Fin.cons (α := fun _ => Bool) b w i = true).card =
                ∑ i : Fin (m + 1), if Fin.cons (α := fun _ => Bool) b w i = true then 1 else 0 := by
              rw [card_filter]
            have h2 : (univ.filter fun i : Fin m => w i = true).card =
                ∑ i : Fin m, if w i = true then 1 else 0 := by
              rw [card_filter]
            rw [h1, h2, Fin.sum_univ_succ]
            simp
          have hpi : ∀ (b : Bool) (w : Fin m → Bool),
              (pi (fun _ : Fin (m + 1) => bernoulliPMF p hp0 hp1)
                  (Fin.cons (α := fun _ => Bool) b w)).toReal =
                (bernoulliPMF p hp0 hp1 b).toReal *
                  (pi (fun _ : Fin m => bernoulliPMF p hp0 hp1) w).toReal := by
            intro b w
            simp only [pi_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
            rw [ENNReal.toReal_mul]
          have htrue : ∑ w : Fin m → Bool,
              (if e.symm (true, w) ∈ {v : Fin (m + 1) → Bool |
                  (univ.filter fun i => v i = true).card < k + 1} then
                (pi (fun _ : Fin (m + 1) => bernoulliPMF p hp0 hp1) (e.symm (true, w))).toReal
              else 0) =
              p * ∑ w : Fin m → Bool,
                if w ∈ {v : Fin m → Bool |
                    (univ.filter fun i => v i = true).card < k} then
                  (pi (fun _ : Fin m => bernoulliPMF p hp0 hp1) w).toReal
                else 0 := by
            rw [mul_sum]
            refine sum_congr rfl fun w _ => ?_
            simp only [e, Equiv.coe_fn_symm_mk, Set.mem_ofPred_eq, hcard, ↓reduceIte, hpi,
              bernoulliPMF_true_toReal]
            have hiff : 1 + (univ.filter fun i : Fin m => w i = true).card < k + 1 ↔
                (univ.filter fun i : Fin m => w i = true).card < k := by omega
            by_cases h : (univ.filter fun i : Fin m => w i = true).card < k
            · simp [h, hiff.mpr h]
            · simp [h, mt hiff.mp h]
          have hfalse : ∑ w : Fin m → Bool,
              (if e.symm (false, w) ∈ {v : Fin (m + 1) → Bool |
                  (univ.filter fun i => v i = true).card < k + 1} then
                (pi (fun _ : Fin (m + 1) => bernoulliPMF p hp0 hp1) (e.symm (false, w))).toReal
              else 0) =
              (1 - p) * ∑ w : Fin m → Bool,
                if w ∈ {v : Fin m → Bool |
                    (univ.filter fun i => v i = true).card < k + 1} then
                  (pi (fun _ : Fin m => bernoulliPMF p hp0 hp1) w).toReal
                else 0 := by
            rw [mul_sum]
            refine sum_congr rfl fun w _ => ?_
            simp only [e, Equiv.coe_fn_symm_mk, Set.mem_ofPred_eq, hcard, Bool.false_eq_true,
              ↓reduceIte, zero_add, hpi, bernoulliPMF_false_toReal]
            split_ifs <;> ring
          refine congrArg₂ (· + ·) ?_ ?_
          · exact (congrArg (p * ·) (sum_congr rfl fun w _ => by simp)).trans
              (htrue.symm.trans (sum_congr rfl fun w _ => by simp))
          · exact (congrArg ((1 - p) * ·) (sum_congr rfl fun w _ => by simp)).trans
              (hfalse.symm.trans (sum_congr rfl fun w _ => by simp))

/-- Hoeffding tail bound for `binomTail`: if `2 k / p + (1 / (2 p²)) log (1 / δ) ≤ m`, then
`P[Bin(m, p) < k] ≤ δ`. -/
theorem binomTail_le_of_budget {p δ : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hδ : 0 < δ)
    (k m : ℕ)
    (hm : 2 * (k : ℝ) / p + (1 / (2 * p ^ 2)) * Real.log (1 / δ) ≤ (m : ℝ)) :
    binomTail p k m ≤ δ := by
  by_cases hδ1 : 1 ≤ δ
  · exact (binomTail_le_one hp0.le hp1 k m).trans hδ1
  push Not at hδ1
  cases k with
  | zero => simpa [binomTail] using hδ.le
  | succ k' =>
      set k := k' + 1
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.succ_pos k')
      have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos (by rw [one_lt_div hδ]; exact hδ1)
      have hm_gt : (k : ℝ) / p < (m : ℝ) := by
        have h1 : (k : ℝ) / p < 2 * (k : ℝ) / p := by
          have hpos : 0 < (k : ℝ) / p := div_pos hk_pos hp0
          have heq : 2 * (k : ℝ) / p = 2 * ((k : ℝ) / p) := by ring
          linarith
        have h2 : 0 < (1 / (2 * p ^ 2)) * Real.log (1 / δ) := by positivity
        linarith
      have hm_pos : (0 : ℝ) < m := (div_pos hk_pos hp0).trans hm_gt
      have hdev : 0 ≤ (m : ℝ) * p - k := by
        have := (div_lt_iff₀ hp0).mp hm_gt
        linarith
      rw [binomTail_eq_pi_prob hp0.le hp1 k m]
      let P := pi fun _ : Fin m => bernoulliPMF p hp0.le hp1
      let score : Fin m → Bool → ℝ := fun _ b => if b then 1 else 0
      have hmean : ∑ i : Fin m, ∑ b : Bool,
          (bernoulliPMF p hp0.le hp1 b).toReal * score i b = (m : ℝ) * p := by
        have hinner : ∀ i : Fin m,
            ∑ b : Bool, (bernoulliPMF p hp0.le hp1 b).toReal * score i b = p := by
          intro i
          rw [Fintype.sum_bool]
          simp [score, bernoulliPMF_true_toReal]
        rw [sum_congr rfl fun i _ => hinner i]
        simp
      have hsub : {v : Fin m → Bool | (univ.filter fun i => v i = true).card < k} ⊆
          {v : Fin m → Bool | ∑ i : Fin m, score i (v i) ≤
            (∑ i : Fin m, ∑ b : Bool, (bernoulliPMF p hp0.le hp1 b).toReal * score i b) -
              ((m : ℝ) * p - k)} := by
        intro v hv
        simp only [Set.mem_ofPred_eq, hmean, sub_sub_cancel] at hv ⊢
        have hsum_eq : ∑ i : Fin m, score i (v i) =
            ((univ.filter fun i => v i = true).card : ℝ) := by
          simp only [score, card_filter, Nat.cast_sum]
          refine sum_congr rfl fun i _ => by cases v i <;> simp
        rw [hsum_eq]
        exact_mod_cast le_of_lt hv
      have hmono : (P.toOuterMeasure {v : Fin m → Bool |
          (univ.filter fun i => v i = true).card < k}).toReal ≤
          (P.toOuterMeasure {v : Fin m → Bool | ∑ i : Fin m, score i (v i) ≤
            (∑ i : Fin m, ∑ b : Bool, (bernoulliPMF p hp0.le hp1 b).toReal * score i b) -
              ((m : ℝ) * p - k)}).toReal :=
        ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) (MeasureTheory.measure_mono hsub)
      have hhoeff := pi_sum_le_mean_sub (fun _ : Fin m => bernoulliPMF p hp0.le hp1) score
        (bound := 1) (ε := (m : ℝ) * p - k) zero_le_one
        (fun _ b _ => by cases b <;> simp [score]) hdev
      have hexp_le :
          Real.exp (-2 * ((m : ℝ) * p - k) ^ 2 / (Fintype.card (Fin m) * 1 ^ 2)) ≤ δ := by
        rw [Fintype.card_fin, one_pow, mul_one]
        have hmul : 4 * p * k + Real.log (1 / δ) ≤ 2 * (m : ℝ) * p ^ 2 := by
          have := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2 * p ^ 2)
          have hsimp : 2 * p ^ 2 * (2 * (k : ℝ) / p + 1 / (2 * p ^ 2) * Real.log (1 / δ)) =
              4 * p * k + Real.log (1 / δ) := by
            field_simp [hp0.ne']
            ring
          linarith
        have hquad : Real.log (1 / δ) ≤ 2 * ((m : ℝ) * p - k) ^ 2 / m := by
          rw [le_div_iff₀ hm_pos]
          have hsq : 0 ≤ 2 * (k : ℝ) ^ 2 := by positivity
          nlinarith
        have hneg : -2 * ((m : ℝ) * p - k) ^ 2 / m ≤ Real.log δ := by
          rw [Real.log_div one_ne_zero hδ.ne', Real.log_one, zero_sub] at hquad
          have hdiv : -2 * ((m : ℝ) * p - k) ^ 2 / m = -(2 * ((m : ℝ) * p - k) ^ 2 / m) := by ring
          linarith
        calc Real.exp (-2 * ((m : ℝ) * p - k) ^ 2 / m)
            ≤ Real.exp (Real.log δ) := Real.exp_le_exp.mpr hneg
          _ = δ := Real.exp_log hδ
      exact hmono.trans (hhoeff.trans hexp_le)

end BinomialTail

/-! ### Ideal equivalence query trees, Algorithm 2, Lemma 4.5, and Theorem 4.7 -/

section Algorithm2

variable {X : Type*} [Fintype X]

/-- Adaptive classical ideal equivalence-query learning algorithm making at most `n` queries.
At a `query h onYes onCe` node, the algorithm submits hypothesis `h`; if the ideal oracle answers
YES (`none`), it outputs `onYes`, and if it receives a counterexample `(x, b)`, it continues with
`onCe (x, b)`. -/
inductive EqQueryTree (X : Type*) : ℕ → Type _ where
  | output {n : ℕ} (h : X → Bool) : EqQueryTree X n
  | query {n : ℕ} (h : X → Bool) (onYes : X → Bool)
      (onCe : X × Bool → EqQueryTree X n) : EqQueryTree X (n + 1)

/-- Output distribution of an ideal equivalence-query algorithm `t` interacting with
`idealEquivQuery D c`. -/
noncomputable def runIdealEq (D : PMF X) (c : X → Bool) :
    ∀ {n : ℕ}, EqQueryTree X n → PMF (X → Bool)
  | _, .output h => PMF.pure h
  | _, .query h onYes onCe =>
      (idealEquivQuery D c h).bind fun o =>
        match o with
        | none => PMF.pure onYes
        | some xb => runIdealEq D c (onCe xb)

theorem runIdealEq_output (D : PMF X) (c : X → Bool) {n : ℕ} (h : X → Bool) :
    runIdealEq D c (.output (n := n) h) = PMF.pure h := by rfl

theorem runIdealEq_query (D : PMF X) (c : X → Bool) {n : ℕ} (h onYes : X → Bool)
    (onCe : X × Bool → EqQueryTree X n) :
    runIdealEq D c (.query h onYes onCe) =
      (idealEquivQuery D c h).bind fun o =>
        match o with
        | none => PMF.pure onYes
        | some xb => runIdealEq D c (onCe xb) := by
  rw [runIdealEq]; congr 1

/-- **Algorithm 2** (`alg:imperfect_equiv_queries`) with transcript trace: simulates `t` using
imperfect equivalence query oracle `IEQ` with remaining query budget `r` and accumulated query
history `hist`, returning `(output_hypothesis, final_history)`. -/
noncomputable def runImperfectEqTrace (IEQ : (X → Bool) → PMF (X × Bool)) :
    ∀ {n : ℕ}, EqQueryTree X n → ℕ → List (X → Bool) → PMF ((X → Bool) × List (X → Bool))
  | _, .output h, _, hist => PMF.pure (h, hist)
  | _, .query _ _ _, 0, hist => PMF.pure (listMajorityVote hist, hist)
  | _, .query h onYes onCe, r + 1, hist =>
      (IEQ h).bind fun xb =>
        if xb.2 ≠ h xb.1 then
          runImperfectEqTrace IEQ (onCe xb) r (h :: hist)
        else
          runImperfectEqTrace IEQ (.query h onYes onCe) r (h :: hist)

omit [Fintype X] in
theorem runImperfectEqTrace_output (IEQ : (X → Bool) → PMF (X × Bool)) {n : ℕ}
    (h : X → Bool) (r : ℕ) (hist : List (X → Bool)) :
    runImperfectEqTrace IEQ (.output (n := n) h) r hist = PMF.pure (h, hist) := by
  rw [runImperfectEqTrace]

omit [Fintype X] in
theorem runImperfectEqTrace_query_zero (IEQ : (X → Bool) → PMF (X × Bool)) {n : ℕ}
    (h onYes : X → Bool) (onCe : X × Bool → EqQueryTree X n) (hist : List (X → Bool)) :
    runImperfectEqTrace IEQ (.query h onYes onCe) 0 hist =
      PMF.pure (listMajorityVote hist, hist) := by rfl

omit [Fintype X] in
theorem runImperfectEqTrace_query_succ (IEQ : (X → Bool) → PMF (X × Bool)) {n : ℕ}
    (h onYes : X → Bool) (onCe : X × Bool → EqQueryTree X n) (r : ℕ) (hist : List (X → Bool)) :
    runImperfectEqTrace IEQ (.query h onYes onCe) (r + 1) hist =
      (IEQ h).bind fun xb =>
        if xb.2 ≠ h xb.1 then runImperfectEqTrace IEQ (onCe xb) r (h :: hist)
        else runImperfectEqTrace IEQ (.query h onYes onCe) r (h :: hist) := by rfl

/-- **Algorithm 2** (`alg:imperfect_equiv_queries`): output hypothesis distribution with imperfect
query budget `R`. -/
noncomputable def runImperfectEqAlg (IEQ : (X → Bool) → PMF (X × Bool))
    {T : ℕ} (t : EqQueryTree X T) (R : ℕ) : PMF (X → Bool) :=
  (runImperfectEqTrace IEQ t R []).map Prod.fst

omit [Fintype X] in
theorem runImperfectEqAlg_eq_map (IEQ : (X → Bool) → PMF (X × Bool))
    {T : ℕ} (t : EqQueryTree X T) (R : ℕ) :
    runImperfectEqAlg IEQ t R = (runImperfectEqTrace IEQ t R []).map Prod.fst := by rfl

/-- One-step conditioning identity for `IEQ h`: averaging any bounded event indicator over
`xb ∼ IEQ h` splits into probability `q` of a counterexample drawn from `idealEquivQuery D c h`,
plus probability `1 - q` of a failed query. -/
private theorem ieq_bind_split {D : PMF X} {c : X → Bool} {ε p : ℝ}
    {IEQ : (X → Bool) → PMF (X × Bool)} (hIEQ : IsImperfectEquivOracle D c ε p IEQ)
    (h : X → Bool) {α : Type*} (fCe : X × Bool → PMF α) (fFail : PMF α) (S : Set α) :
    (((IEQ h).bind fun xb => if xb.2 ≠ h xb.1 then fCe xb else fFail).toOuterMeasure S).toReal =
      (imperfectSuccessProb IEQ h).toReal *
        (∑ xb : X × Bool,
          (idealEquivQuery D c h (some xb)).toReal * ((fCe xb).toOuterMeasure S).toReal) +
      (1 - (imperfectSuccessProb IEQ h).toReal) * (fFail.toOuterMeasure S).toReal := by
  classical
  set q := (imperfectSuccessProb IEQ h).toReal
  have hfail_mass : ∑ xb : X × Bool,
      (if ¬ xb.2 ≠ h xb.1 then (IEQ h xb).toReal else 0) = 1 - q := by
    have hcomp := toOuterMeasure_toReal_add_compl (IEQ h) {xb : X × Bool | xb.2 ≠ h xb.1}
    have hc : ((IEQ h).toOuterMeasure {xb : X × Bool | xb.2 ≠ h xb.1}ᶜ).toReal =
        ∑ xb : X × Bool, if ¬ xb.2 ≠ h xb.1 then (IEQ h xb).toReal else 0 := by
      rw [toOuterMeasure_apply_toReal]
      refine sum_congr rfl fun xb _ => by simp
    change q + _ = 1 at hcomp
    linarith
  rw [toOuterMeasure_bind_toReal]
  have hsplit : ∑ xb : X × Bool, (IEQ h xb).toReal *
        ((if xb.2 ≠ h xb.1 then fCe xb else fFail).toOuterMeasure S).toReal =
      (∑ xb : X × Bool, if xb.2 ≠ h xb.1 then
        (IEQ h xb).toReal * ((fCe xb).toOuterMeasure S).toReal else 0) +
      (∑ xb : X × Bool, if ¬ xb.2 ≠ h xb.1 then
        (IEQ h xb).toReal * (fFail.toOuterMeasure S).toReal else 0) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun xb _ => by split_ifs <;> ring
  rw [hsplit]
  have hsecond : ∑ xb : X × Bool,
      (if ¬ xb.2 ≠ h xb.1 then (IEQ h xb).toReal * (fFail.toOuterMeasure S).toReal else 0) =
      (1 - q) * (fFail.toOuterMeasure S).toReal := by
    rw [← hfail_mass, sum_mul]
    refine sum_congr rfl fun xb _ => by split_ifs <;> ring
  rw [hsecond]
  congr 1
  rcases eq_or_lt_of_le (classifierDist_nonneg D h c) with h0 | hpos
  · have hq0 : imperfectSuccessProb IEQ h = 0 := hIEQ.success_eq_zero_of_dist_zero h0.symm
    have hq0R : q = 0 := by simp [q, hq0]
    rw [hq0R, zero_mul]
    refine sum_eq_zero fun xb _ => ?_
    by_cases hne : xb.2 ≠ h xb.1
    · have hzero : IEQ h xb = 0 := by
        have hle : IEQ h xb ≤ imperfectSuccessProb IEQ h := by
          rw [imperfectSuccessProb, PMF.toOuterMeasure_apply_fintype]
          calc IEQ h xb = ({y : X × Bool | y.2 ≠ h y.1}).indicator (IEQ h) xb := by simp [hne]
            _ ≤ ∑ y : X × Bool, ({y : X × Bool | y.2 ≠ h y.1}).indicator (IEQ h) y :=
              single_le_sum (f := fun y => ({y : X × Bool | y.2 ≠ h y.1}).indicator (IEQ h) y)
                (fun _ _ => zero_le) (mem_univ xb)
        exact le_antisymm (hle.trans hq0.le) zero_le
      simp [hne, hzero]
    · simp [hne]
  · rw [mul_sum]
    refine sum_congr rfl fun xb _ => ?_
    rcases xb with ⟨x, b⟩
    by_cases hbc : b = c x
    · subst hbc
      by_cases hne : c x ≠ h x
      · dsimp only
        rw [ite_eq_left hne, hIEQ.cond_eq_ideal h x (Ne.symm hne), ENNReal.toReal_mul]
        dsimp only [q]
        ring
      · push Not at hne
        dsimp only
        simp [hne, idealEquivQuery_some_apply]
    · have hzero1 : IEQ h (x, b) = 0 := by
        by_contra hnz
        exact hbc (hIEQ.support_labeled h x b (by rwa [PMF.mem_support_iff]))
      have hzero2 : idealEquivQuery D c h (some (x, b)) = 0 := by
        rw [idealEquivQuery_some_apply]; simp [hbc]
      simp [hzero1, hzero2]

private theorem sum_idealEquivQuery_some_le_one (D : PMF X) (c h : X → Bool) :
    ∑ xb : X × Bool, (idealEquivQuery D c h (some xb)).toReal ≤ 1 := by
  have hsum : ∑ o : Option (X × Bool), (idealEquivQuery D c h o).toReal = 1 := by
    have h1 : ∑ o : Option (X × Bool), idealEquivQuery D c h o = 1 := by
      simpa only [tsum_fintype] using (idealEquivQuery D c h).tsum_coe
    rw [← ENNReal.toReal_sum (fun o _ => PMF.apply_ne_top _ o), h1, ENNReal.toReal_one]
  rw [Fintype.sum_option] at hsum
  linarith [ENNReal.toReal_nonneg (a := idealEquivQuery D c h none)]

/-- Core induction for **Lemma 4.5**: starting from `t : EqQueryTree X n`, remaining budget `r`,
and history `hist`, the probability that more than `f_rem` additional feasible queries are made is
at most `binomTail p n f_rem`. -/
private theorem feasibleCount_exceed_le_binomTail {D : PMF X} {c : X → Bool} {ε p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {IEQ : (X → Bool) → PMF (X × Bool)} (hIEQ : IsImperfectEquivOracle D c ε p IEQ) :
    ∀ (r : ℕ) {n : ℕ} (t : EqQueryTree X n) (hist : List (X → Bool)) (f_rem : ℕ),
      ((runImperfectEqTrace IEQ t r hist).toOuterMeasure
        {out | feasibleCount D c ε hist + f_rem < feasibleCount D c ε out.2}).toReal ≤
        binomTail p n f_rem := by
  intro r
  induction r with
  | zero =>
      intro n t hist f_rem
      cases t <;>
        simp [runImperfectEqTrace, PMF.toOuterMeasure_pure_apply, binomTail_nonneg hp0 hp1]
  | succ r ih =>
      intro n t hist f_rem
      cases t with
      | output h =>
          simp [runImperfectEqTrace, PMF.toOuterMeasure_pure_apply, binomTail_nonneg hp0 hp1]
      | @query n' h onYes onCe =>
          set S : Set ((X → Bool) × List (X → Bool)) :=
            {out | feasibleCount D c ε hist + f_rem < feasibleCount D c ε out.2}
          rw [runImperfectEqTrace, ieq_bind_split hIEQ h]
          set q := (imperfectSuccessProb IEQ h).toReal
          have hq0 : 0 ≤ q := ENNReal.toReal_nonneg
          have hq1 : q ≤ 1 := by
            simpa using ENNReal.toReal_mono ENNReal.one_ne_top (imperfectSuccessProb_le_one IEQ h)
          by_cases hfeas : ε ≤ classifierDist D h c
          · cases f_rem with
            | zero =>
                rw [binomTail]
                have hce1 : ∑ xb : X × Bool,
                    (idealEquivQuery D c h (some xb)).toReal *
                      ((runImperfectEqTrace IEQ (onCe xb) r (h :: hist)).toOuterMeasure S).toReal ≤
                    1 :=
                  (sum_le_sum fun xb _ => mul_le_mul_of_nonneg_left (by
                    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (toOuterMeasure_le_one _ S))
                    ENNReal.toReal_nonneg).trans
                    (by simpa using sum_idealEquivQuery_some_le_one D c h)
                have hfail1 : ((runImperfectEqTrace IEQ (.query h onYes onCe) r
                    (h :: hist)).toOuterMeasure S).toReal ≤ 1 := by
                  simpa using ENNReal.toReal_mono ENNReal.one_ne_top (toOuterMeasure_le_one _ S)
                nlinarith
            | succ f' =>
                have hS_eq : S = {out | feasibleCount D c ε (h :: hist) + f' <
                    feasibleCount D c ε out.2} := by
                  ext out; simp only [S, Set.mem_ofPred_eq, feasibleCount_cons, hfeas, ↓reduceIte]
                  omega
                have hce_bound : ∑ xb : X × Bool,
                    (idealEquivQuery D c h (some xb)).toReal *
                      ((runImperfectEqTrace IEQ (onCe xb) r (h :: hist)).toOuterMeasure S).toReal ≤
                    binomTail p n' f' := by
                  calc _ ≤ (∑ xb : X × Bool, (idealEquivQuery D c h (some xb)).toReal) *
                        binomTail p n' f' := by
                        rw [sum_mul]
                        refine sum_le_sum fun xb _ => mul_le_mul_of_nonneg_left ?_
                          ENNReal.toReal_nonneg
                        rw [hS_eq]; exact ih (onCe xb) (h :: hist) f'
                    _ ≤ 1 * binomTail p n' f' := mul_le_mul_of_nonneg_right
                        (sum_idealEquivQuery_some_le_one D c h) (binomTail_nonneg hp0 hp1 n' f')
                    _ = binomTail p n' f' := one_mul _
                have hfail_bound : ((runImperfectEqTrace IEQ (.query h onYes onCe) r
                    (h :: hist)).toOuterMeasure S).toReal ≤ binomTail p (n' + 1) f' := by
                  rw [hS_eq]; exact ih (.query h onYes onCe) (h :: hist) f'
                have hp_le_q : p ≤ q := by
                  have hge := ENNReal.toReal_mono (imperfectSuccessProb_ne_top IEQ h)
                    (hIEQ.success_ge h hfeas)
                  rwa [ENNReal.toReal_ofReal hp0] at hge
                exact (add_le_add (mul_le_mul_of_nonneg_left hce_bound hq0)
                  (mul_le_mul_of_nonneg_left hfail_bound (by linarith))).trans
                  (binomTail_step_le hp0 hp1 hp_le_q n' f')
          · have hS_eq : S = {out | feasibleCount D c ε (h :: hist) + f_rem <
                feasibleCount D c ε out.2} := by
              ext out; simp [S, feasibleCount_cons, hfeas]
            have hce_bound : ∑ xb : X × Bool,
                (idealEquivQuery D c h (some xb)).toReal *
                  ((runImperfectEqTrace IEQ (onCe xb) r (h :: hist)).toOuterMeasure S).toReal ≤
                binomTail p (n' + 1) f_rem := by
              calc _ ≤ (∑ xb : X × Bool, (idealEquivQuery D c h (some xb)).toReal) *
                    binomTail p (n' + 1) f_rem := by
                    rw [sum_mul]
                    refine sum_le_sum fun xb _ => mul_le_mul_of_nonneg_left ?_
                      ENNReal.toReal_nonneg
                    rw [hS_eq]
                    exact (ih (onCe xb) (h :: hist) f_rem).trans
                      (binomTail_mono_left hp0 hp1 (Nat.le_succ n') f_rem)
                _ ≤ 1 * binomTail p (n' + 1) f_rem := mul_le_mul_of_nonneg_right
                    (sum_idealEquivQuery_some_le_one D c h)
                    (binomTail_nonneg hp0 hp1 (n' + 1) f_rem)
                _ = binomTail p (n' + 1) f_rem := one_mul _
            have hfail_bound : ((runImperfectEqTrace IEQ (.query h onYes onCe) r
                (h :: hist)).toOuterMeasure S).toReal ≤ binomTail p (n' + 1) f_rem := by
              rw [hS_eq]; exact ih (.query h onYes onCe) (h :: hist) f_rem
            have hlin := add_le_add (mul_le_mul_of_nonneg_left hce_bound hq0)
              (mul_le_mul_of_nonneg_left hfail_bound (by linarith : 0 ≤ 1 - q))
            linarith

/-- **Lemma 4.5** (`lem:feasible_bound`): for any ideal equivalence-query tree `t` making at most
`T_E` queries and any budget `m : ℕ` with `2 * T_E / p + (1 / (2 * p²)) * log (1 / δ) ≤ m`, with
probability at least `1 - δ` the total number of imperfect equivalence queries spent on feasible
hypotheses is at most `m`. -/
theorem imperfectEq_feasible_queries_le {D : PMF X} {c : X → Bool} {ε p δ : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hδ : 0 < δ)
    {IEQ : (X → Bool) → PMF (X × Bool)} (hIEQ : IsImperfectEquivOracle D c ε p IEQ)
    {T_E : ℕ} (t : EqQueryTree X T_E) (R m : ℕ)
    (hm : 2 * (T_E : ℝ) / p + (1 / (2 * p ^ 2)) * Real.log (1 / δ) ≤ (m : ℝ)) :
    1 - δ ≤ ((runImperfectEqTrace IEQ t R []).toOuterMeasure
      {out | feasibleCount D c ε out.2 ≤ m}).toReal := by
  have hcomp := toOuterMeasure_toReal_add_compl (runImperfectEqTrace IEQ t R [])
    {out | feasibleCount D c ε out.2 ≤ m}
  have hcompl_eq : {out : (X → Bool) × List (X → Bool) | feasibleCount D c ε out.2 ≤ m}ᶜ =
      {out | feasibleCount D c ε [] + m < feasibleCount D c ε out.2} := by
    ext out
    simp [feasibleCount]
  rw [hcompl_eq] at hcomp
  have htail := (feasibleCount_exceed_le_binomTail hp0.le hp1 hIEQ R t [] m).trans
    (binomTail_le_of_budget hp0 hp1 hδ T_E m hm)
  linarith

/-- Core multiplicative coupling for **Theorem 4.7**: if `3 * (feasibleCount hist + f_rem) ≤ R`
(where `R = hist.length + r > 0`), then the probability that Algorithm 2 outputs a `4 ε`-accurate
hypothesis is at least `(ideal_success_prob t) * (1 - binomTail p n f_rem)`. -/
private theorem imperfectEq_success_ge_mul {D : PMF X} {c : X → Bool} {ε p : ℝ}
    (hε : 0 < ε) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {IEQ : (X → Bool) → PMF (X × Bool)} (hIEQ : IsImperfectEquivOracle D c ε p IEQ) :
    ∀ (r : ℕ) {n : ℕ} (t : EqQueryTree X n) (hist : List (X → Bool)) (f_rem : ℕ),
      0 < hist.length + r →
      3 * (feasibleCount D c ε hist + f_rem) ≤ hist.length + r →
      ((runIdealEq D c t).toOuterMeasure {h | classifierDist D h c ≤ ε}).toReal *
        (1 - binomTail p n f_rem) ≤
        ((runImperfectEqTrace IEQ t r hist).toOuterMeasure
          {out | classifierDist D out.1 c ≤ 4 * ε}).toReal := by
  intro r
  induction r with
  | zero =>
      intro n t hist f_rem hRpos hbudget
      cases t with
      | output h =>
          simp only [runIdealEq, runImperfectEqTrace, PMF.toOuterMeasure_pure_apply]
          have hbt0 : 0 ≤ 1 - binomTail p n f_rem := by linarith [binomTail_le_one hp0 hp1 n f_rem]
          have hbt1 : 1 - binomTail p n f_rem ≤ 1 := by linarith [binomTail_nonneg hp0 hp1 n f_rem]
          by_cases hgood : classifierDist D h c ≤ ε
          · have hgood4 : classifierDist D h c ≤ 4 * ε := by linarith
            simp [hgood, hgood4, hbt1]
          · simp [hgood]
      | @query n' h onYes onCe =>
          have hlen : 0 < hist.length := by omega
          have hfeas : 3 * feasibleCount D c ε hist ≤ hist.length := by omega
          have hm_good : (listMajorityVote hist, hist) ∈
              {out : (X → Bool) × List (X → Bool) | classifierDist D out.1 c ≤ 4 * ε} :=
            le_of_lt (classifierDist_listMajorityVote_lt D c ε hist hlen hfeas)
          rw [runImperfectEqTrace, PMF.toOuterMeasure_pure_apply]
          simp only [hm_good, ↓reduceIte, ENNReal.toReal_one]
          have h1 : ((runIdealEq D c (.query h onYes onCe)).toOuterMeasure
              {h' | classifierDist D h' c ≤ ε}).toReal ≤ 1 := by
            simpa using ENNReal.toReal_mono ENNReal.one_ne_top (toOuterMeasure_le_one _ _)
          have h2 : 1 - binomTail p (n' + 1) f_rem ≤ 1 := by
            linarith [binomTail_nonneg hp0 hp1 (n' + 1) f_rem]
          have h3 : 0 ≤ 1 - binomTail p (n' + 1) f_rem := by
            linarith [binomTail_le_one hp0 hp1 (n' + 1) f_rem]
          have hnn : 0 ≤ ((runIdealEq D c (.query h onYes onCe)).toOuterMeasure
              {h' | classifierDist D h' c ≤ ε}).toReal := ENNReal.toReal_nonneg
          nlinarith
  | succ r ih =>
      intro n t hist f_rem hRpos hbudget
      cases t with
      | output h =>
          simp only [runIdealEq, runImperfectEqTrace, PMF.toOuterMeasure_pure_apply]
          have hbt1 : 1 - binomTail p n f_rem ≤ 1 := by linarith [binomTail_nonneg hp0 hp1 n f_rem]
          by_cases hgood : classifierDist D h c ≤ ε
          · have hgood4 : classifierDist D h c ≤ 4 * ε := by linarith
            simp [hgood, hgood4, hbt1]
          · simp [hgood]
      | @query n' h onYes onCe =>
          set G4 : Set ((X → Bool) × List (X → Bool)) := {out | classifierDist D out.1 c ≤ 4 * ε}
          set G1 : Set (X → Bool) := {h' | classifierDist D h' c ≤ ε}
          set q := (imperfectSuccessProb IEQ h).toReal
          have hq0 : 0 ≤ q := ENNReal.toReal_nonneg
          have hq1 : q ≤ 1 := by
            simpa using ENNReal.toReal_mono ENNReal.one_ne_top (imperfectSuccessProb_le_one IEQ h)
          have hideal_nn : 0 ≤ ((runIdealEq D c (.query h onYes onCe)).toOuterMeasure G1).toReal :=
            ENNReal.toReal_nonneg
          have hideal_split : 0 < classifierDist D h c →
              ((runIdealEq D c (.query h onYes onCe)).toOuterMeasure G1).toReal =
                ∑ xb : X × Bool, (idealEquivQuery D c h (some xb)).toReal *
                  ((runIdealEq D c (onCe xb)).toOuterMeasure G1).toReal := by
            intro hpos
            rw [runIdealEq, toOuterMeasure_bind_toReal, Fintype.sum_option,
              idealEquivQuery_none_of_dist_pos D c h hpos, ENNReal.toReal_zero, zero_mul, zero_add]
          rw [runImperfectEqTrace, ieq_bind_split hIEQ h]
          have hRpos' : 0 < (h :: hist).length + r := by simp
          by_cases hfeas : ε ≤ classifierDist D h c
          · cases f_rem with
            | zero =>
                rw [binomTail, sub_self, mul_zero]
                have h1 : 0 ≤ ∑ xb : X × Bool, (idealEquivQuery D c h (some xb)).toReal *
                    ((runImperfectEqTrace IEQ (onCe xb) r (h :: hist)).toOuterMeasure G4).toReal :=
                  sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
                have h2 : 0 ≤ ((runImperfectEqTrace IEQ (.query h onYes onCe) r
                    (h :: hist)).toOuterMeasure G4).toReal := ENNReal.toReal_nonneg
                nlinarith
            | succ f' =>
                have hpos : 0 < classifierDist D h c := hε.trans_le hfeas
                have hbud' : 3 * (feasibleCount D c ε (h :: hist) + f') ≤
                    (h :: hist).length + r := by
                  simp only [List.length_cons, feasibleCount_cons, hfeas, ↓reduceIte]
                  omega
                have hce_ge : ((runIdealEq D c (.query h onYes onCe)).toOuterMeasure G1).toReal *
                    (1 - binomTail p n' f') ≤
                    ∑ xb : X × Bool, (idealEquivQuery D c h (some xb)).toReal *
                      ((runImperfectEqTrace IEQ (onCe xb) r (h :: hist)).toOuterMeasure
                        G4).toReal := by
                    rw [hideal_split hpos, sum_mul]
                    refine sum_le_sum fun xb _ => ?_
                    rw [mul_assoc]
                    exact mul_le_mul_of_nonneg_left (ih (onCe xb) (h :: hist) f' hRpos' hbud')
                      ENNReal.toReal_nonneg
                have hfail_ge : ((runIdealEq D c (.query h onYes onCe)).toOuterMeasure G1).toReal *
                    (1 - binomTail p (n' + 1) f') ≤
                    ((runImperfectEqTrace IEQ (.query h onYes onCe) r
                      (h :: hist)).toOuterMeasure G4).toReal :=
                  ih (.query h onYes onCe) (h :: hist) f' hRpos' hbud'
                have hp_le_q : p ≤ q := by
                  have hge := ENNReal.toReal_mono (imperfectSuccessProb_ne_top IEQ h)
                    (hIEQ.success_ge h hfeas)
                  rwa [ENNReal.toReal_ofReal hp0] at hge
                have hbt_step := binomTail_step_le hp0 hp1 hp_le_q n' f'
                calc ((runIdealEq D c (.query h onYes onCe)).toOuterMeasure G1).toReal *
                      (1 - binomTail p (n' + 1) (f' + 1))
                    ≤ ((runIdealEq D c (.query h onYes onCe)).toOuterMeasure G1).toReal *
                      (1 - (q * binomTail p n' f' + (1 - q) * binomTail p (n' + 1) f')) :=
                      mul_le_mul_of_nonneg_left (by linarith) hideal_nn
                  _ = q * (((runIdealEq D c (.query h onYes onCe)).toOuterMeasure G1).toReal *
                        (1 - binomTail p n' f')) +
                      (1 - q) * (((runIdealEq D c (.query h onYes onCe)).toOuterMeasure G1).toReal *
                        (1 - binomTail p (n' + 1) f')) := by ring
                  _ ≤ q * (∑ xb : X × Bool, (idealEquivQuery D c h (some xb)).toReal *
                        ((runImperfectEqTrace IEQ (onCe xb) r (h :: hist)).toOuterMeasure
                          G4).toReal)
                      + (1 - q) * ((runImperfectEqTrace IEQ (.query h onYes onCe) r
                        (h :: hist)).toOuterMeasure G4).toReal :=
                      add_le_add (mul_le_mul_of_nonneg_left hce_ge hq0)
                        (mul_le_mul_of_nonneg_left hfail_ge (by linarith))
          · have hbud' : 3 * (feasibleCount D c ε (h :: hist) + f_rem) ≤
                (h :: hist).length + r := by
              simp only [List.length_cons, feasibleCount_cons, hfeas, ↓reduceIte, add_zero]
              omega
            have hfail_ge : ((runIdealEq D c (.query h onYes onCe)).toOuterMeasure G1).toReal *
                (1 - binomTail p (n' + 1) f_rem) ≤
                ((runImperfectEqTrace IEQ (.query h onYes onCe) r
                  (h :: hist)).toOuterMeasure G4).toReal :=
              ih (.query h onYes onCe) (h :: hist) f_rem hRpos' hbud'
            rcases eq_or_lt_of_le (classifierDist_nonneg D h c) with h0 | hpos
            · have hq0_eq : (imperfectSuccessProb IEQ h).toReal = 0 := by
                simp [hIEQ.success_eq_zero_of_dist_zero h0.symm]
              rw [hq0_eq, zero_mul, zero_add, sub_zero, one_mul]
              exact hfail_ge
            · have hce_ge : ((runIdealEq D c (.query h onYes onCe)).toOuterMeasure G1).toReal *
                  (1 - binomTail p (n' + 1) f_rem) ≤
                  ∑ xb : X × Bool, (idealEquivQuery D c h (some xb)).toReal *
                    ((runImperfectEqTrace IEQ (onCe xb) r (h :: hist)).toOuterMeasure
                      G4).toReal := by
                rw [hideal_split hpos, sum_mul]
                refine sum_le_sum fun xb _ => ?_
                rw [mul_assoc]
                refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
                have hmono : 1 - binomTail p (n' + 1) f_rem ≤ 1 - binomTail p n' f_rem := by
                  linarith [binomTail_mono_left hp0 hp1 (Nat.le_succ n') f_rem]
                exact (mul_le_mul_of_nonneg_left hmono ENNReal.toReal_nonneg).trans
                  (ih (onCe xb) (h :: hist) f_rem hRpos' hbud')
              calc ((runIdealEq D c (.query h onYes onCe)).toOuterMeasure G1).toReal *
                    (1 - binomTail p (n' + 1) f_rem)
                  = q * (((runIdealEq D c (.query h onYes onCe)).toOuterMeasure G1).toReal *
                      (1 - binomTail p (n' + 1) f_rem)) +
                    (1 - q) * (((runIdealEq D c (.query h onYes onCe)).toOuterMeasure G1).toReal *
                      (1 - binomTail p (n' + 1) f_rem)) := by ring
                _ ≤ q * (∑ xb : X × Bool, (idealEquivQuery D c h (some xb)).toReal *
                      ((runImperfectEqTrace IEQ (onCe xb) r (h :: hist)).toOuterMeasure G4).toReal)
                    + (1 - q) * ((runImperfectEqTrace IEQ (.query h onYes onCe) r
                      (h :: hist)).toOuterMeasure G4).toReal :=
                    add_le_add (mul_le_mul_of_nonneg_left hce_ge hq0)
                      (mul_le_mul_of_nonneg_left hfail_ge (by linarith))

/-- Imperfect equivalence query budget `R = 3 * max 1 ⌈2 T_E / p + (1 / (2 p²)) log (1 / δ)⌉₊`
used by Algorithm 2 (Theorem 4.7). -/
noncomputable def imperfectEqBudget (T_E : ℕ) (p δ : ℝ) : ℕ :=
  3 * max 1 ⌈2 * (T_E : ℝ) / p + (1 / (2 * p ^ 2)) * Real.log (1 / δ)⌉₊

theorem imperfectEqBudget_pos (T_E : ℕ) (p δ : ℝ) : 0 < imperfectEqBudget T_E p δ := by
  unfold imperfectEqBudget
  have : 1 ≤ max 1 ⌈2 * (T_E : ℝ) / p + (1 / (2 * p ^ 2)) * Real.log (1 / δ)⌉₊ := le_max_left _ _
  omega

theorem imperfectEqBudget_le (T_E : ℕ) {p δ : ℝ} (hp : 0 < p) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (imperfectEqBudget T_E p δ : ℝ) ≤
      3 * max 1 (2 * (T_E : ℝ) / p + (1 / (2 * p ^ 2)) * Real.log (1 / δ) + 1) := by
  unfold imperfectEqBudget
  have hlog_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [one_le_div hδ0]; exact hδ1)
  have harg_nn : 0 ≤ 2 * (T_E : ℝ) / p + (1 / (2 * p ^ 2)) * Real.log (1 / δ) := by positivity
  have hceil : (⌈2 * (T_E : ℝ) / p + (1 / (2 * p ^ 2)) * Real.log (1 / δ)⌉₊ : ℝ) ≤
      2 * (T_E : ℝ) / p + (1 / (2 * p ^ 2)) * Real.log (1 / δ) + 1 :=
    (Nat.ceil_lt_add_one harg_nn).le
  have hcast : ((3 * max 1 ⌈2 * (T_E : ℝ) / p +
      (1 / (2 * p ^ 2)) * Real.log (1 / δ)⌉₊ : ℕ) : ℝ) =
      3 * max 1 (⌈2 * (T_E : ℝ) / p + (1 / (2 * p ^ 2)) * Real.log (1 / δ)⌉₊ : ℝ) := by
    push_cast; rfl
  rw [hcast]
  gcongr

theorem imperfectEqBudget_div_three_ge (T_E : ℕ) (p δ : ℝ) :
    2 * (T_E : ℝ) / p + (1 / (2 * p ^ 2)) * Real.log (1 / δ) ≤
      ((imperfectEqBudget T_E p δ / 3 : ℕ) : ℝ) := by
  have hdiv : imperfectEqBudget T_E p δ / 3 =
      max 1 ⌈2 * (T_E : ℝ) / p + (1 / (2 * p ^ 2)) * Real.log (1 / δ)⌉₊ := by
    unfold imperfectEqBudget; omega
  rw [hdiv]
  have hle : (⌈2 * (T_E : ℝ) / p + (1 / (2 * p ^ 2)) * Real.log (1 / δ)⌉₊ : ℝ) ≤
      ((max 1 ⌈2 * (T_E : ℝ) / p + (1 / (2 * p ^ 2)) * Real.log (1 / δ)⌉₊ : ℕ) : ℝ) := by
    exact_mod_cast le_max_right 1 _
  exact (Nat.le_ceil _).trans hle

/-- **Theorem 4.7** (sharp `(1 - δ)²` form): if an ideal equivalence-query tree `t` making at most
`T_E` queries achieves error `≤ ε` with probability at least `1 - δ`, then Algorithm 2 with any
positive budget `R` satisfying `2 * T_E / p + (1 / (2 * p²)) * log (1 / δ) ≤ ⌊R / 3⌋` outputs a
hypothesis `h` with `classifierDist D h c ≤ 4 * ε` with probability at least `(1 - δ)²`. -/
theorem imperfectEq_pac_guarantee_sq {D : PMF X} {c : X → Bool} {ε p δ : ℝ}
    (hε : 0 < ε) (hp0 : 0 < p) (hp1 : p ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {IEQ : (X → Bool) → PMF (X × Bool)} (hIEQ : IsImperfectEquivOracle D c ε p IEQ)
    {T_E : ℕ} (t : EqQueryTree X T_E)
    (hideal : 1 - δ ≤ ((runIdealEq D c t).toOuterMeasure {h | classifierDist D h c ≤ ε}).toReal)
    {R : ℕ} (hRpos : 0 < R)
    (hR : 2 * (T_E : ℝ) / p + (1 / (2 * p ^ 2)) * Real.log (1 / δ) ≤ ((R / 3 : ℕ) : ℝ)) :
    (1 - δ) ^ 2 ≤
      ((runImperfectEqAlg IEQ t R).toOuterMeasure {h | classifierDist D h c ≤ 4 * ε}).toReal := by
  have hmap : (runImperfectEqAlg IEQ t R).toOuterMeasure {h | classifierDist D h c ≤ 4 * ε} =
      (runImperfectEqTrace IEQ t R []).toOuterMeasure {out | classifierDist D out.1 c ≤ 4 * ε} := by
    rw [runImperfectEqAlg, PMF.toOuterMeasure_map_apply]
    rfl
  rw [hmap]
  have hbud : 3 * (feasibleCount D c ε [] + R / 3) ≤ ([] : List (X → Bool)).length + R := by
    simp only [feasibleCount, List.filter_nil, List.length_nil, zero_add]
    omega
  have hR' : 0 < ([] : List (X → Bool)).length + R := by simpa using hRpos
  have hcore := imperfectEq_success_ge_mul hε hp0.le hp1 hIEQ R t [] (R / 3) hR' hbud
  have hbt : binomTail p T_E (R / 3) ≤ δ := binomTail_le_of_budget hp0 hp1 hδ0 T_E (R / 3) hR
  have h1 : 0 ≤ 1 - δ := by linarith
  have h2 : 1 - δ ≤ 1 - binomTail p T_E (R / 3) := by linarith
  calc (1 - δ) ^ 2 = (1 - δ) * (1 - δ) := sq (1 - δ)
    _ ≤ ((runIdealEq D c t).toOuterMeasure {h | classifierDist D h c ≤ ε}).toReal *
          (1 - binomTail p T_E (R / 3)) :=
        mul_le_mul hideal h2 h1 ENNReal.toReal_nonneg
    _ ≤ _ := hcore

/-- **Theorem 4.7**: with budget `R = imperfectEqBudget T_E p δ`, Algorithm 2 produces a hypothesis
`h` with `classifierDist D h c ≤ 4 * ε` with probability at least `1 - 2 * δ`. -/
theorem imperfectEq_pac_guarantee {D : PMF X} {c : X → Bool} {ε p δ : ℝ}
    (hε : 0 < ε) (hp0 : 0 < p) (hp1 : p ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {IEQ : (X → Bool) → PMF (X × Bool)} (hIEQ : IsImperfectEquivOracle D c ε p IEQ)
    {T_E : ℕ} (t : EqQueryTree X T_E)
    (hideal : 1 - δ ≤ ((runIdealEq D c t).toOuterMeasure {h | classifierDist D h c ≤ ε}).toReal) :
    1 - 2 * δ ≤
      ((runImperfectEqAlg IEQ t (imperfectEqBudget T_E p δ)).toOuterMeasure
        {h | classifierDist D h c ≤ 4 * ε}).toReal := by
  have hsq := imperfectEq_pac_guarantee_sq hε hp0 hp1 hδ0 hδ1 hIEQ t hideal
    (imperfectEqBudget_pos T_E p δ) (imperfectEqBudget_div_three_ge T_E p δ)
  have hge : 1 - 2 * δ ≤ (1 - δ) ^ 2 := by nlinarith
  exact hge.trans hsq

end Algorithm2

end Papers.arxiv_2309_10887

