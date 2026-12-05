module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Claudet, Mehdi Mhalla, Simon
   Perdrix, "Small k-pairable states", arXiv:2309.09956, https://arxiv.org/abs/2309.09956.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
public import Papers.arxiv_2309_09956.TechnicalLemmas

import CslibFrontier.Foundations.Probability.Combinatorics.BinomialRandomGraph.EdgePattern
import CslibFrontier.Probability.Chernoff
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Random Graph Independent-Set Toggling Lemma (Lemma 2) and Chernoff Bridge

This module formalizes Lemma 2 (`lemma:probaS`, `main.tex:379-419`) of Nathan Claudet,
Mehdi Mhalla, and Simon Perdrix, *Small $k$-pairable states* (`arXiv:2309.09956`), on Mathlib's
canonical Erdős–Rényi random graph measure `SimpleGraph.binomialRandom` (`G(V, p)`), together with
coordinate-factorization and Chernoff-bound bridges used in Propositions 4 and 8.

## Main definitions

* `Papers.arxiv_2309_09956.edgeBoolEquiv`: equivalence between Boolean edge indicators on
  non-diagonal vertex pairs and simple graphs on `V`.
* `Papers.arxiv_2309_09956.bernoulliWeight`: finite product Bernoulli weight on `ι → Bool`.

## Main results

* `Papers.arxiv_2309_09956.binomialRandom_real_factor_dep`: exact coordinate-splitting
  factorization of `SimpleGraph.binomialRandom V p` over a finite subset `E` of non-diagonal pairs.
* `Papers.arxiv_2309_09956.binomialRandom_real_edgeCount_ge_le`: multiplicative Chernoff upper
  bound for the number of present edges in a fixed edge subset `F` under `G(V, p)`, derived from
  `Cslib.Probability.PMF.pi_sum_ge_one_add_mul`.
* `Papers.arxiv_2309_09956.binomialRandom_prob_no_indepSet_matching_pairs_le`: Lemma 2
  (`lemma:probaS`, `main.tex:379-419`).
-/

public section

namespace Papers.arxiv_2309_09956

open MeasureTheory ProbabilityTheory SimpleGraph Finset

section BernoulliProductHelpers

/-- Canonical equivalence between Boolean indicators on non-diagonal pairs and `SimpleGraph V`. -/
noncomputable def edgeBoolEquiv (V : Type*) : ({ e : Sym2 V // ¬ e.IsDiag } → Bool) ≃
    SimpleGraph V where
  toFun ω := {
    Adj := fun u v => ∃ h : u ≠ v, ω ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr h⟩ = true
    symm := ⟨fun _ _ ⟨h, hω⟩ => ⟨h.symm, by simpa [Sym2.eq_swap] using hω⟩⟩
    loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩
  }
  invFun G e := by classical exact decide (e.1 ∈ G.edgeSet)
  left_inv ω := by
    classical
    funext ⟨e, hnd⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp hnd
      simp [huv]
  right_inv G := by
    classical
    ext u v
    constructor
    · rintro ⟨_, h⟩; exact of_decide_eq_true h
    · intro h; exact ⟨G.ne_of_adj h, decide_eq_true h⟩

theorem edgeBoolEquiv_adj {V : Type*} (ω : { e : Sym2 V // ¬ e.IsDiag } → Bool) (u v : V) :
    (edgeBoolEquiv V ω).Adj u v ↔
      ∃ h : u ≠ v, ω ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr h⟩ = true := by rfl

theorem edgeBoolEquiv_mem_edgeSet {V : Type*} (ω : { e : Sym2 V // ¬ e.IsDiag } → Bool)
    (e : { e : Sym2 V // ¬ e.IsDiag }) :
    e.1 ∈ (edgeBoolEquiv V ω).edgeSet ↔ ω e = true := by
  rcases e with ⟨e, hnd⟩
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp hnd
    rw [SimpleGraph.mem_edgeSet, edgeBoolEquiv_adj]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨huv, h⟩⟩

/-- Finite Bernoulli product weight `∏ e, if ω e then p else (1 - p)` on `ι → Bool`. -/
def bernoulliWeight {ι : Type*} [Fintype ι] (p : unitInterval) (ω : ι → Bool) : ℝ :=
  ∏ e : ι, if ω e then (p : ℝ) else 1 - (p : ℝ)

theorem bernoulliWeight_eq {ι : Type*} [Fintype ι] (p : unitInterval) (ω : ι → Bool) :
    bernoulliWeight p ω = ∏ e : ι, if ω e then (p : ℝ) else 1 - (p : ℝ) := by rfl

theorem bernoulliWeight_nonneg {ι : Type*} [Fintype ι] (p : unitInterval) (ω : ι → Bool) :
    0 ≤ bernoulliWeight p ω := by
  unfold bernoulliWeight
  refine Finset.prod_nonneg fun e _ => ?_
  split_ifs
  · exact p.2.1
  · linarith [p.2.2]

theorem sum_bernoulliWeight_univ {ι : Type*} [Fintype ι] [DecidableEq ι] (p : unitInterval) :
    ∑ ω : ι → Bool, bernoulliWeight p ω = 1 := by
  have h1 : ∀ f : ι → Bool → ℝ, (∑ ω : ι → Bool, ∏ e : ι, f e (ω e)) =
      ∏ e : ι, (f e false + f e true) := by
    intro f
    rw [← Fintype.prod_sum]
    refine Finset.prod_congr rfl fun e _ => by rw [Fintype.sum_bool, add_comm]
  unfold bernoulliWeight
  rw [h1 (fun _ b => if b then (p : ℝ) else 1 - (p : ℝ))]
  refine Finset.prod_eq_one fun _ _ => by simp

/-- Every subset of `SimpleGraph V` for finite `V` is measurable. -/
theorem measurableSet_simpleGraph_of_fintype {V : Type*} [Finite V] (A : Set (SimpleGraph V)) :
    MeasurableSet A := by
  cases nonempty_fintype V
  classical
  have hsing : ∀ G : SimpleGraph V, MeasurableSet ({G} : Set (SimpleGraph V)) := by
    intro G
    let t : Finset (Sym2 V) := Finset.univ.filter fun e => ¬ e.IsDiag
    have heq : ({G} : Set (SimpleGraph V)) =
        ⋂ e ∈ t, if e ∈ G.edgeSet then { H : SimpleGraph V | e ∈ H.edgeSet }
          else { H : SimpleGraph V | e ∈ H.edgeSet }ᶜ := by
      ext H
      simp only [Set.mem_singleton_iff, Set.mem_iInter]
      constructor
      · rintro rfl e _; split_ifs with h <;> simp [h]
      · intro hall
        ext u v
        by_cases huv : u = v
        · subst huv; simp
        · have ht : s(u, v) ∈ t := by simp [t, Sym2.mk_isDiag_iff, huv]
          have h := hall s(u, v) ht
          split_ifs at h with hG
          · exact ⟨fun _ => hG, fun _ => h⟩
          · exact ⟨fun hH => absurd hH h, fun hG' => absurd hG' hG⟩
    rw [heq]
    refine Finset.measurableSet_biInter t fun e _ => ?_
    have hm : MeasurableSet { H : SimpleGraph V | e ∈ H.edgeSet } := by
      induction e using Sym2.ind with
      | _ u v =>
        have : { H : SimpleGraph V | s(u, v) ∈ H.edgeSet } = { H : SimpleGraph V | H.Adj u v } :=
          rfl
        rw [this]
        have hm_adj : Measurable (fun H : SimpleGraph V => H.Adj u v) :=
          (measurable_pi_apply v).comp ((measurable_pi_apply u).comp SimpleGraph.measurable_adj)
        simpa [Set.preimage, Set.mem_singleton_iff] using hm_adj (measurableSet_singleton True)
    split_ifs
    · exact hm
    · exact hm.compl
  have hunion : A = ⋃ G ∈ Finset.univ.filter (· ∈ A), ({G} : Set (SimpleGraph V)) := by
    ext G; simp
  rw [hunion]
  exact Finset.measurableSet_biUnion _ fun G _ => hsing G

theorem binomialRandom_real_singleton_edgeBoolEquiv {V : Type*} [Fintype V] [DecidableEq V]
    (p : unitInterval) (ω : { e : Sym2 V // ¬ e.IsDiag } → Bool) :
    (SimpleGraph.binomialRandom V p).real {edgeBoolEquiv V ω} = bernoulliWeight p ω := by
  classical
  let t : Finset (Sym2 V) := Finset.univ.filter fun e => ¬ e.IsDiag
  have ht : ∀ e ∈ t, ¬ e.IsDiag := fun e he => (Finset.mem_filter.mp he).2
  let b : Sym2 V → Bool := fun e => if h : ¬ e.IsDiag then ω ⟨e, h⟩ else false
  have hset : ({edgeBoolEquiv V ω} : Set (SimpleGraph V)) =
      { G : SimpleGraph V | ∀ e ∈ t, e ∈ G.edgeSet ↔ b e = true } := by
    ext G
    simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · rintro rfl e he
      have hnd : ¬ e.IsDiag := ht e he
      have hmem := edgeBoolEquiv_mem_edgeSet ω ⟨e, hnd⟩
      simpa [b, hnd] using hmem
    · intro hall
      ext u v
      rw [edgeBoolEquiv_adj]
      by_cases huv : u = v
      · subst huv; simp
      · have hnd : ¬ (s(u, v) : Sym2 V).IsDiag := Sym2.mk_isDiag_iff.not.mpr huv
        have hmem := hall s(u, v) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnd⟩)
        simp only [SimpleGraph.mem_edgeSet, b, hnd] at hmem
        exact ⟨fun h => ⟨huv, hmem.mp h⟩, fun ⟨_, h⟩ => hmem.mpr h⟩
  rw [hset, SimpleGraph.binomialRandom_real_edgePattern p t ht b, bernoulliWeight]
  refine Finset.prod_bij (fun e he => ⟨e, (Finset.mem_filter.mp he).2⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro _ _ _ _ h; exact congrArg Subtype.val h
  · intro e _; exact ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩, rfl⟩
  · intro e he; simp [b, (Finset.mem_filter.mp he).2]

theorem binomialRandom_real_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    (p : unitInterval) (A : Set (SimpleGraph V)) :
    (SimpleGraph.binomialRandom V p).real A =
      ∑ ω : { e : Sym2 V // ¬ e.IsDiag } → Bool,
        Set.indicator (edgeBoolEquiv V ⁻¹' A) (bernoulliWeight p) ω := by
  classical
  let ι := { e : Sym2 V // ¬ e.IsDiag }
  let s : Finset (ι → Bool) := Finset.univ.filter (fun ω => edgeBoolEquiv V ω ∈ A)
  have hU : A = ⋃ ω ∈ s, ({edgeBoolEquiv V ω} : Set (SimpleGraph V)) := by
    ext G
    simp only [Set.mem_iUnion, Set.mem_singleton_iff, Finset.mem_filter, Finset.mem_univ,
      true_and, s]
    constructor
    · intro hG; exact ⟨(edgeBoolEquiv V).symm G, by simp [hG], by simp⟩
    · rintro ⟨ω, hω, rfl⟩; exact hω
  nth_rw 1 [hU]
  rw [measureReal_biUnion_finset
    (fun ω₁ _ ω₂ _ hne => Set.disjoint_singleton.mpr fun hEq =>
      hne ((edgeBoolEquiv V).injective hEq))
    (fun ω _ => measurableSet_simpleGraph_of_fintype _)]
  calc ∑ ω ∈ s, (SimpleGraph.binomialRandom V p).real {edgeBoolEquiv V ω}
      = ∑ ω ∈ s, bernoulliWeight p ω :=
        Finset.sum_congr rfl fun ω _ => binomialRandom_real_singleton_edgeBoolEquiv p ω
    _ = ∑ ω : ι → Bool, Set.indicator (edgeBoolEquiv V ⁻¹' A) (bernoulliWeight p) ω := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun ω _ => ?_
        by_cases hω : edgeBoolEquiv V ω ∈ A
        · simp [hω]
        · simp [hω]

/-- Splitting equivalence `(ι → Bool) ≃ (E → Bool) × ({ e : ι // e ∉ E } → Bool)`. -/
private def splitBoolFun {ι : Type*} [DecidableEq ι] (E : Finset ι) :
    (ι → Bool) ≃ (E → Bool) × ({ e : ι // e ∉ E } → Bool) where
  toFun ω := (fun e => ω e.1, fun e => ω e.1)
  invFun p e := if h : e ∈ E then p.1 ⟨e, h⟩ else p.2 ⟨e, h⟩
  left_inv ω := by
    funext e; by_cases h : e ∈ E <;> simp [h]
  right_inv p := by
    apply Prod.ext
    · funext ⟨e, he⟩; simp [he]
    · funext ⟨e, he⟩; simp [he]

private theorem bernoulliWeight_split {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : unitInterval) (E : Finset ι) (α : E → Bool) (β : { e : ι // e ∉ E } → Bool) :
    bernoulliWeight p ((splitBoolFun E).symm (α, β)) =
      bernoulliWeight p α * bernoulliWeight p β := by
  unfold bernoulliWeight
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ E)]
  congr 1
  · refine Finset.prod_bij (fun e he => ⟨e, (Finset.mem_filter.mp he).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro _ _ _ _ h; exact congrArg Subtype.val h
    · intro e _; exact ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩, rfl⟩
    · intro e he; simp [splitBoolFun, (Finset.mem_filter.mp he).2]
  · refine Finset.prod_bij (fun e he => ⟨e, (Finset.mem_filter.mp he).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro _ _ _ _ h; exact congrArg Subtype.val h
    · intro e _; exact ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩, rfl⟩
    · intro e he; simp [splitBoolFun, (Finset.mem_filter.mp he).2]

/-- Exact coordinate-splitting factorization for `SimpleGraph.binomialRandom V p`: if for every
fixed assignment `α : E → Bool` on `E`, the predicate `D α ω` depends only on coordinates outside
`E`, then `G(V, p).real { G | D (ω|_E) ω } = ∑ α, bernoulliWeight p α * G(V, p).real { G | D α ω }`.
-/
theorem binomialRandom_real_factor_dep {V : Type*} [Finite V] [DecidableEq V]
    (p : unitInterval) (E : Finset { e : Sym2 V // ¬ e.IsDiag })
    (D : (E → Bool) → ({ e : Sym2 V // ¬ e.IsDiag } → Bool) → Prop)
    (hindep : ∀ (α : E → Bool) (ω₁ ω₂ : { e : Sym2 V // ¬ e.IsDiag } → Bool),
      (∀ e, e ∉ E → ω₁ e = ω₂ e) → (D α ω₁ ↔ D α ω₂)) :
    (SimpleGraph.binomialRandom V p).real
        { G : SimpleGraph V | D (fun e : E => (edgeBoolEquiv V).symm G e.1)
          ((edgeBoolEquiv V).symm G) } =
      ∑ α : E → Bool, bernoulliWeight p α *
        (SimpleGraph.binomialRandom V p).real
          { G : SimpleGraph V | D α ((edgeBoolEquiv V).symm G) } := by
  cases nonempty_fintype V
  classical
  let ι := { e : Sym2 V // ¬ e.IsDiag }
  have hsum_ind : ∀ (P : (ι → Bool) → Prop),
      (SimpleGraph.binomialRandom V p).real { G : SimpleGraph V | P ((edgeBoolEquiv V).symm G) } =
        ∑ ω : ι → Bool, bernoulliWeight p ω * if P ω then 1 else 0 := by
    intro P
    rw [binomialRandom_real_eq_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hP : P ω
    · simp [hP]
    · simp [hP]
  rw [hsum_ind (fun ω => D (fun e : E => ω e.1) ω),
    ← Equiv.sum_comp (splitBoolFun E).symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ => ?_
  have hrestr : ∀ β : { e : ι // e ∉ E } → Bool,
      (fun e : E => (splitBoolFun E).symm (α, β) e.1) = α := fun β => by
    funext ⟨e, he⟩; simp [splitBoolFun, he]
  have hL : ∑ β : { e : ι // e ∉ E } → Bool,
      bernoulliWeight p ((splitBoolFun E).symm (α, β)) *
        (if D (fun e : E => (splitBoolFun E).symm (α, β) e.1)
          ((splitBoolFun E).symm (α, β)) then 1 else 0) =
      bernoulliWeight p α * ∑ β : { e : ι // e ∉ E } → Bool,
        bernoulliWeight p β * (if D α ((splitBoolFun E).symm (α, β)) then 1 else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [hrestr β, bernoulliWeight_split]
    ring
  have hR : (SimpleGraph.binomialRandom V p).real
        { G : SimpleGraph V | D α ((edgeBoolEquiv V).symm G) } =
      ∑ β : { e : ι // e ∉ E } → Bool,
        bernoulliWeight p β * (if D α ((splitBoolFun E).symm (α, β)) then 1 else 0) := by
    rw [hsum_ind (D α), ← Equiv.sum_comp (splitBoolFun E).symm, Fintype.sum_prod_type]
    have hconst : ∀ (α' : E → Bool) (β : { e : ι // e ∉ E } → Bool),
        D α ((splitBoolFun E).symm (α', β)) ↔ D α ((splitBoolFun E).symm (α, β)) :=
      fun α' β => hindep α _ _ fun e he => by simp [splitBoolFun, he]
    calc ∑ α' : E → Bool, ∑ β : { e : ι // e ∉ E } → Bool,
          bernoulliWeight p ((splitBoolFun E).symm (α', β)) *
            (if D α ((splitBoolFun E).symm (α', β)) then 1 else 0)
        = ∑ α' : E → Bool, bernoulliWeight p α' *
            ∑ β : { e : ι // e ∉ E } → Bool,
              bernoulliWeight p β * (if D α ((splitBoolFun E).symm (α, β)) then 1 else 0) := by
          refine Finset.sum_congr rfl fun α' _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun β _ => ?_
          simp only [bernoulliWeight_split, hconst α' β]
          ring
      _ = (∑ α' : E → Bool, bernoulliWeight p α') *
            ∑ β : { e : ι // e ∉ E } → Bool,
              bernoulliWeight p β * (if D α ((splitBoolFun E).symm (α, β)) then 1 else 0) := by
          rw [Finset.sum_mul]
      _ = _ := by rw [sum_bernoulliWeight_univ, one_mul]
  rw [hL, hR]

/-- Multiplicative Chernoff bound for the number of present edges in a fixed edge subset `F` under
`SimpleGraph.binomialRandom V p`, derived from `Cslib.Probability.PMF.pi_sum_ge_one_add_mul`
(`main.tex:442`). -/
theorem binomialRandom_real_edgeCount_ge_le {V : Type*} [Finite V]
    (p : unitInterval) (F : Finset { e : Sym2 V // ¬ e.IsDiag }) {δ : ℝ} (hδ : 0 ≤ δ) :
    (SimpleGraph.binomialRandom V p).real
        { G : SimpleGraph V | (1 + δ) * ((F.card : ℝ) * (p : ℝ)) ≤
          (({ e ∈ (F : Set { e : Sym2 V // ¬ e.IsDiag }) | e.1 ∈ G.edgeSet }).ncard : ℝ) } ≤
      Real.exp (-(δ ^ 2 * ((F.card : ℝ) * (p : ℝ)) / (2 + δ))) := by
  cases nonempty_fintype V
  classical
  let ι := { e : Sym2 V // ¬ e.IsDiag }
  let pNN : NNReal := ⟨(p : ℝ), p.2.1⟩
  have hp1 : pNN ≤ 1 := p.2.2
  let bernPMF : PMF Bool := PMF.ofFintype
    (fun b : Bool => if b then (pNN : ENNReal) else ((1 - pNN : NNReal) : ENNReal))
    (by
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true]
      norm_cast
      exact add_tsub_cancel_of_le hp1)
  let q : ι → PMF Bool := fun _ => bernPMF
  let score : ι → Bool → ℝ := fun e b => if e ∈ F ∧ b = true then 1 else 0
  have hscore : ∀ e b, b ∈ (q e).support → score e b ∈ Set.Icc (0 : ℝ) 1 := by
    intro e b _
    dsimp only [score]; split_ifs <;> norm_num
  have hmean : ∑ e : ι, ∑ b : Bool, (q e b).toReal * score e b ≤ (F.card : ℝ) * (p : ℝ) := by
    have hpt : ∀ e : ι, ∑ b : Bool, (q e b).toReal * score e b =
        if e ∈ F then (p : ℝ) else 0 := fun e => by
      rw [Fintype.sum_bool]
      dsimp only [q, bernPMF, score]
      by_cases he : e ∈ F
      · simp [he, PMF.ofFintype_apply, pNN]; rfl
      · simp [he]
    simp_rw [hpt, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    exact le_rfl
  have hch := Cslib.Probability.PMF.pi_sum_ge_one_add_mul q score hscore hmean hδ
  have hsum_eq : ∀ ω : ι → Bool,
      ∑ e : ι, score e (ω e) = ((F.filter fun e => ω e = true).card : ℝ) := fun ω => by
    have h1 : ∀ e : ι, score e (ω e) =
        if e ∈ F.filter (fun e => ω e = true) then (1 : ℝ) else 0 := fun e => by simp [score]
    simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
  let A : Set (ι → Bool) :=
    { ω : ι → Bool | (1 + δ) * ((F.card : ℝ) * (p : ℝ)) ≤ ∑ e : ι, score e (ω e) }
  have hprob_eq : (SimpleGraph.binomialRandom V p).real
      { G : SimpleGraph V | (1 + δ) * ((F.card : ℝ) * (p : ℝ)) ≤
        (({ e ∈ (F : Set ι) | e.1 ∈ G.edgeSet }).ncard : ℝ) } =
      ((Cslib.Probability.PMF.pi q).toOuterMeasure A).toReal := by
    rw [binomialRandom_real_eq_sum, PMF.toOuterMeasure_apply_fintype]
    have hpre : edgeBoolEquiv V ⁻¹'
        { G : SimpleGraph V | (1 + δ) * ((F.card : ℝ) * (p : ℝ)) ≤
          (({ e ∈ (F : Set ι) | e.1 ∈ G.edgeSet }).ncard : ℝ) } = A := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, A]
      have hset : ({ e ∈ (F : Set ι) | e.1 ∈ (edgeBoolEquiv V ω).edgeSet }) =
          ((F.filter fun e => ω e = true) : Set ι) := by
        ext e; simp [edgeBoolEquiv_mem_edgeSet]
      rw [hset, Set.ncard_coe_finset]
      change _ ↔ (1 + δ) * ((F.card : ℝ) * (p : ℝ)) ≤ ∑ e, score e (ω e)
      rw [hsum_eq ω]
    rw [hpre, ENNReal.toReal_sum (fun ω _ => by
      by_cases hω : ω ∈ A
      · rw [Set.indicator_of_mem hω]; exact PMF.apply_ne_top _ _
      · simp [Set.indicator_of_notMem hω])]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hω : ω ∈ A
    · simp only [Set.indicator_of_mem hω, Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod,
        bernoulliWeight]
      refine Finset.prod_congr rfl fun e _ => ?_
      cases hωe : ω e
      · simp only [q, bernPMF, PMF.ofFintype_apply, Bool.false_eq_true, ↓reduceIte,
          ENNReal.coe_toReal, NNReal.coe_sub hp1]
        rfl
      · simp only [q, bernPMF, PMF.ofFintype_apply, ↓reduceIte, pNN]
        rfl
    · simp [Set.indicator_of_notMem hω]
  rw [hprob_eq]
  exact hch

end BernoulliProductHelpers

section GreedyLemma2

/-- The greedy independent-set search algorithm from the proof of Lemma 2 (`lemma:probaS`,
`main.tex:386-419`): scanning `L` sequentially, whenever the current vertex `u` has neighborhood
in `K` equal to some uncovered pair `e ∈ R` and has no neighbors in `S`, we add `u` to `S` and
remove `e` from `R`. Returns `True` iff the algorithm fails (some pair in `R` remains uncovered).
-/
private noncomputable def greedyFails {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (K : Finset V) : List V → Finset (Sym2 V) → Finset V → Prop
  | [], R, _ => R.Nonempty
  | u :: rest, R, S =>
      @dite _ (∃ e ∈ R, (∀ v ∈ K, G.Adj u v ↔ v ∈ e) ∧ (∀ w ∈ S, ¬ G.Adj u w))
        (Classical.propDecidable _)
        (fun h => greedyFails G K rest (R.erase h.choose) (insert u S))
        (fun _ => greedyFails G K rest R S)

/-- Soundness of the greedy algorithm: if `¬ greedyFails G K L R S`, then `S` extends inside
`S ∪ L` to an independent set `S'` covering every pair in `R`. -/
private theorem exists_indepSet_of_not_greedyFails {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (K : Finset V) (L : List V) (R : Finset (Sym2 V)) (S : Finset V)
    (hR : ∀ e ∈ R, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ K)
    (hS : G.IsIndepSet (S : Set V)) (hnot : ¬ greedyFails G K L R S) :
    ∃ S' : Finset V, S ⊆ S' ∧ S' ⊆ S ∪ L.toFinset ∧ G.IsIndepSet (S' : Set V) ∧
      ∀ e ∈ R, ∃ u ∈ S', G.neighborSet u ∩ (K : Set V) = { v : V | v ∈ e } := by
  induction L generalizing R S with
  | nil =>
    simp only [greedyFails, Finset.not_nonempty_iff_eq_empty] at hnot
    subst hnot
    exact ⟨S, Finset.Subset.refl _, by simp, hS, fun _ he => absurd he (Finset.notMem_empty _)⟩
  | cons u rest ih =>
    unfold greedyFails at hnot
    split_ifs at hnot with h
    · set e₀ := h.choose
      have he₀R : e₀ ∈ R := h.choose_spec.1
      have he₀K : ∀ v ∈ K, G.Adj u v ↔ v ∈ e₀ := h.choose_spec.2.1
      have he₀S : ∀ w ∈ S, ¬ G.Adj u w := h.choose_spec.2.2
      have hS' : G.IsIndepSet ((insert u S : Finset V) : Set V) := by
        intro x hx y hy hxy
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
        rcases hx with rfl | hx <;> rcases hy with rfl | hy
        · exact absurd rfl hxy
        · exact he₀S y hy
        · exact fun hadj => he₀S x hx ((G.adj_comm _ _).mp hadj)
        · exact hS hx hy hxy
      obtain ⟨S', hsub1, hsub2, hindep, hcov⟩ :=
        ih (R.erase e₀) (insert u S) (fun e he => hR e (Finset.mem_of_mem_erase he)) hS' hnot
      refine ⟨S', Finset.Subset.trans (Finset.subset_insert u S) hsub1, ?_, hindep, ?_⟩
      · intro x hx
        have := hsub2 hx
        simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_cons] at this ⊢
        tauto
      · intro e he
        by_cases hee₀ : e = e₀
        · subst hee₀
          refine ⟨u, hsub1 (Finset.mem_insert_self u S), ?_⟩
          ext v
          simp only [Set.mem_inter_iff, SimpleGraph.mem_neighborSet, Finset.mem_coe,
            Set.mem_ofPred_eq]
          exact ⟨fun ⟨huv, hvK⟩ => (he₀K v hvK).mp huv,
            fun hve => ⟨(he₀K v ((hR e₀ he₀R).2 v hve)).mpr hve, (hR e₀ he₀R).2 v hve⟩⟩
        · exact hcov e (Finset.mem_erase.mpr ⟨hee₀, he⟩)
    · obtain ⟨S', hsub1, hsub2, hindep, hcov⟩ := ih R S hR hS hnot
      refine ⟨S', hsub1, ?_, hindep, hcov⟩
      intro x hx
      have := hsub2 hx
      simp only [Finset.mem_union, List.mem_toFinset, List.mem_cons] at this ⊢
      tauto

/-- `greedyFails G K L R S` is `False` whenever `R = ∅`. -/
private theorem not_greedyFails_empty {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (K : Finset V) (L : List V) (S : Finset V) : ¬ greedyFails G K L ∅ S := by
  induction L generalizing S with
  | nil => simp [greedyFails]
  | cons u rest ih =>
    unfold greedyFails
    split_ifs with h
    · obtain ⟨e, he, _⟩ := h; exact absurd he (Finset.notMem_empty _)
    · exact ih S

/-- `greedyFails G K L R S` depends only on edges with at least one endpoint in `L`. -/
private theorem greedyFails_congr_outside {V : Type*} [DecidableEq V]
    {G₁ G₂ : SimpleGraph V} {K : Finset V} {L : List V} {R : Finset (Sym2 V)} {S : Finset V}
    (hR : ∀ e ∈ R, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ K)
    (hagree : ∀ u ∈ L, ∀ v, G₁.Adj u v ↔ G₂.Adj u v) :
    greedyFails G₁ K L R S ↔ greedyFails G₂ K L R S := by
  induction L generalizing R S with
  | nil => rfl
  | cons u rest ih =>
    have hu : ∀ v, G₁.Adj u v ↔ G₂.Adj u v := hagree u List.mem_cons_self
    have hrest : ∀ u' ∈ rest, ∀ v, G₁.Adj u' v ↔ G₂.Adj u' v :=
      fun u' hu' => hagree u' (List.mem_cons_of_mem u hu')
    have hex_iff : (∃ e ∈ R, (∀ v ∈ K, G₁.Adj u v ↔ v ∈ e) ∧ (∀ w ∈ S, ¬ G₁.Adj u w)) ↔
        (∃ e ∈ R, (∀ v ∈ K, G₂.Adj u v ↔ v ∈ e) ∧ (∀ w ∈ S, ¬ G₂.Adj u w)) := by
      constructor
      · rintro ⟨e, he, h1, h2⟩
        exact ⟨e, he, fun v hv => (hu v).symm.trans (h1 v hv), fun w hw => mt (hu w).mpr (h2 w hw)⟩
      · rintro ⟨e, he, h1, h2⟩
        exact ⟨e, he, fun v hv => (hu v).trans (h1 v hv), fun w hw => mt (hu w).mp (h2 w hw)⟩
    unfold greedyFails
    by_cases h1 : ∃ e ∈ R, (∀ v ∈ K, G₁.Adj u v ↔ v ∈ e) ∧ (∀ w ∈ S, ¬ G₁.Adj u w)
    · have h2 : ∃ e ∈ R, (∀ v ∈ K, G₂.Adj u v ↔ v ∈ e) ∧ (∀ w ∈ S, ¬ G₂.Adj u w) :=
        hex_iff.mp h1
      simp only [h1, h2, ↓reduceDIte]
      have heq_choose : h1.choose = h2.choose := by
        apply Sym2.ext
        intro v
        constructor
        · intro hv
          have hvK : v ∈ K := (hR _ h1.choose_spec.1).2 v hv
          exact (h2.choose_spec.2.1 v hvK).mp ((hu v).mp ((h1.choose_spec.2.1 v hvK).mpr hv))
        · intro hv
          have hvK : v ∈ K := (hR _ h2.choose_spec.1).2 v hv
          exact (h1.choose_spec.2.1 v hvK).mp ((hu v).mpr ((h2.choose_spec.2.1 v hvK).mpr hv))
      rw [heq_choose]
      exact ih (fun e he => hR e (Finset.mem_of_mem_erase he)) hrest
    · have h2 : ¬ ∃ e ∈ R, (∀ v ∈ K, G₂.Adj u v ↔ v ∈ e) ∧ (∀ w ∈ S, ¬ G₂.Adj u w) :=
        mt hex_iff.mpr h1
      simp only [h1, h2, ↓reduceDIte]
      exact ih hR hrest

/-- Inductive upper bound on the failure probability of the greedy algorithm (`main.tex:400-418`).
-/
private theorem binomialRandom_prob_greedyFails_le {V : Type*} [Finite V] [DecidableEq V]
    (p : unitInterval) (K : Finset V) :
    ∀ (L : List V) (R : Finset (Sym2 V)) (S : Finset V),
      L.Nodup →
      Disjoint K S →
      (∀ u ∈ L, u ∉ K ∧ u ∉ S) →
      (∀ e ∈ R, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ K) →
      (SimpleGraph.binomialRandom V p).real { G : SimpleGraph V | greedyFails G K L R S } ≤
        (R.card : ℝ) *
          Real.exp (-(((L.length : ℝ) - (R.card : ℝ)) * (p : ℝ) ^ 2 *
            (1 - (p : ℝ)) ^ (K.card + R.card + S.card - 2))) := by
  cases nonempty_fintype V
  classical
  intro L
  induction L with
  | nil =>
    intro R S _ _ _ _
    by_cases hR0 : R = ∅
    · subst hR0
      have hemp : { G : SimpleGraph V | greedyFails G K [] ∅ S } = ∅ := by
        ext G; simp [greedyFails]
      rw [hemp, measureReal_empty]; simp
    · have hRpos : (1 : ℝ) ≤ (R.card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hR0)
      have hprob_le : (SimpleGraph.binomialRandom V p).real
          { G : SimpleGraph V | greedyFails G K [] R S } ≤ 1 := by
        calc (SimpleGraph.binomialRandom V p).real _
            ≤ (SimpleGraph.binomialRandom V p).real Set.univ := measureReal_mono (Set.subset_univ _)
          _ = 1 := by simp [measureReal_def]
      have harg_nonneg : 0 ≤ -(((0 : ℝ) - (R.card : ℝ)) * (p : ℝ) ^ 2 *
          (1 - (p : ℝ)) ^ (K.card + R.card + S.card - 2)) := by
        have h1mp0 : 0 ≤ 1 - (p : ℝ) := by linarith [p.2.2]
        have hneg : 0 ≤ -((0 : ℝ) - (R.card : ℝ)) := by linarith
        have hEq : -(((0 : ℝ) - (R.card : ℝ)) * (p : ℝ) ^ 2 *
              (1 - (p : ℝ)) ^ (K.card + R.card + S.card - 2)) =
            -((0 : ℝ) - (R.card : ℝ)) *
              ((p : ℝ) ^ 2 * (1 - (p : ℝ)) ^ (K.card + R.card + S.card - 2)) := by ring
        rw [hEq]
        exact mul_nonneg hneg (mul_nonneg (sq_nonneg (p : ℝ)) (pow_nonneg h1mp0 _))
      have hexp_ge : 1 ≤ Real.exp (-(((0 : ℝ) - (R.card : ℝ)) * (p : ℝ) ^ 2 *
          (1 - (p : ℝ)) ^ (K.card + R.card + S.card - 2))) := Real.one_le_exp harg_nonneg
      simp only [List.length_nil, Nat.cast_zero]
      nlinarith
  | cons u rest ih =>
    intro R S hnodup hKS hLdisj hR
    by_cases hR0 : R = ∅
    · subst hR0
      have hemp : { G : SimpleGraph V | greedyFails G K (u :: rest) ∅ S } = ∅ := by
        ext G; simp [not_greedyFails_empty]
      rw [hemp, measureReal_empty]; simp
    have hRpos_nat : 1 ≤ R.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hR0)
    by_cases hmr : (u :: rest).length ≤ R.card
    · have hprob_le : (SimpleGraph.binomialRandom V p).real
          { G : SimpleGraph V | greedyFails G K (u :: rest) R S } ≤ 1 := by
        calc (SimpleGraph.binomialRandom V p).real _
            ≤ (SimpleGraph.binomialRandom V p).real Set.univ := measureReal_mono (Set.subset_univ _)
          _ = 1 := by simp [measureReal_def]
      have hRge1 : (1 : ℝ) ≤ (R.card : ℝ) := by exact_mod_cast hRpos_nat
      have hdiff : 0 ≤ -(((u :: rest).length : ℝ) - (R.card : ℝ)) := by
        have : ((u :: rest).length : ℝ) ≤ (R.card : ℝ) := by exact_mod_cast hmr
        linarith
      have h1mp0 : 0 ≤ 1 - (p : ℝ) := by linarith [p.2.2]
      have harg : 0 ≤ -((((u :: rest).length : ℝ) - (R.card : ℝ)) * (p : ℝ) ^ 2 *
          (1 - (p : ℝ)) ^ (K.card + R.card + S.card - 2)) := by
        have hEq : -((((u :: rest).length : ℝ) - (R.card : ℝ)) * (p : ℝ) ^ 2 *
              (1 - (p : ℝ)) ^ (K.card + R.card + S.card - 2)) =
            -(((u :: rest).length : ℝ) - (R.card : ℝ)) *
              ((p : ℝ) ^ 2 * (1 - (p : ℝ)) ^ (K.card + R.card + S.card - 2)) := by ring
        rw [hEq]
        exact mul_nonneg hdiff (mul_nonneg (sq_nonneg (p : ℝ)) (pow_nonneg h1mp0 _))
      have hexp_ge := Real.one_le_exp harg
      nlinarith
    push Not at hmr
    -- Main induction step: `1 ≤ R.card` and `R.card ≤ rest.length`.
    have hrest_nodup : rest.Nodup := (List.nodup_cons.mp hnodup).2
    have hu_not_rest : u ∉ rest := (List.nodup_cons.mp hnodup).1
    have huK : u ∉ K := (hLdisj u List.mem_cons_self).1
    have huS : u ∉ S := (hLdisj u List.mem_cons_self).2
    have huKS : u ∉ K ∪ S := by simp [huK, huS]
    have hK2 : 2 ≤ K.card := by
      obtain ⟨e, heR⟩ := Finset.nonempty_iff_ne_empty.mpr hR0
      obtain ⟨hnd, hsub⟩ := hR e heR
      induction e using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp hnd
        have haK : a ∈ K := hsub a (Sym2.mem_mk_left a b)
        have hbK : b ∈ K := hsub b (Sym2.mem_mk_right a b)
        have hsub2 : ({a, b} : Finset V) ⊆ K := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hcard2 : ({a, b} : Finset V).card = 2 := Finset.card_pair hab
        exact hcard2 ▸ Finset.card_le_card hsub2
    -- Edges incident to `u` into `K ∪ S`.
    let ι := { e : Sym2 V // ¬ e.IsDiag }
    let mkE : { x : V // x ∈ K ∪ S } → ι := fun x =>
      ⟨s(u, x.1), Sym2.mk_isDiag_iff.not.mpr fun h => huKS (h ▸ x.2)⟩
    have hmkE_inj : Function.Injective mkE := by
      intro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ hEq
      have hsym : s(u, x₁) = s(u, x₂) := congrArg Subtype.val hEq
      rcases Sym2.eq_iff.mp hsym with ⟨_, h⟩ | ⟨h1, _⟩
      · exact Subtype.ext h
      · exact absurd (h1 ▸ hx₂) huKS
    let E_u : Finset ι := Finset.univ.image mkE
    have hEu_card : E_u.card = K.card + S.card := by
      rw [Finset.card_image_of_injective _ hmkE_inj, Finset.card_univ, Fintype.card_coe,
        Finset.card_union_of_disjoint hKS]
    have hmkE_mem : ∀ (x : { x : V // x ∈ K ∪ S }), mkE x ∈ E_u :=
      fun x => Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩
    let matchPair (α : E_u → Bool) (e : Sym2 V) : Prop :=
      ∀ x : { x : V // x ∈ K ∪ S }, α ⟨mkE x, hmkE_mem x⟩ = true ↔ x.1 ∈ K ∧ x.1 ∈ e
    let D (α : E_u → Bool) (ω : ι → Bool) : Prop :=
      if h : ∃ e ∈ R, matchPair α e then
        greedyFails (edgeBoolEquiv V ω) K rest (R.erase h.choose) (insert u S)
      else
        greedyFails (edgeBoolEquiv V ω) K rest R S
    -- `D α ω` is independent of coordinates in `E_u`.
    have hindep : ∀ (α : E_u → Bool) (ω₁ ω₂ : ι → Bool),
        (∀ e, e ∉ E_u → ω₁ e = ω₂ e) → (D α ω₁ ↔ D α ω₂) := by
      intro α ω₁ ω₂ hEq
      have hagree : ∀ u' ∈ rest, ∀ v,
          (edgeBoolEquiv V ω₁).Adj u' v ↔ (edgeBoolEquiv V ω₂).Adj u' v := by
        intro u' hu' v
        rw [edgeBoolEquiv_adj, edgeBoolEquiv_adj]
        refine exists_congr fun hne => ?_
        have hnotEu : (⟨s(u', v), Sym2.mk_isDiag_iff.not.mpr hne⟩ : ι) ∉ E_u := by
          intro hmem
          obtain ⟨⟨x, hxKS⟩, _, hmk⟩ := Finset.mem_image.mp hmem
          have hsym : s(u, x) = s(u', v) := congrArg Subtype.val hmk
          rcases Sym2.eq_iff.mp hsym with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hu_not_rest (h1 ▸ hu')
          · have hu'KS : u' ∉ K ∪ S := by
              have := hLdisj u' (List.mem_cons_of_mem u hu'); simp [this.1, this.2]
            exact hu'KS (h2 ▸ hxKS)
        rw [hEq _ hnotEu]
      dsimp only [D]
      split_ifs with h
      · exact greedyFails_congr_outside (fun e he => hR e (Finset.mem_of_mem_erase he)) hagree
      · exact greedyFails_congr_outside hR hagree
    -- Connect `{ G | greedyFails G K (u :: rest) R S }` to `{ G | D (ω|_E_u) ω }`.
    have hset_eq : { G : SimpleGraph V | greedyFails G K (u :: rest) R S } =
        { G : SimpleGraph V | D (fun e : E_u => (edgeBoolEquiv V).symm G e.1)
          ((edgeBoolEquiv V).symm G) } := by
      ext G
      simp only [Set.mem_ofPred_eq]
      set ω : ι → Bool := (edgeBoolEquiv V).symm G
      have hGeq : edgeBoolEquiv V ω = G := (edgeBoolEquiv V).apply_symm_apply G
      have hmatch_iff : ∀ e ∈ R,
          ((∀ v ∈ K, G.Adj u v ↔ v ∈ e) ∧ (∀ w ∈ S, ¬ G.Adj u w)) ↔
          matchPair (fun e' : E_u => ω e'.1) e := by
        intro e _
        rw [← hGeq]
        constructor
        · rintro ⟨hK_adj, hS_adj⟩ ⟨x, hxKS⟩
          have hux : u ≠ x := fun h => huKS (h ▸ hxKS)
          have hadj : (edgeBoolEquiv V ω).Adj u x ↔ ω (mkE ⟨x, hxKS⟩) = true := by
            rw [edgeBoolEquiv_adj]; exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hux, h⟩⟩
          rw [← hadj]
          rcases Finset.mem_union.mp hxKS with hxK | hxS
          · simp [hxK, hK_adj x hxK]
          · have hxnotK : x ∉ K := Finset.disjoint_right.mp hKS hxS
            simp [hxnotK, hS_adj x hxS]
        · intro hm
          refine ⟨fun v hvK => ?_, fun w hwS => ?_⟩
          · have hvKS : v ∈ K ∪ S := Finset.mem_union_left S hvK
            have huv : u ≠ v := fun h => huK (h ▸ hvK)
            rw [edgeBoolEquiv_adj]
            have := hm ⟨v, hvKS⟩
            simp only [hvK, true_and] at this
            exact ⟨fun ⟨_, h⟩ => this.mp h, fun h => ⟨huv, this.mpr h⟩⟩
          · have hwKS : w ∈ K ∪ S := Finset.mem_union_right K hwS
            have hwnotK : w ∉ K := Finset.disjoint_right.mp hKS hwS
            rw [edgeBoolEquiv_adj]
            have := hm ⟨w, hwKS⟩
            simp only [hwnotK, false_and, iff_false] at this
            rintro ⟨_, h⟩; exact this h
      have hex_iff : (∃ e ∈ R, (∀ v ∈ K, G.Adj u v ↔ v ∈ e) ∧ (∀ w ∈ S, ¬ G.Adj u w)) ↔
          (∃ e ∈ R, matchPair (fun e' : E_u => ω e'.1) e) :=
        exists_congr fun e => and_congr_right (hmatch_iff e)
      unfold greedyFails
      dsimp only [D]
      rw [hGeq]
      by_cases h1 : ∃ e ∈ R, (∀ v ∈ K, G.Adj u v ↔ v ∈ e) ∧ (∀ w ∈ S, ¬ G.Adj u w)
      · have h2 : ∃ e ∈ R, matchPair (fun e' : E_u => ω e'.1) e := hex_iff.mp h1
        simp only [h1, h2, ↓reduceDIte]
        have heq_ch : h1.choose = h2.choose := by
          apply Sym2.ext; intro v
          have h2' := (hmatch_iff h2.choose h2.choose_spec.1).mpr h2.choose_spec.2
          constructor
          · intro hv
            have hvK := (hR _ h1.choose_spec.1).2 v hv
            exact (h2'.1 v hvK).mp ((h1.choose_spec.2.1 v hvK).mpr hv)
          · intro hv
            have hvK := (hR _ h2.choose_spec.1).2 v hv
            exact (h1.choose_spec.2.1 v hvK).mp ((h2'.1 v hvK).mpr hv)
        rw [heq_ch]
      · have h2 : ¬ ∃ e ∈ R, matchPair (fun e' : E_u => ω e'.1) e := mt hex_iff.mpr h1
        simp only [h1, h2, ↓reduceDIte]
    -- Apply coordinate factorization!
    rw [hset_eq, binomialRandom_real_factor_dep p E_u D hindep]
    -- For each `e ∈ R`, construct the unique matching configuration `αOf e : E_u → Bool`.
    let αOf (e : Sym2 V) : E_u → Bool := fun e' =>
      decide (∃ x : { x : V // x ∈ K ∪ S }, x.1 ∈ K ∧ x.1 ∈ e ∧ mkE x = e'.1)
    have hαOf_match : ∀ e ∈ R, matchPair (αOf e) e := by
      intro e _ x
      simp only [αOf, decide_eq_true_eq]
      constructor
      · rintro ⟨y, hyK, hye, hmk⟩
        have hxy : y = x := hmkE_inj hmk
        subst hxy; exact ⟨hyK, hye⟩
      · rintro ⟨hxK, hxe⟩; exact ⟨x, hxK, hxe, rfl⟩
    have hmatch_unique : ∀ (α : E_u → Bool) (e : Sym2 V), e ∈ R → matchPair α e → α = αOf e := by
      intro α e heR hm
      funext ⟨e', he'⟩
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp he'
      have h1 := hm x
      have h2 := hαOf_match e heR x
      cases hα : α ⟨mkE x, he'⟩ <;> cases hβ : αOf e ⟨mkE x, he'⟩
      · rfl
      · exfalso; rw [hα] at h1; rw [hβ] at h2; exact absurd (h1.mpr (h2.mp rfl)) (by decide)
      · exfalso; rw [hα] at h1; rw [hβ] at h2; exact absurd (h2.mpr (h1.mp rfl)) (by decide)
      · rfl
    have hαOf_inj : Set.InjOn αOf (R : Set (Sym2 V)) := by
      intro e₁ he₁ e₂ he₂ hEq
      apply Sym2.ext; intro v
      constructor
      · intro hv
        have hvK := (hR e₁ he₁).2 v hv
        have h1 := (hαOf_match e₁ he₁ ⟨v, Finset.mem_union_left S hvK⟩).mpr ⟨hvK, hv⟩
        rw [hEq] at h1
        exact ((hαOf_match e₂ he₂ ⟨v, Finset.mem_union_left S hvK⟩).mp h1).2
      · intro hv
        have hvK := (hR e₂ he₂).2 v hv
        have h2 := (hαOf_match e₂ he₂ ⟨v, Finset.mem_union_left S hvK⟩).mpr ⟨hvK, hv⟩
        rw [← hEq] at h2
        exact ((hαOf_match e₁ he₁ ⟨v, Finset.mem_union_left S hvK⟩).mp h2).2
    -- Weight of `αOf e` is `q = p^2 (1 - p)^{k + s - 2}`.
    let q : ℝ := (p : ℝ) ^ 2 * (1 - (p : ℝ)) ^ (K.card + S.card - 2)
    have hweight_αOf : ∀ e ∈ R, bernoulliWeight p (αOf e) = q := by
      intro e heR
      unfold bernoulliWeight
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun e' : E_u => αOf e e' = true)]
      have htrue_card : (Finset.univ.filter fun e' : E_u => αOf e e' = true).card = 2 := by
        obtain ⟨hnd, hsub⟩ := hR e heR
        induction e using Sym2.ind with
        | _ a b =>
          have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp hnd
          have haK : a ∈ K := hsub a (Sym2.mem_mk_left a b)
          have hbK : b ∈ K := hsub b (Sym2.mem_mk_right a b)
          let ea : E_u := ⟨mkE ⟨a, Finset.mem_union_left S haK⟩, hmkE_mem _⟩
          let eb : E_u := ⟨mkE ⟨b, Finset.mem_union_left S hbK⟩, hmkE_mem _⟩
          have heab : ea ≠ eb := fun h =>
            hab (congrArg Subtype.val (hmkE_inj (congrArg Subtype.val h)))
          have hfilt : (Finset.univ.filter fun e' : E_u => αOf s(a, b) e' = true) = {ea, eb} := by
            ext ⟨e', he'⟩
            obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp he'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton]
            rw [hαOf_match s(a, b) heR x]
            constructor
            · rintro ⟨_, hxab⟩
              rcases Sym2.mem_iff.mp hxab with hx | hx
              · left; exact Subtype.ext (congrArg mkE
                  (Subtype.ext hx : x = ⟨a, Finset.mem_union_left S haK⟩))
              · right; exact Subtype.ext (congrArg mkE
                  (Subtype.ext hx : x = ⟨b, Finset.mem_union_left S hbK⟩))
            · rintro (h | h)
              · have hx : x.1 = a := congrArg Subtype.val (hmkE_inj (congrArg Subtype.val h))
                rw [hx]; exact ⟨haK, Sym2.mem_mk_left a b⟩
              · have hx : x.1 = b := congrArg Subtype.val (hmkE_inj (congrArg Subtype.val h))
                rw [hx]; exact ⟨hbK, Sym2.mem_mk_right a b⟩
          rw [hfilt, Finset.card_pair heab]
      have hfalse_card : (Finset.univ.filter fun e' : E_u => ¬ αOf e e' = true).card =
          K.card + S.card - 2 := by
        have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset E_u))
          (fun e' : E_u => αOf e e' = true)
        rw [Finset.card_univ, Fintype.card_coe, hEu_card, htrue_card] at htot
        omega
      have h1 : ∏ e' ∈ Finset.univ.filter (fun e' : E_u => αOf e e' = true),
          (if αOf e e' then (p : ℝ) else 1 - (p : ℝ)) = (p : ℝ) ^ 2 := by
        calc _ = ∏ _e' ∈ Finset.univ.filter (fun e' : E_u => αOf e e' = true), (p : ℝ) :=
              Finset.prod_congr rfl fun e' he' => by simp [(Finset.mem_filter.mp he').2]
          _ = (p : ℝ) ^ 2 := by rw [Finset.prod_const, htrue_card]
      have h2 : ∏ e' ∈ Finset.univ.filter (fun e' : E_u => ¬ αOf e e' = true),
          (if αOf e e' then (p : ℝ) else 1 - (p : ℝ)) =
          (1 - (p : ℝ)) ^ (K.card + S.card - 2) := by
        calc _ = ∏ _e' ∈ Finset.univ.filter (fun e' : E_u => ¬ αOf e e' = true), (1 - (p : ℝ)) :=
              Finset.prod_congr rfl fun e' he' => by simp [(Finset.mem_filter.mp he').2]
          _ = (1 - (p : ℝ)) ^ (K.card + S.card - 2) := by rw [Finset.prod_const, hfalse_card]
      rw [h1, h2]
    -- Split the sum over `α : E_u → Bool` into hits (`R.image αOf`) and misses.
    let hits : Finset (E_u → Bool) := R.image αOf
    let Q : ℝ := (p : ℝ) ^ 2 * (1 - (p : ℝ)) ^ (K.card + R.card + S.card - 2)
    have hQ0 : 0 ≤ Q := by
      have h1mp0 : 0 ≤ 1 - (p : ℝ) := by linarith [p.2.2]
      exact mul_nonneg (sq_nonneg _) (pow_nonneg h1mp0 _)
    have hQ_le_q : Q ≤ q := by
      dsimp only [Q, q]
      have h1mp0 : 0 ≤ 1 - (p : ℝ) := by linarith [p.2.2]
      have h1mp1 : 1 - (p : ℝ) ≤ 1 := by linarith [p.2.1]
      have hexp_le : K.card + S.card - 2 ≤ K.card + R.card + S.card - 2 := by omega
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h1mp0 h1mp1 hexp_le) (sq_nonneg _)
    -- Apply IH to hit and miss branches.
    have hhit_bound : ∀ e ∈ R,
        (SimpleGraph.binomialRandom V p).real
            { G : SimpleGraph V | D (αOf e) ((edgeBoolEquiv V).symm G) } ≤
          ((R.card : ℝ) - 1) * Real.exp (-((((u :: rest).length : ℝ) - (R.card : ℝ)) * Q)) := by
      intro e heR
      have hex : ∃ e' ∈ R, matchPair (αOf e) e' := ⟨e, heR, hαOf_match e heR⟩
      have hchoose : hex.choose = e := by
        have h1 := hmatch_unique (αOf e) hex.choose hex.choose_spec.1 hex.choose_spec.2
        exact (hαOf_inj heR hex.choose_spec.1 h1).symm
      have hset : { G : SimpleGraph V | D (αOf e) ((edgeBoolEquiv V).symm G) } =
          { G : SimpleGraph V | greedyFails G K rest (R.erase e) (insert u S) } := by
        ext G
        simp only [Set.mem_ofPred_eq, D, hex, ↓reduceDIte, hchoose, Equiv.apply_symm_apply]
      rw [hset]
      have hKS' : Disjoint K (insert u S) := Finset.disjoint_insert_right.mpr ⟨huK, hKS⟩
      have hrest_disj : ∀ u' ∈ rest, u' ∉ K ∧ u' ∉ insert u S := fun u' hu' => by
        have h1 := hLdisj u' (List.mem_cons_of_mem u hu')
        refine ⟨h1.1, fun hmem => ?_⟩
        rcases Finset.mem_insert.mp hmem with rfl | hmemS
        · exact hu_not_rest hu'
        · exact h1.2 hmemS
      have hih := ih (R.erase e) (insert u S) hrest_nodup hKS' hrest_disj
        (fun e' he' => hR e' (Finset.mem_of_mem_erase he'))
      have hcardR : (R.erase e).card = R.card - 1 := Finset.card_erase_of_mem heR
      have hcardS : (insert u S).card = S.card + 1 := Finset.card_insert_of_notMem huS
      have hcardR_real : ((R.erase e).card : ℝ) = (R.card : ℝ) - 1 := by
        rw [hcardR, Nat.cast_sub hRpos_nat, Nat.cast_one]
      have hexp_eq : K.card + (R.erase e).card + (insert u S).card - 2 =
          K.card + R.card + S.card - 2 := by omega
      have hlen_eq : (rest.length : ℝ) - ((R.erase e).card : ℝ) =
          ((u :: rest).length : ℝ) - (R.card : ℝ) := by
        rw [hcardR_real, List.length_cons, Nat.cast_add, Nat.cast_one]; ring
      rw [hlen_eq, hcardR_real, hexp_eq] at hih
      simpa only [Q, mul_assoc] using hih
    have hmiss_bound : ∀ α : E_u → Bool, α ∉ hits →
        (SimpleGraph.binomialRandom V p).real
            { G : SimpleGraph V | D α ((edgeBoolEquiv V).symm G) } ≤
          (R.card : ℝ) * Real.exp (-((((u :: rest).length : ℝ) - (R.card : ℝ)) * Q)) *
            Real.exp Q := by
      intro α hnot
      have hno : ¬ ∃ e ∈ R, matchPair α e := by
        rintro ⟨e, heR, hm⟩
        exact hnot (Finset.mem_image.mpr ⟨e, heR, (hmatch_unique α e heR hm).symm⟩)
      have hset : { G : SimpleGraph V | D α ((edgeBoolEquiv V).symm G) } =
          { G : SimpleGraph V | greedyFails G K rest R S } := by
        ext G; simp only [Set.mem_ofPred_eq, D, hno, ↓reduceDIte, Equiv.apply_symm_apply]
      rw [hset]
      have hih := ih R S hrest_nodup hKS
        (fun u' hu' => hLdisj u' (List.mem_cons_of_mem u hu')) hR
      have harg : -(((rest.length : ℝ) - (R.card : ℝ)) * (p : ℝ) ^ 2 *
            (1 - (p : ℝ)) ^ (K.card + R.card + S.card - 2)) =
          -((((u :: rest).length : ℝ) - (R.card : ℝ)) * Q) + Q := by
        dsimp only [Q]; rw [List.length_cons, Nat.cast_add, Nat.cast_one]; ring
      rw [harg, Real.exp_add] at hih
      linarith
    -- Combine hit and miss sums.
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ hits)]
    have hhits_sum : ∑ α ∈ Finset.univ.filter (· ∈ hits),
        bernoulliWeight p α *
          (SimpleGraph.binomialRandom V p).real
            { G : SimpleGraph V | D α ((edgeBoolEquiv V).symm G) } ≤
        (R.card : ℝ) * q * ((R.card : ℝ) - 1) *
          Real.exp (-((((u :: rest).length : ℝ) - (R.card : ℝ)) * Q)) := by
      have hfilt : Finset.univ.filter (· ∈ hits) = hits := by ext α; simp
      rw [hfilt, Finset.sum_image hαOf_inj]
      calc ∑ e ∈ R, bernoulliWeight p (αOf e) *
              (SimpleGraph.binomialRandom V p).real
                { G : SimpleGraph V | D (αOf e) ((edgeBoolEquiv V).symm G) }
          ≤ ∑ e ∈ R, q * (((R.card : ℝ) - 1) *
              Real.exp (-((((u :: rest).length : ℝ) - (R.card : ℝ)) * Q))) := by
            refine Finset.sum_le_sum fun e heR => ?_
            rw [hweight_αOf e heR]
            exact mul_le_mul_of_nonneg_left (hhit_bound e heR)
              (by rw [← hweight_αOf e heR]; exact bernoulliWeight_nonneg p _)
        _ = (R.card : ℝ) * q * ((R.card : ℝ) - 1) *
              Real.exp (-((((u :: rest).length : ℝ) - (R.card : ℝ)) * Q)) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hmiss_weight : ∑ α ∈ Finset.univ.filter (· ∉ hits), bernoulliWeight p α =
        1 - (R.card : ℝ) * q := by
      have htot := sum_bernoulliWeight_univ (ι := E_u) p
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ hits)] at htot
      have hhits_w : ∑ α ∈ Finset.univ.filter (· ∈ hits), bernoulliWeight p α =
          (R.card : ℝ) * q := by
        have hfilt : Finset.univ.filter (· ∈ hits) = hits := by ext α; simp
        rw [hfilt, Finset.sum_image hαOf_inj]
        calc ∑ e ∈ R, bernoulliWeight p (αOf e)
            = ∑ _e ∈ R, q := Finset.sum_congr rfl fun e heR => hweight_αOf e heR
          _ = (R.card : ℝ) * q := by rw [Finset.sum_const, nsmul_eq_mul]
      linarith
    have hmiss_sum : ∑ α ∈ Finset.univ.filter (· ∉ hits),
        bernoulliWeight p α *
          (SimpleGraph.binomialRandom V p).real
            { G : SimpleGraph V | D α ((edgeBoolEquiv V).symm G) } ≤
        (1 - (R.card : ℝ) * q) * ((R.card : ℝ) *
          Real.exp (-((((u :: rest).length : ℝ) - (R.card : ℝ)) * Q)) * Real.exp Q) := by
      calc ∑ α ∈ Finset.univ.filter (· ∉ hits),
            bernoulliWeight p α *
              (SimpleGraph.binomialRandom V p).real
                { G : SimpleGraph V | D α ((edgeBoolEquiv V).symm G) }
          ≤ ∑ α ∈ Finset.univ.filter (· ∉ hits), bernoulliWeight p α * ((R.card : ℝ) *
              Real.exp (-((((u :: rest).length : ℝ) - (R.card : ℝ)) * Q)) * Real.exp Q) := by
            refine Finset.sum_le_sum fun α hα => mul_le_mul_of_nonneg_left
              (hmiss_bound α (Finset.mem_filter.mp hα).2) (bernoulliWeight_nonneg p α)
        _ = (∑ α ∈ Finset.univ.filter (· ∉ hits), bernoulliWeight p α) * ((R.card : ℝ) *
              Real.exp (-((((u :: rest).length : ℝ) - (R.card : ℝ)) * Q)) * Real.exp Q) := by
            rw [Finset.sum_mul]
        _ = _ := by rw [hmiss_weight]
    -- Final 5-line inequality from `main.tex:409-413`.
    set Efac : ℝ := Real.exp (-((((u :: rest).length : ℝ) - (R.card : ℝ)) * Q))
    have hEfac_pos : 0 ≤ Efac := le_of_lt (Real.exp_pos _)
    have hRge1 : (1 : ℝ) ≤ (R.card : ℝ) := by exact_mod_cast hRpos_nat
    have hq0 : 0 ≤ q := hQ0.trans hQ_le_q
    have hexpQ_ge1 : 1 ≤ Real.exp Q := Real.one_le_exp hQ0
    have hinner1 : q * ((R.card : ℝ) - 1) + (1 - (R.card : ℝ) * q) * Real.exp Q ≤
        (1 - q) * Real.exp Q := by
      have h1 : q * ((R.card : ℝ) - 1) ≤ q * ((R.card : ℝ) - 1) * Real.exp Q := by
        have hnn : 0 ≤ q * ((R.card : ℝ) - 1) := mul_nonneg hq0 (by linarith)
        nlinarith
      linarith
    have hinner2 : (1 - q) * Real.exp Q ≤ 1 := by
      have h1 : 1 - q ≤ Real.exp (-q) := by
        have := Real.add_one_le_exp (-q); linarith
      have h2 : (1 - q) * Real.exp Q ≤ Real.exp (-q) * Real.exp Q :=
        mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos Q))
      have h3 : Real.exp (-q) * Real.exp Q = Real.exp (Q - q) := by
        rw [← Real.exp_add]; congr 1; ring
      have h4 : Real.exp (Q - q) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    have hfinal : (R.card : ℝ) * q * ((R.card : ℝ) - 1) * Efac +
        (1 - (R.card : ℝ) * q) * ((R.card : ℝ) * Efac * Real.exp Q) ≤
        (R.card : ℝ) * Efac := by
      have hfact : (R.card : ℝ) * q * ((R.card : ℝ) - 1) * Efac +
          (1 - (R.card : ℝ) * q) * ((R.card : ℝ) * Efac * Real.exp Q) =
          ((R.card : ℝ) * Efac) *
            (q * ((R.card : ℝ) - 1) + (1 - (R.card : ℝ) * q) * Real.exp Q) := by
        ring
      rw [hfact]
      have hcomb : q * ((R.card : ℝ) - 1) + (1 - (R.card : ℝ) * q) * Real.exp Q ≤ 1 :=
        hinner1.trans hinner2
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (R.card : ℝ)) hEfac_pos]
    have hgoal_eq : (R.card : ℝ) * Efac =
        (R.card : ℝ) * Real.exp (-((((u :: rest).length : ℝ) - (R.card : ℝ)) * (p : ℝ) ^ 2 *
          (1 - (p : ℝ)) ^ (K.card + R.card + S.card - 2))) := by
      simp only [Efac, Q, mul_assoc]
    linarith

/-- **Lemma 2 (`lemma:probaS`, `main.tex:379-419`)**: In Mathlib's Erdős–Rényi random graph
`SimpleGraph.binomialRandom V p`, given disjoint subsets `K, M ⊆ V` and a set `R` of non-diagonal
vertex pairs inside `K`, the probability that no independent set `S ⊆ M` contains a vertex with
`N(u) ∩ K = e` for every `e ∈ R` is at most
`|R| * exp (-((|M| - |R|) * p ^ 2 * (1 - p) ^ (|K| + |R| - 2)))`. -/
theorem binomialRandom_prob_no_indepSet_matching_pairs_le {V : Type*} [Finite V]
    (p : unitInterval) {K M : Finset V} (hKM : Disjoint K M)
    {R : Finset (Sym2 V)} (hR : ∀ e ∈ R, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ K) :
    (SimpleGraph.binomialRandom V p).real
        { G : SimpleGraph V | ∀ S : Finset V, S ⊆ M → G.IsIndepSet (S : Set V) →
          ∃ e ∈ R, ∀ u ∈ S, G.neighborSet u ∩ (K : Set V) ≠ { v : V | v ∈ e } } ≤
      (R.card : ℝ) *
        Real.exp (-(((M.card : ℝ) - (R.card : ℝ)) * (p : ℝ) ^ 2 *
          (1 - (p : ℝ)) ^ (K.card + R.card - 2))) := by
  classical
  have hsub : { G : SimpleGraph V | ∀ S : Finset V, S ⊆ M → G.IsIndepSet (S : Set V) →
      ∃ e ∈ R, ∀ u ∈ S, G.neighborSet u ∩ (K : Set V) ≠ { v : V | v ∈ e } } ⊆
      { G : SimpleGraph V | greedyFails G K M.toList R ∅ } := by
    intro G hG
    by_contra hnot
    obtain ⟨S', _, hS'sub, hS'ind, hS'cov⟩ :=
      exists_indepSet_of_not_greedyFails G K M.toList R ∅ hR (by simp) hnot
    have hS'M : S' ⊆ M := by
      intro x hx
      have := hS'sub hx
      simpa using this
    obtain ⟨e, heR, hno⟩ := hG S' hS'M hS'ind
    obtain ⟨u, huS', huEq⟩ := hS'cov e heR
    exact hno u huS' huEq
  have hmono : (SimpleGraph.binomialRandom V p).real
      { G : SimpleGraph V | ∀ S : Finset V, S ⊆ M → G.IsIndepSet (S : Set V) →
        ∃ e ∈ R, ∀ u ∈ S, G.neighborSet u ∩ (K : Set V) ≠ { v : V | v ∈ e } } ≤
      (SimpleGraph.binomialRandom V p).real
        { G : SimpleGraph V | greedyFails G K M.toList R ∅ } :=
    measureReal_mono hsub
  have hbound := binomialRandom_prob_greedyFails_le p K M.toList R ∅ (Finset.nodup_toList M)
    (Finset.disjoint_empty_right K)
    (fun u hu => ⟨Finset.disjoint_right.mp hKM (Finset.mem_toList.mp hu), Finset.notMem_empty u⟩)
    hR
  simp only [Finset.length_toList, Finset.card_empty, add_zero] at hbound
  exact hmono.trans hbound

end GreedyLemma2

end Papers.arxiv_2309_09956

end
