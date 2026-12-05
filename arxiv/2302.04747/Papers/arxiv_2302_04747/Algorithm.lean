module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Friggstad, Ramin Mousavi, "An
   $O(\log k)$-Approximation for Directed Steiner Tree in Planar Graphs", arXiv:2302.04747,
   https://arxiv.org/abs/2302.04747. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04747.Preprocessing
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algorithm 1, Cost and Call-Count Analysis, and Main Theorems (Theorems 1 and 2)

This module formalizes the recursive approximation algorithm of Friggstad and Mousavi
(`arXiv:2302.04747`, Algorithm 1, Sections 3 and 4) for both single-rooted and multi-rooted
Directed Steiner Tree in planar graphs, proves its exact cost and recursive call-count bounds
(Lemmas 8 and 13), and combines them with Lemma 5 (polynomial bounded distances) and the
graph-preserving node-weighted reduction to establish Theorems 1 and 2 in both edge-weighted and
node-weighted settings.

## Main definitions

* `Papers.arxiv_2302_04747.dstAlg`: single-rooted planar DST recursive algorithm (Algorithm 1).
* `Papers.arxiv_2302_04747.mrdstAlg`: multi-rooted planar MR-DST recursive algorithm (Section 4).

## Main results

* `Papers.arxiv_2302_04747.dstAlg_cost_and_calls`: **Lemma 8**,
  proving approximation ratio `6 ℓ + 1` and at most `|X| · 2^(2ℓ + o)` recursive calls.
* `Papers.arxiv_2302_04747.mrdstAlg_cost_and_calls`: **Lemma 13**, proving approximation ratio
  `8 (R + ℓ) + 1` and
  at most `|X| · 2^(2ℓ + o)` recursive calls.
* `Papers.arxiv_2302_04747.planar_dst_approximation`,
  `Papers.arxiv_2302_04747.planar_dst_approximation_logb`,
  `Papers.arxiv_2302_04747.planar_nodeWeighted_dst_approximation`: **Theorem 1**, $O(\log
  k)$-approximation for edge-weighted and node-weighted planar
  Directed Steiner Tree.
* `Papers.arxiv_2302_04747.planar_mrdst_approximation`,
  `Papers.arxiv_2302_04747.planar_mrdst_approximation_logb`,
  `Papers.arxiv_2302_04747.planar_nodeWeighted_mrdst_approximation`: **Theorem 2**, $O(R + \log
  k)$-approximation for edge-weighted and
  node-weighted planar Multi-Rooted Directed Steiner Tree.
-/

public section

namespace Papers.arxiv_2302_04747

open Cslib.Complexity Cslib.Complexity.Graph
open scoped List

/-! ### Algorithm 1 (Single-Rooted Planar DST) and Lemma 8 -/

/-- Separator step for single-rooted Algorithm 1 on a preprocessed planar instance `I'` whose
vertices all lie within distance `est` of `I'.root`. -/
private noncomputable def dstSep (I' : DSTInstance) (hP' : IsPlanar I'.graph) (est : ℕ)
    (hdist : ∀ v ∈ I'.graph.vertices, dist I'.graph I'.cost I'.root v ≤ ((est : ℝ) : WithTop ℝ)) :
    PartialArborescence I'.graph I'.root := by
  classical
  let w : ℕ → ℝ := fun v => if v ∈ I'.terminals then 1 else 0
  have hw : ∀ v, 0 ≤ w v := fun v => by dsimp only [w]; split_ifs <;> norm_num
  have hreach : ∀ v ∈ I'.graph.vertices, Reachable I'.graph Finset.univ I'.root v := fun v hv =>
    dist_ne_top_iff_reachable.mp (ne_top_of_le_ne_top WithTop.coe_ne_top (hdist v hv))
  have hex := directed_separator I'.valid hP' I'.cost_nonneg I'.root_mem hreach hw
  exact Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))))))

/-- Specification of `dstSep`: cost `≤ 3 · est` and every weakly connected component after removing
`T` contains at most `|X| / 2` terminals. -/
private theorem dstSep_spec (I' : DSTInstance) (hP' : IsPlanar I'.graph) (est : ℕ)
    (hdist : ∀ v ∈ I'.graph.vertices, dist I'.graph I'.cost I'.root v ≤ ((est : ℝ) : WithTop ℝ)) :
    let T := dstSep I' hP' est hdist
    edgeSetCost I'.cost T.edges ≤ 3 * (est : ℝ) ∧
    ∀ C ∈ weakComponentsAfterRemoval I'.graph T.verts,
      2 * (C ∩ I'.terminals).card ≤ I'.terminals.card := by
  classical
  let w : ℕ → ℝ := fun v => if v ∈ I'.terminals then 1 else 0
  have hw : ∀ v, 0 ≤ w v := fun v => by dsimp only [w]; split_ifs <;> norm_num
  have hreach : ∀ v ∈ I'.graph.vertices, Reachable I'.graph Finset.univ I'.root v := fun v hv =>
    dist_ne_top_iff_reachable.mp (ne_top_of_le_ne_top WithTop.coe_ne_top (hdist v hv))
  have hex := directed_separator I'.valid hP' I'.cost_nonneg I'.root_mem hreach hw
  set v₁ := Classical.choose hex
  have h1 := Classical.choose_spec hex
  set v₂ := Classical.choose h1
  have h2 := Classical.choose_spec h1
  set v₃ := Classical.choose h2
  have h3 := Classical.choose_spec h2
  set P₁ := Classical.choose h3
  have h4 := Classical.choose_spec h3
  set P₂ := Classical.choose h4
  have h5 := Classical.choose_spec h4
  set P₃ := Classical.choose h5
  have h6 := Classical.choose_spec h5
  set T := Classical.choose h6
  have hspec := Classical.choose_spec h6
  obtain ⟨hv₁, hv₂, hv₃, -, -, -, hd₁, hd₂, hd₃, -, -, hcost, hsep⟩ := hspec
  have hP₁ : walkCost I'.cost P₁ ≤ (est : ℝ) :=
    WithTop.coe_le_coe.mp (hd₁.le.trans (hdist v₁ hv₁))
  have hP₂ : walkCost I'.cost P₂ ≤ (est : ℝ) :=
    WithTop.coe_le_coe.mp (hd₂.le.trans (hdist v₂ hv₂))
  have hP₃ : walkCost I'.cost P₃ ≤ (est : ℝ) :=
    WithTop.coe_le_coe.mp (hd₃.le.trans (hdist v₃ hv₃))
  refine ⟨by change edgeSetCost I'.cost T.edges ≤ _; linarith, fun C hC => ?_⟩
  exact card_inter_terminals_le_half I'.terminals_sub hsep hC

/-- **Algorithm 1** (`\label{alg: log k-approx polytime}`, single-rooted planar DST):
given a planar DST instance `I` and an integer estimate `est`, returns an optional feasible edge
subset together with the total number of recursive calls executed (skipping empty-terminal
components, whose trivial solution is `∅` with `0` recursive calls). -/
noncomputable def dstAlg (I : DSTInstance) (hP : IsPlanar I.graph) (est : ℕ) :
    Option (Finset (Fin I.graph.edges.length)) × ℕ := by
  classical
  exact if hX0 : I.terminals = ∅ then (some ∅, 1)
  else if hfail : est < 1 ∨ ¬ ∀ t ∈ I.terminals,
      dist I.graph I.cost I.root t ≤ ((est : ℝ) : WithTop ℝ) then
    (none, 1)
  else if hcard1 : I.terminals.card = 1 then
    have hterms : ∀ t ∈ I.terminals, dist I.graph I.cost I.root t ≤ ((est : ℝ) : WithTop ℝ) :=
      not_not.mp (not_or.mp hfail).2
    (some (mrdstSingleTerminalSol I.toMRDSTInstance est hcard1 (I.hterms_toMRDST hterms)), 1)
  else
    have hest1 : 1 ≤ est := Nat.le_of_not_lt (not_or.mp hfail).1
    have hterms : ∀ t ∈ I.terminals, dist I.graph I.cost I.root t ≤ ((est : ℝ) : WithTop ℝ) :=
      not_not.mp (not_or.mp hfail).2
    have hcard2 : 2 ≤ I.terminals.card := by
      have hpos : 0 < I.terminals.card :=
        Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hX0)
      omega
    let res₁ := dstAlg I hP (est / 2)
    let I' := I.pruneByDist est hterms
    let hP' := I.isPlanar_pruneByDist hP est hterms
    let hdist := I.dist_pruneByDist_le est hterms
    let T := dstSep I' hP' est hdist
    let comps := weakComponentsAfterRemoval I'.graph T.verts
    have hcard_lt : ∀ C ∈ comps, (C ∩ I.terminals).card < I.terminals.card := fun C hC => by
      have h2 := (dstSep_spec I' hP' est hdist).2 C hC
      change 2 * (C ∩ I.terminals).card ≤ I.terminals.card at h2
      omega
    let subRes : ∀ C (hC : C ∈ comps),
        Option (Finset (Fin (contractedSubgraph I'.graph T.verts I'.root C).edges.length)) × ℕ :=
      fun C hC =>
        if hne : (I'.inducedSubinstance T C hC).terminals.Nonempty then
          dstAlg (I'.inducedSubinstance T C hC) (I'.isPlanar_inducedSubinstance hP' T C hC) est
        else (some ∅, 0)
    let calls₂ : ℕ := ∑ x ∈ comps.attach, (subRes x.1 x.2).2
    let sol₂ : Option (Finset (Fin I.graph.edges.length)) :=
      if hall : ∀ C (hC : C ∈ comps), (subRes C hC).1.isSome then
        let F'merged : Finset (Fin I'.graph.edges.length) :=
          T.edges ∪ comps.attach.biUnion fun x =>
            ((subRes x.1 x.2).1.get (hall x.1 x.2)).image
              (subEdgeToOrig I'.graph T.verts I'.root x.1)
        some (F'merged.image (inducedEdgeToOrig I.graph (I.toMRDSTInstance.reachableWithin est)))
      else none
    (pickCheaper I.cost res₁.1 sol₂, 1 + res₁.2 + calls₂)
termination_by I.terminals.card + est
decreasing_by
  · omega
  · have := hcard_lt C hC; change (C ∩ I.terminals).card + est < _; omega

/-- Soundness of Algorithm 1: whenever `dstAlg` returns `some F`, `F` is feasible for `I`. -/
theorem dstAlg_sound (I : DSTInstance) (hP : IsPlanar I.graph) (est : ℕ)
    {F : Finset (Fin I.graph.edges.length)} (hF : (dstAlg I hP est).1 = some F) :
    I.IsFeasible F := by
  classical
  induction hmeas : I.terminals.card + est using Nat.strong_induction_on generalizing I est F with
  | ind m ih =>
    rw [dstAlg] at hF
    by_cases hX0 : I.terminals = ∅
    · simp only [hX0, ↓reduceDIte] at hF
      injection hF with hF0; subst hF0
      rw [DSTInstance.isFeasible_iff]
      intro t ht; rw [hX0] at ht; exact (Finset.notMem_empty t ht).elim
    by_cases hfail : est < 1 ∨ ¬ ∀ t ∈ I.terminals,
        dist I.graph I.cost I.root t ≤ ((est : ℝ) : WithTop ℝ)
    · simp only [hX0, hfail, ↓reduceDIte] at hF
      cases hF
    by_cases hcard1 : I.terminals.card = 1
    · simp only [hX0, hfail, hcard1, ↓reduceDIte] at hF
      injection hF with hFeq; subst hFeq
      have hterms : ∀ t ∈ I.terminals, dist I.graph I.cost I.root t ≤ ((est : ℝ) : WithTop ℝ) :=
        not_not.mp (not_or.mp hfail).2
      exact (DSTInstance.isFeasible_iff_toMRDST _ _).mpr
        (mrdstSingleTerminalSol_spec I.toMRDSTInstance est hcard1 (I.hterms_toMRDST hterms)).1
    · simp only [hX0, hfail, hcard1, ↓reduceDIte] at hF
      have hest1 : 1 ≤ est := Nat.le_of_not_lt (not_or.mp hfail).1
      have hterms : ∀ t ∈ I.terminals, dist I.graph I.cost I.root t ≤ ((est : ℝ) : WithTop ℝ) :=
        not_not.mp (not_or.mp hfail).2
      have hcard2 : 2 ≤ I.terminals.card := by
        have hpos : 0 < I.terminals.card :=
          Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hX0)
        omega
      rcases pickCheaper_mem hF with h1 | h2
      · exact ih (I.terminals.card + est / 2) (by omega) I hP (est / 2) h1 rfl
      · split_ifs at h2 with hall
        injection h2 with hFeq; subst hFeq
        let I' := I.pruneByDist est hterms
        let hP' := I.isPlanar_pruneByDist hP est hterms
        let hdist := I.dist_pruneByDist_le est hterms
        let T := dstSep I' hP' est hdist
        let comps := weakComponentsAfterRemoval I'.graph T.verts
        have hsub_feas : ∀ C (hC : C ∈ comps),
            (I'.inducedSubinstance T C hC).IsFeasible
              (((if hne : (I'.inducedSubinstance T C hC).terminals.Nonempty then
                  dstAlg (I'.inducedSubinstance T C hC)
                    (I'.isPlanar_inducedSubinstance hP' T C hC) est
                else (some ∅, 0)).1).get (hall C hC)) := by
          intro C hC
          by_cases hne : (I'.inducedSubinstance T C hC).terminals.Nonempty
          · have hget := Option.some_get (hall C hC)
            simp only [I', T, hne, ↓reduceDIte] at hget ⊢
            have hcard_lt : (I'.inducedSubinstance T C hC).terminals.card < I.terminals.card := by
              have h2c := (dstSep_spec I' hP' est hdist).2 C hC
              change 2 * (C ∩ I.terminals).card ≤ I.terminals.card at h2c
              change (C ∩ I.terminals).card < I.terminals.card
              omega
            exact ih _ (by omega) (I'.inducedSubinstance T C hC)
              (I'.isPlanar_inducedSubinstance hP' T C hC) est hget.symm rfl
          · simp only [hne, ↓reduceDIte]
            rw [DSTInstance.isFeasible_iff]
            intro t ht
            exact (hne ⟨t, ht⟩).elim
        have hmerge := (merged_solution_single_root I' T).1 _ hsub_feas
        exact (I.lift_feasible_pruneByDist est hterms hmerge.1).1

/-- **Lemma 8** (`\label{lem: induction cost}`, single-rooted cost and recursive call-count bound):
for any planar DST instance `I` with positive integer edge costs `c_e ≥ 1`, nonempty terminal set
`|X| ≤ 2 ^ ℓ`, and estimate `est ≤ 2 ^ o`:
1. the total number of recursive calls executed by `dstAlg I hP est` is at most
   `|X| · 2 ^ (2 * ℓ + o)`; and
2. whenever `I` is feasible and `I.optCost ≤ est`, `dstAlg I hP est` returns `some F` with
   `I.IsFeasible F` and `edgeSetCost I.cost F ≤ (6 * ℓ + 1) * I.optCost`. -/
theorem dstAlg_cost_and_calls (I : DSTInstance) (hP : IsPlanar I.graph) (est ℓ o : ℕ)
    (hposInt : ∀ e : Fin I.graph.edges.length, ∃ m : ℕ, 1 ≤ m ∧ I.cost e = (m : ℝ))
    (hXne : I.terminals.Nonempty) (hXle : I.terminals.card ≤ 2 ^ ℓ) (hestLe : est ≤ 2 ^ o) :
    (dstAlg I hP est).2 ≤ I.terminals.card * 2 ^ (2 * ℓ + o) ∧
    (I.toMRDSTInstance.Feasible → I.optCost ≤ (est : ℝ) →
      ∃ F, (dstAlg I hP est).1 = some F ∧ I.IsFeasible F ∧
        edgeSetCost I.cost F ≤ (6 * (ℓ : ℝ) + 1) * I.optCost) := by
  classical
  induction hsum : ℓ + o using Nat.strong_induction_on generalizing I est ℓ o with
  | ind s ih =>
    have hX0 : I.terminals ≠ ∅ := Finset.nonempty_iff_ne_empty.mp hXne
    have hXpos : 1 ≤ I.terminals.card := Finset.card_pos.mpr hXne
    have hpow_ge1 : 1 ≤ 2 ^ (2 * ℓ + o) := Nat.one_le_pow _ _ (by decide)
    by_cases hfail : est < 1 ∨ ¬ ∀ t ∈ I.terminals,
        dist I.graph I.cost I.root t ≤ ((est : ℝ) : WithTop ℝ)
    · -- Base case: infeasible or `est < 1`.
      have hcall : dstAlg I hP est = (none, 1) := by
        rw [dstAlg]; simp only [hX0, hfail, ↓reduceDIte]
      refine ⟨by rw [hcall]; dsimp only; have := Nat.mul_le_mul hXpos hpow_ge1; omega,
        fun hI hopt => ?_⟩
      exfalso
      rcases hfail with hlt | hnot
      · obtain ⟨optNat, hopt1, hoptEq⟩ := optCost_pos_nat_of_posInt hI hXne hposInt
        rw [DSTInstance.optCost_eq_toMRDST, hoptEq] at hopt
        have : optNat ≤ est := Nat.cast_le.mp hopt
        omega
      · exact hnot fun t ht => (dist_le_optCost hI ht).trans (WithTop.coe_le_coe.mpr hopt)
    · have hest1 : 1 ≤ est := Nat.le_of_not_lt (not_or.mp hfail).1
      have hterms : ∀ t ∈ I.terminals, dist I.graph I.cost I.root t ≤ ((est : ℝ) : WithTop ℝ) :=
        not_not.mp (not_or.mp hfail).2
      by_cases hcard1 : I.terminals.card = 1
      · -- Base case: `|X| = 1`, solved exactly by shortest dipath.
        have hcall : dstAlg I hP est =
            (some (mrdstSingleTerminalSol I.toMRDSTInstance est hcard1
              (I.hterms_toMRDST hterms)), 1) := by
          rw [dstAlg]; simp only [hX0, hfail, hcard1, ↓reduceDIte]; rfl
        have hspec :=
          mrdstSingleTerminalSol_spec I.toMRDSTInstance est hcard1 (I.hterms_toMRDST hterms)
        refine ⟨by rw [hcall]; dsimp only; rw [hcard1, one_mul]; exact hpow_ge1,
          fun _ _ => ⟨_, by rw [hcall]; rfl, (DSTInstance.isFeasible_iff_toMRDST _ _).mpr hspec.1,
            ?_⟩⟩
        change edgeSetCost I.toMRDSTInstance.cost _ ≤ _
        rw [hspec.2, ← DSTInstance.optCost_eq_toMRDST]
        have hnn : 0 ≤ I.optCost := by
          rw [DSTInstance.optCost_eq_toMRDST]; exact I.toMRDSTInstance.optCost_nonneg
        nlinarith [Nat.cast_nonneg (α := ℝ) ℓ]
      · -- Recursive case: `|X| ≥ 2`, hence `ℓ ≥ 1`.
        have hcard2 : 2 ≤ I.terminals.card := by omega
        have hℓ1 : 1 ≤ ℓ := by
          by_contra h0
          have hℓ0 : ℓ = 0 := by omega
          rw [hℓ0, pow_zero] at hXle
          omega
        let I' := I.pruneByDist est hterms
        let hP' := I.isPlanar_pruneByDist hP est hterms
        let hdist := I.dist_pruneByDist_le est hterms
        let T := dstSep I' hP' est hdist
        let comps := weakComponentsAfterRemoval I'.graph T.verts
        let subRes : ∀ C (hC : C ∈ comps),
            Option (Finset (Fin (contractedSubgraph I'.graph T.verts I'.root C).edges.length)) ×
              ℕ :=
          fun C hC =>
            if hne : (I'.inducedSubinstance T C hC).terminals.Nonempty then
              dstAlg (I'.inducedSubinstance T C hC) (I'.isPlanar_inducedSubinstance hP' T C hC) est
            else (some ∅, 0)
        let sol₂ : Option (Finset (Fin I.graph.edges.length)) :=
          if hall : ∀ C (hC : C ∈ comps), (subRes C hC).1.isSome then
            let F'merged : Finset (Fin I'.graph.edges.length) :=
              T.edges ∪ comps.attach.biUnion fun x =>
                ((subRes x.1 x.2).1.get (hall x.1 x.2)).image
                  (subEdgeToOrig I'.graph T.verts I'.root x.1)
            some (F'merged.image
              (inducedEdgeToOrig I.graph (I.toMRDSTInstance.reachableWithin est)))
          else none
        have hunfold : dstAlg I hP est =
            (pickCheaper I.cost (dstAlg I hP (est / 2)).1 sol₂,
              1 + (dstAlg I hP (est / 2)).2 + ∑ x ∈ comps.attach, (subRes x.1 x.2).2) := by
          conv_lhs => rw [dstAlg]
          simp only [hX0, hfail, hcard1, ↓reduceDIte]
          rfl
        have hposInt_sub : ∀ C (hC : C ∈ comps),
            ∀ e : Fin (I'.inducedSubinstance T C hC).graph.edges.length,
              ∃ m : ℕ, 1 ≤ m ∧ (I'.inducedSubinstance T C hC).cost e = (m : ℝ) :=
          fun C hC e => hposInt _
        have hsub_ih : ∀ C (hC : C ∈ comps),
            (subRes C hC).2 ≤ (C ∩ I.terminals).card * 2 ^ (2 * (ℓ - 1) + o) ∧
            ((I'.inducedSubinstance T C hC).toMRDSTInstance.Feasible →
              (I'.inducedSubinstance T C hC).optCost ≤ (est : ℝ) →
              ∃ F, (subRes C hC).1 = some F ∧ (I'.inducedSubinstance T C hC).IsFeasible F ∧
                edgeSetCost (I'.inducedSubinstance T C hC).cost F ≤
                  (6 * ((ℓ - 1 : ℕ) : ℝ) + 1) * (I'.inducedSubinstance T C hC).optCost) := by
          intro C hC
          by_cases hne : (I'.inducedSubinstance T C hC).terminals.Nonempty
          · have hXsub_le : (I'.inducedSubinstance T C hC).terminals.card ≤ 2 ^ (ℓ - 1) := by
              have h2c := (dstSep_spec I' hP' est hdist).2 C hC
              change 2 * (I'.inducedSubinstance T C hC).terminals.card ≤ I.terminals.card at h2c
              have hpow : 2 ^ ℓ = 2 * 2 ^ (ℓ - 1) := by
                conv_lhs => rw [show ℓ = (ℓ - 1) + 1 by omega, pow_succ']
              omega
            have hrec := ih ((ℓ - 1) + o) (by omega) (I'.inducedSubinstance T C hC)
              (I'.isPlanar_inducedSubinstance hP' T C hC) est (ℓ - 1) o
              (hposInt_sub C hC) hne hXsub_le hestLe rfl
            simp only [subRes, hne, ↓reduceDIte]
            exact hrec
          · simp only [subRes, hne, ↓reduceDIte]
            let emptyF : Finset (Fin (I'.inducedSubinstance T C hC).graph.edges.length) := ∅
            refine ⟨Nat.zero_le _, fun _ _ => ⟨emptyF, rfl, ?_, ?_⟩⟩
            · rw [DSTInstance.isFeasible_iff]
              intro t ht; exact (hne ⟨t, ht⟩).elim
            · rw [show emptyF = ∅ from rfl, edgeSetCost_empty, DSTInstance.optCost_eq_toMRDST]
              exact mul_nonneg (by positivity)
                (I'.inducedSubinstance T C hC).toMRDSTInstance.optCost_nonneg
        have hcalls₂ : ∑ x ∈ comps.attach, (subRes x.1 x.2).2 ≤
            I.terminals.card * 2 ^ (2 * (ℓ - 1) + o) := by
          calc ∑ x ∈ comps.attach, (subRes x.1 x.2).2
              ≤ ∑ x ∈ comps.attach, (x.1 ∩ I.terminals).card * 2 ^ (2 * (ℓ - 1) + o) :=
                Finset.sum_le_sum fun x _ => (hsub_ih x.1 x.2).1
            _ = (∑ x ∈ comps.attach, (x.1 ∩ I.terminals).card) * 2 ^ (2 * (ℓ - 1) + o) := by
                rw [Finset.sum_mul]
            _ ≤ I.terminals.card * 2 ^ (2 * (ℓ - 1) + o) := by
                have hsumC : ∑ x ∈ comps.attach, (x.1 ∩ I.terminals).card ≤ I.terminals.card := by
                  rw [Finset.sum_attach (s := comps) (f := fun C => (C ∩ I.terminals).card)]
                  exact sum_card_inter_terminals_le I'.graph T.verts I'.terminals
                exact Nat.mul_le_mul_right _ hsumC
        -- Part 1: recursive call-count bound.
        have hcalls_bound : (dstAlg I hP est).2 ≤ I.terminals.card * 2 ^ (2 * ℓ + o) := by
          rw [hunfold]; dsimp only
          by_cases ho0 : o = 0
          · subst ho0
            have hest_eq1 : est = 1 := by rw [pow_zero] at hestLe; omega
            have hhalf0 : est / 2 = 0 := by omega
            have hcalls₁ : (dstAlg I hP (est / 2)).2 = 1 := by
              rw [hhalf0, dstAlg]; simp [hX0]
            have hpow_split : 2 ^ (2 * ℓ + 0) = 4 * 2 ^ (2 * (ℓ - 1) + 0) := by
              have : 2 * ℓ = 2 * (ℓ - 1) + 2 := by omega
              rw [add_zero, add_zero, this, pow_add]; ring
            have h1ge : 1 ≤ 2 ^ (2 * (ℓ - 1) + 0) := Nat.one_le_pow _ _ (by decide)
            rw [hcalls₁, hpow_split]
            nlinarith
          · have ho1 : 1 ≤ o := Nat.pos_of_ne_zero ho0
            have hhalf_le : est / 2 ≤ 2 ^ (o - 1) := by
              have : 2 ^ o = 2 * 2 ^ (o - 1) := by
                conv_lhs => rw [show o = (o - 1) + 1 by omega, pow_succ']
              omega
            have hcalls₁ : (dstAlg I hP (est / 2)).2 ≤ I.terminals.card * 2 ^ (2 * ℓ + (o - 1)) :=
              (ih (ℓ + (o - 1)) (by omega) I hP (est / 2) ℓ (o - 1) hposInt hXne hXle hhalf_le
                rfl).1
            have hpow1 : 2 ^ (2 * ℓ + o) = 2 * 2 ^ (2 * ℓ + (o - 1)) := by
              have : 2 * ℓ + o = (2 * ℓ + (o - 1)) + 1 := by omega
              rw [this, pow_succ']
            have hpow2 : 2 ^ (2 * ℓ + (o - 1)) = 2 * 2 ^ (2 * (ℓ - 1) + o) := by
              have : 2 * ℓ + (o - 1) = (2 * (ℓ - 1) + o) + 1 := by omega
              rw [this, pow_succ']
            have h1ge : 1 ≤ 2 ^ (2 * (ℓ - 1) + o) := Nat.one_le_pow _ _ (by decide)
            nlinarith
        refine ⟨hcalls_bound, fun hI hopt => ?_⟩
        -- Part 2: approximation bound.
        by_cases hest_small : (est : ℝ) ≤ 2 * I.optCost
        · -- Good-estimate branch (`est ≤ 2 * opt`): separator + merged subinstances.
          obtain ⟨hI'feas, hI'opt_le⟩ := I.optCost_pruneByDist_le hI est hopt hterms
          obtain ⟨hsub_feas_all, hsub_opt_sum⟩ := (merged_solution_single_root I' T).2 hI'feas
          have hsub_each : ∀ C (hC : C ∈ comps),
              ∃ F, (subRes C hC).1 = some F ∧ (I'.inducedSubinstance T C hC).IsFeasible F ∧
                edgeSetCost (I'.inducedSubinstance T C hC).cost F ≤
                  (6 * ((ℓ - 1 : ℕ) : ℝ) + 1) * (I'.inducedSubinstance T C hC).optCost := by
            intro C hC
            have hle_sum : (I'.inducedSubinstance T C hC).optCost ≤
                ∑ x ∈ comps.attach, (I'.inducedSubinstance T x.1 x.2).optCost :=
              Finset.single_le_sum
                (f := fun x : {C // C ∈ comps} => (I'.inducedSubinstance T x.1 x.2).optCost)
                (fun x _ => by
                  rw [DSTInstance.optCost_eq_toMRDST]
                  exact (I'.inducedSubinstance T x.1 x.2).toMRDSTInstance.optCost_nonneg)
                (Finset.mem_attach _ ⟨C, hC⟩)
            exact (hsub_ih C hC).2 (hsub_feas_all C hC)
              (hle_sum.trans (hsub_opt_sum.trans (hI'opt_le.trans hopt)))
          have hall : ∀ C (hC : C ∈ comps), (subRes C hC).1.isSome := fun C hC => by
            obtain ⟨F, hF, -⟩ := hsub_each C hC; rw [hF]; rfl
          let Fsub : ∀ C ∈ comps,
              Finset (Fin (contractedSubgraph I'.graph T.verts I'.root C).edges.length) :=
            fun C hC => (subRes C hC).1.get (hall C hC)
          have hFsub_spec : ∀ C (hC : C ∈ comps),
              (I'.inducedSubinstance T C hC).IsFeasible (Fsub C hC) ∧
              edgeSetCost (I'.inducedSubinstance T C hC).cost (Fsub C hC) ≤
                (6 * ((ℓ - 1 : ℕ) : ℝ) + 1) * (I'.inducedSubinstance T C hC).optCost := by
            intro C hC
            obtain ⟨F, hF, hfeas, hcost⟩ := hsub_each C hC
            have hEq : Fsub C hC = F := by
              dsimp only [Fsub]
              exact Option.some.inj ((Option.some_get (hall C hC)).trans hF)
            exact hEq.symm ▸ ⟨hfeas, hcost⟩
          obtain ⟨hmerged_feas, hmerged_cost⟩ :=
            (merged_solution_single_root I' T).1 Fsub fun C hC => (hFsub_spec C hC).1
          let F'merged : Finset (Fin I'.graph.edges.length) :=
            T.edges ∪ comps.attach.biUnion fun x =>
              (Fsub x.1 x.2).image (subEdgeToOrig I'.graph T.verts I'.root x.1)
          let F₂ := F'merged.image
            (inducedEdgeToOrig I.graph (I.toMRDSTInstance.reachableWithin est))
          have hsol₂_eq : sol₂ = some F₂ := by
            dsimp only [sol₂, F₂, F'merged, Fsub]
            split_ifs
            rfl
          have hlift := I.lift_feasible_pruneByDist est hterms hmerged_feas
          have hT_cost : edgeSetCost I'.cost T.edges ≤ 6 * I.optCost := by
            have h3 := (dstSep_spec I' hP' est hdist).1
            linarith
          have hF₂_cost : edgeSetCost I.cost F₂ ≤ (6 * (ℓ : ℝ) + 1) * I.optCost := by
            have hℓ_cast : ((ℓ - 1 : ℕ) : ℝ) = (ℓ : ℝ) - 1 := by rw [Nat.cast_sub hℓ1, Nat.cast_one]
            calc edgeSetCost I.cost F₂
                = edgeSetCost I'.cost F'merged := hlift.2
              _ = edgeSetCost I'.cost T.edges +
                    ∑ x ∈ comps.attach,
                      edgeSetCost (I'.inducedSubinstance T x.1 x.2).cost (Fsub x.1 x.2) :=
                  hmerged_cost
              _ ≤ 6 * I.optCost + ∑ x ∈ comps.attach,
                    (6 * ((ℓ - 1 : ℕ) : ℝ) + 1) * (I'.inducedSubinstance T x.1 x.2).optCost := by
                  gcongr with x _
                  exact (hFsub_spec x.1 x.2).2
              _ = 6 * I.optCost + (6 * ((ℓ - 1 : ℕ) : ℝ) + 1) *
                    ∑ x ∈ comps.attach, (I'.inducedSubinstance T x.1 x.2).optCost := by
                  rw [Finset.mul_sum]
              _ ≤ 6 * I.optCost + (6 * ((ℓ - 1 : ℕ) : ℝ) + 1) * I.optCost := by
                  have hcoeff : 0 ≤ (6 * ((ℓ - 1 : ℕ) : ℝ) + 1) := by positivity
                  nlinarith [hsub_opt_sum.trans hI'opt_le]
              _ = (6 * (ℓ : ℝ) + 1) * I.optCost := by rw [hℓ_cast]; ring
          obtain ⟨F, hpick, hFcost⟩ := pickCheaper_le_right (c := I.cost)
            (s₁ := (dstAlg I hP (est / 2)).1) hsol₂_eq
          have hFalg : (dstAlg I hP est).1 = some F := by rw [hunfold]; exact hpick
          exact ⟨F, hFalg, dstAlg_sound I hP est hFalg, hFcost.trans hF₂_cost⟩
        · -- Halving branch (`est > 2 * opt`): `est / 2 ≥ opt` and `o ≥ 1`.
          obtain ⟨optNat, hopt1, hoptEq⟩ := optCost_pos_nat_of_posInt hI hXne hposInt
          have hgt : 2 * optNat < est := by
            have : 2 * (optNat : ℝ) < (est : ℝ) := by
              rw [DSTInstance.optCost_eq_toMRDST, hoptEq] at hest_small
              exact lt_of_not_ge hest_small
            exact_mod_cast this
          have ho1 : 1 ≤ o := by
            by_contra h0
            have ho0 : o = 0 := by omega
            rw [ho0, pow_zero] at hestLe
            omega
          have hhalf_le : est / 2 ≤ 2 ^ (o - 1) := by
            have : 2 ^ o = 2 * 2 ^ (o - 1) := by
              conv_lhs => rw [show o = (o - 1) + 1 by omega, pow_succ']
            omega
          have hopt_half : I.optCost ≤ ((est / 2 : ℕ) : ℝ) := by
            rw [DSTInstance.optCost_eq_toMRDST, hoptEq]
            exact_mod_cast (by omega : optNat ≤ est / 2)
          obtain ⟨F₁, hF₁, -, hF₁cost⟩ :=
            (ih (ℓ + (o - 1)) (by omega) I hP (est / 2) ℓ (o - 1) hposInt hXne hXle hhalf_le
              rfl).2 hI hopt_half
          obtain ⟨F, hpick, hFcost⟩ := pickCheaper_le_left (c := I.cost) (s₂ := sol₂) hF₁
          have hFalg : (dstAlg I hP est).1 = some F := by rw [hunfold]; exact hpick
          exact ⟨F, hFalg, dstAlg_sound I hP est hFalg, hFcost.trans hF₁cost⟩

/-! ### Algorithm 1 (Multi-Rooted Planar MR-DST) and Lemma 13 -/

/-- Separator step for multi-rooted Algorithm 1 on a preprocessed planar instance `I'` whose
vertices all lie within distance `est` of `I'.roots`: builds multi-source BFS arborescences and
applies Lemma 12 (`multiRooted_structured_separator`). -/
private noncomputable def mrdstSep (I' : MRDSTInstance) (hP' : IsPlanar I'.graph) (est : ℕ)
    (hdist : ∀ v ∈ I'.graph.vertices,
      distFromSet I'.graph I'.cost I'.roots v ≤ ((est : ℝ) : WithTop ℝ)) :
    Σ (T : MultiRootedPartialArborescence I'.graph I'.roots), {rT : ℕ // rT ∈ T.verts} := by
  classical
  have hA_ex := exists_multiSource_bfs_arborescences I'.valid I'.cost_nonneg I'.roots I'.roots_sub
  let A := Classical.choose hA_ex
  have hAspec := Classical.choose_spec hA_ex
  have hA_cov : ∀ v ∈ I'.graph.vertices, ∃ r, ∃ hr : r ∈ I'.roots, v ∈ (A r hr).verts :=
    fun v hv => hAspec.2.1 v hv
      (distFromSet_ne_top_iff.mp (ne_top_of_le_ne_top WithTop.coe_ne_top (hdist v hv)))
  have hsep_ex := multiRooted_structured_separator I' hP' A hAspec.1 hA_cov
  let T := Classical.choose hsep_ex
  have h1 := Classical.choose_spec hsep_ex
  let rT := Classical.choose h1
  have hrT : rT ∈ T.verts := Classical.choose (Classical.choose_spec h1)
  exact ⟨T, ⟨rT, hrT⟩⟩

/-- Specification of `mrdstSep`: arborescence-edge cost `≤ 4 · |usedRoots| · est` and every
weakly connected component after removing `T` has at most `|X| / 2` terminals. -/
private theorem mrdstSep_spec (I' : MRDSTInstance) (hP' : IsPlanar I'.graph) (est : ℕ)
    (hdist : ∀ v ∈ I'.graph.vertices,
      distFromSet I'.graph I'.cost I'.roots v ≤ ((est : ℝ) : WithTop ℝ)) :
    let res := mrdstSep I' hP' est hdist
    let T := res.1
    edgeSetCost I'.cost T.arbEdges ≤ 4 * (T.usedRoots.card : ℝ) * (est : ℝ) ∧
    ∀ C ∈ weakComponentsAfterRemoval I'.graph T.verts,
      2 * (C ∩ I'.terminals).card ≤ I'.terminals.card := by
  classical
  have hA_ex := exists_multiSource_bfs_arborescences I'.valid I'.cost_nonneg I'.roots I'.roots_sub
  set A := Classical.choose hA_ex
  have hAspec := Classical.choose_spec hA_ex
  have hA_cov : ∀ v ∈ I'.graph.vertices, ∃ r, ∃ hr : r ∈ I'.roots, v ∈ (A r hr).verts :=
    fun v hv => hAspec.2.1 v hv
      (distFromSet_ne_top_iff.mp (ne_top_of_le_ne_top WithTop.coe_ne_top (hdist v hv)))
  have hsep_ex := multiRooted_structured_separator I' hP' A hAspec.1 hA_cov
  set T := Classical.choose hsep_ex
  have h1 := Classical.choose_spec hsep_ex
  set rT := Classical.choose h1
  have h2 := Classical.choose_spec h1
  have hrT : rT ∈ T.verts := Classical.choose h2
  obtain ⟨hpartA, hpartB, -⟩ := Classical.choose_spec h2
  have hcomp_cost : ∀ r (hr : r ∈ T.usedRoots),
      edgeSetCost I'.cost (T.comp r hr).edges ≤ 4 * (est : ℝ) := by
    intro r hr
    obtain ⟨M, hM, hMcard, -, hEeq⟩ := hpartA r hr
    rw [hEeq]
    have hle1 := (A r (T.usedRoots_sub hr)).edgeSetCost_subArborescence_le I'.cost_nonneg M hM
    have hle2 : ∑ m ∈ M.attach, walkCost I'.cost
        ((A r (T.usedRoots_sub hr)).dipath m.1 (hM m.1 m.2)) ≤ (M.card : ℝ) * (est : ℝ) := by
      calc ∑ m ∈ M.attach, walkCost I'.cost ((A r (T.usedRoots_sub hr)).dipath m.1 (hM m.1 m.2))
          ≤ ∑ _m ∈ M.attach, (est : ℝ) := by
            refine Finset.sum_le_sum fun m _ => ?_
            have hdip := (A r (T.usedRoots_sub hr)).dipath_isDipath m.1 (hM m.1 m.2)
            have hd := (hAspec.2.2 r (T.usedRoots_sub hr) m.1 (hM m.1 m.2) _ hdip).1
            exact WithTop.coe_le_coe.mp
              (hd.le.trans (hdist m.1 ((A r (T.usedRoots_sub hr)).verts_sub m.1 (hM m.1 m.2))))
        _ = (M.card : ℝ) * (est : ℝ) := by simp
    have hMcardR : (M.card : ℝ) ≤ 4 := by exact_mod_cast hMcard
    nlinarith [Nat.cast_nonneg (α := ℝ) est]
  refine ⟨?_, fun C hC => (hpartB C hC).1⟩
  change edgeSetCost I'.cost T.arbEdges ≤ 4 * (T.usedRoots.card : ℝ) * (est : ℝ)
  rw [T.edgeSetCost_arbEdges]
  calc ∑ x ∈ T.usedRoots.attach, edgeSetCost I'.cost (T.comp x.1 x.2).edges
      ≤ ∑ _x ∈ T.usedRoots.attach, (4 * (est : ℝ)) :=
        Finset.sum_le_sum fun x _ => hcomp_cost x.1 x.2
    _ = 4 * (T.usedRoots.card : ℝ) * (est : ℝ) := by simp; ring

/-- **Algorithm 1 (multi-rooted)** (Section 4):
given a planar MR-DST instance `I` and an integer estimate `est`, returns an optional feasible edge
subset together with the total number of recursive calls executed. -/
noncomputable def mrdstAlg (I : MRDSTInstance) (hP : IsPlanar I.graph) (est : ℕ) :
    Option (Finset (Fin I.graph.edges.length)) × ℕ := by
  classical
  exact if hX0 : I.terminals = ∅ then (some ∅, 1)
  else if hfail : est < 1 ∨ ¬ ∀ t ∈ I.terminals,
      distFromSet I.graph I.cost I.roots t ≤ ((est : ℝ) : WithTop ℝ) then
    (none, 1)
  else if hcard1 : I.terminals.card = 1 then
    have hterms : ∀ t ∈ I.terminals,
        distFromSet I.graph I.cost I.roots t ≤ ((est : ℝ) : WithTop ℝ) :=
      not_not.mp (not_or.mp hfail).2
    (some (mrdstSingleTerminalSol I est hcard1 hterms), 1)
  else
    have hest1 : 1 ≤ est := Nat.le_of_not_lt (not_or.mp hfail).1
    have hterms : ∀ t ∈ I.terminals,
        distFromSet I.graph I.cost I.roots t ≤ ((est : ℝ) : WithTop ℝ) :=
      not_not.mp (not_or.mp hfail).2
    have hcard2 : 2 ≤ I.terminals.card := by
      have hpos : 0 < I.terminals.card :=
        Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hX0)
      omega
    let res₁ := mrdstAlg I hP (est / 2)
    let I' := I.pruneByDist est hterms
    let hP' := I.isPlanar_pruneByDist hP est hterms
    let hdist := I.distFromSet_pruneByDist_le est hterms
    let sep := mrdstSep I' hP' est hdist
    let T := sep.1
    let rT := sep.2.1
    let hrT := sep.2.2
    let comps := weakComponentsAfterRemoval I'.graph T.verts
    have hcard_lt : ∀ C ∈ comps, (C ∩ I.terminals).card < I.terminals.card := fun C hC => by
      have h2 := (mrdstSep_spec I' hP' est hdist).2 C hC
      change 2 * (C ∩ I.terminals).card ≤ I.terminals.card at h2
      omega
    let subRes : ∀ C (hC : C ∈ comps),
        Option (Finset (Fin (contractedSubgraph I'.graph T.verts rT C).edges.length)) × ℕ :=
      fun C hC =>
        if hne : (I'.inducedSubinstance T rT hrT C hC).terminals.Nonempty then
          mrdstAlg (I'.inducedSubinstance T rT hrT C hC)
            (I'.isPlanar_inducedSubinstance hP' T rT hrT C hC) est
        else (some ∅, 0)
    let calls₂ : ℕ := ∑ x ∈ comps.attach, (subRes x.1 x.2).2
    let sol₂ : Option (Finset (Fin I.graph.edges.length)) :=
      if hall : ∀ C (hC : C ∈ comps), (subRes C hC).1.isSome then
        let F'merged : Finset (Fin I'.graph.edges.length) :=
          T.arbEdges ∪ comps.attach.biUnion fun x =>
            ((subRes x.1 x.2).1.get (hall x.1 x.2)).image
              (subEdgeToOrig I'.graph T.verts rT x.1)
        some (F'merged.image (inducedEdgeToOrig I.graph (I.reachableWithin est)))
      else none
    (pickCheaper I.cost res₁.1 sol₂, 1 + res₁.2 + calls₂)
termination_by I.terminals.card + est
decreasing_by
  · omega
  · have := hcard_lt C hC; change (C ∩ I.terminals).card + est < _; omega

/-- Soundness of multi-rooted Algorithm 1: whenever `mrdstAlg` returns `some F`, `F` is feasible
for `I`. -/
theorem mrdstAlg_sound (I : MRDSTInstance) (hP : IsPlanar I.graph) (est : ℕ)
    {F : Finset (Fin I.graph.edges.length)} (hF : (mrdstAlg I hP est).1 = some F) :
    I.IsFeasible F := by
  classical
  induction hmeas : I.terminals.card + est using Nat.strong_induction_on generalizing I est F with
  | ind m ih =>
    rw [mrdstAlg] at hF
    by_cases hX0 : I.terminals = ∅
    · simp only [hX0, ↓reduceDIte] at hF
      injection hF with hF0; subst hF0
      rw [MRDSTInstance.isFeasible_iff]
      intro t ht; rw [hX0] at ht; exact (Finset.notMem_empty t ht).elim
    by_cases hfail : est < 1 ∨ ¬ ∀ t ∈ I.terminals,
        distFromSet I.graph I.cost I.roots t ≤ ((est : ℝ) : WithTop ℝ)
    · simp only [hX0, hfail, ↓reduceDIte] at hF
      cases hF
    by_cases hcard1 : I.terminals.card = 1
    · simp only [hX0, hfail, hcard1, ↓reduceDIte] at hF
      injection hF with hFeq; subst hFeq
      have hterms : ∀ t ∈ I.terminals,
          distFromSet I.graph I.cost I.roots t ≤ ((est : ℝ) : WithTop ℝ) :=
        not_not.mp (not_or.mp hfail).2
      exact (mrdstSingleTerminalSol_spec I est hcard1 hterms).1
    · simp only [hX0, hfail, hcard1, ↓reduceDIte] at hF
      have hest1 : 1 ≤ est := Nat.le_of_not_lt (not_or.mp hfail).1
      have hterms : ∀ t ∈ I.terminals,
          distFromSet I.graph I.cost I.roots t ≤ ((est : ℝ) : WithTop ℝ) :=
        not_not.mp (not_or.mp hfail).2
      have hcard2 : 2 ≤ I.terminals.card := by
        have hpos : 0 < I.terminals.card :=
          Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hX0)
        omega
      rcases pickCheaper_mem hF with h1 | h2
      · exact ih (I.terminals.card + est / 2) (by omega) I hP (est / 2) h1 rfl
      · split_ifs at h2 with hall
        injection h2 with hFeq; subst hFeq
        let I' := I.pruneByDist est hterms
        let hP' := I.isPlanar_pruneByDist hP est hterms
        let hdist := I.distFromSet_pruneByDist_le est hterms
        let sep := mrdstSep I' hP' est hdist
        let T := sep.1
        let rT := sep.2.1
        let hrT := sep.2.2
        let comps := weakComponentsAfterRemoval I'.graph T.verts
        have hsub_feas : ∀ C (hC : C ∈ comps),
            (I'.inducedSubinstance T rT hrT C hC).IsFeasible
              (((if hne : (I'.inducedSubinstance T rT hrT C hC).terminals.Nonempty then
                  mrdstAlg (I'.inducedSubinstance T rT hrT C hC)
                    (I'.isPlanar_inducedSubinstance hP' T rT hrT C hC) est
                else (some ∅, 0)).1).get (hall C hC)) := by
          intro C hC
          by_cases hne : (I'.inducedSubinstance T rT hrT C hC).terminals.Nonempty
          · have hget := Option.some_get (hall C hC)
            simp only [I', sep, T, rT, hne, ↓reduceDIte] at hget ⊢
            have hcard_lt :
                (I'.inducedSubinstance T rT hrT C hC).terminals.card < I.terminals.card := by
              have h2c := (mrdstSep_spec I' hP' est hdist).2 C hC
              change 2 * (C ∩ I.terminals).card ≤ I.terminals.card at h2c
              change (C ∩ I.terminals).card < I.terminals.card
              omega
            exact ih _ (by omega) (I'.inducedSubinstance T rT hrT C hC)
              (I'.isPlanar_inducedSubinstance hP' T rT hrT C hC) est hget.symm rfl
          · simp only [hne, ↓reduceDIte]
            rw [MRDSTInstance.isFeasible_iff]
            intro t ht
            exact (hne ⟨t, ht⟩).elim
        have hmerge := (merged_solution_multi_root I' T rT hrT).1 _ hsub_feas
        exact (I.lift_feasible_pruneByDist est hterms hmerge.1).1

/-- **Lemma 13** (`\label{lem: induction cost, multi-rooted}`, multi-rooted cost and call-count
bound): for any planar MR-DST instance `I` with `R = I.roots.card` roots, positive integer edge
costs `c_e ≥ 1`, nonempty terminal set `|X| ≤ 2 ^ ℓ`, and estimate `est ≤ 2 ^ o`:
1. the total number of recursive calls executed by `mrdstAlg I hP est` is at most
   `|X| · 2 ^ (2 * ℓ + o)`; and
2. whenever `I` is feasible and `I.optCost ≤ est`, `mrdstAlg I hP est` returns `some F` with
   `I.IsFeasible F` and `edgeSetCost I.cost F ≤ (8 * (R + ℓ) + 1) * I.optCost`. -/
theorem mrdstAlg_cost_and_calls (I : MRDSTInstance) (hP : IsPlanar I.graph) (est ℓ o : ℕ)
    (hposInt : ∀ e : Fin I.graph.edges.length, ∃ m : ℕ, 1 ≤ m ∧ I.cost e = (m : ℝ))
    (hXne : I.terminals.Nonempty) (hXle : I.terminals.card ≤ 2 ^ ℓ) (hestLe : est ≤ 2 ^ o) :
    (mrdstAlg I hP est).2 ≤ I.terminals.card * 2 ^ (2 * ℓ + o) ∧
    (I.Feasible → I.optCost ≤ (est : ℝ) →
      ∃ F, (mrdstAlg I hP est).1 = some F ∧ I.IsFeasible F ∧
        edgeSetCost I.cost F ≤ (8 * ((I.roots.card : ℝ) + (ℓ : ℝ)) + 1) * I.optCost) := by
  classical
  induction hsum : ℓ + o using Nat.strong_induction_on generalizing I est ℓ o with
  | ind s ih =>
    have hX0 : I.terminals ≠ ∅ := Finset.nonempty_iff_ne_empty.mp hXne
    have hXpos : 1 ≤ I.terminals.card := Finset.card_pos.mpr hXne
    have hpow_ge1 : 1 ≤ 2 ^ (2 * ℓ + o) := Nat.one_le_pow _ _ (by decide)
    by_cases hfail : est < 1 ∨ ¬ ∀ t ∈ I.terminals,
        distFromSet I.graph I.cost I.roots t ≤ ((est : ℝ) : WithTop ℝ)
    · have hcall : mrdstAlg I hP est = (none, 1) := by
        rw [mrdstAlg]; simp only [hX0, hfail, ↓reduceDIte]
      refine ⟨by rw [hcall]; dsimp only; have := Nat.mul_le_mul hXpos hpow_ge1; omega,
        fun hI hopt => ?_⟩
      exfalso
      rcases hfail with hlt | hnot
      · obtain ⟨optNat, hopt1, hoptEq⟩ := optCost_pos_nat_of_posInt hI hXne hposInt
        rw [hoptEq] at hopt
        have : optNat ≤ est := Nat.cast_le.mp hopt
        omega
      · exact hnot fun t ht => (distFromSet_le_optCost hI ht).trans (WithTop.coe_le_coe.mpr hopt)
    · have hest1 : 1 ≤ est := Nat.le_of_not_lt (not_or.mp hfail).1
      have hterms : ∀ t ∈ I.terminals,
          distFromSet I.graph I.cost I.roots t ≤ ((est : ℝ) : WithTop ℝ) :=
        not_not.mp (not_or.mp hfail).2
      by_cases hcard1 : I.terminals.card = 1
      · have hcall : mrdstAlg I hP est =
            (some (mrdstSingleTerminalSol I est hcard1 hterms), 1) := by
          rw [mrdstAlg]; simp only [hX0, hfail, hcard1, ↓reduceDIte]
        have hspec := mrdstSingleTerminalSol_spec I est hcard1 hterms
        refine ⟨by rw [hcall]; dsimp only; rw [hcard1, one_mul]; exact hpow_ge1,
          fun _ _ => ⟨_, by rw [hcall], hspec.1, ?_⟩⟩
        rw [hspec.2]
        have hnn : 0 ≤ I.optCost := I.optCost_nonneg
        nlinarith [Nat.cast_nonneg (α := ℝ) I.roots.card, Nat.cast_nonneg (α := ℝ) ℓ]
      · have hcard2 : 2 ≤ I.terminals.card := by omega
        have hℓ1 : 1 ≤ ℓ := by
          by_contra h0
          have hℓ0 : ℓ = 0 := by omega
          rw [hℓ0, pow_zero] at hXle
          omega
        let I' := I.pruneByDist est hterms
        let hP' := I.isPlanar_pruneByDist hP est hterms
        let hdist := I.distFromSet_pruneByDist_le est hterms
        let sep := mrdstSep I' hP' est hdist
        let T := sep.1
        let rT := sep.2.1
        let hrT := sep.2.2
        let comps := weakComponentsAfterRemoval I'.graph T.verts
        let subRes : ∀ C (hC : C ∈ comps),
            Option (Finset (Fin (contractedSubgraph I'.graph T.verts rT C).edges.length)) × ℕ :=
          fun C hC =>
            if hne : (I'.inducedSubinstance T rT hrT C hC).terminals.Nonempty then
              mrdstAlg (I'.inducedSubinstance T rT hrT C hC)
                (I'.isPlanar_inducedSubinstance hP' T rT hrT C hC) est
            else (some ∅, 0)
        let sol₂ : Option (Finset (Fin I.graph.edges.length)) :=
          if hall : ∀ C (hC : C ∈ comps), (subRes C hC).1.isSome then
            let F'merged : Finset (Fin I'.graph.edges.length) :=
              T.arbEdges ∪ comps.attach.biUnion fun x =>
                ((subRes x.1 x.2).1.get (hall x.1 x.2)).image
                  (subEdgeToOrig I'.graph T.verts rT x.1)
            some (F'merged.image (inducedEdgeToOrig I.graph (I.reachableWithin est)))
          else none
        have hunfold : mrdstAlg I hP est =
            (pickCheaper I.cost (mrdstAlg I hP (est / 2)).1 sol₂,
              1 + (mrdstAlg I hP (est / 2)).2 + ∑ x ∈ comps.attach, (subRes x.1 x.2).2) := by
          conv_lhs => rw [mrdstAlg]
          simp only [hX0, hfail, hcard1, ↓reduceDIte]
          rfl
        have hposInt_sub : ∀ C (hC : C ∈ comps),
            ∀ e : Fin (I'.inducedSubinstance T rT hrT C hC).graph.edges.length,
              ∃ m : ℕ, 1 ≤ m ∧ (I'.inducedSubinstance T rT hrT C hC).cost e = (m : ℝ) :=
          fun C hC e => hposInt _
        have hsub_ih : ∀ C (hC : C ∈ comps),
            (subRes C hC).2 ≤ (C ∩ I.terminals).card * 2 ^ (2 * (ℓ - 1) + o) ∧
            ((I'.inducedSubinstance T rT hrT C hC).Feasible →
              (I'.inducedSubinstance T rT hrT C hC).optCost ≤ (est : ℝ) →
              ∃ F, (subRes C hC).1 = some F ∧ (I'.inducedSubinstance T rT hrT C hC).IsFeasible F ∧
                edgeSetCost (I'.inducedSubinstance T rT hrT C hC).cost F ≤
                  (8 * (((I'.inducedSubinstance T rT hrT C hC).roots.card : ℝ) +
                    ((ℓ - 1 : ℕ) : ℝ)) + 1) * (I'.inducedSubinstance T rT hrT C hC).optCost) := by
          intro C hC
          by_cases hne : (I'.inducedSubinstance T rT hrT C hC).terminals.Nonempty
          · have hXsub_le : (I'.inducedSubinstance T rT hrT C hC).terminals.card ≤ 2 ^ (ℓ - 1) := by
              have h2c := (mrdstSep_spec I' hP' est hdist).2 C hC
              change 2 * (I'.inducedSubinstance T rT hrT C hC).terminals.card ≤ I.terminals.card
                at h2c
              have hpow : 2 ^ ℓ = 2 * 2 ^ (ℓ - 1) := by
                conv_lhs => rw [show ℓ = (ℓ - 1) + 1 by omega, pow_succ']
              omega
            have hrec := ih ((ℓ - 1) + o) (by omega) (I'.inducedSubinstance T rT hrT C hC)
              (I'.isPlanar_inducedSubinstance hP' T rT hrT C hC) est (ℓ - 1) o
              (hposInt_sub C hC) hne hXsub_le hestLe rfl
            simp only [subRes, hne, ↓reduceDIte]
            exact hrec
          · simp only [subRes, hne, ↓reduceDIte]
            let emptyF : Finset (Fin (I'.inducedSubinstance T rT hrT C hC).graph.edges.length) := ∅
            refine ⟨Nat.zero_le _, fun _ _ => ⟨emptyF, rfl, ?_, ?_⟩⟩
            · rw [MRDSTInstance.isFeasible_iff]
              intro t ht; exact (hne ⟨t, ht⟩).elim
            · rw [show emptyF = ∅ from rfl, edgeSetCost_empty]
              exact mul_nonneg (by positivity)
                (I'.inducedSubinstance T rT hrT C hC).optCost_nonneg
        have hcalls₂ : ∑ x ∈ comps.attach, (subRes x.1 x.2).2 ≤
            I.terminals.card * 2 ^ (2 * (ℓ - 1) + o) := by
          calc ∑ x ∈ comps.attach, (subRes x.1 x.2).2
              ≤ ∑ x ∈ comps.attach, (x.1 ∩ I.terminals).card * 2 ^ (2 * (ℓ - 1) + o) :=
                Finset.sum_le_sum fun x _ => (hsub_ih x.1 x.2).1
            _ = (∑ x ∈ comps.attach, (x.1 ∩ I.terminals).card) * 2 ^ (2 * (ℓ - 1) + o) := by
                rw [Finset.sum_mul]
            _ ≤ I.terminals.card * 2 ^ (2 * (ℓ - 1) + o) := by
                have hsumC : ∑ x ∈ comps.attach, (x.1 ∩ I.terminals).card ≤ I.terminals.card := by
                  rw [Finset.sum_attach (s := comps) (f := fun C => (C ∩ I.terminals).card)]
                  exact sum_card_inter_terminals_le I'.graph T.verts I'.terminals
                exact Nat.mul_le_mul_right _ hsumC
        -- Part 1: recursive call-count bound.
        have hcalls_bound : (mrdstAlg I hP est).2 ≤ I.terminals.card * 2 ^ (2 * ℓ + o) := by
          rw [hunfold]; dsimp only
          by_cases ho0 : o = 0
          · subst ho0
            have hest_eq1 : est = 1 := by rw [pow_zero] at hestLe; omega
            have hhalf0 : est / 2 = 0 := by omega
            have hcalls₁ : (mrdstAlg I hP (est / 2)).2 = 1 := by
              rw [hhalf0, mrdstAlg]; simp [hX0]
            have hpow_split : 2 ^ (2 * ℓ + 0) = 4 * 2 ^ (2 * (ℓ - 1) + 0) := by
              have : 2 * ℓ = 2 * (ℓ - 1) + 2 := by omega
              rw [add_zero, add_zero, this, pow_add]; ring
            have h1ge : 1 ≤ 2 ^ (2 * (ℓ - 1) + 0) := Nat.one_le_pow _ _ (by decide)
            rw [hcalls₁, hpow_split]
            nlinarith
          · have ho1 : 1 ≤ o := Nat.pos_of_ne_zero ho0
            have hhalf_le : est / 2 ≤ 2 ^ (o - 1) := by
              have : 2 ^ o = 2 * 2 ^ (o - 1) := by
                conv_lhs => rw [show o = (o - 1) + 1 by omega, pow_succ']
              omega
            have hcalls₁ : (mrdstAlg I hP (est / 2)).2 ≤
                I.terminals.card * 2 ^ (2 * ℓ + (o - 1)) :=
              (ih (ℓ + (o - 1)) (by omega) I hP (est / 2) ℓ (o - 1) hposInt hXne hXle hhalf_le
                rfl).1
            have hpow1 : 2 ^ (2 * ℓ + o) = 2 * 2 ^ (2 * ℓ + (o - 1)) := by
              have : 2 * ℓ + o = (2 * ℓ + (o - 1)) + 1 := by omega
              rw [this, pow_succ']
            have hpow2 : 2 ^ (2 * ℓ + (o - 1)) = 2 * 2 ^ (2 * (ℓ - 1) + o) := by
              have : 2 * ℓ + (o - 1) = (2 * (ℓ - 1) + o) + 1 := by omega
              rw [this, pow_succ']
            have h1ge : 1 ≤ 2 ^ (2 * (ℓ - 1) + o) := Nat.one_le_pow _ _ (by decide)
            nlinarith
        refine ⟨hcalls_bound, fun hI hopt => ?_⟩
        -- Part 2: approximation bound.
        by_cases hest_small : (est : ℝ) ≤ 2 * I.optCost
        · obtain ⟨hI'feas, hI'opt_le⟩ := I.optCost_pruneByDist_le hI est hopt hterms
          obtain ⟨hsub_feas_all, hsub_opt_sum⟩ := (merged_solution_multi_root I' T rT hrT).2 hI'feas
          have hsub_each : ∀ C (hC : C ∈ comps),
              ∃ F, (subRes C hC).1 = some F ∧ (I'.inducedSubinstance T rT hrT C hC).IsFeasible F ∧
                edgeSetCost (I'.inducedSubinstance T rT hrT C hC).cost F ≤
                  (8 * (((I'.inducedSubinstance T rT hrT C hC).roots.card : ℝ) +
                    ((ℓ - 1 : ℕ) : ℝ)) + 1) * (I'.inducedSubinstance T rT hrT C hC).optCost := by
            intro C hC
            have hle_sum : (I'.inducedSubinstance T rT hrT C hC).optCost ≤
                ∑ x ∈ comps.attach, (I'.inducedSubinstance T rT hrT x.1 x.2).optCost :=
              Finset.single_le_sum
                (fun x _ => (I'.inducedSubinstance T rT hrT x.1 x.2).optCost_nonneg)
                (Finset.mem_attach _ ⟨C, hC⟩)
            exact (hsub_ih C hC).2 (hsub_feas_all C hC)
              (hle_sum.trans (hsub_opt_sum.trans (hI'opt_le.trans hopt)))
          have hall : ∀ C (hC : C ∈ comps), (subRes C hC).1.isSome := fun C hC => by
            obtain ⟨F, hF, -⟩ := hsub_each C hC; rw [hF]; rfl
          let Fsub : ∀ C ∈ comps,
              Finset (Fin (contractedSubgraph I'.graph T.verts rT C).edges.length) :=
            fun C hC => (subRes C hC).1.get (hall C hC)
          have hR'_le : T.usedRoots.card ≤ I.roots.card := Finset.card_le_card T.usedRoots_sub
          have hFsub_spec : ∀ C (hC : C ∈ comps),
              (I'.inducedSubinstance T rT hrT C hC).IsFeasible (Fsub C hC) ∧
              edgeSetCost (I'.inducedSubinstance T rT hrT C hC).cost (Fsub C hC) ≤
                (8 * ((I.roots.card : ℝ) - (T.usedRoots.card : ℝ) + (ℓ : ℝ)) + 1) *
                  (I'.inducedSubinstance T rT hrT C hC).optCost := by
            intro C hC
            obtain ⟨F, hF, hfeas, hcost⟩ := hsub_each C hC
            have hEq : Fsub C hC = F := by
              dsimp only [Fsub]
              exact Option.some.inj ((Option.some_get (hall C hC)).trans hF)
            have hrcard : (I'.inducedSubinstance T rT hrT C hC).roots.card ≤
                I.roots.card - T.usedRoots.card + 1 :=
              I'.card_roots_inducedSubinstance_le T rT hrT C hC
            have hrcardR : ((I'.inducedSubinstance T rT hrT C hC).roots.card : ℝ) ≤
                (I.roots.card : ℝ) - (T.usedRoots.card : ℝ) + 1 := by
              have h1 : ((I'.inducedSubinstance T rT hrT C hC).roots.card : ℝ) ≤
                  ((I.roots.card - T.usedRoots.card + 1 : ℕ) : ℝ) := by exact_mod_cast hrcard
              rw [Nat.cast_add, Nat.cast_sub hR'_le, Nat.cast_one] at h1
              exact h1
            have hℓ_cast : ((ℓ - 1 : ℕ) : ℝ) = (ℓ : ℝ) - 1 := by rw [Nat.cast_sub hℓ1, Nat.cast_one]
            have hopt_nn := (I'.inducedSubinstance T rT hrT C hC).optCost_nonneg
            refine ⟨hEq.symm ▸ hfeas, hEq.symm ▸ (hcost.trans ?_)⟩
            rw [hℓ_cast]
            nlinarith
          obtain ⟨hmerged_feas, hmerged_cost⟩ :=
            (merged_solution_multi_root I' T rT hrT).1 Fsub fun C hC => (hFsub_spec C hC).1
          let F'merged : Finset (Fin I'.graph.edges.length) :=
            T.arbEdges ∪ comps.attach.biUnion fun x =>
              (Fsub x.1 x.2).image (subEdgeToOrig I'.graph T.verts rT x.1)
          let F₂ := F'merged.image (inducedEdgeToOrig I.graph (I.reachableWithin est))
          have hsol₂_eq : sol₂ = some F₂ := by
            dsimp only [sol₂, F₂, F'merged, Fsub]
            split_ifs
            rfl
          have hlift := I.lift_feasible_pruneByDist est hterms hmerged_feas
          have hT_cost :
              edgeSetCost I'.cost T.arbEdges ≤ 8 * (T.usedRoots.card : ℝ) * I.optCost := by
            have h4 := (mrdstSep_spec I' hP' est hdist).1
            have hR'_nn : (0 : ℝ) ≤ (T.usedRoots.card : ℝ) := Nat.cast_nonneg _
            nlinarith
          have hF₂_cost : edgeSetCost I.cost F₂ ≤
              (8 * ((I.roots.card : ℝ) + (ℓ : ℝ)) + 1) * I.optCost := by
            have hcoeff_nn :
                0 ≤ 8 * ((I.roots.card : ℝ) - (T.usedRoots.card : ℝ) + (ℓ : ℝ)) + 1 := by
              have : (T.usedRoots.card : ℝ) ≤ (I.roots.card : ℝ) := by exact_mod_cast hR'_le
              have : (0 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_nonneg _
              linarith
            calc edgeSetCost I.cost F₂
                = edgeSetCost I'.cost F'merged := hlift.2
              _ = edgeSetCost I'.cost T.arbEdges +
                    ∑ x ∈ comps.attach,
                      edgeSetCost (I'.inducedSubinstance T rT hrT x.1 x.2).cost (Fsub x.1 x.2) :=
                  hmerged_cost
              _ ≤ 8 * (T.usedRoots.card : ℝ) * I.optCost + ∑ x ∈ comps.attach,
                    (8 * ((I.roots.card : ℝ) - (T.usedRoots.card : ℝ) + (ℓ : ℝ)) + 1) *
                      (I'.inducedSubinstance T rT hrT x.1 x.2).optCost := by
                  gcongr with x _
                  exact (hFsub_spec x.1 x.2).2
              _ = 8 * (T.usedRoots.card : ℝ) * I.optCost +
                    (8 * ((I.roots.card : ℝ) - (T.usedRoots.card : ℝ) + (ℓ : ℝ)) + 1) *
                    ∑ x ∈ comps.attach, (I'.inducedSubinstance T rT hrT x.1 x.2).optCost := by
                  rw [Finset.mul_sum]
              _ ≤ 8 * (T.usedRoots.card : ℝ) * I.optCost +
                    (8 * ((I.roots.card : ℝ) - (T.usedRoots.card : ℝ) + (ℓ : ℝ)) + 1) *
                      I.optCost := by
                  nlinarith [hsub_opt_sum.trans hI'opt_le]
              _ = (8 * ((I.roots.card : ℝ) + (ℓ : ℝ)) + 1) * I.optCost := by ring
          obtain ⟨F, hpick, hFcost⟩ := pickCheaper_le_right (c := I.cost)
            (s₁ := (mrdstAlg I hP (est / 2)).1) hsol₂_eq
          have hFalg : (mrdstAlg I hP est).1 = some F := by rw [hunfold]; exact hpick
          exact ⟨F, hFalg, mrdstAlg_sound I hP est hFalg, hFcost.trans hF₂_cost⟩
        · obtain ⟨optNat, hopt1, hoptEq⟩ := optCost_pos_nat_of_posInt hI hXne hposInt
          have hgt : 2 * optNat < est := by
            have : 2 * (optNat : ℝ) < (est : ℝ) := by
              rw [hoptEq] at hest_small; exact lt_of_not_ge hest_small
            exact_mod_cast this
          have ho1 : 1 ≤ o := by
            by_contra h0
            have ho0 : o = 0 := by omega
            rw [ho0, pow_zero] at hestLe
            omega
          have hhalf_le : est / 2 ≤ 2 ^ (o - 1) := by
            have : 2 ^ o = 2 * 2 ^ (o - 1) := by
              conv_lhs => rw [show o = (o - 1) + 1 by omega, pow_succ']
            omega
          have hopt_half : I.optCost ≤ ((est / 2 : ℕ) : ℝ) := by
            rw [hoptEq]; exact_mod_cast (by omega : optNat ≤ est / 2)
          obtain ⟨F₁, hF₁, -, hF₁cost⟩ :=
            (ih (ℓ + (o - 1)) (by omega) I hP (est / 2) ℓ (o - 1) hposInt hXne hXle hhalf_le
              rfl).2 hI hopt_half
          obtain ⟨F, hpick, hFcost⟩ := pickCheaper_le_left (c := I.cost) (s₂ := sol₂) hF₁
          have hFalg : (mrdstAlg I hP est).1 = some F := by rw [hunfold]; exact hpick
          exact ⟨F, hFalg, mrdstAlg_sound I hP est hFalg, hFcost.trans hF₁cost⟩

/-! ### Main Theorems: Theorems 1 and 2 (Edge-Weighted and Node-Weighted Planar DST & MR-DST) -/

/-- Upper bound on `optCost` for any instance satisfying `HasPolyBoundedIntDistances (1 / 2)`. -/
private theorem optCost_le_of_hasPolyBounded_half {I : MRDSTInstance}
    (hpoly : HasPolyBoundedIntDistances (1 / 2) I) :
    I.optCost ≤
      ((I.terminals.card *
        (2 * I.terminals.card * (vertexFinset I.graph).card +
          (vertexFinset I.graph).card) : ℕ) : ℝ) := by
  classical
  have hdist := ((hasPolyBoundedIntDistances_iff (1 / 2) I).mp hpoly).2
  let D : ℕ := 2 * I.terminals.card * (vertexFinset I.graph).card + (vertexFinset I.graph).card
  have hD_eq : (((I.terminals.card * (vertexFinset I.graph).card : ℕ) : ℝ) / (1 / 2 : ℝ) +
      ((vertexFinset I.graph).card : ℝ)) = (D : ℝ) := by
    simp only [D]; push_cast; ring
  have hex_path : ∀ t ∈ I.terminals, ∃ r ∈ I.roots, ∃ p : List (Fin I.graph.edges.length),
      IsDipath I.graph Finset.univ r t p ∧ walkCost I.cost p ≤ (D : ℝ) := by
    intro t ht
    have hdt : distFromSet I.graph I.cost I.roots t ≤ ((D : ℝ) : WithTop ℝ) := by
      rw [← hD_eq]; exact hdist t (I.terminals_sub t ht)
    obtain ⟨r, hr, hdeq⟩ :=
      exists_mem_distFromSet_eq (G := I.graph) (c := I.cost) I.roots_nonempty t
    have hreach : Reachable I.graph Finset.univ r t := by
      rw [← dist_ne_top_iff_reachable (c := I.cost), ← hdeq]
      exact ne_top_of_le_ne_top WithTop.coe_ne_top hdt
    obtain ⟨p, hp, hpcost, -⟩ := exists_min_dipath_of_reachable I.cost_nonneg hreach
    refine ⟨r, hr, p, hp, WithTop.coe_le_coe.mp (hpcost.le.trans (hdeq.symm.le.trans hdt))⟩
  let Funion : Finset (Fin I.graph.edges.length) :=
    I.terminals.attach.biUnion fun t =>
      (Classical.choose (Classical.choose_spec (hex_path t.1 t.2)).2).toFinset
  have hfeas : I.IsFeasible Funion := by
    rw [MRDSTInstance.isFeasible_iff]
    intro t ht
    let spec := Classical.choose_spec (hex_path t ht)
    let p := Classical.choose spec.2
    have hp := (Classical.choose_spec spec.2).1
    refine ⟨Classical.choose (hex_path t ht), spec.1, Reachable.of_isDiwalk (p := p) ?_⟩
    have hgen : ∀ {u w : ℕ} {l : List (Fin I.graph.edges.length)},
        IsDiwalk I.graph Finset.univ u w l → (∀ e ∈ l, e ∈ Funion) →
        IsDiwalk I.graph Funion u w l := by
      intro u w l hl hle
      induction l generalizing u with
      | nil => rw [isDiwalk_nil] at hl ⊢; exact hl
      | cons e es ih =>
        rw [isDiwalk_cons] at hl ⊢
        exact ⟨hle e List.mem_cons_self, hl.2.1,
          ih hl.2.2 fun x hx => hle x (List.mem_cons_of_mem e hx)⟩
    exact hgen hp.isDiwalk fun e he =>
      Finset.mem_biUnion.mpr ⟨⟨t, ht⟩, Finset.mem_attach _ _, List.mem_toFinset.mpr he⟩
  have hcost : edgeSetCost I.cost Funion ≤ ((I.terminals.card * D : ℕ) : ℝ) := by
    have hgen : ∀ S : Finset {t // t ∈ I.terminals},
        edgeSetCost I.cost (S.biUnion fun t =>
          (Classical.choose (Classical.choose_spec (hex_path t.1 t.2)).2).toFinset) ≤
        (S.card : ℝ) * (D : ℝ) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert x S' hx ih =>
        rw [Finset.biUnion_insert, Finset.card_insert_of_notMem hx]
        have h1 := edgeSetCost_union_le I.cost_nonneg
          (Classical.choose (Classical.choose_spec (hex_path x.1 x.2)).2).toFinset
          (S'.biUnion fun t =>
            (Classical.choose (Classical.choose_spec (hex_path t.1 t.2)).2).toFinset)
        have hspec := Classical.choose_spec (Classical.choose_spec (hex_path x.1 x.2)).2
        rw [← hspec.1.walkCost_eq_edgeSetCost] at h1
        have hcast : ((S'.card + 1 : ℕ) : ℝ) = (S'.card : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        linarith [hspec.2]
    calc edgeSetCost I.cost Funion
        ≤ (I.terminals.attach.card : ℝ) * (D : ℝ) := hgen I.terminals.attach
      _ = ((I.terminals.card * D : ℕ) : ℝ) := by rw [Finset.card_attach, Nat.cast_mul]
  exact (I.optCost_le hfeas).trans hcost

/-- Elementary bound `Nat.clog 2 k ≤ Real.logb 2 k + 1` for all `k ≥ 1`. -/
theorem clog_two_le_logb_add_one {k : ℕ} (hk : 1 ≤ k) :
    (Nat.clog 2 k : ℝ) ≤ Real.logb 2 (k : ℝ) + 1 := by
  by_cases hk1 : k = 1
  · subst hk1; simp
  · have h1 : 1 ≤ Nat.clog 2 k := by
      by_contra h0
      have hc0 : Nat.clog 2 k = 0 := by omega
      have := Nat.le_pow_clog (by decide : 1 < 2) k
      rw [hc0, pow_zero] at this
      omega
    have hlt : 2 ^ (Nat.clog 2 k - 1) < k := by
      by_contra hge
      have hle : Nat.clog 2 k ≤ Nat.clog 2 k - 1 :=
        (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (not_lt.mp hge)
      omega
    have hltR : (2 : ℝ) ^ (Nat.clog 2 k - 1 : ℕ) < (k : ℝ) := by exact_mod_cast hlt
    have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hltR
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one,
      Nat.cast_sub h1, Nat.cast_one] at hlog
    linarith

/-- **Theorem 1** (`\label{thm: planar DST}`, sharp `Nat.clog 2 k` form):
every feasible planar Directed Steiner Tree instance `I` with `k = I.terminals.card` terminals
admits a feasible solution `F` of cost at most `(3 / 2) · (6 · ⌈log₂ k⌉ + 1) · opt(I)`, obtained
by combining Lemma 5 (`ε = 1 / 2`) with Algorithm 1 (Lemma 8). -/
theorem planar_dst_approximation (I : DSTInstance) (hP : IsPlanar I.graph)
    (hI : I.toMRDSTInstance.Feasible) :
    ∃ F : Finset (Fin I.graph.edges.length),
      I.IsFeasible F ∧
      edgeSetCost I.cost F ≤
        (3 / 2 : ℝ) * (6 * (Nat.clog 2 I.terminals.card : ℝ) + 1) * I.optCost := by
  by_cases hX0 : I.terminals = ∅
  · refine ⟨∅, ?_, ?_⟩
    · rw [DSTInstance.isFeasible_iff]
      intro t ht; rw [hX0] at ht; exact (Finset.notMem_empty t ht).elim
    · rw [edgeSetCost_empty, DSTInstance.optCost_eq_toMRDST]
      exact mul_nonneg (by positivity) I.toMRDSTInstance.optCost_nonneg
  have hXne : I.terminals.Nonempty := Finset.nonempty_iff_ne_empty.mpr hX0
  let α : ℝ := 6 * (Nat.clog 2 I.terminals.card : ℝ) + 1
  have hres := poly_bounded_distances (ε := 1 / 2) (α := α) (by norm_num) (by positivity)
    I.toMRDSTInstance hP hI fun I' hP' hI' hR' hX' hpoly => by
      let J : DSTInstance :=
        { graph := I'.graph
          cost := I'.cost
          cost_nonneg := I'.cost_nonneg
          valid := I'.valid
          root := I.root
          root_mem := I'.roots_sub I.root (hR'.symm ▸ Finset.mem_singleton_self I.root)
          terminals := I'.terminals
          terminals_sub := I'.terminals_sub
          root_notMem_terminals := by rw [hX']; exact I.root_notMem_terminals }
      have hJeq : J.toMRDSTInstance = I' :=
        MRDSTInstance.ext rfl (heq_of_eq rfl) hR'.symm rfl
      let est₀ : ℕ :=
        I'.terminals.card *
          (2 * I'.terminals.card * (vertexFinset I'.graph).card + (vertexFinset I'.graph).card)
      have hopt_le : J.optCost ≤ (est₀ : ℝ) := by
        rw [DSTInstance.optCost_eq_toMRDST, hJeq]
        exact optCost_le_of_hasPolyBounded_half hpoly
      have hposInt : ∀ e : Fin J.graph.edges.length, ∃ m : ℕ, 1 ≤ m ∧ J.cost e = (m : ℝ) :=
        ((hasPolyBoundedIntDistances_iff (1 / 2) I').mp hpoly).1
      have hJne : J.terminals.Nonempty := by
        change I'.terminals.Nonempty; rw [hX']; exact hXne
      obtain ⟨-, hcost_bound⟩ := dstAlg_cost_and_calls J hP' est₀
        (Nat.clog 2 I.terminals.card) (Nat.clog 2 est₀) hposInt hJne
        (by change I'.terminals.card ≤ _; rw [hX']; exact Nat.le_pow_clog (by decide) _)
        (Nat.le_pow_clog (by decide) _)
      obtain ⟨F', -, hF'feas, hF'cost⟩ := hcost_bound (hJeq.symm ▸ hI') hopt_le
      refine ⟨F', ?_, ?_⟩
      · rw [MRDSTInstance.isFeasible_iff]
        intro t ht
        exact ⟨I.root, hR'.symm ▸ Finset.mem_singleton_self I.root,
          (DSTInstance.isFeasible_iff J F').mp hF'feas t ht⟩
      · simpa only [DSTInstance.optCost_eq_toMRDST, hJeq] using hF'cost
  obtain ⟨F, hF, hFcost⟩ := hres
  refine ⟨F, (DSTInstance.isFeasible_iff_toMRDST I F).mpr hF, ?_⟩
  rw [DSTInstance.optCost_eq_toMRDST]
  dsimp only [α] at hFcost
  change edgeSetCost I.cost F ≤ _ at hFcost
  linarith

/-- **Theorem 1** (`\label{thm: planar DST}`, explicit `Real.logb 2 k` form):
for every feasible planar DST instance `I` with `k = I.terminals.card ≥ 1` terminals, there is a
feasible solution of cost at most `(9 · log₂ k + 21 / 2) · opt(I) = O(log k) · opt(I)`. -/
theorem planar_dst_approximation_logb (I : DSTInstance) (hP : IsPlanar I.graph)
    (hI : I.toMRDSTInstance.Feasible) (hXne : I.terminals.Nonempty) :
    ∃ F : Finset (Fin I.graph.edges.length),
      I.IsFeasible F ∧
      edgeSetCost I.cost F ≤
        (9 * Real.logb 2 (I.terminals.card : ℝ) + 21 / 2) * I.optCost := by
  obtain ⟨F, hF, hcost⟩ := planar_dst_approximation I hP hI
  refine ⟨F, hF, hcost.trans ?_⟩
  have hlog := clog_two_le_logb_add_one (Finset.card_pos.mpr hXne)
  have hnn : 0 ≤ I.optCost := by
    rw [DSTInstance.optCost_eq_toMRDST]; exact I.toMRDSTInstance.optCost_nonneg
  nlinarith

/-- **Theorem 2** (`\label{thm: multi-rooted planar DST}`, sharp `Nat.clog 2 k` form):
every feasible planar Multi-Rooted Directed Steiner Tree instance `I` with `R = I.roots.card` roots
and `k = I.terminals.card` terminals admits a feasible solution `F` of cost at most
`(3 / 2) · (8 · (R + ⌈log₂ k⌉) + 1) · opt(I)`. -/
theorem planar_mrdst_approximation (I : MRDSTInstance) (hP : IsPlanar I.graph) (hI : I.Feasible) :
    ∃ F : Finset (Fin I.graph.edges.length),
      I.IsFeasible F ∧
      edgeSetCost I.cost F ≤
        (3 / 2 : ℝ) * (8 * ((I.roots.card : ℝ) + (Nat.clog 2 I.terminals.card : ℝ)) + 1) *
          I.optCost := by
  by_cases hX0 : I.terminals = ∅
  · refine ⟨∅, ?_, ?_⟩
    · rw [MRDSTInstance.isFeasible_iff]
      intro t ht; rw [hX0] at ht; exact (Finset.notMem_empty t ht).elim
    · rw [edgeSetCost_empty]
      exact mul_nonneg (by positivity) I.optCost_nonneg
  have hXne : I.terminals.Nonempty := Finset.nonempty_iff_ne_empty.mpr hX0
  let α : ℝ := 8 * ((I.roots.card : ℝ) + (Nat.clog 2 I.terminals.card : ℝ)) + 1
  have hres := poly_bounded_distances (ε := 1 / 2) (α := α) (by norm_num) (by positivity)
    I hP hI fun I' hP' hI' hR' hX' hpoly => by
      let est₀ : ℕ :=
        I'.terminals.card *
          (2 * I'.terminals.card * (vertexFinset I'.graph).card + (vertexFinset I'.graph).card)
      have hopt_le : I'.optCost ≤ (est₀ : ℝ) := optCost_le_of_hasPolyBounded_half hpoly
      have hposInt : ∀ e : Fin I'.graph.edges.length, ∃ m : ℕ, 1 ≤ m ∧ I'.cost e = (m : ℝ) :=
        ((hasPolyBoundedIntDistances_iff (1 / 2) I').mp hpoly).1
      obtain ⟨-, hcost_bound⟩ := mrdstAlg_cost_and_calls I' hP' est₀
        (Nat.clog 2 I.terminals.card) (Nat.clog 2 est₀) hposInt (hX'.symm ▸ hXne)
        (by rw [hX']; exact Nat.le_pow_clog (by decide) _) (Nat.le_pow_clog (by decide) _)
      obtain ⟨F', -, hF'feas, hF'cost⟩ := hcost_bound hI' hopt_le
      refine ⟨F', hF'feas, ?_⟩
      simpa only [α, hR'] using hF'cost
  obtain ⟨F, hF, hFcost⟩ := hres
  exact ⟨F, hF, by linarith⟩

/-- **Theorem 2** (`\label{thm: multi-rooted planar DST}`, explicit `Real.logb 2 k` form):
for every feasible planar MR-DST instance `I` with `R = I.roots.card` roots and
`k = I.terminals.card ≥ 1` terminals, there is a feasible solution of cost at most
`(12 · R + 12 · log₂ k + 27 / 2) · opt(I) = O(R + log k) · opt(I)`. -/
theorem planar_mrdst_approximation_logb (I : MRDSTInstance) (hP : IsPlanar I.graph)
    (hI : I.Feasible) (hXne : I.terminals.Nonempty) :
    ∃ F : Finset (Fin I.graph.edges.length),
      I.IsFeasible F ∧
      edgeSetCost I.cost F ≤
        (12 * (I.roots.card : ℝ) + 12 * Real.logb 2 (I.terminals.card : ℝ) + 27 / 2) *
          I.optCost := by
  obtain ⟨F, hF, hcost⟩ := planar_mrdst_approximation I hP hI
  refine ⟨F, hF, hcost.trans ?_⟩
  have hlog := clog_two_le_logb_add_one (Finset.card_pos.mpr hXne)
  have hnn : 0 ≤ I.optCost := I.optCost_nonneg
  nlinarith

/-- **Node-Weighted Planar DST** (Abstract and Section 1, p. 3):
for every feasible node-weighted planar single-rooted DST instance (`|I.roots| = 1`), there is a
feasible Steiner node subset `S` of cost at most `(3 / 2) · (6 · ⌈log₂ k⌉ + 1)` times every
feasible Steiner node subset's cost. -/
theorem planar_nodeWeighted_dst_approximation (I : NodeWeightedMRDSTInstance)
    (hP : IsPlanar I.graph) (hR1 : I.roots.card = 1) (hfeas : ∃ S, I.IsFeasible S) :
    ∃ S : Finset ℕ, I.IsFeasible S ∧
      ∀ S' : Finset ℕ, I.IsFeasible S' →
        I.steinerCost S ≤
          (3 / 2 : ℝ) * (6 * (Nat.clog 2 I.terminals.card : ℝ) + 1) * I.steinerCost S' := by
  obtain ⟨r, hr_eq⟩ := Finset.card_eq_one.mp hR1
  let J : DSTInstance :=
    { graph := I.graph
      cost := I.toEdgeWeighted.cost
      cost_nonneg := I.toEdgeWeighted.cost_nonneg
      valid := I.valid
      root := r
      root_mem := I.roots_sub r (hr_eq ▸ Finset.mem_singleton_self r)
      terminals := I.terminals
      terminals_sub := I.terminals_sub
      root_notMem_terminals := Finset.disjoint_left.mp I.disjoint_roots_terminals
        (hr_eq ▸ Finset.mem_singleton_self r) }
  have hJeq : J.toMRDSTInstance = I.toEdgeWeighted :=
    MRDSTInstance.ext rfl (heq_of_eq rfl) hr_eq.symm rfl
  obtain ⟨S₀, hS₀⟩ := hfeas
  obtain ⟨B₀, hB₀, -⟩ := I.exists_edgeSolution_le_steinerCost hS₀
  have hJfeas : J.toMRDSTInstance.Feasible := by
    rw [hJeq]; exact I.toEdgeWeighted.feasible_iff_exists.mpr ⟨B₀, hB₀⟩
  obtain ⟨F, hFfeas, hFcost⟩ := planar_dst_approximation J hP hJfeas
  let Fedge : Finset (Fin I.toEdgeWeighted.graph.edges.length) := F
  have hFedge : I.toEdgeWeighted.IsFeasible Fedge := by
    rw [MRDSTInstance.isFeasible_iff]
    intro t ht
    exact ⟨r, show r ∈ I.roots from hr_eq ▸ Finset.mem_singleton_self r,
      (DSTInstance.isFeasible_iff J F).mp hFfeas t ht⟩
  obtain ⟨hSfeas, hScost⟩ := I.steinerOfEdges_feasible_and_le hFedge
  have hopt := (I.optCost_toEdgeWeighted ⟨S₀, hS₀⟩).1
  refine ⟨I.steinerOfEdges Fedge, hSfeas, fun S' hS' => ?_⟩
  have hopt_le := hopt S' hS'
  have hcoeff : 0 ≤ (3 / 2 : ℝ) * (6 * (Nat.clog 2 I.terminals.card : ℝ) + 1) := by positivity
  calc I.steinerCost (I.steinerOfEdges Fedge)
      ≤ edgeSetCost I.toEdgeWeighted.cost Fedge := hScost
    _ ≤ (3 / 2 : ℝ) * (6 * (Nat.clog 2 I.terminals.card : ℝ) + 1) * J.optCost := hFcost
    _ = (3 / 2 : ℝ) * (6 * (Nat.clog 2 I.terminals.card : ℝ) + 1) * I.toEdgeWeighted.optCost := by
        rw [DSTInstance.optCost_eq_toMRDST, hJeq]
    _ ≤ (3 / 2 : ℝ) * (6 * (Nat.clog 2 I.terminals.card : ℝ) + 1) * I.steinerCost S' :=
        mul_le_mul_of_nonneg_left hopt_le hcoeff

/-- **Node-Weighted Planar MR-DST** (Abstract and Section 1):
for every feasible node-weighted planar MR-DST instance with `R = I.roots.card` roots and
`k = I.terminals.card` terminals, there is a feasible Steiner node subset `S` of cost at most
`(3 / 2) · (8 · (R + ⌈log₂ k⌉) + 1)` times every feasible Steiner node subset's cost. -/
theorem planar_nodeWeighted_mrdst_approximation (I : NodeWeightedMRDSTInstance)
    (hP : IsPlanar I.graph) (hfeas : ∃ S, I.IsFeasible S) :
    ∃ S : Finset ℕ, I.IsFeasible S ∧
      ∀ S' : Finset ℕ, I.IsFeasible S' →
        I.steinerCost S ≤
          (3 / 2 : ℝ) * (8 * ((I.roots.card : ℝ) + (Nat.clog 2 I.terminals.card : ℝ)) + 1) *
            I.steinerCost S' := by
  obtain ⟨S₀, hS₀⟩ := hfeas
  obtain ⟨B₀, hB₀, -⟩ := I.exists_edgeSolution_le_steinerCost hS₀
  have hIfeas : I.toEdgeWeighted.Feasible := I.toEdgeWeighted.feasible_iff_exists.mpr ⟨B₀, hB₀⟩
  obtain ⟨F, hFfeas, hFcost⟩ := planar_mrdst_approximation I.toEdgeWeighted hP hIfeas
  obtain ⟨hSfeas, hScost⟩ := I.steinerOfEdges_feasible_and_le hFfeas
  have hopt := (I.optCost_toEdgeWeighted ⟨S₀, hS₀⟩).1
  refine ⟨I.steinerOfEdges F, hSfeas, fun S' hS' => ?_⟩
  have hcoeff : 0 ≤
      (3 / 2 : ℝ) * (8 * ((I.roots.card : ℝ) + (Nat.clog 2 I.terminals.card : ℝ)) + 1) := by
    positivity
  calc I.steinerCost (I.steinerOfEdges F)
      ≤ edgeSetCost I.toEdgeWeighted.cost F := hScost
    _ ≤ (3 / 2 : ℝ) * (8 * ((I.roots.card : ℝ) + (Nat.clog 2 I.terminals.card : ℝ)) + 1) *
          I.toEdgeWeighted.optCost := hFcost
    _ ≤ (3 / 2 : ℝ) * (8 * ((I.roots.card : ℝ) + (Nat.clog 2 I.terminals.card : ℝ)) + 1) *
          I.steinerCost S' := mul_le_mul_of_nonneg_left (hopt S' hS') hcoeff

end Papers.arxiv_2302_04747
