module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Binghui Peng, Aviad Rubinstein, "Fast swap
   regret minimization and applications to approximate correlated equilibria", arXiv:2310.19647,
   https://arxiv.org/abs/2310.19647. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.PMF.Uniform
public import Papers.arxiv_2310_19647.EFGPartition
public import Papers.arxiv_2310_19647.SamplingProtocol

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.List.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extensive-Form Games: Efficient MWU Sampling and PTAS for NFCE (`arXiv:2310.19647`, §4.4)

This module completes Section 4.4 and Appendix B.2 of Peng and Rubinstein (`arXiv:2310.19647`):

## Main definitions

* `Papers.arxiv_2310_19647.efgStepDist`, `Papers.arxiv_2310_19647.efgStepPMF`:
  conditional top-down sampling rule (`eq:sample-rule`) using partition functions `U_i / V_i`
  at reachable information sets and uniform `1 / |A_h|` otherwise.
* `Papers.arxiv_2310_19647.IsTopoList`, `Papers.arxiv_2310_19647.efgTopoOrder`,
  `Papers.arxiv_2310_19647.efgTopDownSample`: sequential top-down `PMF` sampler along any
  topological ordering of a player's information sets (`lem:efg-sample`).
* `Papers.arxiv_2310_19647.efgMWUSampleTimed`: `TimeM ℕ`-instrumented bottom-up DP + top-down
  MWU sampler for extensive-form games (`lem:efg-mwu`).
* `Papers.arxiv_2310_19647.efgProtocolTimed`: `TimeM ℕ`-instrumented EFG protocol running
  Multi-scale MWU via `efgMWUSampleTimed` when `1 / (Φ log n) ≤ ε / 2` and explicit
  Blum–Mansour when `ε / 2 < 1 / (Φ log n)`.

## Main results

* `Papers.arxiv_2310_19647.efgTopDownSample_toReal`: **Lemma `lem:efg-sample`** — sequential
  top-down sampling along any topological ordering draws exact MWU probabilities
  `exp(ū_i(s_i)) / ∑_{s'} exp(ū_i(s'))`.
* `Papers.arxiv_2310_19647.exists_efg_mwu_polytime_sampler`: **Lemma `lem:efg-mwu`** —
  polynomial-time `TimeM ℕ` sampler for EFG-MWU.
* `Papers.arxiv_2310_19647.exists_efg_ptas_nfce`: **Corollary 5 (`cor:efg`)** — randomized
  PTAS computing an `ε`-approximate NFCE of any perfect-recall unit-bounded `m`-player EFG with
  `Φ` information sets and `n ≥ 3` actions per information set in time
  `poly(m, n) * (Φ log n)^{O(1/ε)}` with success probability
  `≥ 1 - (m * n * Φ)^{-log(m * n * Φ) / ε}`.
-/

namespace Papers.arxiv_2310_19647

public section

open Finset Function Real
open Cslib.GameTheory Cslib.GameTheory.Extensive
open Cslib.Algorithms.Lean
open Cslib.Probability.PMF
open scoped ENNReal

/-! ### Lemma `lem:efg-sample`: Top-Down Sampling with Partition Functions -/

section TopDownSampling

variable {ι : Type*} {H : ι → Type*} {Act : ∀ i, H i → Type}

/-- Top-down conditional sampling rule (`eq:sample-rule`, `main.tex:1468–1473`):
at information set `h`, plays `U_i(h.a) / V_i(h)` if `h` occurs and is reachable under `s`,
and uniform `1 / |A_h|` otherwise. -/
noncomputable def efgStepDist [Fintype ι] [DecidableEq ι] [∀ j h, Fintype (Act j h)]
    [∀ j h, Nonempty (Act j h)] {K : ℕ} (T : ExtensiveTree ι H Act) (i : ι) [Fintype (H i)]
    [DecidableEq (H i)] (η : ℝ) (oppSeq : Fin K → ∀ j, PureStrategy H Act j)
    (s : PureStrategy H Act i) (h : H i) (a : Act i h) : ℝ :=
  @ite _ (T.OccursInfoSet i h ∧ MatchesSeq s (infoSeq T i h)) (Classical.propDecidable _)
    (partU T i η oppSeq h a / partV T i η oppSeq h)
    ((1 : ℝ) / (Fintype.card (Act i h) : ℝ))

theorem efgStepDist_nonneg [Fintype ι] [DecidableEq ι] [∀ j h, Fintype (Act j h)]
    [∀ j h, Nonempty (Act j h)] {K : ℕ} (T : ExtensiveTree ι H Act) (i : ι) [Fintype (H i)]
    [DecidableEq (H i)] (η : ℝ) (oppSeq : Fin K → ∀ j, PureStrategy H Act j)
    (s : PureStrategy H Act i) (h : H i) (a : Act i h) :
    0 ≤ efgStepDist T i η oppSeq s h a := by
  classical
  unfold efgStepDist
  split_ifs
  · exact div_nonneg (partU_nonneg T i η oppSeq h a) (partV_pos T i η oppSeq h).le
  · positivity

theorem sum_efgStepDist [Fintype ι] [DecidableEq ι] [∀ j h, Fintype (Act j h)]
    [∀ j h, Nonempty (Act j h)] {K : ℕ} (T : ExtensiveTree ι H Act) (i : ι) [Fintype (H i)]
    [DecidableEq (H i)] (η : ℝ) (oppSeq : Fin K → ∀ j, PureStrategy H Act j)
    (s : PureStrategy H Act i) (h : H i) :
    ∑ a : Act i h, efgStepDist T i η oppSeq s h a = 1 := by
  classical
  unfold efgStepDist
  split_ifs
  · rw [← sum_div, ← partV_eq_sum_partU, div_self (partV_pos T i η oppSeq h).ne']
  · have hpos : (0 : ℝ) < (Fintype.card (Act i h) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    rw [sum_const, card_univ, nsmul_eq_mul, mul_one_div, div_self hpos.ne']

theorem efgStepDist_congr [Fintype ι] [DecidableEq ι] [∀ j h, Fintype (Act j h)]
    [∀ j h, Nonempty (Act j h)] {K : ℕ} (T : ExtensiveTree ι H Act) (i : ι) [Fintype (H i)]
    [DecidableEq (H i)] (η : ℝ) (oppSeq : Fin K → ∀ j, PureStrategy H Act j)
    {s₁ s₂ : PureStrategy H Act i} {h : H i}
    (hpath : ∀ c ∈ infoSeq T i h, s₁ c.1 = s₂ c.1) :
    efgStepDist T i η oppSeq s₁ h = efgStepDist T i η oppSeq s₂ h := by
  classical
  have hiff : ∀ (σ : Seq H Act i), (∀ c ∈ σ, s₁ c.1 = s₂ c.1) →
      (MatchesSeq s₁ σ ↔ MatchesSeq s₂ σ) := fun σ ↦ by
    induction σ with
    | nil => intro _; simp [matchesSeq_nil]
    | cons c tl ih =>
        intro hp
        simp only [matchesSeq_cons, hp c List.mem_cons_self,
          ih fun c' hc' ↦ hp c' (List.mem_cons_of_mem _ hc')]
  funext a
  simp only [efgStepDist]
  have hcond : (T.OccursInfoSet i h ∧ MatchesSeq s₁ (infoSeq T i h)) ↔
      (T.OccursInfoSet i h ∧ MatchesSeq s₂ (infoSeq T i h)) :=
    and_congr_right fun _ ↦ hiff (infoSeq T i h) hpath
  by_cases hc : T.OccursInfoSet i h ∧ MatchesSeq s₁ (infoSeq T i h)
  · rw [ite_eq_left hc, ite_eq_left (hcond.mp hc)]
  · rw [ite_eq_right hc, ite_eq_right (mt hcond.mpr hc)]

/-- One-step action `PMF` at information set `h` given ancestor actions from `s`. -/
noncomputable def efgStepPMF [Fintype ι] [DecidableEq ι] [∀ j h, Fintype (Act j h)]
    [∀ j h, Nonempty (Act j h)] {K : ℕ} (T : ExtensiveTree ι H Act) (i : ι) [Fintype (H i)]
    [DecidableEq (H i)] (η : ℝ) (oppSeq : Fin K → ∀ j, PureStrategy H Act j)
    (s : PureStrategy H Act i) (h : H i) : PMF (Act i h) :=
  pmfOfProb (efgStepDist T i η oppSeq s h)
    (efgStepDist_nonneg T i η oppSeq s h) (sum_efgStepDist T i η oppSeq s h)

/-- Subtree telescoping identity: if `h` occurs and is reachable under `s`, then the product of
top-down step probabilities over `T_h` telescopes to `exp(ū_i(s; h)) / V_i(h)`. -/
theorem prod_efgStepDist_subtree_eq [Fintype ι] [DecidableEq ι] [∀ j h, Fintype (Act j h)]
    [∀ j h, Nonempty (Act j h)] {K : ℕ} {T : ExtensiveTree ι H Act} {i : ι} [Fintype (H i)]
    [DecidableEq (H i)] (hpr : T.PerfectRecall i) (η : ℝ)
    (oppSeq : Fin K → ∀ j, PureStrategy H Act j) (s : PureStrategy H Act i) :
    ∀ (n : ℕ) (h : H i), (infoSubtree T i h).card = n →
      T.OccursInfoSet i h → MatchesSeq s (infoSeq T i h) →
      ∏ x ∈ infoSubtree T i h, efgStepDist T i η oppSeq s x (s x) =
        exp (aggInfoUtil T i η oppSeq s h) / partV T i η oppSeq h := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro h hcard ho hm
    let a : Act i h := s h
    let C_a := infoChildrenAt T i h a
    let Used := C_a.biUnion (infoSubtree T i)
    let U_a := infoSubtreeUnused T i h a
    have hpart : infoSubtree T i h = insert h Used ∪ U_a :=
      infoSubtree_eq_union_childrenAt_unused ho a
    have hdisj_part : Disjoint (insert h Used) U_a := disjoint_infoSubtreeUnused h a
    have hh_not_used : h ∉ Used := fun hmem ↦ by
      obtain ⟨h', hh', hx⟩ := mem_biUnion.mp hmem
      exact not_mem_infoSubtree_of_child hpr hh' hx
    have hdisj_C : (C_a : Set (H i)).PairwiseDisjoint (infoSubtree T i) :=
      fun h₁ hh₁ h₂ hh₂ hne ↦ infoSubtree_disjoint_of_same_len_ne hne
        (by rw [(mem_infoChildrenAt.mp hh₁).2, (mem_infoChildrenAt.mp hh₂).2])
    have hprod_split :
        ∏ x ∈ infoSubtree T i h, efgStepDist T i η oppSeq s x (s x) =
          efgStepDist T i η oppSeq s h a *
            (∏ h' ∈ C_a, ∏ x ∈ infoSubtree T i h', efgStepDist T i η oppSeq s x (s x)) *
            (∏ h'' ∈ U_a, efgStepDist T i η oppSeq s h'' (s h'')) := by
      rw [hpart, prod_union hdisj_part, prod_insert hh_not_used, prod_biUnion hdisj_C]
    rw [hprod_split]
    have hstep_h : efgStepDist T i η oppSeq s h a =
        partU T i η oppSeq h a / partV T i η oppSeq h := by simp [efgStepDist, ho, hm]
    have hms_ha : MatchesSeq s (infoSeq T i h ++ [⟨h, a⟩]) := by
      rw [matchesSeq_append, matchesSeq_cons]; exact ⟨hm, rfl, matchesSeq_nil _⟩
    have hchild_prod :
        ∏ h' ∈ C_a, ∏ x ∈ infoSubtree T i h', efgStepDist T i η oppSeq s x (s x) =
          exp (∑ h' ∈ C_a, aggInfoUtil T i η oppSeq s h') /
            ∏ h' ∈ C_a, partV T i η oppSeq h' := by
      rw [exp_sum, ← prod_div_distrib]
      refine prod_congr rfl fun h' hh' ↦ ?_
      obtain ⟨ho', hseq'⟩ := mem_infoChildrenAt.mp hh'
      have hsub_lt : (infoSubtree T i h').card < n := by
        rw [← hcard]
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, fun heq ↦
          not_mem_infoSubtree_of_child hpr hh' (heq ▸ self_mem_infoSubtree ho)⟩)
        exact infoSubtree_subset_of_prefix ⟨a, hseq' ▸ List.prefix_rfl⟩
      exact ih _ hsub_lt h' rfl ho' (hseq' ▸ hms_ha)
    have hunused_prod :
        ∏ h'' ∈ U_a, efgStepDist T i η oppSeq s h'' (s h'') =
          1 / ∏ h'' ∈ U_a, (Fintype.card (Act i h'') : ℝ) := by
      rw [one_div, ← prod_inv_distrib]
      refine prod_congr rfl fun h'' hh'' ↦ ?_
      have hnot := not_matchesSeq_of_mem_infoSubtreeUnused hpr hh'' (s := s) rfl
      simp [efgStepDist, hnot, one_div]
    have hagg_eq : aggInfoUtil T i η oppSeq s h =
        directTermUtil T i η oppSeq (infoSeq T i h ++ [⟨h, a⟩]) +
          ∑ h' ∈ C_a, aggInfoUtil T i η oppSeq s h' := by
      rw [aggInfoUtil_eq_sum_children hpr, Finset.sum_eq_single a]
      · simp [hms_ha, C_a]
      · intro a' _ hne
        have hnot_m : ¬ MatchesSeq s (infoSeq T i h ++ [⟨h, a'⟩]) := by
          rw [matchesSeq_append, matchesSeq_cons]; rintro ⟨_, heq, _⟩; exact hne heq.symm
        have hch0 : ∑ h' ∈ infoChildrenAt T i h a', aggInfoUtil T i η oppSeq s h' = 0 :=
          sum_eq_zero fun h' hh' ↦ aggInfoUtil_eq_zero_of_not_matchesSeq _ _ _ _
            ((mem_infoChildrenAt.mp hh').2 ▸ hnot_m)
        simp [hnot_m, hch0]
      · intro hnot; exact False.elim (hnot (mem_univ a))
    have hVprod_ne : (∏ h' ∈ C_a, partV T i η oppSeq h') ≠ 0 :=
      prod_ne_zero_iff.mpr fun h' _ ↦ (partV_pos T i η oppSeq h').ne'
    have hAprod_ne : (∏ h'' ∈ U_a, (Fintype.card (Act i h'') : ℝ)) ≠ 0 :=
      prod_ne_zero_iff.mpr fun h'' _ ↦ (Nat.cast_pos.mpr Fintype.card_pos).ne'
    have hVh_ne : partV T i η oppSeq h ≠ 0 := (partV_pos T i η oppSeq h).ne'
    rw [hstep_h, partU_eq_prod_repaired hpr η oppSeq ho a, hchild_prod, hunused_prod,
      hagg_eq, exp_add]
    change (exp (directTermUtil T i η oppSeq (infoSeq T i h ++ [⟨h, a⟩])) *
        (∏ h' ∈ C_a, partV T i η oppSeq h') *
        (∏ h'' ∈ U_a, (Fintype.card (Act i h'') : ℝ)) / partV T i η oppSeq h) *
      (exp (∑ h' ∈ C_a, aggInfoUtil T i η oppSeq s h') / ∏ h' ∈ C_a, partV T i η oppSeq h') *
      (1 / ∏ h'' ∈ U_a, (Fintype.card (Act i h'') : ℝ)) = _
    field_simp [hVprod_ne, hAprod_ne, hVh_ne]

/-- Global telescoping identity: the product of top-down step probabilities over all `h : H i`
equals the exact MWU probability `exp(ū_i(s)) / ∑_{s'} exp(ū_i(s'))`. -/
theorem prod_efgStepDist_eq_mwu [Fintype ι] [DecidableEq ι] [∀ j h, Fintype (Act j h)]
    [∀ j h, Nonempty (Act j h)] {K : ℕ} {T : ExtensiveTree ι H Act} {i : ι} [Fintype (H i)]
    [DecidableEq (H i)] (hpr : T.PerfectRecall i) (η : ℝ)
    (oppSeq : Fin K → ∀ j, PureStrategy H Act j) (s : PureStrategy H Act i) :
    ∏ h : H i, efgStepDist T i η oppSeq s h (s h) =
      exp (aggRootUtil T i η oppSeq s) /
        ∑ s' : PureStrategy H Act i, exp (aggRootUtil T i η oppSeq s') := by
  classical
  let R := rootInfoSets T i
  let NonOcc : Finset (H i) := univ \ occurringInfoSets T i
  have hpart : (univ : Finset (H i)) = occurringInfoSets T i ∪ NonOcc := by
    rw [Finset.union_sdiff_of_subset (subset_univ _)]
  have hsplit : ∏ h : H i, efgStepDist T i η oppSeq s h (s h) =
      (∏ r ∈ R, ∏ x ∈ infoSubtree T i r, efgStepDist T i η oppSeq s x (s x)) *
        (∏ h ∈ NonOcc, efgStepDist T i η oppSeq s h (s h)) := by
    conv_lhs =>
      rw [hpart, prod_union disjoint_sdiff]
      arg 1
      rw [occurringInfoSets_eq_biUnion_rootInfoSets hpr,
        prod_biUnion infoSubtree_roots_pairwiseDisjoint]
  rw [hsplit]
  have hroots : ∏ r ∈ R, ∏ x ∈ infoSubtree T i r, efgStepDist T i η oppSeq s x (s x) =
      exp (∑ r ∈ R, aggInfoUtil T i η oppSeq s r) / ∏ r ∈ R, partV T i η oppSeq r := by
    rw [exp_sum, ← prod_div_distrib]
    refine prod_congr rfl fun r hr ↦ ?_
    obtain ⟨ho, hseq⟩ := mem_rootInfoSets.mp hr
    exact prod_efgStepDist_subtree_eq hpr η oppSeq s _ r rfl ho (hseq ▸ matchesSeq_nil s)
  have hnonocc : ∏ h ∈ NonOcc, efgStepDist T i η oppSeq s h (s h) =
      1 / ∏ h ∈ NonOcc, (Fintype.card (Act i h) : ℝ) := by
    rw [one_div, ← prod_inv_distrib]
    refine prod_congr rfl fun h hh ↦ ?_
    have hnot : ¬ T.OccursInfoSet i h := fun ho ↦
      (mem_sdiff.mp hh).2 (mem_occurringInfoSets.mpr ho)
    simp [efgStepDist, hnot, one_div]
  have hR_ne : (∏ r ∈ R, partV T i η oppSeq r) ≠ 0 :=
    prod_ne_zero_iff.mpr fun r _ ↦ (partV_pos T i η oppSeq r).ne'
  have hNO_ne : (∏ h ∈ NonOcc, (Fintype.card (Act i h) : ℝ)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun h _ ↦ (Nat.cast_pos.mpr Fintype.card_pos).ne'
  have hexp_ne : exp (directTermUtil T i η oppSeq []) ≠ 0 := (exp_pos _).ne'
  rw [hroots, hnonocc, aggRootUtil_eq_sum_roots hpr, exp_add, rootPartition_eq_prod hpr]
  change (exp (∑ r ∈ R, aggInfoUtil T i η oppSeq s r) / ∏ r ∈ R, partV T i η oppSeq r) *
    (1 / ∏ h ∈ NonOcc, (Fintype.card (Act i h) : ℝ)) =
    exp (directTermUtil T i η oppSeq []) * exp (∑ r ∈ R, aggInfoUtil T i η oppSeq s r) /
      (exp (directTermUtil T i η oppSeq []) * (∏ r ∈ R, partV T i η oppSeq r) *
        ∏ h ∈ NonOcc, (Fintype.card (Act i h) : ℝ))
  field_simp [hR_ne, hNO_ne, hexp_ne]

/-- A list of information sets is topologically ordered if it has no duplicates and every element
appears after all of its own ancestors along `infoSeq T i h`. -/
def IsTopoList [DecidableEq ι] (T : ExtensiveTree ι H Act) (i : ι) : List (H i) → Prop
  | [] => True
  | h :: rest => h ∉ rest ∧ (∀ c ∈ infoSeq T i h, c.1 ∉ h :: rest) ∧ IsTopoList T i rest

/-- Canonical topological ordering of `H i`, obtained by sorting `Finset.univ.toList` by
non-decreasing depth `(infoSeq T i h).length`. -/
noncomputable def efgTopoOrder [DecidableEq ι] (T : ExtensiveTree ι H Act) (i : ι)
    [Fintype (H i)] : List (H i) :=
  (Finset.univ : Finset (H i)).toList.mergeSort
    (fun h₁ h₂ ↦ decide ((infoSeq T i h₁).length ≤ (infoSeq T i h₂).length))

theorem efgTopoOrder_perm [DecidableEq ι] (T : ExtensiveTree ι H Act) (i : ι) [Fintype (H i)] :
    (efgTopoOrder T i).Perm (Finset.univ : Finset (H i)).toList :=
  List.mergeSort_perm _ _

theorem efgTopoOrder_nodup [DecidableEq ι] (T : ExtensiveTree ι H Act) (i : ι) [Fintype (H i)] :
    (efgTopoOrder T i).Nodup :=
  (efgTopoOrder_perm T i).nodup_iff.mpr (Finset.nodup_toList _)

theorem mem_efgTopoOrder [DecidableEq ι] (T : ExtensiveTree ι H Act) (i : ι) [Fintype (H i)]
    (h : H i) : h ∈ efgTopoOrder T i :=
  (efgTopoOrder_perm T i).mem_iff.mpr (Finset.mem_toList.mpr (mem_univ h))

private theorem infoSeq_length_lt_of_mem [DecidableEq ι]
    {T : ExtensiveTree ι H Act} {i : ι} (hpr : T.PerfectRecall i)
    {h : H i} {c : Choice H Act i} (hc : c ∈ infoSeq T i h) :
    (infoSeq T i c.1).length < (infoSeq T i h).length := by
  have ho : T.OccursInfoSet i h := by
    by_contra hnot
    rw [infoSeq_of_not_occurs hnot] at hc
    simp at hc
  obtain ⟨v, hv⟩ := ho
  have hseq_v := node_playerSeq_eq_infoSeq hpr hv
  rw [← hseq_v] at hc
  obtain ⟨u, tail, hu, hsplit⟩ := node_playerSeq_exists_node_split v hc
  have hlen := congrArg List.length (hseq_v.symm.trans hsplit)
  rw [node_playerSeq_eq_infoSeq hpr hu] at hlen
  simp only [List.length_append, List.length_cons] at hlen
  omega

private theorem isTopoList_of_pairwise_length [DecidableEq ι]
    {T : ExtensiveTree ι H Act} {i : ι} (hpr : T.PerfectRecall i) :
    ∀ l : List (H i), l.Nodup →
      l.Pairwise (fun h₁ h₂ ↦ (infoSeq T i h₁).length ≤ (infoSeq T i h₂).length) →
      IsTopoList T i l
  | [], _, _ => trivial
  | h :: rest, hnd, hpw => by
      rw [List.nodup_cons] at hnd
      rw [List.pairwise_cons] at hpw
      refine ⟨hnd.1, fun c hc hmem ↦ ?_, isTopoList_of_pairwise_length hpr rest hnd.2 hpw.2⟩
      have hlt := infoSeq_length_lt_of_mem hpr hc
      rcases List.mem_cons.mp hmem with heq | hrest
      · rw [heq] at hlt; exact lt_irrefl _ hlt
      · exact not_le_of_gt hlt (hpw.1 c.1 hrest)

theorem efgTopoOrder_isTopoList [DecidableEq ι]
    {T : ExtensiveTree ι H Act} {i : ι} [Fintype (H i)] (hpr : T.PerfectRecall i) :
    IsTopoList T i (efgTopoOrder T i) := by
  refine isTopoList_of_pairwise_length hpr _ (efgTopoOrder_nodup T i) ?_
  simpa only [efgTopoOrder] using List.pairwise_mergeSort'
    (r := fun h₁ h₂ : H i ↦ (infoSeq T i h₁).length ≤ (infoSeq T i h₂).length)
    (Finset.univ : Finset (H i)).toList

/-- Sequential top-down `PMF` sampler visiting information sets in list order `l`, updating the
accumulated strategy `acc` one information set at a time (`lem:efg-sample`). -/
noncomputable def efgTopDownGo [Fintype ι] [DecidableEq ι] [∀ j h, Fintype (Act j h)]
    [∀ j h, Nonempty (Act j h)] {K : ℕ} (T : ExtensiveTree ι H Act) (i : ι) [Fintype (H i)]
    [DecidableEq (H i)] (η : ℝ) (oppSeq : Fin K → ∀ j, PureStrategy H Act j) :
    List (H i) → PureStrategy H Act i → PMF (PureStrategy H Act i)
  | [], acc => PMF.pure acc
  | h :: rest, acc =>
      (efgStepPMF T i η oppSeq acc h).bind fun a ↦
        efgTopDownGo T i η oppSeq rest (update acc h a)

theorem efgTopDownGo_toReal [Fintype ι] [DecidableEq ι] [∀ j h, Fintype (Act j h)]
    [∀ j h, Nonempty (Act j h)] {K : ℕ} (T : ExtensiveTree ι H Act) (i : ι) [Fintype (H i)]
    [DecidableEq (H i)] (η : ℝ) (oppSeq : Fin K → ∀ j, PureStrategy H Act j) :
    ∀ (l : List (H i)) (_hl : IsTopoList T i l) (acc s : PureStrategy H Act i),
      (efgTopDownGo T i η oppSeq l acc s).toReal =
        @ite _ (∀ h ∉ l, acc h = s h) (Classical.propDecidable _)
          (∏ h ∈ l.toFinset, efgStepDist T i η oppSeq s h (s h)) 0
  | [], _, acc, s => by
      classical
      simp only [efgTopDownGo, PMF.pure_apply, List.not_mem_nil, List.toFinset_nil, prod_empty]
      by_cases heq : s = acc
      · subst heq; simp
      · have hne : ¬ ∀ h : H i, ¬ False → acc h = s h :=
          fun hall ↦ heq (funext fun h ↦ (hall h id).symm)
        rw [ite_eq_right heq, ite_eq_right hne, ENNReal.toReal_zero]
  | h :: rest, ⟨hh_not, hanc, hrest⟩, acc, s => by
      classical
      rw [efgTopDownGo, PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun a _ ↦
        ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
      have hterm : ∀ a : Act i h,
          (efgStepPMF T i η oppSeq acc h a *
            efgTopDownGo T i η oppSeq rest (update acc h a) s).toReal =
          if a = s h ∧ ∀ x ∉ h :: rest, acc x = s x then
            efgStepDist T i η oppSeq s h (s h) *
              ∏ x ∈ rest.toFinset, efgStepDist T i η oppSeq s x (s x)
          else 0 := fun a ↦ by
        rw [ENNReal.toReal_mul, efgStepPMF, pmfOfProb_toReal,
          efgTopDownGo_toReal T i η oppSeq rest hrest (update acc h a) s]
        have hcond : (∀ x ∉ rest, update acc h a x = s x) ↔
            (a = s h ∧ ∀ x ∉ h :: rest, acc x = s x) := by
          constructor
          · intro hall
            refine ⟨by simpa [update_self] using hall h hh_not, fun x hx ↦ ?_⟩
            have hne : x ≠ h := fun heq ↦ hx (heq ▸ List.mem_cons_self)
            simpa [update_of_ne hne] using hall x (fun hr ↦ hx (List.mem_cons_of_mem _ hr))
          · rintro ⟨rfl, hall⟩ x hxr
            by_cases hxh : x = h
            · subst hxh; simp
            · rw [update_of_ne hxh]; exact hall x (by simp [hxh, hxr])
        by_cases hc : a = s h ∧ ∀ x ∉ h :: rest, acc x = s x
        · rcases hc with ⟨rfl, hall⟩
          have hstep_eq : efgStepDist T i η oppSeq acc h (s h) =
              efgStepDist T i η oppSeq s h (s h) :=
            congrFun (efgStepDist_congr T i η oppSeq fun c hcm ↦ hall c.1 (hanc c hcm)) (s h)
          rw [ite_eq_left (hcond.mpr ⟨rfl, hall⟩), ite_eq_left ⟨rfl, hall⟩, hstep_eq]
        · rw [ite_eq_right (fun h' ↦ hc (hcond.mp h')), ite_eq_right hc, mul_zero]
      simp_rw [hterm]
      by_cases hall : ∀ x ∉ h :: rest, acc x = s x
      · rw [ite_eq_left hall]
        have hif : ∀ a : Act i h,
            (if a = s h ∧ ∀ x ∉ h :: rest, acc x = s x then
              efgStepDist T i η oppSeq s h (s h) *
                ∏ x ∈ rest.toFinset, efgStepDist T i η oppSeq s x (s x) else 0) =
            if a = s h then
              efgStepDist T i η oppSeq s h (s h) *
                ∏ x ∈ rest.toFinset, efgStepDist T i η oppSeq s x (s x) else 0 :=
          fun a ↦ if_congr (and_iff_left hall) rfl rfl
        simp_rw [hif]
        simp only [sum_ite_eq', mem_univ, ↓reduceIte]
        rw [List.toFinset_cons, prod_insert (by simp [hh_not])]
      · rw [ite_eq_right hall]
        exact sum_eq_zero fun a _ ↦ ite_eq_right fun h' ↦ hall h'.2

/-- Sequential top-down EFG-MWU sampler along a topological ordering `ord` (`lem:efg-sample`). -/
noncomputable def efgTopDownSample [Fintype ι] [DecidableEq ι] [∀ j h, Fintype (Act j h)]
    [∀ j h, Nonempty (Act j h)] {K : ℕ} (T : ExtensiveTree ι H Act) (i : ι) [Fintype (H i)]
    [DecidableEq (H i)] (η : ℝ) (oppSeq : Fin K → ∀ j, PureStrategy H Act j)
    (ord : List (H i)) : PMF (PureStrategy H Act i) :=
  efgTopDownGo T i η oppSeq ord (fun h ↦ Classical.arbitrary (Act i h))

/-- **Lemma `lem:efg-sample` (`arXiv:2310.19647`, Appendix B.2, `main.tex:1463–1474`)**:
sampling actions sequentially top-down along any topological ordering `ord` covering `H i` using the
partition-function rule `U_i(h.a) / V_i(h)` (and `1 / |A_h|` at unreachable information sets)
produces the exact MWU distribution `p(s_i) ∝ exp(η ∑_{t < K} u_i(s_i, s_{-i, t}))`. -/
theorem efgTopDownSample_toReal [Fintype ι] [DecidableEq ι] [∀ j h, Fintype (Act j h)]
    [∀ j h, Nonempty (Act j h)] {K : ℕ} {T : ExtensiveTree ι H Act} {i : ι} [Fintype (H i)]
    [DecidableEq (H i)] (hpr : T.PerfectRecall i) (η : ℝ)
    (oppSeq : Fin K → ∀ j, PureStrategy H Act j) {ord : List (H i)}
    (htopo : IsTopoList T i ord) (hcov : ∀ h : H i, h ∈ ord) (s : PureStrategy H Act i) :
    (efgTopDownSample T i η oppSeq ord s).toReal =
      exp (aggRootUtil T i η oppSeq s) /
        ∑ s' : PureStrategy H Act i, exp (aggRootUtil T i η oppSeq s') := by
  classical
  rw [efgTopDownSample, efgTopDownGo_toReal T i η oppSeq ord htopo]
  have hvac : ∀ h ∉ ord, Classical.arbitrary (Act i h) = s h := fun h hn ↦
    False.elim (hn (hcov h))
  have hfin : ord.toFinset = (univ : Finset (H i)) := by ext h; simp [hcov h]
  rw [ite_eq_left hvac, hfin]
  exact prod_efgStepDist_eq_mwu hpr η oppSeq s

end TopDownSampling

/-! ### Lemma `lem:efg-mwu`: Polynomial-Time `TimeM ℕ` Implementation of MWU for EFGs -/

section EFGMWUTimed

variable {ι : Type*} {H : ι → Type*} {Act : ∀ i, H i → Type}

/-- `TimeM ℕ`-instrumented sequential top-down pass along `l`: at each information set `h`, ticks
`Fintype.card (Act i h)` to sample from the precomputed `U_i(h.a) / V_i(h)` distribution. -/
noncomputable def efgTopDownTimedGo [Fintype ι] [DecidableEq ι] [∀ j h, Fintype (Act j h)]
    [∀ j h, Nonempty (Act j h)] {K : ℕ} (T : ExtensiveTree ι H Act) (i : ι) [Fintype (H i)]
    [DecidableEq (H i)] (η : ℝ) (oppSeq : Fin K → ∀ j, PureStrategy H Act j) :
    List (H i) → PureStrategy H Act i → PMF (TimeM ℕ (PureStrategy H Act i))
  | [], acc => PMF.pure (pure acc)
  | h :: rest, acc =>
      (efgStepPMF T i η oppSeq acc h).bind fun a ↦
        (efgTopDownTimedGo T i η oppSeq rest (update acc h a)).map fun tm ↦ do
          TimeM.tick (Fintype.card (Act i h))
          tm

theorem efgTopDownTimedGo_map_ret [Fintype ι] [DecidableEq ι] [∀ j h, Fintype (Act j h)]
    [∀ j h, Nonempty (Act j h)] {K : ℕ} (T : ExtensiveTree ι H Act) (i : ι) [Fintype (H i)]
    [DecidableEq (H i)] (η : ℝ) (oppSeq : Fin K → ∀ j, PureStrategy H Act j) :
    ∀ (l : List (H i)) (acc : PureStrategy H Act i),
      (efgTopDownTimedGo T i η oppSeq l acc).map TimeM.ret =
        efgTopDownGo T i η oppSeq l acc
  | [], acc => by simp [efgTopDownTimedGo, efgTopDownGo]
  | h :: rest, acc => by
      simp only [efgTopDownTimedGo, efgTopDownGo, PMF.map_bind, PMF.map_comp]
      refine congrArg (PMF.bind _) (funext fun a ↦ ?_)
      have hret : TimeM.ret ∘ (fun tm : TimeM ℕ (PureStrategy H Act i) ↦ do
            TimeM.tick (Fintype.card (Act i h)); tm) = TimeM.ret := by
        funext tm; simp
      rw [hret, efgTopDownTimedGo_map_ret]

theorem efgTopDownTimedGo_support_time [Fintype ι] [DecidableEq ι] [∀ j h, Fintype (Act j h)]
    [∀ j h, Nonempty (Act j h)] {K : ℕ} (T : ExtensiveTree ι H Act) (i : ι) [Fintype (H i)]
    [DecidableEq (H i)] (η : ℝ) (oppSeq : Fin K → ∀ j, PureStrategy H Act j) :
    ∀ (l : List (H i)) (acc : PureStrategy H Act i) (tm : TimeM ℕ (PureStrategy H Act i)),
      tm ∈ (efgTopDownTimedGo T i η oppSeq l acc).support →
      tm.time = (l.map fun h ↦ Fintype.card (Act i h)).sum
  | [], acc, tm, htm => by
      simp only [efgTopDownTimedGo, PMF.support_pure, Set.mem_singleton_iff] at htm
      subst htm; simp
  | h :: rest, acc, tm, htm => by
      simp only [efgTopDownTimedGo, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at htm
      obtain ⟨a, _, tm', htm', rfl⟩ := htm
      have ih := efgTopDownTimedGo_support_time T i η oppSeq rest (update acc h a) tm' htm'
      simp [ih]

/-- `TimeM ℕ`-instrumented EFG-MWU sampler (`lem:efg-mwu`):
1. Bottom-up DP computing `Λ_i(h.a)`, `U_i(h.a)`, and `V_i(h)` across all `Φ` information sets and
   `n` actions per information set from `K` opponent profiles: charges `K * Φ * n + Φ * Φ * n`.
2. Top-down sampling along `efgTopoOrder T i`: charges `∑ h, |A_h| = Φ * n`. -/
noncomputable def efgMWUSampleTimed {m Φ n K : ℕ} (hn : 0 < n)
    (T : ExtensiveTree (Fin m) (fun _ ↦ Fin Φ) (fun _ _ ↦ Fin n)) (i : Fin m)
    (η : ℝ) (oppSeq : Fin K → ∀ j : Fin m, PureStrategy (fun _ ↦ Fin Φ) (fun _ _ ↦ Fin n) j) :
    PMF (TimeM ℕ (PureStrategy (fun _ ↦ Fin Φ) (fun _ _ ↦ Fin n) i)) :=
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  (efgTopDownTimedGo T i η oppSeq (efgTopoOrder T i) (fun _ ↦ ⟨0, hn⟩)).map fun tm ↦ do
    TimeM.tick (K * Φ * n + Φ * Φ * n)
    tm

theorem efgMWUSampleTimed_map_ret {m Φ n K : ℕ} (hn : 0 < n)
    (T : ExtensiveTree (Fin m) (fun _ ↦ Fin Φ) (fun _ _ ↦ Fin n)) (i : Fin m)
    (η : ℝ) (oppSeq : Fin K → ∀ j : Fin m, PureStrategy (fun _ ↦ Fin Φ) (fun _ _ ↦ Fin n) j) :
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    (efgMWUSampleTimed hn T i η oppSeq).map TimeM.ret =
      efgTopDownGo T i η oppSeq (efgTopoOrder T i) (fun _ ↦ ⟨0, hn⟩) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  unfold efgMWUSampleTimed
  rw [PMF.map_comp]
  have hret : TimeM.ret ∘ (fun tm : TimeM ℕ (PureStrategy (fun _ ↦ Fin Φ) (fun _ _ ↦ Fin n) i) ↦
        do TimeM.tick (K * Φ * n + Φ * Φ * n); tm) = TimeM.ret := by
    funext tm; simp
  rw [hret, efgTopDownTimedGo_map_ret]

theorem efgMWUSampleTimed_support_time {m Φ n K : ℕ} (hn : 0 < n)
    (T : ExtensiveTree (Fin m) (fun _ ↦ Fin Φ) (fun _ _ ↦ Fin n)) (i : Fin m)
    (η : ℝ) (oppSeq : Fin K → ∀ j : Fin m, PureStrategy (fun _ ↦ Fin Φ) (fun _ _ ↦ Fin n) j)
    {tm : TimeM ℕ (PureStrategy (fun _ ↦ Fin Φ) (fun _ _ ↦ Fin n) i)}
    (htm : tm ∈ (efgMWUSampleTimed hn T i η oppSeq).support) :
    tm.time = K * Φ * n + Φ * Φ * n + Φ * n := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simp only [efgMWUSampleTimed, PMF.mem_support_map_iff] at htm
  obtain ⟨tm', htm', rfl⟩ := htm
  have ht := efgTopDownTimedGo_support_time T i η oppSeq (efgTopoOrder T i) _ tm' htm'
  have hlen : (efgTopoOrder T i).length = Φ := by
    rw [(efgTopoOrder_perm T i).length_eq, Finset.length_toList, Finset.card_univ, Fintype.card_fin]
  have hsum : ((efgTopoOrder T i).map fun _ : Fin Φ ↦ Fintype.card (Fin n)).sum = Φ * n := by
    simp [hlen]
  simp only [TimeM.time_bind, TimeM.time_tick, ht, hsum]

theorem efgMWUSampleTimed_map_ret_toReal {m Φ n K : ℕ} (hn : 0 < n)
    (T : ExtensiveTree (Fin m) (fun _ ↦ Fin Φ) (fun _ _ ↦ Fin n)) (i : Fin m)
    (hpr : T.PerfectRecall i) (η : ℝ)
    (oppSeq : Fin K → ∀ j : Fin m, PureStrategy (fun _ ↦ Fin Φ) (fun _ _ ↦ Fin n) j)
    (s : PureStrategy (fun _ ↦ Fin Φ) (fun _ _ ↦ Fin n) i) :
    ((efgMWUSampleTimed hn T i η oppSeq).map TimeM.ret s).toReal =
      exp (aggRootUtil T i η oppSeq s) /
        ∑ s' : PureStrategy (fun _ ↦ Fin Φ) (fun _ _ ↦ Fin n) i,
          exp (aggRootUtil T i η oppSeq s') := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [efgMWUSampleTimed_map_ret hn T i η oppSeq,
    efgTopDownGo_toReal T i η oppSeq _ (efgTopoOrder_isTopoList hpr)]
  have hvac : ∀ h ∉ efgTopoOrder T i, (⟨0, hn⟩ : Fin n) = s h := fun h hn' ↦
    False.elim (hn' (mem_efgTopoOrder T i h))
  have hfin : (efgTopoOrder T i).toFinset = (univ : Finset (Fin Φ)) := by
    ext h; simp [mem_efgTopoOrder T i h]
  rw [ite_eq_left hvac, hfin]
  exact prod_efgStepDist_eq_mwu hpr η oppSeq s

/-- **Lemma `lem:efg-mwu` (`arXiv:2310.19647`, Section 4.4, `main.tex:854–860`)**:
given `K` opponent strategy profiles and step size `η`, there is a randomized `TimeM ℕ` algorithm
running in polynomial time `K * Φ * n + Φ^2 * n + Φ * n` whose output distribution is the exact
MWU distribution `p(s_i) = exp(η ∑_{t < K} u_i(s_i, s_{-i, t})) / Z`. -/
theorem exists_efg_mwu_polytime_sampler {m Φ n K : ℕ} (hn : 0 < n)
    (T : ExtensiveTree (Fin m) (fun _ ↦ Fin Φ) (fun _ _ ↦ Fin n)) (i : Fin m)
    (hpr : T.PerfectRecall i) (η : ℝ)
    (oppSeq : Fin K → ∀ j : Fin m, PureStrategy (fun _ ↦ Fin Φ) (fun _ _ ↦ Fin n) j) :
    ∃ alg : PMF (TimeM ℕ (PureStrategy (fun _ ↦ Fin Φ) (fun _ _ ↦ Fin n) i)),
      (∀ tm ∈ alg.support, tm.time = K * Φ * n + Φ * Φ * n + Φ * n) ∧
      ∀ s : PureStrategy (fun _ ↦ Fin Φ) (fun _ _ ↦ Fin n) i,
        ((alg.map TimeM.ret) s).toReal =
          exp (aggRootUtil T i η oppSeq s) /
            ∑ s' : PureStrategy (fun _ ↦ Fin Φ) (fun _ _ ↦ Fin n) i,
              exp (aggRootUtil T i η oppSeq s') :=
  ⟨efgMWUSampleTimed hn T i η oppSeq,
    fun _ htm ↦ efgMWUSampleTimed_support_time hn T i η oppSeq htm,
    efgMWUSampleTimed_map_ret_toReal hn T i hpr η oppSeq⟩

end EFGMWUTimed

/-! ### Corollary 5 (`cor:efg`): PTAS for Approximate NFCE in Extensive-Form Games -/

section EFGPTAS

/-- Sequence `k` independent `PMF (TimeM ℕ α)` draws into a `PMF (TimeM ℕ (Fin k → α))`,
summing their step counts without requiring `Finite (TimeM ℕ α)`. -/
private noncomputable def piTimeMFin {α : Type*} :
    ∀ {k : ℕ}, (Fin k → PMF (TimeM ℕ α)) → PMF (TimeM ℕ (Fin k → α))
  | 0, _ => PMF.pure (pure Fin.elim0)
  | k + 1, fs =>
      (fs 0).bind fun tm0 ↦
        (piTimeMFin fun j : Fin k ↦ fs j.succ).map fun tmRest ↦ do
          let x0 ← tm0
          let xs ← tmRest
          pure (Fin.cons (α := fun _ ↦ α) x0 xs)

private theorem piTimeMFin_map_ret {α : Type*} [Finite α] :
    ∀ {k : ℕ} (fs : Fin k → PMF (TimeM ℕ α)),
      (piTimeMFin fs).map TimeM.ret = Cslib.Probability.PMF.pi fun i ↦ (fs i).map TimeM.ret
  | 0, fs => by
      ext g
      have hg : g = Fin.elim0 := funext fun i ↦ Fin.elim0 i
      subst hg
      simp [piTimeMFin, Cslib.Probability.PMF.pi_apply]
  | k + 1, fs => by
      classical
      have ih := piTimeMFin_map_ret (fun j : Fin k ↦ fs j.succ)
      ext g
      rw [piTimeMFin, PMF.map_bind, PMF.bind_apply, Cslib.Probability.PMF.pi_apply,
        Fin.prod_univ_succ]
      have hmap : ∀ tm0 : TimeM ℕ α,
          ((piTimeMFin fun j : Fin k ↦ fs j.succ).map fun tmRest ↦ do
              let x0 ← tm0; let xs ← tmRest; pure (Fin.cons (α := fun _ ↦ α) x0 xs)).map TimeM.ret =
            (Cslib.Probability.PMF.pi fun j : Fin k ↦ (fs j.succ).map TimeM.ret).map
              (fun xs : Fin k → α ↦ Fin.cons (α := fun _ ↦ α) tm0.ret xs) := fun tm0 ↦ by
        rw [← ih, PMF.map_comp, PMF.map_comp]
        congr 1
      simp_rw [hmap]
      have hcons : ∀ x0 : α,
          ((Cslib.Probability.PMF.pi fun j : Fin k ↦ (fs j.succ).map TimeM.ret).map
            (fun xs : Fin k → α ↦ Fin.cons (α := fun _ ↦ α) x0 xs)) g =
          if g 0 = x0 then
            ∏ j : Fin k, (fs j.succ).map TimeM.ret (g j.succ)
          else 0 := fun x0 ↦ by
        rw [PMF.map_apply]
        by_cases h0 : g 0 = x0
        · rw [ite_eq_left h0, tsum_eq_single (fun j : Fin k ↦ g j.succ)]
          · rw [ite_eq_left (by funext i; cases i using Fin.cases with
                | zero => exact h0 | succ j => rfl), Cslib.Probability.PMF.pi_apply]
          · intro y hy
            rw [ite_eq_right fun heq ↦ hy (funext fun j ↦ by
              simpa using (congrFun heq j.succ).symm)]
        · rw [ite_eq_right h0, tsum_eq_zero_iff]
          intro y
          rw [ite_eq_right fun heq ↦ h0 (by simpa using congrFun heq 0)]
      simp_rw [hcons]
      have htsum : (∑' tm0 : TimeM ℕ α,
            fs 0 tm0 * (if g 0 = tm0.ret then
              ∏ j : Fin k, (fs j.succ).map TimeM.ret (g j.succ) else 0)) =
          (∑' tm0 : TimeM ℕ α, if g 0 = tm0.ret then fs 0 tm0 else 0) *
            ∏ j : Fin k, (fs j.succ).map TimeM.ret (g j.succ) := by
        rw [← ENNReal.tsum_mul_right]
        congr 1; funext tm0
        by_cases h0 : g 0 = tm0.ret <;> simp [h0]
      rw [htsum, PMF.map_apply]

private theorem piTimeMFin_support_time_le {α : Type*} {B : ℕ} :
    ∀ {k : ℕ} (fs : Fin k → PMF (TimeM ℕ α)),
      (∀ i tm, tm ∈ (fs i).support → tm.time ≤ B) →
      ∀ tm ∈ (piTimeMFin fs).support, tm.time ≤ k * B
  | 0, _, _, tm, htm => by
      simp only [piTimeMFin, PMF.support_pure, Set.mem_singleton_iff] at htm
      subst htm; simp
  | k + 1, fs, hB, tm, htm => by
      simp only [piTimeMFin, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at htm
      obtain ⟨tm0, htm0, tmRest, hRest, rfl⟩ := htm
      have h0 := hB 0 tm0 htm0
      have hr := piTimeMFin_support_time_le (fun j : Fin k ↦ fs j.succ)
        (fun j ↦ hB j.succ) tmRest hRest
      simp only [TimeM.time_bind, TimeM.time_pure, add_zero]
      have : (k + 1) * B = B + k * B := by ring
      omega

/-- Empirical reward history induced by the first `t` rounds of sampled strategy profiles. -/
noncomputable def efgEstHistUpTo {m Φ n K : ℕ}
    (T : ExtensiveTree (Fin m) (fun _ ↦ Fin Φ) (fun _ _ ↦ Fin n))
    (sHist : ℕ → Fin K → ∀ i : Fin m, PureStrategy (fun _ ↦ Fin Φ) (fun _ _ ↦ Fin n) i)
    (t : ℕ) :
    ℕ → ∀ i : Fin m, PureStrategy (fun _ ↦ Fin Φ) (fun _ _ ↦ Fin n) i → ℝ :=
  fun s ↦ if s < t then estReward (efgToNormalFormGame T) (sHist s) else 0

private theorem efgEstHistUpTo_zero {m Φ n K : ℕ}
    (T : ExtensiveTree (Fin m) (fun _ ↦ Fin Φ) (fun _ _ ↦ Fin n))
    (sHist : ℕ → Fin K → ∀ i : Fin m, PureStrategy (fun _ ↦ Fin Φ) (fun _ _ ↦ Fin n) i) :
    efgEstHistUpTo T sHist 0 = fun _ _ _ ↦ 0 := by
  funext s i a; simp [efgEstHistUpTo]

private theorem efgEstHistUpTo_update {m Φ n K : ℕ}
    (T : ExtensiveTree (Fin m) (fun _ ↦ Fin Φ) (fun _ _ ↦ Fin n))
    (sHist : ℕ → Fin K → ∀ i : Fin m, PureStrategy (fun _ ↦ Fin Φ) (fun _ _ ↦ Fin n) i)
    (t : ℕ) (samples : Fin K → ∀ i : Fin m, PureStrategy (fun _ ↦ Fin Φ) (fun _ _ ↦ Fin n) i) :
    efgEstHistUpTo T (update sHist t samples) (t + 1) =
      update (efgEstHistUpTo T sHist t) t (estReward (efgToNormalFormGame T) samples) := by
  funext s
  by_cases hst : s = t
  · subst hst; simp [efgEstHistUpTo, update_self]
  · have hlt : (s < t + 1) ↔ (s < t) := by omega
    simp [efgEstHistUpTo, update_of_ne hst, hlt]

/-- Flatten opponent profiles across `numRounds` rounds starting at `base` (each with `K`
samples) into a single `Fin (numRounds * K)`-indexed family. -/
def efgFlatOpp {m Φ n K : ℕ} (hK : 0 < K)
    (sHist : ℕ → Fin K → ∀ i : Fin m, PureStrategy (fun _ ↦ Fin Φ) (fun _ _ ↦ Fin n) i)
    (base numRounds : ℕ) :
    Fin (numRounds * K) → ∀ i : Fin m, PureStrategy (fun _ ↦ Fin Φ) (fun _ _ ↦ Fin n) i :=
  fun idx ↦ sHist (base + idx.1 / K) ⟨idx.1 % K, Nat.mod_lt idx.1 hK⟩

private theorem aggRootUtil_efgFlatOpp_eq {m Φ n K : ℕ} (hK : 0 < K)
    {T : ExtensiveTree (Fin m) (fun _ ↦ Fin Φ) (fun _ _ ↦ Fin n)} (hbd : IsUnitBoundedEFG T)
    (sHist : ℕ → Fin K → ∀ i : Fin m, PureStrategy (fun _ ↦ Fin Φ) (fun _ _ ↦ Fin n) i)
    {t base metaLen h : ℕ} (hle : base + h * metaLen ≤ t) (η : ℝ) (i : Fin m)
    (s : PureStrategy (fun _ ↦ Fin Φ) (fun _ _ ↦ Fin n) i) :
    aggRootUtil T i (η / K) (efgFlatOpp hK sHist base (h * metaLen)) s =
      η * ∑ τ ∈ range h,
        blockAggReward (fun r ↦ clampUnit (efgEstHistUpTo T sHist t) r i) base metaLen τ s := by
  have hG : (efgToNormalFormGame T).IsUnitBounded := efgToNormalFormGame_isUnitBounded hbd
  have hr_eq : ∀ d < h * metaLen,
      clampUnit (efgEstHistUpTo T sHist t) (base + d) i s =
        (∑ j : Fin K, T.evalPure (update (sHist (base + d) j) i s) i) / K := fun d hd ↦ by
    have hdt : base + d < t := by omega
    have hmem := estReward_mem_Icc hG (sHist (base + d)) i s
    have hcl := clampUnit_eq_of_mem_Icc (r := efgEstHistUpTo T sHist t) (t := base + d)
      (i := i) (a := s) (by simpa [efgEstHistUpTo, hdt] using hmem)
    rw [hcl, efgEstHistUpTo, ite_eq_left hdt, estReward_eq]
    simp only [efgToNormalFormGame_utility]
  have hsum_block : ∑ τ ∈ range h,
      blockAggReward (fun r ↦ clampUnit (efgEstHistUpTo T sHist t) r i) base metaLen τ s =
      ∑ d ∈ range (h * metaLen),
        (∑ j : Fin K, T.evalPure (update (sHist (base + d) j) i s) i) / K := by
    have hdouble : ∀ a b (f : ℕ → ℝ),
        ∑ τ ∈ range a, ∑ u ∈ range b, f (τ * b + u) = ∑ d ∈ range (a * b), f d := by
      intro a b f
      induction a with
      | zero => simp
      | succ a ih => rw [Nat.succ_mul, sum_range_succ, sum_range_add, ih]
    calc ∑ τ ∈ range h,
            blockAggReward (fun r ↦ clampUnit (efgEstHistUpTo T sHist t) r i) base metaLen τ s
        = ∑ τ ∈ range h, ∑ u ∈ range metaLen,
            clampUnit (efgEstHistUpTo T sHist t) (base + (τ * metaLen + u)) i s := by
          refine sum_congr rfl fun τ _ ↦ ?_
          rw [blockAggReward_eq]
          exact sum_congr rfl fun u _ ↦ by rw [add_assoc]
      _ = ∑ d ∈ range (h * metaLen), clampUnit (efgEstHistUpTo T sHist t) (base + d) i s :=
          hdouble h metaLen (fun d ↦ clampUnit (efgEstHistUpTo T sHist t) (base + d) i s)
      _ = ∑ d ∈ range (h * metaLen),
            (∑ j : Fin K, T.evalPure (update (sHist (base + d) j) i s) i) / K :=
          sum_congr rfl fun d hd ↦ hr_eq d (mem_range.mp hd)
  rw [hsum_block, ← sum_div, mul_div_assoc', ← div_mul_eq_mul_div, aggRootUtil_eq_mul_sum]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range]
  have heq : (∑ idx : Fin (h * metaLen * K),
        T.evalPure (update (efgFlatOpp hK sHist base (h * metaLen) idx) i s) i) =
      ∑ p : Fin (h * metaLen) × Fin K,
        T.evalPure (update (sHist (base + p.1.1) p.2) i s) i :=
    Fintype.sum_equiv finProdFinEquiv.symm _ _ fun idx ↦ by
      simp only [efgFlatOpp, finProdFinEquiv_symm_apply]; congr 3
  rw [heq, Fintype.sum_prod_type]

/-- Sample one strategy for player `i` at round `t` of Multi-scale MWU using `efgMWUSampleTimed` on
a uniformly chosen thread `k : Fin (2 ^ S)`. -/
noncomputable def efgMultiScalePlayerTimed {m Φ n K : ℕ} (hn : 0 < n) (hK : 0 < K)
    (T : ExtensiveTree (Fin m) (fun _ ↦ Fin Φ) (fun _ _ ↦ Fin n))
    (H_ms S : ℕ)
    (sHist : ℕ → Fin K → ∀ i : Fin m, PureStrategy (fun _ ↦ Fin Φ) (fun _ _ ↦ Fin n) i)
    (t : ℕ) (i : Fin m) :
    PMF (TimeM ℕ (PureStrategy (fun _ ↦ Fin Φ) (fun _ _ ↦ Fin n) i)) :=
  (uniformOfFintype (Fin (2 ^ S))).bind fun k ↦
    let blockLen := H_ms ^ (k.1 + 1)
    let metaLen := H_ms ^ k.1
    let base := (t / blockLen) * blockLen
    let h := (t % blockLen) / metaLen
    let η := mwuTunedRate (Fintype.card (PureStrategy (fun _ ↦ Fin Φ) (fun _ _ ↦ Fin n) i))
      H_ms (((metaLen : ℕ) : ℝ) * 1)
    efgMWUSampleTimed hn T i (η / K) (efgFlatOpp hK sHist base (h * metaLen))

private theorem efgMultiScalePlayerTimed_map_ret {m Φ n K : ℕ} (hn : 0 < n) (hK : 0 < K)
    {T : ExtensiveTree (Fin m) (fun _ ↦ Fin Φ) (fun _ _ ↦ Fin n)}
    (hbd : IsUnitBoundedEFG T) (hpr : ∀ i, T.PerfectRecall i)
    (H_ms S : ℕ)
    (sHist : ℕ → Fin K → ∀ i : Fin m, PureStrategy (fun _ ↦ Fin Φ) (fun _ _ ↦ Fin n) i)
    (t : ℕ) (i : Fin m) :
    have : Nonempty (PureStrategy (fun _ ↦ Fin Φ) (fun _ _ ↦ Fin n) i) := ⟨fun _ ↦ ⟨0, hn⟩⟩
    (efgMultiScalePlayerTimed hn hK T H_ms S sHist t i).map TimeM.ret =
      pmfOfProb
        (multiScaleMWUProb H_ms S 1 (fun r ↦ clampUnit (efgEstHistUpTo T sHist t) r i) t)
        (fun s ↦ multiScaleMWUProb_nonneg H_ms S 1 _ t s)
        (sum_multiScaleMWUProb H_ms S 1 _ t) := by
  have : Nonempty (PureStrategy (fun _ ↦ Fin Φ) (fun _ _ ↦ Fin n) i) := ⟨fun _ ↦ ⟨0, hn⟩⟩
  ext s
  rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
    pmfOfProb_toReal, efgMultiScalePlayerTimed, PMF.map_bind, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum (fun _ _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
  have hcard2 : ((Fintype.card (Fin (2 ^ S)) : ℕ) : ℝ) = (2 : ℝ) ^ S := by simp
  have hterm : ∀ k : Fin (2 ^ S),
      ((uniformOfFintype (Fin (2 ^ S))) k *
        ((efgMWUSampleTimed hn T i
          (mwuTunedRate (Fintype.card (PureStrategy (fun _ ↦ Fin Φ) (fun _ _ ↦ Fin n) i)) H_ms
            (((H_ms ^ k.1 : ℕ) : ℝ) * 1) / K)
          (efgFlatOpp hK sHist ((t / H_ms ^ (k.1 + 1)) * H_ms ^ (k.1 + 1))
            (((t % H_ms ^ (k.1 + 1)) / H_ms ^ k.1) * H_ms ^ k.1))).map TimeM.ret s)).toReal =
      ((2 : ℝ) ^ S)⁻¹ *
        multiScaleThreadProb H_ms 1 k.1 (fun r ↦ clampUnit (efgEstHistUpTo T sHist t) r i) t s :=
    fun k ↦ by
      rw [ENNReal.toReal_mul, uniformOfFintype_apply, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, hcard2]
      congr 1
      rw [efgMWUSampleTimed_map_ret_toReal hn T i (hpr i)]
      have hle : (t / H_ms ^ (k.1 + 1)) * H_ms ^ (k.1 + 1) +
          ((t % H_ms ^ (k.1 + 1)) / H_ms ^ k.1) * H_ms ^ k.1 ≤ t := by
        have h1 : ((t % H_ms ^ (k.1 + 1)) / H_ms ^ k.1) * H_ms ^ k.1 ≤ t % H_ms ^ (k.1 + 1) := by
          rw [mul_comm]; exact Nat.mul_div_le _ _
        have h2 : (t / H_ms ^ (k.1 + 1)) * H_ms ^ (k.1 + 1) + t % H_ms ^ (k.1 + 1) = t := by
          rw [mul_comm]; exact Nat.div_add_mod t _
        omega
      simp_rw [aggRootUtil_efgFlatOpp_eq hK hbd sHist hle]
      rw [multiScaleThreadProb_eq, mwuProb_eq_exp_div]
  simp_rw [hterm, ← mul_sum, multiScaleMWUProb_eq]
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun k ↦
    multiScaleThreadProb H_ms 1 k (fun r ↦ clampUnit (efgEstHistUpTo T sHist t) r i) t s) (2 ^ S)

private theorem efgMultiScalePlayerTimed_support_time_le {m Φ n K : ℕ} (hn : 0 < n) (hK : 0 < K)
    (T : ExtensiveTree (Fin m) (fun _ ↦ Fin Φ) (fun _ _ ↦ Fin n))
    (H_ms S : ℕ)
    (sHist : ℕ → Fin K → ∀ i : Fin m, PureStrategy (fun _ ↦ Fin Φ) (fun _ _ ↦ Fin n) i)
    (t : ℕ) (i : Fin m)
    {tm : TimeM ℕ (PureStrategy (fun _ ↦ Fin Φ) (fun _ _ ↦ Fin n) i)}
    (htm : tm ∈ (efgMultiScalePlayerTimed hn hK T H_ms S sHist t i).support) :
    tm.time ≤ t * K * Φ * n + Φ * Φ * n + Φ * n := by
  simp only [efgMultiScalePlayerTimed, PMF.mem_support_bind_iff] at htm
  obtain ⟨k, _, htm'⟩ := htm
  rw [efgMWUSampleTimed_support_time hn T i _ _ htm']
  have hle : ((t % H_ms ^ (k.1 + 1)) / H_ms ^ k.1) * H_ms ^ k.1 ≤ t := by
    have h1 : ((t % H_ms ^ (k.1 + 1)) / H_ms ^ k.1) * H_ms ^ k.1 ≤ t % H_ms ^ (k.1 + 1) := by
      rw [mul_comm]; exact Nat.mul_div_le _ _
    have h2 : t % H_ms ^ (k.1 + 1) ≤ t := Nat.mod_le t _
    omega
  have hmul : (((t % H_ms ^ (k.1 + 1)) / H_ms ^ k.1) * H_ms ^ k.1 * K) * Φ * n ≤
      t * K * Φ * n :=
    Nat.mul_le_mul_right n (Nat.mul_le_mul_right Φ (Nat.mul_le_mul_right K hle))
  omega

/-- `TimeM ℕ`-instrumented EFG Multi-scale MWU history loop (`1 / (Φ log n) ≤ ε / 2`): at every
round `t`, draws `K` independent strategy profiles across all `m` players via
`efgMultiScalePlayerTimed` (bottom-up DP + top-down sampling). -/
noncomputable def efgMultiScaleHistTimed {m Φ n : ℕ} (hn : 0 < n)
    (T : ExtensiveTree (Fin m) (fun _ ↦ Fin Φ) (fun _ _ ↦ Fin n))
    (H_ms S K : ℕ) (hK : 0 < K) :
    ℕ → PMF (TimeM ℕ
      (ℕ → Fin K → ∀ i : Fin m, PureStrategy (fun _ ↦ Fin Φ) (fun _ _ ↦ Fin n) i))
  | 0 => PMF.pure (pure (fun _ _ _ _ ↦ ⟨0, hn⟩))
  | t + 1 =>
      (efgMultiScaleHistTimed hn T H_ms S K hK t).bind fun tmHist ↦
        (piTimeMFin fun _ : Fin K ↦
          piTimeMFin fun i : Fin m ↦
            efgMultiScalePlayerTimed hn hK T H_ms S tmHist.ret t i).map fun tmSamples ↦ do
          let sHist ← tmHist
          let samples ← tmSamples
          pure (update sHist t samples)

private theorem efgMultiScaleHistTimed_map_est {m Φ n : ℕ} (hn : 0 < n)
    {T : ExtensiveTree (Fin m) (fun _ ↦ Fin Φ) (fun _ _ ↦ Fin n)}
    (hbd : IsUnitBoundedEFG T) (hpr : ∀ i, T.PerfectRecall i)
    (H_ms S K : ℕ) (hK : 0 < K) :
    have : ∀ i : Fin m, Nonempty (PureStrategy (fun _ ↦ Fin Φ) (fun _ _ ↦ Fin n) i) :=
      fun _ ↦ ⟨fun _ ↦ ⟨0, hn⟩⟩
    ∀ t : ℕ,
      (efgMultiScaleHistTimed hn T H_ms S K hK t).map (fun tm ↦ efgEstHistUpTo T tm.ret t) =
        samplingProtocolHist (efgToNormalFormGame T)
          (fun _ ↦ multiScaleMWUProb H_ms S 1)
          (fun _ ↦ multiScaleMWUProb_isCausalOnlineAlg H_ms S 1) K t
  | 0 => by
      rw [efgMultiScaleHistTimed, samplingProtocolHist_zero, PMF.pure_map]
      simp [efgEstHistUpTo_zero]
  | t + 1 => by
      have : ∀ i : Fin m, Nonempty (PureStrategy (fun _ ↦ Fin Φ) (fun _ _ ↦ Fin n) i) :=
        fun _ ↦ ⟨fun _ ↦ ⟨0, hn⟩⟩
      have ih := efgMultiScaleHistTimed_map_est hn hbd hpr H_ms S K hK t
      rw [efgMultiScaleHistTimed, samplingProtocolHist_succ, PMF.map_bind, ← ih, PMF.bind_map]
      refine congrArg (PMF.bind _) (funext fun tmHist ↦ ?_)
      have hpi_inner :
          (piTimeMFin fun i : Fin m ↦
              efgMultiScalePlayerTimed hn hK T H_ms S tmHist.ret t i).map TimeM.ret =
          productPMF
            (protocolStrategy_nonneg
              (fun _ ↦ multiScaleMWUProb_isCausalOnlineAlg H_ms S 1)
              (efgEstHistUpTo T tmHist.ret t) t)
            (sum_protocolStrategy
              (fun _ ↦ multiScaleMWUProb_isCausalOnlineAlg H_ms S 1)
              (efgEstHistUpTo T tmHist.ret t) t) := by
        rw [piTimeMFin_map_ret]
        ext s
        rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
          Cslib.Probability.PMF.pi_apply, productPMF_toReal, productWeight_def, ENNReal.toReal_prod]
        refine prod_congr rfl fun i _ ↦ ?_
        rw [efgMultiScalePlayerTimed_map_ret hn hK hbd hpr H_ms S tmHist.ret t i, pmfOfProb_toReal,
          protocolStrategy_eq]
      have hpi_outer :
          (piTimeMFin fun _ : Fin K ↦
            piTimeMFin fun i : Fin m ↦
              efgMultiScalePlayerTimed hn hK T H_ms S tmHist.ret t i).map TimeM.ret =
          Cslib.Probability.PMF.pi fun _ : Fin K ↦
            productPMF
              (protocolStrategy_nonneg
                (fun _ ↦ multiScaleMWUProb_isCausalOnlineAlg H_ms S 1)
                (efgEstHistUpTo T tmHist.ret t) t)
              (sum_protocolStrategy
                (fun _ ↦ multiScaleMWUProb_isCausalOnlineAlg H_ms S 1)
                (efgEstHistUpTo T tmHist.ret t) t) := by
        rw [piTimeMFin_map_ret]; congr 1; funext _; exact hpi_inner
      conv_rhs => dsimp only [Function.comp_def]; rw [← hpi_outer, PMF.map_comp]
      rw [PMF.map_comp]
      congr 1; funext tmSamples
      simp only [Function.comp_def, TimeM.ret_bind, TimeM.ret_pure]
      exact efgEstHistUpTo_update T tmHist.ret t tmSamples.ret

private theorem efgMultiScaleHistTimed_support_time_le {m Φ n : ℕ} (hn : 0 < n)
    (T : ExtensiveTree (Fin m) (fun _ ↦ Fin Φ) (fun _ _ ↦ Fin n))
    (H_ms S K : ℕ) (hK : 0 < K) :
    ∀ t tm, tm ∈ (efgMultiScaleHistTimed hn T H_ms S K hK t).support →
      tm.time ≤ t * (K * m * (t * K * Φ * n + Φ * Φ * n + Φ * n))
  | 0, tm, htm => by
      simp only [efgMultiScaleHistTimed, PMF.support_pure, Set.mem_singleton_iff] at htm
      subst htm; simp
  | t + 1, tm, htm => by
      simp only [efgMultiScaleHistTimed, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at htm
      obtain ⟨tmPrev, hprev, tmSamples, hsup, rfl⟩ := htm
      have ih := efgMultiScaleHistTimed_support_time_le hn T H_ms S K hK t tmPrev hprev
      have hround : tmSamples.time ≤ K * (m * (t * K * Φ * n + Φ * Φ * n + Φ * n)) :=
        piTimeMFin_support_time_le _ (fun _ tmP htmP ↦
          piTimeMFin_support_time_le _ (fun i _ htmI ↦
            efgMultiScalePlayerTimed_support_time_le hn hK T H_ms S tmPrev.ret t i htmI)
            tmP htmP) tmSamples hsup
      have hstep_le : t * K * Φ * n ≤ (t + 1) * K * Φ * n :=
        Nat.mul_le_mul_right n (Nat.mul_le_mul_right Φ (Nat.mul_le_mul_right K (Nat.le_succ t)))
      have hmon1 : t * (K * m * (t * K * Φ * n + Φ * Φ * n + Φ * n)) ≤
          t * (K * m * ((t + 1) * K * Φ * n + Φ * Φ * n + Φ * n)) :=
        Nat.mul_le_mul_left t (Nat.mul_le_mul_left (K * m) (by omega))
      have hmon2 : K * (m * (t * K * Φ * n + Φ * Φ * n + Φ * n)) ≤
          K * m * ((t + 1) * K * Φ * n + Φ * Φ * n + Φ * n) := by
        rw [← mul_assoc]
        exact Nat.mul_le_mul_left (K * m) (by omega)
      simp only [TimeM.time_bind, TimeM.time_pure, add_zero]
      have hsucc : (t + 1) * (K * m * ((t + 1) * K * Φ * n + Φ * Φ * n + Φ * n)) =
          t * (K * m * ((t + 1) * K * Φ * n + Φ * Φ * n + Φ * n)) +
            K * m * ((t + 1) * K * Φ * n + Φ * Φ * n + Φ * n) := by ring
      omega

/-- Explicit `TimeM ℕ`-instrumented Blum–Mansour history loop used in the tiny-`ε` regime
`ε / 2 < 1 / (Φ log n)` where `N = n^Φ < exp(2 / ε) ≤ (Φ log n)^{O(1/ε)}`. -/
noncomputable def efgBMHistTimed {m Φ n : ℕ} (hn : 0 < n)
    (T : ExtensiveTree (Fin m) (fun _ ↦ Fin Φ) (fun _ _ ↦ Fin n))
    (T_bm K : ℕ) :
    ℕ → PMF (TimeM ℕ
      (ℕ → ∀ i : Fin m, PureStrategy (fun _ ↦ Fin Φ) (fun _ _ ↦ Fin n) i → ℝ))
  | 0 => PMF.pure (pure (fun _ _ _ ↦ 0))
  | t + 1 =>
      have : ∀ i : Fin m, Nonempty (PureStrategy (fun _ ↦ Fin Φ) (fun _ _ ↦ Fin n) i) :=
        fun _ ↦ ⟨fun _ ↦ ⟨0, hn⟩⟩
      let N := n ^ Φ
      (efgBMHistTimed hn T T_bm K t).bind fun tm ↦
        (Cslib.Probability.PMF.pi fun _ : Fin K ↦
          productPMF
            (protocolStrategy_nonneg
              (fun _ ↦ bmRewardProb_isCausalOnlineAlg T_bm) tm.ret t)
            (sum_protocolStrategy
              (fun _ ↦ bmRewardProb_isCausalOnlineAlg T_bm) tm.ret t)).map fun samples ↦ do
          let rHist ← tm
          TimeM.tick (2 * m * N * K + m * (N ^ 2 + N ^ 3))
          pure (update rHist t (estReward (efgToNormalFormGame T) samples))

private theorem efgBMHistTimed_map_ret {m Φ n : ℕ} (hn : 0 < n)
    (T : ExtensiveTree (Fin m) (fun _ ↦ Fin Φ) (fun _ _ ↦ Fin n)) (T_bm K : ℕ) :
    have : ∀ i : Fin m, Nonempty (PureStrategy (fun _ ↦ Fin Φ) (fun _ _ ↦ Fin n) i) :=
      fun _ ↦ ⟨fun _ ↦ ⟨0, hn⟩⟩
    ∀ t : ℕ,
      (efgBMHistTimed hn T T_bm K t).map TimeM.ret =
        samplingProtocolHist (efgToNormalFormGame T)
          (fun _ ↦ bmRewardProb T_bm) (fun _ ↦ bmRewardProb_isCausalOnlineAlg T_bm) K t
  | 0 => by rw [efgBMHistTimed, samplingProtocolHist_zero, PMF.pure_map]; rfl
  | t + 1 => by
      have : ∀ i : Fin m, Nonempty (PureStrategy (fun _ ↦ Fin Φ) (fun _ _ ↦ Fin n) i) :=
        fun _ ↦ ⟨fun _ ↦ ⟨0, hn⟩⟩
      have ih := efgBMHistTimed_map_ret hn T T_bm K t
      rw [efgBMHistTimed, samplingProtocolHist_succ, PMF.map_bind, ← ih, PMF.bind_map]
      refine congrArg (PMF.bind _) (funext fun tm ↦ ?_)
      rw [PMF.map_comp]; rfl

private theorem efgBMHistTimed_support_time {m Φ n : ℕ} (hn : 0 < n)
    (T : ExtensiveTree (Fin m) (fun _ ↦ Fin Φ) (fun _ _ ↦ Fin n)) (T_bm K : ℕ) :
    ∀ t tm, tm ∈ (efgBMHistTimed hn T T_bm K t).support →
      tm.time = t * (2 * m * n ^ Φ * K + m * ((n ^ Φ) ^ 2 + (n ^ Φ) ^ 3))
  | 0, tm, htm => by
      simp only [efgBMHistTimed, PMF.support_pure, Set.mem_singleton_iff] at htm
      subst htm; simp
  | t + 1, tm, htm => by
      simp only [efgBMHistTimed, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at htm
      obtain ⟨tmPrev, hprev, _, _, rfl⟩ := htm
      have ih := efgBMHistTimed_support_time hn T T_bm K t tmPrev hprev
      simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero, ih]
      ring

/-- Sample count per round for the EFG PTAS:
`K = max 1 ⌈8 * (2 * C₀ + 4) * (Φ * log n + (log (m * n * Φ))^2) / ε^3⌉₊`. -/
noncomputable def efgSamples (C₀ : ℝ) (m Φ n : ℕ) (ε : ℝ) : ℕ :=
  max 1 (Nat.ceil (8 * (2 * C₀ + 4) *
    ((Φ : ℝ) * log (n : ℝ) + (log ((m * n * Φ : ℕ) : ℝ)) ^ 2) / ε ^ 3))

private theorem efgSamples_pos (C₀ : ℝ) (m Φ n : ℕ) (ε : ℝ) : 0 < efgSamples C₀ m Φ n ε :=
  le_max_left 1 _

private theorem log_sq_le_four_mul {x : ℝ} (hx : 1 ≤ x) : (log x) ^ 2 ≤ 4 * x := by
  have hx0 : 0 < x := by linarith
  have hsqrt : 0 < √x := sqrt_pos.mpr hx0
  have hlog : log x = 2 * log √x := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Real.log_pow, sq_sqrt hx0.le]
  have hle : log √x ≤ √x := (Real.log_le_sub_one_of_pos hsqrt).trans (by linarith)
  have hnonneg : 0 ≤ log √x := log_nonneg (Real.one_le_sqrt.mpr hx)
  calc (log x) ^ 2 = 4 * (log √x) ^ 2 := by rw [hlog]; ring
    _ ≤ 4 * (√x) ^ 2 := by nlinarith
    _ = 4 * x := by rw [sq_sqrt hx0.le]

/-- Upper bound `efgSamples C₀ m Φ n ε ≤ m * (Φ * log n)^{C_K / ε}`. -/
private theorem efgSamples_le_poly_log_pow {C₀ : ℝ} (hC₀ : 0 < C₀) {m Φ n : ℕ}
    (hm : 1 ≤ m) (hΦ : 1 ≤ Φ) (hn : 3 ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (efgSamples C₀ m Φ n ε : ℝ) ≤
      (m : ℝ) * ((Φ : ℝ) * log (n : ℝ)) ^ ((16 * (8 * (2 * C₀ + 4) + 12) + 2) / ε) := by
  have hn3R : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hΦ_ge1 : (1 : ℝ) ≤ Φ := by exact_mod_cast hΦ
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hN3 : (3 : ℝ) ≤ ((n ^ Φ : ℕ) : ℝ) := by
    have h1 : n ≤ n ^ Φ := Nat.le_self_pow (by omega) n
    exact_mod_cast (show 3 ≤ n ^ Φ by omega)
  have hlogN : log ((n ^ Φ : ℕ) : ℝ) = (Φ : ℝ) * log (n : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]
  have hlog_n_gt1 : (1 : ℝ) < log (n : ℝ) := by
    have h1 := one_div_sixteen_le_log_log hn3R
    exact (Real.log_pos_iff (log_pos (by linarith)).le).mp (by linarith)
  have hL_gt1 : (1 : ℝ) < (Φ : ℝ) * log (n : ℝ) := by nlinarith
  have hL_pos : 0 < (Φ : ℝ) * log (n : ℝ) := by linarith
  set A : ℝ := 8 * (2 * C₀ + 4)
  set L : ℝ := (Φ : ℝ) * log (n : ℝ)
  have hmnΦ1 : 1 ≤ m * n * Φ := Nat.mul_pos (Nat.mul_pos hm (by omega)) hΦ
  have hlog_mnΦ_sq : (log ((m * n * Φ : ℕ) : ℝ)) ^ 2 ≤ 16 * (m : ℝ) * L ^ 2 := by
    have hlog_split : log ((m * n * Φ : ℕ) : ℝ) = log m + log n + log Φ := by
      push_cast
      rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)]
    have hlog_Φ : log (Φ : ℝ) ≤ Φ := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have hsum_le : log ((m * n * Φ : ℕ) : ℝ) ≤ log (m : ℝ) + 2 * L := by
      have : log (n : ℝ) ≤ L := by nlinarith
      have : log (Φ : ℝ) ≤ L := by nlinarith
      linarith
    have hlog_nonneg : 0 ≤ log ((m * n * Φ : ℕ) : ℝ) := log_nonneg (by exact_mod_cast hmnΦ1)
    have hsq1 : (log ((m * n * Φ : ℕ) : ℝ)) ^ 2 ≤ 2 * (log (m : ℝ)) ^ 2 + 8 * L ^ 2 := by
      have : (log ((m * n * Φ : ℕ) : ℝ)) ^ 2 ≤ (log (m : ℝ) + 2 * L) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (log (m : ℝ) - 2 * L)]
    have hlm := log_sq_le_four_mul hm_ge1
    have hL2 : (1 : ℝ) ≤ L ^ 2 := by nlinarith
    nlinarith
  have hK_le : (efgSamples C₀ m Φ n ε : ℝ) ≤
      (17 * A + 1) * (m : ℝ) * L ^ 2 / ε ^ 3 := by
    have hmax : (efgSamples C₀ m Φ n ε : ℝ) =
        max (1 : ℝ) (Nat.ceil (A * (L + (log ((m * n * Φ : ℕ) : ℝ)) ^ 2) / ε ^ 3) : ℝ) := by
      simp only [efgSamples, A, L, Nat.cast_max, Nat.cast_one]
    rw [hmax]
    have h1_le : (1 : ℝ) ≤ (m : ℝ) * L ^ 2 / ε ^ 3 := by
      rw [le_div_iff₀ (pow_pos hε0 3)]
      have hcube : ε ^ 3 ≤ 1 := pow_le_one₀ hε0.le hε1
      have hL2 : (1 : ℝ) ≤ L ^ 2 := by nlinarith
      nlinarith
    have hApos : 0 < A := by positivity
    refine max_le ?_ ?_
    · have h17 : (1 : ℝ) ≤ 17 * A + 1 := by linarith
      calc (1 : ℝ) ≤ 1 * ((m : ℝ) * L ^ 2 / ε ^ 3) := by linarith
        _ ≤ (17 * A + 1) * ((m : ℝ) * L ^ 2 / ε ^ 3) :=
            mul_le_mul_of_nonneg_right h17 (by positivity)
        _ = (17 * A + 1) * (m : ℝ) * L ^ 2 / ε ^ 3 := by ring
    · have hceil := (Nat.ceil_lt_add_one
        (a := A * (L + (log ((m * n * Φ : ℕ) : ℝ)) ^ 2) / ε ^ 3) (by positivity)).le
      have hnum : L + (log ((m * n * Φ : ℕ) : ℝ)) ^ 2 ≤ 17 * (m : ℝ) * L ^ 2 := by
        have hL_le : L ≤ (m : ℝ) * L ^ 2 := by nlinarith
        linarith
      have hdiv : A * (L + (log ((m * n * Φ : ℕ) : ℝ)) ^ 2) / ε ^ 3 ≤
          17 * A * (m : ℝ) * L ^ 2 / ε ^ 3 := by
        rw [div_le_div_iff_of_pos_right (pow_pos hε0 3)]; nlinarith
      have hsplit : (17 * A + 1) * (m : ℝ) * L ^ 2 / ε ^ 3 =
          17 * A * (m : ℝ) * L ^ 2 / ε ^ 3 + (m : ℝ) * L ^ 2 / ε ^ 3 := by ring
      linarith
  have hcoeff : (17 * A + 1) * (1 / ε) ^ 3 ≤ exp ((A + 12) / ε) := by
    have h17A : 17 * A + 1 ≤ exp ((A + 9) / ε) := by
      have h18 : (18 : ℝ) ≤ exp 3 := by
        have h1 := Real.exp_one_gt_d9
        have hp : (2.7182818283 : ℝ) ^ 3 ≤ exp 3 := by
          rw [show (3 : ℝ) = (3 : ℕ) * 1 by norm_num, exp_nat_mul]
          exact pow_le_pow_left₀ (by norm_num) h1.le 3
        linarith [show (18 : ℝ) ≤ (2.7182818283 : ℝ) ^ 3 by norm_num]
      have hA1 : A + 1 ≤ exp (A + 1) := (Real.add_one_le_exp (A + 1)).trans' (by linarith)
      have hprod : 17 * A + 1 ≤ 18 * (A + 1) := by linarith [show (0 : ℝ) < A by positivity]
      have hle4 : 18 * (A + 1) ≤ exp (A + 4) := by
        calc 18 * (A + 1) ≤ exp 3 * exp (A + 1) :=
              mul_le_mul h18 hA1 (by positivity) (exp_pos _).le
          _ = exp (A + 4) := by rw [← exp_add]; ring_nf
      have hdiv : A + 4 ≤ (A + 9) / ε := by
        rw [le_div_iff₀ hε0]; nlinarith [show (0 : ℝ) < A by positivity]
      exact (hprod.trans hle4).trans (exp_le_exp.mpr hdiv)
    have hinv : (1 / ε) ^ 3 ≤ exp (3 / ε) := by
      have h1 : 1 / ε ≤ exp (1 / ε) := (Real.add_one_le_exp (1 / ε)).trans' (by linarith)
      calc (1 / ε) ^ 3 ≤ (exp (1 / ε)) ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
        _ = exp (3 / ε) := by rw [← exp_nat_mul]; congr 1; ring
    calc (17 * A + 1) * (1 / ε) ^ 3
        ≤ exp ((A + 9) / ε) * exp (3 / ε) := mul_le_mul h17A hinv (by positivity) (exp_pos _).le
      _ = exp ((A + 12) / ε) := by rw [← exp_add]; congr 1; ring
  have hexp_L : exp ((A + 12) / ε) ≤ L ^ (16 * (A + 12) / ε) := by
    simpa only [hlogN] using exp_div_le_log_rpow hN3 (a := A + 12) (by positivity) hε0
  have hL2_le : L ^ 2 ≤ L ^ (2 / ε) := by
    rw [← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le hL_gt1.le (by rw [le_div_iff₀ hε0]; norm_num; linarith)
  calc (efgSamples C₀ m Φ n ε : ℝ)
      ≤ (17 * A + 1) * (m : ℝ) * L ^ 2 / ε ^ 3 := hK_le
    _ = (m : ℝ) * (((17 * A + 1) * (1 / ε) ^ 3) * L ^ 2) := by ring
    _ ≤ (m : ℝ) * (L ^ (16 * (A + 12) / ε) * L ^ (2 / ε)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (hcoeff.trans hexp_L) hL2_le (by positivity) (by positivity))
          (by positivity)
    _ = (m : ℝ) * L ^ ((16 * (A + 12) + 2) / ε) := by
        congr 1; rw [← rpow_add hL_pos]; congr 1; ring

/-- Union-bound failure probability bound for the EFG protocol:
`T * (m * n^Φ) * (2 * exp (-K * ε^2 / 8)) ≤ (m * n * Φ)^{-log(m * n * Φ) / ε}`. -/
private theorem efg_failure_le_superpoly {C₀ : ℝ} (hC₀ : 0 < C₀) {m Φ n T : ℕ}
    (hm : 1 ≤ m) (hΦ : 1 ≤ Φ) (hn : 3 ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hT : (T : ℝ) ≤ ((Φ : ℝ) * log (n : ℝ)) ^ (2 * C₀ / ε)) :
    (T : ℝ) * ((m : ℝ) * ((n ^ Φ : ℕ) : ℝ)) *
        (2 * exp (-(efgSamples C₀ m Φ n ε : ℝ) * ε ^ 2 / 8)) ≤
      ((m * n * Φ : ℕ) : ℝ) ^ (-log ((m * n * Φ : ℕ) : ℝ) / ε) := by
  have hmnΦ3 : 3 ≤ m * n * Φ := by
    have h1 : 3 ≤ m * n := by nlinarith
    exact le_trans h1 (Nat.le_mul_of_pos_right (m * n) hΦ)
  have hmnΦ_pos : (0 : ℝ) < (m * n * Φ : ℕ) := Nat.cast_pos.mpr (by omega)
  have hlog_mnΦ_gt1 : (1 : ℝ) < log ((m * n * Φ : ℕ) : ℝ) := by
    have h1 := one_div_sixteen_le_log_log (x := ((m * n * Φ : ℕ) : ℝ)) (by exact_mod_cast hmnΦ3)
    have hpos : 0 < log ((m * n * Φ : ℕ) : ℝ) :=
      log_pos (by exact_mod_cast (show 1 < m * n * Φ by omega))
    exact (Real.log_pos_iff hpos.le).mp (by linarith)
  have hL_pos : 0 < (Φ : ℝ) * log (n : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (by omega)) (log_pos (by exact_mod_cast (show 1 < n by omega)))
  set L : ℝ := (Φ : ℝ) * log (n : ℝ)
  set M : ℝ := log ((m * n * Φ : ℕ) : ℝ)
  have hKge : 8 * (2 * C₀ + 4) * (L + M ^ 2) / ε ^ 3 ≤ (efgSamples C₀ m Φ n ε : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
  have hKexp : (2 * C₀ + 4) * (L + M ^ 2) / ε ≤ (efgSamples C₀ m Φ n ε : ℝ) * ε ^ 2 / 8 := by
    have hmul := mul_le_mul_of_nonneg_right hKge (show (0 : ℝ) ≤ ε ^ 2 / 8 by positivity)
    have hsimp : 8 * (2 * C₀ + 4) * (L + M ^ 2) / ε ^ 3 * (ε ^ 2 / 8) =
        (2 * C₀ + 4) * (L + M ^ 2) / ε := by field_simp
    linarith
  have hT_exp : (T : ℝ) ≤ exp ((2 * C₀ / ε) * L) := by
    rw [rpow_def_of_pos hL_pos] at hT
    refine hT.trans (exp_le_exp.mpr ?_)
    have hll : log L ≤ L := (Real.log_le_sub_one_of_pos hL_pos).trans (by linarith)
    nlinarith [show 0 ≤ 2 * C₀ / ε by positivity]
  have h2mN_exp : 2 * ((m : ℝ) * ((n ^ Φ : ℕ) : ℝ)) ≤ exp (L + 2 * M ^ 2 / ε) := by
    have hN_eq : ((n ^ Φ : ℕ) : ℝ) = exp L := by
      rw [Nat.cast_pow, ← exp_log (Nat.cast_pos.mpr (by omega : 0 < n)), ← exp_nat_mul]
    have h2m_le : 2 * (m : ℝ) ≤ ((m * n * Φ : ℕ) : ℝ) ^ 2 := by
      have hm_le : m ≤ m * n * Φ :=
        le_trans (Nat.le_mul_of_pos_right m (by omega)) (Nat.le_mul_of_pos_right _ hΦ)
      have hm_leR : (m : ℝ) ≤ ((m * n * Φ : ℕ) : ℝ) := by exact_mod_cast hm_le
      have h3R : (3 : ℝ) ≤ ((m * n * Φ : ℕ) : ℝ) := by exact_mod_cast hmnΦ3
      nlinarith
    have h2m_exp : 2 * (m : ℝ) ≤ exp (2 * M ^ 2 / ε) := by
      have hsq_eq : ((m * n * Φ : ℕ) : ℝ) ^ 2 = exp (2 * M) := by
        rw [← exp_log hmnΦ_pos, ← exp_nat_mul]; simp [M]
      rw [hsq_eq] at h2m_le
      refine h2m_le.trans (exp_le_exp.mpr ?_)
      have hsq : M ≤ M ^ 2 := by nlinarith
      have hdiv : M ^ 2 ≤ M ^ 2 / ε := by rw [le_div_iff₀ hε0]; nlinarith
      have h2div : 2 * M ^ 2 / ε = 2 * (M ^ 2 / ε) := by ring
      linarith
    calc 2 * ((m : ℝ) * ((n ^ Φ : ℕ) : ℝ))
        = (2 * (m : ℝ)) * exp L := by rw [hN_eq]; ring
      _ ≤ exp (2 * M ^ 2 / ε) * exp L := mul_le_mul_of_nonneg_right h2m_exp (exp_pos _).le
      _ = exp (L + 2 * M ^ 2 / ε) := by rw [← exp_add, add_comm]
  have hprod : (T : ℝ) * ((m : ℝ) * ((n ^ Φ : ℕ) : ℝ)) *
        (2 * exp (-(efgSamples C₀ m Φ n ε : ℝ) * ε ^ 2 / 8)) =
      (T : ℝ) * (2 * ((m : ℝ) * ((n ^ Φ : ℕ) : ℝ))) *
        exp (-(efgSamples C₀ m Φ n ε : ℝ) * ε ^ 2 / 8) := by ring
  rw [hprod, rpow_def_of_pos hmnΦ_pos]
  have h1 := mul_le_mul hT_exp h2mN_exp (by positivity) (exp_pos _).le
  have h2 := mul_le_mul_of_nonneg_right h1
    (exp_pos (-(efgSamples C₀ m Φ n ε : ℝ) * ε ^ 2 / 8)).le
  refine h2.trans ?_
  rw [← exp_add, ← exp_add]
  refine exp_le_exp.mpr ?_
  have hL_div : L ≤ L / ε := by rw [le_div_iff₀ hε0]; nlinarith
  have hrew : log ((m * n * Φ : ℕ) : ℝ) * (-log ((m * n * Φ : ℕ) : ℝ) / ε) = -(M ^ 2 / ε) := by
    simp only [M]; ring
  have hneg : -(efgSamples C₀ m Φ n ε : ℝ) * ε ^ 2 / 8 =
      -((efgSamples C₀ m Φ n ε : ℝ) * ε ^ 2 / 8) := by ring
  rw [hrew, hneg]
  have hsum_le : (2 * C₀ / ε) * L + (L + 2 * M ^ 2 / ε) + M ^ 2 / ε ≤
      (2 * C₀ + 4) * (L + M ^ 2) / ε := by
    have hdiff : (2 * C₀ + 4) * (L + M ^ 2) / ε -
        ((2 * C₀ / ε) * L + (L / ε + 2 * M ^ 2 / ε) + M ^ 2 / ε) =
        3 * (L / ε) + (2 * C₀ + 1) * (M ^ 2 / ε) := by ring
    nlinarith [show 0 ≤ L / ε by positivity, show 0 ≤ M ^ 2 / ε by positivity]
  linarith

/-- Full `TimeM ℕ`-instrumented EFG PTAS protocol (`cor:efg`): uses `efgMultiScaleHistTimed`
(`lem:efg-mwu`) when `1 / (Φ log n) ≤ ε / 2` and explicit Blum–Mansour otherwise. -/
noncomputable def efgProtocolTimed {m Φ n : ℕ} (hn : 0 < n) (C₀ : ℝ)
    (T : ExtensiveTree (Fin m) (fun _ ↦ Fin Φ) (fun _ _ ↦ Fin n)) (ε : ℝ) :
    PMF (TimeM ℕ (Convexity.StdSimplex ℝ
      (∀ i : Fin m, PureStrategy (fun _ ↦ Fin Φ) (fun _ _ ↦ Fin n) i))) :=
  have : ∀ i : Fin m, Nonempty (PureStrategy (fun _ ↦ Fin Φ) (fun _ _ ↦ Fin n) i) :=
    fun _ ↦ ⟨fun _ ↦ ⟨0, hn⟩⟩
  if 1 / log ((n ^ Φ : ℕ) : ℝ) ≤ ε / 2 then
    (efgMultiScaleHistTimed hn T (multiScaleH (n ^ Φ) (ε / 2)) (multiScaleS (ε / 2))
      (efgSamples C₀ m Φ n ε) (efgSamples_pos C₀ m Φ n ε)
      (fastSwapRegretT (n ^ Φ) (ε / 2))).map fun tm ↦
        protocolOutput (fun _ ↦ fastSwapRegretAlg (ε / 2))
          (fun _ ↦ fastSwapRegretAlg_isCausalOnlineAlg (ε / 2))
          (fastSwapRegretT (n ^ Φ) (ε / 2)) (fastSwapRegretT_pos (n ^ Φ) (ε / 2)) <$>
          (efgEstHistUpTo T · (fastSwapRegretT (n ^ Φ) (ε / 2))) <$> tm
  else
    (efgBMHistTimed hn T (bmHorizon (n ^ Φ) (ε / 2))
      (efgSamples C₀ m Φ n ε) (fastSwapRegretT (n ^ Φ) (ε / 2))).map fun tm ↦
        protocolOutput (fun _ ↦ fastSwapRegretAlg (ε / 2))
          (fun _ ↦ fastSwapRegretAlg_isCausalOnlineAlg (ε / 2))
          (fastSwapRegretT (n ^ Φ) (ε / 2)) (fastSwapRegretT_pos (n ^ Φ) (ε / 2)) <$> tm

private theorem efgProtocolTimed_map_ret {m Φ n : ℕ} (hn : 0 < n) (C₀ : ℝ)
    {T : ExtensiveTree (Fin m) (fun _ ↦ Fin Φ) (fun _ _ ↦ Fin n)}
    (hbd : IsUnitBoundedEFG T) (hpr : ∀ i, T.PerfectRecall i) (ε : ℝ)
    [∀ i : Fin m, Nonempty (PureStrategy (fun _ ↦ Fin Φ) (fun _ _ ↦ Fin n) i)] :
    (efgProtocolTimed hn C₀ T ε).map TimeM.ret =
      samplingProtocol (efgToNormalFormGame T)
        (fun _ ↦ fastSwapRegretAlg (ε / 2))
        (fun _ ↦ fastSwapRegretAlg_isCausalOnlineAlg (ε / 2))
        (fastSwapRegretT (n ^ Φ) (ε / 2)) (fastSwapRegretT_pos (n ^ Φ) (ε / 2))
        (efgSamples C₀ m Φ n ε) := by
  have hcard : ∀ i : Fin m,
      Fintype.card (PureStrategy (fun _ ↦ Fin Φ) (fun _ _ ↦ Fin n) i) = n ^ Φ := fun _ ↦ by
    simp [PureStrategy]
  rw [samplingProtocol_eq_map]; dsimp only [efgProtocolTimed]
  split_ifs with hreg
  · have halg : ∀ i : Fin m,
        fastSwapRegretAlg (ι := PureStrategy (fun _ ↦ Fin Φ) (fun _ _ ↦ Fin n) i) (ε / 2) =
          multiScaleMWUProb (multiScaleH (n ^ Φ) (ε / 2)) (multiScaleS (ε / 2)) 1 := fun i ↦ by
      rw [fastSwapRegretAlg_of_ge (by rw [hcard i]; exact hreg), hcard i]
    have hhist := efgMultiScaleHistTimed_map_est hn hbd hpr (multiScaleH (n ^ Φ) (ε / 2))
      (multiScaleS (ε / 2)) (efgSamples C₀ m Φ n ε) (efgSamples_pos C₀ m Φ n ε)
      (fastSwapRegretT (n ^ Φ) (ε / 2))
    rw [PMF.map_comp,
      show TimeM.ret ∘ (fun tm ↦
            protocolOutput (fun _ ↦ fastSwapRegretAlg (ε / 2))
              (fun _ ↦ fastSwapRegretAlg_isCausalOnlineAlg (ε / 2))
              (fastSwapRegretT (n ^ Φ) (ε / 2)) (fastSwapRegretT_pos (n ^ Φ) (ε / 2)) <$>
              (efgEstHistUpTo T · (fastSwapRegretT (n ^ Φ) (ε / 2))) <$> tm) =
          (protocolOutput (fun _ ↦ fastSwapRegretAlg (ε / 2))
            (fun _ ↦ fastSwapRegretAlg_isCausalOnlineAlg (ε / 2))
            (fastSwapRegretT (n ^ Φ) (ε / 2)) (fastSwapRegretT_pos (n ^ Φ) (ε / 2))) ∘
          (fun tm ↦ efgEstHistUpTo T tm.ret (fastSwapRegretT (n ^ Φ) (ε / 2))) from
        funext fun _ ↦ by simp, ← PMF.map_comp, hhist]
    exact congrArg (PMF.map _) (samplingProtocolHist_congr_alg (efgToNormalFormGame T)
      (fun i ↦ (halg i).symm) _ _ _ _)
  · have halg : ∀ i : Fin m,
        fastSwapRegretAlg (ι := PureStrategy (fun _ ↦ Fin Φ) (fun _ _ ↦ Fin n) i) (ε / 2) =
          bmRewardProb (bmHorizon (n ^ Φ) (ε / 2)) := fun i ↦ by
      rw [fastSwapRegretAlg_of_lt (by rw [hcard i]; exact hreg), hcard i]
    have hhist := efgBMHistTimed_map_ret hn T (bmHorizon (n ^ Φ) (ε / 2))
      (efgSamples C₀ m Φ n ε) (fastSwapRegretT (n ^ Φ) (ε / 2))
    rw [PMF.map_comp,
      show TimeM.ret ∘ (fun tm ↦
            protocolOutput (fun _ ↦ fastSwapRegretAlg (ε / 2))
              (fun _ ↦ fastSwapRegretAlg_isCausalOnlineAlg (ε / 2))
              (fastSwapRegretT (n ^ Φ) (ε / 2)) (fastSwapRegretT_pos (n ^ Φ) (ε / 2)) <$> tm) =
          (protocolOutput (fun _ ↦ fastSwapRegretAlg (ε / 2))
            (fun _ ↦ fastSwapRegretAlg_isCausalOnlineAlg (ε / 2))
            (fastSwapRegretT (n ^ Φ) (ε / 2)) (fastSwapRegretT_pos (n ^ Φ) (ε / 2))) ∘
          TimeM.ret from funext fun _ ↦ by simp, ← PMF.map_comp, hhist]
    exact congrArg (PMF.map _) (samplingProtocolHist_congr_alg (efgToNormalFormGame T)
      (fun i ↦ (halg i).symm) _ _ _ _)

private theorem efg_ms_time_le {C₀ CK ε m Φ n T K L : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hm1 : 1 ≤ m) (hΦ1 : 1 ≤ Φ) (hn1 : 1 ≤ n) (hT1 : 1 ≤ T) (hK1 : 1 ≤ K)
    (hL_gt1 : 1 < L) (hΦ_le_L : Φ ≤ L) (hT_le : T ≤ L ^ (2 * C₀ / ε))
    (hK_le : K ≤ m * L ^ (CK / ε)) (h4_le : 4 ≤ L ^ (32 / ε)) :
    T * (K * m * (T * K * Φ * n + Φ * Φ * n + Φ * n)) ≤
      m ^ 3 * n * L ^ ((4 * C₀ + 2 * CK + 140) / ε) := by
  have hL_pos : 0 < L := by linarith
  have hL2_le : L ^ 2 ≤ L ^ (2 / ε) := by
    rw [← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le hL_gt1.le (by rw [le_div_iff₀ hε0]; norm_num; linarith)
  have hTK1 : 1 ≤ T * K := by nlinarith
  have hΦ_le_L2 : Φ ≤ L ^ 2 := hΦ_le_L.trans (by nlinarith)
  have hΦ2_le_L2 : Φ * Φ ≤ L ^ 2 := by nlinarith
  have hinner : T * K * Φ * n + Φ * Φ * n + Φ * n ≤ 3 * T * K * L ^ 2 * n := by
    have h1 : T * K * Φ ≤ T * K * L ^ 2 := mul_le_mul_of_nonneg_left hΦ_le_L2 (by positivity)
    have h2 : Φ * Φ ≤ T * K * L ^ 2 := by nlinarith [show 0 ≤ L ^ 2 by positivity]
    have h3 : Φ ≤ T * K * L ^ 2 := by nlinarith [show 0 ≤ L ^ 2 by positivity]
    nlinarith
  have hT2 := pow_le_pow_left₀ (by positivity) hT_le 2
  have hK2 := pow_le_pow_left₀ (by positivity) hK_le 2
  have hpow1 : (L ^ (2 * C₀ / ε)) ^ 2 = L ^ (4 * C₀ / ε) := by
    rw [← rpow_natCast, ← rpow_mul hL_pos.le]; congr 1; ring
  have hpow2 : (m * L ^ (CK / ε)) ^ 2 = m ^ 2 * L ^ (2 * CK / ε) := by
    rw [mul_pow]; congr 1; rw [← rpow_natCast, ← rpow_mul hL_pos.le]; congr 1; ring
  calc T * (K * m * (T * K * Φ * n + Φ * Φ * n + Φ * n))
      ≤ T * (K * m * (3 * T * K * L ^ 2 * n)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinner (by positivity)) (by positivity)
    _ = m * n * (3 * T ^ 2 * K ^ 2 * L ^ 2) := by ring
    _ ≤ m * n * (L ^ (32 / ε) * (L ^ (2 * C₀ / ε)) ^ 2 * (m * L ^ (CK / ε)) ^ 2 * L ^ (2 / ε)) := by
        gcongr; linarith
    _ = m ^ 3 * n * (L ^ (32 / ε) * L ^ (4 * C₀ / ε) * L ^ (2 * CK / ε) * L ^ (2 / ε)) := by
        rw [hpow1, hpow2]; ring
    _ = m ^ 3 * n * L ^ ((4 * C₀ + 2 * CK + 34) / ε) := by
        congr 1; rw [← rpow_add hL_pos, ← rpow_add hL_pos, ← rpow_add hL_pos]; congr 1; ring
    _ ≤ m ^ 3 * n * L ^ ((4 * C₀ + 2 * CK + 140) / ε) :=
        mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hL_gt1.le
          (div_le_div_of_nonneg_right (by linarith) hε0.le)) (by positivity)

private theorem efg_bm_time_le {C₀ CK ε m n T K N L : ℝ}
    (hC₀ : 0 < C₀) (hCK : 0 < CK) (hε0 : 0 < ε)
    (hm1 : 1 ≤ m) (hn1 : 1 ≤ n) (hT0 : 0 ≤ T) (hK1 : 1 ≤ K) (hN1 : 1 ≤ N)
    (hL_gt1 : 1 < L) (hT_le : T ≤ L ^ (2 * C₀ / ε)) (hK_le : K ≤ m * L ^ (CK / ε))
    (hN_le : N ≤ L ^ (32 / ε)) (h4_le : 4 ≤ L ^ (32 / ε)) :
    T * (2 * m * N * K + m * (N ^ 2 + N ^ 3)) ≤
      m ^ 3 * n * L ^ ((4 * C₀ + 2 * CK + 140) / ε) := by
  have hL_pos : 0 < L := by linarith
  have hN_le2 : N ≤ N ^ 2 := by nlinarith
  have hN2_le3 : N ^ 2 ≤ N ^ 3 := by nlinarith
  have hinner : 2 * m * N * K + m * (N ^ 2 + N ^ 3) ≤ 4 * m * K * N ^ 3 := by
    nlinarith [hN_le2.trans hN2_le3, show 0 ≤ m * K by positivity, show m ≤ m * K by nlinarith]
  have hN3_le := pow_le_pow_left₀ (by positivity) hN_le 3
  have hpow3 : (L ^ (32 / ε)) ^ 3 = L ^ (96 / ε) := by
    rw [← rpow_natCast, ← rpow_mul hL_pos.le]; congr 1; ring
  have hm_le : m ^ 2 ≤ m ^ 3 * n := by nlinarith [show m ^ 2 ≤ m ^ 3 by nlinarith]
  calc T * (2 * m * N * K + m * (N ^ 2 + N ^ 3))
      ≤ T * (4 * m * K * N ^ 3) := mul_le_mul_of_nonneg_left hinner hT0
    _ = m * (4 * T * K * N ^ 3) := by ring
    _ ≤ m * (L ^ (32 / ε) * L ^ (2 * C₀ / ε) * (m * L ^ (CK / ε)) * (L ^ (32 / ε)) ^ 3) := by
        gcongr
    _ = m ^ 2 * L ^ ((2 * C₀ + CK + 128) / ε) := by
        rw [hpow3]
        have hcomb : m * (L ^ (32 / ε) * L ^ (2 * C₀ / ε) * (m * L ^ (CK / ε)) * L ^ (96 / ε)) =
            m ^ 2 * (L ^ (32 / ε) * L ^ (2 * C₀ / ε) * L ^ (CK / ε) * L ^ (96 / ε)) := by ring
        rw [hcomb, ← rpow_add hL_pos, ← rpow_add hL_pos, ← rpow_add hL_pos]; congr 2; ring
    _ ≤ m ^ 3 * n * L ^ ((4 * C₀ + 2 * CK + 140) / ε) :=
        mul_le_mul hm_le (rpow_le_rpow_of_exponent_le hL_gt1.le
          (div_le_div_of_nonneg_right (by linarith) hε0.le)) (by positivity) (by positivity)

/-- **Corollary 5 (`cor:efg`, PTAS for extensive-form games)** (`arXiv:2310.19647`, §4.4):
there exists a universal constant `C > 0` such that for any `m ≥ 1` players, `Φ ≥ 1` information
sets per player, `n ≥ 3` actions per information set, `ε ∈ (0, 1]`, and any unit-bounded
perfect-recall extensive-form game `T`, there is a randomized `TimeM ℕ` algorithm running in
worst-case time `≤ m^3 * n * (Φ * log n)^{C / ε}` (i.e., `poly(m, n) * (Φ * log n)^{O(1/ε)}`)
that returns an `ε`-approximate NFCE of `T` with probability at least
`1 - (m * n * Φ)^{-log(m * n * Φ) / ε}` (`1 - 1 / (m * n * Φ)^{ω(1)}`). -/
theorem exists_efg_ptas_nfce :
    ∃ C : ℝ, 0 < C ∧
      ∀ (m Φ n : ℕ), 1 ≤ m → 1 ≤ Φ → 3 ≤ n → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∀ (T : ExtensiveTree (Fin m) (fun _ ↦ Fin Φ) (fun _ _ ↦ Fin n)),
          IsUnitBoundedEFG T → (∀ i, T.PerfectRecall i) →
            ∃ alg : PMF (TimeM ℕ (Convexity.StdSimplex ℝ
                (∀ i : Fin m, PureStrategy (fun _ ↦ Fin Φ) (fun _ _ ↦ Fin n) i))),
              (∀ tm ∈ alg.support,
                (tm.time : ℝ) ≤
                  (m : ℝ) ^ 3 * (n : ℝ) * ((Φ : ℝ) * log (n : ℝ)) ^ (C / ε)) ∧
              1 - ((m * n * Φ : ℕ) : ℝ) ^ (-log ((m * n * Φ : ℕ) : ℝ) / ε) ≤
                (alg.toOuterMeasure {tm | IsApproxNFCE T ε tm.ret}).toReal := by
  obtain ⟨C₀, hC₀pos, hC₀⟩ := fastSwapRegretT_le_log_pow
  set CK : ℝ := 16 * (8 * (2 * C₀ + 4) + 12) + 2
  set C : ℝ := 4 * C₀ + 2 * CK + 140
  refine ⟨C, by positivity, fun m Φ n hm hΦ hn ε hε0 hε1 T hbd hpr ↦ ?_⟩
  have hn_pos : 0 < n := by omega
  have : ∀ i : Fin m, Nonempty (PureStrategy (fun _ ↦ Fin Φ) (fun _ _ ↦ Fin n) i) :=
    fun _ ↦ ⟨fun _ ↦ ⟨0, hn_pos⟩⟩
  set N := n ^ Φ
  set T_hor := fastSwapRegretT N (ε / 2)
  set K := efgSamples C₀ m Φ n ε
  set L : ℝ := (Φ : ℝ) * log (n : ℝ)
  have hN3 : 3 ≤ N := by
    have h1 : n ≤ n ^ Φ := Nat.le_self_pow (by omega) n; omega
  have hN3R : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
  have hlogN : log (N : ℝ) = L := by simp only [N, L, Nat.cast_pow, Real.log_pow]
  have hlog_n_gt1 : (1 : ℝ) < log (n : ℝ) := by
    have h1 := one_div_sixteen_le_log_log (x := (n : ℝ)) (by exact_mod_cast hn)
    exact (Real.log_pos_iff (log_pos (by exact_mod_cast (show 1 < n by omega))).le).mp (by linarith)
  have hL_gt1 : (1 : ℝ) < L := by
    have hΦ1 : (1 : ℝ) ≤ Φ := by exact_mod_cast hΦ
    simp only [L]; nlinarith
  have hL_pos : 0 < L := by linarith
  have hT_le : (T_hor : ℝ) ≤ L ^ (2 * C₀ / ε) := by
    have h := hC₀ hN3 (show 0 < ε / 2 by linarith) (show ε / 2 ≤ 1 by linarith)
    rw [hlogN] at h
    simpa only [div_div_eq_mul_div, mul_comm (2 : ℝ) C₀] using h
  have hK_le : (K : ℝ) ≤ (m : ℝ) * L ^ (CK / ε) :=
    efgSamples_le_poly_log_pow hC₀pos hm hΦ hn hε0 hε1
  have h4_le : (4 : ℝ) ≤ L ^ (32 / ε) := by
    have h4e : (4 : ℝ) ≤ exp (2 / ε) := by
      have h42 : (4 : ℝ) ≤ exp 2 := by
        have h1 := Real.exp_one_gt_d9
        have hp : (2.7182818283 : ℝ) ^ 2 ≤ exp 2 := by
          rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, exp_nat_mul]
          exact pow_le_pow_left₀ (by norm_num) h1.le 2
        linarith [show (4 : ℝ) ≤ (2.7182818283 : ℝ) ^ 2 by norm_num]
      exact h42.trans (exp_le_exp.mpr (by rw [le_div_iff₀ hε0]; linarith))
    have hexp := exp_div_le_log_rpow hN3R (a := 2) (by norm_num) hε0
    rw [hlogN] at hexp
    have h32 : 16 * (2 : ℝ) / ε = 32 / ε := by ring
    rw [h32] at hexp
    exact h4e.trans hexp
  refine ⟨efgProtocolTimed hn_pos C₀ T ε, fun tm htm ↦ ?_, ?_⟩
  · dsimp only [efgProtocolTimed] at htm
    split_ifs at htm with hreg
    · simp only [PMF.mem_support_map_iff] at htm
      obtain ⟨tmHist, hhist, rfl⟩ := htm
      have ht := efgMultiScaleHistTimed_support_time_le hn_pos T _ _ K (efgSamples_pos C₀ m Φ n ε)
        T_hor tmHist hhist
      have htime_eq : (protocolOutput (fun _ ↦ fastSwapRegretAlg (ε / 2))
            (fun _ ↦ fastSwapRegretAlg_isCausalOnlineAlg (ε / 2)) T_hor
            (fastSwapRegretT_pos N (ε / 2)) <$> (efgEstHistUpTo T · T_hor) <$> tmHist).time =
          tmHist.time := by simp
      rw [htime_eq]
      have hcast_le : (tmHist.time : ℝ) ≤
          (T_hor : ℝ) * ((K : ℝ) * (m : ℝ) *
            ((T_hor : ℝ) * (K : ℝ) * (Φ : ℝ) * (n : ℝ) + (Φ : ℝ) * (Φ : ℝ) * (n : ℝ) +
              (Φ : ℝ) * (n : ℝ))) := by exact_mod_cast ht
      exact hcast_le.trans (efg_ms_time_le hε0 hε1
        (by exact_mod_cast hm) (by exact_mod_cast hΦ) (by exact_mod_cast (show 1 ≤ n by omega))
        (by exact_mod_cast fastSwapRegretT_pos N (ε / 2))
        (by exact_mod_cast efgSamples_pos C₀ m Φ n ε)
        hL_gt1 (by simp only [L]; nlinarith [show (1 : ℝ) ≤ Φ by exact_mod_cast hΦ])
        hT_le hK_le h4_le)
    · simp only [PMF.mem_support_map_iff] at htm
      obtain ⟨tmHist, hhist, rfl⟩ := htm
      have ht := efgBMHistTimed_support_time hn_pos T (bmHorizon N (ε / 2)) K T_hor tmHist hhist
      simp only [TimeM.time_map, ht]
      push Not at hreg
      rw [hlogN] at hreg
      have hL_lt : L < 2 / ε := by
        have h1 := (lt_div_iff₀ hL_pos).mp hreg; rw [lt_div_iff₀ hε0]; linarith
      have hN_le : (N : ℝ) ≤ L ^ (32 / ε) := by
        have hNe : (N : ℝ) ≤ exp (2 / ε) := by
          rw [← exp_log (Nat.cast_pos.mpr (by omega : 0 < N)), hlogN]
          exact exp_le_exp.mpr hL_lt.le
        have hexp := exp_div_le_log_rpow hN3R (a := 2) (by norm_num) hε0
        rw [hlogN] at hexp
        have h32 : 16 * (2 : ℝ) / ε = 32 / ε := by ring
        rw [h32] at hexp
        exact hNe.trans hexp
      have hcast_eq : ((T_hor * (2 * m * N * K + m * (N ^ 2 + N ^ 3)) : ℕ) : ℝ) =
          (T_hor : ℝ) * (2 * (m : ℝ) * (N : ℝ) * (K : ℝ) +
            (m : ℝ) * ((N : ℝ) ^ 2 + (N : ℝ) ^ 3)) := by push_cast; ring
      rw [hcast_eq]
      exact efg_bm_time_le hC₀pos (by positivity) hε0 (by exact_mod_cast hm)
        (by exact_mod_cast (show 1 ≤ n by omega)) (Nat.cast_nonneg _)
        (by exact_mod_cast efgSamples_pos C₀ m Φ n ε)
        (by exact_mod_cast (show 1 ≤ N by omega)) hL_gt1 hT_le hK_le hN_le h4_le
  · have hmap : (efgProtocolTimed hn_pos C₀ T ε).toOuterMeasure {tm | IsApproxNFCE T ε tm.ret} =
        (samplingProtocol (efgToNormalFormGame T)
          (fun _ ↦ fastSwapRegretAlg (ε / 2))
          (fun _ ↦ fastSwapRegretAlg_isCausalOnlineAlg (ε / 2))
          T_hor (fastSwapRegretT_pos N (ε / 2)) K).toOuterMeasure
          {σ | (efgToNormalFormGame T).IsApproxCE ε σ} := by
      have hset : {tm : TimeM ℕ (Convexity.StdSimplex ℝ
            (∀ i : Fin m, PureStrategy (fun _ ↦ Fin Φ) (fun _ _ ↦ Fin n) i)) |
            IsApproxNFCE T ε tm.ret} =
          TimeM.ret ⁻¹' {σ | (efgToNormalFormGame T).IsApproxCE ε σ} := by
        ext tm; exact isApproxNFCE_iff_normalForm T ε tm.ret
      rw [hset, ← PMF.toOuterMeasure_map_apply, efgProtocolTimed_map_ret hn_pos C₀ hbd hpr ε]
    rw [hmap]
    have hswap : ∀ i : Fin m,
        ∀ (r : ℕ → PureStrategy (fun _ ↦ Fin Φ) (fun _ _ ↦ Fin n) i → ℝ),
          (∀ t < T_hor, ∀ a, r t a ∈ Set.Icc (0 : ℝ) 1) →
          swapRegret (fastSwapRegretAlg (ε / 2) r) r T_hor ≤ (ε / 2) * T_hor := fun i r hr ↦ by
      have hcard : Fintype.card (PureStrategy (fun _ ↦ Fin Φ) (fun _ _ ↦ Fin n) i) = N := by
        simp [PureStrategy, N]
      have hmain := fastSwapRegretAlg_swapRegret_le
        (ι := PureStrategy (fun _ ↦ Fin Φ) (fun _ _ ↦ Fin n) i) (by omega)
        (show 0 < ε / 2 by linarith) (show ε / 2 ≤ 1 by linarith)
        (by simpa only [hcard] using hr)
      simpa only [hcard] using hmain
    have hprob := samplingProtocol_isApproxCE_prob_ge (efgToNormalFormGame_isUnitBounded hbd)
      (fun _ ↦ fastSwapRegretAlg (ε / 2))
      (fun _ ↦ fastSwapRegretAlg_isCausalOnlineAlg (ε / 2))
      (fastSwapRegretT_pos N (ε / 2)) (efgSamples_pos C₀ m Φ n ε) hε0.le hswap
    have hsumcard :
        ∑ i : Fin m, (Fintype.card (PureStrategy (fun _ ↦ Fin Φ) (fun _ _ ↦ Fin n) i) : ℝ) =
          (m : ℝ) * ((n ^ Φ : ℕ) : ℝ) := by
      simp [PureStrategy]
    rw [hsumcard] at hprob
    have hfail := efg_failure_le_superpoly hC₀pos hm hΦ hn hε0 hε1 hT_le
    linarith

end EFGPTAS

end

end Papers.arxiv_2310_19647
