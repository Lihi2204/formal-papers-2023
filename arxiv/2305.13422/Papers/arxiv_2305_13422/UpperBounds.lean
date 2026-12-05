module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: António Girão, Freddie Illingworth, Lukas
   Michel, Michael Savery, Alex Scott, "Flashes and Rainbows in Tournaments", arXiv:2305.13422,
   https://arxiv.org/abs/2305.13422, DOI: https://doi.org/10.1007/s00493-024-00090-7. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2305_13422.RobustThreshold

import PaperLib.Combinatorics.Digraph.FeedbackOrdering
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Recursive and Polynomial-in-`k` Upper Bounds for Walk-Ramsey Numbers

This module formalizes the Section 2 upper-bound recurrences for the tournament walk-Ramsey number
`t(l, k)` and the out-color-bounded in-robustness threshold `g(l, k, r)`, proves the `k = 1`
boundary counterexamples to the unguarded `1 ≤ k` asymptotic formulations in the source paper, and
establishes the repaired polynomial-in-`k` upper bounds on `t(l, k)`, `g(l, k, r)`, and `f(l, k)`
on the sharp domain `1 ≤ l`, `2 ≤ k`:

1. **Recursive upper bounds**:
   - `tournamentWalkRamseyNumber_le_recursive`: for `2 ≤ k`, `1 ≤ r`, `r < k`,
     `t(l, k) ≤ t(l, k - 1) + g(l, k, r - 1) + 1 + 2 * (k - 1) * l ^ r * t(l, k - r)`.
   - `inRobustThreshold_le_recursive`: for `1 ≤ r`,
     `g(l, k, r) ≤ g(l, k, r - 1) + 1 + 2 * (k - 1) * r * l * t(l, r)`.
2. **Source discrepancy counterexamples at `k = 1`**:
   - `not_forall_pos_tournamentWalkRamseyNumber_le_log_pow` and
     `not_forall_pos_transitiveWalkRamseyNumber_le_log_pow`, showing that for every
     `ε > 0` and every `D : ℝ`, the bound `D * k * (log k) ^ (1 + ε) * l ^ (k - 1)` fails at
     `l = 1, k = 1` since `Real.log 1 = 0`.
3. **Repaired polynomial-in-`k` upper bounds (`1 ≤ l`, `2 ≤ k`)**:
   - `exists_const_tournamentWalkRamseyNumber_and_inRobustThreshold_le`,
   - `exists_const_tournamentWalkRamseyNumber_le`, and
   - `exists_const_transitiveWalkRamseyNumber_le`.
4. **Concrete `[Nontrivial]` witnesses**:
   - `exists_upperBounds_witnesses`.

## Main declarations

- Recursive upper bounds: `tournamentWalkRamseyNumber_le_recursive`,
  `inRobustThreshold_le_recursive`
- Boundary counterexamples at `k = 1`:
  `not_forall_pos_tournamentWalkRamseyNumber_le_log_pow`,
  `not_forall_pos_transitiveWalkRamseyNumber_le_log_pow`
- Repaired polynomial-in-`k` bounds:
  `exists_const_tournamentWalkRamseyNumber_and_inRobustThreshold_le`,
  `exists_const_tournamentWalkRamseyNumber_le`,
  `exists_const_transitiveWalkRamseyNumber_le`
- Concrete witnesses: `exists_upperBounds_witnesses`

## Source correspondence

- `main.tex`:
  - `\label{lem:trecursiveupperbound}` (lines 330–366):
    `tournamentWalkRamseyNumber_le_recursive`.
  - `\label{lem:grecursiveupperbound}` (lines 370–396):
    `inRobustThreshold_le_recursive`.
  - `\label{cor:tgupperbounds}` (lines 400–452):
    `exists_const_tournamentWalkRamseyNumber_and_inRobustThreshold_le` (repaired to `2 ≤ k`).
  - `\label{thm:tupperbound}` (lines 242–247):
    `exists_const_tournamentWalkRamseyNumber_le` (repaired to `2 ≤ k`).
  - `\label{thm:fupperbound}` (lines 209–214):
    `exists_const_transitiveWalkRamseyNumber_le` (repaired to `2 ≤ k`).

## Formalization Notes

- In `main.tex` lines 209–214,
  lines 242–247, and lines 400–405,
  the bounds `f(l, k) ≤ D_ε * k * (log k)^(1 + ε) * l^(k - 1)` and
  `t(l, k) ≤ D_ε * k * (log k)^(1 + ε) * l^(k - 1)` are stated for all positive integers `l, k ≥ 1`.
  At `k = 1`, `log 1 = 0` and `(0 : ℝ) ^ (1 + ε) = 0` for `ε > 0`, making the right-hand side `0`
  while `f(l, 1) = t(l, 1) = 1`.
  We formalize explicit counterexamples
  (`not_forall_pos_tournamentWalkRamseyNumber_le_log_pow`,
  `not_forall_pos_transitiveWalkRamseyNumber_le_log_pow`) and prove the sharp repaired
  statements on `1 ≤ l`, `2 ≤ k`, also guarding the `r = 1` and `k - r = 1` edge cases in the
  inductive proof (where `t(l, 1) = 1` must be used directly rather than invoking the inductive
  hypothesis at `k' = 1`).
-/

@[expose] public section

open TauCeti _root_.Digraph PaperLib.Digraph

namespace Papers.arxiv_2305_13422

/-! ### 1. Shared Prefix and Color-Fiber Helpers -/

section Helpers

private lemma card_le_mul_of_cover {α ι : Type*} {U : Finset α} {I : Finset ι}
    {F : ι → Finset α} (hcov : ∀ u ∈ U, ∃ i ∈ I, u ∈ F i) {M : ℕ}
    (hbound : ∀ i ∈ I, (F i).card ≤ M) : U.card ≤ I.card * M := by
  classical
  have hsub : U ⊆ I.biUnion F := fun u hu ↦ by
    obtain ⟨i, hi, huF⟩ := hcov u hu
    exact Finset.mem_biUnion.mpr ⟨i, hi, huF⟩
  calc U.card ≤ (I.biUnion F).card := Finset.card_le_card hsub
    _ ≤ ∑ i ∈ I, (F i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ I, M := Finset.sum_le_sum hbound
    _ = I.card * M := by simp

private lemma mem_walkColors_walkMapInduce_exists {V κ : Type*} {D : Digraph V}
    (c : TauCeti.Assignment D.AdjHom κ) {S : Set V} {s t : S}
    (w : TauCeti.ArrowWalk (D.induce S).AdjHom s t) {b : κ}
    (hb : b ∈ walkColors c (walkMapInduce w)) :
    ∃ (x y : S) (h : D.Adj x.1 y.1), c ⟨h⟩ = b := by
  induction w with
  | nil => simp at hb
  | @cons x y p e ih =>
    simp only [walkMapInduce_cons, walkColors_cons, List.mem_append, List.mem_singleton] at hb
    rcases hb with hp | rfl
    · exact ih hp
    · exact ⟨x, y, induce_adj.mp e.down, rfl⟩

private lemma ncard_le_inRobustThreshold_add_two_mul_outDegree {V κ : Type*} [Fintype V]
    {T : Digraph V} (hT : T.IsTournament) {c : TauCeti.Assignment T.AdjHom κ} {l k r' B : ℕ}
    {S : Set V} (hnoF : ¬ HasFlash T c l) (hnoR : ¬ HasRainbow T c k)
    (houtS : ∀ v ∈ S, (outColorSet T c v).ncard ≤ k - 1)
    (hdeg : ∀ v ∈ S, IsInRobust T c r' v → T.outDegree v ≤ B) :
    S.ncard ≤ inRobustThreshold l k r' + 1 + 2 * B := by
  classical
  have hcard_induce_le : ∀ (A : Set V), A ⊆ S →
      (∀ v : A, ¬ IsInRobust (T.induce A) (Assignment.induce c A) r' v) →
      A.ncard ≤ inRobustThreshold l k r' := by
    intro A hAS hnoRobA
    have houtA : ∀ v : A, (outColorSet (T.induce A) (Assignment.induce c A) v).ncard ≤ k - 1 :=
      fun v ↦ (Set.ncard_le_ncard (outColorSet_induce_subset c A v)
        (outColorSet_finite T c v.1)).trans (houtS v.1 (hAS v.2))
    have hnoFA : ¬ HasFlash (T.induce A) (Assignment.induce c A) l :=
      fun hF ↦ hnoF (HasFlash.of_induce hF)
    have hnoRA : ¬ HasRainbow (T.induce A) (Assignment.induce c A) k :=
      fun hR ↦ hnoR (HasRainbow.of_induce hR)
    have hcard := card_le_inRobustThreshold_of_not_hasFlash_not_hasRainbow_not_isInRobust
      (hT.induce A) houtA hnoFA hnoRA hnoRobA
    simpa [Set.ncard_eq_toFinset_card', Fintype.card_coe] using hcard
  by_cases hhas : ∃ v : S, IsInRobust (T.induce S) (Assignment.induce c S) r' v
  · obtain ⟨e, he⟩ := (T.induce S).exists_isMaxForwardOrdering
    let m : ℕ := Fintype.card S
    let P : Set V → Prop := fun A ↦ ∃ v : A, IsInRobust (T.induce A) (Assignment.induce c A) r' v
    have hP0 : ¬ P ∅ := fun ⟨v, _⟩ ↦ v.2
    obtain ⟨t, ht1, htm, hPt, hmin⟩ := exists_minimal_prefixSet_pos e P hP0 hhas
    have hprev : (prefixSet e (t - 1)).ncard ≤ inRobustThreshold l k r' :=
      hcard_induce_le (prefixSet e (t - 1)) (prefixSet_subset e (t - 1)) (fun v hv ↦
        hmin (t - 1) (by omega) ⟨v, hv⟩)
    have ht_le : t - 1 ≤ inRobustThreshold l k r' := by
      rwa [ncard_prefixSet_of_le e (by omega)] at hprev
    obtain ⟨v, hvRob⟩ := hPt
    have hvS : v.1 ∈ S := prefixSet_subset e t v.2
    have hvRobT : IsInRobust T c r' v.1 := IsInRobust.of_induce hvRob
    obtain ⟨i, hi, hveq⟩ := (mem_prefixSet_iff e t v.1).mp v.2
    have hm_le : m ≤ t + 2 * T.outDegree v.1 := by
      rw [← hveq]; exact he.card_le_add_two_mul_outDegree_induce hT hi
    have hdeg_v : T.outDegree v.1 ≤ B := hdeg v.1 hvS hvRobT
    have hS_ncard : S.ncard = m := by
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    omega
  · push Not at hhas
    exact (hcard_induce_le S subset_rfl hhas).trans (by omega)

private lemma outDegree_le_mul_of_color_fiber_bound {V κ : Type*} [Fintype V] {T : Digraph V}
    (c : TauCeti.Assignment T.AdjHom κ) {v : V} {d M : ℕ}
    (hout : (outColorSet T c v).ncard ≤ d)
    (hfib : ∀ a ∈ outColorSet T c v,
      ({u : V | ∃ h : T.Adj v u, c ⟨h⟩ = a} : Set V).ncard ≤ M) :
    T.outDegree v ≤ d * M := by
  classical
  let U : Finset V := Finset.univ.filter fun u : V ↦ T.Adj v u
  let I : Finset κ := (outColorSet_finite T c v).toFinset
  let F : κ → Finset V := fun a ↦ Finset.univ.filter fun u : V ↦ ∃ h : T.Adj v u, c ⟨h⟩ = a
  have hU_eq : U.card = T.outDegree v := by
    rw [outDegree_eq_ncard, ← Set.ncard_coe_finset]
    congr 1; ext u; simp [U, mem_outNeighborSet_iff]
  have hI_eq : I.card = (outColorSet T c v).ncard := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  have hcov : ∀ u ∈ U, ∃ a ∈ I, u ∈ F a := by
    intro u hu
    have hvu : T.Adj v u := (Finset.mem_filter.mp hu).2
    refine ⟨c ⟨hvu⟩, (Set.Finite.mem_toFinset _).mpr (mem_outColorSet_iff.mpr ⟨u, hvu, rfl⟩),
      Finset.mem_filter.mpr ⟨Finset.mem_univ u, hvu, rfl⟩⟩
  have hbound : ∀ a ∈ I, (F a).card ≤ M := by
    intro a ha
    have ha' : a ∈ outColorSet T c v := (Set.Finite.mem_toFinset _).mp ha
    have hF_eq : (F a).card = ({u : V | ∃ h : T.Adj v u, c ⟨h⟩ = a} : Set V).ncard := by
      rw [← Set.ncard_coe_finset]; congr 1; ext u; simp [F]
    rw [hF_eq]
    exact hfib a ha'
  calc T.outDegree v = U.card := hU_eq.symm
    _ ≤ I.card * M := card_le_mul_of_cover hcov hbound
    _ = (outColorSet T c v).ncard * M := by rw [hI_eq]
    _ ≤ d * M := Nat.mul_le_mul_right M hout

end Helpers

/-! ### 2. Recursive Upper Bounds for `t(l, k)` and `g(l, k, r)` -/

section RecursiveBounds

/-- **Recursive upper bound for tournament walk-Ramsey numbers**: for all `l, k, r : ℕ` with
`2 ≤ k`, `1 ≤ r`, and `r < k`,
`t(l, k) ≤ t(l, k - 1) + g(l, k, r - 1) + 1 + 2 * (k - 1) * l ^ r * t(l, k - r)`. -/
theorem tournamentWalkRamseyNumber_le_recursive {l k r : ℕ} (hk : 2 ≤ k) (hr : 1 ≤ r)
    (hrk : r < k) :
    tournamentWalkRamseyNumber l k ≤
      tournamentWalkRamseyNumber l (k - 1) + inRobustThreshold l k (r - 1) + 1 +
        2 * (k - 1) * l ^ r * tournamentWalkRamseyNumber l (k - r) := by
  rcases Nat.eq_zero_or_pos l with rfl | hl1
  · simp
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hl1) with rfl | hl2
  · rw [tournamentWalkRamseyNumber_one_left (by omega),
      tournamentWalkRamseyNumber_one_left (by omega)]
    omega
  classical
  have hl0 : 0 < l := by omega
  let n : ℕ := tournamentWalkRamseyNumber l k
  have hnot : ¬ IsTournamentWalkRamsey n l k := le_tournamentWalkRamseyNumber_iff.mp le_rfl
  rw [isTournamentWalkRamsey_iff] at hnot
  push Not at hnot
  obtain ⟨T, hT, c, hnoF, hnoR⟩ := hnot
  let R : Set (Fin n) := {v : Fin n | ¬ HasRainbowEndingAt T c v (k - 1)}
  let S : Set (Fin n) := Rᶜ
  have hR_le : R.ncard ≤ tournamentWalkRamseyNumber l (k - 1) := by
    have hnoFR : ¬ HasFlash (T.induce R) (Assignment.induce c R) l :=
      fun hF ↦ hnoF (HasFlash.of_induce hF)
    have hnoRR : ¬ HasRainbow (T.induce R) (Assignment.induce c R) (k - 1) := by
      intro hR
      obtain ⟨v, hv⟩ := (hasRainbow_iff_exists_hasRainbowEndingAt _ (k - 1)).mp hR
      exact v.2 (HasRainbowEndingAt.of_induce hv)
    simpa [Set.ncard_eq_toFinset_card', Fintype.card_coe] using
      card_le_tournamentWalkRamseyNumber_of_not_hasFlash_not_hasRainbow (hT.induce R) hnoFR hnoRR
  have houtS : ∀ v ∈ S, (outColorSet T c v).ncard ≤ k - 1 := by
    intro v hv
    have hrain : HasRainbowEndingAt T c v (k - 1) := by
      by_contra h; exact hv h
    exact (outColorSet_finite_and_ncard_le_of_hasRainbowEndingAt hnoR (by omega : 1 ≤ k) hrain).2
  have hdeg : ∀ v ∈ S, IsInRobust T c (r - 1) v →
      T.outDegree v ≤ (k - 1) * (l ^ r * tournamentWalkRamseyNumber l (k - r)) := by
    intro v hv hrob
    refine outDegree_le_mul_of_color_fiber_bound c (houtS v hv) fun a _ ↦ ?_
    obtain ⟨s, w, hlen, hrain, havoid⟩ :=
      hasRainbowAvoidingEndingAt_iff.mp (isInRobust_iff.mp hrob a)
    let C : Finset ℕ := insert a (walkColors c w).toFinset
    have hC_card : C.card = r := by
      have ha_not : a ∉ (walkColors c w).toFinset := by simpa using havoid
      rw [Finset.card_insert_of_notMem ha_not,
        List.toFinset_card_of_nodup (isWalkRainbow_iff c w |>.mp hrain),
        length_walkColors, hlen]
      omega
    let Ua : Finset (Fin n) := Finset.univ.filter fun u : Fin n ↦ ∃ h : T.Adj v u, c ⟨h⟩ = a
    let I : Finset (C → Fin l) := Finset.univ
    let F : (C → Fin l) → Finset (Fin n) := fun m ↦
      Ua.filter fun u ↦ ∀ b : C, flashPotential T c l b.1 u = (m b).1
    have hcov : ∀ u ∈ Ua, ∃ m ∈ I, u ∈ F m := by
      intro u hu
      let m : C → Fin l := fun b ↦ ⟨flashPotential T c l b.1 u, flashPotential_lt c hl0 b.1 u⟩
      exact ⟨m, Finset.mem_univ m, Finset.mem_filter.mpr ⟨hu, fun _ ↦ rfl⟩⟩
    have hbound : ∀ m ∈ I, (F m).card ≤ tournamentWalkRamseyNumber l (k - r) := by
      intro m _
      let Fm : Set (Fin n) := (F m : Set (Fin n))
      have hnoFm : ¬ HasFlash (T.induce Fm) (Assignment.induce c Fm) l :=
        fun hF ↦ hnoF (HasFlash.of_induce hF)
      have hnoRm : ¬ HasRainbow (T.induce Fm) (Assignment.induce c Fm) (k - r) := by
        intro hR
        obtain ⟨u₀, t₀, p, hplen, hprain⟩ := hasRainbow_iff.mp hR
        let p' : TauCeti.ArrowWalk T.AdjHom u₀.1 t₀.1 := walkMapInduce p
        have hp'rain : IsWalkRainbow c p' := (isWalkRainbow_mapInduce_iff c p).mpr hprain
        have hp'avoid : ∀ b ∈ walkColors c p', b ∉ C := by
          intro b hb hbC
          obtain ⟨x, y, hxy, hcxy⟩ := mem_walkColors_walkMapInduce_exists c p hb
          have hfx : flashPotential T c l b x.1 = (m ⟨b, hbC⟩).1 :=
            (Finset.mem_filter.mp x.2).2 ⟨b, hbC⟩
          have hfy : flashPotential T c l b y.1 = (m ⟨b, hbC⟩).1 :=
            (Finset.mem_filter.mp y.2).2 ⟨b, hbC⟩
          exact (flashPotential_lt_of_adj hl2 hnoF hxy hcxy).ne (hfx.trans hfy.symm)
        have hu₀Ua : u₀.1 ∈ Ua := (Finset.mem_filter.mp u₀.2).1
        obtain ⟨hvu, hcvu⟩ := (Finset.mem_filter.mp hu₀Ua).2
        refine hnoR (hasRainbow_iff.mpr ⟨s, t₀.1, (w.cons ⟨hvu⟩).comp p', ?_, ?_⟩)
        · rw [← length_walkColors c, walkColors_comp, walkColors_cons, List.length_append,
            List.length_append, length_walkColors, length_walkColors, hlen,
            length_walkMapInduce, hplen]
          simp; omega
        · rw [isWalkRainbow_cons_comp_iff]
          refine ⟨hrain, hp'rain, hcvu ▸ havoid,
            fun hm ↦ hp'avoid (c ⟨hvu⟩) hm (hcvu ▸ Finset.mem_insert_self a _), ?_⟩
          intro b hbw hbp
          exact hp'avoid b hbp (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hbw))
      simpa [Fm, Fintype.card_coe] using
        card_le_tournamentWalkRamseyNumber_of_not_hasFlash_not_hasRainbow
          (hT.induce Fm) hnoFm hnoRm
    have hUa_eq : ({u : Fin n | ∃ h : T.Adj v u, c ⟨h⟩ = a} : Set (Fin n)).ncard = Ua.card := by
      rw [← Set.ncard_coe_finset]; congr 1; ext u; simp [Ua]
    have hI_card : I.card = l ^ r := by simp [I, hC_card]
    rw [hUa_eq]
    exact (card_le_mul_of_cover hcov hbound).trans (by rw [hI_card])
  have hS_le := ncard_le_inRobustThreshold_add_two_mul_outDegree hT hnoF hnoR houtS hdeg
  have htot : R.ncard + S.ncard = n := by simpa [S] using Set.ncard_add_ncard_compl R
  change n ≤ _
  have hmul : 2 * ((k - 1) * (l ^ r * tournamentWalkRamseyNumber l (k - r))) =
      2 * (k - 1) * l ^ r * tournamentWalkRamseyNumber l (k - r) := by ring
  omega

/-- **Recursive upper bound for the in-robustness threshold**:
for all `l, k, r : ℕ` with `1 ≤ r`,
`g(l, k, r) ≤ g(l, k, r - 1) + 1 + 2 * (k - 1) * r * l * t(l, r)`. -/
theorem inRobustThreshold_le_recursive {l k r : ℕ} (hr : 1 ≤ r) :
    inRobustThreshold l k r ≤
      inRobustThreshold l k (r - 1) + 1 + 2 * (k - 1) * r * l * tournamentWalkRamseyNumber l r := by
  rcases Nat.eq_zero_or_pos l with rfl | hl1
  · simp
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · simp
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hl1) with rfl | hl2
  · exact (inRobustThreshold_one_left k r).trans (by omega)
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk1) with rfl | hk2
  · exact (inRobustThreshold_one_mid l r).trans (by omega)
  classical
  have hl0 : 0 < l := by omega
  let n : ℕ := inRobustThreshold l k r
  have hnot : ¬ IsOutColorBoundedRobustRamsey n l k r := le_inRobustThreshold_iff.mp le_rfl
  rw [isOutColorBoundedRobustRamsey_iff] at hnot
  push Not at hnot
  obtain ⟨T, hT, c, hout, hnoF, hnoR, hnoRob⟩ := hnot
  have hdeg : ∀ v ∈ (Set.univ : Set (Fin n)), IsInRobust T c (r - 1) v →
      T.outDegree v ≤ (k - 1) * (r * l * tournamentWalkRamseyNumber l r) := by
    intro v _ hrob
    refine outDegree_le_mul_of_color_fiber_bound c (hout v) fun a _ ↦ ?_
    obtain ⟨s, w, hlen, hrain, havoid⟩ :=
      hasRainbowAvoidingEndingAt_iff.mp (isInRobust_iff.mp hrob a)
    let C : Finset ℕ := insert a (walkColors c w).toFinset
    have hC_card : C.card = r := by
      have ha_not : a ∉ (walkColors c w).toFinset := by simpa using havoid
      rw [Finset.card_insert_of_notMem ha_not,
        List.toFinset_card_of_nodup (isWalkRainbow_iff c w |>.mp hrain),
        length_walkColors, hlen]
      omega
    let Ua : Finset (Fin n) := Finset.univ.filter fun u : Fin n ↦ ∃ h : T.Adj v u, c ⟨h⟩ = a
    let I : Finset (ℕ × Fin l) := C ×ˢ (Finset.univ : Finset (Fin l))
    let F : ℕ × Fin l → Finset (Fin n) := fun p ↦
      Ua.filter fun u ↦ ¬ HasRainbowAvoidingEndingAt T c u r p.1 ∧
        flashPotential T c l p.1 u = p.2.1
    have hcov : ∀ u ∈ Ua, ∃ p ∈ I, u ∈ F p := by
      intro u hu
      obtain ⟨hvu, hcvu⟩ := (Finset.mem_filter.mp hu).2
      have hnotRobU : ¬ IsInRobust T c r u := hnoRob u
      rw [isInRobust_iff] at hnotRobU
      push Not at hnotRobU
      obtain ⟨b, hb⟩ := hnotRobU
      have hbC : b ∈ C := by
        by_contra hbnot
        have hnot_w : b ∉ walkColors c (w.cons ⟨hvu⟩) := by
          rw [walkColors_cons, List.mem_append, List.mem_singleton]
          rintro (hbw | rfl)
          · exact hbnot (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hbw))
          · exact hbnot (hcvu ▸ Finset.mem_insert_self a _)
        refine hb (hasRainbowAvoidingEndingAt_iff.mpr ⟨s, w.cons ⟨hvu⟩, ?_, ?_, hnot_w⟩)
        · simp [hlen]; omega
        · exact (isWalkRainbow_cons_iff c w ⟨hvu⟩).mpr ⟨hrain, hcvu ▸ havoid⟩
      let m : Fin l := ⟨flashPotential T c l b u, flashPotential_lt c hl0 b u⟩
      exact ⟨(b, m), Finset.mem_product.mpr ⟨hbC, Finset.mem_univ m⟩,
        Finset.mem_filter.mpr ⟨hu, hb, rfl⟩⟩
    have hbound : ∀ p ∈ I, (F p).card ≤ tournamentWalkRamseyNumber l r := by
      intro p _
      let Fp : Set (Fin n) := (F p : Set (Fin n))
      have hnoFp : ¬ HasFlash (T.induce Fp) (Assignment.induce c Fp) l :=
        fun hF ↦ hnoF (HasFlash.of_induce hF)
      have hnoRp : ¬ HasRainbow (T.induce Fp) (Assignment.induce c Fp) r := by
        intro hR
        obtain ⟨s₀, u₀, q, hqlen, hqrain⟩ := hasRainbow_iff.mp hR
        let q' : TauCeti.ArrowWalk T.AdjHom s₀.1 u₀.1 := walkMapInduce q
        have hq'rain : IsWalkRainbow c q' := (isWalkRainbow_mapInduce_iff c q).mpr hqrain
        have hq'avoid : p.1 ∉ walkColors c q' := by
          intro hmem
          obtain ⟨x, y, hxy, hcxy⟩ := mem_walkColors_walkMapInduce_exists c q hmem
          have hfx : flashPotential T c l p.1 x.1 = p.2.1 := (Finset.mem_filter.mp x.2).2.2
          have hfy : flashPotential T c l p.1 y.1 = p.2.1 := (Finset.mem_filter.mp y.2).2.2
          exact (flashPotential_lt_of_adj hl2 hnoF hxy hcxy).ne (hfx.trans hfy.symm)
        exact (Finset.mem_filter.mp u₀.2).2.1 (hasRainbowAvoidingEndingAt_iff.mpr
          ⟨s₀.1, q', by simpa [q'] using hqlen, hq'rain, hq'avoid⟩)
      simpa [Fp, Fintype.card_coe] using
        card_le_tournamentWalkRamseyNumber_of_not_hasFlash_not_hasRainbow
          (hT.induce Fp) hnoFp hnoRp
    have hUa_eq : ({u : Fin n | ∃ h : T.Adj v u, c ⟨h⟩ = a} : Set (Fin n)).ncard = Ua.card := by
      rw [← Set.ncard_coe_finset]; congr 1; ext u; simp [Ua]
    have hI_card : I.card = r * l := by
      simp [I, hC_card]
    rw [hUa_eq]
    exact (card_le_mul_of_cover hcov hbound).trans (by rw [hI_card])
  have huniv := ncard_le_inRobustThreshold_add_two_mul_outDegree hT hnoF hnoR
    (S := (Set.univ : Set (Fin n))) (fun v _ ↦ hout v) hdeg
  have hcard_univ : (Set.univ : Set (Fin n)).ncard = n := by simp
  rw [hcard_univ] at huniv
  change n ≤ _
  have hmul : 2 * ((k - 1) * (r * l * tournamentWalkRamseyNumber l r)) =
      2 * (k - 1) * r * l * tournamentWalkRamseyNumber l r := by ring
  omega

end RecursiveBounds

/-! ### 3. Source Discrepancy Counterexamples at `k = 1` -/

section BoundaryCounterexamples

/-- **Source erratum counterexample (`\label{thm:fupperbound}` at `k = 1`)**: for every `ε > 0`
and every constant `D : ℝ`, the bound `f(l, k) ≤ D * k * (log k) ^ (1 + ε) * l ^ (k - 1)` cannot
hold for all `1 ≤ l, 1 ≤ k`, because at `l = 1, k = 1` the right-hand side vanishes while
`f(1, 1) = 1`. -/
theorem not_forall_pos_transitiveWalkRamseyNumber_le_log_pow {ε : ℝ} (hε : 0 < ε) (D : ℝ) :
    ¬ ∀ l k : ℕ, 1 ≤ l → 1 ≤ k →
      (transitiveWalkRamseyNumber l k : ℝ) ≤
        D * (k : ℝ) * (Real.log k) ^ (1 + ε) * (l : ℝ) ^ (k - 1) := by
  intro h
  have h1 := h 1 1 le_rfl le_rfl
  rw [transitiveWalkRamseyNumber_one_left le_rfl] at h1
  have hpow : (0 : ℝ) ^ (1 + ε) = 0 := Real.zero_rpow (by linarith)
  simp only [Nat.cast_one, Real.log_one, hpow, mul_zero, zero_mul] at h1
  linarith

/-- **Source erratum counterexample (`\label{thm:tupperbound}` at `k = 1`)**: for every `ε > 0`
and every constant `D : ℝ`, the bound `t(l, k) ≤ D * k * (log k) ^ (1 + ε) * l ^ (k - 1)` cannot
hold for all `1 ≤ l, 1 ≤ k`, because at `l = 1, k = 1` the right-hand side vanishes while
`t(1, 1) = 1`. -/
theorem not_forall_pos_tournamentWalkRamseyNumber_le_log_pow {ε : ℝ} (hε : 0 < ε) (D : ℝ) :
    ¬ ∀ l k : ℕ, 1 ≤ l → 1 ≤ k →
      (tournamentWalkRamseyNumber l k : ℝ) ≤
        D * (k : ℝ) * (Real.log k) ^ (1 + ε) * (l : ℝ) ^ (k - 1) := by
  intro h
  exact not_forall_pos_transitiveWalkRamseyNumber_le_log_pow hε D fun l k hl hk ↦
    (Nat.cast_le.mpr (transitiveWalkRamseyNumber_le_tournamentWalkRamseyNumber l k)).trans
      (h l k hl hk)

end BoundaryCounterexamples

/-! ### 4. Polynomial-in-`k` Upper Bounds for `t(l, k)`, `g(l, k, r)`, and `f(l, k)` -/

section PolynomialBounds

private lemma tournamentWalkRamseyNumber_le_recursive_simplified {l k r : ℕ} (hl : 1 ≤ l)
    (hk : 2 ≤ k) (hr : 1 ≤ r) (hrk : r < k) :
    (tournamentWalkRamseyNumber l k : ℝ) ≤
      (tournamentWalkRamseyNumber l (k - 1) : ℝ) + (inRobustThreshold l k (r - 1) : ℝ) +
        2 * (k : ℝ) * (l : ℝ) ^ r * (tournamentWalkRamseyNumber l (k - r) : ℝ) := by
  have hrec := tournamentWalkRamseyNumber_le_recursive (l := l) hk hr hrk
  have h1l : 1 ≤ l ^ r := Nat.one_le_pow r l hl
  have h1t : 1 ≤ tournamentWalkRamseyNumber l (k - r) :=
    (Nat.one_le_pow _ l hl).trans (pow_le_tournamentWalkRamseyNumber hl (by omega))
  have hprod : 1 ≤ l ^ r * tournamentWalkRamseyNumber l (k - r) := Nat.mul_pos h1l h1t
  have hnat : tournamentWalkRamseyNumber l k ≤
      tournamentWalkRamseyNumber l (k - 1) + inRobustThreshold l k (r - 1) +
        2 * k * l ^ r * tournamentWalkRamseyNumber l (k - r) := by
    have hk_eq : k = (k - 1) + 1 := by omega
    have hstep : 1 + 2 * (k - 1) * l ^ r * tournamentWalkRamseyNumber l (k - r) ≤
        2 * k * l ^ r * tournamentWalkRamseyNumber l (k - r) := by
      have hexp : 2 * k * l ^ r * tournamentWalkRamseyNumber l (k - r) =
          2 * (k - 1) * l ^ r * tournamentWalkRamseyNumber l (k - r) +
            2 * (l ^ r * tournamentWalkRamseyNumber l (k - r)) := by
        nth_rw 1 [hk_eq]; ring
      omega
    omega
  exact_mod_cast hnat

private lemma inRobustThreshold_le_recursive_simplified {l k r : ℕ} (hl : 1 ≤ l) (hk : 2 ≤ k)
    (hr : 1 ≤ r) (hrk : r < k) :
    (inRobustThreshold l k r : ℝ) ≤
      (inRobustThreshold l k (r - 1) : ℝ) +
        2 * (k : ℝ) ^ 2 * (l : ℝ) * (tournamentWalkRamseyNumber l r : ℝ) := by
  have hrec := inRobustThreshold_le_recursive (l := l) (k := k) hr
  have h1t : 1 ≤ tournamentWalkRamseyNumber l r :=
    (Nat.one_le_pow _ l hl).trans (pow_le_tournamentWalkRamseyNumber hl hr)
  have hprod : 1 ≤ l * tournamentWalkRamseyNumber l r := Nat.mul_pos hl h1t
  have hkr : (k - 1) * r + 1 ≤ k ^ 2 := by
    have hrle : r ≤ k - 1 := by omega
    have h1 : (k - 1) * r ≤ (k - 1) * (k - 1) := Nat.mul_le_mul_left (k - 1) hrle
    have h2 : (k - 1) * (k - 1) + 1 ≤ k * k := by
      cases k with
      | zero => omega
      | succ m => simp only [Nat.add_sub_cancel]; nlinarith only []
    simpa [sq] using Nat.le_trans (Nat.add_le_add_right h1 1) h2
  have hnat : inRobustThreshold l k r ≤
      inRobustThreshold l k (r - 1) + 2 * k ^ 2 * l * tournamentWalkRamseyNumber l r := by
    have hstep : 1 + 2 * (k - 1) * r * l * tournamentWalkRamseyNumber l r ≤
        2 * k ^ 2 * l * tournamentWalkRamseyNumber l r := by
      have h1 : 1 + 2 * (k - 1) * r * l * tournamentWalkRamseyNumber l r ≤
          2 * ((k - 1) * r + 1) * (l * tournamentWalkRamseyNumber l r) := by
        have hexp : 2 * ((k - 1) * r + 1) * (l * tournamentWalkRamseyNumber l r) =
            2 * (k - 1) * r * l * tournamentWalkRamseyNumber l r +
              2 * (l * tournamentWalkRamseyNumber l r) := by ring
        omega
      have h2 : 2 * ((k - 1) * r + 1) * (l * tournamentWalkRamseyNumber l r) ≤
          2 * k ^ 2 * (l * tournamentWalkRamseyNumber l r) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hkr)
      have hmul : 2 * k ^ 2 * (l * tournamentWalkRamseyNumber l r) =
          2 * k ^ 2 * l * tournamentWalkRamseyNumber l r := by ring
      omega
    omega
  exact_mod_cast hnat

private lemma exists_threshold_log_poly {ε : ℝ} (hε : 0 < ε) :
    ∃ k₀ : ℕ, 16 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k →
      3 * Real.log k + 5 ≤ (k : ℝ) - 1 ∧
      8 * (3 * Real.log k + 5) * (Real.log (3 * Real.log k + 5)) ^ (1 + ε) ≤
        (Real.log k) ^ (1 + ε) := by
  let δ : ℝ := ε / (1 + ε)
  have h1ε : 0 < 1 + ε := by linarith
  have hδ_pos : 0 < δ := div_pos hε h1ε
  have hδ_le1 : δ ≤ 1 := (div_le_one h1ε).mpr (by linarith)
  have hbound₁ : ∀ᶠ x : ℝ in Filter.atTop, ‖Real.log x‖ ≤ (1 / 128 : ℝ) * ‖x ^ δ‖ :=
    (isLittleO_log_rpow_atTop hδ_pos).bound (by norm_num)
  have hbound₂ : ∀ᶠ x : ℝ in Filter.atTop, ‖Real.log x‖ ≤ (1 / 6 : ℝ) * ‖x ^ (1 : ℝ)‖ :=
    (isLittleO_log_rpow_atTop zero_lt_one).bound (by norm_num)
  rw [Filter.eventually_atTop] at hbound₁ hbound₂
  obtain ⟨M₁, hM₁⟩ := hbound₁
  obtain ⟨M₂, hM₂⟩ := hbound₂
  let Y : ℝ := max 5 (max M₁ 1 / 4)
  let k₀ : ℕ := max 16 (max ⌈Real.exp Y⌉₊ (max ⌈M₂⌉₊ 12))
  refine ⟨k₀, le_max_left _ _, fun k hk ↦ ?_⟩
  have hk16 : (16 : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast (le_max_left 16 _).trans hk
  have hk12 : (12 : ℝ) ≤ (k : ℝ) := by linarith
  have hk_exp : Real.exp Y ≤ (k : ℝ) := by
    have hceil : ⌈Real.exp Y⌉₊ ≤ k :=
      (le_max_left _ _).trans ((le_max_right 16 _).trans hk)
    exact (Nat.le_ceil _).trans (by exact_mod_cast hceil)
  have hk_M₂ : M₂ ≤ (k : ℝ) := by
    have hceil : ⌈M₂⌉₊ ≤ k :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right 16 _).trans hk))
    exact (Nat.le_ceil _).trans (by exact_mod_cast hceil)
  have hlogk_ge_Y : Y ≤ Real.log k := by
    calc Y = Real.log (Real.exp Y) := (Real.log_exp Y).symm
      _ ≤ Real.log k := Real.log_le_log (Real.exp_pos Y) hk_exp
  have hlogk5 : 5 ≤ Real.log k := (le_max_left _ _).trans hlogk_ge_Y
  have hlogk_pos : 0 < Real.log k := by linarith
  have hpart1 : 3 * Real.log k + 5 ≤ (k : ℝ) - 1 := by
    have h2 := hM₂ (k : ℝ) hk_M₂
    rw [Real.rpow_one, Real.norm_of_nonneg (Real.log_nonneg (by linarith)),
      Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ (k : ℝ))] at h2
    linarith
  have h4log_ge_M₁ : M₁ ≤ 4 * Real.log k := by
    have : max M₁ 1 / 4 ≤ Real.log k := (le_max_right _ _).trans hlogk_ge_Y
    have : max M₁ 1 ≤ 4 * Real.log k := by linarith
    exact (le_max_left _ _).trans this
  have h4log_ge_1 : 1 ≤ 4 * Real.log k := by linarith
  have hlog4 : Real.log (4 * Real.log k) ≤ (1 / 128 : ℝ) * (4 * Real.log k) ^ δ := by
    have h1 := hM₁ (4 * Real.log k) h4log_ge_M₁
    rw [Real.norm_of_nonneg (Real.log_nonneg h4log_ge_1),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) δ)] at h1
    exact h1
  have hu_le : 3 * Real.log k + 5 ≤ 4 * Real.log k := by linarith
  have hu_ge1 : 1 ≤ 3 * Real.log k + 5 := by linarith
  have hlogu_nonneg : 0 ≤ Real.log (3 * Real.log k + 5) := Real.log_nonneg hu_ge1
  have hlogu_le : Real.log (3 * Real.log k + 5) ≤ (1 / 128 : ℝ) * (4 * Real.log k) ^ δ :=
    (Real.log_le_log (by linarith) hu_le).trans hlog4
  have h4δ_le : (4 : ℝ) ^ δ ≤ 4 := by
    calc (4 : ℝ) ^ δ ≤ (4 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hδ_le1
      _ = 4 := Real.rpow_one 4
  have hcoeff_pos : 0 < (1 / 128 : ℝ) * (4 : ℝ) ^ δ := by positivity
  have hcoeff_le : (1 / 128 : ℝ) * (4 : ℝ) ^ δ ≤ 1 / 32 := by linarith
  have hcoeff_pow : ((1 / 128 : ℝ) * (4 : ℝ) ^ δ) ^ (1 + ε) ≤ 1 / 32 := by
    calc ((1 / 128 : ℝ) * (4 : ℝ) ^ δ) ^ (1 + ε)
        ≤ ((1 / 128 : ℝ) * (4 : ℝ) ^ δ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hcoeff_pos (by linarith) (by linarith)
      _ = (1 / 128 : ℝ) * (4 : ℝ) ^ δ := Real.rpow_one _
      _ ≤ 1 / 32 := hcoeff_le
  have hrpow_id : ((1 / 128 : ℝ) * (4 * Real.log k) ^ δ) ^ (1 + ε) =
      ((1 / 128 : ℝ) * (4 : ℝ) ^ δ) ^ (1 + ε) * (Real.log k) ^ ε := by
    rw [Real.mul_rpow (by norm_num) hlogk_pos.le, ← mul_assoc,
      Real.mul_rpow hcoeff_pos.le (Real.rpow_nonneg hlogk_pos.le δ),
      ← Real.rpow_mul hlogk_pos.le]
    have hδε : δ * (1 + ε) = ε := div_mul_cancel₀ ε h1ε.ne'
    rw [hδε]
  have hpart2 : 8 * (3 * Real.log k + 5) * (Real.log (3 * Real.log k + 5)) ^ (1 + ε) ≤
      (Real.log k) ^ (1 + ε) := by
    calc 8 * (3 * Real.log k + 5) * (Real.log (3 * Real.log k + 5)) ^ (1 + ε)
        ≤ 8 * (4 * Real.log k) * ((1 / 128 : ℝ) * (4 * Real.log k) ^ δ) ^ (1 + ε) := by
          gcongr
      _ = 32 * ((1 / 128 : ℝ) * (4 : ℝ) ^ δ) ^ (1 + ε) *
            ((Real.log k) * (Real.log k) ^ ε) := by
          rw [hrpow_id]; ring
      _ ≤ 32 * (1 / 32) * ((Real.log k) * (Real.log k) ^ ε) := by
          have hnn : 0 ≤ (Real.log k) * (Real.log k) ^ ε := by positivity
          gcongr
      _ = (Real.log k) ^ (1 : ℝ) * (Real.log k) ^ ε := by rw [Real.rpow_one]; ring
      _ = (Real.log k) ^ (1 + ε) := (Real.rpow_add hlogk_pos 1 ε).symm
  exact ⟨hpart1, hpart2⟩

private lemma inRobustThreshold_bound_step {ε D : ℝ} (hε : 0 < ε) (hD_pos : 0 < D) {l k : ℕ}
    (hl : 1 ≤ l) (hk : 2 ≤ k) (hD8 : 8 ≤ D * (Real.log k) ^ (1 + ε))
    (ih : ∀ m < k, 2 ≤ m →
      (tournamentWalkRamseyNumber l m : ℝ) ≤
        D * (m : ℝ) * (Real.log m) ^ (1 + ε) * (l : ℝ) ^ (m - 1)) :
    ∀ r < k,
      (inRobustThreshold l k r : ℝ) ≤
        4 * D * (k : ℝ) ^ 3 * (Real.log k) ^ (1 + ε) * (l : ℝ) ^ r := by
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h1ε : 0 < 1 + ε := by linarith only [hε]
  have hlogk_pos : 0 < Real.log k := Real.log_pos (by linarith only [hk_real])
  have hlogk_pow_pos : 0 < (Real.log k) ^ (1 + ε) := Real.rpow_pos_of_pos hlogk_pos (1 + ε)
  rcases eq_or_lt_of_le hl with rfl | hl2
  · intro r _
    have hg1 : (inRobustThreshold 1 k r : ℝ) ≤ 1 := by
      exact_mod_cast inRobustThreshold_one_left k r
    have hk3 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ (by linarith only [hk_real])
    calc (inRobustThreshold 1 k r : ℝ) ≤ 1 := hg1
      _ ≤ 4 * (D * (Real.log k) ^ (1 + ε)) * (k : ℝ) ^ 3 * ((1 : ℕ) : ℝ) ^ r := by
          simp only [Nat.cast_one, one_pow, mul_one]; nlinarith only [hD8, hk3]
      _ = 4 * D * (k : ℝ) ^ 3 * (Real.log k) ^ (1 + ε) * ((1 : ℕ) : ℝ) ^ r := by ring
  · have hl_real : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl2
    intro r
    induction r with
    | zero =>
      intro _; rw [inRobustThreshold_zero_right, Nat.cast_zero]; positivity
    | succ r' ihr =>
      intro hrk
      have hrec := inRobustThreshold_le_recursive_simplified hl hk (by omega : 1 ≤ r' + 1) hrk
      rw [Nat.add_sub_cancel] at hrec
      have hprev := ihr (by omega)
      have hhalf1 : (inRobustThreshold l k r' : ℝ) ≤
          2 * D * (k : ℝ) ^ 3 * (Real.log k) ^ (1 + ε) * (l : ℝ) ^ (r' + 1) := by
        have hpow : 2 * (l : ℝ) ^ r' ≤ (l : ℝ) ^ (r' + 1) := by
          rw [pow_succ']; exact mul_le_mul_of_nonneg_right hl_real (by positivity)
        calc (inRobustThreshold l k r' : ℝ)
            ≤ 4 * D * (k : ℝ) ^ 3 * (Real.log k) ^ (1 + ε) * (l : ℝ) ^ r' := hprev
          _ = 2 * D * (k : ℝ) ^ 3 * (Real.log k) ^ (1 + ε) * (2 * (l : ℝ) ^ r') := by ring
          _ ≤ 2 * D * (k : ℝ) ^ 3 * (Real.log k) ^ (1 + ε) * (l : ℝ) ^ (r' + 1) :=
              mul_le_mul_of_nonneg_left hpow (by positivity)
      have hhalf2 : 2 * (k : ℝ) ^ 2 * (l : ℝ) * (tournamentWalkRamseyNumber l (r' + 1) : ℝ) ≤
          2 * D * (k : ℝ) ^ 3 * (Real.log k) ^ (1 + ε) * (l : ℝ) ^ (r' + 1) := by
        rcases Nat.eq_zero_or_pos r' with rfl | hr'pos
        · rw [Nat.zero_add, tournamentWalkRamseyNumber_one_right hl, Nat.cast_one, pow_one, mul_one]
          have h1le : 1 ≤ D * (k : ℝ) * (Real.log k) ^ (1 + ε) := by nlinarith only [hD8, hk_real]
          calc 2 * (k : ℝ) ^ 2 * (l : ℝ) = 2 * (k : ℝ) ^ 2 * (l : ℝ) * 1 := by ring
            _ ≤ 2 * (k : ℝ) ^ 2 * (l : ℝ) * (D * (k : ℝ) * (Real.log k) ^ (1 + ε)) :=
                mul_le_mul_of_nonneg_left h1le (by positivity)
            _ = 2 * D * (k : ℝ) ^ 3 * (Real.log k) ^ (1 + ε) * (l : ℝ) := by ring
        · have ht := ih (r' + 1) hrk (by omega)
          rw [Nat.add_sub_cancel] at ht
          have hr_le_k : ((r' + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hrk.le
          have hr_ge2 : (2 : ℝ) ≤ ((r' + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ r' + 1)
          have hlog_le : (Real.log (r' + 1 : ℕ)) ^ (1 + ε) ≤ (Real.log k) ^ (1 + ε) :=
            Real.rpow_le_rpow (Real.log_nonneg (by linarith only [hr_ge2]))
              (Real.log_le_log (by linarith only [hr_ge2]) hr_le_k) h1ε.le
          have hnn : 0 ≤ (Real.log (r' + 1 : ℕ)) ^ (1 + ε) :=
            Real.rpow_nonneg (Real.log_nonneg (by linarith only [hr_ge2])) _
          have ht_le : (tournamentWalkRamseyNumber l (r' + 1) : ℝ) ≤
              D * (k : ℝ) * (Real.log k) ^ (1 + ε) * (l : ℝ) ^ r' :=
            ht.trans (by gcongr)
          calc 2 * (k : ℝ) ^ 2 * (l : ℝ) * (tournamentWalkRamseyNumber l (r' + 1) : ℝ)
              ≤ 2 * (k : ℝ) ^ 2 * (l : ℝ) *
                  (D * (k : ℝ) * (Real.log k) ^ (1 + ε) * (l : ℝ) ^ r') :=
                mul_le_mul_of_nonneg_left ht_le (by positivity)
            _ = 2 * D * (k : ℝ) ^ 3 * (Real.log k) ^ (1 + ε) * (l : ℝ) ^ (r' + 1) := by
                rw [pow_succ]; ring
      linarith only [hrec, hhalf1, hhalf2]

private lemma tournamentWalkRamseyNumber_bound_step {ε D : ℝ} (hε : 0 < ε) (hD_pos : 0 < D)
    {l k : ℕ} (hl2 : 2 ≤ l) (hk16 : 16 ≤ k) (hD8 : 8 ≤ D * (Real.log k) ^ (1 + ε))
    (hk₀_1 : 3 * Real.log k + 5 ≤ (k : ℝ) - 1)
    (hk₀_2 : 8 * (3 * Real.log k + 5) * (Real.log (3 * Real.log k + 5)) ^ (1 + ε) ≤
      (Real.log k) ^ (1 + ε))
    (ih : ∀ m < k, 2 ≤ m →
      (tournamentWalkRamseyNumber l m : ℝ) ≤
        D * (m : ℝ) * (Real.log m) ^ (1 + ε) * (l : ℝ) ^ (m - 1))
    (hg : ∀ r < k,
      (inRobustThreshold l k r : ℝ) ≤
        4 * D * (k : ℝ) ^ 3 * (Real.log k) ^ (1 + ε) * (l : ℝ) ^ r) :
    (tournamentWalkRamseyNumber l k : ℝ) ≤
      D * (k : ℝ) * (Real.log k) ^ (1 + ε) * (l : ℝ) ^ (k - 1) := by
  have hl : 1 ≤ l := by omega
  have hk : 2 ≤ k := by omega
  have hk_real : (16 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk16
  have hl_real : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl2
  have h1ε : 0 < 1 + ε := by linarith only [hε]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogk_pos : 0 < Real.log k := Real.log_pos (by linarith only [hk_real])
  have hlogk_pow_pos : 0 < (Real.log k) ^ (1 + ε) := Real.rpow_pos_of_pos hlogk_pos (1 + ε)
  have hlogl_pos : 0 < Real.log l := Real.log_pos (by linarith only [hl_real])
  have hlog2_le_l : Real.log 2 ≤ Real.log l := Real.log_le_log (by norm_num) hl_real
  let M : ℝ := D * (k : ℝ) * (Real.log k) ^ (1 + ε) * (l : ℝ) ^ (k - 1)
  let x : ℝ := (k : ℝ) - (2 * Real.log k + Real.log 16) / Real.log l
  let r : ℕ := Nat.floor x
  have hlog16 : Real.log 16 = 4 * Real.log 2 := by
    have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
    rw [h16, Real.log_pow]; norm_num
  have hnum_pos : 0 < 2 * Real.log k + Real.log 16 := by
    linarith only [hlogk_pos, hlog2_pos, hlog16]
  have h2div : 2 / Real.log 2 ≤ 3 :=
    (div_le_iff₀ hlog2_pos).mpr (by linarith only [Real.log_two_gt_d9])
  have hquot_le : (2 * Real.log k + Real.log 16) / Real.log l ≤ 3 * Real.log k + 4 := by
    calc (2 * Real.log k + Real.log 16) / Real.log l
        ≤ (2 * Real.log k + Real.log 16) / Real.log 2 :=
          div_le_div_of_nonneg_left hnum_pos.le hlog2_pos hlog2_le_l
      _ = (2 / Real.log 2) * Real.log k + 4 := by rw [hlog16]; field_simp [hlog2_pos.ne']
      _ ≤ 3 * Real.log k + 4 := by nlinarith only [h2div, hlogk_pos]
  have hx_ge2 : 2 ≤ x := by dsimp only [x]; linarith only [hquot_le, hk₀_1]
  have hx_lt_k : x < (k : ℝ) := by
    have hq_pos : 0 < (2 * Real.log k + Real.log 16) / Real.log l := div_pos hnum_pos hlogl_pos
    dsimp only [x]; linarith only [hq_pos]
  have hr_le_x : (r : ℝ) ≤ x := Nat.floor_le (by linarith only [hx_ge2])
  have hx_sub1_lt_r : x - 1 < (r : ℝ) := Nat.sub_one_lt_floor x
  have hr1 : 1 ≤ r := Nat.le_floor (by norm_num; linarith only [hx_ge2])
  have hrk : r < k := by exact_mod_cast (hr_le_x.trans_lt hx_lt_k)
  have hkr_le : ((k - r : ℕ) : ℝ) ≤ 3 * Real.log k + 5 := by
    rw [Nat.cast_sub hrk.le]; dsimp only [x] at hx_sub1_lt_r; linarith only [hx_sub1_lt_r, hquot_le]
  have hrec := tournamentWalkRamseyNumber_le_recursive_simplified hl hk hr1 hrk
  have hterm1 : (tournamentWalkRamseyNumber l (k - 1) : ℝ) ≤ M / 2 := by
    have hk1_ge2 : 2 ≤ k - 1 := by omega
    have ht1 := ih (k - 1) (by omega) hk1_ge2
    have hk1_le : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
    have hk1_ge2r : (2 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hk1_ge2
    have hlog1_le : (Real.log (k - 1 : ℕ)) ^ (1 + ε) ≤ (Real.log k) ^ (1 + ε) :=
      Real.rpow_le_rpow (Real.log_nonneg (by linarith only [hk1_ge2r]))
        (Real.log_le_log (by linarith only [hk1_ge2r]) hk1_le) h1ε.le
    have hnn1 : 0 ≤ (Real.log (k - 1 : ℕ)) ^ (1 + ε) :=
      Real.rpow_nonneg (Real.log_nonneg (by linarith only [hk1_ge2r])) _
    have ht1' : (tournamentWalkRamseyNumber l (k - 1) : ℝ) ≤
        D * (k : ℝ) * (Real.log k) ^ (1 + ε) * (l : ℝ) ^ (k - 1 - 1) :=
      ht1.trans (by gcongr)
    have hpow_l : 2 * (l : ℝ) ^ (k - 1 - 1) ≤ (l : ℝ) ^ (k - 1) := by
      have hexp : k - 1 = (k - 1 - 1) + 1 := by omega
      nth_rw 2 [hexp]; rw [pow_succ']; exact mul_le_mul_of_nonneg_right hl_real (by positivity)
    have h2t1 : 2 * (tournamentWalkRamseyNumber l (k - 1) : ℝ) ≤ M :=
      calc 2 * (tournamentWalkRamseyNumber l (k - 1) : ℝ)
          ≤ 2 * (D * (k : ℝ) * (Real.log k) ^ (1 + ε) * (l : ℝ) ^ (k - 1 - 1)) := by
            linarith only [ht1']
        _ = D * (k : ℝ) * (Real.log k) ^ (1 + ε) * (2 * (l : ℝ) ^ (k - 1 - 1)) := by ring
        _ ≤ D * (k : ℝ) * (Real.log k) ^ (1 + ε) * (l : ℝ) ^ (k - 1) :=
            mul_le_mul_of_nonneg_left hpow_l (by positivity)
        _ = M := rfl
    linarith only [h2t1]
  have hterm2 : (inRobustThreshold l k (r - 1) : ℝ) ≤ M / 4 := by
    have hg_r := hg (r - 1) (by omega)
    have hlog_ineq : Real.log (16 * (k : ℝ) ^ 2) ≤ Real.log ((l : ℝ) ^ (k - r)) := by
      have hsub_ge : (2 * Real.log k + Real.log 16) / Real.log l ≤ ((k - r : ℕ) : ℝ) := by
        rw [Nat.cast_sub hrk.le]; dsimp only [x] at hr_le_x; linarith only [hr_le_x]
      have hmul_ge : 2 * Real.log k + Real.log 16 ≤ ((k - r : ℕ) : ℝ) * Real.log l :=
        (div_le_iff₀ hlogl_pos).mp hsub_ge
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow]
      push_cast; linarith only [hmul_ge]
    have h16k2 : 16 * (k : ℝ) ^ 2 ≤ (l : ℝ) ^ (k - r) :=
      (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog_ineq
    have hpow_split : (l : ℝ) ^ (k - r) * (l : ℝ) ^ (r - 1) = (l : ℝ) ^ (k - 1) := by
      rw [← pow_add]; congr 1; omega
    have h4g : 4 * (inRobustThreshold l k (r - 1) : ℝ) ≤ M :=
      calc 4 * (inRobustThreshold l k (r - 1) : ℝ)
          ≤ 4 * (4 * D * (k : ℝ) ^ 3 * (Real.log k) ^ (1 + ε) * (l : ℝ) ^ (r - 1)) := by
            linarith only [hg_r]
        _ = D * (k : ℝ) * (Real.log k) ^ (1 + ε) *
              ((16 * (k : ℝ) ^ 2) * (l : ℝ) ^ (r - 1)) := by ring
        _ ≤ D * (k : ℝ) * (Real.log k) ^ (1 + ε) *
              ((l : ℝ) ^ (k - r) * (l : ℝ) ^ (r - 1)) := by gcongr
        _ = M := by rw [hpow_split]
    linarith only [h4g]
  have hterm3 : 2 * (k : ℝ) * (l : ℝ) ^ r * (tournamentWalkRamseyNumber l (k - r) : ℝ) ≤
      M / 4 := by
    rcases eq_or_lt_of_le (show 1 ≤ k - r by omega) with hkr1 | hkr2
    · have hr_eq : r = k - 1 := by omega
      rw [← hkr1, tournamentWalkRamseyNumber_one_right hl, Nat.cast_one, mul_one, hr_eq]
      have h4 : 4 * (2 * (k : ℝ) * (l : ℝ) ^ (k - 1)) ≤ M :=
        calc 4 * (2 * (k : ℝ) * (l : ℝ) ^ (k - 1))
            = 8 * ((k : ℝ) * (l : ℝ) ^ (k - 1)) := by ring
          _ ≤ (D * (Real.log k) ^ (1 + ε)) * ((k : ℝ) * (l : ℝ) ^ (k - 1)) :=
              mul_le_mul_of_nonneg_right hD8 (by positivity)
          _ = M := by dsimp only [M]; ring
      linarith only [h4]
    · have ht_kr := ih (k - r) (by omega) hkr2
      have hkr_ge2 : (2 : ℝ) ≤ ((k - r : ℕ) : ℝ) := by exact_mod_cast hkr2
      have hlog_kr_le : (Real.log (k - r : ℕ)) ^ (1 + ε) ≤
          (Real.log (3 * Real.log k + 5)) ^ (1 + ε) :=
        Real.rpow_le_rpow (Real.log_nonneg (by linarith only [hkr_ge2]))
          (Real.log_le_log (by linarith only [hkr_ge2]) hkr_le) h1ε.le
      have hnn_kr : 0 ≤ (Real.log (k - r : ℕ)) ^ (1 + ε) :=
        Real.rpow_nonneg (Real.log_nonneg (by linarith only [hkr_ge2])) _
      have h8kr : 8 * ((k - r : ℕ) : ℝ) * (Real.log (k - r : ℕ)) ^ (1 + ε) ≤
          (Real.log k) ^ (1 + ε) :=
        (show 8 * ((k - r : ℕ) : ℝ) * (Real.log (k - r : ℕ)) ^ (1 + ε) ≤
            8 * (3 * Real.log k + 5) * (Real.log (3 * Real.log k + 5)) ^ (1 + ε) by gcongr).trans
          hk₀_2
      have hpow_eq : (l : ℝ) ^ r * (l : ℝ) ^ (k - r - 1) = (l : ℝ) ^ (k - 1) := by
        rw [← pow_add]; congr 1; omega
      have h4 : 4 * (2 * (k : ℝ) * (l : ℝ) ^ r *
          (tournamentWalkRamseyNumber l (k - r) : ℝ)) ≤ M :=
        calc 4 * (2 * (k : ℝ) * (l : ℝ) ^ r * (tournamentWalkRamseyNumber l (k - r) : ℝ))
            ≤ 4 * (2 * (k : ℝ) * (l : ℝ) ^ r *
                (D * ((k - r : ℕ) : ℝ) * (Real.log (k - r : ℕ)) ^ (1 + ε) *
                  (l : ℝ) ^ (k - r - 1))) := by gcongr
          _ = D * (k : ℝ) * (8 * ((k - r : ℕ) : ℝ) * (Real.log (k - r : ℕ)) ^ (1 + ε)) *
                ((l : ℝ) ^ r * (l : ℝ) ^ (k - r - 1)) := by ring
          _ ≤ D * (k : ℝ) * (Real.log k) ^ (1 + ε) * (l : ℝ) ^ (k - 1) := by
              rw [hpow_eq]; gcongr
          _ = M := rfl
      linarith only [h4]
  change (tournamentWalkRamseyNumber l k : ℝ) ≤ M
  linarith only [hrec, hterm1, hterm2, hterm3]

/-- **Simultaneous polynomial-in-`k` upper bounds for `t(l, k)` and `g(l, k, r)`**
(repaired `\label{cor:tgupperbounds}` on the sharp domain `1 ≤ l`, `2 ≤ k`):
for every `ε > 0`, there exists `D > 0` such that for all `1 ≤ l` and `2 ≤ k`,
`t(l, k) ≤ D * k * (log k) ^ (1 + ε) * l ^ (k - 1)` and, for every `r < k`,
`g(l, k, r) ≤ 4 * D * k ^ 3 * (log k) ^ (1 + ε) * l ^ r`. -/
theorem exists_const_tournamentWalkRamseyNumber_and_inRobustThreshold_le {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ l k : ℕ, 1 ≤ l → 2 ≤ k →
      (tournamentWalkRamseyNumber l k : ℝ) ≤
        D * (k : ℝ) * (Real.log k) ^ (1 + ε) * (l : ℝ) ^ (k - 1) ∧
      ∀ r < k,
        (inRobustThreshold l k r : ℝ) ≤
          4 * D * (k : ℝ) ^ 3 * (Real.log k) ^ (1 + ε) * (l : ℝ) ^ r := by
  obtain ⟨k₀, hk₀16, hk₀⟩ := exists_threshold_log_poly hε
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1ε : 0 < 1 + ε := by linarith only [hε]
  have hlog2_pow_pos : 0 < (Real.log 2) ^ (1 + ε) := Real.rpow_pos_of_pos hlog2_pos (1 + ε)
  let D : ℝ := max 8 ((3 : ℝ) ^ k₀) / (Real.log 2) ^ (1 + ε)
  have hD_pos : 0 < D :=
    div_pos (lt_of_lt_of_le (by norm_num) (le_max_left _ _)) hlog2_pow_pos
  have hD_logk_ge8 : ∀ {k : ℕ}, 2 ≤ k → 8 ≤ D * (Real.log k) ^ (1 + ε) := fun {k} hk ↦ by
    have hpow : (Real.log 2) ^ (1 + ε) ≤ (Real.log k) ^ (1 + ε) :=
      Real.rpow_le_rpow hlog2_pos.le (Real.log_le_log (by norm_num) (by exact_mod_cast hk)) h1ε.le
    have h8 : 8 ≤ D * (Real.log 2) ^ (1 + ε) := by
      rw [div_mul_cancel₀ _ hlog2_pow_pos.ne']; exact le_max_left _ _
    exact h8.trans (mul_le_mul_of_nonneg_left hpow hD_pos.le)
  have hD_small : ∀ {l k : ℕ}, 1 ≤ l → 2 ≤ k → k < k₀ →
      (tournamentWalkRamseyNumber l k : ℝ) ≤
        D * (k : ℝ) * (Real.log k) ^ (1 + ε) * (l : ℝ) ^ (k - 1) := by
    intro l k hl hk hkk₀
    have hasymp := tournamentWalkRamseyNumber_le_asymptotic hl (by omega : 1 ≤ k)
    have hsqrt1 : (1 : ℝ) ≤ Real.sqrt l :=
      Real.sqrt_one.symm.le.trans (Real.sqrt_le_sqrt (by exact_mod_cast hl))
    have hfac : 1 + 2 / Real.sqrt l ≤ 3 := by
      have hdiv : 2 / Real.sqrt l ≤ 2 :=
        (div_le_iff₀ (by linarith only [hsqrt1])).mpr (by linarith only [hsqrt1])
      linarith only [hdiv]
    have h3k : (3 : ℝ) ^ k ≤ D * (k : ℝ) * (Real.log k) ^ (1 + ε) := by
      have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hD3 : (3 : ℝ) ^ k₀ ≤ D * (Real.log 2) ^ (1 + ε) := by
        rw [div_mul_cancel₀ _ hlog2_pow_pos.ne']; exact le_max_right _ _
      have hlogle : (Real.log 2) ^ (1 + ε) ≤ (Real.log k) ^ (1 + ε) :=
        Real.rpow_le_rpow hlog2_pos.le (Real.log_le_log (by norm_num) hk_real) h1ε.le
      have hnn : 0 ≤ (Real.log k) ^ (1 + ε) :=
        Real.rpow_nonneg (Real.log_nonneg (by linarith only [hk_real])) _
      calc (3 : ℝ) ^ k ≤ (3 : ℝ) ^ k₀ := pow_le_pow_right₀ (by norm_num) hkk₀.le
        _ ≤ D * (Real.log 2) ^ (1 + ε) := hD3
        _ ≤ D * (Real.log k) ^ (1 + ε) := mul_le_mul_of_nonneg_left hlogle hD_pos.le
        _ = D * 1 * (Real.log k) ^ (1 + ε) := by ring
        _ ≤ D * (k : ℝ) * (Real.log k) ^ (1 + ε) := by
            have hk1 : (1 : ℝ) ≤ (k : ℝ) := by linarith only [hk_real]
            gcongr
    exact hasymp.trans
      (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by positivity) hfac k).trans h3k)
        (by positivity))
  have hmain : ∀ k : ℕ, 2 ≤ k → ∀ l : ℕ, 1 ≤ l →
      (tournamentWalkRamseyNumber l k : ℝ) ≤
        D * (k : ℝ) * (Real.log k) ^ (1 + ε) * (l : ℝ) ^ (k - 1) ∧
      ∀ r < k,
        (inRobustThreshold l k r : ℝ) ≤
          4 * D * (k : ℝ) ^ 3 * (Real.log k) ^ (1 + ε) * (l : ℝ) ^ r := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk l hl
      have hg := inRobustThreshold_bound_step hε hD_pos hl hk (hD_logk_ge8 hk)
        fun m hmk hm2 ↦ (ih m hmk hm2 l hl).1
      refine ⟨?_, hg⟩
      by_cases hkk₀ : k < k₀
      · exact hD_small hl hk hkk₀
      rcases eq_or_lt_of_le hl with rfl | hl2
      · rw [tournamentWalkRamseyNumber_one_left (by omega)]
        simp only [Nat.cast_one, one_pow, mul_one]
        have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        nlinarith only [hD_logk_ge8 hk, hk_real]
      · obtain ⟨hk₀_1, hk₀_2⟩ := hk₀ k (not_lt.mp hkk₀)
        exact tournamentWalkRamseyNumber_bound_step hε hD_pos hl2 (by omega) (hD_logk_ge8 hk)
          hk₀_1 hk₀_2 (fun m hmk hm2 ↦ (ih m hmk hm2 l hl).1) hg
  exact ⟨D, hD_pos, fun l k hl hk ↦ hmain k hk l hl⟩

/-- **Polynomial-in-`k` upper bound for tournament walk-Ramsey numbers**
(repaired `\label{thm:tupperbound}` on the sharp domain `1 ≤ l`, `2 ≤ k`):
for every `ε > 0`, there exists `D > 0` such that for all `1 ≤ l` and `2 ≤ k`,
`t(l, k) ≤ D * k * (log k) ^ (1 + ε) * l ^ (k - 1)`. -/
theorem exists_const_tournamentWalkRamseyNumber_le {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ l k : ℕ, 1 ≤ l → 2 ≤ k →
      (tournamentWalkRamseyNumber l k : ℝ) ≤
        D * (k : ℝ) * (Real.log k) ^ (1 + ε) * (l : ℝ) ^ (k - 1) := by
  obtain ⟨D, hD, h⟩ := exists_const_tournamentWalkRamseyNumber_and_inRobustThreshold_le hε
  exact ⟨D, hD, fun l k hl hk ↦ (h l k hl hk).1⟩

/-- **Polynomial-in-`k` upper bound for transitive walk-Ramsey numbers**
(repaired `\label{thm:fupperbound}` on the sharp domain `1 ≤ l`, `2 ≤ k`):
for every `ε > 0`, there exists `D > 0` such that for all `1 ≤ l` and `2 ≤ k`,
`f(l, k) ≤ D * k * (log k) ^ (1 + ε) * l ^ (k - 1)`. -/
theorem exists_const_transitiveWalkRamseyNumber_le {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ l k : ℕ, 1 ≤ l → 2 ≤ k →
      (transitiveWalkRamseyNumber l k : ℝ) ≤
        D * (k : ℝ) * (Real.log k) ^ (1 + ε) * (l : ℝ) ^ (k - 1) := by
  obtain ⟨D, hD, h⟩ := exists_const_tournamentWalkRamseyNumber_le hε
  exact ⟨D, hD, fun l k hl hk ↦
    (Nat.cast_le.mpr (transitiveWalkRamseyNumber_le_tournamentWalkRamseyNumber l k)).trans
      (h l k hl hk)⟩

end PolynomialBounds

/-! ### 5. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Concrete `[Nontrivial]` positive and negative witnesses for the Section 2 upper-bound
recurrences, the `k = 1` boundary counterexample, and the repaired `2 ≤ k` polynomial-in-`k`
bounds. -/
theorem exists_upperBounds_witnesses :
    Nontrivial (Fin 2) ∧
      tournamentWalkRamseyNumber 2 2 ≤
        tournamentWalkRamseyNumber 2 1 + inRobustThreshold 2 2 0 + 1 +
          2 * (2 - 1) * 2 ^ 1 * tournamentWalkRamseyNumber 2 1 ∧
      inRobustThreshold 2 2 1 ≤
        inRobustThreshold 2 2 0 + 1 + 2 * (2 - 1) * 1 * 2 * tournamentWalkRamseyNumber 2 1 ∧
      tournamentWalkRamseyNumber 2 2 = 2 ∧
      ¬ (∀ l k : ℕ, 1 ≤ l → 1 ≤ k →
          (tournamentWalkRamseyNumber l k : ℝ) ≤
            (100 : ℝ) * (k : ℝ) * (Real.log k) ^ (1 + (1 : ℝ)) * (l : ℝ) ^ (k - 1)) ∧
      ¬ (∀ l k : ℕ, 1 ≤ l → 1 ≤ k →
          (transitiveWalkRamseyNumber l k : ℝ) ≤
            (100 : ℝ) * (k : ℝ) * (Real.log k) ^ (1 + (1 : ℝ)) * (l : ℝ) ^ (k - 1)) ∧
      ∃ D : ℝ, 0 < D ∧ ∀ l k : ℕ, 1 ≤ l → 2 ≤ k →
        (tournamentWalkRamseyNumber l k : ℝ) ≤
          D * (k : ℝ) * (Real.log k) ^ (1 + (1 : ℝ)) * (l : ℝ) ^ (k - 1) :=
  ⟨inferInstance,
    tournamentWalkRamseyNumber_le_recursive (l := 2) (k := 2) (r := 1) le_rfl le_rfl (by omega),
    inRobustThreshold_le_recursive (l := 2) (k := 2) (r := 1) le_rfl,
    tournamentWalkRamseyNumber_two_right 2,
    not_forall_pos_tournamentWalkRamseyNumber_le_log_pow zero_lt_one 100,
    not_forall_pos_transitiveWalkRamseyNumber_le_log_pow zero_lt_one 100,
    exists_const_tournamentWalkRamseyNumber_le zero_lt_one⟩

end Witnesses

end Papers.arxiv_2305_13422
