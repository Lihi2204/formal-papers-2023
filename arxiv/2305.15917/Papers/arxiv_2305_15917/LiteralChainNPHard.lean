module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leif Eriksson, Victor Lagerkvist, "A Fast
   Algorithm for Consistency Checking Partially Ordered Time", arXiv:2305.15917,
   https://arxiv.org/abs/2305.15917. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_15917.LiteralChainBase
import Papers.arxiv_2305_15917.LiteralChain4Cons
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import Mathlib.Tactic.Linarith

/-!
# NP-Hardness of Literal Chain Membership (`lem:Rpoly`, `main.tex:707`)

This module proves `literal_chain_pair_npHard`: exact equivalence
`φ ∈ SAT ↔ satToLiteralChain φ ∈ LiteralChainPairLang`, composed with `CookLevin.SAT_npHard` to
establish `NPHard encLiteralChainPairInstance LiteralChainPairLang`.
-/

public section

namespace Papers.arxiv_2305_15917

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

/-! ### Helper Lemmas on `satBuildInstance` -/

private abbrev satP (φ : CNF ℕ) : PartialOrder (Fin (satBuildInstance φ).pot.numVars) :=
  poOfLayer fun i => (satBuildInstance φ).cls.getD i.val 0

private theorem satMrn_lt' (φ : CNF ℕ) (i j : Fin (satBuildInstance φ).pot.numVars)
    (hij : i.val < j.val) :
    (satBuildInstance φ).pot.toMultiRelNet i j =
      (RawConstraint.mk 0 0
        (satEdgeMask ((satNodes φ)[i.val]) ((satNodes φ)[j.val])).1.1
        (satEdgeMask ((satNodes φ)[i.val]) ((satNodes φ)[j.val])).1.2
        (satEdgeMask ((satNodes φ)[i.val]) ((satNodes φ)[j.val])).2.1
        (satEdgeMask ((satNodes φ)[i.val]) ((satNodes φ)[j.val])).2.2).allowedSet :=
  satBuildInstance_mrn_of_lt φ i j hij

private theorem satMrn_lt_same (φ : CNF ℕ) (i j : Fin (satBuildInstance φ).pot.numVars)
    (hij : i.val < j.val) (hl : ((satNodes φ)[i.val]).1.2 = ((satNodes φ)[j.val]).1.2) :
    (satBuildInstance φ).pot.toMultiRelNet i j =
      (let m := if (((satNodes φ)[i.val]).1.1.2 == 1 && ((satNodes φ)[j.val]).1.1.2 == 2) ||
            (((satNodes φ)[i.val]).1.1.2 == 5 && ((satNodes φ)[j.val]).1.1.2 == 6) ||
            (((satNodes φ)[i.val]).1.1.2 == 3 && ((satNodes φ)[j.val]).1.1.2 == 4 &&
              i.val + 1 == j.val) then
          ((true, true), (false, false))
        else ((false, false), (true, false))
       (RawConstraint.mk 0 0 m.1.1 m.1.2 m.2.1 m.2.2).allowedSet) := by
  have hi : i.val < (satNodes φ).length := i.isLt
  have hj : j.val < (satNodes φ).length := j.isLt
  have hm := satEdgeMask_sameLayer ((satNodes φ)[i.val]'hi) ((satNodes φ)[j.val]'hj) hl
  rw [satNodes_idx_eq φ i.val hi, satNodes_idx_eq φ j.val hj] at hm
  exact (satMrn_lt' φ i j hij).trans
    (congrArg (fun m : (Bool × Bool) × (Bool × Bool) =>
      (RawConstraint.mk 0 0 m.1.1 m.1.2 m.2.1 m.2.2).allowedSet) hm)

private theorem satMrn_lt_diff (φ : CNF ℕ) (i j : Fin (satBuildInstance φ).pot.numVars)
    (hij : i.val < j.val) (hl : ((satNodes φ)[i.val]).1.2 ≠ ((satNodes φ)[j.val]).1.2) :
    (satBuildInstance φ).pot.toMultiRelNet i j =
      (let ku := ((satNodes φ)[i.val]).1.1.2; let kv := ((satNodes φ)[j.val]).1.1.2
       let isA := fun k => k == 1 || k == 3 || k == 5
       let isB := fun k => k == 2 || k == 4 || k == 6
       let isComp := (ku == 3 || ku == 4) && (kv == 3 || kv == 4) &&
         (((satNodes φ)[i.val]).2.1 == ((satNodes φ)[j.val]).2.1) &&
         (((satNodes φ)[i.val]).2.2 != ((satNodes φ)[j.val]).2.2)
       let m := if (ku == 0 && kv == 7) || (ku == 0 && kv == 5) ||
             (ku == 2 && kv == 7) || (ku == 2 && kv == 5) || (ku == 4 && isA kv) then
           ((false, false), (true, false))
         else if (ku == 0 && kv == 2) || (ku == 5 && kv == 7) ||
             (isA ku && isB kv && (((satNodes φ)[j.val]).1.2 == ((satNodes φ)[i.val]).1.2 + 1) &&
               !isComp) then
           ((true, false), (false, false))
         else if ((isA ku && isA kv) || (isB ku && isB kv)) && isComp then
           ((false, false), (true, false))
         else ((true, false), (true, false))
       (RawConstraint.mk 0 0 m.1.1 m.1.2 m.2.1 m.2.2).allowedSet) :=
  (satMrn_lt' φ i j hij).trans
    (congrArg (fun m : (Bool × Bool) × (Bool × Bool) =>
      (RawConstraint.mk 0 0 m.1.1 m.1.2 m.2.1 m.2.2).allowedSet)
      (satEdgeMask_diffLayer ((satNodes φ)[i.val]) ((satNodes φ)[j.val]) hl))

private theorem satEdgeMask_adj_lt (u v : SatNode)
    (hl : v.1.2 = u.1.2 + 1) (hk1 : u.1.1.2 = 1 ∨ u.1.1.2 = 3)
    (hk2 : v.1.1.2 = 4 ∨ v.1.1.2 = 6)
    (hnc : ¬ (u.1.1.2 = 3 ∧ v.1.1.2 = 4 ∧ u.2.1 = v.2.1 ∧ u.2.2 ≠ v.2.2)) :
    (RawConstraint.mk 0 0 (satEdgeMask u v).1.1 (satEdgeMask u v).1.2
      (satEdgeMask u v).2.1 (satEdgeMask u v).2.2).allowedSet.erase .eq = {.lt} := by
  have hmask : satEdgeMask u v = ((true, false), false, false) := by
    rw [satEdgeMask_diffLayer u v (by omega)]; dsimp only
    have hnc_b : (((u.1.1.2 == 3 || u.1.1.2 == 4) && (v.1.1.2 == 3 || v.1.1.2 == 4) &&
        (u.2.1 == v.2.1) && (u.2.2 != v.2.2))) = false := by
      by_contra h
      have ht : (((u.1.1.2 == 3 || u.1.1.2 == 4) && (v.1.1.2 == 3 || v.1.1.2 == 4) &&
          (u.2.1 == v.2.1) && (u.2.2 != v.2.2))) = true := Bool.eq_true_of_not_eq_false h
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at ht
      exact hnc ⟨ht.1.1.1.resolve_right (by rcases hk1 with h1 | h1 <;> omega),
        ht.1.1.2.resolve_left (by rcases hk2 with h2 | h2 <;> omega), ht.1.2, ht.2⟩
    rw [hnc_b]
    rcases hk1 with h1 | h1 <;> rcases hk2 with h2 | h2 <;> simp [hl, h1, h2]
  simp only [hmask]; decide

private theorem satEdgeMask_clique_lt (u v : SatNode)
    (hl : u.1.2 < v.1.2)
    (hk : (u.1.1.2 = 1 ∨ u.1.1.2 = 3 ∨ u.1.1.2 = 5) ∧ (v.1.1.2 = 1 ∨ v.1.1.2 = 3 ∨ v.1.1.2 = 5) ∨
          (u.1.1.2 = 2 ∨ u.1.1.2 = 4 ∨ u.1.1.2 = 6) ∧ (v.1.1.2 = 2 ∨ v.1.1.2 = 4 ∨ v.1.1.2 = 6))
    (hnc : ¬ ((u.1.1.2 = 3 ∨ u.1.1.2 = 4) ∧ (v.1.1.2 = 3 ∨ v.1.1.2 = 4) ∧
      u.2.1 = v.2.1 ∧ u.2.2 ≠ v.2.2)) :
    (RawConstraint.mk 0 0 (satEdgeMask u v).1.1 (satEdgeMask u v).1.2
      (satEdgeMask u v).2.1 (satEdgeMask u v).2.2).allowedSet.erase .eq = {.lt, .par} := by
  have hmask : satEdgeMask u v = ((true, false), true, false) := by
    rw [satEdgeMask_diffLayer u v (ne_of_lt hl)]; dsimp only
    have hnc_b : (((u.1.1.2 == 3 || u.1.1.2 == 4) && (v.1.1.2 == 3 || v.1.1.2 == 4) &&
        (u.2.1 == v.2.1) && (u.2.2 != v.2.2))) = false := by
      by_contra h
      have ht : (((u.1.1.2 == 3 || u.1.1.2 == 4) && (v.1.1.2 == 3 || v.1.1.2 == 4) &&
          (u.2.1 == v.2.1) && (u.2.2 != v.2.2))) = true := Bool.eq_true_of_not_eq_false h
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at ht
      exact hnc ⟨ht.1.1.1, ht.1.1.2, ht.1.2, ht.2⟩
    rw [hnc_b]
    rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> simp [h1, h2]
    · rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> simp [h1, h2]
  simp only [hmask]; decide

/-! ### Forward Direction: Satisfiable `φ` Implies Literal Chain -/

private def satMpPair (φ : CNF ℕ) (tOf : ∀ j, j < φ.length → ℕ)
    (htOf : ∀ j hj, tOf j hj < (flatLits φ).length) (step : ℕ) :
    Fin (satBuildInstance φ).pot.numVars × Fin (satBuildInstance φ).pot.numVars :=
  have hlen := satBuildInstance_numVars_eq φ
  if h : step = 0 then
    (⟨1, by omega⟩, ⟨2, by omega⟩)
  else if hlt : step ≤ φ.length then
    let t := tOf (step - 1) (by omega)
    have ht : t < (flatLits φ).length := htOf (step - 1) (by omega)
    (⟨3 + 2 * t, by omega⟩, ⟨4 + 2 * t, by omega⟩)
  else
    (⟨3 + 2 * (flatLits φ).length, by omega⟩, ⟨4 + 2 * (flatLits φ).length, by omega⟩)

private theorem satMpPair_spec (φ : CNF ℕ) (σ : ℕ → Bool)
    (tOf : ∀ j, j < φ.length → ℕ) (htOf : ∀ j hj, tOf j hj < (flatLits φ).length)
    (hclOf : ∀ j hj, ((flatLits φ)[tOf j hj]'(htOf j hj)).1 = j)
    (hsatOf : ∀ j hj, σ ((flatLits φ)[tOf j hj]'(htOf j hj)).2.1 =
      ((flatLits φ)[tOf j hj]'(htOf j hj)).2.2)
    (step : ℕ) (hstep : step < φ.length + 2) :
    let p := satMpPair φ tOf htOf step
    ((satNodes φ)[p.1.val]).1.2 = step + 1 ∧
    ((satNodes φ)[p.2.val]).1.2 = step + 1 ∧
    p.1.val + 1 = p.2.val ∧
    (((satNodes φ)[p.1.val]).1.1.2 = if step = 0 then 1 else if step ≤ φ.length then 3 else 5) ∧
    (((satNodes φ)[p.2.val]).1.1.2 = if step = 0 then 2 else if step ≤ φ.length then 4 else 6) ∧
    (0 < step → step ≤ φ.length →
      σ ((satNodes φ)[p.1.val]).2.1 = ((satNodes φ)[p.1.val]).2.2 ∧
      ((satNodes φ)[p.1.val]).2 = ((satNodes φ)[p.2.val]).2) := by
  have hlen := satNodes_length φ
  dsimp only [satMpPair]
  by_cases h0 : step = 0
  · subst h0; simp only [↓reduceDIte, ↓reduceIte]
    have h1 := satNodes_invariants φ ⟨1, by omega⟩
    have h2 := satNodes_invariants φ ⟨2, by omega⟩
    exact ⟨h1.2.2.2.2.2.2.2.1 (Or.inl (h1.2.1.mp rfl)),
      h2.2.2.2.2.2.2.2.1 (Or.inr (h2.2.2.1.mp rfl)), by decide, h1.2.1.mp rfl, h2.2.2.1.mp rfl,
      fun h => by omega⟩
  · by_cases hl : step ≤ φ.length
    · simp only [h0, hl, ↓reduceDIte, ↓reduceIte]
      have hm := satNodes_mid_pair φ (tOf (step - 1) (by omega)) (htOf (step - 1) (by omega))
      have hcl := hclOf (step - 1) (by omega)
      have hsat := hsatOf (step - 1) (by omega)
      exact ⟨by rw [hm.1, hcl]; dsimp; omega, by rw [hm.2, hcl]; dsimp; omega, by omega,
        by rw [hm.1], by rw [hm.2], fun _ _ => ⟨by rw [hm.1]; exact hsat, by rw [hm.1, hm.2]⟩⟩
    · simp only [h0, hl, ↓reduceDIte, ↓reduceIte]
      have h1 := satNodes_invariants φ ⟨3 + 2 * (flatLits φ).length, by omega⟩
      have h2 := satNodes_invariants φ ⟨4 + 2 * (flatLits φ).length, by omega⟩
      exact ⟨(h1.2.2.2.2.2.2.2.2.2.1 (Or.inl (h1.2.2.2.1.mp rfl))).trans (by omega),
        (h2.2.2.2.2.2.2.2.2.2.1 (Or.inr (h2.2.2.2.2.1.mp rfl))).trans (by omega),
        by omega, h1.2.2.2.1.mp rfl, h2.2.2.2.2.1.mp rfl, fun _ h => h.elim⟩

private theorem satMp_clique (φ : CNF ℕ) (σ : ℕ → Bool)
    (tOf : ∀ j, j < φ.length → ℕ) (htOf : ∀ j hj, tOf j hj < (flatLits φ).length)
    (hclOf : ∀ j hj, ((flatLits φ)[tOf j hj]'(htOf j hj)).1 = j)
    (hsatOf : ∀ j hj, σ ((flatLits φ)[tOf j hj]'(htOf j hj)).2.1 =
      ((flatLits φ)[tOf j hj]'(htOf j hj)).2.2)
    (i j : ℕ) (hi : i < φ.length + 2) (hj : j < φ.length + 2) (hij : i < j) :
    let p := satMpPair φ tOf htOf i; let q := satMpPair φ tOf htOf j
    ((satBuildInstance φ).pot.toMultiRelNet p.1 q.1).erase .eq = {.lt, .par} ∧
    ((satBuildInstance φ).pot.toMultiRelNet p.2 q.2).erase .eq = {.lt, .par} := by
  dsimp only
  have hp_n := satMpPair_spec φ σ tOf htOf hclOf hsatOf i hi
  have hq_n := satMpPair_spec φ σ tOf htOf hclOf hsatOf j hj
  have hlt_a := satNodes_lt_of_layer_lt φ (satMpPair φ tOf htOf i).1 (satMpPair φ tOf htOf j).1
    (by rw [hp_n.1, hq_n.1]; omega)
  have hlt_b := satNodes_lt_of_layer_lt φ (satMpPair φ tOf htOf i).2 (satMpPair φ tOf htOf j).2
    (by rw [hp_n.2.1, hq_n.2.1]; omega)
  rw [satMrn_lt' φ _ _ hlt_a, satMrn_lt' φ _ _ hlt_b]
  have hk1a : ((satNodes φ)[(satMpPair φ tOf htOf i).1.val]).1.1.2 = 1 ∨
      ((satNodes φ)[(satMpPair φ tOf htOf i).1.val]).1.1.2 = 3 ∨
      ((satNodes φ)[(satMpPair φ tOf htOf i).1.val]).1.1.2 = 5 := by
    have hk := hp_n.2.2.2.1
    by_cases h0 : i = 0; · left; simpa [h0] using hk
    · by_cases hl : i ≤ φ.length
      · right; left; simpa [h0, hl] using hk
      · right; right; simpa [h0, hl] using hk
  have hk2a : ((satNodes φ)[(satMpPair φ tOf htOf j).1.val]).1.1.2 = 1 ∨
      ((satNodes φ)[(satMpPair φ tOf htOf j).1.val]).1.1.2 = 3 ∨
      ((satNodes φ)[(satMpPair φ tOf htOf j).1.val]).1.1.2 = 5 := by
    have hk := hq_n.2.2.2.1
    by_cases h0 : j = 0; · left; simpa [h0] using hk
    · by_cases hl : j ≤ φ.length
      · right; left; simpa [h0, hl] using hk
      · right; right; simpa [h0, hl] using hk
  have hk1b : ((satNodes φ)[(satMpPair φ tOf htOf i).2.val]).1.1.2 = 2 ∨
      ((satNodes φ)[(satMpPair φ tOf htOf i).2.val]).1.1.2 = 4 ∨
      ((satNodes φ)[(satMpPair φ tOf htOf i).2.val]).1.1.2 = 6 := by
    have hk := hp_n.2.2.2.2.1
    by_cases h0 : i = 0; · left; simpa [h0] using hk
    · by_cases hl : i ≤ φ.length
      · right; left; simpa [h0, hl] using hk
      · right; right; simpa [h0, hl] using hk
  have hk2b : ((satNodes φ)[(satMpPair φ tOf htOf j).2.val]).1.1.2 = 2 ∨
      ((satNodes φ)[(satMpPair φ tOf htOf j).2.val]).1.1.2 = 4 ∨
      ((satNodes φ)[(satMpPair φ tOf htOf j).2.val]).1.1.2 = 6 := by
    have hk := hq_n.2.2.2.2.1
    by_cases h0 : j = 0; · left; simpa [h0] using hk
    · by_cases hl : j ≤ φ.length
      · right; left; simpa [h0, hl] using hk
      · right; right; simpa [h0, hl] using hk
  constructor
  · refine satEdgeMask_clique_lt _ _ (by rw [hp_n.1, hq_n.1]; omega) (Or.inl ⟨hk1a, hk2a⟩) ?_
    rintro ⟨hi34, hj34, hv, hpol⟩
    have hi3 : ((satNodes φ)[(satMpPair φ tOf htOf i).1.val]).1.1.2 = 3 := by
      rcases hk1a with h | h | h <;> rcases hi34 with h' | h' <;> omega
    have hj3 : ((satNodes φ)[(satMpPair φ tOf htOf j).1.val]).1.1.2 = 3 := by
      rcases hk2a with h | h | h <;> rcases hj34 with h' | h' <;> omega
    have hi0 : 0 < i := by
      by_contra h; have : i = 0 := by omega
      subst this; simp at hp_n; omega
    have hi_le : i ≤ φ.length := by
      by_contra h; simp [show i ≠ 0 by omega, h] at hp_n; omega
    have hj_le : j ≤ φ.length := by
      by_contra h; simp [show j ≠ 0 by omega, h] at hq_n; omega
    have hs1 := (hp_n.2.2.2.2.2 hi0 hi_le).1
    have hs2 := (hq_n.2.2.2.2.2 (by omega) hj_le).1
    rw [hv] at hs1; exact hpol (hs1.symm.trans hs2)
  · refine satEdgeMask_clique_lt _ _ (by rw [hp_n.2.1, hq_n.2.1]; omega) (Or.inr ⟨hk1b, hk2b⟩) ?_
    rintro ⟨hi34, hj34, hv, hpol⟩
    have hi4 : ((satNodes φ)[(satMpPair φ tOf htOf i).2.val]).1.1.2 = 4 := by
      rcases hk1b with h | h | h <;> rcases hi34 with h' | h' <;> omega
    have hj4 : ((satNodes φ)[(satMpPair φ tOf htOf j).2.val]).1.1.2 = 4 := by
      rcases hk2b with h | h | h <;> rcases hj34 with h' | h' <;> omega
    have hi0 : 0 < i := by
      by_contra h; have : i = 0 := by omega
      subst this; simp at hp_n; omega
    have hi_le : i ≤ φ.length := by
      by_contra h; simp [show i ≠ 0 by omega, h] at hp_n; omega
    have hj_le : j ≤ φ.length := by
      by_contra h; simp [show j ≠ 0 by omega, h] at hq_n; omega
    have hs1 := hp_n.2.2.2.2.2 hi0 hi_le; have hs2 := hq_n.2.2.2.2.2 (by omega) hj_le
    rw [← congrArg Prod.fst hs1.2, ← congrArg Prod.fst hs2.2] at hv
    rw [← congrArg Prod.snd hs1.2, ← congrArg Prod.snd hs2.2] at hpol
    rw [hv] at hs1; exact hpol (hs1.1.symm.trans hs2.1)

private theorem allowedSet_erase_eq_par_of_mask {m : (Bool × Bool) × (Bool × Bool)}
    (h : m = ((false, false), true, false)) :
    (RawConstraint.mk 0 0 m.1.1 m.1.2 m.2.1 m.2.2).allowedSet.erase .eq = {PotRel.par} := by
  subst h; decide

private theorem allowedSet_sub_lt_eq_of_mask {m : (Bool × Bool) × (Bool × Bool)}
    (h : m = ((true, false), false, false)) :
    (RawConstraint.mk 0 0 m.1.1 m.1.2 m.2.1 m.2.2).allowedSet ⊆ {PotRel.lt, PotRel.eq} := by
  subst h; decide

private theorem mem_par_allowedSet_of_mask {m : (Bool × Bool) × (Bool × Bool)}
    (h : m.2.1 = true) :
    PotRel.par ∈ (RawConstraint.mk 0 0 m.1.1 m.1.2 m.2.1 m.2.2).allowedSet := by
  rcases m with ⟨⟨a, b⟩, ⟨c, d⟩⟩; dsimp only at h; subst h
  have : ∀ x y z : Bool, PotRel.par ∈ (RawConstraint.mk 0 0 x y true z).allowedSet := by decide
  exact this a b d

private theorem satToLiteralChain_mp (φ : CNF ℕ) (hσ_ex : φ.Satisfiable) :
    satBuildInstance φ ∈ LiteralChainPairLang := by
  have hlen := satBuildInstance_numVars_eq φ
  have hlen_nodes := satNodes_length φ
  have hA : (1 : ℕ) < (satBuildInstance φ).pot.numVars := by omega
  have hB : (2 : ℕ) < (satBuildInstance φ).pot.numVars := by omega
  obtain ⟨hTOP, hPf, h4, hcons⟩ := satBuildInstance_fourConsistent_and_consistent φ
  have hcls : ∀ i : Fin (satBuildInstance φ).pot.numVars,
      (satBuildInstance φ).cls.getD i.val 0 = (i.val + 1) / 2 := satTopLayers_getD φ
  rcases hσ_ex with ⟨σ, hσ⟩
  rw [CNF.eval_eq_true_iff] at hσ
  have hex_lit : ∀ (j : ℕ) (hj : j < φ.length), ∃ (t : ℕ) (ht : t < (flatLits φ).length),
      ((flatLits φ)[t]).1 = j ∧ σ ((flatLits φ)[t]).2.1 = ((flatLits φ)[t]).2.2 := by
    intro j hj
    obtain ⟨l, hl_mem, hl_sat⟩ :=
      (Clause.eval_eq_true_iff σ φ[j]).mp (hσ φ[j] (List.getElem_mem hj))
    have hmem_fl : (j, l) ∈ flatLits φ := (mem_flatLits_iff φ j l).mpr ⟨hj, hl_mem⟩
    obtain ⟨t, ht, hget⟩ := List.mem_iff_getElem.mp hmem_fl
    exact ⟨t, ht, by rw [hget], by rw [hget]; exact hl_sat⟩
  choose tOf htOf hclOf hsatOf using hex_lit
  let mkPair := satMpPair φ tOf htOf
  let links : List (List (Fin (satBuildInstance φ).pot.numVars ×
      Fin (satBuildInstance φ).pot.numVars)) :=
    (List.range (φ.length + 2)).map fun step => [mkPair step]
  let x₀ : Fin (satBuildInstance φ).pot.numVars := ⟨0, by omega⟩
  let y₀ : Fin (satBuildInstance φ).pot.numVars := ⟨5 + 2 * (flatLits φ).length, by omega⟩
  have hpair_node := satMpPair_spec φ σ tOf htOf hclOf hsatOf
  refine ⟨hA, hB, hTOP, hPf, h4, hcons, x₀, y₀, links, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change (satBuildInstance φ).cls.getD x₀.val 0 < (satBuildInstance φ).cls.getD y₀.val 0
      rw [hcls, hcls]; dsimp [x₀, y₀]; omega
    · rw [hPf, satMrn_lt' φ x₀ y₀ (by dsimp [x₀, y₀]; omega)]
      have hmask : satEdgeMask ((satNodes φ)[x₀.val]) ((satNodes φ)[y₀.val]) =
          ((false, false), true, false) := by
        have hx0 := (satNodes_invariants φ x₀).1.mp rfl
        have hy7 := (satNodes_invariants φ y₀).2.2.2.2.2.1.mp rfl
        have hxl := (satNodes_invariants φ x₀).2.2.2.2.2.2.1 hx0
        have hyl := (satNodes_invariants φ y₀).2.2.2.2.2.2.2.2.2.2.1 hy7
        rw [satEdgeMask_diffLayer _ _ (by omega)]; dsimp only
        simp [hx0, hy7]
      exact allowedSet_erase_eq_par_of_mask hmask
    · simp [links]
    · intro L hL
      rw [List.mem_map] at hL; rcases hL with ⟨step, hstep, rfl⟩
      rw [List.mem_range] at hstep
      obtain ⟨hl1, hl2, hlt12, hk1, hk2, _⟩ := hpair_node step hstep
      refine ⟨by simp, ?_, fun i hi j hj hij => by simp at hi hj; omega, ?_,
        fun i hi j hj hij => by simp at hi hj; omega,
        fun i hi j hj hij => by simp at hi hj; omega⟩
      · intro p hp; rw [List.mem_singleton] at hp; subst hp
        rw [inducedRel_poOfLayer]; simp only [hcls]
        have hne : (mkPair step).1 ≠ (mkPair step).2 := fun h => by
          have := congrArg Fin.val h; dsimp only [mkPair] at this; omega
        have hdiv : ((mkPair step).1.val + 1) / 2 = ((mkPair step).2.val + 1) / 2 := by
          dsimp only [mkPair, satMpPair]
          by_cases h0 : step = 0; · simp [h0]
          · by_cases hl : step ≤ φ.length <;> simp [h0, hl] <;> omega
        simp [hne, hdiv]
      · intro p hp; rw [List.mem_singleton] at hp; subst hp
        dsimp only [mkPair]
        rw [hPf, satMrn_lt' φ (satMpPair φ tOf htOf step).1 (satMpPair φ tOf htOf step).2
          (by omega)]
        have hmask : satEdgeMask ((satNodes φ)[(satMpPair φ tOf htOf step).1.val])
            ((satNodes φ)[(satMpPair φ tOf htOf step).2.val]) = ((true, true), false, false) := by
          rw [satEdgeMask_sameLayer _ _ (by rw [hl1, hl2])]
          simp only [satNodes_idx_eq, hk1, hk2]
          by_cases h0 : step = 0
          · simp [h0]
          · by_cases hl : step ≤ φ.length
            · simp [h0, hl, hlt12]
            · simp [h0, hl]
        simp only [hmask]; decide
    · intro i hi p hp q hq
      simp only [links, List.length_map, List.length_range] at hi
      simp only [links, List.getElem_map, List.getElem_range, List.mem_singleton] at hp hq
      subst hp; subst hq
      change (satBuildInstance φ).cls.getD (mkPair i).1.val 0 <
        (satBuildInstance φ).cls.getD (mkPair (i + 1)).1.val 0
      rw [hcls, hcls]
      have hi2_lt : (mkPair i).2.val < (mkPair (i + 1)).1.val :=
        satNodes_lt_of_layer_lt φ _ _
          (by rw [(hpair_node i (by omega)).2.1, (hpair_node (i + 1) (by omega)).1]; omega)
      have hpar_i : ((mkPair i).1.val + 1) / 2 = ((mkPair i).2.val + 1) / 2 := by
        dsimp only [mkPair, satMpPair]
        by_cases h0 : i = 0; · simp [h0]
        · by_cases hl : i ≤ φ.length <;> simp [h0, hl] <;> omega
      have h12_i := (hpair_node i (by omega)).2.2.1
      dsimp only [mkPair] at hi2_lt hpar_i ⊢
      omega
    · intro L₁ hL₁ first hfirst
      simp only [links, List.head?_map, List.head?_range, show φ.length + 2 ≠ 0 by omega,
        ↓reduceIte, Option.map_some, Option.some.injEq] at hL₁
      subst hL₁; simp only [List.head?_cons, Option.some.injEq] at hfirst; subst hfirst
      refine Or.inr ?_
      have hmk0 : mkPair 0 = (⟨1, hA⟩, ⟨2, hB⟩) := by simp [mkPair, satMpPair]
      rw [hmk0]; dsimp only
      rw [hPf, satMrn_lt' φ x₀ ⟨2, hB⟩ (by dsimp [x₀]; omega)]
      have hmask : satEdgeMask ((satNodes φ)[x₀.val]) ((satNodes φ)[(⟨2, hB⟩ : Fin _).val]) =
          ((true, false), false, false) := by
        have hx0 := (satNodes_invariants φ x₀).1.mp rfl
        have h2k : ((satNodes φ)[2]).1.1.2 = 2 := (satNodes_invariants φ ⟨2, hB⟩).2.2.1.mp rfl
        have hxl := (satNodes_invariants φ x₀).2.2.2.2.2.2.1 hx0
        have h2l : ((satNodes φ)[2]).1.2 = 1 :=
          (satNodes_invariants φ ⟨2, hB⟩).2.2.2.2.2.2.2.1 (Or.inr h2k)
        rw [satEdgeMask_diffLayer _ _ (by dsimp only; omega)]; dsimp only
        simp [hx0, h2k]
      exact allowedSet_sub_lt_eq_of_mask hmask
    · intro Ll hLl last hlast
      simp only [links, List.getLast?_map, List.getLast?_range, show φ.length + 2 ≠ 0 by omega,
        ↓reduceIte, Option.map_some, Option.some.injEq] at hLl
      subst hLl; simp only [List.getLast?_singleton, Option.some.injEq] at hlast; subst hlast
      refine Or.inr ?_
      have hsub_eq : φ.length + 2 - 1 = φ.length + 1 := by omega
      have hmkL : mkPair (φ.length + 1) =
          (⟨3 + 2 * (flatLits φ).length, by omega⟩,
           ⟨4 + 2 * (flatLits φ).length, by omega⟩) := by
        dsimp only [mkPair, satMpPair]
        have h2 : ¬ φ.length + 1 ≤ φ.length := by omega
        simp [h2]
      rw [hsub_eq, hmkL]; dsimp only
      rw [hPf, satMrn_lt' φ _ y₀ (by dsimp [y₀]; omega)]
      have hmask : satEdgeMask ((satNodes φ)[(⟨3 + 2 * (flatLits φ).length,
          by omega⟩ : Fin (satBuildInstance φ).pot.numVars).val])
          ((satNodes φ)[y₀.val]) = ((true, false), false, false) := by
        have h5k := (satNodes_invariants φ ⟨3 + 2 * (flatLits φ).length, by omega⟩).2.2.2.1.mp rfl
        have hy7 := (satNodes_invariants φ y₀).2.2.2.2.2.1.mp rfl
        have h5l :=
          (satNodes_invariants φ ⟨3 + 2 * (flatLits φ).length, by omega⟩).2.2.2.2.2.2.2.2.2.1
            (Or.inl h5k)
        have hyl := (satNodes_invariants φ y₀).2.2.2.2.2.2.2.2.2.2.1 hy7
        rw [satEdgeMask_diffLayer _ _ (by omega)]; dsimp only
        simp [h5k, hy7]
      simp only [hmask]; decide
    · intro i hi p hp q hq
      simp only [links, List.length_map, List.length_range] at hi
      simp only [links, List.getElem_map, List.getElem_range, List.getLast?_singleton,
        List.head?_cons, Option.some.injEq] at hp hq
      subst hp; subst hq
      have hp_n := hpair_node i (by omega); have hq_n := hpair_node (i + 1) (by omega)
      have hlt_pq := satNodes_lt_of_layer_lt φ (mkPair i).1 (mkPair (i + 1)).2
        (by rw [hp_n.1, hq_n.2.1]; omega)
      rw [hPf, satMrn_lt' φ (mkPair i).1 (mkPair (i + 1)).2 hlt_pq]
      refine satEdgeMask_adj_lt _ _ (by rw [hp_n.1, hq_n.2.1]) ?_ ?_ ?_
      · have hk := hp_n.2.2.2.1
        by_cases h0 : i = 0; · left; simpa [h0] using hk
        · right; simpa [h0, show i ≤ φ.length by omega] using hk
      · have hk := hq_n.2.2.2.2.1
        have h0 : i + 1 ≠ 0 := by omega
        by_cases hl : i + 1 ≤ φ.length
        · left; simpa [h0, hl] using hk
        · right; simpa [h0, hl] using hk
      · rintro ⟨hi3, hj4, hv, hpol⟩
        dsimp only [mkPair] at hi3 hj4 hv hpol
        have hi0 : 0 < i := by
          by_contra h; have : i = 0 := by omega
          subst this; simp at hp_n; omega
        have hj_le : i + 1 ≤ φ.length := by by_contra h; simp [h] at hq_n; omega
        have hs1 := (hp_n.2.2.2.2.2 hi0 (by omega)).1
        have hs2 := hq_n.2.2.2.2.2 (by omega) hj_le
        rw [hv, ← congrArg Prod.fst hs2.2, hs2.1, congrArg Prod.snd hs2.2] at hs1
        exact hpol hs1.symm
    · intro i hi j hj hij p hp q hq
      simp only [links, List.length_map, List.length_range] at hi hj
      simp only [links, List.getElem_map, List.getElem_range, List.mem_singleton] at hp hq
      subst hp; subst hq
      rw [hPf]
      exact satMp_clique φ σ tOf htOf hclOf hsatOf i j hi hj hij
  · exact ⟨[mkPair 0], List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩,
      List.mem_singleton.mpr (Prod.ext (Fin.ext (by dsimp [mkPair, satMpPair]; rfl))
        (Fin.ext (by dsimp [mkPair, satMpPair]; rfl)))⟩

/-! ### Backward Direction: Literal Chain Implies Satisfiable `φ` -/

private theorem satMpr_link_info (φ : CNF ℕ) (p : Fin (satBuildInstance φ).pot.numVars ×
    Fin (satBuildInstance φ).pot.numVars)
    (hpar : inducedRel (satP φ) p.1 p.2 = .par) :
    ((satNodes φ)[p.1.val]).1.2 = ((satNodes φ)[p.2.val]).1.2 ∧
    ((satNodes φ)[p.1.val]).1.1.2 ≠ 0 ∧ ((satNodes φ)[p.1.val]).1.1.2 ≠ 7 ∧
    ((satNodes φ)[p.2.val]).1.1.2 ≠ 0 ∧ ((satNodes φ)[p.2.val]).1.1.2 ≠ 7 := by
  have hlen := satNodes_length φ
  have hnum : (satBuildInstance φ).pot.numVars = (satNodes φ).length := rfl
  have hcls : ∀ i : Fin (satBuildInstance φ).pot.numVars,
      (satBuildInstance φ).cls.getD i.val 0 = (i.val + 1) / 2 := satTopLayers_getD φ
  have hdiv : (p.1.val + 1) / 2 = (p.2.val + 1) / 2 := by
    rw [inducedRel_poOfLayer] at hpar; simp only [hcls] at hpar
    by_cases h1 : p.1 = p.2
    · exact congrArg (fun z : Fin (satBuildInstance φ).pot.numVars => (z.val + 1) / 2) h1
    · simp only [h1, ↓reduceIte] at hpar
      split_ifs at hpar; omega
  have hne_p : p.1 ≠ p.2 := fun h => by
    rw [h, inducedRel_self] at hpar; exact absurd hpar (by decide)
  have hne_val : p.1.val ≠ p.2.val := fun h => hne_p (Fin.ext h)
  have hinv1 := satNodes_invariants φ p.1
  have hinv2 := satNodes_invariants φ p.2
  have hnot0_1 : ((satNodes φ)[p.1.val]).1.1.2 ≠ 0 := fun h0 => by have := hinv1.1.mpr h0; omega
  have hnot0_2 : ((satNodes φ)[p.2.val]).1.1.2 ≠ 0 := fun h0 => by have := hinv2.1.mpr h0; omega
  have hnot7_1 : ((satNodes φ)[p.1.val]).1.1.2 ≠ 7 := fun h7 => by
    have := hinv1.2.2.2.2.2.1.mpr h7; have := p.2.isLt; omega
  have hnot7_2 : ((satNodes φ)[p.2.val]).1.1.2 ≠ 7 := fun h7 => by
    have := hinv2.2.2.2.2.2.1.mpr h7; have := p.1.isLt; omega
  have hpair_same : ∀ a b : Fin (satNodes φ).length,
      a.val < b.val → (a.val + 1) / 2 = (b.val + 1) / 2 →
      ((satNodes φ)[a.val]).1.2 = ((satNodes φ)[b.val]).1.2 := by
    intro a b hab hdv
    have ha_inv := satNodes_invariants φ a; have hb_inv := satNodes_invariants φ b
    by_cases ha1 : a.val = 1
    · have hb2 : b.val = 2 := by omega
      rw [ha_inv.2.2.2.2.2.2.2.1 (Or.inl (ha_inv.2.1.mp ha1)),
        hb_inv.2.2.2.2.2.2.2.1 (Or.inr (hb_inv.2.2.1.mp hb2))]
    · by_cases ha_mid : a.val < 3 + 2 * (flatLits φ).length
      · have ha3 : 3 ≤ a.val := by omega
        have hb_mid : b.val < 3 + 2 * (flatLits φ).length := by omega
        have hma := satNodes_mid_getElem φ a.val ha3 ha_mid
        have hmb := satNodes_mid_getElem φ b.val (by omega) hb_mid
        have hdiv_ab : (a.val - 3) / 2 = (b.val - 3) / 2 := by omega
        have hev_a : (a.val - 3) % 2 = 0 := by omega
        have hod_b : (b.val - 3) % 2 ≠ 0 := by omega
        simp only [hev_a, hod_b, ↓reduceIte] at hma hmb
        have h1 := congrArg (fun s : SatNode => s.1.2) hma
        have h2 := congrArg (fun s : SatNode => s.1.2) hmb
        dsimp at h1 h2; simp only [h1, h2, hdiv_ab]
      · have ha_last : a.val = 3 + 2 * (flatLits φ).length := by
          have := b.isLt; omega
        have hb_last : b.val = 4 + 2 * (flatLits φ).length := by omega
        rw [ha_inv.2.2.2.2.2.2.2.2.2.1 (Or.inl (ha_inv.2.2.2.1.mp ha_last)),
          hb_inv.2.2.2.2.2.2.2.2.2.1 (Or.inr (hb_inv.2.2.2.2.1.mp hb_last))]
  have hlay : ((satNodes φ)[p.1.val]).1.2 = ((satNodes φ)[p.2.val]).1.2 := by
    rcases lt_or_gt_of_ne hne_val with h | h
    · exact hpair_same p.1 p.2 h hdiv
    · exact (hpair_same p.2 p.1 h hdiv.symm).symm
  exact ⟨hlay, hnot0_1, hnot7_1, hnot0_2, hnot7_2⟩

private theorem satMpr_layer_lt (φ : CNF ℕ) (u v : Fin (satBuildInstance φ).pot.numVars)
    (huv : u.val < v.val) (hfeq : ((satBuildInstance φ).pot.toMultiRelNet u v).erase .eq = {.lt}) :
    ((satNodes φ)[u.val]).1.2 < ((satNodes φ)[v.val]).1.2 := by
  have hle := (satNodes_invariants φ u).2.2.2.2.2.2.2.2.2.2.2.2 v (le_of_lt huv)
  refine lt_of_le_of_ne hle fun heq => ?_
  rw [satMrn_lt_same φ u v huv heq] at hfeq; dsimp only at hfeq
  split_ifs at hfeq <;> exact absurd hfeq (by decide)

private theorem satMpr_forced_lt (φ : CNF ℕ) (u v : Fin (satBuildInstance φ).pot.numVars)
    (hl : ((satNodes φ)[u.val]).1.2 < ((satNodes φ)[v.val]).1.2)
    (hfeq : ((satBuildInstance φ).pot.toMultiRelNet u v).erase .eq = {.lt})
    (hv7 : ((satNodes φ)[v.val]).1.1.2 ≠ 7) :
    (((satNodes φ)[u.val]).1.1.2 = 0 ∨ ((satNodes φ)[u.val]).1.1.2 = 1 ∨
      ((satNodes φ)[u.val]).1.1.2 = 3 ∨ ((satNodes φ)[u.val]).1.1.2 = 5) ∧
    (((satNodes φ)[v.val]).1.1.2 = 2 ∨ ((satNodes φ)[v.val]).1.1.2 = 4 ∨
      ((satNodes φ)[v.val]).1.1.2 = 6) ∧
    ((satNodes φ)[v.val]).1.2 = ((satNodes φ)[u.val]).1.2 + 1 := by
  have huv := satNodes_lt_of_layer_lt φ u v hl
  rw [satMrn_lt_diff φ u v huv (ne_of_lt hl)] at hfeq; dsimp only at hfeq
  split_ifs at hfeq with c1 c2 c3
  · exact absurd hfeq (by decide)
  · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at c2
    rcases c2 with (⟨h0, h2⟩ | ⟨_, h7⟩) | ⟨⟨⟨huA, hvB⟩, hlv⟩, _⟩
    · exact ⟨Or.inl h0, Or.inl h2, by
        rw [(satNodes_invariants φ u).2.2.2.2.2.2.1 h0,
          (satNodes_invariants φ v).2.2.2.2.2.2.2.1 (Or.inr h2)]⟩
    · exact absurd h7 hv7
    · exact ⟨by rcases huA with (h | h) | h <;> [exact Or.inr (Or.inl h);
          exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr h))],
        by rcases hvB with (h | h) | h <;> [exact Or.inl h; exact Or.inr (Or.inl h);
          exact Or.inr (Or.inr h)], hlv⟩
  · exact absurd hfeq (by decide)
  · exact absurd hfeq (by decide)

private theorem satMpr_len1 (φ : CNF ℕ)
    (L : List (Fin (satBuildInstance φ).pot.numVars × Fin (satBuildInstance φ).pot.numVars))
    (hL : IsLink (satP φ) (satBuildInstance φ).pot.toMultiRelNet L) : L.length = 1 := by
  have hcls : ∀ i : Fin (satBuildInstance φ).pot.numVars,
      (satBuildInstance φ).cls.getD i.val 0 = (i.val + 1) / 2 := satTopLayers_getD φ
  have hPf : composePO (satP φ) (satBuildInstance φ).pot.toMultiRelNet =
      (satBuildInstance φ).pot.toMultiRelNet :=
    (satBuildInstance_fourConsistent_and_consistent φ).2.1
  rcases hL with ⟨hL_ne, hL_par, hL_lt, hL_p, hL_same, _⟩
  rw [hPf] at hL_p hL_same
  by_contra hne1
  have hge2 : 2 ≤ L.length := by have := List.length_pos_of_ne_nil hL_ne; omega
  have hlt01_P : (satP φ).lt L[0].1 L[1].1 := (hL_lt 0 (by omega) 1 (by omega) (by omega)).1
  change (satBuildInstance φ).cls.getD L[0].1.val 0 <
    (satBuildInstance φ).cls.getD L[1].1.val 0 at hlt01_P
  rw [hcls, hcls] at hlt01_P
  have hlt01 := satMpr_layer_lt φ L[0].1 L[1].1 (by omega)
    (hL_same 0 (by omega) 1 (by omega) (by omega)).1
  obtain ⟨hlay0, h0n0, _, h0bn0, _⟩ := satMpr_link_info φ L[0] (hL_par L[0] (List.getElem_mem _))
  obtain ⟨hlay1, _, h1n7, _, h1bn7⟩ := satMpr_link_info φ L[1] (hL_par L[1] (List.getElem_mem _))
  have ha := satMpr_forced_lt φ L[0].1 L[1].1 hlt01
    (hL_same 0 (by omega) 1 (by omega) (by omega)).1 h1n7
  have hb := satMpr_forced_lt φ L[0].2 L[1].2 (by omega)
    (hL_same 0 (by omega) 1 (by omega) (by omega)).2 h1bn7
  have h1 := ha.1.resolve_left h0n0
  have h2 := hb.1.resolve_left h0bn0
  have hf0 := hL_p L[0] (List.getElem_mem _)
  have hp0 := hL_par L[0] (List.getElem_mem _)
  rcases lt_trichotomy L[0].1.val L[0].2.val with hlt | heq | hgt
  · rw [satMrn_lt' φ L[0].1 L[0].2 hlt] at hf0
    have hmask : satEdgeMask ((satNodes φ)[L[0].1.val]) ((satNodes φ)[L[0].2.val]) =
        ((false, false), true, false) := by
      rw [satEdgeMask_sameLayer _ _ hlay0]
      rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> simp [h1, h2]
    rw [hmask] at hf0; exact absurd hf0 (by decide)
  · have : L[0].1 = L[0].2 := Fin.ext heq
    rw [this, inducedRel_self] at hp0; exact absurd hp0 (by decide)
  · rw [satBuildInstance_mrn_of_gt φ L[0].1 L[0].2 hgt,
      satMrn_lt' φ L[0].2 L[0].1 hgt] at hf0
    have hmask : satEdgeMask ((satNodes φ)[L[0].2.val]) ((satNodes φ)[L[0].1.val]) =
        ((false, false), true, false) := by
      rw [satEdgeMask_sameLayer _ _ hlay0.symm]
      rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> simp [h1, h2]
    rw [hmask] at hf0
    have hmem : PotRel.lt ∈ ({PotRel.lt, PotRel.gt} : Finset PotRel) := by simp
    rw [← hf0, Finset.mem_erase, PotRel.mem_invSet] at hmem
    exact absurd hmem.2 (by decide)

private theorem satNodes_layer_ge2_of_gt2 (φ : CNF ℕ)
    (x : Fin (satBuildInstance φ).pot.numVars) (hx : 2 < x.val) :
    2 ≤ ((satNodes φ)[x.val]).1.2 := by
  have hinv := satNodes_invariants φ x
  have hxk := hinv.2.2.2.2.2.2.2.2.2.2.2.1
  have hcases : ((satNodes φ)[x.val]).1.1.2 = 0 ∨ ((satNodes φ)[x.val]).1.1.2 = 1 ∨
      ((satNodes φ)[x.val]).1.1.2 = 2 ∨ ((satNodes φ)[x.val]).1.1.2 = 3 ∨
      ((satNodes φ)[x.val]).1.1.2 = 4 ∨ ((satNodes φ)[x.val]).1.1.2 = 5 ∨
      ((satNodes φ)[x.val]).1.1.2 = 6 ∨ ((satNodes φ)[x.val]).1.1.2 = 7 := by omega
  rcases hcases with h | h | h | h | h | h | h | h
  · have := hinv.1.mpr h; omega
  · have := hinv.2.1.mpr h; omega
  · have := hinv.2.2.1.mpr h; omega
  · have := hinv.2.2.2.2.2.2.2.2.1 (Or.inl h); omega
  · have := hinv.2.2.2.2.2.2.2.2.1 (Or.inr h); omega
  · have := hinv.2.2.2.2.2.2.2.2.2.1 (Or.inl h); omega
  · have := hinv.2.2.2.2.2.2.2.2.2.1 (Or.inr h); omega
  · have := hinv.2.2.2.2.2.2.2.2.2.2.1 h; omega

private theorem satEdgeMask_kind2_par (u v : SatNode) (hu : u.1.1.2 = 2) (hl : u.1.2 ≠ v.1.2) :
    (satEdgeMask u v).2.1 = true := by
  rw [satEdgeMask_diffLayer u v hl]; dsimp only
  rw [hu]
  have h0 : ((2 : ℕ) == 0) = false := rfl
  have h1 : ((2 : ℕ) == 1) = false := rfl
  have h3 : ((2 : ℕ) == 3) = false := rfl
  have h5 : ((2 : ℕ) == 5) = false := rfl
  simp only [h0, h1, h3, h5, Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  split_ifs <;> rfl

private theorem satMpr_chain_len (φ : CNF ℕ) (x y : Fin (satBuildInstance φ).pot.numVars)
    (C : List (List (Fin (satBuildInstance φ).pot.numVars × Fin (satBuildInstance φ).pot.numVars)))
    (hxy_lt : (satP φ).lt x y)
    (hxy_par : ((satBuildInstance φ).pot.toMultiRelNet x y).erase .eq = {.par})
    (hhead : ∀ L₁, C.head? = some L₁ → ∀ first, L₁.head? = some first →
      x = first.2 ∨ (satBuildInstance φ).pot.toMultiRelNet x first.2 ⊆ {.lt, .eq})
    (htail : ∀ L_last, C.getLast? = some L_last → ∀ last, L_last.getLast? = some last →
      y = last.1 ∨ (satBuildInstance φ).pot.toMultiRelNet last.1 y ⊆ {.lt, .eq})
    (hC_pos : 0 < C.length)
    (hA : (1 : ℕ) < (satBuildInstance φ).pot.numVars)
    (hB : (2 : ℕ) < (satBuildInstance φ).pot.numVars)
    (h0_eq : C[0] = [(⟨1, hA⟩, ⟨2, hB⟩)])
    (hchain_layers : ∀ i (hi : i < C.length), ∃ p, C[i] = [p] ∧
      ((satNodes φ)[p.1.val]).1.2 = i + 1 ∧ ((satNodes φ)[p.2.val]).1.2 = i + 1 ∧
      (((satNodes φ)[p.1.val]).1.1.2 = 1 ∨ ((satNodes φ)[p.1.val]).1.1.2 = 3 ∨
        ((satNodes φ)[p.1.val]).1.1.2 = 5) ∧
      (((satNodes φ)[p.2.val]).1.1.2 = 2 ∨ ((satNodes φ)[p.2.val]).1.1.2 = 4 ∨
        ((satNodes φ)[p.2.val]).1.1.2 = 6)) :
    C.length = φ.length + 2 := by
  have hcls : ∀ i : Fin (satBuildInstance φ).pot.numVars,
      (satBuildInstance φ).cls.getD i.val 0 = (i.val + 1) / 2 := satTopLayers_getD φ
  have hx_k : ((satNodes φ)[x.val]).1.1.2 = 0 ∨ ((satNodes φ)[x.val]).1.1.2 = 2 := by
    have hh := hhead _ (by rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hC_pos, h0_eq])
      (⟨1, hA⟩, ⟨2, hB⟩) rfl
    rcases hh with rfl | hsub
    · exact Or.inr ((satNodes_invariants φ ⟨2, hB⟩).2.2.1.mp rfl)
    · rcases lt_trichotomy x.val 2 with hlt_x2 | heq_x2 | hgt_x2
      · by_cases hx0 : x.val = 0
        · exact Or.inl ((satNodes_invariants φ x).1.mp hx0)
        · exfalso
          have hx1 : x = ⟨1, hA⟩ := Fin.ext (by dsimp only; omega)
          rw [hx1] at hsub
          have hgt_in : PotRel.gt ∈ (satBuildInstance φ).pot.toMultiRelNet ⟨1, hA⟩ ⟨2, hB⟩ := by
            have h1k := (satNodes_invariants φ ⟨1, hA⟩).2.1.mp rfl
            have h2k := (satNodes_invariants φ ⟨2, hB⟩).2.2.1.mp rfl
            have h1l := (satNodes_invariants φ ⟨1, hA⟩).2.2.2.2.2.2.2.1 (Or.inl h1k)
            have h2l := (satNodes_invariants φ ⟨2, hB⟩).2.2.2.2.2.2.2.1 (Or.inr h2k)
            rw [satMrn_lt_same φ ⟨1, hA⟩ ⟨2, hB⟩ (by dsimp only; omega) (by rw [h1l, h2l])]
            dsimp only
            simp [h1k, h2k]
          exact absurd (hsub hgt_in) (by decide)
      · have : x = ⟨2, hB⟩ := Fin.ext heq_x2; subst this
        exact Or.inr ((satNodes_invariants φ ⟨2, hB⟩).2.2.1.mp rfl)
      · exfalso
        dsimp only at hsub
        have hgt_eq : (satBuildInstance φ).pot.toMultiRelNet x ⟨2, hB⟩ =
            PotRel.invSet ((satBuildInstance φ).pot.toMultiRelNet ⟨2, hB⟩ x) :=
          satBuildInstance_mrn_of_gt φ x ⟨2, hB⟩ hgt_x2
        rw [hgt_eq] at hsub
        have hpar_in : PotRel.par ∈ (satBuildInstance φ).pot.toMultiRelNet ⟨2, hB⟩ x := by
          rw [satMrn_lt' φ ⟨2, hB⟩ x hgt_x2]
          have h2k := (satNodes_invariants φ ⟨2, hB⟩).2.2.1.mp rfl
          have h2l := (satNodes_invariants φ ⟨2, hB⟩).2.2.2.2.2.2.2.1 (Or.inr h2k)
          have hx_lay : 2 ≤ ((satNodes φ)[x.val]).1.2 := satNodes_layer_ge2_of_gt2 φ x hgt_x2
          have hpar := satEdgeMask_kind2_par ((satNodes φ)[(⟨2, hB⟩ : Fin _).val])
            ((satNodes φ)[x.val]) h2k (by omega)
          exact mem_par_allowedSet_of_mask hpar
        have : PotRel.par ∈ PotRel.invSet ((satBuildInstance φ).pot.toMultiRelNet ⟨2, hB⟩ x) := by
          rw [PotRel.mem_invSet]; exact hpar_in
        exact absurd (hsub this) (by decide)
  have hy_k : ((satNodes φ)[y.val]).1.1.2 = 5 ∨ ((satNodes φ)[y.val]).1.1.2 = 7 := by
    change (satBuildInstance φ).cls.getD x.val 0 < (satBuildInstance φ).cls.getD y.val 0 at hxy_lt
    rw [hcls, hcls] at hxy_lt
    have hxy : x.val < y.val := by omega
    have hxy_lay : ((satNodes φ)[x.val]).1.2 < ((satNodes φ)[y.val]).1.2 := by
      have hle := (satNodes_invariants φ x).2.2.2.2.2.2.2.2.2.2.2.2 y (le_of_lt hxy)
      refine lt_of_le_of_ne hle fun heq_l => ?_
      rcases hx_k with h0 | h2
      · have hx0 := (satNodes_invariants φ x).1.mpr h0
        have hy0 := satNodes_kind_of_layer0 φ y
          (heq_l.symm.trans ((satNodes_invariants φ x).2.2.2.2.2.2.1 h0))
        have := (satNodes_invariants φ y).1.mpr hy0; omega
      · have hx2 := (satNodes_invariants φ x).2.2.1.mpr h2
        have hyl := heq_l.symm.trans ((satNodes_invariants φ x).2.2.2.2.2.2.2.1 (Or.inr h2))
        have hy_ge2 := satNodes_layer_ge2_of_gt2 φ y (by omega)
        omega
    rw [satMrn_lt_diff φ x y hxy (ne_of_lt hxy_lay)] at hxy_par; dsimp only at hxy_par
    split_ifs at hxy_par with c1 c2 c3
    · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at c1
      rcases c1 with (((⟨_, h7⟩ | ⟨_, h5⟩) | ⟨_, h7⟩) | ⟨_, h5⟩) | ⟨h4, _⟩
      · exact Or.inr h7
      · exact Or.inl h5
      · exact Or.inr h7
      · exact Or.inl h5
      · rcases hx_k with h | h <;> omega
    · exact absurd hxy_par (by decide)
    · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at c3
      rcases hx_k with h | h <;> simp [h] at c3
    · exact absurd hxy_par (by decide)
  obtain ⟨pL, hpL, hlpL, _, hpLA, _⟩ := hchain_layers (C.length - 1) (by omega)
  have ht := htail C[C.length - 1]
    (by rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]) pL
    (by rw [hpL]; simp)
  have hpL_5 : ((satNodes φ)[pL.1.val]).1.1.2 = 5 := by
    rcases ht with rfl | hsub
    · rcases hy_k with h5 | h7
      · exact h5
      · rcases hpLA with h | h | h <;> omega
    · have hle_ly : ((satNodes φ)[pL.1.val]).1.2 ≤ ((satNodes φ)[y.val]).1.2 := by
        have hly : ((satNodes φ)[y.val]).1.2 = φ.length + 2 ∨
            ((satNodes φ)[y.val]).1.2 = φ.length + 3 := by
          rcases hy_k with h5 | h7
          · exact Or.inl ((satNodes_invariants φ y).2.2.2.2.2.2.2.2.2.1 (Or.inl h5))
          · exact Or.inr ((satNodes_invariants φ y).2.2.2.2.2.2.2.2.2.2.1 h7)
        have hlp_le : ((satNodes φ)[pL.1.val]).1.2 ≤ φ.length + 2 := by
          rcases hpLA with h | h | h
          · rw [(satNodes_invariants φ pL.1).2.2.2.2.2.2.2.1 (Or.inl h)]; omega
          · have := (satNodes_invariants φ pL.1).2.2.2.2.2.2.2.2.1 (Or.inl h); omega
          · rw [(satNodes_invariants φ pL.1).2.2.2.2.2.2.2.2.2.1 (Or.inl h)]
        omega
      by_cases heq_ly : ((satNodes φ)[pL.1.val]).1.2 = ((satNodes φ)[y.val]).1.2
      · rcases hy_k with h5 | h7
        · rcases hpLA with h | h | h
          · have := (satNodes_invariants φ pL.1).2.2.2.2.2.2.2.1 (Or.inl h)
            have := (satNodes_invariants φ y).2.2.2.2.2.2.2.2.2.1 (Or.inl h5); omega
          · have := (satNodes_invariants φ pL.1).2.2.2.2.2.2.2.2.1 (Or.inl h)
            have := (satNodes_invariants φ y).2.2.2.2.2.2.2.2.2.1 (Or.inl h5); omega
          · exact h
        · have := (satNodes_invariants φ y).2.2.2.2.2.2.2.2.2.2.1 h7
          have := satNodes_kind_lt_7_layer_lt φ pL.1 (by rcases hpLA with h | h | h <;> omega)
          omega
      · have hlt_py : ((satNodes φ)[pL.1.val]).1.2 < ((satNodes φ)[y.val]).1.2 := by omega
        have hpy := satNodes_lt_of_layer_lt φ pL.1 y hlt_py
        rw [satMrn_lt_diff φ pL.1 y hpy (ne_of_lt hlt_py)] at hsub; dsimp only at hsub
        split_ifs at hsub with c1 c2 c3
        · exact absurd (hsub (show PotRel.par ∈ _ by decide)) (by decide)
        · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at c2
          rcases c2 with (⟨h0, _⟩ | ⟨h5, _⟩) | ⟨⟨⟨_, hyB⟩, _⟩, _⟩
          · rcases hpLA with h | h | h <;> omega
          · exact h5
          · rcases hy_k with h | h <;> rcases hyB with (h' | h') | h' <;> omega
        · exact absurd (hsub (show PotRel.par ∈ _ by decide)) (by decide)
        · exact absurd (hsub (show PotRel.par ∈ _ by decide)) (by decide)
  have hlp_eq := (satNodes_invariants φ pL.1).2.2.2.2.2.2.2.2.2.1 (Or.inl hpL_5)
  omega

private theorem satToLiteralChain_mpr (φ : CNF ℕ)
    (hmem : satBuildInstance φ ∈ LiteralChainPairLang) :
    φ.Satisfiable := by
  classical
  have hlen := satNodes_length φ
  have hnum : (satBuildInstance φ).pot.numVars = (satNodes φ).length := rfl
  have hA : (1 : ℕ) < (satBuildInstance φ).pot.numVars := by omega
  have hB : (2 : ℕ) < (satBuildInstance φ).pot.numVars := by omega
  obtain ⟨_, hPf, _, _⟩ := satBuildInstance_fourConsistent_and_consistent φ
  have hcls : ∀ i : Fin (satBuildInstance φ).pot.numVars,
      (satBuildInstance φ).cls.getD i.val 0 = (i.val + 1) / 2 := satTopLayers_getD φ
  rcases hmem with ⟨_, _, _, _, _, _, x, y, C, hC, L₀, hL₀, h12_mem⟩
  change IsChain (satP φ) (satBuildInstance φ).pot.toMultiRelNet x y C at hC
  have hPf' : composePO (satP φ) (satBuildInstance φ).pot.toMultiRelNet =
      (satBuildInstance φ).pot.toMultiRelNet := hPf
  rcases hC with ⟨hxy_lt, hxy_par, hC_ne, hlinks, hlink_lt, hhead, htail, hadj, hclique⟩
  rw [hPf'] at hxy_par hhead htail hadj hclique
  have hsing : ∀ i (hi : i < C.length), ∃ p, C[i] = [p] := fun i hi => by
    have hl1 := satMpr_len1 φ C[i] (hlinks C[i] (List.getElem_mem hi))
    match h : C[i] with
    | [p] => exact ⟨p, rfl⟩
    | [] => simp [h] at hl1
    | _ :: _ :: _ => simp [h] at hl1
  have hC_pos : 0 < C.length := List.length_pos_of_ne_nil hC_ne
  have h0_eq : C[0] = [(⟨1, hA⟩, ⟨2, hB⟩)] := by
    obtain ⟨i0, hi0, hget0⟩ := List.mem_iff_getElem.mp hL₀
    obtain ⟨p0, hp0⟩ := hsing 0 hC_pos
    by_cases hiz : i0 = 0
    · subst hiz; rw [hget0] at hp0 ⊢; rw [hp0] at h12_mem
      simp only [List.mem_singleton] at h12_mem
      exact hp0.trans (congrArg (fun z => [z]) (h12_mem.symm.trans rfl))
    · exfalso
      have hlt_step : ∀ k (hk : k < C.length), 0 < k →
        ∀ a ∈ C[0], ∀ b ∈ C[k], (satP φ).lt a.1 b.1 := by
        let _ : PartialOrder (Fin (satBuildInstance φ).pot.numVars) := satP φ
        intro k hk hk0; induction k with
        | zero => omega
        | succ k' ih =>
          intro a ha b hb
          by_cases hk'0 : k' = 0
          · subst hk'0; exact hlink_lt 0 (by omega) a ha b hb
          · obtain ⟨m, hm⟩ := hsing k' (by omega)
            exact lt_trans (ih (by omega) (by omega) a ha m (by rw [hm]; simp))
              (hlink_lt k' (by omega) m (by rw [hm]; simp) b hb)
      have hlt0 := hlt_step i0 hi0 (by omega) p0 (by rw [hp0]; simp)
        (⟨1, hA⟩, ⟨2, hB⟩) (by rw [hget0]; exact h12_mem)
      change (satBuildInstance φ).cls.getD p0.1.val 0 <
        (satBuildInstance φ).cls.getD (⟨1, hA⟩ : Fin _).val 0 at hlt0
      rw [hcls, hcls] at hlt0; dsimp only at hlt0
      have hp0_zero : p0.1.val = 0 := by omega
      have h0n0 := (satMpr_link_info φ p0 ((hlinks C[0] (List.getElem_mem hC_pos)).2.1 p0
        (by rw [hp0]; simp))).2.1
      exact h0n0 ((satNodes_invariants φ p0.1).1.mp hp0_zero)
  have hchain_layers : ∀ i (hi : i < C.length), ∃ p, C[i] = [p] ∧
      ((satNodes φ)[p.1.val]).1.2 = i + 1 ∧ ((satNodes φ)[p.2.val]).1.2 = i + 1 ∧
      (((satNodes φ)[p.1.val]).1.1.2 = 1 ∨ ((satNodes φ)[p.1.val]).1.1.2 = 3 ∨
        ((satNodes φ)[p.1.val]).1.1.2 = 5) ∧
      (((satNodes φ)[p.2.val]).1.1.2 = 2 ∨ ((satNodes φ)[p.2.val]).1.1.2 = 4 ∨
        ((satNodes φ)[p.2.val]).1.1.2 = 6) := by
    intro i; induction i with
    | zero =>
      intro _
      have h1 := satNodes_invariants φ ⟨1, hA⟩; have h2 := satNodes_invariants φ ⟨2, hB⟩
      exact ⟨(⟨1, hA⟩, ⟨2, hB⟩), h0_eq, h1.2.2.2.2.2.2.2.1 (Or.inl (h1.2.1.mp rfl)),
        h2.2.2.2.2.2.2.2.1 (Or.inr (h2.2.2.1.mp rfl)),
        Or.inl (h1.2.1.mp rfl), Or.inl (h2.2.2.1.mp rfl)⟩
    | succ i ih =>
      intro hi
      obtain ⟨p, hp, hlp1, _, hpA, _⟩ := ih (by omega)
      obtain ⟨q, hq⟩ := hsing (i + 1) hi
      have hlt_pq : (satP φ).lt p.1 q.1 := hlink_lt i hi p (by rw [hp]; simp) q (by rw [hq]; simp)
      change (satBuildInstance φ).cls.getD p.1.val 0 <
        (satBuildInstance φ).cls.getD q.1.val 0 at hlt_pq
      rw [hcls, hcls] at hlt_pq
      obtain ⟨hlq, hqn0, hqn7, hqbn0, hqbn7⟩ :=
        satMpr_link_info φ q ((hlinks C[i + 1] (List.getElem_mem hi)).2.1 q (by rw [hq]; simp))
      have hfeq := hadj i hi p (by rw [hp]; simp) q (by rw [hq]; simp)
      have hpar_q : (q.1.val + 1) / 2 = (q.2.val + 1) / 2 := by
        have hpq := (hlinks C[i + 1] (List.getElem_mem hi)).2.1 q (by rw [hq]; simp)
        rw [inducedRel_poOfLayer] at hpq; simp only [hcls] at hpq
        by_cases h1 : q.1 = q.2
        · exact congrArg (fun z : Fin (satBuildInstance φ).pot.numVars => (z.val + 1) / 2) h1
        · simp only [h1, ↓reduceIte] at hpq; split_ifs at hpq; omega
      have hlt_pq2 := satMpr_layer_lt φ p.1 q.2 (by omega) hfeq
      have hinf := satMpr_forced_lt φ p.1 q.2 hlt_pq2 hfeq hqbn7
      have hqA : ((satNodes φ)[q.1.val]).1.1.2 = 1 ∨ ((satNodes φ)[q.1.val]).1.1.2 = 3 ∨
          ((satNodes φ)[q.1.val]).1.1.2 = 5 := by
        have hlink_q := hlinks C[i + 1] (List.getElem_mem hi)
        have hfq := hlink_q.2.2.2.1 q (by rw [hq]; simp)
        rw [hPf'] at hfq
        have hpq := hlink_q.2.1 q (by rw [hq]; simp)
        rcases lt_trichotomy q.1.val q.2.val with hlt | heq | hgt
        · rw [satMrn_lt_same φ q.1 q.2 hlt hlq] at hfq; dsimp only at hfq
          split_ifs at hfq with hsp
          · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hsp
            rcases hsp with (⟨h, _⟩ | ⟨h, _⟩) | ⟨⟨h, _⟩, _⟩ <;>
              [exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h)]
          · exact absurd hfq (by decide)
        · exfalso; have : q.1 = q.2 := Fin.ext heq
          rw [this, inducedRel_self] at hpq; exact absurd hpq (by decide)
        · rw [satBuildInstance_mrn_of_gt φ q.1 q.2 hgt,
            satMrn_lt_same φ q.2 q.1 hgt hlq.symm] at hfq
          dsimp only at hfq
          split_ifs at hfq with hsp
          · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hsp
            rcases hsp with (⟨h, _⟩ | ⟨h, _⟩) | ⟨⟨h, _⟩, _⟩ <;>
              rcases hinf.2.1 with h' | h' | h' <;> omega
          · have hmem : PotRel.lt ∈ ({PotRel.lt, PotRel.gt} : Finset PotRel) := by simp
            rw [← hfq, Finset.mem_erase, PotRel.mem_invSet] at hmem
            exact absurd hmem.2 (by decide)
      exact ⟨q, hq, by omega, by omega, hqA, hinf.2.1⟩
  have hC_len : C.length = φ.length + 2 :=
    satMpr_chain_len φ x y C hxy_lt hxy_par hhead htail hC_pos hA hB h0_eq hchain_layers
  let σ : ℕ → Bool := fun v =>
    decide (∃ (j : ℕ) (hj : j < φ.length)
      (p : Fin (satBuildInstance φ).pot.numVars × Fin (satBuildInstance φ).pot.numVars),
      C[j + 1]'(by omega) = [p] ∧ ((satNodes φ)[p.1.val]).2 = (v, true))
  refine ⟨σ, (CNF.eval_eq_true_iff σ φ).mpr fun c hc => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
  obtain ⟨p, hp, hlp1, _, hpA, _⟩ := hchain_layers (j + 1) (by omega)
  have hp_k3 : ((satNodes φ)[p.1.val]).1.1.2 = 3 := by
    rcases hpA with h1 | h3 | h5
    · have := (satNodes_invariants φ p.1).2.2.2.2.2.2.2.1 (Or.inl h1); omega
    · exact h3
    · have := (satNodes_invariants φ p.1).2.2.2.2.2.2.2.2.2.1 (Or.inl h5); omega
  set K := (flatLits φ).length
  have hp_ge3 : 3 ≤ p.1.val := by
    by_contra hlt; have : p.1.val = 0 ∨ p.1.val = 1 ∨ p.1.val = 2 := by omega
    rcases this with h | h | h
    · have := (satNodes_invariants φ p.1).1.mp h; omega
    · have := (satNodes_invariants φ p.1).2.1.mp h; omega
    · have := (satNodes_invariants φ p.1).2.2.1.mp h; omega
  have hp_lt_mid : p.1.val < 3 + 2 * K := by
    by_contra hge
    have : p.1.val = 3 + 2 * K ∨ p.1.val = 4 + 2 * K ∨ p.1.val = 5 + 2 * K := by omega
    rcases this with h | h | h
    · have := (satNodes_invariants φ p.1).2.2.2.1.mp h; omega
    · have := (satNodes_invariants φ p.1).2.2.2.2.1.mp h; omega
    · have := (satNodes_invariants φ p.1).2.2.2.2.2.1.mp h; omega
  have hp_mid := satNodes_mid_getElem φ p.1.val hp_ge3 hp_lt_mid
  have hp_even : (p.1.val - 3) % 2 = 0 := by
    by_contra hodd; simp only [hodd, ↓reduceIte] at hp_mid
    have := congrArg (fun s : SatNode => s.1.1.2) hp_mid; dsimp at this; omega
  simp only [hp_even, ↓reduceIte] at hp_mid
  set fl_t := (flatLits φ)[(p.1.val - 3) / 2]'(by omega)
  have hfl_cl : fl_t.1 = j := by
    have := congrArg (fun s : SatNode => s.1.2) hp_mid; dsimp at this; omega
  have hfl_lit : ((satNodes φ)[p.1.val]).2 = fl_t.2 := by
    have := congrArg Prod.snd hp_mid; dsimp at this; exact this
  have hmem_c : fl_t.2 ∈ φ[j] := by
    obtain ⟨hj', hl'⟩ := (mem_flatLits_iff φ fl_t.1 fl_t.2).mp (List.getElem_mem _)
    simpa [hfl_cl] using hl'
  rw [Clause.eval_eq_true_iff]
  refine ⟨fl_t.2, hmem_c, ?_⟩
  cases hb : fl_t.2.2
  · simp only [σ, decide_eq_false_iff_not]
    rintro ⟨j', hj', q, hq, hq_val⟩
    obtain ⟨q', hq', hlq1, _, hq'A, _⟩ := hchain_layers (j' + 1) (by omega)
    rw [hq] at hq'; injection hq' with hq_eq; subst q'
    have hq_k3 : ((satNodes φ)[q.1.val]).1.1.2 = 3 := by
      rcases hq'A with h1 | h3 | h5
      · have := (satNodes_invariants φ q.1).2.2.2.2.2.2.2.1 (Or.inl h1); omega
      · exact h3
      · have := (satNodes_invariants φ q.1).2.2.2.2.2.2.2.2.2.1 (Or.inl h5); omega
    have hj_ne : j ≠ j' := fun heq => by
      subst heq; rw [hp] at hq; injection hq with h2
      rw [← h2, hfl_lit, Prod.mk.injEq] at hq_val; rw [hq_val.2] at hb
      exact Bool.false_ne_true hb.symm
    rcases lt_or_gt_of_ne hj_ne with hlt_j | hgt_j
    · have hcl := (hclique (j + 1) (by omega) (j' + 1) (by omega) (by omega) p (by rw [hp]; simp)
        q (by rw [hq]; simp)).1
      have hlt_pq := satNodes_lt_of_layer_lt φ p.1 q.1 (by rw [hlp1, hlq1]; omega)
      rw [satMrn_lt' φ p.1 q.1 hlt_pq] at hcl
      have hmask : satEdgeMask ((satNodes φ)[p.1.val]) ((satNodes φ)[q.1.val]) =
          ((false, false), (true, false)) := by
        rw [satEdgeMask_diffLayer _ _ (by rw [hlp1, hlq1]; omega)]; dsimp only
        simp [hp_k3, hq_k3, hfl_lit, hq_val, hb]
      simp only [hmask] at hcl; exact absurd hcl (by decide)
    · have hcl := (hclique (j' + 1) (by omega) (j + 1) (by omega) (by omega) q (by rw [hq]; simp)
        p (by rw [hp]; simp)).1
      have hlt_qp := satNodes_lt_of_layer_lt φ q.1 p.1 (by rw [hlp1, hlq1]; omega)
      rw [satMrn_lt' φ q.1 p.1 hlt_qp] at hcl
      have hmask : satEdgeMask ((satNodes φ)[q.1.val]) ((satNodes φ)[p.1.val]) =
          ((false, false), (true, false)) := by
        rw [satEdgeMask_diffLayer _ _ (by rw [hlp1, hlq1]; omega)]; dsimp only
        simp [hp_k3, hq_k3, hfl_lit, hq_val, hb]
      simp only [hmask] at hcl; exact absurd hcl (by decide)
  · simp only [σ, decide_eq_true_eq]
    exact ⟨j, hj, p, hp, by rw [hfl_lit]; exact Prod.ext rfl hb⟩

/-- **NP-Hardness of Literal Chain Membership (`lem:Rpoly`, `main.tex:707`)**:
Deciding whether a given incomparable pair participates in a literal chain (`IsChain`) in a
4-consistent, globally consistent TOP-composed POT network is NP-hard under polynomial-time
many-one reductions. -/
public theorem literal_chain_pair_npHard :
    NPHard encLiteralChainPairInstance LiteralChainPairLang := by
  refine CookLevin.SAT_npHard.trans ⟨satToLiteralChain, computableInPolyTime_satToLiteralChain, ?_⟩
  intro φ
  by_cases hemp : φ.any List.isEmpty = true
  · rw [satToLiteralChain_eq_noChain φ hemp, mem_SAT]
    constructor
    · rintro ⟨σ, hσ⟩
      rw [List.any_eq_true] at hemp
      rcases hemp with ⟨c, hc, hc_emp⟩
      rw [List.isEmpty_iff] at hc_emp; subst hc_emp
      rw [CNF.eval_eq_true_iff] at hσ
      exact absurd (hσ [] hc) (by simp)
    · exact fun h => absurd h noChainInstance_not_mem
  · rw [satToLiteralChain_eq_build φ (Bool.eq_false_iff.mpr hemp), mem_SAT]
    exact ⟨satToLiteralChain_mp φ, satToLiteralChain_mpr φ⟩

end Papers.arxiv_2305_15917
