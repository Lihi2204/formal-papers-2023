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

public import Papers.arxiv_2305_15917.Defs
public import Papers.arxiv_2305_15917.BasicLemmas
public import Papers.arxiv_2305_15917.PairCovering
public import Papers.arxiv_2305_15917.RankOrder
public import Papers.arxiv_2305_15917.ExactLemma11
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Path-Chain Reduction `R_tot`, Oracle `R_corr`, and Exact Lemma 12

This module defines the deterministic path-chain reduction `rTotal` and its oracle counterpart
`rCorrect`, proves Exact Lemma 12 (`exists_reducible_ptop`, repairing
`lem:binaryPartialOrderExistance`, `main.tex:753-795`) via the binary-counter `z`-swap on the
protection vector, and derives the exact soundness and completeness theorem
`isConsistentMultiRelNet_iff_exists_ptop_rTotal`.
-/

public section

namespace Papers.arxiv_2305_15917

/-! ### Deterministic Path-Chain Reduction `R_tot` and Oracle `R_corr` -/

/-- Deterministic next-pair selector shared by `rTotal` and `rCorrect`:
1. Rule 2 (repaired): any `x ∥_P y` with `.gt ∉ f₁ x y` (minimizing `(poRank P x, x.val, y.val)`).
2. Rule 3 (repaired): any `(a, b) ∈ U(P, f₁)` (one-way path-chain pair, minimizing `poRank P a`).
3. Step 2 (`S`-first): any `(x, y) ∈ S(P, f₁)` (two-way path-chain pair, minimizing `poRank P x`),
   or any remaining incomparable pair `x ∥_P y` when `PC = ∅`. -/
@[expose]
public noncomputable def pickNextPair {n : ℕ} (P : PartialOrder (Fin n))
    (f₁ : MultiRelNet (Fin n)) : Option (Fin n × Fin n) := by
  classical
  let parSet : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p => inducedRel P p.1 p.2 = .par
  let key : Fin n × Fin n → ℕ := fun p => poRank P p.1 * (n * n) + p.1.val * n + p.2.val
  let r2Set := parSet.filter fun p => .gt ∉ f₁ p.1 p.2
  exact if h2 : r2Set.Nonempty then
    some (Classical.choose (Finset.exists_min_image r2Set key h2))
  else
    let uSet := parSet.filter fun p =>
      IsPathChainPair P f₁ p.1 p.2 ∧ ¬ IsPathChainPair P f₁ p.2 p.1
    if hU : uSet.Nonempty then
      some (Classical.choose (Finset.exists_min_image uSet key hU))
    else
      let sSet := parSet.filter fun p =>
        IsPathChainPair P f₁ p.1 p.2 ∧ IsPathChainPair P f₁ p.2 p.1
      if hS : sSet.Nonempty then
        some (Classical.choose (Finset.exists_min_image sSet key hS))
      else if hP : parSet.Nonempty then
        some (Classical.choose (Finset.exists_min_image parSet key hP))
      else
        none

/-- Bounded-fuel execution of the deterministic path-chain reduction `R_tot`. -/
@[expose, instance_reducible]
public noncomputable def rTotalAux {n : ℕ} :
    ℕ → (P : PartialOrder (Fin n)) → IsTOP P → MultiRelNet (Fin n) → PartialOrder (Fin n)
  | 0, P, _, _ => P
  | k + 1, P, hTOP, f => by
    classical
    let f₁ := fourConsistentClosure (composePO P f)
    exact match h : pickNextPair P f₁ with
      | none => P
      | some p =>
        if hpar : inducedRel P p.1 p.2 = .par then
          rTotalAux k (orientPair P hTOP hpar) (isTOP_orientPair hTOP hpar) f
        else P

/-- Bounded-fuel execution of the oracle-guided reduction `R_corr`. -/
@[instance_reducible]
public noncomputable def rCorrectAux {n : ℕ} :
    ℕ → (P : PartialOrder (Fin n)) → IsTOP P → MultiRelNet (Fin n) → PartialOrder (Fin n)
  | 0, P, _, _ => P
  | k + 1, P, hTOP, f => by
    classical
    let f₁ := fourConsistentClosure (composePO P f)
    exact match h : pickNextPair P f₁ with
      | none => P
      | some p =>
        if hpar : inducedRel P p.1 p.2 = .par then
          if IsConsistentMultiRelNet (composePO (orientPair P hTOP hpar) f) then
            rCorrectAux k (orientPair P hTOP hpar) (isTOP_orientPair hTOP hpar) f
          else
            have hpar' : inducedRel P p.2 p.1 = .par := by rw [inducedRel_swap, hpar]; rfl
            if IsConsistentMultiRelNet (composePO (orientPair P hTOP hpar') f) then
              rCorrectAux k (orientPair P hTOP hpar') (isTOP_orientPair hTOP hpar') f
            else P
        else P

/-- Deterministic path-chain reduction `R_tot(P, f)` on `Fin n`. -/
@[expose, instance_reducible]
public noncomputable def rTotal {n : ℕ} (P : PartialOrder (Fin n)) (hTOP : IsTOP P)
    (f : MultiRelNet (Fin n)) : PartialOrder (Fin n) :=
  rTotalAux n P hTOP f

/-- Oracle-guided reduction `R_corr(P, f)` on `Fin n`. -/
@[instance_reducible]
public noncomputable def rCorrect {n : ℕ} (P : PartialOrder (Fin n)) (hTOP : IsTOP P)
    (f : MultiRelNet (Fin n)) : PartialOrder (Fin n) :=
  rCorrectAux n P hTOP f

/-- `pickNextPair` returns `some p` with `p.1 ∥_P p.2` iff `P` has an incomparable pair. -/
public theorem pickNextPair_spec {n : ℕ} (P : PartialOrder (Fin n)) (f₁ : MultiRelNet (Fin n)) :
    (∀ p, pickNextPair P f₁ = some p → inducedRel P p.1 p.2 = .par) ∧
    (pickNextPair P f₁ = none ↔ ∀ u v : Fin n, inducedRel P u v ≠ .par) := by
  classical
  unfold pickNextPair
  dsimp only
  let key : Fin n × Fin n → ℕ := fun p => poRank P p.1 * (n * n) + p.1.val * n + p.2.val
  split_ifs with h2 hU hS hP
  · refine ⟨fun p hp => ?_, ⟨(fun h => by cases h), fun hall => ?_⟩⟩
    · injection hp with hp; subst hp
      have hmem := (Classical.choose_spec (Finset.exists_min_image _ key h2)).1
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hmem).1).2
    · rcases h2 with ⟨q, hq⟩
      exact absurd (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2 (hall q.1 q.2)
  · refine ⟨fun p hp => ?_, ⟨(fun h => by cases h), fun hall => ?_⟩⟩
    · injection hp with hp; subst hp
      have hmem := (Classical.choose_spec (Finset.exists_min_image _ key hU)).1
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hmem).1).2
    · rcases hU with ⟨q, hq⟩
      exact absurd (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2 (hall q.1 q.2)
  · refine ⟨fun p hp => ?_, ⟨(fun h => by cases h), fun hall => ?_⟩⟩
    · injection hp with hp; subst hp
      have hmem := (Classical.choose_spec (Finset.exists_min_image _ key hS)).1
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hmem).1).2
    · rcases hS with ⟨q, hq⟩
      exact absurd (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2 (hall q.1 q.2)
  · refine ⟨fun p hp => ?_, ⟨(fun h => by cases h), fun hall => ?_⟩⟩
    · injection hp with hp; subst hp
      have hmem := (Classical.choose_spec (Finset.exists_min_image _ key hP)).1
      exact (Finset.mem_filter.mp hmem).2
    · rcases hP with ⟨q, hq⟩
      exact absurd (Finset.mem_filter.mp hq).2 (hall q.1 q.2)
  · refine ⟨(fun p hp => by cases hp),
      ⟨fun _ u v hpar => hP ⟨(u, v), by simp [hpar]⟩, fun _ => rfl⟩⟩

private theorem choose_min_congr {α : Type*} {s₁ s₂ : Finset α} (hs : s₁ = s₂)
    (key : α → ℕ) (h₁ : s₁.Nonempty) (h₂ : s₂.Nonempty) :
    Classical.choose (Finset.exists_min_image s₁ key h₁) =
      Classical.choose (Finset.exists_min_image s₂ key h₂) := by
  subst hs; rfl

/-- Priority-1 (repaired Rule 2) branch of `pickNextPair`. -/
public theorem pickNextPair_eq_of_r2 {n : ℕ} (P : PartialOrder (Fin n)) (f₁ : MultiRelNet (Fin n))
    (h2 : ((Finset.univ.filter fun p : Fin n × Fin n => inducedRel P p.1 p.2 = .par).filter
      fun p => .gt ∉ f₁ p.1 p.2).Nonempty) :
    pickNextPair P f₁ =
      some (Classical.choose (Finset.exists_min_image
        ((Finset.univ.filter fun p : Fin n × Fin n => inducedRel P p.1 p.2 = .par).filter
          fun p => .gt ∉ f₁ p.1 p.2)
        (fun p => poRank P p.1 * (n * n) + p.1.val * n + p.2.val) h2)) := by
  unfold pickNextPair
  exact dite_eq_left h2

/-- Priority-2 (asymmetric path-chain `U`) branch of `pickNextPair`. -/
public theorem pickNextPair_eq_of_u {n : ℕ} (P : PartialOrder (Fin n)) (f₁ : MultiRelNet (Fin n))
    [DecidablePred fun p : Fin n × Fin n =>
      IsPathChainPair P f₁ p.1 p.2 ∧ ¬ IsPathChainPair P f₁ p.2 p.1]
    (h2 : ¬ ((Finset.univ.filter fun p : Fin n × Fin n => inducedRel P p.1 p.2 = .par).filter
      fun p => .gt ∉ f₁ p.1 p.2).Nonempty)
    (hU : ((Finset.univ.filter fun p : Fin n × Fin n => inducedRel P p.1 p.2 = .par).filter
      fun p => IsPathChainPair P f₁ p.1 p.2 ∧ ¬ IsPathChainPair P f₁ p.2 p.1).Nonempty) :
    pickNextPair P f₁ =
      some (Classical.choose (Finset.exists_min_image
        ((Finset.univ.filter fun p : Fin n × Fin n => inducedRel P p.1 p.2 = .par).filter
          fun p => IsPathChainPair P f₁ p.1 p.2 ∧ ¬ IsPathChainPair P f₁ p.2 p.1)
        (fun p => poRank P p.1 * (n * n) + p.1.val * n + p.2.val) hU)) := by
  unfold pickNextPair
  dsimp only
  rw [dite_eq_right h2]
  split_ifs with hU'
  · exact congrArg some (choose_min_congr (by ext p; simp) _ hU' hU)
  all_goals exact absurd (let ⟨p, hp⟩ := hU; ⟨p, by simpa using hp⟩) hU'

/-- Priority-3 (symmetric path-chain `S`) branch of `pickNextPair`. -/
public theorem pickNextPair_eq_of_s {n : ℕ} (P : PartialOrder (Fin n)) (f₁ : MultiRelNet (Fin n))
    [DecidablePred fun p : Fin n × Fin n =>
      IsPathChainPair P f₁ p.1 p.2 ∧ ¬ IsPathChainPair P f₁ p.2 p.1]
    [DecidablePred fun p : Fin n × Fin n =>
      IsPathChainPair P f₁ p.1 p.2 ∧ IsPathChainPair P f₁ p.2 p.1]
    (h2 : ¬ ((Finset.univ.filter fun p : Fin n × Fin n => inducedRel P p.1 p.2 = .par).filter
      fun p => .gt ∉ f₁ p.1 p.2).Nonempty)
    (hU : ¬ ((Finset.univ.filter fun p : Fin n × Fin n => inducedRel P p.1 p.2 = .par).filter
      fun p => IsPathChainPair P f₁ p.1 p.2 ∧ ¬ IsPathChainPair P f₁ p.2 p.1).Nonempty)
    (hS : ((Finset.univ.filter fun p : Fin n × Fin n => inducedRel P p.1 p.2 = .par).filter
      fun p => IsPathChainPair P f₁ p.1 p.2 ∧ IsPathChainPair P f₁ p.2 p.1).Nonempty) :
    pickNextPair P f₁ =
      some (Classical.choose (Finset.exists_min_image
        ((Finset.univ.filter fun p : Fin n × Fin n => inducedRel P p.1 p.2 = .par).filter
          fun p => IsPathChainPair P f₁ p.1 p.2 ∧ IsPathChainPair P f₁ p.2 p.1)
        (fun p => poRank P p.1 * (n * n) + p.1.val * n + p.2.val) hS)) := by
  unfold pickNextPair
  dsimp only
  rw [dite_eq_right h2]
  split_ifs with hU' hS'
  · exact absurd (let ⟨p, hp⟩ := hU'; ⟨p, by simpa using hp⟩) hU
  · exact congrArg some (choose_min_congr (by ext p; simp) _ hS' hS)
  all_goals exact absurd (let ⟨p, hp⟩ := hS; ⟨p, by simpa using hp⟩) hS'

/-- Priority-4 (fallback incomparable pair) branch of `pickNextPair`. -/
public theorem pickNextPair_eq_of_par {n : ℕ} (P : PartialOrder (Fin n)) (f₁ : MultiRelNet (Fin n))
    [DecidablePred fun p : Fin n × Fin n =>
      IsPathChainPair P f₁ p.1 p.2 ∧ ¬ IsPathChainPair P f₁ p.2 p.1]
    [DecidablePred fun p : Fin n × Fin n =>
      IsPathChainPair P f₁ p.1 p.2 ∧ IsPathChainPair P f₁ p.2 p.1]
    (h2 : ¬ ((Finset.univ.filter fun p : Fin n × Fin n => inducedRel P p.1 p.2 = .par).filter
      fun p => .gt ∉ f₁ p.1 p.2).Nonempty)
    (hU : ¬ ((Finset.univ.filter fun p : Fin n × Fin n => inducedRel P p.1 p.2 = .par).filter
      fun p => IsPathChainPair P f₁ p.1 p.2 ∧ ¬ IsPathChainPair P f₁ p.2 p.1).Nonempty)
    (hS : ¬ ((Finset.univ.filter fun p : Fin n × Fin n => inducedRel P p.1 p.2 = .par).filter
      fun p => IsPathChainPair P f₁ p.1 p.2 ∧ IsPathChainPair P f₁ p.2 p.1).Nonempty)
    (hP : (Finset.univ.filter fun p : Fin n × Fin n => inducedRel P p.1 p.2 = .par).Nonempty) :
    pickNextPair P f₁ =
      some (Classical.choose (Finset.exists_min_image
        (Finset.univ.filter fun p : Fin n × Fin n => inducedRel P p.1 p.2 = .par)
        (fun p => poRank P p.1 * (n * n) + p.1.val * n + p.2.val) hP)) := by
  unfold pickNextPair
  dsimp only
  rw [dite_eq_right h2]
  split_ifs with hU' hS'
  · exact absurd (let ⟨p, hp⟩ := hU'; ⟨p, by simpa using hp⟩) hU
  · exact absurd (let ⟨p, hp⟩ := hS'; ⟨p, by simpa using hp⟩) hS
  · rfl

/-- `pickNextPair` returns `none` when `P` has no incomparable pair. -/
public theorem pickNextPair_eq_none {n : ℕ} (P : PartialOrder (Fin n)) (f₁ : MultiRelNet (Fin n))
    (hP : ¬ (Finset.univ.filter fun p : Fin n × Fin n => inducedRel P p.1 p.2 = .par).Nonempty) :
    pickNextPair P f₁ = none := by
  refine (pickNextPair_spec P f₁).2.mpr fun u v hpar => ?_
  exact hP ⟨(u, v), by simp [hpar]⟩

/-- Fuel-expansion equation for `rTotal`. -/
public theorem rTotal_eq_rTotalAux {n : ℕ} (P : PartialOrder (Fin n)) (hTOP : IsTOP P)
    (f : MultiRelNet (Fin n)) :
    rTotal P hTOP f = rTotalAux n P hTOP f := rfl

/-- Zero-fuel base equation for `rTotalAux`. -/
public theorem rTotalAux_zero {n : ℕ} (P : PartialOrder (Fin n)) (hTOP : IsTOP P)
    (f : MultiRelNet (Fin n)) :
    rTotalAux 0 P hTOP f = P := rfl

/-- One-step recurrence for `rTotalAux`. -/
public theorem rTotalAux_succ {n : ℕ} (k : ℕ) (P : PartialOrder (Fin n)) (hTOP : IsTOP P)
    (f : MultiRelNet (Fin n)) :
    rTotalAux (k + 1) P hTOP f =
      match pickNextPair P (fourConsistentClosure (composePO P f)) with
      | none => P
      | some p =>
        if hpar : inducedRel P p.1 p.2 = .par then
          rTotalAux k (orientPair P hTOP hpar) (isTOP_orientPair hTOP hpar) f
        else P := by
  conv_lhs => unfold rTotalAux
  dsimp only
  cases pickNextPair P (fourConsistentClosure (composePO P f)) <;> rfl

/-- `rTotalAux` always outputs a total order whenever `numParPairs P ≤ k`. -/
public theorem rTotalAux_isTotal {n : ℕ} : ∀ (k : ℕ) (P : PartialOrder (Fin n)) (hTOP : IsTOP P)
    (f : MultiRelNet (Fin n)), numParPairs P ≤ k →
    ∀ u v : Fin n, inducedRel (rTotalAux k P hTOP f) u v ≠ .par := by
  intro k
  induction k with
  | zero =>
    intro P _ _ h0 u v
    exact not_par_of_numParPairs_le_zero h0 u v
  | succ k ih =>
    intro P hTOP f hk
    unfold rTotalAux
    dsimp only
    cases hpick : pickNextPair P (fourConsistentClosure (composePO P f)) with
    | none => exact (pickNextPair_spec P _).2.mp hpick
    | some p =>
      have hpar := (pickNextPair_spec P _).1 p hpick
      simp only [hpar, ↓reduceDIte]
      have hlt := numParPairs_orientPair_lt hTOP hpar
      exact ih _ _ f (by omega)

/-- `rTotal P hTOP f` is always a total order on `Fin n`. -/
public theorem rTotal_isTotal {n : ℕ} (P : PartialOrder (Fin n)) (hTOP : IsTOP P)
    (f : MultiRelNet (Fin n)) : ∀ u v : Fin n, inducedRel (rTotal P hTOP f) u v ≠ .par :=
  rTotalAux_isTotal n P hTOP f (by simpa [Fintype.card_fin] using numParPairs_le_card hTOP)

/-- `rCorrectAux` preserves consistency of `P ∘ f`. -/
public theorem rCorrectAux_consistent {n : ℕ} :
    ∀ (k : ℕ) (P : PartialOrder (Fin n)) (hTOP : IsTOP P)
      (f : MultiRelNet (Fin n)), IsConsistentMultiRelNet (composePO P f) →
      IsConsistentMultiRelNet (composePO (rCorrectAux k P hTOP f) f) := by
  intro k
  induction k with
  | zero => intro P _ _ h; exact h
  | succ k ih =>
    intro P hTOP f hcons
    unfold rCorrectAux
    dsimp only
    cases hpick : pickNextPair P (fourConsistentClosure (composePO P f)) with
    | none => exact hcons
    | some p =>
      have hpar := (pickNextPair_spec P _).1 p hpick
      simp only [hpar, ↓reduceDIte]
      split_ifs with h1 h2
      · exact ih _ _ f h1
      · exact ih _ _ f h2
      · exact hcons

/-- `rCorrect` preserves consistency of `P ∘ f`. -/
public theorem rCorrect_consistent {n : ℕ} (P : PartialOrder (Fin n)) (hTOP : IsTOP P)
    (f : MultiRelNet (Fin n)) (hcons : IsConsistentMultiRelNet (composePO P f)) :
    IsConsistentMultiRelNet (composePO (rCorrect P hTOP f) f) :=
  rCorrectAux_consistent n P hTOP f hcons

/-! ### Exact Lemma 12 (`exists_reducible_ptop`, repairing `lem:binaryPartialOrderExistance`) -/

/-- Protection bit of pair index `k` of a PTOP `P` with respect to `f`: `true` iff the `k`-th
incomparable pair `{a, b}` of `P` (at `poRank P a = 2 * k`) has `.par ∈ f a b ∧ .par ∈ f b a`. -/
private noncomputable def protBit {n : ℕ} (f : MultiRelNet (Fin n)) (P : PartialOrder (Fin n))
    (k : ℕ) : Bool := by
  classical
  exact decide (∃ a b : Fin n, inducedRel P a b = .par ∧ poRank P a = 2 * k ∧
    .par ∈ f a b ∧ .par ∈ f b a)

/-- Binary-counter score of a PTOP `P` with respect to `f`:
`∑_{k < ⌊n/2⌋} protBit(k) · 2^{⌊n/2⌋-1-k}`. -/
private noncomputable def ptopScore {n : ℕ} (f : MultiRelNet (Fin n)) (P : PartialOrder (Fin n)) :
    ℕ :=
  ∑ k ∈ Finset.range (n / 2), if protBit f P k then 2 ^ (n / 2 - 1 - k) else 0

private theorem ptopScore_lt_pow {n : ℕ} (f : MultiRelNet (Fin n)) (P : PartialOrder (Fin n)) :
    ptopScore f P < 2 ^ (n / 2) := by
  have hle : ptopScore f P ≤ ∑ k ∈ Finset.range (n / 2), 2 ^ (n / 2 - 1 - k) := by
    unfold ptopScore
    refine Finset.sum_le_sum fun k _ => ?_
    split_ifs <;> [exact le_rfl; exact Nat.zero_le _]
  have hsum : ∀ m : ℕ, ∑ k ∈ Finset.range m, 2 ^ (m - 1 - k) < 2 ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero]
      have hshift : ∑ x ∈ Finset.range m, 2 ^ (m - x) =
          2 * ∑ x ∈ Finset.range m, 2 ^ (m - 1 - x) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hxm : x < m := Finset.mem_range.mp hx
        have heq : m - x = (m - 1 - x) + 1 := by omega
        rw [heq, pow_succ']
      rw [hshift, pow_succ']
      omega
  exact lt_of_le_of_lt hle (hsum (n / 2))

private theorem ptopScore_lt_of_prefix_eq {n : ℕ} {f : MultiRelNet (Fin n)}
    {P P' : PartialOrder (Fin n)} {i : ℕ} (hi : i < n / 2)
    (hpre : ∀ k < i, protBit f P' k = protBit f P k)
    (hfalse : protBit f P i = false) (htrue : protBit f P' i = true) :
    ptopScore f P < ptopScore f P' := by
  unfold ptopScore
  let m := n / 2
  have hm : i < m := hi
  -- Split `range m` into `range i`, `{i}`, and `Ico (i + 1) m`!
  have hsplit : ∀ g : ℕ → ℕ, ∑ k ∈ Finset.range m, g k =
      (∑ k ∈ Finset.range i, g k) + g i + ∑ k ∈ Finset.Ico (i + 1) m, g k := by
    intro g
    rw [← Finset.sum_range_succ,
      Finset.sum_range_add_sum_Ico _ (by omega : i + 1 ≤ m)]
  rw [hsplit (fun k => if protBit f P k then 2 ^ (m - 1 - k) else 0),
      hsplit (fun k => if protBit f P' k then 2 ^ (m - 1 - k) else 0)]
  have heq_pre : (∑ k ∈ Finset.range i, if protBit f P' k then 2 ^ (m - 1 - k) else 0) =
      (∑ k ∈ Finset.range i, if protBit f P k then 2 ^ (m - 1 - k) else 0) :=
    Finset.sum_congr rfl fun k hk => by rw [hpre k (Finset.mem_range.mp hk)]
  rw [heq_pre, hfalse, htrue]
  simp only [Bool.false_eq_true, ↓reduceIte]
  -- Now show `∑_{k ∈ Ico (i+1) m} (if ... then 2^(m-1-k) else 0) < 2^(m-1-i)`!
  have htail_lt : (∑ k ∈ Finset.Ico (i + 1) m, if protBit f P k then 2 ^ (m - 1 - k) else 0) <
      2 ^ (m - 1 - i) := by
    have hle : (∑ k ∈ Finset.Ico (i + 1) m, if protBit f P k then 2 ^ (m - 1 - k) else 0) ≤
        ∑ k ∈ Finset.Ico (i + 1) m, 2 ^ (m - 1 - k) :=
      Finset.sum_le_sum fun k _ => by split_ifs <;> [exact le_rfl; exact Nat.zero_le _]
    have hsum_tail : ∑ k ∈ Finset.Ico (i + 1) m, 2 ^ (m - 1 - k) < 2 ^ (m - 1 - i) := by
      -- Reindex `k = (i + 1) + j` for `j ∈ range (m - 1 - i)`!
      let d := m - 1 - i
      have hreidx : ∑ k ∈ Finset.Ico (i + 1) m, 2 ^ (m - 1 - k) =
          ∑ j ∈ Finset.range d, 2 ^ (d - 1 - j) := by
        refine Finset.sum_bij (fun k _ => k - (i + 1)) ?_ ?_ ?_ ?_
        · intro k hk
          simp only [Finset.mem_Ico] at hk
          simp only [Finset.mem_range, d]; omega
        · intro k₁ hk₁ k₂ hk₂ heq
          simp only [Finset.mem_Ico] at hk₁ hk₂; omega
        · intro j hj
          simp only [Finset.mem_range, d] at hj
          exact ⟨i + 1 + j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k hk
          simp only [Finset.mem_Ico] at hk
          congr 1; dsimp only [d]; omega
      rw [hreidx]
      have hsum : ∀ r : ℕ, ∑ j ∈ Finset.range r, 2 ^ (r - 1 - j) < 2 ^ r := by
        intro r
        induction r with
        | zero => simp
        | succ r ih =>
          rw [Finset.sum_range_succ]
          simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero]
          have hshift : ∑ x ∈ Finset.range r, 2 ^ (r - x) =
              2 * ∑ x ∈ Finset.range r, 2 ^ (r - 1 - x) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x hx => ?_
            have hxr : x < r := Finset.mem_range.mp hx
            have heq : r - x = (r - 1 - x) + 1 := by omega
            rw [heq, pow_succ']
          rw [hshift, pow_succ']; omega
      exact hsum d
    exact lt_of_le_of_lt hle hsum_tail
  omega

/-- Extract the first divergence state between `rTotalAux` and `rCorrectAux` while maintaining the
protection invariant and `poRank` invariance. -/
private theorem divergence_state {n : ℕ} {f : MultiRelNet (Fin n)} :
    ∀ (k : ℕ) (P₀ P : PartialOrder (Fin n)) (hTOP : IsTOP P),
      (∀ u v, P₀.le u v → P.le u v) →
      (∀ a b, inducedRel P a b = .par → inducedRel P₀ a b = .par ∧ poRank P a = poRank P₀ a) →
      (∀ a b, inducedRel P a b = .par → .par ∈ f a b → .par ∈ f b a →
        (.lt ∈ composePO P f a b ∧ .gt ∈ composePO P f a b →
          .par ∈ composePO P f a b ∧ .par ∈ composePO P f b a)) →
      IsConsistentMultiRelNet (composePO P f) →
      rTotalAux k P hTOP f ≠ rCorrectAux k P hTOP f →
      ∃ (P₁ : PartialOrder (Fin n)) (hTOP₁ : IsTOP P₁) (a₀ b₀ : Fin n),
        (∀ u v, P₀.le u v → P₁.le u v) ∧
        (∀ a b, inducedRel P₁ a b = .par → inducedRel P₀ a b = .par ∧ poRank P₁ a = poRank P₀ a) ∧
        IsConsistentMultiRelNet (composePO P₁ f) ∧
        (let f₁ := fourConsistentClosure (composePO P₁ f);
          (∀ a b, inducedRel P₁ a b = .par → .par ∈ f a b → .par ∈ f b a →
            (.lt ∈ f₁ a b ∧ .gt ∈ f₁ a b → .par ∈ f₁ a b ∧ .par ∈ f₁ b a)) ∧
          (∀ x y, inducedRel P₁ x y = .par → .lt ∈ f₁ x y ∧ .gt ∈ f₁ x y) ∧
          ∃ (ha₀b₀ : inducedRel P₁ a₀ b₀ = .par),
            ¬ IsConsistentMultiRelNet (composePO (orientPair P₁ hTOP₁ ha₀b₀) f) ∧
            IsPathChainPair P₁ f₁ a₀ b₀ ∧
            (∀ c d, inducedRel P₁ c d = .par → poRank P₁ c < poRank P₁ a₀ →
              IsPathChainPair P₁ f₁ c d → IsPathChainPair P₁ f₁ d c)) := by
  intro k
  induction k with
  | zero => intro _ _ _ _ _ _ _ hne; exact absurd rfl hne
  | succ k ih =>
    intro P₀ P hTOP hext hrank hprot0 hcons hne
    unfold rTotalAux rCorrectAux at hne
    dsimp only at hne
    let f₁ := fourConsistentClosure (composePO P f)
    cases hpick : pickNextPair P f₁ with
    | none => rw [hpick] at hne; exact absurd rfl hne
    | some p =>
      rw [hpick] at hne
      have hpar := (pickNextPair_spec P f₁).1 p hpick
      simp only [hpar, ↓reduceDIte] at hne
      have hprot_f₁ : ∀ a b, inducedRel P a b = .par → .par ∈ f a b → .par ∈ f b a →
          (.lt ∈ f₁ a b ∧ .gt ∈ f₁ a b → .par ∈ f₁ a b ∧ .par ∈ f₁ b a) := by
        intro a b hab hpa hpb
        exact fourConsistentClosure_preserves_pair_par hTOP (composePO_idem P f) hab
          (hprot0 a b hab hpa hpb)
      by_cases h1 : IsConsistentMultiRelNet (composePO (orientPair P hTOP hpar) f)
      · -- Both `rTotalAux` and `rCorrectAux` take the same orientation `P^{p.1 < p.2}`!
        simp only [h1, ↓reduceIte] at hne
        let P' := orientPair P hTOP hpar
        have hTOP' := isTOP_orientPair hTOP hpar
        have hp_ne : p.1 ≠ p.2 := fun h =>
          ((inducedRel_eq_par_iff P p.1 p.2).mp hpar).1 (h ▸ P.le_refl _)
        have hpar_inv : ∀ a b, inducedRel P' a b = .par →
            inducedRel P a b = .par ∧ a ≠ p.1 ∧ a ≠ p.2 := by
          intro a b hab
          have habP : inducedRel P a b = .par := by
            rw [inducedRel_eq_par_iff] at hab ⊢
            exact ⟨fun h => hab.1 (Or.inl h), fun h => hab.2 (Or.inl h)⟩
          have ha1 : a ≠ p.1 := by
            intro h
            have hba_ne : b ≠ p.1 := fun h2 =>
              ((inducedRel_eq_par_iff P a b).mp habP).1 (h ▸ h2 ▸ P.le_refl _)
            have hb : b = p.2 := hTOP p.1 b p.2 hba_ne hp_ne.symm (h ▸ habP) hpar
            exact ((inducedRel_eq_par_iff P' a b).mp hab).1 (Or.inr ⟨h, hb⟩)
          have ha2 : a ≠ p.2 := by
            intro h
            have hba_ne : b ≠ p.2 := fun h2 =>
              ((inducedRel_eq_par_iff P a b).mp habP).1 (h ▸ h2 ▸ P.le_refl _)
            have hpar_sym : inducedRel P p.2 p.1 = .par := by rw [inducedRel_swap, hpar]; rfl
            have hb : b = p.1 := hTOP p.2 b p.1 hba_ne hp_ne (h ▸ habP) hpar_sym
            exact ((inducedRel_eq_par_iff P' a b).mp hab).2 (Or.inr ⟨hb, h⟩)
          exact ⟨habP, ha1, ha2⟩
        exact ih P₀ P' hTOP'
          (fun u v h => Or.inl (hext u v h))
          (fun a b hab => by
            obtain ⟨habP, ha1, ha2⟩ := hpar_inv a b hab
            exact ⟨(hrank a b habP).1, (poRank_orientPair_eq hTOP hpar habP ha1 ha2).trans
              (hrank a b habP).2⟩)
          (fun a b hab hpa hpb => by
            obtain ⟨habP, _, _⟩ := hpar_inv a b hab
            have hba' : inducedRel P' b a = .par := by rw [inducedRel_swap, hab]; rfl
            have hbaP : inducedRel P b a = .par := by rw [inducedRel_swap, habP]; rfl
            rw [composePO_par_eq P' f hab, composePO_par_eq P' f hba']
            have h1' := hprot0 a b habP hpa hpb
            rw [composePO_par_eq P f habP, composePO_par_eq P f hbaP] at h1'
            exact h1')
          h1 hne
      · -- Divergence right here at `(P, f₁)`!
        have h3_f₁ := (fourConsistentClosure_isFourConsistent (composePO P f)).isThreeConsistent
        have hcons_f₁ : IsConsistentMultiRelNet f₁ :=
          (isConsistentMultiRelNet_fourConsistentClosure_iff _).mpr hcons
        -- Rule 2 could NOT have fired!
        have hrule2 : ∀ x y, inducedRel P x y = .par → .lt ∈ f₁ x y ∧ .gt ∈ f₁ x y := by
          -- First show `.gt ∈ f₁ p.1 p.2`: otherwise `orientPair P hTOP hpar` would be consistent!
          have hp_gt : .gt ∈ f₁ p.1 p.2 := by
            by_contra hngt
            apply h1
            rcases hcons_f₁ with ⟨g, hg, hgm⟩
            refine ⟨g, hg, fun x y => ?_⟩
            refine mem_composePO_of_no_gt hg
              (fun u v => composePO_le P f u v (fourConsistentClosure_le _ u v (hgm u v))) ?_ x y
            intro u v huv hgt_uv
            rcases huv.1 with huvP | ⟨rfl, rfl⟩
            · have hne_uv : u ≠ v :=
                @ne_of_lt _ (orientPair P hTOP hpar).toPreorder _ _ huv
              have hPuv : P.lt u v :=
                (P.lt_iff_le_not_ge u v).mpr ⟨huvP, fun hvu => hne_uv (P.le_antisymm u v huvP hvu)⟩
              have hmem_uv := hgm u v
              have hf1P : composePO P f₁ = f₁ :=
                composePO_eq_self_of_le (fourConsistentClosure_le _) (composePO_idem P f)
              rw [← hf1P, mem_composePO_iff] at hmem_uv
              exact hmem_uv.2.1 ((inducedRel_eq_lt_iff P u v).mpr hPuv) hgt_uv
            · exact hngt (hgt_uv ▸ hgm p.1 p.2)
          -- Since `pickNextPair` did NOT take Rule 2, `r2Set` is empty!
          have hr2_empty : ∀ x y : Fin n, inducedRel P x y = .par → .gt ∈ f₁ x y := by
            intro x y hxy
            by_contra hngt
            unfold pickNextPair at hpick
            dsimp only at hpick
            have hr2_ne : (Finset.univ.filter
                (fun q : Fin n × Fin n => inducedRel P q.1 q.2 = .par) |>.filter
                (fun q => .gt ∉ f₁ q.1 q.2)).Nonempty :=
              ⟨(x, y), by simp [hxy, hngt]⟩
            simp only [hr2_ne, ↓reduceDIte] at hpick
            injection hpick with hp_eq
            let key : Fin n × Fin n → ℕ :=
              fun q => poRank P q.1 * (n * n) + q.1.val * n + q.2.val
            have hmem := (Classical.choose_spec (Finset.exists_min_image _ key hr2_ne)).1
            rw [hp_eq] at hmem
            exact (Finset.mem_filter.mp hmem).2 hp_gt
          intro x y hxy
          have hyx : inducedRel P y x = .par := by rw [inducedRel_swap, hxy]; rfl
          exact ⟨(h3_f₁.mem_swap_iff x y .lt).mp (hr2_empty y x hyx), hr2_empty x y hxy⟩
        -- Now inspect `pickNextPair` to verify `IsPathChainPair P f₁ p.1 p.2` and rank minimality!
        have hPC_spec : IsPathChainPair P f₁ p.1 p.2 ∧
            ∀ c d, inducedRel P c d = .par → poRank P c < poRank P p.1 →
              IsPathChainPair P f₁ c d → IsPathChainPair P f₁ d c := by
          classical
          unfold pickNextPair at hpick
          dsimp only at hpick
          let key : Fin n × Fin n → ℕ :=
            fun q => poRank P q.1 * (n * n) + q.1.val * n + q.2.val
          have hr2_e : ¬ (Finset.univ.filter
              (fun q : Fin n × Fin n => inducedRel P q.1 q.2 = .par) |>.filter
              (fun q => .gt ∉ f₁ q.1 q.2)).Nonempty := by
            rintro ⟨q, hq⟩
            exact (Finset.mem_filter.mp hq).2
              (hrule2 q.1 q.2 (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2).2
          simp only [hr2_e, ↓reduceDIte] at hpick
          split_ifs at hpick with hU hS
          · -- Rule 3 fired: `p ∈ U` minimizes `key` (hence minimizes `poRank P ·.1`!)
            injection hpick with hp_eq
            have hspec := Classical.choose_spec (Finset.exists_min_image _ key hU)
            rw [hp_eq] at hspec
            have hp_in : IsPathChainPair P f₁ p.1 p.2 := by
              have h := (Finset.mem_filter.mp hspec.1).2
              exact h.1
            refine ⟨hp_in, fun c d hcd hlt hPC_cd => ?_⟩
            by_contra hnPC_dc
            have hmem_cd : (c, d) ∈ (Finset.univ.filter (fun q : Fin n × Fin n =>
                inducedRel P q.1 q.2 = .par)).filter (fun q =>
                IsPathChainPair P f₁ q.1 q.2 ∧ ¬ IsPathChainPair P f₁ q.2 q.1) := by
              rw [Finset.mem_filter, Finset.mem_filter]
              exact ⟨⟨Finset.mem_univ _, hcd⟩, hPC_cd, hnPC_dc⟩
            have hkey_le := hspec.2 (c, d) (by convert hmem_cd)
            dsimp only [key] at hkey_le
            have h1' : c.val * n + d.val < n * n := by
              have hc_lt := c.isLt; have hd_lt := d.isLt; nlinarith
            nlinarith
          · -- Step 2 fired with `U = ∅` and `S ≠ ∅`: `p ∈ S`!
            injection hpick with hp_eq
            have hspec := Classical.choose_spec (Finset.exists_min_image _ key hS)
            rw [hp_eq] at hspec
            have hp_in : IsPathChainPair P f₁ p.1 p.2 := by
              have h := (Finset.mem_filter.mp hspec.1).2
              exact h.1
            refine ⟨hp_in, fun c d hcd _ hPC_cd => ?_⟩
            by_contra hnPC_dc
            have hmem_cd : (c, d) ∈ (Finset.univ.filter (fun q : Fin n × Fin n =>
                inducedRel P q.1 q.2 = .par)).filter (fun q =>
                IsPathChainPair P f₁ q.1 q.2 ∧ ¬ IsPathChainPair P f₁ q.2 q.1) := by
              rw [Finset.mem_filter, Finset.mem_filter]
              exact ⟨⟨Finset.mem_univ _, hcd⟩, hPC_cd, hnPC_dc⟩
            exact hU ⟨(c, d), by convert hmem_cd⟩
          · -- Step 2 fired with `U = ∅` and `S = ∅` (so `PC = ∅`)! Contradicts Exact Lemma 11!
            exfalso
            have hnoPC : ∀ x y, inducedRel P x y = .par → ¬ IsPathChainPair P f₁ x y := by
              intro x y hxy hPC_xy
              by_cases hPC_yx : IsPathChainPair P f₁ y x
              · have hmem_xy : (x, y) ∈ (Finset.univ.filter (fun q : Fin n × Fin n =>
                    inducedRel P q.1 q.2 = .par)).filter (fun q =>
                    IsPathChainPair P f₁ q.1 q.2 ∧ IsPathChainPair P f₁ q.2 q.1) := by
                  rw [Finset.mem_filter, Finset.mem_filter]
                  exact ⟨⟨Finset.mem_univ _, hxy⟩, hPC_xy, hPC_yx⟩
                exact hS ⟨(x, y), by convert hmem_xy⟩
              · have hmem_xy : (x, y) ∈ (Finset.univ.filter (fun q : Fin n × Fin n =>
                    inducedRel P q.1 q.2 = .par)).filter (fun q =>
                    IsPathChainPair P f₁ q.1 q.2 ∧ ¬ IsPathChainPair P f₁ q.2 q.1) := by
                  rw [Finset.mem_filter, Finset.mem_filter]
                  exact ⟨⟨Finset.mem_univ _, hxy⟩, hPC_xy, hPC_yx⟩
                exact hU ⟨(x, y), by convert hmem_xy⟩
            have h4_f₁ := fourConsistentClosure_isFourConsistent (composePO P f)
            have hf₁P : composePO P f₁ = f₁ :=
              composePO_eq_self_of_le (fourConsistentClosure_le _) (composePO_idem P f)
            have hcons_orient :=
              no_forced_pair_of_no_pathChain hTOP hf₁P h4_f₁ hcons_f₁ hrule2 hnoPC hpar
            exact h1 (hcons_orient.mono (composePO_mono _
              (leMrn_trans (fourConsistentClosure_le _) (composePO_le P f))))
        exact ⟨P, hTOP, p.1, p.2, hext, hrank, hcons, hprot_f₁, hrule2, hpar, h1, hPC_spec.1,
          hPC_spec.2⟩

/-- **Exact Lemma 12 (`lem:binaryPartialOrderExistance`, repaired for all POT instances)**:
For every consistent symmetric multi-relational network `f` on `Fin n`, there exists a PTOP `P`
such that `P ∘ f` is consistent and `rTotal P hTOP f = rCorrect P hTOP f`. -/
public theorem exists_reducible_ptop {n : ℕ} (f : MultiRelNet (Fin n))
    (hsym : ∀ x y r, r.inv ∈ f y x ↔ r ∈ f x y)
    (hcons : IsConsistentMultiRelNet f) :
    ∃ (P : PartialOrder (Fin n)) (hTOP : IsTOP P),
      IsPTOP P ∧ IsConsistentMultiRelNet (composePO P f) ∧
      rTotal P hTOP f = rCorrect P hTOP f := by
  classical
  -- First obtain an initial consistent PTOP `P₀` from Lemma `lem:IyesTyes`!
  obtain ⟨T₀, hT₀_cons⟩ := exists_totalOrder_composePO_consistent f hcons
  let r₀ := rankOfLinearOrder T₀
  have hr₀ := rankOfLinearOrder_injective T₀
  let P₀ := ptopOfRank r₀ hr₀
  have hP₀_PTOP : IsPTOP P₀ := isPTOP_ptopOfRank r₀ hr₀
  have hP₀_cons : IsConsistentMultiRelNet (composePO P₀ f) := by
    rcases hT₀_cons with ⟨g, hg, hgm⟩
    refine ⟨g, hg, fun x y => ?_⟩
    have hx := hgm x y
    rw [mem_composePO_iff] at hx ⊢
    refine ⟨hx.1, fun hlt => hx.2.1 ?_, fun hgt => hx.2.2.1 ?_, fun heq => hx.2.2.2 ?_⟩
    · have hP0lt : (r₀ x).val / 2 < (r₀ y).val / 2 :=
        (ptopOfRank_lt_iff r₀ hr₀ x y).mp ((inducedRel_eq_lt_iff P₀ x y).mp hlt)
      have hlt_val : (rankOfLinearOrder T₀ x).val < (rankOfLinearOrder T₀ y).val := by
        dsimp only [r₀] at hP0lt; omega
      exact (inducedRel_eq_lt_iff T₀.toPartialOrder x y).mpr
        ((rankOfLinearOrder_lt_iff T₀ x y).mp hlt_val)
    · have hP0gt : (r₀ y).val / 2 < (r₀ x).val / 2 :=
        (ptopOfRank_lt_iff r₀ hr₀ y x).mp ((inducedRel_eq_gt_iff P₀ x y).mp hgt)
      have hgt_val : (rankOfLinearOrder T₀ y).val < (rankOfLinearOrder T₀ x).val := by
        dsimp only [r₀] at hP0gt; omega
      exact (inducedRel_eq_gt_iff T₀.toPartialOrder x y).mpr
        ((rankOfLinearOrder_lt_iff T₀ y x).mp hgt_val)
    · exact (inducedRel_eq_eq_iff T₀.toPartialOrder x y).mpr ((inducedRel_eq_eq_iff P₀ x y).mp heq)
  -- Strong induction on `2 ^ (n / 2) - ptopScore f P`:
  have hstep : ∀ d : ℕ, ∀ (P : PartialOrder (Fin n)),
      IsPTOP P → IsConsistentMultiRelNet (composePO P f) →
      2 ^ (n / 2) - ptopScore f P ≤ d →
      ∃ (P' : PartialOrder (Fin n)) (hTOP' : IsTOP P'),
        IsPTOP P' ∧ IsConsistentMultiRelNet (composePO P' f) ∧
        rTotal P' hTOP' f = rCorrect P' hTOP' f := by
    intro d
    induction d with
    | zero =>
      intro P _ _ hd
      have := ptopScore_lt_pow f P
      omega
    | succ d ih =>
      intro P hPTOP hPcons hd
      by_cases heq : rTotal P hPTOP.1 f = rCorrect P hPTOP.1 f
      · exact ⟨P, hPTOP.1, hPTOP, hPcons, heq⟩
      · -- Extract divergence state `(P₁, f₁)`!
        have hprot0 : ∀ a b, inducedRel P a b = .par → .par ∈ f a b → .par ∈ f b a →
            (.lt ∈ composePO P f a b ∧ .gt ∈ composePO P f a b →
              .par ∈ composePO P f a b ∧ .par ∈ composePO P f b a) := by
          intro a b hab hpa hpb _
          have hba : inducedRel P b a = .par := by rw [inducedRel_swap, hab]; rfl
          rw [composePO_par_eq P f hab, composePO_par_eq P f hba]
          exact ⟨hpa, hpb⟩
        obtain ⟨P₁, hTOP₁, a₀, b₀, hext, hrank, hP₁_cons, hprot₁, hrule2, ha₀b₀,
          hunsat, hPC₀, hminU⟩ :=
          divergence_state n P P hPTOP.1 (fun _ _ h => h) (fun _ _ h => ⟨h, rfl⟩)
            hprot0 hPcons heq
        -- Pick a solution `g₁` of `P₁ ∘ f` (`g₁ ⪯ f₁`, `g₁ a₀ b₀ = .gt`, `g₁ b₀ a₀ = .lt`).
        let f₁ := fourConsistentClosure (composePO P₁ f)
        change IsPathChainPair P₁ f₁ a₀ b₀ at hPC₀
        have hf₁P₁ : composePO P₁ f₁ = f₁ :=
          composePO_eq_self_of_le (fourConsistentClosure_le _) (composePO_idem P₁ f)
        have h3_f₁ := (fourConsistentClosure_isFourConsistent (composePO P₁ f)).isThreeConsistent
        have hP₁_irrefl : ∀ x : Fin n, ¬ P₁.lt x x := @lt_irrefl _ P₁.toPreorder
        have hP₁_trans : ∀ {x y z : Fin n}, P₁.lt x y → P₁.lt y z → P₁.lt x z :=
          @lt_trans _ P₁.toPreorder
        have hP₁_le_of_lt : ∀ {x y : Fin n}, P₁.lt x y → P₁.le x y := @le_of_lt _ P₁.toPreorder
        have hP₁_ne_of_lt : ∀ {x y : Fin n}, P₁.lt x y → x ≠ y := @ne_of_lt _ P₁.toPreorder
        have hP₁_lt_of_le_ne : ∀ {x y : Fin n}, P₁.le x y → x ≠ y → P₁.lt x y :=
          fun hle hne => (P₁.lt_iff_le_not_ge _ _).mpr
            ⟨hle, fun hvu => hne (P₁.le_antisymm _ _ hle hvu)⟩
        obtain ⟨g₁, hg₁, hg₁_mem⟩ :=
          (isConsistentMultiRelNet_fourConsistentClosure_iff (composePO P₁ f)).mpr hP₁_cons
        change ∀ x y, g₁ x y ∈ f₁ x y at hg₁_mem
        have hg₁c := (isConsistentRelNet_iff g₁).mp hg₁
        have hg₁_nogt : ∀ u v, P₁.lt u v → g₁ u v ≠ .gt := fun u v hlt hgt => by
          have hm := hg₁_mem u v
          rw [← hf₁P₁, mem_composePO_iff] at hm
          exact hm.2.1 ((inducedRel_eq_lt_iff P₁ u v).mpr hlt) hgt
        have hg₁_a₀b₀ : g₁ a₀ b₀ = .gt := by
          by_contra hngt
          apply hunsat
          refine ⟨g₁, hg₁, fun x y => ?_⟩
          refine mem_composePO_of_no_gt hg₁ (fun u v =>
            composePO_le P₁ f u v (fourConsistentClosure_le _ u v (hg₁_mem u v))) ?_ x y
          intro u v huv hgt
          rcases huv.1 with huvP | ⟨rfl, rfl⟩
          · have hne_uv : u ≠ v :=
              @ne_of_lt _ (orientPair P₁ hTOP₁ ha₀b₀).toPreorder _ _ huv
            exact hg₁_nogt u v (hP₁_lt_of_le_ne huvP hne_uv) hgt
          · exact hngt hgt
        have hg₁_b₀a₀ : g₁ b₀ a₀ = .lt := by rw [hg₁c.2.1 a₀ b₀, hg₁_a₀b₀]; rfl
        have hb₀a₀_par : inducedRel P₁ b₀ a₀ = .par := by rw [inducedRel_swap, ha₀b₀]; rfl
        -- Choose `(x*, y*)` minimizing `poRank P₁ x` among
        -- `{ (x, y) | x ∥_{P₁} y ∧ IsPathChainPair P₁ f₁ y x ∧ g₁ x y = .lt }`.
        let cand : Finset (Fin n × Fin n) := Finset.univ.filter fun q =>
          inducedRel P₁ q.1 q.2 = .par ∧ IsPathChainPair P₁ f₁ q.2 q.1 ∧ g₁ q.1 q.2 = .lt
        have hcand_ne : cand.Nonempty := ⟨(b₀, a₀), by simp [cand, hb₀a₀_par, hPC₀, hg₁_b₀a₀]⟩
        obtain ⟨⟨xStar, yStar⟩, hxy_mem, hxy_min⟩ :=
          Finset.exists_min_image cand (fun q => poRank P₁ q.1) hcand_ne
        simp only [cand, Finset.mem_filter, Finset.mem_univ, true_and] at hxy_mem
        rcases hxy_mem with ⟨hxy_par, hPC_yx, hg₁_xy⟩
        have hyx_par : inducedRel P₁ yStar xStar = .par := by rw [inducedRel_swap, hxy_par]; rfl
        -- Extend `P₁` (hence `P`) to a linear order `T₁` respected by `g₁`!
        let T₁ := linearOrderOfTOP P₁ hTOP₁ g₁ hg₁ hg₁_nogt
        have hT₁_trans : ∀ {x y z : Fin n}, T₁.lt x y → T₁.lt y z → T₁.lt x z :=
          @lt_trans _ T₁.toPartialOrder.toPreorder
        have hT₁_lt_of_le_ne : ∀ {x y : Fin n}, T₁.le x y → x ≠ y → T₁.lt x y :=
          fun hle hne => (T₁.lt_iff_le_not_ge _ _).mpr
            ⟨hle, fun hvu => hne (T₁.le_antisymm _ _ hle hvu)⟩
        have hT₁_ext_P₁ : ∀ u v, P₁.le u v → T₁.le u v :=
          linearOrderOfTOP_extends P₁ hTOP₁ g₁ hg₁ hg₁_nogt
        have hT₁_ext_P : ∀ u v, P.le u v → T₁.le u v := fun u v h => hT₁_ext_P₁ u v (hext u v h)
        have hT₁_nogt : ∀ u v, T₁.lt u v → g₁ u v ≠ .gt :=
          linearOrderOfTOP_nogt P₁ hTOP₁ g₁ hg₁ hg₁_nogt
        have hP_eq_T₁ : ptopOfRank (rankOfLinearOrder T₁) (rankOfLinearOrder_injective T₁) = P :=
          ptopOfRank_rankOfLinearOrder_eq hPTOP T₁ hT₁_ext_P
        let r₁ := rankOfLinearOrder T₁
        have hr₁ := rankOfLinearOrder_injective T₁
        have hxy_par_P : inducedRel P xStar yStar = .par := (hrank xStar yStar hxy_par).1
        have hxy_rank_eq : poRank P₁ xStar = poRank P xStar := (hrank xStar yStar hxy_par).2
        have hP_poRank : poRank P xStar = 2 * ((r₁ xStar).val / 2) := by
          have := poRank_ptopOfRank r₁ hr₁ xStar; rwa [hP_eq_T₁] at this
        let i := (r₁ xStar).val / 2
        have hi_lt : i < n / 2 := by
          have hx_par_ptop : inducedRel (ptopOfRank r₁ hr₁) xStar yStar = .par := by
            rwa [hP_eq_T₁]
          rw [ptopOfRank_par_iff] at hx_par_ptop
          have h1 := (r₁ xStar).isLt
          have h2 := (r₁ yStar).isLt
          have hne_r : (r₁ xStar).val ≠ (r₁ yStar).val := fun h =>
            hx_par_ptop.1 (hr₁ (Fin.ext h))
          omega
        -- Check `T₁.lt xStar yStar` and `(r₁ xStar).val = 2 * i`, `(r₁ yStar).val = 2 * i + 1`.
        have hT₁_xy : T₁.lt xStar yStar :=
          linearOrderOfTOP_lt_of_rel_lt P₁ hTOP₁ g₁ hg₁ hg₁_nogt xStar yStar hxy_par hg₁_xy
        have hr₁_xy_lt : (r₁ xStar).val < (r₁ yStar).val :=
          (rankOfLinearOrder_lt_iff T₁ xStar yStar).mpr hT₁_xy
        have hr₁_div_eq : (r₁ xStar).val / 2 = (r₁ yStar).val / 2 := by
          have hx_par_ptop : inducedRel (ptopOfRank r₁ hr₁) xStar yStar = .par := by
            rwa [hP_eq_T₁]
          exact ((ptopOfRank_par_iff r₁ hr₁ xStar yStar).mp hx_par_ptop).2
        have hr₁_x : (r₁ xStar).val = 2 * i := by dsimp only [i]; omega
        have hr₁_y : (r₁ yStar).val = 2 * i + 1 := by dsimp only [i]; omega
        -- Unpack the path-chain witness for `IsPathChainPair P₁ f₁ yStar xStar`!
        obtain ⟨u, v, pairs, hP₁_uv, huv_par, hmem_yx, hp_all, hp_step, hp_head, hp_last⟩ := hPC_yx
        obtain ⟨idx_yx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hmem_yx
        -- Every pair `pairs[t]` with `t < idx_yx` has `g₁ pairs[t].1 pairs[t].2 = .eq`!
        have hpre_eq : ∀ t (ht : t < pairs.length), t < idx_yx →
            g₁ pairs[t].1 pairs[t].2 = .eq := by
          intro t ht hti
          have hchain_lt : ∀ a b (ha : a < pairs.length) (hb : b < pairs.length),
              a < b → P₁.lt pairs[a].1 pairs[b].1 := by
            intro a b ha hb hab
            induction b with
            | zero => omega
            | succ b ihb =>
              by_cases h : a = b
              · subst h; exact (hp_step a hb).1
              · exact hP₁_trans (ihb (by omega) (by omega)) (hp_step b hb).1
          have hlt_P₁ : P₁.lt pairs[t].1 yStar := by
            have := hchain_lt t idx_yx ht hidx_lt hti; rwa [hidx_eq] at this
          have hrank_lt : poRank P₁ pairs[t].1 < poRank P₁ xStar := by
            have h1 := poRank_lt_of_lt hlt_P₁
            rwa [poRank_eq_of_par hTOP₁ hyx_par] at h1
          have hrank_lt_a₀ : poRank P₁ pairs[t].1 < poRank P₁ a₀ := by
            have hle_a₀ : poRank P₁ xStar ≤ poRank P₁ a₀ := by
              have := hxy_min (b₀, a₀) (by simp [cand, hb₀a₀_par, hPC₀, hg₁_b₀a₀])
              simpa [poRank_eq_of_par hTOP₁ hb₀a₀_par] using this
            omega
          have hpt_par := (hp_all pairs[t] (List.getElem_mem ht)).1
          have hPC_cd : IsPathChainPair P₁ f₁ pairs[t].1 pairs[t].2 :=
            ⟨u, v, pairs, hP₁_uv, huv_par, List.getElem_mem ht, hp_all, hp_step, hp_head, hp_last⟩
          have hPC_dc : IsPathChainPair P₁ f₁ pairs[t].2 pairs[t].1 :=
            hminU pairs[t].1 pairs[t].2 hpt_par hrank_lt_a₀ hPC_cd
          have hpt_npar : g₁ pairs[t].1 pairs[t].2 ≠ .par := by
            intro hpar_g
            have hm := hg₁_mem pairs[t].1 pairs[t].2
            rw [hpar_g, ← hf₁P₁] at hm
            have her := (hp_all pairs[t] (List.getElem_mem ht)).2
            have hmem_er : .par ∈ (composePO P₁ f₁ pairs[t].1 pairs[t].2).erase .eq :=
              Finset.mem_erase.mpr ⟨by decide, hm⟩
            rw [her] at hmem_er; simp at hmem_er
          have hpt_nlt : g₁ pairs[t].1 pairs[t].2 ≠ .lt := by
            intro hlt_g
            have hmem_c : (pairs[t].1, pairs[t].2) ∈ cand := by
              simp [cand, hpt_par, hPC_dc, hlt_g]
            have := hxy_min (pairs[t].1, pairs[t].2) hmem_c
            dsimp only at this
            omega
          have hpt_ngt : g₁ pairs[t].1 pairs[t].2 ≠ .gt := by
            intro hgt_g
            have hlt_rev : g₁ pairs[t].2 pairs[t].1 = .lt := by
              rw [hg₁c.2.1, hgt_g]; rfl
            have hpar_rev : inducedRel P₁ pairs[t].2 pairs[t].1 = .par := by
              rw [inducedRel_swap, hpt_par]; rfl
            have hmem_c : (pairs[t].2, pairs[t].1) ∈ cand := by
              simp [cand, hpar_rev, hPC_cd, hlt_rev]
            have := hxy_min (pairs[t].2, pairs[t].1) hmem_c
            dsimp only at this
            rw [poRank_eq_of_par hTOP₁ hpar_rev] at this
            omega
          cases hval : g₁ pairs[t].1 pairs[t].2
          · exact absurd hval hpt_nlt
          · exact absurd hval hpt_ngt
          · exact absurd hval hpt_npar
          · rfl
        -- Follow `g₁` from `u` to `xStar = pairs[idx_yx].2`!
        have hu_le_xStar : g₁ u xStar = .lt ∨ g₁ u xStar = .eq := by
          have hreach : ∀ t (ht : t < pairs.length), t ≤ idx_yx →
              g₁ u pairs[t].2 = .lt ∨ g₁ u pairs[t].2 = .eq := by
            intro t
            induction t with
            | zero =>
              intro ht _
              have hhead0 : pairs.head? = some pairs[0] := by
                cases pairs with
                | nil => simp at ht
                | cons a as => rfl
              rcases hp_head pairs[0] hhead0 with heq | ⟨_, hsub⟩
              · rw [heq]; exact Or.inr (hg₁c.1 _)
              · have hm := hsub (by rw [hf₁P₁]; exact hg₁_mem u pairs[0].2)
                simpa using hm
            | succ t iht =>
              intro ht hti
              have ht_prev := iht (by omega) (by omega)
              have heq_t : g₁ pairs[t].2 pairs[t].1 = .eq := by
                rw [hg₁c.2.1, hpre_eq t (by omega) (by omega)]; rfl
              have hu_p1 : g₁ u pairs[t].1 = .lt ∨ g₁ u pairs[t].1 = .eq :=
                (hg₁c.2.2 u pairs[t].2 pairs[t].1 ht_prev (Or.inr heq_t)).1
              have hstep_sub : f₁ pairs[t].1 pairs[t + 1].2 ⊆ {.lt, .eq} := by
                have := (hp_step t ht).2; rwa [hf₁P₁] at this
              have hstep_g :
                  g₁ pairs[t].1 pairs[t + 1].2 = .lt ∨ g₁ pairs[t].1 pairs[t + 1].2 = .eq := by
                simpa using hstep_sub (hg₁_mem _ _)
              exact (hg₁c.2.2 u pairs[t].1 pairs[t + 1].2 hu_p1 hstep_g).1
          have := hreach idx_yx hidx_lt (le_refl _)
          rwa [hidx_eq] at this
        have hu_lt_yStar : g₁ u yStar = .lt :=
          (hg₁c.2.2 u xStar yStar hu_le_xStar (Or.inl hg₁_xy)).2 (Or.inr hg₁_xy)
        -- Check `yStar ≤_{P₁} v` and `g₁ xStar v = .par ∧ g₁ yStar v = .par`!
        have hyStar_le_v : P₁.le yStar v := by
          have hchain_lt : ∀ a b (ha : a < pairs.length) (hb : b < pairs.length),
              a < b → P₁.lt pairs[a].1 pairs[b].1 := by
            intro a b ha hb hab
            induction b with
            | zero => omega
            | succ b ihb =>
              by_cases h : a = b
              · subst h; exact (hp_step a hb).1
              · exact hP₁_trans (ihb (by omega) (by omega)) (hp_step b hb).1
          have hlast_idx : pairs.getLast? = some pairs[pairs.length - 1] := by
            rw [List.getLast?_eq_getElem?]; simp [show 0 < pairs.length by omega]
          have hle1 : P₁.le yStar pairs[pairs.length - 1].1 := by
            by_cases h : idx_yx = pairs.length - 1
            · subst h; rw [hidx_eq]
            · have hlt_last := hchain_lt idx_yx (pairs.length - 1) hidx_lt (by omega) (by omega)
              rw [hidx_eq] at hlt_last
              exact hP₁_le_of_lt hlt_last
          rcases hp_last pairs[pairs.length - 1] hlast_idx with heq | ⟨hlt2, _⟩
          · rw [heq]; exact hle1
          · exact P₁.le_trans _ _ _ hle1 (hP₁_le_of_lt hlt2)
        have hg₁_uv_nlt : g₁ u v ≠ .lt := by
          intro hlt_uv
          have hm := hg₁_mem u v
          rw [hlt_uv, ← hf₁P₁] at hm
          have hmem_er : .lt ∈ (composePO P₁ f₁ u v).erase .eq :=
            Finset.mem_erase.mpr ⟨by decide, hm⟩
          rw [huv_par] at hmem_er; simp at hmem_er
        have hg₁_yv_par : g₁ yStar v = .par := by
          cases hval : g₁ yStar v
          · exact absurd ((hg₁c.2.2 u yStar v (Or.inl hu_lt_yStar) (Or.inl hval)).2
              (Or.inl hu_lt_yStar)) hg₁_uv_nlt
          · exfalso
            by_cases heq_yv : yStar = v
            · subst heq_yv; rw [hg₁c.1] at hval; cases hval
            · exact hg₁_nogt yStar v (hP₁_lt_of_le_ne hyStar_le_v heq_yv) hval
          · rfl
          · exact absurd ((hg₁c.2.2 u yStar v (Or.inl hu_lt_yStar) (Or.inr hval)).2
              (Or.inl hu_lt_yStar)) hg₁_uv_nlt
        have hyStar_lt_v : P₁.lt yStar v :=
          hP₁_lt_of_le_ne hyStar_le_v
            (fun h => by subst h; rw [hg₁c.1] at hg₁_yv_par; cases hg₁_yv_par)
        have hxStar_lt_v : P₁.lt xStar v := by
          have hne1 : v ≠ yStar := (hP₁_ne_of_lt hyStar_lt_v).symm
          have hne2 : v ≠ xStar := fun h => by
            subst v
            exact ((inducedRel_eq_par_iff P₁ yStar xStar).mp hyx_par).1 (hP₁_le_of_lt hyStar_lt_v)
          rcases hTOP₁.lt_or_gt_of_par hyx_par hne1 hne2 with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact absurd (hP₁_trans hyStar_lt_v h1) (hP₁_irrefl _)
          · exact h2
        have hg₁_xv_par : g₁ xStar v = .par := by
          cases hval : g₁ xStar v
          · exact absurd ((hg₁c.2.2 u xStar v hu_le_xStar (Or.inl hval)).2 (Or.inr hval))
              hg₁_uv_nlt
          · exact absurd hval (hg₁_nogt xStar v hxStar_lt_v)
          · rfl
          · exfalso
            have h1 := (hg₁c.2.2 v xStar yStar
              (Or.inr (by rw [hg₁c.2.1, hval]; rfl)) (Or.inl hg₁_xy)).2 (Or.inr hg₁_xy)
            have hvy : g₁ yStar v = .gt := by rw [hg₁c.2.1 v yStar, h1]; rfl
            rw [hg₁_yv_par] at hvy; cases hvy
        -- Pick the `T₁`-minimal `z` with `T₁.lt yStar z ∧ g₁ xStar z = .par ∧ g₁ yStar z = .par`!
        let Z : Finset (Fin n) := Finset.univ.filter fun z =>
          T₁.lt yStar z ∧ g₁ xStar z = .par ∧ g₁ yStar z = .par
        have hZ_ne : Z.Nonempty := ⟨v, by
          simp [Z, linearOrderOfTOP_lt_of_lt P₁ hTOP₁ g₁ hg₁ hg₁_nogt yStar v hyStar_lt_v,
            hg₁_xv_par, hg₁_yv_par]⟩
        obtain ⟨z, hz_mem, hz_min⟩ := Finset.exists_min_image Z (fun w => (r₁ w).val) hZ_ne
        simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and] at hz_mem
        rcases hz_mem with ⟨hT₁_yz, hg₁_xz, hg₁_yz⟩
        -- For every `w` with `yStar ≤_{T₁} w <_{T₁} z`, prove `g₁ w z = .par`!
        have hw_z_par : ∀ w : Fin n, T₁.le yStar w → T₁.lt w z → g₁ w z = .par := by
          intro w hyw hwz
          by_cases hwy : w = yStar
          · subst hwy; exact hg₁_yz
          · have hT₁_yw : T₁.lt yStar w := hT₁_lt_of_le_ne hyw (Ne.symm hwy)
            have hT₁_xw : T₁.lt xStar w := hT₁_trans hT₁_xy hT₁_yw
            have hnotZ : ¬ (g₁ xStar w = .par ∧ g₁ yStar w = .par) := by
              intro ⟨hxw, hyw'⟩
              have hw_in : w ∈ Z := by simp [Z, hT₁_yw, hxw, hyw']
              have hle := hz_min w hw_in
              have hlt : (r₁ w).val < (r₁ z).val := (rankOfLinearOrder_lt_iff T₁ w z).mpr hwz
              omega
            have hg₁_xw_lt : g₁ xStar w = .lt := by
              cases hx : g₁ xStar w
              · rfl
              · exact absurd hx (hT₁_nogt xStar w hT₁_xw)
              · cases hy : g₁ yStar w
                · have hlt := (hg₁c.2.2 xStar yStar w (Or.inl hg₁_xy) (Or.inl hy)).2
                    (Or.inl hg₁_xy)
                  rw [hx] at hlt; cases hlt
                · exact absurd hy (hT₁_nogt yStar w hT₁_yw)
                · exact absurd ⟨hx, hy⟩ hnotZ
                · have hlt := (hg₁c.2.2 xStar yStar w (Or.inl hg₁_xy) (Or.inr hy)).2
                    (Or.inl hg₁_xy)
                  rw [hx] at hlt; cases hlt
              · exfalso
                have hwx : g₁ w xStar = .eq := by rw [hg₁c.2.1, hx]; rfl
                have hwy_lt : g₁ w yStar = .lt :=
                  (hg₁c.2.2 w xStar yStar (Or.inr hwx) (Or.inl hg₁_xy)).2 (Or.inr hg₁_xy)
                exact hT₁_nogt yStar w hT₁_yw (by rw [hg₁c.2.1, hwy_lt]; rfl)
            cases hwz_val : g₁ w z
            · exfalso
              have hxz :=
                (hg₁c.2.2 xStar w z (Or.inl hg₁_xw_lt) (Or.inl hwz_val)).2 (Or.inl hg₁_xw_lt)
              rw [hxz] at hg₁_xz; cases hg₁_xz
            · exact absurd hwz_val (hT₁_nogt w z hwz)
            · rfl
            · exfalso
              have hxz :=
                (hg₁c.2.2 xStar w z (Or.inl hg₁_xw_lt) (Or.inr hwz_val)).2 (Or.inl hg₁_xw_lt)
              rw [hxz] at hg₁_xz; cases hg₁_xz
        -- Build shifted rank bijection `r'` moving `z` to `2 * i + 1`!
        let rZ := (r₁ z).val
        have hrZ_gt : 2 * i + 1 < rZ := by
          have hlt : (r₁ yStar).val < (r₁ z).val := (rankOfLinearOrder_lt_iff T₁ yStar z).mpr hT₁_yz
          dsimp only [rZ]
          omega
        let r'Val : Fin n → ℕ := fun w =>
          if w = z then 2 * i + 1
          else if 2 * i + 1 ≤ (r₁ w).val ∧ (r₁ w).val < rZ then (r₁ w).val + 1
          else (r₁ w).val
        have hr'_lt : ∀ w, r'Val w < n := by
          intro w
          dsimp only [r'Val]
          have hw_lt := (r₁ w).isLt
          have hz_lt := (r₁ z).isLt
          split_ifs <;> omega
        let r' : Fin n → Fin n := fun w => ⟨r'Val w, hr'_lt w⟩
        have hr'_inj : Function.Injective r' := by
          intro w₁ w₂ heq
          have hv : r'Val w₁ = r'Val w₂ := congrArg Fin.val heq
          dsimp only [r'Val] at hv
          by_cases h1z : w₁ = z <;> by_cases h2z : w₂ = z
          · exact h1z.trans h2z.symm
          · exfalso
            simp only [h1z, h2z, ↓reduceIte] at hv
            have hne_r : (r₁ w₂).val ≠ rZ := fun h => h2z (hr₁ (Fin.ext h))
            split_ifs at hv <;> omega
          · exfalso
            simp only [h1z, h2z, ↓reduceIte] at hv
            have hne_r : (r₁ w₁).val ≠ rZ := fun h => h1z (hr₁ (Fin.ext h))
            split_ifs at hv <;> omega
          · simp only [h1z, h2z, ↓reduceIte] at hv
            have hne1 : (r₁ w₁).val ≠ rZ := fun h => h1z (hr₁ (Fin.ext h))
            have hne2 : (r₁ w₂).val ≠ rZ := fun h => h2z (hr₁ (Fin.ext h))
            have heq_r₁ : (r₁ w₁).val = (r₁ w₂).val := by split_ifs at hv <;> omega
            exact hr₁ (Fin.ext heq_r₁)
        let P' := ptopOfRank r' hr'_inj
        have hP'_PTOP : IsPTOP P' := isPTOP_ptopOfRank r' hr'_inj
        -- Show `g₁` respects `P'`, hence `P' ∘ f` is consistent!
        have hP'_cons : IsConsistentMultiRelNet (composePO P' f) := by
          refine ⟨g₁, hg₁, fun a b => ?_⟩
          refine mem_composePO_of_no_gt hg₁ (fun u v =>
            composePO_le P₁ f u v (fourConsistentClosure_le _ u v (hg₁_mem u v))) ?_ a b
          intro u v huv hgt
          have huv' : (r' u).val / 2 < (r' v).val / 2 := (ptopOfRank_lt_iff r' hr'_inj u v).mp huv
          have hlt_r' : r'Val u < r'Val v := by change r'Val u / 2 < r'Val v / 2 at huv'; omega
          by_cases huz : u = z
          · subst u
            have hvz : v ≠ z := fun h => by subst h; exact @lt_irrefl _ P'.toPreorder _ huv
            have hne_v : (r₁ v).val ≠ rZ := fun h => hvz (hr₁ (Fin.ext h))
            by_cases hv_mid : 2 * i + 1 ≤ (r₁ v).val ∧ (r₁ v).val < rZ
            · have hT₁_yv : T₁.le yStar v := by
                by_cases hvy : v = yStar
                · subst hvy; exact T₁.le_refl _
                · have hne_ry : (r₁ yStar).val ≠ (r₁ v).val := fun h => hvy (hr₁ (Fin.ext h)).symm
                  have hlt_ry : (r₁ yStar).val < (r₁ v).val := by omega
                  exact ((T₁.lt_iff_le_not_ge _ _).mp
                    ((rankOfLinearOrder_lt_iff T₁ yStar v).mp hlt_ry)).1
              have hT₁_vz : T₁.lt v z := (rankOfLinearOrder_lt_iff T₁ v z).mp hv_mid.2
              have hpar_vz : g₁ v z = .par := hw_z_par v hT₁_yv hT₁_vz
              have hpar_zv : g₁ z v = .par := by rw [hg₁c.2.1 v z, hpar_vz]; rfl
              rw [hpar_zv] at hgt; cases hgt
            · have hv_range : rZ < (r₁ v).val := by
                dsimp only [r'Val] at hlt_r'
                simp only [↓reduceIte, hvz, hv_mid] at hlt_r'
                omega
              exact hT₁_nogt z v ((rankOfLinearOrder_lt_iff T₁ z v).mp hv_range) hgt
          · by_cases hvz : v = z
            · subst v
              by_cases hu_lt_y : (r₁ u).val < 2 * i + 1
              · have : (r₁ u).val < rZ := by omega
                exact hT₁_nogt u z ((rankOfLinearOrder_lt_iff T₁ u z).mp this) hgt
              · exfalso
                dsimp only [r'Val] at hlt_r'
                simp only [huz, ↓reduceIte] at hlt_r'
                have hne_u : (r₁ u).val ≠ rZ := fun h => huz (hr₁ (Fin.ext h))
                split_ifs at hlt_r' <;> omega
            · -- Neither `u` nor `v` is `z`: check `r₁ u < r₁ v`!
              have hlt_r₁ : (r₁ u).val < (r₁ v).val := by
                dsimp only [r'Val] at hlt_r'
                simp only [huz, hvz, ↓reduceIte] at hlt_r'
                have hne_u : (r₁ u).val ≠ rZ := fun h => huz (hr₁ (Fin.ext h))
                have hne_v : (r₁ v).val ≠ rZ := fun h => hvz (hr₁ (Fin.ext h))
                split_ifs at hlt_r' <;> omega
              exact hT₁_nogt u v ((rankOfLinearOrder_lt_iff T₁ u v).mp hlt_r₁) hgt
        -- Check `ptopScore f P < ptopScore f P'`!
        have hpre_prot : ∀ k < i, protBit f P' k = protBit f P k := by
          intro k hk
          -- Every pair at rank `2 * k < 2 * i` is IDENTICAL in `P'` and `P`!
          have hpair_iff : ∀ a b : Fin n,
              (inducedRel P' a b = .par ∧ poRank P' a = 2 * k) ↔
              (inducedRel P a b = .par ∧ poRank P a = 2 * k) := by
            intro a b
            rw [← hP_eq_T₁, ptopOfRank_par_iff, ptopOfRank_par_iff,
              poRank_ptopOfRank, poRank_ptopOfRank]
            change (a ≠ b ∧ r'Val a / 2 = r'Val b / 2) ∧ 2 * (r'Val a / 2) = 2 * k ↔
              (a ≠ b ∧ (r₁ a).val / 2 = (r₁ b).val / 2) ∧ 2 * ((r₁ a).val / 2) = 2 * k
            have ha_low : (r'Val a < 2 * i) ↔ ((r₁ a).val < 2 * i) := by
              dsimp only [r'Val]
              split_ifs with h1
              · subst a; dsimp only [rZ] at hrZ_gt; omega
              · omega
              · omega
            have ha_eq : (r₁ a).val < 2 * i → r'Val a = (r₁ a).val := by
              intro h; dsimp only [r'Val]
              split_ifs with h1
              · subst a; dsimp only [rZ] at hrZ_gt; omega
              · omega
              · rfl
            have hb_eq : (r₁ b).val < 2 * i → r'Val b = (r₁ b).val := by
              intro h; dsimp only [r'Val]
              split_ifs with h1
              · subst b; dsimp only [rZ] at hrZ_gt; omega
              · omega
              · rfl
            constructor
            · rintro ⟨⟨hne, hdiv⟩, h2k⟩
              have ha_lt : r'Val a < 2 * i := by omega
              have ha1 : (r₁ a).val < 2 * i := ha_low.mp ha_lt
              have ha_r := ha_eq ha1
              have hb_lt : r'Val b < 2 * i := by omega
              have hb1 : (r₁ b).val < 2 * i := by
                dsimp only [r'Val] at hb_lt; split_ifs at hb_lt <;> omega
              have hb_r := hb_eq hb1
              exact ⟨⟨hne, by omega⟩, by omega⟩
            · rintro ⟨⟨hne, hdiv⟩, h2k⟩
              have ha1 : (r₁ a).val < 2 * i := by omega
              have hb1 : (r₁ b).val < 2 * i := by omega
              have ha_r := ha_eq ha1
              have hb_r := hb_eq hb1
              exact ⟨⟨hne, by omega⟩, by omega⟩
          unfold protBit
          simp only [← and_assoc, hpair_iff]
        have hP_prot_false : protBit f P i = false := by
          unfold protBit
          rw [decide_eq_false_iff_not]
          rintro ⟨a, b, hab, hrank_ab, hpa, hpb⟩
          -- In `P`, the unique pair at `poRank P a = 2 * i` is `{xStar, yStar}`!
          have hpair_xy : (a = xStar ∧ b = yStar) ∨ (a = yStar ∧ b = xStar) := by
            rw [← hP_eq_T₁, ptopOfRank_par_iff] at hab
            rw [← hP_eq_T₁, poRank_ptopOfRank] at hrank_ab
            change a ≠ b ∧ (r₁ a).val / 2 = (r₁ b).val / 2 at hab
            change 2 * ((r₁ a).val / 2) = 2 * i at hrank_ab
            have ha_div : (r₁ a).val / 2 = i := by omega
            have hb_div : (r₁ b).val / 2 = i := by omega
            have ha_xy : a = xStar ∨ a = yStar := by
              have : (r₁ a).val = 2 * i ∨ (r₁ a).val = 2 * i + 1 := by omega
              rcases this with h | h
              · exact Or.inl (hr₁ (Fin.ext (h.trans hr₁_x.symm)))
              · exact Or.inr (hr₁ (Fin.ext (h.trans hr₁_y.symm)))
            have hb_xy : b = xStar ∨ b = yStar := by
              have : (r₁ b).val = 2 * i ∨ (r₁ b).val = 2 * i + 1 := by omega
              rcases this with h | h
              · exact Or.inl (hr₁ (Fin.ext (h.trans hr₁_x.symm)))
              · exact Or.inr (hr₁ (Fin.ext (h.trans hr₁_y.symm)))
            rcases ha_xy with rfl | rfl <;> rcases hb_xy with rfl | rfl
            · exact absurd rfl hab.1
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ⟨rfl, rfl⟩
            · exact absurd rfl hab.1
          -- By the Protection Invariant on `f₁`, `.par ∈ f₁ xStar yStar`!
          have hpar_f₁ : .par ∈ f₁ xStar yStar := by
            have hlt_xy : .lt ∈ f₁ xStar yStar := (hrule2 xStar yStar hxy_par).1
            have hgt_xy : .gt ∈ f₁ xStar yStar := (hrule2 xStar yStar hxy_par).2
            rcases hpair_xy with ⟨ha, hb⟩ | ⟨ha, hb⟩
            · subst a b; exact (hprot₁ xStar yStar hxy_par hpa hpb ⟨hlt_xy, hgt_xy⟩).1
            · subst a b; exact (hprot₁ xStar yStar hxy_par hpb hpa ⟨hlt_xy, hgt_xy⟩).1
          -- Contradicts `(f₁ yStar xStar).erase .eq = {.lt, .gt}` from `hPC_yx`!
          have hpar_f₁_yx : .par ∈ f₁ yStar xStar :=
            (h3_f₁.mem_swap_iff xStar yStar .par).mpr hpar_f₁
          have her := (hp_all (yStar, xStar) hmem_yx).2
          rw [hf₁P₁] at her
          have hmem_er : .par ∈ (f₁ yStar xStar).erase .eq :=
            Finset.mem_erase.mpr ⟨by decide, hpar_f₁_yx⟩
          rw [her] at hmem_er; simp at hmem_er
        have hP'_prot_true : protBit f P' i = true := by
          unfold protBit
          rw [decide_eq_true_eq]
          refine ⟨xStar, z, ?_, ?_, ?_, ?_⟩
          · rw [ptopOfRank_par_iff]
            have hxz_ne : xStar ≠ z := fun h => by
              subst h; rw [hg₁c.1] at hg₁_xz; cases hg₁_xz
            have hnot_mid : ¬ (2 * i + 1 ≤ (r₁ xStar).val ∧ (r₁ xStar).val < rZ) := by omega
            have hr'_x : r'Val xStar = 2 * i := by
              dsimp only [r'Val]; simp only [hxz_ne, hnot_mid, ↓reduceIte]; exact hr₁_x
            have hr'_z : r'Val z = 2 * i + 1 := by dsimp only [r'Val]; simp
            exact ⟨hxz_ne, by change r'Val xStar / 2 = r'Val z / 2; omega⟩
          · rw [poRank_ptopOfRank]
            have hxz_ne : xStar ≠ z := fun h => by
              subst h; rw [hg₁c.1] at hg₁_xz; cases hg₁_xz
            have hnot_mid : ¬ (2 * i + 1 ≤ (r₁ xStar).val ∧ (r₁ xStar).val < rZ) := by omega
            have hr'_x : r'Val xStar = 2 * i := by
              dsimp only [r'Val]; simp only [hxz_ne, hnot_mid, ↓reduceIte]; exact hr₁_x
            change 2 * (r'Val xStar / 2) = 2 * i; omega
          · exact hg₁_xz ▸
              composePO_le P₁ f xStar z (fourConsistentClosure_le _ xStar z (hg₁_mem xStar z))
          · exact (hsym xStar z .par).mpr
              (hg₁_xz ▸ composePO_le P₁ f xStar z
                (fourConsistentClosure_le _ xStar z (hg₁_mem xStar z)))
        have hscore_lt : ptopScore f P < ptopScore f P' :=
          ptopScore_lt_of_prefix_eq hi_lt hpre_prot hP_prot_false hP'_prot_true
        have hscore_ub := ptopScore_lt_pow f P'
        exact ih P' hP'_PTOP hP'_cons (by omega)
  exact hstep (2 ^ (n / 2)) P₀ hP₀_PTOP hP₀_cons (Nat.sub_le _ _)

/-- **Soundness and Completeness of `rTotal` over PTOPs**: A symmetric multi-relational network
`f` on `Fin n` is consistent iff there exists a PTOP `P` such that `rTotal P hTOP f ∘ f` is
consistent. -/
public theorem isConsistentMultiRelNet_iff_exists_ptop_rTotal {n : ℕ} (f : MultiRelNet (Fin n))
    (hsym : ∀ x y r, r.inv ∈ f y x ↔ r ∈ f x y) :
    IsConsistentMultiRelNet f ↔
      ∃ (P : PartialOrder (Fin n)) (hTOP : IsTOP P),
        IsPTOP P ∧ IsConsistentMultiRelNet (composePO (rTotal P hTOP f) f) := by
  constructor
  · intro hcons
    obtain ⟨P, hTOP, hPTOP, hPcons, heq⟩ := exists_reducible_ptop f hsym hcons
    refine ⟨P, hTOP, hPTOP, ?_⟩
    rw [heq]
    exact rCorrect_consistent P hTOP f hPcons
  · rintro ⟨P, hTOP, _, hcons⟩
    exact isConsistentMultiRelNet_of_composePO f (rTotal P hTOP f) hcons

end Papers.arxiv_2305_15917
