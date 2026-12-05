module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nima Anari, Moses Charikar, Prasanna
   Ramakrishnan, "Distortion in metric matching with ordinal preferences", arXiv:2305.12119,
   https://arxiv.org/abs/2305.12119, DOI: https://doi.org/10.1145/3580507.3597740. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_12119.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower Bound Against the Boston Mechanism

Formalizes Appendix A (`app:bos`, `main.tex:670-682`) of Nima Anari, Moses Charikar, and
Prasanna Ramakrishnan, *Distortion in metric matching with ordinal preferences*
(`arXiv:2305.12119`).

## Main definitions

- `bostonStep`, `bostonRun`, `bostonMechanism`: skip-filled Boston (Immediate Acceptance)
  mechanism with fixed agent priority order (`app:bos`, `main.tex:674-679`).
- `bostonSize`: number of agents `1 + k (k - 1) / 2` in the Appendix A lower-bound instance.

## Main results

- `bostonMechanism_distortion_eps`: exact cost `2^k - 1 + ε` versus `optCost = 1 + ε` on a
  consistent line metric.
- `bostonMechanism_distortion_lower_bound`: worst-case distortion at least `2^k - 1` on
  `n = 1 + k (k - 1) / 2` agents (`2^{Ω(√n)}`).

## References

- N. Anari, M. Charikar, P. Ramakrishnan, *Distortion in metric matching with ordinal preferences*,
  EC 2023 / `arXiv:2305.12119`, Appendix A (`app:bos`).
-/

public section

namespace Papers.arxiv_2305_12119

open Finset
open Cslib.GameTheory.RandomAssignment (Profile)
open Cslib.Algorithms.Lean.StableMatching (Matching)

private theorem sum_pow_two_fin (n : ℕ) :
    ∑ i : Fin n, (2 : ℝ) ^ i.val = (2 : ℝ) ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, pow_succ]
    rw [ih]
    ring

/-! ### Appendix A: Lower bound against the Boston mechanism (`app:bos`, `main.tex:670-682`) -/

/-- State of the skip-filled Boston mechanism: partial assignment `matched : Fin n → Option (Fin n)`
storing each matched agent's irrevocably assigned item. -/
private def matchedItems {n : ℕ} (st : Fin n → Option (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun b : Fin n ↦ ∃ a : Fin n, st a = some b

private def unmatchedAgents {n : ℕ} (st : Fin n → Option (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun a : Fin n ↦ st a = none

private def unmatchedItems {n : ℕ} (st : Fin n → Option (Fin n)) : Finset (Fin n) :=
  (matchedItems st)ᶜ

private def favoriteIn {n : ℕ} (P : Profile n) (a : Fin n)
    (S : Finset (Fin n)) (hS : S.Nonempty) : Fin n :=
  P a ((S.image (prefRank P a)).min' (hS.image _))

private theorem favoriteIn_mem {n : ℕ} (P : Profile n) (a : Fin n)
    {S : Finset (Fin n)} (hS : S.Nonempty) :
    favoriteIn P a S hS ∈ S := by
  have hmem := Finset.min'_mem (S.image (prefRank P a)) (hS.image _)
  rcases Finset.mem_image.1 hmem with ⟨b, hb, hEq⟩
  have : favoriteIn P a S hS = b := by
    unfold favoriteIn
    rw [← hEq]
    simp [prefRank_eq]
  rwa [this]

private theorem favoriteIn_rank_le {n : ℕ} (P : Profile n) (a : Fin n)
    {S : Finset (Fin n)} (hS : S.Nonempty) {b : Fin n} (hb : b ∈ S) :
    prefRank P a (favoriteIn P a S hS) ≤ prefRank P a b := by
  unfold favoriteIn
  simp only [prefRank_eq, Equiv.symm_apply_apply]
  exact Finset.min'_le _ _ (Finset.mem_image.2 ⟨b, hb, rfl⟩)

/-- One round of the skip-filled Boston mechanism (`app:bos`, `main.tex:674-679`): every unmatched
agent proposes to their favorite unmatched item, and each unmatched item receiving at least one
proposal irrevocably matches to its highest-priority proposer under `prio`. -/
def bostonStep {n : ℕ} (prio : Equiv.Perm (Fin n)) (P : Profile n)
    (st : Fin n → Option (Fin n)) : Fin n → Option (Fin n) := by
  classical
  exact if hU : (unmatchedItems st).Nonempty then
    let prop : Fin n → Fin n := fun a ↦ favoriteIn P a (unmatchedItems st) hU
    fun a ↦
      match st a with
      | some b => some b
      | none =>
        let b := prop a
        if ∀ a' ∈ unmatchedAgents st, prop a' = b → prio.symm a ≤ prio.symm a' then
          some b
        else
          none
  else st

/-- Run `r` rounds of the Boston mechanism starting from the empty partial matching. -/
def bostonRun {n : ℕ} (prio : Equiv.Perm (Fin n)) (P : Profile n) :
    ℕ → (Fin n → Option (Fin n))
  | 0 => fun _ ↦ none
  | r + 1 => bostonStep prio P (bostonRun prio P r)

private def BostonStateInv {n : ℕ} (st : Fin n → Option (Fin n)) : Prop :=
  ∀ a₁ a₂ b, st a₁ = some b → st a₂ = some b → a₁ = a₂

private theorem card_matchedItems_eq {n : ℕ} {st : Fin n → Option (Fin n)}
    (hinv : BostonStateInv st) :
    (matchedItems st).card = (Finset.univ.filter fun a : Fin n ↦ (st a).isSome).card := by
  classical
  refine Finset.card_bij (fun b hb ↦ ((Finset.mem_filter.1 hb).2).choose) ?_ ?_ ?_
  · intro b hb
    have hspec := ((Finset.mem_filter.1 hb).2).choose_spec
    simp [hspec]
  · intro b₁ hb₁ b₂ hb₂ heq
    have h1 := ((Finset.mem_filter.1 hb₁).2).choose_spec
    have h2 := ((Finset.mem_filter.1 hb₂).2).choose_spec
    rw [heq] at h1
    rw [h1] at h2
    exact Option.some.inj h2
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    cases hst : st a with
    | none => simp [hst] at ha
    | some b =>
      have hb : b ∈ matchedItems st := Finset.mem_filter.2 ⟨Finset.mem_univ _, a, hst⟩
      refine ⟨b, hb, ?_⟩
      exact hinv _ a b ((Finset.mem_filter.1 hb).2).choose_spec hst

private theorem card_unmatched_eq {n : ℕ} {st : Fin n → Option (Fin n)}
    (hinv : BostonStateInv st) :
    (unmatchedItems st).card = (unmatchedAgents st).card := by
  classical
  have h1 : (matchedItems st).card + (unmatchedItems st).card = n := by
    unfold unmatchedItems
    rw [Finset.card_add_card_compl, Fintype.card_fin]
  have h2 : (Finset.univ.filter fun a : Fin n ↦ (st a).isSome).card +
      (unmatchedAgents st).card = n := by
    have hcompl : unmatchedAgents st =
        (Finset.univ.filter fun a : Fin n ↦ (st a).isSome)ᶜ := by
      ext a
      cases h : st a <;> simp [unmatchedAgents, h]
    rw [hcompl, Finset.card_add_card_compl, Fintype.card_fin]
  rw [card_matchedItems_eq hinv] at h1
  omega

private theorem bostonStep_inv {n : ℕ} (prio : Equiv.Perm (Fin n)) (P : Profile n)
    {st : Fin n → Option (Fin n)} (hinv : BostonStateInv st) :
    BostonStateInv (bostonStep prio P st) := by
  classical
  intro a₁ a₂ b h1 h2
  unfold bostonStep at h1 h2
  split_ifs at h1 h2 with hU
  · dsimp only at h1 h2
    cases hst1 : st a₁ with
    | some b₁ =>
      rw [hst1] at h1; cases h1
      cases hst2 : st a₂ with
      | some b₂ =>
        rw [hst2] at h2; cases h2
        exact hinv a₁ a₂ b hst1 hst2
      | none =>
        rw [hst2] at h2
        dsimp only at h2
        split_ifs at h2 with hwin
        · cases h2
          have hmem := favoriteIn_mem P a₂ hU
          have hmatch : favoriteIn P a₂ (unmatchedItems st) hU ∈ matchedItems st :=
            Finset.mem_filter.2 ⟨Finset.mem_univ _, a₁, hst1⟩
          exact absurd hmatch (Finset.mem_compl.1 hmem)
    | none =>
      rw [hst1] at h1
      dsimp only at h1
      split_ifs at h1 with hwin1
      · have hb1 : favoriteIn P a₁ (unmatchedItems st) hU = b := Option.some.inj h1
        cases hst2 : st a₂ with
        | some b₂ =>
          rw [hst2] at h2; cases h2
          have hmem := favoriteIn_mem P a₁ hU
          have hmatch : favoriteIn P a₁ (unmatchedItems st) hU ∈ matchedItems st :=
            Finset.mem_filter.2 ⟨Finset.mem_univ _, a₂, hb1.symm ▸ hst2⟩
          exact absurd hmatch (Finset.mem_compl.1 hmem)
        | none =>
          rw [hst2] at h2
          dsimp only at h2
          split_ifs at h2 with hwin2
          · have hb2 : favoriteIn P a₂ (unmatchedItems st) hU = b := Option.some.inj h2
            have ha1_u : a₁ ∈ unmatchedAgents st := by simp [unmatchedAgents, hst1]
            have ha2_u : a₂ ∈ unmatchedAgents st := by simp [unmatchedAgents, hst2]
            have hle1 := hwin1 a₂ ha2_u (hb2.trans hb1.symm)
            have hle2 := hwin2 a₁ ha1_u (hb1.trans hb2.symm)
            exact prio.symm.injective (le_antisymm hle1 hle2)
  · exact hinv a₁ a₂ b h1 h2

private theorem card_unmatched_bostonStep_lt {n : ℕ} (prio : Equiv.Perm (Fin n)) (P : Profile n)
    {st : Fin n → Option (Fin n)} (hinv : BostonStateInv st)
    (hne : (unmatchedAgents st).Nonempty) :
    (unmatchedAgents (bostonStep prio P st)).card < (unmatchedAgents st).card := by
  classical
  have hU : (unmatchedItems st).Nonempty := by
    rw [← Finset.card_pos, card_unmatched_eq hinv, Finset.card_pos]
    exact hne
  have hsub : unmatchedAgents (bostonStep prio P st) ⊆ unmatchedAgents st := by
    intro a ha
    simp only [unmatchedAgents, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    unfold bostonStep at ha
    simp only [hU, ↓reduceDIte] at ha
    cases hst : st a with
    | none => rfl
    | some b => simp [hst] at ha
  -- The globally highest-priority unmatched agent certainly wins its proposed item!
  let rmin := ((unmatchedAgents st).image prio.symm).min' (hne.image _)
  let a₀ := prio rmin
  have ha₀_mem : a₀ ∈ unmatchedAgents st := by
    have hm := Finset.min'_mem ((unmatchedAgents st).image prio.symm) (hne.image _)
    rcases Finset.mem_image.1 hm with ⟨a, ha, hEq⟩
    have : a₀ = a := by dsimp [a₀, rmin]; rw [← hEq]; simp
    rwa [this]
  have ha₀_not : a₀ ∉ unmatchedAgents (bostonStep prio P st) := by
    simp only [unmatchedAgents, Finset.mem_filter, Finset.mem_univ, true_and]
    unfold bostonStep
    simp only [hU, ↓reduceDIte]
    have hnone : st a₀ = none := (Finset.mem_filter.1 ha₀_mem).2
    rw [hnone]
    dsimp only
    split_ifs with hw
    · simp
    · exfalso
      apply hw
      intro a' ha' _
      have : prio.symm a₀ = rmin := by simp [a₀]
      rw [this]
      exact Finset.min'_le _ _ (Finset.mem_image.2 ⟨a', ha', rfl⟩)
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
    ⟨hsub, fun hEq ↦ ha₀_not (hEq ▸ ha₀_mem)⟩)

private theorem bostonRun_inv {n : ℕ} (prio : Equiv.Perm (Fin n)) (P : Profile n) (r : ℕ) :
    BostonStateInv (bostonRun prio P r) := by
  induction r with
  | zero => intro _ _ _ h; simp [bostonRun] at h
  | succ r ih => exact bostonStep_inv prio P ih

private theorem bostonRun_all_matched {n : ℕ} (prio : Equiv.Perm (Fin n)) (P : Profile n) :
    ∀ a : Fin n, (bostonRun prio P n a).isSome := by
  have hle : ∀ r ≤ n, (unmatchedAgents (bostonRun prio P r)).card ≤ n - r := by
    intro r
    induction r with
    | zero =>
      intro _
      have : (unmatchedAgents (bostonRun prio P 0)).card ≤ n := by
        calc (unmatchedAgents _).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
          _ = n := Fintype.card_fin n
      omega
    | succ r ih =>
      intro hr
      have hih := ih (by omega)
      by_cases hne : (unmatchedAgents (bostonRun prio P r)).Nonempty
      · have hlt := card_unmatched_bostonStep_lt prio P (bostonRun_inv prio P r) hne
        change (unmatchedAgents (bostonStep prio P (bostonRun prio P r))).card ≤ n - (r + 1)
        omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        have h0 : (unmatchedAgents (bostonRun prio P r)).card = 0 := by rw [hne]; rfl
        have hU : ¬ (unmatchedItems (bostonRun prio P r)).Nonempty := by
          rw [← Finset.card_pos, card_unmatched_eq (bostonRun_inv prio P r), h0]
          exact lt_irrefl 0
        have hstep : bostonStep prio P (bostonRun prio P r) = bostonRun prio P r := by
          unfold bostonStep; simp [hU]
        change (unmatchedAgents (bostonStep prio P (bostonRun prio P r))).card ≤ n - (r + 1)
        rw [hstep, h0]
        omega
  have h0 : (unmatchedAgents (bostonRun prio P n)).card = 0 := by
    have := hle n le_rfl; omega
  intro a
  cases h : bostonRun prio P n a with
  | some b => rfl
  | none =>
    have hmem : a ∈ unmatchedAgents (bostonRun prio P n) := by simp [unmatchedAgents, h]
    have hpos : 0 < (unmatchedAgents (bostonRun prio P n)).card := Finset.card_pos.2 ⟨a, hmem⟩
    omega

/-- The deterministic skip-filled Boston mechanism (`app:bos`, `main.tex:674-679`). -/
noncomputable def bostonMechanism {n : ℕ} (prio : Equiv.Perm (Fin n)) : DetMechanism n :=
  fun P ↦
    let f : Fin n → Fin n := fun a ↦ (bostonRun prio P n a).get (bostonRun_all_matched prio P a)
    have hf : Function.Injective f := by
      intro a₁ a₂ heq
      have h1 : bostonRun prio P n a₁ = some (f a₁) := Option.some_get _ |>.symm
      have h2 : bostonRun prio P n a₂ = some (f a₂) := Option.some_get _ |>.symm
      rw [heq] at h1
      exact bostonRun_inv prio P n a₁ a₂ (f a₂) h1 h2
    Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf)

private theorem bostonStep_eq_of_some {n : ℕ} (prio : Equiv.Perm (Fin n)) (P : Profile n)
    {st : Fin n → Option (Fin n)} {a b : Fin n} (h : st a = some b) :
    bostonStep prio P st a = some b := by
  classical
  unfold bostonStep
  split_ifs with hU
  · simp [h]
  · exact h

private theorem bostonRun_eq_of_le {n : ℕ} (prio : Equiv.Perm (Fin n)) (P : Profile n)
    {r₁ r₂ : ℕ} (hle : r₁ ≤ r₂) {a b : Fin n} (h : bostonRun prio P r₁ a = some b) :
    bostonRun prio P r₂ a = some b := by
  induction r₂ with
  | zero =>
    have : r₁ = 0 := by omega
    subst this; exact h
  | succ r₂ ih =>
    by_cases hEq : r₁ = r₂ + 1
    · subst hEq; exact h
    · exact bostonStep_eq_of_some prio P (ih (by omega))

/-- Triangular offset `tri t = t * (t - 1) / 2` used to index the `t` co-located agents/items
at `2^t` in the Appendix A Boston construction (`n = 1 + tri k`). -/
def bostonSize (k : ℕ) : ℕ :=
  1 + k * (k - 1) / 2

private def triStart (t : ℕ) : ℕ :=
  1 + t * (t - 1) / 2

private theorem triStart_succ {t : ℕ} (ht : 1 ≤ t) :
    triStart (t + 1) = triStart t + t := by
  unfold triStart
  have h1 : (t + 1) * t = t * (t - 1) + 2 * t := by
    cases t with
    | zero => omega
    | succ m => simp only [Nat.add_sub_cancel]; ring
  have h2 : ((t + 1) * t) / 2 = t * (t - 1) / 2 + t := by
    rw [h1, Nat.add_mul_div_left _ _ (by norm_num)]
  simp only [Nat.add_sub_cancel]
  omega

private theorem triStart_mono {t₁ t₂ : ℕ} (h1 : 1 ≤ t₁) (hle : t₁ ≤ t₂) :
    triStart t₁ ≤ triStart t₂ := by
  induction hle with
  | refl => exact le_rfl
  | @step m hm ih =>
    rw [triStart_succ (le_trans h1 hm)]
    omega

/-- Block index `t ∈ {0, 1, ..., k-1}` of an agent/item index `x < bostonSize k`:
index `0` has block `0` (agent at `1`, item at `-ε`), and for `1 ≤ t < k`, the `t` indices
`triStart t + j` (`0 ≤ j < t`) have block `t` (both agent and item at `2^t`). -/
private def bostonBlock (k : ℕ) (x : ℕ) : ℕ :=
  if x = 0 then 0
  else
    let S := (Finset.Ico 1 k).filter fun t ↦ triStart t ≤ x
    if hS : S.Nonempty then S.max' hS else 0

private theorem bostonBlock_zero (k : ℕ) : bostonBlock k 0 = 0 := by
  simp [bostonBlock]

private theorem bostonBlock_of_mem {k t j : ℕ} (ht1 : 1 ≤ t) (htk : t < k) (hj : j < t) :
    bostonBlock k (triStart t + j) = t := by
  have hx0 : triStart t + j ≠ 0 := by unfold triStart; omega
  unfold bostonBlock
  simp only [hx0, ↓reduceIte]
  set S := (Finset.Ico 1 k).filter fun s ↦ triStart s ≤ triStart t + j
  have htS : t ∈ S := Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨ht1, htk⟩, by omega⟩
  have hne : S.Nonempty := ⟨t, htS⟩
  simp only [hne, ↓reduceDIte]
  apply le_antisymm
  · refine Finset.max'_le _ _ _ fun s hs ↦ ?_
    rcases Finset.mem_filter.1 hs with ⟨hsI, hsle⟩
    have hs1 : 1 ≤ s := (Finset.mem_Ico.1 hsI).1
    by_contra hgt
    push Not at hgt
    have hts : t + 1 ≤ s := by omega
    have hm := triStart_mono (by omega : 1 ≤ t + 1) hts
    rw [triStart_succ ht1] at hm
    omega
  · exact Finset.le_max' S t htS

private theorem bostonIndex_unique {k : ℕ} {x : ℕ} (hx : x < bostonSize k) :
    x = 0 ∨ ∃ t j, 1 ≤ t ∧ t < k ∧ j < t ∧ x = triStart t + j := by
  by_cases hx0 : x = 0
  · exact Or.inl hx0
  · right
    have hk2 : 2 ≤ k := by
      unfold bostonSize at hx
      by_contra hlt
      have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl | rfl <;> simp at hx <;> omega
    let S := (Finset.Ico 1 k).filter fun t ↦ triStart t ≤ x
    have h1S : 1 ∈ S := Finset.mem_filter.2
      ⟨Finset.mem_Ico.2 ⟨le_rfl, by omega⟩, by unfold triStart; omega⟩
    set t := S.max' ⟨1, h1S⟩
    have htS : t ∈ S := Finset.max'_mem S ⟨1, h1S⟩
    rcases Finset.mem_filter.1 htS with ⟨htI, htle⟩
    rcases Finset.mem_Ico.1 htI with ⟨ht1, htk⟩
    have hlt_next : x < triStart (t + 1) := by
      by_cases htk1 : t + 1 < k
      · by_contra hge
        push Not at hge
        have hmem : t + 1 ∈ S := Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, htk1⟩, hge⟩
        have := Finset.le_max' S (t + 1) hmem
        omega
      · have heq : t + 1 = k := by omega
        rw [heq]
        exact hx
    have htle' : triStart t ≤ x := htle
    rw [triStart_succ ht1] at hlt_next
    have h1 : x - triStart t < t := by omega
    have h2 : x = triStart t + (x - triStart t) := by omega
    exact ⟨t, x - triStart t, ht1, htk, h1, h2⟩

/-- Appendix A (`app:bos`, `main.tex:670-682`): for every `k ≥ 2` and `ε ≥ 0`, on `n = 1 + k(k-1)/2`
agents with priority ordered by distance to `0` (`prio = Equiv.refl _`), there exists a consistent
line metric with `optCost = 1 + ε` and Boston mechanism cost `2^k - 1 + ε`. Setting `ε = 0` yields
worst-case distortion `≥ 2^k - 1 = 2^{Ω(√n)}`. -/
theorem bostonMechanism_distortion_eps {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε : 0 ≤ ε) :
    let n := bostonSize k
    ∃ (P : Profile n) (d : PseudoMetricSpace (Fin n ⊕ Fin n)),
      ConsistentMetric P d ∧ optCost d = 1 + ε ∧
      matchingCost d (bostonMechanism (Equiv.refl (Fin n)) P) = (2 : ℝ) ^ k - 1 + ε := by
  intro n
  let posA : Fin n → ℝ := fun a ↦ (2 : ℝ) ^ (bostonBlock k a.val)
  let posB : Fin n → ℝ := fun b ↦
    if b.val = 0 then -ε else (2 : ℝ) ^ (bostonBlock k b.val)
  let pos : Fin n ⊕ Fin n → ℝ
    | .inl a => posA a
    | .inr b => posB b
  let d := lineMetric pos
  -- Sort items by distance, breaking ties in increasing index order for nonzero items and placing
  -- item `0` last on ties (so co-located items at `2^t` are ranked `triStart t` through
  -- `triStart t + t - 1`, and at `ε = 0` agents at `2^r` prefer `2^(r+1)` over item `0` at `0`).
  let tieKey : Fin n → ℕ := fun b ↦ if b.val = 0 then n else b.val
  let key : Fin n → Fin n → ℝ ×ₗ ℕ := fun a b ↦ toLex (abDist d a b, tieKey b)
  let P : Profile n := fun a ↦ Tuple.sort (key a)
  have hcon : ConsistentMetric P d := by
    rw [consistentMetric_iff_rank_le]
    intro a b₁ b₂ hrank
    have hlex : key a b₁ ≤ key a b₂ := by
      simpa [P, prefRank_eq] using Tuple.monotone_sort (key a) hrank
    rcases (Prod.Lex.le_iff (x := key a b₁) (y := key a b₂)).1 hlex with hlt | ⟨heq, _⟩
    · exact le_of_lt hlt
    · exact le_of_eq heq
  have hrank_lt_of_key : ∀ (a b₁ b₂ : Fin n),
      abDist d a b₁ < abDist d a b₂ ∨ (abDist d a b₁ = abDist d a b₂ ∧ tieKey b₁ < tieKey b₂) →
      prefRank P a b₁ < prefRank P a b₂ := by
    intro a b₁ b₂ hlt
    by_contra hge
    push Not at hge
    have hlex : key a b₂ ≤ key a b₁ := by
      simpa [P, prefRank_eq] using Tuple.monotone_sort (key a) hge
    exact not_le_of_gt ((Prod.Lex.lt_iff (x := key a b₁) (y := key a b₂)).2 hlt) hlex
  -- Helper index constructors.
  have hidx_lt : ∀ {t j : ℕ}, 1 ≤ t → t < k → j < t → triStart t + j < n := by
    intro t j ht1 htk hj
    have h1 := triStart_mono (by omega : 1 ≤ t + 1) (by omega : t + 1 ≤ k)
    rw [triStart_succ ht1] at h1
    change triStart t + j < triStart k
    omega
  let ag : (t j : ℕ) → 1 ≤ t → t < k → j < t → Fin n :=
    fun t j ht1 htk hj ↦ ⟨triStart t + j, hidx_lt ht1 htk hj⟩
  -- Round-by-round invariant for `r ≤ k - 1`:
  -- After `r` rounds:
  --  (1) For `0 ≤ s < r`, the "domino" agent (agent `0` if `s = 0`, else `ag s (s - 1)`) is
  --      matched to `ag (s + 1) s` (the `(s+1)`-st item at `2^(s+1)`), at cost `2^s`.
  --  (2) For `1 ≤ t < k` and `0 ≤ j < min r (t - 1)`, `ag t j` is matched to `ag t j` (cost `0`).
  --  (3) All other agents are still `none`!
  let dominoAgent (s : ℕ) (hs : s < k) : Fin n :=
    if hs0 : s = 0 then ⟨0, by unfold n bostonSize; omega⟩
    else ag s (s - 1) (by omega) hs (by omega)
  let expectedState (r : ℕ) (hr : r ≤ k - 1) (a : Fin n) : Option (Fin n) :=
    if ha0 : a.val = 0 then
      if 0 < r then some (ag 1 0 le_rfl (by omega) (by omega)) else none
    else
      let t := bostonBlock k a.val
      let j := a.val - triStart t
      if ht1 : 1 ≤ t ∧ t < k ∧ j < t then
        if j + 1 < t then
          if j < r then some a else none
        else
          -- `j = t - 1`: this is `dominoAgent t`!
          if htr : t < r then some (ag (t + 1) t (by omega) (by omega) (by omega)) else none
      else none
  have hrun_eq : ∀ (r : ℕ) (hr : r ≤ k - 1),
      bostonRun (Equiv.refl (Fin n)) P r = expectedState r hr := by
    intro r
    induction r with
    | zero =>
      intro hr
      ext a
      simp [bostonRun, expectedState]
    | succ r ih =>
      intro hr
      have hr' : r ≤ k - 1 := by omega
      have hih := ih hr'
      change bostonStep (Equiv.refl (Fin n)) P (bostonRun (Equiv.refl (Fin n)) P r) =
        expectedState (r + 1) hr
      rw [hih]
      -- Identify exact unmatched agents and unmatched items at the start of round `r + 1`!
      let st := expectedState r hr'
      have hst_zero : st ⟨0, by unfold n bostonSize; omega⟩ =
          if 0 < r then some (ag 1 0 le_rfl (by omega) (by omega)) else none := by
        simp [st, expectedState]
      have hst_ag : ∀ (t j : ℕ) (ht1 : 1 ≤ t) (htk : t < k) (hj : j < t),
          st (ag t j ht1 htk hj) =
            if j + 1 < t then (if j < r then some (ag t j ht1 htk hj) else none)
            else if htr : t < r then some (ag (t + 1) t (by omega) (by omega) (by omega))
            else none := by
        intro t j ht1 htk hj
        have hne0 : (ag t j ht1 htk hj).val ≠ 0 := by
          dsimp [ag, triStart]; omega
        have hblk : bostonBlock k (ag t j ht1 htk hj).val = t := bostonBlock_of_mem ht1 htk hj
        have hj_eq : (ag t j ht1 htk hj).val - triStart t = j := by dsimp [ag]; omega
        dsimp only [st, expectedState]
        simp only [hne0, ↓reduceDIte, hblk, hj_eq, ht1, htk, hj, and_self]
      -- Characterize `unmatchedItems st`: item `0` (at `-ε`), plus `ag t j` for `r + 1 ≤ t < k`
      -- and `r ≤ j < t`!
      have hunmatched_b : ∀ b : Fin n, b ∈ unmatchedItems st ↔
          b.val = 0 ∨ ∃ t j, r + 1 ≤ t ∧ t < k ∧ r ≤ j ∧ j < t ∧ b.val = triStart t + j := by
        intro b
        rw [unmatchedItems, Finset.mem_compl, matchedItems, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, not_exists]
        rcases bostonIndex_unique b.isLt with hb0 | ⟨t, j, ht1, htk, hj, hbeq⟩
        · constructor
          · intro _; exact Or.inl hb0
          · intro _ a ha
            rcases bostonIndex_unique a.isLt with ha0 | ⟨ta, ja, hta1, htak, hja, haeq⟩
            · have ha' : a = ⟨0, by unfold n bostonSize; omega⟩ := Fin.ext ha0
              rw [ha', hst_zero] at ha
              split_ifs at ha
              · have := congrArg Fin.val (Option.some.inj ha)
                dsimp [ag, triStart] at this; omega
            · have ha' : a = ag ta ja hta1 htak hja := Fin.ext haeq
              rw [ha', hst_ag ta ja hta1 htak hja] at ha
              split_ifs at ha
              · have := congrArg Fin.val (Option.some.inj ha)
                dsimp [ag, triStart] at this; omega
              · have := congrArg Fin.val (Option.some.inj ha)
                dsimp [ag, triStart] at this; omega
        · have hb' : b = ag t j ht1 htk hj := Fin.ext hbeq
          constructor
          · intro hno
            right
            refine ⟨t, j, ?_, htk, ?_, hj, hbeq⟩
            · by_contra hlt_t
              push Not at hlt_t
              by_cases hjt : j + 1 < t
              · have := hno (ag t j ht1 htk hj)
                have hjr : j < r := by omega
                rw [hst_ag t j ht1 htk hj] at this
                simp only [hjt, hjr, ↓reduceIte] at this
                exact this (congrArg some hb'.symm)
              · have hj_eq : j = t - 1 := by omega
                by_cases ht1' : t = 1
                · have h0 := hno ⟨0, by unfold n bostonSize; omega⟩
                  have hr0 : 0 < r := by omega
                  rw [hst_zero] at h0
                  simp only [hr0, ↓reduceIte] at h0
                  have heq : ag 1 0 le_rfl (by omega) (by omega) = b := by
                    apply Fin.ext; dsimp [ag]; rw [hbeq, ht1', hj_eq]; omega
                  exact h0 (congrArg some heq)
                · have hs := hno (ag (t - 1) (t - 2) (by omega) (by omega) (by omega))
                  have hnot : ¬ ((t - 2) + 1 < t - 1) := by omega
                  have htr : t - 1 < r := by omega
                  rw [hst_ag (t - 1) (t - 2) (by omega) (by omega) (by omega)] at hs
                  simp only [hnot, ↓reduceIte, htr, ↓reduceDIte] at hs
                  have heq : ag ((t - 1) + 1) (t - 1) (by omega) (by omega) (by omega) = b := by
                    apply Fin.ext; dsimp [ag]; rw [hbeq]
                    have ht_eq : (t - 1) + 1 = t := by omega
                    rw [ht_eq, hj_eq]
                  exact hs (congrArg some heq)
            · by_contra hjlt
              push Not at hjlt
              by_cases hjt : j + 1 < t
              · have := hno (ag t j ht1 htk hj)
                have hjr : j < r := by omega
                rw [hst_ag t j ht1 htk hj] at this
                simp only [hjt, hjr, ↓reduceIte] at this
                exact this (congrArg some hb'.symm)
              · have hj_eq : j = t - 1 := by omega
                have : t ≤ r := by omega
                by_cases ht1' : t = 1
                · have h0 := hno ⟨0, by unfold n bostonSize; omega⟩
                  have hr0 : 0 < r := by omega
                  rw [hst_zero] at h0
                  simp only [hr0, ↓reduceIte] at h0
                  have heq : ag 1 0 le_rfl (by omega) (by omega) = b := by
                    apply Fin.ext; dsimp [ag]; rw [hbeq, ht1', hj_eq]; omega
                  exact h0 (congrArg some heq)
                · have hs := hno (ag (t - 1) (t - 2) (by omega) (by omega) (by omega))
                  have hnot : ¬ ((t - 2) + 1 < t - 1) := by omega
                  have htr : t - 1 < r := by omega
                  rw [hst_ag (t - 1) (t - 2) (by omega) (by omega) (by omega)] at hs
                  simp only [hnot, ↓reduceIte, htr, ↓reduceDIte] at hs
                  have heq : ag ((t - 1) + 1) (t - 1) (by omega) (by omega) (by omega) = b := by
                    apply Fin.ext; dsimp [ag]; rw [hbeq]
                    have ht_eq : (t - 1) + 1 = t := by omega
                    rw [ht_eq, hj_eq]
                  exact hs (congrArg some heq)
          · rintro (h0 | ⟨t', j', htr', ht'k, hjr', hj't, hbe'⟩)
            · dsimp [triStart] at hbeq; omega
            · have ht_eq : t' = t := by
                have h1 := bostonBlock_of_mem ht1 htk hj
                have h2 := bostonBlock_of_mem (by omega : 1 ≤ t') ht'k hj't
                rw [← hbeq, hbe'] at h1; omega
              rcases ht_eq with rfl
              have hj_eq : j' = j := by omega
              rcases hj_eq with rfl
              intro a ha
              rcases bostonIndex_unique a.isLt with ha0 | ⟨ta, ja, hta1, htak, hja, haeq⟩
              · have ha' : a = ⟨0, by unfold n bostonSize; omega⟩ := Fin.ext ha0
                rw [ha', hst_zero] at ha
                split_ifs at ha with hr0
                · have hv := congrArg Fin.val (Option.some.inj ha)
                  dsimp [ag] at hv; rw [hbeq] at hv
                  have h1 := bostonBlock_of_mem (k := k) (t := 1) (j := 0) le_rfl (by omega)
                    (by omega)
                  have h2 := bostonBlock_of_mem ht1 htk hj
                  rw [hv] at h1
                  have ht1_eq : t' = 1 := h2.symm.trans h1
                  omega
              · have ha' : a = ag ta ja hta1 htak hja := Fin.ext haeq
                rw [ha', hst_ag ta ja hta1 htak hja] at ha
                split_ifs at ha with h1 h2 h3
                · have hv := congrArg Fin.val (Option.some.inj ha)
                  dsimp [ag] at hv; rw [hbeq] at hv
                  have hbl : ta = t' := by
                    have hA := bostonBlock_of_mem hta1 htak hja
                    have hB := bostonBlock_of_mem ht1 htk hj
                    rw [hv] at hA; omega
                  rcases hbl with rfl
                  omega
                · have hv := congrArg Fin.val (Option.some.inj ha)
                  dsimp [ag] at hv; rw [hbeq] at hv
                  have hbl : ta + 1 = t' := by
                    have hA := bostonBlock_of_mem (k := k) (by omega : 1 ≤ ta + 1) (by omega)
                      (by omega : ta < ta + 1)
                    have hB := bostonBlock_of_mem ht1 htk hj
                    rw [hv] at hA; omega
                  omega
      have hU : (unmatchedItems st).Nonempty :=
        ⟨⟨0, by unfold n bostonSize; omega⟩, (hunmatched_b _).2 (Or.inl rfl)⟩
      -- Compute `favoriteIn P a (unmatchedItems st) hU` for every unmatched agent `a`!
      have hfav_domino : favoriteIn P (dominoAgent r (by omega)) (unmatchedItems st) hU =
          ag (r + 1) r (by omega) (by omega) (by omega) := by
        let a₀ := dominoAgent r (by omega)
        let bStar := ag (r + 1) r (by omega) (by omega) (by omega)
        have hbStar_mem : bStar ∈ unmatchedItems st :=
          (hunmatched_b bStar).2 (Or.inr ⟨r + 1, r, le_rfl, by omega, le_rfl, by omega, rfl⟩)
        have ha₀_blk : bostonBlock k a₀.val = r := by
          dsimp [a₀, dominoAgent]
          split_ifs with hr0
          · rw [hr0, bostonBlock_zero]
          · exact bostonBlock_of_mem (by omega) (by omega) (by omega)
        have hdist_star : abDist d a₀ bStar = (2 : ℝ) ^ r := by
          rw [lineMetric_abDist]
          have hb_ne : bStar.val ≠ 0 := by dsimp [bStar, ag, triStart]; omega
          have hb_blk : bostonBlock k bStar.val = r + 1 :=
            bostonBlock_of_mem (by omega) (by omega) (by omega)
          simp only [pos, posA, posB, ha₀_blk, hb_ne, ↓reduceIte, hb_blk]
          have hsub : (2 : ℝ) ^ r - (2 : ℝ) ^ (r + 1) = -((2 : ℝ) ^ r) := by rw [pow_succ]; ring
          rw [hsub, abs_neg, abs_of_nonneg (by positivity)]
        have hbest : ∀ b ∈ unmatchedItems st, b ≠ bStar →
            prefRank P a₀ bStar < prefRank P a₀ b := by
          intro b hb hne
          apply hrank_lt_of_key
          rcases (hunmatched_b b).1 hb with hb0 | ⟨t, j, htr, htk, hjr, hjt, hbeq⟩
          · by_cases hε0 : ε = 0
            · right
              refine ⟨?_, ?_⟩
              · rw [hdist_star, lineMetric_abDist]
                simp only [pos, posA, posB, ha₀_blk, hb0, ↓reduceIte, hε0, neg_zero, sub_zero]
                rw [abs_of_nonneg (by positivity)]
              · have hbStar_ne0 : bStar.val ≠ 0 := by dsimp [bStar, ag, triStart]; omega
                simp only [tieKey, hbStar_ne0, hb0, ↓reduceIte]
                exact bStar.isLt
            · left
              rw [hdist_star, lineMetric_abDist]
              simp only [pos, posA, posB, ha₀_blk, hb0, ↓reduceIte, sub_neg_eq_add]
              rw [abs_of_nonneg (by positivity)]
              have hεpos : 0 < ε := lt_of_le_of_ne hε (Ne.symm hε0)
              linarith
          · left
            have hb_ne0 : b.val ≠ 0 := by rw [hbeq]; unfold triStart; omega
            have hb_blk : bostonBlock k b.val = t := by
              rw [hbeq]; exact bostonBlock_of_mem (by omega) htk hjt
            have ht_gt : r + 1 < t := by
              by_contra hle_t
              have ht_eq : t = r + 1 := by omega
              have hj_eq : j = r := by omega
              exact hne (Fin.ext (by rw [hbeq, ht_eq, hj_eq]))
            rw [hdist_star, lineMetric_abDist]
            simp only [pos, posA, posB, ha₀_blk, hb_ne0, ↓reduceIte, hb_blk]
            have hpow : (2 : ℝ) ^ (r + 2) ≤ (2 : ℝ) ^ t :=
              pow_le_pow_right₀ (by norm_num) (by omega)
            have hdiff : (2 : ℝ) ^ r - (2 : ℝ) ^ t ≤ 0 := by
              have : (2 : ℝ) ^ r ≤ (2 : ℝ) ^ t := pow_le_pow_right₀ (by norm_num) (by omega)
              linarith
            rw [abs_of_nonpos hdiff]
            have h4 : (2 : ℝ) ^ (r + 2) = 4 * (2 : ℝ) ^ r := by rw [pow_succ, pow_succ]; ring
            have hp : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
            linarith
        by_contra hne
        have hmem := favoriteIn_mem P a₀ hU
        have hlt := hbest _ hmem hne
        have hle := favoriteIn_rank_le P a₀ hU hbStar_mem
        exact not_le_of_gt hlt hle
      have hfav_block : ∀ (t j : ℕ) (ht1 : 1 ≤ t) (htk : t < k) (hj : j < t)
          (htr : r + 1 ≤ t) (_hjr : r ≤ j),
          favoriteIn P (ag t j ht1 htk hj) (unmatchedItems st) hU =
            ag t r ht1 htk (by omega) := by
        intro t j ht1 htk hj htr hjr
        let a := ag t j ht1 htk hj
        let bStar := ag t r ht1 htk (by omega)
        have hbStar_mem : bStar ∈ unmatchedItems st :=
          (hunmatched_b bStar).2 (Or.inr ⟨t, r, htr, htk, le_rfl, by omega, rfl⟩)
        have ha_blk : bostonBlock k a.val = t := bostonBlock_of_mem ht1 htk hj
        have hbStar_ne0 : bStar.val ≠ 0 := by dsimp [bStar, ag, triStart]; omega
        have hbStar_blk : bostonBlock k bStar.val = t := bostonBlock_of_mem ht1 htk (by omega)
        have hdist_star : abDist d a bStar = 0 := by
          rw [lineMetric_abDist]
          simp [pos, posA, posB, ha_blk, hbStar_ne0, hbStar_blk]
        have hbest : ∀ b ∈ unmatchedItems st, b ≠ bStar →
            prefRank P a bStar < prefRank P a b := by
          intro b hb hne
          apply hrank_lt_of_key
          rcases (hunmatched_b b).1 hb with hb0 | ⟨t', j', ht'r, ht'k, hj'r, hj't, hbeq⟩
          · left
            rw [hdist_star, lineMetric_abDist]
            simp only [pos, posA, posB, ha_blk, hb0, ↓reduceIte, sub_neg_eq_add]
            rw [abs_of_nonneg (by positivity)]
            positivity
          · have hb_ne0 : b.val ≠ 0 := by rw [hbeq]; unfold triStart; omega
            have hb_blk : bostonBlock k b.val = t' := by
              rw [hbeq]; exact bostonBlock_of_mem (by omega) ht'k hj't
            by_cases htt' : t = t'
            · subst htt'
              right
              refine ⟨?_, ?_⟩
              · rw [hdist_star, lineMetric_abDist]
                simp [pos, posA, posB, ha_blk, hb_ne0, hb_blk]
              · simp only [tieKey, hbStar_ne0, hb_ne0, ↓reduceIte]
                have hj'_ne : j' ≠ r := fun h ↦ hne (Fin.ext (by dsimp [bStar, ag]; omega))
                dsimp [bStar, ag]
                omega
            · left
              rw [hdist_star, lineMetric_abDist]
              simp only [pos, posA, posB, ha_blk, hb_ne0, ↓reduceIte, hb_blk]
              have hne_pow : (2 : ℝ) ^ t ≠ (2 : ℝ) ^ t' := by
                intro hEq
                have hinj := StrictMono.injective (show StrictMono (fun m : ℕ ↦ (2 : ℝ) ^ m) from
                  fun _ _ h ↦ pow_lt_pow_right₀ (by norm_num) h)
                exact htt' (hinj hEq)
              exact abs_pos.2 (sub_ne_zero.2 hne_pow)
        by_contra hne
        have hmem := favoriteIn_mem P a hU
        have hlt := hbest _ hmem hne
        have hle := favoriteIn_rank_le P a hU hbStar_mem
        exact not_le_of_gt hlt hle
      -- Characterize `unmatchedAgents st`: `dominoAgent r` and `ag t j` (`r + 1 ≤ t < k`, `r ≤ j`).
      have hunmatched_a : ∀ a : Fin n, a ∈ unmatchedAgents st ↔
          a = dominoAgent r (by omega) ∨
            ∃ t j, ∃ (ht1 : 1 ≤ t) (htk : t < k) (hj : j < t),
              r + 1 ≤ t ∧ r ≤ j ∧ a = ag t j ht1 htk hj := by
        intro a
        simp only [unmatchedAgents, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases bostonIndex_unique a.isLt with ha0 | ⟨t, j, ht1, htk, hj, haeq⟩
        · have ha' : a = ⟨0, by unfold n bostonSize; omega⟩ := Fin.ext ha0
          rw [ha', hst_zero]
          by_cases hr0 : r = 0
          · subst hr0
            simp [dominoAgent]
          · have hpos : 0 < r := by omega
            simp only [hpos, ↓reduceIte, reduceCtorEq, false_iff]
            push Not
            refine ⟨?_, ?_⟩
            · intro hEq
              have hv := congrArg Fin.val hEq
              dsimp [dominoAgent] at hv
              simp only [hr0, ↓reduceDIte, ag, triStart] at hv
              omega
            · intro t j ht1 htk hj _ _ hEq
              have hv := congrArg Fin.val hEq
              dsimp [ag, triStart] at hv
              omega
        · have ha' : a = ag t j ht1 htk hj := Fin.ext haeq
          rw [ha', hst_ag t j ht1 htk hj]
          by_cases hjt : j + 1 < t
          · simp only [hjt, ↓reduceIte]
            by_cases hjr : j < r
            · simp only [hjr, ↓reduceIte, reduceCtorEq, false_iff]
              push Not
              refine ⟨?_, ?_⟩
              · intro hEq
                have hv := congrArg Fin.val hEq
                dsimp [dominoAgent] at hv
                split_ifs at hv with hr0
                · dsimp [ag, triStart] at hv; omega
                · have hbl : t = r := by
                    have h1 := bostonBlock_of_mem ht1 htk hj
                    have h2 := bostonBlock_of_mem (k := k) (by omega : 1 ≤ r) (by omega)
                      (by omega : r - 1 < r)
                    dsimp [ag] at hv; rw [hv] at h1; omega
                  rcases hbl with rfl
                  dsimp [ag] at hv; omega
              · intro t' j' ht1' htk' hj' _ hjr' hEq
                have hv := congrArg Fin.val hEq
                dsimp [ag] at hv
                have hbl : t = t' := by
                  have h1 := bostonBlock_of_mem ht1 htk hj
                  have h2 := bostonBlock_of_mem ht1' htk' hj'
                  rw [hv] at h1; omega
                rcases hbl with rfl; omega
            · simp only [hjr, ↓reduceIte, true_iff]
              exact Or.inr ⟨t, j, ht1, htk, hj, by omega, by omega, rfl⟩
          · simp only [hjt, ↓reduceIte]
            by_cases htr : t < r
            · simp only [htr, ↓reduceDIte, reduceCtorEq, false_iff]
              push Not
              refine ⟨?_, ?_⟩
              · intro hEq
                have hv := congrArg Fin.val hEq
                dsimp [dominoAgent] at hv
                split_ifs at hv with hr0
                · dsimp [ag, triStart] at hv; omega
                · have hbl : t = r := by
                    have h1 := bostonBlock_of_mem ht1 htk hj
                    have h2 := bostonBlock_of_mem (k := k) (by omega : 1 ≤ r) (by omega)
                      (by omega : r - 1 < r)
                    dsimp [ag] at hv; rw [hv] at h1; omega
                  omega
              · intro t' j' ht1' htk' hj' ht'r _ hEq
                have hv := congrArg Fin.val hEq
                dsimp [ag] at hv
                have hbl : t = t' := by
                  have h1 := bostonBlock_of_mem ht1 htk hj
                  have h2 := bostonBlock_of_mem ht1' htk' hj'
                  rw [hv] at h1; omega
                omega
            · simp only [htr, ↓reduceDIte, true_iff]
              by_cases hteq : t = r
              · left
                apply Fin.ext
                dsimp [dominoAgent]
                have hr0 : r ≠ 0 := by omega
                simp only [hr0, ↓reduceDIte, ag]
                rw [hteq]
                congr 1; omega
              · right
                exact ⟨t, j, ht1, htk, hj, by omega, by omega, rfl⟩
      -- Now evaluate `bostonStep (Equiv.refl (Fin n)) P st a` for every agent `a`!
      change bostonStep (Equiv.refl (Fin n)) P st = expectedState (r + 1) hr
      funext a
      classical
      unfold bostonStep
      simp only [hU, ↓reduceDIte]
      rcases bostonIndex_unique a.isLt with ha0 | ⟨t, j, ht1, htk, hj, haeq⟩
      · have ha' : a = ⟨0, by unfold n bostonSize; omega⟩ := Fin.ext ha0
        rw [ha', hst_zero]
        simp only [expectedState, ↓reduceDIte, Nat.zero_lt_succ, ↓reduceIte]
        by_cases hr0 : r = 0
        · subst hr0
          simp only [lt_irrefl, ↓reduceIte]
          have ha_dom :
              (⟨0, by unfold n bostonSize; omega⟩ : Fin n) = dominoAgent 0 (by omega) := by
            simp [dominoAgent]
          rw [ha_dom, hfav_domino]
          have hwin : ∀ a' ∈ unmatchedAgents st,
              favoriteIn P a' (unmatchedItems st) hU =
                ag 1 0 le_rfl (by omega) (by omega) →
              (Equiv.refl (Fin n)).symm (dominoAgent 0 (by omega)) ≤
                (Equiv.refl (Fin n)).symm a' := by
            intro a' _ _
            change (dominoAgent 0 (by omega)).val ≤ a'.val
            simp [dominoAgent]
          split_ifs with hcond
          · rfl
          · exact absurd hwin hcond
        · have hpos : 0 < r := by omega
          simp [hpos]
      · have ha' : a = ag t j ht1 htk hj := Fin.ext haeq
        have hblk : bostonBlock k (ag t j ht1 htk hj).val = t := bostonBlock_of_mem ht1 htk hj
        have hne0 : (ag t j ht1 htk hj).val ≠ 0 := by dsimp [ag, triStart]; omega
        have hj_sub : (ag t j ht1 htk hj).val - triStart t = j := by dsimp [ag]; omega
        rw [ha', hst_ag t j ht1 htk hj]
        dsimp only [expectedState]
        simp only [hne0, ↓reduceDIte, hblk, hj_sub, ht1, htk, hj, and_self]
        by_cases hjt : j + 1 < t
        · simp only [hjt, ↓reduceIte]
          by_cases hjr : j < r
          · have hjr1 : j < r + 1 := by omega
            simp [hjr, hjr1]
          · simp only [hjr, ↓reduceIte]
            rw [hfav_block t j ht1 htk hj (by omega) (by omega)]
            by_cases hjeq : j = r
            · have hjr1 : j < r + 1 := by omega
              simp only [hjr1, ↓reduceIte]
              have hwin : ∀ a' ∈ unmatchedAgents st,
                  favoriteIn P a' (unmatchedItems st) hU = ag t r ht1 htk (by omega) →
                  (Equiv.refl (Fin n)).symm (ag t j ht1 htk hj) ≤
                    (Equiv.refl (Fin n)).symm a' := by
                intro a' ha' hprop
                rcases (hunmatched_a a').1 ha' with rfl | ⟨t', j', ht1', htk', hj', ht'r, hj'r, rfl⟩
                · rw [hfav_domino] at hprop
                  have hv := congrArg Fin.val hprop
                  dsimp [ag] at hv
                  have hbl : r + 1 = t := by
                    have h1 := bostonBlock_of_mem (k := k) (by omega : 1 ≤ r + 1) (by omega)
                      (by omega : r < r + 1)
                    have h2 := bostonBlock_of_mem ht1 htk (by omega : r < t)
                    rw [hv] at h1; omega
                  omega
                · rw [hfav_block t' j' ht1' htk' hj' ht'r hj'r] at hprop
                  have hv := congrArg Fin.val hprop
                  dsimp [ag] at hv
                  have hbl : t' = t := by
                    have h1 := bostonBlock_of_mem ht1' htk' (by omega : r < t')
                    have h2 := bostonBlock_of_mem ht1 htk (by omega : r < t)
                    rw [hv] at h1; omega
                  rcases hbl with rfl
                  change triStart t' + j ≤ triStart t' + j'
                  omega
              split_ifs with hcond
              · apply congrArg some
                apply Fin.ext
                dsimp only [ag]
                omega
              · exact absurd hwin hcond
            · have hjr1 : ¬ (j < r + 1) := by omega
              simp only [hjr1, ↓reduceIte]
              have hlose : ¬ (∀ a' ∈ unmatchedAgents st,
                  favoriteIn P a' (unmatchedItems st) hU = ag t r ht1 htk (by omega) →
                  (Equiv.refl (Fin n)).symm (ag t j ht1 htk hj) ≤
                    (Equiv.refl (Fin n)).symm a') := by
                intro hall
                have hr_mem : ag t r ht1 htk (by omega) ∈ unmatchedAgents st :=
                  (hunmatched_a _).2 (Or.inr ⟨t, r, ht1, htk, by omega, by omega, le_rfl, rfl⟩)
                have hle := hall (ag t r ht1 htk (by omega)) hr_mem
                  (hfav_block t r ht1 htk (by omega) (by omega) le_rfl)
                change triStart t + j ≤ triStart t + r at hle
                omega
              split_ifs with hcond
              · exact absurd hcond hlose
              · rfl
        · simp only [hjt, ↓reduceIte]
          by_cases htr : t < r
          · have htr1 : t < r + 1 := by omega
            simp [htr, htr1]
          · simp only [htr, ↓reduceDIte]
            by_cases hteq : t = r
            · have htr1 : t < r + 1 := by omega
              simp only [htr1, ↓reduceDIte]
              have ha_dom : ag t j ht1 htk hj = dominoAgent r (by omega) := by
                apply Fin.ext
                dsimp [dominoAgent]
                have hr0 : r ≠ 0 := by omega
                simp only [hr0, ↓reduceDIte, ag]
                rw [hteq]; congr 1; omega
              have hfav_eq : favoriteIn P (ag t j ht1 htk hj) (unmatchedItems st) hU =
                  ag (r + 1) r (by omega) (by omega) (by omega) := by
                rw [ha_dom, hfav_domino]
              rw [hfav_eq]
              have hwin : ∀ a' ∈ unmatchedAgents st,
                  favoriteIn P a' (unmatchedItems st) hU =
                    ag (r + 1) r (by omega) (by omega) (by omega) →
                  (Equiv.refl (Fin n)).symm (ag t j ht1 htk hj) ≤
                    (Equiv.refl (Fin n)).symm a' := by
                rw [ha_dom]
                intro a' ha' hprop
                rcases (hunmatched_a a').1 ha' with rfl | ⟨t', j', ht1', htk', hj', ht'r, hj'r, rfl⟩
                · exact le_rfl
                · rw [hfav_block t' j' ht1' htk' hj' ht'r hj'r] at hprop
                  have hdom_le : (dominoAgent r (by omega)).val < triStart (r + 1) := by
                    dsimp [dominoAgent]
                    split_ifs with hr0
                    · subst hr0; unfold triStart; norm_num
                    · dsimp [ag]
                      rw [triStart_succ (by omega : 1 ≤ r)]
                      omega
                  have ha'_ge : triStart (r + 1) ≤ (ag t' j' ht1' htk' hj').val := by
                    dsimp [ag]
                    have := triStart_mono (by omega : 1 ≤ r + 1) ht'r
                    omega
                  change (dominoAgent r (by omega)).val ≤ (ag t' j' ht1' htk' hj').val
                  omega
              split_ifs with hcond
              · apply congrArg some
                apply Fin.ext
                dsimp only [ag]
                congr 1
                · congr 1
                  omega
                · omega
              · exact absurd hwin hcond
            · have htr1 : ¬ (t < r + 1) := by omega
              simp only [htr1, ↓reduceDIte]
              rw [hfav_block t j ht1 htk hj (by omega) (by omega)]
              by_cases hteq1 : t = r + 1
              · have hlose : ¬ (∀ a' ∈ unmatchedAgents st,
                    favoriteIn P a' (unmatchedItems st) hU = ag t r ht1 htk (by omega) →
                    (Equiv.refl (Fin n)).symm (ag t j ht1 htk hj) ≤
                      (Equiv.refl (Fin n)).symm a') := by
                  intro hall
                  have hrk : r < k := by omega
                  have hdom_mem : dominoAgent r hrk ∈ unmatchedAgents st :=
                    (hunmatched_a _).2 (Or.inl rfl)
                  have hfav_eq : favoriteIn P (dominoAgent r hrk) (unmatchedItems st) hU =
                      ag t r ht1 htk (by omega) := by
                    rw [hfav_domino]; exact Fin.ext (by dsimp [ag]; rw [hteq1])
                  have hle := hall (dominoAgent r hrk) hdom_mem hfav_eq
                  have hle' : triStart t + j ≤ (dominoAgent r hrk).val := hle
                  have hdom_lt : (dominoAgent r hrk).val < triStart (r + 1) := by
                    dsimp [dominoAgent]
                    split_ifs with hr0
                    · subst hr0; unfold triStart; norm_num
                    · dsimp [ag]; rw [triStart_succ (by omega : 1 ≤ r)]; omega
                  rw [hteq1] at hle'
                  omega
                split_ifs with hcond
                · exact absurd hcond hlose
                · rfl
              · have hlose : ¬ (∀ a' ∈ unmatchedAgents st,
                    favoriteIn P a' (unmatchedItems st) hU = ag t r ht1 htk (by omega) →
                    (Equiv.refl (Fin n)).symm (ag t j ht1 htk hj) ≤
                      (Equiv.refl (Fin n)).symm a') := by
                  intro hall
                  have hr_mem : ag t r ht1 htk (by omega) ∈ unmatchedAgents st :=
                    (hunmatched_a _).2 (Or.inr ⟨t, r, ht1, htk, by omega, by omega, le_rfl, rfl⟩)
                  have hle := hall (ag t r ht1 htk (by omega)) hr_mem
                    (hfav_block t r ht1 htk (by omega) (by omega) le_rfl)
                  change triStart t + j ≤ triStart t + r at hle
                  omega
                split_ifs with hcond
                · exact absurd hcond hlose
                · rfl
  -- Now after `k - 1` rounds, every agent except `dominoAgent (k - 1)` is matched!
  have hkm1_le_n : k - 1 ≤ n := by
    have htri : k ≤ bostonSize k := by
      unfold bostonSize
      have : 2 * (k - 1) ≤ k * (k - 1) := Nat.mul_le_mul_right (k - 1) hk
      omega
    exact le_trans (Nat.sub_le k 1) htri
  let M : Matching n := bostonMechanism (Equiv.refl (Fin n)) P
  have hM_of_some : ∀ a b : Fin n,
      bostonRun (Equiv.refl (Fin n)) P (k - 1) a = some b → M a = b := by
    intro a b h
    have hn_eq := bostonRun_eq_of_le (Equiv.refl (Fin n)) P hkm1_le_n h
    change (bostonRun (Equiv.refl (Fin n)) P n a).get _ = b
    simp [hn_eq]
  have hM_zero : M ⟨0, by unfold n bostonSize; omega⟩ = ag 1 0 le_rfl (by omega) (by omega) := by
    apply hM_of_some
    rw [hrun_eq (k - 1) le_rfl]
    simp [expectedState, show 0 < k - 1 by omega]
  have hM_ag : ∀ (t j : ℕ) (ht1 : 1 ≤ t) (htk : t < k) (hj : j < t),
      (j + 1 < t → M (ag t j ht1 htk hj) = ag t j ht1 htk hj) ∧
      (j + 1 = t → (hlt : t < k - 1) →
        M (ag t j ht1 htk hj) = ag (t + 1) t (by omega) (by omega) (by omega)) := by
    intro t j ht1 htk hj
    have hblk : bostonBlock k (ag t j ht1 htk hj).val = t := bostonBlock_of_mem ht1 htk hj
    have hne0 : (ag t j ht1 htk hj).val ≠ 0 := by dsimp [ag, triStart]; omega
    have hjsub : (ag t j ht1 htk hj).val - triStart t = j := by dsimp [ag]; omega
    constructor
    · intro hlt
      apply hM_of_some
      rw [hrun_eq (k - 1) le_rfl]
      have hjk : j < k - 1 := by omega
      dsimp only [expectedState]
      simp only [hne0, ↓reduceDIte, hblk, hjsub, ht1, htk, hj, and_self, hlt, hjk, ↓reduceIte]
    · intro hEq hlt
      apply hM_of_some
      rw [hrun_eq (k - 1) le_rfl]
      have hnot : ¬ (j + 1 < t) := by omega
      dsimp only [expectedState]
      simp only [hne0, ↓reduceDIte, hblk, hjsub, ht1, htk, hj, and_self, hnot, ↓reduceIte, hlt]
  let lastDom : Fin n := ag (k - 1) (k - 2) (by omega) (by omega) (by omega)
  have hM_last : M lastDom = ⟨0, by unfold n bostonSize; omega⟩ := by
    -- Every other agent `a ≠ lastDom` maps to a nonzero item, so by surjectivity `M lastDom = 0`!
    by_contra hne
    let a₀ := M.symm ⟨0, by unfold n bostonSize; omega⟩
    have hMa₀ : M a₀ = ⟨0, by unfold n bostonSize; omega⟩ := by simp [a₀]
    have ha₀_ne : a₀ ≠ lastDom := fun h ↦ hne (h ▸ hMa₀)
    rcases bostonIndex_unique a₀.isLt with ha0 | ⟨t, j, ht1, htk, hj, haeq⟩
    · have : a₀ = ⟨0, by unfold n bostonSize; omega⟩ := Fin.ext ha0
      rw [this, hM_zero] at hMa₀
      have hv := congrArg Fin.val hMa₀; dsimp [ag, triStart] at hv; omega
    · have ha' : a₀ = ag t j ht1 htk hj := Fin.ext haeq
      by_cases hjt : j + 1 < t
      · rw [ha', (hM_ag t j ht1 htk hj).1 hjt] at hMa₀
        have hv := congrArg Fin.val hMa₀; dsimp [ag, triStart] at hv; omega
      · by_cases hlt : t < k - 1
        · rw [ha', (hM_ag t j ht1 htk hj).2 (by omega) hlt] at hMa₀
          have hv := congrArg Fin.val hMa₀; dsimp [ag, triStart] at hv; omega
        · apply ha₀_ne
          apply Fin.ext
          dsimp [lastDom, ag]
          rw [haeq]
          have ht_eq : t = k - 1 := by omega
          have hj_eq : j = k - 2 := by omega
          rw [ht_eq, hj_eq]
  refine ⟨P, d, hcon, ?_, ?_⟩
  · -- Prove `optCost d = 1 + ε`.
    apply le_antisymm
    · refine le_trans (optCost_le d (Equiv.refl (Fin n))) ?_
      rw [matchingCost_eq, Finset.sum_eq_single (⟨0, by unfold n bostonSize; omega⟩ : Fin n)]
      · rw [lineMetric_abDist]
        simp only [Equiv.refl_apply, pos, posA, posB, bostonBlock_zero, pow_zero, ↓reduceIte,
          sub_neg_eq_add]
        rw [abs_of_nonneg (by positivity)]
      · intro a _ ha0
        have ha_ne : a.val ≠ 0 := fun h ↦ ha0 (Fin.ext h)
        rw [lineMetric_abDist]
        simp [Equiv.refl_apply, pos, posA, posB, ha_ne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · refine le_optCost d fun M' ↦ ?_
      let b0 : Fin n := ⟨0, by unfold n bostonSize; omega⟩
      let a₀ := M'.symm b0
      have hcost0 : abDist d a₀ (M' a₀) = (2 : ℝ) ^ (bostonBlock k a₀.val) + ε := by
        have hM' : M' a₀ = b0 := by simp [a₀]
        rw [hM', lineMetric_abDist]
        simp only [pos, posA, posB, b0, ↓reduceIte, sub_neg_eq_add]
        rw [abs_of_nonneg (by positivity)]
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (bostonBlock k a₀.val) := one_le_pow₀ (by norm_num)
      rw [matchingCost_eq]
      calc
        1 + ε ≤ (2 : ℝ) ^ (bostonBlock k a₀.val) + ε := by linarith
        _ = abDist d a₀ (M' a₀) := hcost0.symm
        _ ≤ ∑ a : Fin n, abDist d a (M' a) :=
              Finset.single_le_sum (f := fun a ↦ abDist d a (M' a))
                (fun a _ ↦ abDist_nonneg _ a (M' a)) (Finset.mem_univ a₀)
  · -- Prove `matchingCost d M = 2^k - 1 + ε`.
    change matchingCost d M = (2 : ℝ) ^ k - 1 + ε
    rw [matchingCost_eq]
    let domSet : Finset (Fin n) :=
      (Finset.univ : Finset (Fin k)).image fun s ↦ dominoAgent s.val s.isLt
    have hdom_inj : Function.Injective (fun s : Fin k ↦ dominoAgent s.val s.isLt) := by
      intro s₁ s₂ heq
      have hblk : ∀ s : Fin k, bostonBlock k (dominoAgent s.val s.isLt).val = s.val := by
        intro s
        dsimp [dominoAgent]
        split_ifs with hs0
        · rw [hs0, bostonBlock_zero]
        · exact bostonBlock_of_mem (by omega) s.isLt (by omega)
      have := congrArg (fun x : Fin n ↦ bostonBlock k x.val) heq
      rw [hblk s₁, hblk s₂] at this
      exact Fin.ext this
    have hsplit : ∑ a : Fin n, abDist d a (M a) =
        ∑ a ∈ domSet, abDist d a (M a) + ∑ a ∈ domSetᶜ, abDist d a (M a) :=
      (Finset.sum_add_sum_compl domSet _).symm
    have hcompl_zero : ∑ a ∈ domSetᶜ, abDist d a (M a) = 0 := by
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      rw [Finset.mem_compl] at ha
      rcases bostonIndex_unique a.isLt with ha0 | ⟨t, j, ht1, htk, hj, haeq⟩
      · exfalso
        apply ha
        exact Finset.mem_image.2 ⟨⟨0, by omega⟩, Finset.mem_univ _,
          Fin.ext (by simp [dominoAgent, ha0])⟩
      · have hjt : j + 1 < t := by
          by_contra hge
          apply ha
          refine Finset.mem_image.2 ⟨⟨t, htk⟩, Finset.mem_univ _, ?_⟩
          apply Fin.ext
          dsimp [dominoAgent]
          have ht0 : t ≠ 0 := by omega
          simp only [ht0, ↓reduceDIte, ag]
          rw [haeq]; congr 1; omega
        have ha' : a = ag t j ht1 htk hj := Fin.ext haeq
        rw [ha', (hM_ag t j ht1 htk hj).1 hjt, lineMetric_abDist]
        have hne0 : (ag t j ht1 htk hj).val ≠ 0 := by dsimp [ag, triStart]; omega
        simp [pos, posA, posB, hne0]
    have hdom_sum : ∑ a ∈ domSet, abDist d a (M a) = (2 : ℝ) ^ k - 1 + ε := by
      rw [Finset.sum_image (fun s₁ _ s₂ _ h ↦ hdom_inj h)]
      have hterm : ∀ s : Fin k,
          abDist d (dominoAgent s.val s.isLt) (M (dominoAgent s.val s.isLt)) =
            (2 : ℝ) ^ s.val + if s.val + 1 < k then 0 else ε := by
        intro s
        by_cases hs0 : s.val = 0
        · have hdom0 : dominoAgent s.val s.isLt = ⟨0, by unfold n bostonSize; omega⟩ := by
            apply Fin.ext; simp [dominoAgent, hs0]
          have h1k : 0 + 1 < k := by omega
          rw [hdom0, hM_zero, lineMetric_abDist]
          have hb_ne0 : (ag 1 0 le_rfl (by omega) (by omega)).val ≠ 0 := by
            dsimp [ag, triStart]; omega
          have hb_blk := bostonBlock_of_mem (k := k) (t := 1) (j := 0) le_rfl (by omega) (by omega)
          change |(2 : ℝ) ^ bostonBlock k 0 -
              (if (ag 1 0 le_rfl (by omega) (by omega)).val = 0 then -ε
               else (2 : ℝ) ^ bostonBlock k (ag 1 0 le_rfl (by omega) (by omega)).val)| =
            (2 : ℝ) ^ s.val + if s.val + 1 < k then 0 else ε
          simp only [bostonBlock_zero, hb_ne0, hs0, h1k, ↓reduceIte, pow_zero, add_zero]
          dsimp only [ag]
          rw [hb_blk]
          norm_num
        · by_cases hslt : s.val + 1 < k
          · have hdom_s : dominoAgent s.val s.isLt =
                ag s.val (s.val - 1) (by omega) s.isLt (by omega) := by
              simp [dominoAgent, hs0]
            rw [hdom_s, (hM_ag s.val (s.val - 1) (by omega) s.isLt (by omega)).2 (by omega)
              (by omega), lineMetric_abDist]
            have ha_blk := bostonBlock_of_mem (k := k) (by omega : 1 ≤ s.val) s.isLt
              (by omega : s.val - 1 < s.val)
            have hb_ne0 : (ag (s.val + 1) s.val (by omega) (by omega) (by omega)).val ≠ 0 := by
              dsimp [ag, triStart]; omega
            have hb_blk := bostonBlock_of_mem (k := k) (by omega : 1 ≤ s.val + 1) (by omega)
              (by omega : s.val < s.val + 1)
            dsimp only [pos, posA, posB]
            simp only [hb_ne0, hslt, ↓reduceIte, add_zero]
            dsimp only [ag]
            rw [ha_blk, hb_blk]
            have hsub : (2 : ℝ) ^ s.val - (2 : ℝ) ^ (s.val + 1) = -((2 : ℝ) ^ s.val) := by
              rw [pow_succ]; ring
            rw [hsub, abs_neg, abs_of_nonneg (by positivity)]
          · have hseq : s.val = k - 1 := by omega
            have hdom_last : dominoAgent s.val s.isLt = lastDom := by
              apply Fin.ext
              dsimp [dominoAgent, lastDom]
              simp only [hs0, ↓reduceDIte, ag]
              rw [hseq]
              congr 1
            rw [hdom_last, hM_last, lineMetric_abDist]
            have ha_blk := bostonBlock_of_mem (k := k) (by omega : 1 ≤ k - 1) (by omega)
              (by omega : k - 2 < k - 1)
            have hnot : ¬ (k - 1 + 1 < k) := by omega
            change |(2 : ℝ) ^ bostonBlock k lastDom.val -
                (if (0 : ℕ) = 0 then -ε else (2 : ℝ) ^ bostonBlock k 0)| =
              (2 : ℝ) ^ s.val + if s.val + 1 < k then 0 else ε
            simp only [hseq, hnot, ↓reduceIte, sub_neg_eq_add]
            dsimp only [lastDom, ag]
            rw [ha_blk, abs_of_nonneg (by positivity)]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, sum_pow_two_fin k]
      have hsum_eps : ∑ s : Fin k, (if s.val + 1 < k then (0 : ℝ) else ε) = ε := by
        rw [Finset.sum_eq_single (⟨k - 1, by omega⟩ : Fin k)]
        · have hnot : ¬ ((k - 1) + 1 < k) := by omega
          simp [hnot]
        · intro s _ hne
          have hlt : s.val + 1 < k := by
            have : s.val ≠ k - 1 := fun h ↦ hne (Fin.ext h)
            omega
          simp [hlt]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum_eps]
    rw [hsplit, hcompl_zero, add_zero, hdom_sum]

/-- Appendix A (`app:bos`, `main.tex:670-682`): the Boston mechanism with fixed priority order has
worst-case distortion at least `2^k - 1` on `n = 1 + k(k - 1)/2` agents (`2^{Ω(√n)}`). -/
theorem bostonMechanism_distortion_lower_bound {k : ℕ} (hk : 2 ≤ k) :
    let n := bostonSize k
    ∃ (P : Profile n) (d : PseudoMetricSpace (Fin n ⊕ Fin n)),
      ConsistentMetric P d ∧ optCost d = 1 ∧
      ((2 : ℝ) ^ k - 1) * optCost d ≤
        matchingCost d (bostonMechanism (Equiv.refl (Fin n)) P) := by
  obtain ⟨P, d, hcon, hopt, hcost⟩ := bostonMechanism_distortion_eps hk (le_refl (0 : ℝ))
  refine ⟨P, d, hcon, by linarith, ?_⟩
  rw [hopt, hcost]
  ring_nf
  exact le_rfl

end Papers.arxiv_2305_12119

end
