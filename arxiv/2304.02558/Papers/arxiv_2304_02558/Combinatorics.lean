module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Csáji, "A Simple 1.5-Approximation
   Algorithm for a Wide Range of Max-SMTI Problems", arXiv:2304.02558,
   https://arxiv.org/abs/2304.02558. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_02558.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Combinatorial Alternating-Chain and Charging Lemmas

This module provides two reusable finite-combinatorics lemmas shared across the proofs in
Sections 3 and 4 of `arXiv:2304.02558`:

## Main results

- `card_le_of_alternating_chain`: an abstract alternating-chain cardinality inequality for two
  partial injections `F : A → Option B` and `G : B → Option A`, used to prove criticality of the
  algorithm's output in Section 3.1 (Claim 1), Section 3.2 (Claim 4), and Section 4.3 (Claim 7).
- `two_mul_card_le_three_mul_of_no_three_edge_component`: a direct double-counting charging proof
  that two matchings `M, N` in a bipartite multigraph satisfy `2 * N.card ≤ 3 * M.card` whenever
  `M` has no isolated single-edge `N`-component and no isolated 3-edge `N-M-N` path component,
  used in Section 3.1 (Claim 3) and Section 3.2 (Claim 6).
-/

public section

namespace Papers.arxiv_2304_02558

open scoped BigOperators

/-! ### 1. Abstract Alternating-Chain Cardinality Lemma -/

section AlternatingChain

variable {α β : Type*}

/-- Follow alternating partial maps `F : α → Option β` and `G : β → Option α` starting from `a₀`,
returning the `k`-th reached pair `(a_k, b_k)` if the chain runs for at least `k` steps. -/
private def followChain (F : α → Option β) (G : β → Option α) (a₀ : α) : ℕ → Option (α × β)
  | 0 => (F a₀).map fun b ↦ (a₀, b)
  | k + 1 =>
    match followChain F G a₀ k with
    | none => none
    | some (_, b) =>
      match G b with
      | none => none
      | some a' => (F a').map fun b' ↦ (a', b')

private lemma followChain_zero_eq_some_iff (F : α → Option β) (G : β → Option α)
    (a₀ : α) (p : α × β) :
    followChain F G a₀ 0 = some p ↔ p.1 = a₀ ∧ F a₀ = some p.2 := by
  simp only [followChain, Option.map_eq_some_iff]
  constructor
  · rintro ⟨b, hF, rfl⟩; exact ⟨rfl, hF⟩
  · rintro ⟨h1, h2⟩; exact ⟨p.2, h2, Prod.ext h1.symm rfl⟩

private lemma followChain_succ_eq_some_iff (F : α → Option β) (G : β → Option α)
    (a₀ : α) (k : ℕ) (p : α × β) :
    followChain F G a₀ (k + 1) = some p ↔
      ∃ prev : α × β, followChain F G a₀ k = some prev ∧
        G prev.2 = some p.1 ∧ F p.1 = some p.2 := by
  simp only [followChain]
  cases hprev : followChain F G a₀ k with
  | none => simp
  | some prev =>
    rcases prev with ⟨a, b⟩
    dsimp only
    cases hG : G b with
    | none => simp [hG]
    | some a' =>
      simp only [Option.map_eq_some_iff, Option.some.injEq]
      constructor
      · rintro ⟨b', hF, rfl⟩; exact ⟨(a, b), rfl, hG, hF⟩
      · rintro ⟨_, h1, h2, h3⟩
        rcases h1 with rfl
        have ha' : a' = p.1 := Option.some.inj (hG.symm.trans h2)
        exact ⟨p.2, ha' ▸ h3, Prod.ext ha' rfl⟩

/-- If two partial injections `F : α → Option β` and `G : β → Option α` preserve subsets
`A ⊆ α` and `B ⊆ β`, and every alternating chain starting at `a₀ ∈ A` outside the image of `G`
continues along `F` while maintaining an invariant `P k b`, then `A.card ≤ B.card`. -/
theorem card_le_of_alternating_chain
    {A : Finset α} {B : Finset β}
    (F : α → Option β) (G : β → Option α)
    (hFinj : ∀ {a₁ a₂ b}, F a₁ = some b → F a₂ = some b → a₁ = a₂)
    (hGinj : ∀ {b₁ b₂ a}, G b₁ = some a → G b₂ = some a → b₁ = b₂)
    (hGmem : ∀ {b a}, G b = some a → (b ∈ B ↔ a ∈ A))
    (P : ℕ → β → Prop)
    (hbase : ∀ a ∈ A, (∀ b ∈ B, G b ≠ some a) → ∃ b ∈ B, F a = some b ∧ P 0 b)
    (hstep : ∀ k < B.card, ∀ b ∈ B, ∀ a ∈ A, P k b → G b = some a →
      ∃ b' ∈ B, F a = some b' ∧ P (k + 1) b') :
    A.card ≤ B.card := by
  classical
  -- Partition `A` into roots (outside `im G`) and non-roots (in `im G`),
  -- and `B` into sinks (`G b = none`) and non-sinks (`G b = some a`).
  let A_img : Finset α := A.filter fun a ↦ ∃ b ∈ B, G b = some a
  let A_root : Finset α := A.filter fun a ↦ ∀ b ∈ B, G b ≠ some a
  let B_dom : Finset β := B.filter fun b ↦ (G b).isSome
  let B_sink : Finset β := B.filter fun b ↦ G b = none
  have hA_split : A.card = A_img.card + A_root.card := by
    have h := Finset.card_filter_add_card_filter_not (s := A)
      (p := fun a ↦ ∃ b ∈ B, G b = some a)
    have heq : A.filter (fun a ↦ ¬ ∃ b ∈ B, G b = some a) = A_root := by
      ext a
      simp only [Finset.mem_filter, A_root, not_exists, not_and]
    rw [heq] at h
    exact h.symm
  have hB_split : B.card = B_dom.card + B_sink.card := by
    have h := Finset.card_filter_add_card_filter_not (s := B)
      (p := fun b ↦ (G b).isSome)
    have heq : B.filter (fun b ↦ ¬ (G b).isSome) = B_sink := by
      ext b
      simp only [Finset.mem_filter, B_sink, Option.not_isSome_iff_eq_none]
    rw [heq] at h
    exact h.symm
  -- Step 1: `A_img.card = B_dom.card` via `G`.
  have hdom_eq : A_img.card = B_dom.card := by
    symm
    refine Finset.card_bij'
      (fun b hb ↦ (G b).get (Finset.mem_filter.mp hb).2)
      (fun a ha ↦ (Finset.mem_filter.mp ha).2.choose) ?_ ?_ ?_ ?_
    · intro b hb
      have hb' := Finset.mem_filter.mp hb
      set a := (G b).get hb'.2
      have hGb : G b = some a := (Option.some_get hb'.2).symm
      exact Finset.mem_filter.mpr ⟨(hGmem hGb).mp hb'.1, b, hb'.1, hGb⟩
    · intro a ha
      have ha' := Finset.mem_filter.mp ha
      have hspec := ha'.2.choose_spec
      exact Finset.mem_filter.mpr ⟨hspec.1, by simp [hspec.2]⟩
    · intro b hb
      have hb' := Finset.mem_filter.mp hb
      set a := (G b).get hb'.2
      have hGb : G b = some a := (Option.some_get hb'.2).symm
      have ha_img : a ∈ A_img := Finset.mem_filter.mpr ⟨(hGmem hGb).mp hb'.1, b, hb'.1, hGb⟩
      have hspec := (Finset.mem_filter.mp ha_img).2.choose_spec
      exact hGinj hspec.2 hGb
    · intro a ha
      have ha' := Finset.mem_filter.mp ha
      have hspec := ha'.2.choose_spec
      simp [hspec.2]
  -- Step 2: Every root `a₀ ∈ A_root` reaches a unique sink `b ∈ B_sink` via an injective map.
  have hchain_bdd : ∀ a₀ ∈ A_root, ∀ k ≤ B.card, ∀ p, followChain F G a₀ k = some p →
      p.1 ∈ A ∧ p.2 ∈ B ∧ F p.1 = some p.2 ∧ P k p.2 := by
    intro a₀ ha₀ k
    induction k with
    | zero =>
      intro _ p hp
      obtain ⟨hp1, hFa₀⟩ := (followChain_zero_eq_some_iff F G a₀ p).mp hp
      have ha₀' := Finset.mem_filter.mp ha₀
      obtain ⟨b₀, hb₀B, hFb₀, hP₀⟩ := hbase a₀ ha₀'.1 ha₀'.2
      have hbb₀ : p.2 = b₀ := Option.some.inj (hFa₀.symm.trans hFb₀)
      rw [hp1, hbb₀]
      exact ⟨ha₀'.1, hb₀B, hFb₀, hP₀⟩
    | succ k ih =>
      intro hk p hp
      obtain ⟨prev, hprev, hG, hFp⟩ := (followChain_succ_eq_some_iff F G a₀ k p).mp hp
      have hprev_props := ih (Nat.le_of_succ_le hk) prev hprev
      have ha'A : p.1 ∈ A := (hGmem hG).mp hprev_props.2.1
      obtain ⟨b'', hb''B, hFb'', hP'⟩ :=
        hstep k (Nat.lt_of_succ_le hk) prev.2 hprev_props.2.1 p.1 ha'A hprev_props.2.2.2 hG
      have hbb : p.2 = b'' := Option.some.inj (hFp.symm.trans hFb'')
      rw [hbb]
      exact ⟨ha'A, hb''B, hFb'', hP'⟩
  -- Backward determinism: two chains agreeing on `b` at steps `j` and `k` must have `j = k`
  -- and equal roots `a₁ = a₂`!
  have hback : ∀ d : ℕ, ∀ {a₁ a₂ j k p₁ p₂}, a₁ ∈ A_root → a₂ ∈ A_root →
      j ≤ B.card → k ≤ B.card → j + k = d →
      followChain F G a₁ j = some p₁ → followChain F G a₂ k = some p₂ →
      p₁.2 = p₂.2 → a₁ = a₂ ∧ j = k := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro a₁ a₂ j k p₁ p₂ ha₁ ha₂ hj hk hd hp₁ hp₂ hbeq
      have hpr₁ := hchain_bdd a₁ ha₁ j hj p₁ hp₁
      have hpr₂ := hchain_bdd a₂ ha₂ k hk p₂ hp₂
      have haeq : p₁.1 = p₂.1 := hFinj hpr₁.2.2.1 (hbeq ▸ hpr₂.2.2.1)
      cases j with
      | zero =>
        obtain ⟨hp₁1, _⟩ := (followChain_zero_eq_some_iff F G a₁ p₁).mp hp₁
        cases k with
        | zero =>
          obtain ⟨hp₂1, _⟩ := (followChain_zero_eq_some_iff F G a₂ p₂).mp hp₂
          exact ⟨hp₁1.symm.trans (haeq.trans hp₂1), rfl⟩
        | succ k' =>
          obtain ⟨prev, hprev, hG, _⟩ := (followChain_succ_eq_some_iff F G a₂ k' p₂).mp hp₂
          have hprev_pr := hchain_bdd a₂ ha₂ k' (Nat.le_of_succ_le hk) prev hprev
          have hGa₁ : G prev.2 = some a₁ := by rw [hG, ← haeq, hp₁1]
          exact absurd hGa₁ ((Finset.mem_filter.mp ha₁).2 prev.2 hprev_pr.2.1)
      | succ j' =>
        cases k with
        | zero =>
          obtain ⟨hp₂1, _⟩ := (followChain_zero_eq_some_iff F G a₂ p₂).mp hp₂
          obtain ⟨prev, hprev, hG, _⟩ := (followChain_succ_eq_some_iff F G a₁ j' p₁).mp hp₁
          have hprev_pr := hchain_bdd a₁ ha₁ j' (Nat.le_of_succ_le hj) prev hprev
          have hGa₂ : G prev.2 = some a₂ := by rw [hG, haeq, hp₂1]
          exact absurd hGa₂ ((Finset.mem_filter.mp ha₂).2 prev.2 hprev_pr.2.1)
        | succ k' =>
          obtain ⟨prev₁, hprev₁, hG₁, _⟩ := (followChain_succ_eq_some_iff F G a₁ j' p₁).mp hp₁
          obtain ⟨prev₂, hprev₂, hG₂, _⟩ := (followChain_succ_eq_some_iff F G a₂ k' p₂).mp hp₂
          have hbprev : prev₁.2 = prev₂.2 := hGinj hG₁ (haeq ▸ hG₂)
          have ⟨ha_eq, hjk'⟩ := ih (j' + k') (by omega) ha₁ ha₂
            (Nat.le_of_succ_le hj) (Nat.le_of_succ_le hk) rfl hprev₁ hprev₂ hbprev
          exact ⟨ha_eq, congrArg Nat.succ hjk'⟩
  -- Every root reaches a sink within `< B.card` steps (otherwise `B.card + 1` distinct elements in
  -- `B`).
  have hexists_sink : ∀ a₀ ∈ A_root,
      ∃ k < B.card, ∃ p, followChain F G a₀ k = some p ∧ p.2 ∈ B_sink := by
    intro a₀ ha₀
    by_contra hnosink
    push Not at hnosink
    -- Show by induction that `followChain F G a₀ k` is `some` for all `k ≤ B.card`.
    have hsome : ∀ k ≤ B.card, (followChain F G a₀ k).isSome := by
      intro k
      induction k with
      | zero =>
        intro _
        have ha₀' := Finset.mem_filter.mp ha₀
        obtain ⟨b₀, _, hFb₀, _⟩ := hbase a₀ ha₀'.1 ha₀'.2
        simp [followChain, hFb₀]
      | succ k ih =>
        intro hk
        have hklt : k < B.card := Nat.lt_of_succ_le hk
        have hprev_some := ih hklt.le
        obtain ⟨prev, hprev⟩ := Option.isSome_iff_exists.mp hprev_some
        have hpr := hchain_bdd a₀ ha₀ k hklt.le prev hprev
        have hnot_sink : prev.2 ∉ B_sink := hnosink k hklt prev hprev
        have hGne : G prev.2 ≠ none := fun hnone ↦
          hnot_sink (Finset.mem_filter.mpr ⟨hpr.2.1, hnone⟩)
        obtain ⟨a', hG⟩ := Option.ne_none_iff_exists'.mp hGne
        have ha'A : a' ∈ A := (hGmem hG).mp hpr.2.1
        obtain ⟨b', _, hFa', _⟩ := hstep k hklt prev.2 hpr.2.1 a' ha'A hpr.2.2.2 hG
        simp [followChain, hprev, hG, hFa']
    -- Then `Fin (B.card + 1) → B` via `k ↦ (followChain F G a₀ k).get.2` is injective!
    let f : Fin (B.card + 1) → β := fun k ↦
      ((followChain F G a₀ k.val).get (hsome k.val (Nat.le_of_lt_succ k.isLt))).2
    have hmem : ∀ k : Fin (B.card + 1), f k ∈ B := fun k ↦ by
      have hget := Option.some_get (hsome k.val (Nat.le_of_lt_succ k.isLt))
      exact (hchain_bdd a₀ ha₀ k.val (Nat.le_of_lt_succ k.isLt) _ hget.symm).2.1
    have hinj : Function.Injective f := fun k₁ k₂ heq ↦ by
      have h1 := Option.some_get (hsome k₁.val (Nat.le_of_lt_succ k₁.isLt))
      have h2 := Option.some_get (hsome k₂.val (Nat.le_of_lt_succ k₂.isLt))
      have ⟨_, hval⟩ := hback (k₁.val + k₂.val) ha₀ ha₀ (Nat.le_of_lt_succ k₁.isLt)
        (Nat.le_of_lt_succ k₂.isLt) rfl h1.symm h2.symm heq
      exact Fin.ext hval
    have hcard := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin (B.card + 1))))
      (t := B) f (fun k _ ↦ hmem k) (fun k₁ _ k₂ _ h ↦ hinj h)
    simp only [Finset.card_univ, Fintype.card_fin] at hcard
    omega
  -- Map each `a₀ ∈ A_root` to its sink in `B_sink`; injectivity follows from `hback`!
  have hroot_le_sink : A_root.card ≤ B_sink.card := by
    have hcard_att : A_root.attach.card ≤ B_sink.card := by
      refine Finset.card_le_card_of_injOn
        (fun x : {a // a ∈ A_root} ↦ (hexists_sink x.1 x.2).choose_spec.2.choose.2)
        (fun x _ ↦ (hexists_sink x.1 x.2).choose_spec.2.choose_spec.2)
        (fun x₁ _ x₂ _ heq ↦ ?_)
      have h₁ := (hexists_sink x₁.1 x₁.2).choose_spec
      have h₂ := (hexists_sink x₂.1 x₂.2).choose_spec
      have ⟨haeq, _⟩ := hback
        ((hexists_sink x₁.1 x₁.2).choose + (hexists_sink x₂.1 x₂.2).choose)
        x₁.2 x₂.2 h₁.1.le h₂.1.le rfl h₁.2.choose_spec.1 h₂.2.choose_spec.1 heq
      exact Subtype.ext haeq
    simpa only [Finset.card_attach] using hcard_att
  omega

end AlternatingChain

/-! ### 2. Charging Lemma for the 3/2-Approximation Ratio -/

section ThreeHalvesCharging

variable {U W E : Type*}

/-- If `M` and `N` are matchings in a bipartite multigraph `G` such that:
1. every edge `h ∈ N \ M` has at least one endpoint covered by `M`, and
2. no edge `e ∈ M \ N` simultaneously has a left-incident edge `f ∈ N \ M` with `right f`
   uncovered by `M` and a right-incident edge `g ∈ N \ M` with `left g` uncovered by `M`,
then `2 * N.card ≤ 3 * M.card`. -/
theorem two_mul_card_le_three_mul_of_no_three_edge_component
    {G : BipartiteMultigraph U W E} {M N : Finset E}
    (hM : G.IsMatching M) (hN : G.IsMatching N)
    (hmax : ∀ h ∈ N, h ∉ M → G.CoversU M (G.left h) ∨ G.CoversW M (G.right h))
    (hno3 : ∀ e ∈ M, e ∉ N →
      ∀ f ∈ N, f ∉ M → G.left f = G.left e → ¬ G.CoversW M (G.right f) →
      ∀ g ∈ N, g ∉ M → G.right g = G.right e → ¬ G.CoversU M (G.left g) → False) :
    2 * N.card ≤ 3 * M.card := by
  classical
  -- Charge sent from `h ∈ N` to `e ∈ M`.
  let ch : E → E → ℕ := fun h e ↦
    if h ∈ M then
      if h = e then 2 else 0
    else
      (if G.left h = G.left e then (if G.CoversW M (G.right h) then 1 else 2) else 0) +
      (if G.right h = G.right e then (if G.CoversU M (G.left h) then 1 else 2) else 0)
  -- Step 1: Every `h ∈ N` sends total charge `2` to `M`.
  have hsend : ∀ h ∈ N, ∑ e ∈ M, ch h e = 2 := by
    intro h hhN
    by_cases hhM : h ∈ M
    · simp only [ch, hhM, ↓reduceIte, Finset.sum_ite_eq]
    · simp only [ch, hhM, ↓reduceIte, Finset.sum_add_distrib]
      have hsumL :
          (∑ e ∈ M, if G.left h = G.left e then
              (if G.CoversW M (G.right h) then 1 else 2) else 0) =
            if G.CoversU M (G.left h) then
              (if G.CoversW M (G.right h) then 1 else 2) else 0 := by
        by_cases hcov : G.CoversU M (G.left h)
        · simp only [hcov, ↓reduceIte]
          obtain ⟨e₀, he₀M, he₀l⟩ := BipartiteMultigraph.coversU_iff.mp hcov
          rw [Finset.sum_eq_single e₀]
          · simp [he₀l]
          · intro e heM hene
            have hne : G.left h ≠ G.left e := fun heq ↦
              hene (hM.left_inj heM he₀M (heq.symm.trans he₀l.symm))
            simp [hne]
          · intro he₀not; exact absurd he₀M he₀not
        · simp only [hcov, ↓reduceIte]
          refine Finset.sum_eq_zero fun e heM ↦ ?_
          have hne : G.left h ≠ G.left e := fun heq ↦
            hcov (BipartiteMultigraph.coversU_iff.mpr ⟨e, heM, heq.symm⟩)
          simp [hne]
      have hsumR :
          (∑ e ∈ M, if G.right h = G.right e then
              (if G.CoversU M (G.left h) then 1 else 2) else 0) =
            if G.CoversW M (G.right h) then
              (if G.CoversU M (G.left h) then 1 else 2) else 0 := by
        by_cases hcov : G.CoversW M (G.right h)
        · simp only [hcov, ↓reduceIte]
          obtain ⟨e₀, he₀M, he₀r⟩ := BipartiteMultigraph.coversW_iff.mp hcov
          rw [Finset.sum_eq_single e₀]
          · simp [he₀r]
          · intro e heM hene
            have hne : G.right h ≠ G.right e := fun heq ↦
              hene (hM.right_inj heM he₀M (heq.symm.trans he₀r.symm))
            simp [hne]
          · intro he₀not; exact absurd he₀M he₀not
        · simp only [hcov, ↓reduceIte]
          refine Finset.sum_eq_zero fun e heM ↦ ?_
          have hne : G.right h ≠ G.right e := fun heq ↦
            hcov (BipartiteMultigraph.coversW_iff.mpr ⟨e, heM, heq.symm⟩)
          simp [hne]
      rw [hsumL, hsumR]
      rcases hmax h hhN hhM with hL | hR
      · by_cases hR : G.CoversW M (G.right h) <;> simp [hL, hR]
      · by_cases hL : G.CoversU M (G.left h) <;> simp [hL, hR]
  -- Step 2: Every `e ∈ M` receives total charge at most `3` from `N`.
  have hrecv : ∀ e ∈ M, ∑ h ∈ N, ch h e ≤ 3 := by
    intro e heM
    by_cases heN : e ∈ N
    · -- `e ∈ M ∩ N`: only `h = e` sends charge `2`, all other `h ∈ N` send `0`.
      have hsingle : ∑ h ∈ N, ch h e = 2 := by
        rw [Finset.sum_eq_single e]
        · simp [ch, heM]
        · intro h hhN hne
          by_cases hhM : h ∈ M
          · simp [ch, hhM, hne]
          · have hL : G.left h ≠ G.left e := fun heq ↦ hne (hN.left_inj hhN heN heq)
            have hR : G.right h ≠ G.right e := fun heq ↦ hne (hN.right_inj hhN heN heq)
            simp [ch, hhM, hL, hR]
        · intro hnot; exact absurd heN hnot
      omega
    · -- `e ∈ M \ N`: split charge into left-incident and right-incident parts.
      have hsplit : ∑ h ∈ N, ch h e =
          (∑ h ∈ N, if h ∉ M ∧ G.left h = G.left e then
              (if G.CoversW M (G.right h) then 1 else 2) else 0) +
          (∑ h ∈ N, if h ∉ M ∧ G.right h = G.right e then
              (if G.CoversU M (G.left h) then 1 else 2) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun h hhN ↦ ?_
        have hne : h ≠ e := fun heq ↦ heN (heq ▸ hhN)
        by_cases hhM : h ∈ M
        · simp [ch, hhM, hne]
        · simp only [ch, hhM, ↓reduceIte, not_false_eq_true, true_and]
      rw [hsplit]
      -- Factor the two symmetric side sums into a single local helper.
      have hside : ∀ (P Q : E → Prop), (∀ h₁ ∈ N, ∀ h₂ ∈ N, P h₁ → P h₂ → h₁ = h₂) →
          (∑ h ∈ N, if h ∉ M ∧ P h then (if Q h then 1 else 2) else 0) ≤ 2 ∧
          ((∑ h ∈ N, if h ∉ M ∧ P h then (if Q h then 1 else 2) else 0) = 2 →
            ∃ h ∈ N, h ∉ M ∧ P h ∧ ¬ Q h) := by
        intro P Q huniq
        by_cases hex : ∃ f ∈ N, f ∉ M ∧ P f
        · obtain ⟨f, hfN, hfM, hPf⟩ := hex
          have hsum_eq :
              (∑ h ∈ N, if h ∉ M ∧ P h then (if Q h then 1 else 2) else 0) =
                if Q f then 1 else 2 := by
            rw [Finset.sum_eq_single f]
            · simp [hfM, hPf]
            · intro h hhN hne
              have hnotP : ¬ P h := fun hPh ↦ hne (huniq h hhN f hfN hPh hPf)
              simp [hnotP]
            · intro hnot; exact absurd hfN hnot
          rw [hsum_eq]
          constructor
          · split_ifs <;> omega
          · intro h2
            refine ⟨f, hfN, hfM, hPf, fun hQf ↦ ?_⟩
            simp [hQf] at h2
        · push Not at hex
          have h0 : (∑ h ∈ N, if h ∉ M ∧ P h then (if Q h then 1 else 2) else 0) = 0 := by
            refine Finset.sum_eq_zero fun h hhN ↦ ?_
            have hnot : ¬ (h ∉ M ∧ P h) := fun hc ↦ hex h hhN hc.1 hc.2
            simp [hnot]
          rw [h0]
          exact ⟨by omega, fun h2 ↦ absurd h2 (by omega)⟩
      have hL := hside (fun h ↦ G.left h = G.left e) (fun h ↦ G.CoversW M (G.right h))
        (fun h₁ h₁N h₂ h₂N p₁ p₂ ↦ hN.left_inj h₁N h₂N (p₁.trans p₂.symm))
      have hR := hside (fun h ↦ G.right h = G.right e) (fun h ↦ G.CoversU M (G.left h))
        (fun h₁ h₁N h₂ h₂N p₁ p₂ ↦ hN.right_inj h₁N h₂N (p₁.trans p₂.symm))
      by_contra hgt
      have hL2 : (∑ h ∈ N, if h ∉ M ∧ G.left h = G.left e then
          (if G.CoversW M (G.right h) then 1 else 2) else 0) = 2 := by omega
      have hR2 : (∑ h ∈ N, if h ∉ M ∧ G.right h = G.right e then
          (if G.CoversU M (G.left h) then 1 else 2) else 0) = 2 := by omega
      obtain ⟨f, hfN, hfM, hfl, hfnc⟩ := hL.2 hL2
      obtain ⟨g, hgN, hgM, hgr, hgnc⟩ := hR.2 hR2
      exact hno3 e heM heN f hfN hfM hfl hfnc g hgN hgM hgr hgnc
  -- Step 3: Double-count `∑ h ∈ N, ∑ e ∈ M, ch h e`.
  calc
    2 * N.card = ∑ _h ∈ N, 2 := by simp [Nat.mul_comm]
    _ = ∑ h ∈ N, ∑ e ∈ M, ch h e := Finset.sum_congr rfl fun h hhN ↦ (hsend h hhN).symm
    _ = ∑ e ∈ M, ∑ h ∈ N, ch h e := Finset.sum_comm
    _ ≤ ∑ _e ∈ M, 3 := Finset.sum_le_sum fun e heM ↦ hrecv e heM
    _ = 3 * M.card := by simp [Nat.mul_comm]

end ThreeHalvesCharging

end Papers.arxiv_2304_02558
