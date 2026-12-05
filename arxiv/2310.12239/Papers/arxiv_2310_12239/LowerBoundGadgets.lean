module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tsvi Kopelowitz, Ariel Korin, Liam Roditty,
   "On the Space Usage of Approximate Distance Oracles with Sub-2 Stretch", arXiv:2310.12239,
   https://arxiv.org/abs/2310.12239. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_12239.Butterfly
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 5 Lower-Bound Gadgets: Edge-Split Butterfly and Connected Degree-Controlled Padding

This module provides two graph gadgets used to complete the conditional lower bounds of Section 5
of `arXiv:2310.12239`:

1. `edgeSplitGraph`: the edge-splitting modification of the base-2 butterfly union graph
   (`main.tex:713-723`, Proof of Theorem 1.6), which replaces every edge incident to layer `0` or
   layer `k` by a path of length `t`, yielding distance `2t + k - 2` when `S_i ∩ S_j ≠ ∅` and
   at least `4t + k - 2` when `S_i ∩ S_j = ∅`, with max degree `≤ max 4 (2 * X)`.
2. `padConnectedWithStar`: a connected, exact-size, exact-star-degree padding wrapper that embeds
   any base graph `H` on `Fin n₀` into a connected graph of exact size `n₀ * (L + 1) + ΔStar +
   tailLen`, max degree `∈ [ΔStar, max (H.maxDegree + 1) (max 3 ΔStar)]`, and preserving all
   distances `≤ 2 * L + 1` between base vertices.

## Main definitions

- `Papers.arxiv_2310_12239.Label2`, `EdgeSplitVert`, `edgeSplitGraph`: edge-split base-2
  butterfly union graph for Theorem 1.6.
- `Papers.arxiv_2310_12239.PadVert`, `padConnectedWithStar`: connected degree-controlled
  distance-preserving padding wrapper.

## Main results

- `Papers.arxiv_2310_12239.card_edgeSplitVert`, `edgeSplitGraph_degree_le`,
  `edgeSplitGraph_edist_eq`, `edgeSplitGraph_edist_ge`: size, degree, and `(2t + k - 2,
  4t + k - 2)` distance dichotomy for `edgeSplitGraph`.
- `Papers.arxiv_2310_12239.card_padVert`, `padConnectedWithStar_connected`,
  `padConnectedWithStar_degree_starCenter`, `padConnectedWithStar_maxDegree_le`,
  `padConnectedWithStar_edist_le`, `padConnectedWithStar_edist_ge`: connectivity, exact size,
  degree control, and distance preservation for `padConnectedWithStar`.
-/

public section

namespace Papers.arxiv_2310_12239

open SimpleGraph Finset

/-! ### Walk splitting, path distinctness, and Lipschitz helpers -/

private theorem walk_split_at {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (m : ℕ) (hm : m ≤ p.length) :
    ∃ (p₁ : G.Walk u (p.getVert m)) (p₂ : G.Walk (p.getVert m) v),
      p₁.length = m ∧ p₂.length = p.length - m ∧
      (∀ r ≤ m, p₁.getVert r = p.getVert r) ∧
      (∀ r ≤ p.length - m, p₂.getVert r = p.getVert (m + r)) := by
  induction p generalizing m with
  | nil =>
    have hm0 : m = 0 := by simpa only [SimpleGraph.Walk.length_nil, Nat.le_zero] using hm
    subst hm0
    refine ⟨.nil, .nil, rfl, rfl, ?_, ?_⟩
    · intro _ _; rfl
    · intro _ _; simp
  | @cons a b c hadj rest ih =>
    cases m with
    | zero =>
      refine ⟨.nil, .cons hadj rest, rfl, rfl, ?_, ?_⟩
      · intro r hr; obtain rfl : r = 0 := Nat.le_zero.mp hr; rfl
      · intro _ _; rw [zero_add]
        rfl
    | succ m =>
      simp only [SimpleGraph.Walk.length_cons] at hm
      obtain ⟨q₁, q₂, h1, h2, hg1, hg2⟩ := ih m (by omega)
      refine ⟨.cons hadj q₁, q₂, by simp [h1], by simp [h2], ?_, ?_⟩
      · intro r hr
        cases r with
        | zero => rfl
        | succ r => exact hg1 r (by omega)
      · intro r hr
        simp only [SimpleGraph.Walk.length_cons] at hr
        have hadd : m + 1 + r = (m + r) + 1 := by omega
        simpa [hadd] using hg2 r (by omega)

private theorem walk_lipschitz {V : Type*} {G : SimpleGraph V} (f : V → ℕ)
    {P : V → Prop} {u v : V} (p : G.Walk u v)
    (hP : ∀ r ≤ p.length, P (p.getVert r))
    (hf : ∀ x y, P x → P y → G.Adj x y → f y ≤ f x + 1) :
    f v ≤ f u + p.length := by
  induction p with
  | nil => simp
  | @cons a b c hadj rest ih =>
    have hPa : P a := by simpa using hP 0 (Nat.zero_le _)
    have hPb : P b := by simpa using hP 1 (by simp)
    have hPrest : ∀ r ≤ rest.length, P (rest.getVert r) := fun r hr => by
      simpa using hP (r + 1) (by simp; omega)
    have h1 : f b ≤ f a + 1 := hf a b hPa hPb hadj
    have h2 : f c ≤ f b + rest.length := ih hPrest
    simp only [SimpleGraph.Walk.length_cons]
    omega

private theorem exists_first_exit {α : Type*} (f : ℕ → α) (P : α → Prop)
    {n : ℕ} (h0 : P (f 0)) (hn : ¬ P (f n)) :
    ∃ r < n, P (f r) ∧ ¬ P (f (r + 1)) := by
  induction n with
  | zero => exact absurd h0 hn
  | succ n ih =>
    by_cases hPn : P (f n)
    · exact ⟨n, Nat.lt_succ_self n, hPn, hn⟩
    · obtain ⟨r, hr, h1, h2⟩ := ih hPn
      exact ⟨r, by omega, h1, h2⟩

private theorem walk_isPath_getVert_ne {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length)
    (hne : i ≠ j) : p.getVert i ≠ p.getVert j := by
  intro heq
  have hi' : i < p.support.length := by rw [SimpleGraph.Walk.length_support]; omega
  have hj' : j < p.support.length := by rw [SimpleGraph.Walk.length_support]; omega
  have hs : p.support[i]'hi' = p.support[j]'hj' := by
    rw [SimpleGraph.Walk.getVert_eq_support_getElem p hi,
        SimpleGraph.Walk.getVert_eq_support_getElem p hj] at heq
    exact heq
  exact hne (List.Nodup.getElem_inj_iff hp.support_nodup |>.mp hs)

/-! ### Part 1: Edge-split base-2 butterfly union graph (Theorem 1.6) -/

/-- Binary `k`-bit labels for the base-2 butterfly graph used in Theorem 1.6
(`main.tex:713-723`). -/
abbrev Label2 (k : ℕ) : Type := Fin k → Bool

theorem card_label2 (k : ℕ) : Fintype.card (Label2 k) = 2 ^ k := by
  simp [Label2]

/-- Vertex set of the edge-split base-2 butterfly union graph (`main.tex:713-723`), where every
edge incident to layer `0` or layer `k` is subdivided into a path of length `t ≥ 2` (`t - 1`
internal vertices per outer edge). -/
inductive EdgeSplitVert (k t X : ℕ) : Type
  | left (a : Label2 k)
  | right (a : Label2 k)
  | leftSub (s : Fin (t - 1)) (x : Fin X) (b : Label2 k) (bit : Bool)
  | mid (r : Fin (k - 1)) (x : Fin X) (a : Label2 k)
  | rightSub (s : Fin (t - 1)) (x : Fin X) (a : Label2 k) (bit : Bool)
  deriving DecidableEq

/-- Explicit equivalence witnessing finiteness and exact cardinality of `EdgeSplitVert`. -/
def edgeSplitVertEquiv (k t X : ℕ) :
    EdgeSplitVert k t X ≃
      (Label2 k ⊕ Label2 k) ⊕
      (Fin (t - 1) × Fin X × Label2 k × Bool) ⊕
      (Fin (k - 1) × Fin X × Label2 k) ⊕
      (Fin (t - 1) × Fin X × Label2 k × Bool) where
  toFun
    | .left a => Sum.inl (Sum.inl a)
    | .right a => Sum.inl (Sum.inr a)
    | .leftSub s x b bit => Sum.inr (Sum.inl (s, x, b, bit))
    | .mid r x a => Sum.inr (Sum.inr (Sum.inl (r, x, a)))
    | .rightSub s x a bit => Sum.inr (Sum.inr (Sum.inr (s, x, a, bit)))
  invFun
    | Sum.inl (Sum.inl a) => .left a
    | Sum.inl (Sum.inr a) => .right a
    | Sum.inr (Sum.inl (s, x, b, bit)) => .leftSub s x b bit
    | Sum.inr (Sum.inr (Sum.inl (r, x, a))) => .mid r x a
    | Sum.inr (Sum.inr (Sum.inr (s, x, a, bit))) => .rightSub s x a bit
  left_inv v := by cases v <;> rfl
  right_inv v := by
    rcases v with (a | a) | (⟨s, x, b, bit⟩ | ⟨r, x, a⟩ | ⟨s, x, a, bit⟩) <;> rfl

instance instFintypeEdgeSplitVert (k t X : ℕ) : Fintype (EdgeSplitVert k t X) :=
  Fintype.ofEquiv _ (edgeSplitVertEquiv k t X).symm

/-- Exact vertex count of `EdgeSplitVert k t X`. -/
theorem card_edgeSplitVert (k t X : ℕ) :
    Fintype.card (EdgeSplitVert k t X) = (2 + (k - 1) * X + 4 * (t - 1) * X) * 2 ^ k := by
  rw [Fintype.card_congr (edgeSplitVertEquiv k t X)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, card_label2]
  ring

/-- Layer index of each vertex in `EdgeSplitVert k t X`, ranging from `0` (`left`) to
`2 * t + k - 2` (`right`). -/
def splitLayer {k t X : ℕ} : EdgeSplitVert k t X → ℕ
  | .left _ => 0
  | .leftSub s _ _ _ => s.1 + 1
  | .mid r _ _ => t + r.1
  | .rightSub s _ _ _ => t + k - 1 + s.1
  | .right _ => 2 * t + k - 2

/-- Directed forward adjacency in `edgeSplitGraph`. -/
private def edgeSplitStep {N X k t : ℕ} (hk : 2 ≤ k) (_ht : 2 ≤ t)
    (inst : SetIntersectionInstance N X) (ι : Fin N ↪ Label2 k) :
    EdgeSplitVert k t X → EdgeSplitVert k t X → Prop
  | .left a, .leftSub s x b bit =>
      s.1 = 0 ∧ a = Function.update b ⟨0, by omega⟩ bit ∧ ∃ i, ι i = a ∧ x ∈ inst i
  | .leftSub s₁ x₁ b₁ bit₁, .leftSub s₂ x₂ b₂ bit₂ =>
      s₁.1 + 1 = s₂.1 ∧ x₁ = x₂ ∧ b₁ = b₂ ∧ bit₁ = bit₂
  | .leftSub s x₁ b bit, .mid r x₂ a =>
      s.1 + 1 = t - 1 ∧ r.1 = 0 ∧ x₁ = x₂ ∧ b = a
  | .mid r₁ x₁ a₁, .mid r₂ x₂ a₂ =>
      r₁.1 + 1 = r₂.1 ∧ x₁ = x₂ ∧ ∀ m : Fin k, m.1 ≠ r₁.1 + 1 → a₁ m = a₂ m
  | .mid r x₁ a₁, .rightSub s x₂ a₂ _ =>
      r.1 + 1 = k - 1 ∧ s.1 = 0 ∧ x₁ = x₂ ∧ a₁ = a₂
  | .rightSub s₁ x₁ a₁ bit₁, .rightSub s₂ x₂ a₂ bit₂ =>
      s₁.1 + 1 = s₂.1 ∧ x₁ = x₂ ∧ a₁ = a₂ ∧ bit₁ = bit₂
  | .rightSub s x a bit, .right b =>
      s.1 + 1 = t - 1 ∧ b = Function.update a ⟨k - 1, by omega⟩ bit ∧ ∃ j, ι j = b ∧ x ∈ inst j
  | _, _ => False

private theorem splitLayer_step {N X k t : ℕ} (hk : 2 ≤ k) (ht : 2 ≤ t)
    (inst : SetIntersectionInstance N X) (ι : Fin N ↪ Label2 k)
    {u v : EdgeSplitVert k t X} (h : edgeSplitStep hk ht inst ι u v) :
    splitLayer u + 1 = splitLayer v := by
  cases u <;> cases v <;> simp only [edgeSplitStep] at h <;>
    simp only [splitLayer] <;> omega

/-- The edge-split base-2 butterfly union graph for Theorem 1.6 (`main.tex:713-723`). -/
def edgeSplitGraph {N X k t : ℕ} (hk : 2 ≤ k) (ht : 2 ≤ t)
    (inst : SetIntersectionInstance N X) (ι : Fin N ↪ Label2 k) :
    SimpleGraph (EdgeSplitVert k t X) where
  Adj u v := edgeSplitStep hk ht inst ι u v ∨ edgeSplitStep hk ht inst ι v u
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by
    rcases h with h | h <;> have := splitLayer_step hk ht inst ι h <;> omega⟩

private theorem splitLayer_adj {N X k t : ℕ} (hk : 2 ≤ k) (ht : 2 ≤ t)
    (inst : SetIntersectionInstance N X) (ι : Fin N ↪ Label2 k)
    (u v : EdgeSplitVert k t X) (h : (edgeSplitGraph hk ht inst ι).Adj u v) :
    splitLayer u + 1 = splitLayer v ∨ splitLayer v + 1 = splitLayer u := by
  rcases h with h | h
  · exact Or.inl (splitLayer_step hk ht inst ι h)
  · exact Or.inr (splitLayer_step hk ht inst ι h)

/-- When `x ∈ S_i ∩ S_j`, the distance between `left (ι i)` and `right (ι j)` in
`edgeSplitGraph` is exactly `2 * t + k - 2`. -/
theorem edgeSplitGraph_edist_eq {N X k t : ℕ} (hk : 2 ≤ k) (ht : 2 ≤ t)
    (inst : SetIntersectionInstance N X) (ι : Fin N ↪ Label2 k)
    {i j : Fin N} {x : Fin X} (hxi : x ∈ inst i) (hxj : x ∈ inst j) :
    (edgeSplitGraph hk ht inst ι).edist (.left (ι i)) (.right (ι j)) =
      ((2 * t + k - 2 : ℕ) : ℕ∞) := by
  let lbl : ℕ → Label2 k := fun m c => if c.1 < m then ι j c else ι i c
  have hli : ι i = Function.update (lbl 1) ⟨0, by omega⟩ (ι i ⟨0, by omega⟩) := by
    funext c
    by_cases hc : c = ⟨0, by omega⟩
    · subst hc; simp
    · rw [Function.update_of_ne hc]
      have hcpos : ¬ c.1 < 1 := by
        intro hlt
        exact hc (Fin.ext (by dsimp only; omega))
      simp [lbl, hcpos]
  have hlj : ι j = Function.update (lbl (k - 1)) ⟨k - 1, by omega⟩ (ι j ⟨k - 1, by omega⟩) := by
    funext c
    by_cases hc : c = ⟨k - 1, by omega⟩
    · subst hc; simp
    · rw [Function.update_of_ne hc]
      have hclt : c.1 < k - 1 := by
        have := c.2
        have : c.1 ≠ k - 1 := fun h => hc (Fin.ext h)
        omega
      simp [lbl, hclt]
  -- Chain `leftSub 0` to `leftSub (t - 2)`
  have hleftSubChain : ∀ m (hm : m < t - 1),
      ∃ p : (edgeSplitGraph hk ht inst ι).Walk
        (.leftSub ⟨0, by omega⟩ x (lbl 1) (ι i ⟨0, by omega⟩))
        (.leftSub ⟨m, hm⟩ x (lbl 1) (ι i ⟨0, by omega⟩)), p.length = m := by
    intro m hm
    induction m with
    | zero => exact ⟨.nil, rfl⟩
    | succ m ih =>
      obtain ⟨q, hq⟩ := ih (by omega)
      have hadj : (edgeSplitGraph hk ht inst ι).Adj
          (.leftSub ⟨m, by omega⟩ x (lbl 1) (ι i ⟨0, by omega⟩))
          (.leftSub ⟨m + 1, hm⟩ x (lbl 1) (ι i ⟨0, by omega⟩)) :=
        Or.inl ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨q.concat hadj, by simp [hq]⟩
  -- Chain `mid 0` to `mid (k - 2)`
  have hmidChain : ∀ m (hm : m < k - 1),
      ∃ p : (edgeSplitGraph hk ht inst ι).Walk (.mid ⟨0, by omega⟩ x (lbl 1))
        (.mid ⟨m, hm⟩ x (lbl (m + 1))), p.length = m := by
    intro m hm
    induction m with
    | zero => exact ⟨.nil, rfl⟩
    | succ m ih =>
      obtain ⟨q, hq⟩ := ih (by omega)
      have hadj : (edgeSplitGraph hk ht inst ι).Adj
          (.mid ⟨m, by omega⟩ x (lbl (m + 1)))
          (.mid ⟨m + 1, hm⟩ x (lbl (m + 2))) := by
        refine Or.inl ⟨rfl, rfl, fun c hc => ?_⟩
        dsimp only at hc
        have hiff : c.1 < m + 1 ↔ c.1 < m + 2 := by omega
        simp [lbl, hiff]
      exact ⟨q.concat hadj, by simp [hq]⟩
  -- Chain `rightSub 0` to `rightSub (t - 2)`
  have hrightSubChain : ∀ m (hm : m < t - 1),
      ∃ p : (edgeSplitGraph hk ht inst ι).Walk
        (.rightSub ⟨0, by omega⟩ x (lbl (k - 1)) (ι j ⟨k - 1, by omega⟩))
        (.rightSub ⟨m, hm⟩ x (lbl (k - 1)) (ι j ⟨k - 1, by omega⟩)), p.length = m := by
    intro m hm
    induction m with
    | zero => exact ⟨.nil, rfl⟩
    | succ m ih =>
      obtain ⟨q, hq⟩ := ih (by omega)
      have hadj : (edgeSplitGraph hk ht inst ι).Adj
          (.rightSub ⟨m, by omega⟩ x (lbl (k - 1)) (ι j ⟨k - 1, by omega⟩))
          (.rightSub ⟨m + 1, hm⟩ x (lbl (k - 1)) (ι j ⟨k - 1, by omega⟩)) :=
        Or.inl ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨q.concat hadj, by simp [hq]⟩
  obtain ⟨pLS, hpLS⟩ := hleftSubChain (t - 2) (by omega)
  obtain ⟨pM, hpM⟩ := hmidChain (k - 2) (by omega)
  obtain ⟨pRS, hpRS⟩ := hrightSubChain (t - 2) (by omega)
  have he1 : (edgeSplitGraph hk ht inst ι).Adj
      (.left (ι i)) (.leftSub ⟨0, by omega⟩ x (lbl 1) (ι i ⟨0, by omega⟩)) :=
    Or.inl ⟨rfl, hli, ⟨i, rfl, hxi⟩⟩
  have he2 : (edgeSplitGraph hk ht inst ι).Adj
      (.leftSub ⟨t - 2, by omega⟩ x (lbl 1) (ι i ⟨0, by omega⟩))
      (.mid ⟨0, by omega⟩ x (lbl 1)) :=
    Or.inl ⟨by dsimp only; omega, rfl, rfl, rfl⟩
  have hkm : k - 2 + 1 = k - 1 := by omega
  have he3 : (edgeSplitGraph hk ht inst ι).Adj
      (.mid ⟨k - 2, by omega⟩ x (lbl (k - 2 + 1)))
      (.rightSub ⟨0, by omega⟩ x (lbl (k - 1)) (ι j ⟨k - 1, by omega⟩)) :=
    Or.inl ⟨by dsimp only; omega, rfl, rfl, by rw [hkm]⟩
  have he4 : (edgeSplitGraph hk ht inst ι).Adj
      (.rightSub ⟨t - 2, by omega⟩ x (lbl (k - 1)) (ι j ⟨k - 1, by omega⟩))
      (.right (ι j)) :=
    Or.inl ⟨by dsimp only; omega, hlj, ⟨j, rfl, hxj⟩⟩
  let pAll : (edgeSplitGraph hk ht inst ι).Walk (.left (ι i)) (.right (ι j)) :=
    SimpleGraph.Walk.cons he1
      (pLS.append (SimpleGraph.Walk.cons he2
        (pM.append (SimpleGraph.Walk.cons he3 (pRS.concat he4)))))
  have hlen : pAll.length = 2 * t + k - 2 := by
    simp only [pAll, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_append,
      SimpleGraph.Walk.length_concat, hpLS, hpM, hpRS]
    omega
  apply le_antisymm
  · calc (edgeSplitGraph hk ht inst ι).edist (.left (ι i)) (.right (ι j))
        ≤ (pAll.length : ℕ∞) := SimpleGraph.edist_le pAll
      _ = ((2 * t + k - 2 : ℕ) : ℕ∞) := by rw [hlen]
  · refine le_edist_of_forall_walk_length fun q => ?_
    have hL := layered_walk_length_ge_and_parity splitLayer (splitLayer_adj hk ht inst ι) q
    simpa [splitLayer] using hL.1

/-- Left-star component around `left a` inside `EdgeSplitVert`: contains `left a` and all
subdivision vertices on edges radiating from `left a`. -/
private def inLeftStar {k t X : ℕ} (hk : 2 ≤ k) (a : Label2 k) : EdgeSplitVert k t X → Prop
  | .left a' => a' = a
  | .leftSub _ _ b bit => a = Function.update b ⟨0, by omega⟩ bit
  | _ => False

/-- Right-star component around `right b` inside `EdgeSplitVert`. -/
private def inRightStar {k t X : ℕ} (hk : 2 ≤ k) (b : Label2 k) : EdgeSplitVert k t X → Prop
  | .right b' => b' = b
  | .rightSub _ _ a bit => b = Function.update a ⟨k - 1, by omega⟩ bit
  | _ => False

private theorem inLeftStar_exit_layer {N X k t : ℕ} (hk : 2 ≤ k) (ht : 2 ≤ t)
    (inst : SetIntersectionInstance N X) (ι : Fin N ↪ Label2 k) (a : Label2 k)
    {u v : EdgeSplitVert k t X} (hu : inLeftStar hk a u) (hv : ¬ inLeftStar hk a v)
    (hadj : (edgeSplitGraph hk ht inst ι).Adj u v) : splitLayer v = t := by
  rcases hadj with h | h
  · cases u <;> cases v <;> simp only [inLeftStar] at hu hv <;>
      simp only [edgeSplitStep] at h
    · exact absurd (hu ▸ h.2.1) hv
    · exact absurd (by rw [hu, h.2.2.1, h.2.2.2]) hv
    · simp only [splitLayer, h.2.1, add_zero]
  · cases u <;> cases v <;> simp only [inLeftStar] at hu hv <;>
      simp only [edgeSplitStep] at h
    · exact absurd (h.2.1.trans hu.symm) hv
    · exact absurd (by rw [hu, h.2.2.1, h.2.2.2]) hv

private theorem inRightStar_exit_layer {N X k t : ℕ} (hk : 2 ≤ k) (ht : 2 ≤ t)
    (inst : SetIntersectionInstance N X) (ι : Fin N ↪ Label2 k) (b : Label2 k)
    {u v : EdgeSplitVert k t X} (hu : inRightStar hk b u) (hv : ¬ inRightStar hk b v)
    (hadj : (edgeSplitGraph hk ht inst ι).Adj u v) : splitLayer v = t + k - 2 := by
  rcases hadj with h | h
  · cases u <;> cases v <;> simp only [inRightStar] at hu hv <;>
      simp only [edgeSplitStep] at h
    · exact absurd (h.2.1.trans hu.symm) hv
    · exact absurd (by rw [hu, h.2.2.1, h.2.2.2]) hv
  · cases u <;> cases v <;> simp only [inRightStar] at hu hv <;>
      simp only [edgeSplitStep] at h
    · exact absurd (hu ▸ h.2.1) hv
    · simp only [splitLayer]; have := h.1; omega
    · exact absurd (by rw [hu, h.2.2.1, h.2.2.2]) hv

/-- Any walk between two distinct `left` vertices in `edgeSplitGraph` has length at least
`2 * t`. -/
private theorem edgeSplitGraph_left_to_left_ge {N X k t : ℕ} (hk : 2 ≤ k) (ht : 2 ≤ t)
    (inst : SetIntersectionInstance N X) (ι : Fin N ↪ Label2 k)
    {a₁ a₂ : Label2 k} (hne : a₁ ≠ a₂)
    (p : (edgeSplitGraph hk ht inst ι).Walk (.left a₁) (.left a₂)) :
    2 * t ≤ p.length := by
  have h0 : inLeftStar hk a₁ (p.getVert 0) := by simp [inLeftStar]
  have hn : ¬ inLeftStar hk a₁ (p.getVert p.length) := by
    simp [inLeftStar, Ne.symm hne]
  obtain ⟨r, hr, hPr, hPr1⟩ := exists_first_exit (fun m => p.getVert m) (inLeftStar hk a₁) h0 hn
  have hlayer : splitLayer (p.getVert (r + 1)) = t :=
    inLeftStar_exit_layer hk ht inst ι a₁ hPr hPr1 (p.adj_getVert_succ hr)
  obtain ⟨q₁, q₂, hq1, hq2, _, _⟩ := walk_split_at p (r + 1) (by omega)
  have hL1 := layered_walk_length_ge_and_parity splitLayer (splitLayer_adj hk ht inst ι) q₁
  have hL2 := layered_walk_length_ge_and_parity splitLayer (splitLayer_adj hk ht inst ι) q₂
  rw [hlayer] at hL1 hL2
  simp only [splitLayer, zero_add] at hL1 hL2
  omega

/-- Any walk between two distinct `right` vertices in `edgeSplitGraph` has length at least
`2 * t`. -/
private theorem edgeSplitGraph_right_to_right_ge {N X k t : ℕ} (hk : 2 ≤ k) (ht : 2 ≤ t)
    (inst : SetIntersectionInstance N X) (ι : Fin N ↪ Label2 k)
    {b₁ b₂ : Label2 k} (hne : b₁ ≠ b₂)
    (p : (edgeSplitGraph hk ht inst ι).Walk (.right b₁) (.right b₂)) :
    2 * t ≤ p.length := by
  have h0 : inRightStar hk b₁ (p.getVert 0) := by simp [inRightStar]
  have hn : ¬ inRightStar hk b₁ (p.getVert p.length) := by
    simp [inRightStar, Ne.symm hne]
  obtain ⟨r, hr, hPr, hPr1⟩ := exists_first_exit (fun m => p.getVert m) (inRightStar hk b₁) h0 hn
  have hlayer : splitLayer (p.getVert (r + 1)) = t + k - 2 :=
    inRightStar_exit_layer hk ht inst ι b₁ hPr hPr1 (p.adj_getVert_succ hr)
  obtain ⟨q₁, q₂, hq1, hq2, _, _⟩ := walk_split_at p (r + 1) (by omega)
  have hL1 := layered_walk_length_ge_and_parity splitLayer (splitLayer_adj hk ht inst ι) q₁
  have hL2 := layered_walk_length_ge_and_parity splitLayer (splitLayer_adj hk ht inst ι) q₂
  rw [hlayer] at hL1 hL2
  simp only [splitLayer] at hL1 hL2
  omega

private def splitCopyOf {k t X : ℕ} : EdgeSplitVert k t X → Option (Fin X)
  | .leftSub _ x _ _ => some x
  | .mid _ x _ => some x
  | .rightSub _ x _ _ => some x
  | _ => none

private theorem splitCopyOf_eq_of_adj {N X k t : ℕ} (hk : 2 ≤ k) (ht : 2 ≤ t)
    (inst : SetIntersectionInstance N X) (ι : Fin N ↪ Label2 k)
    {u v : EdgeSplitVert k t X} {x y : Fin X}
    (hu : splitCopyOf u = some x) (hv : splitCopyOf v = some y)
    (hadj : (edgeSplitGraph hk ht inst ι).Adj u v) : x = y := by
  rcases hadj with h | h
  · cases u <;> cases v <;> simp only [splitCopyOf, Option.some.injEq, reduceCtorEq] at hu hv <;>
      simp only [edgeSplitStep] at h <;> subst hu <;> subst hv <;> omega
  · cases u <;> cases v <;> simp only [splitCopyOf, Option.some.injEq, reduceCtorEq] at hu hv <;>
      simp only [edgeSplitStep] at h <;> subst hu <;> subst hv <;> omega

/-- When `S_i ∩ S_j = ∅`, the distance between `left (ι i)` and `right (ι j)` in
`edgeSplitGraph` is at least `4 * t + k - 2`. -/
theorem edgeSplitGraph_edist_ge {N X k t : ℕ} (hk : 2 ≤ k) (ht : 2 ≤ t)
    (inst : SetIntersectionInstance N X) (ι : Fin N ↪ Label2 k)
    {i j : Fin N} (hdisj : ¬ (inst i ∩ inst j).Nonempty) :
    ((4 * t + k - 2 : ℕ) : ℕ∞) ≤
      (edgeSplitGraph hk ht inst ι).edist (.left (ι i)) (.right (ι j)) := by
  refine le_edist_of_forall_walk_length fun p => ?_
  let q := p.bypass
  have hqPath : q.IsPath := p.bypass_isPath
  have hqle : q.length ≤ p.length := p.length_bypass_le_length
  suffices h : 4 * t + k - 2 ≤ q.length by omega
  by_cases hinter : ∃ m, 0 < m ∧ m < q.length ∧ splitCopyOf (q.getVert m) = none
  · obtain ⟨m, hm0, hmlt, hnone⟩ := hinter
    obtain ⟨q₁, q₂, hq1, hq2, _, _⟩ := walk_split_at q m (by omega)
    have hne0 : q.getVert m ≠ .left (ι i) := by
      have := walk_isPath_getVert_ne hqPath (by omega) (Nat.zero_le _) (by omega : m ≠ 0)
      simpa using this
    have hneEnd : q.getVert m ≠ .right (ι j) := by
      have := walk_isPath_getVert_ne hqPath (by omega) le_rfl (by omega : m ≠ q.length)
      simpa using this
    cases hqm : q.getVert m with
    | left a =>
      have ha : ι i ≠ a := fun h => hne0 (by rw [hqm, h])
      have hq1' := edgeSplitGraph_left_to_left_ge hk ht inst ι ha (hqm ▸ q₁)
      have hL2 := layered_walk_length_ge_and_parity splitLayer (splitLayer_adj hk ht inst ι)
        (hqm ▸ q₂)
      simp only [splitLayer, zero_add] at hL2
      rw [walk_length_cast_left hqm q₂] at hL2
      rw [walk_length_cast_right hqm q₁] at hq1'
      omega
    | right b =>
      have hb : b ≠ ι j := fun h => hneEnd (by rw [hqm, h])
      have hL1 := layered_walk_length_ge_and_parity splitLayer (splitLayer_adj hk ht inst ι)
        (hqm ▸ q₁)
      simp only [splitLayer, zero_add] at hL1
      rw [walk_length_cast_right hqm q₁] at hL1
      have hq2' := edgeSplitGraph_right_to_right_ge hk ht inst ι hb (hqm ▸ q₂)
      rw [walk_length_cast_left hqm q₂] at hq2'
      omega
    | leftSub _ _ _ _ => rw [hqm] at hnone; simp [splitCopyOf] at hnone
    | mid _ _ _ => rw [hqm] at hnone; simp [splitCopyOf] at hnone
    | rightSub _ _ _ _ => rw [hqm] at hnone; simp [splitCopyOf] at hnone
  · exfalso
    push Not at hinter
    have hqlen_ge : 2 * t + k - 2 ≤ q.length := by
      have hL := layered_walk_length_ge_and_parity splitLayer (splitLayer_adj hk ht inst ι) q
      simpa [splitLayer] using hL.1
    have h1lt : 1 < q.length := by omega
    obtain ⟨x, hx1⟩ : ∃ x, splitCopyOf (q.getVert 1) = some x :=
      Option.ne_none_iff_exists'.mp (hinter 1 Nat.zero_lt_one h1lt)
    have hcopy : ∀ m, 1 ≤ m → m < q.length → splitCopyOf (q.getVert m) = some x := by
      intro m hm1 hmlt
      induction m with
      | zero => omega
      | succ m ih =>
        rcases Nat.eq_zero_or_pos m with rfl | hmpos
        · exact hx1
        · have hprev := ih hmpos (by omega)
          obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp (hinter (m + 1) (by omega) hmlt)
          have hxy := splitCopyOf_eq_of_adj hk ht inst ι hprev hy (q.adj_getVert_succ (by omega))
          rw [hy, ← hxy]
    -- First edge forces `x ∈ inst i`
    have hadj0 : (edgeSplitGraph hk ht inst ι).Adj (.left (ι i)) (q.getVert 1) := by
      simpa using q.adj_getVert_succ (i := 0) (by omega)
    have hxi : x ∈ inst i := by
      cases hv1 : q.getVert 1 with
      | leftSub s x' b bit =>
        rw [hv1] at hx1 hadj0
        simp only [splitCopyOf, Option.some.injEq] at hx1
        subst hx1
        rcases hadj0 with h | h
        · obtain ⟨_, _, ⟨i', hi', hmem⟩⟩ := h
          exact (ι.injective hi') ▸ hmem
        · simp [edgeSplitStep] at h
      | left _ => rw [hv1] at hx1; simp [splitCopyOf] at hx1
      | right _ => rw [hv1] at hx1; simp [splitCopyOf] at hx1
      | mid _ _ _ =>
        rw [hv1] at hadj0
        rcases hadj0 with h | h <;> simp [edgeSplitStep] at h
      | rightSub _ _ _ _ =>
        rw [hv1] at hadj0
        rcases hadj0 with h | h <;> simp [edgeSplitStep] at h
    -- Last edge forces `x ∈ inst j`
    have hlast_copy := hcopy (q.length - 1) (by omega) (by omega)
    have hadjEnd : (edgeSplitGraph hk ht inst ι).Adj (q.getVert (q.length - 1)) (.right (ι j)) := by
      have h := q.adj_getVert_succ (i := q.length - 1) (by omega)
      have hsub : q.length - 1 + 1 = q.length := by omega
      simpa [hsub] using h
    have hxj : x ∈ inst j := by
      cases hvE : q.getVert (q.length - 1) with
      | rightSub s x' a bit =>
        rw [hvE] at hlast_copy hadjEnd
        simp only [splitCopyOf, Option.some.injEq] at hlast_copy
        subst hlast_copy
        rcases hadjEnd with h | h
        · obtain ⟨_, _, ⟨j', hj', hmem⟩⟩ := h
          exact (ι.injective hj') ▸ hmem
        · simp [edgeSplitStep] at h
      | left _ => rw [hvE] at hlast_copy; simp [splitCopyOf] at hlast_copy
      | right _ => rw [hvE] at hlast_copy; simp [splitCopyOf] at hlast_copy
      | leftSub _ _ _ _ =>
        rw [hvE] at hadjEnd
        rcases hadjEnd with h | h <;> simp [edgeSplitStep] at h
      | mid _ _ _ =>
        rw [hvE] at hadjEnd
        rcases hadjEnd with h | h <;> simp [edgeSplitStep] at h
    exact hdisj ⟨x, Finset.mem_inter.mpr ⟨hxi, hxj⟩⟩

/-- Degree bound for `edgeSplitGraph`: every vertex has degree at most `max 4 (2 * X)`. -/
theorem edgeSplitGraph_degree_le {N X k t : ℕ} (hk : 2 ≤ k) (ht : 2 ≤ t)
    (inst : SetIntersectionInstance N X) (ι : Fin N ↪ Label2 k)
    [DecidableRel (edgeSplitGraph hk ht inst ι).Adj] (u : EdgeSplitVert k t X) :
    (edgeSplitGraph hk ht inst ι).degree u ≤ max 4 (2 * X) := by
  classical
  rw [← (edgeSplitGraph hk ht inst ι).card_neighborFinset_eq_degree u]
  cases u with
  | left a =>
    let S : Finset (EdgeSplitVert k t X) :=
      ((Finset.univ : Finset (Fin X)) ×ˢ (Finset.univ : Finset Bool)).image fun p =>
        .leftSub ⟨0, by omega⟩ p.1 (Function.update a ⟨0, by omega⟩ p.2) (a ⟨0, by omega⟩)
    have hsub : (edgeSplitGraph hk ht inst ι).neighborFinset (.left a) ⊆ S := by
      intro v hv
      rw [SimpleGraph.mem_neighborFinset] at hv
      rcases hv with h | h
      · cases v with
        | leftSub s x b bit =>
          obtain ⟨hs, ha, _⟩ := h
          refine Finset.mem_image.mpr ⟨(x, b ⟨0, by omega⟩), Finset.mem_univ _, ?_⟩
          have hb_eq : Function.update a ⟨0, by omega⟩ (b ⟨0, by omega⟩) = b := by
            funext c
            by_cases hc : c = ⟨0, by omega⟩
            · subst hc; simp
            · rw [Function.update_of_ne hc, ha, Function.update_of_ne hc]
          have hbit : a ⟨0, by omega⟩ = bit := by rw [ha]; simp
          congr 1
          · exact Fin.ext hs.symm
        | _ => simp [edgeSplitStep] at h
      · cases v <;> simp [edgeSplitStep] at h
    have hcard : S.card ≤ 2 * X := by
      refine Finset.card_image_le.trans ?_
      simp [Finset.card_product, mul_comm]
    exact ((Finset.card_le_card hsub).trans hcard).trans (le_max_right _ _)
  | right b =>
    let S : Finset (EdgeSplitVert k t X) :=
      ((Finset.univ : Finset (Fin X)) ×ˢ (Finset.univ : Finset Bool)).image fun p =>
        .rightSub ⟨t - 2, by omega⟩ p.1 (Function.update b ⟨k - 1, by omega⟩ p.2)
          (b ⟨k - 1, by omega⟩)
    have hsub : (edgeSplitGraph hk ht inst ι).neighborFinset (.right b) ⊆ S := by
      intro v hv
      rw [SimpleGraph.mem_neighborFinset] at hv
      rcases hv with h | h
      · cases v <;> simp [edgeSplitStep] at h
      · cases v with
        | rightSub s x a bit =>
          obtain ⟨hs, hb, _⟩ := h
          refine Finset.mem_image.mpr ⟨(x, a ⟨k - 1, by omega⟩), Finset.mem_univ _, ?_⟩
          have ha_eq : Function.update b ⟨k - 1, by omega⟩ (a ⟨k - 1, by omega⟩) = a := by
            funext c
            by_cases hc : c = ⟨k - 1, by omega⟩
            · subst hc; simp
            · rw [Function.update_of_ne hc, hb, Function.update_of_ne hc]
          have hbit : b ⟨k - 1, by omega⟩ = bit := by rw [hb]; simp
          congr 1
          · exact Fin.ext (by dsimp only; omega)
        | _ => simp [edgeSplitStep] at h
    have hcard : S.card ≤ 2 * X := by
      refine Finset.card_image_le.trans ?_
      simp [Finset.card_product, mul_comm]
    exact ((Finset.card_le_card hsub).trans hcard).trans (le_max_right _ _)
  | leftSub s x b bit =>
    let Prev : Finset (EdgeSplitVert k t X) :=
      if hp : 0 < s.1 then {.leftSub ⟨s.1 - 1, by omega⟩ x b bit}
      else {.left (Function.update b ⟨0, by omega⟩ bit)}
    let Next : Finset (EdgeSplitVert k t X) :=
      if hn : s.1 + 1 < t - 1 then {.leftSub ⟨s.1 + 1, hn⟩ x b bit}
      else {.mid ⟨0, by omega⟩ x b}
    have hsub : (edgeSplitGraph hk ht inst ι).neighborFinset (.leftSub s x b bit) ⊆
        Prev ∪ Next := by
      intro v hv
      rw [SimpleGraph.mem_neighborFinset] at hv
      rcases hv with h | h
      · cases v with
        | leftSub s₂ x₂ b₂ bit₂ =>
          obtain ⟨hs, rfl, rfl, rfl⟩ := h
          have hn : s.1 + 1 < t - 1 := by omega
          refine Finset.mem_union_right _ ?_
          simp only [Next, dite_eq_left hn, Finset.mem_singleton]
          congr 1; exact Fin.ext hs.symm
        | mid r x₂ a =>
          obtain ⟨hs, hr, rfl, rfl⟩ := h
          have hnot : ¬ s.1 + 1 < t - 1 := by omega
          refine Finset.mem_union_right _ ?_
          simp only [Next, dite_eq_right hnot, Finset.mem_singleton]
          congr 1; exact Fin.ext hr
        | _ => simp [edgeSplitStep] at h
      · cases v with
        | left a =>
          obtain ⟨hs, ha, _⟩ := h
          have hnot : ¬ 0 < s.1 := by omega
          refine Finset.mem_union_left _ ?_
          simp only [Prev, dite_eq_right hnot, Finset.mem_singleton]
          exact congrArg EdgeSplitVert.left ha
        | leftSub s₁ x₁ b₁ bit₁ =>
          obtain ⟨hs, rfl, rfl, rfl⟩ := h
          have hp : 0 < s.1 := by omega
          refine Finset.mem_union_left _ ?_
          simp only [Prev, dite_eq_left hp, Finset.mem_singleton]
          congr 1; exact Fin.ext (by dsimp only; omega)
        | _ => simp [edgeSplitStep] at h
    have hP : Prev.card ≤ 1 := by dsimp only [Prev]; split_ifs <;> simp
    have hN : Next.card ≤ 1 := by dsimp only [Next]; split_ifs <;> simp
    exact ((Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (by omega : Prev.card + Next.card ≤ 4))).trans (le_max_left _ _)
  | rightSub s x a bit =>
    let Prev : Finset (EdgeSplitVert k t X) :=
      if hp : 0 < s.1 then {.rightSub ⟨s.1 - 1, by omega⟩ x a bit}
      else {.mid ⟨k - 2, by omega⟩ x a}
    let Next : Finset (EdgeSplitVert k t X) :=
      if hn : s.1 + 1 < t - 1 then {.rightSub ⟨s.1 + 1, hn⟩ x a bit}
      else {.right (Function.update a ⟨k - 1, by omega⟩ bit)}
    have hsub : (edgeSplitGraph hk ht inst ι).neighborFinset (.rightSub s x a bit) ⊆
        Prev ∪ Next := by
      intro v hv
      rw [SimpleGraph.mem_neighborFinset] at hv
      rcases hv with h | h
      · cases v with
        | rightSub s₂ x₂ a₂ bit₂ =>
          obtain ⟨hs, rfl, rfl, rfl⟩ := h
          have hn : s.1 + 1 < t - 1 := by omega
          refine Finset.mem_union_right _ ?_
          simp only [Next, dite_eq_left hn, Finset.mem_singleton]
          congr 1; exact Fin.ext hs.symm
        | right b =>
          obtain ⟨hs, hb, _⟩ := h
          have hnot : ¬ s.1 + 1 < t - 1 := by omega
          refine Finset.mem_union_right _ ?_
          simp only [Next, dite_eq_right hnot, Finset.mem_singleton]
          exact congrArg EdgeSplitVert.right hb
        | _ => simp [edgeSplitStep] at h
      · cases v with
        | mid r x₁ a₁ =>
          obtain ⟨hr, hs, rfl, rfl⟩ := h
          have hnot : ¬ 0 < s.1 := by omega
          refine Finset.mem_union_left _ ?_
          simp only [Prev, dite_eq_right hnot, Finset.mem_singleton]
          congr 1; exact Fin.ext (by dsimp only; omega)
        | rightSub s₁ x₁ a₁ bit₁ =>
          obtain ⟨hs, rfl, rfl, rfl⟩ := h
          have hp : 0 < s.1 := by omega
          refine Finset.mem_union_left _ ?_
          simp only [Prev, dite_eq_left hp, Finset.mem_singleton]
          congr 1; exact Fin.ext (by dsimp only; omega)
        | _ => simp [edgeSplitStep] at h
    have hP : Prev.card ≤ 1 := by dsimp only [Prev]; split_ifs <;> simp
    have hN : Next.card ≤ 1 := by dsimp only [Next]; split_ifs <;> simp
    exact ((Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (by omega : Prev.card + Next.card ≤ 4))).trans (le_max_left _ _)
  | mid r x a =>
    let Prev : Finset (EdgeSplitVert k t X) :=
      if hp : 0 < r.1 then
        (Finset.univ : Finset Bool).image fun bit =>
          .mid ⟨r.1 - 1, by omega⟩ x (Function.update a ⟨r.1, by omega⟩ bit)
      else
        (Finset.univ : Finset Bool).image fun bit =>
          .leftSub ⟨t - 2, by omega⟩ x a bit
    let Next : Finset (EdgeSplitVert k t X) :=
      if hn : r.1 + 1 < k - 1 then
        (Finset.univ : Finset Bool).image fun bit =>
          .mid ⟨r.1 + 1, hn⟩ x (Function.update a ⟨r.1 + 1, by omega⟩ bit)
      else
        (Finset.univ : Finset Bool).image fun bit =>
          .rightSub ⟨0, by omega⟩ x a bit
    have hsub : (edgeSplitGraph hk ht inst ι).neighborFinset (.mid r x a) ⊆ Prev ∪ Next := by
      intro v hv
      rw [SimpleGraph.mem_neighborFinset] at hv
      rcases hv with h | h
      · cases v with
        | mid r₂ x₂ a₂ =>
          obtain ⟨hr, rfl, hagree⟩ := h
          have hn : r.1 + 1 < k - 1 := by omega
          refine Finset.mem_union_right _ ?_
          simp only [Next, dite_eq_left hn, Finset.mem_image, Finset.mem_univ, true_and]
          refine ⟨a₂ ⟨r.1 + 1, by omega⟩, ?_⟩
          have ha2 : Function.update a ⟨r.1 + 1, by omega⟩ (a₂ ⟨r.1 + 1, by omega⟩) = a₂ := by
            funext c
            by_cases hc : c = ⟨r.1 + 1, by omega⟩
            · subst hc; simp
            · rw [Function.update_of_ne hc]
              exact hagree c (fun hm => hc (Fin.ext hm))
          congr 1
          · exact Fin.ext hr
        | rightSub s x₂ a₂ bit =>
          obtain ⟨hr, hs, rfl, rfl⟩ := h
          have hnot : ¬ r.1 + 1 < k - 1 := by omega
          refine Finset.mem_union_right _ ?_
          simp only [Next, dite_eq_right hnot, Finset.mem_image, Finset.mem_univ, true_and]
          refine ⟨bit, ?_⟩
          congr 1; exact Fin.ext hs.symm
        | _ => simp [edgeSplitStep] at h
      · cases v with
        | leftSub s x₁ b bit =>
          obtain ⟨hs, hr, rfl, rfl⟩ := h
          have hnot : ¬ 0 < r.1 := by omega
          refine Finset.mem_union_left _ ?_
          simp only [Prev, dite_eq_right hnot, Finset.mem_image, Finset.mem_univ, true_and]
          refine ⟨bit, ?_⟩
          congr 1; exact Fin.ext (by dsimp only; omega)
        | mid r₁ x₁ a₁ =>
          obtain ⟨hr, rfl, hagree⟩ := h
          have hp : 0 < r.1 := by omega
          refine Finset.mem_union_left _ ?_
          simp only [Prev, dite_eq_left hp, Finset.mem_image, Finset.mem_univ, true_and]
          refine ⟨a₁ ⟨r.1, by omega⟩, ?_⟩
          have ha1 : Function.update a ⟨r.1, by omega⟩ (a₁ ⟨r.1, by omega⟩) = a₁ := by
            funext c
            by_cases hc : c = ⟨r.1, by omega⟩
            · subst hc; simp
            · rw [Function.update_of_ne hc]
              exact (hagree c (fun hm => hc (Fin.ext (by dsimp only; omega)))).symm
          congr 1
          · exact Fin.ext (by dsimp only; omega)
        | _ => simp [edgeSplitStep] at h
    have hP : Prev.card ≤ 2 := by
      dsimp only [Prev]; split_ifs <;> exact Finset.card_image_le.trans (by simp)
    have hN : Next.card ≤ 2 := by
      dsimp only [Next]; split_ifs <;> exact Finset.card_image_le.trans (by simp)
    exact ((Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (by omega : Prev.card + Next.card ≤ 4))).trans (le_max_left _ _)

/-! ### Part 2: Connected, exact-size, exact-star-degree distance-preserving padding -/

/-- Vertex type for `padConnectedWithStar H L ΔStar tailLen`:
- `base v`: copy of vertex `v : Fin n₀` of `H`.
- `bridge v s`: length-`L` bridge radiating from `base v` (`s = 0` adjacent to `base v`,
  `s = L - 1` lying on the hub path connecting all `n₀` bridges).
- `starCenter` + `starLeaf i`: star of exact degree `ΔStar` attached to hub `n₀ - 1`.
- `tail i`: padding path of length `tailLen` attached to hub `0`. -/
inductive PadVert (n₀ L ΔStar tailLen : ℕ) : Type
  | base (v : Fin n₀)
  | bridge (v : Fin n₀) (s : Fin L)
  | starCenter
  | starLeaf (i : Fin (ΔStar - 1))
  | tail (i : Fin tailLen)
  deriving DecidableEq

/-- Explicit equivalence witnessing finiteness and exact cardinality of `PadVert`. -/
def padVertEquiv (n₀ L ΔStar tailLen : ℕ) :
    PadVert n₀ L ΔStar tailLen ≃
      (Fin n₀ ⊕ (Fin n₀ × Fin L)) ⊕ (Unit ⊕ Fin (ΔStar - 1) ⊕ Fin tailLen) where
  toFun
    | .base v => Sum.inl (Sum.inl v)
    | .bridge v s => Sum.inl (Sum.inr (v, s))
    | .starCenter => Sum.inr (Sum.inl ())
    | .starLeaf i => Sum.inr (Sum.inr (Sum.inl i))
    | .tail i => Sum.inr (Sum.inr (Sum.inr i))
  invFun
    | Sum.inl (Sum.inl v) => .base v
    | Sum.inl (Sum.inr (v, s)) => .bridge v s
    | Sum.inr (Sum.inl ()) => .starCenter
    | Sum.inr (Sum.inr (Sum.inl i)) => .starLeaf i
    | Sum.inr (Sum.inr (Sum.inr i)) => .tail i
  left_inv v := by cases v <;> rfl
  right_inv v := by rcases v with (v | ⟨v, s⟩) | (⟨⟩ | i | i) <;> rfl

instance instFintypePadVert (n₀ L ΔStar tailLen : ℕ) :
    Fintype (PadVert n₀ L ΔStar tailLen) :=
  Fintype.ofEquiv _ (padVertEquiv n₀ L ΔStar tailLen).symm

/-- Exact vertex count of `PadVert n₀ L ΔStar tailLen` for `1 ≤ ΔStar`. -/
theorem card_padVert {n₀ L ΔStar tailLen : ℕ} (hΔ : 1 ≤ ΔStar) :
    Fintype.card (PadVert n₀ L ΔStar tailLen) = n₀ * (L + 1) + ΔStar + tailLen := by
  rw [Fintype.card_congr (padVertEquiv n₀ L ΔStar tailLen)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  rw [mul_add, mul_one]
  omega

/-- Asymmetric edge predicate before symmetrization for `padConnectedWithStar`. -/
private def padDir {n₀ L ΔStar tailLen : ℕ} (H : SimpleGraph (Fin n₀)) :
    PadVert n₀ L ΔStar tailLen → PadVert n₀ L ΔStar tailLen → Prop
  | .base u, .base v => H.Adj u v
  | .base v, .bridge v' s => v = v' ∧ s.1 = 0
  | .bridge v₁ s₁, .bridge v₂ s₂ =>
      (v₁ = v₂ ∧ s₁.1 + 1 = s₂.1) ∨
      (s₁.1 + 1 = L ∧ s₂.1 + 1 = L ∧ v₁.1 + 1 = v₂.1)
  | .bridge v s, .starCenter => v.1 + 1 = n₀ ∧ s.1 + 1 = L
  | .starCenter, .starLeaf _ => True
  | .bridge v s, .tail i => v.1 = 0 ∧ s.1 + 1 = L ∧ i.1 = 0
  | .tail i₁, .tail i₂ => i₁.1 + 1 = i₂.1
  | _, _ => False

/-- Connected, exact-size, star-degree-controlled, distance-preserving wrapper around `H`. -/
def padConnectedWithStar {n₀ L ΔStar tailLen : ℕ} (H : SimpleGraph (Fin n₀)) :
    SimpleGraph (PadVert n₀ L ΔStar tailLen) where
  Adj u v := padDir H u v ∨ padDir H v u
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by
    rcases h with h | h <;> cases u <;> simp only [padDir] at h
    · exact H.loopless.irrefl _ h
    · omega
    · omega
    · exact H.loopless.irrefl _ h
    · omega
    · omega⟩

/-- `padConnectedWithStar H` is connected whenever `1 ≤ n₀` and `1 ≤ L`. -/
theorem padConnectedWithStar_connected {n₀ L ΔStar tailLen : ℕ}
    (hn₀ : 1 ≤ n₀) (hL : 1 ≤ L) (H : SimpleGraph (Fin n₀)) :
    (padConnectedWithStar (L := L) (ΔStar := ΔStar) (tailLen := tailLen) H).Connected := by
  let G := padConnectedWithStar (L := L) (ΔStar := ΔStar) (tailLen := tailLen) H
  let hub0 : PadVert n₀ L ΔStar tailLen := .bridge ⟨0, hn₀⟩ ⟨L - 1, by omega⟩
  have hbridge_up : ∀ (v : Fin n₀) (s : Fin L),
      G.Reachable (.bridge v s) (.bridge v ⟨L - 1, by omega⟩) := by
    intro v s
    suffices ∀ d (s : Fin L), L - 1 - s.1 = d →
        G.Reachable (.bridge v s) (.bridge v ⟨L - 1, by omega⟩) from this _ s rfl
    intro d
    induction d with
    | zero =>
      intro s hs
      have hEq : s = ⟨L - 1, by omega⟩ := Fin.ext (by have := s.2; dsimp only; omega)
      rw [hEq]
    | succ d ih =>
      intro s hs
      have hlt : s.1 + 1 < L := by have := s.2; omega
      have hadj : G.Adj (.bridge v s) (.bridge v ⟨s.1 + 1, hlt⟩) :=
        Or.inl (Or.inl ⟨rfl, rfl⟩)
      exact hadj.reachable.trans (ih ⟨s.1 + 1, hlt⟩ (by dsimp only; omega))
  have hhub_reach : ∀ v : Fin n₀, G.Reachable (.bridge v ⟨L - 1, by omega⟩) hub0 := by
    intro v
    suffices ∀ m (hm : m < n₀), G.Reachable (.bridge ⟨m, hm⟩ ⟨L - 1, by omega⟩) hub0 from
      this v.1 v.2
    intro m
    induction m with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ m ih =>
      intro hm
      have hadj : G.Adj (.bridge ⟨m + 1, hm⟩ ⟨L - 1, by omega⟩)
          (.bridge ⟨m, by omega⟩ ⟨L - 1, by omega⟩) :=
        Or.inr (Or.inr ⟨by dsimp only; omega, by dsimp only; omega, rfl⟩)
      exact hadj.reachable.trans (ih (by omega))
  have hall : ∀ u : PadVert n₀ L ΔStar tailLen, G.Reachable u hub0 := by
    intro u
    cases u with
    | base v =>
      have hadj : G.Adj (.base v) (.bridge v ⟨0, hL⟩) := Or.inl ⟨rfl, rfl⟩
      exact hadj.reachable.trans ((hbridge_up v ⟨0, hL⟩).trans (hhub_reach v))
    | bridge v s => exact (hbridge_up v s).trans (hhub_reach v)
    | starCenter =>
      have hadj : G.Adj .starCenter (.bridge ⟨n₀ - 1, by omega⟩ ⟨L - 1, by omega⟩) :=
        Or.inr ⟨by dsimp only; omega, by dsimp only; omega⟩
      exact hadj.reachable.trans (hhub_reach ⟨n₀ - 1, by omega⟩)
    | starLeaf i =>
      have hadj1 : G.Adj (.starLeaf i) .starCenter := Or.inr trivial
      have hadj2 : G.Adj .starCenter (.bridge ⟨n₀ - 1, by omega⟩ ⟨L - 1, by omega⟩) :=
        Or.inr ⟨by dsimp only; omega, by dsimp only; omega⟩
      exact hadj1.reachable.trans (hadj2.reachable.trans (hhub_reach ⟨n₀ - 1, by omega⟩))
    | tail i =>
      suffices ∀ m (hm : m < tailLen), G.Reachable (.tail ⟨m, hm⟩) hub0 from this i.1 i.2
      intro m
      induction m with
      | zero =>
        intro hm
        have hadj : G.Adj (.tail ⟨0, hm⟩) hub0 := Or.inr ⟨rfl, by dsimp only; omega, rfl⟩
        exact hadj.reachable
      | succ m ih =>
        intro hm
        have hadj : G.Adj (.tail ⟨m + 1, hm⟩) (.tail ⟨m, by omega⟩) := Or.inr rfl
        exact hadj.reachable.trans (ih (by omega))
  have : Nonempty (PadVert n₀ L ΔStar tailLen) := ⟨hub0⟩
  exact ⟨fun u v => (hall u).trans (hall v).symm⟩

/-- Exact degree of `starCenter` in `padConnectedWithStar H` is `ΔStar` (for `1 ≤ n₀, L, ΔStar`). -/
theorem padConnectedWithStar_degree_starCenter {n₀ L ΔStar tailLen : ℕ}
    (hn₀ : 1 ≤ n₀) (hL : 1 ≤ L) (hΔ : 1 ≤ ΔStar) (H : SimpleGraph (Fin n₀))
    [DecidableRel (padConnectedWithStar (L := L) (ΔStar := ΔStar) (tailLen := tailLen) H).Adj] :
    (padConnectedWithStar (L := L) (ΔStar := ΔStar) (tailLen := tailLen) H).degree .starCenter =
      ΔStar := by
  classical
  let G := padConnectedWithStar (L := L) (ΔStar := ΔStar) (tailLen := tailLen) H
  rw [← G.card_neighborFinset_eq_degree .starCenter]
  let hubLast : PadVert n₀ L ΔStar tailLen := .bridge ⟨n₀ - 1, by omega⟩ ⟨L - 1, by omega⟩
  let leaves : Finset (PadVert n₀ L ΔStar tailLen) :=
    (Finset.univ : Finset (Fin (ΔStar - 1))).image PadVert.starLeaf
  have heq : G.neighborFinset .starCenter = insert hubLast leaves := by
    ext w
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_image]
    constructor
    · intro hw
      rcases hw with h | h
      · cases w with
        | starLeaf i => exact Or.inr ⟨i, Finset.mem_univ i, rfl⟩
        | _ => simp [padDir] at h
      · cases w with
        | bridge v s =>
          obtain ⟨hv, hs⟩ := h
          left
          congr 1
          · exact Fin.ext (by dsimp only; omega)
          · exact Fin.ext (by dsimp only; omega)
        | _ => simp [padDir] at h
    · rintro (rfl | ⟨i, _, rfl⟩)
      · exact Or.inr ⟨by dsimp only; omega, by dsimp only; omega⟩
      · exact Or.inl trivial
  have hnot : hubLast ∉ leaves := by
    simp [hubLast, leaves]
  rw [heq, Finset.card_insert_of_notMem hnot]
  have hcardL : leaves.card = ΔStar - 1 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => by injection h), Finset.card_fin]
  omega

/-- Every vertex of `padConnectedWithStar H` has degree at most
`max (H.maxDegree + 1) (max 3 ΔStar)`. -/
theorem padConnectedWithStar_degree_le {n₀ L ΔStar tailLen : ℕ}
    (hn₀ : 1 ≤ n₀) (hL : 1 ≤ L) (hΔ : 1 ≤ ΔStar) (H : SimpleGraph (Fin n₀))
    [DecidableRel H.Adj]
    [DecidableRel (padConnectedWithStar (L := L) (ΔStar := ΔStar) (tailLen := tailLen) H).Adj]
    (u : PadVert n₀ L ΔStar tailLen) :
    (padConnectedWithStar (L := L) (ΔStar := ΔStar) (tailLen := tailLen) H).degree u ≤
      max (H.maxDegree + 1) (max 3 ΔStar) := by
  classical
  let G := padConnectedWithStar (L := L) (ΔStar := ΔStar) (tailLen := tailLen) H
  cases u with
  | starCenter =>
    rw [padConnectedWithStar_degree_starCenter hn₀ hL hΔ H]
    exact (le_max_right 3 ΔStar).trans (le_max_right _ _)
  | starLeaf i =>
    rw [← G.card_neighborFinset_eq_degree (.starLeaf i)]
    have hsub : G.neighborFinset (.starLeaf i) ⊆ {.starCenter} := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      rw [Finset.mem_singleton]
      rcases hw with h | h <;> cases w <;> simp [padDir] at h ⊢
    exact ((Finset.card_le_card hsub).trans (by simp : ({.starCenter} : Finset _).card ≤ 3)).trans
      ((le_max_left 3 ΔStar).trans (le_max_right _ _))
  | tail i =>
    rw [← G.card_neighborFinset_eq_degree (.tail i)]
    let Prev : Finset (PadVert n₀ L ΔStar tailLen) :=
      if hp : 0 < i.1 then {.tail ⟨i.1 - 1, by omega⟩}
      else {.bridge ⟨0, hn₀⟩ ⟨L - 1, by omega⟩}
    let Next : Finset (PadVert n₀ L ΔStar tailLen) :=
      if hn : i.1 + 1 < tailLen then {.tail ⟨i.1 + 1, hn⟩} else ∅
    have hsub : G.neighborFinset (.tail i) ⊆ Prev ∪ Next := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      rcases hw with h | h
      · cases w with
        | tail j =>
          dsimp only [padDir] at h
          have hn : i.1 + 1 < tailLen := by have := j.2; omega
          refine Finset.mem_union_right _ ?_
          simp only [Next, dite_eq_left hn, Finset.mem_singleton]
          exact congrArg PadVert.tail (Fin.ext h.symm)
        | _ => simp [padDir] at h
      · cases w with
        | bridge v s =>
          obtain ⟨hv, hs, hi0⟩ := h
          have hnot : ¬ 0 < i.1 := by omega
          refine Finset.mem_union_left _ ?_
          simp only [Prev, dite_eq_right hnot, Finset.mem_singleton]
          congr 1
          · exact Fin.ext hv
          · exact Fin.ext (by dsimp only; omega)
        | tail j =>
          dsimp only [padDir] at h
          have hp : 0 < i.1 := by omega
          refine Finset.mem_union_left _ ?_
          simp only [Prev, dite_eq_left hp, Finset.mem_singleton]
          exact congrArg PadVert.tail (Fin.ext (by dsimp only; omega))
        | _ => simp [padDir] at h
    have hP : Prev.card ≤ 1 := by dsimp only [Prev]; split_ifs <;> simp
    have hN : Next.card ≤ 1 := by dsimp only [Next]; split_ifs <;> simp
    exact ((Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (by omega : Prev.card + Next.card ≤ 3))).trans
      ((le_max_left 3 ΔStar).trans (le_max_right _ _))
  | base v =>
    rw [← G.card_neighborFinset_eq_degree (.base v)]
    let Bnb := (H.neighborFinset v).image
      (PadVert.base (L := L) (ΔStar := ΔStar) (tailLen := tailLen))
    have hsub : G.neighborFinset (.base v) ⊆ insert (.bridge v ⟨0, hL⟩) Bnb := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      rcases hw with h | h
      · cases w with
        | base u =>
          exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
            ⟨u, (H.mem_neighborFinset v u).mpr h, rfl⟩)
        | bridge v' s =>
          obtain ⟨rfl, hs0⟩ := h
          rw [Finset.mem_insert]
          left
          congr 1
          exact Fin.ext hs0
        | _ => simp [padDir] at h
      · cases w with
        | base u =>
          exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
            ⟨u, (H.mem_neighborFinset v u).mpr h.symm, rfl⟩)
        | _ => simp [padDir] at h
    have hcard : (insert (.bridge v ⟨0, hL⟩) Bnb).card ≤ H.maxDegree + 1 := by
      calc (insert (.bridge v ⟨0, hL⟩) Bnb).card
          ≤ Bnb.card + 1 := Finset.card_insert_le _ _
        _ ≤ (H.neighborFinset v).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
        _ = H.degree v + 1 := by rw [H.card_neighborFinset_eq_degree]
        _ ≤ H.maxDegree + 1 := Nat.add_le_add_right (H.degree_le_maxDegree v) 1
    exact ((Finset.card_le_card hsub).trans hcard).trans (le_max_left _ _)
  | bridge v s =>
    rw [← G.card_neighborFinset_eq_degree (.bridge v s)]
    -- Every bridge vertex has at most 3 neighbors:
    -- 1. down: `base v` (if `s = 0`) or `bridge v (s - 1)` (if `s > 0`)
    -- 2. up/left-hub: `bridge v (s + 1)` (if `s + 1 < L`), else `bridge (v - 1) s` (if `v > 0`)
    --    else `tail 0` (if `tailLen > 0`) else `∅`
    -- 3. right-hub/star: `bridge (v + 1) s` (if `s + 1 = L` and `v + 1 < n₀`) else `starCenter`
    --    (if `s + 1 = L` and `v + 1 = n₀`) else `∅`
    let N1 : Finset (PadVert n₀ L ΔStar tailLen) :=
      if hp : 0 < s.1 then {.bridge v ⟨s.1 - 1, by omega⟩} else {.base v}
    let N2 : Finset (PadVert n₀ L ΔStar tailLen) :=
      if hu : s.1 + 1 < L then {.bridge v ⟨s.1 + 1, hu⟩}
      else if hv : 0 < v.1 then {.bridge ⟨v.1 - 1, by omega⟩ s}
      else if ht : 0 < tailLen then {.tail ⟨0, ht⟩}
      else ∅
    let N3 : Finset (PadVert n₀ L ΔStar tailLen) :=
      if hs : s.1 + 1 = L then
        if hv : v.1 + 1 < n₀ then {.bridge ⟨v.1 + 1, hv⟩ s}
        else {.starCenter}
      else ∅
    have hsub : G.neighborFinset (.bridge v s) ⊆ N1 ∪ N2 ∪ N3 := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      rcases hw with h | h
      · cases w with
        | bridge v₂ s₂ =>
          rcases h with ⟨rfl, hs⟩ | ⟨hs1, hs2, hv⟩
          · have hu : s.1 + 1 < L := by omega
            refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
            simp only [N2, dite_eq_left hu, Finset.mem_singleton]
            congr 1; exact Fin.ext hs.symm
          · have hvlt : v.1 + 1 < n₀ := by omega
            refine Finset.mem_union_right _ ?_
            simp only [N3, dite_eq_left hs1, dite_eq_left hvlt, Finset.mem_singleton]
            congr 1
            · exact Fin.ext hv.symm
            · exact Fin.ext (by omega)
        | starCenter =>
          obtain ⟨hv, hs⟩ := h
          have hvnot : ¬ v.1 + 1 < n₀ := by omega
          refine Finset.mem_union_right _ ?_
          simp only [N3, dite_eq_left hs, dite_eq_right hvnot, Finset.mem_singleton]
        | tail i =>
          obtain ⟨hv0, hs, hi0⟩ := h
          have hnotu : ¬ s.1 + 1 < L := by omega
          have hnotv : ¬ 0 < v.1 := by omega
          have ht : 0 < tailLen := by have := i.2; omega
          refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
          simp only [N2, dite_eq_right hnotu, dite_eq_right hnotv, dite_eq_left ht,
            Finset.mem_singleton]
          exact congrArg PadVert.tail (Fin.ext hi0)
        | _ => simp [padDir] at h
      · cases w with
        | base v₁ =>
          obtain ⟨rfl, hs0⟩ := h
          have hnot : ¬ 0 < s.1 := by omega
          refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
          simp only [N1, dite_eq_right hnot, Finset.mem_singleton]
        | bridge v₁ s₁ =>
          rcases h with ⟨rfl, hs⟩ | ⟨hs1, hs2, hv⟩
          · have hp : 0 < s.1 := by omega
            refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
            simp only [N1, dite_eq_left hp, Finset.mem_singleton]
            congr 1; exact Fin.ext (by dsimp only; omega)
          · have hnotu : ¬ s.1 + 1 < L := by omega
            have hvpos : 0 < v.1 := by omega
            refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
            simp only [N2, dite_eq_right hnotu, dite_eq_left hvpos, Finset.mem_singleton]
            congr 1
            · exact Fin.ext (by dsimp only; omega)
            · exact Fin.ext (by omega)
        | _ => simp [padDir] at h
    have h1 : N1.card ≤ 1 := by dsimp only [N1]; split_ifs <;> simp
    have h2 : N2.card ≤ 1 := by dsimp only [N2]; split_ifs <;> simp
    have h3 : N3.card ≤ 1 := by dsimp only [N3]; split_ifs <;> simp
    have hcard : (N1 ∪ N2 ∪ N3).card ≤ 3 :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans
        (by omega)) h3)
    exact ((Finset.card_le_card hsub).trans hcard).trans
      ((le_max_left 3 ΔStar).trans (le_max_right _ _))

/-- Maximum degree lower bound: `ΔStar ≤ (padConnectedWithStar H).maxDegree`. -/
theorem padConnectedWithStar_le_maxDegree {n₀ L ΔStar tailLen : ℕ}
    (hn₀ : 1 ≤ n₀) (hL : 1 ≤ L) (hΔ : 1 ≤ ΔStar) (H : SimpleGraph (Fin n₀))
    [DecidableRel (padConnectedWithStar (L := L) (ΔStar := ΔStar) (tailLen := tailLen) H).Adj] :
    ΔStar ≤
      (padConnectedWithStar (L := L) (ΔStar := ΔStar) (tailLen := tailLen) H).maxDegree := by
  exact (padConnectedWithStar_degree_starCenter hn₀ hL hΔ H).symm.trans_le
    ((padConnectedWithStar (L := L) (ΔStar := ΔStar) (tailLen := tailLen) H).degree_le_maxDegree
      .starCenter)

/-- Maximum degree upper bound for `padConnectedWithStar H`. -/
theorem padConnectedWithStar_maxDegree_le {n₀ L ΔStar tailLen : ℕ}
    (hn₀ : 1 ≤ n₀) (hL : 1 ≤ L) (hΔ : 1 ≤ ΔStar) (H : SimpleGraph (Fin n₀))
    [DecidableRel H.Adj]
    [DecidableRel (padConnectedWithStar (L := L) (ΔStar := ΔStar) (tailLen := tailLen) H).Adj] :
    (padConnectedWithStar (L := L) (ΔStar := ΔStar) (tailLen := tailLen) H).maxDegree ≤
      max (H.maxDegree + 1) (max 3 ΔStar) :=
  SimpleGraph.maxDegree_le_of_forall_degree_le _ _
    (padConnectedWithStar_degree_le hn₀ hL hΔ H)

/-- Distances in `padConnectedWithStar H` between base vertices never exceed those in `H`. -/
theorem padConnectedWithStar_edist_le {n₀ L ΔStar tailLen : ℕ} (H : SimpleGraph (Fin n₀))
    (u v : Fin n₀) :
    (padConnectedWithStar (L := L) (ΔStar := ΔStar) (tailLen := tailLen) H).edist
      (.base u) (.base v) ≤ H.edist u v := by
  by_cases hr : H.Reachable u v
  · obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
    let f : H →g padConnectedWithStar (L := L) (ΔStar := ΔStar) (tailLen := tailLen) H :=
      ⟨PadVert.base, fun h => Or.inl h⟩
    calc (padConnectedWithStar (L := L) (ΔStar := ΔStar) (tailLen := tailLen) H).edist
          (.base u) (.base v)
        ≤ ((p.map f).length : ℕ∞) := SimpleGraph.edist_le (p.map f)
      _ = (p.length : ℕ∞) := by simp
      _ = (H.dist u v : ℕ∞) := by rw [hp]
      _ = H.edist u v := hr.coe_dist_eq_edist
  · rw [H.edist_eq_top_of_not_reachable hr]
    exact le_top

/-- Potential function measuring progress across an excursion outside `base` from `bridge u₁ 0`
to `bridge u₂ 0` (`u₁ ≠ u₂`). -/
private def excursionDist {n₀ L ΔStar tailLen : ℕ} (u₁ u₂ : Fin n₀) :
    PadVert n₀ L ΔStar tailLen → ℕ
  | .bridge v s => if v = u₁ then s.1 else if v = u₂ then 2 * L - 1 - s.1 else L
  | _ => L

private def isBaseVert {n₀ L ΔStar tailLen : ℕ} : PadVert n₀ L ΔStar tailLen → Prop
  | .base _ => True
  | _ => False

private theorem excursionDist_lipschitz {n₀ L ΔStar tailLen : ℕ} (hL : 1 ≤ L)
    (H : SimpleGraph (Fin n₀)) {u₁ u₂ : Fin n₀} (_hne : u₁ ≠ u₂)
    {x y : PadVert n₀ L ΔStar tailLen} (hx : ¬ isBaseVert x) (hy : ¬ isBaseVert y)
    (hadj : (padConnectedWithStar (L := L) (ΔStar := ΔStar) (tailLen := tailLen) H).Adj x y) :
    excursionDist u₁ u₂ y ≤ excursionDist u₁ u₂ x + 1 := by
  rcases hadj with h | h
  · cases x <;> cases y <;> simp only [isBaseVert, not_true_eq_false] at hx hy <;>
      simp only [padDir] at h <;> simp only [excursionDist]
    · rcases h with ⟨rfl, hs⟩ | ⟨hs1, hs2, _⟩
      · split_ifs <;> omega
      · split_ifs <;> omega
    · obtain ⟨_, hs⟩ := h; split_ifs <;> omega
    · obtain ⟨_, hs, _⟩ := h; split_ifs <;> omega
    · omega
    · omega
  · cases x <;> cases y <;> simp only [isBaseVert, not_true_eq_false] at hx hy <;>
      simp only [padDir] at h <;> simp only [excursionDist]
    · rcases h with ⟨rfl, hs⟩ | ⟨hs1, hs2, _⟩
      · split_ifs <;> omega
      · split_ifs <;> omega
    · obtain ⟨_, hs⟩ := h; split_ifs <;> omega
    · omega
    · obtain ⟨_, hs, _⟩ := h; split_ifs <;> omega
    · omega

/-- Pulling back a walk in `padConnectedWithStar H` that stays inside `base` to a walk in `H`
of the same length. -/
private theorem pullback_base_walk {n₀ L ΔStar tailLen : ℕ} (H : SimpleGraph (Fin n₀))
    {u v : Fin n₀}
    (p : (padConnectedWithStar (L := L) (ΔStar := ΔStar) (tailLen := tailLen) H).Walk
      (.base u) (.base v))
    (hbase : ∀ r ≤ p.length, isBaseVert (p.getVert r)) :
    ∃ q : H.Walk u v, q.length = p.length := by
  suffices ∀ {a b : PadVert n₀ L ΔStar tailLen}
      (p : (padConnectedWithStar (L := L) (ΔStar := ΔStar) (tailLen := tailLen) H).Walk a b)
      (u v : Fin n₀), a = .base u → b = .base v →
      (∀ r ≤ p.length, isBaseVert (p.getVert r)) →
      ∃ q : H.Walk u v, q.length = p.length from this p u v rfl rfl hbase
  intro a b p
  induction p with
  | nil =>
    intro u v hu hv _
    have huv : u = v := by injection (hu.symm.trans hv)
    subst huv
    exact ⟨.nil, rfl⟩
  | @cons a b c hadj rest ih =>
    intro u v hu hv hbase
    subst hu
    have hPb : isBaseVert b := by simpa using hbase 1 (by simp)
    cases b with
    | base w =>
      have hadjH : H.Adj u w := by
        rcases hadj with h | h
        · exact h
        · exact h.symm
      have hrest : ∀ r ≤ rest.length, isBaseVert (rest.getVert r) := fun r hr => by
        simpa using hbase (r + 1) (by simp; omega)
      obtain ⟨q, hq⟩ := ih w v rfl hv hrest
      exact ⟨.cons hadjH q, by simp [hq]⟩
    | _ => simp [isBaseVert] at hPb

/-- Distances up to `2 * L + 1` between base vertices are preserved from below in
`padConnectedWithStar H`. -/
theorem padConnectedWithStar_edist_ge {n₀ L ΔStar tailLen : ℕ} (hL : 1 ≤ L)
    (H : SimpleGraph (Fin n₀)) {u v : Fin n₀} {b : ℕ} (hb : b ≤ 2 * L + 1)
    (hdist : (b : ℕ∞) ≤ H.edist u v) :
    (b : ℕ∞) ≤ (padConnectedWithStar (L := L) (ΔStar := ΔStar) (tailLen := tailLen) H).edist
      (.base u) (.base v) := by
  classical
  refine le_edist_of_forall_walk_length fun p => ?_
  let q := p.bypass
  have hqPath : q.IsPath := p.bypass_isPath
  have hqle : q.length ≤ p.length := p.length_bypass_le_length
  suffices h : b ≤ q.length by omega
  by_cases hall : ∀ r ≤ q.length, isBaseVert (q.getVert r)
  · obtain ⟨qH, hqH⟩ := pullback_base_walk H q hall
    have hle : (b : ℕ∞) ≤ (qH.length : ℕ∞) := hdist.trans (SimpleGraph.edist_le qH)
    have : b ≤ qH.length := by exact_mod_cast hle
    omega
  · -- `q` leaves `base`: pick first exit `r₁` and first return `r₂ > r₁`.
    push Not at hall
    have hex1 : ∃ r, r ≤ q.length ∧ ¬ isBaseVert (q.getVert r) := hall
    set r₁ := Nat.find hex1
    have hr1_spec : r₁ ≤ q.length ∧ ¬ isBaseVert (q.getVert r₁) := Nat.find_spec hex1
    have hr1_pos : 0 < r₁ := by
      by_contra h0
      have hr10 : r₁ = 0 := by omega
      have h0b : isBaseVert (q.getVert 0) := by simp [isBaseVert]
      exact hr1_spec.2 (hr10 ▸ h0b)
    have hr1_lt : r₁ < q.length := by
      by_contra hge
      have heq : r₁ = q.length := by omega
      have hnb : isBaseVert (q.getVert q.length) := by simp [isBaseVert]
      exact hr1_spec.2 (heq ▸ hnb)
    have hr1_prev_base : isBaseVert (q.getVert (r₁ - 1)) := by
      by_contra hnb
      exact Nat.find_min hex1 (by omega : r₁ - 1 < r₁) ⟨by omega, hnb⟩
    have hex2 : ∃ d, isBaseVert (q.getVert (r₁ + d)) :=
      ⟨q.length - r₁, by rw [Nat.add_sub_of_le (by omega)]; simp [isBaseVert]⟩
    set d := Nat.find hex2
    have hd_spec : isBaseVert (q.getVert (r₁ + d)) := Nat.find_spec hex2
    have hd_pos : 0 < d := by
      by_contra h0
      have hd0 : d = 0 := by omega
      exact hr1_spec.2 (by simpa [hd0] using hd_spec)
    have hd_le : r₁ + d ≤ q.length := by
      have := Nat.find_min' hex2 (show isBaseVert (q.getVert (r₁ + (q.length - r₁))) by
        rw [Nat.add_sub_of_le (by omega)]; simp [isBaseVert])
      omega
    have hmid_nonbase : ∀ m, r₁ ≤ m → m < r₁ + d → ¬ isBaseVert (q.getVert m) := by
      intro m hm1 hmlt
      have := Nat.find_min hex2 (by omega : m - r₁ < d)
      rwa [Nat.add_sub_of_le hm1] at this
    -- Determine entry and exit vertices `base u₁ → bridge u₁ 0` and `bridge u₂ 0 → base u₂`.
    cases hbu1 : q.getVert (r₁ - 1) with
    | base u₁ =>
      cases hbu2 : q.getVert (r₁ + d) with
      | base u₂ =>
        have hu1_ne_u2 : u₁ ≠ u₂ := by
          intro hEq
          have hne := walk_isPath_getVert_ne hqPath (by omega : r₁ - 1 ≤ q.length) hd_le
            (by omega : r₁ - 1 ≠ r₁ + d)
          rw [hbu1, hbu2, hEq] at hne
          exact hne rfl
        have hadj1 : (padConnectedWithStar (L := L) (ΔStar := ΔStar) (tailLen := tailLen) H).Adj
            (.base u₁) (q.getVert r₁) := by
          have h := q.adj_getVert_succ (i := r₁ - 1) (by omega)
          have hsub : r₁ - 1 + 1 = r₁ := by omega
          simpa [hbu1, hsub] using h
        have hbr1 : q.getVert r₁ = .bridge u₁ ⟨0, hL⟩ := by
          cases hv1 : q.getVert r₁ with
          | bridge v' s' =>
            rw [hv1] at hadj1
            rcases hadj1 with ⟨rfl, hs0⟩ | h
            · congr 1; exact Fin.ext hs0
            · simp [padDir] at h
          | base _ => exact absurd (by rw [hv1]; trivial) hr1_spec.2
          | _ => rw [hv1] at hadj1; rcases hadj1 with h | h <;> simp [padDir] at h
        have hadj2 : (padConnectedWithStar (L := L) (ΔStar := ΔStar) (tailLen := tailLen) H).Adj
            (q.getVert (r₁ + d - 1)) (.base u₂) := by
          have h := q.adj_getVert_succ (i := r₁ + d - 1) (by omega)
          have hsub : r₁ + d - 1 + 1 = r₁ + d := by omega
          simpa [hbu2, hsub] using h
        have hbr2 : q.getVert (r₁ + d - 1) = .bridge u₂ ⟨0, hL⟩ := by
          cases hv2 : q.getVert (r₁ + d - 1) with
          | bridge v' s' =>
            rw [hv2] at hadj2
            rcases hadj2 with h | ⟨rfl, hs0⟩
            · simp [padDir] at h
            · congr 1; exact Fin.ext hs0
          | base _ =>
            exact absurd (by rw [hv2]; trivial) (hmid_nonbase (r₁ + d - 1) (by omega) (by omega))
          | _ => rw [hv2] at hadj2; rcases hadj2 with h | h <;> simp [padDir] at h
        -- Apply `walk_lipschitz` on the subwalk from `r₁` to `r₁ + d - 1`
        obtain ⟨_, qTail, _, hqTlen, _, hqTget⟩ := walk_split_at q r₁ (by omega)
        obtain ⟨qMid, _, hqMlen, _, hqMget, _⟩ := walk_split_at qTail (d - 1) (by omega)
        have hlip := walk_lipschitz (excursionDist u₁ u₂) qMid
          (P := fun w => ¬ isBaseVert w)
          (fun r hr => by
            rw [hqMget r (by omega), hqTget r (by omega)]
            exact hmid_nonbase (r₁ + r) (by omega) (by omega))
          (fun x y hx hy hadj => excursionDist_lipschitz hL H hu1_ne_u2 hx hy hadj)
        have hstart_eq : q.getVert r₁ = .bridge u₁ ⟨0, hL⟩ := hbr1
        have hend_eq : qTail.getVert (d - 1) = .bridge u₂ ⟨0, hL⟩ := by
          rw [hqTget (d - 1) (by omega)]
          have : r₁ + (d - 1) = r₁ + d - 1 := by omega
          rw [this, hbr2]
        rw [hqMlen] at hlip
        rw [hend_eq] at hlip
        rw [hstart_eq] at hlip
        simp only [excursionDist, ↓reduceIte, hu1_ne_u2.symm, Nat.sub_zero] at hlip
        omega
      | _ => rw [hbu2] at hd_spec; simp [isBaseVert] at hd_spec
    | _ => rw [hbu1] at hr1_prev_base; simp [isBaseVert] at hr1_prev_base

end Papers.arxiv_2310_12239
