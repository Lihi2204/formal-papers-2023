module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vijay K. Garg, Robert P. Streit, "Parallel
   Algorithms for Equilevel Predicates", arXiv:2311.06206, https://arxiv.org/abs/2311.06206.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Boolean.Basic
public import Cslib.Computability.Circuit.Composition
public import CslibFrontier.Computability.Circuit.Boolean.DepthClasses
public import CslibFrontier.Computability.Circuit.CompositionDepth
public import CslibFrontier.Computability.Circuit.Pi
public import Mathlib.Logic.Relation
public import Papers.arxiv_2311_06206.Advancement
public import Papers.arxiv_2311_06206.Lattice
public import Papers.arxiv_2311_06206.NCCircuits

import Mathlib.Data.Nat.Log

/-!
# Section 7 (Part 2): Efficient Rejection, `LLPwithRejection`, and Applications

This module formalizes the second half of Section 7 (*Efficient Rejection*) of Vijay K. Garg and
Robert P. Streit, *Parallel Algorithms for Equilevel Predicates* (`arXiv:2311.06206`,
`main.tex:1053-1165`):

* **Definitions 9 & 10 (`Rejects` & Efficient Rejection, `main.tex:1068-1092`)**:
  - `LocalCoord P`: local states `(i, k)` with `0 ≤ k ≤ P.chainLen i`.
  - `LocalStateForbidden`, `AllBelowForbidden`, `Rejects` (Definition 9): reflexive, transitive
    rejection relation `rejects(s, t)`.
* **Algorithm 6 (`LLPwithRejection`, `fig:strong-LLP`, `main.tex:1114-1135`)**:
  - `rejectedBy`, `llpRejectionCoord`, `llpRejectionCoord_sound`,
    `llpRejectionCoord_full_complete` (exact detection & least-solution computation for every
    lattice-linear predicate via reflexive-transitive closure of `Rejects`).
  - `EfficientRejectionFamily` & `EfficientRejectionFamily.language_mem_NC`: explicit end-to-end
    De Morgan Boolean circuit construction (reusing `boolMatReflTransClosureCircuit` and `orTree`
    from `NCCircuits.lean`) placing `LLPwithRejection` in
    `Cslib.Circuits.Boolean.NC (max (max F.initDepthExp F.rejDepthExp) 2)`.
* **Application 1: Conjunctive Predicates (`B_conj` & `B_fconj`, `main.tex:956, 1061-1075`)**:
  - `isLatticeLinear_B_conj`, `isDualLatticeLinear_B_conj`, `isSolitary_B_fconj`.
  - `conjInitForb`, `conjRejects`, `conjRejects_subset_rejects`, and
    `llpRejection_B_conj_complete` (proving `LLPwithRejection` computes the exact least
    consistent cut `B_fconj`).
* **Application 2: Graph Reachability (`B_traverse`, `B_closure`, `B_reflClosure`,
  `main.tex:1140-1165`)**:
  - `isLatticeLinear_B_traverse`, `leastPredicate_B_traverse_iff`,
    `llpRejection_B_traverse_complete`.
  - `isLatticeLinear_B_closure`, `leastPredicate_B_closure_iff`, `closure_rejects_of_edge`,
    `llpRejection_B_closure_complete`, and `leastPredicate_B_reflClosure_iff`.
-/

public section

namespace Papers.arxiv_2311_06206

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

/-! ## Chain-Rank Helper on `ChainPoset` -/

section ChainRank

variable {n : ℕ} (P : ChainPoset n)

/-- The `0`-indexed rank of element `x : P.Elem` along its chain `P.chain x`: the number of
strictly smaller elements on the same chain. -/
noncomputable def chainRank (x : P.Elem) : ℕ := by
  classical
  exact ((P.chainFinset (P.chain x)).filter fun y => y < x).card

private theorem chainRank_eq (x : P.Elem) [DecidablePred fun y : P.Elem => y < x] :
    chainRank P x = ((P.chainFinset (P.chain x)).filter fun y => y < x).card := by
  classical
  unfold chainRank
  congr 1
  ext y
  simp

theorem chainRank_lt_chainLen (x : P.Elem) : chainRank P x < P.chainLen (P.chain x) := by
  classical
  rw [chainRank_eq, P.chainLen_eq_card_chainFinset]
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset _ _, ?_⟩)
  intro heq
  have hx : x ∈ P.chainFinset (P.chain x) := (P.mem_chainFinset).2 rfl
  rw [← heq] at hx
  exact lt_irrefl x (Finset.mem_filter.1 hx).2

theorem chainRank_lt_of_lt {x y : P.Elem} (hchain : P.chain x = P.chain y) (hlt : x < y) :
    chainRank P x < chainRank P y := by
  classical
  rw [chainRank_eq, chainRank_eq, hchain]
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun z hz => ?_, fun heq => ?_⟩)
  · simp only [Finset.mem_filter] at hz ⊢
    exact ⟨hz.1, lt_trans hz.2 hlt⟩
  · have hx : x ∈ (P.chainFinset (P.chain y)).filter (· < y) :=
      Finset.mem_filter.2 ⟨(P.mem_chainFinset).2 hchain, hlt⟩
    rw [← heq] at hx
    exact lt_irrefl x (Finset.mem_filter.1 hx).2

theorem chainRank_strictMono_on_chain {x y : P.Elem} (hchain : P.chain x = P.chain y) :
    x < y ↔ chainRank P x < chainRank P y := by
  constructor
  · exact chainRank_lt_of_lt P hchain
  · intro hlt
    rcases P.chain_total hchain with hxy | hyx
    · rcases eq_or_lt_of_le hxy with rfl | h
      · exact absurd hlt (lt_irrefl _)
      · exact h
    · rcases eq_or_lt_of_le hyx with rfl | h
      · exact absurd hlt (lt_irrefl _)
      · exact absurd (chainRank_lt_of_lt P hchain.symm h) (lt_asymm hlt)

/-- An element `x : P.Elem` belongs to ideal `G` iff its chain rank is strictly below
`P.coord G (P.chain x)`. -/
theorem mem_iff_chainRank_lt_coord {G : P.Ideal} {x : P.Elem} :
    x ∈ G ↔ chainRank P x < P.coord G (P.chain x) := by
  classical
  rw [chainRank_eq, P.coord_eq_card_filter]
  constructor
  · intro hxG
    have hsub : insert x ((P.chainFinset (P.chain x)).filter fun y => y < x) ⊆
        (P.toFinset G).filter fun y => P.chain y = P.chain x := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_filter, P.mem_chainFinset, P.mem_toFinset] at hy ⊢
      rcases hy with rfl | ⟨hcy, hlt⟩
      · exact ⟨hxG, rfl⟩
      · exact ⟨G.lower hlt.le hxG, hcy⟩
    have hxnot : x ∉ (P.chainFinset (P.chain x)).filter fun y => y < x := by simp
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hxnot] at hcard
    exact hcard
  · intro hlt
    by_contra hxnotG
    have hsub : ((P.toFinset G).filter fun y => P.chain y = P.chain x) ⊆
        (P.chainFinset (P.chain x)).filter fun y => y < x := by
      intro y hy
      simp only [Finset.mem_filter, P.mem_toFinset, P.mem_chainFinset] at hy ⊢
      refine ⟨hy.2, ?_⟩
      rcases P.chain_total hy.2 with hyx | hxy
      · exact lt_of_le_of_ne hyx fun heq => hxnotG (heq ▸ hy.1)
      · exact absurd (G.lower hxy hy.1) hxnotG
    have hcard := Finset.card_le_card hsub
    exact not_lt_of_ge hcard hlt

/-- Every rank `k < P.chainLen i` is attained by a unique element on chain `i`. -/
theorem exists_elem_of_chainRank_eq (i : Fin n) {k : ℕ} (hk : k < P.chainLen i) :
    ∃ x : P.Elem, P.chain x = i ∧ chainRank P x = k := by
  classical
  have hinj : Set.InjOn (chainRank P) (P.chainFinset i : Set P.Elem) := by
    intro x hx y hy hEq
    have hcx : P.chain x = i := (P.mem_chainFinset).1 (Finset.mem_coe.1 hx)
    have hcy : P.chain y = i := (P.mem_chainFinset).1 (Finset.mem_coe.1 hy)
    rcases P.chain_total (hcx.trans hcy.symm) with hxy | hyx
    · rcases eq_or_lt_of_le hxy with rfl | hlt
      · rfl
      · exact absurd hEq (ne_of_lt (chainRank_lt_of_lt P (hcx.trans hcy.symm) hlt))
    · rcases eq_or_lt_of_le hyx with rfl | hlt
      · rfl
      · exact absurd hEq.symm (ne_of_lt (chainRank_lt_of_lt P (hcy.trans hcx.symm) hlt))
  have hsub : (P.chainFinset i).image (chainRank P) ⊆ Finset.range (P.chainLen i) := by
    intro r hr
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hr
    have hci : P.chain x = i := (P.mem_chainFinset).1 hx
    exact Finset.mem_range.2 (hci ▸ chainRank_lt_chainLen P x)
  have hcard : (Finset.range (P.chainLen i)).card ≤
      ((P.chainFinset i).image (chainRank P)).card := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range, P.chainLen_eq_card_chainFinset]
  have himg : (P.chainFinset i).image (chainRank P) = Finset.range (P.chainLen i) :=
    Finset.eq_of_subset_of_card_le hsub hcard
  have hkmem : k ∈ (P.chainFinset i).image (chainRank P) := by
    rw [himg]; exact Finset.mem_range.2 hk
  obtain ⟨x, hx, hrx⟩ := Finset.mem_image.1 hkmem
  exact ⟨x, (P.mem_chainFinset).1 hx, hrx⟩

/-- Constructing an ideal of `P` from a consistent coordinate vector `v : Fin n → ℕ`. -/
theorem exists_ideal_of_coord_vector (v : Fin n → ℕ)
    (hle : ∀ i : Fin n, v i ≤ P.chainLen i)
    (hdown : ∀ x y : P.Elem, y ≤ x → chainRank P x < v (P.chain x) →
      chainRank P y < v (P.chain y)) :
    ∃ G : P.Ideal, ∀ i : Fin n, P.coord G i = v i := by
  classical
  let G : P.Ideal :=
    { carrier := {x : P.Elem | chainRank P x < v (P.chain x)}
      lower' := fun x y hxy hx => hdown x y hxy hx }
  refine ⟨G, fun i => ?_⟩
  rw [P.coord_eq_card_filter, ← Finset.card_range (v i)]
  refine Finset.card_bij (fun x _ => chainRank P x) (fun x hx => ?_) (fun x hx y hy hEq => ?_)
    (fun k hk => ?_)
  · simp only [Finset.mem_filter, P.mem_toFinset, Finset.mem_range] at hx ⊢
    have hxG : chainRank P x < v (P.chain x) := hx.1
    rwa [hx.2] at hxG
  · simp only [Finset.mem_filter] at hx hy
    have hcc : P.chain x = P.chain y := hx.2.trans hy.2.symm
    rcases P.chain_total hcc with hxy | hyx
    · rcases eq_or_lt_of_le hxy with rfl | hlt
      · rfl
      · exact absurd hEq (ne_of_lt (chainRank_lt_of_lt P hcc hlt))
    · rcases eq_or_lt_of_le hyx with rfl | hlt
      · rfl
      · exact absurd hEq.symm (ne_of_lt (chainRank_lt_of_lt P hcc.symm hlt))
  · have hklt : k < v i := Finset.mem_range.1 hk
    obtain ⟨x, hci, hrx⟩ := exists_elem_of_chainRank_eq P i (lt_of_lt_of_le hklt (hle i))
    refine ⟨x, ?_, hrx⟩
    simp only [Finset.mem_filter, P.mem_toFinset]
    refine ⟨?_, hci⟩
    change chainRank P x < v (P.chain x)
    rw [hci, hrx]
    exact hklt

end ChainRank

/-! ## Definitions 9 & 10: Local States and the Rejection Relation (`main.tex:1068-1092`) -/

/-- A local state `(i, k)` of chain `i : Fin n` with coordinate `0 ≤ k ≤ P.chainLen i`
(representing `1`-indexed `1..m` in Algorithm 6, `main.tex:1119-1132`). -/
abbrev LocalCoord {n : ℕ} (P : ChainPoset n) : Type :=
  Σ i : Fin n, Fin (P.chainLen i + 1)

/-- Local state `s = (i, k)` is universally forbidden for `B` (`∀ G, G[i] = k → forbidden(i, G, B)`,
`main.tex:1081-1082`). -/
@[expose] def LocalStateForbidden {n : ℕ} (P : ChainPoset n) (B : P.Ideal → Prop)
    (s : LocalCoord P) : Prop :=
  ∀ G : P.Ideal, P.coord G s.1 = s.2.val → IsForbidden P B s.1 G

/-- `LocalStateForbidden P B (i, k)` holds iff no satisfying ideal `H` has `H[i] = k`. -/
theorem localStateForbidden_iff {n : ℕ} {P : ChainPoset n} {B : P.Ideal → Prop}
    {s : LocalCoord P} :
    LocalStateForbidden P B s ↔ ∀ H : P.Ideal, B H → P.coord H s.1 ≠ s.2.val := by
  constructor
  · intro h H hBH hcoord
    exact h H hcoord H le_rfl rfl hBH
  · intro h G hG H _ hcoord hBH
    exact h H hBH (hcoord.trans hG)

/-- All local states `≤ s.2` on chain `s.1` are forbidden (`∀ s' ⪯_i s, ∀ G, forbidden(s', G, B)`,
`main.tex:1081-1082`). -/
@[expose] def AllBelowForbidden {n : ℕ} (P : ChainPoset n) (B : P.Ideal → Prop)
    (s : LocalCoord P) : Prop :=
  ∀ k : Fin (P.chainLen s.1 + 1), k.val ≤ s.2.val → LocalStateForbidden P B ⟨s.1, k⟩

/-- All states `≤ k` on chain `i` are forbidden iff every satisfying ideal `H` has `H[i] > k`. -/
theorem allBelowForbidden_iff {n : ℕ} {P : ChainPoset n} {B : P.Ideal → Prop}
    {s : LocalCoord P} :
    AllBelowForbidden P B s ↔ ∀ H : P.Ideal, B H → s.2.val < P.coord H s.1 := by
  constructor
  · intro h H hBH
    by_contra hle
    have hle' : P.coord H s.1 ≤ s.2.val := Nat.le_of_not_lt hle
    have hklt : P.coord H s.1 < P.chainLen s.1 + 1 := Nat.lt_succ_of_le (P.coord_le_chainLen H s.1)
    have hforb := h ⟨P.coord H s.1, hklt⟩ hle'
    exact (localStateForbidden_iff.1 hforb) H hBH rfl
  · intro h k hk
    rw [localStateForbidden_iff]
    intro H hBH heq
    have hlt := h H hBH
    dsimp only at heq
    omega

/-- Initial-state equivalence: `AllBelowForbidden P B ⟨i, 0⟩ ↔ IsForbidden P B i ⊥`. -/
theorem allBelowForbidden_zero_iff {n : ℕ} {P : ChainPoset n} {B : P.Ideal → Prop} (i : Fin n) :
    AllBelowForbidden P B ⟨i, ⟨0, Nat.zero_lt_succ _⟩⟩ ↔ IsForbidden P B i ⊥ := by
  rw [allBelowForbidden_iff]
  constructor
  · intro h H _ hcoord hBH
    have hlt := h H hBH
    dsimp only at hlt
    rw [P.coord_bot] at hcoord
    omega
  · intro h H hBH
    dsimp only
    by_contra hle
    have h0 : P.coord H i = 0 := by omega
    exact h H bot_le (h0.trans (P.coord_bot i).symm) hBH

/-- **Definition 9 (Rejection Relation, `main.tex:1077-1086`)**:
local state `s = (i, k)` *rejects* local state `t = (j, ℓ)` iff whenever all local states `≤ k`
on chain `i` are forbidden, all local states `≤ ℓ` on chain `j` are also forbidden. -/
@[expose] def Rejects {n : ℕ} (P : ChainPoset n) (B : P.Ideal → Prop)
    (s t : LocalCoord P) : Prop :=
  AllBelowForbidden P B s → AllBelowForbidden P B t

theorem rejects_refl {n : ℕ} (P : ChainPoset n) (B : P.Ideal → Prop) (s : LocalCoord P) :
    Rejects P B s s := id

theorem rejects_trans {n : ℕ} {P : ChainPoset n} {B : P.Ideal → Prop}
    {r s t : LocalCoord P} (h1 : Rejects P B r s) (h2 : Rejects P B s t) :
    Rejects P B r t :=
  fun hr => h2 (h1 hr)

/-- Any reflexive-transitive closure of a sound rejection sub-relation remains contained in
`Rejects P B`. -/
theorem reflTransGen_subset_rejects {n : ℕ} {P : ChainPoset n} {B : P.Ideal → Prop}
    {R : LocalCoord P → LocalCoord P → Prop}
    (hR : ∀ s t, R s t → Rejects P B s t) {s t : LocalCoord P}
    (h : Relation.ReflTransGen R s t) :
    Rejects P B s t := by
  induction h with
  | refl => exact rejects_refl P B s
  | tail _ hstep ih => exact rejects_trans ih (hR _ _ hstep)

/-! ## Algorithm 6 (`LLPwithRejection`, `fig:strong-LLP`, `main.tex:1114-1135`) -/

/-- The rejection reachability predicate of Algorithm 6 (`main.tex:1126-1129`): local state `t` is
marked invalid (`valid[t] = 0`) iff some initially forbidden state `(i, 0)` reaches `t` via `R*`. -/
@[expose] def rejectedBy {n : ℕ} (P : ChainPoset n) (initForb : Fin n → Prop)
    (R : LocalCoord P → LocalCoord P → Prop) (t : LocalCoord P) : Prop :=
  ∃ i : Fin n, initForb i ∧ Relation.ReflTransGen R ⟨i, ⟨0, Nat.zero_lt_succ _⟩⟩ t

/-- Soundness of `rejectedBy`: every rejected local state `t` is strictly surpassed by every
satisfying ideal `H`. -/
theorem rejectedBy_sound {n : ℕ} {P : ChainPoset n} {B : P.Ideal → Prop}
    {initForb : Fin n → Prop} {R : LocalCoord P → LocalCoord P → Prop}
    (hinit : ∀ i, initForb i → IsForbidden P B i ⊥)
    (hR : ∀ s t, R s t → Rejects P B s t)
    {t : LocalCoord P} (hrej : rejectedBy P initForb R t) :
    ∀ H : P.Ideal, B H → t.2.val < P.coord H t.1 := by
  obtain ⟨i, hi, hrt⟩ := hrej
  have hall_i : AllBelowForbidden P B ⟨i, ⟨0, Nat.zero_lt_succ _⟩⟩ :=
    (allBelowForbidden_zero_iff i).2 (hinit i hi)
  exact allBelowForbidden_iff.1 (reflTransGen_subset_rejects hR hrt hall_i)

/-- **Algorithm 6 (`LLPwithRejection`, `fig:strong-LLP`, `main.tex:1114-1135`)**:
for each chain `i`, compute the minimum non-rejected local state `min { k | ¬ rejected(i, k) }`;
if any chain has all local states rejected, return `none` (`false`). -/
noncomputable def llpRejectionCoord {n : ℕ} (P : ChainPoset n) (initForb : Fin n → Prop)
    (R : LocalCoord P → LocalCoord P → Prop) : Option (Fin n → ℕ) := by
  classical
  let valid : ∀ i : Fin n, Finset (Fin (P.chainLen i + 1)) := fun i =>
    Finset.univ.filter fun k => ¬ rejectedBy P initForb R ⟨i, k⟩
  exact if h : ∀ i : Fin n, (valid i).Nonempty then
    some fun i => ((valid i).min' (h i)).val
  else none

/-- **Soundness of Algorithm 6 (`LLPwithRejection`)**:
1. If `llpRejectionCoord` returns `none`, then `B` is undetectable (`¬ Detectable P B`).
2. If `llpRejectionCoord` returns `some v`, then `v` is a coordinatewise lower bound on every
   satisfying ideal `H` (`∀ i, v i ≤ P.coord H i`), and `v i` is the minimum non-rejected state
   on chain `i`. -/
theorem llpRejectionCoord_sound {n : ℕ} {P : ChainPoset n} {B : P.Ideal → Prop}
    {initForb : Fin n → Prop} {R : LocalCoord P → LocalCoord P → Prop}
    (hinit : ∀ i, initForb i → IsForbidden P B i ⊥)
    (hR : ∀ s t, R s t → Rejects P B s t) :
    (llpRejectionCoord P initForb R = none → ¬ Detectable P B) ∧
    (∀ v, llpRejectionCoord P initForb R = some v →
      (∀ i : Fin n, v i ≤ P.chainLen i) ∧
      (∀ i (k : Fin (P.chainLen i + 1)), k.val = v i → ¬ rejectedBy P initForb R ⟨i, k⟩) ∧
      (∀ i (k : Fin (P.chainLen i + 1)), k.val < v i → rejectedBy P initForb R ⟨i, k⟩) ∧
      (∀ H : P.Ideal, B H → ∀ i : Fin n, v i ≤ P.coord H i)) := by
  classical
  let valid : ∀ i : Fin n, Finset (Fin (P.chainLen i + 1)) := fun i =>
    Finset.univ.filter fun k => ¬ rejectedBy P initForb R ⟨i, k⟩
  have hcoord_valid : ∀ H : P.Ideal, B H → ∀ i : Fin n,
      ⟨P.coord H i, Nat.lt_succ_of_le (P.coord_le_chainLen H i)⟩ ∈ valid i := by
    intro H hBH i
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun hrej => ?_⟩
    have hlt := rejectedBy_sound hinit hR hrej H hBH
    exact lt_irrefl _ hlt
  refine ⟨?_, ?_⟩
  · intro hnone ⟨H, hBH⟩
    have hne : ∀ i : Fin n, (valid i).Nonempty := fun i => ⟨_, hcoord_valid H hBH i⟩
    unfold llpRejectionCoord at hnone
    dsimp only at hnone
    rw [dite_eq_left hne] at hnone
    cases hnone
  · intro v hv
    unfold llpRejectionCoord at hv
    dsimp only at hv
    split_ifs at hv with hne
    cases hv
    refine ⟨fun i => Nat.le_of_lt_succ ((valid i).min' (hne i)).isLt, fun i k hk => ?_,
      fun i k hk => ?_, fun H hBH i => ?_⟩
    · have hmem := Finset.min'_mem (valid i) (hne i)
      have hkeq : k = (valid i).min' (hne i) := Fin.ext hk
      rw [hkeq]
      exact (Finset.mem_filter.1 hmem).2
    · by_contra hnot
      have hkmem : k ∈ valid i := Finset.mem_filter.2 ⟨Finset.mem_univ _, hnot⟩
      have hle := Finset.min'_le (valid i) k hkmem
      exact not_lt_of_ge hle hk
    · exact Finset.min'_le (valid i) _ (hcoord_valid H hBH i)

/-- **Full Semantic Completeness of Algorithm 6 (`LLPwithRejection`, `main.tex:1100-1135`)**:
for any lattice-linear predicate `B` on a nonempty chain decomposition (`0 < n`), running Algorithm
6 with `initForb i := IsForbidden P B i ⊥` and `R := Rejects P B` detects `B` iff `Detectable P B`
and returns the exact coordinate vector of the unique least solution `leastPredicate P B`! -/
theorem llpRejectionCoord_full_complete {n : ℕ} (hn : 0 < n) {P : ChainPoset n}
    {B : P.Ideal → Prop} (hll : IsLatticeLinear P B) :
    let initForb : Fin n → Prop := fun i => IsForbidden P B i ⊥
    ((llpRejectionCoord P initForb (Rejects P B)).isSome ↔ Detectable P B) ∧
    (∀ G : P.Ideal, leastPredicate P B G →
      llpRejectionCoord P initForb (Rejects P B) = some (fun i => P.coord G i)) := by
  classical
  let initForb : Fin n → Prop := fun i => IsForbidden P B i ⊥
  let valid : ∀ i : Fin n, Finset (Fin (P.chainLen i + 1)) := fun i =>
    Finset.univ.filter fun k => ¬ rejectedBy P initForb (Rejects P B) ⟨i, k⟩
  have hsound := llpRejectionCoord_sound (B := B) (initForb := initForb) (R := Rejects P B)
    (fun _ h => h) (fun _ _ h => h)
  have hex_least : ∀ G : P.Ideal, leastPredicate P B G →
      llpRejectionCoord P initForb (Rejects P B) = some (fun i => P.coord G i) := by
    intro G ⟨hBG, hleast⟩
    have hcoord_valid : ∀ i : Fin n,
        ⟨P.coord G i, Nat.lt_succ_of_le (P.coord_le_chainLen G i)⟩ ∈ valid i := by
      intro i
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun hrej => ?_⟩
      exact lt_irrefl _ (rejectedBy_sound (fun _ h => h) (fun _ _ h => h) hrej G hBG)
    have hne : ∀ i : Fin n, (valid i).Nonempty := fun i => ⟨_, hcoord_valid i⟩
    unfold llpRejectionCoord
    dsimp only
    rw [dite_eq_left hne]
    congr 1
    funext i
    have hle : ((valid i).min' (hne i)).val ≤ P.coord G i :=
      Finset.min'_le (valid i) _ (hcoord_valid i)
    refine le_antisymm hle ?_
    by_contra hlt
    have hlt' : ((valid i).min' (hne i)).val < P.coord G i := Nat.lt_of_not_ge hlt
    have hnotB_bot : ¬ B ⊥ := fun hbot => by
      have hGbot : G ≤ ⊥ := hleast ⊥ hbot
      have hc0 : P.coord G i = 0 :=
        Nat.eq_zero_of_le_zero ((P.coord_mono hGbot i).trans_eq (P.coord_bot i))
      omega
    obtain ⟨i₀, hi₀⟩ := (isLatticeLinear_iff_forall_exists_forbidden hn P B).1 hll ⊥ hnotB_bot
    have hall_t : AllBelowForbidden P B ⟨i, (valid i).min' (hne i)⟩ := by
      rw [allBelowForbidden_iff]
      intro H hBH
      exact lt_of_lt_of_le hlt' (P.coord_mono (hleast H hBH) i)
    have hrej : rejectedBy P initForb (Rejects P B) ⟨i, (valid i).min' (hne i)⟩ :=
      ⟨i₀, hi₀, Relation.ReflTransGen.single fun _ => hall_t⟩
    exact (Finset.mem_filter.1 (Finset.min'_mem (valid i) (hne i))).2 hrej
  refine ⟨?_, hex_least⟩
  constructor
  · intro hsome
    by_contra hnotdet
    cases hres : llpRejectionCoord P initForb (Rejects P B) with
    | none => rw [hres] at hsome; simp at hsome
    | some v =>
      obtain ⟨hle, hnotrej, -, -⟩ := hsound.2 v hres
      let i₀ : Fin n := ⟨0, hn⟩
      let k₀ : Fin (P.chainLen i₀ + 1) := ⟨v i₀, Nat.lt_succ_of_le (hle i₀)⟩
      have hi₀ : initForb i₀ := fun H _ _ hBH => hnotdet ⟨H, hBH⟩
      have hall_t : AllBelowForbidden P B ⟨i₀, k₀⟩ := by
        rw [allBelowForbidden_iff]
        intro H hBH
        exact absurd ⟨H, hBH⟩ hnotdet
      exact hnotrej i₀ k₀ rfl ⟨i₀, hi₀, Relation.ReflTransGen.single fun _ => hall_t⟩
  · intro hdet
    obtain ⟨G, hG⟩ := (exists_leastPredicate_iff_of_isLatticeLinear hll).2 hdet
    rw [hex_least G hG]
    simp

/-! ## `NC` Circuit Complexity of Algorithm 6 (`LLPwithRejection`, `main.tex:1089-1135`) -/

private theorem clog_le_of_poly_bound {f : ℕ → ℕ} (hf : PolynomiallyBounded f) :
    ∃ C : ℕ, ∀ n : ℕ, Nat.clog 2 (f n) ≤ C * (Nat.log 2 n + 1) := by
  obtain ⟨d, hfd⟩ := hf
  rw [Filter.EventuallyLE, Filter.eventually_atTop] at hfd
  obtain ⟨N₀, hN₀⟩ := hfd
  let c : ℕ := (Finset.range (N₀ + 1)).sup f + 1
  have hbound : ∀ n : ℕ, f n ≤ c * (n + 1) ^ d := by
    intro n
    by_cases hlt : n < N₀
    · have hf_le : f n ≤ (Finset.range (N₀ + 1)).sup f :=
        Finset.le_sup (f := f) (Finset.mem_range.2 (by omega))
      have hpow : 1 ≤ (n + 1) ^ d := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hfc : f n ≤ c := hf_le.trans (Nat.le_succ _)
      calc f n ≤ c * 1 := by omega
        _ ≤ c * (n + 1) ^ d := Nat.mul_le_mul_left c hpow
    · have hge : N₀ ≤ n := Nat.le_of_not_lt hlt
      have h1 : f n ≤ n ^ d := hN₀ n hge
      have h2 : n ^ d ≤ (n + 1) ^ d := Nat.pow_le_pow_left (Nat.le_succ n) d
      have hc1 : 1 ≤ c := Nat.succ_pos _
      calc f n ≤ 1 * (n + 1) ^ d := by simpa using h1.trans h2
        _ ≤ c * (n + 1) ^ d := Nat.mul_le_mul_right _ hc1
  refine ⟨Nat.clog 2 (c + 1) + d, fun n => ?_⟩
  have h1 : n + 1 ≤ 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by omega) n
  have hc : c ≤ 2 ^ Nat.clog 2 (c + 1) :=
    (Nat.le_succ c).trans (Nat.le_pow_clog (by omega) (c + 1))
  have hf_le : f n ≤ 2 ^ ((Nat.clog 2 (c + 1) + d) * (Nat.log 2 n + 1)) := by
    calc f n ≤ c * (n + 1) ^ d := hbound n
      _ ≤ 2 ^ Nat.clog 2 (c + 1) * (2 ^ (Nat.log 2 n + 1)) ^ d :=
          Nat.mul_le_mul hc (Nat.pow_le_pow_left h1 d)
      _ = 2 ^ (Nat.clog 2 (c + 1) + (Nat.log 2 n + 1) * d) := by rw [← pow_mul, ← pow_add]
      _ ≤ 2 ^ ((Nat.clog 2 (c + 1) + d) * (Nat.log 2 n + 1)) := by
          refine Nat.pow_le_pow_right (by omega) ?_
          have hpos : 1 ≤ Nat.log 2 n + 1 := Nat.succ_pos _
          nlinarith
  exact (Nat.clog_le_iff_le_pow (by omega)).2 hf_le

/-- Flat state index `(i, j) ↦ i * m + j` for `numChains` chains each having `m` local states
(`array[1..n][1..m]` in Algorithm 6, `main.tex:1119-1132`). -/
@[expose] def stateIdx {k m : ℕ} (i : Fin k) (j : Fin m) : Fin (k * m) :=
  ⟨i.val * m + j.val, by
    calc i.val * m + j.val < i.val * m + m := Nat.add_lt_add_left j.isLt _
      _ = (i.val + 1) * m := by ring
      _ ≤ k * m := Nat.mul_le_mul_right m i.isLt⟩

/-- **Explicit `NC` De Morgan Boolean Circuit for Algorithm 6 (`LLPwithRejection`,
`fig:strong-LLP`, `main.tex:1114-1135`)**: given an initial-forbidden circuit `initC` (`k * m`
bits) and a rejection-matrix circuit `rejC` (`(k * m)²` bits), computes the reflexive-transitive
closure `RT = R*` via `boolMatReflTransClosureCircuit`, marks `rejected[t] = ⋁_s (init[s] ∧
RT[s, t])`, and outputs `true` iff every chain `i : Fin k` has at least one non-rejected local
state `j : Fin m`. -/
def llpRejectionCircuit {n : ℕ} (k m : ℕ)
    (initC : Circuit signature n (k * m))
    (rejC : Circuit signature n ((k * m) * (k * m))) : Circuit signature n 1 :=
  let N := k * m
  let rtC : Circuit signature n (N * N) := (boolMatReflTransClosureCircuit N).comp rejC
  let initAndRT : Circuit signature n (N + N * N) := initC.append rtC
  let rejVecC : Circuit signature (N + N * N) N :=
    Circuit.pi fun t =>
      orTree N fun s =>
        Circuit.oneGate (σ := signature) .and fun a =>
          if a = 0 then Fin.castAdd (N * N) s else Fin.natAdd N (matIdx s t)
  let badChainC : Fin k → Circuit signature N 1 := fun i =>
    let hasValid : Circuit signature N 1 :=
      orTree m fun j =>
        Circuit.oneGate (σ := signature) .not (fun _ : Fin 1 => stateIdx i j)
    (Circuit.oneGate (σ := signature) .not id).comp hasValid
  let decideC : Circuit signature N 1 :=
    (Circuit.oneGate (σ := signature) .not id).comp (orTree k badChainC)
  decideC.comp (rejVecC.comp initAndRT)

/-- Exact functional semantics of `llpRejectionCircuit`. -/
theorem eval_llpRejectionCircuit {n : ℕ} (k m : ℕ)
    (initC : Circuit signature n (k * m))
    (rejC : Circuit signature n ((k * m) * (k * m))) (x : Fin n → Bool) :
    (llpRejectionCircuit k m initC rejC).eval interpretation x 0 = true ↔
      ∀ i : Fin k, ∃ j : Fin m,
        ¬ ∃ s : Fin (k * m),
            initC.eval interpretation x s = true ∧
            Relation.ReflTransGen
              (fun a b : Fin (k * m) => rejC.eval interpretation x (matIdx a b) = true)
              s (stateIdx i j) := by
  unfold llpRejectionCircuit
  dsimp only
  let N := k * m
  let initV := initC.eval interpretation x
  let rtV := ((boolMatReflTransClosureCircuit N).comp rejC).eval interpretation x
  have hrt : ∀ a b : Fin N, rtV (matIdx a b) = true ↔
      Relation.ReflTransGen
        (fun u v : Fin N => rejC.eval interpretation x (matIdx u v) = true) a b := by
    intro a b
    dsimp only [rtV]
    rw [Circuit.eval_comp, eval_boolMatReflTransClosureCircuit]
  let rejVecC : Circuit signature (N + N * N) N :=
    Circuit.pi fun t =>
      orTree N fun s =>
        Circuit.oneGate (σ := signature) .and fun a =>
          if a = 0 then Fin.castAdd (N * N) s else Fin.natAdd N (matIdx s t)
  let rejV : Fin N → Bool := rejVecC.eval interpretation (Fin.append initV rtV)
  have hrej : ∀ t : Fin N, rejV t = true ↔
      ∃ s : Fin N, initV s = true ∧
        Relation.ReflTransGen
          (fun u v : Fin N => rejC.eval interpretation x (matIdx u v) = true) s t := by
    intro t
    dsimp only [rejV, rejVecC]
    rw [Circuit.eval_pi, eval_orTree]
    constructor
    · rintro ⟨s, hs⟩
      rw [Circuit.eval_oneGate] at hs
      change (Fin.append initV rtV (Fin.castAdd (N * N) s) &&
        Fin.append initV rtV (Fin.natAdd N (matIdx s t))) = true at hs
      rw [Fin.append_left, Fin.append_right, Bool.and_eq_true] at hs
      exact ⟨s, hs.1, (hrt s t).1 hs.2⟩
    · rintro ⟨s, hsInit, hsRT⟩
      refine ⟨s, ?_⟩
      rw [Circuit.eval_oneGate]
      change (Fin.append initV rtV (Fin.castAdd (N * N) s) &&
        Fin.append initV rtV (Fin.natAdd N (matIdx s t))) = true
      rw [Fin.append_left, Fin.append_right, Bool.and_eq_true]
      exact ⟨hsInit, (hrt s t).2 hsRT⟩
  have hrejVec_eval : (rejVecC.comp
      (initC.append ((boolMatReflTransClosureCircuit N).comp rejC))).eval interpretation x =
      rejV := by
    rw [Circuit.eval_comp, Circuit.eval_append]
  rw [Circuit.eval_comp, hrejVec_eval]
  rw [Circuit.eval_comp, eval_oneGate_not]
  simp only [id_eq, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, eval_orTree, not_exists]
  constructor
  · intro h i
    have hi := h i
    rw [Circuit.eval_comp, eval_oneGate_not] at hi
    simp only [id_eq, Bool.not_eq_true', Bool.eq_false_iff, not_not, eval_orTree] at hi
    obtain ⟨j, hj⟩ := hi
    rw [eval_oneGate_not] at hj
    simp only [Bool.not_eq_true', Bool.eq_false_iff] at hj
    exact ⟨j, fun s hs => hj ((hrej (stateIdx i j)).2 ⟨s, hs⟩)⟩
  · intro h i
    obtain ⟨j, hj⟩ := h i
    rw [Circuit.eval_comp, eval_oneGate_not]
    simp only [id_eq, Bool.not_eq_true', Bool.eq_false_iff, not_not, eval_orTree]
    refine ⟨j, ?_⟩
    rw [eval_oneGate_not]
    simp only [Bool.not_eq_true', Bool.eq_false_iff]
    intro htrue
    obtain ⟨s, hs⟩ := (hrej (stateIdx i j)).1 htrue
    exact hj s hs

/-- Size bound for `llpRejectionCircuit`. -/
theorem size_llpRejectionCircuit_le {n : ℕ} (k m : ℕ)
    (initC : Circuit signature n (k * m))
    (rejC : Circuit signature n ((k * m) * (k * m))) :
    let N := k * m
    (llpRejectionCircuit k m initC rejC).size ≤
      initC.size + rejC.size +
      (N * N + Nat.clog 2 N * (N * N * (3 * (2 * N + 1) + 1))) +
      N * ((2 * N + 1) * 3) +
      (2 * k + 1) * ((2 * m + 1) * 3 + 3) + 1 := by
  unfold llpRejectionCircuit
  dsimp only
  let N := k * m
  rw [Circuit.size_comp, Circuit.size_comp, Circuit.size_append, Circuit.size_comp,
    Circuit.size_comp, Circuit.size_oneGate]
  have hrt := size_boolMatReflTransClosureCircuit_le N
  have hrejV : (Circuit.pi fun t : Fin N =>
      orTree N fun s =>
        Circuit.oneGate (σ := signature) .and fun a =>
          if a = 0 then Fin.castAdd (N * N) s else Fin.natAdd N (matIdx s t)).size ≤
      N * ((2 * N + 1) * 3) := by
    rw [Circuit.size_pi]
    calc ∑ t : Fin N, _ ≤ ∑ _t : Fin N, ((2 * N + 1) * 3) :=
          Finset.sum_le_sum fun _ _ => size_orTree_le N (S := 1) _ fun _ => by simp
      _ = N * ((2 * N + 1) * 3) := by simp
  have hdec : (orTree k fun i : Fin k =>
      (Circuit.oneGate (σ := signature) .not id).comp
        (orTree m fun j : Fin m =>
          Circuit.oneGate (σ := signature) .not (fun _ : Fin 1 => stateIdx i j))).size ≤
      (2 * k + 1) * ((2 * m + 1) * 3 + 3) :=
    size_orTree_le k (S := (2 * m + 1) * 3 + 1)
      (fun i : Fin k =>
        (Circuit.oneGate (σ := signature) .not id).comp
          (orTree m fun j : Fin m =>
            Circuit.oneGate (σ := signature) .not (fun _ : Fin 1 => stateIdx i j)))
      (fun i => by
        rw [Circuit.size_comp, Circuit.size_oneGate]
        have hm := size_orTree_le m (S := 1)
          (fun j : Fin m => Circuit.oneGate (σ := signature) .not
            (fun _ : Fin 1 => stateIdx i j))
          (fun _ => by simp)
        omega)
  dsimp only [N] at hrt hrejV ⊢
  omega

/-- Depth bound for `llpRejectionCircuit`:
`depth ≤ max initC.depth (rejC.depth + O((log N)²)) + O(log N + log k + log m)`. -/
theorem depth_llpRejectionCircuit_le {n : ℕ} (k m : ℕ)
    (initC : Circuit signature n (k * m))
    (rejC : Circuit signature n ((k * m) * (k * m))) :
    let N := k * m
    (llpRejectionCircuit k m initC rejC).depth ≤
      (Nat.clog 2 k + Nat.clog 2 m + 4) +
      (Nat.clog 2 N + 1) +
      max initC.depth ((Nat.clog 2 N * (Nat.clog 2 N + 2) + 1) + rejC.depth) := by
  unfold llpRejectionCircuit
  dsimp only
  let N := k * m
  have hdec : ((Circuit.oneGate (σ := signature) .not id).comp
      (orTree k fun i : Fin k =>
        (Circuit.oneGate (σ := signature) .not id).comp
          (orTree m fun j : Fin m =>
            Circuit.oneGate (σ := signature) .not (fun _ : Fin 1 => stateIdx i j)))).depth ≤
      Nat.clog 2 k + Nat.clog 2 m + 4 := by
    have hbad : ∀ i : Fin k,
        ((Circuit.oneGate (σ := signature) .not id).comp
          (orTree m fun j : Fin m =>
            Circuit.oneGate (σ := signature) .not (fun _ : Fin 1 => stateIdx i j))).depth ≤
        Nat.clog 2 m + 2 := by
      intro i
      have hm : (orTree m fun j : Fin m =>
          Circuit.oneGate (σ := signature) .not (fun _ : Fin 1 => stateIdx i j)).depth ≤
          1 + Nat.clog 2 m := by
        simpa using depth_orTree_le m (D := 1) _ fun _ => by simp
      calc _ ≤ (Circuit.oneGate (σ := signature) .not id).depth + _ := Circuit.depth_comp_le _ _
        _ ≤ 1 + (1 + Nat.clog 2 m) := by
            rw [Circuit.depth_oneGate]; exact Nat.add_le_add_left hm 1
        _ = Nat.clog 2 m + 2 := by omega
    have hk : (orTree k _).depth ≤ max (Nat.clog 2 m + 2) 1 + Nat.clog 2 k :=
      depth_orTree_le k (D := Nat.clog 2 m + 2) _ hbad
    have hmax : max (Nat.clog 2 m + 2) 1 = Nat.clog 2 m + 2 := by omega
    rw [hmax] at hk
    calc _ ≤ (Circuit.oneGate (σ := signature) .not id).depth + _ := Circuit.depth_comp_le _ _
      _ ≤ 1 + (Nat.clog 2 m + 2 + Nat.clog 2 k) := by
          rw [Circuit.depth_oneGate]; exact Nat.add_le_add_left hk 1
      _ ≤ Nat.clog 2 k + Nat.clog 2 m + 4 := by omega
  have hrejV : (Circuit.pi fun t : Fin N =>
      orTree N fun s =>
        Circuit.oneGate (σ := signature) .and fun a =>
          if a = 0 then Fin.castAdd (N * N) s else Fin.natAdd N (matIdx s t)).depth ≤
      Nat.clog 2 N + 1 := by
    refine Circuit.depth_pi_le _ fun t => ?_
    have h1 := depth_orTree_le N (D := 1) (fun s : Fin N =>
      Circuit.oneGate (σ := signature) .and fun a =>
        if a = 0 then Fin.castAdd (N * N) s else Fin.natAdd N (matIdx s t))
      (fun _ => by simp)
    simp only [max_self] at h1
    exact h1.trans (Nat.add_comm 1 (Nat.clog 2 N)).le
  have hinitRT : (initC.append ((boolMatReflTransClosureCircuit N).comp rejC)).depth ≤
      max initC.depth ((Nat.clog 2 N * (Nat.clog 2 N + 2) + 1) + rejC.depth) := by
    refine (Circuit.depth_append_le _ _).trans (max_le_max_left _ ?_)
    exact (Circuit.depth_comp_le _ _).trans
      (Nat.add_le_add_right (depth_boolMatReflTransClosureCircuit_le N) _)
  calc _ ≤ _ + _ := Circuit.depth_comp_le _ _
    _ ≤ (Nat.clog 2 k + Nat.clog 2 m + 4) +
          ((Circuit.pi _).depth + (initC.append _).depth) :=
        Nat.add_le_add hdec (Circuit.depth_comp_le _ _)
    _ ≤ (Nat.clog 2 k + Nat.clog 2 m + 4) +
          ((Nat.clog 2 N + 1) +
            max initC.depth ((Nat.clog 2 N * (Nat.clog 2 N + 2) + 1) + rejC.depth)) :=
        Nat.add_le_add_left (Nat.add_le_add hrejV hinitRT) _
    _ = (Nat.clog 2 k + Nat.clog 2 m + 4) + (Nat.clog 2 N + 1) +
          max initC.depth ((Nat.clog 2 N * (Nat.clog 2 N + 2) + 1) + rejC.depth) :=
        (Nat.add_assoc _ _ _).symm

/-- **Definition 10 (`EfficientRejectionFamily`, `main.tex:1089-1135`)**:
a uniform family of lattice-linear predicate detection problems whose initial forbidden states and
rejection relation are computable by polynomial-size polylog-depth (`NC`) De Morgan Boolean
circuits (with polynomially many chains and local states, even when poset height is linear or
polynomial rather than polylogarithmic!). -/
structure EfficientRejectionFamily where
  /-- Number of chains `k(n)` at input length `n`. -/
  numChains : ℕ → ℕ
  /-- Number of local states `m(n)` per chain at input length `n`. -/
  numLocalStates : ℕ → ℕ
  /-- `numChains` is polynomially bounded. -/
  hchainsPoly : PolynomiallyBounded numChains
  /-- `numLocalStates` is polynomially bounded. -/
  hstatesPoly : PolynomiallyBounded numLocalStates
  /-- Chain-decomposed poset `P(x)` for input `x : Fin n → Bool`. -/
  poset : ∀ {n : ℕ}, (Fin n → Bool) → ChainPoset (numChains n)
  /-- Predicate `B_x` on `L(x)`. -/
  pred : ∀ {n : ℕ} (x : Fin n → Bool), (poset x).Ideal → Prop
  /-- Circuit computing the initially forbidden local states (`k * m` bits). -/
  initC : ∀ n, Circuit signature n (numChains n * numLocalStates n)
  /-- Circuit computing the rejection relation matrix (`(k * m)²` bits). -/
  rejC : ∀ n, Circuit signature n
    ((numChains n * numLocalStates n) * (numChains n * numLocalStates n))
  /-- Depth exponent of `initC`. -/
  initDepthExp : ℕ
  /-- Depth exponent of `rejC`. -/
  rejDepthExp : ℕ
  /-- Polynomial size bound on `initC`. -/
  sInit : ℕ → ℕ
  /-- Polynomial size bound on `rejC`. -/
  sRej : ℕ → ℕ
  /-- `sInit` is polynomially bounded. -/
  hsInit : PolynomiallyBounded sInit
  /-- `sRej` is polynomially bounded. -/
  hsRej : PolynomiallyBounded sRej
  /-- Depth constant for `initC`. -/
  dInit : ℕ
  /-- Depth constant for `rejC`. -/
  dRej : ℕ
  /-- `initC` size bound. -/
  hsizeInit : ∀ n, (initC n).size ≤ sInit n
  /-- `rejC` size bound. -/
  hsizeRej : ∀ n, (rejC n).size ≤ sRej n
  /-- `initC` polylog depth bound. -/
  hdepthInit : ∀ n, (initC n).depth ≤ dInit * (Nat.log 2 n + 1) ^ initDepthExp
  /-- `rejC` polylog depth bound. -/
  hdepthRej : ∀ n, (rejC n).depth ≤ dRej * (Nat.log 2 n + 1) ^ rejDepthExp
  /-- Soundness and completeness of `(initC, rejC)` via Algorithm 6 (`LLPwithRejection`):
  `B_x` is detectable iff every chain `i` has at least one local state `j` not reachable from any
  initially forbidden state via the reflexive-transitive closure of `rejC`. -/
  hspec : ∀ {n : ℕ} (x : Fin n → Bool),
    Detectable (poset x) (pred x) ↔
      ∀ i : Fin (numChains n), ∃ j : Fin (numLocalStates n),
        ¬ ∃ s : Fin (numChains n * numLocalStates n),
            (initC n).eval interpretation x s = true ∧
            Relation.ReflTransGen
              (fun a b => (rejC n).eval interpretation x (matIdx a b) = true)
              s (stateIdx i j)

namespace EfficientRejectionFamily

/-- The Boolean language decided by an `EfficientRejectionFamily`. -/
@[expose] noncomputable def language (F : EfficientRejectionFamily) : Language Bool :=
  Language.ofSlices fun n x =>
    by classical exact decide (Detectable (F.poset x) (F.pred x))

/-- Membership characterization for `EfficientRejectionFamily.language`. -/
theorem mem_language_iff (F : EfficientRejectionFamily) (w : List Bool) :
    w ∈ F.language ↔
      Detectable (F.poset fun i : Fin w.length => w[i]) (F.pred fun i : Fin w.length => w[i]) := by
  classical
  rw [language, Language.mem_ofSlices, decide_eq_true_eq]

/-- **Section 7 `NC` Theorem for Algorithm 6 (`LLPwithRejection`, `main.tex:1053-1135`)**:
every predicate family with efficient (`NC`) rejection is decidable in
`Cslib.Circuits.Boolean.NC (max (max F.initDepthExp F.rejDepthExp) 2)` — even when the poset
height is polynomial rather than polylogarithmic! -/
theorem language_mem_NC (F : EfficientRejectionFamily) :
    F.language ∈ NC (max (max F.initDepthExp F.rejDepthExp) 2) := by
  let N : ℕ → ℕ := fun n => F.numChains n * F.numLocalStates n
  have hNPoly : PolynomiallyBounded N := F.hchainsPoly.mul F.hstatesPoly
  obtain ⟨Ck, hCk⟩ := clog_le_of_poly_bound F.hchainsPoly
  obtain ⟨Cm, hCm⟩ := clog_le_of_poly_bound F.hstatesPoly
  obtain ⟨CN, hCN⟩ := clog_le_of_poly_bound hNPoly
  let E := max (max F.initDepthExp F.rejDepthExp) 2
  have hE_init : F.initDepthExp ≤ E := (le_max_left _ _).trans (le_max_left _ _)
  have hE_rej : F.rejDepthExp ≤ E := (le_max_right _ _).trans (le_max_left _ _)
  have hE_two : 2 ≤ E := le_max_right _ _
  have hE_one : 1 ≤ E := by omega
  let sTotal : ℕ → ℕ := fun n =>
    F.sInit n + F.sRej n +
    (N n * N n + (CN * (Nat.log 2 n + 1)) * (N n * N n * (3 * (2 * N n + 1) + 1))) +
    N n * ((2 * N n + 1) * 3) +
    (2 * F.numChains n + 1) * ((2 * F.numLocalStates n + 1) * 3 + 3) + 1
  have hlogPoly : PolynomiallyBounded (fun n => Nat.log 2 n + 1) := by
    refine PolynomiallyBounded.of_forall_le 1 1 fun n => ?_
    have hlog := Nat.log_le_self 2 n
    simp only [pow_one, one_mul]
    omega
  have hsTotal : PolynomiallyBounded sTotal := by
    have h2N : PolynomiallyBounded (fun n => 2 * N n + 1) :=
      ((PolynomiallyBounded.const 2).mul hNPoly).add (PolynomiallyBounded.const 1)
    have hN2 : PolynomiallyBounded (fun n => N n * N n) := hNPoly.mul hNPoly
    have h1 : PolynomiallyBounded (fun n => F.sInit n + F.sRej n) := F.hsInit.add F.hsRej
    have h2 : PolynomiallyBounded (fun n =>
        N n * N n + (CN * (Nat.log 2 n + 1)) * (N n * N n * (3 * (2 * N n + 1) + 1))) :=
      hN2.add (((PolynomiallyBounded.const CN).mul hlogPoly).mul
        (hN2.mul (((PolynomiallyBounded.const 3).mul h2N).add (PolynomiallyBounded.const 1))))
    have h3 : PolynomiallyBounded (fun n => N n * ((2 * N n + 1) * 3)) :=
      hNPoly.mul (h2N.mul (PolynomiallyBounded.const 3))
    have h4 : PolynomiallyBounded (fun n =>
        (2 * F.numChains n + 1) * ((2 * F.numLocalStates n + 1) * 3 + 3)) :=
      (((PolynomiallyBounded.const 2).mul F.hchainsPoly).add (PolynomiallyBounded.const 1)).mul
        (((((PolynomiallyBounded.const 2).mul F.hstatesPoly).add (PolynomiallyBounded.const 1)).mul
          (PolynomiallyBounded.const 3)).add (PolynomiallyBounded.const 3))
    exact (((h1.add h2).add h3).add h4).add (PolynomiallyBounded.const 1)
  let D := (Ck + Cm + 4) + (CN + 1) + (F.dInit + (CN * (CN + 2) + 1) + F.dRej)
  refine ⟨D, sTotal, hsTotal, fun n => ?_⟩
  refine ⟨llpRejectionCircuit (F.numChains n) (F.numLocalStates n) (F.initC n) (F.rejC n),
    ?_, ?_, ?_⟩
  · intro x
    funext o
    rw [Subsingleton.elim o 0]
    apply Bool.eq_iff_iff.2
    rw [eval_llpRejectionCircuit]
    change _ ↔ F.language.slice n x = true
    have hslice : F.language.slice n x = true ↔ Detectable (F.poset x) (F.pred x) := by
      unfold language
      rw [Language.slice_ofSlices]
      simp
    rw [hslice, F.hspec x]
  · let L := Nat.log 2 n + 1
    have hLpos : 1 ≤ L := Nat.succ_pos _
    have hL1 : L ≤ L ^ E := by
      simpa using Nat.pow_le_pow_right hLpos hE_one
    have hL2 : L * L ≤ L ^ E := by
      rw [← pow_two]
      exact Nat.pow_le_pow_right hLpos hE_two
    have hL_init : L ^ F.initDepthExp ≤ L ^ E := Nat.pow_le_pow_right hLpos hE_init
    have hL_rej : L ^ F.rejDepthExp ≤ L ^ E := Nat.pow_le_pow_right hLpos hE_rej
    have h1 : Nat.clog 2 (F.numChains n) + Nat.clog 2 (F.numLocalStates n) + 4 ≤
        (Ck + Cm + 4) * L ^ E := by
      have hk : Nat.clog 2 (F.numChains n) ≤ Ck * L := hCk n
      have hm : Nat.clog 2 (F.numLocalStates n) ≤ Cm * L := hCm n
      have h4 : 4 ≤ 4 * L ^ E := by
        have : 1 ≤ L ^ E := Nat.one_le_pow _ _ hLpos
        omega
      calc Nat.clog 2 (F.numChains n) + Nat.clog 2 (F.numLocalStates n) + 4
          ≤ Ck * L + Cm * L + 4 * L ^ E := by omega
        _ ≤ Ck * L ^ E + Cm * L ^ E + 4 * L ^ E := by
            have := Nat.mul_le_mul_left Ck hL1
            have := Nat.mul_le_mul_left Cm hL1
            omega
        _ = (Ck + Cm + 4) * L ^ E := by ring
    have h2 : Nat.clog 2 (N n) + 1 ≤ (CN + 1) * L ^ E := by
      have hN : Nat.clog 2 (N n) ≤ CN * L := hCN n
      have : 1 ≤ L ^ E := Nat.one_le_pow _ _ hLpos
      have := Nat.mul_le_mul_left CN hL1
      nlinarith
    have h3 : max (F.initC n).depth
        ((Nat.clog 2 (N n) * (Nat.clog 2 (N n) + 2) + 1) + (F.rejC n).depth) ≤
        (F.dInit + (CN * (CN + 2) + 1) + F.dRej) * L ^ E := by
      have hinitD : (F.initC n).depth ≤ F.dInit * L ^ E :=
        (F.hdepthInit n).trans (Nat.mul_le_mul_left F.dInit hL_init)
      have hrejD : (F.rejC n).depth ≤ F.dRej * L ^ E :=
        (F.hdepthRej n).trans (Nat.mul_le_mul_left F.dRej hL_rej)
      have hrtD : Nat.clog 2 (N n) * (Nat.clog 2 (N n) + 2) + 1 ≤
          (CN * (CN + 2) + 1) * L ^ E := by
        have hN := hCN n
        have hsq : Nat.clog 2 (N n) * (Nat.clog 2 (N n) + 2) ≤ (CN * (CN + 2)) * (L * L) := by
          have ha : Nat.clog 2 (N n) ≤ CN * L := hN
          have hb : Nat.clog 2 (N n) + 2 ≤ (CN + 2) * L := by nlinarith
          calc Nat.clog 2 (N n) * (Nat.clog 2 (N n) + 2)
              ≤ (CN * L) * ((CN + 2) * L) := Nat.mul_le_mul ha hb
            _ = (CN * (CN + 2)) * (L * L) := by ring
        have hsqE : Nat.clog 2 (N n) * (Nat.clog 2 (N n) + 2) ≤ (CN * (CN + 2)) * L ^ E :=
          hsq.trans (Nat.mul_le_mul_left _ hL2)
        have h1E : 1 ≤ L ^ E := Nat.one_le_pow _ _ hLpos
        nlinarith
      refine max_le ?_ ?_
      · nlinarith
      · nlinarith
    calc (llpRejectionCircuit (F.numChains n) (F.numLocalStates n) (F.initC n) (F.rejC n)).depth
        ≤ (Nat.clog 2 (F.numChains n) + Nat.clog 2 (F.numLocalStates n) + 4) +
            (Nat.clog 2 (N n) + 1) +
            max (F.initC n).depth
              ((Nat.clog 2 (N n) * (Nat.clog 2 (N n) + 2) + 1) + (F.rejC n).depth) :=
          depth_llpRejectionCircuit_le _ _ _ _
      _ ≤ (Ck + Cm + 4) * L ^ E + (CN + 1) * L ^ E +
            (F.dInit + (CN * (CN + 2) + 1) + F.dRej) * L ^ E :=
          Nat.add_le_add (Nat.add_le_add h1 h2) h3
      _ = D * L ^ E := by dsimp only [D]; ring
  · have hsz := size_llpRejectionCircuit_le (F.numChains n) (F.numLocalStates n)
      (F.initC n) (F.rejC n)
    have hN := hCN n
    have hsi := F.hsizeInit n
    have hsr := F.hsizeRej n
    have hmul : Nat.clog 2 (N n) * (N n * N n * (3 * (2 * N n + 1) + 1)) ≤
        (CN * (Nat.log 2 n + 1)) * (N n * N n * (3 * (2 * N n + 1) + 1)) :=
      Nat.mul_le_mul_right _ hN
    dsimp only [sTotal, N] at hmul ⊢
    omega

end EfficientRejectionFamily

/-! ## Application 1: Conjunctive Predicates `B_conj` & `B_fconj` (`main.tex:956, 1061-1075`) -/

section ConjunctivePredicates

variable {n : ℕ} (P : ChainPoset n) (localPred : ∀ i : Fin n, Fin (P.chainLen i + 1) → Prop)

/-- **Conjunctive Predicate `B_conj` (`main.tex:1062`)**: `B_conj(G) ↔ l₁(G[1]) ∧ ⋯ ∧ lₙ(G[n])`. -/
@[expose] def B_conj (G : P.Ideal) : Prop :=
  ∀ i : Fin n, localPred i ⟨P.coord G i, Nat.lt_succ_of_le (P.coord_le_chainLen G i)⟩

/-- **First-Consistent-Cut Conjunctive Predicate `B_fconj` (`main.tex:1065`)**:
the solitary least-solution predicate derived from `B_conj`. -/
@[expose] def B_fconj : P.Ideal → Prop :=
  leastPredicate P (B_conj P localPred)

/-- `B_conj` is lattice-linear (closed under meets, `main.tex:956, 1061-1065`). -/
theorem isLatticeLinear_B_conj : IsLatticeLinear P (B_conj P localPred) := by
  intro G H hG hH i
  have hmin := P.coord_inf G H i
  rcases le_total (P.coord G i) (P.coord H i) with hle | hle
  · have heq : (⟨P.coord (G ⊓ H) i, Nat.lt_succ_of_le (P.coord_le_chainLen (G ⊓ H) i)⟩ :
        Fin (P.chainLen i + 1)) =
        ⟨P.coord G i, Nat.lt_succ_of_le (P.coord_le_chainLen G i)⟩ :=
      Fin.ext (hmin.trans (min_eq_left hle))
    rw [heq]
    exact hG i
  · have heq : (⟨P.coord (G ⊓ H) i, Nat.lt_succ_of_le (P.coord_le_chainLen (G ⊓ H) i)⟩ :
        Fin (P.chainLen i + 1)) =
        ⟨P.coord H i, Nat.lt_succ_of_le (P.coord_le_chainLen H i)⟩ :=
      Fin.ext (hmin.trans (min_eq_right hle))
    rw [heq]
    exact hH i

/-- `B_conj` is also dual-lattice-linear (closed under joins, `main.tex:956`). -/
theorem isDualLatticeLinear_B_conj : IsDualLatticeLinear P (B_conj P localPred) := by
  intro G H hG hH i
  have hmax := P.coord_sup G H i
  rcases le_total (P.coord G i) (P.coord H i) with hle | hle
  · have heq : (⟨P.coord (G ⊔ H) i, Nat.lt_succ_of_le (P.coord_le_chainLen (G ⊔ H) i)⟩ :
        Fin (P.chainLen i + 1)) =
        ⟨P.coord H i, Nat.lt_succ_of_le (P.coord_le_chainLen H i)⟩ :=
      Fin.ext (hmax.trans (max_eq_right hle))
    rw [heq]
    exact hH i
  · have heq : (⟨P.coord (G ⊔ H) i, Nat.lt_succ_of_le (P.coord_le_chainLen (G ⊔ H) i)⟩ :
        Fin (P.chainLen i + 1)) =
        ⟨P.coord G i, Nat.lt_succ_of_le (P.coord_le_chainLen G i)⟩ :=
      Fin.ext (hmax.trans (max_eq_left hle))
    rw [heq]
    exact hG i

/-- `B_fconj` is solitary (`main.tex:1063-1065`). -/
theorem isSolitary_B_fconj : IsSolitary P (B_fconj P localPred) :=
  isSolitary_leastPredicate P (B_conj P localPred)

/-- Initial forbidden states for `B_conj`: chain `i` is forbidden initially iff `¬ localPred i 0`.
-/
@[expose] def conjInitForb (i : Fin n) : Prop :=
  ¬ localPred i ⟨0, Nat.zero_lt_succ _⟩

/-- Explicit local + causal rejection relation for `B_conj` (`main.tex:1068-1075`):
1. downward closure on the same chain: `(i, k)` rejects `(i, k')` for `k' ≤ k`,
2. local-predicate step: `(i, k)` rejects `(i, k + 1)` whenever `¬ localPred i (k + 1)`,
3. causal dependency: `(i, k)` rejects `(j, ℓ)` whenever some element `x` of rank `k` on chain `i`
   causally depends on an element `y ≤ x` of rank `ℓ` on chain `j`. -/
@[expose] def conjRejects (s t : LocalCoord P) : Prop :=
  (s.1 = t.1 ∧ t.2.val ≤ s.2.val) ∨
  (s.1 = t.1 ∧ t.2.val = s.2.val + 1 ∧ ¬ localPred t.1 t.2) ∨
  (∃ x y : P.Elem, P.chain x = s.1 ∧ chainRank P x = s.2.val ∧
    P.chain y = t.1 ∧ chainRank P y = t.2.val ∧ y ≤ x)

theorem conjInitForb_sound (i : Fin n) (h : conjInitForb P localPred i) :
    IsForbidden P (B_conj P localPred) i ⊥ := by
  intro H _ hcoord hBH
  have h0 : P.coord H i = 0 := hcoord.trans (P.coord_bot i)
  have hloc := hBH i
  have heq : (⟨P.coord H i, Nat.lt_succ_of_le (P.coord_le_chainLen H i)⟩ :
      Fin (P.chainLen i + 1)) = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext h0
  rw [heq] at hloc
  exact h hloc

theorem conjRejects_subset_rejects (s t : LocalCoord P)
    (h : conjRejects P localPred s t) :
    Rejects P (B_conj P localPred) s t := by
  intro hs
  rw [allBelowForbidden_iff] at hs ⊢
  intro H hBH
  have hsH : s.2.val < P.coord H s.1 := hs H hBH
  rcases h with ⟨hchain, hle⟩ | ⟨hchain, hsucc, hnotloc⟩ | ⟨x, y, hcx, hrx, hcy, hry, hyx⟩
  · have hceq : P.coord H s.1 = P.coord H t.1 := congrArg (P.coord H) hchain
    omega
  · have hceq : P.coord H s.1 = P.coord H t.1 := congrArg (P.coord H) hchain
    have hge : t.2.val ≤ P.coord H t.1 := by omega
    rcases eq_or_lt_of_le hge with heq | hlt
    · exfalso
      have hloc := hBH t.1
      have hfin : (⟨P.coord H t.1, Nat.lt_succ_of_le (P.coord_le_chainLen H t.1)⟩ :
          Fin (P.chainLen t.1 + 1)) = t.2 := Fin.ext heq.symm
      rw [hfin] at hloc
      exact hnotloc hloc
    · exact hlt
  · have hxH : x ∈ H := (mem_iff_chainRank_lt_coord P).2 (by rw [hcx, hrx]; exact hsH)
    have hyH : y ∈ H := H.lower hyx hxH
    have hlt := (mem_iff_chainRank_lt_coord P).1 hyH
    rwa [hcy, hry] at hlt

/-- **Exact Completeness of Algorithm 6 (`LLPwithRejection`) for Conjunctive Predicates
(`main.tex:1061-1075, 1114-1135`)**:
running `llpRejectionCoord` with `(conjInitForb, conjRejects)` returns `some v` iff `B_conj` is
detectable, and in that case `v` is the coordinate vector of the unique least consistent cut
satisfying `B_fconj`! -/
theorem llpRejection_B_conj_complete :
    ((llpRejectionCoord P (conjInitForb P localPred) (conjRejects P localPred)).isSome ↔
      Detectable P (B_conj P localPred)) ∧
    (∀ v, llpRejectionCoord P (conjInitForb P localPred) (conjRejects P localPred) = some v →
      ∃ G : P.Ideal, (∀ i : Fin n, P.coord G i = v i) ∧ B_fconj P localPred G) := by
  have hsound := llpRejectionCoord_sound (conjInitForb_sound P localPred)
    (conjRejects_subset_rejects P localPred)
  have hsome_sol : ∀ v,
      llpRejectionCoord P (conjInitForb P localPred) (conjRejects P localPred) = some v →
      ∃ G : P.Ideal, (∀ i : Fin n, P.coord G i = v i) ∧ B_fconj P localPred G := by
    intro v hv
    obtain ⟨hle, hnotRej, hbelowRej, hlower⟩ := hsound.2 v hv
    have hdown : ∀ x y : P.Elem, y ≤ x → chainRank P x < v (P.chain x) →
        chainRank P y < v (P.chain y) := by
      intro x y hyx hrx_lt
      have hxlt : chainRank P x < P.chainLen (P.chain x) + 1 :=
        Nat.lt_succ_of_lt (chainRank_lt_chainLen P x)
      have hylt : chainRank P y < P.chainLen (P.chain y) + 1 :=
        Nat.lt_succ_of_lt (chainRank_lt_chainLen P y)
      have hxrej : rejectedBy P (conjInitForb P localPred) (conjRejects P localPred)
          ⟨P.chain x, ⟨chainRank P x, hxlt⟩⟩ := hbelowRej (P.chain x) ⟨chainRank P x, hxlt⟩ hrx_lt
      obtain ⟨i₀, hi₀, hrt⟩ := hxrej
      have hstep : conjRejects P localPred
          ⟨P.chain x, ⟨chainRank P x, hxlt⟩⟩ ⟨P.chain y, ⟨chainRank P y, hylt⟩⟩ :=
        Or.inr (Or.inr ⟨x, y, rfl, rfl, rfl, rfl, hyx⟩)
      by_contra hnotlt
      have hle_y : v (P.chain y) ≤ chainRank P y := Nat.le_of_not_lt hnotlt
      have hvlt : v (P.chain y) < P.chainLen (P.chain y) + 1 := Nat.lt_succ_of_le (hle (P.chain y))
      have hstep_down : conjRejects P localPred
          ⟨P.chain y, ⟨chainRank P y, hylt⟩⟩ ⟨P.chain y, ⟨v (P.chain y), hvlt⟩⟩ :=
        Or.inl ⟨rfl, hle_y⟩
      exact hnotRej (P.chain y) ⟨v (P.chain y), hvlt⟩ rfl
        ⟨i₀, hi₀, (hrt.tail hstep).tail hstep_down⟩
    obtain ⟨G, hGcoord⟩ := exists_ideal_of_coord_vector P v hle hdown
    refine ⟨G, hGcoord, ?_, ?_⟩
    · intro i
      have heq_fin : (⟨P.coord G i, Nat.lt_succ_of_le (P.coord_le_chainLen G i)⟩ :
          Fin (P.chainLen i + 1)) = ⟨v i, Nat.lt_succ_of_le (hle i)⟩ := Fin.ext (hGcoord i)
      rw [heq_fin]
      by_contra hnotloc
      cases hv_eq : v i with
      | zero =>
        have hinit_i : conjInitForb P localPred i := by
          unfold conjInitForb
          have hfin : (⟨v i, Nat.lt_succ_of_le (hle i)⟩ : Fin (P.chainLen i + 1)) =
              ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hv_eq
          rwa [hfin] at hnotloc
        have hrej0 : rejectedBy P (conjInitForb P localPred) (conjRejects P localPred)
            ⟨i, ⟨v i, Nat.lt_succ_of_le (hle i)⟩⟩ := by
          have hfin : (⟨v i, Nat.lt_succ_of_le (hle i)⟩ : Fin (P.chainLen i + 1)) =
              ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hv_eq
          rw [hfin]
          exact ⟨i, hinit_i, Relation.ReflTransGen.refl⟩
        exact hnotRej i ⟨v i, Nat.lt_succ_of_le (hle i)⟩ rfl hrej0
      | succ k =>
        have hklt : k < P.chainLen i + 1 := by have := hle i; omega
        have hkrej : rejectedBy P (conjInitForb P localPred) (conjRejects P localPred)
            ⟨i, ⟨k, hklt⟩⟩ := hbelowRej i ⟨k, hklt⟩ (by change k < v i; omega)
        obtain ⟨i₀, hi₀, hrt⟩ := hkrej
        have hstep : conjRejects P localPred
            ⟨i, ⟨k, hklt⟩⟩ ⟨i, ⟨v i, Nat.lt_succ_of_le (hle i)⟩⟩ :=
          Or.inr (Or.inl ⟨rfl, hv_eq, hnotloc⟩)
        exact hnotRej i ⟨v i, Nat.lt_succ_of_le (hle i)⟩ rfl ⟨i₀, hi₀, hrt.tail hstep⟩
    · intro H hBH
      refine P.le_iff_coord_le.2 fun i => ?_
      rw [hGcoord i]
      exact hlower H hBH i
  refine ⟨?_, hsome_sol⟩
  constructor
  · intro hsome
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hsome
    obtain ⟨G, -, hBG, -⟩ := hsome_sol v hv
    exact ⟨G, hBG⟩
  · intro hdet
    cases hres : llpRejectionCoord P (conjInitForb P localPred) (conjRejects P localPred) with
    | none => exact absurd hdet (hsound.1 hres)
    | some _ => simp

end ConjunctivePredicates

/-! ## Application 2: Graph Reachability (`main.tex:1140-1165`) -/

section GraphReachability

/-- **Graph Traversal Predicate `B_traverse` (`main.tex:1146`)**:
`G[v₀] = 1 ∧ ∀ u v, A u v = true → G[u] ≤ G[v]` on the Boolean lattice `boolLattice n`. -/
@[expose] def B_traverse {n : ℕ} (A : Fin n → Fin n → Bool) (v₀ : Fin n)
    (G : (ChainPoset.boolLattice n).Ideal) : Prop :=
  (ChainPoset.boolLattice n).coord G v₀ = 1 ∧
  ∀ u v : Fin n, A u v = true →
    (ChainPoset.boolLattice n).coord G u ≤ (ChainPoset.boolLattice n).coord G v

/-- `B_traverse` is lattice-linear (`main.tex:1147`). -/
theorem isLatticeLinear_B_traverse {n : ℕ} (A : Fin n → Fin n → Bool) (v₀ : Fin n) :
    IsLatticeLinear (ChainPoset.boolLattice n) (B_traverse A v₀) := by
  intro G H hG hH
  refine ⟨?_, fun u v huv => ?_⟩
  · rw [(ChainPoset.boolLattice n).coord_inf, hG.1, hH.1, min_self]
  · rw [(ChainPoset.boolLattice n).coord_inf, (ChainPoset.boolLattice n).coord_inf]
    exact min_le_min (hG.2 u v huv) (hH.2 u v huv)

/-- The unique least solution of `B_traverse A v₀` is the exact set of vertices reachable from `v₀`
(`main.tex:1144-1147`). -/
theorem leastPredicate_B_traverse_iff {n : ℕ} (A : Fin n → Fin n → Bool) (v₀ : Fin n)
    (G : (ChainPoset.boolLattice n).Ideal) :
    leastPredicate (ChainPoset.boolLattice n) (B_traverse A v₀) G ↔
      ∀ v : Fin n, (ChainPoset.boolLattice n).coord G v = 1 ↔
        Relation.ReflTransGen (fun a b => A a b = true) v₀ v := by
  classical
  let reachSet : Finset (Fin n) :=
    Finset.univ.filter fun v => Relation.ReflTransGen (fun a b => A a b = true) v₀ v
  let G_reach : (ChainPoset.boolLattice n).Ideal :=
    (ChainPoset.boolLatticeEquivFinset n).symm reachSet
  have hcoord_reach : ∀ v : Fin n,
      (ChainPoset.boolLattice n).coord G_reach v = 1 ↔
        Relation.ReflTransGen (fun a b => A a b = true) v₀ v := by
    intro v
    rw [← ChainPoset.mem_boolLatticeEquivFinset_iff]
    dsimp only [G_reach]
    rw [OrderIso.apply_symm_apply]
    simp [reachSet]
  have hB_reach : B_traverse A v₀ G_reach := by
    refine ⟨(hcoord_reach v₀).2 Relation.ReflTransGen.refl, fun u v huv => ?_⟩
    by_cases hu : (ChainPoset.boolLattice n).coord G_reach u = 1
    · have hv1 : (ChainPoset.boolLattice n).coord G_reach v = 1 :=
        (hcoord_reach v).2 (((hcoord_reach u).1 hu).tail huv)
      omega
    · have hle := (ChainPoset.boolLattice n).coord_le_chainLen G_reach u
      have hlen : (ChainPoset.boolLattice n).chainLen u = 1 := ChainPoset.productChains_chainLen _ u
      omega
  have hleast_reach : leastPredicate (ChainPoset.boolLattice n) (B_traverse A v₀) G_reach := by
    refine ⟨hB_reach, fun H hBH => ((ChainPoset.boolLattice n).le_iff_coord_le).2 fun v => ?_⟩
    by_cases hv : (ChainPoset.boolLattice n).coord G_reach v = 1
    · have hrt : Relation.ReflTransGen (fun a b => A a b = true) v₀ v := (hcoord_reach v).1 hv
      have hH_all : ∀ w : Fin n, Relation.ReflTransGen (fun a b => A a b = true) v₀ w →
          (ChainPoset.boolLattice n).coord H w = 1 := by
        intro w hw
        induction hw with
        | refl => exact hBH.1
        | @tail b c _ hstep ih =>
          have hle := hBH.2 b c hstep
          have hmax := (ChainPoset.boolLattice n).coord_le_chainLen H c
          have hlen : (ChainPoset.boolLattice n).chainLen c = 1 :=
            ChainPoset.productChains_chainLen _ c
          omega
      have hH1 := hH_all v hrt
      omega
    · have hle := (ChainPoset.boolLattice n).coord_le_chainLen G_reach v
      have hlen : (ChainPoset.boolLattice n).chainLen v = 1 := ChainPoset.productChains_chainLen _ v
      omega
  constructor
  · intro hG
    have heq : G = G_reach := isSolitary_leastPredicate _ _ G G_reach hG hleast_reach
    rw [heq]
    exact hcoord_reach
  · intro hiff
    have heq : G = G_reach := (ChainPoset.boolLattice n).ext_coord fun v => by
      have h1 := (ChainPoset.boolLattice n).coord_le_chainLen G v
      have h2 := (ChainPoset.boolLattice n).coord_le_chainLen G_reach v
      have hlen : (ChainPoset.boolLattice n).chainLen v = 1 := ChainPoset.productChains_chainLen _ v
      by_cases hr : Relation.ReflTransGen (fun a b => A a b = true) v₀ v
      · rw [(hiff v).2 hr, (hcoord_reach v).2 hr]
      · have hG0 : (ChainPoset.boolLattice n).coord G v ≠ 1 := fun h => hr ((hiff v).1 h)
        have hR0 : (ChainPoset.boolLattice n).coord G_reach v ≠ 1 :=
          fun h => hr ((hcoord_reach v).1 h)
        omega
    rw [heq]
    exact hleast_reach

/-- **Graph Transitive Closure Predicate `B_closure` (`main.tex:1154, 1164`)**:
on the `n²`-chain Boolean lattice `boolLattice (n * n)`, `G[i, j] = 1` whenever `A[i, j] = 1` or
there exists `k` with `G[i, k] = 1 ∧ G[k, j] = 1`. -/
@[expose] def B_closure {n : ℕ} (A : Fin n → Fin n → Bool)
    (G : (ChainPoset.boolLattice (n * n)).Ideal) : Prop :=
  ∀ i j : Fin n,
    (A i j = true → (ChainPoset.boolLattice (n * n)).coord G (matIdx i j) = 1) ∧
    (∀ k : Fin n,
      (ChainPoset.boolLattice (n * n)).coord G (matIdx i k) = 1 →
      (ChainPoset.boolLattice (n * n)).coord G (matIdx k j) = 1 →
      (ChainPoset.boolLattice (n * n)).coord G (matIdx i j) = 1)

/-- `B_closure` is lattice-linear (`main.tex:1158-1164`). -/
theorem isLatticeLinear_B_closure {n : ℕ} (A : Fin n → Fin n → Bool) :
    IsLatticeLinear (ChainPoset.boolLattice (n * n)) (B_closure A) := by
  intro G H hG hH i j
  refine ⟨fun hA => ?_, fun k hik hkj => ?_⟩
  · rw [(ChainPoset.boolLattice (n * n)).coord_inf, (hG i j).1 hA, (hH i j).1 hA, min_self]
  · rw [(ChainPoset.boolLattice (n * n)).coord_inf] at hik hkj ⊢
    have hGik : (ChainPoset.boolLattice (n * n)).coord G (matIdx i k) = 1 := by
      have := (ChainPoset.boolLattice (n * n)).coord_le_chainLen G (matIdx i k)
      have hlen : (ChainPoset.boolLattice (n * n)).chainLen (matIdx i k) = 1 :=
        ChainPoset.productChains_chainLen _ _
      omega
    have hHik : (ChainPoset.boolLattice (n * n)).coord H (matIdx i k) = 1 := by
      have := (ChainPoset.boolLattice (n * n)).coord_le_chainLen H (matIdx i k)
      have hlen : (ChainPoset.boolLattice (n * n)).chainLen (matIdx i k) = 1 :=
        ChainPoset.productChains_chainLen _ _
      omega
    have hGkj : (ChainPoset.boolLattice (n * n)).coord G (matIdx k j) = 1 := by
      have := (ChainPoset.boolLattice (n * n)).coord_le_chainLen G (matIdx k j)
      have hlen : (ChainPoset.boolLattice (n * n)).chainLen (matIdx k j) = 1 :=
        ChainPoset.productChains_chainLen _ _
      omega
    have hHkj : (ChainPoset.boolLattice (n * n)).coord H (matIdx k j) = 1 := by
      have := (ChainPoset.boolLattice (n * n)).coord_le_chainLen H (matIdx k j)
      have hlen : (ChainPoset.boolLattice (n * n)).chainLen (matIdx k j) = 1 :=
        ChainPoset.productChains_chainLen _ _
      omega
    rw [(hG i j).2 k hGik hGkj, (hH i j).2 k hHik hHkj, min_self]

/-- **Exact Transitive-Closure Characterization of `B_closure` (`main.tex:1153-1164`)**:
the unique least ideal satisfying `B_closure A` has `G[i, j] = 1 ↔ Relation.TransGen A i j`. -/
theorem leastPredicate_B_closure_iff {n : ℕ} (A : Fin n → Fin n → Bool)
    (G : (ChainPoset.boolLattice (n * n)).Ideal) :
    leastPredicate (ChainPoset.boolLattice (n * n)) (B_closure A) G ↔
      ∀ i j : Fin n, (ChainPoset.boolLattice (n * n)).coord G (matIdx i j) = 1 ↔
        Relation.TransGen (fun a b => A a b = true) i j := by
  classical
  let tcSet : Finset (Fin (n * n)) :=
    Finset.univ.filter fun idx =>
      Relation.TransGen (fun a b => A a b = true) (matUnidx idx).1 (matUnidx idx).2
  let G_tc : (ChainPoset.boolLattice (n * n)).Ideal :=
    (ChainPoset.boolLatticeEquivFinset (n * n)).symm tcSet
  have hcoord_tc : ∀ i j : Fin n,
      (ChainPoset.boolLattice (n * n)).coord G_tc (matIdx i j) = 1 ↔
        Relation.TransGen (fun a b => A a b = true) i j := by
    intro i j
    rw [← ChainPoset.mem_boolLatticeEquivFinset_iff]
    dsimp only [G_tc]
    rw [OrderIso.apply_symm_apply]
    simp [tcSet]
  have hB_tc : B_closure A G_tc := by
    intro i j
    refine ⟨fun hA => (hcoord_tc i j).2 (Relation.TransGen.single hA), fun k hik hkj => ?_⟩
    exact (hcoord_tc i j).2 (((hcoord_tc i k).1 hik).trans ((hcoord_tc k j).1 hkj))
  have hleast_tc : leastPredicate (ChainPoset.boolLattice (n * n)) (B_closure A) G_tc := by
    refine ⟨hB_tc, fun H hBH => ((ChainPoset.boolLattice (n * n)).le_iff_coord_le).2 fun idx => ?_⟩
    have hidx_eq : idx = matIdx (matUnidx idx).1 (matUnidx idx).2 := (matIdx_matUnidx idx).symm
    rw [hidx_eq]
    set i := (matUnidx idx).1
    set j := (matUnidx idx).2
    by_cases h1 : (ChainPoset.boolLattice (n * n)).coord G_tc (matIdx i j) = 1
    · have htg : Relation.TransGen (fun a b => A a b = true) i j := (hcoord_tc i j).1 h1
      have hH_all : ∀ j' : Fin n, Relation.TransGen (fun a b => A a b = true) i j' →
          (ChainPoset.boolLattice (n * n)).coord H (matIdx i j') = 1 := by
        intro j' h
        induction h with
        | single hA => exact (hBH _ _).1 hA
        | tail _ hA ih => exact (hBH _ _).2 _ ih ((hBH _ _).1 hA)
      have hH1 := hH_all j htg
      omega
    · have hle := (ChainPoset.boolLattice (n * n)).coord_le_chainLen G_tc (matIdx i j)
      have hlen : (ChainPoset.boolLattice (n * n)).chainLen (matIdx i j) = 1 :=
        ChainPoset.productChains_chainLen _ _
      omega
  constructor
  · intro hG
    have heq : G = G_tc := isSolitary_leastPredicate _ _ G G_tc hG hleast_tc
    rw [heq]
    exact hcoord_tc
  · intro hiff
    have heq : G = G_tc := (ChainPoset.boolLattice (n * n)).ext_coord fun idx => by
      have hidx_eq : idx = matIdx (matUnidx idx).1 (matUnidx idx).2 := (matIdx_matUnidx idx).symm
      rw [hidx_eq]
      set i := (matUnidx idx).1
      set j := (matUnidx idx).2
      have h1 := (ChainPoset.boolLattice (n * n)).coord_le_chainLen G (matIdx i j)
      have h2 := (ChainPoset.boolLattice (n * n)).coord_le_chainLen G_tc (matIdx i j)
      have hlen : (ChainPoset.boolLattice (n * n)).chainLen (matIdx i j) = 1 :=
        ChainPoset.productChains_chainLen _ _
      by_cases hr : Relation.TransGen (fun a b => A a b = true) i j
      · rw [(hiff i j).2 hr, (hcoord_tc i j).2 hr]
      · have hG0 : (ChainPoset.boolLattice (n * n)).coord G (matIdx i j) ≠ 1 :=
          fun h => hr ((hiff i j).1 h)
        have hT0 : (ChainPoset.boolLattice (n * n)).coord G_tc (matIdx i j) ≠ 1 :=
          fun h => hr ((hcoord_tc i j).1 h)
        omega
    rw [heq]
    exact hleast_tc

/-- **Paper Claim (`main.tex:1158-1161`)**: whenever `A i j = true`, local state `(G[k, i] = 0)`
rejects local state `(G[k, j] = 0)` for `B_closure A`. -/
theorem closure_rejects_of_edge {n : ℕ} (A : Fin n → Fin n → Bool) {i j : Fin n}
    (hA : A i j = true) (k : Fin n) :
    Rejects (ChainPoset.boolLattice (n * n)) (B_closure A)
      ⟨matIdx k i, ⟨0, Nat.zero_lt_succ _⟩⟩
      ⟨matIdx k j, ⟨0, Nat.zero_lt_succ _⟩⟩ := by
  intro hki
  rw [allBelowForbidden_iff] at hki ⊢
  intro H hBH
  have hki_pos : 0 < (ChainPoset.boolLattice (n * n)).coord H (matIdx k i) := hki H hBH
  have hki_le := (ChainPoset.boolLattice (n * n)).coord_le_chainLen H (matIdx k i)
  have hlen : (ChainPoset.boolLattice (n * n)).chainLen (matIdx k i) = 1 :=
    ChainPoset.productChains_chainLen _ _
  have hki_1 : (ChainPoset.boolLattice (n * n)).coord H (matIdx k i) = 1 := by omega
  have hij_1 : (ChainPoset.boolLattice (n * n)).coord H (matIdx i j) = 1 := (hBH i j).1 hA
  have hkj_1 : (ChainPoset.boolLattice (n * n)).coord H (matIdx k j) = 1 :=
    (hBH k j).2 i hki_1 hij_1
  dsimp only
  omega

/-- **Explicit Efficient Rejection for `B_closure` (`main.tex:1158-1164`)**:
with `initForb (matIdx i j) ↔ A i j = true` and `R ((k, i), 0) ((k, j), 0) ↔ A i j = true`,
Algorithm 6 (`llpRejectionCoord`) always returns `some v` with
`v (matIdx i j) = 1 ↔ Relation.TransGen (fun a b => A a b = true) i j`, i.e., the unique least
solution of `B_closure A`! -/
theorem llpRejection_B_closure_complete {n : ℕ} (A : Fin n → Fin n → Bool) :
    let initForb : Fin (n * n) → Prop := fun idx => A (matUnidx idx).1 (matUnidx idx).2 = true
    let R : LocalCoord (ChainPoset.boolLattice (n * n)) →
        LocalCoord (ChainPoset.boolLattice (n * n)) → Prop := fun s t =>
      s.2.val = 0 ∧ t.2.val = 0 ∧
      (matUnidx s.1).1 = (matUnidx t.1).1 ∧ A (matUnidx s.1).2 (matUnidx t.1).2 = true
    ∃ v : Fin (n * n) → ℕ,
      llpRejectionCoord (ChainPoset.boolLattice (n * n)) initForb R = some v ∧
      ∀ i j : Fin n, v (matIdx i j) = 1 ↔ Relation.TransGen (fun a b => A a b = true) i j := by
  classical
  let P := ChainPoset.boolLattice (n * n)
  let initForb : Fin (n * n) → Prop := fun idx => A (matUnidx idx).1 (matUnidx idx).2 = true
  let R : LocalCoord P → LocalCoord P → Prop := fun s t =>
    s.2.val = 0 ∧ t.2.val = 0 ∧
    (matUnidx s.1).1 = (matUnidx t.1).1 ∧ A (matUnidx s.1).2 (matUnidx t.1).2 = true
  have hinit : ∀ idx, initForb idx → IsForbidden P (B_closure A) idx ⊥ := by
    intro idx hA H _ hcoord hBH
    have h1 : P.coord H idx = 1 := by
      have := (hBH (matUnidx idx).1 (matUnidx idx).2).1 hA
      rwa [matIdx_matUnidx] at this
    rw [P.coord_bot] at hcoord
    omega
  have hzero_eq : ∀ {a b : Fin (n * n)} (ha : 0 < P.chainLen a + 1) (hb : 0 < P.chainLen b + 1),
      a = b → (⟨a, ⟨0, ha⟩⟩ : LocalCoord P) = ⟨b, ⟨0, hb⟩⟩ := by
    rintro a _ _ _ rfl
    rfl
  have hR : ∀ s t, R s t → Rejects P (B_closure A) s t := by
    rintro ⟨idx₁, ⟨a₁, ha₁⟩⟩ ⟨idx₂, ⟨a₂, ha₂⟩⟩ ⟨rfl, rfl, hrow, hedge⟩
    have hs_eq : (⟨idx₁, ⟨0, ha₁⟩⟩ : LocalCoord P) =
        ⟨matIdx (matUnidx idx₁).1 (matUnidx idx₁).2, ⟨0, Nat.zero_lt_succ _⟩⟩ :=
      hzero_eq _ _ (matIdx_matUnidx idx₁).symm
    have ht_eq : (⟨idx₂, ⟨0, ha₂⟩⟩ : LocalCoord P) =
        ⟨matIdx (matUnidx idx₁).1 (matUnidx idx₂).2, ⟨0, Nat.zero_lt_succ _⟩⟩ := by
      have hEq : matIdx (matUnidx idx₁).1 (matUnidx idx₂).2 = idx₂ := by
        rw [hrow, matIdx_matUnidx]
      exact hzero_eq _ _ hEq.symm
    rw [hs_eq, ht_eq]
    exact closure_rejects_of_edge A hedge (matUnidx idx₁).1
  have hrej0_iff : ∀ i j : Fin n,
      rejectedBy P initForb R ⟨matIdx i j, ⟨0, Nat.zero_lt_succ _⟩⟩ ↔
        Relation.TransGen (fun a b => A a b = true) i j := by
    intro i j
    constructor
    · rintro ⟨idx₀, hA₀, hrt⟩
      have hgen : ∀ t : LocalCoord P,
          Relation.ReflTransGen R ⟨idx₀, ⟨0, Nat.zero_lt_succ _⟩⟩ t →
          t.2.val = 0 ∧ (matUnidx t.1).1 = (matUnidx idx₀).1 ∧
          Relation.ReflTransGen (fun a b => A a b = true) (matUnidx idx₀).2 (matUnidx t.1).2 := by
        intro t ht
        induction ht with
        | refl => exact ⟨rfl, rfl, Relation.ReflTransGen.refl⟩
        | tail _ hstep ih =>
          exact ⟨hstep.2.1, hstep.2.2.1.symm.trans ih.2.1, ih.2.2.tail hstep.2.2.2⟩
      obtain ⟨_, hrow, hrt_graph⟩ := hgen _ hrt
      rw [matUnidx_matIdx] at hrow hrt_graph
      dsimp only [initForb] at hA₀
      rw [← hrow] at hA₀
      exact Relation.TransGen.head' hA₀ hrt_graph
    · intro htg
      induction htg with
      | @single b hA =>
        refine ⟨matIdx i b, ?_, Relation.ReflTransGen.refl⟩
        dsimp only [initForb]
        rw [matUnidx_matIdx]
        exact hA
      | @tail b c _ hbc ih =>
        obtain ⟨idx₀, hA₀, hrt⟩ := ih
        refine ⟨idx₀, hA₀, hrt.tail ?_⟩
        refine ⟨rfl, rfl, ?_, ?_⟩
        · simp [matUnidx_matIdx]
        · simp [matUnidx_matIdx, hbc]
  have hsound := llpRejectionCoord_sound hinit hR
  have hdet : Detectable P (B_closure A) :=
    ⟨⊤, fun i j => ⟨fun _ => by rw [P.coord_top]; exact ChainPoset.productChains_chainLen _ _,
      fun _ _ _ => by rw [P.coord_top]; exact ChainPoset.productChains_chainLen _ _⟩⟩
  cases hres : llpRejectionCoord P initForb R with
  | none => exact absurd hdet (hsound.1 hres)
  | some v =>
    refine ⟨v, hres, fun i j => ?_⟩
    obtain ⟨hle, hnotRej, hbelowRej, _⟩ := hsound.2 v hres
    have hlen : P.chainLen (matIdx i j) = 1 := ChainPoset.productChains_chainLen _ _
    have hle1 : v (matIdx i j) ≤ 1 := (hle (matIdx i j)).trans_eq hlen
    constructor
    · intro hv1
      have h0 : (⟨0, Nat.zero_lt_succ _⟩ : Fin (P.chainLen (matIdx i j) + 1)).val <
          v (matIdx i j) := by
        change 0 < v (matIdx i j)
        omega
      exact (hrej0_iff i j).1 (hbelowRej (matIdx i j) ⟨0, Nat.zero_lt_succ _⟩ h0)
    · intro htg
      have hrej0 := (hrej0_iff i j).2 htg
      by_contra hne1
      have hv0 : v (matIdx i j) = 0 := by omega
      exact hnotRej (matIdx i j) ⟨0, Nat.zero_lt_succ _⟩ hv0.symm hrej0

/-- **Reflexive-Transitive Closure Variant `B_reflClosure` (`main.tex:1151-1154`)**:
adding the diagonal condition `G[i, i] = 1` to `B_closure A` yields a lattice-linear predicate
whose unique least solution is the exact reflexive-transitive closure `Relation.ReflTransGen`. -/
@[expose] def B_reflClosure {n : ℕ} (A : Fin n → Fin n → Bool)
    (G : (ChainPoset.boolLattice (n * n)).Ideal) : Prop :=
  (∀ i : Fin n, (ChainPoset.boolLattice (n * n)).coord G (matIdx i i) = 1) ∧
  B_closure A G

theorem leastPredicate_B_reflClosure_iff {n : ℕ} (A : Fin n → Fin n → Bool)
    (G : (ChainPoset.boolLattice (n * n)).Ideal) :
    leastPredicate (ChainPoset.boolLattice (n * n)) (B_reflClosure A) G ↔
      ∀ i j : Fin n, (ChainPoset.boolLattice (n * n)).coord G (matIdx i j) = 1 ↔
        Relation.ReflTransGen (fun a b => A a b = true) i j := by
  let A' : Fin n → Fin n → Bool := fun i j => (i == j) || A i j
  have hBeq : ∀ H, B_reflClosure A H ↔ B_closure A' H := by
    intro H
    constructor
    · rintro ⟨hdiag, hcl⟩ i j
      refine ⟨fun hA' => ?_, (hcl i j).2⟩
      simp only [A', Bool.or_eq_true, beq_iff_eq] at hA'
      rcases hA' with rfl | hA
      · exact hdiag i
      · exact (hcl i j).1 hA
    · intro hcl
      refine ⟨fun i => (hcl i i).1 (by simp [A']), fun i j =>
        ⟨fun hA => (hcl i j).1 (by simp [A', hA]), (hcl i j).2⟩⟩
  have hleast_iff : leastPredicate (ChainPoset.boolLattice (n * n)) (B_reflClosure A) G ↔
      leastPredicate (ChainPoset.boolLattice (n * n)) (B_closure A') G := by
    rw [leastPredicate_iff, leastPredicate_iff]
    simp only [hBeq]
  rw [hleast_iff, leastPredicate_B_closure_iff]
  have hrt : ∀ i j : Fin n,
      Relation.TransGen (fun a b => A' a b = true) i j ↔
        Relation.ReflTransGen (fun a b => A a b = true) i j := by
    intro i j
    constructor
    · intro h
      induction h with
      | single h1 =>
        simp only [A', Bool.or_eq_true, beq_iff_eq] at h1
        rcases h1 with rfl | hA
        · exact Relation.ReflTransGen.refl
        · exact Relation.ReflTransGen.single hA
      | tail _ h2 ih =>
        simp only [A', Bool.or_eq_true, beq_iff_eq] at h2
        rcases h2 with rfl | hA
        · exact ih
        · exact ih.tail hA
    · intro h
      induction h with
      | refl => exact Relation.TransGen.single (by simp [A'])
      | tail _ hA ih => exact ih.tail (by simp [A', hA])
  simp only [hrt]

end GraphReachability

end Papers.arxiv_2311_06206
