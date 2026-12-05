module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Waldo Galvez, Dylan Hyatt-Denesik, Afrouz
   Jabal Ameli, Laura Sanita, "Node Connectivity Augmentation of Highly Connected Graphs",
   arXiv:2311.17010, https://arxiv.org/abs/2311.17010. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_17010.Defs
public import Papers.arxiv_2311_17010.ChainDecomposition
import Papers.arxiv_2311_17010.Obstructions
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith

/-!
# Small-Component Enumeration and Long-Ladder Edge/Square Classification

Provides `internalLinks`, `extLinks`, `IsLocalCompCover`, exact `O(1)` subset enumeration
(`optLocalCoverSmall`) for hexagons and ladders of length `≤ 4`, and the structural classification
(`isLadder_ge5_edges_and_squares`) of all internal edges and squares in ladders of length `≥ 5`.

## Main definitions

* `Papers.arxiv_2311_17010.internalLinks`, `extLinks`, `IsLocalCompCover`,
  `betterOptCover`, `optLocalCoverSmall`, `ladderEndCandidates`, `ladderEndLinkSubsets`.

## Main results

* `Papers.arxiv_2311_17010.betterOptCover_spec`, `optLocalCoverSmall_spec`,
  `isLadder_ge5_edges_and_squares`.
-/

public section

namespace Papers.arxiv_2311_17010

/-! ### Part 2: Internal/External Links and Exact Local Component Solver -/

/-- Available links of `inst` with both endpoints inside chain component `c`. -/
@[expose] def internalLinks (inst : ObstructionCoverInstance 4) (c : ChainComponent (Fin inst.n)) :
    Finset (Sym2 (Fin inst.n)) :=
  inst.links.filter fun e => ∀ v ∈ e, v ∈ c.verts

/-- Available links of `inst` not contained inside any chain component of `inst.graph`. -/
@[expose] def extLinks (inst : ObstructionCoverInstance 4) [DecidableRel inst.graph.Adj] :
    Finset (Sym2 (Fin inst.n)) :=
  inst.links.filter fun e =>
    ∀ c ∈ (findChainDecompositionData inst.graph).1, ¬ ∀ v ∈ e, v ∈ c.verts

/-- Local feasibility of an internal link subset `F ⊆ internalLinks inst c` modulo a subset `S`
of externally covered corners of `c`. -/
@[expose] def IsLocalCompCover (inst : ObstructionCoverInstance 4) [DecidableRel inst.graph.Adj]
    (c : ChainComponent (Fin inst.n)) (S : Finset (Fin inst.n))
    (F : Finset (Sym2 (Fin inst.n))) : Prop :=
  F ⊆ internalLinks inst c ∧
  (∀ v ∈ c.verts, inst.graph.degree v = 3 → v ∉ S → ∃ e ∈ F, v ∈ e) ∧
  (∀ a b c' d : Fin inst.n, IsSquare inst.graph a b c' d →
    a ∈ c.verts → b ∈ c.verts → c' ∈ c.verts → d ∈ c.verts →
    s(a, b) ∈ F ∨ s(b, c') ∈ F ∨ s(c', d) ∈ F ∨ s(d, a) ∈ F)

/-- Decidable local feasibility predicate for `IsLocalCompCover`. -/
def isLocalCompCoverBool (inst : ObstructionCoverInstance 4) [DecidableRel inst.graph.Adj]
    (c : ChainComponent (Fin inst.n)) (S : Finset (Fin inst.n))
    (F : Finset (Sym2 (Fin inst.n))) : Bool :=
  let vs := (List.finRange inst.n).filter fun v => decide (v ∈ c.verts)
  decide (F ⊆ internalLinks inst c) &&
  vs.all (fun v =>
    if inst.graph.degree v = 3 ∧ v ∉ S then
      (List.finRange inst.n).any (fun w => decide (s(v, w) ∈ F))
    else true) &&
  vs.all (fun a => vs.all fun b => vs.all fun c' => vs.all fun d =>
    if decide (a ≠ b ∧ a ≠ c' ∧ a ≠ d ∧ b ≠ c' ∧ b ≠ d ∧ c' ≠ d ∧
        inst.graph.Adj a b ∧ inst.graph.Adj b c' ∧
        inst.graph.Adj c' d ∧ inst.graph.Adj d a) then
      decide (s(a, b) ∈ F ∨ s(b, c') ∈ F ∨ s(c', d) ∈ F ∨ s(d, a) ∈ F)
    else true)

private lemma isLocalCompCoverBool_eq_true_iff (inst : ObstructionCoverInstance 4)
    [DecidableRel inst.graph.Adj] (c : ChainComponent (Fin inst.n))
    (S : Finset (Fin inst.n)) (F : Finset (Sym2 (Fin inst.n))) :
    isLocalCompCoverBool inst c S F = true ↔ IsLocalCompCover inst c S F := by
  unfold isLocalCompCoverBool IsLocalCompCover
  dsimp only
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_filter,
    List.mem_finRange, true_and]
  have htouch : ∀ v : Fin inst.n,
      ((List.finRange inst.n).any fun w => decide (s(v, w) ∈ F)) = true ↔ ∃ e ∈ F, v ∈ e := by
    intro v
    simp only [List.any_eq_true, List.mem_finRange, true_and, decide_eq_true_eq]
    constructor
    · rintro ⟨w, hw⟩; exact ⟨s(v, w), hw, by simp⟩
    · rintro ⟨e, heF, hve⟩
      revert heF hve
      refine Sym2.ind (fun x y heF hve => ?_) e
      rcases Sym2.mem_iff.mp hve with rfl | rfl
      · exact ⟨y, heF⟩
      · exact ⟨x, by rwa [Sym2.eq_swap]⟩
  have hsq_iff : ∀ a b c' d : Fin inst.n,
      (a ≠ b ∧ a ≠ c' ∧ a ≠ d ∧ b ≠ c' ∧ b ≠ d ∧ c' ≠ d ∧
        inst.graph.Adj a b ∧ inst.graph.Adj b c' ∧
        inst.graph.Adj c' d ∧ inst.graph.Adj d a) ↔ IsSquare inst.graph a b c' d := by
    intro a b c' d
    simp only [isSquare_iff]
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    tauto
  constructor
  · rintro ⟨⟨hsub, hv⟩, hsq⟩
    refine ⟨hsub, fun v hvc hdeg hnotS => ?_, fun a b c' d hsqG ha hb hc' hd => ?_⟩
    · have h := hv v hvc
      rw [ite_eq_left ⟨hdeg, hnotS⟩] at h
      exact (htouch v).mp h
    · have h := hsq a ha b hb c' hc' d hd
      rw [ite_eq_left ((hsq_iff a b c' d).mpr hsqG)] at h
      exact of_decide_eq_true h
  · rintro ⟨hsub, hv, hsq⟩
    refine ⟨⟨hsub, fun v hvc => ?_⟩, fun a ha b hb c' hc' d hd => ?_⟩
    · split_ifs with hc
      · exact (htouch v).mpr (hv v hvc hc.1 hc.2)
      · rfl
    · split_ifs with hs
      · exact decide_eq_true (hsq a b c' d ((hsq_iff a b c' d).mp hs) ha hb hc' hd)
      · rfl

/-- Chooses the cheaper of two optional covers (preferring `some` over `none`). -/
@[expose] def betterOptCover (inst : ObstructionCoverInstance 4)
    (a b : Option (Finset (Sym2 (Fin inst.n)))) : Option (Finset (Sym2 (Fin inst.n))) :=
  match a, b with
  | none, y => y
  | x, none => x
  | some F₁, some F₂ => if coverCost inst F₁ ≤ coverCost inst F₂ then some F₁ else some F₂

/-- Validity and optimality specification of `betterOptCover`. -/
theorem betterOptCover_spec (inst : ObstructionCoverInstance 4)
    (P : Finset (Sym2 (Fin inst.n)) → Prop)
    {a b : Option (Finset (Sym2 (Fin inst.n)))}
    (ha : ∀ F, a = some F → P F) (hb : ∀ F, b = some F → P F) :
    (∀ F, betterOptCover inst a b = some F → P F ∧
      (∀ F₁, a = some F₁ → coverCost inst F ≤ coverCost inst F₁) ∧
      (∀ F₂, b = some F₂ → coverCost inst F ≤ coverCost inst F₂)) ∧
    (betterOptCover inst a b = none ↔ a = none ∧ b = none) := by
  unfold betterOptCover
  cases a with
  | none =>
    cases b with
    | none => exact ⟨fun _ h => (by cases h), by simp⟩
    | some F₂ =>
      refine ⟨fun F h => ?_, by simp⟩
      cases h
      exact ⟨hb F₂ rfl, fun _ h1 => (by cases h1), fun _ h2 => (by cases h2; exact le_rfl)⟩
  | some F₁ =>
    cases b with
    | none =>
      refine ⟨fun F h => ?_, by simp⟩
      cases h
      exact ⟨ha F₁ rfl, fun _ h1 => (by cases h1; exact le_rfl), fun _ h2 => (by cases h2)⟩
    | some F₂ =>
      dsimp only
      split_ifs with hle
      · refine ⟨fun F h => ?_, by simp⟩
        cases h
        exact ⟨ha F₁ rfl, fun _ h1 => (by cases h1; exact le_rfl),
          fun _ h2 => (by cases h2; exact hle)⟩
      · refine ⟨fun F h => ?_, by simp⟩
        cases h
        exact ⟨hb F₂ rfl, fun _ h1 => (by cases h1; omega),
          fun _ h2 => (by cases h2; exact le_rfl)⟩

/-- Ordered canonical list of links inside `internalLinks inst c`. -/
def internalLinksList (inst : ObstructionCoverInstance 4) (c : ChainComponent (Fin inst.n)) :
    List (Sym2 (Fin inst.n)) :=
  (List.finRange inst.n).flatMap fun u =>
    ((List.finRange inst.n).filter fun v =>
      decide (u.1 < v.1 ∧ s(u, v) ∈ internalLinks inst c)).map fun v => s(u, v)

private lemma mem_internalLinksList_iff (inst : ObstructionCoverInstance 4)
    (c : ChainComponent (Fin inst.n)) (e : Sym2 (Fin inst.n)) :
    e ∈ internalLinksList inst c ↔ e ∈ internalLinks inst c := by
  constructor
  · intro he
    simp only [internalLinksList, List.mem_flatMap, List.mem_map, List.mem_filter,
      List.mem_finRange, true_and, decide_eq_true_eq] at he
    obtain ⟨u, v, ⟨_, hmem⟩, rfl⟩ := he
    exact hmem
  · intro he
    have hlink : e ∈ inst.links := (Finset.mem_filter.mp he).1
    have hne : ∀ u v : Fin inst.n, s(u, v) = e → u ≠ v := fun u v hEq =>
      inst.graph.ne_of_adj (by
        rw [← SimpleGraph.mem_edgeSet, hEq]
        exact inst.links_subset_edges e hlink)
    revert he hne
    refine Sym2.ind (fun u v he hne => ?_) e
    have huv := hne u v rfl
    simp only [internalLinksList, List.mem_flatMap, List.mem_map, List.mem_filter,
      List.mem_finRange, true_and, decide_eq_true_eq]
    by_cases hlt : u.1 < v.1
    · exact ⟨u, v, ⟨hlt, he⟩, rfl⟩
    · have hgt : v.1 < u.1 := by have : u.1 ≠ v.1 := fun h => huv (Fin.ext h); omega
      exact ⟨v, u, ⟨hgt, by rwa [Sym2.eq_swap]⟩, Sym2.eq_swap⟩

/-- Exact brute-force enumeration over subsets of `internalLinks inst c` (`O(1)` when
`|c.verts| ≤ 8`, i.e., hexagons and ladders of length `≤ 4`). -/
def optLocalCoverSmall (inst : ObstructionCoverInstance 4) [DecidableRel inst.graph.Adj]
    (c : ChainComponent (Fin inst.n)) (S : Finset (Fin inst.n)) :
    Option (Finset (Sym2 (Fin inst.n))) :=
  let L := internalLinksList inst c
  L.sublists.foldl (fun acc sub =>
    let F := sub.toFinset
    if isLocalCompCoverBool inst c S F then betterOptCover inst acc (some F) else acc) none

/-- Exact optimality specification of `optLocalCoverSmall`. -/
theorem optLocalCoverSmall_spec (inst : ObstructionCoverInstance 4)
    [DecidableRel inst.graph.Adj] (c : ChainComponent (Fin inst.n)) (S : Finset (Fin inst.n)) :
    (optLocalCoverSmall inst c S = none ↔ ¬ ∃ F, IsLocalCompCover inst c S F) ∧
    (∀ F, optLocalCoverSmall inst c S = some F →
      IsLocalCompCover inst c S F ∧
      ∀ F', IsLocalCompCover inst c S F' → coverCost inst F ≤ coverCost inst F') := by
  unfold optLocalCoverSmall
  set L := internalLinksList inst c
  let step := fun (acc : Option (Finset (Sym2 (Fin inst.n))))
      (sub : List (Sym2 (Fin inst.n))) =>
    let F := sub.toFinset
    if isLocalCompCoverBool inst c S F then betterOptCover inst acc (some F) else acc
  have hfold : ∀ (subs : List (List (Sym2 (Fin inst.n))))
      (init : Option (Finset (Sym2 (Fin inst.n)))),
      (∀ F, init = some F → IsLocalCompCover inst c S F) →
      let res := subs.foldl step init
      (∀ F, res = some F → IsLocalCompCover inst c S F ∧
        (∀ F₀, init = some F₀ → coverCost inst F ≤ coverCost inst F₀) ∧
        (∀ sub ∈ subs, IsLocalCompCover inst c S sub.toFinset →
          coverCost inst F ≤ coverCost inst sub.toFinset)) ∧
      (res = none → init = none ∧ ∀ sub ∈ subs, ¬ IsLocalCompCover inst c S sub.toFinset) := by
    intro subs
    induction subs with
    | nil =>
      intro init hinit
      refine ⟨fun F hF => ⟨hinit F hF, fun F₀ h0 => by
        rw [List.foldl_nil] at hF; rw [hF] at h0; cases h0; exact le_rfl,
        fun _ hs => by cases hs⟩, fun hn => ⟨hn, fun _ hs => by cases hs⟩⟩
    | cons a rest ih =>
      intro init hinit
      rw [List.foldl_cons]
      have hstep_ok : ∀ F, step init a = some F → IsLocalCompCover inst c S F := by
        intro F hF
        dsimp only [step] at hF
        split_ifs at hF with hc
        · exact ((betterOptCover_spec inst (IsLocalCompCover inst c S) hinit
            (fun F' h' => by
              cases h'; exact (isLocalCompCoverBool_eq_true_iff inst c S _).mp hc)).1
            F hF).1
        · exact hinit F hF
      obtain ⟨hsome, hnone⟩ := ih (step init a) hstep_ok
      refine ⟨fun F hF => ?_, fun hn => ?_⟩
      · obtain ⟨hcov, hle_step, hle_rest⟩ := hsome F hF
        refine ⟨hcov, fun F₀ h0 => ?_, fun sub hsub hsub_cov => ?_⟩
        · dsimp only [step] at hle_step
          split_ifs at hle_step with hc
          · have ha_cov : IsLocalCompCover inst c S a.toFinset :=
              (isLocalCompCoverBool_eq_true_iff inst c S a.toFinset).mp hc
            have hbc := betterOptCover_spec inst (IsLocalCompCover inst c S) (a := init)
              (b := some a.toFinset) hinit (fun F' h' => Option.some.inj h' ▸ ha_cov)
            have hne : betterOptCover inst init (some a.toFinset) ≠ none := by
              intro hn'; rw [hbc.2] at hn'; cases hn'.2
            obtain ⟨M, hM⟩ := Option.ne_none_iff_exists'.mp hne
            have hMle := (hbc.1 M hM).2.1 F₀ h0
            exact (hle_step M hM).trans hMle
          · exact hle_step F₀ h0
        · rcases List.mem_cons.mp hsub with rfl | hsr
          · have hc : isLocalCompCoverBool inst c S sub.toFinset = true :=
              (isLocalCompCoverBool_eq_true_iff inst c S _).mpr hsub_cov
            dsimp only [step] at hle_step
            simp only [hc, ↓reduceIte] at hle_step
            have hbc := betterOptCover_spec inst (IsLocalCompCover inst c S) (a := init)
              (b := some sub.toFinset) hinit (fun F' h' => Option.some.inj h' ▸ hsub_cov)
            have hne : betterOptCover inst init (some sub.toFinset) ≠ none := by
              intro hn'; rw [hbc.2] at hn'; cases hn'.2
            obtain ⟨M, hM⟩ := Option.ne_none_iff_exists'.mp hne
            have hMle := (hbc.1 M hM).2.2 sub.toFinset rfl
            exact (hle_step M hM).trans hMle
          · exact hle_rest sub hsr hsub_cov
      · obtain ⟨hstep_n, hrest_n⟩ := hnone hn
        dsimp only [step] at hstep_n
        split_ifs at hstep_n with hc
        · have ha_cov : IsLocalCompCover inst c S a.toFinset :=
            (isLocalCompCoverBool_eq_true_iff inst c S a.toFinset).mp hc
          have hbc := betterOptCover_spec inst (IsLocalCompCover inst c S) (a := init)
            (b := some a.toFinset) hinit (fun F' h' => Option.some.inj h' ▸ ha_cov)
          rw [hbc.2] at hstep_n
          cases hstep_n.2
        · refine ⟨hstep_n, fun sub hsub hsub_cov => ?_⟩
          rcases List.mem_cons.mp hsub with rfl | hsr
          · exact hc ((isLocalCompCoverBool_eq_true_iff inst c S _).mpr hsub_cov)
          · exact hrest_n sub hsr hsub_cov
  have hsub_ex : ∀ F' : Finset (Sym2 (Fin inst.n)), F' ⊆ internalLinks inst c →
      ∃ sub ∈ L.sublists, sub.toFinset = F' := by
    intro F' hF'
    refine ⟨L.filter fun e => decide (e ∈ F'), List.mem_sublists.mpr (List.filter_sublist), ?_⟩
    ext e
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    intro heF'
    exact (mem_internalLinksList_iff inst c e).mpr (hF' heF')
  obtain ⟨hs, hn⟩ := hfold L.sublists none (fun _ h => by cases h)
  constructor
  · constructor
    · intro hnone ⟨F', hF'⟩
      obtain ⟨sub, hsub_m, hsub_eq⟩ := hsub_ex F' hF'.1
      exact (hn hnone).2 sub hsub_m (hsub_eq.symm ▸ hF')
    · intro hno
      cases hres : L.sublists.foldl step none with
      | none => rfl
      | some F => exact absurd ⟨F, (hs F hres).1⟩ hno
  · intro F hF
    obtain ⟨hcov, -, hmin⟩ := hs F hF
    refine ⟨hcov, fun F' hF' => ?_⟩
    obtain ⟨sub, hsub_m, hsub_eq⟩ := hsub_ex F' hF'.1
    rw [← hsub_eq]
    exact hmin sub hsub_m (hsub_eq.symm ▸ hF')

/-! ### Part 3: Structural Characterization and `O(r)` DP for Long Ladders (`r ≥ 5`) -/

/-- The `4` candidate end-to-end edges between rung `0` and rung `r - 1` of a ladder `(u, v)`. -/
@[expose] def ladderEndCandidates {n : ℕ} (u v : List (Fin n)) (hu : 2 ≤ u.length)
    (hv : v.length = u.length) : List (Sym2 (Fin n)) :=
  let u0 := u[0]'(by omega); let v0 := v[0]'(by omega)
  let ur := u[u.length - 1]'(by omega); let vr := v[v.length - 1]'(by omega)
  [s(u0, ur), s(v0, vr), s(u0, vr), s(v0, ur)]

/-- All subsets of `ladderEndCandidates u v` that belong to `internalLinks inst c`. -/
@[expose] def ladderEndLinkSubsets (inst : ObstructionCoverInstance 4)
    (c : ChainComponent (Fin inst.n)) (u v : List (Fin inst.n))
    (hu : 2 ≤ u.length) (hv : v.length = u.length) : List (List (Sym2 (Fin inst.n))) :=
  ((ladderEndCandidates u v hu hv).filter fun e => decide (e ∈ internalLinks inst c)).sublists

private lemma four_cycle_step_bound {ia ib ic id_ : ℕ}
    (s1 : ia ≤ ib + 1 ∧ ib ≤ ia + 1) (s2 : ib ≤ ic + 1 ∧ ic ≤ ib + 1)
    (s3 : ic ≤ id_ + 1 ∧ id_ ≤ ic + 1) (s4 : id_ ≤ ia + 1 ∧ ia ≤ id_ + 1)
    (m : ℕ) (hm : m = min (min ia ib) (min ic id_))
    (hgt : ¬ (ia ≤ m + 1 ∧ ib ≤ m + 1 ∧ ic ≤ m + 1 ∧ id_ ≤ m + 1)) :
    (ib = id_ ∧ (ia + 1 = ib ∨ ib + 1 = ia)) ∨
    (ia = ic ∧ (ib + 1 = ia ∨ ia + 1 = ib)) := by
  have hm_le : m ≤ ia ∧ m ≤ ib ∧ m ≤ ic ∧ m ≤ id_ := by
    rw [hm]
    exact ⟨le_trans (min_le_left _ _) (min_le_left _ _),
      le_trans (min_le_left _ _) (min_le_right _ _),
      le_trans (min_le_right _ _) (min_le_left _ _),
      le_trans (min_le_right _ _) (min_le_right _ _)⟩
  have hm_eq : m = ia ∨ m = ib ∨ m = ic ∨ m = id_ := by
    rw [hm]
    rcases min_choice (min ia ib) (min ic id_) with h1 | h1 <;> rw [h1]
    · rcases min_choice ia ib with h2 | h2 <;> [exact Or.inl h2; exact Or.inr (Or.inl h2)]
    · rcases min_choice ic id_ with h2 | h2 <;>
        [exact Or.inr (Or.inr (Or.inl h2)); exact Or.inr (Or.inr (Or.inr h2))]
  rcases hm_eq with rfl | rfl | rfl | rfl <;> omega

/-- Structural characterization of edges and squares inside a ladder of length `r ≥ 5` in a
graph of maximum degree at most `3`:
1. Every edge inside `S` is a rung edge `s(u[i], v[i])`, a rail edge `s(u[i], u[i+1])` or
   `s(v[i], v[i+1])`, or one of the `4` end-to-end edges in `ladderEndCandidates`.
2. Every square inside `S` is either a rung square `(u[i], v[i], v[i+1], u[i+1])` (`i + 1 < r`),
   or a closing square on `{u[0], v[0], u[r-1], v[r-1]}`. -/
theorem isLadder_ge5_edges_and_squares {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ 3) {S : Finset (Fin n)} {u v : List (Fin n)}
    (hL : IsLadder G S u v) (hge5 : 5 ≤ u.length) :
    (∀ x ∈ S, ∀ y ∈ S, G.Adj x y →
      (∃ (i : ℕ) (hi : i < u.length) (hvi : i < v.length), s(x, y) = s(u[i]'hi, v[i]'hvi)) ∨
      (∃ (i : ℕ) (hi : i + 1 < u.length), s(x, y) = s(u[i]'(by omega), u[i + 1]'hi)) ∨
      (∃ (i : ℕ) (hvi : i + 1 < v.length), s(x, y) = s(v[i]'(by omega), v[i + 1]'hvi)) ∨
      s(x, y) ∈ ladderEndCandidates u v hL.1 hL.2.1) ∧
    (∀ a b c' d : Fin n, IsSquare G a b c' d →
      a ∈ S → b ∈ S → c' ∈ S → d ∈ S →
      (∃ (i : ℕ) (hi : i + 1 < u.length) (hvi : i + 1 < v.length),
        ({s(a, b), s(b, c'), s(c', d), s(d, a)} : Finset (Sym2 (Fin n))) =
          {s(u[i]'(by omega), v[i]'(by omega)), s(v[i]'(by omega), v[i + 1]'hvi),
           s(v[i + 1]'hvi, u[i + 1]'hi), s(u[i + 1]'hi, u[i]'(by omega))}) ∨
      ({a, b, c', d} : Finset (Fin n)) =
        {u[0]'(by omega), v[0]'(by have := hL.2.1; omega),
         u[u.length - 1]'(by omega), v[v.length - 1]'(by have := hL.2.1; omega)}) := by
  obtain ⟨hr, hvlen, hnd, hmem, hsq⟩ := hL
  have hnd_u : u.Nodup := (List.nodup_append.mp hnd).1
  have hnd_v : v.Nodup := (List.nodup_append.mp hnd).2.1
  have hne_uv : ∀ (a b : ℕ) (ha : a < u.length) (hb : b < v.length), u[a]'ha ≠ v[b]'hb :=
    fun a b ha hb h =>
      (List.nodup_append.mp hnd).2.2 _ (List.getElem_mem ha) _ (List.getElem_mem hb) h
  have hu_adj_v : ∀ (i : ℕ) (hi : i < u.length) (hvi : i < v.length),
      G.Adj (u[i]'hi) (v[i]'hvi) := by
    intro i hi hvi
    by_cases hlt : i + 1 < u.length
    · exact (hsq i hlt (by omega)).2.1
    · have hs := hsq (i - 1) (by omega) (by omega)
      have h1 : u[i - 1 + 1]'(by omega) = u[i]'hi := by congr 1; omega
      have h2 : v[i - 1 + 1]'(by omega) = v[i]'hvi := by congr 1; omega
      rw [← h1, ← h2]; exact hs.2.2.2.1.symm
  have hu_rail : ∀ (i : ℕ) (hi : i + 1 < u.length), G.Adj (u[i]'(by omega)) (u[i + 1]'hi) :=
    fun i hi => (hsq i hi (by omega)).2.2.2.2.symm
  have hv_rail : ∀ (i : ℕ) (hvi : i + 1 < v.length), G.Adj (v[i]'(by omega)) (v[i + 1]'hvi) :=
    fun i hvi => (hsq i (by omega) hvi).2.2.1
  -- Exact neighbor sets of every interior vertex `u[i], v[i]` (`1 ≤ i ≤ r - 2`):
  have hinter_u : ∀ (i : ℕ) (h1 : 1 ≤ i) (h2 : i + 1 < u.length) (y : Fin n),
      G.Adj (u[i]'(by omega)) y →
      y = u[i - 1]'(by omega) ∨ y = u[i + 1]'h2 ∨ y = v[i]'(by omega) := by
    intro i h1 h2 y hy
    have hn1 : G.Adj (u[i]'(by omega)) (u[i - 1]'(by omega)) := by
      have := hu_rail (i - 1) (by omega)
      have heq : u[i - 1 + 1]'(by omega) = u[i]'(by omega) := by congr 1; omega
      rw [← heq]; exact this.symm
    have hn2 : G.Adj (u[i]'(by omega)) (u[i + 1]'h2) := hu_rail i h2
    have hn3 : G.Adj (u[i]'(by omega)) (v[i]'(by omega)) := hu_adj_v i (by omega) (by omega)
    have hne12 : u[i - 1]'(by omega) ≠ u[i + 1]'h2 := fun h => by
      have := (List.Nodup.getElem_inj_iff hnd_u).mp h; omega
    have hne13 : u[i - 1]'(by omega) ≠ v[i]'(by omega) :=
      fun h => hne_uv _ _ _ _ h
    have hne23 : u[i + 1]'h2 ≠ v[i]'(by omega) :=
      fun h => hne_uv _ _ _ _ h
    have hsub : ({u[i - 1]'(by omega), u[i + 1]'h2, v[i]'(by omega)} : Finset (Fin n)) ⊆
        G.neighborFinset (u[i]'(by omega)) := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [SimpleGraph.mem_neighborFinset]
      rcases hz with rfl | rfl | rfl <;> assumption
    have hcard : ({u[i - 1]'(by omega), u[i + 1]'h2, v[i]'(by omega)} : Finset (Fin n)).card =
      3 := by
      rw [Finset.card_insert_of_notMem (by simp [hne12, hne13]), Finset.card_pair hne23]
    have hle : (G.neighborFinset (u[i]'(by omega))).card ≤ 3 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg _
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hym : y ∈ ({u[i - 1]'(by omega), u[i + 1]'h2, v[i]'(by omega)} : Finset (Fin n)) := by
      rw [heq, SimpleGraph.mem_neighborFinset]; exact hy
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hym
  have hinter_v : ∀ (i : ℕ) (h1 : 1 ≤ i) (h2 : i + 1 < v.length) (y : Fin n),
      G.Adj (v[i]'(by omega)) y →
      y = v[i - 1]'(by omega) ∨ y = v[i + 1]'h2 ∨ y = u[i]'(by omega) := by
    intro i h1 h2 y hy
    have hn1 : G.Adj (v[i]'(by omega)) (v[i - 1]'(by omega)) := by
      have := hv_rail (i - 1) (by omega)
      have heq : v[i - 1 + 1]'(by omega) = v[i]'(by omega) := by congr 1; omega
      rw [← heq]; exact this.symm
    have hn2 : G.Adj (v[i]'(by omega)) (v[i + 1]'h2) := hv_rail i h2
    have hn3 : G.Adj (v[i]'(by omega)) (u[i]'(by omega)) := (hu_adj_v i (by omega) (by omega)).symm
    have hne12 : v[i - 1]'(by omega) ≠ v[i + 1]'h2 := fun h => by
      have := (List.Nodup.getElem_inj_iff hnd_v).mp h; omega
    have hne13 : v[i - 1]'(by omega) ≠ u[i]'(by omega) :=
      fun h => hne_uv _ _ _ _ h.symm
    have hne23 : v[i + 1]'h2 ≠ u[i]'(by omega) :=
      fun h => hne_uv _ _ _ _ h.symm
    have hsub : ({v[i - 1]'(by omega), v[i + 1]'h2, u[i]'(by omega)} : Finset (Fin n)) ⊆
        G.neighborFinset (v[i]'(by omega)) := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [SimpleGraph.mem_neighborFinset]
      rcases hz with rfl | rfl | rfl <;> assumption
    have hcard : ({v[i - 1]'(by omega), v[i + 1]'h2, u[i]'(by omega)} : Finset (Fin n)).card =
      3 := by
      rw [Finset.card_insert_of_notMem (by simp [hne12, hne13]), Finset.card_pair hne23]
    have hle : (G.neighborFinset (v[i]'(by omega))).card ≤ 3 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg _
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hym : y ∈ ({v[i - 1]'(by omega), v[i + 1]'h2, u[i]'(by omega)} : Finset (Fin n)) := by
      rw [heq, SimpleGraph.mem_neighborFinset]; exact hy
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hym
  -- Classify every edge `G.Adj x y` with `x, y ∈ S`:
  have hedges : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y →
      (∃ (i : ℕ) (hi : i < u.length) (hvi : i < v.length), s(x, y) = s(u[i]'hi, v[i]'hvi)) ∨
      (∃ (i : ℕ) (hi : i + 1 < u.length), s(x, y) = s(u[i]'(by omega), u[i + 1]'hi)) ∨
      (∃ (i : ℕ) (hvi : i + 1 < v.length), s(x, y) = s(v[i]'(by omega), v[i + 1]'hvi)) ∨
      s(x, y) ∈ ladderEndCandidates u v hr hvlen := by
    intro x hx y hy hxy
    have hx' := List.mem_append.mp ((hmem x).mp hx)
    have hy' := List.mem_append.mp ((hmem y).mp hy)
    have hcoord : ∀ z, z ∈ u ∨ z ∈ v →
        (∃ (i : ℕ) (hi : i < u.length), z = u[i]'hi) ∨
        (∃ (i : ℕ) (hi : i < v.length), z = v[i]'hi) := fun z hz => by
      rcases hz with h | h
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h; exact Or.inl ⟨i, hi, rfl⟩
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h; exact Or.inr ⟨i, hi, rfl⟩
    have h_int_u : ∀ (i : ℕ) (h1 : 1 ≤ i) (h2 : i + 1 < u.length) (z : Fin n),
        G.Adj (u[i]'(by omega)) z →
        (∃ (j : ℕ) (hj : j < u.length) (hvj : j < v.length), s(u[i]'(by omega), z) =
          s(u[j]'hj, v[j]'hvj)) ∨
        (∃ (j : ℕ) (hj : j + 1 < u.length), s(u[i]'(by omega), z) =
          s(u[j]'(by omega), u[j + 1]'hj)) ∨
        (∃ (j : ℕ) (hvj : j + 1 < v.length), s(u[i]'(by omega), z) =
          s(v[j]'(by omega), v[j + 1]'hvj)) ∨
        s(u[i]'(by omega), z) ∈ ladderEndCandidates u v hr hvlen := by
      intro i h1 h2 z hz
      rcases hinter_u i h1 h2 z hz with rfl | rfl | rfl
      · refine Or.inr (Or.inl ⟨i - 1, by omega, ?_⟩)
        rw [Sym2.eq_swap]; congr 1; congr 1; omega
      · exact Or.inr (Or.inl ⟨i, h2, rfl⟩)
      · exact Or.inl ⟨i, by omega, by omega, rfl⟩
    have h_int_v : ∀ (i : ℕ) (h1 : 1 ≤ i) (h2 : i + 1 < v.length) (z : Fin n),
        G.Adj (v[i]'(by omega)) z →
        (∃ (j : ℕ) (hj : j < u.length) (hvj : j < v.length), s(v[i]'(by omega), z) =
          s(u[j]'hj, v[j]'hvj)) ∨
        (∃ (j : ℕ) (hj : j + 1 < u.length), s(v[i]'(by omega), z) =
          s(u[j]'(by omega), u[j + 1]'hj)) ∨
        (∃ (j : ℕ) (hvj : j + 1 < v.length), s(v[i]'(by omega), z) =
          s(v[j]'(by omega), v[j + 1]'hvj)) ∨
        s(v[i]'(by omega), z) ∈ ladderEndCandidates u v hr hvlen := by
      intro i h1 h2 z hz
      rcases hinter_v i h1 h2 z hz with rfl | rfl | rfl
      · refine Or.inr (Or.inr (Or.inl ⟨i - 1, by omega, ?_⟩))
        rw [Sym2.eq_swap]; congr 1; congr 1; omega
      · exact Or.inr (Or.inr (Or.inl ⟨i, h2, rfl⟩))
      · exact Or.inl ⟨i, by omega, by omega, Sym2.eq_swap⟩
    rcases hcoord x hx' with ⟨ix, hix, rfl⟩ | ⟨ix, hix, rfl⟩
    · by_cases hxint : 1 ≤ ix ∧ ix + 1 < u.length
      · exact h_int_u ix hxint.1 hxint.2 y hxy
      · rcases hcoord y hy' with ⟨iy, hiy, rfl⟩ | ⟨iy, hiy, rfl⟩
        · by_cases hyint : 1 ≤ iy ∧ iy + 1 < u.length
          · rw [Sym2.eq_swap]; exact h_int_u iy hyint.1 hyint.2 _ hxy.symm
          · have h1 : ix = 0 ∨ ix = u.length - 1 := by omega
            have h2 : iy = 0 ∨ iy = u.length - 1 := by omega
            rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
            · exact absurd hxy (G.loopless.irrefl _)
            · exact Or.inr (Or.inr (Or.inr (by simp [ladderEndCandidates])))
            · exact Or.inr (Or.inr (Or.inr (by simp [ladderEndCandidates, Sym2.eq_swap])))
            · exact absurd hxy (G.loopless.irrefl _)
        · by_cases hyint : 1 ≤ iy ∧ iy + 1 < v.length
          · rw [Sym2.eq_swap]; exact h_int_v iy hyint.1 hyint.2 _ hxy.symm
          · have h1 : ix = 0 ∨ ix = u.length - 1 := by omega
            have h2 : iy = 0 ∨ iy = v.length - 1 := by omega
            rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
            · exact Or.inl ⟨0, hix, hiy, rfl⟩
            · exact Or.inr (Or.inr (Or.inr (by simp [ladderEndCandidates])))
            · exact Or.inr (Or.inr (Or.inr (by simp [ladderEndCandidates, Sym2.eq_swap])))
            · refine Or.inl ⟨u.length - 1, hix, by omega, ?_⟩
              congr 1; congr 1; omega
    · by_cases hxint : 1 ≤ ix ∧ ix + 1 < v.length
      · exact h_int_v ix hxint.1 hxint.2 y hxy
      · rcases hcoord y hy' with ⟨iy, hiy, rfl⟩ | ⟨iy, hiy, rfl⟩
        · by_cases hyint : 1 ≤ iy ∧ iy + 1 < u.length
          · rw [Sym2.eq_swap]; exact h_int_u iy hyint.1 hyint.2 _ hxy.symm
          · have h1 : ix = 0 ∨ ix = v.length - 1 := by omega
            have h2 : iy = 0 ∨ iy = u.length - 1 := by omega
            rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
            · exact Or.inl ⟨0, hiy, hix, Sym2.eq_swap⟩
            · exact Or.inr (Or.inr (Or.inr (by simp [ladderEndCandidates])))
            · exact Or.inr (Or.inr (Or.inr (by simp [ladderEndCandidates, Sym2.eq_swap])))
            · refine Or.inl ⟨u.length - 1, hiy, by omega, ?_⟩
              rw [Sym2.eq_swap]; congr 1; congr 1; omega
        · by_cases hyint : 1 ≤ iy ∧ iy + 1 < v.length
          · rw [Sym2.eq_swap]; exact h_int_v iy hyint.1 hyint.2 _ hxy.symm
          · have h1 : ix = 0 ∨ ix = v.length - 1 := by omega
            have h2 : iy = 0 ∨ iy = v.length - 1 := by omega
            rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
            · exact absurd hxy (G.loopless.irrefl _)
            · exact Or.inr (Or.inr (Or.inr (by simp [ladderEndCandidates])))
            · exact Or.inr (Or.inr (Or.inr (by simp [ladderEndCandidates, Sym2.eq_swap])))
            · exact absurd hxy (G.loopless.irrefl _)
  refine ⟨hedges, fun a b c' d hsqQ ha hb hc' hd => ?_⟩
  -- Assign each vertex `z ∈ S` its rung index `rungOf z < u.length`:
  have hex_rung : ∀ z ∈ S, ∃ (i : ℕ) (hi : i < u.length), z = u[i]'hi ∨ z = v[i]'(by omega) := by
    intro z hz
    rcases List.mem_append.mp ((hmem z).mp hz) with h | h
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h; exact ⟨i, hi, Or.inl rfl⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h; exact ⟨i, by omega, Or.inr rfl⟩
  have huniq_rung : ∀ (i j : ℕ) (hi : i < u.length) (hj : j < u.length) (z : Fin n),
      (z = u[i]'hi ∨ z = v[i]'(by omega)) → (z = u[j]'hj ∨ z = v[j]'(by omega)) → i = j := by
    intro i j hi hj z h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with h | h
    · exact (List.Nodup.getElem_inj_iff hnd_u).mp h
    · exact False.elim (hne_uv _ _ _ _ h)
    · exact False.elim (hne_uv _ _ _ _ h.symm)
    · exact (List.Nodup.getElem_inj_iff hnd_v).mp h
  have hend_rungs : ∀ (i j : ℕ) (hi : i < u.length) (hj : j < u.length) (x y : Fin n),
      (x = u[i]'hi ∨ x = v[i]'(by omega)) → (y = u[j]'hj ∨ y = v[j]'(by omega)) →
      s(x, y) ∈ ladderEndCandidates u v hr hvlen →
      (i = 0 ∧ j = u.length - 1) ∨ (i = u.length - 1 ∧ j = 0) := by
    intro i j hi hj x y hx hy hend
    have hpair0r : ∀ (p q : Fin n), (p = u[0]'(by omega) ∨ p = v[0]'(by omega)) →
        (q = u[u.length - 1]'(by omega) ∨ q = v[u.length - 1]'(by omega)) →
        s(x, y) = s(p, q) → (i = 0 ∧ j = u.length - 1) ∨ (i = u.length - 1 ∧ j = 0) := by
      intro p q hp hq heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨huniq_rung i 0 hi (by omega) _ hx hp,
          huniq_rung j (u.length - 1) hj (by omega) _ hy hq⟩
      · exact Or.inr ⟨huniq_rung i (u.length - 1) hi (by omega) _ hx hq,
          huniq_rung j 0 hj (by omega) _ hy hp⟩
    simp only [ladderEndCandidates, List.mem_cons, List.not_mem_nil, or_false] at hend
    have hvf : v[v.length - 1]'(by omega) = v[u.length - 1]'(by omega) := by congr 1; omega
    rw [hvf] at hend
    rcases hend with h | h | h | h
    · exact hpair0r _ _ (Or.inl rfl) (Or.inl rfl) h
    · exact hpair0r _ _ (Or.inr rfl) (Or.inr rfl) h
    · exact hpair0r _ _ (Or.inl rfl) (Or.inr rfl) h
    · exact hpair0r _ _ (Or.inr rfl) (Or.inl rfl) h
  have hadj_rung : ∀ (i j : ℕ) (hi : i < u.length) (hj : j < u.length) (x y : Fin n),
      (x = u[i]'hi ∨ x = v[i]'(by omega)) → (y = u[j]'hj ∨ y = v[j]'(by omega)) →
      G.Adj x y →
      (i = j ∨ i + 1 = j ∨ j + 1 = i) ∨
        ((i = 0 ∧ j = u.length - 1) ∨ (i = u.length - 1 ∧ j = 0)) := by
    intro i j hi hj x y hx hy hxy
    have hxS : x ∈ S := (hmem x).mpr (by
      rcases hx with rfl | rfl <;> [exact List.mem_append_left _ (List.getElem_mem _);
        exact List.mem_append_right _ (List.getElem_mem _)])
    have hyS : y ∈ S := (hmem y).mpr (by
      rcases hy with rfl | rfl <;> [exact List.mem_append_left _ (List.getElem_mem _);
        exact List.mem_append_right _ (List.getElem_mem _)])
    rcases hedges x hxS y hyS hxy with
      ⟨t, ht, hvt, hte⟩ | ⟨t, ht, hte⟩ | ⟨t, hvt, hte⟩ | hend
    · rw [Sym2.eq_iff] at hte
      rcases hte with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have h1 := huniq_rung i t hi ht _ hx (Or.inl rfl)
        have h2 := huniq_rung j t hj ht _ hy (Or.inr rfl)
        exact Or.inl (Or.inl (by omega))
      · have h1 := huniq_rung i t hi ht _ hx (Or.inr rfl)
        have h2 := huniq_rung j t hj ht _ hy (Or.inl rfl)
        exact Or.inl (Or.inl (by omega))
    · rw [Sym2.eq_iff] at hte
      rcases hte with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have h1 := huniq_rung i t hi (by omega) _ hx (Or.inl rfl)
        have h2 := huniq_rung j (t + 1) hj ht _ hy (Or.inl rfl)
        exact Or.inl (Or.inr (Or.inl (by omega)))
      · have h1 := huniq_rung i (t + 1) hi ht _ hx (Or.inl rfl)
        have h2 := huniq_rung j t hj (by omega) _ hy (Or.inl rfl)
        exact Or.inl (Or.inr (Or.inr (by omega)))
    · rw [Sym2.eq_iff] at hte
      rcases hte with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have h1 := huniq_rung i t hi (by omega) _ hx (Or.inr rfl)
        have h2 := huniq_rung j (t + 1) hj (by omega) _ hy (Or.inr rfl)
        exact Or.inl (Or.inr (Or.inl (by omega)))
      · have h1 := huniq_rung i (t + 1) hi (by omega) _ hx (Or.inr rfl)
        have h2 := huniq_rung j t hj (by omega) _ hy (Or.inr rfl)
        exact Or.inl (Or.inr (Or.inr (by omega)))
    · exact Or.inr (hend_rungs i j hi hj x y hx hy hend)
  obtain ⟨ia, hia, hxa⟩ := hex_rung a ha
  obtain ⟨ib, hib, hxb⟩ := hex_rung b hb
  obtain ⟨ic, hic, hxc⟩ := hex_rung c' hc'
  obtain ⟨id_, hid, hxd⟩ := hex_rung d hd
  obtain ⟨hnQ, hab, hbc, hcd, hda⟩ := hsqQ
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hnQ
  have h1 := hadj_rung ia ib hia hib a b hxa hxb hab
  have h2 := hadj_rung ib ic hib hic b c' hxb hxc hbc
  have h3 := hadj_rung ic id_ hic hid c' d hxc hxd hcd
  have h4 := hadj_rung id_ ia hid hia d a hxd hxa hda
  -- No vertex at rung `0` has two distinct neighbors at rung `r - 1` (and vice versa):
  have hno_two_0r : ∀ x y₁ y₂ : Fin n, y₁ ≠ y₂ →
      (x = u[0]'(by omega) ∨ x = v[0]'(by omega)) →
      (y₁ = u[u.length - 1]'(by omega) ∨ y₁ = v[u.length - 1]'(by omega)) →
      (y₂ = u[u.length - 1]'(by omega) ∨ y₂ = v[u.length - 1]'(by omega)) →
      G.Adj x y₁ → G.Adj x y₂ → False := by
    intro x y₁ y₂ hyne hx hy1 hy2 ha1 ha2
    have hdisj_end : ∀ z, (z = u[u.length - 1]'(by omega) ∨ z = v[u.length - 1]'(by omega)) →
        z ≠ u[0]'(by omega) ∧ z ≠ v[0]'(by omega) ∧ z ≠ u[1]'(by omega) ∧ z ≠ v[1]'(by omega) := by
      intro z hz
      rcases hz with rfl | rfl
      · refine ⟨fun h => by have := (List.Nodup.getElem_inj_iff hnd_u).mp h; omega,
          fun h => hne_uv _ _ _ _ h,
          fun h => by have := (List.Nodup.getElem_inj_iff hnd_u).mp h; omega,
          fun h => hne_uv _ _ _ _ h⟩
      · refine ⟨fun h => hne_uv _ _ _ _ h.symm,
          fun h => by have := (List.Nodup.getElem_inj_iff hnd_v).mp h; omega,
          fun h => hne_uv _ _ _ _ h.symm,
          fun h => by have := (List.Nodup.getElem_inj_iff hnd_v).mp h; omega⟩
    rcases hx with rfl | rfl
    · have hsub : ({v[0]'(by omega), u[1]'(by omega), y₁, y₂} : Finset (Fin n)) ⊆
          G.neighborFinset (u[0]'(by omega)) := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [SimpleGraph.mem_neighborFinset]
        rcases hz with rfl | rfl | rfl | rfl
        · exact hu_adj_v 0 (by omega) (by omega)
        · exact hu_rail 0 (by omega)
        · exact ha1
        · exact ha2
      have hne_vu : v[0]'(by omega) ≠ u[1]'(by omega) :=
        fun h => hne_uv _ _ _ _ h.symm
      have h1d := hdisj_end y₁ hy1; have h2d := hdisj_end y₂ hy2
      have hcard : ({v[0]'(by omega), u[1]'(by omega), y₁, y₂} : Finset (Fin n)).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [hne_vu, h1d.2.1.symm, h2d.2.1.symm]),
          Finset.card_insert_of_notMem (by simp [h1d.2.2.1.symm, h2d.2.2.1.symm]),
          Finset.card_pair hyne]
      have hle := Finset.card_le_card hsub
      rw [hcard, SimpleGraph.card_neighborFinset_eq_degree] at hle
      have := hdeg (u[0]'(by omega)); omega
    · have hsub : ({u[0]'(by omega), v[1]'(by omega), y₁, y₂} : Finset (Fin n)) ⊆
          G.neighborFinset (v[0]'(by omega)) := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [SimpleGraph.mem_neighborFinset]
        rcases hz with rfl | rfl | rfl | rfl
        · exact (hu_adj_v 0 (by omega) (by omega)).symm
        · exact hv_rail 0 (by omega)
        · exact ha1
        · exact ha2
      have hne_uv0 : u[0]'(by omega) ≠ v[1]'(by omega) :=
        fun h => hne_uv _ _ _ _ h
      have h1d := hdisj_end y₁ hy1; have h2d := hdisj_end y₂ hy2
      have hcard : ({u[0]'(by omega), v[1]'(by omega), y₁, y₂} : Finset (Fin n)).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [hne_uv0, h1d.1.symm, h2d.1.symm]),
          Finset.card_insert_of_notMem (by simp [h1d.2.2.2.symm, h2d.2.2.2.symm]),
          Finset.card_pair hyne]
      have hle := Finset.card_le_card hsub
      rw [hcard, SimpleGraph.card_neighborFinset_eq_degree] at hle
      have := hdeg (v[0]'(by omega)); omega
  have hno_two_r0 : ∀ x y₁ y₂ : Fin n, y₁ ≠ y₂ →
      (x = u[u.length - 1]'(by omega) ∨ x = v[u.length - 1]'(by omega)) →
      (y₁ = u[0]'(by omega) ∨ y₁ = v[0]'(by omega)) →
      (y₂ = u[0]'(by omega) ∨ y₂ = v[0]'(by omega)) →
      G.Adj x y₁ → G.Adj x y₂ → False := by
    intro x y₁ y₂ hyne hx hy1 hy2 ha1 ha2
    have hdisj_0 : ∀ z, (z = u[0]'(by omega) ∨ z = v[0]'(by omega)) →
        z ≠ u[u.length - 1]'(by omega) ∧ z ≠ v[u.length - 1]'(by omega) ∧
        z ≠ u[u.length - 2]'(by omega) ∧ z ≠ v[u.length - 2]'(by omega) := by
      intro z hz
      rcases hz with rfl | rfl
      · refine ⟨fun h => by have := (List.Nodup.getElem_inj_iff hnd_u).mp h; omega,
          fun h => hne_uv _ _ _ _ h,
          fun h => by have := (List.Nodup.getElem_inj_iff hnd_u).mp h; omega,
          fun h => hne_uv _ _ _ _ h⟩
      · refine ⟨fun h => hne_uv _ _ _ _ h.symm,
          fun h => by have := (List.Nodup.getElem_inj_iff hnd_v).mp h; omega,
          fun h => hne_uv _ _ _ _ h.symm,
          fun h => by have := (List.Nodup.getElem_inj_iff hnd_v).mp h; omega⟩
    rcases hx with rfl | rfl
    · have hsub : ({v[u.length - 1]'(by omega), u[u.length -
      2]'(by omega), y₁, y₂} : Finset (Fin n)) ⊆
          G.neighborFinset (u[u.length - 1]'(by omega)) := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [SimpleGraph.mem_neighborFinset]
        rcases hz with rfl | rfl | rfl | rfl
        · exact hu_adj_v (u.length - 1) (by omega) (by omega)
        · have := (hu_rail (u.length - 2) (by omega)).symm
          have heq : u[u.length - 2 + 1]'(by omega) = u[u.length - 1]'(by omega) := by
            congr 1; omega
          rwa [heq] at this
        · exact ha1
        · exact ha2
      have hne_vu : v[u.length - 1]'(by omega) ≠ u[u.length - 2]'(by omega) :=
        fun h => hne_uv _ _ _ _ h.symm
      have h1d := hdisj_0 y₁ hy1; have h2d := hdisj_0 y₂ hy2
      have hcard : ({v[u.length - 1]'(by omega), u[u.length -
        2]'(by omega), y₁, y₂} : Finset (Fin n)).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [hne_vu, h1d.2.1.symm, h2d.2.1.symm]),
          Finset.card_insert_of_notMem (by simp [h1d.2.2.1.symm, h2d.2.2.1.symm]),
          Finset.card_pair hyne]
      have hle := Finset.card_le_card hsub
      rw [hcard, SimpleGraph.card_neighborFinset_eq_degree] at hle
      have := hdeg (u[u.length - 1]'(by omega)); omega
    · have hsub : ({u[u.length - 1]'(by omega), v[u.length -
      2]'(by omega), y₁, y₂} : Finset (Fin n)) ⊆
          G.neighborFinset (v[u.length - 1]'(by omega)) := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [SimpleGraph.mem_neighborFinset]
        rcases hz with rfl | rfl | rfl | rfl
        · exact (hu_adj_v (u.length - 1) (by omega) (by omega)).symm
        · have := (hv_rail (u.length - 2) (by omega)).symm
          have heq : v[u.length - 2 + 1]'(by omega) = v[u.length - 1]'(by omega) := by
            congr 1; omega
          rwa [heq] at this
        · exact ha1
        · exact ha2
      have hne_uv0 : u[u.length - 1]'(by omega) ≠ v[u.length - 2]'(by omega) :=
        fun h => hne_uv _ _ _ _ h
      have h1d := hdisj_0 y₁ hy1; have h2d := hdisj_0 y₂ hy2
      have hcard : ({u[u.length - 1]'(by omega), v[u.length -
        2]'(by omega), y₁, y₂} : Finset (Fin n)).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [hne_uv0, h1d.1.symm, h2d.1.symm]),
          Finset.card_insert_of_notMem (by simp [h1d.2.2.2.symm, h2d.2.2.2.symm]),
          Finset.card_pair hyne]
      have hle := Finset.card_le_card hsub
      rw [hcard, SimpleGraph.card_neighborFinset_eq_degree] at hle
      have := hdeg (v[u.length - 1]'(by omega)); omega
  -- Also: no single vertex at rung `i` can be adjacent to BOTH `u[i+1]` and `v[i+1]` (or `i-1`):
  have hno_both_adj : ∀ (i j : ℕ) (hi : i < u.length) (hj : j < u.length) (x : Fin n),
      (i + 1 = j ∨ j + 1 = i) →
      (x = u[i]'hi ∨ x = v[i]'(by omega)) →
      G.Adj x (u[j]'hj) → G.Adj x (v[j]'(by omega)) → False := by
    intro i j hi hj x hstep hx hxu hxv
    -- One of `i, j` is interior (`1 ≤ · ≤ r - 2`), or else `r ≥ 5` forces `|i - j| ≥ 2`!
    by_cases hj_int : 1 ≤ j ∧ j + 1 < u.length
    · rcases hx with rfl | rfl
      · rcases hinter_v j hj_int.1 (by omega) (u[i]'hi) hxv.symm with h | h | h
        · exact hne_uv _ _ _ _ h
        · exact hne_uv _ _ _ _ h
        · have := (List.Nodup.getElem_inj_iff hnd_u).mp h; omega
      · rcases hinter_u j hj_int.1 hj_int.2 (v[i]'(by omega)) hxu.symm with h | h | h
        · exact hne_uv _ _ _ _ h.symm
        · exact hne_uv _ _ _ _ h.symm
        · have := (List.Nodup.getElem_inj_iff hnd_v).mp h; omega
    · have hi_int : 1 ≤ i ∧ i + 1 < u.length := by omega
      rcases hx with rfl | rfl
      · rcases hinter_u i hi_int.1 hi_int.2 (v[j]'(by omega)) hxv with h | h | h
        · exact hne_uv _ _ _ _ h.symm
        · exact hne_uv _ _ _ _ h.symm
        · have := (List.Nodup.getElem_inj_iff hnd_v).mp h; omega
      · rcases hinter_v i hi_int.1 (by omega) (u[j]'hj) hxu with h | h | h
        · exact hne_uv _ _ _ _ h
        · exact hne_uv _ _ _ _ h
        · have := (List.Nodup.getElem_inj_iff hnd_u).mp h; omega
  -- Helper: if all 4 vertices lie in rungs `{0, r - 1}` we get the closing square!
  have hclosing : (ia = 0 ∨ ia = u.length - 1) → (ib = 0 ∨ ib = u.length - 1) →
      (ic = 0 ∨ ic = u.length - 1) → (id_ = 0 ∨ id_ = u.length - 1) →
      ({a, b, c', d} : Finset (Fin n)) =
        {u[0]'(by omega), v[0]'(by omega),
         u[u.length - 1]'(by omega), v[v.length - 1]'(by omega)} := by
    intro hfa hfb hfc hfd
    have hvf : v[v.length - 1]'(by omega) = v[u.length - 1]'(by omega) := by congr 1; omega
    rw [hvf]
    have hsub : ({a, b, c', d} : Finset (Fin n)) ⊆
        {u[0]'(by omega), v[0]'(by omega),
         u[u.length - 1]'(by omega), v[u.length - 1]'(by omega)} := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      rcases hz with rfl | rfl | rfl | rfl
      · rcases hfa with rfl | rfl <;> rcases hxa with rfl | rfl <;> simp
      · rcases hfb with rfl | rfl <;> rcases hxb with rfl | rfl <;> simp
      · rcases hfc with rfl | rfl <;> rcases hxc with rfl | rfl <;> simp
      · rcases hfd with rfl | rfl <;> rcases hxd with rfl | rfl <;> simp
    have hc1 : ({a, b, c', d} : Finset (Fin n)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hnQ.1.1, hnQ.1.2.1, hnQ.1.2.2]),
        Finset.card_insert_of_notMem (by simp [hnQ.2.1.1, hnQ.2.1.2]), Finset.card_pair hnQ.2.2]
    have hc2 : ({u[0]'(by omega), v[0]'(by omega),
        u[u.length - 1]'(by omega), v[u.length - 1]'(by omega)} : Finset (Fin n)).card ≤ 4 := by
      have h1 := Finset.card_insert_le (u[0]'(by omega))
        ({v[0]'(by omega), u[u.length - 1]'(by omega), v[u.length - 1]'(by omega)} : Finset _)
      have h2 := Finset.card_insert_le (v[0]'(by omega))
        ({u[u.length - 1]'(by omega), v[u.length - 1]'(by omega)} : Finset _)
      have h3 := Finset.card_le_two (a := u[u.length - 1]'(by omega))
        (b := v[u.length - 1]'(by omega))
      omega
    exact Finset.eq_of_subset_of_card_le hsub (by omega)
  -- Helper: if all 4 vertices lie in consecutive rungs `{i, i + 1}` we get rung square `i`!
  have hrung_sq : ∀ (i : ℕ) (hi : i + 1 < u.length),
      (ia = i ∨ ia = i + 1) → (ib = i ∨ ib = i + 1) →
      (ic = i ∨ ic = i + 1) → (id_ = i ∨ id_ = i + 1) →
      ({s(a, b), s(b, c'), s(c', d), s(d, a)} : Finset (Sym2 (Fin n))) =
        {s(u[i]'(by omega), v[i]'(by omega)), s(v[i]'(by omega), v[i + 1]'(by omega)),
         s(v[i + 1]'(by omega), u[i + 1]'hi), s(u[i + 1]'hi, u[i]'(by omega))} := by
    intro i hi hfa hfb hfc hfd
    -- Each edge of the square connects two vertices in `{u[i], v[i], u[i+1], v[i+1]}`, and
    -- cannot be a diagonal `u[i]-v[i+1]` or `v[i]-u[i+1]` (by `hedges` since `r ≥ 5`)!
    have hsub_e : ({s(a, b), s(b, c'), s(c', d), s(d, a)} : Finset (Sym2 (Fin n))) ⊆
        {s(u[i]'(by omega), v[i]'(by omega)), s(v[i]'(by omega), v[i + 1]'(by omega)),
         s(v[i + 1]'(by omega), u[i + 1]'hi), s(u[i + 1]'hi, u[i]'(by omega))} := by
      have h1edge : ∀ (x y : Fin n) (ix iy : ℕ) (hix : ix < u.length) (hiy : iy < u.length),
          (ix = i ∨ ix = i + 1) → (iy = i ∨ iy = i + 1) →
          (x = u[ix]'hix ∨ x = v[ix]'(by omega)) → (y = u[iy]'hiy ∨ y = v[iy]'(by omega)) →
          G.Adj x y →
          s(x, y) ∈ ({s(u[i]'(by omega), v[i]'(by omega)), s(v[i]'(by omega), v[i + 1]'(by omega)),
            s(v[i + 1]'(by omega), u[i + 1]'hi), s(u[i + 1]'hi, u[i]'(by omega))} : Finset _) := by
        intro x y ix iy hix hiy hfx hfy hx hy hxy
        have hxS : x ∈ S := (hmem x).mpr (by
          rcases hx with rfl | rfl <;> [exact List.mem_append_left _ (List.getElem_mem _);
            exact List.mem_append_right _ (List.getElem_mem _)])
        have hyS : y ∈ S := (hmem y).mpr (by
          rcases hy with rfl | rfl <;> [exact List.mem_append_left _ (List.getElem_mem _);
            exact List.mem_append_right _ (List.getElem_mem _)])
        rcases hedges x hxS y hyS hxy with
          ⟨t, ht, hvt, hte⟩ | ⟨t, ht, hte⟩ | ⟨t, hvt, hte⟩ | hend
        · rw [hte]; rw [Sym2.eq_iff] at hte
          have ht_eq : t = ix := by
            rcases hte with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · exact (huniq_rung ix t hix ht _ hx (Or.inl rfl)).symm
            · exact (huniq_rung ix t hix ht _ hx (Or.inr rfl)).symm
          rcases hfx with rfl | rfl
          · subst ht_eq; simp
          · subst ht_eq; simp [Sym2.eq_swap]
        · rw [hte]; rw [Sym2.eq_iff] at hte
          have ht_eq : t = i := by
            rcases hte with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · have := huniq_rung ix t hix (by omega) _ hx (Or.inl rfl)
              have := huniq_rung iy (t + 1) hiy ht _ hy (Or.inl rfl); omega
            · have := huniq_rung ix (t + 1) hix ht _ hx (Or.inl rfl)
              have := huniq_rung iy t hiy (by omega) _ hy (Or.inl rfl); omega
          subst ht_eq; simp [Sym2.eq_swap]
        · rw [hte]; rw [Sym2.eq_iff] at hte
          have ht_eq : t = i := by
            rcases hte with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · have := huniq_rung ix t hix (by omega) _ hx (Or.inr rfl)
              have := huniq_rung iy (t + 1) hiy (by omega) _ hy (Or.inr rfl); omega
            · have := huniq_rung ix (t + 1) hix (by omega) _ hx (Or.inr rfl)
              have := huniq_rung iy t hiy (by omega) _ hy (Or.inr rfl); omega
          subst ht_eq; simp
        · exfalso
          have h0r := hend_rungs ix iy hix hiy x y hx hy hend
          omega
      intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact h1edge a b ia ib hia hib hfa hfb hxa hxb hab
      · exact h1edge b c' ib ic hib hic hfb hfc hxb hxc hbc
      · exact h1edge c' d ic id_ hic hid hfc hfd hxc hxd hcd
      · exact h1edge d a id_ ia hid hia hfd hfa hxd hxa hda
    have hc1 : ({s(a, b), s(b, c'), s(c', d), s(d, a)} : Finset (Sym2 (Fin n))).card = 4 := by
      have h12 : s(a, b) ≠ s(b, c') := by rw [ne_eq, Sym2.eq_iff]; simp [hnQ.1.1, hnQ.1.2.1]
      have h13 : s(a, b) ≠ s(c', d) := by
        rw [ne_eq, Sym2.eq_iff]; simp [hnQ.1.2.1, hnQ.1.2.2, hnQ.2.1.1, hnQ.2.1.2]
      have h14 : s(a, b) ≠ s(d, a) := by
        rw [ne_eq, Sym2.eq_iff]; simp [hnQ.1.2.2, Ne.symm hnQ.1.1, hnQ.2.1.2]
      have h23 : s(b, c') ≠ s(c', d) := by rw [ne_eq, Sym2.eq_iff]; simp [hnQ.2.1.1, hnQ.2.1.2]
      have h24 : s(b, c') ≠ s(d, a) := by
        rw [ne_eq, Sym2.eq_iff]; simp [hnQ.2.1.2, hnQ.2.2]
      have h34 : s(c', d) ≠ s(d, a) := by rw [ne_eq, Sym2.eq_iff]; simp [hnQ.2.2, Ne.symm hnQ.1.2.1]
      rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
        Finset.card_insert_of_notMem (by simp [h23, h24]), Finset.card_pair h34]
    have hc2 : ({s(u[i]'(by omega), v[i]'(by omega)), s(v[i]'(by omega), v[i + 1]'(by omega)),
        s(v[i + 1]'(by omega), u[i + 1]'hi), s(u[i + 1]'hi, u[i]'(by omega))} : Finset _).card ≤
          4 := by
      have h1 := Finset.card_insert_le (s(u[i]'(by omega), v[i]'(by omega)))
        ({s(v[i]'(by omega), v[i + 1]'(by omega)),
          s(v[i + 1]'(by omega), u[i + 1]'hi), s(u[i + 1]'hi, u[i]'(by omega))} : Finset _)
      have h2 := Finset.card_insert_le (s(v[i]'(by omega), v[i + 1]'(by omega)))
        ({s(v[i + 1]'(by omega), u[i + 1]'hi), s(u[i + 1]'hi, u[i]'(by omega))} : Finset _)
      have h3 := Finset.card_le_two (a := s(v[i + 1]'(by omega), u[i + 1]'hi))
        (b := s(u[i + 1]'hi, u[i]'(by omega)))
      omega
    exact Finset.eq_of_subset_of_card_le hsub_e (by omega)
  -- Now split on whether ANY edge of the square is an end-to-end edge!
  by_cases hwrap : ((ia = 0 ∧ ib = u.length - 1) ∨ (ia = u.length - 1 ∧ ib = 0)) ∨
      ((ib = 0 ∧ ic = u.length - 1) ∨ (ib = u.length - 1 ∧ ic = 0)) ∨
      ((ic = 0 ∧ id_ = u.length - 1) ∨ (ic = u.length - 1 ∧ id_ = 0)) ∨
      ((id_ = 0 ∧ ia = u.length - 1) ∨ (id_ = u.length - 1 ∧ ia = 0))
  · right
    -- In EVERY wrap case, `r ≥ 5` forces all 4 vertices into `{0, r - 1}`!
    have h0r_step : ∀ (x y z w : Fin n) (ix iy iz iw : ℕ)
        (hix : ix < u.length) (hiy : iy < u.length) (hiz : iz < u.length) (hiw : iw < u.length),
        y ≠ w → x ≠ z →
        (x = u[ix]'hix ∨ x = v[ix]'(by omega)) → (y = u[iy]'hiy ∨ y = v[iy]'(by omega)) →
        (z = u[iz]'hiz ∨ z = v[iz]'(by omega)) → (w = u[iw]'hiw ∨ w = v[iw]'(by omega)) →
        G.Adj x y → G.Adj y z → G.Adj z w → G.Adj w x →
        ix = 0 → iy = u.length - 1 →
        (iz = 0 ∨ iz = u.length - 1) ∧ (iw = 0 ∨ iw = u.length - 1) := by
      intro x y z w ix iy iz iw hix hiy hiz hiw hyw hxz hx hy hz hw hxy hyz hzw hwx hix0 hiyr
      subst hix0; subst hiyr
      have hz_adj := hadj_rung (u.length - 1) iz hiy hiz y z hy hz hyz
      have hw_adj := hadj_rung iw 0 hiw hix w x hw hx hwx
      have hzw_adj := hadj_rung iz iw hiz hiw z w hz hw hzw
      have hz_not0 : iz ≠ 0 := fun h => by
        subst h; exact hno_two_r0 y x z hxz hy hx hz hxy.symm hyz
      have hw_notr : iw ≠ u.length - 1 := fun h => by
        subst h; exact hno_two_0r x y w hyw hx hy hw hxy hwx.symm
      have hz_ge : iz = u.length - 1 ∨ iz + 1 = u.length - 1 := by
        clear hw_adj hzw_adj h1 h2 h3 h4 hwrap
        rcases hz_adj with (h | h | h) | (⟨_, h⟩ | ⟨_, h⟩) <;> omega
      have hw_le : iw = 0 ∨ iw = 1 := by
        clear hz_adj hzw_adj h1 h2 h3 h4 hwrap
        rcases hw_adj with (h | h | h) | (⟨h, _⟩ | ⟨h, _⟩) <;> omega
      clear hz_adj hw_adj h1 h2 h3 h4 hwrap
      rcases hzw_adj with (h | h | h) | (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> omega
    rcases hwrap with (⟨h1a, h1b⟩ | ⟨h1a, h1b⟩) | (⟨h1b, h1c⟩ | ⟨h1b, h1c⟩) |
        (⟨h1c, h1d⟩ | ⟨h1c, h1d⟩) | (⟨h1d, h1a⟩ | ⟨h1d, h1a⟩)
    · have ⟨hc0, hd0⟩ := h0r_step a b c' d ia ib ic id_ hia hib hic hid
        hnQ.2.1.2 hnQ.1.2.1 hxa hxb hxc hxd hab hbc hcd hda h1a h1b
      exact hclosing (Or.inl h1a) (Or.inr h1b) hc0 hd0
    · have ⟨hd0, hc0⟩ := h0r_step b a d c' ib ia id_ ic hib hia hid hic
        hnQ.1.2.1 hnQ.2.1.2 hxb hxa hxd hxc hab.symm hda.symm hcd.symm hbc.symm h1b h1a
      exact hclosing (Or.inr h1a) (Or.inl h1b) hc0 hd0
    · have ⟨hd0, ha0⟩ := h0r_step b c' d a ib ic id_ ia hib hic hid hia
        (Ne.symm hnQ.1.2.1) hnQ.2.1.2 hxb hxc hxd hxa hbc hcd hda hab h1b h1c
      exact hclosing ha0 (Or.inl h1b) (Or.inr h1c) hd0
    · have ⟨ha0, hd0⟩ := h0r_step c' b a d ic ib ia id_ hic hib hia hid
        hnQ.2.1.2 (Ne.symm hnQ.1.2.1) hxc hxb hxa hxd hbc.symm hab.symm hda.symm hcd.symm h1c h1b
      exact hclosing ha0 (Or.inr h1b) (Or.inl h1c) hd0
    · have ⟨ha0, hb0⟩ := h0r_step c' d a b ic id_ ia ib hic hid hia hib
        (Ne.symm hnQ.2.1.2) (Ne.symm hnQ.1.2.1) hxc hxd hxa hxb hcd hda hab hbc h1c h1d
      exact hclosing ha0 hb0 (Or.inl h1c) (Or.inr h1d)
    · have ⟨hb0, ha0⟩ := h0r_step d c' b a id_ ic ib ia hid hic hib hia
        (Ne.symm hnQ.1.2.1) (Ne.symm hnQ.2.1.2) hxd hxc hxb hxa hcd.symm hbc.symm hab.symm hda.symm
        h1d h1c
      exact hclosing ha0 hb0 (Or.inr h1c) (Or.inl h1d)
    · have ⟨hb0, hc0⟩ := h0r_step d a b c' id_ ia ib ic hid hia hib hic
        hnQ.1.2.1 (Ne.symm hnQ.2.1.2) hxd hxa hxb hxc hda hab hbc hcd h1d h1a
      exact hclosing (Or.inr h1a) hb0 hc0 (Or.inl h1d)
    · have ⟨hc0, hb0⟩ := h0r_step a d c' b ia id_ ic ib hia hid hic hib
        (Ne.symm hnQ.2.1.2) hnQ.1.2.1 hxa hxd hxc hxb hda.symm hcd.symm hbc.symm hab.symm h1a h1d
      exact hclosing (Or.inl h1a) hb0 hc0 (Or.inr h1d)
  · -- No end-to-end edge: all 4 steps change rung by `≤ 1`, so max - min ≤ 1!
    left
    have s1 : ia ≤ ib + 1 ∧ ib ≤ ia + 1 := by
      clear h2 h3 h4
      rcases h1 with (h | h | h) | h <;> [omega; omega; omega; exact absurd (Or.inl h) hwrap]
    have s2 : ib ≤ ic + 1 ∧ ic ≤ ib + 1 := by
      clear h1 h3 h4
      rcases h2 with (h | h | h) | h <;>
        [omega; omega; omega; exact absurd (Or.inr (Or.inl h)) hwrap]
    have s3 : ic ≤ id_ + 1 ∧ id_ ≤ ic + 1 := by
      clear h1 h2 h4
      rcases h3 with (h | h | h) | h <;>
        [omega; omega; omega; exact absurd (Or.inr (Or.inr (Or.inl h))) hwrap]
    have s4 : id_ ≤ ia + 1 ∧ ia ≤ id_ + 1 := by
      clear h1 h2 h3
      rcases h4 with (h | h | h) | h <;>
        [omega; omega; omega; exact absurd (Or.inr (Or.inr (Or.inr h))) hwrap]
    clear h1 h2 h3 h4 hwrap
    -- Cannot have 3 distinct rung indices (else the middle rung has 2 opposite vertices BOTH
    -- adjacent to a vertex at an adjacent rung, contradicting `hno_both_adj`!):
    have hno_three : ∀ (x y z : Fin n) (ix iy iz : ℕ)
        (hix : ix < u.length) (hiy : iy < u.length) (hiz : iz < u.length),
        y ≠ z → iy = iz → (ix + 1 = iy ∨ iy + 1 = ix) →
        (x = u[ix]'hix ∨ x = v[ix]'(by omega)) →
        (y = u[iy]'hiy ∨ y = v[iy]'(by omega)) →
        (z = u[iz]'hiz ∨ z = v[iz]'(by omega)) →
        G.Adj x y → G.Adj x z → False := by
      intro x y z ix iy iz hix hiy hiz hyz heq hstep hx hy hz hxy hxz
      subst heq
      rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
      · exact hyz rfl
      · exact hno_both_adj ix iy hix hiy x hstep hx hxy hxz
      · exact hno_both_adj ix iy hix hiy x hstep hx hxz hxy
      · exact hyz rfl
    -- Also cannot have all 4 vertices in a SINGLE rung (since a rung has only 2 vertices!):
    have hnot_all_eq : ¬(ia = ib ∧ ib = ic ∧ ic = id_) := by
      rintro ⟨h12, h23, h34⟩
      subst h12; subst h23; subst h34
      rcases hxa with rfl | rfl <;> rcases hxb with h | h <;> rcases hxc with h' | h'
      · exact hnQ.1.1 h.symm
      · exact hnQ.1.1 h.symm
      · exact hnQ.1.2.1 h'.symm
      · exact hnQ.2.1.1 (h.trans h'.symm)
      · exact hnQ.2.1.1 (h.trans h'.symm)
      · exact hnQ.1.2.1 h'.symm
      · exact hnQ.1.1 h.symm
      · exact hnQ.1.1 h.symm
    set m := min (min ia ib) (min ic id_) with hm_def
    have hm_le : m ≤ ia ∧ m ≤ ib ∧ m ≤ ic ∧ m ≤ id_ := by
      rw [hm_def]
      exact ⟨le_trans (min_le_left _ _) (min_le_left _ _),
        le_trans (min_le_left _ _) (min_le_right _ _),
        le_trans (min_le_right _ _) (min_le_left _ _),
        le_trans (min_le_right _ _) (min_le_right _ _)⟩
    have hmax_le : ia ≤ m + 1 ∧ ib ≤ m + 1 ∧ ic ≤ m + 1 ∧ id_ ≤ m + 1 := by
      by_contra hgt
      have hcase := four_cycle_step_bound s1 s2 s3 s4 m hm_def hgt
      rcases hcase with ⟨hbd, hstep⟩ | ⟨hac, hstep⟩
      · exact hno_three a b d ia ib id_ hia hib hid hnQ.2.1.2 hbd hstep hxa hxb hxd hab hda.symm
      · exact hno_three b a c' ib ia ic hib hia hic hnQ.1.2.1 hac hstep hxb hxa hxc hab.symm hbc
    have hm_lt : m + 1 < u.length := by
      have hm_eq : m = ia ∨ m = ib ∨ m = ic ∨ m = id_ := by
        rw [hm_def]
        rcases min_choice (min ia ib) (min ic id_) with h1 | h1 <;> rw [h1]
        · rcases min_choice ia ib with h2 | h2 <;> [exact Or.inl h2; exact Or.inr (Or.inl h2)]
        · rcases min_choice ic id_ with h2 | h2 <;>
            [exact Or.inr (Or.inr (Or.inl h2)); exact Or.inr (Or.inr (Or.inr h2))]
      have : ia = m + 1 ∨ ib = m + 1 ∨ ic = m + 1 ∨ id_ = m + 1 := by
        clear hm_def hno_three hrung_sq hclosing hno_two_0r hno_two_r0 hno_both_adj hadj_rung
          hend_rungs huniq_rung hex_rung hedges hinter_u hinter_v
        omega
      rcases this with h | h | h | h <;> omega
    refine ⟨m, hm_lt, by omega, hrung_sq m hm_lt ?_ ?_ ?_ ?_⟩
    · clear hm_def hno_three hrung_sq hclosing; omega
    · clear hm_def hno_three hrung_sq hclosing; omega
    · clear hm_def hno_three hrung_sq hclosing; omega
    · clear hm_def hno_three hrung_sq hclosing; omega



/-! ### Semantic Characterization Lemmas -/

theorem internalLinks_eq (inst : ObstructionCoverInstance 4) (c : ChainComponent (Fin inst.n)) :
    internalLinks inst c =
    inst.links.filter fun e => ∀ v ∈ e, v ∈ c.verts
 :=
  rfl

theorem extLinks_eq (inst : ObstructionCoverInstance 4) [DecidableRel inst.graph.Adj] :
    extLinks inst =
    inst.links.filter fun e =>
      ∀ c ∈ (findChainDecompositionData inst.graph).1, ¬ ∀ v ∈ e, v ∈ c.verts
 :=
  rfl

theorem isLocalCompCover_iff (inst : ObstructionCoverInstance 4) [DecidableRel inst.graph.Adj]
    (c : ChainComponent (Fin inst.n)) (S : Finset (Fin inst.n))
    (F : Finset (Sym2 (Fin inst.n))) :
    IsLocalCompCover inst c S F ↔
    F ⊆ internalLinks inst c ∧
    (∀ v ∈ c.verts, inst.graph.degree v = 3 → v ∉ S → ∃ e ∈ F, v ∈ e) ∧
    (∀ a b c' d : Fin inst.n, IsSquare inst.graph a b c' d →
      a ∈ c.verts → b ∈ c.verts → c' ∈ c.verts → d ∈ c.verts →
      s(a, b) ∈ F ∨ s(b, c') ∈ F ∨ s(c', d) ∈ F ∨ s(d, a) ∈ F)
 :=
  Iff.rfl

theorem betterOptCover_eq (inst : ObstructionCoverInstance 4)
    (a b : Option (Finset (Sym2 (Fin inst.n)))) :
    betterOptCover inst a b =
    match a, b with
    | none, y => y
    | x, none => x
    | some F₁, some F₂ => if coverCost inst F₁ ≤ coverCost inst F₂ then some F₁ else some F₂
 :=
  rfl

theorem ladderEndCandidates_eq {n : ℕ} (u v : List (Fin n)) (hu : 2 ≤ u.length)
    (hv : v.length = u.length) :
    ladderEndCandidates u v hu hv =
    let u0 := u[0]'(by omega); let v0 := v[0]'(by omega)
    let ur := u[u.length - 1]'(by omega); let vr := v[v.length - 1]'(by omega)
    [s(u0, ur), s(v0, vr), s(u0, vr), s(v0, ur)]
 :=
  rfl

theorem ladderEndLinkSubsets_eq (inst : ObstructionCoverInstance 4)
    (c : ChainComponent (Fin inst.n)) (u v : List (Fin inst.n))
    (hu : 2 ≤ u.length) (hv : v.length = u.length) :
    ladderEndLinkSubsets inst c u v hu hv =
    ((ladderEndCandidates u v hu hv).filter fun e => decide (e ∈ internalLinks inst c)).sublists
 :=
  rfl

end Papers.arxiv_2311_17010
