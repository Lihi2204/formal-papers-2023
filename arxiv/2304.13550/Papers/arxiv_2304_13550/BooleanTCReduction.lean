module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pacôme Perrotin, Sylvain Sené, "Turning
   block-sequential automata networks into smaller parallel networks with isomorphic limit
   dynamics", arXiv:2304.13550, https://arxiv.org/abs/2304.13550. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_13550.TangentialCycles

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Parallel Boolean Tangential Cycle Reduction (Section 4.2, Theorem 4)

This module formalizes Section 4.2 (, `main.tex:1093-1140`) of
Pacôme Perrotin and Sylvain Sené, *Turning block-sequential automata networks into smaller parallel
networks with isomorphic limit dynamics* (`arXiv:2304.13550`).

## Main results

* `theorem_bool_reduction_le`: For **any** Boolean tangential cycle `F`, every Algorithm 2 normal
  form `N'` reached from `F_π` has size `N'.carrier.card ≤ tc.maxCycleLength` and isomorphic limit
  dynamics.
* `theorem_bool_reduction_eq`: When all cycles of the Boolean tangential cycle `F` have pairwise
  distinct lengths (`Function.Injective tc.cycleLength`), every Algorithm 2 normal form `N'`
  reached from `F_π` has size **exactly** `tc.maxCycleLength` (and isomorphic limit dynamics).
* `theorem_bool_reduction_counterexample`: Compiling counterexample showing that without the
  distinct-cycle-lengths hypothesis, literal Theorem 4 fails: the 3-node Boolean tangential cycle
  `DC(+, -, 2, 2)` has `maxCycleLength = 2`, yet Algorithm 2 reduces it to the empty network of
  size `0 ≠ 2`.
-/

public section

namespace Papers.arxiv_2304_13550

universe u

/-! ### Part 1: Unconditional upper bound `N'.carrier.card ≤ tc.maxCycleLength` -/

/-- Tracking invariant for Algorithm 2 reductions on a parallel Boolean tangential cycle:
every active vertex represents itself, and every non-central original vertex `s` mapped to an
active vertex `w` has `N.net · w` either constant or a bijective unary map of `src (pred s)`. -/
private def BoolZipInv {S : Type u} {F : AutomataNetwork S Bool}
    (tc : TangentialCycle F) (N : SubNetwork S Bool) : Prop :=
  ∃ src : S → Option N.carrier,
    (∀ u : N.carrier, src u.val = some u) ∧
    (∀ (s : S) (w : N.carrier), src s = some w → (hs : s ≠ tc.central) →
      (∃ c : Bool, ∀ x, N.net x w = c) ∨
      (∃ (p : N.carrier) (b : Bool),
        src (tc.uniquePred s hs) = some p ∧ ∀ x, N.net x w = xor b (x p)))

private theorem boolZipInv_init {S : Type u} [Fintype S]
    {F : AutomataNetwork S Bool} (tc : TangentialCycle F) :
    BoolZipInv tc (SubNetwork.ofFull F) := by
  refine ⟨fun s ↦ some ⟨s, Finset.mem_univ s⟩, fun u ↦ ?_, fun s w hsw hs ↦ ?_⟩
  · rfl
  · have hw : w = ⟨s, Finset.mem_univ s⟩ := Option.some.inj hsw.symm
    subst hw
    right
    obtain ⟨g, hbij, hg⟩ := tc.isNonCentralBijective_of_bool.exists_bijective s hs
    obtain ⟨b, hb⟩ := (bool_bijective_iff_exists_xor g).mp hbij
    refine ⟨⟨tc.uniquePred s hs, Finset.mem_univ _⟩, b, rfl, fun x ↦ ?_⟩
    change F (fun t ↦ x ⟨t, Finset.mem_univ t⟩) s =
      xor b (x ⟨tc.uniquePred s hs, Finset.mem_univ _⟩)
    rw [hg, hb]

private theorem boolZipInv_step {S : Type u} [DecidableEq S] {F : AutomataNetwork S Bool}
    (tc : TangentialCycle F) {N₁ N₂ : SubNetwork S Bool}
    (hinv : BoolZipInv tc N₁) (hstep : AlgoParaRedStep N₁ N₂) :
    BoolZipInv tc N₂ := by
  rcases hinv with ⟨src, hself, hform⟩
  cases hstep with
  | delete u a₀ hno =>
    let src' : S → Option (N₁.deleteStep u a₀).carrier := fun s ↦
      match src s with
      | none => none
      | some w =>
        if h : w.val = u.val then none
        else some ⟨w.val, Finset.mem_erase.mpr ⟨h, w.property⟩⟩
    refine ⟨src', fun w' ↦ ?_, fun s w' hsw' hs ↦ ?_⟩
    · have hwmem : w'.val ∈ N₁.carrier := Finset.mem_of_mem_erase w'.property
      have hwne : w'.val ≠ u.val := (Finset.mem_erase.mp w'.property).1
      dsimp [src']
      rw [hself ⟨w'.val, hwmem⟩]
      simp [hwne]
    · dsimp [src'] at hsw'
      cases hsrc : src s with
      | none => simp [hsrc] at hsw'
      | some w =>
        simp only [hsrc] at hsw'
        split_ifs at hsw' with hwu
        have hw'eq : w' = ⟨w.val, Finset.mem_erase.mpr ⟨hwu, w.property⟩⟩ :=
          (Option.some.inj hsw').symm
        subst hw'eq
        rcases hform s w hsrc hs with ⟨c, hc⟩ | ⟨p, b, hsp, hfx⟩
        · exact Or.inl ⟨c, fun y ↦ hc _⟩
        · have hpu : p.val ≠ u.val := by
            intro hpeq
            have hpu' : p = u := Subtype.ext hpeq
            subst hpu'
            apply hno w
            rw [influences_iff_dependsOnCoord]
            have hfn : (fun x ↦ N₁.net x w) = fun x ↦ xor b (x p) := funext hfx
            rw [hfn]
            have hnc : ∃ a₁ a₂ : Bool, xor b a₁ ≠ xor b a₂ :=
              ⟨false, true, by cases b <;> decide⟩
            exact (dependsOnCoord_comp_eval hnc p p).mpr rfl
          right
          refine ⟨⟨p.val, Finset.mem_erase.mpr ⟨hpu, p.property⟩⟩, b, ?_, fun y ↦ ?_⟩
          · dsimp [src']; simp [hsp, hpu]
          · rw [SubNetwork.deleteStep_net]
            rw [hfx]
            simp [hpu]
  | mergeDelete u v g huv heq =>
    by_cases hnc : ∃ a₁ a₂ : Bool, g a₁ ≠ g a₂
    · -- `g` is bijective, so `g t = xor b₀ t`.
      obtain ⟨b₀, hb₀⟩ := (bool_bijective_iff_exists_xor g).mp
        ((bool_nonconst_iff_bijective g).mp hnc)
      let v' : (N₁.mergeDeleteStep u v g huv).carrier :=
        ⟨v.val, Finset.mem_erase.mpr ⟨fun h ↦ huv (Subtype.ext h.symm), v.property⟩⟩
      let src' : S → Option (N₁.mergeDeleteStep u v g huv).carrier := fun s ↦
        match src s with
        | none => none
        | some w =>
          if h : w.val = u.val then some v'
          else some ⟨w.val, Finset.mem_erase.mpr ⟨h, w.property⟩⟩
      refine ⟨src', fun w' ↦ ?_, fun s w' hsw' hs ↦ ?_⟩
      · have hwmem : w'.val ∈ N₁.carrier := Finset.mem_of_mem_erase w'.property
        have hwne : w'.val ≠ u.val := (Finset.mem_erase.mp w'.property).1
        dsimp [src']
        rw [hself ⟨w'.val, hwmem⟩]
        simp [hwne]
      · dsimp [src'] at hsw'
        cases hsrc : src s with
        | none => simp [hsrc] at hsw'
        | some w =>
          simp only [hsrc] at hsw'
          have hrel : ∃ δ : Bool, ∀ x,
              N₁.net x ⟨w'.val, Finset.mem_of_mem_erase w'.property⟩ = xor δ (N₁.net x w) := by
            split_ifs at hsw' with hwu
            · have hw'eq : w' = v' := (Option.some.inj hsw').symm
              subst hw'eq
              have hwu' : w = u := Subtype.ext hwu
              subst hwu'
              refine ⟨b₀, fun x ↦ ?_⟩
              have hx := heq x
              rw [hb₀] at hx
              cases b₀ <;> cases h1 : N₁.net x v <;> cases h2 : N₁.net x w <;> simp_all
            · have hw'eq : w' = ⟨w.val, Finset.mem_erase.mpr ⟨hwu, w.property⟩⟩ :=
                (Option.some.inj hsw').symm
              subst hw'eq
              exact ⟨false, fun x ↦ by simp⟩
          rcases hrel with ⟨δ, hδ⟩
          rcases hform s w hsrc hs with ⟨c, hc⟩ | ⟨p, b, hsp, hfx⟩
          · left
            refine ⟨xor δ c, fun y ↦ ?_⟩
            rw [SubNetwork.mergeDeleteStep_net, hδ, hc]
          · right
            by_cases hpu : p.val = u.val
            · refine ⟨v', xor (xor δ b) b₀, ?_, fun y ↦ ?_⟩
              · dsimp [src']; simp [hsp, hpu]
              · rw [SubNetwork.mergeDeleteStep_net, hδ, hfx,
                  SubNetwork.liftMerge_self g huv y hpu, hb₀]
                change xor δ (xor b (xor b₀ (y v'))) = xor (xor (xor δ b) b₀) (y v')
                simp
            · refine ⟨⟨p.val, Finset.mem_erase.mpr ⟨hpu, p.property⟩⟩, xor δ b, ?_, fun y ↦ ?_⟩
              · dsimp [src']; simp [hsp, hpu]
              · rw [SubNetwork.mergeDeleteStep_net, hδ, hfx,
                  SubNetwork.liftMerge_of_ne g huv y hpu]
                exact (Bool.xor_assoc δ b _).symm
    · -- `g` is constant (`∀ t, g t = g false`).
      have hgconst : ∀ t : Bool, g t = g false := by
        intro t
        by_contra hne
        exact hnc ⟨t, false, hne⟩
      let src' : S → Option (N₁.mergeDeleteStep u v g huv).carrier := fun s ↦
        match src s with
        | none => none
        | some w =>
          if h : w.val = u.val then none
          else some ⟨w.val, Finset.mem_erase.mpr ⟨h, w.property⟩⟩
      refine ⟨src', fun w' ↦ ?_, fun s w' hsw' hs ↦ ?_⟩
      · have hwmem : w'.val ∈ N₁.carrier := Finset.mem_of_mem_erase w'.property
        have hwne : w'.val ≠ u.val := (Finset.mem_erase.mp w'.property).1
        dsimp [src']
        rw [hself ⟨w'.val, hwmem⟩]
        simp [hwne]
      · dsimp [src'] at hsw'
        cases hsrc : src s with
        | none => simp [hsrc] at hsw'
        | some w =>
          simp only [hsrc] at hsw'
          split_ifs at hsw' with hwu
          have hw'eq : w' = ⟨w.val, Finset.mem_erase.mpr ⟨hwu, w.property⟩⟩ :=
            (Option.some.inj hsw').symm
          subst hw'eq
          rcases hform s w hsrc hs with ⟨c, hc⟩ | ⟨p, b, hsp, hfx⟩
          · exact Or.inl ⟨c, fun y ↦ hc _⟩
          · by_cases hpu : p.val = u.val
            · left
              refine ⟨xor b (g false), fun y ↦ ?_⟩
              rw [SubNetwork.mergeDeleteStep_net, hfx,
                SubNetwork.liftMerge_self g huv y hpu, hgconst]
            · right
              refine ⟨⟨p.val, Finset.mem_erase.mpr ⟨hpu, p.property⟩⟩, b, ?_, fun y ↦ ?_⟩
              · dsimp [src']; simp [hsp, hpu]
              · rw [SubNetwork.mergeDeleteStep_net, hfx,
                  SubNetwork.liftMerge_of_ne g huv y hpu]
                rfl

private theorem boolZipInv_reach {S : Type u} [DecidableEq S] {F : AutomataNetwork S Bool}
    (tc : TangentialCycle F) {N₁ N₂ : SubNetwork S Bool}
    (hinv : BoolZipInv tc N₁) (hreach : AlgoParaRedReach N₁ N₂) :
    BoolZipInv tc N₂ :=
  algoParaRedReach_induction hinv (fun _ hstep ih ↦ boolZipInv_step tc ih hstep) hreach

/-- **Theorem 4 (Unconditional Upper Bound)** (, `main.tex:1116`):
For any Boolean tangential cycle `F`, any Algorithm 2 normal form `N'` reached from `F_π` has
size at most `tc.maxCycleLength` (the length of the largest cycle in `F`) and parallel limit
dynamics isomorphic to `F_π`. -/
theorem theorem_bool_reduction_le {S : Type u} [Fintype S] [DecidableEq S]
    {F : AutomataNetwork S Bool} (tc : TangentialCycle F)
    {N' : SubNetwork S Bool}
    (hreach : AlgoParaRedReach (SubNetwork.ofFull F) N')
    (hnf : IsAlgoParaNormalForm N') :
    N'.carrier.card ≤ tc.maxCycleLength ∧ LimitDynamicsIso F N'.net := by
  obtain ⟨src, hself, hform⟩ := boolZipInv_reach tc (boolZipInv_init tc) hreach
  have huniq : ∀ d : ℕ, ∀ s₁ s₂ : S, ∀ w₁ w₂ : N'.carrier,
      tc.dist s₁ = d → tc.dist s₂ = d → src s₁ = some w₁ → src s₂ = some w₂ → w₁ = w₂ := by
    intro d
    induction d with
    | zero =>
      intro s₁ s₂ w₁ w₂ hd₁ hd₂ hs₁ hs₂
      have hc₁ : s₁ = tc.central := (tc.dist_eq_zero_iff s₁).mp hd₁
      have hc₂ : s₂ = tc.central := (tc.dist_eq_zero_iff s₂).mp hd₂
      subst hc₁; subst hc₂
      exact Option.some.inj (hs₁.symm.trans hs₂)
    | succ d ih =>
      intro s₁ s₂ w₁ w₂ hd₁ hd₂ hs₁ hs₂
      have hne₁ : s₁ ≠ tc.central := fun h ↦ by rw [h, tc.dist_central] at hd₁; omega
      have hne₂ : s₂ ≠ tc.central := fun h ↦ by rw [h, tc.dist_central] at hd₂; omega
      have h1 := hform s₁ w₁ hs₁ hne₁
      have h2 := hform s₂ w₂ hs₂ hne₂
      rcases h1 with ⟨c, hc⟩ | ⟨p₁, b₁, hp₁, hfx₁⟩
      · exact absurd hc (not_const_of_isAlgoParaNormalForm hnf w₁ c)
      rcases h2 with ⟨c, hc⟩ | ⟨p₂, b₂, hp₂, hfx₂⟩
      · exact absurd hc (not_const_of_isAlgoParaNormalForm hnf w₂ c)
      have hdp₁ : tc.dist (tc.uniquePred s₁ hne₁) = d := by
        have := tc.dist_uniquePred hne₁; omega
      have hdp₂ : tc.dist (tc.uniquePred s₂ hne₂) = d := by
        have := tc.dist_uniquePred hne₂; omega
      have hp : p₁ = p₂ := ih _ _ p₁ p₂ hdp₁ hdp₂ hp₁ hp₂
      subst hp
      by_contra hwne
      apply not_factor_of_isAlgoParaNormalForm hnf hwne (fun t ↦ xor (xor b₁ b₂) t)
      intro x
      rw [hfx₁ x, hfx₂ x]
      cases b₁ <;> cases b₂ <;> cases x p₁ <;> rfl
  let f : N'.carrier → Fin tc.maxCycleLength :=
    fun w ↦ ⟨tc.dist w.val, tc.dist_lt_maxCycleLength w.val⟩
  have hfinj : Function.Injective f := by
    intro w₁ w₂ hfeq
    have hdist : tc.dist w₁.val = tc.dist w₂.val := congrArg Fin.val hfeq
    exact huniq (tc.dist w₁.val) w₁.val w₂.val w₁ w₂ rfl hdist.symm (hself w₁) (hself w₂)
  have hcard : N'.carrier.card ≤ tc.maxCycleLength := by
    calc
      N'.carrier.card = Fintype.card N'.carrier := (Fintype.card_coe N'.carrier).symm
      _ ≤ Fintype.card (Fin tc.maxCycleLength) := Fintype.card_le_of_injective f hfinj
      _ = tc.maxCycleLength := Fintype.card_fin tc.maxCycleLength
  have hiso : LimitDynamicsIso F N'.net :=
    limitDynamicsIso_trans (limitDynamicsIso_ofFull F) (algoParaRedReach_sound hreach).2
  exact ⟨hcard, hiso⟩

/-! ### Part 2: Exact equality `N'.carrier.card = tc.maxCycleLength` for distinct cycle lengths -/

/-- Stronger invariant for Boolean tangential cycles with pairwise distinct cycle lengths:
every original vertex `s` has a surviving representative `rep s ∈ N.carrier` at the **same**
distance `tc.dist (rep s) = tc.dist s`, the central vertex never leaves `N.carrier` and retains
all `numCycles` distinct inputs, and every non-central vertex retains its bijective unary law. -/
private def BoolDistinctInv {S : Type u} [DecidableEq S] {F : AutomataNetwork S Bool}
    (tc : TangentialCycle F) (N : SubNetwork S Bool) : Prop :=
  ∃ (rep : S → N.carrier) (cflip : Fin tc.numCycles → Bool),
    (∀ u : N.carrier, rep u.val = u) ∧
    (∀ s : S, tc.dist (rep s).val = tc.dist s) ∧
    (∀ (s : S) (hs : s ≠ tc.central),
      ∃ b : Bool, ∀ x, N.net x (rep s) = xor b (x (rep (tc.uniquePred s hs)))) ∧
    (∀ x, N.net x (rep tc.central) =
      F (fun s ↦ if h : ∃ i : Fin tc.numCycles, s = tc.branchLast i then
        xor (cflip h.choose) (x (rep s)) else false) tc.central)

private theorem boolDistinctInv_central_influences {S : Type u} [Finite S] [DecidableEq S]
    {F : AutomataNetwork S Bool} (tc : TangentialCycle F)
    (hdist : Function.Injective tc.cycleLength)
    {N : SubNetwork S Bool} {rep : S → N.carrier} {cflip : Fin tc.numCycles → Bool}
    (hrep_dist : ∀ s : S, tc.dist (rep s).val = tc.dist s)
    (hcentral : ∀ x, N.net x (rep tc.central) =
      F (fun s ↦ if h : ∃ i : Fin tc.numCycles, s = tc.branchLast i then
        xor (cflip h.choose) (x (rep s)) else false) tc.central) :
    ∀ u : N.carrier,
      Influences N.net u (rep tc.central) ↔ ∃ i : Fin tc.numCycles, u = rep (tc.branchLast i) := by
  have hrep_bl_inj : Function.Injective (fun i : Fin tc.numCycles ↦ rep (tc.branchLast i)) := by
    intro i j hij
    dsimp only at hij
    have hd : tc.dist (rep (tc.branchLast i)).val = tc.dist (rep (tc.branchLast j)).val := by
      rw [hij]
    rw [hrep_dist, hrep_dist, tc.dist_branchLast, tc.dist_branchLast] at hd
    have hpos_i := tc.cycleLength_pos i
    have hpos_j := tc.cycleLength_pos j
    exact hdist (by omega)
  intro u
  constructor
  · intro hinf
    rcases influences_iff_exists_diff.mp hinf with ⟨x, x', hdiff, hne⟩
    rw [hcentral x, hcentral x'] at hne
    by_contra hnot
    apply hne
    apply eq_of_eq_on_influences
    intro s hs
    obtain ⟨i, rfl⟩ := (tc.influences_central_iff s).mp hs
    have hne_u : rep (tc.branchLast i) ≠ u := fun h ↦ hnot ⟨i, h.symm⟩
    have hx : x (rep (tc.branchLast i)) = x' (rep (tc.branchLast i)) :=
      (hdiff (rep (tc.branchLast i))).mpr hne_u
    have hex : ∃ j : Fin tc.numCycles, tc.branchLast i = tc.branchLast j := ⟨i, rfl⟩
    simp [hex, hx]
  · rintro ⟨i, rfl⟩
    have hinfF : Influences F (tc.branchLast i) tc.central := tc.branchLast_influences_central i
    rcases influences_iff_exists_diff.mp hinfF with ⟨y, y', hdiff, hne⟩
    -- Build configurations `x, x'` on `N.carrier` matching `y, y'` on `{ branchLast j }`.
    let x : N.carrier → Bool := fun w ↦
      if h : ∃ j : Fin tc.numCycles, w = rep (tc.branchLast j) then
        xor (cflip h.choose) (y (tc.branchLast h.choose))
      else false
    let x' : N.carrier → Bool := fun w ↦
      if h : ∃ j : Fin tc.numCycles, w = rep (tc.branchLast j) then
        xor (cflip h.choose) (y' (tc.branchLast h.choose))
      else false
    have hmatch : ∀ (z : S → Bool) (cfg : N.carrier → Bool),
        (∀ j : Fin tc.numCycles, cfg (rep (tc.branchLast j)) =
          xor (cflip j) (z (tc.branchLast j))) →
        N.net cfg (rep tc.central) = F z tc.central := by
      intro z cfg hcfg
      rw [hcentral cfg]
      apply eq_of_eq_on_influences
      intro s hs
      obtain ⟨j, rfl⟩ := (tc.influences_central_iff s).mp hs
      have hex : ∃ k : Fin tc.numCycles, tc.branchLast j = tc.branchLast k := ⟨j, rfl⟩
      have hch : hex.choose = j := (tc.branchLast_injective hex.choose_spec).symm
      simp only [hex, ↓reduceDIte, hch, hcfg j]
      cases cflip j <;> cases z (tc.branchLast j) <;> rfl
    have hcfg_x : ∀ j : Fin tc.numCycles,
        x (rep (tc.branchLast j)) = xor (cflip j) (y (tc.branchLast j)) := by
      intro j
      have hex : ∃ k : Fin tc.numCycles, rep (tc.branchLast j) = rep (tc.branchLast k) := ⟨j, rfl⟩
      have hch : hex.choose = j := (hrep_bl_inj hex.choose_spec).symm
      simp [x, hex, hch]
    have hcfg_x' : ∀ j : Fin tc.numCycles,
        x' (rep (tc.branchLast j)) = xor (cflip j) (y' (tc.branchLast j)) := by
      intro j
      have hex : ∃ k : Fin tc.numCycles, rep (tc.branchLast j) = rep (tc.branchLast k) := ⟨j, rfl⟩
      have hch : hex.choose = j := (hrep_bl_inj hex.choose_spec).symm
      simp [x', hex, hch]
    rw [influences_iff_exists_diff]
    refine ⟨x, x', fun w ↦ ?_, ?_⟩
    · constructor
      · intro hwx hwu
        subst hwu
        rw [hcfg_x i, hcfg_x' i] at hwx
        have hy : y (tc.branchLast i) = y' (tc.branchLast i) := by
          cases cflip i <;> cases y (tc.branchLast i) <;> cases y' (tc.branchLast i) <;> simp_all
        exact absurd rfl ((hdiff (tc.branchLast i)).mp hy)
      · intro hwu
        by_cases hex : ∃ j : Fin tc.numCycles, w = rep (tc.branchLast j)
        · obtain ⟨j, rfl⟩ := hex
          have hji : j ≠ i := fun h ↦ hwu (by rw [h])
          have hbl : tc.branchLast j ≠ tc.branchLast i := fun h ↦ hji (tc.branchLast_injective h)
          rw [hcfg_x j, hcfg_x' j, (hdiff (tc.branchLast j)).mpr hbl]
        · simp [x, x', hex]
    · rw [hmatch y x hcfg_x, hmatch y' x' hcfg_x']
      exact hne

private theorem boolDistinctInv_init {S : Type u} [Fintype S] [DecidableEq S]
    {F : AutomataNetwork S Bool} (tc : TangentialCycle F) :
    BoolDistinctInv tc (SubNetwork.ofFull F) := by
  refine ⟨fun s ↦ ⟨s, Finset.mem_univ s⟩, fun _ ↦ false, fun _ ↦ rfl, fun _ ↦ rfl,
    fun s hs ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨g, hbij, hg⟩ := tc.isNonCentralBijective_of_bool.exists_bijective s hs
    obtain ⟨b, hb⟩ := (bool_bijective_iff_exists_xor g).mp hbij
    refine ⟨b, fun x ↦ ?_⟩
    change F (fun t ↦ x ⟨t, Finset.mem_univ t⟩) s =
      xor b (x ⟨tc.uniquePred s hs, Finset.mem_univ _⟩)
    rw [hg, hb]
  · change F (fun t ↦ x ⟨t, Finset.mem_univ t⟩) tc.central = _
    apply eq_of_eq_on_influences
    intro s hs
    obtain ⟨i, rfl⟩ := (tc.influences_central_iff s).mp hs
    have hex : ∃ j : Fin tc.numCycles, tc.branchLast i = tc.branchLast j := ⟨i, rfl⟩
    simp [hex]

private theorem boolDistinctInv_step {S : Type u} [Finite S] [DecidableEq S]
    {F : AutomataNetwork S Bool} (tc : TangentialCycle F)
    (hdist : Function.Injective tc.cycleLength)
    {N₁ N₂ : SubNetwork S Bool}
    (hinv : BoolDistinctInv tc N₁) (hstep : AlgoParaRedStep N₁ N₂) :
    BoolDistinctInv tc N₂ := by
  rcases hinv with ⟨rep, cflip, hself, hrep_dist, hnoncent, hcent⟩
  have hcent_inf := boolDistinctInv_central_influences tc hdist hrep_dist hcent
  have hrep_c_val : (rep tc.central).val = tc.central :=
    (tc.dist_eq_zero_iff _).mp (by rw [hrep_dist, tc.dist_central])
  have hnoncent_inf : ∀ (u : N₁.carrier) (hu : u ≠ rep tc.central),
      ∃ p : N₁.carrier, tc.dist p.val + 1 = tc.dist u.val ∧
        (∀ w : N₁.carrier, Influences N₁.net w u ↔ w = p) := by
    intro u hu
    have hune : u.val ≠ tc.central := fun h ↦ hu (by rw [← hself u, h])
    obtain ⟨b, hb⟩ := hnoncent u.val hune
    rw [hself u] at hb
    refine ⟨rep (tc.uniquePred u.val hune), ?_, fun w ↦ ?_⟩
    · rw [hrep_dist, tc.dist_uniquePred hune]
    · rw [influences_iff_dependsOnCoord]
      have hfn : (fun x ↦ N₁.net x u) = fun x ↦ xor b (x (rep (tc.uniquePred u.val hune))) :=
        funext hb
      rw [hfn]
      exact dependsOnCoord_comp_eval ⟨false, true, by cases b <;> decide⟩ w _
  cases hstep with
  | delete u _ hno =>
    exfalso
    rcases tc.exists_out_edge u.val with ⟨i, hi⟩ | ⟨v, hv, hpred⟩
    · have hinf : Influences N₁.net u (rep tc.central) := by
        rw [hcent_inf]
        exact ⟨i, by rw [← hi, hself u]⟩
      exact hno (rep tc.central) hinf
    · obtain ⟨b, hb⟩ := hnoncent v hv
      have hinf : Influences N₁.net u (rep v) := by
        rw [influences_iff_dependsOnCoord]
        have hfn : (fun x ↦ N₁.net x (rep v)) = fun x ↦ xor b (x u) := by
          funext x
          rw [hb x, hpred, hself u]
        rw [hfn]
        exact (dependsOnCoord_comp_eval ⟨false, true, by cases b <;> decide⟩ u u).mpr rfl
      exact hno (rep v) hinf
  | mergeDelete u v g huv heq =>
    -- Prove `u ≠ rep tc.central`, `v ≠ rep tc.central`, `tc.dist u.val = tc.dist v.val`,
    -- and `g` is bijective (`xor b₀`).
    have hnot_cent_dep : ∀ (w : N₁.carrier), w ≠ rep tc.central →
        (¬ ∃ g' : Bool → Bool, ∀ x, N₁.net x (rep tc.central) = g' (N₁.net x w)) ∧
        (¬ ∃ g' : Bool → Bool, ∀ x, N₁.net x w = g' (N₁.net x (rep tc.central))) := by
      intro w hw
      obtain ⟨p, hpd, hwinf⟩ := hnoncent_inf w hw
      have hwp_ne_all : ∀ i : Fin tc.numCycles,
          tc.dist (rep (tc.branchLast i)).val = tc.cycleLength i - 1 := by
        intro i; rw [hrep_dist, tc.dist_branchLast]
      -- Can `rep tc.central` depend only on `p`?
      have hnot_only_p : ∃ q : N₁.carrier, q ≠ p ∧ Influences N₁.net q (rep tc.central) := by
        by_cases h1 : tc.numCycles = 1
        · let i0 : Fin tc.numCycles := ⟨0, tc.numCycles_pos⟩
          refine ⟨rep (tc.branchLast i0), ?_, (hcent_inf _).mpr ⟨i0, rfl⟩⟩
          intro hEq
          have hdw := tc.dist_lt_maxCycleLength w.val
          have hmax : tc.maxCycleLength = tc.cycleLength i0 := by
            obtain ⟨j, hj⟩ := tc.exists_cycleLength_eq_maxCycleLength
            have hji : j = i0 := by ext; omega
            rw [← hj, hji]
          have hd1 : tc.dist p.val = tc.cycleLength i0 - 1 := by
            rw [← hEq, hwp_ne_all i0]
          omega
        · have hge2 : 2 ≤ tc.numCycles := by have := tc.numCycles_pos; omega
          let i0 : Fin tc.numCycles := ⟨0, by omega⟩
          let i1 : Fin tc.numCycles := ⟨1, by omega⟩
          have hne01 : rep (tc.branchLast i0) ≠ rep (tc.branchLast i1) := by
            intro hEq
            have hd01 : tc.cycleLength i0 - 1 = tc.cycleLength i1 - 1 := by
              rw [← hwp_ne_all i0, ← hwp_ne_all i1, hEq]
            have hp0 := tc.cycleLength_pos i0
            have hp1 := tc.cycleLength_pos i1
            have heq_len : tc.cycleLength i0 = tc.cycleLength i1 := by omega
            have := hdist heq_len
            have : (0 : ℕ) = 1 := congrArg Fin.val this
            omega
          by_cases h0 : rep (tc.branchLast i0) = p
          · exact ⟨rep (tc.branchLast i1), fun h ↦ hne01 (h0.trans h.symm),
              (hcent_inf _).mpr ⟨i1, rfl⟩⟩
          · exact ⟨rep (tc.branchLast i0), h0, (hcent_inf _).mpr ⟨i0, rfl⟩⟩
      obtain ⟨q, hqp, hqinf⟩ := hnot_only_p
      constructor
      · rintro ⟨g', hg'⟩
        have hq_w : Influences N₁.net q w := by
          rcases influences_iff_exists_diff.mp hqinf with ⟨x, x', hdiff, hne⟩
          rw [hg' x, hg' x'] at hne
          exact influences_iff_exists_diff.mpr ⟨x, x', hdiff, fun h ↦ hne (congrArg g' h)⟩
        exact hqp ((hwinf q).mp hq_w)
      · rintro ⟨g', hg'⟩
        have hnc_w : ∃ a b : Bool, g' a ≠ g' b := by
          have hpinf : Influences N₁.net p w := (hwinf p).mpr rfl
          rcases influences_iff_exists_diff.mp hpinf with ⟨x, x', _, hne⟩
          rw [hg' x, hg' x'] at hne
          exact ⟨N₁.net x (rep tc.central), N₁.net x' (rep tc.central), hne⟩
        have hbij' := (bool_nonconst_iff_bijective g').mp hnc_w
        have hq_w : Influences N₁.net q w := by
          rcases influences_iff_exists_diff.mp hqinf with ⟨x, x', hdiff, hne⟩
          exact influences_iff_exists_diff.mpr ⟨x, x', hdiff, fun h ↦ by
            rw [hg' x, hg' x'] at h
            exact hne (hbij'.1 h)⟩
        exact hqp ((hwinf q).mp hq_w)
    have huc : u ≠ rep tc.central := by
      intro hEq; subst hEq
      exact (hnot_cent_dep v huv.symm).1 ⟨g, heq⟩
    have hvc : v ≠ rep tc.central := by
      intro hEq; subst hEq
      exact (hnot_cent_dep u huv).2 ⟨g, heq⟩
    obtain ⟨pu, hpud, huinf⟩ := hnoncent_inf u huc
    obtain ⟨pv, hpvd, hvinf⟩ := hnoncent_inf v hvc
    have hpu_eq_pv : pu = pv := by
      have hpu_v : Influences N₁.net pu v := by
        rcases influences_iff_exists_diff.mp ((huinf pu).mpr rfl) with ⟨x, x', hdiff, hne⟩
        rw [heq x, heq x'] at hne
        exact influences_iff_exists_diff.mpr ⟨x, x', hdiff, fun h ↦ hne (congrArg g h)⟩
      exact (hvinf pu).mp hpu_v
    have hdist_uv : tc.dist u.val = tc.dist v.val := by
      rw [hpu_eq_pv] at hpud; omega
    have hnc_g : ∃ a b : Bool, g a ≠ g b := by
      rcases influences_iff_exists_diff.mp ((huinf pu).mpr rfl) with ⟨x, x', _, hne⟩
      rw [heq x, heq x'] at hne
      exact ⟨N₁.net x v, N₁.net x' v, hne⟩
    obtain ⟨b₀, hb₀⟩ := (bool_bijective_iff_exists_xor g).mp
      ((bool_nonconst_iff_bijective g).mp hnc_g)
    let v' : (N₁.mergeDeleteStep u v g huv).carrier :=
      ⟨v.val, Finset.mem_erase.mpr ⟨fun h ↦ huv (Subtype.ext h.symm), v.property⟩⟩
    let rep' : S → (N₁.mergeDeleteStep u v g huv).carrier := fun s ↦
      if h : (rep s).val = u.val then v'
      else ⟨(rep s).val, Finset.mem_erase.mpr ⟨h, (rep s).property⟩⟩
    let cflip' : Fin tc.numCycles → Bool := fun i ↦
      if (rep (tc.branchLast i)).val = u.val then xor (cflip i) b₀ else cflip i
    refine ⟨rep', cflip', fun w' ↦ ?_, fun s ↦ ?_, fun s hs ↦ ?_, fun y ↦ ?_⟩
    · have hwmem : w'.val ∈ N₁.carrier := Finset.mem_of_mem_erase w'.property
      have hwne : w'.val ≠ u.val := (Finset.mem_erase.mp w'.property).1
      dsimp [rep']
      have hsu : rep w'.val = ⟨w'.val, hwmem⟩ := hself ⟨w'.val, hwmem⟩
      simp [hsu, hwne]
    · dsimp [rep']
      split_ifs with hru
      · change tc.dist v.val = tc.dist s
        rw [← hdist_uv, ← hru, hrep_dist s]
      · exact hrep_dist s
    · obtain ⟨b, hb⟩ := hnoncent s hs
      have hrel : ∃ δ : Bool, ∀ x,
          N₁.net x ⟨(rep' s).val, Finset.mem_of_mem_erase (rep' s).property⟩ =
            xor δ (N₁.net x (rep s)) := by
        by_cases hru : (rep s).val = u.val
        · have hru' : rep s = u := Subtype.ext hru
          have hsub : (⟨(rep' s).val, Finset.mem_of_mem_erase (rep' s).property⟩ : N₁.carrier) =
              v := by
            apply Subtype.ext
            change (rep' s).val = v.val
            simp only [rep', hru, ↓reduceDIte]
            rfl
          refine ⟨b₀, fun x ↦ ?_⟩
          rw [hsub, hru']
          have hx := heq x
          rw [hb₀] at hx
          cases b₀ <;> cases h1 : N₁.net x v <;> cases h2 : N₁.net x u <;> simp_all
        · have hsub : (⟨(rep' s).val, Finset.mem_of_mem_erase (rep' s).property⟩ : N₁.carrier) =
              rep s := by
            apply Subtype.ext
            change (rep' s).val = (rep s).val
            simp only [rep', hru, ↓reduceDIte]
          exact ⟨false, fun x ↦ by rw [hsub]; simp⟩
      rcases hrel with ⟨δ, hδ⟩
      by_cases hpu : (rep (tc.uniquePred s hs)).val = u.val
      · refine ⟨xor (xor δ b) b₀, fun y ↦ ?_⟩
        rw [SubNetwork.mergeDeleteStep_net, hδ, hb, SubNetwork.liftMerge_self g huv y hpu, hb₀]
        have hrp : rep' (tc.uniquePred s hs) = v' := by simp only [rep', hpu, ↓reduceDIte]
        rw [hrp]
        change xor δ (xor b (xor b₀ (y v'))) = xor (xor (xor δ b) b₀) (y v')
        simp
      · refine ⟨xor δ b, fun y ↦ ?_⟩
        rw [SubNetwork.mergeDeleteStep_net, hδ, hb, SubNetwork.liftMerge_of_ne g huv y hpu]
        have hrp : rep' (tc.uniquePred s hs) =
            ⟨(rep (tc.uniquePred s hs)).val,
              Finset.mem_erase.mpr ⟨hpu, (rep (tc.uniquePred s hs)).property⟩⟩ := by
          simp only [rep', hpu, ↓reduceDIte]
        rw [hrp]
        exact (Bool.xor_assoc δ b _).symm
    · have hrcne : (rep tc.central).val ≠ u.val := fun h ↦ huc (Subtype.ext h.symm)
      have hrep'_c : (⟨(rep' tc.central).val,
          Finset.mem_of_mem_erase (rep' tc.central).property⟩ : N₁.carrier) = rep tc.central := by
        apply Subtype.ext
        change (rep' tc.central).val = (rep tc.central).val
        simp only [rep', hrcne, ↓reduceDIte]
      rw [SubNetwork.mergeDeleteStep_net, hrep'_c, hcent]
      apply eq_of_eq_on_influences
      intro s hs
      obtain ⟨i, rfl⟩ := (tc.influences_central_iff s).mp hs
      have hex : ∃ j : Fin tc.numCycles, tc.branchLast i = tc.branchLast j := ⟨i, rfl⟩
      have hch : hex.choose = i := (tc.branchLast_injective hex.choose_spec).symm
      simp only [hex, ↓reduceDIte, hch]
      by_cases hiu : (rep (tc.branchLast i)).val = u.val
      · rw [SubNetwork.liftMerge_self g huv y hiu, hb₀]
        have hri : rep' (tc.branchLast i) = v' := by simp only [rep', hiu, ↓reduceDIte]
        have hcf : cflip' i = xor (cflip i) b₀ := by simp only [cflip', hiu, ↓reduceIte]
        rw [hri, hcf]
        exact (Bool.xor_assoc (cflip i) b₀ _).symm
      · rw [SubNetwork.liftMerge_of_ne g huv y hiu]
        have hri : rep' (tc.branchLast i) =
            ⟨(rep (tc.branchLast i)).val,
              Finset.mem_erase.mpr ⟨hiu, (rep (tc.branchLast i)).property⟩⟩ := by
          simp only [rep', hiu, ↓reduceDIte]
        have hcf : cflip' i = cflip i := by simp only [cflip', hiu, ↓reduceIte]
        rw [hri, hcf]
        rfl

private theorem boolDistinctInv_reach {S : Type u} [Finite S] [DecidableEq S]
    {F : AutomataNetwork S Bool} (tc : TangentialCycle F)
    (hdist : Function.Injective tc.cycleLength)
    {N₁ N₂ : SubNetwork S Bool}
    (hinv : BoolDistinctInv tc N₁) (hreach : AlgoParaRedReach N₁ N₂) :
    BoolDistinctInv tc N₂ :=
  algoParaRedReach_induction hinv (fun _ hstep ih ↦ boolDistinctInv_step tc hdist ih hstep) hreach

/-- **Theorem 4 (Sharp Exact Equality)** (, `main.tex:1116-1120`):
For any Boolean tangential cycle `F` whose cycles have pairwise distinct lengths
(`Function.Injective tc.cycleLength`), every Algorithm 2 normal form `N'` reached from `F_π` has
size **exactly** `tc.maxCycleLength` (the length of the largest cycle in `F`) and parallel limit
dynamics isomorphic to `F_π`. -/
theorem theorem_bool_reduction_eq {S : Type u} [Fintype S] [DecidableEq S]
    {F : AutomataNetwork S Bool} (tc : TangentialCycle F)
    (hdist : Function.Injective tc.cycleLength)
    {N' : SubNetwork S Bool}
    (hreach : AlgoParaRedReach (SubNetwork.ofFull F) N')
    (hnf : IsAlgoParaNormalForm N') :
    N'.carrier.card = tc.maxCycleLength ∧ LimitDynamicsIso F N'.net := by
  have ⟨hle, hiso⟩ := theorem_bool_reduction_le tc hreach hnf
  obtain ⟨rep, _, _, hrep_dist, _, _⟩ :=
    boolDistinctInv_reach tc hdist (boolDistinctInv_init tc) hreach
  let f : N'.carrier → Fin tc.maxCycleLength :=
    fun w ↦ ⟨tc.dist w.val, tc.dist_lt_maxCycleLength w.val⟩
  have hsurj : Function.Surjective f := by
    intro d
    obtain ⟨s, hs⟩ := tc.exists_dist_eq d.isLt
    refine ⟨rep s, ?_⟩
    ext
    change tc.dist (rep s).val = d.val
    rw [hrep_dist s, hs]
  have hge : tc.maxCycleLength ≤ N'.carrier.card := by
    calc
      tc.maxCycleLength = Fintype.card (Fin tc.maxCycleLength) := (Fintype.card_fin _).symm
      _ ≤ Fintype.card N'.carrier := Fintype.card_le_of_surjective f hsurj
      _ = N'.carrier.card := Fintype.card_coe N'.carrier
  exact ⟨le_antisymm hle hge, hiso⟩

/-! ### Part 3: Counterexample to literal Theorem 4 without distinct cycle lengths -/

/-- The 3-node Boolean disjunctive double cycle `DC(+, -, 2, 2)` on `Fin 3`:
`f₀(x) = x₁ ∨ ¬x₂`, `f₁(x) = x₀`, `f₂(x) = x₀`. -/
@[expose]
def dcTwoTwoPosNeg : AutomataNetwork (Fin 3) Bool :=
  fun x i ↦
    match i with
    | ⟨0, _⟩ => x 1 || !x 2
    | ⟨1, _⟩ => x 0
    | ⟨2, _⟩ => x 0

/-- Local transition function of `dcTwoTwoPosNeg` at vertex `0`. -/
theorem dcTwoTwoPosNeg_zero (x : Fin 3 → Bool) : dcTwoTwoPosNeg x 0 = (x 1 || !x 2) := rfl

/-- Local transition function of `dcTwoTwoPosNeg` at vertex `1`. -/
theorem dcTwoTwoPosNeg_one (x : Fin 3 → Bool) : dcTwoTwoPosNeg x 1 = x 0 := rfl

/-- Local transition function of `dcTwoTwoPosNeg` at vertex `2`. -/
theorem dcTwoTwoPosNeg_two (x : Fin 3 → Bool) : dcTwoTwoPosNeg x 2 = x 0 := rfl

/-- `dcTwoTwoPosNeg` is a genuine Boolean tangential cycle with two cycles of length `2`
(`maxCycleLength = 2`). -/
@[expose]
def dcTwoTwoPosNeg_tc : TangentialCycle dcTwoTwoPosNeg where
  numCycles := 2
  numCycles_pos := by omega
  tangent := [0]
  tangent_nonempty := by decide
  tangent_nodup := by decide
  branches
    | ⟨0, _⟩ => [1]
    | ⟨1, _⟩ => [2]
  branches_nodup := by intro i; fin_cases i <;> decide
  tangent_disjoint_branch := by intro i x hx; fin_cases i <;> simp_all
  branches_pairwise_disjoint := by
    intro i j hij x hxi
    fin_cases i <;> fin_cases j <;> simp_all
  at_most_one_empty_branch := by
    intro i j hi
    fin_cases i <;> simp at hi
  covers := by
    intro s
    fin_cases s
    · exact Or.inl (by simp)
    · exact Or.inr ⟨0, by simp⟩
    · exact Or.inr ⟨1, by simp⟩
  adj_iff := by
    intro u v
    rw [interactionDigraph_adj, influences_iff_exists_update]
    fin_cases u <;> fin_cases v
    · simp only [pathEdge_singleton, false_or, Fin.exists_fin_two, Fin.isValue,
        List.getLast_singleton, List.head_cons, List.cons_append, List.nil_append,
        pathEdge_cons_cons]
      constructor
      · rintro ⟨x, a, hne⟩; exact absurd (by simp [dcTwoTwoPosNeg]) hne
      · intro h; simp at h
    · simp only [pathEdge_singleton, false_or, Fin.exists_fin_two, Fin.isValue,
        List.getLast_singleton, List.head_cons, List.cons_append, List.nil_append,
        pathEdge_cons_cons]
      exact ⟨fun _ ↦ by left; left; decide, fun _ ↦ ⟨fun _ ↦ false, true, by decide⟩⟩
    · simp only [pathEdge_singleton, false_or, Fin.exists_fin_two, Fin.isValue,
        List.getLast_singleton, List.head_cons, List.cons_append, List.nil_append,
        pathEdge_cons_cons]
      exact ⟨fun _ ↦ by right; left; decide, fun _ ↦ ⟨fun _ ↦ false, true, by decide⟩⟩
    · simp only [pathEdge_singleton, false_or, Fin.exists_fin_two, Fin.isValue,
        List.getLast_singleton, List.head_cons, List.cons_append, List.nil_append,
        pathEdge_cons_cons]
      exact ⟨fun _ ↦ by left; right; left; decide,
        fun _ ↦ ⟨fun i ↦ i == 2, true, by decide⟩⟩
    · simp only [pathEdge_singleton, false_or, Fin.exists_fin_two, Fin.isValue,
        List.getLast_singleton, List.head_cons, List.cons_append, List.nil_append,
        pathEdge_cons_cons]
      constructor
      · rintro ⟨x, a, hne⟩; exact absurd (by simp [dcTwoTwoPosNeg]) hne
      · intro h; simp at h
    · simp only [pathEdge_singleton, false_or, Fin.exists_fin_two, Fin.isValue,
        List.getLast_singleton, List.head_cons, List.cons_append, List.nil_append,
        pathEdge_cons_cons]
      constructor
      · rintro ⟨x, a, hne⟩; exact absurd (by simp [dcTwoTwoPosNeg]) hne
      · intro h; simp at h
    · simp only [pathEdge_singleton, false_or, Fin.exists_fin_two, Fin.isValue,
        List.getLast_singleton, List.head_cons, List.cons_append, List.nil_append,
        pathEdge_cons_cons]
      exact ⟨fun _ ↦ by right; right; left; decide,
        fun _ ↦ ⟨fun _ ↦ false, true, by decide⟩⟩
    · simp only [pathEdge_singleton, false_or, Fin.exists_fin_two, Fin.isValue,
        List.getLast_singleton, List.head_cons, List.cons_append, List.nil_append,
        pathEdge_cons_cons]
      constructor
      · rintro ⟨x, a, hne⟩; exact absurd (by simp [dcTwoTwoPosNeg]) hne
      · intro h; simp at h
    · simp only [pathEdge_singleton, false_or, Fin.exists_fin_two, Fin.isValue,
        List.getLast_singleton, List.head_cons, List.cons_append, List.nil_append,
        pathEdge_cons_cons]
      constructor
      · rintro ⟨x, a, hne⟩; exact absurd (by simp [dcTwoTwoPosNeg]) hne
      · intro h; simp at h

/-- Tangent list of `dcTwoTwoPosNeg_tc`. -/
theorem dcTwoTwoPosNeg_tc_tangent : dcTwoTwoPosNeg_tc.tangent = [0] := rfl

/-- Tangent length of `dcTwoTwoPosNeg_tc`. -/
theorem dcTwoTwoPosNeg_tc_tangentLength : dcTwoTwoPosNeg_tc.tangentLength = 0 := rfl

/-- Central automaton of `dcTwoTwoPosNeg_tc`. -/
theorem dcTwoTwoPosNeg_tc_central : dcTwoTwoPosNeg_tc.central = 0 := rfl

/-- Tangent end of `dcTwoTwoPosNeg_tc`. -/
theorem dcTwoTwoPosNeg_tc_tangentEnd : dcTwoTwoPosNeg_tc.tangentEnd = 0 := rfl

/-- Branch `0` path of `dcTwoTwoPosNeg_tc`. -/
theorem dcTwoTwoPosNeg_tc_branchPath_zero :
    dcTwoTwoPosNeg_tc.branchPath ⟨0, by decide⟩ = [0, 1, 0] := rfl

/-- Branch `1` path of `dcTwoTwoPosNeg_tc`. -/
theorem dcTwoTwoPosNeg_tc_branchPath_one :
    dcTwoTwoPosNeg_tc.branchPath ⟨1, by decide⟩ = [0, 2, 0] := rfl

/-- **Counterexample to literal Theorem 4** (`main.tex:1116-1120`): `dcTwoTwoPosNeg` is a Boolean
tangential cycle with `maxCycleLength = 2`, yet Algorithm 2 applied to `(dcTwoTwoPosNeg)_π`
reduces it to an Algorithm 2 normal form of size `0 ≠ 2` (the empty network). -/
theorem theorem_bool_reduction_counterexample :
    dcTwoTwoPosNeg_tc.maxCycleLength = 2 ∧
      ∃ N' : SubNetwork (Fin 3) Bool,
        AlgoParaRedReach (SubNetwork.ofFull dcTwoTwoPosNeg) N' ∧
        IsAlgoParaNormalForm N' ∧
        N'.carrier.card = 0 := by
  have hmax : dcTwoTwoPosNeg_tc.maxCycleLength = 2 := by
    apply le_antisymm
    · apply dcTwoTwoPosNeg_tc.maxCycleLength_le
      intro i
      fin_cases i <;> simp [TangentialCycle.cycleLength_eq, dcTwoTwoPosNeg_tc]
    · have h0 := dcTwoTwoPosNeg_tc.cycleLength_le_maxCycleLength ⟨0, by decide⟩
      have hlen : dcTwoTwoPosNeg_tc.cycleLength ⟨0, by decide⟩ = 2 := by
        simp [TangentialCycle.cycleLength_eq, dcTwoTwoPosNeg_tc]
      omega
  refine ⟨hmax, ?_⟩
  let N₀ : SubNetwork (Fin 3) Bool := SubNetwork.ofFull dcTwoTwoPosNeg
  let u2 : N₀.carrier := ⟨(2 : Fin 3), Finset.mem_univ (2 : Fin 3)⟩
  let u1 : N₀.carrier := ⟨(1 : Fin 3), Finset.mem_univ (1 : Fin 3)⟩
  have h21 : u2 ≠ u1 := by decide
  have hstep1 : AlgoParaRedStep N₀ (N₀.mergeDeleteStep u2 u1 id h21) := by
    apply AlgoParaRedStep.mergeDelete u2 u1 id h21
    intro x
    rfl
  let N₁ := N₀.mergeDeleteStep u2 u1 id h21
  have hmem0_1 : (0 : Fin 3) ∈ N₁.carrier := by simp [N₁, N₀, u2]
  have hmem1_1 : (1 : Fin 3) ∈ N₁.carrier := by simp [N₁, N₀, u2]
  let v1 : N₁.carrier := ⟨1, hmem1_1⟩
  have hno1 : ∀ w : N₁.carrier, ¬ Influences N₁.net v1 w := by
    intro w
    rw [not_influences_iff]
    intro x x' hagree
    have h0 : x ⟨0, hmem0_1⟩ = x' ⟨0, hmem0_1⟩ :=
      hagree ⟨0, hmem0_1⟩ (fun h ↦ by have := congrArg Subtype.val h; simp [v1] at this)
    rcases w with ⟨wval, hwmem⟩
    fin_cases wval
    · change (SubNetwork.liftMerge u2 u1 id h21 x ⟨1, Finset.mem_univ 1⟩ ||
          !SubNetwork.liftMerge u2 u1 id h21 x ⟨2, Finset.mem_univ 2⟩) =
        (SubNetwork.liftMerge u2 u1 id h21 x' ⟨1, Finset.mem_univ 1⟩ ||
          !SubNetwork.liftMerge u2 u1 id h21 x' ⟨2, Finset.mem_univ 2⟩)
      rw [SubNetwork.liftMerge_of_ne id h21 x (by decide : (1 : Fin 3) ≠ 2),
        SubNetwork.liftMerge_self id h21 x (rfl : (2 : Fin 3) = 2),
        SubNetwork.liftMerge_of_ne id h21 x' (by decide : (1 : Fin 3) ≠ 2),
        SubNetwork.liftMerge_self id h21 x' (rfl : (2 : Fin 3) = 2)]
      simp [u1]
    · change SubNetwork.liftMerge u2 u1 id h21 x ⟨0, Finset.mem_univ 0⟩ =
        SubNetwork.liftMerge u2 u1 id h21 x' ⟨0, Finset.mem_univ 0⟩
      rw [SubNetwork.liftMerge_of_ne id h21 x (by decide : (0 : Fin 3) ≠ 2),
        SubNetwork.liftMerge_of_ne id h21 x' (by decide : (0 : Fin 3) ≠ 2)]
      exact h0
    · exfalso
      have : (2 : Fin 3) ∉ N₁.carrier := by simp [N₁, N₀, u2]
      exact this hwmem
  have hstep2 : AlgoParaRedStep N₁ (N₁.deleteStep v1 false) :=
    AlgoParaRedStep.delete v1 false hno1
  let N₂ := N₁.deleteStep v1 false
  have hmem0_2 : (0 : Fin 3) ∈ N₂.carrier := by simp [N₂, N₁, N₀, u2, v1]
  let v0 : N₂.carrier := ⟨0, hmem0_2⟩
  have hno0 : ∀ w : N₂.carrier, ¬ Influences N₂.net v0 w := by
    intro w
    rw [not_influences_iff]
    intro x x' _
    rcases w with ⟨wval, hwmem⟩
    fin_cases wval
    · have hconst : ∀ z : N₂.carrier → Bool, N₂.net z ⟨0, hwmem⟩ = true := by
        intro z
        let fz : N₁.carrier → Bool := fun k ↦
          if hk : k.val = v1.val then false
          else z ⟨k.val, Finset.mem_erase.mpr ⟨hk, k.property⟩⟩
        have h1 : SubNetwork.liftMerge u2 u1 id h21 fz ⟨1, Finset.mem_univ 1⟩ = fz v1 :=
          SubNetwork.liftMerge_of_ne id h21 fz (by decide : (1 : Fin 3) ≠ 2)
        have h2 : SubNetwork.liftMerge u2 u1 id h21 fz ⟨2, Finset.mem_univ 2⟩ = fz v1 :=
          SubNetwork.liftMerge_self id h21 fz (rfl : (2 : Fin 3) = 2)
        change (SubNetwork.liftMerge u2 u1 id h21 fz ⟨1, Finset.mem_univ 1⟩ ||
          !SubNetwork.liftMerge u2 u1 id h21 fz ⟨2, Finset.mem_univ 2⟩) = true
        rw [h1, h2]
        simp
      exact (hconst x).trans (hconst x').symm
    · exfalso
      have : (1 : Fin 3) ∉ N₂.carrier := by simp [N₂, N₁, N₀, u2, v1]
      exact this hwmem
    · exfalso
      have : (2 : Fin 3) ∉ N₂.carrier := by simp [N₂, N₁, N₀, u2, v1]
      exact this hwmem
  have hstep3 : AlgoParaRedStep N₂ (N₂.deleteStep v0 false) :=
    AlgoParaRedStep.delete v0 false hno0
  let N₃ := N₂.deleteStep v0 false
  have hcar3 : N₃.carrier = ∅ := by
    ext i
    fin_cases i <;> simp [N₃, N₂, N₁, N₀, u2, v1, v0]
  refine ⟨N₃, ?_, isAlgoParaNormalForm_of_carrier_eq_empty hcar3, by rw [hcar3]; rfl⟩
  exact algoParaRedReach_tail
    (algoParaRedReach_tail
      (algoParaRedReach_tail (algoParaRedReach_refl N₀) hstep1)
      hstep2)
    hstep3

end Papers.arxiv_2304_13550

end
