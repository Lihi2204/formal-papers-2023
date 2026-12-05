module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Sapunov, "Directional movement of a
   collective of compassless automata on square lattice of width 2", arXiv:2309.00292,
   https://arxiv.org/abs/2309.00292. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_00292.Defs
import Mathlib.Data.Fintype.Card

/-!
# Adversary Trap Modes for Collectives with at Most Three Pebbles

Core adversary trapping invariants used in the proof of Theorem 1 of Sergey Sapunov's preprint
*Directional movement of a collective of compassless automata on square lattice of width 2*
(`arXiv:2309.00292`, `main.tex:170-287`).

## Main results

- `step_cases`: three-way decomposition of valid one-step transitions into stay, free-neighbor,
  and occupied-neighbor moves.
- `exists_bounded_of_far_x`: Mode 0 trap when `A₁` is at horizontal distance `≥ 2` from every
  pebble.
- `exists_bounded_mode1Dir`: Mode 1 trap for `A₁` and one isolated pebble on a vertical column.
- `exists_bounded_mode2`: Mode 2 trap for `A₁` and two pebbles in a `2 × 2` square separated
  from any remaining pebbles.
- `exists_bounded_mode3`: Mode 3 trap for all `m ≤ 3` pebbles inside a `2 × 2` square.
-/

public section

namespace Papers.arxiv_2309_00292

universe u

/-! ### Step-Case Decomposition -/

private lemma validStep_self_of_validMove_self {m : ℕ} (A : Collective.{u} m) (pos : Config m)
    (q : A.active.State) (hv : ValidMove pos (pos 0) (activeOutput A pos q) (pos 0)) :
    ValidStep A pos q pos := by
  refine ⟨hv, fun k ↦ ⟨fun hm ↦ hm.1, fun _ ↦ rfl⟩⟩

/-- Three-way adversary decomposition of the active automaton's move from `(pos, q)`:
either staying put is a valid step, or moving to any free neighbor is valid, or moving to some
pebble-occupied neighbor `w` is valid. -/
theorem step_cases {m : ℕ} (A : Collective.{u} m) (pos : Config m) (q : A.active.State) :
    ValidStep A pos q pos ∨
    (∀ w ∈ neighbors (pos 0), IsFreeVertex pos w →
      ValidStep A pos q (stepPos A pos q w)) ∨
    ∃ (w : Lattice2) (k : Fin m), w ∈ neighbors (pos 0) ∧ pos k.succ = w ∧
      ValidStep A pos q (stepPos A pos q w) := by
  cases hy : activeOutput A pos q with
  | stay =>
    refine Or.inl (validStep_self_of_validMove_self A pos q ?_)
    rw [hy, validMove_stay_iff]
  | move s =>
    by_cases hs : s = ∅
    · subst hs
      by_cases hex : ∃ w' ∈ neighbors (pos 0), occupants pos w' = ∅
      · refine Or.inr (Or.inl fun w hw hfree ↦ validStep_stepPos A pos q ?_)
        have hocc : occupants pos w = ∅ := occupants_eq_empty_of_neighbor_isFreeVertex hw hfree
        rw [hy, validMove_move_of_exists hex]
        exact ⟨hw, hocc⟩
      · refine Or.inl (validStep_self_of_validMove_self A pos q ?_)
        rw [hy, validMove_move_of_not_exists hex]
    · by_cases hex : ∃ w' ∈ neighbors (pos 0), occupants pos w' = s
      · rcases hex with ⟨w, hw, hocc⟩
        obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hs
        have hpos_i : pos i = w := mem_occupants_iff.mp (hocc.symm ▸ hi)
        have hi0 : i ≠ 0 := by
          intro h0
          rw [h0] at hpos_i
          rw [hpos_i] at hw
          exact isNeighbor_irrefl w (mem_neighbors_iff.mp hw)
        obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hi0
        refine Or.inr (Or.inr ⟨w, k, hw, hpos_i, validStep_stepPos A pos q ?_⟩)
        have hex' : ∃ w' ∈ neighbors (pos 0), occupants pos w' = s := ⟨w, hw, hocc⟩
        rw [hy, validMove_move_of_exists hex']
        exact ⟨hw, hocc⟩
      · refine Or.inl (validStep_self_of_validMove_self A pos q ?_)
        rw [hy, validMove_move_of_not_exists hex]

/-- If `pos 0` lies in column `a` on an occupied vertex while all pebbles other than `p₁, p₂`
lie strictly separated on the `-s` side of `a`, then at least one of the two square neighbors
`(a + s, y)` or `(a, y + 1)` is free. -/
theorem nonForbidden_of_occ {m : ℕ} {p₁ p₂ : Fin m} {a s : ℤ} (hs : s = 1 ∨ s = -1)
    {pos : Config m}
    (ho : ∀ q' : Fin m, q' ≠ p₁ → q' ≠ p₂ → s * ((pos q'.succ).1 - a) ≤ -2)
    (hocc : ∃ k : Fin m, pos k.succ = pos 0)
    (ha : (pos 0).1 = a) :
    IsFreeVertex pos (a + s, (pos 0).2) ∨ IsFreeVertex pos (a, (pos 0).2 + 1) := by
  rcases hocc with ⟨k, hk⟩
  have hk12 : k = p₁ ∨ k = p₂ := by
    by_contra hnot
    push Not at hnot
    have hq := ho k hnot.1 hnot.2
    have hkx : (pos k.succ).1 = a := by rw [hk, ha]
    rcases hs with rfl | rfl <;> omega
  have hq_not : ∀ q' : Fin m, q' ≠ p₁ → q' ≠ p₂ →
      pos q'.succ ≠ (a + s, (pos 0).2) ∧ pos q'.succ ≠ (a, (pos 0).2 + 1) := by
    intro q' hq1 hq2
    have hq := ho q' hq1 hq2
    constructor <;> intro heq <;> have hqx := congrArg Prod.fst heq <;>
      (rcases hs with rfl | rfl <;> omega)
  have hne_u : (a + s, (pos 0).2) ≠ (a, (pos 0).2 + 1) := by
    intro heq
    have := congrArg Prod.fst heq
    rcases hs with rfl | rfl <;> omega
  have hk_ne1 : pos k.succ ≠ (a + s, (pos 0).2) := by
    intro heq
    have := congrArg Prod.fst (hk.symm.trans heq)
    rcases hs with rfl | rfl <;> omega
  have hk_ne2 : pos k.succ ≠ (a, (pos 0).2 + 1) := by
    intro heq
    have := congrArg Prod.snd (hk.symm.trans heq)
    exact fin2_add_one_ne (pos 0).2 this.symm
  rcases hk12 with rfl | rfl
  · by_cases hp2a : pos p₂.succ = (a + s, (pos 0).2)
    · refine Or.inr fun j hj ↦ ?_
      by_cases hj1 : j = k
      · exact hk_ne2 (hj1 ▸ hj)
      · by_cases hj2 : j = p₂
        · exact hne_u (hp2a.symm.trans (hj2 ▸ hj))
        · exact (hq_not j hj1 hj2).2 hj
    · refine Or.inl fun j hj ↦ ?_
      by_cases hj1 : j = k
      · exact hk_ne1 (hj1 ▸ hj)
      · by_cases hj2 : j = p₂
        · exact hp2a (hj2 ▸ hj)
        · exact (hq_not j hj1 hj2).1 hj
  · by_cases hp1a : pos p₁.succ = (a + s, (pos 0).2)
    · refine Or.inr fun j hj ↦ ?_
      by_cases hj2 : j = k
      · exact hk_ne2 (hj2 ▸ hj)
      · by_cases hj1 : j = p₁
        · exact hne_u (hp1a.symm.trans (hj1 ▸ hj))
        · exact (hq_not j hj1 hj2).2 hj
    · refine Or.inl fun j hj ↦ ?_
      by_cases hj2 : j = k
      · exact hk_ne1 (hj2 ▸ hj)
      · by_cases hj1 : j = p₁
        · exact hp1a (hj1 ▸ hj)
        · exact (hq_not j hj1 hj2).1 hj

/-! ### Mode 0: Active Automaton Isolated at Horizontal Distance `≥ 2` from All Pebbles -/

private lemma exists_bounded_mode0 {m : ℕ} (A : Collective.{u} m) (x₀ : ℤ) (Bp : ℕ)
    {pos₀ : Config m} {q₀ : A.active.State}
    (hx0 : (pos₀ 0).1 = x₀)
    (hsep : ∀ k : Fin m, 2 ≤ (x₀ - (pos₀ k.succ).1).natAbs)
    (hBp : ∀ k : Fin m, (pos₀ k.succ).1.natAbs ≤ Bp) :
    ∃ e : Execution A pos₀ q₀, IsBoundedExec e := by
  let Inv : Config m → A.active.State → Prop := fun pos _ ↦
    (pos 0).1 = x₀ ∧
    (∀ k : Fin m, 2 ≤ (x₀ - (pos k.succ).1).natAbs) ∧
    (∀ k : Fin m, (pos k.succ).1.natAbs ≤ Bp)
  refine exists_bounded_exec_of_inv Inv (fun _ _ ↦ False) (max x₀.natAbs Bp) ?_ ?_
    (fun _ _ h ↦ False.elim h) ⟨hx0, hsep, hBp⟩
  · intro pos _ ⟨h0, _, hb⟩ i
    refine Fin.cases ?_ (fun k ↦ le_trans (hb k) (le_max_right _ _)) i
    rw [h0]
    exact le_max_left _ _
  · intro pos q ⟨h0, hs, hb⟩
    rcases step_cases A pos q with hstay | hfree | ⟨w, k, hw, hkw, _⟩
    · exact ⟨pos, hstay, Or.inl ⟨h0, hs, hb⟩⟩
    · let w : Lattice2 := (x₀, (pos 0).2 + 1)
      have hw : w ∈ neighbors (pos 0) := by
        have : w = ((pos 0).1, (pos 0).2 + 1) := by simp [w, h0]
        rw [this]
        exact flip_mem_neighbors (pos 0)
      have hwf : IsFreeVertex pos w := by
        intro k hk
        have hkx : (pos k.succ).1 = x₀ := congrArg Prod.fst hk
        have := hs k
        omega
      refine ⟨stepPos A pos q w, hfree w hw hwf, Or.inl ⟨?_, ?_, ?_⟩⟩
      · simp [stepPos_zero, w]
      · intro k
        have hne : pos k.succ ≠ pos 0 := by
          intro heq
          have hkx : (pos k.succ).1 = x₀ := by rw [heq, h0]
          have := hs k
          omega
        rw [stepPos_succ_of_ne A pos q w hne]
        exact hs k
      · intro k
        have hne : pos k.succ ≠ pos 0 := by
          intro heq
          have hkx : (pos k.succ).1 = x₀ := by rw [heq, h0]
          have := hs k
          omega
        rw [stepPos_succ_of_ne A pos q w hne]
        exact hb k
    · exfalso
      have hd := x_diff_le_one_of_isNeighbor (mem_neighbors_iff.mp hw)
      have hsk := hs k
      rw [h0, ← hkw] at hd
      omega

/-- Mode 0 trap: if `A₁` starts at horizontal distance `≥ 2` from all pebbles, there exists a
bounded execution in which `A₁` stays on its initial vertical column forever. -/
theorem exists_bounded_of_far_x {m : ℕ} (A : Collective.{u} m)
    {pos₀ : Config m} {q₀ : A.active.State}
    (hsep : ∀ k : Fin m, 2 ≤ ((pos₀ 0).1 - (pos₀ k.succ).1).natAbs) :
    ∃ e : Execution A pos₀ q₀, IsBoundedExec e := by
  let Bp : ℕ := Finset.univ.sup fun k : Fin m ↦ (pos₀ k.succ).1.natAbs
  have hBp : ∀ k : Fin m, (pos₀ k.succ).1.natAbs ≤ Bp := fun k ↦
    Finset.le_sup (f := fun k : Fin m ↦ (pos₀ k.succ).1.natAbs) (Finset.mem_univ k)
  exact exists_bounded_mode0 A (pos₀ 0).1 Bp rfl hsep hBp

/-! ### Mode 1: Active Automaton + One Pebble Trapped on a Vertical Column -/

/-- Mode 1 trap: if pebble `p` lies in column `x₀`, all other pebbles lie at distance `≥ 2` on the
`-s` side of `x₀`, and `A₁` lies in column `x₀` or `x₀ + s`, there exists a bounded execution. -/
theorem exists_bounded_mode1Dir {m : ℕ} (A : Collective.{u} m)
    (p : Fin m) (x₀ s : ℤ) (hs : s = 1 ∨ s = -1)
    {pos₀ : Config m} {q₀ : A.active.State}
    (hp0 : (pos₀ p.succ).1 = x₀)
    (hother0 : ∀ q' : Fin m, q' ≠ p → s * ((pos₀ q'.succ).1 - x₀) ≤ -2)
    (ha0 : (pos₀ 0).1 = x₀ ∨ (pos₀ 0).1 = x₀ + s) :
    ∃ e : Execution A pos₀ q₀, IsBoundedExec e := by
  let Bp : ℕ := Finset.univ.sup fun k : Fin m ↦ (pos₀ k.succ).1.natAbs
  let Inv : Config m → A.active.State → Prop := fun pos _ ↦
    (pos p.succ).1 = x₀ ∧
    (∀ q' : Fin m, q' ≠ p →
      s * ((pos q'.succ).1 - x₀) ≤ -2 ∧ (pos q'.succ).1.natAbs ≤ Bp) ∧
    ((pos 0).1 = x₀ ∨ (pos 0).1 = x₀ + s)
  let Esc : Config m → A.active.State → Prop := fun pos _ ↦
    ∀ k : Fin m, 2 ≤ ((pos 0).1 - (pos k.succ).1).natAbs
  have hinit : Inv pos₀ q₀ := by
    refine ⟨hp0, fun q' hne ↦ ⟨hother0 q' hne, ?_⟩, ha0⟩
    exact Finset.le_sup (f := fun k : Fin m ↦ (pos₀ k.succ).1.natAbs) (Finset.mem_univ q')
  refine exists_bounded_exec_of_inv Inv Esc (max (x₀.natAbs + 1) Bp) ?_ ?_
    (fun _ _ h ↦ exists_bounded_of_far_x A h) hinit
  · intro pos _ ⟨hp, ho, ha⟩ i
    refine Fin.cases ?_ ?_ i
    · have : (pos 0).1.natAbs ≤ x₀.natAbs + 1 := by
        rcases hs with rfl | rfl <;> rcases ha with ha | ha <;> omega
      exact le_trans this (le_max_left _ _)
    · intro k
      by_cases hk : k = p
      · subst hk
        have : (pos k.succ).1.natAbs ≤ x₀.natAbs + 1 := by omega
        exact le_trans this (le_max_left _ _)
      · exact le_trans (ho k hk).2 (le_max_right _ _)
  · intro pos q ⟨hp, ho, ha⟩
    have hother_ne : ∀ q' : Fin m, q' ≠ p → pos q'.succ ≠ pos 0 := by
      intro q' hne heq
      have hq := (ho q' hne).1
      have hqx : (pos q'.succ).1 = (pos 0).1 := congrArg Prod.fst heq
      rcases hs with rfl | rfl <;> rcases ha with ha | ha <;> omega
    have hother_stay : ∀ w q', q' ≠ p → stepPos A pos q w q'.succ = pos q'.succ :=
      fun w q' hne ↦ stepPos_succ_of_ne A pos q w (hother_ne q' hne)
    rcases step_cases A pos q with hstay | hfree | ⟨w, k, hw, hkw, hstep⟩
    · exact ⟨pos, hstay, Or.inl ⟨hp, ho, ha⟩⟩
    · rcases ha with ha | ha
      · by_cases hpeq : pos 0 = pos p.succ
        · let w : Lattice2 := (x₀, (pos 0).2 + 1)
          have hw : w ∈ neighbors (pos 0) := by
            have : w = ((pos 0).1, (pos 0).2 + 1) := by simp [w, ha]
            rw [this]
            exact flip_mem_neighbors (pos 0)
          have hwf : IsFreeVertex pos w := by
            intro k hk
            by_cases hkp : k = p
            · subst hkp
              have : (pos 0).2 = (pos 0).2 + 1 := by
                have := congrArg Prod.snd (hpeq.trans hk)
                simpa [w] using this
              exact fin2_add_one_ne (pos 0).2 this.symm
            · have hq := (ho k hkp).1
              have hkx : (pos k.succ).1 = x₀ := congrArg Prod.fst hk
              rcases hs with rfl | rfl <;> omega
          refine ⟨stepPos A pos q w, hfree w hw hwf, Or.inl ⟨?_, ?_, Or.inl ?_⟩⟩
          · rcases stepPos_succ_eq_or A pos q w p with h1 | h1
            · simp [h1, w]
            · rw [h1, hp]
          · intro q' hne
            rw [hother_stay w q' hne]
            exact ho q' hne
          · simp [stepPos_zero, w]
        · let w : Lattice2 := (x₀ + s, (pos 0).2)
          have hw : w ∈ neighbors (pos 0) := by
            have : w = ((pos 0).1 + s, (pos 0).2) := by simp [w, ha]
            rw [this]
            exact step_x_mem_neighbors (pos 0) hs
          have hwf : IsFreeVertex pos w := by
            intro k hk
            by_cases hkp : k = p
            · subst hkp
              have hkx : (pos k.succ).1 = x₀ + s := congrArg Prod.fst hk
              rcases hs with rfl | rfl <;> omega
            · have hq := (ho k hkp).1
              have hkx : (pos k.succ).1 = x₀ + s := congrArg Prod.fst hk
              rcases hs with rfl | rfl <;> omega
          refine ⟨stepPos A pos q w, hfree w hw hwf, Or.inl ⟨?_, ?_, Or.inr ?_⟩⟩
          · rw [stepPos_succ_of_ne A pos q w (Ne.symm hpeq), hp]
          · intro q' hne
            rw [hother_stay w q' hne]
            exact ho q' hne
          · simp [stepPos_zero, w]
      · let w : Lattice2 := (x₀ + 2 * s, (pos 0).2)
        have hw : w ∈ neighbors (pos 0) := by
          have : w = ((pos 0).1 + s, (pos 0).2) := by
            ext
            · simp [w, ha]; omega
            · rfl
          rw [this]
          exact step_x_mem_neighbors (pos 0) hs
        have hwf : IsFreeVertex pos w := by
          intro k hk
          have hkx : (pos k.succ).1 = x₀ + 2 * s := congrArg Prod.fst hk
          by_cases hkp : k = p
          · subst hkp
            rcases hs with rfl | rfl <;> omega
          · have hq := (ho k hkp).1
            rcases hs with rfl | rfl <;> omega
        have hpne : pos p.succ ≠ pos 0 := by
          intro heq
          have := congrArg Prod.fst heq
          rcases hs with rfl | rfl <;> omega
        refine ⟨stepPos A pos q w, hfree w hw hwf, Or.inr fun k ↦ ?_⟩
        rw [stepPos_zero]
        by_cases hkp : k = p
        · subst hkp
          rw [stepPos_succ_of_ne A pos q w hpne]
          simp only [w, hp]
          rcases hs with rfl | rfl <;> omega
        · rw [hother_stay w k hkp]
          have hq := (ho k hkp).1
          simp only [w]
          rcases hs with rfl | rfl <;> omega
    · have hkp : k = p := by
        by_contra hne
        have hq := (ho k hne).1
        have hd := x_diff_le_one_of_isNeighbor (mem_neighbors_iff.mp hw)
        rw [← hkw] at hd
        rcases hs with rfl | rfl <;> rcases ha with ha | ha <;> omega
      subst hkp
      have hpne : pos k.succ ≠ pos 0 := by
        intro heq
        rw [← heq, hkw] at hw
        exact isNeighbor_irrefl w (mem_neighbors_iff.mp hw)
      refine ⟨stepPos A pos q w, hstep, Or.inl ⟨?_, ?_, Or.inl ?_⟩⟩
      · rw [stepPos_succ_of_ne A pos q w hpne, hp]
      · intro q' hne
        rw [hother_stay w q' hne]
        exact ho q' hne
      · rw [stepPos_zero, ← hkw, hp]

/-! ### Mode 2: Two Pebbles in a `2 × 2` Square with Remaining Pebbles Separated -/

private lemma mode2_other_x_dist {a s x0 xq : ℤ} (hs : s = 1 ∨ s = -1)
    (hq : s * (xq - a) ≤ -2) (ha : x0 = a ∨ x0 = a + s ∨ x0 = a + 2 * s) :
    2 ≤ (x0 - xq).natAbs := by
  rcases hs with rfl | rfl <;> rcases ha with rfl | rfl | rfl <;> omega

private lemma mode2_step_occ {m : ℕ} (A : Collective.{u} m)
    {p₁ p₂ : Fin m} {a s : ℤ} (hs : s = 1 ∨ s = -1) {Bp : ℕ}
    {pos : Config m} {q : A.active.State} {w : Lattice2} {k : Fin m}
    (h1 : (pos p₁.succ).1 = a ∨ (pos p₁.succ).1 = a + s)
    (h2 : (pos p₂.succ).1 = a ∨ (pos p₂.succ).1 = a + s)
    (ho : ∀ q' : Fin m, q' ≠ p₁ → q' ≠ p₂ →
      s * ((pos q'.succ).1 - a) ≤ -2 ∧ (pos q'.succ).1.natAbs ≤ Bp)
    (ha : (pos 0).1 = a ∨ (pos 0).1 = a + s ∨ (pos 0).1 = a + 2 * s)
    (hother_stay : ∀ q', q' ≠ p₁ → q' ≠ p₂ → stepPos A pos q w q'.succ = pos q'.succ)
    (hw : w ∈ neighbors (pos 0)) (hkw : pos k.succ = w) :
    ((stepPos A pos q w p₁.succ).1 = a ∨ (stepPos A pos q w p₁.succ).1 = a + s) ∧
    ((stepPos A pos q w p₂.succ).1 = a ∨ (stepPos A pos q w p₂.succ).1 = a + s) ∧
    (∀ q' : Fin m, q' ≠ p₁ → q' ≠ p₂ →
      s * ((stepPos A pos q w q'.succ).1 - a) ≤ -2 ∧
      (stepPos A pos q w q'.succ).1.natAbs ≤ Bp) ∧
    ((stepPos A pos q w 0).1 = a ∨ (stepPos A pos q w 0).1 = a + s ∨
      (stepPos A pos q w 0).1 = a + 2 * s) ∧
    ((stepPos A pos q w 0).1 = a →
      IsFreeVertex (stepPos A pos q w) (a + s, (stepPos A pos q w 0).2) ∨
      IsFreeVertex (stepPos A pos q w) (a, (stepPos A pos q w 0).2 + 1)) := by
  have hk12 : k = p₁ ∨ k = p₂ := by
    by_contra hnot
    push Not at hnot
    have hsep := mode2_other_x_dist hs (ho k hnot.1 hnot.2).1 ha
    have hd := x_diff_le_one_of_isNeighbor (mem_neighbors_iff.mp hw)
    rw [← hkw] at hd
    omega
  have hwx : w.1 = a ∨ w.1 = a + s := by
    rw [← hkw]
    rcases hk12 with rfl | rfl
    · exact h1
    · exact h2
  have hkne0 : pos k.succ ≠ pos 0 := by
    intro heq
    rw [← heq, hkw] at hw
    exact isNeighbor_irrefl w (mem_neighbors_iff.mp hw)
  have hp1' : (stepPos A pos q w p₁.succ).1 = a ∨ (stepPos A pos q w p₁.succ).1 = a + s := by
    rcases stepPos_succ_eq_or A pos q w p₁ with hp | hp <;> rw [hp]
    · exact hwx
    · exact h1
  have hp2' : (stepPos A pos q w p₂.succ).1 = a ∨ (stepPos A pos q w p₂.succ).1 = a + s := by
    rcases stepPos_succ_eq_or A pos q w p₂ with hp | hp <;> rw [hp]
    · exact hwx
    · exact h2
  have ho' : ∀ q' : Fin m, q' ≠ p₁ → q' ≠ p₂ →
      s * ((stepPos A pos q w q'.succ).1 - a) ≤ -2 ∧
        (stepPos A pos q w q'.succ).1.natAbs ≤ Bp := by
    intro q' hq1 hq2
    rw [hother_stay q' hq1 hq2]
    exact ho q' hq1 hq2
  have ha' : (stepPos A pos q w 0).1 = a ∨ (stepPos A pos q w 0).1 = a + s ∨
      (stepPos A pos q w 0).1 = a + 2 * s := by
    rw [stepPos_zero]
    rcases hwx with hwx | hwx
    · exact Or.inl hwx
    · exact Or.inr (Or.inl hwx)
  have hocc' : ∃ j : Fin m, stepPos A pos q w j.succ = stepPos A pos q w 0 :=
    ⟨k, by rw [stepPos_succ_of_ne A pos q w hkne0, hkw, stepPos_zero]⟩
  exact ⟨hp1', hp2', ho', ha', nonForbidden_of_occ hs (fun q' hq1 hq2 ↦ (ho' q' hq1 hq2).1) hocc'⟩

private lemma ne_pair_of_distinct_pair {m : ℕ} {p₁ p₂ k₁ k₂ j : Fin m}
    (hne : k₁ ≠ k₂) (h1 : k₁ = p₁ ∨ k₁ = p₂) (h2 : k₂ = p₁ ∨ k₂ = p₂)
    (hj1 : j ≠ k₁) (hj2 : j ≠ k₂) : j ≠ p₁ ∧ j ≠ p₂ := by
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · exact absurd rfl hne
  · exact ⟨hj1, hj2⟩
  · exact ⟨hj2, hj1⟩
  · exact absurd rfl hne

/-- Mode 2 trap: two pebbles `p₁, p₂` lie inside `{a, a + s} × Fin 2`, all remaining pebbles lie
at distance `≥ 2` on the `-s` side of `a`, and `A₁` starts in `{a, a + s, a + 2s} × Fin 2`
without occupying a blocked corner of column `a`. -/
theorem exists_bounded_mode2 {m : ℕ} (A : Collective.{u} m)
    (p₁ p₂ : Fin m) (a s : ℤ) (hs : s = 1 ∨ s = -1)
    {pos₀ : Config m} {q₀ : A.active.State}
    (hp₁0 : (pos₀ p₁.succ).1 = a ∨ (pos₀ p₁.succ).1 = a + s)
    (hp₂0 : (pos₀ p₂.succ).1 = a ∨ (pos₀ p₂.succ).1 = a + s)
    (hother0 : ∀ q' : Fin m, q' ≠ p₁ → q' ≠ p₂ → s * ((pos₀ q'.succ).1 - a) ≤ -2)
    (ha0 : (pos₀ 0).1 = a ∨ (pos₀ 0).1 = a + s ∨ (pos₀ 0).1 = a + 2 * s)
    (hnf0 : (pos₀ 0).1 = a →
      IsFreeVertex pos₀ (a + s, (pos₀ 0).2) ∨ IsFreeVertex pos₀ (a, (pos₀ 0).2 + 1)) :
    ∃ e : Execution A pos₀ q₀, IsBoundedExec e := by
  let Bp : ℕ := Finset.univ.sup fun k : Fin m ↦ (pos₀ k.succ).1.natAbs
  let Inv : Config m → A.active.State → Prop := fun pos _ ↦
    ((pos p₁.succ).1 = a ∨ (pos p₁.succ).1 = a + s) ∧
    ((pos p₂.succ).1 = a ∨ (pos p₂.succ).1 = a + s) ∧
    (∀ q' : Fin m, q' ≠ p₁ → q' ≠ p₂ →
      s * ((pos q'.succ).1 - a) ≤ -2 ∧ (pos q'.succ).1.natAbs ≤ Bp) ∧
    ((pos 0).1 = a ∨ (pos 0).1 = a + s ∨ (pos 0).1 = a + 2 * s) ∧
    ((pos 0).1 = a →
      IsFreeVertex pos (a + s, (pos 0).2) ∨ IsFreeVertex pos (a, (pos 0).2 + 1))
  let Esc : Config m → A.active.State → Prop := fun pos _ ↦
    ∀ k : Fin m, 2 ≤ ((pos 0).1 - (pos k.succ).1).natAbs
  have hinit : Inv pos₀ q₀ := by
    refine ⟨hp₁0, hp₂0, fun q' h1 h2 ↦ ⟨hother0 q' h1 h2, ?_⟩, ha0, hnf0⟩
    exact Finset.le_sup (f := fun k : Fin m ↦ (pos₀ k.succ).1.natAbs) (Finset.mem_univ q')
  refine exists_bounded_exec_of_inv Inv Esc (max (a.natAbs + 2) Bp) ?_ ?_
    (fun _ _ h ↦ exists_bounded_of_far_x A h) hinit
  · intro pos _ ⟨h1, h2, ho, ha, _⟩ i
    refine Fin.cases ?_ ?_ i
    · have : (pos 0).1.natAbs ≤ a.natAbs + 2 := by
        rcases hs with rfl | rfl <;> rcases ha with ha | ha | ha <;> omega
      exact le_trans this (le_max_left _ _)
    · intro k
      by_cases hk1 : k = p₁
      · subst hk1
        have : (pos k.succ).1.natAbs ≤ a.natAbs + 2 := by
          rcases hs with rfl | rfl <;> rcases h1 with h1 | h1 <;> omega
        exact le_trans this (le_max_left _ _)
      · by_cases hk2 : k = p₂
        · subst hk2
          have : (pos k.succ).1.natAbs ≤ a.natAbs + 2 := by
            rcases hs with rfl | rfl <;> rcases h2 with h2 | h2 <;> omega
          exact le_trans this (le_max_left _ _)
        · exact le_trans (ho k hk1 hk2).2 (le_max_right _ _)
  · intro pos q ⟨h1, h2, ho, ha, hnf⟩
    have hother_ne : ∀ q' : Fin m, q' ≠ p₁ → q' ≠ p₂ → pos q'.succ ≠ pos 0 := by
      intro q' hne1 hne2 heq
      have hq := (ho q' hne1 hne2).1
      have hqx : (pos q'.succ).1 = (pos 0).1 := congrArg Prod.fst heq
      rcases hs with rfl | rfl <;> rcases ha with ha | ha | ha <;> omega
    have hother_stay : ∀ w q', q' ≠ p₁ → q' ≠ p₂ → stepPos A pos q w q'.succ = pos q'.succ :=
      fun w q' hne1 hne2 ↦ stepPos_succ_of_ne A pos q w (hother_ne q' hne1 hne2)
    rcases step_cases A pos q with hstay | hfree | ⟨w, k, hw, hkw, hstep⟩
    · exact ⟨pos, hstay, Or.inl ⟨h1, h2, ho, ha, hnf⟩⟩
    · rcases ha with ha | ha | ha
      · rcases hnf ha with hf1 | hf2
        · let w : Lattice2 := (a + s, (pos 0).2)
          have hw : w ∈ neighbors (pos 0) := by
            have : w = ((pos 0).1 + s, (pos 0).2) := by simp [w, ha]
            rw [this]
            exact step_x_mem_neighbors (pos 0) hs
          refine ⟨stepPos A pos q w, hfree w hw hf1, Or.inl ⟨?_, ?_, ?_, Or.inr (Or.inl ?_), ?_⟩⟩
          · rcases stepPos_succ_eq_or A pos q w p₁ with hp | hp
            · exact Or.inr (by simp [hp, w])
            · rw [hp]; exact h1
          · rcases stepPos_succ_eq_or A pos q w p₂ with hp | hp
            · exact Or.inr (by simp [hp, w])
            · rw [hp]; exact h2
          · intro q' hq1 hq2
            rw [hother_stay w q' hq1 hq2]
            exact ho q' hq1 hq2
          · simp [stepPos_zero, w]
          · intro hcontra
            rw [stepPos_zero] at hcontra
            dsimp only [w] at hcontra
            rcases hs with rfl | rfl <;> omega
        · by_cases hf1 : IsFreeVertex pos (a + s, (pos 0).2)
          · let w : Lattice2 := (a + s, (pos 0).2)
            have hw : w ∈ neighbors (pos 0) := by
              have : w = ((pos 0).1 + s, (pos 0).2) := by simp [w, ha]
              rw [this]
              exact step_x_mem_neighbors (pos 0) hs
            refine ⟨stepPos A pos q w, hfree w hw hf1,
              Or.inl ⟨?_, ?_, ?_, Or.inr (Or.inl ?_), ?_⟩⟩
            · rcases stepPos_succ_eq_or A pos q w p₁ with hp | hp
              · exact Or.inr (by simp [hp, w])
              · rw [hp]; exact h1
            · rcases stepPos_succ_eq_or A pos q w p₂ with hp | hp
              · exact Or.inr (by simp [hp, w])
              · rw [hp]; exact h2
            · intro q' hq1 hq2
              rw [hother_stay w q' hq1 hq2]
              exact ho q' hq1 hq2
            · simp [stepPos_zero, w]
            · intro hcontra
              rw [stepPos_zero] at hcontra
              dsimp only [w] at hcontra
              rcases hs with rfl | rfl <;> omega
          · rcases not_isFreeVertex_iff.mp hf1 with ⟨k_occ, hk_occ⟩
            let w : Lattice2 := (a, (pos 0).2 + 1)
            have hw : w ∈ neighbors (pos 0) := by
              have : w = ((pos 0).1, (pos 0).2 + 1) := by simp [w, ha]
              rw [this]
              exact flip_mem_neighbors (pos 0)
            refine ⟨stepPos A pos q w, hfree w hw hf2, Or.inl ⟨?_, ?_, ?_, Or.inl ?_, ?_⟩⟩
            · rcases stepPos_succ_eq_or A pos q w p₁ with hp | hp
              · exact Or.inl (by simp [hp, w])
              · rw [hp]; exact h1
            · rcases stepPos_succ_eq_or A pos q w p₂ with hp | hp
              · exact Or.inl (by simp [hp, w])
              · rw [hp]; exact h2
            · intro q' hq1 hq2
              rw [hother_stay w q' hq1 hq2]
              exact ho q' hq1 hq2
            · simp [stepPos_zero, w]
            · intro _
              rw [stepPos_zero]
              have hk_ne0 : pos k_occ.succ ≠ pos 0 := by
                intro heq
                have := congrArg Prod.fst (hk_occ.symm.trans heq)
                rcases hs with rfl | rfl <;> omega
              have hk_stay : stepPos A pos q w k_occ.succ = (a + s, (pos 0).2) := by
                rw [stepPos_succ_of_ne A pos q w hk_ne0, hk_occ]
              have hk12 : k_occ = p₁ ∨ k_occ = p₂ := by
                by_contra hnot
                push Not at hnot
                have hq := (ho k_occ hnot.1 hnot.2).1
                have hkx : (pos k_occ.succ).1 = a + s := congrArg Prod.fst hk_occ
                rcases hs with rfl | rfl <;> omega
              have hq_not : ∀ q' : Fin m, q' ≠ p₁ → q' ≠ p₂ →
                  stepPos A pos q w q'.succ ≠ (a + s, w.2) ∧
                  stepPos A pos q w q'.succ ≠ (a, w.2 + 1) := by
                intro q' hq1 hq2
                rw [hother_stay w q' hq1 hq2]
                have hq := (ho q' hq1 hq2).1
                constructor <;> intro heq <;> have hqx := congrArg Prod.fst heq <;>
                  (rcases hs with rfl | rfl <;> omega)
              have hk_ne_a : stepPos A pos q w k_occ.succ ≠ (a + s, w.2) := by
                rw [hk_stay]
                intro heq
                have := congrArg Prod.snd heq
                exact fin2_add_one_ne (pos 0).2 this.symm
              have hk_ne_b : stepPos A pos q w k_occ.succ ≠ (a, w.2 + 1) := by
                rw [hk_stay]
                intro heq
                have := congrArg Prod.fst heq
                rcases hs with rfl | rfl <;> omega
              have hne_ab : (a + s, w.2) ≠ (a, w.2 + 1) := by
                intro heq
                have := congrArg Prod.fst heq
                rcases hs with rfl | rfl <;> omega
              rcases hk12 with rfl | rfl
              · by_cases hp2a : stepPos A pos q w p₂.succ = (a + s, w.2)
                · refine Or.inr fun j hj ↦ ?_
                  by_cases hj1 : j = k_occ
                  · exact hk_ne_b (hj1 ▸ hj)
                  · by_cases hj2 : j = p₂
                    · exact hne_ab (hp2a.symm.trans (hj2 ▸ hj))
                    · exact (hq_not j hj1 hj2).2 hj
                · refine Or.inl fun j hj ↦ ?_
                  by_cases hj1 : j = k_occ
                  · exact hk_ne_a (hj1 ▸ hj)
                  · by_cases hj2 : j = p₂
                    · exact hp2a (hj2 ▸ hj)
                    · exact (hq_not j hj1 hj2).1 hj
              · by_cases hp1a : stepPos A pos q w p₁.succ = (a + s, w.2)
                · refine Or.inr fun j hj ↦ ?_
                  by_cases hj2 : j = k_occ
                  · exact hk_ne_b (hj2 ▸ hj)
                  · by_cases hj1 : j = p₁
                    · exact hne_ab (hp1a.symm.trans (hj1 ▸ hj))
                    · exact (hq_not j hj1 hj2).2 hj
                · refine Or.inl fun j hj ↦ ?_
                  by_cases hj2 : j = k_occ
                  · exact hk_ne_a (hj2 ▸ hj)
                  · by_cases hj1 : j = p₁
                    · exact hp1a (hj1 ▸ hj)
                    · exact (hq_not j hj1 hj2).1 hj
      · by_cases h0free : IsFreeVertex pos (pos 0)
        · let w : Lattice2 := (a + 2 * s, (pos 0).2)
          have hw : w ∈ neighbors (pos 0) := by
            have : w = ((pos 0).1 + s, (pos 0).2) := by
              ext
              · simp [w, ha]; omega
              · rfl
            rw [this]
            exact step_x_mem_neighbors (pos 0) hs
          have hwf : IsFreeVertex pos w := by
            intro k hk
            have hkx : (pos k.succ).1 = a + 2 * s := congrArg Prod.fst hk
            by_cases hk1 : k = p₁
            · subst hk1; rcases hs with rfl | rfl <;> rcases h1 with h1 | h1 <;> omega
            · by_cases hk2 : k = p₂
              · subst hk2; rcases hs with rfl | rfl <;> rcases h2 with h2 | h2 <;> omega
              · have hq := (ho k hk1 hk2).1
                rcases hs with rfl | rfl <;> omega
          refine ⟨stepPos A pos q w, hfree w hw hwf, Or.inl ⟨?_, ?_, ?_, Or.inr (Or.inr ?_), ?_⟩⟩
          · rw [stepPos_succ_of_ne A pos q w (h0free p₁)]; exact h1
          · rw [stepPos_succ_of_ne A pos q w (h0free p₂)]; exact h2
          · intro q' hq1 hq2
            rw [hother_stay w q' hq1 hq2]; exact ho q' hq1 hq2
          · simp [stepPos_zero, w]
          · intro hcontra
            rw [stepPos_zero] at hcontra
            dsimp only [w] at hcontra
            rcases hs with rfl | rfl <;> omega
        · by_cases hfvert : IsFreeVertex pos (a + s, (pos 0).2 + 1)
          · let w : Lattice2 := (a + s, (pos 0).2 + 1)
            have hw : w ∈ neighbors (pos 0) := by
              have : w = ((pos 0).1, (pos 0).2 + 1) := by simp [w, ha]
              rw [this]
              exact flip_mem_neighbors (pos 0)
            refine ⟨stepPos A pos q w, hfree w hw hfvert,
              Or.inl ⟨?_, ?_, ?_, Or.inr (Or.inl ?_), ?_⟩⟩
            · rcases stepPos_succ_eq_or A pos q w p₁ with hp | hp
              · exact Or.inr (by simp [hp, w])
              · rw [hp]; exact h1
            · rcases stepPos_succ_eq_or A pos q w p₂ with hp | hp
              · exact Or.inr (by simp [hp, w])
              · rw [hp]; exact h2
            · intro q' hq1 hq2
              rw [hother_stay w q' hq1 hq2]; exact ho q' hq1 hq2
            · simp [stepPos_zero, w]
            · intro hcontra
              rw [stepPos_zero] at hcontra
              dsimp only [w] at hcontra
              rcases hs with rfl | rfl <;> omega
          · rcases not_isFreeVertex_iff.mp h0free with ⟨k1, hk1⟩
            rcases not_isFreeVertex_iff.mp hfvert with ⟨k2, hk2⟩
            have hk12_ne : k1 ≠ k2 := by
              intro heq
              subst heq
              have := congrArg Prod.snd (hk1.symm.trans hk2)
              exact fin2_add_one_ne (pos 0).2 this.symm
            have hk1_mem : k1 = p₁ ∨ k1 = p₂ := by
              by_contra hnot
              push Not at hnot
              have hq := (ho k1 hnot.1 hnot.2).1
              have hkx : (pos k1.succ).1 = a + s := by rw [hk1, ha]
              rcases hs with rfl | rfl <;> omega
            have hk2_mem : k2 = p₁ ∨ k2 = p₂ := by
              by_contra hnot
              push Not at hnot
              have hq := (ho k2 hnot.1 hnot.2).1
              have hkx : (pos k2.succ).1 = a + s := congrArg Prod.fst hk2
              rcases hs with rfl | rfl <;> omega
            let w : Lattice2 := (a, (pos 0).2)
            have hw : w ∈ neighbors (pos 0) := by
              have : w = ((pos 0).1 + (-s), (pos 0).2) := by
                ext
                · dsimp only [w]; omega
                · rfl
              rw [this]
              exact step_x_mem_neighbors (pos 0) (by rcases hs with rfl | rfl <;> simp)
            have hwf : IsFreeVertex pos w := by
              intro j hj
              have hjx : (pos j.succ).1 = a := congrArg Prod.fst hj
              by_cases hj1 : j = k1
              · rw [hj1, hk1] at hjx
                rcases hs with rfl | rfl <;> omega
              · by_cases hj2 : j = k2
                · rw [hj2, hk2] at hjx
                  rcases hs with rfl | rfl <;> omega
                · have hjp := ne_pair_of_distinct_pair hk12_ne hk1_mem hk2_mem hj1 hj2
                  have hq := (ho j hjp.1 hjp.2).1
                  rcases hs with rfl | rfl <;> omega
            refine ⟨stepPos A pos q w, hfree w hw hwf, Or.inl ⟨?_, ?_, ?_, Or.inl ?_, ?_⟩⟩
            · rcases stepPos_succ_eq_or A pos q w p₁ with hp | hp
              · exact Or.inl (by simp [hp, w])
              · rw [hp]; exact h1
            · rcases stepPos_succ_eq_or A pos q w p₂ with hp | hp
              · exact Or.inl (by simp [hp, w])
              · rw [hp]; exact h2
            · intro q' hq1 hq2
              rw [hother_stay w q' hq1 hq2]; exact ho q' hq1 hq2
            · simp [stepPos_zero, w]
            · intro _
              rw [stepPos_zero]
              refine Or.inr fun j hj ↦ ?_
              have hjx : (stepPos A pos q w j.succ).1 = a := congrArg Prod.fst hj
              have hjy : (stepPos A pos q w j.succ).2 = (pos 0).2 + 1 := congrArg Prod.snd hj
              by_cases hjk1 : j = k1
              · subst hjk1
                rcases stepPos_succ_eq_or A pos q w j with hp | hp
                · rw [hp] at hjy
                  exact fin2_add_one_ne (pos 0).2 hjy.symm
                · rw [hp, hk1] at hjx
                  rcases hs with rfl | rfl <;> omega
              · by_cases hjk2 : j = k2
                · subst hjk2
                  have hk2ne : pos j.succ ≠ pos 0 := by
                    intro heq
                    have := congrArg Prod.snd (hk2.symm.trans heq)
                    exact fin2_add_one_ne (pos 0).2 this
                  rw [stepPos_succ_of_ne A pos q w hk2ne, hk2] at hjx
                  rcases hs with rfl | rfl <;> omega
                · have hjp := ne_pair_of_distinct_pair hk12_ne hk1_mem hk2_mem hjk1 hjk2
                  rw [hother_stay w j hjp.1 hjp.2] at hjx
                  have hq := (ho j hjp.1 hjp.2).1
                  rcases hs with rfl | rfl <;> omega
      · let w : Lattice2 := (a + 3 * s, (pos 0).2)
        have hw : w ∈ neighbors (pos 0) := by
          have : w = ((pos 0).1 + s, (pos 0).2) := by
            ext
            · dsimp only [w]; omega
            · rfl
          rw [this]
          exact step_x_mem_neighbors (pos 0) hs
        have hwf : IsFreeVertex pos w := by
          intro k hk
          have hkx : (pos k.succ).1 = a + 3 * s := congrArg Prod.fst hk
          by_cases hk1 : k = p₁
          · subst hk1; rcases hs with rfl | rfl <;> rcases h1 with h1 | h1 <;> omega
          · by_cases hk2 : k = p₂
            · subst hk2; rcases hs with rfl | rfl <;> rcases h2 with h2 | h2 <;> omega
            · have hq := (ho k hk1 hk2).1
              rcases hs with rfl | rfl <;> omega
        have hp1ne : pos p₁.succ ≠ pos 0 := by
          intro heq; have := congrArg Prod.fst heq
          rcases hs with rfl | rfl <;> rcases h1 with h1 | h1 <;> omega
        have hp2ne : pos p₂.succ ≠ pos 0 := by
          intro heq; have := congrArg Prod.fst heq
          rcases hs with rfl | rfl <;> rcases h2 with h2 | h2 <;> omega
        refine ⟨stepPos A pos q w, hfree w hw hwf, Or.inr fun k ↦ ?_⟩
        rw [stepPos_zero]
        by_cases hk1 : k = p₁
        · subst hk1
          rw [stepPos_succ_of_ne A pos q w hp1ne]
          dsimp only [w]
          rcases hs with rfl | rfl <;> rcases h1 with h1 | h1 <;> omega
        · by_cases hk2 : k = p₂
          · subst hk2
            rw [stepPos_succ_of_ne A pos q w hp2ne]
            dsimp only [w]
            rcases hs with rfl | rfl <;> rcases h2 with h2 | h2 <;> omega
          · rw [hother_stay w k hk1 hk2]
            have hq := (ho k hk1 hk2).1
            dsimp only [w]
            rcases hs with rfl | rfl <;> omega
    · exact ⟨stepPos A pos q w, hstep,
        Or.inl (mode2_step_occ A hs h1 h2 ho ha (hother_stay w) hw hkw)⟩

/-! ### Mode 3 Escape and Mode 3 (`2 × 2` Square for `m ≤ 3`) -/

private lemma exists_bounded_mode3Esc {m : ℕ} (A : Collective.{u} m)
    (p : Fin m) (ux : ℤ) (y : Fin 2) (s : ℤ) (hs : s = 1 ∨ s = -1)
    {pos₀ : Config m} {q₀ : A.active.State}
    (hp0 : pos₀ p.succ = (ux + s, y))
    (ho0 : ∀ q' : Fin m, q' ≠ p → pos₀ q'.succ = (ux, y + 1) ∨ pos₀ q'.succ = (ux - s, y))
    (ha0 : pos₀ 0 = (ux + s, y) ∨ pos₀ 0 = (ux + 2 * s, y)) :
    ∃ e : Execution A pos₀ q₀, IsBoundedExec e := by
  let Inv : Config m → A.active.State → Prop := fun pos _ ↦
    pos p.succ = (ux + s, y) ∧
    (∀ q' : Fin m, q' ≠ p → pos q'.succ = (ux, y + 1) ∨ pos q'.succ = (ux - s, y)) ∧
    (pos 0 = (ux + s, y) ∨ pos 0 = (ux + 2 * s, y))
  let Esc : Config m → A.active.State → Prop := fun pos _ ↦
    (∀ k : Fin m, 2 ≤ ((pos 0).1 - (pos k.succ).1).natAbs) ∨
    ((pos p.succ).1 = ux + 2 * s ∧
      (∀ q' : Fin m, q' ≠ p → s * ((pos q'.succ).1 - (ux + 2 * s)) ≤ -2) ∧
      ((pos 0).1 = ux + 2 * s ∨ (pos 0).1 = ux + 2 * s + s))
  refine exists_bounded_exec_of_inv Inv Esc (ux.natAbs + 2) ?_ ?_ ?_ ⟨hp0, ho0, ha0⟩
  · intro pos _ ⟨hp, ho, ha⟩ i
    refine Fin.cases ?_ ?_ i
    · rcases hs with rfl | rfl <;> rcases ha with ha | ha <;> simp [ha] <;> omega
    · intro k
      by_cases hk : k = p
      · subst hk; rcases hs with rfl | rfl <;> simp [hp] <;> omega
      · rcases hs with rfl | rfl <;> rcases ho k hk with h | h <;> simp [h] <;> omega
  · intro pos q ⟨hp, ho, ha⟩
    have hother_ne : ∀ q' : Fin m, q' ≠ p → pos q'.succ ≠ pos 0 := by
      intro q' hne heq
      rcases ho q' hne with h | h <;> rcases ha with ha | ha <;>
        (have := congrArg Prod.fst (h.symm.trans (heq.trans ha));
         rcases hs with rfl | rfl <;> omega)
    have hother_stay : ∀ w q', q' ≠ p → stepPos A pos q w q'.succ = pos q'.succ :=
      fun w q' hne ↦ stepPos_succ_of_ne A pos q w (hother_ne q' hne)
    rcases step_cases A pos q with hstay | hfree | ⟨w, k, hw, hkw, hstep⟩
    · exact ⟨pos, hstay, Or.inl ⟨hp, ho, ha⟩⟩
    · rcases ha with ha | ha
      · let w : Lattice2 := (ux + 2 * s, y)
        have hw : w ∈ neighbors (pos 0) := by
          have : w = ((pos 0).1 + s, (pos 0).2) := by
            ext
            · simp [w, ha]; omega
            · simp [w, ha]
          rw [this]
          exact step_x_mem_neighbors (pos 0) hs
        have hwf : IsFreeVertex pos w := by
          intro k hk
          have hkx : (pos k.succ).1 = ux + 2 * s := congrArg Prod.fst hk
          by_cases hkp : k = p
          · subst hkp; rw [hp] at hkx; rcases hs with rfl | rfl <;> omega
          · rcases ho k hkp with h | h <;> rw [h] at hkx <;> (rcases hs with rfl | rfl <;> omega)
        refine ⟨stepPos A pos q w, hfree w hw hwf, ?_⟩
        rcases stepPos_succ_eq_or A pos q w p with hpm | hpm
        · refine Or.inr (Or.inr ⟨?_, ?_, Or.inl ?_⟩)
          · simp [hpm, w]
          · intro q' hne
            rw [hother_stay w q' hne]
            rcases ho q' hne with h | h
            · rw [h]; dsimp only; rcases hs with rfl | rfl <;> omega
            · rw [h]; dsimp only; rcases hs with rfl | rfl <;> omega
          · simp [stepPos_zero, w]
        · refine Or.inl ⟨by rw [hpm, hp], ?_, Or.inr (by simp [stepPos_zero, w])⟩
          intro q' hne
          rw [hother_stay w q' hne]
          exact ho q' hne
      · let w : Lattice2 := (ux + 3 * s, y)
        have hw : w ∈ neighbors (pos 0) := by
          have : w = ((pos 0).1 + s, (pos 0).2) := by
            ext
            · simp [w, ha]; omega
            · simp [w, ha]
          rw [this]
          exact step_x_mem_neighbors (pos 0) hs
        have hwf : IsFreeVertex pos w := by
          intro k hk
          have hkx : (pos k.succ).1 = ux + 3 * s := congrArg Prod.fst hk
          by_cases hkp : k = p
          · subst hkp; rw [hp] at hkx; rcases hs with rfl | rfl <;> omega
          · rcases ho k hkp with h | h <;> rw [h] at hkx <;> (rcases hs with rfl | rfl <;> omega)
        have hpne : pos p.succ ≠ pos 0 := by
          intro heq
          have := congrArg Prod.fst (hp.symm.trans (heq.trans ha))
          rcases hs with rfl | rfl <;> omega
        refine ⟨stepPos A pos q w, hfree w hw hwf, Or.inr (Or.inl fun k ↦ ?_)⟩
        rw [stepPos_zero]
        by_cases hkp : k = p
        · subst hkp
          rw [stepPos_succ_of_ne A pos q w hpne, hp]
          dsimp only [w]
          rcases hs with rfl | rfl <;> omega
        · rw [hother_stay w k hkp]
          rcases ho k hkp with h | h
          · rw [h]; dsimp only [w]; rcases hs with rfl | rfl <;> omega
          · rw [h]; dsimp only [w]; rcases hs with rfl | rfl <;> omega
    · have hkp : k = p := by
        by_contra hne
        have hnbr := isNeighbor_iff.mp (mem_neighbors_iff.mp hw)
        rcases ho k hne with hk1 | hk1 <;> rcases ha with ha | ha
        · rw [← hkw, hk1, ha] at hnbr
          have hy := yInt_sub_add_one (ux + s) ux y
          rcases hs with rfl | rfl <;> omega
        · rw [← hkw, hk1, ha] at hnbr
          have hy := yInt_sub_add_one (ux + 2 * s) ux y
          rcases hs with rfl | rfl <;> omega
        · rw [← hkw, hk1, ha] at hnbr
          have hy : yInt (ux + s, y) = yInt (ux - s, y) := yInt_fst_indep _ _ y
          rcases hs with rfl | rfl <;> omega
        · rw [← hkw, hk1, ha] at hnbr
          have hy : yInt (ux + 2 * s, y) = yInt (ux - s, y) := yInt_fst_indep _ _ y
          rcases hs with rfl | rfl <;> omega
      subst hkp
      have hpne : pos k.succ ≠ pos 0 := by
        intro heq
        rw [← heq, hkw] at hw
        exact isNeighbor_irrefl w (mem_neighbors_iff.mp hw)
      refine ⟨stepPos A pos q w, hstep, Or.inl ⟨?_, ?_, Or.inl ?_⟩⟩
      · rw [stepPos_succ_of_ne A pos q w hpne, hp]
      · intro q' hne
        rw [hother_stay w q' hne]
        exact ho q' hne
      · rw [stepPos_zero, ← hkw, hp]
  · intro pos q hesc
    rcases hesc with h0 | ⟨hp', ho', ha'⟩
    · exact exists_bounded_of_far_x A h0
    · exact exists_bounded_mode1Dir A p (ux + 2 * s) s hs hp' ho' ha'

/-- Mode 3 trap: if `m ≤ 3`, all pebbles lie in `{a, a + 1} × Fin 2`, and `A₁` lies in
`{a - 1, a, a + 1, a + 2} × Fin 2`, there exists a bounded execution. -/
theorem exists_bounded_mode3 {m : ℕ} (hm : m ≤ 3) (A : Collective.{u} m) (a : ℤ)
    {pos₀ : Config m} {q₀ : A.active.State}
    (hp0 : ∀ k : Fin m, (pos₀ k.succ).1 = a ∨ (pos₀ k.succ).1 = a + 1)
    (ha0 : a - 1 ≤ (pos₀ 0).1 ∧ (pos₀ 0).1 ≤ a + 2) :
    ∃ e : Execution A pos₀ q₀, IsBoundedExec e := by
  let Inv : Config m → A.active.State → Prop := fun pos _ ↦
    (∀ k : Fin m, (pos k.succ).1 = a ∨ (pos k.succ).1 = a + 1) ∧
    (a - 1 ≤ (pos 0).1 ∧ (pos 0).1 ≤ a + 2)
  let Esc : Config m → A.active.State → Prop := fun pos _ ↦
    (∀ k : Fin m, 2 ≤ ((pos 0).1 - (pos k.succ).1).natAbs) ∨
    ∃ (p : Fin m) (ux : ℤ) (y : Fin 2) (s : ℤ), (s = 1 ∨ s = -1) ∧
      pos p.succ = (ux + s, y) ∧
      (∀ q' : Fin m, q' ≠ p → pos q'.succ = (ux, y + 1) ∨ pos q'.succ = (ux - s, y)) ∧
      (pos 0 = (ux + s, y) ∨ pos 0 = (ux + 2 * s, y))
  refine exists_bounded_exec_of_inv Inv Esc (a.natAbs + 2) ?_ ?_ ?_ ⟨hp0, ha0⟩
  · intro pos _ ⟨hp, ha⟩ i
    refine Fin.cases ?_ ?_ i
    · omega
    · intro k; rcases hp k with h | h <;> omega
  · intro pos q ⟨hp, ha⟩
    by_cases h0free : IsFreeVertex pos (pos 0)
    · rcases exists_validStep A pos q with ⟨pos', hstep⟩
      have hpeb : ∀ k : Fin m, pos' k.succ = pos k.succ := fun k ↦
        (hstep.2 k).2 (fun hmv ↦ h0free k hmv.1)
      have := x_diff_le_one_of_validMove hstep.1
      by_cases hin : a - 1 ≤ (pos' 0).1 ∧ (pos' 0).1 ≤ a + 2
      · refine ⟨pos', hstep, Or.inl ⟨fun k ↦ by rw [hpeb k]; exact hp k, hin⟩⟩
      · refine ⟨pos', hstep, Or.inr (Or.inl fun k ↦ ?_)⟩
        rw [hpeb k]
        rcases hp k with hk | hk <;> omega
    · rcases not_isFreeVertex_iff.mp h0free with ⟨p, hp_at⟩
      rcases step_cases A pos q with hstay | hfree | ⟨w, k, _, hkw, hstep⟩
      · exact ⟨pos, hstay, Or.inl ⟨hp, ha⟩⟩
      · set ux : ℤ := (pos 0).1
        set y : Fin 2 := (pos 0).2
        have hux : ux = a ∨ ux = a + 1 := by
          have : ux = (pos p.succ).1 := congrArg Prod.fst hp_at.symm
          rw [this]
          exact hp p
        obtain ⟨s, hs, h_in_col, h_out_col, h_out_ne⟩ :
            ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ (ux - s = a ∨ ux - s = a + 1) ∧
              (a - 1 ≤ ux + s ∧ ux + s ≤ a + 2) ∧ (ux + s ≠ a ∧ ux + s ≠ a + 1) := by
          rcases hux with hux | hux
          · exact ⟨-1, Or.inr rfl, Or.inr (by omega), by omega, by omega⟩
          · exact ⟨1, Or.inl rfl, Or.inl (by omega), by omega, by omega⟩
        by_cases hfv : IsFreeVertex pos (ux, y + 1)
        · let w : Lattice2 := (ux, y + 1)
          have hw : w ∈ neighbors (pos 0) := flip_mem_neighbors (pos 0)
          refine ⟨stepPos A pos q w, hfree w hw hfv, Or.inl ⟨?_, ?_⟩⟩
          · intro k
            rcases stepPos_succ_eq_or A pos q w k with hk | hk
            · rw [hk]; exact hux
            · rw [hk]; exact hp k
          · rw [stepPos_zero]; exact ha
        · by_cases hfh : IsFreeVertex pos (ux - s, y)
          · let w : Lattice2 := (ux - s, y)
            have hw : w ∈ neighbors (pos 0) := by
              have : w = ((pos 0).1 + (-s), (pos 0).2) := by
                ext
                · dsimp only [w, ux]; omega
                · rfl
              rw [this]
              exact step_x_mem_neighbors (pos 0) (by rcases hs with rfl | rfl <;> simp)
            refine ⟨stepPos A pos q w, hfree w hw hfh, Or.inl ⟨?_, ?_⟩⟩
            · intro k
              rcases stepPos_succ_eq_or A pos q w k with hk | hk
              · rw [hk]; exact h_in_col
              · rw [hk]; exact hp k
            · rw [stepPos_zero]
              rcases h_in_col with h | h <;> dsimp only [w] <;> omega
          · rcases not_isFreeVertex_iff.mp hfv with ⟨q1, hq1⟩
            rcases not_isFreeVertex_iff.mp hfh with ⟨q2, hq2⟩
            have hpq1 : p ≠ q1 := by
              intro heq; subst heq
              have := congrArg Prod.snd (hp_at.symm.trans hq1)
              exact fin2_add_one_ne y this.symm
            have hpq2 : p ≠ q2 := by
              intro heq; subst heq
              have := congrArg Prod.fst (hp_at.symm.trans hq2)
              rcases hs with rfl | rfl <;> omega
            have hq1q2 : q1 ≠ q2 := by
              intro heq; subst heq
              have := congrArg Prod.fst (hq1.symm.trans hq2)
              rcases hs with rfl | rfl <;> omega
            have hcover : ∀ k : Fin m, k = p ∨ k = q1 ∨ k = q2 := by
              intro k
              have hcard : ({p, q1, q2} : Finset (Fin m)).card = 3 := by
                simp [hpq1, hpq2, hq1q2]
              have hsub : ({p, q1, q2} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
              have heq_univ : ({p, q1, q2} : Finset (Fin m)) = Finset.univ := by
                refine Finset.eq_of_subset_of_card_le hsub ?_
                rw [Finset.card_univ, Fintype.card_fin, hcard]
                exact hm
              have hmem : k ∈ ({p, q1, q2} : Finset (Fin m)) := by
                rw [heq_univ]; exact Finset.mem_univ k
              simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem
            let w : Lattice2 := (ux + s, y)
            have hw : w ∈ neighbors (pos 0) := step_x_mem_neighbors (pos 0) hs
            have hwf : IsFreeVertex pos w := by
              intro k hk
              have hkx : (pos k.succ).1 = ux + s := congrArg Prod.fst hk
              rcases hp k with h | h <;> omega
            have hq1ne : pos q1.succ ≠ pos 0 := by
              intro heq
              have := congrArg Prod.snd (hq1.symm.trans heq)
              exact fin2_add_one_ne y this
            have hq2ne : pos q2.succ ≠ pos 0 := by
              intro heq
              have := congrArg Prod.fst (hq2.symm.trans heq)
              rcases hs with rfl | rfl <;> omega
            refine ⟨stepPos A pos q w, hfree w hw hwf, ?_⟩
            rcases stepPos_succ_eq_or A pos q w p with hpm | hpm
            · refine Or.inr (Or.inr ⟨p, ux, y, s, hs, hpm, ?_, Or.inl (stepPos_zero _ _ _ _)⟩)
              intro k hkp
              rcases hcover k with hk | hk | hk
              · exact absurd hk hkp
              · rw [hk, stepPos_succ_of_ne A pos q w hq1ne, hq1]; exact Or.inl rfl
              · rw [hk, stepPos_succ_of_ne A pos q w hq2ne, hq2]; exact Or.inr rfl
            · refine Or.inl ⟨?_, by rw [stepPos_zero]; exact h_out_col⟩
              intro k
              rcases hcover k with hk | hk | hk
              · rw [hk, hpm]; exact hp p
              · rw [hk, stepPos_succ_of_ne A pos q w hq1ne]; exact hp q1
              · rw [hk, stepPos_succ_of_ne A pos q w hq2ne]; exact hp q2
      · have hwx : w.1 = a ∨ w.1 = a + 1 := by rw [← hkw]; exact hp k
        refine ⟨stepPos A pos q w, hstep, Or.inl ⟨?_, ?_⟩⟩
        · intro j
          rcases stepPos_succ_eq_or A pos q w j with hj | hj
          · rw [hj]; exact hwx
          · rw [hj]; exact hp j
        · rw [stepPos_zero]
          rcases hwx with hwx | hwx <;> omega
  · intro pos q hesc
    rcases hesc with h0 | ⟨p, ux, y, s, hs, hp', ho', ha'⟩
    · exact exists_bounded_of_far_x A h0
    · exact exists_bounded_mode3Esc A p ux y s hs hp' ho' ha'

end Papers.arxiv_2309_00292
