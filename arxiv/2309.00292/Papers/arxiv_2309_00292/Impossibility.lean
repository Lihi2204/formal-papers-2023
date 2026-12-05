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
import Papers.arxiv_2309_00292.TrapModes
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Impossibility of Directed Movement with at Most Three Pebbles

Formalizes Theorem 1 of Sergey Sapunov's preprint *Directional movement of a collective of
compassless automata on square lattice of width 2* (`arXiv:2309.00292`, `main.tex:170-287`).

## Main results

- `exists_bounded_execution_of_le_three`: every compassless collective of type `(1, m)` with
  `m ≤ 3` and every initial configuration admits a valid execution whose member horizontal
  coordinates remain bounded for all time.
- `theorem_one_part1`, `theorem_one_part2`, `theorem_one_part3`, `theorem_one_part4`, and
  `theorem_one`: no collective of type `(1, 0)`, `(1, 1)`, `(1, 2)`, or `(1, 3)` performs
  directed movement on `Lattice2` (`main.tex:170-178`).
- `collective_nonempty`: non-vacuity witness constructing a concrete `Collective m` for every
  `m : ℕ`.
-/

public section

namespace Papers.arxiv_2309_00292

universe u

/-! ### Mode Middle-Separated: 3 Pebbles Pairwise Separated by `x`-Gap `≥ 2` -/

private lemma exists_bounded_modeMiddleSep {m : ℕ} (A : Collective.{u} m)
    (p₁ p₂ p₃ : Fin m) (hcover : ∀ k : Fin m, k = p₁ ∨ k = p₂ ∨ k = p₃)
    (x₁ x₂ x₃ : ℤ) (h12 : x₁ + 2 ≤ x₂) (h23 : x₂ + 2 ≤ x₃)
    {pos₀ : Config m} {q₀ : A.active.State}
    (hp₁0 : (pos₀ p₁.succ).1 = x₁) (hp₂0 : (pos₀ p₂.succ).1 = x₂)
    (hp₃0 : (pos₀ p₃.succ).1 = x₃)
    (ha0 : x₁ - 1 ≤ (pos₀ 0).1 ∧ (pos₀ 0).1 ≤ x₃ + 1)
    (hne10 : pos₀ 0 ≠ pos₀ p₁.succ) (hne30 : pos₀ 0 ≠ pos₀ p₃.succ) :
    ∃ e : Execution A pos₀ q₀, IsBoundedExec e := by
  let Inv : Config m → A.active.State → Prop := fun pos _ ↦
    (pos p₁.succ).1 = x₁ ∧ (pos p₂.succ).1 = x₂ ∧ (pos p₃.succ).1 = x₃ ∧
    (x₁ - 1 ≤ (pos 0).1 ∧ (pos 0).1 ≤ x₃ + 1) ∧
    pos 0 ≠ pos p₁.succ ∧ pos 0 ≠ pos p₃.succ
  let Esc : Config m → A.active.State → Prop := fun pos _ ↦
    (∀ k : Fin m, 2 ≤ ((pos 0).1 - (pos k.succ).1).natAbs) ∨
    ((pos p₁.succ).1 = x₁ ∧
      (∀ q' : Fin m, q' ≠ p₁ → (-1 : ℤ) * ((pos q'.succ).1 - x₁) ≤ -2) ∧
      ((pos 0).1 = x₁ ∨ (pos 0).1 = x₁ + (-1))) ∨
    ((pos p₃.succ).1 = x₃ ∧
      (∀ q' : Fin m, q' ≠ p₃ → (1 : ℤ) * ((pos q'.succ).1 - x₃) ≤ -2) ∧
      ((pos 0).1 = x₃ ∨ (pos 0).1 = x₃ + 1))
  refine exists_bounded_exec_of_inv Inv Esc (max (x₁.natAbs + 1) (x₃.natAbs + 1)) ?_ ?_ ?_
    ⟨hp₁0, hp₂0, hp₃0, ha0, hne10, hne30⟩
  · intro pos _ ⟨h1, h2, h3, ha, _, _⟩ i
    refine Fin.cases ?_ ?_ i
    · omega
    · intro k
      rcases hcover k with hk | hk | hk <;> rw [hk] <;> omega
  · intro pos q ⟨h1, h2, h3, ha, hne1, hne3⟩
    by_cases h2eq : pos 0 = pos p₂.succ
    · rcases step_cases A pos q with hstay | hfree | ⟨w, k, hw, hkw, _⟩
      · exact ⟨pos, hstay, Or.inl ⟨h1, h2, h3, ha, hne1, hne3⟩⟩
      · let w : Lattice2 := (x₂, (pos 0).2 + 1)
        have hw : w ∈ neighbors (pos 0) := by
          have : w = ((pos 0).1, (pos 0).2 + 1) := by simp [w, h2eq, h2]
          rw [this]
          exact flip_mem_neighbors (pos 0)
        have hwf : IsFreeVertex pos w := by
          intro k hk
          rcases hcover k with hke | hke | hke
          · rw [hke] at hk; have := congrArg Prod.fst hk; dsimp only [w] at this; omega
          · rw [hke] at hk
            have := congrArg Prod.snd (h2eq.trans hk)
            exact fin2_add_one_ne (pos 0).2 this.symm
          · rw [hke] at hk; have := congrArg Prod.fst hk; dsimp only [w] at this; omega
        have hp1s : stepPos A pos q w p₁.succ = pos p₁.succ :=
          stepPos_succ_of_ne A pos q w (Ne.symm hne1)
        have hp3s : stepPos A pos q w p₃.succ = pos p₃.succ :=
          stepPos_succ_of_ne A pos q w (Ne.symm hne3)
        refine ⟨stepPos A pos q w, hfree w hw hwf, Or.inl ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
        · rw [hp1s, h1]
        · rcases stepPos_succ_eq_or A pos q w p₂ with hp | hp
          · simp [hp, w]
          · rw [hp, h2]
        · rw [hp3s, h3]
        · simp only [stepPos_zero, w]; omega
        · rw [stepPos_zero, hp1s]
          intro heq; have := congrArg Prod.fst heq; dsimp only [w] at this; omega
        · rw [stepPos_zero, hp3s]
          intro heq; have := congrArg Prod.fst heq; dsimp only [w] at this; omega
      · exfalso
        have hd := x_diff_le_one_of_isNeighbor (mem_neighbors_iff.mp hw)
        rcases hcover k with hk | hk | hk
        · rw [hk] at hkw; rw [h2eq, h2, ← hkw, h1] at hd; omega
        · rw [hk] at hkw; rw [h2eq, hkw] at hw; exact isNeighbor_irrefl w (mem_neighbors_iff.mp hw)
        · rw [hk] at hkw; rw [h2eq, h2, ← hkw, h3] at hd; omega
    · rcases exists_validStep A pos q with ⟨pos', hstep⟩
      have hfree0 : IsFreeVertex pos (pos 0) := by
        intro k hk
        rcases hcover k with hke | hke | hke
        · rw [hke] at hk; exact hne1 hk.symm
        · rw [hke] at hk; exact h2eq hk.symm
        · rw [hke] at hk; exact hne3 hk.symm
      have hpeb : ∀ k : Fin m, pos' k.succ = pos k.succ := fun k ↦
        (hstep.2 k).2 (fun hmv ↦ hfree0 k hmv.1)
      have := x_diff_le_one_of_validMove hstep.1
      by_cases h1hit : pos' 0 = pos' p₁.succ
      · refine ⟨pos', hstep, Or.inr (Or.inr (Or.inl ⟨?_, ?_, Or.inl ?_⟩))⟩
        · rw [hpeb, h1]
        · intro q' hne
          rw [hpeb]
          rcases hcover q' with hqe | hqe | hqe
          · exact absurd hqe hne
          · rw [hqe]; omega
          · rw [hqe]; omega
        · rw [h1hit, hpeb, h1]
      · by_cases h3hit : pos' 0 = pos' p₃.succ
        · refine ⟨pos', hstep, Or.inr (Or.inr (Or.inr ⟨?_, ?_, Or.inl ?_⟩))⟩
          · rw [hpeb, h3]
          · intro q' hne
            rw [hpeb]
            rcases hcover q' with hqe | hqe | hqe
            · rw [hqe]; omega
            · rw [hqe]; omega
            · exact absurd hqe hne
          · rw [h3hit, hpeb, h3]
        · by_cases hin : x₁ - 1 ≤ (pos' 0).1 ∧ (pos' 0).1 ≤ x₃ + 1
          · exact ⟨pos', hstep,
              Or.inl ⟨by rw [hpeb, h1], by rw [hpeb, h2], by rw [hpeb, h3], hin, h1hit, h3hit⟩⟩
          · refine ⟨pos', hstep, Or.inr (Or.inl fun k ↦ ?_)⟩
            rw [hpeb]
            rcases hcover k with hk | hk | hk <;> rw [hk] <;> omega
  · intro pos q hesc
    rcases hesc with h0 | ⟨hp1', ho1', ha1'⟩ | ⟨hp3', ho3', ha3'⟩
    · exact exists_bounded_of_far_x A h0
    · exact exists_bounded_mode1Dir A p₁ x₁ (-1) (Or.inr rfl) hp1' ho1' ha1'
    · exact exists_bounded_mode1Dir A p₃ x₃ 1 (Or.inl rfl) hp3' ho3' ha3'

/-! ### Mode Three-Columns: 3 Pebbles on Consecutive Columns `a, a + 1, a + 2` -/

private lemma exists_bounded_modeThreeCols {m : ℕ} (hm : m ≤ 3) (A : Collective.{u} m)
    (p₁ p₂ p₃ : Fin m) (hcover : ∀ k : Fin m, k = p₁ ∨ k = p₂ ∨ k = p₃) (a : ℤ)
    {pos₀ : Config m} {q₀ : A.active.State}
    (hp₁0 : (pos₀ p₁.succ).1 = a) (hp₂0 : (pos₀ p₂.succ).1 = a + 1)
    (hp₃0 : (pos₀ p₃.succ).1 = a + 2)
    (ha0 : a - 1 ≤ (pos₀ 0).1 ∧ (pos₀ 0).1 ≤ a + 3) :
    ∃ e : Execution A pos₀ q₀, IsBoundedExec e := by
  let Inv : Config m → A.active.State → Prop := fun pos _ ↦
    (pos p₁.succ).1 = a ∧ (pos p₂.succ).1 = a + 1 ∧ (pos p₃.succ).1 = a + 2 ∧
    (a - 1 ≤ (pos 0).1 ∧ (pos 0).1 ≤ a + 3)
  let Esc : Config m → A.active.State → Prop := fun pos q ↦
    ∃ e : Execution A pos q, IsBoundedExec e
  refine exists_bounded_exec_of_inv Inv Esc (a.natAbs + 3) ?_ ?_ (fun _ _ h ↦ h)
    ⟨hp₁0, hp₂0, hp₃0, ha0⟩
  · intro pos _ ⟨h1, h2, h3, ha⟩ i
    refine Fin.cases ?_ ?_ i
    · omega
    · intro k; rcases hcover k with hk | hk | hk <;> rw [hk] <;> omega
  · intro pos q ⟨h1, h2, h3, ha⟩
    by_cases h1eq : pos 0 = pos p₁.succ
    · have hp2ne : pos p₂.succ ≠ pos 0 := by
        intro heq; have := congrArg Prod.fst (heq.trans h1eq); omega
      have hp3ne : pos p₃.succ ≠ pos 0 := by
        intro heq; have := congrArg Prod.fst (heq.trans h1eq); omega
      rcases step_cases A pos q with hstay | hfree | ⟨w, k, hw, hkw, hstep⟩
      · exact ⟨pos, hstay, Or.inl ⟨h1, h2, h3, ha⟩⟩
      · let w : Lattice2 := (a - 1, (pos 0).2)
        have hw : w ∈ neighbors (pos 0) := by
          have : w = ((pos 0).1 - 1, (pos 0).2) := by simp [w, h1eq, h1]
          rw [this]
          exact left_mem_neighbors (pos 0)
        have hwf : IsFreeVertex pos w := by
          intro k hk
          have hkx : (pos k.succ).1 = a - 1 := congrArg Prod.fst hk
          rcases hcover k with hke | hke | hke <;> rw [hke] at hkx <;> omega
        refine ⟨stepPos A pos q w, hfree w hw hwf, ?_⟩
        rcases stepPos_succ_eq_or A pos q w p₁ with hpm | hpm
        · refine Or.inr (exists_bounded_mode1Dir A p₁ (a - 1) (-1) (Or.inr rfl)
            (by simp [hpm, w]) ?_ (Or.inl (by simp [stepPos_zero, w])))
          intro q' hne
          rcases hcover q' with hqe | hqe | hqe
          · exact absurd hqe hne
          · rw [hqe, stepPos_succ_of_ne A pos q w hp2ne]; omega
          · rw [hqe, stepPos_succ_of_ne A pos q w hp3ne]; omega
        · refine Or.inl ⟨by rw [hpm, h1], by rw [stepPos_succ_of_ne A pos q w hp2ne, h2],
            by rw [stepPos_succ_of_ne A pos q w hp3ne, h3], by simp [stepPos_zero, w]; omega⟩
      · have hk2 : k = p₂ := by
          have hd := x_diff_le_one_of_isNeighbor (mem_neighbors_iff.mp hw)
          rcases hcover k with hke | hke | hke
          · rw [hke] at hkw; rw [h1eq, hkw] at hw
            exact absurd (mem_neighbors_iff.mp hw) (isNeighbor_irrefl w)
          · exact hke
          · rw [hke] at hkw; rw [h1eq, h1, ← hkw, h3] at hd; omega
        subst hk2
        have hwx : w.1 = a + 1 := by rw [← hkw, h2]
        refine ⟨stepPos A pos q w, hstep, ?_⟩
        rcases stepPos_succ_eq_or A pos q w p₁ with hpm | hpm
        · refine Or.inr (exists_bounded_mode3 hm A (a + 1) ?_ ?_)
          · intro j
            rcases hcover j with hj | hj | hj
            · exact Or.inl (by rw [hj, hpm, hwx])
            · exact Or.inl (by rw [hj, stepPos_succ_of_ne A pos q w hp2ne, h2])
            · exact Or.inr (by rw [hj, stepPos_succ_of_ne A pos q w hp3ne, h3]; omega)
          · rw [stepPos_zero, hwx]; omega
        · refine Or.inl ⟨by rw [hpm, h1], by rw [stepPos_succ_of_ne A pos q w hp2ne, h2],
            by rw [stepPos_succ_of_ne A pos q w hp3ne, h3], by rw [stepPos_zero, hwx]; omega⟩
    · by_cases h3eq : pos 0 = pos p₃.succ
      · have hp1ne : pos p₁.succ ≠ pos 0 := by
          intro heq; have := congrArg Prod.fst (heq.trans h3eq); omega
        have hp2ne : pos p₂.succ ≠ pos 0 := by
          intro heq; have := congrArg Prod.fst (heq.trans h3eq); omega
        rcases step_cases A pos q with hstay | hfree | ⟨w, k, hw, hkw, hstep⟩
        · exact ⟨pos, hstay, Or.inl ⟨h1, h2, h3, ha⟩⟩
        · let w : Lattice2 := (a + 3, (pos 0).2)
          have hw : w ∈ neighbors (pos 0) := by
            have : w = ((pos 0).1 + 1, (pos 0).2) := by
              ext
              · simp [w, h3eq, h3]; omega
              · rfl
            rw [this]
            exact right_mem_neighbors (pos 0)
          have hwf : IsFreeVertex pos w := by
            intro k hk
            have hkx : (pos k.succ).1 = a + 3 := congrArg Prod.fst hk
            rcases hcover k with hke | hke | hke <;> rw [hke] at hkx <;> omega
          refine ⟨stepPos A pos q w, hfree w hw hwf, ?_⟩
          rcases stepPos_succ_eq_or A pos q w p₃ with hpm | hpm
          · refine Or.inr (exists_bounded_mode1Dir A p₃ (a + 3) 1 (Or.inl rfl)
              (by simp [hpm, w]) ?_ (Or.inl (by simp [stepPos_zero, w])))
            intro q' hne
            rcases hcover q' with hqe | hqe | hqe
            · rw [hqe, stepPos_succ_of_ne A pos q w hp1ne]; omega
            · rw [hqe, stepPos_succ_of_ne A pos q w hp2ne]; omega
            · exact absurd hqe hne
          · refine Or.inl ⟨by rw [stepPos_succ_of_ne A pos q w hp1ne, h1],
              by rw [stepPos_succ_of_ne A pos q w hp2ne, h2],
              by rw [hpm, h3], by simp [stepPos_zero, w]; omega⟩
        · have hk2 : k = p₂ := by
            have hd := x_diff_le_one_of_isNeighbor (mem_neighbors_iff.mp hw)
            rcases hcover k with hke | hke | hke
            · rw [hke] at hkw; rw [h3eq, h3, ← hkw, h1] at hd; omega
            · exact hke
            · rw [hke] at hkw; rw [h3eq, hkw] at hw
              exact absurd (mem_neighbors_iff.mp hw) (isNeighbor_irrefl w)
          subst hk2
          have hwx : w.1 = a + 1 := by rw [← hkw, h2]
          refine ⟨stepPos A pos q w, hstep, ?_⟩
          rcases stepPos_succ_eq_or A pos q w p₃ with hpm | hpm
          · refine Or.inr (exists_bounded_mode3 hm A a ?_ ?_)
            · intro j
              rcases hcover j with hj | hj | hj
              · exact Or.inl (by rw [hj, stepPos_succ_of_ne A pos q w hp1ne, h1])
              · exact Or.inr (by rw [hj, stepPos_succ_of_ne A pos q w hp2ne, h2])
              · exact Or.inr (by rw [hj, hpm, hwx])
            · rw [stepPos_zero, hwx]; omega
          · refine Or.inl ⟨by rw [stepPos_succ_of_ne A pos q w hp1ne, h1],
              by rw [stepPos_succ_of_ne A pos q w hp2ne, h2],
              by rw [hpm, h3], by rw [stepPos_zero, hwx]; omega⟩
      · by_cases h2eq : pos 0 = pos p₂.succ
        · have hp1ne : pos p₁.succ ≠ pos 0 := by
            intro heq; have := congrArg Prod.fst (heq.trans h2eq); omega
          have hp3ne : pos p₃.succ ≠ pos 0 := by
            intro heq; have := congrArg Prod.fst (heq.trans h2eq); omega
          rcases step_cases A pos q with hstay | hfree | ⟨w, k, hw, hkw, hstep⟩
          · exact ⟨pos, hstay, Or.inl ⟨h1, h2, h3, ha⟩⟩
          · let w : Lattice2 := (a + 1, (pos 0).2 + 1)
            have hw : w ∈ neighbors (pos 0) := by
              have : w = ((pos 0).1, (pos 0).2 + 1) := by simp [w, h2eq, h2]
              rw [this]
              exact flip_mem_neighbors (pos 0)
            have hwf : IsFreeVertex pos w := by
              intro k hk
              rcases hcover k with hke | hke | hke
              · rw [hke] at hk; have := congrArg Prod.fst hk; dsimp only [w] at this; omega
              · rw [hke] at hk
                have := congrArg Prod.snd (h2eq.trans hk)
                exact fin2_add_one_ne (pos 0).2 this.symm
              · rw [hke] at hk; have := congrArg Prod.fst hk; dsimp only [w] at this; omega
            refine ⟨stepPos A pos q w, hfree w hw hwf, Or.inl ⟨?_, ?_, ?_, ?_⟩⟩
            · rw [stepPos_succ_of_ne A pos q w hp1ne, h1]
            · rcases stepPos_succ_eq_or A pos q w p₂ with hp | hp
              · simp [hp, w]
              · rw [hp, h2]
            · rw [stepPos_succ_of_ne A pos q w hp3ne, h3]
            · simp only [stepPos_zero, w]; omega
          · rcases hcover k with hke | hke | hke
            · rw [hke] at hkw
              have hwx : w.1 = a := by rw [← hkw, h1]
              refine ⟨stepPos A pos q w, hstep, ?_⟩
              rcases stepPos_succ_eq_or A pos q w p₂ with hpm | hpm
              · refine Or.inr (exists_bounded_mode2 A p₁ p₂ a (-1) (Or.inr rfl)
                  (Or.inl (by rw [stepPos_succ_of_ne A pos q w hp1ne, h1]))
                  (Or.inl (by rw [hpm, hwx])) ?_ (Or.inl (by rw [stepPos_zero, hwx])) ?_)
                · intro q' hq1 hq2
                  rcases hcover q' with hqe | hqe | hqe
                  · exact absurd hqe hq1
                  · exact absurd hqe hq2
                  · rw [hqe, stepPos_succ_of_ne A pos q w hp3ne]; omega
                · intro _
                  refine Or.inl fun j hj ↦ ?_
                  rcases hcover j with hje | hje | hje
                  · rw [hje, stepPos_succ_of_ne A pos q w hp1ne] at hj
                    have := congrArg Prod.fst hj; omega
                  · rw [hje, hpm] at hj
                    have := congrArg Prod.fst hj; omega
                  · rw [hje, stepPos_succ_of_ne A pos q w hp3ne] at hj
                    have := congrArg Prod.fst hj; omega
              · refine Or.inl ⟨by rw [stepPos_succ_of_ne A pos q w hp1ne, h1],
                  by rw [hpm, h2], by rw [stepPos_succ_of_ne A pos q w hp3ne, h3],
                  by rw [stepPos_zero, hwx]; omega⟩
            · exfalso
              rw [hke] at hkw
              rw [h2eq, hkw] at hw
              exact isNeighbor_irrefl w (mem_neighbors_iff.mp hw)
            · rw [hke] at hkw
              have hwx : w.1 = a + 2 := by rw [← hkw, h3]
              refine ⟨stepPos A pos q w, hstep, ?_⟩
              rcases stepPos_succ_eq_or A pos q w p₂ with hpm | hpm
              · refine Or.inr (exists_bounded_mode2 A p₂ p₃ (a + 2) 1 (Or.inl rfl)
                  (Or.inl (by rw [hpm, hwx]))
                  (Or.inl (by rw [stepPos_succ_of_ne A pos q w hp3ne, h3]))
                  ?_ (Or.inl (by rw [stepPos_zero, hwx])) ?_)
                · intro q' hq2 hq3
                  rcases hcover q' with hqe | hqe | hqe
                  · rw [hqe, stepPos_succ_of_ne A pos q w hp1ne]; omega
                  · exact absurd hqe hq2
                  · exact absurd hqe hq3
                · intro _
                  refine Or.inl fun j hj ↦ ?_
                  rcases hcover j with hje | hje | hje
                  · rw [hje, stepPos_succ_of_ne A pos q w hp1ne] at hj
                    have := congrArg Prod.fst hj; omega
                  · rw [hje, hpm] at hj
                    have := congrArg Prod.fst hj; omega
                  · rw [hje, stepPos_succ_of_ne A pos q w hp3ne] at hj
                    have := congrArg Prod.fst hj; omega
              · refine Or.inl ⟨by rw [stepPos_succ_of_ne A pos q w hp1ne, h1],
                  by rw [hpm, h2], by rw [stepPos_succ_of_ne A pos q w hp3ne, h3],
                  by rw [stepPos_zero, hwx]; omega⟩
        · rcases exists_validStep A pos q with ⟨pos', hstep⟩
          have hfree0 : IsFreeVertex pos (pos 0) := by
            intro k hk
            rcases hcover k with hke | hke | hke
            · rw [hke] at hk; exact h1eq hk.symm
            · rw [hke] at hk; exact h2eq hk.symm
            · rw [hke] at hk; exact h3eq hk.symm
          have hpeb : ∀ k : Fin m, pos' k.succ = pos k.succ := fun k ↦
            (hstep.2 k).2 (fun hmv ↦ hfree0 k hmv.1)
          have := x_diff_le_one_of_validMove hstep.1
          by_cases hin : a - 1 ≤ (pos' 0).1 ∧ (pos' 0).1 ≤ a + 3
          · exact ⟨pos', hstep,
              Or.inl ⟨by rw [hpeb, h1], by rw [hpeb, h2], by rw [hpeb, h3], hin⟩⟩
          · refine ⟨pos', hstep, Or.inr (exists_bounded_of_far_x A fun k ↦ ?_)⟩
            rw [hpeb]
            rcases hcover k with hk | hk | hk <;> rw [hk] <;> omega

/-! ### Free-Walk Reduction and Grounded Dispatch for `m ≤ 3` -/

private lemma exists_bounded_of_grounded {m : ℕ} (hm : 0 < m) (A : Collective.{u} m)
    (hgrounded : ∀ (pos : Config m) (q : A.active.State),
      (∃ k : Fin m, pos 0 = pos k.succ) → ∃ e : Execution A pos q, IsBoundedExec e)
    (pos₀ : Config m) (q₀ : A.active.State) :
    ∃ e : Execution A pos₀ q₀, IsBoundedExec e := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let xs : Finset ℤ := Finset.univ.image (fun k : Fin m ↦ (pos₀ k.succ).1)
  have hxs : xs.Nonempty := Finset.image_nonempty.mpr Finset.univ_nonempty
  let xmin : ℤ := xs.min' hxs
  let xmax : ℤ := xs.max' hxs
  have hbounds : ∀ k : Fin m, xmin ≤ (pos₀ k.succ).1 ∧ (pos₀ k.succ).1 ≤ xmax := fun k ↦
    ⟨Finset.min'_le xs (pos₀ k.succ).1
       (Finset.mem_image_of_mem (fun k : Fin m ↦ (pos₀ k.succ).1) (Finset.mem_univ k)),
     Finset.le_max' xs (pos₀ k.succ).1
       (Finset.mem_image_of_mem (fun k : Fin m ↦ (pos₀ k.succ).1) (Finset.mem_univ k))⟩
  by_cases hhit0 : ∃ k : Fin m, pos₀ 0 = pos₀ k.succ
  · exact hgrounded pos₀ q₀ hhit0
  · by_cases hin0 : xmin - 1 ≤ (pos₀ 0).1 ∧ (pos₀ 0).1 ≤ xmax + 1
    · let Inv : Config m → A.active.State → Prop := fun pos _ ↦
        (∀ k : Fin m, pos k.succ = pos₀ k.succ) ∧
        (∀ k : Fin m, pos 0 ≠ pos k.succ) ∧
        (xmin - 1 ≤ (pos 0).1 ∧ (pos 0).1 ≤ xmax + 1)
      let Esc : Config m → A.active.State → Prop := fun pos q ↦
        ∃ e : Execution A pos q, IsBoundedExec e
      refine exists_bounded_exec_of_inv Inv Esc (max (xmin.natAbs + 1) (xmax.natAbs + 1))
        ?_ ?_ (fun _ _ h ↦ h) ⟨fun _ ↦ rfl, by push Not at hhit0; exact hhit0, hin0⟩
      · intro pos _ ⟨hfix, _, ha⟩ i
        refine Fin.cases ?_ ?_ i
        · omega
        · intro k
          rw [hfix k]
          have := hbounds k
          omega
      · intro pos q ⟨hfix, hne, _⟩
        rcases exists_validStep A pos q with ⟨pos', hstep⟩
        have hpeb : ∀ k : Fin m, pos' k.succ = pos₀ k.succ := fun k ↦ by
          rw [(hstep.2 k).2 (fun hmv ↦ hne k hmv.1.symm), hfix k]
        have := x_diff_le_one_of_validMove hstep.1
        by_cases hhit : ∃ k : Fin m, pos' 0 = pos' k.succ
        · exact ⟨pos', hstep, Or.inr (hgrounded pos' (nextState A pos q) hhit)⟩
        · by_cases hin : xmin - 1 ≤ (pos' 0).1 ∧ (pos' 0).1 ≤ xmax + 1
          · exact ⟨pos', hstep, Or.inl ⟨hpeb, by push Not at hhit; exact hhit, hin⟩⟩
          · refine ⟨pos', hstep, Or.inr (exists_bounded_of_far_x A fun k ↦ ?_)⟩
            rw [hpeb k]
            have := hbounds k
            omega
    · refine exists_bounded_of_far_x A fun k ↦ ?_
      have := hbounds k
      omega

private lemma exists_bounded_m0 (A : Collective.{u} 0) (pos₀ : Config 0) (q₀ : A.active.State) :
    ∃ e : Execution A pos₀ q₀, IsBoundedExec e :=
  exists_bounded_of_far_x A fun k ↦ Fin.elim0 k

private lemma exists_bounded_m1 (A : Collective.{u} 1) (pos₀ : Config 1) (q₀ : A.active.State) :
    ∃ e : Execution A pos₀ q₀, IsBoundedExec e := by
  refine exists_bounded_of_grounded (by omega) A (fun pos q ⟨k, hk⟩ ↦ ?_) pos₀ q₀
  refine exists_bounded_mode1Dir A k (pos k.succ).1 1 (Or.inl rfl) rfl ?_
    (Or.inl (congrArg Prod.fst hk))
  intro q' hne
  exact absurd (Subsingleton.elim q' k) hne

private lemma exists_bounded_m2 (A : Collective.{u} 2) (pos₀ : Config 2) (q₀ : A.active.State) :
    ∃ e : Execution A pos₀ q₀, IsBoundedExec e := by
  refine exists_bounded_of_grounded (by omega) A (fun pos q ⟨k, hk⟩ ↦ ?_) pos₀ q₀
  by_cases hclose : ((pos 1).1 - (pos 2).1).natAbs ≤ 1
  · let a : ℤ := min (pos 1).1 (pos 2).1
    refine exists_bounded_mode3 (by omega) A a ?_ ?_
    · intro j
      fin_cases j
      · change (pos 1).1 = a ∨ (pos 1).1 = a + 1; omega
      · change (pos 2).1 = a ∨ (pos 2).1 = a + 1; omega
    · rw [hk]
      fin_cases k
      · change a - 1 ≤ (pos 1).1 ∧ (pos 1).1 ≤ a + 2; omega
      · change a - 1 ≤ (pos 2).1 ∧ (pos 2).1 ≤ a + 2; omega
  · fin_cases k
    · let s : ℤ := if (pos 1).1 < (pos 2).1 then -1 else 1
      have hs : s = 1 ∨ s = -1 := by simp only [s]; split_ifs <;> simp
      refine exists_bounded_mode1Dir A (0 : Fin 2) (pos 1).1 s hs rfl ?_
        (Or.inl (congrArg Prod.fst hk))
      intro q' hne
      fin_cases q'
      · exact absurd rfl hne
      · change s * ((pos 2).1 - (pos 1).1) ≤ -2
        simp only [s]
        split_ifs <;> omega
    · let s : ℤ := if (pos 2).1 < (pos 1).1 then -1 else 1
      have hs : s = 1 ∨ s = -1 := by simp only [s]; split_ifs <;> simp
      refine exists_bounded_mode1Dir A (1 : Fin 2) (pos 2).1 s hs rfl ?_
        (Or.inl (congrArg Prod.fst hk))
      intro q' hne
      fin_cases q'
      · change s * ((pos 1).1 - (pos 2).1) ≤ -2
        simp only [s]
        split_ifs <;> omega
      · exact absurd rfl hne

private lemma sort_three_fin3 (f : Fin 3 → ℤ) :
    ∃ (p₁ p₂ p₃ : Fin 3),
      (∀ k : Fin 3, k = p₁ ∨ k = p₂ ∨ k = p₃) ∧
      f p₁ ≤ f p₂ ∧ f p₂ ≤ f p₃ := by
  by_cases h01 : f 0 ≤ f 1
  · by_cases h12 : f 1 ≤ f 2
    · exact ⟨0, 1, 2, fun k ↦ by fin_cases k <;> simp, h01, h12⟩
    · by_cases h02 : f 0 ≤ f 2
      · exact ⟨0, 2, 1, fun k ↦ by fin_cases k <;> simp, h02, by omega⟩
      · exact ⟨2, 0, 1, fun k ↦ by fin_cases k <;> simp, by omega, h01⟩
  · by_cases h02 : f 0 ≤ f 2
    · exact ⟨1, 0, 2, fun k ↦ by fin_cases k <;> simp, by omega, h02⟩
    · by_cases h12 : f 1 ≤ f 2
      · exact ⟨1, 2, 0, fun k ↦ by fin_cases k <;> simp, h12, by omega⟩
      · exact ⟨2, 1, 0, fun k ↦ by fin_cases k <;> simp, by omega, by omega⟩

private lemma exists_bounded_m3 (A : Collective.{u} 3) (pos₀ : Config 3) (q₀ : A.active.State) :
    ∃ e : Execution A pos₀ q₀, IsBoundedExec e := by
  refine exists_bounded_of_grounded (by omega) A (fun pos q ⟨k, hk⟩ ↦ ?_) pos₀ q₀
  obtain ⟨p₁, p₂, p₃, hcov, h12, h23⟩ := sort_three_fin3 (fun j : Fin 3 ↦ (pos j.succ).1)
  set x₁ : ℤ := (pos p₁.succ).1
  set x₂ : ℤ := (pos p₂.succ).1
  set x₃ : ℤ := (pos p₃.succ).1
  have hkx : x₁ ≤ (pos 0).1 ∧ (pos 0).1 ≤ x₃ := by
    rw [hk]
    rcases hcov k with hke | hke | hke <;> rw [hke] <;> omega
  by_cases hspan : x₃ - x₁ ≤ 1
  · refine exists_bounded_mode3 (by omega) A x₁ ?_ (by omega)
    intro j
    rcases hcov j with hj | hj | hj <;> rw [hj] <;> omega
  · by_cases hleft : x₂ - x₁ ≤ 1
    · by_cases hright : x₃ - x₂ ≥ 2
      · by_cases hk3 : pos 0 = pos p₃.succ
        · refine exists_bounded_mode1Dir A p₃ x₃ 1 (Or.inl rfl) rfl ?_
            (Or.inl (congrArg Prod.fst hk3))
          intro q' hne
          rcases hcov q' with hqe | hqe | hqe
          · rw [hqe]; omega
          · rw [hqe]; omega
          · exact absurd hqe hne
        · have hother : ∀ q' : Fin 3, q' ≠ p₁ → q' ≠ p₂ →
              (-1 : ℤ) * ((pos q'.succ).1 - x₂) ≤ -2 := by
            intro q' hq1 hq2
            rcases hcov q' with hqe | hqe | hqe
            · exact absurd hqe hq1
            · exact absurd hqe hq2
            · rw [hqe]; omega
          refine exists_bounded_mode2 A p₁ p₂ x₂ (-1) (Or.inr rfl)
            (by omega) (Or.inl rfl) hother ?_
            (nonForbidden_of_occ (Or.inr rfl) hother ⟨k, hk.symm⟩)
          rcases hcov k with hke | hke | hke
          · rw [hk, hke]; omega
          · rw [hk, hke]; exact Or.inl rfl
          · rw [hke] at hk; exact absurd hk hk3
      · refine exists_bounded_modeThreeCols (by omega) A p₁ p₂ p₃ hcov x₁ rfl
          (by omega) (by omega) (by omega)
    · by_cases hright : x₃ - x₂ ≤ 1
      · by_cases hk1 : pos 0 = pos p₁.succ
        · refine exists_bounded_mode1Dir A p₁ x₁ (-1) (Or.inr rfl) rfl ?_
            (Or.inl (congrArg Prod.fst hk1))
          intro q' hne
          rcases hcov q' with hqe | hqe | hqe
          · exact absurd hqe hne
          · rw [hqe]; omega
          · rw [hqe]; omega
        · have hother : ∀ q' : Fin 3, q' ≠ p₂ → q' ≠ p₃ →
              (1 : ℤ) * ((pos q'.succ).1 - x₂) ≤ -2 := by
            intro q' hq2 hq3
            rcases hcov q' with hqe | hqe | hqe
            · rw [hqe]; omega
            · exact absurd hqe hq2
            · exact absurd hqe hq3
          refine exists_bounded_mode2 A p₂ p₃ x₂ 1 (Or.inl rfl)
            (Or.inl rfl) (by omega) hother ?_
            (nonForbidden_of_occ (Or.inl rfl) hother ⟨k, hk.symm⟩)
          rcases hcov k with hke | hke | hke
          · rw [hke] at hk; exact absurd hk hk1
          · rw [hk, hke]; exact Or.inl rfl
          · rw [hk, hke]; omega
      · by_cases hk1 : pos 0 = pos p₁.succ
        · refine exists_bounded_mode1Dir A p₁ x₁ (-1) (Or.inr rfl) rfl ?_
            (Or.inl (congrArg Prod.fst hk1))
          intro q' hne
          rcases hcov q' with hqe | hqe | hqe
          · exact absurd hqe hne
          · rw [hqe]; omega
          · rw [hqe]; omega
        · by_cases hk3 : pos 0 = pos p₃.succ
          · refine exists_bounded_mode1Dir A p₃ x₃ 1 (Or.inl rfl) rfl ?_
              (Or.inl (congrArg Prod.fst hk3))
            intro q' hne
            rcases hcov q' with hqe | hqe | hqe
            · rw [hqe]; omega
            · rw [hqe]; omega
            · exact absurd hqe hne
          · exact exists_bounded_modeMiddleSep A p₁ p₂ p₃ hcov x₁ x₂ x₃ (by omega) (by omega)
              rfl rfl rfl (by omega) hk1 hk3

/-! ### Main Impossibility Results (`main.tex:170-178`) -/

/-- Every compassless collective of type `(1, m)` with `m ≤ 3` and every initial configuration
admits a valid execution whose member horizontal coordinates remain bounded for all time. -/
theorem exists_bounded_execution_of_le_three {m : ℕ} (hm : m ≤ 3) (A : Collective.{u} m)
    (initPos : Config m) :
    ∃ e : Execution A initPos, IsBoundedExec e := by
  match m with
  | 0 => exact exists_bounded_m0 A initPos A.active.init
  | 1 => exact exists_bounded_m1 A initPos A.active.init
  | 2 => exact exists_bounded_m2 A initPos A.active.init
  | 3 => exact exists_bounded_m3 A initPos A.active.init
  | n + 4 => omega

/-- **Theorem 1(1)** (`main.tex:173`): the movement of a collective of a single compassless
automaton on `Lattice2` is not directed. -/
theorem theorem_one_part1 (A : Collective.{u} 0) (initPos : Config 0) :
    ¬ IsDirectedCollective A initPos := by
  intro hdir
  rcases exists_bounded_execution_of_le_three (by omega) A initPos with ⟨e, hb⟩
  exact not_isDirectedExec_of_isBoundedExec hb (hdir e)

/-- **Theorem 1(2)** (`main.tex:174`): the movement of a collective of one compassless automaton
and one pebble on `Lattice2` is not directed. -/
theorem theorem_one_part2 (A : Collective.{u} 1) (initPos : Config 1) :
    ¬ IsDirectedCollective A initPos := by
  intro hdir
  rcases exists_bounded_execution_of_le_three (by omega) A initPos with ⟨e, hb⟩
  exact not_isDirectedExec_of_isBoundedExec hb (hdir e)

/-- **Theorem 1(3)** (`main.tex:175`): the movement of a collective of one compassless automaton
and two pebbles on `Lattice2` is not directed. -/
theorem theorem_one_part3 (A : Collective.{u} 2) (initPos : Config 2) :
    ¬ IsDirectedCollective A initPos := by
  intro hdir
  rcases exists_bounded_execution_of_le_three (by omega) A initPos with ⟨e, hb⟩
  exact not_isDirectedExec_of_isBoundedExec hb (hdir e)

/-- **Theorem 1(4)** (`main.tex:176`): the movement of a collective of one compassless automaton
and three pebbles on `Lattice2` is not directed. -/
theorem theorem_one_part4 (A : Collective.{u} 3) (initPos : Config 3) :
    ¬ IsDirectedCollective A initPos := by
  intro hdir
  rcases exists_bounded_execution_of_le_three (by omega) A initPos with ⟨e, hb⟩
  exact not_isDirectedExec_of_isBoundedExec hb (hdir e)

/-- **Theorem 1** (`main.tex:170-178`): no compassless collective of type `(1, m)` with `m ≤ 3`
(a single automaton, or one automaton with one, two, or three pebbles) performs directed movement
on the square lattice of width `2`. -/
theorem theorem_one {m : ℕ} (hm : m ≤ 3) (A : Collective.{u} m) (initPos : Config m) :
    ¬ IsDirectedCollective A initPos := by
  intro hdir
  rcases exists_bounded_execution_of_le_three hm A initPos with ⟨e, hb⟩
  exact not_isDirectedExec_of_isBoundedExec hb (hdir e)

/-- Any collective admitting a proper nonempty isolated sub-collective does not perform directed
movement (`main.tex:185, 194, 216`). -/
theorem not_isDirectedCollective_of_proper_isolated {m : ℕ} (A : Collective.{u} m)
    (initPos : Config m) {S : Finset (Fin (m + 1))} (hne : S.Nonempty) (hproper : S ≠ Finset.univ)
    (hiso : IsIsolatedSubcollective A initPos S) :
    ¬ IsDirectedCollective A initPos := by
  have haux : ∀ T : Finset (Fin (m + 1)), (0 : Fin (m + 1)) ∈ T → T ≠ Finset.univ →
      IsIsolatedSubcollective A initPos T → ¬ IsDirectedCollective A initPos := by
    intro T h0T hTne ⟨e, he⟩ hdir
    have hex : ∃ j : Fin (m + 1), j ∉ T := by
      by_contra hall
      push Not at hall
      exact hTne (Finset.eq_univ_iff_forall.mpr hall)
    rcases hex with ⟨j, hjT⟩
    have hfix : ∀ t : ℕ, e.pos t j = initPos j := by
      refine Fin.cases (fun hj0 ↦ absurd h0T hj0) (fun k hkT ↦ ?_) j hjT
      intro t
      induction t with
      | zero => rw [e.pos_zero]
      | succ t ih =>
        have hneq : e.pos t 0 ≠ e.pos t k.succ := (he t 0 k.succ h0T hkT).1
        have hnot : ¬ pebbleMoves A (e.pos t) (e.state t) k :=
          fun hm ↦ hneq hm.1.symm
        rw [((e.step_valid t).2 k).2 hnot, ih]
    rcases hdir e with ⟨c₁, _, _, _, hdiam, _⟩
    have hbd : IsBoundedExec e := by
      refine ⟨(initPos j).1.natAbs + c₁, fun t i ↦ ?_⟩
      have hi := (diameter_le_iff.mp (hdiam t) i j).1
      rw [hfix t] at hi
      omega
    exact not_isDirectedExec_of_isBoundedExec hbd (hdir e)
  by_cases h0 : (0 : Fin (m + 1)) ∈ S
  · exact haux S h0 hproper hiso
  · refine haux Sᶜ (Finset.mem_compl.mpr h0) ?_ (isIsolatedSubcollective_compl A initPos S hiso)
    intro hcompl
    rcases hne with ⟨j, hj⟩
    have : j ∈ Sᶜ := hcompl.symm ▸ Finset.mem_univ j
    exact (Finset.mem_compl.mp this) hj

/-- Any collective containing an isolated sub-collective consisting of `A₁` and at most three
pebbles (`|S| ≤ 4`) does not perform directed movement (`main.tex:185, 194, 216`). -/
theorem not_isDirectedCollective_of_isolated_card_le_four {m : ℕ} (A : Collective.{u} m)
    (initPos : Config m) {S : Finset (Fin (m + 1))} (h0 : (0 : Fin (m + 1)) ∈ S)
    (hcard : S.card ≤ 4) (hiso : IsIsolatedSubcollective A initPos S) :
    ¬ IsDirectedCollective A initPos := by
  by_cases huniv : S = Finset.univ
  · have hm : m ≤ 3 := by
      rw [huniv, Finset.card_univ, Fintype.card_fin] at hcard
      omega
    exact theorem_one hm A initPos
  · exact not_isDirectedCollective_of_proper_isolated A initPos ⟨0, h0⟩ huniv hiso

/-- Non-vacuity witness: for every `m : ℕ`, there exists a valid type `(1, m)` collective
(where `A₁` moves to a free neighbor and pebbles remain stationary). -/
theorem collective_nonempty (m : ℕ) : Nonempty (Collective.{0} m) := by
  have hfin : Finite Unit :=
    Finite.intro ⟨fun _ ↦ (0 : Fin 1), fun _ ↦ (), fun _ ↦ rfl, fun i ↦ (Fin.eq_zero i).symm⟩
  let act : Automaton.{0} m :=
    { State := Unit
      finiteState := hfin
      init := ()
      transition := fun _ _ ↦ ()
      output := fun _ _ ↦ .move ∅ }
  let peb : Fin m → Automaton.{0} m := fun _ ↦
    { State := Unit
      finiteState := hfin
      init := ()
      transition := fun _ _ ↦ ()
      output := fun _ _ ↦ .stay }
  exact ⟨⟨act, peb, fun _ ↦ inferInstance, fun _ _ ↦ Or.inl rfl⟩⟩

end Papers.arxiv_2309_00292
