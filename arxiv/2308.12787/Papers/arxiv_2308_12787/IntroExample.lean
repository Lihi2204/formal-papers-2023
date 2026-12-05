/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marine Cases-Thomas, "On a question of Matt Baker regarding the dollar game", arXiv:2308.12787
(staged source 2023-08-24), https://arxiv.org/abs/2308.12787. Original paper copyright (c) 2023
the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Combinatorics.ChipFiring.Basic
public import PaperLib.Combinatorics.ChipFiring.LeastAction

import Mathlib.Tactic.FinCases

/-!
# Introduction Example: Borrowing Binge ($M_0 = 4$) vs Optimal Move ($M_{\min} = 1$)

This module formalizes the 6-vertex introductory example from Section 1 of Marine Cases-Thomas,
*On a question of Matt Baker regarding the dollar game* (`arXiv:2308.12787`, `Main.tex`
lines 39--163):

* `Papers.arxiv_2308_12787.introGraph`: the connected 6-vertex simple graph on `Fin 6` with edges
  `{0,1}, {0,2}, {0,3}, {0,4}, {1,2}, {1,5}, {2,3}, {3,5}, {4,5}`.
* `Papers.arxiv_2308_12787.introDivisor`: the initial divisor `![-1, 0, 2, 0, 2, 3]`.
* `Papers.arxiv_2308_12787.introBingeSeq_isBorrowingBinge`: the 4-move borrowing binge sequence
  `[0, 3, 1, 2]` reaches the effective divisor `![0, 1, 2, 1, 1, 1]` ($M_0 = 4$).
* `Papers.arxiv_2308_12787.introOpt_effective` and
  `Papers.arxiv_2308_12787.introDivisor_minEffectiveDist_eq_one`: a single lending move at vertex
  `4` reaches the effective divisor `![0, 0, 2, 0, 0, 4]`, giving $M_{\min} = 1$.

## Main declarations

* `Papers.arxiv_2308_12787.introGraph`, `Papers.arxiv_2308_12787.introGraph_connected`.
* `Papers.arxiv_2308_12787.introDivisor`, `Papers.arxiv_2308_12787.introBingeSeq`,
  `Papers.arxiv_2308_12787.introBingeSeq_isBorrowingBinge`,
  `Papers.arxiv_2308_12787.introBingeSeq_target`,
  `Papers.arxiv_2308_12787.introBingeSeq_length`.
* `Papers.arxiv_2308_12787.introOpt_effective`,
  `Papers.arxiv_2308_12787.introDivisor_minEffectiveDist_eq_one`.

## Source correspondence

Corresponds to `Main.tex`, Section 1 diagram (lines 39--163).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_12787

open Finset SimpleGraph

/-- Adjacency predicate for the 6-vertex dollar-game graph (`0`-indexed corresponding to
`v11..v16`). -/
def introAdj (i j : Fin 6) : Bool :=
  (i = 0 ∧ j ∈ ({1, 2, 3, 4} : List (Fin 6))) ||
  (i = 1 ∧ j ∈ ({0, 2, 5} : List (Fin 6))) ||
  (i = 2 ∧ j ∈ ({0, 1, 3} : List (Fin 6))) ||
  (i = 3 ∧ j ∈ ({0, 2, 5} : List (Fin 6))) ||
  (i = 4 ∧ j ∈ ({0, 5} : List (Fin 6))) ||
  (i = 5 ∧ j ∈ ({1, 3, 4} : List (Fin 6)))

/-- The 6-vertex connected simple graph for the dollar-game example. -/
def introGraph : SimpleGraph (Fin 6) where
  Adj i j := introAdj i j = true
  symm := ⟨fun i j h ↦ by revert i j h; decide⟩
  loopless := ⟨fun i h ↦ by revert i h; decide⟩

/-- Definitional characterization of adjacency in `Papers.arxiv_2308_12787.introGraph`. -/
@[simp]
theorem introGraph_adj (i j : Fin 6) : introGraph.Adj i j ↔ introAdj i j = true := Iff.rfl

instance : DecidableRel introGraph.Adj :=
  fun i j ↦ inferInstanceAs (Decidable (introAdj i j = true))

private lemma introGraph_reachable_zero (w : Fin 6) : introGraph.Reachable 0 w := by
  fin_cases w
  · exact Reachable.refl 0
  · exact Adj.reachable (by decide)
  · exact Adj.reachable (by decide)
  · exact Adj.reachable (by decide)
  · exact Adj.reachable (by decide)
  · exact (Adj.reachable (by decide : introGraph.Adj 0 1)).trans
      (Adj.reachable (by decide : introGraph.Adj 1 5))

/-- `Papers.arxiv_2308_12787.introGraph` is connected. -/
theorem introGraph_connected : introGraph.Connected :=
  { preconnected := fun u v ↦ (introGraph_reachable_zero u).symm.trans (introGraph_reachable_zero v)
    nonempty := ⟨0⟩ }

/-- The initial divisor `![-1, 0, 2, 0, 2, 3]` on the 6-vertex dollar-game graph. -/
def introDivisor : Fin 6 → ℤ := ![-1, 0, 2, 0, 2, 3]

/-- Definitional equation for `Papers.arxiv_2308_12787.introDivisor`. -/
theorem introDivisor_def : introDivisor = ![-1, 0, 2, 0, 2, 3] := rfl

/-- The 4-step borrowing binge sequence `[0, 3, 1, 2]` (`v11 -> v24 -> v32 -> v43`). -/
def introBingeSeq : List (Fin 6) := [0, 3, 1, 2]

/-- Definitional equation for `Papers.arxiv_2308_12787.introBingeSeq`. -/
theorem introBingeSeq_def : introBingeSeq = [0, 3, 1, 2] := rfl

/-- The borrowing binge sequence has length `M₀ = 4`. -/
theorem introBingeSeq_length : introBingeSeq.length = 4 := rfl

private lemma introGraph_step0 :
    introGraph.chipFire introDivisor (-Pi.single 0 1) = ![3, -1, 1, -1, 1, 3] := by
  ext i
  rw [introGraph.chipFire_neg_single_apply]
  fin_cases i <;> decide

private lemma introGraph_step1 :
    introGraph.chipFire ![3, -1, 1, -1, 1, 3] (-Pi.single 3 1) = ![2, -1, 0, 2, 1, 2] := by
  ext i
  rw [introGraph.chipFire_neg_single_apply]
  fin_cases i <;> decide

private lemma introGraph_step2 :
    introGraph.chipFire ![2, -1, 0, 2, 1, 2] (-Pi.single 1 1) = ![1, 2, -1, 2, 1, 1] := by
  ext i
  rw [introGraph.chipFire_neg_single_apply]
  fin_cases i <;> decide

private lemma introGraph_step3 :
    introGraph.chipFire ![1, 2, -1, 2, 1, 1] (-Pi.single 2 1) = ![0, 1, 2, 1, 1, 1] := by
  ext i
  rw [introGraph.chipFire_neg_single_apply]
  fin_cases i <;> decide

/-- Executing `introBingeSeq` on `introDivisor` reaches `![0, 1, 2, 1, 1, 1]`. -/
theorem introBingeSeq_target :
    introGraph.chipFire introDivisor (-firingVector introBingeSeq) = ![0, 1, 2, 1, 1, 1] := by
  rw [introBingeSeq_def, firingVector_cons, neg_add, ← introGraph.chipFire_chipFire,
    introGraph_step0, firingVector_cons, neg_add, ← introGraph.chipFire_chipFire,
    introGraph_step1, firingVector_cons, neg_add, ← introGraph.chipFire_chipFire,
    introGraph_step2, firingVector_cons, neg_add, ← introGraph.chipFire_chipFire,
    introGraph_step3, firingVector_nil, neg_zero, introGraph.chipFire_zero]

/-- `introBingeSeq` is a valid borrowing binge sequence for `introDivisor` on `introGraph`. -/
theorem introBingeSeq_isBorrowingBinge :
    introGraph.IsBorrowingBingeSeq introDivisor introBingeSeq := by
  rw [introGraph.isBorrowingBingeSeq_iff, introBingeSeq_def,
    introGraph.isLegalBorrowingSeq_cons, introGraph_step0,
    introGraph.isLegalBorrowingSeq_cons, introGraph_step1,
    introGraph.isLegalBorrowingSeq_cons, introGraph_step2,
    introGraph.isLegalBorrowingSeq_cons, introGraph_step3]
  refine ⟨⟨by decide, ⟨by decide, ⟨by decide, ⟨by decide, introGraph.isLegalBorrowingSeq_nil _⟩⟩⟩⟩,
    ?_⟩
  rw [← introBingeSeq_def, introBingeSeq_target, isEffectiveDivisor_iff]
  intro i
  fin_cases i <;> decide

/-- Lending once at vertex `4` (`v15`) reaches the effective divisor `![0, 0, 2, 0, 0, 4]`. -/
theorem introOpt_effective :
    introGraph.chipFire introDivisor (Pi.single 4 1) = ![0, 0, 2, 0, 0, 4] ∧
      IsEffectiveDivisor ![0, 0, 2, 0, 0, 4] := by
  have hcf : introGraph.chipFire introDivisor (Pi.single 4 1) = ![0, 0, 2, 0, 0, 4] := by
    ext i
    rw [introGraph.chipFire_single_apply]
    fin_cases i <;> decide
  refine ⟨hcf, fun i ↦ ?_⟩
  fin_cases i <;> decide

/-- The minimum number of moves to reach an effective divisor from `introDivisor` is `M_min = 1`.
-/
theorem introDivisor_minEffectiveDist_eq_one :
    introGraph.minEffectiveDist introDivisor = 1 := by
  obtain ⟨hopt_cf, hopt_eff⟩ := introOpt_effective
  apply le_antisymm
  · have hmem : introGraph.divisorDist introDivisor ![0, 0, 2, 0, 0, 4] ∈
        {m : ℕ | ∃ E : Fin 6 → ℤ, introGraph.DivisorEquiv introDivisor E ∧
          IsEffectiveDivisor E ∧ introGraph.divisorDist introDivisor E = m} :=
      ⟨![0, 0, 2, 0, 0, 4], ⟨Pi.single 4 1, hopt_cf⟩, hopt_eff, rfl⟩
    exact (Nat.sInf_le hmem).trans ((introGraph.divisorDist_le_firingNorm hopt_cf).trans (by simp))
  · apply introGraph.le_minEffectiveDist_of_exists
      ⟨![0, 0, 2, 0, 0, 4], ⟨Pi.single 4 1, hopt_cf⟩, hopt_eff⟩
    intro E ⟨v, hv⟩ hE
    refine ((introGraph.divisorEquiv_iff introDivisor E).mpr ⟨v, hv⟩).le_divisorDist_iff.mpr ?_
    intro w hw
    by_contra! hlt
    have hw0 : firingNorm w = 0 := by omega
    rw [firingNorm_eq_zero_iff] at hw0
    subst hw0
    rw [introGraph.chipFire_zero] at hw
    have h0 := hE 0
    rw [← hw] at h0
    simp [introDivisor] at h0

end Papers.arxiv_2308_12787
