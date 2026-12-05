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
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
public import Papers.arxiv_2311_06206.Advancement
public import Papers.arxiv_2311_06206.Helpful
public import Papers.arxiv_2311_06206.IndepHelpfulNC
public import Papers.arxiv_2311_06206.Lattice
public import Papers.arxiv_2311_06206.NCAdvancement
public import Papers.arxiv_2311_06206.NCCircuits
public import Papers.arxiv_2311_06206.RejectionNC

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeOptionPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives

/-!
# Non-Degenerate Joint Non-Vacuity Witnesses for Complexity Families

This module constructs concrete, non-degenerate inhabitants (on the 2-chain Boolean lattice
`ChainPoset.boolLattice 2` with a unique interior target ideal `{0} ∉ {⊥, ⊤}` and both detectable
and undetectable inputs) for all five complexity-class / parallel-algorithm family structures
introduced across Sections 4–7 of `arXiv:2311.06206`:

* `witnessPolyTimeHelpfulFamily : PolyTimeHelpfulFamily Bool encBool` (`Helpful.lean`, Theorem 2)
* `witnessPolyTimeAdvancementFamily : PolyTimeAdvancementFamily Bool encBool`
  (`Advancement.lean`, Theorem 7)
* `witnessNCIndepHelpfulFamily : NCIndepHelpfulFamily` (`IndepHelpfulNC.lean`, Theorem 4)
* `witnessNCAntimonotoneFamily : NCAntimonotoneFamily` (and `NCAdvancementFamily` via
  `.toNCAdvancementFamily`, `NCAdvancement.lean`, Theorem 9)
* `witnessEfficientRejectionFamily : EfficientRejectionFamily`
  (`RejectionNC.lean`, Algorithm 6)

Together with `witnesses_nondegenerate`, these theorems establish that every complexity-class
bundle in the formalization is jointly satisfiable on non-trivial intended-domain problems whose
decision languages are neither empty nor universal.
-/

public section

namespace Papers.arxiv_2311_06206

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM

/-! ## Shared 2-Chain Boolean Lattice Geometry (`⊥ < {0}, {1} < ⊤`) -/

/-- Interior target ideal `{0}` in `ChainPoset.boolLattice 2` (`coord = [1, 0]`, strictly between
`⊥` and `⊤`). -/
noncomputable def witnessTarget : (ChainPoset.boolLattice 2).Ideal :=
  (ChainPoset.boolLatticeEquivFinset 2).symm {0}

/-- Complementary interior ideal `{1}` in `ChainPoset.boolLattice 2` (`coord = [0, 1]`). -/
noncomputable def witnessOther : (ChainPoset.boolLattice 2).Ideal :=
  (ChainPoset.boolLatticeEquivFinset 2).symm {1}

private theorem chainLen_bool2 (i : Fin 2) : (ChainPoset.boolLattice 2).chainLen i = 1 :=
  ChainPoset.productChains_chainLen _ i

private theorem coord_top_bool2 (i : Fin 2) : (ChainPoset.boolLattice 2).coord ⊤ i = 1 := by
  rw [(ChainPoset.boolLattice 2).coord_top, chainLen_bool2]

private theorem coord_witnessTarget :
    (ChainPoset.boolLattice 2).coord witnessTarget 0 = 1 ∧
    (ChainPoset.boolLattice 2).coord witnessTarget 1 = 0 := by
  have h0 : (ChainPoset.boolLattice 2).coord witnessTarget 0 = 1 := by
    rw [← ChainPoset.mem_boolLatticeEquivFinset_iff]
    unfold witnessTarget
    rw [OrderIso.apply_symm_apply]
    simp
  have h1 : (ChainPoset.boolLattice 2).coord witnessTarget 1 = 0 := by
    have hnot : (1 : Fin 2) ∉ ChainPoset.boolLatticeEquivFinset 2 witnessTarget := by
      unfold witnessTarget
      rw [OrderIso.apply_symm_apply]
      decide
    rw [ChainPoset.mem_boolLatticeEquivFinset_iff] at hnot
    have hle := (ChainPoset.boolLattice 2).coord_le_chainLen witnessTarget 1
    rw [chainLen_bool2] at hle
    omega
  exact ⟨h0, h1⟩

private theorem coord_witnessOther :
    (ChainPoset.boolLattice 2).coord witnessOther 0 = 0 ∧
    (ChainPoset.boolLattice 2).coord witnessOther 1 = 1 := by
  have h1 : (ChainPoset.boolLattice 2).coord witnessOther 1 = 1 := by
    rw [← ChainPoset.mem_boolLatticeEquivFinset_iff]
    unfold witnessOther
    rw [OrderIso.apply_symm_apply]
    simp
  have h0 : (ChainPoset.boolLattice 2).coord witnessOther 0 = 0 := by
    have hnot : (0 : Fin 2) ∉ ChainPoset.boolLatticeEquivFinset 2 witnessOther := by
      unfold witnessOther
      rw [OrderIso.apply_symm_apply]
      decide
    rw [ChainPoset.mem_boolLatticeEquivFinset_iff] at hnot
    have hle := (ChainPoset.boolLattice 2).coord_le_chainLen witnessOther 0
    rw [chainLen_bool2] at hle
    omega
  exact ⟨h0, h1⟩

private theorem boolLattice2_cases (G : (ChainPoset.boolLattice 2).Ideal) :
    G = ⊥ ∨ G = witnessTarget ∨ G = witnessOther ∨ G = ⊤ := by
  have hle0 := (ChainPoset.boolLattice 2).coord_le_chainLen G 0
  have hle1 := (ChainPoset.boolLattice 2).coord_le_chainLen G 1
  rw [chainLen_bool2] at hle0 hle1
  have h0 : (ChainPoset.boolLattice 2).coord G 0 = 0 ∨
      (ChainPoset.boolLattice 2).coord G 0 = 1 := by omega
  have h1 : (ChainPoset.boolLattice 2).coord G 1 = 0 ∨
      (ChainPoset.boolLattice 2).coord G 1 = 1 := by omega
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · left
    exact (ChainPoset.boolLattice 2).ext_coord fun i => by
      fin_cases i
      · exact h0.trans ((ChainPoset.boolLattice 2).coord_bot 0).symm
      · exact h1.trans ((ChainPoset.boolLattice 2).coord_bot 1).symm
  · right; right; left
    exact (ChainPoset.boolLattice 2).ext_coord fun i => by
      fin_cases i
      · exact h0.trans coord_witnessOther.1.symm
      · exact h1.trans coord_witnessOther.2.symm
  · right; left
    exact (ChainPoset.boolLattice 2).ext_coord fun i => by
      fin_cases i
      · exact h0.trans coord_witnessTarget.1.symm
      · exact h1.trans coord_witnessTarget.2.symm
  · right; right; right
    exact (ChainPoset.boolLattice 2).ext_coord fun i => by
      fin_cases i
      · exact h0.trans (coord_top_bool2 0).symm
      · exact h1.trans (coord_top_bool2 1).symm

private theorem list_ofFn_bool2 (G : (ChainPoset.boolLattice 2).Ideal) :
    (List.ofFn fun i : Fin 2 => (ChainPoset.boolLattice 2).coord G i) =
      [(ChainPoset.boolLattice 2).coord G 0, (ChainPoset.boolLattice 2).coord G 1] := by
  simp [List.ofFn_succ]

private theorem witnessTarget_ne_bot : witnessTarget ≠ (⊥ : (ChainPoset.boolLattice 2).Ideal) := by
  intro h
  have := congrArg (fun X => (ChainPoset.boolLattice 2).coord X 0) h
  rw [coord_witnessTarget.1, (ChainPoset.boolLattice 2).coord_bot] at this
  omega

private theorem witnessTarget_ne_top : witnessTarget ≠ (⊤ : (ChainPoset.boolLattice 2).Ideal) := by
  intro h
  have := congrArg (fun X => (ChainPoset.boolLattice 2).coord X 1) h
  rw [coord_witnessTarget.2, coord_top_bool2] at this
  omega

private theorem witnessOther_ne_bot : witnessOther ≠ (⊥ : (ChainPoset.boolLattice 2).Ideal) := by
  intro h
  have := congrArg (fun X => (ChainPoset.boolLattice 2).coord X 1) h
  rw [coord_witnessOther.2, (ChainPoset.boolLattice 2).coord_bot] at this
  omega

private theorem witnessOther_ne_top : witnessOther ≠ (⊤ : (ChainPoset.boolLattice 2).Ideal) := by
  intro h
  have := congrArg (fun X => (ChainPoset.boolLattice 2).coord X 0) h
  rw [coord_witnessOther.1, coord_top_bool2] at this
  omega

private theorem witnessOther_ne_target : witnessOther ≠ witnessTarget := by
  intro h
  have := congrArg (fun X => (ChainPoset.boolLattice 2).coord X 0) h
  rw [coord_witnessOther.1, coord_witnessTarget.1] at this
  omega

private theorem bot_ne_top_bool2 :
    (⊥ : (ChainPoset.boolLattice 2).Ideal) ≠ (⊤ : (ChainPoset.boolLattice 2).Ideal) := by
  intro h
  have := congrArg (fun X => (ChainPoset.boolLattice 2).coord X 0) h
  rw [(ChainPoset.boolLattice 2).coord_bot, coord_top_bool2] at this
  omega

private theorem posetCard_bool2 : (ChainPoset.boolLattice 2).posetCard = 2 := by
  rw [← (ChainPoset.boolLattice 2).sum_chainLen_eq_posetCard]
  simp [chainLen_bool2]

private theorem advanceSet_bool2_coord (G : (ChainPoset.boolLattice 2).Ideal)
    (J : Finset (Fin 2))
    (hJ : ∀ i ∈ J, (ChainPoset.boolLattice 2).coord G i < (ChainPoset.boolLattice 2).chainLen i)
    (i : Fin 2) :
    (ChainPoset.boolLattice 2).coord ((ChainPoset.boolLattice 2).advanceSet G J hJ) i =
      if i ∈ J then 1 else (ChainPoset.boolLattice 2).coord G i := by
  classical
  split_ifs with hi
  · have hle := (ChainPoset.boolLattice 2).coord_le_chainLen
      ((ChainPoset.boolLattice 2).advanceSet G J hJ) i
    have hnext : (ChainPoset.boolLattice 2).nextElem G i (hJ i hi) ∈
        (ChainPoset.boolLattice 2).advanceSet G J hJ :=
      ((ChainPoset.boolLattice 2).mem_advanceSet_iff hJ).2 (Or.inr ⟨i, hi, le_rfl⟩)
    have hpos : 0 < (ChainPoset.boolLattice 2).coord
        ((ChainPoset.boolLattice 2).advanceSet G J hJ) i := by
      rw [(ChainPoset.boolLattice 2).coord_eq_card_filter, Finset.card_pos]
      exact ⟨_, Finset.mem_filter.2 ⟨(ChainPoset.boolLattice 2).mem_toFinset.2 hnext,
        (ChainPoset.boolLattice 2).nextElem_chain _⟩⟩
    rw [chainLen_bool2] at hle
    omega
  · rw [(ChainPoset.boolLattice 2).coord_eq_card_filter,
      (ChainPoset.boolLattice 2).coord_eq_card_filter]
    congr 1
    ext x
    simp only [Finset.mem_filter, ChainPoset.mem_toFinset, ChainPoset.mem_advanceSet_iff]
    constructor
    · rintro ⟨hx | ⟨j, hj, hle⟩, hcx⟩
      · exact ⟨hx, hcx⟩
      · have hjeq : j = i :=
          ((ChainPoset.boolLattice 2).nextElem_chain (hJ j hj)).symm.trans (hle.1.symm.trans hcx)
        exact absurd (hjeq ▸ hj) hi
    · rintro ⟨hx, hcx⟩
      exact ⟨Or.inl hx, hcx⟩

/-! ## Witness 1: `PolyTimeHelpfulFamily Bool encBool` (`Helpful.lean`) -/

/-- Non-degenerate inhabitant of `PolyTimeHelpfulFamily Bool encBool` on `boolLattice 2`, deciding
`{true}` (detectable at `true` via interior ideal `witnessTarget`, undetectable at `false`). -/
noncomputable def witnessPolyTimeHelpfulFamily : PolyTimeHelpfulFamily Bool encBool where
  numChains _ := 2
  poset _ := ChainPoset.boolLattice 2
  pred b G := b = true ∧ G = witnessTarget
  isEquilevel _ _ _ h1 h2 := by rw [h1.2, h2.2]
  initState _ := [0, 0]
  initState_polyTime := ComputableInPolyTime.const [0, 0]
  initState_eq _ := by
    rw [list_ofFn_bool2, (ChainPoset.boolLattice 2).coord_bot,
      (ChainPoset.boolLattice 2).coord_bot]
  predCheck p := p.1 && (p.2 == [1, 0])
  predCheck_polyTime := ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.fst encBool (encList encNat))
    (ComputableInPolyTime.beq (ComputableInPolyTime.snd encBool (encList encNat))
      (ComputableInPolyTime.const [1, 0]))
  predCheck_eq b G := by
    rw [list_ofFn_bool2]
    rcases boolLattice2_cases G with rfl | rfl | rfl | rfl
    · simp [(ChainPoset.boolLattice 2).coord_bot, witnessTarget_ne_bot.symm]
    · simp [coord_witnessTarget.1, coord_witnessTarget.2]
    · simp [coord_witnessOther.1, coord_witnessOther.2, witnessOther_ne_target]
    · simp [chainLen_bool2, witnessTarget_ne_top.symm]
  isTopCheck p := p.2 == [1, 1]
  isTopCheck_polyTime := ComputableInPolyTime.beq
    (ComputableInPolyTime.snd encBool (encList encNat))
    (ComputableInPolyTime.const [1, 1])
  isTopCheck_eq _ G := by
    rw [list_ofFn_bool2]
    rcases boolLattice2_cases G with rfl | rfl | rfl | rfl
    · simp [(ChainPoset.boolLattice 2).coord_bot, bot_ne_top_bool2]
    · simp [coord_witnessTarget.1, coord_witnessTarget.2, witnessTarget_ne_top]
    · simp [coord_witnessOther.1, coord_witnessOther.2, witnessOther_ne_top]
    · simp [chainLen_bool2]
  helpfulStep p := if p.2 == [0, 0] then [1, 0] else [1, 1]
  helpfulStep_polyTime := ComputableInPolyTime.ite'
    (ComputableInPolyTime.beq (ComputableInPolyTime.snd encBool (encList encNat))
      (ComputableInPolyTime.const [0, 0]))
    (ComputableInPolyTime.const [1, 0])
    (ComputableInPolyTime.const [1, 1])
  helpfulStep_spec b G hnotB hnotTop := by
    rcases boolLattice2_cases G with rfl | rfl | rfl | rfl
    · have hlt0 : (ChainPoset.boolLattice 2).coord ⊥ 0 < (ChainPoset.boolLattice 2).chainLen 0 := by
        rw [(ChainPoset.boolLattice 2).coord_bot, chainLen_bool2]; omega
      refine ⟨0, hlt0, ?_, ?_⟩
      · rintro ⟨H, -, hb, rfl⟩
        refine ⟨witnessTarget, lt_of_le_of_ne bot_le witnessTarget_ne_bot.symm, ?_, hb, rfl⟩
        rw [(ChainPoset.boolLattice 2).coord_bot, coord_witnessTarget.1]; omega
      · rw [list_ofFn_bool2, list_ofFn_bool2, (ChainPoset.boolLattice 2).coord_bot,
          (ChainPoset.boolLattice 2).coord_bot,
          (ChainPoset.boolLattice 2).coord_advance_self ⊥ 0 hlt0,
          coord_productChains_advance_ne (fun _ => 1) ⊥ (by decide) hlt0,
          (ChainPoset.boolLattice 2).coord_bot, (ChainPoset.boolLattice 2).coord_bot]
        rfl
    · have hlt1 : (ChainPoset.boolLattice 2).coord witnessTarget 1 <
          (ChainPoset.boolLattice 2).chainLen 1 := by
        rw [coord_witnessTarget.2, chainLen_bool2]; omega
      refine ⟨1, hlt1, ?_, ?_⟩
      · rintro ⟨H, -, hb, rfl⟩
        exact absurd ⟨hb, rfl⟩ hnotB
      · rw [list_ofFn_bool2, list_ofFn_bool2, coord_witnessTarget.1, coord_witnessTarget.2,
          coord_productChains_advance_ne (fun _ => 1) witnessTarget (by decide) hlt1,
          (ChainPoset.boolLattice 2).coord_advance_self witnessTarget 1 hlt1,
          coord_witnessTarget.1, coord_witnessTarget.2]
        rfl
    · have hlt0 : (ChainPoset.boolLattice 2).coord witnessOther 0 <
          (ChainPoset.boolLattice 2).chainLen 0 := by
        rw [coord_witnessOther.1, chainLen_bool2]; omega
      refine ⟨0, hlt0, ?_, ?_⟩
      · rintro ⟨H, hle, -, rfl⟩
        have hc := (ChainPoset.boolLattice 2).coord_mono hle 1
        rw [coord_witnessOther.2, coord_witnessTarget.2] at hc
        omega
      · rw [list_ofFn_bool2, list_ofFn_bool2, coord_witnessOther.1, coord_witnessOther.2,
          (ChainPoset.boolLattice 2).coord_advance_self witnessOther 0 hlt0,
          coord_productChains_advance_ne (fun _ => 1) witnessOther (by decide) hlt0,
          coord_witnessOther.1, coord_witnessOther.2]
        rfl
    · exact absurd rfl hnotTop
  maxSteps _ := 2
  maxSteps_polyTime := ComputableInPolyTime.const 2
  posetCard_le _ := by rw [posetCard_bool2]

/-! ## Witness 2: `PolyTimeAdvancementFamily Bool encBool` (`Advancement.lean`) -/

/-- Non-degenerate inhabitant of `PolyTimeAdvancementFamily Bool encBool` on `boolLattice 2`,
deciding `{true}` via Theorem 7 (`Advancement.lean`). -/
noncomputable def witnessPolyTimeAdvancementFamily : PolyTimeAdvancementFamily Bool encBool where
  numChains _ := 2
  poset _ := ChainPoset.boolLattice 2
  pred b G := b = true ∧ G = witnessTarget
  initState _ := [0, 0]
  initState_polyTime := ComputableInPolyTime.const [0, 0]
  initState_eq _ := by
    rw [list_ofFn_bool2, (ChainPoset.boolLattice 2).coord_bot,
      (ChainPoset.boolLattice 2).coord_bot]
  predCheck p := p.1 && (p.2 == [1, 0])
  predCheck_polyTime := ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.fst encBool (encList encNat))
    (ComputableInPolyTime.beq (ComputableInPolyTime.snd encBool (encList encNat))
      (ComputableInPolyTime.const [1, 0]))
  predCheck_eq b G := witnessPolyTimeHelpfulFamily.predCheck_eq b G
  advStep p := if p.2 == [0, 0] then (if p.1 then some [1, 0] else some [1, 1]) else none
  advStep_polyTime := ComputableInPolyTime.ite'
    (ComputableInPolyTime.beq (ComputableInPolyTime.snd encBool (encList encNat))
      (ComputableInPolyTime.const [0, 0]))
    (ComputableInPolyTime.ite'
      (ComputableInPolyTime.fst encBool (encList encNat))
      (ComputableInPolyTime.const (some [1, 0]))
      (ComputableInPolyTime.const (some [1, 1])))
    (ComputableInPolyTime.const none)
  advStep_spec b G hnotB := by
    rcases boolLattice2_cases G with rfl | rfl | rfl | rfl
    · left
      cases b with
      | true =>
        have hJ : ∀ i ∈ ({0} : Finset (Fin 2)),
            (ChainPoset.boolLattice 2).coord ⊥ i < (ChainPoset.boolLattice 2).chainLen i := by
          intro i _; rw [(ChainPoset.boolLattice 2).coord_bot, chainLen_bool2]; omega
        refine ⟨{0}, hJ, ⟨0, by simp⟩, fun i hi H _ hc ⟨_, hEq⟩ => by
          subst hEq
          rw [Finset.mem_singleton.1 hi, coord_witnessTarget.1,
            (ChainPoset.boolLattice 2).coord_bot] at hc; omega, ?_⟩
        rw [list_ofFn_bool2, list_ofFn_bool2, advanceSet_bool2_coord, advanceSet_bool2_coord]
        simp [(ChainPoset.boolLattice 2).coord_bot]
      | false =>
        have hJ : ∀ i ∈ (Finset.univ : Finset (Fin 2)),
            (ChainPoset.boolLattice 2).coord ⊥ i < (ChainPoset.boolLattice 2).chainLen i := by
          intro i _; rw [(ChainPoset.boolLattice 2).coord_bot, chainLen_bool2]; omega
        refine ⟨Finset.univ, hJ, ⟨0, Finset.mem_univ _⟩,
          (fun _ _ _ _ _ h => by cases h.1), ?_⟩
        rw [list_ofFn_bool2, list_ofFn_bool2, advanceSet_bool2_coord, advanceSet_bool2_coord]
        simp [(ChainPoset.boolLattice 2).coord_bot]
    · right
      refine ⟨by rw [list_ofFn_bool2, coord_witnessTarget.1, coord_witnessTarget.2]; rfl,
        0, by rw [coord_witnessTarget.1, chainLen_bool2], fun H _ _ hBH => hnotB ⟨hBH.1, rfl⟩⟩
    · right
      refine ⟨by rw [list_ofFn_bool2, coord_witnessOther.1, coord_witnessOther.2]; rfl,
        1, by rw [coord_witnessOther.2, chainLen_bool2], fun H _ hc ⟨_, hEq⟩ => by
          subst hEq; rw [coord_witnessTarget.2, coord_witnessOther.2] at hc; omega⟩
    · right
      refine ⟨by rw [list_ofFn_bool2, coord_top_bool2 0, coord_top_bool2 1]; rfl,
        1, by rw [coord_top_bool2 1, chainLen_bool2], fun H _ hc ⟨_, hEq⟩ => by
          subst hEq; rw [coord_witnessTarget.2, coord_top_bool2 1] at hc; omega⟩
  maxSteps _ := 2
  maxSteps_polyTime := ComputableInPolyTime.const 2
  posetCard_le _ := by rw [posetCard_bool2]

/-! ## Compact Boolean Circuit Combinators for Witnesses 3–5 -/

/-- Input-length-dependent Boolean flag: `true` iff `0 < n` and bit `0` of `x : Fin n → Bool` is
`true`. -/
@[expose] def inputFlag {n : ℕ} (x : Fin n → Bool) : Bool :=
  if h : 0 < n then x ⟨0, h⟩ else false

private def flagCircuit (n : ℕ) : Circuit signature n 1 :=
  if h : 0 < n then Circuit.wiring signature (fun _ : Fin 1 => ⟨0, h⟩)
  else Circuit.oneGate (σ := signature) (.const false) Fin.elim0

private theorem eval_flagCircuit (n : ℕ) (x : Fin n → Bool) :
    (flagCircuit n).eval interpretation x 0 = inputFlag x := by
  unfold flagCircuit inputFlag
  split_ifs with h
  · rw [Circuit.wiring_computes]; rfl
  · exact eval_oneGate_const false Fin.elim0 x

private theorem size_flagCircuit_le (n : ℕ) : (flagCircuit n).size ≤ 1 := by
  unfold flagCircuit
  split_ifs <;> simp [Circuit.wiring]

private theorem depth_flagCircuit_le (n : ℕ) : (flagCircuit n).depth ≤ 1 := by
  unfold flagCircuit
  split_ifs
  · rw [depth_wiring_eq_zero]; omega
  · rw [Circuit.depth_oneGate]

private def const1C (m : ℕ) (b : Bool) : Circuit signature m 1 :=
  Circuit.oneGate (σ := signature) (.const b) Fin.elim0

private def wire1C {m : ℕ} (k : Fin m) : Circuit signature m 1 :=
  Circuit.wiring signature (fun _ : Fin 1 => k)

private def not1C {m : ℕ} (c : Circuit signature m 1) : Circuit signature m 1 :=
  (Circuit.oneGate (σ := signature) .not id).comp c

private def and2C {m : ℕ} (a b : Circuit signature m 1) : Circuit signature m 1 :=
  (Circuit.oneGate (σ := signature) .and id).comp (a.append b)

private def or2C {m : ℕ} (a b : Circuit signature m 1) : Circuit signature m 1 :=
  (Circuit.oneGate (σ := signature) .or id).comp (a.append b)

private def flagLeftC (n w : ℕ) : Circuit signature (n + w) 1 :=
  (flagCircuit n).comp (Circuit.wiring signature (Fin.castAdd w))

private theorem eval_const1C {m : ℕ} (b : Bool) (x : Fin m → Bool) :
    (const1C m b).eval interpretation x 0 = b :=
  eval_oneGate_const b Fin.elim0 x

private theorem eval_wire1C {m : ℕ} (k : Fin m) (x : Fin m → Bool) :
    (wire1C k).eval interpretation x 0 = x k := by
  rw [wire1C, Circuit.wiring_computes]
  rfl

private theorem eval_not1C {m : ℕ} (c : Circuit signature m 1) (x : Fin m → Bool) :
    (not1C c).eval interpretation x 0 = !(c.eval interpretation x 0) := by
  rw [not1C, Circuit.eval_comp, eval_oneGate_not]
  rfl

private theorem eval_and2C {m : ℕ} (a b : Circuit signature m 1) (x : Fin m → Bool) :
    (and2C a b).eval interpretation x 0 =
      (a.eval interpretation x 0 && b.eval interpretation x 0) := by
  rw [and2C, Circuit.eval_comp, eval_oneGate_and]
  simp only [id_eq, Circuit.eval_append]
  change (Fin.append (a.eval interpretation x) (b.eval interpretation x) (Fin.castAdd 1 0) &&
    Fin.append (a.eval interpretation x) (b.eval interpretation x) (Fin.natAdd 1 0)) = _
  rw [Fin.append_left, Fin.append_right]

private theorem eval_or2C {m : ℕ} (a b : Circuit signature m 1) (x : Fin m → Bool) :
    (or2C a b).eval interpretation x 0 =
      (a.eval interpretation x 0 || b.eval interpretation x 0) := by
  rw [or2C, Circuit.eval_comp, eval_oneGate_or]
  simp only [id_eq, Circuit.eval_append]
  change (Fin.append (a.eval interpretation x) (b.eval interpretation x) (Fin.castAdd 1 0) ||
    Fin.append (a.eval interpretation x) (b.eval interpretation x) (Fin.natAdd 1 0)) = _
  rw [Fin.append_left, Fin.append_right]

private theorem eval_flagLeftC {n w : ℕ} (x : Fin n → Bool) (v : Fin w → Bool) :
    (flagLeftC n w).eval interpretation (Fin.append x v) 0 = inputFlag x := by
  rw [flagLeftC, Circuit.eval_comp]
  have hleft : (Circuit.wiring signature (Fin.castAdd w)).eval interpretation (Fin.append x v) =
      x := by
    funext j; rw [Circuit.wiring_computes]; exact Fin.append_left _ _ j
  rw [hleft, eval_flagCircuit]

private theorem size_const1C (m : ℕ) (b : Bool) : (const1C m b).size = 1 :=
  Circuit.size_oneGate _ _

private theorem size_wire1C {m : ℕ} (k : Fin m) : (wire1C k).size = 0 := rfl

private theorem size_not1C {m : ℕ} (c : Circuit signature m 1) : (not1C c).size = 1 + c.size := by
  rw [not1C, Circuit.size_comp, Circuit.size_oneGate]; omega

private theorem size_and2C {m : ℕ} (a b : Circuit signature m 1) :
    (and2C a b).size = 1 + (a.size + b.size) := by
  rw [and2C, Circuit.size_comp, Circuit.size_oneGate, Circuit.size_append]; omega

private theorem size_or2C {m : ℕ} (a b : Circuit signature m 1) :
    (or2C a b).size = 1 + (a.size + b.size) := by
  rw [or2C, Circuit.size_comp, Circuit.size_oneGate, Circuit.size_append]; omega

private theorem size_flagLeftC_le (n w : ℕ) : (flagLeftC n w).size ≤ 1 := by
  rw [flagLeftC, Circuit.size_comp]
  have hw : (Circuit.wiring signature (Fin.castAdd w : Fin n → Fin (n + w))).size = 0 := rfl
  have hf := size_flagCircuit_le n
  omega

private theorem depth_const1C (m : ℕ) (b : Bool) : (const1C m b).depth = 1 :=
  Circuit.depth_oneGate _ _

private theorem depth_wire1C {m : ℕ} (k : Fin m) : (wire1C k).depth = 0 :=
  depth_wiring_eq_zero _

private theorem depth_not1C_le {m : ℕ} (c : Circuit signature m 1) :
    (not1C c).depth ≤ 1 + c.depth := by
  unfold not1C
  have h := Circuit.depth_comp_le (Circuit.oneGate (σ := signature) .not id) c
  rw [Circuit.depth_oneGate] at h
  exact h

private theorem depth_and2C_le {m : ℕ} (a b : Circuit signature m 1) :
    (and2C a b).depth ≤ 1 + max a.depth b.depth := by
  unfold and2C
  have h1 := Circuit.depth_comp_le (Circuit.oneGate (σ := signature) .and id) (a.append b)
  have h2 := Circuit.depth_append_le a b
  rw [Circuit.depth_oneGate] at h1
  omega

private theorem depth_or2C_le {m : ℕ} (a b : Circuit signature m 1) :
    (or2C a b).depth ≤ 1 + max a.depth b.depth := by
  unfold or2C
  have h1 := Circuit.depth_comp_le (Circuit.oneGate (σ := signature) .or id) (a.append b)
  have h2 := Circuit.depth_append_le a b
  rw [Circuit.depth_oneGate] at h1
  omega

private theorem depth_flagLeftC_le (n w : ℕ) : (flagLeftC n w).depth ≤ 1 := by
  unfold flagLeftC
  have h1 := Circuit.depth_comp_le (flagCircuit n) (Circuit.wiring signature (Fin.castAdd w))
  rw [depth_wiring_eq_zero] at h1
  have hf := depth_flagCircuit_le n
  omega

/-! ## Witness 3: `NCIndepHelpfulFamily` (`IndepHelpfulNC.lean`) -/

/-- Non-degenerate inhabitant of `NCIndepHelpfulFamily` on `boolLattice 2` (in `NC 0`), deciding
the non-trivial language `{w | w.head? = some true}`. -/
noncomputable def witnessNCIndepHelpfulFamily : NCIndepHelpfulFamily where
  numChains _ := 2
  poset _ := ChainPoset.boolLattice 2
  pred x G := inputFlag x = true ∧ G = witnessTarget
  isEquilevel _ _ _ h1 h2 := by rw [h1.2, h2.2]
  op x G := by
    classical
    exact if G = ⊥ then (if inputFlag x = true then {0} else Finset.univ)
      else if G = witnessTarget then {1} else {0}
  hasIndepHelpful x G hnotB hnotTop := by
    classical
    rcases boolLattice2_cases G with rfl | rfl | rfl | rfl
    · by_cases hf : inputFlag x = true
      · dsimp only
        rw [ite_eq_left rfl, ite_eq_left hf]
        refine ⟨⟨0, by simp⟩, fun i _ => by
          rw [(ChainPoset.boolLattice 2).coord_bot, chainLen_bool2]; omega, ?_⟩
        rintro ⟨H, -, -, rfl⟩
        refine ⟨witnessTarget, lt_of_le_of_ne bot_le witnessTarget_ne_bot.symm, fun i hi => by
          rw [Finset.mem_singleton.1 hi, (ChainPoset.boolLattice 2).coord_bot,
            coord_witnessTarget.1]; omega, hf, rfl⟩
      · dsimp only
        rw [ite_eq_left rfl, ite_eq_right hf]
        refine ⟨⟨0, Finset.mem_univ _⟩, fun i _ => by
          rw [(ChainPoset.boolLattice 2).coord_bot, chainLen_bool2]; omega, ?_⟩
        rintro ⟨H, -, hfx, -⟩
        exact absurd hfx hf
    · simp only [witnessTarget_ne_bot, ↓reduceIte]
      refine ⟨⟨1, by simp⟩, fun i hi => by
        rw [Finset.mem_singleton.1 hi, coord_witnessTarget.2, chainLen_bool2]; omega, ?_⟩
      rintro ⟨H, -, hfx, rfl⟩
      exact absurd ⟨hfx, rfl⟩ hnotB
    · simp only [witnessOther_ne_bot, witnessOther_ne_target, ↓reduceIte]
      refine ⟨⟨0, by simp⟩, fun i hi => by
        rw [Finset.mem_singleton.1 hi, coord_witnessOther.1, chainLen_bool2]; omega, ?_⟩
      rintro ⟨H, hle, -, rfl⟩
      have hc := (ChainPoset.boolLattice 2).coord_mono hle 1
      rw [coord_witnessOther.2, coord_witnessTarget.2] at hc
      omega
    · exact absurd rfl hnotTop
  stateWidth _ := 2
  encodeState _ G i := by classical exact decide ((ChainPoset.boolLattice 2).coord G i = 1)
  initC n := Circuit.pi fun _ => const1C n false
  stepC n := Circuit.pi fun i =>
    if i = 0 then const1C (n + 2) true
    else or2C (wire1C (Fin.natAdd n (1 : Fin 2))) (not1C (flagLeftC n 2))
  outC n :=
    and2C (flagLeftC n 2)
      (and2C (wire1C (Fin.natAdd n (0 : Fin 2))) (not1C (wire1C (Fin.natAdd n (1 : Fin 2)))))
  stepDepthExp := 0
  roundExp := 0
  rounds _ := 1
  sInit _ := 2
  sStep _ := 5
  sOut _ := 5
  hsInit := PolynomiallyBounded.const 2
  hsStep := PolynomiallyBounded.const 5
  hsOut := PolynomiallyBounded.const 5
  dInit := 1
  dStep := 3
  dOut := 3
  cRounds := 1
  hsizeInit _ := by simp [Circuit.size_pi, size_const1C]
  hsizeStep n := by
    rw [Circuit.size_pi, Fin.sum_univ_two]
    simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, size_const1C, size_or2C, size_wire1C,
      size_not1C]
    have := size_flagLeftC_le n 2
    omega
  hsizeOut n := by
    simp only [size_and2C, size_wire1C, size_not1C]
    have := size_flagLeftC_le n 2
    omega
  hdepthInit _ := by
    simp only [pow_zero, mul_one]
    exact Circuit.depth_pi_le _ fun _ => by rw [depth_const1C]
  hdepthStep n := by
    simp only [pow_zero, mul_one]
    refine Circuit.depth_pi_le _ fun i => ?_
    fin_cases i
    · simp only [Fin.zero_eta, ↓reduceIte, depth_const1C]; omega
    · simp only [Fin.mk_one, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
      have h1 := depth_or2C_le (wire1C (Fin.natAdd n (1 : Fin 2))) (not1C (flagLeftC n 2))
      have h2 := depth_not1C_le (flagLeftC n 2)
      have h3 := depth_flagLeftC_le n 2
      rw [depth_wire1C] at h1
      omega
  hdepthOut n := by
    simp only [pow_zero, mul_one]
    have h1 := depth_and2C_le (flagLeftC n 2)
      (and2C (wire1C (Fin.natAdd n (0 : Fin 2))) (not1C (wire1C (Fin.natAdd n (1 : Fin 2)))))
    have h2 := depth_and2C_le (wire1C (Fin.natAdd n (0 : Fin 2)))
      (not1C (wire1C (Fin.natAdd n (1 : Fin 2))))
    have h3 := depth_not1C_le (wire1C (Fin.natAdd n (1 : Fin 2)))
    have h4 := depth_flagLeftC_le n 2
    rw [depth_wire1C] at h2 h3
    omega
  hrounds _ := by simp
  hinit_eval x := by
    funext i
    rw [Circuit.eval_pi, eval_const1C]
    simp [(ChainPoset.boolLattice 2).coord_bot]
  hstep_eval x G := by
    classical
    have hstep_res : equilevelIndepStep (ChainPoset.boolLattice 2)
        (fun H => inputFlag x = true ∧ H = witnessTarget)
        (fun H => if H = ⊥ then (if inputFlag x = true then {0} else Finset.univ)
          else if H = witnessTarget then {1} else {0}) G =
        if (G = ⊥ ∨ G = witnessTarget) ∧ inputFlag x = true then witnessTarget else ⊤ := by
      rcases boolLattice2_cases G with rfl | rfl | rfl | rfl
      · by_cases hf : inputFlag x = true
        · have hlt : ∀ i ∈ (if (⊥ : (ChainPoset.boolLattice 2).Ideal) = ⊥ then
              (if inputFlag x = true then ({0} : Finset (Fin 2)) else Finset.univ)
              else if (⊥ : (ChainPoset.boolLattice 2).Ideal) = witnessTarget then {1} else {0}),
              (ChainPoset.boolLattice 2).coord ⊥ i < (ChainPoset.boolLattice 2).chainLen i := by
            intro i _; rw [(ChainPoset.boolLattice 2).coord_bot, chainLen_bool2]; omega
          rw [equilevelIndepStep_of_not_pred_of_ne_top_of_lt
            (fun h => witnessTarget_ne_bot h.2.symm) bot_ne_top_bool2 hlt]
          refine (ChainPoset.boolLattice 2).ext_coord fun i => ?_
          have hcond : ((⊥ : (ChainPoset.boolLattice 2).Ideal) = ⊥ ∨ ⊥ = witnessTarget) ∧
              inputFlag x = true := ⟨Or.inl rfl, hf⟩
          rw [advanceSet_bool2_coord, ite_eq_left rfl, ite_eq_left hf, ite_eq_left hcond]
          fin_cases i <;> simp [coord_witnessTarget, (ChainPoset.boolLattice 2).coord_bot]
        · have hlt : ∀ i ∈ (if (⊥ : (ChainPoset.boolLattice 2).Ideal) = ⊥ then
              (if inputFlag x = true then ({0} : Finset (Fin 2)) else Finset.univ)
              else if (⊥ : (ChainPoset.boolLattice 2).Ideal) = witnessTarget then {1} else {0}),
              (ChainPoset.boolLattice 2).coord ⊥ i < (ChainPoset.boolLattice 2).chainLen i := by
            intro i _; rw [(ChainPoset.boolLattice 2).coord_bot, chainLen_bool2]; omega
          rw [equilevelIndepStep_of_not_pred_of_ne_top_of_lt
            (fun h => hf h.1) bot_ne_top_bool2 hlt]
          refine (ChainPoset.boolLattice 2).ext_coord fun i => ?_
          have hcond : ¬ (((⊥ : (ChainPoset.boolLattice 2).Ideal) = ⊥ ∨ ⊥ = witnessTarget) ∧
              inputFlag x = true) := fun h => hf h.2
          rw [advanceSet_bool2_coord, ite_eq_left rfl, ite_eq_right hf,
            ite_eq_right hcond, coord_top_bool2]
          simp
      · by_cases hf : inputFlag x = true
        · rw [equilevelIndepStep_of_pred ⟨hf, rfl⟩, ite_eq_left ⟨Or.inr rfl, hf⟩]
        · have hlt : ∀ i ∈ (if witnessTarget = ⊥ then
              (if inputFlag x = true then ({0} : Finset (Fin 2)) else Finset.univ)
              else if witnessTarget = witnessTarget then {1} else {0}),
              (ChainPoset.boolLattice 2).coord witnessTarget i <
                (ChainPoset.boolLattice 2).chainLen i := by
            rw [ite_eq_right witnessTarget_ne_bot, ite_eq_left rfl]
            intro i hi; rw [Finset.mem_singleton.1 hi, coord_witnessTarget.2, chainLen_bool2]; omega
          rw [equilevelIndepStep_of_not_pred_of_ne_top_of_lt
            (fun h => hf h.1) witnessTarget_ne_top hlt]
          refine (ChainPoset.boolLattice 2).ext_coord fun i => ?_
          have hcond : ¬ ((witnessTarget = ⊥ ∨ witnessTarget = witnessTarget) ∧
              inputFlag x = true) := fun h => hf h.2
          rw [advanceSet_bool2_coord, ite_eq_right witnessTarget_ne_bot, ite_eq_left rfl,
            ite_eq_right hcond, coord_top_bool2]
          fin_cases i <;> simp [coord_witnessTarget]
      · have hlt : ∀ i ∈ (if witnessOther = ⊥ then
            (if inputFlag x = true then ({0} : Finset (Fin 2)) else Finset.univ)
            else if witnessOther = witnessTarget then {1} else {0}),
            (ChainPoset.boolLattice 2).coord witnessOther i <
              (ChainPoset.boolLattice 2).chainLen i := by
          rw [ite_eq_right witnessOther_ne_bot, ite_eq_right witnessOther_ne_target]
          intro i hi; rw [Finset.mem_singleton.1 hi, coord_witnessOther.1, chainLen_bool2]; omega
        rw [equilevelIndepStep_of_not_pred_of_ne_top_of_lt
          (fun h => witnessOther_ne_target h.2) witnessOther_ne_top hlt]
        refine (ChainPoset.boolLattice 2).ext_coord fun i => ?_
        have hcond : ¬ ((witnessOther = ⊥ ∨ witnessOther = witnessTarget) ∧ inputFlag x = true) :=
          fun h => h.1.elim witnessOther_ne_bot witnessOther_ne_target
        rw [advanceSet_bool2_coord, ite_eq_right witnessOther_ne_bot,
          ite_eq_right witnessOther_ne_target, ite_eq_right hcond, coord_top_bool2]
        fin_cases i <;> simp [coord_witnessOther]
      · have hcond : ¬ (((⊤ : (ChainPoset.boolLattice 2).Ideal) = ⊥ ∨ ⊤ = witnessTarget) ∧
            inputFlag x = true) :=
          fun h => h.1.elim bot_ne_top_bool2.symm witnessTarget_ne_top.symm
        rw [equilevelIndepStep_top, ite_eq_right hcond]
    rw [hstep_res]
    funext i
    rw [Circuit.eval_pi]
    fin_cases i
    · simp only [Fin.zero_eta, ↓reduceIte, eval_const1C]
      split_ifs <;> simp [coord_witnessTarget.1, chainLen_bool2]
    · simp only [Fin.mk_one, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, eval_or2C, eval_wire1C,
        eval_not1C, eval_flagLeftC, Fin.append_right]
      rcases boolLattice2_cases G with rfl | rfl | rfl | rfl <;>
        cases hfx : inputFlag x <;>
        simp [coord_witnessTarget, coord_witnessOther, (ChainPoset.boolLattice 2).coord_bot,
          chainLen_bool2, witnessOther_ne_bot, witnessOther_ne_target, witnessTarget_ne_bot,
          witnessTarget_ne_top.symm, bot_ne_top_bool2.symm]
  hout_eval x G := by
    simp only [eval_and2C, eval_flagLeftC, eval_wire1C, eval_not1C, Fin.append_right,
      Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
    rcases boolLattice2_cases G with rfl | rfl | rfl | rfl <;>
      simp [coord_witnessTarget, coord_witnessOther, (ChainPoset.boolLattice 2).coord_bot,
        chainLen_bool2, witnessTarget_ne_bot.symm, witnessTarget_ne_top.symm,
        witnessOther_ne_target]
  hterm x := by
    classical
    simp only [Function.iterate_one]
    have hlt : ∀ i ∈ (if (⊥ : (ChainPoset.boolLattice 2).Ideal) = ⊥ then
        (if inputFlag x = true then ({0} : Finset (Fin 2)) else Finset.univ)
        else if (⊥ : (ChainPoset.boolLattice 2).Ideal) = witnessTarget then {1} else {0}),
        (ChainPoset.boolLattice 2).coord ⊥ i < (ChainPoset.boolLattice 2).chainLen i := by
      intro i _; rw [(ChainPoset.boolLattice 2).coord_bot, chainLen_bool2]; omega
    rw [equilevelIndepStep_of_not_pred_of_ne_top_of_lt
      (fun h => witnessTarget_ne_bot h.2.symm) bot_ne_top_bool2 hlt]
    by_cases hf : inputFlag x = true
    · left
      refine ⟨hf, (ChainPoset.boolLattice 2).ext_coord fun i => ?_⟩
      rw [advanceSet_bool2_coord, ite_eq_left rfl, ite_eq_left hf]
      fin_cases i <;> simp [coord_witnessTarget, (ChainPoset.boolLattice 2).coord_bot]
    · right
      refine (ChainPoset.boolLattice 2).ext_coord fun i => ?_
      rw [advanceSet_bool2_coord, ite_eq_left rfl, ite_eq_right hf, coord_top_bool2]
      simp

/-! ## Witness 4: `NCAntimonotoneFamily` / `NCAdvancementFamily` (`NCAdvancement.lean`) -/

/-- Non-degenerate inhabitant of `NCAntimonotoneFamily` (and `NCAdvancementFamily` via
`.toNCAdvancementFamily`) on `boolLattice 2` (in `NC 0`), deciding `{w | w.head? = some true}`
via Theorem 9 (`NCAdvancement.lean`). -/
noncomputable def witnessNCAntimonotoneFamily : NCAntimonotoneFamily where
  numChains _ := 2
  poset _ := ChainPoset.boolLattice 2
  pred x G := inputFlag x = true ∧ G = witnessTarget
  oracle x G i := IsForbidden (ChainPoset.boolLattice 2)
    (fun H => inputFlag x = true ∧ H = witnessTarget) i G
  decOracle _ _ := by classical infer_instance
  isAntimonotone x := by
    refine IsAntimonotone.isAntimonotoneOracle ?_ ?_
    · intro G hnotB
      rcases boolLattice2_cases G with rfl | rfl | rfl | rfl
      · exact ⟨0, fun H _ hc ⟨_, hEq⟩ => by
          subst hEq; rw [coord_witnessTarget.1, (ChainPoset.boolLattice 2).coord_bot] at hc; omega⟩
      · exact ⟨0, fun H _ _ hBH => hnotB ⟨hBH.1, rfl⟩⟩
      · exact ⟨1, fun H _ hc ⟨_, hEq⟩ => by
          subst hEq; rw [coord_witnessTarget.2, coord_witnessOther.2] at hc; omega⟩
      · exact ⟨1, fun H _ hc ⟨_, hEq⟩ => by
          subst hEq; rw [coord_witnessTarget.2, coord_top_bool2 1] at hc; omega⟩
    · intro i G H hnotForb _ hcoord ⟨K, hHK, hBK⟩ hForbH
      obtain ⟨L, -, hLi, hBL⟩ := not_isForbidden_iff.1 hnotForb
      have hKL : K = L := hBK.2.trans hBL.2.symm
      exact hForbH K hHK (hKL ▸ hLi.trans hcoord.symm) hBK
  stateWidth _ := 3
  encodeState _ o i :=
    match o with
    | none => false
    | some G =>
      if i = 0 then true
      else if i = 1 then decide ((ChainPoset.boolLattice 2).coord G 0 = 1)
      else decide ((ChainPoset.boolLattice 2).coord G 1 = 1)
  initC n := Circuit.pi fun i => if i = 0 then const1C n true else const1C n false
  stepC n :=
    let nextIsSome :=
      and2C
        (and2C (wire1C (Fin.natAdd n (0 : Fin 3))) (not1C (wire1C (Fin.natAdd n (2 : Fin 3)))))
        (or2C (flagLeftC n 3) (not1C (wire1C (Fin.natAdd n (1 : Fin 3)))))
    Circuit.pi fun i =>
      if i = 0 then nextIsSome
      else if i = 1 then nextIsSome
      else and2C nextIsSome (not1C (flagLeftC n 3))
  outC n :=
    and2C
      (and2C (flagLeftC n 3) (wire1C (Fin.natAdd n (0 : Fin 3))))
      (and2C (wire1C (Fin.natAdd n (1 : Fin 3))) (not1C (wire1C (Fin.natAdd n (2 : Fin 3)))))
  stepDepthExp := 0
  heightExp := 0
  heightBound _ := 1
  sInit _ := 3
  sStep _ := 40
  sOut _ := 10
  hsInit := PolynomiallyBounded.const 3
  hsStep := PolynomiallyBounded.const 40
  hsOut := PolynomiallyBounded.const 10
  dInit := 1
  dStep := 6
  dOut := 4
  cHeight := 1
  hsizeInit _ := by rw [Circuit.size_pi, Fin.sum_univ_three]; simp [size_const1C]
  hsizeStep n := by
    rw [Circuit.size_pi, Fin.sum_univ_three]
    simp only [Fin.isValue, ↓reduceIte, show (1 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
      size_and2C, size_or2C, size_not1C, size_wire1C]
    have := size_flagLeftC_le n 3
    omega
  hsizeOut n := by
    simp only [size_and2C, size_not1C, size_wire1C]
    have := size_flagLeftC_le n 3
    omega
  hdepthInit _ := by
    simp only [pow_zero, mul_one]
    exact Circuit.depth_pi_le _ fun i => by fin_cases i <;> simp [depth_const1C]
  hdepthStep n := by
    simp only [pow_zero, mul_one]
    let nextIsSome :=
      and2C
        (and2C (wire1C (Fin.natAdd n (0 : Fin 3))) (not1C (wire1C (Fin.natAdd n (2 : Fin 3)))))
        (or2C (flagLeftC n 3) (not1C (wire1C (Fin.natAdd n (1 : Fin 3)))))
    have hfl := depth_flagLeftC_le n 3
    have hnf := depth_not1C_le (flagLeftC n 3)
    have hnext : nextIsSome.depth ≤ 3 := by
      dsimp only [nextIsSome]
      have ha := depth_and2C_le
        (and2C (wire1C (Fin.natAdd n (0 : Fin 3))) (not1C (wire1C (Fin.natAdd n (2 : Fin 3)))))
        (or2C (flagLeftC n 3) (not1C (wire1C (Fin.natAdd n (1 : Fin 3)))))
      have hb := depth_and2C_le (wire1C (Fin.natAdd n (0 : Fin 3)))
        (not1C (wire1C (Fin.natAdd n (2 : Fin 3))))
      have hc := depth_or2C_le (flagLeftC n 3) (not1C (wire1C (Fin.natAdd n (1 : Fin 3))))
      have hd1 := depth_not1C_le (wire1C (Fin.natAdd n (2 : Fin 3)))
      have hd2 := depth_not1C_le (wire1C (Fin.natAdd n (1 : Fin 3)))
      rw [depth_wire1C] at hb hd1 hd2
      omega
    refine Circuit.depth_pi_le _ fun i => ?_
    fin_cases i
    · simp only [Fin.zero_eta, ↓reduceIte]; exact hnext.trans (by omega)
    · simp only [Fin.mk_one, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte]
      exact hnext.trans (by omega)
    · simp only [Fin.reduceFinMk, show (2 : Fin 3) ≠ 0 by decide,
        show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte]
      have hlast := depth_and2C_le nextIsSome (not1C (flagLeftC n 3))
      change (and2C nextIsSome (not1C (flagLeftC n 3))).depth ≤ 6
      omega
  hdepthOut n := by
    simp only [pow_zero, mul_one]
    have ha := depth_and2C_le
      (and2C (flagLeftC n 3) (wire1C (Fin.natAdd n (0 : Fin 3))))
      (and2C (wire1C (Fin.natAdd n (1 : Fin 3))) (not1C (wire1C (Fin.natAdd n (2 : Fin 3)))))
    have hb := depth_and2C_le (flagLeftC n 3) (wire1C (Fin.natAdd n (0 : Fin 3)))
    have hc := depth_and2C_le (wire1C (Fin.natAdd n (1 : Fin 3)))
      (not1C (wire1C (Fin.natAdd n (2 : Fin 3))))
    have hd := depth_not1C_le (wire1C (Fin.natAdd n (2 : Fin 3)))
    have hfl := depth_flagLeftC_le n 3
    rw [depth_wire1C] at hb hc hd
    omega
  hheight _ := by simp
  hmaxChainLen _ := by
    rw [ChainPoset.maxChainLen_le_iff]
    intro i; rw [chainLen_bool2]
  hinit_eval x := by
    funext i
    rw [Circuit.eval_pi]
    fin_cases i <;> simp [eval_const1C, (ChainPoset.boolLattice 2).coord_bot]
  hstep_eval x o := by
    classical
    have hstep_alg : o.bind (solitaryStep (ChainPoset.boolLattice 2)
        (fun H => inputFlag x = true ∧ H = witnessTarget)
        (fun G => Finset.univ.filter (IsForbidden (ChainPoset.boolLattice 2)
          (fun H => inputFlag x = true ∧ H = witnessTarget) · G))) =
        match o with
        | none => none
        | some G =>
          if G = ⊥ then (if inputFlag x = true then some witnessTarget else some ⊤)
          else if G = witnessTarget ∧ inputFlag x = true then some witnessTarget
          else none := by
      cases o with
      | none => rfl
      | some G =>
        dsimp only [Option.bind_some]
        rcases boolLattice2_cases G with rfl | rfl | rfl | rfl
        · by_cases hf : inputFlag x = true
          · have hnotB : ¬ (inputFlag x = true ∧ (⊥ : (ChainPoset.boolLattice 2).Ideal) =
                witnessTarget) := fun h => witnessTarget_ne_bot h.2.symm
            have hA : Finset.univ.filter (IsForbidden (ChainPoset.boolLattice 2)
                (fun H => inputFlag x = true ∧ H = witnessTarget) · ⊥) = {0} := by
              ext j; fin_cases j
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                  Fin.zero_eta, iff_true]
                intro H _ hc ⟨_, hEq⟩
                subst hEq
                rw [coord_witnessTarget.1, (ChainPoset.boolLattice 2).coord_bot] at hc; omega
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                  Fin.mk_one, show (1 : Fin 2) ≠ 0 by decide, iff_false]
                intro hforb
                exact hforb witnessTarget bot_le
                  (by rw [coord_witnessTarget.2, (ChainPoset.boolLattice 2).coord_bot]) ⟨hf, rfl⟩
            have hlt : ∀ i ∈ Finset.univ.filter (IsForbidden (ChainPoset.boolLattice 2)
                (fun H => inputFlag x = true ∧ H = witnessTarget) · ⊥),
                (ChainPoset.boolLattice 2).coord ⊥ i < (ChainPoset.boolLattice 2).chainLen i := by
              intro i _; rw [(ChainPoset.boolLattice 2).coord_bot, chainLen_bool2]; omega
            rw [solitaryStep_of_not_pred_of_lt hnotB hlt, ite_eq_left rfl, ite_eq_left hf]
            congr 1
            refine (ChainPoset.boolLattice 2).ext_coord fun i => ?_
            rw [advanceSet_bool2_coord, hA]
            fin_cases i <;> simp [coord_witnessTarget, (ChainPoset.boolLattice 2).coord_bot]
          · have hnotB : ¬ (inputFlag x = true ∧ (⊥ : (ChainPoset.boolLattice 2).Ideal) =
                witnessTarget) := fun h => hf h.1
            have hA : Finset.univ.filter (IsForbidden (ChainPoset.boolLattice 2)
                (fun H => inputFlag x = true ∧ H = witnessTarget) · ⊥) = Finset.univ := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
              intro _ _ _ hBH; exact hf hBH.1
            have hlt : ∀ i ∈ Finset.univ.filter (IsForbidden (ChainPoset.boolLattice 2)
                (fun H => inputFlag x = true ∧ H = witnessTarget) · ⊥),
                (ChainPoset.boolLattice 2).coord ⊥ i < (ChainPoset.boolLattice 2).chainLen i := by
              intro i _; rw [(ChainPoset.boolLattice 2).coord_bot, chainLen_bool2]; omega
            rw [solitaryStep_of_not_pred_of_lt hnotB hlt, ite_eq_left rfl, ite_eq_right hf]
            congr 1
            refine (ChainPoset.boolLattice 2).ext_coord fun i => ?_
            rw [advanceSet_bool2_coord, hA, coord_top_bool2]
            simp
        · by_cases hf : inputFlag x = true
          · rw [solitaryStep_of_pred ⟨hf, rfl⟩, ite_eq_right witnessTarget_ne_bot,
              ite_eq_left ⟨rfl, hf⟩]
          · rw [ite_eq_right witnessTarget_ne_bot, ite_eq_right (fun h => hf h.2)]
            refine solitaryStep_of_not_pred_of_not_lt (fun h => hf h.1) (fun hall => ?_)
            have h0 := hall 0 (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun _ _ _ hBH => hf hBH.1⟩)
            rw [coord_witnessTarget.1, chainLen_bool2] at h0; omega
        · simp only [witnessOther_ne_bot, witnessOther_ne_target, false_and, ↓reduceIte]
          refine solitaryStep_of_not_pred_of_not_lt (fun h => witnessOther_ne_target h.2)
            (fun hall => ?_)
          have h1 := hall 1 (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun H _ hc ⟨_, hEq⟩ => by
            subst hEq; rw [coord_witnessTarget.2, coord_witnessOther.2] at hc; omega⟩)
          rw [coord_witnessOther.2, chainLen_bool2] at h1; omega
        · simp only [bot_ne_top_bool2.symm, witnessTarget_ne_top.symm, false_and, ↓reduceIte]
          refine solitaryStep_of_not_pred_of_not_lt (fun h => witnessTarget_ne_top h.2.symm)
            (fun hall => ?_)
          have h1 := hall 1 (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun H _ hc ⟨_, hEq⟩ => by
            subst hEq; rw [coord_witnessTarget.2, coord_top_bool2] at hc; omega⟩)
          rw [coord_top_bool2, chainLen_bool2] at h1; omega
    have hdec_eq : ∀ G, (@Finset.filter _ (IsForbidden (ChainPoset.boolLattice 2)
        (fun H => inputFlag x = true ∧ H = witnessTarget) · G)
        (by classical infer_instance) Finset.univ) =
        Finset.univ.filter (IsForbidden (ChainPoset.boolLattice 2)
          (fun H => inputFlag x = true ∧ H = witnessTarget) · G) := by
      intro G; ext j; simp
    simp only [hdec_eq]
    rw [hstep_alg]
    funext i
    rw [Circuit.eval_pi]
    dsimp only
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ↓reduceIte,
        show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
        show (2 : Fin 3) ≠ 1 by decide,
        eval_and2C, eval_or2C, eval_not1C, eval_wire1C, eval_flagLeftC, Fin.append_right]
    · cases o with
      | none => simp
      | some G =>
        rcases boolLattice2_cases G with rfl | rfl | rfl | rfl <;>
          cases hfx : inputFlag x <;>
          simp [coord_witnessTarget, coord_witnessOther, (ChainPoset.boolLattice 2).coord_bot,
            chainLen_bool2, witnessTarget_ne_bot, witnessTarget_ne_top.symm,
            witnessOther_ne_bot, witnessOther_ne_target, bot_ne_top_bool2.symm]
    · cases o with
      | none => simp
      | some G =>
        rcases boolLattice2_cases G with rfl | rfl | rfl | rfl <;>
          cases hfx : inputFlag x <;>
          simp [coord_witnessTarget, coord_witnessOther, (ChainPoset.boolLattice 2).coord_bot,
            chainLen_bool2, witnessTarget_ne_bot, witnessTarget_ne_top.symm,
            witnessOther_ne_bot, witnessOther_ne_target, bot_ne_top_bool2.symm]
    · cases o with
      | none => simp
      | some G =>
        rcases boolLattice2_cases G with rfl | rfl | rfl | rfl <;>
          cases hfx : inputFlag x <;>
          simp [coord_witnessTarget, coord_witnessOther, (ChainPoset.boolLattice 2).coord_bot,
            chainLen_bool2, witnessTarget_ne_bot, witnessTarget_ne_top.symm,
            witnessOther_ne_bot, witnessOther_ne_target, bot_ne_top_bool2.symm]
  hout_eval x o := by
    simp only [eval_and2C, eval_flagLeftC, eval_wire1C, eval_not1C, Fin.append_right]
    cases o with
    | none => simp
    | some G =>
      rcases boolLattice2_cases G with rfl | rfl | rfl | rfl <;>
        cases hfx : inputFlag x <;>
        simp [coord_witnessTarget, coord_witnessOther, (ChainPoset.boolLattice 2).coord_bot,
          chainLen_bool2, witnessTarget_ne_bot.symm, witnessTarget_ne_top.symm,
          witnessOther_ne_target]

/-! ## Witness 5: `EfficientRejectionFamily` (`RejectionNC.lean`) -/

/-- Non-degenerate inhabitant of `EfficientRejectionFamily` on `boolLattice 2` (in `NC 2`),
deciding the non-trivial language `{w | w.head? = some true}` via Algorithm 6 (`LLPwithRejection`).
-/
noncomputable def witnessEfficientRejectionFamily : EfficientRejectionFamily where
  numChains _ := 2
  numLocalStates _ := 2
  hchainsPoly := PolynomiallyBounded.const 2
  hstatesPoly := PolynomiallyBounded.const 2
  poset _ := ChainPoset.boolLattice 2
  pred x G := inputFlag x = true ∧ G = witnessTarget
  initC n := Circuit.pi fun s =>
    if s = stateIdx (0 : Fin 2) (0 : Fin 2) then const1C n true else const1C n false
  rejC n := Circuit.pi fun idx =>
    if idx = matIdx (stateIdx (0 : Fin 2) (0 : Fin 2)) (stateIdx (0 : Fin 2) (1 : Fin 2)) then
      not1C (flagCircuit n)
    else const1C n false
  initDepthExp := 0
  rejDepthExp := 0
  sInit _ := 4
  sRej _ := 32
  hsInit := PolynomiallyBounded.const 4
  hsRej := PolynomiallyBounded.const 32
  dInit := 1
  dRej := 2
  hsizeInit _ := by
    rw [Circuit.size_pi]
    calc ∑ s : Fin 4, _ ≤ ∑ _s : Fin 4, 1 :=
          Finset.sum_le_sum fun s _ => by split_ifs <;> simp [size_const1C]
      _ = 4 := by simp
  hsizeRej n := by
    rw [Circuit.size_pi]
    calc ∑ idx : Fin 16, _ ≤ ∑ _idx : Fin 16, 2 := Finset.sum_le_sum fun idx _ => by
          split_ifs
          · rw [size_not1C]; have := size_flagCircuit_le n; omega
          · rw [size_const1C]; omega
      _ = 32 := by simp
  hdepthInit _ := by
    simp only [pow_zero, mul_one]
    exact Circuit.depth_pi_le _ fun s => by split_ifs <;> simp [depth_const1C]
  hdepthRej n := by
    simp only [pow_zero, mul_one]
    refine Circuit.depth_pi_le _ fun idx => ?_
    split_ifs
    · have h1 := depth_not1C_le (flagCircuit n)
      have h2 := depth_flagCircuit_le n
      omega
    · rw [depth_const1C]; omega
  hspec x := by
    have hinit_iff : ∀ s : Fin (2 * 2),
        (Circuit.pi fun t : Fin (2 * 2) =>
          if t = stateIdx (0 : Fin 2) (0 : Fin 2) then const1C _ true else const1C _ false).eval
          interpretation x s = true ↔ s = stateIdx (0 : Fin 2) (0 : Fin 2) := by
      intro s
      rw [Circuit.eval_pi]
      dsimp only
      split_ifs with hs <;> simp [eval_const1C, hs]
    have hrej_iff : ∀ a b : Fin (2 * 2),
        (Circuit.pi fun idx : Fin ((2 * 2) * (2 * 2)) =>
          if idx = matIdx (stateIdx (0 : Fin 2) (0 : Fin 2)) (stateIdx (0 : Fin 2) (1 : Fin 2)) then
            not1C (flagCircuit _)
          else const1C _ false).eval
          interpretation x (matIdx a b) = true ↔
        inputFlag x = false ∧ a = stateIdx (0 : Fin 2) (0 : Fin 2) ∧
          b = stateIdx (0 : Fin 2) (1 : Fin 2) := by
      intro a b
      rw [Circuit.eval_pi]
      dsimp only
      split_ifs with h
      · have hab : a = stateIdx (0 : Fin 2) (0 : Fin 2) ∧ b = stateIdx (0 : Fin 2) (1 : Fin 2) := by
          have := congrArg matUnidx h
          rw [matUnidx_matIdx, matUnidx_matIdx] at this
          exact Prod.ext_iff.1 this
        rw [eval_not1C, eval_flagCircuit]
        simp only [Bool.not_eq_true', hab.1, hab.2, and_self, and_true]
      · simp only [eval_const1C, Bool.false_eq_true, false_iff]
        rintro ⟨-, rfl, rfl⟩
        exact h rfl
    simp only [hinit_iff, hrej_iff]
    constructor
    · rintro ⟨G, hf, rfl⟩ i
      fin_cases i
      · refine ⟨1, ?_⟩
        rintro ⟨s, rfl, hrt⟩
        cases hrt with
        | tail _ hstep => rw [hf] at hstep; cases hstep.1
      · refine ⟨0, ?_⟩
        rintro ⟨s, rfl, hrt⟩
        cases hrt with
        | tail _ hstep => rw [hf] at hstep; cases hstep.1
    · intro hall
      by_cases hf : inputFlag x = true
      · exact ⟨witnessTarget, hf, rfl⟩
      · exfalso
        have hf' : inputFlag x = false := Bool.eq_false_iff.2 hf
        obtain ⟨j, hj⟩ := hall 0
        fin_cases j
        · exact hj ⟨stateIdx 0 0, rfl, Relation.ReflTransGen.refl⟩
        · exact hj ⟨stateIdx 0 0, rfl, Relation.ReflTransGen.single ⟨hf', rfl, rfl⟩⟩

/-! ## Joint Non-Vacuity Theorem -/

/-- **Joint Non-Vacuity Theorem**: all five complexity/algorithm structures
(`PolyTimeHelpfulFamily`, `PolyTimeAdvancementFamily`, `NCIndepHelpfulFamily`,
`NCAntimonotoneFamily` / `NCAdvancementFamily`, and `EfficientRejectionFamily`) are inhabited on
`boolLattice 2` with an interior target ideal `witnessTarget ∉ {⊥, ⊤}` and strictly non-trivial
decision languages (admitting both positive and negative instances), witnessing non-vacuity of
Theorems 2, 4, 7, 9, and Algorithm 6. -/
theorem witnesses_nondegenerate :
    witnessTarget ≠ (⊥ : (ChainPoset.boolLattice 2).Ideal) ∧
    witnessTarget ≠ (⊤ : (ChainPoset.boolLattice 2).Ideal) ∧
    (true ∈ witnessPolyTimeHelpfulFamily.DetectProblem ∧
      false ∉ witnessPolyTimeHelpfulFamily.DetectProblem) ∧
    (true ∈ witnessPolyTimeAdvancementFamily.DetectProblem ∧
      false ∉ witnessPolyTimeAdvancementFamily.DetectProblem) ∧
    ([true] ∈ witnessNCIndepHelpfulFamily.language ∧
      [false] ∉ witnessNCIndepHelpfulFamily.language) ∧
    ([true] ∈ witnessNCAntimonotoneFamily.language ∧
      [false] ∉ witnessNCAntimonotoneFamily.language) ∧
    ([true] ∈ witnessNCAntimonotoneFamily.toNCAdvancementFamily.language ∧
      [false] ∉ witnessNCAntimonotoneFamily.toNCAdvancementFamily.language) ∧
    ([true] ∈ witnessEfficientRejectionFamily.language ∧
      [false] ∉ witnessEfficientRejectionFamily.language) := by
  classical
  have hT : Detectable (ChainPoset.boolLattice 2)
      (fun G => inputFlag (fun i : Fin ([true] : List Bool).length => ([true] : List Bool)[i]) =
        true ∧ G = witnessTarget) := ⟨witnessTarget, rfl, rfl⟩
  have hF : ¬ Detectable (ChainPoset.boolLattice 2)
      (fun G => inputFlag (fun i : Fin ([false] : List Bool).length => ([false] : List Bool)[i]) =
        true ∧ G = witnessTarget) := by
    rintro ⟨_, h, _⟩
    cases h
  refine ⟨witnessTarget_ne_bot, witnessTarget_ne_top,
    ⟨⟨witnessTarget, rfl, rfl⟩, fun ⟨_, h, _⟩ => by cases h⟩,
    ⟨⟨witnessTarget, rfl, rfl⟩, fun ⟨_, h, _⟩ => by cases h⟩,
    ⟨(witnessNCIndepHelpfulFamily.mem_language_iff [true]).2 hT,
      fun h => hF ((witnessNCIndepHelpfulFamily.mem_language_iff [false]).1 h)⟩,
    ⟨(witnessNCAntimonotoneFamily.mem_language_iff [true]).2 hT,
      fun h => hF ((witnessNCAntimonotoneFamily.mem_language_iff [false]).1 h)⟩,
    ?_,
    ⟨(witnessEfficientRejectionFamily.mem_language_iff [true]).2 hT,
      fun h => hF ((witnessEfficientRejectionFamily.mem_language_iff [false]).1 h)⟩⟩
  rw [NCAntimonotoneFamily.language_toNCAdvancementFamily]
  exact ⟨(witnessNCAntimonotoneFamily.mem_language_iff [true]).2 hT,
    fun h => hF ((witnessNCAntimonotoneFamily.mem_language_iff [false]).1 h)⟩

end Papers.arxiv_2311_06206
