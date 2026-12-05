module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Szilárd Zsolt Fazekas, Shinnosuke Seki,
   "Freezing 1-Tag Systems with States", arXiv:2309.02753, https://arxiv.org/abs/2309.02753,
   DOI: https://doi.org/10.4204/EPTCS.386.8. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.PostCorrespondence.Basic
public import Papers.arxiv_2309_02753.FinFr1TASSCompl
public import Papers.arxiv_2309_02753.PCPReduction
import CslibFrontier.Computability.PostCorrespondence.Undecidable
import Mathlib.Computability.Primrec.Basic
import Mathlib.Tactic.Push

/-!
# Undecidability and Minimization Impossibility for Freezing 1-Tag Systems with States

This file completes Section 5 of Fazekas and Seki (*Freezing 1-Tag Systems with States*,
`arXiv:2309.02753`):

- Combining `mMatch` (for top and bottom PCP words) and `mEq` via computable intersection
  `finInter` yields the primitive-recursive reduction `pcpToFr1TASS` from binary Post's
  Correspondence Problem (`Cslib.PostCorrespondence.Solvable` on `List (Domino Bool)`) to
  non-emptiness of a well-formed `FinFr1TASS`.
- Reducing from `Cslib.PostCorrespondence.not_computablePred_solvable_bool`, we prove that
  emptiness, language equivalence, and universality are undecidable for freezing 1-tag systems
  with states (both unconditionally over `FinFr1TASS` and restricted to well-formed systems).
- Using computable state-renaming isomorphism (`primrecRel_stateIso`), we prove the minimization
  impossibility result (`main.tex:647-651`): for any notion of minimality (in particular, fewest
  states, fewest transitions, or lexicographically fewest states and transitions), it is impossible
  to simultaneously have uniqueness up to state renaming and a computable minimization algorithm.

## Main definitions

- `pcpToFr1TASS`: primitive-recursive construction of the `FinFr1TASS` accepting solutions of a
  binary PCP instance.
- `FinFr1TASS.numTransitions`: number of defined transitions in a `FinFr1TASS`.
- `FinFr1TASS.IsMinStates`, `FinFr1TASS.IsMinTrans`, `FinFr1TASS.IsMinStatesAndTrans`:
  minimality predicates by fewest states, fewest transitions, and fewest states then transitions.

## Main results

- `solvable_iff_pcpToFr1TASS_ne_zero`: a binary PCP instance `P` is solvable iff
  `(pcpToFr1TASS P).lang ≠ 0`.
- `theorem_emptiness_undecidable`, `theorem_emptiness_wf_undecidable`: undecidability of
  emptiness.
- `theorem_equivalence_undecidable`, `theorem_equivalence_wf_undecidable`: undecidability of
  language equivalence.
- `theorem_universality_undecidable`, `theorem_universality_wf_undecidable`: undecidability of
  universality.
- `theorem_minimization_impossibility_general`, `theorem_minimization_impossibility_states`,
  `theorem_minimization_impossibility_trans`, `theorem_minimization_impossibility_states_trans`:
  impossibility of simultaneous uniqueness up to state renaming and computable minimization.
-/

public section

namespace Papers.arxiv_2309_02753

open Cslib.PostCorrespondence

/-! ### Full PCP reduction `pcpToFr1TASS` -/

private theorem list_map_fin_cast_comp {a b c : ℕ} (h1 : a = b) (h2 : b = c) (w : List (Fin a)) :
    (w.map (Fin.cast h1)).map (Fin.cast h2) = w.map (Fin.cast (h1.trans h2)) := by
  subst h1 h2; simp

private theorem pcpWord_cast_len {m n : ℕ} (h : m = n) (ks : List (Fin m)) (u v : List Bool) :
    (pcpWord m ks u v).map (Fin.cast (by omega : m + 3 = n + 3)) =
      pcpWord n (ks.map (Fin.cast h)) u v := by
  subst h; simp

private theorem flatMap_map_top (P : List (Domino Bool)) (ks : List (Fin P.length)) :
    (ks.map (Fin.cast (List.length_map (as := P) Domino.top).symm)).flatMap
      (fun k => (P.map Domino.top)[k.val]) = tops (ks.map P.get) := by
  rw [tops, List.flatMap_map, List.flatMap_map]
  apply List.flatMap_congr
  intro k _
  simp

private theorem flatMap_map_bottom (P : List (Domino Bool)) (ks : List (Fin P.length)) :
    (ks.map (Fin.cast (List.length_map (as := P) Domino.bottom).symm)).flatMap
      (fun k => (P.map Domino.bottom)[k.val]) = bottoms (ks.map P.get) := by
  rw [bottoms, List.flatMap_map, List.flatMap_map]
  apply List.flatMap_congr
  intro k _
  simp

/-- The freezing 1TASS accepting all encodings `# k₁ ⋯ k_ℓ # u # u` (`ℓ ≥ 1`) of solutions of a
binary PCP instance `P`, constructed as the intersection of the top-matcher, bottom-matcher, and
block-equality freezing 1TASSs (`main.tex:535-645`). -/
def pcpToFr1TASS (P : List (Domino Bool)) : FinFr1TASS :=
  finInter (finInter (mMatch (P.map Domino.top) false) (mMatch (P.map Domino.bottom) true))
    (mEq P.length)

theorem pcpToFr1TASS_numAlpha (P : List (Domino Bool)) :
    (pcpToFr1TASS P).numAlpha = P.length + 3 := by
  dsimp only [pcpToFr1TASS]
  rw [finInter_numAlpha, finInter_numAlpha, mMatch_numAlpha, List.length_map]

theorem primrec_pcpToFr1TASS : Primrec pcpToFr1TASS := by
  have htop : Primrec (fun P : List (Domino Bool) => P.map Domino.top) :=
    Primrec.list_map Primrec.id (Domino.primrec_top.comp Primrec.snd)
  have hbot : Primrec (fun P : List (Domino Bool) => P.map Domino.bottom) :=
    Primrec.list_map Primrec.id (Domino.primrec_bottom.comp Primrec.snd)
  have h1 : Primrec (fun P : List (Domino Bool) => mMatch (P.map Domino.top) false) :=
    (primrec_mMatch false).comp htop
  have h2 : Primrec (fun P : List (Domino Bool) => mMatch (P.map Domino.bottom) true) :=
    (primrec_mMatch true).comp hbot
  have h3 : Primrec (fun P : List (Domino Bool) => mEq P.length) :=
    primrec_mEq.comp (Primrec.list_length (α := Domino Bool))
  exact primrec₂_finInter.comp (primrec₂_finInter.comp h1 h2) h3

theorem pcpToFr1TASS_wf (P : List (Domino Bool)) : (pcpToFr1TASS P).WellFormed := by
  have hα12 : (mMatch (P.map Domino.top) false).numAlpha =
      (mMatch (P.map Domino.bottom) true).numAlpha := by
    rw [mMatch_numAlpha, mMatch_numAlpha, List.length_map, List.length_map]
  have hα123 : (finInter (mMatch (P.map Domino.top) false)
      (mMatch (P.map Domino.bottom) true)).numAlpha = (mEq P.length).numAlpha := by
    rw [finInter_numAlpha, mMatch_numAlpha, List.length_map, mEq_numAlpha]
  exact finInter_wf (finInter_wf (mMatch_wf _ false) (mMatch_wf _ true) hα12)
    (mEq_wf P.length) hα123

theorem pcpToFr1TASS_lang (P : List (Domino Bool)) (w : List (Fin (pcpToFr1TASS P).numAlpha)) :
    w ∈ (pcpToFr1TASS P).lang ↔
      ∃ (ks : List (Fin P.length)) (u : List Bool), ks ≠ [] ∧
        w.map (Fin.cast (pcpToFr1TASS_numAlpha P)) = pcpWord P.length ks u u ∧
        u = tops (ks.map P.get) ∧ u = bottoms (ks.map P.get) := by
  have hα12 : (mMatch (P.map Domino.top) false).numAlpha =
      (mMatch (P.map Domino.bottom) true).numAlpha := by
    rw [mMatch_numAlpha, mMatch_numAlpha, List.length_map, List.length_map]
  have hα123 : (finInter (mMatch (P.map Domino.top) false)
      (mMatch (P.map Domino.bottom) true)).numAlpha = (mEq P.length).numAlpha := by
    rw [finInter_numAlpha, mMatch_numAlpha, List.length_map, mEq_numAlpha]
  have hwf12 := finInter_wf (mMatch_wf (P.map Domino.top) false)
    (mMatch_wf (P.map Domino.bottom) true) hα12
  let hlenT : (P.map Domino.top).length = P.length := List.length_map (as := P) Domino.top
  let hlenB : (P.map Domino.bottom).length = P.length := List.length_map (as := P) Domino.bottom
  let w0 : List (Fin (finInter (finInter (mMatch (P.map Domino.top) false)
      (mMatch (P.map Domino.bottom) true)) (mEq P.length)).numAlpha) := w
  have h1 := finInter_lang hwf12 (mEq_wf P.length) hα123 w0
  rw [finInter_lang (mMatch_wf _ false) (mMatch_wf _ true) hα12,
    mMatch_lang, mMatch_lang, mEq_lang] at h1
  simp only [list_map_fin_cast_comp, Bool.false_eq_true, ↓reduceIte] at h1
  change w0 ∈ (finInter (finInter (mMatch (P.map Domino.top) false)
      (mMatch (P.map Domino.bottom) true)) (mEq P.length)).lang ↔ _
  rw [h1]
  constructor
  · rintro ⟨⟨⟨ks₁, u₁, v₁, _, hw₁, hu₁⟩, ⟨ks₂, u₂, v₂, _, hw₂, hv₂⟩⟩, ⟨ks₃, u₃, hne₃, hw₃⟩⟩
    have hw₁' : w0.map (Fin.cast (pcpToFr1TASS_numAlpha P)) =
        pcpWord P.length (ks₁.map (Fin.cast hlenT)) u₁ v₁ := by
      have h := congrArg (List.map (Fin.cast (by omega :
        (P.map Domino.top).length + 3 = P.length + 3))) hw₁
      rw [list_map_fin_cast_comp, pcpWord_cast_len hlenT] at h
      exact h
    have hw₂' : w0.map (Fin.cast (pcpToFr1TASS_numAlpha P)) =
        pcpWord P.length (ks₂.map (Fin.cast hlenB)) u₂ v₂ := by
      have h := congrArg (List.map (Fin.cast (by omega :
        (P.map Domino.bottom).length + 3 = P.length + 3))) hw₂
      rw [list_map_fin_cast_comp, pcpWord_cast_len hlenB] at h
      exact h
    have ⟨hks₁, hu₁₃, _⟩ := pcpWord_injective (hw₁'.symm.trans hw₃)
    have ⟨hks₂, _, hv₂₃⟩ := pcpWord_injective (hw₂'.symm.trans hw₃)
    have hks₁_back : ks₁ = ks₃.map (Fin.cast hlenT.symm) := by
      rw [← hks₁, List.map_map]
      have hcomp : Fin.cast hlenT.symm ∘ Fin.cast hlenT = id := by
        funext i; exact Fin.ext rfl
      rw [hcomp, List.map_id]
    have hks₂_back : ks₂ = ks₃.map (Fin.cast hlenB.symm) := by
      rw [← hks₂, List.map_map]
      have hcomp : Fin.cast hlenB.symm ∘ Fin.cast hlenB = id := by
        funext i; exact Fin.ext rfl
      rw [hcomp, List.map_id]
    refine ⟨ks₃, u₃, hne₃, hw₃, ?_, ?_⟩
    · rw [← hu₁₃, hu₁, hks₁_back, flatMap_map_top]
    · rw [← hv₂₃, hv₂, hks₂_back, flatMap_map_bottom]
  · rintro ⟨ks, u, hne, hw, htop, hbot⟩
    have hne_top : ks.map (Fin.cast hlenT.symm) ≠ [] := by
      intro h; exact hne (List.map_eq_nil_iff.mp h)
    have hne_bot : ks.map (Fin.cast hlenB.symm) ≠ [] := by
      intro h; exact hne (List.map_eq_nil_iff.mp h)
    refine ⟨⟨⟨ks.map (Fin.cast hlenT.symm), u, u, hne_top, ?_, ?_⟩,
      ⟨ks.map (Fin.cast hlenB.symm), u, u, hne_bot, ?_, ?_⟩⟩,
      ⟨ks, u, hne, hw⟩⟩
    · have h := congrArg (List.map (Fin.cast (by omega :
        P.length + 3 = (P.map Domino.top).length + 3))) hw
      rw [list_map_fin_cast_comp, pcpWord_cast_len hlenT.symm] at h
      exact h
    · rw [flatMap_map_top]; exact htop
    · have h := congrArg (List.map (Fin.cast (by omega :
        P.length + 3 = (P.map Domino.bottom).length + 3))) hw
      rw [list_map_fin_cast_comp, pcpWord_cast_len hlenB.symm] at h
      exact h
    · rw [flatMap_map_bottom]; exact hbot

/-- Correctness of the PCP reduction (`main.tex:645`): a binary PCP instance `P` is solvable iff
`(pcpToFr1TASS P).lang ≠ 0`. -/
theorem solvable_iff_pcpToFr1TASS_ne_zero (P : List (Domino Bool)) :
    Solvable P ↔ (pcpToFr1TASS P).lang ≠ 0 := by
  rw [solvable_iff_exists_indices]
  constructor
  · rintro ⟨ks, hne, heq⟩
    let u := tops (ks.map P.get)
    let w : List (Fin (pcpToFr1TASS P).numAlpha) :=
      (pcpWord P.length ks u u).map (Fin.cast (pcpToFr1TASS_numAlpha P).symm)
    have hw_mem : w ∈ (pcpToFr1TASS P).lang := by
      rw [pcpToFr1TASS_lang]
      refine ⟨ks, u, hne, ?_, rfl, heq⟩
      dsimp only [w]
      rw [list_map_fin_cast_comp]
      change (pcpWord P.length ks u u).map id = _
      exact List.map_id _
    intro hzero
    rw [hzero] at hw_mem
    exact hw_mem
  · intro hne_zero
    have hex : ∃ w : List (Fin (pcpToFr1TASS P).numAlpha), w ∈ (pcpToFr1TASS P).lang := by
      by_contra h
      push Not at h
      apply hne_zero
      ext w
      exact iff_of_false (h w) id
    obtain ⟨w, hw⟩ := hex
    rw [pcpToFr1TASS_lang] at hw
    obtain ⟨ks, u, hne, _, htop, hbot⟩ := hw
    exact ⟨ks, hne, htop.symm.trans hbot⟩

theorem not_solvable_iff_pcpToFr1TASS_eq_zero (P : List (Domino Bool)) :
    ¬ Solvable P ↔ (pcpToFr1TASS P).lang = 0 := by
  rw [solvable_iff_pcpToFr1TASS_ne_zero, not_ne_iff]

theorem not_solvable_iff_sameLang_empty (P : List (Domino Bool)) :
    ¬ Solvable P ↔
      (pcpToFr1TASS P).SameLang (emptyFinFr1TASS (pcpToFr1TASS P).numAlpha) := by
  rw [not_solvable_iff_pcpToFr1TASS_eq_zero, FinFr1TASS.sameLang_iff]
  constructor
  · intro hzero
    refine ⟨(emptyFinFr1TASS_numAlpha _).symm, fun w => ?_⟩
    rw [hzero, emptyFinFr1TASS_lang]
    rfl
  · rintro ⟨_, hw⟩
    ext w
    have h := hw w
    rw [emptyFinFr1TASS_lang] at h
    exact h

theorem not_solvable_iff_compl_eq_top (P : List (Domino Bool)) :
    ¬ Solvable P ↔ (finCompl (pcpToFr1TASS P)).lang = ⊤ := by
  rw [not_solvable_iff_pcpToFr1TASS_eq_zero, finCompl_lang_eq_top_iff (pcpToFr1TASS_wf P)]

/-! ### Non-vacuity witnesses for `pcpToFr1TASS` -/

/-- Concrete solvable PCP instance whose reduced `FinFr1TASS` has non-empty language. -/
theorem pcpToFr1TASS_witness_solvable :
    (pcpToFr1TASS [⟨[true], [true]⟩]).lang ≠ 0 := by
  rw [← solvable_iff_pcpToFr1TASS_ne_zero]
  exact ⟨[⟨[true], [true]⟩], by simp, by simp, by simp [tops, bottoms]⟩

/-- Concrete unsolvable PCP instance whose reduced `FinFr1TASS` has empty language. -/
theorem pcpToFr1TASS_witness_unsolvable :
    (pcpToFr1TASS [⟨[true], [false]⟩]).lang = 0 := by
  rw [← not_solvable_iff_pcpToFr1TASS_eq_zero]
  rintro ⟨ds, hne, hmem, heq⟩
  cases ds with
  | nil => exact hne rfl
  | cons d ds' =>
    have hd : d = ⟨[true], [false]⟩ := List.mem_singleton.mp (hmem d List.mem_cons_self)
    subst hd
    simp [tops, bottoms] at heq

/-! ### Undecidability of emptiness, equivalence, and universality (`main.tex:645`) -/

private theorem not_computablePred_not_solvable_bool :
    ¬ ComputablePred (fun P : List (Domino Bool) => ¬ Solvable P) := by
  intro h
  rcases ComputablePred.computable_iff.1 h with ⟨g, hg, heq⟩
  apply not_computablePred_solvable_bool
  refine ComputablePred.computable_iff.2 ⟨fun P => !(g P), Primrec.not.to_comp.comp hg, ?_⟩
  funext P
  have hP : (¬ Solvable P) = (g P = true) := congrFun heq P
  apply propext
  by_cases hgP : g P = true
  · have hns : ¬ Solvable P := hP ▸ hgP
    simp [hgP, hns]
  · have hgF : g P = false := Bool.eq_false_iff.mpr hgP
    have hs : Solvable P := by
      by_contra hns
      exact hgP (hP ▸ hns)
    simp [hgF, hs]

/-- **Emptiness is undecidable** for freezing 1-tag systems with states (`main.tex:645`). -/
theorem theorem_emptiness_undecidable :
    ¬ ComputablePred (fun M : FinFr1TASS => M.lang = 0) := by
  intro h
  exact not_computablePred_not_solvable_bool
    (ComputablePred.computable_of_manyOneReducible
      ⟨pcpToFr1TASS, primrec_pcpToFr1TASS.to_comp, not_solvable_iff_pcpToFr1TASS_eq_zero⟩ h)

/-- **Emptiness is undecidable** even restricted to well-formed freezing 1-tag systems with states
(`main.tex:645`). -/
theorem theorem_emptiness_wf_undecidable :
    ¬ ComputablePred (fun M : FinFr1TASS => M.WellFormed ∧ M.lang = 0) := by
  intro h
  refine not_computablePred_not_solvable_bool
    (ComputablePred.computable_of_manyOneReducible
      ⟨pcpToFr1TASS, primrec_pcpToFr1TASS.to_comp, fun P => ?_⟩ h)
  dsimp only
  rw [not_solvable_iff_pcpToFr1TASS_eq_zero]
  exact ⟨fun h0 => ⟨pcpToFr1TASS_wf P, h0⟩, fun h0 => h0.2⟩

/-- **Language equivalence is undecidable** for freezing 1-tag systems with states
(`main.tex:645`). -/
theorem theorem_equivalence_undecidable :
    ¬ ComputablePred (fun p : FinFr1TASS × FinFr1TASS => p.1.SameLang p.2) := by
  intro h
  have hf : Computable (fun P : List (Domino Bool) =>
      (pcpToFr1TASS P, emptyFinFr1TASS (pcpToFr1TASS P).numAlpha)) :=
    (primrec_pcpToFr1TASS.pair
      (primrec_emptyFinFr1TASS.comp (primrec_numAlpha.comp primrec_pcpToFr1TASS))).to_comp
  exact not_computablePred_not_solvable_bool
    (ComputablePred.computable_of_manyOneReducible
      ⟨_, hf, not_solvable_iff_sameLang_empty⟩ h)

/-- **Language equivalence is undecidable** even restricted to pairs of well-formed freezing 1-tag
systems with states (`main.tex:645`). -/
theorem theorem_equivalence_wf_undecidable :
    ¬ ComputablePred (fun p : FinFr1TASS × FinFr1TASS =>
      p.1.WellFormed ∧ p.2.WellFormed ∧ p.1.SameLang p.2) := by
  intro h
  have hf : Computable (fun P : List (Domino Bool) =>
      (pcpToFr1TASS P, emptyFinFr1TASS (pcpToFr1TASS P).numAlpha)) :=
    (primrec_pcpToFr1TASS.pair
      (primrec_emptyFinFr1TASS.comp (primrec_numAlpha.comp primrec_pcpToFr1TASS))).to_comp
  refine not_computablePred_not_solvable_bool
    (ComputablePred.computable_of_manyOneReducible ⟨_, hf, fun P => ?_⟩ h)
  dsimp only
  rw [not_solvable_iff_sameLang_empty]
  exact ⟨fun hs => ⟨pcpToFr1TASS_wf P, emptyFinFr1TASS_wf _, hs⟩, fun hs => hs.2.2⟩

/-- **Universality is undecidable** for freezing 1-tag systems with states (`main.tex:645`). -/
theorem theorem_universality_undecidable :
    ¬ ComputablePred (fun M : FinFr1TASS => M.lang = ⊤) := by
  intro h
  have hf : Computable (fun P : List (Domino Bool) => finCompl (pcpToFr1TASS P)) :=
    (primrec_finCompl.comp primrec_pcpToFr1TASS).to_comp
  exact not_computablePred_not_solvable_bool
    (ComputablePred.computable_of_manyOneReducible ⟨_, hf, not_solvable_iff_compl_eq_top⟩ h)

/-- **Universality is undecidable** even restricted to well-formed freezing 1-tag systems with
states (`main.tex:645`). -/
theorem theorem_universality_wf_undecidable :
    ¬ ComputablePred (fun M : FinFr1TASS => M.WellFormed ∧ M.lang = ⊤) := by
  intro h
  have hf : Computable (fun P : List (Domino Bool) => finCompl (pcpToFr1TASS P)) :=
    (primrec_finCompl.comp primrec_pcpToFr1TASS).to_comp
  refine not_computablePred_not_solvable_bool
    (ComputablePred.computable_of_manyOneReducible ⟨_, hf, fun P => ?_⟩ h)
  dsimp only
  rw [not_solvable_iff_compl_eq_top]
  exact ⟨fun ht => ⟨finCompl_wf (pcpToFr1TASS_wf P), ht⟩, fun ht => ht.2⟩

/-! ### Minimization impossibility (`main.tex:647-651`) -/

/-- Number of defined transitions in the transition table of a `FinFr1TASS`. -/
@[expose] def FinFr1TASS.numTransitions (M : FinFr1TASS) : ℕ :=
  (M.delta.map (fun row => (row.filter Option.isSome).length)).sum

/-- `B` is state-minimal: well-formed and having the fewest states among all well-formed freezing
1TASSs accepting the same language. -/
@[expose] def FinFr1TASS.IsMinStates (B : FinFr1TASS) : Prop :=
  B.WellFormed ∧ ∀ C : FinFr1TASS, C.WellFormed → C.SameLang B → B.numStates ≤ C.numStates

/-- `B` is transition-minimal: well-formed and having the fewest defined transitions among all
well-formed freezing 1TASSs accepting the same language. -/
@[expose] def FinFr1TASS.IsMinTrans (B : FinFr1TASS) : Prop :=
  B.WellFormed ∧ ∀ C : FinFr1TASS, C.WellFormed → C.SameLang B →
    B.numTransitions ≤ C.numTransitions

/-- `B` is minimal with respect to fewest states and, breaking ties, fewest defined transitions. -/
@[expose] def FinFr1TASS.IsMinStatesAndTrans (B : FinFr1TASS) : Prop :=
  B.WellFormed ∧ ∀ C : FinFr1TASS, C.WellFormed → C.SameLang B →
    B.numStates < C.numStates ∨ (B.numStates = C.numStates ∧ B.numTransitions ≤ C.numTransitions)

/-- Non-vacuity of `FinFr1TASS.IsMinStates`: every well-formed `FinFr1TASS` has a state-minimal
equivalent `FinFr1TASS`. -/
theorem exists_isMinStates {A : FinFr1TASS} (hA : A.WellFormed) :
    ∃ B : FinFr1TASS, B.IsMinStates ∧ A.SameLang B := by
  classical
  have hrefl : A.SameLang A := FinFr1TASS.sameLang_iff.mpr ⟨rfl, fun w => by simp⟩
  have hex : ∃ n : ℕ, ∃ B : FinFr1TASS, B.WellFormed ∧ A.SameLang B ∧ B.numStates = n :=
    ⟨A.numStates, A, hA, hrefl, rfl⟩
  let n₀ := Nat.find hex
  obtain ⟨B, hB_wf, hAB, hB_st⟩ := Nat.find_spec hex
  refine ⟨B, ⟨hB_wf, fun C hC_wf hCB => ?_⟩, hAB⟩
  rw [hB_st]
  exact Nat.find_min' hex ⟨C, hC_wf, hAB.trans hCB.symm, rfl⟩

/-- Non-vacuity of `FinFr1TASS.IsMinTrans`: every well-formed `FinFr1TASS` has a
transition-minimal equivalent `FinFr1TASS`. -/
theorem exists_isMinTrans {A : FinFr1TASS} (hA : A.WellFormed) :
    ∃ B : FinFr1TASS, B.IsMinTrans ∧ A.SameLang B := by
  classical
  have hrefl : A.SameLang A := FinFr1TASS.sameLang_iff.mpr ⟨rfl, fun w => by simp⟩
  have hex : ∃ n : ℕ, ∃ B : FinFr1TASS, B.WellFormed ∧ A.SameLang B ∧ B.numTransitions = n :=
    ⟨A.numTransitions, A, hA, hrefl, rfl⟩
  let n₀ := Nat.find hex
  obtain ⟨B, hB_wf, hAB, hB_tr⟩ := Nat.find_spec hex
  refine ⟨B, ⟨hB_wf, fun C hC_wf hCB => ?_⟩, hAB⟩
  rw [hB_tr]
  exact Nat.find_min' hex ⟨C, hC_wf, hAB.trans hCB.symm, rfl⟩

/-- Non-vacuity of `FinFr1TASS.IsMinStatesAndTrans`: every well-formed `FinFr1TASS` has a
lexicographically state-and-transition-minimal equivalent `FinFr1TASS`. -/
theorem exists_isMinStatesAndTrans {A : FinFr1TASS} (hA : A.WellFormed) :
    ∃ B : FinFr1TASS, B.IsMinStatesAndTrans ∧ A.SameLang B := by
  classical
  obtain ⟨B₀, hB₀_min, hAB₀⟩ := exists_isMinStates hA
  have hex : ∃ t : ℕ, ∃ B : FinFr1TASS, B.WellFormed ∧ A.SameLang B ∧
      B.numStates = B₀.numStates ∧ B.numTransitions = t :=
    ⟨B₀.numTransitions, B₀, hB₀_min.1, hAB₀, rfl, rfl⟩
  obtain ⟨B, hB_wf, hAB, hB_st, hB_tr⟩ := Nat.find_spec hex
  refine ⟨B, ⟨hB_wf, fun C hC_wf hCB => ?_⟩, hAB⟩
  have hAC : A.SameLang C := hAB.trans hCB.symm
  have hle_st : B.numStates ≤ C.numStates := by
    rw [hB_st]
    exact hB₀_min.2 C hC_wf (hAC.symm.trans hAB₀)
  rcases Nat.lt_or_eq_of_le hle_st with hlt | heq
  · exact Or.inl hlt
  · refine Or.inr ⟨heq, ?_⟩
    rw [hB_tr]
    exact Nat.find_min' hex ⟨C, hC_wf, hAC, heq.symm.trans hB_st, rfl⟩

/-- **Minimization impossibility** (`main.tex:647-651`, general form): for *any* minimality
predicate `IsMin` on `FinFr1TASS`, the following two statements cannot both hold:
1. For every well-formed freezing 1TASS `A`, any two minimal equivalent well-formed freezing
   1TASSs are isomorphic up to renaming states (`FinFr1TASS.StateIso`).
2. There is a computable minimization algorithm producing for every well-formed `A` a minimal
   equivalent well-formed freezing 1TASS. -/
theorem theorem_minimization_impossibility_general (IsMin : FinFr1TASS → Prop) :
    ¬ ((∀ A : FinFr1TASS, A.WellFormed →
          ∀ B₁ B₂ : FinFr1TASS,
            B₁.WellFormed → B₂.WellFormed →
            IsMin B₁ → IsMin B₂ →
            A.SameLang B₁ → A.SameLang B₂ →
            B₁.StateIso B₂) ∧
        (∃ f : FinFr1TASS → FinFr1TASS, Computable f ∧
          ∀ A : FinFr1TASS, A.WellFormed →
            (f A).WellFormed ∧ IsMin (f A) ∧ A.SameLang (f A))) := by
  rintro ⟨huniq, f, hf_comp, hf_spec⟩
  have hiff : ∀ A₁ A₂ : FinFr1TASS, A₁.WellFormed → A₂.WellFormed →
      (A₁.SameLang A₂ ↔ (f A₁).StateIso (f A₂)) := by
    intro A₁ A₂ h₁ h₂
    obtain ⟨h1_wf, h1_min, h1_eq⟩ := hf_spec A₁ h₁
    obtain ⟨h2_wf, h2_min, h2_eq⟩ := hf_spec A₂ h₂
    constructor
    · intro h12
      exact huniq A₁ h₁ (f A₁) (f A₂) h1_wf h2_wf h1_min h2_min h1_eq (h12.trans h2_eq)
    · intro hiso
      exact (h1_eq.trans (hiso.sameLang h1_wf h2_wf)).trans h2_eq.symm
  have hred : (fun P : List (Domino Bool) => ¬ Solvable P) ≤₀
      (fun p : FinFr1TASS × FinFr1TASS => p.1.StateIso p.2) := by
    refine ⟨fun P => (f (pcpToFr1TASS P), f (emptyFinFr1TASS (pcpToFr1TASS P).numAlpha)),
      (hf_comp.comp primrec_pcpToFr1TASS.to_comp).pair
        (hf_comp.comp (primrec_emptyFinFr1TASS.comp
          (primrec_numAlpha.comp primrec_pcpToFr1TASS)).to_comp),
      fun P => ?_⟩
    dsimp only
    rw [not_solvable_iff_sameLang_empty]
    exact hiff _ _ (pcpToFr1TASS_wf P) (emptyFinFr1TASS_wf _)
  have hcompIso : ComputablePred (fun p : FinFr1TASS × FinFr1TASS => p.1.StateIso p.2) := by
    rcases primrecRel_stateIso with ⟨hdec, hpr⟩
    exact ⟨hdec, hpr.to_comp⟩
  exact not_computablePred_not_solvable_bool
    (ComputablePred.computable_of_manyOneReducible hred hcompIso)

/-- **Minimization impossibility for state-minimal freezing 1TASSs** (`main.tex:647-651`). -/
theorem theorem_minimization_impossibility_states :
    ¬ ((∀ A : FinFr1TASS, A.WellFormed →
          ∀ B₁ B₂ : FinFr1TASS,
            B₁.IsMinStates → B₂.IsMinStates →
            A.SameLang B₁ → A.SameLang B₂ →
            B₁.StateIso B₂) ∧
        (∃ f : FinFr1TASS → FinFr1TASS, Computable f ∧
          ∀ A : FinFr1TASS, A.WellFormed →
            (f A).IsMinStates ∧ A.SameLang (f A))) := by
  rintro ⟨huniq, f, hf_comp, hf_spec⟩
  exact theorem_minimization_impossibility_general FinFr1TASS.IsMinStates
    ⟨fun A hA B₁ B₂ _ _ h1 h2 hs1 hs2 => huniq A hA B₁ B₂ h1 h2 hs1 hs2,
     f, hf_comp, fun A hA => ⟨(hf_spec A hA).1.1, (hf_spec A hA).1, (hf_spec A hA).2⟩⟩

/-- **Minimization impossibility for transition-minimal freezing 1TASSs** (`main.tex:647-651`). -/
theorem theorem_minimization_impossibility_trans :
    ¬ ((∀ A : FinFr1TASS, A.WellFormed →
          ∀ B₁ B₂ : FinFr1TASS,
            B₁.IsMinTrans → B₂.IsMinTrans →
            A.SameLang B₁ → A.SameLang B₂ →
            B₁.StateIso B₂) ∧
        (∃ f : FinFr1TASS → FinFr1TASS, Computable f ∧
          ∀ A : FinFr1TASS, A.WellFormed →
            (f A).IsMinTrans ∧ A.SameLang (f A))) := by
  rintro ⟨huniq, f, hf_comp, hf_spec⟩
  exact theorem_minimization_impossibility_general FinFr1TASS.IsMinTrans
    ⟨fun A hA B₁ B₂ _ _ h1 h2 hs1 hs2 => huniq A hA B₁ B₂ h1 h2 hs1 hs2,
     f, hf_comp, fun A hA => ⟨(hf_spec A hA).1.1, (hf_spec A hA).1, (hf_spec A hA).2⟩⟩

/-- **Minimization impossibility for state-and-transition-minimal freezing 1TASSs**
(`main.tex:647-651`). -/
theorem theorem_minimization_impossibility_states_trans :
    ¬ ((∀ A : FinFr1TASS, A.WellFormed →
          ∀ B₁ B₂ : FinFr1TASS,
            B₁.IsMinStatesAndTrans → B₂.IsMinStatesAndTrans →
            A.SameLang B₁ → A.SameLang B₂ →
            B₁.StateIso B₂) ∧
        (∃ f : FinFr1TASS → FinFr1TASS, Computable f ∧
          ∀ A : FinFr1TASS, A.WellFormed →
            (f A).IsMinStatesAndTrans ∧ A.SameLang (f A))) := by
  rintro ⟨huniq, f, hf_comp, hf_spec⟩
  exact theorem_minimization_impossibility_general FinFr1TASS.IsMinStatesAndTrans
    ⟨fun A hA B₁ B₂ _ _ h1 h2 hs1 hs2 => huniq A hA B₁ B₂ h1 h2 hs1 hs2,
     f, hf_comp, fun A hA => ⟨(hf_spec A hA).1.1, (hf_spec A hA).1, (hf_spec A hA).2⟩⟩

end Papers.arxiv_2309_02753
