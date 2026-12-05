module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anantha Padmanabha, Luc Segoufin, Cristina
   Sirangelo, "A Dichotomy in the Complexity of Consistent Query Answering for Two Atom Queries
   With Self-Join", arXiv:2309.12059, https://arxiv.org/abs/2309.12059, DOI:
   https://doi.org/10.1145/3651137. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12059.ForkGadget
public import Papers.arxiv_2309_12059.Complexity
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Complexity.Problems.ThreeSATThree
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.List.Nodup

/-!
# Fork-tripaths and `coNP`-hardness (Section 9)

This module proves `Lemma 9.2` (`lemma-conp proof`) and the nice-tripath core of `Theorem 9.1`
(`theorem-conp hardness`, `main.tex:938-1033`) by showing that `forkDB` is a polynomial-time
reduction from `ThreeSATThree` to `(CertainLang q)ᶜ`.

## Main results

* `lemma_conp_proof` (`Lemma 9.2`): for every 3-SAT formula `φ` in which every variable occurs at
  most three times, `φ.Satisfiable ↔ ¬Certain q (forkDB T x y z c₀ c₁ c₂ φ).toFinset`.
* `theorem_conp_hardness_of_nice`: if a `TwoWayDet` query `q` admits a nice fork-tripath over `ℕ`,
  then `CertainLang q` is `coNP`-complete.
-/

public section

namespace Papers.arxiv_2309_12059

open Turing.MultiTapeTM Cslib.Complexity Cslib.Logic.PL

/-! ### `Lemma 9.2` (`lemma-conp proof`): correctness of `forkDB` -/

/-- Helper for the fallback database `[T.d, T.e]`: it always satisfies `Certain q`. -/
theorem certain_pair_de {S : Schema} {q : Query S} (T : Tripath (α := ℕ) q) :
    Certain q ([T.d, T.e] : List (Fact ℕ S.arity)).toFinset := by
  intro r hr
  have hde_ne : ¬KeyEq S T.d T.e := fun hkeq => by
    have h1 := slotKey_left T (i := 0) (by have := T.left_len; omega)
    have h2 := slotKey_stem T (i := T.stem.length - 1) (by have := T.stem_len; omega)
    have := slotKey_inj T (hkeq ▸ h1) h2; simp at this
  have hd_r : T.d ∈ r := by
    obtain ⟨a, ha_r, hkeq⟩ := (isRepair_iff.mp hr).2.2 T.d (by simp)
    have ha_m := (isRepair_iff.mp hr).1 ha_r
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at ha_m
    rcases ha_m with rfl | rfl
    · exact ha_r
    · exact absurd hkeq hde_ne
  have he_r : T.e ∈ r := by
    obtain ⟨a, ha_r, hkeq⟩ := (isRepair_iff.mp hr).2.2 T.e (by simp)
    have ha_m := (isRepair_iff.mp hr).1 ha_r
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at ha_m
    rcases ha_m with rfl | rfl
    · exact absurd hkeq.symm hde_ne
    · exact ha_r
  exact ⟨T.d, hd_r, T.e, he_r, T.center_de⟩

/-- `Lemma 9.2` (`lemma-conp proof`, `main.tex:1028-1032`): for a `TwoWayDet` query `q` with a nice
fork-tripath `T` (witnessed by `x, y, z, c₀, c₁, c₂`), a 3-SAT formula `φ` in which every variable
occurs at most three times is satisfiable iff `D[φ] ⊭ certain(q)`. -/
theorem lemma_conp_proof {S : Schema} {q : Query S} (htwd : TwoWayDet q)
    (T : Tripath (α := ℕ) q) (hfork : T.IsForkTripath)
    {x y z c₀ c₁ c₂ : ℕ}
    (hx_d : x ∈ key S T.d) (hz_f : z ∈ key S T.f)
    (hx0 : x ∉ key S T.u₀) (hx1 : x ∉ key S T.u₁) (hx2 : x ∉ key S T.u₂)
    (hy0 : y ∉ key S T.u₀) (hy1 : y ∉ key S T.u₁) (hy2 : y ∉ key S T.u₂)
    (hz0 : z ∉ key S T.u₀) (hz1 : z ∉ key S T.u₁) (hz2 : z ∉ key S T.u₂)
    (hsn : T.SolutionNice)
    (hcond3 : ∀ a ∈ T.toDatabase, a ≠ T.u₀ → a ≠ T.u₁ → a ≠ T.u₂ →
      x ∈ key S a ∨ y ∈ key S a ∨ z ∈ key S a)
    (hc0 : c₀ ∈ key S T.u₀) (hc0_u : ∀ a ∈ T.toDatabase, a ≠ T.u₀ → c₀ ∉ key S a)
    (hc1 : c₁ ∈ key S T.u₁) (hc1_u : ∀ a ∈ T.toDatabase, a ≠ T.u₁ → c₁ ∉ key S a)
    (hc2 : c₂ ∈ key S T.u₂) (hc2_u : ∀ a ∈ T.toDatabase, a ≠ T.u₂ → c₂ ∉ key S a)
    (φ : CNF ℕ) (hw : ∀ c ∈ φ, c.length ≤ 3) (hcnt : ∀ v, φ.vars.count v ≤ 3) :
    φ.Satisfiable ↔ ¬Certain q (forkDB T x y z c₀ c₁ c₂ φ).toFinset := by
  classical
  have hstruct := tripath_keys_distinct_of_nice T hx_d hz_f hx0 hx1 hx2 hy0 hy1 hy2 hz0 hz1 hz2
    hc0 hc0_u hc1 hc1_u hc2
  rcases hstruct with ⟨hL2, hR2, hu01, hu02, hu12, hc0x, hc0y, hc0z, hc1x, hc1y, hc1z,
    hc2x, hc2y, hc2z, hc01, hc02, hc12⟩
  by_cases hempty : φ.any List.isEmpty = true
  · have hvalid : isValid3SAT3 φ = false :=
      Bool.eq_false_iff.mpr fun h => by
        have hne := (isValid3SAT3_eq_true_iff.mp h).2.2
        rw [hempty] at hne; exact Bool.noConfusion hne
    have hunsat : ¬φ.Satisfiable := by
      rintro ⟨α, hα⟩
      rw [List.any_eq_true] at hempty
      rcases hempty with ⟨c, hc_mem, hc_emp⟩
      rw [List.isEmpty_iff] at hc_emp; subst hc_emp
      have := (List.all_eq_true.mp hα) [] hc_mem; simp [Clause.eval] at this
    have hcert : Certain q (forkDB T x y z c₀ c₁ c₂ φ).toFinset := by
      rw [forkDB_of_invalid T x y z c₀ c₁ c₂ hvalid]; exact certain_pair_de T
    simp [hunsat, hcert]
  · have hvalid : isValid3SAT3 φ = true :=
      isValid3SAT3_eq_true_iff.mpr ⟨hw, hcnt, Bool.eq_false_iff.mpr hempty⟩
    have hnonempty : ∀ c ∈ φ, c ≠ [] := fun c hc hnil =>
      hempty (List.any_eq_true.mpr ⟨c, hc, by simp [hnil]⟩)
    let occs := allLitOccs φ
    let D := (forkDB T x y z c₀ c₁ c₂ φ).toFinset
    have hD_eq : D = (occs.flatMap (occFacts T x y z c₀ c₁ c₂ occs)).toFinset := by
      dsimp only [D]; rw [forkDB_of_valid T x y z c₀ c₁ c₂ hvalid]
    constructor
    · -- Forward direction: `φ.Satisfiable → ¬Certain q D`
      rintro ⟨α, hα⟩
      have hchoose_ex : ∀ (ci : ℕ) (hc : ci < φ.length),
          ∃ (li : ℕ) (hl : li < (φ[ci]'hc).length),
            Literal.eval α ((φ[ci]'hc)[li]'hl) = true := by
        intro ci hc
        have hc_ev := (List.all_eq_true.mp hα) (φ[ci]'hc) (List.getElem_mem hc)
        rw [Clause.eval, List.any_eq_true] at hc_ev
        rcases hc_ev with ⟨lit, hlit_mem, hlit_ev⟩
        rcases List.mem_iff_getElem.mp hlit_mem with ⟨li, hl, rfl⟩
        exact ⟨li, hl, hlit_ev⟩
      let chosenLi (ci : ℕ) : ℕ := if hc : ci < φ.length then (hchoose_ex ci hc).choose else 0
      have hchosen_lt : ∀ (ci : ℕ) (hc : ci < φ.length), chosenLi ci < (φ[ci]'hc).length :=
        fun ci hc => by simp only [chosenLi, hc,
          ↓reduceDIte]; exact (hchoose_ex ci hc).choose_spec.1
      have hchosen_ev : ∀ (ci : ℕ) (hc : ci < φ.length),
          Literal.eval α ((φ[ci]'hc)[chosenLi ci]'(hchosen_lt ci hc)) = true :=
        fun ci hc => by simp only [chosenLi, hc,
          ↓reduceDIte]; exact (hchoose_ex ci hc).choose_spec.2
      let pickOcc (occ : LitOcc) : List (Fact ℕ S.arity) :=
        let σ := copySubst x y z c₀ c₁ c₂ occs occ
        if Literal.eval α occ.2 then
          (if occ.1.2 == chosenLi occ.1.1 then [σ ∘ T.u₀] else []) ++
          (T.stem.tail.map fun p => σ ∘ p.1) ++
          ((T.leftBranch.take (T.leftBranch.length - 1)).map fun p => σ ∘ p.1) ++
          ((T.rightBranch.take (T.rightBranch.length - 1)).map fun p => σ ∘ p.1) ++
          (if !(c₁IsShared occs occ) then [dummyFact S 0 occ.1.1 occ.1.2 (σ ∘ T.u₁)] else []) ++
          (if !(c₂IsShared occs occ) then [dummyFact S 1 occ.1.1 occ.1.2 (σ ∘ T.u₂)] else [])
        else
          (T.stem.tail.map fun p => σ ∘ p.2) ++
          (T.leftBranch.map fun p => σ ∘ p.2) ++
          (T.rightBranch.map fun p => σ ∘ p.2)
      -- Deterministic canonical fact chosen in `pickOcc occ` at block slot `s`.
      let canonicalPick (occ : LitOcc) (s : Fin 3 × ℕ) : Fact ℕ S.arity :=
        let σ := copySubst x y z c₀ c₁ c₂ occs occ
        match s with
        | (0, 0) => σ ∘ T.u₀
        | (0, i + 1) =>
          if hi : i + 1 < T.stem.length then
            if Literal.eval α occ.2 then σ ∘ (T.stem[i + 1]'hi).1 else σ ∘ (T.stem[i + 1]'hi).2
          else σ ∘ T.u₀
        | (1, i) =>
          if hi : i + 1 < T.leftBranch.length then
            if Literal.eval α occ.2 then σ ∘ (T.leftBranch[i]'(by omega)).1
            else σ ∘ (T.leftBranch[i]'(by omega)).2
          else if Literal.eval α occ.2 then
            dummyFact S 0 occ.1.1 occ.1.2 (σ ∘ T.u₁)
          else σ ∘ T.u₁
        | (2, i) =>
          if hi : i + 1 < T.rightBranch.length then
            if Literal.eval α occ.2 then σ ∘ (T.rightBranch[i]'(by omega)).1
            else σ ∘ (T.rightBranch[i]'(by omega)).2
          else if Literal.eval α occ.2 then
            dummyFact S 1 occ.1.1 occ.1.2 (σ ∘ T.u₂)
          else σ ∘ T.u₂
      let r : Database ℕ S.arity := (occs.flatMap pickOcc).toFinset
      -- Single clean specification for every `a ∈ pickOcc occ`!
      have hpick_spec : ∀ occ a, a ∈ pickOcc occ →
          a ∈ occFacts T x y z c₀ c₁ c₂ occs occ ∧
          ∃ (a₀ : Fact ℕ S.arity) (s : Fin 3 × ℕ),
            a₀ ∈ T.toDatabase ∧ KeyEq S a (copySubst x y z c₀ c₁ c₂ occs occ ∘ a₀) ∧
            slotKey T s = some (bkey S a₀) ∧ a = canonicalPick occ s ∧
            (a₀ = T.u₀ → Literal.eval α occ.2 = true ∧ occ.1.2 = chosenLi occ.1.1) ∧
            (a₀ = T.u₁ → Literal.eval α occ.2 = false ∨ c₁IsShared occs occ = false) ∧
            (a₀ = T.u₂ → Literal.eval α occ.2 = false ∨ c₂IsShared occs occ = false) := by
        intro occ a ha
        have hne_u012 : ∀ s a₀, slotKey T s = some (bkey S a₀) →
            s ≠ (0, 0) → s ≠ (1, T.leftBranch.length - 1) → s ≠ (2, T.rightBranch.length - 1) →
            a₀ ≠ T.u₀ ∧ a₀ ≠ T.u₁ ∧ a₀ ≠ T.u₂ :=
          fun _ _ hs h0 h1 h2 => nonterminal_of_slot T hs h0 h1 h2
        by_cases hev : Literal.eval α occ.2 = true
        · simp only [pickOcc, hev, ↓reduceIte, List.mem_append] at ha
          rcases ha with ((((hroot | hst) | hL) | hR) | hd1) | hd2
          · split_ifs at hroot with hch
            · simp only [beq_iff_eq] at hch
              simp only [List.mem_singleton] at hroot; subst hroot
              refine ⟨?_, T.u₀, (0, 0), T.u₀_mem_toDatabase, rfl,
                slotKey_stem T (i := 0) (by have := T.stem_len; omega),
                rfl,
                fun _ => ⟨hev, hch⟩, fun h => absurd h hu01, fun h => absurd h hu02⟩
              exact mem_occFacts_iff.mpr (Or.inl ⟨T.u₀, T.u₀_mem_toDatabase, rfl⟩)
            · simp at hroot
          · rcases List.mem_map.mp hst with ⟨p, hp, rfl⟩
            rcases List.mem_iff_getElem.mp hp with ⟨k, hk, rfl⟩
            rw [List.length_tail] at hk; rw [List.getElem_tail]
            have hk1 : k + 1 < T.stem.length := by omega
            have hnt := hne_u012 (0, k + 1) _ (slotKey_stem T hk1) (by simp) (by simp) (by simp)
            refine ⟨?_, (T.stem[k + 1]'hk1).1, (0, k + 1), stem_fst_mem_toDatabase T hk1, rfl,
              slotKey_stem T hk1,
              by dsimp only [canonicalPick]; simp only [hk1, ↓reduceDIte, hev, ↓reduceIte],
              fun h => absurd h hnt.1, fun h => absurd h hnt.2.1, fun h => absurd h hnt.2.2⟩
            exact mem_occFacts_iff.mpr (Or.inl ⟨_, stem_fst_mem_toDatabase T hk1, rfl⟩)
          · rcases List.mem_map.mp hL with ⟨p, hp, rfl⟩
            rcases List.mem_iff_getElem.mp hp with ⟨k, hk, rfl⟩
            rw [List.length_take] at hk; rw [List.getElem_take]
            have hk1 : k + 1 < T.leftBranch.length := by omega
            have hsk : slotKey T (1, k) = some (bkey S (T.leftBranch[k]'(by omega)).1) :=
              (T.left_blocks k (by omega) hk1).1.symm ▸ slotKey_left T (by omega)
            have hnt := hne_u012 (1, k) _ hsk (by simp) (by simp; omega) (by simp)
            refine ⟨?_, (T.leftBranch[k]'(by omega)).1, (1, k), left_fst_mem_toDatabase T hk1, rfl,
              hsk, by dsimp only [canonicalPick]; simp only [hk1, ↓reduceDIte, hev, ↓reduceIte],
              fun h => absurd h hnt.1, fun h => absurd h hnt.2.1, fun h => absurd h hnt.2.2⟩
            exact mem_occFacts_iff.mpr (Or.inl ⟨_, left_fst_mem_toDatabase T hk1, rfl⟩)
          · rcases List.mem_map.mp hR with ⟨p, hp, rfl⟩
            rcases List.mem_iff_getElem.mp hp with ⟨k, hk, rfl⟩
            rw [List.length_take] at hk; rw [List.getElem_take]
            have hk1 : k + 1 < T.rightBranch.length := by omega
            have hsk : slotKey T (2, k) = some (bkey S (T.rightBranch[k]'(by omega)).1) :=
              (T.right_blocks k (by omega) hk1).1.symm ▸ slotKey_right T (by omega)
            have hnt := hne_u012 (2, k) _ hsk (by simp) (by simp) (by simp; omega)
            refine ⟨?_, (T.rightBranch[k]'(by omega)).1, (2, k), right_fst_mem_toDatabase T hk1,
              rfl, hsk,
              by dsimp only [canonicalPick]; simp only [hk1, ↓reduceDIte, hev, ↓reduceIte],
              fun h => absurd h hnt.1, fun h => absurd h hnt.2.1, fun h => absurd h hnt.2.2⟩
            exact mem_occFacts_iff.mpr (Or.inl ⟨_, right_fst_mem_toDatabase T hk1, rfl⟩)
          · split_ifs at hd1 with hsh
            · simp only [Bool.not_eq_true'] at hsh
              simp only [List.mem_singleton] at hd1; subst hd1
              refine ⟨?_, T.u₁, (1, T.leftBranch.length - 1), T.u₁_mem_toDatabase,
                bkey_dummyFact_eq S _ _ _ _,
                slotKey_left T (i := T.leftBranch.length - 1) (by omega),
                by
                  dsimp only [canonicalPick]
                  simp only [show ¬(T.leftBranch.length - 1 + 1 < T.leftBranch.length) by omega,
                    ↓reduceDIte, hev, ↓reduceIte],
                fun h => absurd h.symm hu01, fun _ => Or.inr hsh, fun h => absurd h hu12⟩
              exact mem_occFacts_iff.mpr (Or.inr (Or.inl ⟨hsh, rfl⟩))
            · simp at hd1
          · split_ifs at hd2 with hsh
            · simp only [Bool.not_eq_true'] at hsh
              simp only [List.mem_singleton] at hd2; subst hd2
              refine ⟨?_, T.u₂, (2, T.rightBranch.length - 1), T.u₂_mem_toDatabase,
                bkey_dummyFact_eq S _ _ _ _,
                slotKey_right T (i := T.rightBranch.length - 1) (by omega),
                by
                  dsimp only [canonicalPick]
                  simp only [show ¬(T.rightBranch.length - 1 + 1 < T.rightBranch.length) by omega,
                    ↓reduceDIte, hev, ↓reduceIte],
                fun h => absurd h.symm hu02, fun h => absurd h.symm hu12, fun _ => Or.inr hsh⟩
              exact mem_occFacts_iff.mpr (Or.inr (Or.inr ⟨hsh, rfl⟩))
            · simp at hd2
        · have hf : Literal.eval α occ.2 = false := Bool.eq_false_iff.mpr hev
          simp only [pickOcc, hf, Bool.false_eq_true, ↓reduceIte, List.mem_append] at ha
          rcases ha with (hst | hL) | hR
          · rcases List.mem_map.mp hst with ⟨p, hp, rfl⟩
            rcases List.mem_iff_getElem.mp hp with ⟨k, hk, rfl⟩
            rw [List.length_tail] at hk; rw [List.getElem_tail]
            have hk1 : k + 1 < T.stem.length := by omega
            have hsk : slotKey T (0, k + 1) = some (bkey S (T.stem[k + 1]'hk1).2) :=
              (T.stem_blocks (k + 1) hk1 (by omega)).1 ▸ slotKey_stem T hk1
            have hnt := hne_u012 (0, k + 1) _ hsk (by simp) (by simp) (by simp)
            refine ⟨?_, (T.stem[k + 1]'hk1).2, (0, k + 1), stem_snd_mem_toDatabase T hk1 (by omega),
              rfl, hsk,
              by
                dsimp only [canonicalPick]
                simp only [hk1, ↓reduceDIte, hf, Bool.false_eq_true, ↓reduceIte],
              fun h => absurd h hnt.1, fun h => absurd h hnt.2.1, fun h => absurd h hnt.2.2⟩
            exact mem_occFacts_iff.mpr (Or.inl ⟨_, stem_snd_mem_toDatabase T hk1 (by omega), rfl⟩)
          · rcases List.mem_map.mp hL with ⟨p, hp, rfl⟩
            rcases List.mem_iff_getElem.mp hp with ⟨k, hk, rfl⟩
            by_cases hlt : k + 1 < T.leftBranch.length
            · have hnt := hne_u012 (1, k) _ (slotKey_left T hk) (by simp) (by simp; omega) (by simp)
              refine ⟨?_, (T.leftBranch[k]'hk).2, (1, k), left_snd_mem_toDatabase T hk, rfl,
                slotKey_left T hk,
                by
                  dsimp only [canonicalPick]
                  simp only [hlt, ↓reduceDIte, hf, Bool.false_eq_true, ↓reduceIte],
                fun h => absurd h hnt.1, fun h => absurd h hnt.2.1, fun h => absurd h hnt.2.2⟩
              exact mem_occFacts_iff.mpr (Or.inl ⟨_, left_snd_mem_toDatabase T hk, rfl⟩)
            · have hkeq : k = T.leftBranch.length - 1 := by omega
              subst hkeq
              refine ⟨?_, T.u₁, (1, T.leftBranch.length - 1), T.u₁_mem_toDatabase, rfl,
                slotKey_left T hk,
                by
                  dsimp only [canonicalPick]
                  simp only [hlt, ↓reduceDIte, hf, Bool.false_eq_true, ↓reduceIte,
                    T.u₁_eq_leftBranch_last],
                fun h => absurd h.symm hu01, fun _ => Or.inl hf, fun h => absurd h hu12⟩
              exact mem_occFacts_iff.mpr (Or.inl ⟨_, T.u₁_mem_toDatabase, rfl⟩)
          · rcases List.mem_map.mp hR with ⟨p, hp, rfl⟩
            rcases List.mem_iff_getElem.mp hp with ⟨k, hk, rfl⟩
            by_cases hlt : k + 1 < T.rightBranch.length
            · have hnt := hne_u012 (2,
              k) _ (slotKey_right T hk) (by simp) (by simp) (by simp; omega)
              refine ⟨?_, (T.rightBranch[k]'hk).2, (2, k), right_snd_mem_toDatabase T hk, rfl,
                slotKey_right T hk,
                by
                  dsimp only [canonicalPick]
                  simp only [hlt, ↓reduceDIte, hf, Bool.false_eq_true, ↓reduceIte],
                fun h => absurd h hnt.1, fun h => absurd h hnt.2.1, fun h => absurd h hnt.2.2⟩
              exact mem_occFacts_iff.mpr (Or.inl ⟨_, right_snd_mem_toDatabase T hk, rfl⟩)
            · have hkeq : k = T.rightBranch.length - 1 := by omega
              subst hkeq
              refine ⟨?_, T.u₂, (2, T.rightBranch.length - 1), T.u₂_mem_toDatabase, rfl,
                slotKey_right T hk,
                by
                  dsimp only [canonicalPick]
                  simp only [hlt, ↓reduceDIte, hf, Bool.false_eq_true, ↓reduceIte,
                    T.u₂_eq_rightBranch_last],
                fun h => absurd h.symm hu02, fun h => absurd h.symm hu12, fun _ => Or.inl hf⟩
              exact mem_occFacts_iff.mpr (Or.inl ⟨_, T.u₂_mem_toDatabase, rfl⟩)
      have hr_sub : r ⊆ D := by
        intro a ha
        rw [hD_eq, List.mem_toFinset, List.mem_flatMap]
        rw [List.mem_toFinset, List.mem_flatMap] at ha
        rcases ha with ⟨occ, hocc, ha_p⟩
        exact ⟨occ, hocc, (hpick_spec occ a ha_p).1⟩
      -- Show `r` is a repair of `D` (5-line consistency via `canonicalPick` + `slotKey_inj`!).
      have hr_rep : IsRepair S D r := by
        rw [isRepair_iff]
        refine ⟨hr_sub, ?_, ?_⟩
        · intro a ha b hb hkeq
          dsimp only [r] at ha hb
          rw [List.mem_toFinset, List.mem_flatMap] at ha hb
          rcases ha with ⟨o₁, ho1, ha_p⟩; rcases hb with ⟨o₂, ho2, hb_p⟩
          obtain ⟨-, a₀, sa, ha₀, ha_k, hsa, ha_eq, ha_u0, ha_u1, ha_u2⟩ := hpick_spec o₁ a ha_p
          obtain ⟨-, b₀, sb, hb₀, hb_k, hsb, hb_eq, hb_u0, hb_u1, hb_u2⟩ := hpick_spec o₂ b hb_p
          have hkeq' : KeyEq S (copySubst x y z c₀ c₁ c₂ occs o₁ ∘ a₀)
              (copySubst x y z c₀ c₁ c₂ occs o₂ ∘ b₀) := ha_k.symm.trans (hkeq.trans hb_k)
          obtain ⟨hkeq0, hcase⟩ := keyEq_copy_iff hx_d hz_f hx0 hx1 hx2 hy0 hy1 hy2 hz0 hz1 hz2
            hcond3 hc0 hc0_u hc1 hc1_u hc2 hc2_u ho1 ho2 ha₀ hb₀ hkeq'
          have hsame_occ : o₁ = o₂ := by
            rcases hcase with ⟨rfl, rfl, hci⟩ | ⟨rfl, rfl, hc1e⟩ | ⟨rfl, rfl, hc2e⟩ | rfl
            · exact allLitOccs_eq_of_fst_eq ho1 ho2
                (Prod.ext hci ((ha_u0 rfl).2.trans (hci ▸ (hb_u0 rfl).2).symm))
            · by_contra hne
              obtain ⟨hs1, hs2, hv_eq, hpol_ne⟩ := c₁Code_spec ho1 ho2 hc1e hne
              have hf1 : Literal.eval α o₁.2 = false :=
                (ha_u1 rfl).resolve_right (by rw [hs1]; decide)
              have hf2 : Literal.eval α o₂.2 = false :=
                (hb_u1 rfl).resolve_right (by rw [hs2]; decide)
              simp only [Literal.eval, hv_eq, hpol_ne] at hf1 hf2
              cases hα2 : α o₂.2.1 <;> cases hp2 : o₂.2.2 <;> simp [hα2, hp2] at hf1 hf2
            · by_contra hne
              obtain ⟨hs1, hs2, hv_eq, hpol_ne⟩ := c₂Code_spec ho1 ho2 hc2e hne
              have hf1 : Literal.eval α o₁.2 = false :=
                (ha_u2 rfl).resolve_right (by rw [hs1]; decide)
              have hf2 : Literal.eval α o₂.2 = false :=
                (hb_u2 rfl).resolve_right (by rw [hs2]; decide)
              simp only [Literal.eval, hv_eq, hpol_ne] at hf1 hf2
              cases hα2 : α o₂.2.1 <;> cases hp2 : o₂.2.2 <;> simp [hα2, hp2] at hf1 hf2
            · rfl
          subst hsame_occ
          have hs_eq : sa = sb := slotKey_inj T (hkeq0 ▸ hsa) hsb
          rw [ha_eq, hb_eq, hs_eq]
        · intro a ha
          rw [hD_eq, List.mem_toFinset, List.mem_flatMap] at ha
          rcases ha with ⟨occ, hocc, ha_occ⟩
          have hcover : ∀ a₀ ∈ T.toDatabase, ∃ b ∈ r,
              KeyEq S b (copySubst x y z c₀ c₁ c₂ occs occ ∘ a₀) := by
            intro a₀ ha₀
            rcases classify_tripath_fact T ha₀ with
              rfl | ⟨i, hi, hpos, hst⟩ | ⟨i, hi, hL⟩ | rfl | ⟨i, hi, hR⟩ | rfl
            · rcases mem_allLitOccs_iff.mp hocc with ⟨hc, -, -⟩
              let oCh : LitOcc :=
                ((occ.1.1, chosenLi occ.1.1), (φ[occ.1.1]'hc)[chosenLi occ.1.1]'(hchosen_lt _ hc))
              refine ⟨copySubst x y z c₀ c₁ c₂ occs oCh ∘ T.u₀, ?_,
                bkey_copy_u₀_eq hx0 hy0 hz0 hc1_u hc2_u hu01 hu02 occs rfl⟩
              rw [List.mem_toFinset, List.mem_flatMap]
              refine ⟨oCh, mem_allLitOccs_iff.mpr ⟨hc, hchosen_lt _ hc, rfl⟩, ?_⟩
              have hev_ch : Literal.eval α oCh.2 = true := hchosen_ev _ hc
              simp only [pickOcc, hev_ch, ↓reduceIte, oCh, beq_self_eq_true, List.mem_append,
                List.mem_singleton]
              exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl trivial))))
            · by_cases hev : Literal.eval α occ.2 = true
              · refine ⟨copySubst x y z c₀ c₁ c₂ occs occ ∘ (T.stem[i]'hi).1, ?_,
                  (keyEq_map_iff (copySubst_injective x y z c₀ c₁ c₂ occs occ)).mpr
                    (by
                      rcases hst with rfl | rfl
                      · rfl
                      · exact (T.stem_blocks i hi hpos).1)⟩
                rw [List.mem_toFinset, List.mem_flatMap]; refine ⟨occ, hocc, ?_⟩
                simp only [pickOcc, hev, ↓reduceIte, List.mem_append]
                left; left; left; left; right
                refine List.mem_map.mpr ⟨T.stem[i]'hi, ?_, rfl⟩
                have : T.stem[i]'hi = T.stem.tail[i - 1]'(by rw [List.length_tail]; omega) := by
                  rw [List.getElem_tail]; congr 1; omega
                rw [this]; exact List.getElem_mem _
              · have hf : Literal.eval α occ.2 = false := Bool.eq_false_iff.mpr hev
                refine ⟨copySubst x y z c₀ c₁ c₂ occs occ ∘ (T.stem[i]'hi).2, ?_,
                  (keyEq_map_iff (copySubst_injective x y z c₀ c₁ c₂ occs occ)).mpr
                    (by
                      rcases hst with rfl | rfl
                      · exact (T.stem_blocks i hi hpos).1.symm
                      · rfl)⟩
                rw [List.mem_toFinset, List.mem_flatMap]; refine ⟨occ, hocc, ?_⟩
                simp only [pickOcc, hf, Bool.false_eq_true, ↓reduceIte, List.mem_append]
                left; left
                refine List.mem_map.mpr ⟨T.stem[i]'hi, ?_, rfl⟩
                have : T.stem[i]'hi = T.stem.tail[i - 1]'(by rw [List.length_tail]; omega) := by
                  rw [List.getElem_tail]; congr 1; omega
                rw [this]; exact List.getElem_mem _
            · by_cases hev : Literal.eval α occ.2 = true
              · refine ⟨copySubst x y z c₀ c₁ c₂ occs occ ∘ (T.leftBranch[i]'(by omega)).1, ?_,
                  (keyEq_map_iff (copySubst_injective x y z c₀ c₁ c₂ occs occ)).mpr
                    (by
                      rcases hL with rfl | rfl
                      · rfl
                      · exact (T.left_blocks i (by omega) hi).1)⟩
                rw [List.mem_toFinset, List.mem_flatMap]; refine ⟨occ, hocc, ?_⟩
                simp only [pickOcc, hev, ↓reduceIte, List.mem_append]
                left; left; left; right
                refine List.mem_map.mpr ⟨T.leftBranch[i]'(by omega), ?_, rfl⟩
                have : T.leftBranch[i]'(by omega) =
                    (T.leftBranch.take (T.leftBranch.length - 1))[i]'(by simp; omega) := by
                  rw [List.getElem_take]
                rw [this]; exact List.getElem_mem _
              · have hf : Literal.eval α occ.2 = false := Bool.eq_false_iff.mpr hev
                refine ⟨copySubst x y z c₀ c₁ c₂ occs occ ∘ (T.leftBranch[i]'(by omega)).2, ?_,
                  (keyEq_map_iff (copySubst_injective x y z c₀ c₁ c₂ occs occ)).mpr
                    (by
                      rcases hL with rfl | rfl
                      · exact (T.left_blocks i (by omega) hi).1.symm
                      · rfl)⟩
                rw [List.mem_toFinset, List.mem_flatMap]; refine ⟨occ, hocc, ?_⟩
                simp only [pickOcc, hf, Bool.false_eq_true, ↓reduceIte, List.mem_append]
                left; right
                exact List.mem_map.mpr ⟨T.leftBranch[i]'(by omega), List.getElem_mem _, rfl⟩
            · by_cases hev : Literal.eval α occ.2 = true
              · by_cases hsh : c₁IsShared occs occ = true
                · obtain ⟨op, hop_in, hop_v, hop_pol, hc1_eq⟩ :=
                    exists_partner_of_c₁IsShared hcnt hocc hsh
                  have hop_ev : Literal.eval α op.2 = false := by
                    simp only [Literal.eval, hop_v, hop_pol] at hev ⊢
                    cases hαv : α occ.2.1 <;> cases hbp : occ.2.2 <;> simp [hαv, hbp] at hev ⊢
                  refine ⟨copySubst x y z c₀ c₁ c₂ occs op ∘ T.u₁, ?_,
                    bkey_copy_u₁_eq hx1 hy1 hz1 hc0_u hc2_u hu01.symm hu12 occs hc1_eq⟩
                  rw [List.mem_toFinset, List.mem_flatMap]; refine ⟨op, hop_in, ?_⟩
                  simp only [pickOcc, hop_ev, Bool.false_eq_true, ↓reduceIte, List.mem_append]
                  left; right
                  exact List.mem_map.mpr ⟨T.leftBranch[T.leftBranch.length - 1]'(by omega),
                    List.getElem_mem _, rfl⟩
                · have hshf : c₁IsShared occs occ = false := Bool.eq_false_iff.mpr hsh
                  refine ⟨dummyFact S 0 occ.1.1 occ.1.2 (copySubst x y z c₀ c₁ c₂ occs occ ∘ T.u₁),
                    ?_, bkey_dummyFact_eq S _ _ _ _⟩
                  rw [List.mem_toFinset, List.mem_flatMap]; refine ⟨occ, hocc, ?_⟩
                  simp only [pickOcc, hev, ↓reduceIte, hshf, Bool.not_false, List.mem_append,
                    List.mem_singleton]
                  exact Or.inl (Or.inr trivial)
              · have hf : Literal.eval α occ.2 = false := Bool.eq_false_iff.mpr hev
                refine ⟨copySubst x y z c₀ c₁ c₂ occs occ ∘ T.u₁, ?_, rfl⟩
                rw [List.mem_toFinset, List.mem_flatMap]; refine ⟨occ, hocc, ?_⟩
                simp only [pickOcc, hf, Bool.false_eq_true, ↓reduceIte, List.mem_append]
                left; right
                exact List.mem_map.mpr ⟨T.leftBranch[T.leftBranch.length - 1]'(by omega),
                  List.getElem_mem _, rfl⟩
            · by_cases hev : Literal.eval α occ.2 = true
              · refine ⟨copySubst x y z c₀ c₁ c₂ occs occ ∘ (T.rightBranch[i]'(by omega)).1, ?_,
                  (keyEq_map_iff (copySubst_injective x y z c₀ c₁ c₂ occs occ)).mpr
                    (by
                      rcases hR with rfl | rfl
                      · rfl
                      · exact (T.right_blocks i (by omega) hi).1)⟩
                rw [List.mem_toFinset, List.mem_flatMap]; refine ⟨occ, hocc, ?_⟩
                simp only [pickOcc, hev, ↓reduceIte, List.mem_append]
                left; left; right
                refine List.mem_map.mpr ⟨T.rightBranch[i]'(by omega), ?_, rfl⟩
                have : T.rightBranch[i]'(by omega) =
                    (T.rightBranch.take (T.rightBranch.length - 1))[i]'(by simp; omega) := by
                  rw [List.getElem_take]
                rw [this]; exact List.getElem_mem _
              · have hf : Literal.eval α occ.2 = false := Bool.eq_false_iff.mpr hev
                refine ⟨copySubst x y z c₀ c₁ c₂ occs occ ∘ (T.rightBranch[i]'(by omega)).2, ?_,
                  (keyEq_map_iff (copySubst_injective x y z c₀ c₁ c₂ occs occ)).mpr
                    (by
                      rcases hR with rfl | rfl
                      · exact (T.right_blocks i (by omega) hi).1.symm
                      · rfl)⟩
                rw [List.mem_toFinset, List.mem_flatMap]; refine ⟨occ, hocc, ?_⟩
                simp only [pickOcc, hf, Bool.false_eq_true, ↓reduceIte, List.mem_append]
                right
                exact List.mem_map.mpr ⟨T.rightBranch[i]'(by omega), List.getElem_mem _, rfl⟩
            · by_cases hev : Literal.eval α occ.2 = true
              · by_cases hsh : c₂IsShared occs occ = true
                · obtain ⟨op, hop_in, hop_v, hop_pol, hc2_eq⟩ :=
                    exists_partner_of_c₂IsShared hcnt hocc hsh
                  have hop_ev : Literal.eval α op.2 = false := by
                    simp only [Literal.eval, hop_v, hop_pol] at hev ⊢
                    cases hαv : α occ.2.1 <;> cases hbp : occ.2.2 <;> simp [hαv, hbp] at hev ⊢
                  refine ⟨copySubst x y z c₀ c₁ c₂ occs op ∘ T.u₂, ?_,
                    bkey_copy_u₂_eq hx2 hy2 hz2 hc0_u hc1_u hu02.symm hu12.symm occs hc2_eq⟩
                  rw [List.mem_toFinset, List.mem_flatMap]; refine ⟨op, hop_in, ?_⟩
                  simp only [pickOcc, hop_ev, Bool.false_eq_true, ↓reduceIte, List.mem_append]
                  right
                  exact List.mem_map.mpr ⟨T.rightBranch[T.rightBranch.length - 1]'(by omega),
                    List.getElem_mem _, rfl⟩
                · have hshf : c₂IsShared occs occ = false := Bool.eq_false_iff.mpr hsh
                  refine ⟨dummyFact S 1 occ.1.1 occ.1.2 (copySubst x y z c₀ c₁ c₂ occs occ ∘ T.u₂),
                    ?_, bkey_dummyFact_eq S _ _ _ _⟩
                  rw [List.mem_toFinset, List.mem_flatMap]; refine ⟨occ, hocc, ?_⟩
                  simp only [pickOcc, hev, ↓reduceIte, hshf, Bool.not_false, List.mem_append,
                    List.mem_singleton]
                  exact Or.inr trivial
              · have hf : Literal.eval α occ.2 = false := Bool.eq_false_iff.mpr hev
                refine ⟨copySubst x y z c₀ c₁ c₂ occs occ ∘ T.u₂, ?_, rfl⟩
                rw [List.mem_toFinset, List.mem_flatMap]; refine ⟨occ, hocc, ?_⟩
                simp only [pickOcc, hf, Bool.false_eq_true, ↓reduceIte, List.mem_append]
                right
                exact List.mem_map.mpr ⟨T.rightBranch[T.rightBranch.length - 1]'(by omega),
                  List.getElem_mem _, rfl⟩
          rcases mem_occFacts_iff.mp ha_occ with ⟨a₀, ha₀, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
          · obtain ⟨b, hb_r, hk⟩ := hcover a₀ ha₀
            exact ⟨b, hb_r, hk.symm⟩
          · obtain ⟨b, hb_r, hk⟩ := hcover T.u₁ T.u₁_mem_toDatabase
            exact ⟨b, hb_r, (bkey_dummyFact_eq S _ _ _ _).trans hk.symm⟩
          · obtain ⟨b, hb_r, hk⟩ := hcover T.u₂ T.u₂_mem_toDatabase
            exact ⟨b, hb_r, (bkey_dummyFact_eq S _ _ _ _).trans hk.symm⟩
      -- Show `r` has no `q`-solutions.
      intro hcert
      obtain ⟨a, ha_r, b, hb_r, hsol⟩ := hcert r hr_rep
      have ha_D := hr_sub ha_r; have hb_D := hr_sub hb_r
      rw [List.mem_toFinset, List.mem_flatMap] at ha_r hb_r
      rcases ha_r with ⟨o₁, ho1, ha_p⟩; rcases hb_r with ⟨o₂, ho2, hb_p⟩
      let isAFact (u : Fact ℕ S.arity) : Prop :=
        u = T.u₀ ∨
        (∃ i, ∃ hi : i < T.stem.length, 0 < i ∧ u = (T.stem[i]'hi).1) ∨
        (∃ i, ∃ hi : i + 1 < T.leftBranch.length, u = (T.leftBranch[i]'(by omega)).1) ∨
        (∃ i, ∃ hi : i + 1 < T.rightBranch.length, u = (T.rightBranch[i]'(by omega)).1)
      let isBFact (u : Fact ℕ S.arity) : Prop :=
        (∃ i, ∃ hi : i < T.stem.length, 0 < i ∧ u = (T.stem[i]'hi).2) ∨
        (∃ i, ∃ hi : i < T.leftBranch.length, u = (T.leftBranch[i]'hi).2) ∨
        (∃ i, ∃ hi : i < T.rightBranch.length, u = (T.rightBranch[i]'hi).2)
      have hside : ∀ occ u, u ∈ pickOcc occ →
          (∀ v ∈ D, ¬MatchesPair q u v → True) →
          (∃ u₀ ∈ T.toDatabase, u = copySubst x y z c₀ c₁ c₂ occs occ ∘ u₀ ∧
            (Literal.eval α occ.2 = true → isAFact u₀) ∧
            (Literal.eval α occ.2 = false → isBFact u₀)) ∨
          (∃ side u', u = dummyFact S side occ.1.1 occ.1.2 u') := by
        intro occ u hu _
        by_cases hev : Literal.eval α occ.2 = true
        · simp only [pickOcc, hev, ↓reduceIte, List.mem_append] at hu
          rcases hu with ((((hroot | hst) | hL) | hR) | hd1) | hd2
          · split_ifs at hroot with hch
            · simp only [List.mem_singleton] at hroot; subst hroot
              exact Or.inl ⟨T.u₀, T.u₀_mem_toDatabase, rfl, fun _ => Or.inl rfl,
                fun hf => by rw [hev] at hf; cases hf⟩
            · simp at hroot
          · rcases List.mem_map.mp hst with ⟨p, hp, rfl⟩
            rcases List.mem_iff_getElem.mp hp with ⟨k, hk, rfl⟩
            rw [List.length_tail] at hk; rw [List.getElem_tail]
            exact Or.inl ⟨_, stem_fst_mem_toDatabase T (by omega), rfl,
              fun _ => Or.inr (Or.inl ⟨k + 1, by omega, by omega, rfl⟩),
              fun hf => by rw [hev] at hf; cases hf⟩
          · rcases List.mem_map.mp hL with ⟨p, hp, rfl⟩
            rcases List.mem_iff_getElem.mp hp with ⟨k, hk, rfl⟩
            rw [List.length_take] at hk; rw [List.getElem_take]
            exact Or.inl ⟨_, left_fst_mem_toDatabase T (by omega), rfl,
              fun _ => Or.inr (Or.inr (Or.inl ⟨k, by omega, rfl⟩)),
              fun hf => by rw [hev] at hf; cases hf⟩
          · rcases List.mem_map.mp hR with ⟨p, hp, rfl⟩
            rcases List.mem_iff_getElem.mp hp with ⟨k, hk, rfl⟩
            rw [List.length_take] at hk; rw [List.getElem_take]
            exact Or.inl ⟨_, right_fst_mem_toDatabase T (by omega), rfl,
              fun _ => Or.inr (Or.inr (Or.inr ⟨k, by omega, rfl⟩)),
              fun hf => by rw [hev] at hf; cases hf⟩
          · split_ifs at hd1 with hs
            · simp only [List.mem_singleton] at hd1; exact Or.inr ⟨0, _, hd1⟩
            · simp at hd1
          · split_ifs at hd2 with hs
            · simp only [List.mem_singleton] at hd2; exact Or.inr ⟨1, _, hd2⟩
            · simp at hd2
        · have hf : Literal.eval α occ.2 = false := Bool.eq_false_iff.mpr hev
          simp only [pickOcc, hf, Bool.false_eq_true, ↓reduceIte, List.mem_append] at hu
          rcases hu with (hst | hL) | hR
          · rcases List.mem_map.mp hst with ⟨p, hp, rfl⟩
            rcases List.mem_iff_getElem.mp hp with ⟨k, hk, rfl⟩
            rw [List.length_tail] at hk; rw [List.getElem_tail]
            exact Or.inl ⟨_, stem_snd_mem_toDatabase T (by omega) (by omega), rfl,
              fun ht => absurd ht hev,
              fun _ => Or.inl ⟨k + 1, by omega, by omega, rfl⟩⟩
          · rcases List.mem_map.mp hL with ⟨p, hp, rfl⟩
            rcases List.mem_iff_getElem.mp hp with ⟨k, hk, rfl⟩
            exact Or.inl ⟨_, left_snd_mem_toDatabase T hk, rfl,
              fun ht => absurd ht hev, fun _ => Or.inr (Or.inl ⟨k, hk, rfl⟩)⟩
          · rcases List.mem_map.mp hR with ⟨p, hp, rfl⟩
            rcases List.mem_iff_getElem.mp hp with ⟨k, hk, rfl⟩
            exact Or.inl ⟨_, right_snd_mem_toDatabase T hk, rfl,
              fun ht => absurd ht hev, fun _ => Or.inr (Or.inr ⟨k, hk, rfl⟩)⟩
      rcases hside o₁ a ha_p (fun _ _ _ => trivial) with ⟨a₀, ha₀, rfl, haT, haF⟩ | ⟨s, u', rfl⟩
      swap; · exact dummyFact_no_sol_left htwd hvalid hb_D hsol
      rcases hside o₂ b hb_p (fun _ _ _ => trivial) with ⟨b₀, hb₀, rfl, hbT, hbF⟩ | ⟨s, u', rfl⟩
      swap; · exact dummyFact_no_sol_right htwd hvalid ha_D hsol
      obtain ⟨rfl, henf⟩ := cross_copy_same_occ htwd hfork hx_d hz_f hx0 hx1 hx2 hy0 hy1 hy2
        hz0 hz1 hz2 hsn hcond3 hc0 hc0_u hc1 hc1_u hc2 ho1 ho2 ha₀ hb₀ hsol
      have hdisjAB : ∀ u, isAFact u → isBFact u → False := by
        intro u hA hB
        have hslotA : ∃ s, slotKey T s = some (bkey S u) ∧
            (∀ i (hi : i < T.stem.length), 0 < i → s = (0, i) → u = (T.stem[i]'hi).1) ∧
            (∀ i (hi : i + 1 < T.leftBranch.length), s = (1, i) →
              u = (T.leftBranch[i]'(by omega)).1) ∧
            (∀ i (hi : i + 1 < T.rightBranch.length), s = (2, i) →
              u = (T.rightBranch[i]'(by omega)).1) ∧
            s ≠ (1, T.leftBranch.length - 1) ∧ s ≠ (2, T.rightBranch.length - 1) := by
          rcases hA with rfl | ⟨i, hi, hp, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
          · exact ⟨(0, 0), slotKey_stem T (by have := T.stem_len; omega),
              fun _ _ hp h => by simp at h; omega, fun _ _ h => by simp at h,
              fun _ _ h => by simp at h, by simp, by simp⟩
          · exact ⟨(0, i), slotKey_stem T hi,
              fun j _ _ h => by simp only [Prod.mk.injEq, true_and] at h; subst h; rfl,
              fun _ _ h => by simp at h, fun _ _ h => by simp at h, by simp, by simp⟩
          · exact ⟨(1, i), (T.left_blocks i (by omega) hi).1.symm ▸ slotKey_left T (by omega),
              fun _ _ _ h => by simp at h,
              fun j _ h => by simp only [Prod.mk.injEq, true_and] at h; subst h; rfl,
              fun _ _ h => by simp at h, by simp; omega, by simp⟩
          · exact ⟨(2, i), (T.right_blocks i (by omega) hi).1.symm ▸ slotKey_right T (by omega),
              fun _ _ _ h => by simp at h, fun _ _ h => by simp at h,
              fun j _ h => by simp only [Prod.mk.injEq, true_and] at h; subst h; rfl,
              by simp, by simp; omega⟩
        rcases hslotA with ⟨sA, hsA, hAS, hAL, hAR, hAnL, hAnR⟩
        rcases hB with ⟨j, hj, hpj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
        · have hsB := (T.stem_blocks j hj hpj).1 ▸ slotKey_stem T hj
          have heq := slotKey_inj T hsA hsB
          exact (T.stem_blocks j hj hpj).2 (hAS j hj hpj heq).symm
        · have hsB := slotKey_left T hj
          have heq := slotKey_inj T hsA hsB
          by_cases hlt : j + 1 < T.leftBranch.length
          · exact (T.left_blocks j hj hlt).2 (hAL j hlt heq).symm
          · exact hAnL (heq.trans (by congr 1; omega))
        · have hsB := slotKey_right T hj
          have heq := slotKey_inj T hsA hsB
          by_cases hlt : j + 1 < T.rightBranch.length
          · exact (T.right_blocks j hj hlt).2 (hAR j hlt heq).symm
          · exact hAnR (heq.trans (by congr 1; omega))
      have henf_mix : (isAFact a₀ ∧ isBFact b₀) ∨ (isBFact a₀ ∧ isAFact b₀) := by
        have heA : isAFact T.e := Or.inr (Or.inl ⟨T.stem.length - 1, by have := T.stem_len; omega,
          by have := T.stem_len; omega, rfl⟩)
        have hdB : isBFact T.d := Or.inr (Or.inl ⟨0, by omega, rfl⟩)
        have hfB : isBFact T.f := Or.inr (Or.inr ⟨0, by omega, rfl⟩)
        rcases T.mem_enforcedPairs_iff.mp henf with
          ⟨i, hi', hp⟩ | ⟨i, hi', hp⟩ | ⟨i, hi', hp⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have h1A : isAFact (T.stem[i]'(by omega)).1 := by
            by_cases hi0 : i = 0; · subst hi0; exact Or.inl rfl
            · exact Or.inr (Or.inl ⟨i, by omega, by omega, rfl⟩)
          have h2B : isBFact (T.stem[i + 1]'hi').2 := Or.inl ⟨i + 1, hi', by omega, rfl⟩
          rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨h1A, h2B⟩
          · exact Or.inr ⟨h2B, h1A⟩
        · have h1A : isAFact (T.leftBranch[i]'(by omega)).1 :=
            Or.inr (Or.inr (Or.inl ⟨i, hi', rfl⟩))
          have h2B : isBFact (T.leftBranch[i + 1]'hi').2 := Or.inr (Or.inl ⟨i + 1, hi', rfl⟩)
          rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨h1A, h2B⟩
          · exact Or.inr ⟨h2B, h1A⟩
        · have h1A : isAFact (T.rightBranch[i]'(by omega)).1 :=
            Or.inr (Or.inr (Or.inr ⟨i, hi', rfl⟩))
          have h2B : isBFact (T.rightBranch[i + 1]'hi').2 := Or.inr (Or.inr ⟨i + 1, hi', rfl⟩)
          rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨h1A, h2B⟩
          · exact Or.inr ⟨h2B, h1A⟩
        · exact Or.inr ⟨hdB, heA⟩
        · exact Or.inl ⟨heA, hdB⟩
        · exact Or.inl ⟨heA, hfB⟩
        · exact Or.inr ⟨hfB, heA⟩
      cases hev : Literal.eval α o₁.2
      · rcases henf_mix with ⟨hA, _⟩ | ⟨_, hA⟩
        · exact hdisjAB a₀ hA (haF hev)
        · exact hdisjAB b₀ hA (hbF hev)
      · rcases henf_mix with ⟨_, hB⟩ | ⟨hB, _⟩
        · exact hdisjAB b₀ (hbT hev) hB
        · exact hdisjAB a₀ (haT hev) hB
    · -- Reverse direction: `¬Certain q D → φ.Satisfiable`
      intro hnot_cert
      rw [certain_iff] at hnot_cert; push Not at hnot_cert
      rcases hnot_cert with ⟨r, hr_rep, hr_nosol⟩
      have hr_sub := (isRepair_iff.mp hr_rep).1
      have hr_cov := (isRepair_iff.mp hr_rep).2.2
      have hnosol_unord : ∀ a ∈ r, ∀ b ∈ r, ¬MatchesUnord q a b := fun a ha b hb h =>
        h.elim (fun hab => hr_nosol ⟨a, ha, b, hb, hab⟩)
          (fun hba => hr_nosol ⟨b, hb, a, ha, hba⟩)
      have hcopy_mem_D : ∀ occ ∈ occs, ∀ a₀ ∈ T.toDatabase,
          copySubst x y z c₀ c₁ c₂ occs occ ∘ a₀ ∈ D := by
        intro occ hocc a₀ ha₀
        rw [hD_eq, List.mem_toFinset, List.mem_flatMap]
        exact ⟨occ, hocc, mem_occFacts_iff.mpr (Or.inl ⟨a₀, ha₀, rfl⟩)⟩
      have hblock_nonterm_D : ∀ occ ∈ occs, ∀ a₀ ∈ T.toDatabase,
          a₀ ≠ T.u₀ → a₀ ≠ T.u₁ → a₀ ≠ T.u₂ →
          ∀ b ∈ D, KeyEq S b (copySubst x y z c₀ c₁ c₂ occs occ ∘ a₀) →
            ∃ b₀ ∈ T.toDatabase, b = copySubst x y z c₀ c₁ c₂ occs occ ∘ b₀ ∧ KeyEq S b₀ a₀ := by
        intro occ hocc a₀ ha₀ ha0 ha1 ha2 b hb hkeq
        rw [hD_eq, List.mem_toFinset, List.mem_flatMap] at hb
        rcases hb with ⟨occ', hocc', hb_occ⟩
        rcases mem_occFacts_iff.mp hb_occ with ⟨b₀, hb₀_m, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
        · obtain ⟨hkeq0, hcase⟩ := keyEq_copy_iff hx_d hz_f hx0 hx1 hx2 hy0 hy1 hy2 hz0 hz1 hz2
            hcond3 hc0 hc0_u hc1 hc1_u hc2 hc2_u hocc' hocc hb₀_m ha₀ hkeq
          rcases hcase with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | rfl
          · exact absurd rfl ha0
          · exact absurd rfl ha1
          · exact absurd rfl ha2
          · exact ⟨b₀, hb₀_m, rfl, hkeq0⟩
        · exfalso
          have hkeq' := (bkey_dummyFact_eq S _ _ _ _).symm.trans hkeq
          obtain ⟨hkeq0, -⟩ := keyEq_copy_iff hx_d hz_f hx0 hx1 hx2 hy0 hy1 hy2 hz0 hz1 hz2
            hcond3 hc0 hc0_u hc1 hc1_u hc2 hc2_u hocc' hocc T.u₁_mem_toDatabase ha₀ hkeq'
          exact hc1_u a₀ ha₀ ha1 (key_eq_of_keyEq hkeq0 ▸ hc1)
        · exfalso
          have hkeq' := (bkey_dummyFact_eq S _ _ _ _).symm.trans hkeq
          obtain ⟨hkeq0, -⟩ := keyEq_copy_iff hx_d hz_f hx0 hx1 hx2 hy0 hy1 hy2 hz0 hz1 hz2
            hcond3 hc0 hc0_u hc1 hc1_u hc2 hc2_u hocc' hocc T.u₂_mem_toDatabase ha₀ hkeq'
          exact hc2_u a₀ ha₀ ha2 (key_eq_of_keyEq hkeq0 ▸ hc2)
      -- Propagation lemma: `σ ∘ T.u₀ ∈ r → σ ∘ T.u₁ ∉ r ∧ σ ∘ T.u₂ ∉ r`!
      have hprop : ∀ occ ∈ occs, copySubst x y z c₀ c₁ c₂ occs occ ∘ T.u₀ ∈ r →
          copySubst x y z c₀ c₁ c₂ occs occ ∘ T.u₁ ∉ r ∧
          copySubst x y z c₀ c₁ c₂ occs occ ∘ T.u₂ ∉ r := by
        intro occ hocc hu0_r
        let σ := copySubst x y z c₀ c₁ c₂ occs occ
        have hstem_a : ∀ i (hi : i < T.stem.length), σ ∘ (T.stem[i]'hi).1 ∈ r := by
          intro i; induction i with
          | zero => intro _; exact hu0_r
          | succ k ih =>
            intro hk1; have hk_r := ih (by omega)
            have hnt := nonterminal_of_slot T (slotKey_stem T hk1) (by simp) (by simp) (by simp)
            obtain ⟨b, hb_r, hkeq⟩ := hr_cov (σ ∘ (T.stem[k + 1]'hk1).1)
              (hcopy_mem_D occ hocc _ (stem_fst_mem_toDatabase T hk1))
            obtain ⟨b₀, hb₀_m, rfl, hkeq0⟩ := hblock_nonterm_D occ hocc _
              (stem_fst_mem_toDatabase T hk1) hnt.1 hnt.2.1 hnt.2.2 b (hr_sub hb_r) hkeq.symm
            rcases mem_stem_block_of_keyEq T hk1 (by omega) hb₀_m hkeq0 with rfl | rfl
            · exact hb_r
            · exact absurd ((T.stem_edges k hk1).map σ) (hnosol_unord _ hk_r _ hb_r)
        have he_r : σ ∘ T.e ∈ r := hstem_a (T.stem.length - 1) (by have := T.stem_len; omega)
        have hleft_a : ∀ i (hi : i + 1 < T.leftBranch.length),
            σ ∘ (T.leftBranch[i]'(by omega)).1 ∈ r := by
          intro i; induction i with
          | zero =>
            intro h0
            have hnt := nonterminal_of_slot T (slotKey_left T (by omega : 0 < T.leftBranch.length))
              (by simp) (by simp; omega) (by simp)
            obtain ⟨b, hb_r, hkeq⟩ := hr_cov (σ ∘ (T.leftBranch[0]'(by omega)).2)
              (hcopy_mem_D occ hocc _ (left_snd_mem_toDatabase T (by omega)))
            obtain ⟨b₀, hb₀_m, rfl, hkeq0⟩ := hblock_nonterm_D occ hocc _
              (left_snd_mem_toDatabase T (by omega)) hnt.1 hnt.2.1 hnt.2.2 b (hr_sub hb_r) hkeq.symm
            rcases mem_left_block_of_keyEq T h0 hb₀_m hkeq0 with rfl | rfl
            · exact hb_r
            · exact absurd (matchesPair_map σ T.center_de)
                (fun h => hr_nosol ⟨_, hb_r, _, he_r, h⟩)
          | succ k ih =>
            intro hk1; have hk_r := ih (by omega)
            have hnt := nonterminal_of_slot T
              (slotKey_left T (by omega : k + 1 < T.leftBranch.length))
              (by simp) (by simp; omega) (by simp)
            obtain ⟨b, hb_r, hkeq⟩ := hr_cov (σ ∘ (T.leftBranch[k + 1]'(by omega)).2)
              (hcopy_mem_D occ hocc _ (left_snd_mem_toDatabase T (by omega)))
            obtain ⟨b₀, hb₀_m, rfl, hkeq0⟩ := hblock_nonterm_D occ hocc _
              (left_snd_mem_toDatabase T (by omega)) hnt.1 hnt.2.1 hnt.2.2 b (hr_sub hb_r) hkeq.symm
            rcases mem_left_block_of_keyEq T hk1 hb₀_m hkeq0 with rfl | rfl
            · exact hb_r
            · exact absurd ((T.left_edges k (by omega)).map σ) (hnosol_unord _ hk_r _ hb_r)
        have hright_a : ∀ i (hi : i + 1 < T.rightBranch.length),
            σ ∘ (T.rightBranch[i]'(by omega)).1 ∈ r := by
          intro i; induction i with
          | zero =>
            intro h0
            have hnt := nonterminal_of_slot T
              (slotKey_right T (by omega : 0 < T.rightBranch.length))
              (by simp) (by simp) (by simp; omega)
            obtain ⟨b, hb_r, hkeq⟩ := hr_cov (σ ∘ (T.rightBranch[0]'(by omega)).2)
              (hcopy_mem_D occ hocc _ (right_snd_mem_toDatabase T (by omega)))
            obtain ⟨b₀, hb₀_m, rfl, hkeq0⟩ := hblock_nonterm_D occ hocc _
              (right_snd_mem_toDatabase T (by omega)) hnt.1 hnt.2.1 hnt.2.2 b (hr_sub hb_r)
                hkeq.symm
            rcases mem_right_block_of_keyEq T h0 hb₀_m hkeq0 with rfl | rfl
            · exact hb_r
            · exact absurd (matchesPair_map σ T.center_ef)
                (fun h => hr_nosol ⟨_, he_r, _, hb_r, h⟩)
          | succ k ih =>
            intro hk1; have hk_r := ih (by omega)
            have hnt := nonterminal_of_slot T
              (slotKey_right T (by omega : k + 1 < T.rightBranch.length))
              (by simp) (by simp) (by simp; omega)
            obtain ⟨b, hb_r, hkeq⟩ := hr_cov (σ ∘ (T.rightBranch[k + 1]'(by omega)).2)
              (hcopy_mem_D occ hocc _ (right_snd_mem_toDatabase T (by omega)))
            obtain ⟨b₀, hb₀_m, rfl, hkeq0⟩ := hblock_nonterm_D occ hocc _
              (right_snd_mem_toDatabase T (by omega)) hnt.1 hnt.2.1 hnt.2.2 b (hr_sub hb_r)
                hkeq.symm
            rcases mem_right_block_of_keyEq T hk1 hb₀_m hkeq0 with rfl | rfl
            · exact hb_r
            · exact absurd ((T.right_edges k (by omega)).map σ) (hnosol_unord _ hk_r _ hb_r)
        refine ⟨fun hu1_r => ?_, fun hu2_r => ?_⟩
        · have hprev := hleft_a (T.leftBranch.length - 2) (by omega)
          have hedge := (T.left_edges (T.leftBranch.length - 2) (by omega)).map σ
          have hsub : (T.leftBranch[T.leftBranch.length - 2 + 1]'(by omega)).2 = T.u₁ := by
            rw [T.u₁_eq_leftBranch_last]; congr 2; omega
          rw [hsub] at hedge; exact hnosol_unord _ hprev _ hu1_r hedge
        · have hprev := hright_a (T.rightBranch.length - 2) (by omega)
          have hedge := (T.right_edges (T.rightBranch.length - 2) (by omega)).map σ
          have hsub : (T.rightBranch[T.rightBranch.length - 2 + 1]'(by omega)).2 = T.u₂ := by
            rw [T.u₂_eq_rightBranch_last]; congr 2; omega
          rw [hsub] at hedge; exact hnosol_unord _ hprev _ hu2_r hedge
      have hno_both_roots : ∀ oP ∈ occs, ∀ oN ∈ occs, ∀ v : ℕ,
          oP.2 = (v, true) → oN.2 = (v, false) →
          copySubst x y z c₀ c₁ c₂ occs oP ∘ T.u₀ ∈ r →
          copySubst x y z c₀ c₁ c₂ occs oN ∘ T.u₀ ∈ r → False := by
        intro oP hoP oN hoN v hPv hNv hP_r hN_r
        obtain ⟨hP_nu1, hP_nu2⟩ := hprop oP hoP hP_r
        obtain ⟨hN_nu1, hN_nu2⟩ := hprop oN hoN hN_r
        rcases shared_leaf_of_opposite hcnt hoP hoN hPv hNv with
          ⟨hshP, _, hc1_eq⟩ | ⟨hshP, _, hc2_eq⟩
        · obtain ⟨b, hb_r, hkeq⟩ := hr_cov (copySubst x y z c₀ c₁ c₂ occs oP ∘ T.u₁)
            (hcopy_mem_D oP hoP T.u₁ T.u₁_mem_toDatabase)
          have hb_D : b ∈ D := hr_sub hb_r
          rw [hD_eq, List.mem_toFinset, List.mem_flatMap] at hb_D
          rcases hb_D with ⟨oB, hoB, hb_occ⟩
          rcases mem_occFacts_iff.mp hb_occ with ⟨b₀, hb₀_m, rfl⟩ | ⟨hs, rfl⟩ | ⟨-, rfl⟩
          · obtain ⟨hkeq0, hcase⟩ := keyEq_copy_iff hx_d hz_f hx0 hx1 hx2 hy0 hy1 hy2 hz0 hz1 hz2
              hcond3 hc0 hc0_u hc1 hc1_u hc2 hc2_u hoB hoP hb₀_m T.u₁_mem_toDatabase hkeq.symm
            rcases hcase with ⟨-, h, -⟩ | ⟨rfl, -, hce⟩ | ⟨-, h, -⟩ | rfl
            · exact absurd h.symm hu01
            · by_cases hBP : oB = oP
              · subst hBP; exact hP_nu1 hb_r
              · have hBN : oB = oN := by
                  by_contra hneN
                  obtain ⟨-, -, -, hp1⟩ := c₁Code_spec hoB hoP hce hBP
                  obtain ⟨-, -, -, hp2⟩ := c₁Code_spec hoB hoN (hce.trans hc1_eq) hneN
                  rw [hPv] at hp1; rw [hNv] at hp2; cases hp1.symm.trans hp2
                subst hBN; exact hN_nu1 hb_r
            · exact absurd h hu12
            · have hb1 : b₀ = T.u₁ := by
                by_contra hne; exact hc1_u b₀ hb₀_m hne (key_eq_of_keyEq hkeq0.symm ▸ hc1)
              subst hb1; exact hP_nu1 hb_r
          · have hkeq' := (bkey_dummyFact_eq S _ _ _ _).symm.trans hkeq.symm
            obtain ⟨-, hcase⟩ := keyEq_copy_iff hx_d hz_f hx0 hx1 hx2 hy0 hy1 hy2 hz0 hz1 hz2
              hcond3 hc0 hc0_u hc1 hc1_u hc2 hc2_u hoB hoP
              T.u₁_mem_toDatabase T.u₁_mem_toDatabase hkeq'
            rcases hcase with ⟨-, h, -⟩ | ⟨-, -, hce⟩ | ⟨-, h, -⟩ | rfl
            · exact absurd h.symm hu01
            · by_cases hBP : oB = oP
              · subst hBP; simp [occs, hshP] at hs
              · obtain ⟨hshB, -, -, -⟩ := c₁Code_spec hoB hoP hce hBP
                simp [occs, hshB] at hs
            · exact absurd h hu12
            · simp [occs, hshP] at hs
          · have hkeq' := (bkey_dummyFact_eq S _ _ _ _).symm.trans hkeq.symm
            obtain ⟨hkeq0, -⟩ := keyEq_copy_iff hx_d hz_f hx0 hx1 hx2 hy0 hy1 hy2 hz0 hz1 hz2
              hcond3 hc0 hc0_u hc1 hc1_u hc2 hc2_u hoB hoP
              T.u₂_mem_toDatabase T.u₁_mem_toDatabase hkeq'
            exact hc2_u T.u₁ T.u₁_mem_toDatabase hu12 (key_eq_of_keyEq hkeq0 ▸ hc2)
        · obtain ⟨b, hb_r, hkeq⟩ := hr_cov (copySubst x y z c₀ c₁ c₂ occs oP ∘ T.u₂)
            (hcopy_mem_D oP hoP T.u₂ T.u₂_mem_toDatabase)
          have hb_D : b ∈ D := hr_sub hb_r
          rw [hD_eq, List.mem_toFinset, List.mem_flatMap] at hb_D
          rcases hb_D with ⟨oB, hoB, hb_occ⟩
          rcases mem_occFacts_iff.mp hb_occ with ⟨b₀, hb₀_m, rfl⟩ | ⟨-, rfl⟩ | ⟨hs, rfl⟩
          · obtain ⟨hkeq0, hcase⟩ := keyEq_copy_iff hx_d hz_f hx0 hx1 hx2 hy0 hy1 hy2 hz0 hz1 hz2
              hcond3 hc0 hc0_u hc1 hc1_u hc2 hc2_u hoB hoP hb₀_m T.u₂_mem_toDatabase hkeq.symm
            rcases hcase with ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨rfl, -, hce⟩ | rfl
            · exact absurd h.symm hu02
            · exact absurd h.symm hu12
            · by_cases hBP : oB = oP
              · subst hBP; exact hP_nu2 hb_r
              · have hBN : oB = oN := by
                  by_contra hneN
                  obtain ⟨-, -, -, hp1⟩ := c₂Code_spec hoB hoP hce hBP
                  obtain ⟨-, -, -, hp2⟩ := c₂Code_spec hoB hoN (hce.trans hc2_eq) hneN
                  rw [hPv] at hp1; rw [hNv] at hp2; cases hp1.symm.trans hp2
                subst hBN; exact hN_nu2 hb_r
            · have hb2 : b₀ = T.u₂ := by
                by_contra hne; exact hc2_u b₀ hb₀_m hne (key_eq_of_keyEq hkeq0.symm ▸ hc2)
              subst hb2; exact hP_nu2 hb_r
          · have hkeq' := (bkey_dummyFact_eq S _ _ _ _).symm.trans hkeq.symm
            obtain ⟨hkeq0, -⟩ := keyEq_copy_iff hx_d hz_f hx0 hx1 hx2 hy0 hy1 hy2 hz0 hz1 hz2
              hcond3 hc0 hc0_u hc1 hc1_u hc2 hc2_u hoB hoP
              T.u₁_mem_toDatabase T.u₂_mem_toDatabase hkeq'
            exact hc1_u T.u₂ T.u₂_mem_toDatabase hu12.symm (key_eq_of_keyEq hkeq0 ▸ hc1)
          · have hkeq' := (bkey_dummyFact_eq S _ _ _ _).symm.trans hkeq.symm
            obtain ⟨-, hcase⟩ := keyEq_copy_iff hx_d hz_f hx0 hx1 hx2 hy0 hy1 hy2 hz0 hz1 hz2
              hcond3 hc0 hc0_u hc1 hc1_u hc2 hc2_u hoB hoP
              T.u₂_mem_toDatabase T.u₂_mem_toDatabase hkeq'
            rcases hcase with ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, -, hce⟩ | rfl
            · exact absurd h.symm hu02
            · exact absurd h.symm hu12
            · by_cases hBP : oB = oP
              · subst hBP; simp [occs, hshP] at hs
              · obtain ⟨hshB, -, -, -⟩ := c₂Code_spec hoB hoP hce hBP
                simp [occs, hshB] at hs
            · simp [occs, hshP] at hs
      let α : ℕ → Bool := fun v =>
        decide (∃ o ∈ occs, o.2 = (v, true) ∧ copySubst x y z c₀ c₁ c₂ occs o ∘ T.u₀ ∈ r)
      refine ⟨α, List.all_eq_true.mpr fun c hc => ?_⟩
      rcases List.mem_iff_getElem.mp hc with ⟨ci, hci, rfl⟩
      have hc_pos : 0 < (φ[ci]'hci).length :=
        List.length_pos_iff.mpr (hnonempty _ (List.getElem_mem hci))
      let o0 : LitOcc := ((ci, 0), (φ[ci]'hci)[0]'hc_pos)
      have ho0_in : o0 ∈ occs := mem_allLitOccs_iff.mpr ⟨hci, hc_pos, rfl⟩
      obtain ⟨b, hb_r, hkeq⟩ := hr_cov (copySubst x y z c₀ c₁ c₂ occs o0 ∘ T.u₀)
        (hcopy_mem_D o0 ho0_in T.u₀ T.u₀_mem_toDatabase)
      have hb_D : b ∈ D := hr_sub hb_r
      rw [hD_eq, List.mem_toFinset, List.mem_flatMap] at hb_D
      rcases hb_D with ⟨oB, hoB, hb_occ⟩
      have hoB_root : oB.1.1 = ci ∧ b = copySubst x y z c₀ c₁ c₂ occs oB ∘ T.u₀ := by
        rcases mem_occFacts_iff.mp hb_occ with ⟨b₀, hb₀_m, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
        · obtain ⟨hkeq0, hcase⟩ := keyEq_copy_iff hx_d hz_f hx0 hx1 hx2 hy0 hy1 hy2 hz0 hz1 hz2
            hcond3 hc0 hc0_u hc1 hc1_u hc2 hc2_u hoB ho0_in hb₀_m T.u₀_mem_toDatabase hkeq.symm
          rcases hcase with ⟨rfl, -, hci_eq⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ | rfl
          · exact ⟨hci_eq, rfl⟩
          · exact absurd h hu01
          · exact absurd h hu02
          · have hb0 : b₀ = T.u₀ := by
              by_contra hne; exact hc0_u b₀ hb₀_m hne (key_eq_of_keyEq hkeq0.symm ▸ hc0)
            subst hb0; exact ⟨rfl, rfl⟩
        · exfalso
          have hkeq' := (bkey_dummyFact_eq S _ _ _ _).symm.trans hkeq.symm
          obtain ⟨hkeq0, -⟩ := keyEq_copy_iff hx_d hz_f hx0 hx1 hx2 hy0 hy1 hy2 hz0 hz1 hz2
            hcond3 hc0 hc0_u hc1 hc1_u hc2 hc2_u hoB ho0_in
            T.u₁_mem_toDatabase T.u₀_mem_toDatabase hkeq'
          exact hc0_u T.u₁ T.u₁_mem_toDatabase hu01.symm (key_eq_of_keyEq hkeq0.symm ▸ hc0)
        · exfalso
          have hkeq' := (bkey_dummyFact_eq S _ _ _ _).symm.trans hkeq.symm
          obtain ⟨hkeq0, -⟩ := keyEq_copy_iff hx_d hz_f hx0 hx1 hx2 hy0 hy1 hy2 hz0 hz1 hz2
            hcond3 hc0 hc0_u hc1 hc1_u hc2 hc2_u hoB ho0_in
            T.u₂_mem_toDatabase T.u₀_mem_toDatabase hkeq'
          exact hc0_u T.u₂ T.u₂_mem_toDatabase hu02.symm (key_eq_of_keyEq hkeq0.symm ▸ hc0)
      rcases hoB_root with ⟨hoB_ci, rfl⟩
      rcases mem_allLitOccs_iff.mp hoB with ⟨hcB, hlB, hlitB⟩
      rw [Clause.eval, List.any_eq_true]
      refine ⟨oB.2, ?_, ?_⟩
      · rw [← hlitB]; simp only [hoB_ci]; exact List.getElem_mem _
      · cases hpol : oB.2.2
        · have hfalse : α oB.2.1 = false := by
            simp only [α, decide_eq_false_iff_not]
            rintro ⟨oP, hoP, hPv, hPr⟩
            exact hno_both_roots oP hoP oB hoB oB.2.1 hPv (Prod.ext rfl hpol) hPr hb_r
          simp [Literal.eval, hfalse, hpol]
        · have htrue : α oB.2.1 = true := by
            simp only [α, decide_eq_true_eq]
            exact ⟨oB, hoB, Prod.ext rfl hpol, hb_r⟩
          simp [Literal.eval, htrue, hpol]

/-! ### `Theorem 9.1` -/

/-- `Theorem 9.1` (given a nice fork-tripath over `ℕ`, `main.tex:946-950`): if a `TwoWayDet` query
`q` admits a nice fork-tripath over `ℕ`, then `CertainLang q` is `coNP`-complete. -/
theorem theorem_conp_hardness_of_nice {S : Schema} {q : Query S} (htwd : TwoWayDet q)
    (T : Tripath (α := ℕ) q) (hnice : T.Nice) (hfork : T.IsForkTripath) :
    coNPComplete (encDB S.arity) (CertainLang q) := by
  rcases hnice with ⟨x, hx_d, y, -, z, hz_f, hx0, hx1, hx2, hy0, hy1, hy2, hz0, hz1, hz2,
    hsn, hcond3, ⟨c₀, hc0, hc0_u⟩, ⟨c₁, hc1, hc1_u⟩, ⟨c₂, hc2, hc2_u⟩⟩
  have hred : PolyTimeReducible encCNF (encDB S.arity) ThreeSATThree (CertainLang q)ᶜ := by
    refine ⟨forkDB T x y z c₀ c₁ c₂, computableInPolyTime_forkDB T x y z c₀ c₁ c₂, fun φ => ?_⟩
    simp only [ThreeSATThree, Set.mem_compl_iff, mem_certainLang_iff, Set.mem_ofPred_eq]
    by_cases hgood : (∀ c ∈ φ, c.length ≤ 3) ∧ (∀ v, φ.vars.count v ≤ 3)
    · have hiff := lemma_conp_proof htwd T hfork hx_d hz_f hx0 hx1 hx2 hy0 hy1 hy2 hz0 hz1 hz2
        hsn hcond3 hc0 hc0_u hc1 hc1_u hc2 hc2_u φ hgood.1 hgood.2
      exact ⟨fun h => hiff.mp h.2.2, fun h => ⟨hgood.1, hgood.2, hiff.mpr h⟩⟩
    · have hvalid_f : isValid3SAT3 φ = false :=
        Bool.eq_false_iff.mpr fun h =>
          have ⟨h1, h2, _⟩ := isValid3SAT3_eq_true_iff.mp h
          hgood ⟨h1, h2⟩
      have hcert : Certain q (forkDB T x y z c₀ c₁ c₂ φ).toFinset := by
        rw [forkDB_of_invalid T x y z c₀ c₁ c₂ hvalid_f]; exact certain_pair_de T
      simp only [hcert, not_true_eq_false, iff_false]
      intro h; exact hgood ⟨h.1, h.2.1⟩
  have hcoNP_hard : coNPHard (encDB S.arity) (CertainLang q) := by
    have hc : coNPHard encCNF ThreeSATThreeᶜ := ThreeSATThree_npHard.compl
    have hred_c : PolyTimeReducible encCNF (encDB S.arity) ThreeSATThreeᶜ (CertainLang q) := by
      simpa [compl_compl] using hred.compl
    exact fun {α} enc A hA => (hc enc A hA).trans hred_c
  exact ⟨certain_mem_coNP q, hcoNP_hard⟩

end Papers.arxiv_2309_12059
