module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emre Yolcu and Marijn J. H. Heule,
   "Exponential Separations Using Guarded Extension Variables", lipics-itcs-2023-101, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2023.101. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2023_101.GuardedH
public import Papers.lipics_itcs_2023_101.PigeonholeSBC
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `SBC⁻` Exponential Separations and Main Theorems (Sections 6–7)

Formalization of Sections 6 and 7 of Yolcu and Heule, *Exponential Separations Using Guarded
Extension Variables*, LIPIcs ITCS 2023: **Lemma 48** (`size_{SBC⁻}(H(Γ)) ≤ 2 * size_ER(Γ)`),
**Theorem 4** (`SBC⁻` is exponentially separated from `RAT⁻`), **Theorem 5** (`SBC⁻` is
exponentially separated from `GER⁻`), the resulting `BC⁻` separation, and unconditional
non-degenerate joint non-vacuity witnesses.

## Main results

* `lemma48_sizeSBCMinus_guardH_le`: `size_{SBC⁻}(H(Γ)) ≤ 2 * size_ER(Γ)` (Lemma 48).
* `theorem4_sbcMinus_sep_ratMinus`: `SBC⁻` is exponentially separated from `RAT⁻` (Theorem 4).
* `theorem5_sbcMinus_sep_gerMinus`, `sbcMinus_sep_bcMinus`: Theorem 5 and `BC⁻` corollary.
* `nonvacuity_guarded_separations`: joint non-vacuity on `PHP 2`, `BPHP 2`, `guardG (PHP 2)`,
  and `guardH (BPHP 2)`.
-/

public section

namespace Papers.lipics_itcs_2023_101

open Cslib.Logic.PL Finset

/-! ### Section 6: Lemma 48 and Theorem 4 (`SBC⁻` vs `RAT⁻`) -/

/-- **Lemma 48 (Section 6)**: For every CNF `Γ`, `size_{SBC⁻}(H(Γ)) ≤ 2 * size_ER(Γ)`. -/
theorem lemma48_sizeSBCMinus_guardH_le (Γ : CNF ℕ) :
    sizeSBCMinus (guardH Γ) ≤ 2 * sizeER Γ := by
  by_cases htop : sizeER Γ = ⊤
  · rw [htop, ENat.mul_top (by decide)]
    exact le_top
  · have hlt : sizeER Γ < ⊤ := lt_top_iff_ne_top.2 htop
    obtain ⟨m, hsc, hres, hEqSize⟩ := minERSeq_spec hlt
    let seq := minERSeq Γ
    let X := extVars seq
    have hDeriveSeq' : ∀ (slist : List (ExtStep ℕ)) (Base Δ : CNF ℕ),
        guardH Γ ⊆ Δ →
        (guardH Γ).vars ⊆ Δ.vars →
        IsExtensionSeq Base slist →
        extVars slist ⊆ X →
        extCNF slist ⊆ extCNF seq →
        (∀ s ∈ slist, ∀ D ∈ Δ, s.x ∈ D.vars ∨ guardY Γ s.x ∈ D.vars →
          D = guardHClause1 Γ s.x ∨ D = guardHClause2 Γ s.x) →
        ∃ Δ', RedDerivNoNewVars .sbc Δ Δ' (2 * (extCNF slist).card + 1) ∧
          Δ ∪ extCNF slist ⊆ Δ' := by
      intro slist
      induction slist with
      | nil =>
        intro _ Δ _ _ _ _ _ _
        exact ⟨Δ, by simpa using RedDerivNoNewVars.refl, by simp⟩
      | @cons s rest ih =>
        intro Base Δ hHΔ hΔvars hseq hsubX hsubCNF hguard
        cases hseq with
        | cons hfresh hrest =>
          have hdisj_clauses := disjoint_extStep_clauses_extCNF hrest
          have hsxX : s.x ∈ X := hsubX (by simp)
          let y := guardY Γ s.x
          have hy_not : y ∉ (Γ ∪ extCNF seq).vars := guardY_not_mem_vars Γ s.x
          have hxy : s.x ≠ y := (guardY_ne_self Γ s.x).symm
          have hsc_in_seq : s.clauses ⊆ extCNF seq := by
            rw [extCNF_cons] at hsubCNF; exact Finset.subset_union_left.trans hsubCNF
          have hclause_vars : ∀ C ∈ s.clauses, C.vars ⊆ Δ.vars := fun C hC v hv =>
            hΔvars (by
              rw [vars_guardH]
              exact Finset.mem_union_left _ (hsc.vars_extCNF_subset
                (CNF.mem_vars.2 ⟨C, hsc_in_seq hC, hv⟩)))
          have hy_in_Δ : y ∈ Δ.vars := hΔvars (by
            rw [vars_guardH]
            exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨s.x, hsxX, rfl⟩))
          have hyp : y ≠ s.p.1 := fun h => hy_not (CNF.mem_vars.2
            ⟨s.clause1, Finset.mem_union_right _
              (hsc_in_seq (ExtStep.mem_clauses.2 (Or.inl rfl))),
              h ▸ Clause.mem_vars.2 ⟨s.p.2, by simp⟩⟩)
          have hyq : y ≠ s.q.1 := fun h => hy_not (CNF.mem_vars.2
            ⟨s.clause2, Finset.mem_union_right _
              (hsc_in_seq (ExtStep.mem_clauses.2 (Or.inr (Or.inl rfl)))),
              h ▸ Clause.mem_vars.2 ⟨s.q.2, by simp⟩⟩)
          have hH1_mem : guardHClause1 Γ s.x ∈ Δ :=
            hHΔ (mem_guardH.2 (Or.inr ⟨s.x, hsxX, Or.inl rfl⟩))
          have hH2_mem : guardHClause2 Γ s.x ∈ Δ :=
            hHΔ (mem_guardH.2 (Or.inr ⟨s.x, hsxX, Or.inr rfl⟩))
          have hny_c1 : litNeg (y, false) ∉ s.clause1.lits := by
            simp only [litNeg_mk, Bool.not_false, ExtStep.lits_clause1, Finset.mem_insert,
              Finset.mem_singleton, Prod.mk.injEq, Bool.true_eq_false, and_false, false_or]
            intro h; exact hyp (congrArg Prod.fst h)
          have hny_c2 : litNeg (y, false) ∉ s.clause2.lits := by
            simp only [litNeg_mk, Bool.not_false, ExtStep.lits_clause2, Finset.mem_insert,
              Finset.mem_singleton, Prod.mk.injEq, Bool.true_eq_false, and_false, false_or]
            intro h; exact hyq (congrArg Prod.fst h)
          have hy_c3 : litNeg (y, true) ∉ s.clause3.lits := by
            simp only [litNeg_mk, Bool.not_true, ExtStep.lits_clause3, Finset.mem_insert,
              Finset.mem_singleton, Prod.mk.injEq, Bool.false_eq_true, and_false, false_or]
            rintro (h | h)
            · exact hyp (by simpa using congrArg Prod.fst h)
            · exact hyq (by simpa using congrArg Prod.fst h)
          let E1 : Clause ℕ := s.clause1.cons (y, false) hny_c1
          let E2 : Clause ℕ := s.clause2.cons (y, false) hny_c2
          let E3 : Clause ℕ := s.clause3.cons (y, true) hy_c3
          have hE1_vars : E1.vars ⊆ Δ.vars := fun v hv => by
            obtain ⟨b, hb⟩ := Clause.mem_vars.1 hv
            rw [Clause.lits_cons] at hb
            rcases Finset.mem_insert.1 hb with h1 | h2
            · exact (Prod.mk.inj h1).1.symm ▸ hy_in_Δ
            · exact hclause_vars _ (ExtStep.mem_clauses.2 (Or.inl rfl))
                (Clause.mem_vars.2 ⟨b, h2⟩)
          have hE2_vars : E2.vars ⊆ Δ.vars := fun v hv => by
            obtain ⟨b, hb⟩ := Clause.mem_vars.1 hv
            rw [Clause.lits_cons] at hb
            rcases Finset.mem_insert.1 hb with h1 | h2
            · exact (Prod.mk.inj h1).1.symm ▸ hy_in_Δ
            · exact hclause_vars _ (ExtStep.mem_clauses.2 (Or.inr (Or.inl rfl)))
                (Clause.mem_vars.2 ⟨b, h2⟩)
          have hE3_vars : E3.vars ⊆ Δ.vars := fun v hv => by
            obtain ⟨b, hb⟩ := Clause.mem_vars.1 hv
            rw [Clause.lits_cons] at hb
            rcases Finset.mem_insert.1 hb with h1 | h2
            · exact (Prod.mk.inj h1).1.symm ▸ hy_in_Δ
            · exact hclause_vars _ (ExtStep.mem_clauses.2 (Or.inr (Or.inr rfl)))
                (Clause.mem_vars.2 ⟨b, h2⟩)
          have hc1_vars := hclause_vars _ (ExtStep.mem_clauses.2 (Or.inl rfl))
          have hc2_vars := hclause_vars _ (ExtStep.mem_clauses.2 (Or.inr (Or.inl rfl)))
          have hc3_vars := hclause_vars _ (ExtStep.mem_clauses.2 (Or.inr (Or.inr rfl)))
          let L : LitSet ℕ := {(s.x, false), (y, false)}
          let M : LitSet ℕ := {(s.x, true), (y, true)}
          have hguard_s : ∀ D ∈ Δ, s.x ∈ D.vars ∨ y ∈ D.vars →
              D = guardHClause1 Γ s.x ∨ D = guardHClause2 Γ s.x :=
            hguard s List.mem_cons_self
          have hΔ_no_L : ∀ D ∈ Δ, (D.lits ∩ L.image litNeg).Nonempty → ¬ Disjoint D.lits L := by
            intro D hD ⟨l, hl⟩ hdisj
            obtain ⟨hlD, hlL⟩ := Finset.mem_inter.1 hl
            simp only [L, Finset.image_insert, Finset.image_singleton, litNeg_mk, Bool.not_false,
              Finset.mem_insert, Finset.mem_singleton] at hlL
            have hvar : s.x ∈ D.vars ∨ y ∈ D.vars := by
              rcases hlL with rfl | rfl
              · exact Or.inl (Clause.mem_vars.2 ⟨true, hlD⟩)
              · exact Or.inr (Clause.mem_vars.2 ⟨true, hlD⟩)
            rcases hguard_s D hD hvar with rfl | rfl
            · exact (Finset.disjoint_left.1 hdisj) (a := (s.x, false)) (by simp) (by simp [L])
            · exact (Finset.disjoint_left.1 hdisj) (a := (y, false)) (by simp [y]) (by simp [L])
          have hΔ_no_M : ∀ D ∈ Δ, (D.lits ∩ M.image litNeg).Nonempty → ¬ Disjoint D.lits M := by
            intro D hD ⟨l, hl⟩ hdisj
            obtain ⟨hlD, hlM⟩ := Finset.mem_inter.1 hl
            simp only [M, Finset.image_insert, Finset.image_singleton, litNeg_mk, Bool.not_true,
              Finset.mem_insert, Finset.mem_singleton] at hlM
            have hvar : s.x ∈ D.vars ∨ y ∈ D.vars := by
              rcases hlM with rfl | rfl
              · exact Or.inl (Clause.mem_vars.2 ⟨false, hlD⟩)
              · exact Or.inr (Clause.mem_vars.2 ⟨false, hlD⟩)
            rcases hguard_s D hD hvar with rfl | rfl
            · exact (Finset.disjoint_left.1 hdisj) (a := (y, true)) (by simp [y]) (by simp [M])
            · exact (Finset.disjoint_left.1 hdisj) (a := (s.x, true)) (by simp) (by simp [M])
          have hE1_sbc : IsSetBlocked Δ E1 := by
            refine isSetBlocked_iff.2 ⟨L, isSetBlockedFor_iff.2
              ⟨by simp [L], by intro l hl; simp [L, E1] at hl ⊢; grind,
               fun D hD hinter hdisj => absurd hdisj (hΔ_no_L D hD hinter)⟩⟩
          have hc1_res : ∀ Θ, guardHClause1 Γ s.x ∈ Θ → E1 ∈ Θ → ResStep Θ s.clause1 := by
            intro Θ h1 h2
            refine resStep_iff.2 (Or.inl ⟨guardHClause1 Γ s.x, h1, E1, h2, y,
              isResolvent_iff.2 ⟨by simp [y], by simp [E1], ?_⟩⟩)
            ext l
            simp only [lits_guardHClause1, E1, Clause.lits_cons, ExtStep.lits_clause1,
              Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
            have hne1 : (s.x, false) ≠ (y, true) := fun h => hxy (congrArg Prod.fst h)
            have hne2 : (s.x, false) ≠ (y, false) := fun h => hxy (congrArg Prod.fst h)
            have hne3 : s.p ≠ (y, false) := fun h => hyp (congrArg Prod.fst h).symm
            grind
          have hc2_res : ∀ Θ, guardHClause1 Γ s.x ∈ Θ → E2 ∈ Θ → ResStep Θ s.clause2 := by
            intro Θ h1 h2
            refine resStep_iff.2 (Or.inl ⟨guardHClause1 Γ s.x, h1, E2, h2, y,
              isResolvent_iff.2 ⟨by simp [y], by simp [E2], ?_⟩⟩)
            ext l
            simp only [lits_guardHClause1, E2, Clause.lits_cons, ExtStep.lits_clause2,
              Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
            have hne1 : (s.x, false) ≠ (y, true) := fun h => hxy (congrArg Prod.fst h)
            have hne2 : (s.x, false) ≠ (y, false) := fun h => hxy (congrArg Prod.fst h)
            have hne3 : s.q ≠ (y, false) := fun h => hyq (congrArg Prod.fst h).symm
            grind
          have hc3_res : ∀ Θ, E3 ∈ Θ → guardHClause2 Γ s.x ∈ Θ → ResStep Θ s.clause3 := by
            intro Θ h1 h2
            refine resStep_iff.2 (Or.inl ⟨E3, h1, guardHClause2 Γ s.x, h2, y,
              isResolvent_iff.2 ⟨by simp [E3], by simp [y], ?_⟩⟩)
            ext l
            simp only [lits_guardHClause2, E3, Clause.lits_cons, ExtStep.lits_clause3,
              Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
            have hne1 : (s.x, true) ≠ (y, true) := fun h => hxy (congrArg Prod.fst h)
            have hne2 : (s.x, true) ≠ (y, false) := fun h => hxy (congrArg Prod.fst h)
            have hne3 : litNeg s.p ≠ (y, true) := fun h =>
              hyp (by simpa using (congrArg Prod.fst h).symm)
            have hne4 : litNeg s.q ≠ (y, true) := fun h =>
              hyq (by simpa using (congrArg Prod.fst h).symm)
            grind
          have htaut_p : ∀ C : Clause ℕ, s.p ∈ C.lits →
              IsTautological ((E3.lits \ M) ∪ (C.lits \ M.image litNeg)) := by
            intro C hpC
            refine ⟨s.p, Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hpC, ?_⟩),
              Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨by simp [E3], ?_⟩)⟩
            · simp only [M, Finset.image_insert, Finset.image_singleton, litNeg_mk, Bool.not_true,
                Finset.mem_insert, Finset.mem_singleton]
              rintro (h | h)
              · exact s.x_ne_p (congrArg Prod.fst h).symm
              · exact hyp (congrArg Prod.fst h).symm
            · simp only [M, Finset.mem_insert, Finset.mem_singleton]
              rintro (h | h)
              · exact s.x_ne_p (by simpa using (congrArg Prod.fst h).symm)
              · exact hyp (by simpa using (congrArg Prod.fst h).symm)
          have htaut_q : ∀ C : Clause ℕ, s.q ∈ C.lits →
              IsTautological ((E3.lits \ M) ∪ (C.lits \ M.image litNeg)) := by
            intro C hqC
            refine ⟨s.q, Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hqC, ?_⟩),
              Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨by simp [E3], ?_⟩)⟩
            · simp only [M, Finset.image_insert, Finset.image_singleton, litNeg_mk, Bool.not_true,
                Finset.mem_insert, Finset.mem_singleton]
              rintro (h | h)
              · exact s.x_ne_q (congrArg Prod.fst h).symm
              · exact hyq (congrArg Prod.fst h).symm
            · simp only [M, Finset.mem_insert, Finset.mem_singleton]
              rintro (h | h)
              · exact s.x_ne_q (by simpa using (congrArg Prod.fst h).symm)
              · exact hyq (by simpa using (congrArg Prod.fst h).symm)
          -- Construct `Δs` in `2 * s.clauses.card + 1` steps containing `Δ ∪ s.clauses`
          -- and only adding clauses with variables inside `{s.x, y, s.p.1, s.q.1}`!
          have hstep_s : ∃ Δs,
              RedDerivNoNewVars .sbc Δ Δs (2 * s.clauses.card + 1) ∧
              Δ ∪ s.clauses ⊆ Δs ∧
              ∀ D ∈ Δs, D ∈ Δ ∨ D.vars ⊆ {s.x, y, s.p.1, s.q.1} := by
            have hvarsE1 : E1.vars ⊆ {s.x, y, s.p.1, s.q.1} := fun v hv => by
              obtain ⟨b, hb⟩ := Clause.mem_vars.1 hv
              simp only [E1, Clause.lits_cons, ExtStep.lits_clause1, Finset.mem_insert,
                Finset.mem_singleton] at hb
              rcases hb with h | h | h
              · simp [show v = y from congrArg Prod.fst h]
              · simp [show v = s.x from congrArg Prod.fst h]
              · simp [show v = s.p.1 from congrArg Prod.fst h]
            have hvarsE2 : E2.vars ⊆ {s.x, y, s.p.1, s.q.1} := fun v hv => by
              obtain ⟨b, hb⟩ := Clause.mem_vars.1 hv
              simp only [E2, Clause.lits_cons, ExtStep.lits_clause2, Finset.mem_insert,
                Finset.mem_singleton] at hb
              rcases hb with h | h | h
              · simp [show v = y from congrArg Prod.fst h]
              · simp [show v = s.x from congrArg Prod.fst h]
              · simp [show v = s.q.1 from congrArg Prod.fst h]
            have hvarsE3 : E3.vars ⊆ {s.x, y, s.p.1, s.q.1} := fun v hv => by
              obtain ⟨b, hb⟩ := Clause.mem_vars.1 hv
              simp only [E3, Clause.lits_cons, ExtStep.lits_clause3, Finset.mem_insert,
                Finset.mem_singleton] at hb
              rcases hb with h | h | h | h
              · simp [show v = y from congrArg Prod.fst h]
              · simp [show v = s.x from congrArg Prod.fst h]
              · simp [show v = s.p.1 by simpa using congrArg Prod.fst h]
              · simp [show v = s.q.1 by simpa using congrArg Prod.fst h]
            have hvarsC1 : s.clause1.vars ⊆ {s.x, y, s.p.1, s.q.1} := fun v hv =>
              hvarsE1 (Clause.mem_vars.2 (let ⟨b, hb⟩ := Clause.mem_vars.1 hv
                ⟨b, by rw [Clause.lits_cons]; exact Finset.mem_insert_of_mem hb⟩))
            have hvarsC2 : s.clause2.vars ⊆ {s.x, y, s.p.1, s.q.1} := fun v hv =>
              hvarsE2 (Clause.mem_vars.2 (let ⟨b, hb⟩ := Clause.mem_vars.1 hv
                ⟨b, by rw [Clause.lits_cons]; exact Finset.mem_insert_of_mem hb⟩))
            have hvarsC3 : s.clause3.vars ⊆ {s.x, y, s.p.1, s.q.1} := fun v hv =>
              hvarsE3 (Clause.mem_vars.2 (let ⟨b, hb⟩ := Clause.mem_vars.1 hv
                ⟨b, by rw [Clause.lits_cons]; exact Finset.mem_insert_of_mem hb⟩))
            by_cases hpq : s.p = s.q
            · have hc21 : s.clause2 = s.clause1 := by
                ext l; simp [ExtStep.lits_clause1, ExtStep.lits_clause2, hpq]
              have hc13 : s.clause1 ≠ s.clause3 := fun heq => by
                have hmem : (s.x, true) ∈ s.clause1.lits := heq ▸ (by simp)
                simp only [ExtStep.lits_clause1, Finset.mem_insert, Finset.mem_singleton,
                  Prod.mk.injEq, Bool.true_eq_false, and_false, false_or] at hmem
                exact s.x_ne_p (congrArg Prod.fst hmem)
              have hscCard : s.clauses.card = 2 := by
                have hscEq : s.clauses = {s.clause1, s.clause3} := by
                  rw [ExtStep.clauses_eq, hc21]; ext C; simp
                rw [hscEq, Finset.card_pair hc13]
              let Δ1 := insert E1 Δ
              let Δ2 := insert s.clause1 Δ1
              have hE3_sbc : IsSetBlocked Δ2 E3 := by
                refine isSetBlocked_iff.2 ⟨M, isSetBlockedFor_iff.2
                  ⟨by simp [M], by intro l hl; simp [M, E3] at hl ⊢; grind,
                   fun D hD hinter hdisj => ?_⟩⟩
                rcases Finset.mem_insert.1 hD with rfl | hD1
                · exact htaut_p s.clause1 (by simp)
                · rcases Finset.mem_insert.1 hD1 with rfl | hDΔ
                  · exact htaut_p E1 (by simp [E1])
                  · exact absurd hdisj (hΔ_no_M D hDΔ hinter)
              let Δ3 := insert E3 Δ2
              let Δ4 := insert s.clause3 Δ3
              have hder4 : RedDerivNoNewVars .sbc Δ Δ4 5 :=
                (((RedDerivNoNewVars.refl.step
                  (redStep_iff.2 (Or.inr (isRed_sbc_iff.2 hE1_sbc))) hE1_vars).step
                  (redStep_iff.2 (Or.inl (hc1_res Δ1 (Finset.mem_insert_of_mem hH1_mem)
                    (Finset.mem_insert_self _ _)))) hc1_vars).step
                  (redStep_iff.2 (Or.inr (isRed_sbc_iff.2 hE3_sbc))) hE3_vars).step
                  (redStep_iff.2 (Or.inl (hc3_res Δ3 (Finset.mem_insert_self _ _)
                    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                      (Finset.mem_insert_of_mem hH2_mem)))))) hc3_vars
              refine ⟨Δ4, by simpa [hscCard] using hder4, ?_, fun D hD => ?_⟩
              · intro C hC
                rcases Finset.mem_union.1 hC with hCΔ | hCs
                · exact hder4.subset hCΔ
                · rcases ExtStep.mem_clauses.1 hCs with rfl | rfl | rfl
                  · simp [Δ4, Δ3, Δ2]
                  · rw [hc21]; simp [Δ4, Δ3, Δ2]
                  · simp [Δ4]
              · simp only [Δ4, Δ3, Δ2, Δ1, Finset.mem_insert] at hD
                rcases hD with rfl | rfl | rfl | rfl | hDΔ
                · exact Or.inr hvarsC3
                · exact Or.inr hvarsE3
                · exact Or.inr hvarsC1
                · exact Or.inr hvarsE1
                · exact Or.inl hDΔ
            · have hc12 : s.clause1 ≠ s.clause2 := fun heq => by
                have hmem : s.p ∈ s.clause2.lits := heq ▸ (by simp)
                simp only [ExtStep.lits_clause2, Finset.mem_insert, Finset.mem_singleton] at hmem
                rcases hmem with h1 | h2
                · exact s.x_ne_p (congrArg Prod.fst h1).symm
                · exact hpq h2
              have hc13 : s.clause1 ≠ s.clause3 := fun heq => by
                have hmem : (s.x, true) ∈ s.clause1.lits := heq ▸ (by simp)
                simp only [ExtStep.lits_clause1, Finset.mem_insert, Finset.mem_singleton,
                  Prod.mk.injEq, Bool.true_eq_false, and_false, false_or] at hmem
                exact s.x_ne_p (congrArg Prod.fst hmem)
              have hc23 : s.clause2 ≠ s.clause3 := fun heq => by
                have hmem : (s.x, true) ∈ s.clause2.lits := heq ▸ (by simp)
                simp only [ExtStep.lits_clause2, Finset.mem_insert, Finset.mem_singleton,
                  Prod.mk.injEq, Bool.true_eq_false, and_false, false_or] at hmem
                exact s.x_ne_q (congrArg Prod.fst hmem)
              have hscCard : s.clauses.card = 3 := by
                rw [ExtStep.clauses_eq, Finset.card_insert_of_notMem, Finset.card_pair hc23]
                simp [hc12, hc13]
              let Δ1 := insert E1 Δ
              let Δ2 := insert s.clause1 Δ1
              have hE2_sbc : IsSetBlocked Δ2 E2 := by
                refine isSetBlocked_iff.2 ⟨L, isSetBlockedFor_iff.2
                  ⟨by simp [L], by intro l hl; simp [L, E2] at hl ⊢; grind,
                   fun D hD hinter hdisj => ?_⟩⟩
                rcases Finset.mem_insert.1 hD with rfl | hD1
                · exact False.elim ((Finset.disjoint_left.1 hdisj) (a := (s.x, false))
                    (by simp) (by simp [L]))
                · rcases Finset.mem_insert.1 hD1 with rfl | hDΔ
                  · exact False.elim ((Finset.disjoint_left.1 hdisj) (a := (s.x, false))
                      (by simp [E1]) (by simp [L]))
                  · exact absurd hdisj (hΔ_no_L D hDΔ hinter)
              let Δ3 := insert E2 Δ2
              let Δ4 := insert s.clause2 Δ3
              have hE3_sbc : IsSetBlocked Δ4 E3 := by
                refine isSetBlocked_iff.2 ⟨M, isSetBlockedFor_iff.2
                  ⟨by simp [M], by intro l hl; simp [M, E3] at hl ⊢; grind,
                   fun D hD hinter hdisj => ?_⟩⟩
                rcases Finset.mem_insert.1 hD with rfl | hD3
                · exact htaut_q s.clause2 (by simp)
                · rcases Finset.mem_insert.1 hD3 with rfl | hD2
                  · exact htaut_q E2 (by simp [E2])
                  · rcases Finset.mem_insert.1 hD2 with rfl | hD1
                    · exact htaut_p s.clause1 (by simp)
                    · rcases Finset.mem_insert.1 hD1 with rfl | hDΔ
                      · exact htaut_p E1 (by simp [E1])
                      · exact absurd hdisj (hΔ_no_M D hDΔ hinter)
              let Δ5 := insert E3 Δ4
              let Δ6 := insert s.clause3 Δ5
              have hder6 : RedDerivNoNewVars .sbc Δ Δ6 7 :=
                (((((RedDerivNoNewVars.refl.step
                  (redStep_iff.2 (Or.inr (isRed_sbc_iff.2 hE1_sbc))) hE1_vars).step
                  (redStep_iff.2 (Or.inl (hc1_res Δ1 (Finset.mem_insert_of_mem hH1_mem)
                    (Finset.mem_insert_self _ _)))) hc1_vars).step
                  (redStep_iff.2 (Or.inr (isRed_sbc_iff.2 hE2_sbc))) hE2_vars).step
                  (redStep_iff.2 (Or.inl (hc2_res Δ3
                    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                      (Finset.mem_insert_of_mem hH1_mem)))
                    (Finset.mem_insert_self _ _)))) hc2_vars).step
                  (redStep_iff.2 (Or.inr (isRed_sbc_iff.2 hE3_sbc))) hE3_vars).step
                  (redStep_iff.2 (Or.inl (hc3_res Δ5 (Finset.mem_insert_self _ _)
                    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                        (Finset.mem_insert_of_mem hH2_mem)))))))) hc3_vars
              refine ⟨Δ6, by simpa [hscCard] using hder6, ?_, fun D hD => ?_⟩
              · intro C hC
                rcases Finset.mem_union.1 hC with hCΔ | hCs
                · exact hder6.subset hCΔ
                · rcases ExtStep.mem_clauses.1 hCs with rfl | rfl | rfl
                  · simp [Δ6, Δ5, Δ4, Δ3, Δ2]
                  · simp [Δ6, Δ5, Δ4]
                  · simp [Δ6]
              · simp only [Δ6, Δ5, Δ4, Δ3, Δ2, Δ1, Finset.mem_insert] at hD
                rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | hDΔ
                · exact Or.inr hvarsC3
                · exact Or.inr hvarsE3
                · exact Or.inr hvarsC2
                · exact Or.inr hvarsE2
                · exact Or.inr hvarsC1
                · exact Or.inr hvarsE1
                · exact Or.inl hDΔ
          obtain ⟨Δs, hders, hΔs_sub, hΔs_new⟩ := hstep_s
          have hrest_in_seq : extCNF rest ⊆ extCNF seq := by
            rw [extCNF_cons] at hsubCNF; exact Finset.subset_union_right.trans hsubCNF
          obtain ⟨Δ', hderR, hΔ'_sub⟩ := ih (Base ∪ s.clauses) Δs
            (hHΔ.trans hders.subset)
            (hΔvars.trans (CNF.vars_mono hders.subset))
            hrest
            (fun v hv => hsubX (by simp [hv]))
            hrest_in_seq
            (fun t ht D hD hvar => by
              rcases hΔs_new D hD with hDΔ | hDvars
              · exact hguard t (List.mem_cons_of_mem s ht) D hDΔ hvar
              · exfalso
                have htx_rest : t.x ∈ extVars rest := mem_extVars.2 ⟨t, ht, rfl⟩
                have htx_not : t.x ∉ (Base ∪ s.clauses).vars :=
                  Finset.disjoint_left.1 hrest.disjoint_vars htx_rest
                have htx_not_sc : t.x ∉ s.clauses.vars := fun h =>
                  htx_not (CNF.vars_mono Finset.subset_union_right h)
                have htx_ne_x : t.x ≠ s.x := fun h =>
                  htx_not_sc (by rw [s.vars_clauses, h]; simp)
                have htx_ne_p : t.x ≠ s.p.1 := fun h =>
                  htx_not_sc (by rw [s.vars_clauses, h]; simp)
                have htx_ne_q : t.x ≠ s.q.1 := fun h =>
                  htx_not_sc (by rw [s.vars_clauses, h]; simp)
                have htx_in_seq : t.x ∈ (Γ ∪ extCNF seq).vars := by
                  have ht_sub : t.clauses ⊆ extCNF seq :=
                    (clauses_subset_extCNF_of_mem ht).trans hrest_in_seq
                  exact CNF.mem_vars.2 ⟨t.clause1, Finset.mem_union_right _
                    (ht_sub (ExtStep.mem_clauses.2 (Or.inl rfl))),
                    Clause.mem_vars.2 ⟨false, by simp⟩⟩
                rcases hvar with htxD | htyD
                · have hmem := hDvars htxD
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
                  rcases hmem with h1 | h2 | h3 | h4
                  · exact htx_ne_x h1
                  · exact hy_not (h2 ▸ htx_in_seq)
                  · exact htx_ne_p h3
                  · exact htx_ne_q h4
                · have hmem := hDvars htyD
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
                  have hty_not : guardY Γ t.x ∉ (Γ ∪ extCNF seq).vars :=
                    guardY_not_mem_vars Γ t.x
                  rcases hmem with h1 | h2 | h3 | h4
                  · exact hty_not (h1 ▸ CNF.mem_vars.2 ⟨s.clause1, Finset.mem_union_right _
                      (hsc_in_seq (ExtStep.mem_clauses.2 (Or.inl rfl))),
                      Clause.mem_vars.2 ⟨false, by simp⟩⟩)
                  · exact htx_ne_x (guardY_injective Γ h2)
                  · exact hty_not (h3 ▸ CNF.mem_vars.2 ⟨s.clause1, Finset.mem_union_right _
                      (hsc_in_seq (ExtStep.mem_clauses.2 (Or.inl rfl))),
                      Clause.mem_vars.2 ⟨s.p.2, by simp⟩⟩)
                  · exact hty_not (h4 ▸ CNF.mem_vars.2 ⟨s.clause2, Finset.mem_union_right _
                      (hsc_in_seq (ExtStep.mem_clauses.2 (Or.inr (Or.inl rfl)))),
                      Clause.mem_vars.2 ⟨s.q.2, by simp⟩⟩))
          have hcomb := hders.trans hderR
          have hlen : 2 * s.clauses.card + 1 + (2 * (extCNF rest).card + 1) - 1 =
              2 * (extCNF (s :: rest)).card + 1 := by
            rw [extCNF_cons, Finset.card_union_of_disjoint hdisj_clauses]; omega
          refine ⟨Δ', hlen ▸ hcomb, ?_⟩
          rw [extCNF_cons, ← Finset.union_assoc]
          exact (Finset.union_subset_union hΔs_sub Subset.rfl).trans hΔ'_sub
    have hguard0 : ∀ s ∈ seq, ∀ D ∈ guardH Γ, s.x ∈ D.vars ∨ guardY Γ s.x ∈ D.vars →
        D = guardHClause1 Γ s.x ∨ D = guardHClause2 Γ s.x := by
      intro s hs D hD hvar
      have hsxX : s.x ∈ X := mem_extVars.2 ⟨s, hs, rfl⟩
      rcases mem_guardH.1 hD with hDΓ | ⟨z, hz, hDz⟩
      · exfalso
        rcases hvar with h1 | h2
        · exact Finset.disjoint_left.1 hsc.toIsExtensionSeq.disjoint_vars hsxX
            (CNF.mem_vars.2 ⟨D, hDΓ, h1⟩)
        · exact guardY_not_mem_vars Γ s.x
            (CNF.mem_vars.2 ⟨D, Finset.mem_union_left _ hDΓ, h2⟩)
      · have hsx_seq : s.x ∈ (Γ ∪ extCNF seq).vars := CNF.mem_vars.2
          ⟨s.clause1, Finset.mem_union_right _
            (clauses_subset_extCNF_of_mem hs (ExtStep.mem_clauses.2 (Or.inl rfl))),
            Clause.mem_vars.2 ⟨false, by simp⟩⟩
        obtain ⟨t, ht, rfl⟩ := mem_extVars.1 hz
        have htx_seq : t.x ∈ (Γ ∪ extCNF seq).vars := CNF.mem_vars.2
          ⟨t.clause1, Finset.mem_union_right _
            (clauses_subset_extCNF_of_mem ht (ExtStep.mem_clauses.2 (Or.inl rfl))),
            Clause.mem_vars.2 ⟨false, by simp⟩⟩
        rcases hDz with rfl | rfl
        · have hEqx : t.x = s.x := by
            rcases hvar with h1 | h2
            · obtain ⟨b, hb⟩ := Clause.mem_vars.1 h1
              simp only [lits_guardHClause1, Finset.mem_insert, Finset.mem_singleton,
                Prod.mk.injEq] at hb
              rcases hb with ⟨h, _⟩ | ⟨h, _⟩
              · exact h.symm
              · exact absurd (h ▸ hsx_seq) (guardY_not_mem_vars Γ t.x)
            · obtain ⟨b, hb⟩ := Clause.mem_vars.1 h2
              simp only [lits_guardHClause1, Finset.mem_insert, Finset.mem_singleton,
                Prod.mk.injEq] at hb
              rcases hb with ⟨h, _⟩ | ⟨h, _⟩
              · exact absurd (h ▸ htx_seq) (guardY_not_mem_vars Γ s.x)
              · exact (guardY_injective Γ h).symm
          exact Or.inl (by rw [hEqx])
        · have hEqx : t.x = s.x := by
            rcases hvar with h1 | h2
            · obtain ⟨b, hb⟩ := Clause.mem_vars.1 h1
              simp only [lits_guardHClause2, Finset.mem_insert, Finset.mem_singleton,
                Prod.mk.injEq] at hb
              rcases hb with ⟨h, _⟩ | ⟨h, _⟩
              · exact h.symm
              · exact absurd (h ▸ hsx_seq) (guardY_not_mem_vars Γ t.x)
            · obtain ⟨b, hb⟩ := Clause.mem_vars.1 h2
              simp only [lits_guardHClause2, Finset.mem_insert, Finset.mem_singleton,
                Prod.mk.injEq] at hb
              rcases hb with ⟨h, _⟩ | ⟨h, _⟩
              · exact absurd (h ▸ htx_seq) (guardY_not_mem_vars Γ s.x)
              · exact (guardY_injective Γ h).symm
          exact Or.inr (by rw [hEqx])
    obtain ⟨Δ', hder1, hsub'⟩ := hDeriveSeq' seq Γ (guardH Γ) Subset.rfl Subset.rfl
      hsc.toIsExtensionSeq Subset.rfl Subset.rfl hguard0
    obtain ⟨Θ, m', hm'le, hΘ, hempty⟩ := exists_weakeningFree_resProof hres
    have hΘlift : ResDerivNoWeak Δ' (Θ ∪ Δ') m' := by
      have h1 := hΘ.mono_union Δ'
      rwa [Finset.union_eq_right.2 ((Finset.union_subset_union (subset_guardH Γ) Subset.rfl).trans
        hsub')] at h1
    have hder := hder1.trans (hΘlift.toRedDerivNoNewVars .sbc)
    have hbound : 2 * (extCNF seq).card + 1 + m' - 1 ≤ 2 * ((extCNF seq).card + m) := by
      have := hΘ.pos; omega
    rw [← hEqSize]
    have h2eq : (2 : ENat) * (((extCNF seq).card + m : ℕ) : ENat) =
        ((2 * ((extCNF seq).card + m) : ℕ) : ENat) := by
      push_cast; rfl
    rw [h2eq]
    exact (sizeRedMinus_le_of_proof
      (redProofNoNewVars_iff.2 ⟨Θ ∪ Δ', hder, Finset.mem_union_left _ hempty⟩)).trans
      (Nat.cast_le.2 hbound)

/-- **Theorem 4 (Section 1.2 & Section 6)**: `SBC⁻` is exponentially separated from `RAT⁻`. -/
theorem theorem4_sbcMinus_sep_ratMinus : ExpSeparated sizeSBCMinus sizeRATMinus := by
  refine expSeparated_iff.2
    ⟨fun n => guardH (BPHP (Nat.log 2 n + 1)), 1360, 4, 272, 10880, by omega, fun n hn => ?_⟩
  set k := Nat.log 2 n + 1
  have hk1 : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le _)
  have h2k_gt : n < 2 ^ k := Nat.lt_pow_succ_log_self (by decide) n
  have h2k_le : 2 ^ k ≤ 2 * n := by
    have := Nat.pow_log_le_self 2 (by omega : n ≠ 0)
    dsimp [k]; rw [pow_succ]; omega
  refine ⟨fun hsat => BPHP_not_satisfiable k (CNF.satisfiable_mono (subset_guardH _) hsat), ?_,
    bphp_guardH_ratMinus_lower hn h2k_gt h2k_le⟩
  calc sizeSBCMinus (guardH (BPHP k))
      ≤ 2 * sizeER (BPHP k) := lemma48_sizeSBCMinus_guardH_le (BPHP k)
    _ ≤ 2 * (40 * (2 ^ k) ^ 4 + 40 : ℕ) := mul_le_mul_right (sizeER_BPHP_le hk1) 2
    _ ≤ ((1360 * n ^ 4 : ℕ) : ENat) := by
      have h2eq : (2 : ENat) * ((40 * (2 ^ k) ^ 4 + 40 : ℕ) : ENat) =
          ((2 * (40 * (2 ^ k) ^ 4 + 40) : ℕ) : ENat) := by push_cast; rfl
      rw [h2eq, Nat.cast_le]
      have hpow4 : (2 ^ k) ^ 4 ≤ (2 * n) ^ 4 := Nat.pow_le_pow_left h2k_le 4
      have h2n4 : (2 * n) ^ 4 = 16 * n ^ 4 := by ring
      have hn4 : 1 ≤ n ^ 4 := Nat.one_le_pow 4 n (by omega)
      omega

/-! ### Section 7: Theorem 5 (`SBC⁻` vs `GER⁻`) and `BC⁻` Separation -/

/-- **Theorem 5 (Section 1.2 & Section 7)**: `SBC⁻` is exponentially separated from `GER⁻`. -/
theorem theorem5_sbcMinus_sep_gerMinus : ExpSeparated sizeSBCMinus sizeGERMinus := by
  refine expSeparated_iff.2 ⟨PHP, 18, 4, 24, 1, by omega, fun n hn => ?_⟩
  refine ⟨PHP_not_satisfiable n, ?_, kullmann_sizeGERMinus_PHP hn⟩
  refine (lemma49_sizeSBCMinus_PHP_le hn).trans ?_
  rw [Nat.cast_le]
  have h1 : 1 ≤ n ^ 4 := Nat.one_le_pow 4 n (by omega)
  omega

/-- Corollary (Abstract / Section 7): `SBC⁻` is exponentially separated from `BC⁻`. -/
theorem sbcMinus_sep_bcMinus : ExpSeparated sizeSBCMinus sizeBCMinus :=
  theorem5_sbcMinus_sep_gerMinus.mono_right sizeGERMinus_le_sizeBCMinus

/-! ### Unconditional Non-Degenerate Joint Non-Vacuity Witnesses -/

/-- Joint non-vacuity witness on non-degenerate `PHP 2` and `BPHP 2` instances:
both base formulas and their guarded images `guardG (PHP 2)` and `guardH (BPHP 2)` are nonempty,
unsatisfiable, have nontrivial kernels (`kernel (PHP 2) = PHP 2`), and admit finite `ER` proofs. -/
theorem nonvacuity_guarded_separations :
    (PHP 2).Nonempty ∧ ¬ CNF.Satisfiable (PHP 2) ∧ kernel (PHP 2) = PHP 2 ∧
    sizeER (PHP 2) < ⊤ ∧ (guardG (PHP 2)).Nonempty ∧ ¬ CNF.Satisfiable (guardG (PHP 2)) ∧
    (BPHP 2).Nonempty ∧ ¬ CNF.Satisfiable (BPHP 2) ∧
    sizeER (BPHP 2) < ⊤ ∧ (guardH (BPHP 2)).Nonempty ∧ ¬ CNF.Satisfiable (guardH (BPHP 2)) := by
  have hPHPne : (PHP 2).Nonempty :=
    ⟨phpPigeonClause 2 ⟨0, by decide⟩, mem_PHP.2 (Or.inl ⟨⟨0, by decide⟩, rfl⟩)⟩
  have hBPHPne : (BPHP 2).Nonempty :=
    ⟨bphpClause 2 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide),
      bphpClause_mem_BPHP 2 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide)⟩
  refine ⟨hPHPne, PHP_not_satisfiable 2, kernel_PHP (by decide),
    lt_of_le_of_lt (sizeER_PHP_le (by decide)) (ENat.natCast_lt_top _),
    hPHPne.mono (subset_guardG _),
    fun h => PHP_not_satisfiable 2 (CNF.satisfiable_mono (subset_guardG _) h),
    hBPHPne, BPHP_not_satisfiable 2,
    lt_of_le_of_lt (sizeER_BPHP_le (by decide)) (ENat.natCast_lt_top _),
    hBPHPne.mono (subset_guardH _),
    fun h => BPHP_not_satisfiable 2 (CNF.satisfiable_mono (subset_guardH _) h)⟩

end Papers.lipics_itcs_2023_101
