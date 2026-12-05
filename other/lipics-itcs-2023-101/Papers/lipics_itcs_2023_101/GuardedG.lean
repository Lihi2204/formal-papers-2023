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

public import Papers.lipics_itcs_2023_101.PigeonholeLower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Guarded Transformation `G(Γ)` and `RAT⁻` vs `GER⁻` Separation (Section 5.1)

Formalization of Section 5.1 of Yolcu and Heule, *Exponential Separations Using Guarded Extension
Variables*, LIPIcs ITCS 2023: the guarded transformation `G(Γ)` (`guardG`), Lemmas 41, 42, and 43,
**Theorem 44** (`RAT⁻` is exponentially separated from `GER⁻`), and the resulting separation from
`BC⁻`.

## Main definitions

* `ExpSeparated`: exponential separation of proof-size measures (Section 2.2, after Definition 11).
* `minERSeq`, `guardG`: minimum-size scoped extension sequence and guarded formula `G(Γ)` (eq. 4).

## Main results

* `lemma41_sizeRATMinus_guardG_le`: `size_{RAT⁻}(G(Γ)) ≤ size_ER(Γ)` (Lemma 41).
* `lemma42_sizeRes_le_sizeBCMinus_guardG`: `size_Res(Γ ∪ B⁻(Γ)) ≤ size_{BC⁻}(G(Γ))` (Lemma 42).
* `lemma43_sizeRes_le_sizeGERMinus_guardG`: `size_Res(Γ ∪ B⁻(Γ)) ≤ size_{GER⁻}(G(Γ))` (Lemma 43).
* `theorem44_ratMinus_sep_gerMinus`, `ratMinus_sep_bcMinus`: Theorem 44 and `BC⁻` corollary.
-/

public section

namespace Papers.lipics_itcs_2023_101

open Cslib.Logic.PL Finset

/-! ### Exponential Separation (Section 2.2) and Guarded Formulas `G(Γ)` and `H(Γ)` -/

/-- Proof system `P` is **exponentially separated** from `Q` (Section 2.2, after Definition 11):
there exists a sequence `Γ : ℕ → CNF ℕ` of unsatisfiable CNFs with `P (Γ n) = n ^ O(1)` and
`Q (Γ n) = 2 ^ Ω(n)`. -/
def ExpSeparated (P Q : CNF ℕ → ENat) : Prop :=
  ∃ (Γ : ℕ → CNF ℕ) (c d k n₀ : ℕ), 1 ≤ k ∧
    ∀ n ≥ n₀,
      ¬ CNF.Satisfiable (Γ n) ∧
      P (Γ n) ≤ (c * n ^ d : ℕ) ∧
      (2 ^ (n / k) : ENat) ≤ Q (Γ n)

theorem expSeparated_iff {P Q : CNF ℕ → ENat} :
    ExpSeparated P Q ↔
      ∃ (Γ : ℕ → CNF ℕ) (c d k n₀ : ℕ), 1 ≤ k ∧
        ∀ n ≥ n₀,
          ¬ CNF.Satisfiable (Γ n) ∧
          P (Γ n) ≤ (c * n ^ d : ℕ) ∧
          (2 ^ (n / k) : ENat) ≤ Q (Γ n) :=
  Iff.rfl

theorem ExpSeparated.mono_right {P Q₁ Q₂ : CNF ℕ → ENat} (h : ExpSeparated P Q₁)
    (hle : ∀ Γ, Q₁ Γ ≤ Q₂ Γ) : ExpSeparated P Q₂ := by
  obtain ⟨Γ, c, d, k, n₀, hk, hspec⟩ := h
  exact ⟨Γ, c, d, k, n₀, hk, fun n hn =>
    let ⟨hu, hp, hq⟩ := hspec n hn
    ⟨hu, hp, hq.trans (hle (Γ n))⟩⟩

/-- Canonical minimum-size scoped extension sequence for an unsatisfiable CNF `Γ` (`[]` if
satisfiable). -/
noncomputable def minERSeq (Γ : CNF ℕ) : List (ExtStep ℕ) := by
  classical exact if h : sizeER Γ < ⊤ then (exists_min_scoped_erProof h).choose else []

theorem minERSeq_spec {Γ : CNF ℕ} (h : sizeER Γ < ⊤) :
    ∃ m : ℕ,
      IsScopedExtensionSeq Γ (minERSeq Γ) ∧
      ResProof (Γ ∪ extCNF (minERSeq Γ)) m ∧
      (((extCNF (minERSeq Γ)).card + m : ℕ) : ENat) = sizeER Γ := by
  classical
  have hspec := (exists_min_scoped_erProof h).choose_spec
  simpa [minERSeq, dite_eq_left h] using hspec

theorem minERSeq_eq_nil_of_satisfiable {Γ : CNF ℕ} (hsat : CNF.Satisfiable Γ) :
    minERSeq Γ = [] := by
  classical
  have htop : ¬ sizeER Γ < ⊤ := by
    intro hlt
    obtain ⟨m, hsc, hres, -⟩ := minERSeq_spec hlt
    have her : ERProof Γ ((extCNF (minERSeq Γ)).card + m) :=
      erProof_iff.2 ⟨extCNF (minERSeq Γ), m,
        isExtension_iff.2 ⟨minERSeq Γ, hsc.toIsExtensionSeq, rfl⟩, hres, rfl⟩
    exact her.not_satisfiable hsat
  simp [minERSeq, htop]

theorem minERSeq_disjoint_vars (Γ : CNF ℕ) :
    Disjoint (extVars (minERSeq Γ)) Γ.vars := by
  by_cases hlt : sizeER Γ < ⊤
  · obtain ⟨_, hsc, -, -⟩ := minERSeq_spec hlt
    exact hsc.toIsExtensionSeq.disjoint_vars
  · classical
    simp [minERSeq, hlt]

/-- Guarded formula `G(Γ)` of Section 5.1, equation (4):
`G(Γ) = Γ ∪ ⋃_{x ∈ X} ((x ∨ Γ) ∪ (¬x ∨ Γ))` where `X` are the extension variables of a
minimum-size scoped `ER` proof of `Γ`. -/
noncomputable def guardG (Γ : CNF ℕ) : CNF ℕ :=
  Γ ∪ (extVars (minERSeq Γ)).biUnion fun x =>
    CNF.disjClause (Clause.unit (x, true)) Γ ∪ CNF.disjClause (Clause.unit (x, false)) Γ


theorem subset_guardG (Γ : CNF ℕ) : Γ ⊆ guardG Γ := Finset.subset_union_left

theorem guardG_satisfiable_of_satisfiable {Γ : CNF ℕ} (hsat : CNF.Satisfiable Γ) :
    CNF.Satisfiable (guardG Γ) := by
  have hnil := minERSeq_eq_nil_of_satisfiable hsat
  simpa [guardG, hnil] using hsat

theorem IsScopedExtensionSeq.vars_extCNF_subset {V : Type*} [DecidableEq V]
    {Γ : CNF V} {seq : List (ExtStep V)} (h : IsScopedExtensionSeq Γ seq) :
    (extCNF seq).vars ⊆ Γ.vars ∪ extVars seq := by
  induction h with
  | nil => simp
  | @cons Γ s rest hfresh hp hq hrest ih =>
    rw [extCNF_cons, CNF.vars_union, s.vars_clauses, extVars_cons]
    refine Finset.union_subset ?_ ?_
    · intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
      · exact Finset.mem_union_left _ hp
      · exact Finset.mem_union_left _ hq
    · intro v hv
      have h1 := ih hv
      rw [CNF.vars_union, s.vars_clauses] at h1
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h1 ⊢
      rcases h1 with ((hG | rfl | rfl | rfl) | hR)
      · exact Or.inl hG
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl hp
      · exact Or.inl hq
      · exact Or.inr (Or.inr hR)

private theorem vars_guardG {Γ : CNF ℕ} (hunsat : ¬ CNF.Satisfiable Γ) :
    (guardG Γ).vars = Γ.vars ∪ extVars (minERSeq Γ) := by
  have hne : Γ.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    exact hunsat (CNF.satisfiable_iff.2 ⟨fun _ => false, totalSatisfiesCNF_iff.2 (by simp [h])⟩)
  obtain ⟨D0, hD0⟩ := hne
  have hdisj := minERSeq_disjoint_vars Γ
  ext v
  simp only [guardG, CNF.vars_union, Finset.mem_union]
  constructor
  · rintro (hG | hB)
    · exact Or.inl hG
    · obtain ⟨C, hC, hvC⟩ := CNF.mem_vars.1 hB
      obtain ⟨x, hx, hCx⟩ := Finset.mem_biUnion.1 hC
      obtain ⟨b, hb⟩ := Clause.mem_vars.1 hvC
      rcases Finset.mem_union.1 hCx with h1 | h2
      · obtain ⟨D, hD, hClits⟩ := CNF.mem_disjClause.1 h1
        rw [hClits, Clause.lits_unit, Finset.mem_union, Finset.mem_singleton] at hb
        rcases hb with hEq | hDmem
        · exact Or.inr ((Prod.mk.inj hEq).1 ▸ hx)
        · exact Or.inl (CNF.mem_vars.2 ⟨D, hD, Clause.mem_vars.2 ⟨b, hDmem⟩⟩)
      · obtain ⟨D, hD, hClits⟩ := CNF.mem_disjClause.1 h2
        rw [hClits, Clause.lits_unit, Finset.mem_union, Finset.mem_singleton] at hb
        rcases hb with hEq | hDmem
        · exact Or.inr ((Prod.mk.inj hEq).1 ▸ hx)
        · exact Or.inl (CNF.mem_vars.2 ⟨D, hD, Clause.mem_vars.2 ⟨b, hDmem⟩⟩)
  · rintro (hG | hx)
    · exact Or.inl hG
    · right
      have hxnot : v ∉ D0.vars := fun h =>
        Finset.disjoint_left.1 hdisj hx (CNF.mem_vars.2 ⟨D0, hD0, h⟩)
      have hnt : ¬ IsTautological ((Clause.unit (v, true)).lits ∪ D0.lits) := by
        rintro ⟨l, h1, h2⟩
        simp only [Clause.lits_unit, Finset.mem_union, Finset.mem_singleton] at h1 h2
        rcases h1 with rfl | h1 <;> rcases h2 with h2 | h2
        · exact litNeg_ne_self _ h2
        · exact hxnot (Clause.mem_vars.2 ⟨false, h2⟩)
        · exact hxnot (Clause.mem_vars.2 ⟨false, by simpa [litNeg_eq_iff.1 h2] using h1⟩)
        · exact D0.nontaut ⟨l, h1, h2⟩
      let E : Clause ℕ := ⟨(Clause.unit (v, true)).lits ∪ D0.lits, hnt⟩
      refine CNF.mem_vars.2 ⟨E, Finset.mem_biUnion.2 ⟨v, hx, Finset.mem_union_left _
        (CNF.mem_disjClause.2 ⟨D0, hD0, rfl⟩)⟩, Clause.mem_vars.2 ⟨true, by simp [E]⟩⟩


/-! ### Section 5.1: Lemmas 41–43 and Theorem 44 (`RAT⁻` vs `GER⁻`) -/

/-- **Lemma 41 (Section 5.1)**: For every CNF `Γ`, `size_{RAT⁻}(G(Γ)) ≤ size_ER(Γ)`. -/
theorem lemma41_sizeRATMinus_guardG_le (Γ : CNF ℕ) :
    sizeRATMinus (guardG Γ) ≤ sizeER Γ := by
  by_cases htop : sizeER Γ = ⊤
  · rw [htop]; exact le_top
  · have hlt : sizeER Γ < ⊤ := lt_top_iff_ne_top.2 htop
    obtain ⟨m, hsc, hres, hEqSize⟩ := minERSeq_spec hlt
    have hunsat : ¬ CNF.Satisfiable Γ := by
      intro hsat
      have her : ERProof Γ ((extCNF (minERSeq Γ)).card + m) :=
        erProof_iff.2 ⟨extCNF (minERSeq Γ), m,
          isExtension_iff.2 ⟨minERSeq Γ, hsc.toIsExtensionSeq, rfl⟩, hres, rfl⟩
      exact her.not_satisfiable hsat
    have hGvars : (guardG Γ).vars = Γ.vars ∪ extVars (minERSeq Γ) := vars_guardG hunsat
    have hseqVarsAll : (extCNF (minERSeq Γ)).vars ⊆ (guardG Γ).vars :=
      hGvars ▸ hsc.vars_extCNF_subset
    have hDeriveSeq : ∀ (seq : List (ExtStep ℕ)) (Base Δ : CNF ℕ),
        Γ ⊆ Δ →
        (guardG Γ).vars ⊆ Δ.vars →
        IsExtensionSeq Base seq →
        (extCNF seq).vars ⊆ (guardG Γ).vars →
        (∀ s ∈ seq, ∀ C ∈ Δ, ∀ b : Bool, (s.x, b) ∈ C.lits →
          ∃ D ∈ Γ, D.lits ⊆ C.lits.erase (s.x, b)) →
        RedDerivNoNewVars .rat Δ (Δ ∪ extCNF seq) ((extCNF seq).card + 1) := by
      intro seq
      induction seq with
      | nil => intro _ Δ _ _ _ _ _; simpa using RedDerivNoNewVars.refl
      | @cons s rest ih =>
        intro Base Δ hΓΔ hΔvars hseq hseqVars hguard
        cases hseq with
        | cons hfresh hrest =>
          have hdisj_clauses := disjoint_extStep_clauses_extCNF hrest
          have hclause_vars : ∀ C ∈ s.clauses, C.vars ⊆ Δ.vars := fun C hC v hv =>
            hΔvars (hseqVars (CNF.mem_vars.2 ⟨C, by
              rw [extCNF_cons]; exact Finset.mem_union_left _ hC, hv⟩))
          have hc1_vars : s.clause1.vars ⊆ Δ.vars :=
            hclause_vars _ (ExtStep.mem_clauses.2 (Or.inl rfl))
          have hc2_vars : s.clause2.vars ⊆ Δ.vars :=
            hclause_vars _ (ExtStep.mem_clauses.2 (Or.inr (Or.inl rfl)))
          have hc3_vars : s.clause3.vars ⊆ Δ.vars :=
            hclause_vars _ (ExtStep.mem_clauses.2 (Or.inr (Or.inr rfl)))
          have hs_guard : ∀ C ∈ Δ, ∀ b : Bool, (s.x, b) ∈ C.lits →
              ∃ D ∈ Γ, D.lits ⊆ C.lits.erase (s.x, b) :=
            hguard s List.mem_cons_self
          have hc1_rat : IsRAT Δ s.clause1 := by
            refine isRAT_iff.2 ⟨(s.x, false), isRATFor_iff.2 ⟨by simp, fun C hC hnp => ?_⟩⟩
            obtain ⟨D, hD, hDC⟩ := hs_guard C hC true (by simpa using hnp)
            exact upDerivesLitSet_of_mem_subset (hΓΔ hD)
              (hDC.trans Finset.subset_union_right)
          have hstep_s : RedDerivNoNewVars .rat Δ (Δ ∪ s.clauses) (s.clauses.card + 1) := by
            by_cases hpq : s.p = s.q
            · have hc21 : s.clause2 = s.clause1 := by
                ext l; simp [ExtStep.lits_clause1, ExtStep.lits_clause2, hpq]
              have hc13 : s.clause1 ≠ s.clause3 := fun heq => by
                have hmem : (s.x, true) ∈ s.clause1.lits := heq ▸ (by simp)
                simp only [ExtStep.lits_clause1, Finset.mem_insert, Finset.mem_singleton,
                  Prod.mk.injEq, Bool.true_eq_false, and_false, false_or] at hmem
                exact s.x_ne_p (congrArg Prod.fst hmem)
              have hscEq : s.clauses = {s.clause1, s.clause3} := by
                rw [ExtStep.clauses_eq, hc21]
                ext C; simp
              have hscCard : s.clauses.card = 2 := by
                rw [hscEq, Finset.card_pair hc13]
              let Δ1 := insert s.clause1 Δ
              have hc3_rat : IsRAT Δ1 s.clause3 := by
                refine isRAT_iff.2 ⟨(s.x, true), isRATFor_iff.2 ⟨by simp, fun C hC hnp => ?_⟩⟩
                rcases Finset.mem_insert.1 hC with rfl | hCΔ
                · refine upDerivesLitSet_of_isTautological _ ⟨s.p, ?_, ?_⟩
                  · exact Finset.mem_union_right _ (Finset.mem_erase.2
                      ⟨fun h => s.x_ne_p (congrArg Prod.fst h).symm, by simp⟩)
                  · exact Finset.mem_union_left _ (Finset.mem_erase.2
                      ⟨fun h => s.x_ne_p (by simpa using (congrArg Prod.fst h).symm), by simp⟩)
                · obtain ⟨D, hD, hDC⟩ := hs_guard C hCΔ false (by simpa using hnp)
                  exact upDerivesLitSet_of_mem_subset (Finset.mem_insert_of_mem (hΓΔ hD))
                    (hDC.trans Finset.subset_union_right)
              have hUnionEq : insert s.clause3 Δ1 = Δ ∪ s.clauses := by
                rw [hscEq]; ext C
                simp only [Δ1, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
                tauto
              rw [hscCard, ← hUnionEq]
              exact (RedDerivNoNewVars.refl.step
                (redStep_iff.2 (Or.inr (isRed_rat_iff.2 hc1_rat))) hc1_vars).step
                (redStep_iff.2 (Or.inr (isRed_rat_iff.2 hc3_rat))) hc3_vars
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
              let Δ1 := insert s.clause1 Δ
              have hc2_rat : IsRAT Δ1 s.clause2 := by
                refine isRAT_iff.2 ⟨(s.x, false), isRATFor_iff.2 ⟨by simp, fun C hC hnp => ?_⟩⟩
                rcases Finset.mem_insert.1 hC with rfl | hCΔ
                · simp only [litNeg_mk, Bool.not_false, ExtStep.lits_clause1, Finset.mem_insert,
                    Finset.mem_singleton, Prod.mk.injEq, Bool.true_eq_false, and_false,
                    false_or] at hnp
                  exact absurd (congrArg Prod.fst hnp) s.x_ne_p
                · obtain ⟨D, hD, hDC⟩ := hs_guard C hCΔ true (by simpa using hnp)
                  exact upDerivesLitSet_of_mem_subset (Finset.mem_insert_of_mem (hΓΔ hD))
                    (hDC.trans Finset.subset_union_right)
              let Δ2 := insert s.clause2 Δ1
              have hc3_rat : IsRAT Δ2 s.clause3 := by
                refine isRAT_iff.2 ⟨(s.x, true), isRATFor_iff.2 ⟨by simp, fun C hC hnp => ?_⟩⟩
                rcases Finset.mem_insert.1 hC with rfl | hC1
                · refine upDerivesLitSet_of_isTautological _ ⟨s.q, ?_, ?_⟩
                  · exact Finset.mem_union_right _ (Finset.mem_erase.2
                      ⟨fun h => s.x_ne_q (congrArg Prod.fst h).symm, by simp⟩)
                  · exact Finset.mem_union_left _ (Finset.mem_erase.2
                      ⟨fun h => s.x_ne_q (by simpa using (congrArg Prod.fst h).symm), by simp⟩)
                · rcases Finset.mem_insert.1 hC1 with rfl | hCΔ
                  · refine upDerivesLitSet_of_isTautological _ ⟨s.p, ?_, ?_⟩
                    · exact Finset.mem_union_right _ (Finset.mem_erase.2
                        ⟨fun h => s.x_ne_p (congrArg Prod.fst h).symm, by simp⟩)
                    · exact Finset.mem_union_left _ (Finset.mem_erase.2
                        ⟨fun h => s.x_ne_p (by simpa using (congrArg Prod.fst h).symm), by simp⟩)
                  · obtain ⟨D, hD, hDC⟩ := hs_guard C hCΔ false (by simpa using hnp)
                    exact upDerivesLitSet_of_mem_subset
                      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hΓΔ hD)))
                      (hDC.trans Finset.subset_union_right)
              have hUnionEq : insert s.clause3 Δ2 = Δ ∪ s.clauses := by
                rw [ExtStep.clauses_eq]; ext C
                simp only [Δ2, Δ1, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
                tauto
              rw [hscCard, ← hUnionEq]
              exact ((RedDerivNoNewVars.refl.step
                (redStep_iff.2 (Or.inr (isRed_rat_iff.2 hc1_rat))) hc1_vars).step
                (redStep_iff.2 (Or.inr (isRed_rat_iff.2 hc2_rat))) hc2_vars).step
                (redStep_iff.2 (Or.inr (isRed_rat_iff.2 hc3_rat))) hc3_vars
          have hrest_der := ih (Base ∪ s.clauses) (Δ ∪ s.clauses)
            (hΓΔ.trans Finset.subset_union_left)
            (hΔvars.trans (CNF.vars_mono Finset.subset_union_left))
            hrest
            ((CNF.vars_mono (by rw [extCNF_cons]; exact Finset.subset_union_right)).trans hseqVars)
            (fun t ht C hC b hb => by
              rcases Finset.mem_union.1 hC with hCΔ | hCs
              · exact hguard t (List.mem_cons_of_mem s ht) C hCΔ b hb
              · exfalso
                have htx_in : t.x ∈ extVars rest := mem_extVars.2 ⟨t, ht, rfl⟩
                have htx_vars : t.x ∈ (Base ∪ s.clauses).vars :=
                  CNF.mem_vars.2 ⟨C, Finset.mem_union_right _ hCs, Clause.mem_vars.2 ⟨b, hb⟩⟩
                exact Finset.disjoint_left.1 hrest.disjoint_vars htx_in htx_vars)
          have hcomb := hstep_s.trans hrest_der
          have hEqCNF : (Δ ∪ s.clauses) ∪ extCNF rest = Δ ∪ extCNF (s :: rest) := by
            rw [extCNF_cons, Finset.union_assoc]
          have hEqCard : s.clauses.card + 1 + ((extCNF rest).card + 1) - 1 =
              (extCNF (s :: rest)).card + 1 := by
            rw [extCNF_cons, Finset.card_union_of_disjoint hdisj_clauses]
            omega
          simpa [hEqCNF, hEqCard] using hcomb
    have hguard0 : ∀ s ∈ minERSeq Γ, ∀ C ∈ guardG Γ, ∀ b : Bool, (s.x, b) ∈ C.lits →
        ∃ D ∈ Γ, D.lits ⊆ C.lits.erase (s.x, b) := by
      intro s hs C hC b hb
      have hsx : s.x ∈ extVars (minERSeq Γ) := mem_extVars.2 ⟨s, hs, rfl⟩
      have hdisj := hsc.toIsExtensionSeq.disjoint_vars
      rcases Finset.mem_union.1 hC with hCΓ | hCB
      · exfalso
        exact Finset.disjoint_left.1 hdisj hsx
          (CNF.mem_vars.2 ⟨C, hCΓ, Clause.mem_vars.2 ⟨b, hb⟩⟩)
      · obtain ⟨x, hx, hCx⟩ := Finset.mem_biUnion.1 hCB
        have hcase : ∀ (pol : Bool), C ∈ CNF.disjClause (Clause.unit (x, pol)) Γ →
            ∃ D ∈ Γ, D.lits ⊆ C.lits.erase (s.x, b) := by
          intro pol hCpol
          obtain ⟨D, hD, hClits⟩ := CNF.mem_disjClause.1 hCpol
          refine ⟨D, hD, fun l hl => Finset.mem_erase.2 ⟨?_, ?_⟩⟩
          · rintro rfl
            exact Finset.disjoint_left.1 hdisj hsx
              (CNF.mem_vars.2 ⟨D, hD, Clause.mem_vars.2 ⟨b, hl⟩⟩)
          · rw [hClits]; exact Finset.mem_union_right _ hl
        rcases Finset.mem_union.1 hCx with h1 | h2
        · exact hcase true h1
        · exact hcase false h2
    have hder1 := hDeriveSeq (minERSeq Γ) Γ (guardG Γ) (subset_guardG Γ) Finset.Subset.rfl
      hsc.toIsExtensionSeq hseqVarsAll hguard0
    obtain ⟨Θ, m', hm'le, hΘ, hempty⟩ := exists_weakeningFree_resProof hres
    have hΘlift : ResDerivNoWeak (guardG Γ ∪ extCNF (minERSeq Γ))
        (Θ ∪ (guardG Γ ∪ extCNF (minERSeq Γ))) m' := by
      have h1 := hΘ.mono_union (guardG Γ ∪ extCNF (minERSeq Γ))
      rwa [Finset.union_eq_right.2
        (Finset.union_subset_union (subset_guardG Γ) Finset.Subset.rfl)] at h1
    have hder := hder1.trans (hΘlift.toRedDerivNoNewVars .rat)
    have hbound : (extCNF (minERSeq Γ)).card + 1 + m' - 1 ≤ (extCNF (minERSeq Γ)).card + m := by
      have := hΘ.pos; omega
    rw [← hEqSize]
    exact (sizeRedMinus_le_of_proof
      (redProofNoNewVars_iff.2 ⟨_, hder, Finset.mem_union_left _ hempty⟩)).trans
      (Nat.cast_le.2 hbound)

private theorem guardG_subset_proj {Γ : CNF ℕ}
    {x : ℕ} (hx : x ∈ extVars (minERSeq Γ)) (b : Bool) :
    Γ ⊆ CNF.proj (x, b) (guardG Γ) := by
  have hdisj := minERSeq_disjoint_vars Γ
  intro D hD
  have hxnot : x ∉ D.vars := fun h =>
    Finset.disjoint_left.1 hdisj hx (CNF.mem_vars.2 ⟨D, hD, h⟩)
  have hnt : ¬ IsTautological ((Clause.unit (x, b)).lits ∪ D.lits) := by
    rintro ⟨l, h1, h2⟩
    simp only [Clause.lits_unit, Finset.mem_union, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | h1 <;> rcases h2 with h2 | h2
    · exact litNeg_ne_self _ h2
    · exact hxnot (Clause.mem_vars.2 ⟨!b, h2⟩)
    · exact hxnot (Clause.mem_vars.2 ⟨!b, by simpa [litNeg_eq_iff.1 h2] using h1⟩)
    · exact D.nontaut ⟨l, h1, h2⟩
  let E : Clause ℕ := ⟨(Clause.unit (x, b)).lits ∪ D.lits, hnt⟩
  have hE : E ∈ guardG Γ := by
    refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨x, hx, ?_⟩)
    cases b
    · exact Finset.mem_union_right _ (CNF.mem_disjClause.2 ⟨D, hD, rfl⟩)
    · exact Finset.mem_union_left _ (CNF.mem_disjClause.2 ⟨D, hD, rfl⟩)
  have hmem : (x, b) ∈ E.lits := by simp [E]
  have herase : E.erase (x, b) = D := by
    ext l
    simp only [Clause.lits_erase, E, Clause.lits_unit, Finset.mem_erase, Finset.mem_union,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hne, rfl | hl⟩
      · exact absurd rfl hne
      · exact hl
    · intro hl
      refine ⟨?_, Or.inr hl⟩
      rintro rfl
      exact hxnot (Clause.mem_vars.2 ⟨b, hl⟩)
  exact CNF.mem_proj.2 ⟨E, hE, hmem, herase⟩

private theorem guardG_not_blocked_on_extVar {Γ : CNF ℕ} (hunsat : ¬ CNF.Satisfiable Γ)
    {p : Literal ℕ} {C : Clause ℕ} (hblk : IsBlockedFor (guardG Γ) p C) :
    p.1 ∉ extVars (minERSeq Γ) := by
  intro hpX
  have hsatProj := PartialAssign.satisfiesCNF_iff.1 (lemma35_isBlockedFor_iff.1 hblk).2
  have hproj : Γ ⊆ CNF.proj (litNeg p) (guardG Γ) := by
    rcases p with ⟨x, b⟩
    exact guardG_subset_proj hpX (!b)
  have hsatΓ : ∀ D ∈ Γ, (C.erase p).negAssign.SatisfiesClause D := fun D hD =>
    hsatProj D (hproj hD)
  apply hunsat
  refine CNF.satisfiable_iff.2 ⟨fun v => ((C.erase p).negAssign v).getD false,
    totalSatisfiesCNF_iff.2 fun D hD => ?_⟩
  obtain ⟨l, hl, hsatl⟩ := PartialAssign.satisfiesClause_iff.1 (hsatΓ D hD)
  rw [PartialAssign.satisfiesLit_iff] at hsatl
  exact totalSatisfiesClause_iff.2 ⟨l, hl, by rw [hsatl]; rfl⟩

/-- **Lemma 42 (Section 5.1)**: For every CNF `Γ`, `size_Res(Γ ∪ B⁻(Γ)) ≤ size_{BC⁻}(G(Γ))`. -/
theorem lemma42_sizeRes_le_sizeBCMinus_guardG (Γ : CNF ℕ) :
    sizeRes (Γ ∪ blockedSetMinus Γ) ≤ sizeBCMinus (guardG Γ) := by
  by_cases hsat : CNF.Satisfiable Γ
  · have hsatG : CNF.Satisfiable (guardG Γ) := guardG_satisfiable_of_satisfiable hsat
    refine le_sizeRedMinus_of_forall fun N hN => absurd hsatG hN.not_satisfiable
  · have hGvars := vars_guardG hsat
    have hdisj := minERSeq_disjoint_vars Γ
    let X := extVars (minERSeq Γ)
    let α : PartialAssign ℕ := fun z => if z ∈ X then some true else none
    have hsub : CNF.restrict α (guardG Γ ∪ blockedSetMinus (guardG Γ)) ⊆
        Γ ∪ blockedSetMinus Γ := by
      intro E hE
      obtain ⟨C, hC, hnsatC, rfl⟩ := CNF.mem_restrict.1 hE
      rw [Finset.mem_union]
      rcases Finset.mem_union.1 hC with hCG | hCB
      · left
        rcases Finset.mem_union.1 hCG with hCΓ | hCext
        · have hEq : C.restrict α = C := by
            ext l
            simp only [Clause.mem_restrict, PartialAssign.falsifiesLit_iff, α]
            constructor
            · exact fun h => h.1
            · intro hl
              have hnX : l.1 ∉ X := fun hx =>
                Finset.disjoint_left.1 hdisj hx
                  (CNF.mem_vars.2 ⟨C, hCΓ, Clause.mem_vars.2 ⟨l.2, hl⟩⟩)
              simp [hl, hnX]
          rwa [hEq]
        · obtain ⟨x, hx, hCx⟩ := Finset.mem_biUnion.1 hCext
          rcases Finset.mem_union.1 hCx with hpos | hneg
          · obtain ⟨D, hD, hClits⟩ := CNF.mem_disjClause.1 hpos
            exfalso
            exact hnsatC (PartialAssign.satisfiesClause_iff.2 ⟨(x, true),
              by rw [hClits]; simp, PartialAssign.satisfiesLit_iff.2 (by simp [α, X, hx])⟩)
          · obtain ⟨D, hD, hClits⟩ := CNF.mem_disjClause.1 hneg
            have hEq : C.restrict α = D := by
              ext l
              simp only [Clause.mem_restrict, hClits, Clause.lits_unit, Finset.mem_union,
                Finset.mem_singleton, PartialAssign.falsifiesLit_iff, α]
              constructor
              · rintro ⟨rfl | hlD, hnf⟩
                · simp [X, hx] at hnf
                · exact hlD
              · intro hlD
                have hnX : l.1 ∉ X := fun hlx =>
                  Finset.disjoint_left.1 hdisj hlx
                    (CNF.mem_vars.2 ⟨D, hD, Clause.mem_vars.2 ⟨l.2, hlD⟩⟩)
                exact ⟨Or.inr hlD, by simp [hnX]⟩
            rwa [hEq]
      · right
        obtain ⟨hblkC, hCvars⟩ := mem_blockedSetMinus.1 hCB
        obtain ⟨p, hpblk⟩ := isBlocked_iff.1 hblkC
        have hp_not_X : p.1 ∉ X := guardG_not_blocked_on_extVar hsat hpblk
        refine mem_blockedSetMinus.2 ⟨isBlocked_iff.2 ⟨p, isBlockedFor_iff.2 ⟨?_, ?_⟩⟩, ?_⟩
        · exact Clause.mem_restrict.2
            ⟨(isBlockedFor_iff.1 hpblk).1, by simp [PartialAssign.falsifiesLit_iff, α, hp_not_X]⟩
        · intro D hD hnpD
          obtain ⟨m, hm1, hm2⟩ := (isBlockedFor_iff.1 hpblk).2 D (subset_guardG Γ hD) hnpD
          rw [Finset.mem_union] at hm1 hm2
          have hcross : ∃ l ∈ D.lits.erase (litNeg p), litNeg l ∈ C.lits.erase p := by
            rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2
            · exact absurd ⟨m, (Finset.mem_erase.1 h1).2, (Finset.mem_erase.1 h2).2⟩ C.nontaut
            · exact ⟨litNeg m, h2, by simpa [litNeg_litNeg] using h1⟩
            · exact ⟨m, h1, h2⟩
            · exact absurd ⟨m, (Finset.mem_erase.1 h1).2, (Finset.mem_erase.1 h2).2⟩ D.nontaut
          obtain ⟨l, hlD, hnlC⟩ := hcross
          have hl_not_X : l.1 ∉ X := fun hlx =>
            Finset.disjoint_left.1 hdisj hlx
              (CNF.mem_vars.2 ⟨D, hD, Clause.mem_vars.2 ⟨l.2, (Finset.mem_erase.1 hlD).2⟩⟩)
          have hnlRes : litNeg l ∈ (C.restrict α).lits.erase p := by
            obtain ⟨hne, hmem⟩ := Finset.mem_erase.1 hnlC
            exact Finset.mem_erase.2 ⟨hne, Clause.mem_restrict.2
              ⟨hmem, by simp [PartialAssign.falsifiesLit_iff, α, hl_not_X]⟩⟩
          exact ⟨l, Finset.mem_union_right _ hlD, Finset.mem_union_left _ hnlRes⟩
        · intro v hv
          obtain ⟨b, hb⟩ := Clause.mem_vars.1 hv
          obtain ⟨hbC, hbnf⟩ := Clause.mem_restrict.1 hb
          have hvG : v ∈ Γ.vars ∪ X := hGvars ▸ hCvars (Clause.mem_vars.2 ⟨b, hbC⟩)
          rcases Finset.mem_union.1 hvG with hvΓ | hvX
          · exact hvΓ
          · exfalso
            cases b
            · exact hbnf (PartialAssign.falsifiesLit_iff.2 (by simp [α, hvX]))
            · exact hnsatC (PartialAssign.satisfiesClause_iff.2
                ⟨(v, true), hbC, PartialAssign.satisfiesLit_iff.2 (by simp [α, hvX])⟩)
    calc sizeRes (Γ ∪ blockedSetMinus Γ)
        ≤ sizeRes (CNF.restrict α (guardG Γ ∪ blockedSetMinus (guardG Γ))) := sizeRes_anti hsub
      _ ≤ sizeRes (guardG Γ ∪ blockedSetMinus (guardG Γ)) := sizeRes_restrict_le _ α
      _ ≤ sizeBCMinus (guardG Γ) := lemma33_sizeRes_le_sizeBCMinus (guardG Γ)

private theorem kernel_guardG {Γ : CNF ℕ} (hunsat : ¬ CNF.Satisfiable Γ)
    (hker : kernel Γ = Γ) : kernel (guardG Γ) = guardG Γ := by
  rw [kernel_eq_self_iff] at hker ⊢
  ext C
  simp only [mem_blockedIn, Finset.notMem_empty, iff_false, not_and]
  intro hCG hblk
  obtain ⟨p, hpblk⟩ := isBlocked_iff.1 hblk
  have hp_not_X : p.1 ∉ extVars (minERSeq Γ) := guardG_not_blocked_on_extVar hunsat hpblk
  have hdisj := minERSeq_disjoint_vars Γ
  have hexD : ∃ D ∈ Γ, D.lits ⊆ C.lits ∧ ∀ l ∈ C.lits, l ∉ D.lits → l.1 ∈ extVars (minERSeq Γ) := by
    rcases Finset.mem_union.1 hCG with hCΓ | hCB
    · exact ⟨C, hCΓ, Finset.Subset.rfl, fun _ _ h => absurd ‹_› h⟩
    · obtain ⟨x, hx, hCx⟩ := Finset.mem_biUnion.1 hCB
      rcases Finset.mem_union.1 hCx with h1 | h2
      · obtain ⟨D, hD, hClits⟩ := CNF.mem_disjClause.1 h1
        refine ⟨D, hD, by rw [hClits]; exact Finset.subset_union_right, fun l hl hlD => ?_⟩
        rw [hClits, Clause.lits_unit, Finset.mem_union, Finset.mem_singleton] at hl
        rcases hl with rfl | hl'
        · exact hx
        · exact absurd hl' hlD
      · obtain ⟨D, hD, hClits⟩ := CNF.mem_disjClause.1 h2
        refine ⟨D, hD, by rw [hClits]; exact Finset.subset_union_right, fun l hl hlD => ?_⟩
        rw [hClits, Clause.lits_unit, Finset.mem_union, Finset.mem_singleton] at hl
        rcases hl with rfl | hl'
        · exact hx
        · exact absurd hl' hlD
  obtain ⟨D, hDΓ, hDC, hCextra⟩ := hexD
  have hpD : p ∈ D.lits := by
    by_contra hpnot
    exact hp_not_X (hCextra p (isBlockedFor_iff.1 hpblk).1 hpnot)
  have hblkD : IsBlockedFor Γ p D := by
    refine isBlockedFor_iff.2 ⟨hpD, fun E hE hnpE => ?_⟩
    obtain ⟨m, hm1, hm2⟩ := (isBlockedFor_iff.1 hpblk).2 E (subset_guardG Γ hE) hnpE
    rw [Finset.mem_union] at hm1 hm2
    have hcross : ∃ l ∈ E.lits.erase (litNeg p), litNeg l ∈ C.lits.erase p := by
      rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2
      · exact absurd ⟨m, (Finset.mem_erase.1 h1).2, (Finset.mem_erase.1 h2).2⟩ C.nontaut
      · exact ⟨litNeg m, h2, by simpa [litNeg_litNeg] using h1⟩
      · exact ⟨m, h1, h2⟩
      · exact absurd ⟨m, (Finset.mem_erase.1 h1).2, (Finset.mem_erase.1 h2).2⟩ E.nontaut
    obtain ⟨l, hlE, hnlC⟩ := hcross
    have hl_not_X : l.1 ∉ extVars (minERSeq Γ) := fun hlx =>
      Finset.disjoint_left.1 hdisj hlx
        (CNF.mem_vars.2 ⟨E, hE, Clause.mem_vars.2 ⟨l.2, (Finset.mem_erase.1 hlE).2⟩⟩)
    have hnlD : litNeg l ∈ D.lits := by
      by_contra hnot
      exact hl_not_X (by simpa using hCextra (litNeg l) (Finset.mem_erase.1 hnlC).2 hnot)
    exact ⟨l, Finset.mem_union_right _ hlE,
      Finset.mem_union_left _ (Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hnlC).1, hnlD⟩)⟩
  have hmem : D ∈ blockedIn Γ := mem_blockedIn.2 ⟨hDΓ, isBlocked_iff.2 ⟨p, hblkD⟩⟩
  rw [hker] at hmem
  exact Finset.notMem_empty D hmem

/-- **Lemma 43 (Section 5.1)**: For every CNF `Γ` with `ker(Γ) = Γ`,
`size_Res(Γ ∪ B⁻(Γ)) ≤ size_{GER⁻}(G(Γ))`. -/
theorem lemma43_sizeRes_le_sizeGERMinus_guardG {Γ : CNF ℕ} (hker : kernel Γ = Γ) :
    sizeRes (Γ ∪ blockedSetMinus Γ) ≤ sizeGERMinus (guardG Γ) := by
  by_cases hsat : CNF.Satisfiable Γ
  · have hsatG : CNF.Satisfiable (guardG Γ) := guardG_satisfiable_of_satisfiable hsat
    exact le_sizeGERMinus_of_forall fun N hN => absurd hsatG hN.not_satisfiable
  · rw [lemma32_sizeGERMinus_eq (kernel_guardG hsat hker)]
    exact lemma42_sizeRes_le_sizeBCMinus_guardG Γ

/-- `PHP_n` is unsatisfiable for every `n : ℕ`. -/
theorem PHP_not_satisfiable (n : ℕ) : ¬ CNF.Satisfiable (PHP n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro hsat
    have hemp : phpPigeonClause 0 ⟨0, by decide⟩ = Clause.empty := by ext l; simp
    exact CNF.not_satisfiable_of_empty_mem
      (hemp ▸ mem_PHP.2 (Or.inl ⟨⟨0, by decide⟩, rfl⟩)) hsat
  · have hlt : sizeER (PHP n) < ⊤ := lt_of_le_of_lt (sizeER_PHP_le hn) (ENat.natCast_lt_top _)
    obtain ⟨m, hsc, hres, -⟩ := minERSeq_spec hlt
    exact (erProof_iff.2 ⟨extCNF (minERSeq (PHP n)), m,
      isExtension_iff.2 ⟨minERSeq (PHP n), hsc.toIsExtensionSeq, rfl⟩, hres, rfl⟩).not_satisfiable

/-- **Theorem 44 (Section 5.1)**: `RAT⁻` is exponentially separated from `GER⁻`. -/
theorem theorem44_ratMinus_sep_gerMinus : ExpSeparated sizeRATMinus sizeGERMinus := by
  refine ⟨fun n => guardG (PHP n), 24, 4, 24, 1, by omega, fun n hn => ?_⟩
  refine ⟨fun hsat => PHP_not_satisfiable n (CNF.satisfiable_mono (subset_guardG _) hsat), ?_, ?_⟩
  · refine (lemma41_sizeRATMinus_guardG_le (PHP n)).trans ((sizeER_PHP_le hn).trans ?_)
    rw [Nat.cast_le]
    have h1 : 1 ≤ n ^ 4 := Nat.one_le_pow 4 n (by omega)
    omega
  · exact (kullmann_sizeRes_PHP_union_blocked n).trans
      (lemma43_sizeRes_le_sizeGERMinus_guardG (kernel_PHP hn))

/-- Corollary (Abstract / Section 5.1): `RAT⁻` is exponentially separated from `BC⁻`. -/
theorem ratMinus_sep_bcMinus : ExpSeparated sizeRATMinus sizeBCMinus :=
  theorem44_ratMinus_sep_gerMinus.mono_right sizeGERMinus_le_sizeBCMinus


end Papers.lipics_itcs_2023_101
