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

public import Papers.lipics_itcs_2023_101.ExtendedResolution
import Mathlib.Tactic.Linarith

/-!
# Redundancy Inference Rules: BC, RAT, and SBC

Formalization of Definitions 21–25, Theorem 24, Example 1, Lemma 35, and Lemma 37 of
Yolcu and Heule, *Exponential Separations Using Guarded Extension Variables*, LIPIcs ITCS 2023.

## Main definitions

* `IsBlockedFor`, `IsBlocked`, `IsRATFor`, `IsRAT`, `IsSetBlockedFor`, `IsSetBlocked`:
  redundancy criteria (Definitions 21–23).
* `RedKind`, `IsRed`, `RedStep`, `RedDeriv`, `RedDerivNoNewVars`, `RedProof`, `RedProofNoNewVars`,
  `sizeBC`, `sizeRAT`, `sizeSBC`, `sizeBCMinus`, `sizeRATMinus`, `sizeSBCMinus`: proof systems
  `BC`, `RAT`, `SBC` and their variants without new variables (Definition 25).

## Main results

* `IsBlocked.redundant`, `IsSetBlocked.redundant`, `IsRAT.equisatisfiable_insert`,
  `IsRAT.equisatisfiable_erase_of_erase`, `theorem24_rat_erase_counterexample`: Theorem 24 and
  its sharp repair for `RAT` removal.
* `example1_bc_properties`: failure of monotonicity, strong soundness, and strong closure under
  restrictions for `BC` (Example 1).
* `lemma35_isBlockedFor_iff`: projection characterization of blocked clauses (Lemma 35).
* `lemma37_isRATFor_of_subsumes`, `lemma37_bc_sbc_counterexample`: monotonicity under subsumption
  for `RAT` and counterexamples for `BC`/`SBC` (Lemma 37).
-/

public section

namespace Papers.lipics_itcs_2023_101

open Cslib.Logic.PL

/-! ### Redundancy Criteria: BC, RAT, SBC (Definitions 21–23) -/

/-- `C` is a blocked clause (BC) for literal `p` with respect to `Γ` (Definition 21). -/
def IsBlockedFor {V : Type*} [DecidableEq V] (Γ : CNF V) (p : Literal V) (C : Clause V) : Prop :=
  p ∈ C.lits ∧
    ∀ D ∈ Γ, litNeg p ∈ D.lits → IsTautological (C.lits.erase p ∪ D.lits.erase (litNeg p))

theorem isBlockedFor_iff {V : Type*} [DecidableEq V] {Γ : CNF V} {p : Literal V} {C : Clause V} :
    IsBlockedFor Γ p C ↔
      p ∈ C.lits ∧
        ∀ D ∈ Γ, litNeg p ∈ D.lits → IsTautological (C.lits.erase p ∪ D.lits.erase (litNeg p)) :=
  Iff.rfl

/-- `C` is a blocked clause (BC) with respect to `Γ` (Definition 21). -/
def IsBlocked {V : Type*} [DecidableEq V] (Γ : CNF V) (C : Clause V) : Prop :=
  ∃ p, IsBlockedFor Γ p C

theorem isBlocked_iff {V : Type*} [DecidableEq V] {Γ : CNF V} {C : Clause V} :
    IsBlocked Γ C ↔ ∃ p, IsBlockedFor Γ p C := Iff.rfl

/-- `C` is a resolution asymmetric tautology (RAT) for literal `p` w.r.t. `Γ` (Definition 22). -/
def IsRATFor {V : Type*} [DecidableEq V] (Γ : CNF V) (p : Literal V) (C : Clause V) : Prop :=
  p ∈ C.lits ∧
    ∀ D ∈ Γ, litNeg p ∈ D.lits → UPDerivesLitSet Γ (C.lits.erase p ∪ D.lits.erase (litNeg p))

theorem isRATFor_iff {V : Type*} [DecidableEq V] {Γ : CNF V} {p : Literal V} {C : Clause V} :
    IsRATFor Γ p C ↔
      p ∈ C.lits ∧
        ∀ D ∈ Γ, litNeg p ∈ D.lits →
          UPDerivesLitSet Γ (C.lits.erase p ∪ D.lits.erase (litNeg p)) :=
  Iff.rfl

/-- `C` is a resolution asymmetric tautology (RAT) with respect to `Γ` (Definition 22). -/
def IsRAT {V : Type*} [DecidableEq V] (Γ : CNF V) (C : Clause V) : Prop :=
  ∃ p, IsRATFor Γ p C

theorem isRAT_iff {V : Type*} [DecidableEq V] {Γ : CNF V} {C : Clause V} :
    IsRAT Γ C ↔ ∃ p, IsRATFor Γ p C := Iff.rfl

/-- `C` is a set-blocked clause (SBC) for nonempty `L ⊆ C` with respect to `Γ` (Definition 23). -/
def IsSetBlockedFor {V : Type*} [DecidableEq V] (Γ : CNF V) (L : LitSet V) (C : Clause V) : Prop :=
  L.Nonempty ∧ L ⊆ C.lits ∧
    ∀ D ∈ Γ, (D.lits ∩ L.image litNeg).Nonempty → Disjoint D.lits L →
      IsTautological ((C.lits \ L) ∪ (D.lits \ L.image litNeg))

theorem isSetBlockedFor_iff {V : Type*} [DecidableEq V] {Γ : CNF V} {L : LitSet V} {C : Clause V} :
    IsSetBlockedFor Γ L C ↔
      L.Nonempty ∧ L ⊆ C.lits ∧
        ∀ D ∈ Γ, (D.lits ∩ L.image litNeg).Nonempty → Disjoint D.lits L →
          IsTautological ((C.lits \ L) ∪ (D.lits \ L.image litNeg)) :=
  Iff.rfl

/-- `C` is a set-blocked clause (SBC) with respect to `Γ` (Definition 23). -/
def IsSetBlocked {V : Type*} [DecidableEq V] (Γ : CNF V) (C : Clause V) : Prop :=
  ∃ L, IsSetBlockedFor Γ L C

theorem isSetBlocked_iff {V : Type*} [DecidableEq V] {Γ : CNF V} {C : Clause V} :
    IsSetBlocked Γ C ↔ ∃ L, IsSetBlockedFor Γ L C := Iff.rfl

theorem IsBlockedFor.toIsRATFor {V : Type*} [DecidableEq V] {Γ : CNF V} {p : Literal V}
    {C : Clause V} (h : IsBlockedFor Γ p C) : IsRATFor Γ p C :=
  ⟨h.1, fun D hD hnp => upDerivesLitSet_of_isTautological Γ (h.2 D hD hnp)⟩

theorem IsBlocked.toIsRAT {V : Type*} [DecidableEq V] {Γ : CNF V} {C : Clause V}
    (h : IsBlocked Γ C) : IsRAT Γ C :=
  let ⟨p, hp⟩ := h; ⟨p, hp.toIsRATFor⟩

theorem IsBlockedFor.toIsSetBlockedFor {V : Type*} [DecidableEq V] {Γ : CNF V} {p : Literal V}
    {C : Clause V} (h : IsBlockedFor Γ p C) : IsSetBlockedFor Γ {p} C := by
  refine ⟨Finset.singleton_nonempty p, Finset.singleton_subset_iff.2 h.1, fun D hD hinter _ => ?_⟩
  have hnp : litNeg p ∈ D.lits := by
    obtain ⟨l, hl⟩ := hinter
    rw [Finset.mem_inter, Finset.image_singleton, Finset.mem_singleton] at hl
    exact hl.2 ▸ hl.1
  simpa [Finset.image_singleton, Finset.sdiff_singleton_eq_erase] using h.2 D hD hnp

theorem IsBlocked.toIsSetBlocked {V : Type*} [DecidableEq V] {Γ : CNF V} {C : Clause V}
    (h : IsBlocked Γ C) : IsSetBlocked Γ C :=
  let ⟨p, hp⟩ := h; ⟨{p}, hp.toIsSetBlockedFor⟩

theorem IsBlockedFor.anti {V : Type*} [DecidableEq V] {Γ Δ : CNF V} {p : Literal V} {C : Clause V}
    (hsub : Γ ⊆ Δ) (h : IsBlockedFor Δ p C) : IsBlockedFor Γ p C :=
  ⟨h.1, fun D hD hnp => h.2 D (hsub hD) hnp⟩

theorem IsBlocked.anti {V : Type*} [DecidableEq V] {Γ Δ : CNF V} {C : Clause V}
    (hsub : Γ ⊆ Δ) (h : IsBlocked Δ C) : IsBlocked Γ C :=
  let ⟨p, hp⟩ := h; ⟨p, hp.anti hsub⟩

theorem IsSetBlockedFor.anti {V : Type*} [DecidableEq V] {Γ Δ : CNF V} {L : LitSet V}
    {C : Clause V} (hsub : Γ ⊆ Δ) (h : IsSetBlockedFor Δ L C) : IsSetBlockedFor Γ L C :=
  ⟨h.1, h.2.1, fun D hD hi hd => h.2.2 D (hsub hD) hi hd⟩

theorem IsSetBlocked.anti {V : Type*} [DecidableEq V] {Γ Δ : CNF V} {C : Clause V}
    (hsub : Γ ⊆ Δ) (h : IsSetBlocked Δ C) : IsSetBlocked Γ C :=
  let ⟨L, hL⟩ := h; ⟨L, hL.anti hsub⟩

theorem isBlockedFor_insert_self_iff {V : Type*} [DecidableEq V] {Γ : CNF V} {p : Literal V}
    {C : Clause V} : IsBlockedFor (insert C Γ) p C ↔ IsBlockedFor Γ p C := by
  refine ⟨fun h => h.anti (Finset.subset_insert C Γ), fun h => ⟨h.1, fun D hD hnp => ?_⟩⟩
  rcases Finset.mem_insert.1 hD with rfl | hD
  · exact absurd ⟨p, h.1, hnp⟩ D.nontaut
  · exact h.2 D hD hnp

theorem isBlocked_insert_self_iff {V : Type*} [DecidableEq V] {Γ : CNF V} {C : Clause V} :
    IsBlocked (insert C Γ) C ↔ IsBlocked Γ C :=
  exists_congr fun _ => isBlockedFor_insert_self_iff

theorem isBlocked_erase_self_iff {V : Type*} [DecidableEq V] {Γ : CNF V} {C : Clause V} :
    IsBlocked (Γ.erase C) C ↔ IsBlocked Γ C := by
  by_cases hC : C ∈ Γ
  · conv_rhs => rw [← Finset.insert_erase hC]
    exact isBlocked_insert_self_iff.symm
  · rw [Finset.erase_eq_of_notMem hC]

/-! ### Theorem 24: Redundancy of BC, RAT, and SBC -/

/-- Adding a set-blocked clause preserves satisfiability (Theorem 24, SBC addition). -/
theorem IsSetBlocked.equisatisfiable_insert {V : Type*} [DecidableEq V] {Γ : CNF V} {C : Clause V}
    (h : IsSetBlocked Γ C) : CNF.Equisatisfiable Γ (insert C Γ) := by
  rw [CNF.equisatisfiable_iff]
  refine ⟨fun hsat => ?_, CNF.satisfiable_mono (Finset.subset_insert C Γ)⟩
  obtain ⟨L, hLne, hLsub, hLblk⟩ := h
  obtain ⟨σ, hσ⟩ := CNF.satisfiable_iff.1 hsat
  by_cases hσC : TotalSatisfiesClause σ C
  · refine CNF.satisfiable_iff.2 ⟨σ, totalSatisfiesCNF_iff.2 fun D hD => ?_⟩
    rcases Finset.mem_insert.1 hD with rfl | hD
    · exact hσC
    · exact totalSatisfiesCNF_iff.1 hσ D hD
  · let σ' : V → Bool := fun v =>
      if (v, true) ∈ L then true else if (v, false) ∈ L then false else σ v
    have hσ'_L : ∀ l ∈ L, σ' l.1 = l.2 := by
      rintro ⟨v, b⟩ hl
      dsimp only [σ']
      cases b
      · have hnt : (v, true) ∉ L := fun ht => C.nontaut ⟨(v, true), hLsub ht, hLsub hl⟩
        simp [hnt, hl]
      · simp [hl]
    have hσ'_out : ∀ v, (v, true) ∉ L → (v, false) ∉ L → σ' v = σ v := by
      intro v ht hf
      simp [σ', ht, hf]
    refine CNF.satisfiable_iff.2 ⟨σ', totalSatisfiesCNF_iff.2 fun D hD => ?_⟩
    rcases Finset.mem_insert.1 hD with rfl | hD
    · obtain ⟨l, hl⟩ := hLne
      exact totalSatisfiesClause_iff.2 ⟨l, hLsub hl, hσ'_L l hl⟩
    · by_cases hDL : (D.lits ∩ L).Nonempty
      · obtain ⟨l, hl⟩ := hDL
        rw [Finset.mem_inter] at hl
        exact totalSatisfiesClause_iff.2 ⟨l, hl.1, hσ'_L l hl.2⟩
      · have hdisj : Disjoint D.lits L := Finset.disjoint_iff_inter_eq_empty.2
          (Finset.not_nonempty_iff_eq_empty.1 hDL)
        by_cases hDnL : (D.lits ∩ L.image litNeg).Nonempty
        · obtain ⟨m, hm1, hm2⟩ := hLblk D hD hDnL hdisj
          rw [Finset.mem_union] at hm1 hm2
          have hpair : ∃ l ∈ C.lits \ L, litNeg l ∈ D.lits \ L.image litNeg := by
            rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2
            · exact absurd ⟨m, (Finset.mem_sdiff.1 h1).1, (Finset.mem_sdiff.1 h2).1⟩ C.nontaut
            · exact ⟨m, h1, h2⟩
            · exact ⟨litNeg m, h2, by simpa [litNeg_litNeg] using h1⟩
            · exact absurd ⟨m, (Finset.mem_sdiff.1 h1).1, (Finset.mem_sdiff.1 h2).1⟩ D.nontaut
          obtain ⟨⟨v, b⟩, hCmem, hDmem⟩ := hpair
          rw [Finset.mem_sdiff] at hCmem hDmem
          have hne_σ : σ v ≠ b := fun he => hσC (totalSatisfiesClause_iff.2 ⟨(v, b), hCmem.1, he⟩)
          have hσv : σ v = !b := by cases h1 : σ v <;> cases b <;> simp [h1] at hne_σ ⊢
          have hvt : (v, true) ∉ L := by
            intro ht
            cases b
            · exact Finset.disjoint_left.1 hdisj hDmem.1 ht
            · exact hCmem.2 ht
          have hvf : (v, false) ∉ L := by
            intro hf
            cases b
            · exact hCmem.2 hf
            · exact Finset.disjoint_left.1 hdisj hDmem.1 hf
          refine totalSatisfiesClause_iff.2 ⟨litNeg (v, b), hDmem.1, ?_⟩
          simpa [hσ'_out v hvt hvf] using hσv
        · have hdisj_neg : Disjoint D.lits (L.image litNeg) :=
            Finset.disjoint_iff_inter_eq_empty.2 (Finset.not_nonempty_iff_eq_empty.1 hDnL)
          obtain ⟨⟨v, b⟩, hl, hsatl⟩ :=
            totalSatisfiesClause_iff.1 (totalSatisfiesCNF_iff.1 hσ D hD)
          have hvt : (v, true) ∉ L := by
            intro ht
            cases b
            · exact Finset.disjoint_left.1 hdisj_neg hl
                (Finset.mem_image.2 ⟨(v, true), ht, rfl⟩)
            · exact Finset.disjoint_left.1 hdisj hl ht
          have hvf : (v, false) ∉ L := by
            intro hf
            cases b
            · exact Finset.disjoint_left.1 hdisj hl hf
            · exact Finset.disjoint_left.1 hdisj_neg hl
                (Finset.mem_image.2 ⟨(v, false), hf, rfl⟩)
          exact totalSatisfiesClause_iff.2 ⟨(v, b), hl, by rwa [hσ'_out v hvt hvf]⟩

/-- Removing a set-blocked clause preserves satisfiability (Theorem 24, SBC removal). -/
theorem IsSetBlocked.equisatisfiable_erase {V : Type*} [DecidableEq V] {Γ : CNF V} {C : Clause V}
    (h : IsSetBlocked Γ C) : CNF.Equisatisfiable (Γ.erase C) Γ := by
  by_cases hC : C ∈ Γ
  · have h' : IsSetBlocked (Γ.erase C) C := h.anti (Finset.erase_subset C Γ)
    simpa [Finset.insert_erase hC] using h'.equisatisfiable_insert
  · rw [Finset.erase_eq_of_notMem hC, CNF.equisatisfiable_iff]

/-- Every set-blocked clause is redundant (Theorem 24, SBC). -/
theorem IsSetBlocked.redundant {V : Type*} [DecidableEq V] {Γ : CNF V} {C : Clause V}
    (h : IsSetBlocked Γ C) : CNF.Redundant Γ C :=
  CNF.redundant_iff.2 ⟨h.equisatisfiable_erase, h.equisatisfiable_insert⟩

/-- Every blocked clause is redundant (Theorem 24, BC). -/
theorem IsBlocked.redundant {V : Type*} [DecidableEq V] {Γ : CNF V} {C : Clause V}
    (h : IsBlocked Γ C) : CNF.Redundant Γ C :=
  h.toIsSetBlocked.redundant

/-- Adding a RAT clause preserves satisfiability (Theorem 24, RAT addition). -/
theorem IsRAT.equisatisfiable_insert {V : Type*} [DecidableEq V] {Γ : CNF V} {C : Clause V}
    (h : IsRAT Γ C) : CNF.Equisatisfiable Γ (insert C Γ) := by
  rw [CNF.equisatisfiable_iff]
  refine ⟨fun hsat => ?_, CNF.satisfiable_mono (Finset.subset_insert C Γ)⟩
  obtain ⟨p, hpC, hrat⟩ := h
  obtain ⟨σ, hσ⟩ := CNF.satisfiable_iff.1 hsat
  by_cases hσC : TotalSatisfiesClause σ C
  · refine CNF.satisfiable_iff.2 ⟨σ, totalSatisfiesCNF_iff.2 fun D hD => ?_⟩
    rcases Finset.mem_insert.1 hD with rfl | hD
    · exact hσC
    · exact totalSatisfiesCNF_iff.1 hσ D hD
  · have hσp_ne : σ p.1 ≠ p.2 := fun he => hσC (totalSatisfiesClause_iff.2 ⟨p, hpC, he⟩)
    let σ' : V → Bool := Function.update σ p.1 p.2
    refine CNF.satisfiable_iff.2 ⟨σ', totalSatisfiesCNF_iff.2 fun D hD => ?_⟩
    rcases Finset.mem_insert.1 hD with rfl | hD
    · exact totalSatisfiesClause_iff.2 ⟨p, hpC, Function.update_self p.1 p.2 σ⟩
    · by_cases hnp : litNeg p ∈ D.lits
      · have hent := entailsLitSet_of_upDerivesLitSet (hrat D hD hnp)
        obtain ⟨l, hl, hsatl⟩ :=
          totalSatisfiesLitSet_iff.1 (CNF.entailsLitSet_iff.1 hent σ hσ)
        rw [Finset.mem_union] at hl
        rcases hl with hlC | hlD
        · exact absurd (totalSatisfiesClause_iff.2 ⟨l, (Finset.mem_erase.1 hlC).2, hsatl⟩) hσC
        · obtain ⟨hne_np, hlD⟩ := Finset.mem_erase.1 hlD
          have hne_var : l.1 ≠ p.1 := by
            intro hveq
            cases hb : l.2 == p.2
            · have : l = litNeg p := by
                obtain ⟨v, b⟩ := l
                obtain ⟨u, c⟩ := p
                simp only at hveq hb
                subst hveq
                cases b <;> cases c <;> simp at hb ⊢
              exact hne_np this
            · have hbeq : l.2 = p.2 := beq_iff_eq.1 hb
              exact hσp_ne (hveq ▸ hbeq ▸ hsatl)
          exact totalSatisfiesClause_iff.2
            ⟨l, hlD, by simpa [σ', Function.update_of_ne hne_var] using hsatl⟩
      · obtain ⟨l, hl, hsatl⟩ :=
          totalSatisfiesClause_iff.1 (totalSatisfiesCNF_iff.1 hσ D hD)
        have hne_var : l.1 ≠ p.1 := by
          intro hveq
          cases hb : l.2 == p.2
          · have : l = litNeg p := by
              obtain ⟨v, b⟩ := l
              obtain ⟨u, c⟩ := p
              simp only at hveq hb
              subst hveq
              cases b <;> cases c <;> simp at hb ⊢
            exact hnp (this ▸ hl)
          · have hbeq : l.2 = p.2 := beq_iff_eq.1 hb
            exact hσp_ne (hveq ▸ hbeq ▸ hsatl)
        exact totalSatisfiesClause_iff.2
          ⟨l, hl, by simpa [σ', Function.update_of_ne hne_var] using hsatl⟩

/-- Sharp repair for Theorem 24 (RAT removal): if `C` is RAT with respect to `Γ \ {C}`, then
`Γ \ {C} ≡_sat Γ`. -/
theorem IsRAT.equisatisfiable_erase_of_erase {V : Type*} [DecidableEq V] {Γ : CNF V} {C : Clause V}
    (h : IsRAT (Γ.erase C) C) : CNF.Equisatisfiable (Γ.erase C) Γ := by
  by_cases hC : C ∈ Γ
  · simpa [Finset.insert_erase hC] using h.equisatisfiable_insert
  · rw [Finset.erase_eq_of_notMem hC, CNF.equisatisfiable_iff]

/-- Counterexample to the literal RAT-removal clause of Theorem 24 under Definition 22:
for `Γ = {{x}, {x̄}}` and `C = {x}`, `C` is RAT with respect to `Γ` (since `Γ ⊢₁ ⊥`),
yet `Γ` is unsatisfiable while `Γ \ {C} = {{x̄}}` is satisfiable. -/
theorem theorem24_rat_erase_counterexample :
    ∃ (Γ : CNF ℕ) (C : Clause ℕ),
      IsRAT Γ C ∧ ¬ CNF.Equisatisfiable (Γ.erase C) Γ := by
  let cx : Clause ℕ := Clause.unit (0, true)
  let cnx : Clause ℕ := Clause.unit (0, false)
  let Γ : CNF ℕ := {cx, cnx}
  refine ⟨Γ, cx, ⟨(0, true), by simp [cx], fun D _ _ => ?_⟩, ?_⟩
  · rw [upDerivesLitSet_iff, addNegLitSet_eq]
    refine upDerivesEmpty_mono Finset.subset_union_left ?_
    have hstep : UnitPropStep Γ Clause.empty := unitPropStep_iff.2 <|
      Or.inl ⟨cx, by simp [Γ], (0, true), by simp [cx], by simp [Γ, cnx], by ext l; simp [cx]⟩
    exact upDerivesEmpty_iff.2
      ⟨insert Clause.empty Γ, 2, UnitPropDeriv.refl.step hstep, Finset.mem_insert_self _ _⟩
  · rw [CNF.equisatisfiable_iff]
    intro heq
    have hsat_er : CNF.Satisfiable (Γ.erase cx) := by
      refine CNF.satisfiable_iff.2 ⟨fun _ => false, totalSatisfiesCNF_iff.2 fun D hD => ?_⟩
      have hD' : D = cnx := by
        simp only [Γ, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hD
        rcases hD.2 with rfl | rfl
        · exact absurd rfl hD.1
        · rfl
      subst hD'
      exact totalSatisfiesClause_iff.2 ⟨(0, false), by simp [cnx], rfl⟩
    obtain ⟨σ, hσ⟩ := CNF.satisfiable_iff.1 (heq.1 hsat_er)
    obtain ⟨l1, hl1, hs1⟩ := totalSatisfiesClause_iff.1
      (totalSatisfiesCNF_iff.1 hσ cx (by simp [Γ]))
    obtain ⟨l2, hl2, hs2⟩ := totalSatisfiesClause_iff.1
      (totalSatisfiesCNF_iff.1 hσ cnx (by simp [Γ]))
    simp only [cx, cnx, Clause.lits_unit, Finset.mem_singleton] at hl1 hl2
    subst hl1; subst hl2
    simp [hs1] at hs2

/-! ### Proof Systems BC, RAT, SBC and `-` Variants (Definition 25) -/

/-- The three clause-level redundancy inference rules. -/
inductive RedKind where
  | bc
  | rat
  | sbc
  deriving DecidableEq

/-- Redundancy predicate parameterized by `RedKind`. -/
def IsRed {V : Type*} [DecidableEq V] : RedKind → CNF V → Clause V → Prop
  | .bc, Γ, C => IsBlocked Γ C
  | .rat, Γ, C => IsRAT Γ C
  | .sbc, Γ, C => IsSetBlocked Γ C

theorem isRed_bc_iff {V : Type*} [DecidableEq V] {Γ : CNF V} {C : Clause V} :
    IsRed .bc Γ C ↔ IsBlocked Γ C := Iff.rfl

theorem isRed_rat_iff {V : Type*} [DecidableEq V] {Γ : CNF V} {C : Clause V} :
    IsRed .rat Γ C ↔ IsRAT Γ C := Iff.rfl

theorem isRed_sbc_iff {V : Type*} [DecidableEq V] {Γ : CNF V} {C : Clause V} :
    IsRed .sbc Γ C ↔ IsSetBlocked Γ C := Iff.rfl

theorem IsRed.equisatisfiable_insert {V : Type*} [DecidableEq V] {k : RedKind} {Γ : CNF V}
    {C : Clause V} (h : IsRed k Γ C) : CNF.Equisatisfiable Γ (insert C Γ) := by
  cases k with
  | bc => exact (CNF.redundant_iff.1 (IsBlocked.redundant (isRed_bc_iff.1 h))).2
  | rat => exact IsRAT.equisatisfiable_insert (isRed_rat_iff.1 h)
  | sbc => exact IsSetBlocked.equisatisfiable_insert (isRed_sbc_iff.1 h)

/-- Single step in a `BC`, `RAT`, or `SBC` derivation (Definition 25). -/
def RedStep {V : Type*} [DecidableEq V] (k : RedKind) (Γ : CNF V) (C : Clause V) : Prop :=
  ResStep Γ C ∨ IsRed k Γ C

theorem redStep_iff {V : Type*} [DecidableEq V] {k : RedKind} {Γ : CNF V} {C : Clause V} :
    RedStep k Γ C ↔ ResStep Γ C ∨ IsRed k Γ C := Iff.rfl

theorem RedStep.equisatisfiable_insert {V : Type*} [DecidableEq V] {k : RedKind} {Γ : CNF V}
    {C : Clause V} (h : RedStep k Γ C) : CNF.Equisatisfiable Γ (insert C Γ) := by
  rcases h with hres | hred
  · rw [CNF.equisatisfiable_iff]
    refine ⟨fun hsat => ?_, CNF.satisfiable_mono (Finset.subset_insert C Γ)⟩
    obtain ⟨σ, hσ⟩ := CNF.satisfiable_iff.1 hsat
    refine CNF.satisfiable_iff.2 ⟨σ, totalSatisfiesCNF_iff.2 fun D hD => ?_⟩
    rcases Finset.mem_insert.1 hD with rfl | hD
    · exact hres.sound hσ
    · exact totalSatisfiesCNF_iff.1 hσ D hD
  · exact hred.equisatisfiable_insert

/-- Derivation of length `N` (number of CNFs in the sequence) in `BC`, `RAT`, or `SBC`. -/
inductive RedDeriv {V : Type*} [DecidableEq V] (k : RedKind) (Γ : CNF V) : CNF V → ℕ → Prop
  | refl : RedDeriv k Γ Γ 1
  | step {Δ : CNF V} {n : ℕ} {C : Clause V}
      (h : RedDeriv k Γ Δ n) (hstep : RedStep k Δ C) :
      RedDeriv k Γ (insert C Δ) (n + 1)

/-- Derivation of length `N` without new variables in `BC⁻`, `RAT⁻`, or `SBC⁻`. -/
inductive RedDerivNoNewVars {V : Type*} [DecidableEq V] (k : RedKind) (Γ : CNF V) :
    CNF V → ℕ → Prop
  | refl : RedDerivNoNewVars k Γ Γ 1
  | step {Δ : CNF V} {n : ℕ} {C : Clause V}
      (h : RedDerivNoNewVars k Γ Δ n) (hstep : RedStep k Δ C) (hvars : C.vars ⊆ Γ.vars) :
      RedDerivNoNewVars k Γ (insert C Δ) (n + 1)

theorem RedDeriv.pos {V : Type*} [DecidableEq V] {k : RedKind} {Γ Δ : CNF V} {N : ℕ}
    (h : RedDeriv k Γ Δ N) : 1 ≤ N := by
  induction h with
  | refl => exact le_rfl
  | step _ _ ih => omega

theorem RedDeriv.subset {V : Type*} [DecidableEq V] {k : RedKind} {Γ Δ : CNF V} {N : ℕ}
    (h : RedDeriv k Γ Δ N) : Γ ⊆ Δ := by
  induction h with
  | refl => exact Finset.Subset.rfl
  | step _ _ ih => exact ih.trans (Finset.subset_insert _ _)

theorem RedDeriv.equisatisfiable {V : Type*} [DecidableEq V] {k : RedKind} {Γ Δ : CNF V} {N : ℕ}
    (h : RedDeriv k Γ Δ N) : CNF.Equisatisfiable Γ Δ := by
  induction h with
  | refl => exact CNF.equisatisfiable_iff.2 Iff.rfl
  | step _ hstep ih =>
    exact CNF.equisatisfiable_iff.2
      ((CNF.equisatisfiable_iff.1 ih).trans
        (CNF.equisatisfiable_iff.1 hstep.equisatisfiable_insert))

theorem RedDerivNoNewVars.pos {V : Type*} [DecidableEq V] {k : RedKind} {Γ Δ : CNF V} {N : ℕ}
    (h : RedDerivNoNewVars k Γ Δ N) : 1 ≤ N := by
  induction h with
  | refl => exact le_rfl
  | step _ _ _ ih => omega

theorem RedDerivNoNewVars.subset {V : Type*} [DecidableEq V] {k : RedKind} {Γ Δ : CNF V} {N : ℕ}
    (h : RedDerivNoNewVars k Γ Δ N) : Γ ⊆ Δ := by
  induction h with
  | refl => exact Finset.Subset.rfl
  | step _ _ _ ih => exact ih.trans (Finset.subset_insert _ _)

theorem RedDerivNoNewVars.vars_eq {V : Type*} [DecidableEq V] {k : RedKind} {Γ Δ : CNF V} {N : ℕ}
    (h : RedDerivNoNewVars k Γ Δ N) : Δ.vars = Γ.vars := by
  induction h with
  | refl => rfl
  | step _ _ hvars ih =>
    rw [CNF.vars_insert, ih, Finset.union_eq_right.2 hvars]

theorem RedDerivNoNewVars.toRedDeriv {V : Type*} [DecidableEq V] {k : RedKind} {Γ Δ : CNF V}
    {N : ℕ} (h : RedDerivNoNewVars k Γ Δ N) : RedDeriv k Γ Δ N := by
  induction h with
  | refl => exact .refl
  | step _ hs _ ih => exact ih.step hs

theorem RedDeriv.toNoNewVars {V : Type*} [DecidableEq V] {k : RedKind} {Γ Δ : CNF V} {N : ℕ}
    (h : RedDeriv k Γ Δ N) (hvars : Δ.vars ⊆ Γ.vars) : RedDerivNoNewVars k Γ Δ N := by
  induction h with
  | refl => exact .refl
  | @step Θ n C _ hstep ih =>
    rw [CNF.vars_insert] at hvars
    exact (ih (Finset.union_subset_iff.1 hvars).2).step hstep (Finset.union_subset_iff.1 hvars).1

theorem RedDerivNoNewVars.trans {V : Type*} [DecidableEq V] {k : RedKind} {Γ Δ Θ : CNF V}
    {n m : ℕ} (h1 : RedDerivNoNewVars k Γ Δ n) (h2 : RedDerivNoNewVars k Δ Θ m) :
    RedDerivNoNewVars k Γ Θ (n + m - 1) := by
  have hv := h1.vars_eq
  induction h2 with
  | refl => simpa using h1
  | @step Ψ r C _ hstep hC ih =>
    have hpos := h1.pos
    have hEq : n + (r + 1) - 1 = (n + r - 1) + 1 := by omega
    rw [hEq]
    exact ih.step hstep (hv ▸ hC)

theorem ResDerivNoWeak.toRedDerivNoNewVars {V : Type*} [DecidableEq V] (k : RedKind)
    {Γ Δ : CNF V} {N : ℕ} (h : ResDerivNoWeak Γ Δ N) : RedDerivNoNewVars k Γ Δ N := by
  induction h with
  | refl => exact .refl
  | @step Θ n C hprev hstep ih =>
    refine ih.step (Or.inl hstep.toResStep) ?_
    have hveq := (hprev.step hstep).vars_eq
    rw [CNF.vars_insert] at hveq
    exact hveq ▸ Finset.subset_union_left

theorem RedDerivNoNewVars.bc_to_rat {V : Type*} [DecidableEq V] {Γ Δ : CNF V} {N : ℕ}
    (h : RedDerivNoNewVars .bc Γ Δ N) : RedDerivNoNewVars .rat Γ Δ N := by
  induction h with
  | refl => exact .refl
  | step _ hstep hv ih =>
    refine ih.step ?_ hv
    rcases hstep with hr | hb
    · exact Or.inl hr
    · exact Or.inr hb.toIsRAT

theorem RedDerivNoNewVars.bc_to_sbc {V : Type*} [DecidableEq V] {Γ Δ : CNF V} {N : ℕ}
    (h : RedDerivNoNewVars .bc Γ Δ N) : RedDerivNoNewVars .sbc Γ Δ N := by
  induction h with
  | refl => exact .refl
  | step _ hstep hv ih =>
    refine ih.step ?_ hv
    rcases hstep with hr | hb
    · exact Or.inl hr
    · exact Or.inr hb.toIsSetBlocked

/-- A proof (refutation) of `Γ` of size `N` in `BC`, `RAT`, or `SBC` (Definition 25). -/
def RedProof {V : Type*} [DecidableEq V] (k : RedKind) (Γ : CNF V) (N : ℕ) : Prop :=
  ∃ Δ, RedDeriv k Γ Δ N ∧ Clause.empty ∈ Δ

theorem redProof_iff {V : Type*} [DecidableEq V] {k : RedKind} {Γ : CNF V} {N : ℕ} :
    RedProof k Γ N ↔ ∃ Δ, RedDeriv k Γ Δ N ∧ Clause.empty ∈ Δ := Iff.rfl

/-- A proof (refutation) of `Γ` of size `N` without new variables in `BC⁻`, `RAT⁻`, or `SBC⁻`. -/
def RedProofNoNewVars {V : Type*} [DecidableEq V] (k : RedKind) (Γ : CNF V) (N : ℕ) : Prop :=
  ∃ Δ, RedDerivNoNewVars k Γ Δ N ∧ Clause.empty ∈ Δ

theorem redProofNoNewVars_iff {V : Type*} [DecidableEq V] {k : RedKind} {Γ : CNF V} {N : ℕ} :
    RedProofNoNewVars k Γ N ↔ ∃ Δ, RedDerivNoNewVars k Γ Δ N ∧ Clause.empty ∈ Δ := Iff.rfl

theorem RedProof.not_satisfiable {V : Type*} [DecidableEq V] {k : RedKind} {Γ : CNF V} {N : ℕ}
    (h : RedProof k Γ N) : ¬ CNF.Satisfiable Γ := by
  obtain ⟨Δ, hΔ, hempty⟩ := h
  intro hsat
  exact CNF.not_satisfiable_of_empty_mem hempty
    ((CNF.equisatisfiable_iff.1 hΔ.equisatisfiable).1 hsat)

theorem RedProofNoNewVars.not_satisfiable {V : Type*} [DecidableEq V] {k : RedKind} {Γ : CNF V}
    {N : ℕ} (h : RedProofNoNewVars k Γ N) : ¬ CNF.Satisfiable Γ :=
  let ⟨Δ, hΔ, hempty⟩ := h
  RedProof.not_satisfiable ⟨Δ, hΔ.toRedDeriv, hempty⟩

/-- Minimum proof size in `BC`, `RAT`, or `SBC` in `ENat`. -/
noncomputable def sizeRed {V : Type*} [DecidableEq V] (k : RedKind) (Γ : CNF V) : ENat :=
  ⨅ (N : ℕ) (_ : RedProof k Γ N), (N : ENat)

/-- Minimum proof size in `BC⁻`, `RAT⁻`, or `SBC⁻` in `ENat`. -/
noncomputable def sizeRedMinus {V : Type*} [DecidableEq V] (k : RedKind) (Γ : CNF V) : ENat :=
  ⨅ (N : ℕ) (_ : RedProofNoNewVars k Γ N), (N : ENat)

/-- Minimum `BC` proof size `size_BC(Γ)`. -/
public noncomputable abbrev sizeBC {V : Type*} [DecidableEq V] (Γ : CNF V) : ENat :=
  sizeRed .bc Γ

/-- Minimum `RAT` proof size `size_RAT(Γ)`. -/
public noncomputable abbrev sizeRAT {V : Type*} [DecidableEq V] (Γ : CNF V) : ENat :=
  sizeRed .rat Γ

/-- Minimum `SBC` proof size `size_SBC(Γ)`. -/
public noncomputable abbrev sizeSBC {V : Type*} [DecidableEq V] (Γ : CNF V) : ENat :=
  sizeRed .sbc Γ

/-- Minimum `BC⁻` proof size `size_{BC⁻}(Γ)`. -/
public noncomputable abbrev sizeBCMinus {V : Type*} [DecidableEq V] (Γ : CNF V) : ENat :=
  sizeRedMinus .bc Γ

/-- Minimum `RAT⁻` proof size `size_{RAT⁻}(Γ)`. -/
public noncomputable abbrev sizeRATMinus {V : Type*} [DecidableEq V] (Γ : CNF V) : ENat :=
  sizeRedMinus .rat Γ

/-- Minimum `SBC⁻` proof size `size_{SBC⁻}(Γ)`. -/
public noncomputable abbrev sizeSBCMinus {V : Type*} [DecidableEq V] (Γ : CNF V) : ENat :=
  sizeRedMinus .sbc Γ

theorem sizeRedMinus_le_of_proof {V : Type*} [DecidableEq V] {k : RedKind} {Γ : CNF V} {N : ℕ}
    (h : RedProofNoNewVars k Γ N) : sizeRedMinus k Γ ≤ N :=
  iInf₂_le N h

theorem le_sizeRedMinus_of_forall {V : Type*} [DecidableEq V] {k : RedKind} {Γ : CNF V}
    {B : ENat} (h : ∀ N, RedProofNoNewVars k Γ N → B ≤ (N : ENat)) : B ≤ sizeRedMinus k Γ :=
  le_iInf₂ h

theorem exists_redProofNoNewVars_of_lt_top {V : Type*} [DecidableEq V] {k : RedKind} {Γ : CNF V}
    (h : sizeRedMinus k Γ < ⊤) :
    ∃ N : ℕ, (N : ENat) = sizeRedMinus k Γ ∧ RedProofNoNewVars k Γ N := by
  classical
  have hex : ∃ N : ℕ, RedProofNoNewVars k Γ N := by
    by_contra hno
    push Not at hno
    exact h.ne (by simp [sizeRedMinus, hno])
  let N := Nat.find hex
  have hN : RedProofNoNewVars k Γ N := Nat.find_spec hex
  refine ⟨N, le_antisymm ?_ (sizeRedMinus_le_of_proof hN), hN⟩
  exact le_iInf₂ fun M hM => Nat.cast_le.2 (Nat.find_min' hex hM)

theorem sizeRATMinus_le_sizeBCMinus {V : Type*} [DecidableEq V] (Γ : CNF V) :
    sizeRATMinus Γ ≤ sizeBCMinus Γ :=
  le_iInf₂ fun N ⟨Δ, hΔ, he⟩ => iInf₂_le N ⟨Δ, hΔ.bc_to_rat, he⟩

theorem sizeSBCMinus_le_sizeBCMinus {V : Type*} [DecidableEq V] (Γ : CNF V) :
    sizeSBCMinus Γ ≤ sizeBCMinus Γ :=
  le_iInf₂ fun N ⟨Δ, hΔ, he⟩ => iInf₂_le N ⟨Δ, hΔ.bc_to_sbc, he⟩

theorem sizeBCMinus_le_sizeRes {V : Type*} [DecidableEq V] (Γ : CNF V) :
    sizeBCMinus Γ ≤ sizeRes Γ := by
  by_cases htop : sizeRes Γ = ⊤
  · rw [htop]; exact le_top
  · obtain ⟨N, hNeq, hN⟩ := exists_resProof_of_sizeRes_lt_top (lt_top_iff_ne_top.2 htop)
    obtain ⟨Θ, m, hm, hΘ, hempty⟩ := exists_weakeningFree_resProof hN
    rw [← hNeq]
    exact (sizeRedMinus_le_of_proof ⟨Θ, hΘ.toRedDerivNoNewVars .bc, hempty⟩).trans
      (Nat.cast_le.2 hm)

/-- Completeness of `BC⁻`, `RAT⁻`, and `SBC⁻`: every unsatisfiable CNF has a finite proof. -/
theorem exists_redProofNoNewVars_of_not_satisfiable {V : Type*} [DecidableEq V] (k : RedKind)
    {Γ : CNF V} (h : ¬ CNF.Satisfiable Γ) : ∃ N, RedProofNoNewVars k Γ N := by
  obtain ⟨N, hN⟩ := exists_resProof_of_not_satisfiable h
  obtain ⟨Θ, m, -, hΘ, hempty⟩ := exists_weakeningFree_resProof hN
  exact ⟨m, Θ, hΘ.toRedDerivNoNewVars k, hempty⟩

/-! ### Example 1: Failure of Monotonicity, Strong Soundness, and Strong Closure Under
Restrictions for BC -/

/-- **Example 1** (Section 1.2.1): For `Γ = {x ∨ y, x ∨ ȳ}` and `C = x̄ ∨ ȳ`:
1. `C` is blocked with respect to `Γ`.
2. Monotonicity fails: `C` cannot be derived in `BC` from `Γ' = Γ ∪ {y}`.
3. Strong soundness fails: `Γ` does not entail `C`.
4. Strong closure under restrictions fails: for `α(y) = true`, `C|_α` cannot be derived in `BC`
   from `Γ|_α`. -/
theorem example1_bc_properties :
    let x : ℕ := 0
    let y : ℕ := 1
    let cXY : Clause ℕ := Clause.pair (x, true) (y, true) (by decide)
    let cXnY : Clause ℕ := Clause.pair (x, true) (y, false) (by decide)
    let C : Clause ℕ := Clause.pair (x, false) (y, false) (by decide)
    let Γ : CNF ℕ := {cXY, cXnY}
    let Γ' : CNF ℕ := insert (Clause.unit (y, true)) Γ
    let α : PartialAssign ℕ := Function.update PartialAssign.empty y (some true)
    IsBlocked Γ C ∧
    (∀ Δ N, RedDeriv .bc Γ' Δ N → C ∉ Δ) ∧
    ¬ CNF.EntailsLitSet Γ C.lits ∧
    (∀ Δ N, RedDeriv .bc (CNF.restrict α Γ) Δ N → C.restrict α ∉ Δ) := by
  intro x y cXY cXnY C Γ Γ' α
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨(y, false), by simp [C], fun D hD hnp => ?_⟩
    simp only [Γ, Finset.mem_insert, Finset.mem_singleton] at hD
    rcases hD with rfl | rfl
    · refine ⟨(x, true), ?_, ?_⟩
      · exact Finset.mem_union_right _ (Finset.mem_erase.2 ⟨by decide, by simp [cXY]⟩)
      · exact Finset.mem_union_left _ (Finset.mem_erase.2 ⟨by decide, by simp [C]⟩)
    · exfalso
      simp only [litNeg_mk, Bool.not_false, cXnY, Clause.lits_pair, Finset.mem_insert,
        Finset.mem_singleton] at hnp
      rcases hnp with h | h <;> simp [x, y] at h
  · intro Δ N hΔ hCmem
    have hsat' : CNF.Satisfiable Γ' := by
      refine CNF.satisfiable_iff.2 ⟨fun _ => true, totalSatisfiesCNF_iff.2 fun D hD => ?_⟩
      simp only [Γ', Γ, Finset.mem_insert, Finset.mem_singleton] at hD
      rcases hD with rfl | rfl | rfl
      · exact totalSatisfiesClause_iff.2 ⟨(y, true), by simp, rfl⟩
      · exact totalSatisfiesClause_iff.2 ⟨(x, true), by simp [cXY], rfl⟩
      · exact totalSatisfiesClause_iff.2 ⟨(x, true), by simp [cXnY], rfl⟩
    obtain ⟨σ, hσ⟩ := CNF.satisfiable_iff.1 ((CNF.equisatisfiable_iff.1 hΔ.equisatisfiable).1 hsat')
    have hsub := hΔ.subset
    have hy : σ y = true := by
      obtain ⟨l, hl, hs⟩ := totalSatisfiesClause_iff.1
        (totalSatisfiesCNF_iff.1 hσ _ (hsub (Finset.mem_insert_self _ _)))
      simp only [Clause.lits_unit, Finset.mem_singleton] at hl
      simpa [hl] using hs
    have hx : σ x = true := by
      obtain ⟨l, hl, hs⟩ := totalSatisfiesClause_iff.1
        (totalSatisfiesCNF_iff.1 hσ cXnY (hsub (by simp [Γ', Γ])))
      simp only [cXnY, Clause.lits_pair, Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl
      · exact hs
      · simp [hy] at hs
    obtain ⟨l, hl, hs⟩ := totalSatisfiesClause_iff.1 (totalSatisfiesCNF_iff.1 hσ C hCmem)
    simp only [C, Clause.lits_pair, Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · simp [hx] at hs
    · simp [hy] at hs
  · intro hent
    have hsat : TotalSatisfiesCNF (fun _ => true) Γ := by
      refine totalSatisfiesCNF_iff.2 fun D hD => ?_
      simp only [Γ, Finset.mem_insert, Finset.mem_singleton] at hD
      rcases hD with rfl | rfl
      · exact totalSatisfiesClause_iff.2 ⟨(x, true), by simp [cXY], rfl⟩
      · exact totalSatisfiesClause_iff.2 ⟨(x, true), by simp [cXnY], rfl⟩
    obtain ⟨l, hl, hs⟩ := totalSatisfiesLitSet_iff.1 (CNF.entailsLitSet_iff.1 hent _ hsat)
    simp only [C, Clause.lits_pair, Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl <;> simp at hs
  · intro Δ N hΔ hCmem
    have hns_cXnY : ¬ α.SatisfiesClause cXnY := by
      rw [PartialAssign.satisfiesClause_iff]
      rintro ⟨l, hl, hs⟩
      rw [PartialAssign.satisfiesLit_iff] at hs
      simp only [cXnY, Clause.lits_pair, Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl
      · simp [α, x, y] at hs
      · simp [α, y] at hs
    have hsat_res : CNF.Satisfiable (CNF.restrict α Γ) := by
      refine CNF.satisfiable_iff.2 ⟨fun _ => true, totalSatisfiesCNF_iff.2 fun D hD => ?_⟩
      obtain ⟨E, hE, hns, rfl⟩ := CNF.mem_restrict.1 hD
      simp only [Γ, Finset.mem_insert, Finset.mem_singleton] at hE
      rcases hE with rfl | rfl
      · exfalso
        exact hns (PartialAssign.satisfiesClause_iff.2
          ⟨(y, true), by simp [cXY], PartialAssign.satisfiesLit_iff.2 (by simp [α])⟩)
      · refine totalSatisfiesClause_iff.2 ⟨(x, true), ?_, rfl⟩
        simp [Clause.lits_restrict, LitSet.mem_restrict, cXnY, PartialAssign.falsifiesLit_iff,
          α, x, y]
    obtain ⟨σ, hσ⟩ := CNF.satisfiable_iff.1
      ((CNF.equisatisfiable_iff.1 hΔ.equisatisfiable).1 hsat_res)
    have hres_cXnY_mem : cXnY.restrict α ∈ Δ :=
      hΔ.subset (CNF.mem_restrict.2 ⟨cXnY, by simp [Γ], hns_cXnY, rfl⟩)
    obtain ⟨l1, hl1, hs1⟩ := totalSatisfiesClause_iff.1 (totalSatisfiesCNF_iff.1 hσ _ hres_cXnY_mem)
    obtain ⟨l2, hl2, hs2⟩ := totalSatisfiesClause_iff.1 (totalSatisfiesCNF_iff.1 hσ _ hCmem)
    simp only [Clause.lits_restrict, LitSet.mem_restrict, cXnY, C, Clause.lits_pair,
      Finset.mem_insert, Finset.mem_singleton, PartialAssign.falsifiesLit_iff] at hl1 hl2
    have h1 : l1 = (x, true) := by
      rcases hl1.1 with rfl | rfl
      · rfl
      · exfalso; exact hl1.2 (by simp [α])
    have h2 : l2 = (x, false) := by
      rcases hl2.1 with rfl | rfl
      · rfl
      · exfalso; exact hl2.2 (by simp [α])
    subst h1; subst h2
    simp [hs1] at hs2

/-! ### Lemmas 35 and 37 -/

/-- **Lemma 35** (Kullmann [22, Section 4]): A clause `C` is blocked for `p` with respect to `Γ`
iff `p ∈ C` and the partial assignment `overline(C \ {p})` satisfies `proj_{p̄}(Γ)`. -/
theorem lemma35_isBlockedFor_iff {V : Type*} [DecidableEq V] {Γ : CNF V} {p : Literal V}
    {C : Clause V} :
    IsBlockedFor Γ p C ↔
      p ∈ C.lits ∧ (C.erase p).negAssign.SatisfiesCNF (CNF.proj (litNeg p) Γ) := by
  rw [isBlockedFor_iff, PartialAssign.satisfiesCNF_iff]
  refine and_congr_right fun _ => ?_
  constructor
  · intro hblk D' hD'
    obtain ⟨D, hD, hnp, rfl⟩ := CNF.mem_proj.1 hD'
    obtain ⟨m, hm1, hm2⟩ := hblk D hD hnp
    rw [Finset.mem_union] at hm1 hm2
    have hcross : ∃ l ∈ (D.erase (litNeg p)).lits, litNeg l ∈ (C.erase p).lits := by
      rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2
      · exact absurd ⟨m, (Finset.mem_erase.1 h1).2, (Finset.mem_erase.1 h2).2⟩ C.nontaut
      · exact ⟨litNeg m, by simpa using h2, by simpa [litNeg_litNeg] using h1⟩
      · exact ⟨m, by simpa using h1, by simpa using h2⟩
      · exact absurd ⟨m, (Finset.mem_erase.1 h1).2, (Finset.mem_erase.1 h2).2⟩ D.nontaut
    obtain ⟨l, hlD, hnlC⟩ := hcross
    exact PartialAssign.satisfiesClause_iff.2
      ⟨l, hlD, (Clause.negAssign_satisfiesLit_iff (C.erase p) l).2 hnlC⟩
  · intro hsat D hD hnp
    have hD' : D.erase (litNeg p) ∈ CNF.proj (litNeg p) Γ := CNF.mem_proj.2 ⟨D, hD, hnp, rfl⟩
    obtain ⟨l, hlD, hsatl⟩ := PartialAssign.satisfiesClause_iff.1 (hsat _ hD')
    have hnlC : litNeg l ∈ (C.erase p).lits :=
      (Clause.negAssign_satisfiesLit_iff (C.erase p) l).1 hsatl
    rw [Clause.lits_erase] at hlD hnlC
    exact ⟨l, Finset.mem_union_right _ hlD, Finset.mem_union_left _ hnlC⟩

/-- **Lemma 37** (RAT case, unconditional): if `Γ ⊆ Δ` and `Γ ⊒ Δ`, then any RAT with respect to
`Γ` is also a RAT with respect to `Δ`. -/
theorem lemma37_isRATFor_of_subsumes {V : Type*} [DecidableEq V] {Γ Δ : CNF V} {p : Literal V}
    {C : Clause V} (hsub : Γ ⊆ Δ) (hsum : SubsumesCNF Γ Δ) (h : IsRATFor Γ p C) :
    IsRATFor Δ p C := by
  refine ⟨h.1, fun D hD hnp => ?_⟩
  obtain ⟨E, hE, hED⟩ := subsumesCNF_iff.1 hsum D hD
  have hED' : E.lits ⊆ D.lits := subsumesClause_iff.1 hED
  by_cases hnpE : litNeg p ∈ E.lits
  · exact upDerivesLitSet_mono hsub
      (Finset.union_subset_union Finset.Subset.rfl (Finset.erase_subset_erase (litNeg p) hED'))
      (h.2 E hE hnpE)
  · refine upDerivesLitSet_of_mem_subset (hsub hE) ?_
    intro l hl
    refine Finset.mem_union_right _ (Finset.mem_erase.2 ⟨?_, hED' hl⟩)
    rintro rfl
    exact hnpE hl

theorem lemma37_isRAT_of_subsumes {V : Type*} [DecidableEq V] {Γ Δ : CNF V} {C : Clause V}
    (hsub : Γ ⊆ Δ) (hsum : SubsumesCNF Γ Δ) (h : IsRAT Γ C) : IsRAT Δ C :=
  let ⟨p, hp⟩ := h; ⟨p, lemma37_isRATFor_of_subsumes hsub hsum hp⟩

/-- Counterexample showing that Lemma 37 fails for **BC** and **SBC**:
for `Γ = {{y}}`, `Δ = {{y}, {x̄, y}}`, and `C = {x}`, we have `Γ ⊆ Δ`, `Γ ⊒ Δ`, and `C` is both
BC and SBC with respect to `Γ`, yet `C` is neither BC nor SBC with respect to `Δ`. -/
theorem lemma37_bc_sbc_counterexample :
    ∃ (Γ Δ : CNF ℕ) (C : Clause ℕ),
      Γ ⊆ Δ ∧ SubsumesCNF Γ Δ ∧ IsBlocked Γ C ∧ IsSetBlocked Γ C ∧
      ¬ IsBlocked Δ C ∧ ¬ IsSetBlocked Δ C := by
  let cy : Clause ℕ := Clause.unit (1, true)
  let cnxy : Clause ℕ := Clause.pair (0, false) (1, true) (by decide)
  let cx : Clause ℕ := Clause.unit (0, true)
  let Γ : CNF ℕ := {cy}
  let Δ : CNF ℕ := {cy, cnxy}
  have hblkΓ : IsBlocked Γ cx := by
    refine ⟨(0, true), by simp [cx], fun D hD hnp => ?_⟩
    simp only [Γ, Finset.mem_singleton] at hD
    subst hD
    simp [cy] at hnp
  have hnotSBCΔ : ¬ IsSetBlocked Δ cx := by
    rintro ⟨L, hLne, hLsub, hLblk⟩
    have hLeq : L = {(0, true)} := by
      ext l
      simp only [Finset.mem_singleton]
      constructor
      · intro hl
        have := hLsub hl
        simpa [cx] using this
      · rintro rfl
        obtain ⟨m, hm⟩ := hLne
        have := hLsub hm
        simp only [cx, Clause.lits_unit, Finset.mem_singleton] at this
        rwa [← this]
    subst hLeq
    have hinter : (cnxy.lits ∩ ({(0, true)} : LitSet ℕ).image litNeg).Nonempty :=
      ⟨(0, false), Finset.mem_inter.2 ⟨by simp [cnxy], by simp⟩⟩
    have hdisj : Disjoint cnxy.lits {(0, true)} := by
      refine Finset.disjoint_singleton_right.2 ?_
      simp [cnxy]
    obtain ⟨m, hm1, hm2⟩ := hLblk cnxy (by simp [Δ]) hinter hdisj
    have hs1 : cx.lits \ {(0, true)} = ∅ := by simp [cx]
    have hs2 : cnxy.lits \ ({(0, true)} : LitSet ℕ).image litNeg = {(1, true)} := by
      ext l
      simp only [cnxy, Clause.lits_pair, Finset.image_singleton, litNeg_mk, Bool.not_true,
        Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hne⟩
        · exact absurd rfl hne
        · rfl
      · rintro rfl
        exact ⟨Or.inr rfl, by decide⟩
    rw [hs1, hs2, Finset.empty_union, Finset.mem_singleton] at hm1 hm2
    subst hm1
    simp at hm2
  refine ⟨Γ, Δ, cx, by simp [Γ, Δ], ?_, hblkΓ, hblkΓ.toIsSetBlocked,
    fun h => hnotSBCΔ h.toIsSetBlocked, hnotSBCΔ⟩
  refine subsumesCNF_iff.2 fun D hD => ?_
  simp only [Δ, Finset.mem_insert, Finset.mem_singleton] at hD
  rcases hD with rfl | rfl
  · exact ⟨cy, by simp [Γ], subsumesClause_iff.2 Finset.Subset.rfl⟩
  · refine ⟨cy, by simp [Γ], subsumesClause_iff.2 fun l hl => ?_⟩
    simp only [cy, Clause.lits_unit, Finset.mem_singleton] at hl
    subst hl
    simp [cnxy]

end Papers.lipics_itcs_2023_101
