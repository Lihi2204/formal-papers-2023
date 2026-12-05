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

public import Mathlib.Data.ENat.Lattice
public import Papers.lipics_itcs_2023_101.Basic
import Mathlib.Tactic.Linarith

/-!
# Resolution and Unit Propagation

Resolution derivations, weakening elimination, soundness and completeness, and unit propagation
(`⊢₁`), corresponding to Section 2.3 and Section 3.1 (Lemmas 15, 17, and 36) of Yolcu and Heule
(*Exponential Separations Using Guarded Extension Variables*, LIPIcs ITCS 2023).

## Main definitions

* `IsResolvent`, `IsWeakening`, `ResStep`, `ResStepNoWeak`, `ResDeriv`, `ResDerivNoWeak`,
  `ResProof`, `sizeRes`: resolution derivations, refutations, and minimum proof size in `ENat`
  (Definitions 12–14).
* `UnitPropStep`, `UnitPropDeriv`, `UPDerivesEmpty`, `addNegLitSet`, `UPDerivesLitSet`,
  `UPDerivesCNF`: unit propagation (`⊢₁`, Definition 16).

## Main results

* `sizeRes_restrict_le`: Lemma 15 (restriction does not increase resolution proof size).
* `exists_weakeningFree_resProof`: weakening elimination preserving proof size.
* `exists_resProof_of_not_satisfiable`: refutation completeness of resolution.
* `upDerivesLitSet_restrict`: Lemma 17 (unit propagation is preserved under restrictions).
* `exists_resDeriv_of_upDerivesClause_sharp`, `exists_resDeriv_of_upDerivesClause`: Lemma 36
  (short subsumption-preserving resolution derivations of unit-propagated clauses), paired with
  `lemma36_counterexample` for the edge case `C ≠ ⊥` with `C.vars ∩ Γ.vars = ∅`.
-/

public section

namespace Papers.lipics_itcs_2023_101

open Cslib.Logic.PL

/-! ### Resolution Proofs (Definitions 12–14) and Lemma 15 -/

/-- `C` is the resolvent of `D` and `E` on variable `v` (Definition 12). -/
def IsResolvent {V : Type*} [DecidableEq V] (C D E : Clause V) (v : V) : Prop :=
  (v, true) ∈ D.lits ∧ (v, false) ∈ E.lits ∧
    C.lits = D.lits.erase (v, true) ∪ E.lits.erase (v, false)

theorem isResolvent_iff {V : Type*} [DecidableEq V] {C D E : Clause V} {v : V} :
    IsResolvent C D E v ↔ (v, true) ∈ D.lits ∧ (v, false) ∈ E.lits ∧
      C.lits = D.lits.erase (v, true) ∪ E.lits.erase (v, false) := Iff.rfl

/-- `C` is a weakening of `D` (Definition 13). -/
def IsWeakening {V : Type*} (C D : Clause V) : Prop :=
  D.lits ⊆ C.lits

theorem isWeakening_iff {V : Type*} {C D : Clause V} :
    IsWeakening C D ↔ D.lits ⊆ C.lits := Iff.rfl

/-- One step of a resolution derivation from `Γ`: resolution or weakening (Definition 14). -/
def ResStep {V : Type*} [DecidableEq V] (Γ : CNF V) (C : Clause V) : Prop :=
  (∃ D ∈ Γ, ∃ E ∈ Γ, ∃ v, IsResolvent C D E v) ∨ (∃ D ∈ Γ, IsWeakening C D)

theorem resStep_iff {V : Type*} [DecidableEq V] {Γ : CNF V} {C : Clause V} :
    ResStep Γ C ↔ (∃ D ∈ Γ, ∃ E ∈ Γ, ∃ v, IsResolvent C D E v) ∨ (∃ D ∈ Γ, IsWeakening C D) :=
  Iff.rfl

/-- One step of a weakening-free resolution derivation from `Γ`. -/
def ResStepNoWeak {V : Type*} [DecidableEq V] (Γ : CNF V) (C : Clause V) : Prop :=
  ∃ D ∈ Γ, ∃ E ∈ Γ, ∃ v, IsResolvent C D E v

theorem resStepNoWeak_iff {V : Type*} [DecidableEq V] {Γ : CNF V} {C : Clause V} :
    ResStepNoWeak Γ C ↔ ∃ D ∈ Γ, ∃ E ∈ Γ, ∃ v, IsResolvent C D E v := Iff.rfl

/-- A resolution derivation of length `N` (a sequence of `N` CNFs) from `Γ` to `Δ`
(Definition 14). -/
inductive ResDeriv {V : Type*} [DecidableEq V] (Γ : CNF V) : CNF V → ℕ → Prop
  | refl : ResDeriv Γ Γ 1
  | step {Δ : CNF V} {n : ℕ} {C : Clause V}
      (h : ResDeriv Γ Δ n) (hstep : ResStep Δ C) :
      ResDeriv Γ (insert C Δ) (n + 1)

/-- A weakening-free resolution derivation of length `N` from `Γ` to `Δ`. -/
inductive ResDerivNoWeak {V : Type*} [DecidableEq V] (Γ : CNF V) : CNF V → ℕ → Prop
  | refl : ResDerivNoWeak Γ Γ 1
  | step {Δ : CNF V} {n : ℕ} {C : Clause V}
      (h : ResDerivNoWeak Γ Δ n) (hstep : ResStepNoWeak Δ C) :
      ResDerivNoWeak Γ (insert C Δ) (n + 1)

/-- A resolution proof (refutation) of `Γ` of size `N` (Definition 14). -/
def ResProof {V : Type*} [DecidableEq V] (Γ : CNF V) (N : ℕ) : Prop :=
  ∃ Δ, ResDeriv Γ Δ N ∧ Clause.empty ∈ Δ

theorem resProof_iff {V : Type*} [DecidableEq V] {Γ : CNF V} {N : ℕ} :
    ResProof Γ N ↔ ∃ Δ, ResDeriv Γ Δ N ∧ Clause.empty ∈ Δ := Iff.rfl

/-- Minimum size `size_Res(Γ)` of a resolution proof of `Γ` in `ENat` (Section 2.2). -/
noncomputable def sizeRes {V : Type*} [DecidableEq V] (Γ : CNF V) : ENat :=
  ⨅ (N : ℕ) (_ : ResProof Γ N), (N : ENat)

theorem ResStep.mono {V : Type*} [DecidableEq V] {Γ Δ : CNF V} {C : Clause V}
    (hsub : Γ ⊆ Δ) (h : ResStep Γ C) : ResStep Δ C := by
  rcases h with ⟨D, hD, E, hE, v, hres⟩ | ⟨D, hD, hw⟩
  · exact Or.inl ⟨D, hsub hD, E, hsub hE, v, hres⟩
  · exact Or.inr ⟨D, hsub hD, hw⟩

theorem ResStepNoWeak.mono {V : Type*} [DecidableEq V] {Γ Δ : CNF V} {C : Clause V}
    (hsub : Γ ⊆ Δ) (h : ResStepNoWeak Γ C) : ResStepNoWeak Δ C := by
  obtain ⟨D, hD, E, hE, v, hres⟩ := h
  exact ⟨D, hsub hD, E, hsub hE, v, hres⟩

theorem ResStepNoWeak.toResStep {V : Type*} [DecidableEq V] {Γ : CNF V} {C : Clause V}
    (h : ResStepNoWeak Γ C) : ResStep Γ C := Or.inl h

theorem ResDeriv.pos {V : Type*} [DecidableEq V] {Γ Δ : CNF V} {N : ℕ}
    (h : ResDeriv Γ Δ N) : 1 ≤ N := by
  induction h with
  | refl => exact le_rfl
  | step _ _ ih => omega

theorem ResDeriv.subset {V : Type*} [DecidableEq V] {Γ Δ : CNF V} {N : ℕ}
    (h : ResDeriv Γ Δ N) : Γ ⊆ Δ := by
  induction h with
  | refl => exact Finset.Subset.rfl
  | step _ _ ih => exact ih.trans (Finset.subset_insert _ _)

theorem ResDeriv.trans {V : Type*} [DecidableEq V] {Γ Δ Θ : CNF V} {n m : ℕ}
    (h1 : ResDeriv Γ Δ n) (h2 : ResDeriv Δ Θ m) : ResDeriv Γ Θ (n + m - 1) := by
  induction h2 with
  | refl => simpa using h1
  | @step _ k C _ hstep ih =>
    have hpos := h1.pos
    have hEq : n + (k + 1) - 1 = (n + k - 1) + 1 := by omega
    rw [hEq]
    exact ih.step hstep

theorem ResDeriv.mono_union {V : Type*} [DecidableEq V] {Γ Δ : CNF V} {N : ℕ}
    (h : ResDeriv Γ Δ N) (Ψ : CNF V) : ResDeriv (Γ ∪ Ψ) (Δ ∪ Ψ) N := by
  induction h with
  | refl => exact .refl
  | @step Θ k C _ hstep ih =>
    rw [Finset.insert_union]
    exact ih.step (hstep.mono Finset.subset_union_left)

theorem ResDerivNoWeak.pos {V : Type*} [DecidableEq V] {Γ Δ : CNF V} {N : ℕ}
    (h : ResDerivNoWeak Γ Δ N) : 1 ≤ N := by
  induction h with
  | refl => exact le_rfl
  | step _ _ ih => omega

theorem ResDerivNoWeak.toResDeriv {V : Type*} [DecidableEq V] {Γ Δ : CNF V} {N : ℕ}
    (h : ResDerivNoWeak Γ Δ N) : ResDeriv Γ Δ N := by
  induction h with
  | refl => exact .refl
  | step _ hstep ih => exact ih.step hstep.toResStep

theorem ResDerivNoWeak.vars_eq {V : Type*} [DecidableEq V] {Γ Δ : CNF V} {N : ℕ}
    (h : ResDerivNoWeak Γ Δ N) : Δ.vars = Γ.vars := by
  induction h with
  | refl => rfl
  | @step Θ _ C _ hstep ih =>
    rw [CNF.vars_insert, ih]
    refine Finset.union_eq_right.2 ?_
    obtain ⟨D, hD, E, hE, v, -, -, hC⟩ := hstep
    intro u hu
    obtain ⟨b, hb⟩ := Clause.mem_vars.1 hu
    rw [hC, Finset.mem_union] at hb
    rcases hb with h1 | h2
    · exact ih ▸ CNF.mem_vars.2 ⟨D, hD, Clause.mem_vars.2 ⟨b, (Finset.mem_erase.1 h1).2⟩⟩
    · exact ih ▸ CNF.mem_vars.2 ⟨E, hE, Clause.mem_vars.2 ⟨b, (Finset.mem_erase.1 h2).2⟩⟩

theorem ResDerivNoWeak.trans {V : Type*} [DecidableEq V] {Γ Δ Θ : CNF V} {n m : ℕ}
    (h1 : ResDerivNoWeak Γ Δ n) (h2 : ResDerivNoWeak Δ Θ m) :
    ResDerivNoWeak Γ Θ (n + m - 1) := by
  induction h2 with
  | refl => simpa using h1
  | @step _ k C _ hstep ih =>
    have hpos := h1.pos
    have hEq : n + (k + 1) - 1 = (n + k - 1) + 1 := by omega
    rw [hEq]
    exact ih.step hstep

theorem ResDerivNoWeak.mono_union {V : Type*} [DecidableEq V] {Γ Δ : CNF V} {N : ℕ}
    (h : ResDerivNoWeak Γ Δ N) (Ψ : CNF V) : ResDerivNoWeak (Γ ∪ Ψ) (Δ ∪ Ψ) N := by
  induction h with
  | refl => exact .refl
  | @step Θ _ C _ hstep ih =>
    rw [Finset.insert_union]
    exact ih.step (hstep.mono Finset.subset_union_left)

theorem ResProof.mono {V : Type*} [DecidableEq V] {Γ Δ : CNF V} {N : ℕ}
    (hsub : Γ ⊆ Δ) (h : ResProof Γ N) : ResProof Δ N := by
  obtain ⟨Θ, hΘ, hempty⟩ := h
  have h1 := hΘ.mono_union Δ
  rw [Finset.union_eq_right.2 hsub] at h1
  exact ⟨Θ ∪ Δ, h1, Finset.mem_union_left _ hempty⟩

theorem sizeRes_anti {V : Type*} [DecidableEq V] {Γ Δ : CNF V} (hsub : Γ ⊆ Δ) :
    sizeRes Δ ≤ sizeRes Γ :=
  le_iInf₂ fun N hN => iInf₂_le N (hN.mono hsub)

theorem sizeRes_le_of_resProof {V : Type*} [DecidableEq V] {Γ : CNF V} {N : ℕ}
    (h : ResProof Γ N) : sizeRes Γ ≤ N :=
  iInf₂_le N h

theorem exists_resProof_of_sizeRes_lt_top {V : Type*} [DecidableEq V] {Γ : CNF V}
    (h : sizeRes Γ < ⊤) : ∃ N : ℕ, (N : ENat) = sizeRes Γ ∧ ResProof Γ N := by
  classical
  have hex : ∃ N : ℕ, ResProof Γ N := by
    by_contra hno
    push Not at hno
    have htop : sizeRes Γ = ⊤ := by simp [sizeRes, hno]
    exact h.ne htop
  let N := Nat.find hex
  have hN : ResProof Γ N := Nat.find_spec hex
  refine ⟨N, le_antisymm ?_ (sizeRes_le_of_resProof hN), hN⟩
  exact le_iInf₂ fun M hM => Nat.cast_le.2 (Nat.find_min' hex hM)

/-- Soundness of a single resolution or weakening step. -/
theorem ResStep.sound {V : Type*} [DecidableEq V] {Γ : CNF V} {C : Clause V}
    (h : ResStep Γ C) {σ : V → Bool} (hσ : TotalSatisfiesCNF σ Γ) :
    TotalSatisfiesClause σ C := by
  rw [totalSatisfiesCNF_iff] at hσ
  rw [totalSatisfiesClause_iff]
  rcases h with ⟨D, hD, E, hE, v, _, _, hC⟩ | ⟨D, hD, hw⟩
  · obtain ⟨l₁, hl1, hs1⟩ := totalSatisfiesClause_iff.1 (hσ D hD)
    obtain ⟨l₂, hl2, hs2⟩ := totalSatisfiesClause_iff.1 (hσ E hE)
    cases hv : σ v
    · refine ⟨l₁, ?_, hs1⟩
      rw [hC]
      refine Finset.mem_union_left _ (Finset.mem_erase.2 ⟨?_, hl1⟩)
      rintro rfl
      simp [hv] at hs1
    · refine ⟨l₂, ?_, hs2⟩
      rw [hC]
      refine Finset.mem_union_right _ (Finset.mem_erase.2 ⟨?_, hl2⟩)
      rintro rfl
      simp [hv] at hs2
  · obtain ⟨l, hl, hs⟩ := totalSatisfiesClause_iff.1 (hσ D hD)
    exact ⟨l, hw hl, hs⟩

/-- Soundness of resolution derivations. -/
theorem ResDeriv.sound {V : Type*} [DecidableEq V] {Γ Δ : CNF V} {N : ℕ}
    (h : ResDeriv Γ Δ N) {σ : V → Bool} (hσ : TotalSatisfiesCNF σ Γ) :
    TotalSatisfiesCNF σ Δ := by
  induction h with
  | refl => exact hσ
  | @step _ _ C _ hstep ih =>
    rw [totalSatisfiesCNF_iff]
    intro D hD
    rcases Finset.mem_insert.1 hD with rfl | hD
    · exact hstep.sound ih
    · exact totalSatisfiesCNF_iff.1 ih D hD

/-- Soundness of resolution proofs: a resolution-refutable CNF is unsatisfiable. -/
theorem ResProof.not_satisfiable {V : Type*} [DecidableEq V] {Γ : CNF V} {N : ℕ}
    (h : ResProof Γ N) : ¬ CNF.Satisfiable Γ := by
  obtain ⟨Δ, hΔ, hempty⟩ := h
  intro hsat
  obtain ⟨σ, hσ⟩ := CNF.satisfiable_iff.1 hsat
  exact CNF.not_satisfiable_of_empty_mem hempty (CNF.satisfiable_iff.2 ⟨σ, hΔ.sound hσ⟩)

theorem sizeRes_eq_top_of_satisfiable {V : Type*} [DecidableEq V] {Γ : CNF V}
    (h : CNF.Satisfiable Γ) : sizeRes Γ = ⊤ := by
  simp only [sizeRes, iInf_eq_top]
  intro N hN
  exact absurd h hN.not_satisfiable

/-- Restricting a resolution derivation by a partial assignment `α` produces a resolution
derivation of `Δ|_α` from `Γ|_α` of size at most `N`. -/
theorem ResDeriv.restrict {V : Type*} [DecidableEq V] {Γ Δ : CNF V} {N : ℕ}
    (h : ResDeriv Γ Δ N) (α : PartialAssign V) :
    ∃ M ≤ N, ResDeriv (CNF.restrict α Γ) (CNF.restrict α Δ) M := by
  induction h with
  | refl => exact ⟨1, le_rfl, .refl⟩
  | @step Θ k C _ hstep ih =>
    obtain ⟨M, hM, hder⟩ := ih
    by_cases hsat : α.SatisfiesClause C
    · rw [CNF.restrict_insert_of_satisfies hsat]
      exact ⟨M, hM.trans (Nat.le_succ _), hder⟩
    · rw [CNF.restrict_insert_of_not_satisfies hsat]
      have hstep' : ResStep (CNF.restrict α Θ) (C.restrict α) := by
        rcases hstep with ⟨D, hD, E, hE, v, hvD, hvE, hC⟩ | ⟨D, hD, hw⟩
        · cases hαv : α v with
          | none =>
            have hnsD : ¬ α.SatisfiesClause D := by
              rw [PartialAssign.satisfiesClause_iff]
              rintro ⟨l, hl, hls⟩
              by_cases hlv : l = (v, true)
              · subst hlv; rw [PartialAssign.satisfiesLit_iff] at hls; simp [hαv] at hls
              · exact hsat (PartialAssign.satisfiesClause_iff.2
                  ⟨l, hC.symm ▸ Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hlv, hl⟩), hls⟩)
            have hnsE : ¬ α.SatisfiesClause E := by
              rw [PartialAssign.satisfiesClause_iff]
              rintro ⟨l, hl, hls⟩
              by_cases hlv : l = (v, false)
              · subst hlv; rw [PartialAssign.satisfiesLit_iff] at hls; simp [hαv] at hls
              · exact hsat (PartialAssign.satisfiesClause_iff.2
                  ⟨l, hC.symm ▸ Finset.mem_union_right _ (Finset.mem_erase.2 ⟨hlv, hl⟩), hls⟩)
            refine Or.inl ⟨D.restrict α, CNF.mem_restrict.2 ⟨D, hD, hnsD, rfl⟩,
              E.restrict α, CNF.mem_restrict.2 ⟨E, hE, hnsE, rfl⟩, v, ?_, ?_, ?_⟩
            · exact Clause.mem_restrict.2 ⟨hvD, by rw [PartialAssign.falsifiesLit_iff]; simp [hαv]⟩
            · exact Clause.mem_restrict.2 ⟨hvE, by rw [PartialAssign.falsifiesLit_iff]; simp [hαv]⟩
            · ext l
              simp only [Clause.lits_restrict, LitSet.mem_restrict, Finset.mem_union,
                Finset.mem_erase, hC]
              tauto
          | some b =>
            cases b
            · have hnsD : ¬ α.SatisfiesClause D := by
                rw [PartialAssign.satisfiesClause_iff]
                rintro ⟨l, hl, hls⟩
                by_cases hlv : l = (v, true)
                · subst hlv; rw [PartialAssign.satisfiesLit_iff] at hls; simp [hαv] at hls
                · exact hsat (PartialAssign.satisfiesClause_iff.2
                    ⟨l, hC.symm ▸ Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hlv, hl⟩), hls⟩)
              refine Or.inr ⟨D.restrict α, CNF.mem_restrict.2 ⟨D, hD, hnsD, rfl⟩, ?_⟩
              intro l hl
              obtain ⟨hlD, hnf⟩ := Clause.mem_restrict.1 hl
              have hne : l ≠ (v, true) := by
                rintro rfl; exact hnf (PartialAssign.falsifiesLit_iff.2 (by simp [hαv]))
              exact Clause.mem_restrict.2
                ⟨hC.symm ▸ Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hne, hlD⟩), hnf⟩
            · have hnsE : ¬ α.SatisfiesClause E := by
                rw [PartialAssign.satisfiesClause_iff]
                rintro ⟨l, hl, hls⟩
                by_cases hlv : l = (v, false)
                · subst hlv; rw [PartialAssign.satisfiesLit_iff] at hls; simp [hαv] at hls
                · exact hsat (PartialAssign.satisfiesClause_iff.2
                    ⟨l, hC.symm ▸ Finset.mem_union_right _ (Finset.mem_erase.2 ⟨hlv, hl⟩), hls⟩)
              refine Or.inr ⟨E.restrict α, CNF.mem_restrict.2 ⟨E, hE, hnsE, rfl⟩, ?_⟩
              intro l hl
              obtain ⟨hlE, hnf⟩ := Clause.mem_restrict.1 hl
              have hne : l ≠ (v, false) := by
                rintro rfl; exact hnf (PartialAssign.falsifiesLit_iff.2 (by simp [hαv]))
              exact Clause.mem_restrict.2
                ⟨hC.symm ▸ Finset.mem_union_right _ (Finset.mem_erase.2 ⟨hne, hlE⟩), hnf⟩
        · have hnsD : ¬ α.SatisfiesClause D := by
            rw [PartialAssign.satisfiesClause_iff]
            rintro ⟨l, hl, hls⟩
            exact hsat (PartialAssign.satisfiesClause_iff.2 ⟨l, hw hl, hls⟩)
          refine Or.inr ⟨D.restrict α, CNF.mem_restrict.2 ⟨D, hD, hnsD, rfl⟩, ?_⟩
          intro l hl
          obtain ⟨hlD, hnf⟩ := Clause.mem_restrict.1 hl
          exact Clause.mem_restrict.2 ⟨hw hlD, hnf⟩
      exact ⟨M + 1, Nat.succ_le_succ hM, hder.step hstep'⟩

/-- **Lemma 15**: For every CNF `Γ` and partial assignment `α`,
`size_Res(Γ|_α) ≤ size_Res(Γ)`. -/
theorem sizeRes_restrict_le {V : Type*} [DecidableEq V] (Γ : CNF V) (α : PartialAssign V) :
    sizeRes (CNF.restrict α Γ) ≤ sizeRes Γ := by
  refine le_iInf₂ fun N hN => ?_
  obtain ⟨Δ, hΔ, hempty⟩ := hN
  obtain ⟨M, hMN, hder⟩ := hΔ.restrict α
  have hempty' : Clause.empty ∈ CNF.restrict α Δ :=
    CNF.mem_restrict.2 ⟨Clause.empty, hempty, α.not_satisfiesClause_empty,
      Clause.restrict_empty α⟩
  exact (sizeRes_le_of_resProof ⟨CNF.restrict α Δ, hder, hempty'⟩).trans (Nat.cast_le.2 hMN)

/-- Weakening elimination: any resolution derivation of `Δ` from `Γ` of size `N` can be simulated
by a weakening-free resolution derivation of size `M ≤ N` whose final CNF subsumes `Δ`. -/
theorem exists_weakeningFree_resDeriv {V : Type*} [DecidableEq V] {Γ Δ : CNF V} {N : ℕ}
    (h : ResDeriv Γ Δ N) :
    ∃ Θ M, M ≤ N ∧ ResDerivNoWeak Γ Θ M ∧ SubsumesCNF Θ Δ := by
  induction h with
  | refl => exact ⟨Γ, 1, le_rfl, .refl, subsumesCNF_refl Γ⟩
  | @step Δ' k C _ hstep ih =>
    obtain ⟨Θ, M, hMk, hder, hsub⟩ := ih
    rcases hstep with ⟨D, hD, E, hE, v, _, _, hC⟩ | ⟨D, hD, hw⟩
    · obtain ⟨D', hD', hDD'⟩ := subsumesCNF_iff.1 hsub D hD
      obtain ⟨E', hE', hEE'⟩ := subsumesCNF_iff.1 hsub E hE
      rw [subsumesClause_iff] at hDD' hEE'
      by_cases hvD' : (v, true) ∈ D'.lits
      · by_cases hvE' : (v, false) ∈ E'.lits
        · have hsubC : D'.lits.erase (v, true) ∪ E'.lits.erase (v, false) ⊆ C.lits := by
            rw [hC]
            exact Finset.union_subset_union
              (Finset.erase_subset_erase _ hDD') (Finset.erase_subset_erase _ hEE')
          let R : Clause V := C.subclause _ hsubC
          have hstep' : ResStepNoWeak Θ R := ⟨D', hD', E', hE', v, hvD', hvE', by simp [R]⟩
          refine ⟨insert R Θ, M + 1, Nat.succ_le_succ hMk, hder.step hstep', subsumesCNF_iff.2 ?_⟩
          intro F hF
          rcases Finset.mem_insert.1 hF with rfl | hF
          · exact ⟨R, Finset.mem_insert_self _ _, subsumesClause_iff.2 (by simp [R, hsubC])⟩
          · obtain ⟨G, hG, hGF⟩ := subsumesCNF_iff.1 hsub F hF
            exact ⟨G, Finset.mem_insert_of_mem hG, hGF⟩
        · refine ⟨Θ, M, hMk.trans (Nat.le_succ _), hder, subsumesCNF_iff.2 ?_⟩
          intro F hF
          rcases Finset.mem_insert.1 hF with rfl | hF
          · refine ⟨E', hE', subsumesClause_iff.2 ?_⟩
            intro l hl
            rw [hC]
            exact Finset.mem_union_right _
              (Finset.mem_erase.2 ⟨fun h => hvE' (h ▸ hl), hEE' hl⟩)
          · exact subsumesCNF_iff.1 hsub F hF
      · refine ⟨Θ, M, hMk.trans (Nat.le_succ _), hder, subsumesCNF_iff.2 ?_⟩
        intro F hF
        rcases Finset.mem_insert.1 hF with rfl | hF
        · refine ⟨D', hD', subsumesClause_iff.2 ?_⟩
          intro l hl
          rw [hC]
          exact Finset.mem_union_left _
            (Finset.mem_erase.2 ⟨fun h => hvD' (h ▸ hl), hDD' hl⟩)
        · exact subsumesCNF_iff.1 hsub F hF
    · obtain ⟨D', hD', hDD'⟩ := subsumesCNF_iff.1 hsub D hD
      rw [subsumesClause_iff] at hDD'
      refine ⟨Θ, M, hMk.trans (Nat.le_succ _), hder, subsumesCNF_iff.2 ?_⟩
      intro F hF
      rcases Finset.mem_insert.1 hF with rfl | hF
      · exact ⟨D', hD', subsumesClause_iff.2 (hDD'.trans hw)⟩
      · exact subsumesCNF_iff.1 hsub F hF

/-- Every resolution proof of size `N` can be converted to a weakening-free resolution proof
of size `M ≤ N`. -/
theorem exists_weakeningFree_resProof {V : Type*} [DecidableEq V] {Γ : CNF V} {N : ℕ}
    (h : ResProof Γ N) :
    ∃ Θ M, M ≤ N ∧ ResDerivNoWeak Γ Θ M ∧ Clause.empty ∈ Θ := by
  obtain ⟨Δ, hΔ, hempty⟩ := h
  obtain ⟨Θ, M, hMN, hder, hsub⟩ := exists_weakeningFree_resDeriv hΔ
  obtain ⟨C, hC, hCe⟩ := subsumesCNF_iff.1 hsub Clause.empty hempty
  rw [subsumesClause_iff, Clause.lits_empty] at hCe
  have hCeq : C = Clause.empty := Clause.eq_empty_iff.2 (Finset.subset_empty.1 hCe)
  exact ⟨Θ, M, hMN, hder, hCeq ▸ hC⟩

/-- Lifting a weakening-free resolution derivation on `Γ|_{v ↦ b}` back to `Γ`. -/
private theorem resDerivNoWeak_lift_single {V : Type*} [DecidableEq V] {Γ : CNF V} {v : V}
    {b : Bool} {Δ : CNF V} {N : ℕ}
    (h : ResDerivNoWeak (CNF.restrict (fun u => if u = v then some b else none) Γ) Δ N) :
    ∃ Θ M, ResDerivNoWeak Γ Θ M ∧
      ∀ C ∈ Δ, ∃ D ∈ Θ, D.lits ⊆ insert (v, !b) C.lits := by
  let α : PartialAssign V := fun u => if u = v then some b else none
  have hv_not_vars : v ∉ (CNF.restrict α Γ).vars := by
    intro hv
    obtain ⟨E, hE, hvE⟩ := CNF.mem_vars.1 hv
    obtain ⟨c, hc⟩ := Clause.mem_vars.1 hvE
    obtain ⟨F, -, hns, rfl⟩ := CNF.mem_restrict.1 hE
    have hnone := Clause.mem_restrict_eq_none hns hc
    simp [α] at hnone
  induction h with
  | refl =>
    refine ⟨Γ, 1, .refl, fun C hC => ?_⟩
    obtain ⟨D, hD, -, rfl⟩ := CNF.mem_restrict.1 hC
    refine ⟨D, hD, fun l hl => ?_⟩
    by_cases hlv : l = (v, !b)
    · exact Finset.mem_insert.2 (Or.inl hlv)
    · refine Finset.mem_insert_of_mem (Clause.mem_restrict.2 ⟨hl, fun hfl => ?_⟩)
      rw [PartialAssign.falsifiesLit_iff] at hfl
      split_ifs at hfl with huv
      obtain ⟨u, c⟩ := l
      simp only at huv
      subst huv
      simp only [Option.some.injEq] at hfl
      have hc : c = !b := by cases b <;> cases c <;> simp at hfl ⊢
      exact hlv (by simp [hc])
  | @step Δ' _ C hder' hstep ih =>
    obtain ⟨Θ, M, hder, hlift⟩ := ih
    obtain ⟨D, hD, E, hE, u, huD, huE, hC⟩ := hstep
    obtain ⟨D', hD', hDD'⟩ := hlift D hD
    obtain ⟨E', hE', hEE'⟩ := hlift E hE
    have hv_not_C : (v, b) ∉ C.lits := by
      intro hvb
      have hv_in : v ∈ (insert C Δ').vars :=
        CNF.mem_vars.2 ⟨C, Finset.mem_insert_self _ _, Clause.mem_vars.2 ⟨b, hvb⟩⟩
      have heq := (hder'.step ⟨D, hD, E, hE, u, huD, huE, hC⟩).vars_eq
      exact hv_not_vars (heq ▸ hv_in)
    by_cases huD' : (u, true) ∈ D'.lits
    · by_cases huE' : (u, false) ∈ E'.lits
      · have hsub_ins : D'.lits.erase (u, true) ∪ E'.lits.erase (u, false) ⊆
            insert (v, !b) C.lits := by
          intro l hl
          rcases Finset.mem_union.1 hl with h1 | h2
          · obtain ⟨hne, h1⟩ := Finset.mem_erase.1 h1
            rcases Finset.mem_insert.1 (hDD' h1) with rfl | hlD
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem
                (hC.symm ▸ Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hne, hlD⟩))
          · obtain ⟨hne, h2⟩ := Finset.mem_erase.1 h2
            rcases Finset.mem_insert.1 (hEE' h2) with rfl | hlE
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem
                (hC.symm ▸ Finset.mem_union_right _ (Finset.mem_erase.2 ⟨hne, hlE⟩))
        have hnt_ins : ¬ IsTautological (insert (v, !b) C.lits) := by
          have hcons := (C.cons (v, !b) (by simpa using hv_not_C)).nontaut
          simpa using hcons
        let R : Clause V := ⟨_, not_isTautological_subset hsub_ins hnt_ins⟩
        refine ⟨insert R Θ, M + 1, hder.step ⟨D', hD', E', hE', u, huD', huE', rfl⟩,
          fun F hF => ?_⟩
        rcases Finset.mem_insert.1 hF with rfl | hF
        · exact ⟨R, Finset.mem_insert_self _ _, hsub_ins⟩
        · obtain ⟨G, hG, hGF⟩ := hlift F hF
          exact ⟨G, Finset.mem_insert_of_mem hG, hGF⟩
      · refine ⟨Θ, M, hder, fun F hF => ?_⟩
        rcases Finset.mem_insert.1 hF with rfl | hF
        · refine ⟨E', hE', fun l hl => ?_⟩
          rcases Finset.mem_insert.1 (hEE' hl) with rfl | hlE
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem
              (hC.symm ▸ Finset.mem_union_right _
                (Finset.mem_erase.2 ⟨fun h => huE' (h ▸ hl), hlE⟩))
        · exact hlift F hF
    · refine ⟨Θ, M, hder, fun F hF => ?_⟩
      rcases Finset.mem_insert.1 hF with rfl | hF
      · refine ⟨D', hD', fun l hl => ?_⟩
        rcases Finset.mem_insert.1 (hDD' hl) with rfl | hlD
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem
            (hC.symm ▸ Finset.mem_union_left _
              (Finset.mem_erase.2 ⟨fun h => huD' (h ▸ hl), hlD⟩))
      · exact hlift F hF

/-- Completeness of weakening-free resolution (Davis–Putnam / Robinson). -/
theorem exists_resDerivNoWeak_empty_of_not_satisfiable {V : Type*} [DecidableEq V] :
    ∀ (k : ℕ) (Γ : CNF V), Γ.vars.card ≤ k → ¬ CNF.Satisfiable Γ →
      ∃ Θ N, ResDerivNoWeak Γ Θ N ∧ Clause.empty ∈ Θ
  | 0, Γ, hk, hunsat => by
    have hvars : Γ.vars = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hk)
    have hempty : Clause.empty ∈ Γ := by
      by_contra hno
      apply hunsat
      refine CNF.satisfiable_iff.2 ⟨fun _ => false, totalSatisfiesCNF_iff.2 fun C hC => ?_⟩
      have hne : C.lits.Nonempty :=
        Finset.nonempty_iff_ne_empty.2 fun he => hno (Clause.eq_empty_iff.2 he ▸ hC)
      obtain ⟨⟨v, b⟩, hv⟩ := hne
      have hv_in : v ∈ Γ.vars := CNF.mem_vars.2 ⟨C, hC, Clause.mem_vars.2 ⟨b, hv⟩⟩
      simp [hvars] at hv_in
    exact ⟨Γ, 1, .refl, hempty⟩
  | k + 1, Γ, hk, hunsat => by
    by_cases hvars_empty : Γ.vars = ∅
    · exact exists_resDerivNoWeak_empty_of_not_satisfiable 0 Γ (by simp [hvars_empty]) hunsat
    · obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.2 hvars_empty
      have hsub (b : Bool) :
          (CNF.restrict (fun u => if u = v then some b else none) Γ).vars ⊆ Γ.vars.erase v := by
        intro u hu
        refine Finset.mem_erase.2 ⟨?_, CNF.vars_restrict_subset _ _ hu⟩
        rintro rfl
        obtain ⟨E, hE, hvE⟩ := CNF.mem_vars.1 hu
        obtain ⟨c, hc⟩ := Clause.mem_vars.1 hvE
        obtain ⟨F, -, hns, rfl⟩ := CNF.mem_restrict.1 hE
        have hnone := Clause.mem_restrict_eq_none hns hc
        simp at hnone
      have hcard (b : Bool) :
          (CNF.restrict (fun u => if u = v then some b else none) Γ).vars.card ≤ k := by
        have h1 := Finset.card_le_card (hsub b)
        rw [Finset.card_erase_of_mem hv] at h1
        omega
      have hunsat' (b : Bool) :
          ¬ CNF.Satisfiable (CNF.restrict (fun u => if u = v then some b else none) Γ) :=
        fun hsat => hunsat (CNF.satisfiable_of_restrict_satisfiable hsat)
      obtain ⟨Δ₁, N₁, hd₁, he₁⟩ :=
        exists_resDerivNoWeak_empty_of_not_satisfiable k _ (hcard true) (hunsat' true)
      obtain ⟨Δ₂, N₂, hd₂, he₂⟩ :=
        exists_resDerivNoWeak_empty_of_not_satisfiable k _ (hcard false) (hunsat' false)
      obtain ⟨Θ₁, M₁, hΘ₁, hl₁⟩ := resDerivNoWeak_lift_single hd₁
      obtain ⟨Θ₂, M₂, hΘ₂, hl₂⟩ := resDerivNoWeak_lift_single hd₂
      obtain ⟨D₁, hD₁, hD₁sub⟩ := hl₁ Clause.empty he₁
      obtain ⟨D₂, hD₂, hD₂sub⟩ := hl₂ Clause.empty he₂
      rw [Clause.lits_empty] at hD₁sub hD₂sub
      rcases Finset.subset_singleton_iff.1 hD₁sub with h1 | h1
      · exact ⟨Θ₁, M₁, hΘ₁, Clause.eq_empty_iff.2 h1 ▸ hD₁⟩
      · rcases Finset.subset_singleton_iff.1 hD₂sub with h2 | h2
        · exact ⟨Θ₂, M₂, hΘ₂, Clause.eq_empty_iff.2 h2 ▸ hD₂⟩
        · have hΓsub : Γ ⊆ Θ₁ := hΘ₁.toResDeriv.subset
          have hΘ₂' : ResDerivNoWeak Θ₁ (Θ₂ ∪ Θ₁) M₂ := by
            have h1' := hΘ₂.mono_union Θ₁
            rwa [Finset.union_eq_right.2 hΓsub] at h1'
          have hcomb := hΘ₁.trans hΘ₂'
          have hD₁' : D₁ ∈ Θ₂ ∪ Θ₁ := Finset.mem_union_right _ hD₁
          have hD₂' : D₂ ∈ Θ₂ ∪ Θ₁ := Finset.mem_union_left _ hD₂
          have hstep : ResStepNoWeak (Θ₂ ∪ Θ₁) Clause.empty := by
            refine ⟨D₂, hD₂', D₁, hD₁', v, ?_, ?_, ?_⟩
            · simp [h2]
            · simp [h1]
            · simp [h1, h2]
          exact ⟨insert Clause.empty (Θ₂ ∪ Θ₁), _, hcomb.step hstep, Finset.mem_insert_self _ _⟩

/-- Completeness of resolution: every unsatisfiable CNF admits a resolution proof. -/
theorem exists_resProof_of_not_satisfiable {V : Type*} [DecidableEq V] {Γ : CNF V}
    (h : ¬ CNF.Satisfiable Γ) : ∃ N, ResProof Γ N := by
  obtain ⟨Θ, N, hder, hempty⟩ :=
    exists_resDerivNoWeak_empty_of_not_satisfiable Γ.vars.card Γ le_rfl h
  exact ⟨N, Θ, hder.toResDeriv, hempty⟩

/-- `sizeRes Γ < ⊤` iff `Γ` is unsatisfiable. -/
theorem sizeRes_lt_top_iff_not_satisfiable {V : Type*} [DecidableEq V] {Γ : CNF V} :
    sizeRes Γ < ⊤ ↔ ¬ CNF.Satisfiable Γ := by
  constructor
  · intro hlt hsat
    exact hlt.ne (sizeRes_eq_top_of_satisfiable hsat)
  · intro hunsat
    obtain ⟨N, hN⟩ := exists_resProof_of_not_satisfiable hunsat
    exact lt_of_le_of_lt (sizeRes_le_of_resProof hN) (ENat.natCast_lt_top N)

/-! ### Unit Propagation (Definition 16), Lemma 17, and Lemma 36 -/

/-- One step of unit propagation (Definition 16): unit resolution or weakening. -/
def UnitPropStep {V : Type*} [DecidableEq V] (Γ : CNF V) (C : Clause V) : Prop :=
  (∃ D ∈ Γ, ∃ l ∈ D.lits, Clause.unit (litNeg l) ∈ Γ ∧ C = D.erase l) ∨
    (∃ D ∈ Γ, IsWeakening C D)

theorem unitPropStep_iff {V : Type*} [DecidableEq V] {Γ : CNF V} {C : Clause V} :
    UnitPropStep Γ C ↔
      (∃ D ∈ Γ, ∃ l ∈ D.lits, Clause.unit (litNeg l) ∈ Γ ∧ C = D.erase l) ∨
        (∃ D ∈ Γ, IsWeakening C D) := Iff.rfl

/-- A unit propagation derivation of length `N` from `Γ` to `Δ` (Definition 16). -/
inductive UnitPropDeriv {V : Type*} [DecidableEq V] (Γ : CNF V) : CNF V → ℕ → Prop
  | refl : UnitPropDeriv Γ Γ 1
  | step {Δ : CNF V} {n : ℕ} {C : Clause V}
      (h : UnitPropDeriv Γ Δ n) (hstep : UnitPropStep Δ C) :
      UnitPropDeriv Γ (insert C Δ) (n + 1)

/-- `Γ ⊢₁ ⊥`: `Γ` has a unit propagation refutation (Definition 16). -/
def UPDerivesEmpty {V : Type*} [DecidableEq V] (Γ : CNF V) : Prop :=
  ∃ Δ N, UnitPropDeriv Γ Δ N ∧ Clause.empty ∈ Δ

theorem upDerivesEmpty_iff {V : Type*} [DecidableEq V] {Γ : CNF V} :
    UPDerivesEmpty Γ ↔ ∃ Δ N, UnitPropDeriv Γ Δ N ∧ Clause.empty ∈ Δ := Iff.rfl

/-- `Γ ∧ L̄`: adjoin the negated unit clauses of all literals in `L` (Section 2.3). -/
def addNegLitSet {V : Type*} [DecidableEq V] (Γ : CNF V) (L : LitSet V) : CNF V :=
  Γ ∪ L.image fun l => Clause.unit (litNeg l)

theorem addNegLitSet_eq {V : Type*} [DecidableEq V] (Γ : CNF V) (L : LitSet V) :
    addNegLitSet Γ L = Γ ∪ L.image fun l => Clause.unit (litNeg l) := by
  simp [addNegLitSet]

/-- `Γ ⊢₁ L`: `(Γ ∧ L̄) ⊢₁ ⊥` (Definition 16). -/
def UPDerivesLitSet {V : Type*} [DecidableEq V] (Γ : CNF V) (L : LitSet V) : Prop :=
  UPDerivesEmpty (addNegLitSet Γ L)

theorem upDerivesLitSet_iff {V : Type*} [DecidableEq V] {Γ : CNF V} {L : LitSet V} :
    UPDerivesLitSet Γ L ↔ UPDerivesEmpty (addNegLitSet Γ L) := Iff.rfl

/-- `Γ ⊢₁ Δ`: for all `D ∈ Δ`, `Γ ⊢₁ D` (Definition 16). -/
def UPDerivesCNF {V : Type*} [DecidableEq V] (Γ Δ : CNF V) : Prop :=
  ∀ D ∈ Δ, UPDerivesLitSet Γ D.lits

theorem UnitPropStep.mono {V : Type*} [DecidableEq V] {Γ Δ : CNF V} {C : Clause V}
    (hsub : Γ ⊆ Δ) (h : UnitPropStep Γ C) : UnitPropStep Δ C := by
  rcases h with ⟨D, hD, l, hl, hu, rfl⟩ | ⟨D, hD, hw⟩
  · exact Or.inl ⟨D, hsub hD, l, hl, hsub hu, rfl⟩
  · exact Or.inr ⟨D, hsub hD, hw⟩

theorem UnitPropStep.toResStep {V : Type*} [DecidableEq V] {Γ : CNF V} {C : Clause V}
    (h : UnitPropStep Γ C) : ResStep Γ C := by
  rcases h with ⟨D, hD, ⟨v, b⟩, hl, hu, rfl⟩ | ⟨D, hD, hw⟩
  · cases b
    · refine Or.inl ⟨Clause.unit (v, true), by simpa using hu, D, hD, v, by simp, hl, ?_⟩
      ext m; simp
    · refine Or.inl ⟨D, hD, Clause.unit (v, false), by simpa using hu, v, hl, by simp, ?_⟩
      ext m; simp
  · exact Or.inr ⟨D, hD, hw⟩

theorem UnitPropDeriv.toResDeriv {V : Type*} [DecidableEq V] {Γ Δ : CNF V} {N : ℕ}
    (h : UnitPropDeriv Γ Δ N) : ResDeriv Γ Δ N := by
  induction h with
  | refl => exact .refl
  | step _ hstep ih => exact ih.step hstep.toResStep

theorem UnitPropDeriv.mono_union {V : Type*} [DecidableEq V] {Γ Δ : CNF V} {N : ℕ}
    (h : UnitPropDeriv Γ Δ N) (Ψ : CNF V) : UnitPropDeriv (Γ ∪ Ψ) (Δ ∪ Ψ) N := by
  induction h with
  | refl => exact .refl
  | @step Θ _ C _ hstep ih =>
    rw [Finset.insert_union]
    exact ih.step (hstep.mono Finset.subset_union_left)

theorem upDerivesEmpty_mono {V : Type*} [DecidableEq V] {Γ Δ : CNF V} (hsub : Γ ⊆ Δ)
    (h : UPDerivesEmpty Γ) : UPDerivesEmpty Δ := by
  obtain ⟨Θ, N, hΘ, hempty⟩ := h
  have h1 := hΘ.mono_union Δ
  rw [Finset.union_eq_right.2 hsub] at h1
  exact ⟨Θ ∪ Δ, N, h1, Finset.mem_union_left _ hempty⟩

theorem upDerivesLitSet_mono {V : Type*} [DecidableEq V] {Γ Δ : CNF V} {L₁ L₂ : LitSet V}
    (hΓ : Γ ⊆ Δ) (hL : L₁ ⊆ L₂) (h : UPDerivesLitSet Γ L₁) : UPDerivesLitSet Δ L₂ :=
  upDerivesEmpty_mono
    (Finset.union_subset_union hΓ (Finset.image_subset_image hL)) h

/-- Tautological literal sets are derived by unit propagation from any CNF. -/
theorem upDerivesLitSet_of_isTautological {V : Type*} [DecidableEq V] (Γ : CNF V)
    {L : LitSet V} (ht : IsTautological L) : UPDerivesLitSet Γ L := by
  obtain ⟨l, hl, hnl⟩ := ht
  let Δ := addNegLitSet Γ L
  have hu1 : Clause.unit (litNeg l) ∈ Δ :=
    Finset.mem_union_right _ (Finset.mem_image.2 ⟨l, hl, rfl⟩)
  have hu2 : Clause.unit l ∈ Δ :=
    Finset.mem_union_right _ (Finset.mem_image.2 ⟨litNeg l, hnl, by simp⟩)
  have hstep : UnitPropStep Δ Clause.empty := by
    refine Or.inl ⟨Clause.unit l, hu2, l, by simp, hu1, ?_⟩
    ext m; simp
  exact ⟨insert Clause.empty Δ, 2, (UnitPropDeriv.refl (Γ := Δ)).step hstep,
    Finset.mem_insert_self _ _⟩

/-- Any clause `D ∈ Γ` (or subsumed by `D ∈ Γ`) is derived from `Γ` by unit propagation. -/
theorem upDerivesLitSet_of_mem_subset {V : Type*} [DecidableEq V] {Γ : CNF V} {D : Clause V}
    {L : LitSet V} (hD : D ∈ Γ) (hDL : D.lits ⊆ L) : UPDerivesLitSet Γ L := by
  have haux : ∀ n (S : Finset (Literal V)) (hS : S ⊆ D.lits), (D.lits \ S).card ≤ n →
      ∃ Θ N, UnitPropDeriv (addNegLitSet Γ L) Θ N ∧ D.subclause S hS ∈ Θ := by
    intro n
    induction n with
    | zero =>
      intro S hS hcard
      have hsdiff : D.lits \ S = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hcard)
      have hEq : S = D.lits := Finset.Subset.antisymm hS (Finset.sdiff_eq_empty_iff_subset.1 hsdiff)
      refine ⟨addNegLitSet Γ L, 1, .refl, ?_⟩
      have hC : D.subclause S hS = D := Clause.ext (by simp [hEq])
      rw [hC]
      exact Finset.mem_union_left _ hD
    | succ k ih =>
      intro S hS hcard
      by_cases hfull : D.lits \ S = ∅
      · exact ih S hS (by simp [hfull])
      · obtain ⟨l, hl⟩ := Finset.nonempty_iff_ne_empty.2 hfull
        obtain ⟨hlD, hlS⟩ := Finset.mem_sdiff.1 hl
        have hS' : insert l S ⊆ D.lits := Finset.insert_subset_iff.2 ⟨hlD, hS⟩
        have hcard' : (D.lits \ insert l S).card ≤ k := by
          have heq : D.lits \ insert l S = (D.lits \ S).erase l := by
            ext m
            simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
            tauto
          rw [heq, Finset.card_erase_of_mem hl]
          omega
        obtain ⟨Θ, N, hder, hmem⟩ := ih (insert l S) hS' hcard'
        have hu : Clause.unit (litNeg l) ∈ Θ :=
          hder.toResDeriv.subset (Finset.mem_union_right _ (Finset.mem_image.2 ⟨l, hDL hlD, rfl⟩))
        have herase : (D.subclause (insert l S) hS').erase l = D.subclause S hS := by
          ext m
          simp only [Clause.lits_erase, Clause.lits_subclause, Finset.mem_erase, Finset.mem_insert]
          constructor
          · rintro ⟨hne, rfl | hm⟩
            · exact absurd rfl hne
            · exact hm
          · intro hm
            exact ⟨fun h => hlS (h ▸ hm), Or.inr hm⟩
        have hstep : UnitPropStep Θ (D.subclause S hS) :=
          Or.inl ⟨D.subclause (insert l S) hS', hmem, l, by simp, hu, herase.symm⟩
        exact ⟨insert _ Θ, N + 1, hder.step hstep, Finset.mem_insert_self _ _⟩
  obtain ⟨Θ, N, hder, hempty⟩ := haux (D.lits \ ∅).card ∅ (Finset.empty_subset _) le_rfl
  exact ⟨Θ, N, hder, (Clause.ext (by simp) : D.subclause ∅ _ = Clause.empty) ▸ hempty⟩

/-- Soundness of unit propagation: `Γ ⊢₁ L` implies `Γ ⊨ L` (Section 2.3). -/
theorem entailsLitSet_of_upDerivesLitSet {V : Type*} [DecidableEq V] {Γ : CNF V} {L : LitSet V}
    (h : UPDerivesLitSet Γ L) : CNF.EntailsLitSet Γ L := by
  rw [CNF.entailsLitSet_iff]
  intro σ hσ
  by_contra hns
  obtain ⟨Δ, N, hder, hempty⟩ := h
  apply ResProof.not_satisfiable ⟨Δ, hder.toResDeriv, hempty⟩
  refine CNF.satisfiable_iff.2 ⟨σ, totalSatisfiesCNF_iff.2 fun C hC => ?_⟩
  rcases Finset.mem_union.1 hC with hC | hC
  · exact totalSatisfiesCNF_iff.1 hσ C hC
  · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hC
    rw [totalSatisfiesClause_iff]
    refine ⟨litNeg l, by simp, ?_⟩
    have hneq : σ l.1 ≠ l.2 := fun heq => hns (totalSatisfiesLitSet_iff.2 ⟨l, hl, heq⟩)
    simp only [litNeg_fst, litNeg_snd]
    cases h1 : σ l.1 <;> cases h2 : l.2 <;> simp_all

theorem entailsCNF_of_upDerivesCNF {V : Type*} [DecidableEq V] {Γ Δ : CNF V}
    (h : UPDerivesCNF Γ Δ) : CNF.EntailsCNF Γ Δ :=
  CNF.entailsCNF_iff.2 fun D hD => entailsLitSet_of_upDerivesLitSet (h D hD)

/-- Restricting a unit propagation derivation by a partial assignment preserves unit propagation. -/
theorem UnitPropDeriv.restrict {V : Type*} [DecidableEq V] {Γ Δ : CNF V} {N : ℕ}
    (h : UnitPropDeriv Γ Δ N) (α : PartialAssign V) :
    ∃ Θ M, UnitPropDeriv (CNF.restrict α Γ) Θ M ∧
      (Clause.empty ∈ Θ ∨ CNF.restrict α Δ ⊆ Θ) := by
  induction h with
  | refl => exact ⟨CNF.restrict α Γ, 1, .refl, Or.inr Finset.Subset.rfl⟩
  | @step Δ' _ C _ hstep ih =>
    obtain ⟨Θ, M, hder, hempty | hsub⟩ := ih
    · exact ⟨Θ, M, hder, Or.inl hempty⟩
    · by_cases hsat : α.SatisfiesClause C
      · rw [CNF.restrict_insert_of_satisfies hsat]
        exact ⟨Θ, M, hder, Or.inr hsub⟩
      · rw [CNF.restrict_insert_of_not_satisfies hsat]
        rcases hstep with ⟨D, hD, l, hlD, hu, rfl⟩ | ⟨D, hD, hw⟩
        · cases hαl : α l.1 with
          | none =>
            have hnsD : ¬ α.SatisfiesClause D := by
              rw [PartialAssign.satisfiesClause_iff]
              rintro ⟨m, hm, hms⟩
              by_cases hml : m = l
              · subst hml; rw [PartialAssign.satisfiesLit_iff] at hms; simp [hαl] at hms
              · exact hsat (PartialAssign.satisfiesClause_iff.2
                  ⟨m, by simpa [Finset.mem_erase] using And.intro hml hm, hms⟩)
            have hnsu : ¬ α.SatisfiesClause (Clause.unit (litNeg l)) := by
              rw [PartialAssign.satisfiesClause_iff]
              rintro ⟨m, hm, hms⟩
              rw [Clause.lits_unit, Finset.mem_singleton] at hm
              subst hm
              rw [PartialAssign.satisfiesLit_iff] at hms
              simp [hαl] at hms
            have hD' : D.restrict α ∈ Θ := hsub (CNF.mem_restrict.2 ⟨D, hD, hnsD, rfl⟩)
            have hu' : Clause.unit (litNeg l) ∈ Θ := by
              have hEq : (Clause.unit (litNeg l)).restrict α = Clause.unit (litNeg l) := by
                ext m
                simp only [Clause.lits_restrict, Clause.lits_unit, LitSet.mem_restrict,
                  Finset.mem_singleton]
                constructor
                · exact And.left
                · rintro rfl; exact ⟨rfl, by rw [PartialAssign.falsifiesLit_iff]; simp [hαl]⟩
              exact hEq ▸ hsub (CNF.mem_restrict.2 ⟨Clause.unit (litNeg l), hu, hnsu, rfl⟩)
            have hl' : l ∈ (D.restrict α).lits :=
              Clause.mem_restrict.2 ⟨hlD, by rw [PartialAssign.falsifiesLit_iff]; simp [hαl]⟩
            have hEq : (D.erase l).restrict α = (D.restrict α).erase l := by
              ext m
              simp only [Clause.lits_restrict, Clause.lits_erase, LitSet.mem_restrict,
                Finset.mem_erase]
              tauto
            have hstep' : UnitPropStep Θ ((D.erase l).restrict α) :=
              Or.inl ⟨D.restrict α, hD', l, hl', hu', hEq⟩
            exact ⟨insert ((D.erase l).restrict α) Θ, M + 1, hder.step hstep',
              Or.inr (Finset.insert_subset_insert _ hsub)⟩
          | some b =>
            by_cases hb : b = l.2
            · have hnsu : ¬ α.SatisfiesClause (Clause.unit (litNeg l)) := by
                rw [PartialAssign.satisfiesClause_iff]
                rintro ⟨m, hm, hms⟩
                rw [Clause.lits_unit, Finset.mem_singleton] at hm
                subst hm
                rw [PartialAssign.satisfiesLit_iff] at hms
                simp only [litNeg_fst, litNeg_snd, hαl, Option.some.injEq] at hms
                cases b <;> cases h2 : l.2 <;> simp [h2] at hb hms
              have hu_empty : (Clause.unit (litNeg l)).restrict α = Clause.empty := by
                ext m
                simp only [Clause.lits_restrict, Clause.lits_unit, Clause.lits_empty,
                  LitSet.mem_restrict, Finset.mem_singleton, Finset.notMem_empty, iff_false,
                  not_and, not_not]
                rintro rfl
                rw [PartialAssign.falsifiesLit_iff]
                simp [hαl, hb]
              have hempty : Clause.empty ∈ Θ :=
                hu_empty ▸ hsub (CNF.mem_restrict.2 ⟨Clause.unit (litNeg l), hu, hnsu, rfl⟩)
              exact ⟨Θ, M, hder, Or.inl hempty⟩
            · have hnb : b = !l.2 := by
                rcases l with ⟨v, c⟩
                cases b <;> cases c <;> simp at hb ⊢
              have hnsD : ¬ α.SatisfiesClause D := by
                rw [PartialAssign.satisfiesClause_iff]
                rintro ⟨m, hm, hms⟩
                by_cases hml : m = l
                · subst hml
                  rw [PartialAssign.satisfiesLit_iff] at hms
                  simp only [hαl, Option.some.injEq] at hms
                  exact hb hms
                · exact hsat (PartialAssign.satisfiesClause_iff.2
                    ⟨m, by simpa [Finset.mem_erase] using And.intro hml hm, hms⟩)
              have hEq : (D.erase l).restrict α = D.restrict α := by
                ext m
                simp only [Clause.lits_restrict, Clause.lits_erase, LitSet.mem_restrict,
                  Finset.mem_erase]
                constructor
                · rintro ⟨⟨_, hm⟩, hnf⟩; exact ⟨hm, hnf⟩
                · rintro ⟨hm, hnf⟩
                  refine ⟨⟨?_, hm⟩, hnf⟩
                  rintro rfl
                  exact hnf (PartialAssign.falsifiesLit_iff.2 (by simp [hαl, hnb]))
              have hmem : (D.erase l).restrict α ∈ Θ :=
                hEq ▸ hsub (CNF.mem_restrict.2 ⟨D, hD, hnsD, rfl⟩)
              exact ⟨Θ, M, hder, Or.inr (Finset.insert_subset_iff.2 ⟨hmem, hsub⟩)⟩
        · have hnsD : ¬ α.SatisfiesClause D := by
            rw [PartialAssign.satisfiesClause_iff]
            rintro ⟨m, hm, hms⟩
            exact hsat (PartialAssign.satisfiesClause_iff.2 ⟨m, hw hm, hms⟩)
          have hD' : D.restrict α ∈ Θ := hsub (CNF.mem_restrict.2 ⟨D, hD, hnsD, rfl⟩)
          have hw' : IsWeakening (C.restrict α) (D.restrict α) := by
            intro m hm
            obtain ⟨hmD, hnf⟩ := Clause.mem_restrict.1 hm
            exact Clause.mem_restrict.2 ⟨hw hmD, hnf⟩
          exact ⟨insert (C.restrict α) Θ, M + 1, hder.step (Or.inr ⟨D.restrict α, hD', hw'⟩),
            Or.inr (Finset.insert_subset_insert _ hsub)⟩

theorem upDerivesEmpty_restrict {V : Type*} [DecidableEq V] {Γ : CNF V} {α : PartialAssign V}
    (h : UPDerivesEmpty Γ) : UPDerivesEmpty (CNF.restrict α Γ) := by
  obtain ⟨Δ, N, hder, hempty⟩ := h
  obtain ⟨Θ, M, hder', he | hsub⟩ := hder.restrict α
  · exact ⟨Θ, M, hder', he⟩
  · exact ⟨Θ, M, hder', hsub (CNF.mem_restrict.2
      ⟨Clause.empty, hempty, α.not_satisfiesClause_empty, Clause.restrict_empty α⟩)⟩

theorem addNegLitSet_restrict {V : Type*} [DecidableEq V] (Γ : CNF V) {L : LitSet V}
    {α : PartialAssign V} (hns : ¬ α.SatisfiesLitSet L) :
    CNF.restrict α (addNegLitSet Γ L) =
      addNegLitSet (CNF.restrict α Γ) (LitSet.restrict α L) := by
  rw [addNegLitSet, addNegLitSet, CNF.restrict_union]
  congr 1
  ext C
  simp only [CNF.mem_restrict, Finset.mem_image, LitSet.mem_restrict]
  constructor
  · rintro ⟨D, ⟨l, hl, rfl⟩, hnsD, rfl⟩
    have hnf : ¬ α.FalsifiesLit l := fun hfl =>
      hnsD (PartialAssign.satisfiesClause_iff.2
        ⟨litNeg l, by simp, PartialAssign.satisfiesLit_litNeg.2 hfl⟩)
    refine ⟨l, ⟨hl, hnf⟩, ?_⟩
    ext m
    simp only [Clause.lits_restrict, Clause.lits_unit, LitSet.mem_restrict, Finset.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨rfl, fun hfl => hns (PartialAssign.satisfiesLitSet_iff.2
        ⟨l, hl, PartialAssign.falsifiesLit_litNeg.1 hfl⟩)⟩
    · exact And.left
  · rintro ⟨l, ⟨hl, hnf⟩, rfl⟩
    refine ⟨Clause.unit (litNeg l), ⟨l, hl, rfl⟩, ?_, ?_⟩
    · rw [PartialAssign.satisfiesClause_iff]
      rintro ⟨m, hm, hms⟩
      rw [Clause.lits_unit, Finset.mem_singleton] at hm
      subst hm
      exact hnf (PartialAssign.satisfiesLit_litNeg.1 hms)
    · ext m
      simp only [Clause.lits_restrict, Clause.lits_unit, LitSet.mem_restrict, Finset.mem_singleton]
      constructor
      · exact And.left
      · rintro rfl
        exact ⟨rfl, fun hfl => hns (PartialAssign.satisfiesLitSet_iff.2
          ⟨l, hl, PartialAssign.falsifiesLit_litNeg.1 hfl⟩)⟩

/-- **Lemma 17**: For every CNF `Γ`, literal set `L`, and partial assignment `α` with `α ⊭ L`,
if `Γ ⊢₁ L` then `Γ|_α ⊢₁ L|_α`. -/
theorem upDerivesLitSet_restrict {V : Type*} [DecidableEq V] {Γ : CNF V} {L : LitSet V}
    {α : PartialAssign V} (hns : ¬ α.SatisfiesLitSet L) (h : UPDerivesLitSet Γ L) :
    UPDerivesLitSet (CNF.restrict α Γ) (LitSet.restrict α L) := by
  unfold UPDerivesLitSet at h ⊢
  rw [← addNegLitSet_restrict Γ hns]
  exact upDerivesEmpty_restrict h

/-- A unit-propagation refutable CNF must contain an empty or unit clause. -/
theorem exists_card_le_one_of_upDerivesEmpty {V : Type*} [DecidableEq V] {Γ : CNF V}
    (h : UPDerivesEmpty Γ) : ∃ D ∈ Γ, D.lits.card ≤ 1 := by
  by_contra hno
  push Not at hno
  obtain ⟨Δ, N, hder, hempty⟩ := h
  have hge : ∀ C ∈ Δ, 2 ≤ C.lits.card := by
    clear hempty
    induction hder with
    | refl => exact fun C hC => hno C hC
    | @step Δ' _ C _ hstep ih =>
      intro E hE
      rcases Finset.mem_insert.1 hE with rfl | hE
      · rcases hstep with ⟨D, _, l, _, hu, _⟩ | ⟨D, hD, hw⟩
        · have := ih _ hu
          simp at this
        · exact (ih D hD).trans (Finset.card_le_card hw)
      · exact ih E hE
  have := hge Clause.empty hempty
  simp at this

/-- Recursive trail-based resolution derivation of a clause `C` from `Γ` when `Γ ⊢₁ C`. -/
private theorem exists_resDeriv_of_up_trail {V : Type*} [DecidableEq V] :
    ∀ (k : ℕ) (Γ : CNF V) (C : Clause V) (T : LitSet V),
      (∀ l ∈ T, l ∉ C.lits ∧ litNeg l ∉ C.lits) →
      (∀ l ∈ T, l.1 ∈ Γ.vars) →
      ¬ IsTautological T →
      (Γ.vars \ (C.vars ∪ T.vars)).card ≤ k →
      UPDerivesEmpty (addNegLitSet Γ (C.lits ∪ T.neg)) →
      ∃ Δ N, ResDeriv Γ Δ N ∧
        (∃ R ∈ Δ, C.lits ⊆ R.lits ∧ R.lits ⊆ C.lits ∪ T.neg) ∧
        (∀ E ∈ Δ, E ∈ Γ ∨ C.lits ⊆ E.lits) ∧
        N ≤ k + 2 ∧ (C.lits = ∅ → N ≤ k + 1) := by
  intro k
  induction k with
  | zero =>
    intro Γ C T hTdisj hTvars hTnt hcard hup
    let β : PartialAssign V := fun v =>
      if (v, true) ∈ C.lits then some false
      else if (v, false) ∈ C.lits then some true
      else if (v, true) ∈ T then some true
      else if (v, false) ∈ T then some false
      else none
    have hβ_falsifies_C : ∀ l ∈ C.lits, β.FalsifiesLit l := by
      rintro ⟨v, b⟩ hl
      rw [PartialAssign.falsifiesLit_iff]
      simp only [β]
      cases b
      · have hnt : (v, true) ∉ C.lits := fun h => C.nontaut ⟨(v, false), hl, h⟩
        simp [hnt, hl]
      · simp [hl]
    have hβ_satisfies_T : ∀ l ∈ T, β.SatisfiesLit l := by
      rintro ⟨v, b⟩ hl
      have h1 := (hTdisj (v, b) hl).1
      have h2 := (hTdisj (v, b) hl).2
      rw [PartialAssign.satisfiesLit_iff]
      simp only [β]
      cases b
      · have hnt : (v, true) ∉ T := fun h => hTnt ⟨(v, false), hl, h⟩
        simp only [litNeg_mk, Bool.not_false] at h2
        simp [h2, h1, hnt, hl]
      · simp only [litNeg_mk, Bool.not_true] at h2
        simp [h1, h2, hl]
    have hβ_all : ∀ v ∈ Γ.vars, β v ≠ none := by
      intro v hv
      have hmem : v ∈ C.vars ∪ T.vars := by
        have hsdiff : Γ.vars \ (C.vars ∪ T.vars) = ∅ :=
          Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hcard)
        exact Finset.sdiff_eq_empty_iff_subset.1 hsdiff hv
      rcases Finset.mem_union.1 hmem with hC | hT
      · obtain ⟨b, hb⟩ := Clause.mem_vars.1 hC
        have hf := PartialAssign.falsifiesLit_iff.1 (hβ_falsifies_C (v, b) hb)
        simp [hf]
      · obtain ⟨b, hb⟩ := LitSet.mem_vars.1 hT
        have hs := PartialAssign.satisfiesLit_iff.1 (hβ_satisfies_T (v, b) hb)
        simp [hs]
    have hup_res : UPDerivesEmpty (CNF.restrict β (addNegLitSet Γ (C.lits ∪ T.neg))) :=
      upDerivesEmpty_restrict hup
    obtain ⟨E, hE, _⟩ := exists_card_le_one_of_upDerivesEmpty hup_res
    obtain ⟨D, hD, hnsD, rfl⟩ := CNF.mem_restrict.1 hE
    have hD_in_Γ : D ∈ Γ := by
      rcases Finset.mem_union.1 hD with h1 | h2
      · exact h1
      · exfalso
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 h2
        apply hnsD
        refine PartialAssign.satisfiesClause_iff.2 ⟨litNeg l, by simp, ?_⟩
        rcases Finset.mem_union.1 hl with hC | hT
        · exact PartialAssign.satisfiesLit_litNeg.2 (hβ_falsifies_C l hC)
        · exact hβ_satisfies_T (litNeg l) (LitSet.mem_neg.1 hT)
    have hD_empty : (D.restrict β).lits = ∅ := by
      ext l
      simp only [Clause.lits_restrict, LitSet.mem_restrict, Finset.notMem_empty, iff_false]
      rintro ⟨hlD, hnf⟩
      have hv : l.1 ∈ Γ.vars := CNF.mem_vars.2 ⟨D, hD_in_Γ, Clause.mem_vars.2 ⟨l.2, hlD⟩⟩
      cases hβl : β l.1 with
      | none => exact hβ_all l.1 hv hβl
      | some b =>
        by_cases hb : b = l.2
        · exact hnsD (PartialAssign.satisfiesClause_iff.2
            ⟨l, hlD, PartialAssign.satisfiesLit_iff.2 (by simp [hβl, hb])⟩)
        · apply hnf
          rw [PartialAssign.falsifiesLit_iff, hβl]
          cases b <;> cases h2 : l.2 <;> simp_all
    have hD_sub : D.lits ⊆ C.lits ∪ T.neg := by
      intro l hlD
      have hfl : β.FalsifiesLit l := by
        by_contra hnf
        have hmem : l ∈ (D.restrict β).lits := Clause.mem_restrict.2 ⟨hlD, hnf⟩
        rw [hD_empty] at hmem
        exact Finset.notMem_empty l hmem
      obtain ⟨v, b⟩ := l
      rw [PartialAssign.falsifiesLit_iff] at hfl
      simp only [β] at hfl
      split_ifs at hfl with h1 h2 h3 h4
      · cases b
        · simp at hfl
        · exact Finset.mem_union_left _ h1
      · cases b
        · exact Finset.mem_union_left _ h2
        · simp at hfl
      · cases b
        · exact Finset.mem_union_right _ (LitSet.mem_neg.2 (by simpa using h3))
        · simp at hfl
      · cases b
        · simp at hfl
        · exact Finset.mem_union_right _ (LitSet.mem_neg.2 (by simpa using h4))
    have hnt_CD : ¬ IsTautological (C.lits ∪ D.lits) := by
      have hnt_CT : ¬ IsTautological (C.lits ∪ T.neg) := by
        rw [isTautological_union_of_nontaut C.nontaut]
        · rintro ⟨l, hlC, hlT⟩
          have hlT' : l ∈ T := by simpa [litNeg_litNeg] using LitSet.mem_neg.1 hlT
          exact (hTdisj l hlT').1 hlC
        · rintro ⟨l, h1, h2⟩
          exact hTnt ⟨litNeg l, LitSet.mem_neg.1 h1, by simpa using LitSet.mem_neg.1 h2⟩
      exact not_isTautological_subset (Finset.union_subset Finset.subset_union_left hD_sub) hnt_CT
    by_cases hCD : C.lits ⊆ D.lits
    · exact ⟨Γ, 1, .refl, ⟨D, hD_in_Γ, hCD, hD_sub⟩, fun E hE => Or.inl hE, by omega,
        fun _ => by omega⟩
    · let R : Clause V := C.disj D hnt_CD
      have hstep : ResStep Γ R := Or.inr ⟨D, hD_in_Γ, by simp [IsWeakening, R]⟩
      refine ⟨insert R Γ, 2, (ResDeriv.refl (Γ := Γ)).step hstep,
        ⟨R, Finset.mem_insert_self _ _, by simp [R],
          by simpa [R] using Finset.union_subset Finset.subset_union_left hD_sub⟩,
        fun E hE => (Finset.mem_insert.1 hE).elim (fun h => Or.inr (by simp [h, R])) Or.inl,
        by omega, fun hCe => absurd (hCe ▸ Finset.empty_subset _) hCD⟩
  | succ k ih =>
    intro Γ C T hTdisj hTvars hTnt hcard hup
    let β : PartialAssign V := fun v =>
      if (v, true) ∈ C.lits then some false
      else if (v, false) ∈ C.lits then some true
      else if (v, true) ∈ T then some true
      else if (v, false) ∈ T then some false
      else none
    have hβ_falsifies_C : ∀ l ∈ C.lits, β.FalsifiesLit l := by
      rintro ⟨v, b⟩ hl
      rw [PartialAssign.falsifiesLit_iff]
      simp only [β]
      cases b
      · have hnt : (v, true) ∉ C.lits := fun h => C.nontaut ⟨(v, false), hl, h⟩
        simp [hnt, hl]
      · simp [hl]
    have hβ_satisfies_T : ∀ l ∈ T, β.SatisfiesLit l := by
      rintro ⟨v, b⟩ hl
      have h1 := (hTdisj (v, b) hl).1
      have h2 := (hTdisj (v, b) hl).2
      rw [PartialAssign.satisfiesLit_iff]
      simp only [β]
      cases b
      · have hnt : (v, true) ∉ T := fun h => hTnt ⟨(v, false), hl, h⟩
        simp only [litNeg_mk, Bool.not_false] at h2
        simp [h2, h1, hnt, hl]
      · simp only [litNeg_mk, Bool.not_true] at h2
        simp [h1, h2, hl]
    have hβ_mem_of_falsifies : ∀ l, β.FalsifiesLit l → l ∈ C.lits ∪ T.neg := by
      rintro ⟨v, b⟩ hfl
      rw [PartialAssign.falsifiesLit_iff] at hfl
      simp only [β] at hfl
      split_ifs at hfl with h1 h2 h3 h4
      · cases b
        · simp at hfl
        · exact Finset.mem_union_left _ h1
      · cases b
        · exact Finset.mem_union_left _ h2
        · simp at hfl
      · cases b
        · exact Finset.mem_union_right _ (LitSet.mem_neg.2 (by simpa using h3))
        · simp at hfl
      · cases b
        · simp at hfl
        · exact Finset.mem_union_right _ (LitSet.mem_neg.2 (by simpa using h4))
    have hup_res : UPDerivesEmpty (CNF.restrict β (addNegLitSet Γ (C.lits ∪ T.neg))) :=
      upDerivesEmpty_restrict hup
    obtain ⟨E, hE, hEcard⟩ := exists_card_le_one_of_upDerivesEmpty hup_res
    obtain ⟨D, hD, hnsD, rfl⟩ := CNF.mem_restrict.1 hE
    have hD_in_Γ : D ∈ Γ := by
      rcases Finset.mem_union.1 hD with h1 | h2
      · exact h1
      · exfalso
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 h2
        apply hnsD
        refine PartialAssign.satisfiesClause_iff.2 ⟨litNeg l, by simp, ?_⟩
        rcases Finset.mem_union.1 hl with hC | hT
        · exact PartialAssign.satisfiesLit_litNeg.2 (hβ_falsifies_C l hC)
        · exact hβ_satisfies_T (litNeg l) (LitSet.mem_neg.1 hT)
    have hnt_CT : ¬ IsTautological (C.lits ∪ T.neg) := by
      rw [isTautological_union_of_nontaut C.nontaut]
      · rintro ⟨l, hlC, hlT⟩
        have hlT' : l ∈ T := by simpa [litNeg_litNeg] using LitSet.mem_neg.1 hlT
        exact (hTdisj l hlT').1 hlC
      · rintro ⟨l, h1, h2⟩
        exact hTnt ⟨litNeg l, LitSet.mem_neg.1 h1, by simpa using LitSet.mem_neg.1 h2⟩
    by_cases hDne : (D.restrict β).lits.Nonempty
    · obtain ⟨q, hq_mem⟩ := hDne
      have hDq_eq : (D.restrict β).lits = {q} := by
        ext m
        simp only [Finset.mem_singleton]
        exact ⟨fun hm => Finset.card_le_one.1 hEcard m hm q hq_mem, fun hm => hm ▸ hq_mem⟩
      have hqD : q ∈ D.lits := (Clause.mem_restrict.1 hq_mem).1
      have hq_none : β q.1 = none := Clause.mem_restrict_eq_none hnsD hq_mem
      have hq_not_C : q ∉ C.lits ∧ litNeg q ∉ C.lits := by
        constructor
        · intro h
          have hf := PartialAssign.falsifiesLit_iff.1 (hβ_falsifies_C q h)
          simp [hq_none] at hf
        · intro h
          have hf := PartialAssign.falsifiesLit_iff.1 (hβ_falsifies_C (litNeg q) h)
          simp [hq_none] at hf
      have hq_not_T : q ∉ T ∧ litNeg q ∉ T := by
        constructor
        · intro h
          have hs := PartialAssign.satisfiesLit_iff.1 (hβ_satisfies_T q h)
          simp [hq_none] at hs
        · intro h
          have hs := PartialAssign.satisfiesLit_iff.1 (hβ_satisfies_T (litNeg q) h)
          simp [hq_none] at hs
      have hq_in_Γ : q.1 ∈ Γ.vars :=
        CNF.mem_vars.2 ⟨D, hD_in_Γ, Clause.mem_vars.2 ⟨q.2, hqD⟩⟩
      have hD_other : ∀ m ∈ D.lits, m ≠ q → m ∈ C.lits ∪ T.neg := by
        intro m hm hne
        have hfl : β.FalsifiesLit m := by
          by_contra hnf
          have hm' : m ∈ (D.restrict β).lits := Clause.mem_restrict.2 ⟨hm, hnf⟩
          rw [hDq_eq, Finset.mem_singleton] at hm'
          exact hne hm'
        exact hβ_mem_of_falsifies m hfl
      have hT'_disj : ∀ l ∈ insert q T, l ∉ C.lits ∧ litNeg l ∉ C.lits := by
        intro l hl
        rcases Finset.mem_insert.1 hl with rfl | hl
        · exact hq_not_C
        · exact hTdisj l hl
      have hT'_vars : ∀ l ∈ insert q T, l.1 ∈ Γ.vars := by
        intro l hl
        rcases Finset.mem_insert.1 hl with rfl | hl
        · exact hq_in_Γ
        · exact hTvars l hl
      have hT'_nt : ¬ IsTautological (insert q T) := by
        rintro ⟨l, h1, h2⟩
        rcases Finset.mem_insert.1 h1 with rfl | h1 <;> rcases Finset.mem_insert.1 h2 with h2 | h2
        · exact litNeg_ne_self _ h2
        · exact hq_not_T.2 h2
        · exact hq_not_T.2 (by simpa [litNeg_eq_iff.1 h2] using h1)
        · exact hTnt ⟨l, h1, h2⟩
      have hcard' : (Γ.vars \ (C.vars ∪ (insert q T).vars)).card ≤ k := by
        have hq_in_sdiff : q.1 ∈ Γ.vars \ (C.vars ∪ T.vars) := by
          refine Finset.mem_sdiff.2 ⟨hq_in_Γ, ?_⟩
          intro hm
          rcases Finset.mem_union.1 hm with hC | hT
          · obtain ⟨b, hb⟩ := Clause.mem_vars.1 hC
            have hf := PartialAssign.falsifiesLit_iff.1 (hβ_falsifies_C (q.1, b) hb)
            simp [hq_none] at hf
          · obtain ⟨b, hb⟩ := LitSet.mem_vars.1 hT
            have hs := PartialAssign.satisfiesLit_iff.1 (hβ_satisfies_T (q.1, b) hb)
            simp [hq_none] at hs
        have hsub' : Γ.vars \ (C.vars ∪ (insert q T).vars) ⊆
            (Γ.vars \ (C.vars ∪ T.vars)).erase q.1 := by
          intro u hu
          obtain ⟨huΓ, huCT⟩ := Finset.mem_sdiff.1 hu
          refine Finset.mem_erase.2 ⟨?_, Finset.mem_sdiff.2 ⟨huΓ, ?_⟩⟩
          · rintro rfl
            exact huCT (Finset.mem_union_right _
              (LitSet.mem_vars.2 ⟨q.2, Finset.mem_insert_self _ _⟩))
          · intro h
            apply huCT
            rcases Finset.mem_union.1 h with hC | hT
            · exact Finset.mem_union_left _ hC
            · exact Finset.mem_union_right _ (LitSet.vars_mono (Finset.subset_insert _ _) hT)
        have hle := Finset.card_le_card hsub'
        rw [Finset.card_erase_of_mem hq_in_sdiff] at hle
        omega
      have hup' : UPDerivesEmpty (addNegLitSet Γ (C.lits ∪ (insert q T).neg)) := by
        refine upDerivesEmpty_mono ?_ hup
        exact Finset.union_subset_union Finset.Subset.rfl
          (Finset.image_subset_image (Finset.union_subset_union Finset.Subset.rfl
            (LitSet.neg_mono (Finset.subset_insert _ _))))
      obtain ⟨Δ, N, hder, ⟨R, hR, hCR, hRsub⟩, hΔsub, hNle, hNempty⟩ :=
        ih Γ C (insert q T) hT'_disj hT'_vars hT'_nt hcard' hup'
      by_cases hnqR : litNeg q ∈ R.lits
      · have hres_sub : R.lits.erase (litNeg q) ∪ D.lits.erase q ⊆ C.lits ∪ T.neg := by
          intro m hm
          rcases Finset.mem_union.1 hm with h1 | h2
          · obtain ⟨hne, hmR⟩ := Finset.mem_erase.1 h1
            rcases Finset.mem_union.1 (hRsub hmR) with hC | hT'
            · exact Finset.mem_union_left _ hC
            · have hmT' := LitSet.mem_neg.1 hT'
              rcases Finset.mem_insert.1 hmT' with hmq | hmT
              · exact absurd (litNeg_eq_iff.1 hmq) hne
              · exact Finset.mem_union_right _ (LitSet.mem_neg.2 hmT)
          · obtain ⟨hne, hmD⟩ := Finset.mem_erase.1 h2
            exact hD_other m hmD hne
        let R' : Clause V := ⟨_, not_isTautological_subset hres_sub hnt_CT⟩
        have hstep : ResStep Δ R' := by
          have hDΔ : D ∈ Δ := hder.subset hD_in_Γ
          obtain ⟨v, b⟩ := q
          cases b
          · refine Or.inl ⟨R, hR, D, hDΔ, v, by simpa using hnqR, hqD, ?_⟩
            ext m
            simp only [R', Finset.mem_union, Finset.mem_erase, litNeg_mk, Bool.not_false]
          · refine Or.inl ⟨D, hDΔ, R, hR, v, hqD, by simpa using hnqR, ?_⟩
            ext m
            simp only [R', Finset.mem_union, Finset.mem_erase, litNeg_mk, Bool.not_true]
            exact or_comm
        have hCR' : C.lits ⊆ R'.lits := by
          intro m hmC
          refine Finset.mem_union_left _ (Finset.mem_erase.2 ⟨?_, hCR hmC⟩)
          rintro rfl
          exact hq_not_C.2 hmC
        refine ⟨insert R' Δ, N + 1, hder.step hstep,
          ⟨R', Finset.mem_insert_self _ _, hCR', hres_sub⟩,
          fun E hE => (Finset.mem_insert.1 hE).elim (fun h => Or.inr (h ▸ hCR')) (hΔsub E),
          by omega, fun hCe => by have := hNempty hCe; omega⟩
      · have hRsub' : R.lits ⊆ C.lits ∪ T.neg := by
          intro m hmR
          rcases Finset.mem_union.1 (hRsub hmR) with hC | hT'
          · exact Finset.mem_union_left _ hC
          · rcases Finset.mem_insert.1 (LitSet.mem_neg.1 hT') with hmq | hmT
            · exact absurd ((litNeg_eq_iff.1 hmq).symm ▸ hmR) hnqR
            · exact Finset.mem_union_right _ (LitSet.mem_neg.2 hmT)
        exact ⟨Δ, N, hder, ⟨R, hR, hCR, hRsub'⟩, hΔsub, by omega, fun hCe => by
          have := hNempty hCe; omega⟩
    · have hD_empty : (D.restrict β).lits = ∅ := Finset.not_nonempty_iff_eq_empty.1 hDne
      have hD_sub : D.lits ⊆ C.lits ∪ T.neg := by
        intro m hmD
        have hfl : β.FalsifiesLit m := by
          by_contra hnf
          have hmem : m ∈ (D.restrict β).lits := Clause.mem_restrict.2 ⟨hmD, hnf⟩
          rw [hD_empty] at hmem
          exact Finset.notMem_empty m hmem
        exact hβ_mem_of_falsifies m hfl
      have hnt_CD : ¬ IsTautological (C.lits ∪ D.lits) :=
        not_isTautological_subset (Finset.union_subset Finset.subset_union_left hD_sub) hnt_CT
      by_cases hCD : C.lits ⊆ D.lits
      · exact ⟨Γ, 1, .refl, ⟨D, hD_in_Γ, hCD, hD_sub⟩, fun E hE => Or.inl hE, by omega,
          fun _ => by omega⟩
      · let R : Clause V := C.disj D hnt_CD
        have hstep : ResStep Γ R := Or.inr ⟨D, hD_in_Γ, by simp [IsWeakening, R]⟩
        exact ⟨insert R Γ, 2, (ResDeriv.refl (Γ := Γ)).step hstep,
          ⟨R, Finset.mem_insert_self _ _, by simp [R],
            by simpa [R] using Finset.union_subset Finset.subset_union_left hD_sub⟩,
          fun E hE => (Finset.mem_insert.1 hE).elim (fun h => Or.inr (by simp [h, R])) Or.inl,
          by omega, fun hCe => absurd (hCe ▸ Finset.empty_subset _) hCD⟩

/-- **Lemma 36 (general sharp form)**: If `Γ ⊢₁ C`, there exists a resolution derivation of length
`N ≤ |Γ.vars \ C.vars| + 2` (and `N ≤ |Γ.vars| + 1` whenever
`C = ⊥ ∨ (C.vars ∩ Γ.vars).Nonempty`) from `Γ` to a CNF `Δ` containing `C` such that every new
clause `E ∈ Δ \ Γ` is subsumed by `C` (in particular `Γ ∪ {C} ⊒ Δ`). -/
theorem exists_resDeriv_of_upDerivesClause_sharp {V : Type*} [DecidableEq V] {Γ : CNF V}
    {C : Clause V} (h : UPDerivesLitSet Γ C.lits) :
    ∃ Δ N, ResDeriv Γ Δ N ∧ C ∈ Δ ∧ (∀ E ∈ Δ, E ∈ Γ ∨ SubsumesClause C E) ∧
      SubsumesCNF (insert C Γ) Δ ∧
      N ≤ (Γ.vars \ C.vars).card + 2 ∧
      (C = Clause.empty ∨ (C.vars ∩ Γ.vars).Nonempty → N ≤ Γ.vars.card + 1) := by
  have hup : UPDerivesEmpty (addNegLitSet Γ (C.lits ∪ (∅ : LitSet V).neg)) := by
    simpa [UPDerivesLitSet] using h
  obtain ⟨Δ, N, hder, ⟨R, hR, hCR, hRsub⟩, hΔsub, hNle, hNempty⟩ :=
    exists_resDeriv_of_up_trail (Γ.vars \ C.vars).card Γ C ∅ (by simp) (by simp)
      (fun ⟨_, hl, _⟩ => by simp at hl) (by simp) hup
  have hRC : R = C := by
    ext l
    simp only [LitSet.neg_empty, Finset.union_empty] at hRsub
    exact ⟨fun hl => hRsub hl, fun hl => hCR hl⟩
  subst hRC
  refine ⟨Δ, N, hder, hR, fun E hE => (hΔsub E hE).imp_right (subsumesClause_iff.2),
    subsumesCNF_iff.2 fun E hE => ?_, hNle, fun hcond => ?_⟩
  · rcases hΔsub E hE with h1 | h2
    · exact ⟨E, Finset.mem_insert_of_mem h1, subsumesClause_iff.2 Finset.Subset.rfl⟩
    · exact ⟨R, Finset.mem_insert_self _ _, subsumesClause_iff.2 h2⟩
  · rcases hcond with hRe | ⟨v, hv⟩
    · have hRe' : R.lits = ∅ := by simp [hRe]
      exact (hNempty hRe').trans (Nat.add_le_add_right (Finset.card_le_card Finset.sdiff_subset) 1)
    · obtain ⟨hvR, hvΓ⟩ := Finset.mem_inter.1 hv
      have hlt : (Γ.vars \ R.vars).card < Γ.vars.card := by
        refine Finset.card_lt_card ⟨Finset.sdiff_subset, ?_⟩
        intro hsub
        exact (Finset.mem_sdiff.1 (hsub hvΓ)).2 hvR
      omega

/-- **Lemma 36 (no-new-variables form, exact paper bound `N ≤ |var(Γ)| + 1`)**: When
`C.vars ⊆ Γ.vars`, if `Γ ⊢₁ C` then there exists a resolution derivation of length
`N ≤ |var(Γ)| + 1` deriving `C` with every added clause subsumed by `C`. -/
theorem exists_resDeriv_of_upDerivesClause {V : Type*} [DecidableEq V] {Γ : CNF V}
    {C : Clause V} (hvars : C.vars ⊆ Γ.vars) (h : UPDerivesLitSet Γ C.lits) :
    ∃ Δ N, ResDeriv Γ Δ N ∧ N ≤ Γ.vars.card + 1 ∧ C ∈ Δ ∧
      (∀ E ∈ Δ, E ∈ Γ ∨ SubsumesClause C E) ∧ SubsumesCNF (insert C Γ) Δ := by
  obtain ⟨Δ, N, hder, hC, hsubC, hsub, -, hN⟩ := exists_resDeriv_of_upDerivesClause_sharp h
  refine ⟨Δ, N, hder, hN ?_, hC, hsubC, hsub⟩
  by_cases hCe : C = Clause.empty
  · exact Or.inl hCe
  · right
    have hne : C.lits.Nonempty :=
      Finset.nonempty_iff_ne_empty.2 fun he => hCe (Clause.eq_empty_iff.2 he)
    obtain ⟨⟨v, b⟩, hv⟩ := hne
    have hvC : v ∈ C.vars := Clause.mem_vars.2 ⟨b, hv⟩
    exact ⟨v, Finset.mem_inter.2 ⟨hvC, hvars hvC⟩⟩

/-- **Formalization Note (Lemma 36 edge-case counterexample)**: Without `C = ⊥` or
`(C.vars ∩ Γ.vars).Nonempty`, the literal bound `N ≤ |var(Γ)| + 1` fails for `Γ = {⊥}`
(`|var(Γ)| = 0`) and `C = {x}` (`N ≥ 2 > 1`). -/
theorem lemma36_counterexample :
    let Γ : CNF ℕ := {Clause.empty}
    let C : Clause ℕ := Clause.unit (0, true)
    UPDerivesLitSet Γ C.lits ∧
      ∀ Δ N, ResDeriv Γ Δ N → C ∈ Δ → ¬ (N ≤ Γ.vars.card + 1) := by
  intro Γ C
  constructor
  · exact upDerivesLitSet_of_mem_subset (Finset.mem_singleton_self _) (by simp)
  · intro Δ N hder hC hle
    have hvars : Γ.vars.card = 0 := by simp [Γ]
    rw [hvars] at hle
    cases hder with
    | refl =>
      simp only [Γ, Finset.mem_singleton] at hC
      have h0 : (0, true) ∈ (Clause.empty : Clause ℕ).lits := hC ▸ by simp [C]
      simp at h0
    | step hprev _ =>
      have := hprev.pos
      omega

end Papers.lipics_itcs_2023_101
