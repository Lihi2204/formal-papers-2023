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

public import Papers.lipics_itcs_2023_101.GuardedG
public import Papers.lipics_itcs_2023_101.BitPigeonholeLower
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Guarded Transformation `H(Γ)` and `GER⁻` vs `RAT⁻` Separation (Section 5.2)

Formalization of Section 5.2 of Yolcu and Heule, *Exponential Separations Using Guarded Extension
Variables*, LIPIcs ITCS 2023: the guarded transformation `H(Γ)` (`guardH`), Lemmas 45 and 46,
**Theorem 47** (`GER⁻` is exponentially separated from `RAT⁻`), the resulting separation from
`BC⁻`, and **Theorem 2** (`RAT⁻` and `GER⁻` are incomparable).

## Main definitions

* `guardYBase`, `guardY`, `guardHClause1`, `guardHClause2`, `guardH`: guarded formula `H(Γ)`
  (equation 8).

## Main results

* `lemma45_sizeGERMinus_guardH_le`: `size_{GER⁻}(H(Γ)) ≤ size_ER(Γ)` (Lemma 45).
* `lemma46_sizeRATMinus_le_mul_guardH`: `size_{RAT⁻}(Γ) ≤ (|var(Γ)| + 1) * size_{RAT⁻}(H(Γ))`
  (Lemma 46).
* `theorem47_gerMinus_sep_ratMinus`, `gerMinus_sep_bcMinus`: Theorem 47 and `BC⁻` corollary.
* `theorem2_ratMinus_gerMinus_incomparable`: Theorem 2.
-/

public section

namespace Papers.lipics_itcs_2023_101

open Cslib.Logic.PL Finset

/-- Fresh variable offset for `y_i` variables in `H(Γ)`. -/
noncomputable def guardYBase (Γ : CNF ℕ) : ℕ :=
  (Γ ∪ extCNF (minERSeq Γ)).vars.sup id + 1

/-- Fresh companion variable `y_x` associated with extension variable `x` in `H(Γ)`. -/
noncomputable def guardY (Γ : CNF ℕ) (x : ℕ) : ℕ :=
  guardYBase Γ + x

theorem guardY_not_mem_vars (Γ : CNF ℕ) (x : ℕ) :
    guardY Γ x ∉ (Γ ∪ extCNF (minERSeq Γ)).vars := by
  intro hv
  have hle : guardY Γ x ≤ (Γ ∪ extCNF (minERSeq Γ)).vars.sup id :=
    Finset.le_sup (f := id) hv
  unfold guardY guardYBase at hle
  omega

theorem guardY_ne_self (Γ : CNF ℕ) (x : ℕ) : guardY Γ x ≠ x := by
  unfold guardY guardYBase; omega

theorem guardY_injective (Γ : CNF ℕ) : Function.Injective (guardY Γ) := by
  intro x₁ x₂ h
  unfold guardY at h; omega

/-- Equiv clause `¬x ∨ y_x` in `H(Γ)`. -/
noncomputable def guardHClause1 (Γ : CNF ℕ) (x : ℕ) : Clause ℕ :=
  Clause.pair (x, false) (guardY Γ x, true) fun h =>
    (guardY_ne_self Γ x).symm (by simpa using congrArg Prod.fst h)

/-- Equiv clause `x ∨ ¬y_x` in `H(Γ)`. -/
noncomputable def guardHClause2 (Γ : CNF ℕ) (x : ℕ) : Clause ℕ :=
  Clause.pair (x, true) (guardY Γ x, false) fun h =>
    (guardY_ne_self Γ x).symm (by simpa using congrArg Prod.fst h)

/-- Guarded formula `H(Γ)` of Section 5.2, equation (8):
`H(Γ) = Γ ∪ ⋃_{x ∈ X} {¬x ∨ y_x, x ∨ ¬y_x}`. -/
noncomputable def guardH (Γ : CNF ℕ) : CNF ℕ :=
  Γ ∪ (extVars (minERSeq Γ)).biUnion fun x => {guardHClause1 Γ x, guardHClause2 Γ x}


@[simp] theorem lits_guardHClause1 (Γ : CNF ℕ) (x : ℕ) :
    (guardHClause1 Γ x).lits = {(x, false), (guardY Γ x, true)} := by
  simp [guardHClause1]

@[simp] theorem lits_guardHClause2 (Γ : CNF ℕ) (x : ℕ) :
    (guardHClause2 Γ x).lits = {(x, true), (guardY Γ x, false)} := by
  simp [guardHClause2]

theorem mem_guardH {Γ : CNF ℕ} {C : Clause ℕ} :
    C ∈ guardH Γ ↔
      C ∈ Γ ∨ ∃ x ∈ extVars (minERSeq Γ), C = guardHClause1 Γ x ∨ C = guardHClause2 Γ x := by
  simp only [guardH, Finset.mem_union, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]

theorem subset_guardH (Γ : CNF ℕ) : Γ ⊆ guardH Γ := Finset.subset_union_left

theorem vars_guardH (Γ : CNF ℕ) :
    (guardH Γ).vars =
      Γ.vars ∪ extVars (minERSeq Γ) ∪ (extVars (minERSeq Γ)).image (guardY Γ) := by
  ext v
  simp only [guardH, CNF.vars_union, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (hG | hB)
    · exact Or.inl (Or.inl hG)
    · obtain ⟨C, hC, hvC⟩ := CNF.mem_vars.1 hB
      obtain ⟨x, hx, hCx⟩ := Finset.mem_biUnion.1 hC
      simp only [Finset.mem_insert, Finset.mem_singleton] at hCx
      obtain ⟨b, hb⟩ := Clause.mem_vars.1 hvC
      rcases hCx with rfl | rfl
      · simp only [guardHClause1, Clause.lits_pair, Finset.mem_insert, Finset.mem_singleton,
          Prod.mk.injEq] at hb
        rcases hb with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact Or.inl (Or.inr hx)
        · exact Or.inr ⟨x, hx, rfl⟩
      · simp only [guardHClause2, Clause.lits_pair, Finset.mem_insert, Finset.mem_singleton,
          Prod.mk.injEq] at hb
        rcases hb with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact Or.inl (Or.inr hx)
        · exact Or.inr ⟨x, hx, rfl⟩
  · rintro ((hG | hx) | ⟨x, hx, rfl⟩)
    · exact Or.inl hG
    · refine Or.inr (CNF.mem_vars.2 ⟨guardHClause1 Γ v, Finset.mem_biUnion.2
        ⟨v, hx, Finset.mem_insert_self _ _⟩, Clause.mem_vars.2 ⟨false, by simp [guardHClause1]⟩⟩)
    · refine Or.inr (CNF.mem_vars.2 ⟨guardHClause1 Γ x, Finset.mem_biUnion.2
        ⟨x, hx, Finset.mem_insert_self _ _⟩, Clause.mem_vars.2 ⟨true, by simp [guardHClause1]⟩⟩)


/-! ### Section 5.2: Lemmas 45–46, Theorem 47 (`GER⁻` vs `RAT⁻`), and Theorem 2 -/

private theorem extSeq_isBlockedAddSeq {V : Type*} [DecidableEq V] :
    ∀ {Θ : CNF V} {seq : List (ExtStep V)}, IsExtensionSeq Θ seq →
      ∃ cl : List (Clause V), cl.toFinset = extCNF seq ∧ IsBlockedAddSeq Θ cl
  | _, [], .nil _ => ⟨[], by simp, .nil _⟩
  | Θ, s :: rest, .cons hfresh hrest => by
    have hc1_blk : IsBlocked Θ s.clause1 := by
      refine isBlocked_iff.2 ⟨(s.x, false), isBlockedFor_iff.2 ⟨by simp, fun D hD hnp => ?_⟩⟩
      exact absurd (CNF.mem_vars.2 ⟨D, hD, Clause.mem_vars.2 ⟨true, hnp⟩⟩) hfresh
    have hc2_blk : IsBlocked (insert s.clause1 Θ) s.clause2 := by
      refine isBlocked_iff.2 ⟨(s.x, false), isBlockedFor_iff.2 ⟨by simp, fun D hD hnp => ?_⟩⟩
      rcases Finset.mem_insert.1 hD with rfl | hDΘ
      · simp only [litNeg_mk, Bool.not_false, ExtStep.lits_clause1, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq, Bool.true_eq_false, and_false, false_or] at hnp
        exact absurd (congrArg Prod.fst hnp) s.x_ne_p
      · exact absurd (CNF.mem_vars.2 ⟨D, hDΘ, Clause.mem_vars.2 ⟨true, hnp⟩⟩) hfresh
    have hc3_blk : IsBlocked (insert s.clause2 (insert s.clause1 Θ)) s.clause3 := by
      refine isBlocked_iff.2 ⟨(s.x, true), isBlockedFor_iff.2 ⟨by simp, fun D hD hnp => ?_⟩⟩
      rcases Finset.mem_insert.1 hD with rfl | hD1
      · refine ⟨s.q, Finset.mem_union_right _ (Finset.mem_erase.2
            ⟨fun h => s.x_ne_q (congrArg Prod.fst h).symm, by simp⟩),
          Finset.mem_union_left _ (Finset.mem_erase.2
            ⟨fun h => s.x_ne_q (by simpa using (congrArg Prod.fst h).symm), by simp⟩)⟩
      · rcases Finset.mem_insert.1 hD1 with rfl | hDΘ
        · refine ⟨s.p, Finset.mem_union_right _ (Finset.mem_erase.2
              ⟨fun h => s.x_ne_p (congrArg Prod.fst h).symm, by simp⟩),
            Finset.mem_union_left _ (Finset.mem_erase.2
              ⟨fun h => s.x_ne_p (by simpa using (congrArg Prod.fst h).symm), by simp⟩)⟩
        · exact absurd (CNF.mem_vars.2 ⟨D, hDΘ, Clause.mem_vars.2 ⟨false, hnp⟩⟩) hfresh
    have hs3 : IsBlockedAddSeq Θ [s.clause1, s.clause2, s.clause3] :=
      .cons hc1_blk (.cons hc2_blk (.cons hc3_blk (.nil _)))
    have hset3 : ([s.clause1, s.clause2, s.clause3] : List (Clause V)).toFinset = s.clauses := by
      rw [ExtStep.clauses_eq]; ext C; simp
    obtain ⟨clR, hsetR, haddR⟩ := extSeq_isBlockedAddSeq hrest
    refine ⟨[s.clause1, s.clause2, s.clause3] ++ clR, ?_, ?_⟩
    · rw [List.toFinset_append, hset3, hsetR, extCNF_cons]
    · exact hs3.append (hset3 ▸ haddR)

/-- **Lemma 45 (Section 5.2)**: For every CNF `Γ`, `size_{GER⁻}(H(Γ)) ≤ size_ER(Γ)`. -/
theorem lemma45_sizeGERMinus_guardH_le (Γ : CNF ℕ) :
    sizeGERMinus (guardH Γ) ≤ sizeER Γ := by
  by_cases htop : sizeER Γ = ⊤
  · rw [htop]; exact le_top
  · have hlt : sizeER Γ < ⊤ := lt_top_iff_ne_top.2 htop
    obtain ⟨m, hsc, hres, hEqSize⟩ := minERSeq_spec hlt
    let seq := minERSeq Γ
    let X := extVars seq
    obtain ⟨clExt, hclExt_set, hclExt_add⟩ := extSeq_isBlockedAddSeq hsc.toIsExtensionSeq
    have hxs1_add' : ∀ (L : List ℕ) (Δ : CNF ℕ),
        (∀ x ∈ L, x ∈ X) →
        (∀ x ∈ L, ∀ D ∈ Δ, (guardY Γ x, false) ∉ D.lits) →
        IsBlockedAddSeq Δ (L.map (guardHClause1 Γ)) := by
      intro L
      induction L with
      | nil => intro Δ _ _; exact .nil _
      | cons x rest ih =>
        intro Δ hLX hno
        have hblk : IsBlocked Δ (guardHClause1 Γ x) := by
          refine isBlocked_iff.2 ⟨(guardY Γ x, true), isBlockedFor_iff.2
            ⟨by simp [guardHClause1], fun D hD hnp => ?_⟩⟩
          exact absurd (by simpa using hnp) (hno x List.mem_cons_self D hD)
        refine .cons hblk (ih (insert (guardHClause1 Γ x) Δ)
          (fun z hz => hLX z (List.mem_cons_of_mem x hz)) fun z hz D hD hmem => ?_)
        rcases Finset.mem_insert.1 hD with rfl | hDΔ
        · simp only [guardHClause1, Clause.lits_pair, Finset.mem_insert, Finset.mem_singleton,
            Prod.mk.injEq, Bool.false_eq_true, and_false, or_false] at hmem
          have hxX : x ∈ X := hLX x List.mem_cons_self
          obtain ⟨s, hs, rfl⟩ := mem_extVars.1 hxX
          have hsx_vars : s.x ∈ (Γ ∪ extCNF seq).vars := CNF.mem_vars.2
            ⟨s.clause1, Finset.mem_union_right _
              (clauses_subset_extCNF_of_mem hs (ExtStep.mem_clauses.2 (Or.inl rfl))),
              Clause.mem_vars.2 ⟨false, by simp⟩⟩
          exact guardY_not_mem_vars Γ z (hmem.1 ▸ hsx_vars)
        · exact hno z (List.mem_cons_of_mem x hz) D hDΔ hmem
    have hxs1 : IsBlockedAddSeq (Γ ∪ extCNF seq) (X.toList.map (guardHClause1 Γ)) := by
      refine hxs1_add' X.toList (Γ ∪ extCNF seq) (fun x hx => Finset.mem_toList.1 hx)
        fun x _ D hD hmem => guardY_not_mem_vars Γ x
          (CNF.mem_vars.2 ⟨D, hD, Clause.mem_vars.2 ⟨false, hmem⟩⟩)
    let Base1 := (Γ ∪ extCNF seq) ∪ (X.toList.map (guardHClause1 Γ)).toFinset
    have hxs2_add : ∀ (L : List ℕ) (Δ : CNF ℕ),
        (∀ x ∈ L, x ∈ X) →
        (∀ x ∈ L, ∀ D ∈ Δ, (guardY Γ x, true) ∈ D.lits → D = guardHClause1 Γ x) →
        IsBlockedAddSeq Δ (L.map (guardHClause2 Γ)) := by
      intro L
      induction L with
      | nil => intro Δ _ _; exact .nil _
      | cons x rest ih =>
        intro Δ hLX huniq
        have hblk : IsBlocked Δ (guardHClause2 Γ x) := by
          refine isBlocked_iff.2 ⟨(guardY Γ x, false), isBlockedFor_iff.2
            ⟨by simp [guardHClause2], fun D hD hnp => ?_⟩⟩
          have hDeq := huniq x List.mem_cons_self D hD (by simpa using hnp)
          subst hDeq
          refine ⟨(x, true), ?_, ?_⟩
          · exact Finset.mem_union_left _ (Finset.mem_erase.2
              ⟨fun h => (guardY_ne_self Γ x).symm (congrArg Prod.fst h), by simp [guardHClause2]⟩)
          · exact Finset.mem_union_right _ (Finset.mem_erase.2
              ⟨fun h => (guardY_ne_self Γ x).symm (congrArg Prod.fst h), by simp [guardHClause1]⟩)
        refine .cons hblk (ih (insert (guardHClause2 Γ x) Δ)
          (fun z hz => hLX z (List.mem_cons_of_mem x hz)) fun z hz D hD hmem => ?_)
        rcases Finset.mem_insert.1 hD with rfl | hDΔ
        · simp only [guardHClause2, Clause.lits_pair, Finset.mem_insert, Finset.mem_singleton,
            Prod.mk.injEq, Bool.true_eq_false, and_false, or_false] at hmem
          have hxX : x ∈ X := hLX x List.mem_cons_self
          obtain ⟨s, hs, rfl⟩ := mem_extVars.1 hxX
          have hsx_vars : s.x ∈ (Γ ∪ extCNF seq).vars := CNF.mem_vars.2
            ⟨s.clause1, Finset.mem_union_right _
              (clauses_subset_extCNF_of_mem hs (ExtStep.mem_clauses.2 (Or.inl rfl))),
              Clause.mem_vars.2 ⟨false, by simp⟩⟩
          exact absurd (hmem.1 ▸ hsx_vars) (guardY_not_mem_vars Γ z)
        · exact huniq z (List.mem_cons_of_mem x hz) D hDΔ hmem
    have hxs2 : IsBlockedAddSeq Base1 (X.toList.map (guardHClause2 Γ)) := by
      refine hxs2_add X.toList Base1 (fun x hx => Finset.mem_toList.1 hx) fun x _ D hD hmem => ?_
      rcases Finset.mem_union.1 hD with hD1 | hD2
      · exact absurd (CNF.mem_vars.2 ⟨D, hD1, Clause.mem_vars.2 ⟨true, hmem⟩⟩)
          (guardY_not_mem_vars Γ x)
      · rw [List.mem_toFinset, List.mem_map] at hD2
        obtain ⟨z, hz, rfl⟩ := hD2
        simp only [guardHClause1, Clause.lits_pair, Finset.mem_insert, Finset.mem_singleton,
          Prod.mk.injEq, Bool.true_eq_false, and_false, false_or] at hmem
        rw [guardY_injective Γ hmem.1]
    have hAllAdd : IsBlockedAddSeq Γ
        ((clExt ++ X.toList.map (guardHClause1 Γ)) ++ X.toList.map (guardHClause2 Γ)) := by
      have h12 : IsBlockedAddSeq Γ (clExt ++ X.toList.map (guardHClause1 Γ)) :=
        hclExt_add.append (hclExt_set ▸ hxs1)
      refine h12.append ?_
      have hEq : Γ ∪ (clExt ++ X.toList.map (guardHClause1 Γ)).toFinset = Base1 := by
        rw [List.toFinset_append, hclExt_set, ← Finset.union_assoc]
      rwa [hEq]
    have hAllSet :
        ((clExt ++ X.toList.map (guardHClause1 Γ)) ++ X.toList.map (guardHClause2 Γ)).toFinset =
        extCNF seq ∪ (guardH Γ \ Γ) := by
      ext C
      simp only [List.toFinset_append, Finset.mem_union, hclExt_set, List.mem_toFinset,
        List.mem_map, Finset.mem_toList, Finset.mem_sdiff, guardH, Finset.mem_biUnion,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ((hE | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩)
        · exact Or.inl hE
        · refine Or.inr ⟨Or.inr ⟨x, hx, Or.inl rfl⟩, fun hCΓ => guardY_not_mem_vars Γ x ?_⟩
          exact CNF.mem_vars.2 ⟨guardHClause1 Γ x, Finset.mem_union_left _ hCΓ,
            Clause.mem_vars.2 ⟨true, by simp [guardHClause1]⟩⟩
        · refine Or.inr ⟨Or.inr ⟨x, hx, Or.inr rfl⟩, fun hCΓ => guardY_not_mem_vars Γ x ?_⟩
          exact CNF.mem_vars.2 ⟨guardHClause2 Γ x, Finset.mem_union_left _ hCΓ,
            Clause.mem_vars.2 ⟨false, by simp [guardHClause2]⟩⟩
      · rintro (hE | ⟨hCΓ | ⟨x, hx, rfl | rfl⟩, hnotΓ⟩)
        · exact Or.inl (Or.inl hE)
        · exact absurd hCΓ hnotΓ
        · exact Or.inl (Or.inr ⟨x, hx, rfl⟩)
        · exact Or.inr ⟨x, hx, rfl⟩
    have hbe : IsBlockedExtension (guardH Γ) (extCNF seq) :=
      lemma31_isBlockedExtension_of_ordering (subset_guardH Γ) hAllSet hAllAdd
    have hvars : (extCNF seq).vars ⊆ (guardH Γ).vars := by
      rw [vars_guardH]
      exact hsc.vars_extCNF_subset.trans Finset.subset_union_left
    have hresH : ResProof (guardH Γ ∪ extCNF seq) m :=
      hres.mono (Finset.union_subset_union (subset_guardH Γ) Finset.Subset.rfl)
    rw [← hEqSize]
    exact sizeGERMinus_le_of_proof (gerProofNoNewVars_iff.2 ⟨extCNF seq, m, hbe, hvars, hresH, rfl⟩)

/-- Helper for Lemma 46: restricting a resolution derivation to `Ψ.vars` yields a no-new-variables
`RAT⁻` derivation of no greater length. -/
private theorem resDeriv_restrict_noNewVars {Ψ Ψ' : CNF ℕ} {k : ℕ} (h : ResDeriv Ψ Ψ' k) :
    let β : PartialAssign ℕ := fun v => if v ∈ Ψ.vars then none else some false
    ∃ k' ≤ k, RedDerivNoNewVars .rat Ψ (CNF.restrict β Ψ') k' := by
  intro β
  have hβ_in : ∀ v ∈ Ψ.vars, β v = none := fun v hv => ite_eq_left hv
  have hβ_out : ∀ v ∉ Ψ.vars, β v = some false := fun v hv => ite_eq_right hv
  have hΨ_fix : CNF.restrict β Ψ = Ψ := by
    ext D
    rw [CNF.mem_restrict]
    constructor
    · rintro ⟨C, hC, _, rfl⟩
      have hEq : C.restrict β = C := by
        ext l
        simp only [Clause.mem_restrict, PartialAssign.falsifiesLit_iff]
        constructor
        · exact fun h => h.1
        · intro hl
          have hv : l.1 ∈ Ψ.vars := CNF.mem_vars.2 ⟨C, hC, Clause.mem_vars.2 ⟨l.2, hl⟩⟩
          simp [hl, hβ_in _ hv]
      rwa [hEq]
    · intro hD
      refine ⟨D, hD, ?_, ?_⟩
      · rw [PartialAssign.satisfiesClause_iff]
        rintro ⟨l, hl, hsat⟩
        rw [PartialAssign.satisfiesLit_iff] at hsat
        have hv : l.1 ∈ Ψ.vars := CNF.mem_vars.2 ⟨D, hD, Clause.mem_vars.2 ⟨l.2, hl⟩⟩
        rw [hβ_in _ hv] at hsat
        cases hsat
      · ext l
        simp only [Clause.mem_restrict, PartialAssign.falsifiesLit_iff]
        constructor
        · exact fun h => h.1
        · intro hl
          have hv : l.1 ∈ Ψ.vars := CNF.mem_vars.2 ⟨D, hD, Clause.mem_vars.2 ⟨l.2, hl⟩⟩
          simp [hl, hβ_in _ hv]
  induction h with
  | refl =>
    rw [hΨ_fix]
    exact ⟨1, le_rfl, .refl⟩
  | @step Θ m C _ hstep ih =>
    obtain ⟨k', hk'le, hder⟩ := ih
    by_cases hsatC : β.SatisfiesClause C
    · rw [CNF.restrict_insert_of_satisfies hsatC]
      exact ⟨k', hk'le.trans (Nat.le_succ m), hder⟩
    · rw [CNF.restrict_insert_of_not_satisfies hsatC]
      have hCvars : (C.restrict β).vars ⊆ Ψ.vars := by
        intro v hv
        obtain ⟨b, hb⟩ := Clause.mem_vars.1 hv
        obtain ⟨hbC, hbnf⟩ := Clause.mem_restrict.1 hb
        by_contra hvnot
        cases b
        · exact hsatC (PartialAssign.satisfiesClause_iff.2
            ⟨(v, false), hbC, PartialAssign.satisfiesLit_iff.2 (hβ_out v hvnot)⟩)
        · exact hbnf (PartialAssign.falsifiesLit_iff.2 (hβ_out v hvnot))
      have hstep' : ResStep (CNF.restrict β Θ) (C.restrict β) := by
        rcases resStep_iff.1 hstep with ⟨D₁, hD1, D₂, hD2, v, hR⟩ | ⟨D₁, hD1, hw⟩
        · obtain ⟨hp1, hnp2, hClits⟩ := isResolvent_iff.1 hR
          by_cases hv : v ∈ Ψ.vars
          · have hns1 : ¬ β.SatisfiesClause D₁ := by
              intro hs
              obtain ⟨l, hl, hsatl⟩ := PartialAssign.satisfiesClause_iff.1 hs
              by_cases hlv : l = (v, true)
              · subst hlv; rw [PartialAssign.satisfiesLit_iff, hβ_in v hv] at hsatl; cases hsatl
              · exact hsatC (PartialAssign.satisfiesClause_iff.2
                  ⟨l, hClits ▸ Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hlv, hl⟩), hsatl⟩)
            have hns2 : ¬ β.SatisfiesClause D₂ := by
              intro hs
              obtain ⟨l, hl, hsatl⟩ := PartialAssign.satisfiesClause_iff.1 hs
              by_cases hlv : l = (v, false)
              · subst hlv; rw [PartialAssign.satisfiesLit_iff, hβ_in v hv] at hsatl; cases hsatl
              · exact hsatC (PartialAssign.satisfiesClause_iff.2
                  ⟨l, hClits ▸ Finset.mem_union_right _ (Finset.mem_erase.2 ⟨hlv, hl⟩), hsatl⟩)
            refine resStep_iff.2 (Or.inl ⟨D₁.restrict β, CNF.mem_restrict.2 ⟨D₁, hD1, hns1, rfl⟩,
              D₂.restrict β, CNF.mem_restrict.2 ⟨D₂, hD2, hns2, rfl⟩, v,
              isResolvent_iff.2 ⟨?_, ?_, ?_⟩⟩)
            · exact Clause.mem_restrict.2
                ⟨hp1, by simp [PartialAssign.falsifiesLit_iff, hβ_in v hv]⟩
            · exact Clause.mem_restrict.2
                ⟨hnp2, by simp [PartialAssign.falsifiesLit_iff, hβ_in v hv]⟩
            · ext l
              simp only [Clause.mem_restrict, hClits, Finset.mem_union, Finset.mem_erase]
              constructor
              · rintro ⟨⟨hne, hl⟩ | ⟨hne, hl⟩, hnf⟩
                · exact Or.inl ⟨hne, hl, hnf⟩
                · exact Or.inr ⟨hne, hl, hnf⟩
              · rintro (⟨hne, hl, hnf⟩ | ⟨hne, hl, hnf⟩)
                · exact ⟨Or.inl ⟨hne, hl⟩, hnf⟩
                · exact ⟨Or.inr ⟨hne, hl⟩, hnf⟩
          · -- `v ∉ Ψ.vars`, so `β v = some false`, falsifying `(v, true)` in `D₁`!
            have hns1 : ¬ β.SatisfiesClause D₁ := by
              intro hs
              obtain ⟨l, hl, hsatl⟩ := PartialAssign.satisfiesClause_iff.1 hs
              by_cases hlv : l = (v, true)
              · subst hlv; rw [PartialAssign.satisfiesLit_iff, hβ_out v hv] at hsatl; cases hsatl
              · exact hsatC (PartialAssign.satisfiesClause_iff.2
                  ⟨l, hClits ▸ Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hlv, hl⟩), hsatl⟩)
            refine resStep_iff.2 (Or.inr ⟨D₁.restrict β, CNF.mem_restrict.2 ⟨D₁, hD1, hns1, rfl⟩,
              isWeakening_iff.2 fun l hl => ?_⟩)
            obtain ⟨hl1, hnf⟩ := Clause.mem_restrict.1 hl
            have hne : l ≠ (v, true) := by
              rintro rfl; exact hnf (PartialAssign.falsifiesLit_iff.2 (hβ_out v hv))
            exact Clause.mem_restrict.2
              ⟨hClits ▸ Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hne, hl1⟩), hnf⟩
        · have hsub1 : D₁.lits ⊆ C.lits := isWeakening_iff.1 hw
          have hns1 : ¬ β.SatisfiesClause D₁ := fun hs => by
            obtain ⟨l, hl, hsatl⟩ := PartialAssign.satisfiesClause_iff.1 hs
            exact hsatC (PartialAssign.satisfiesClause_iff.2 ⟨l, hsub1 hl, hsatl⟩)
          refine resStep_iff.2 (Or.inr ⟨D₁.restrict β, CNF.mem_restrict.2 ⟨D₁, hD1, hns1, rfl⟩,
            isWeakening_iff.2 fun l hl => ?_⟩)
          obtain ⟨hl1, hnf⟩ := Clause.mem_restrict.1 hl
          exact Clause.mem_restrict.2 ⟨hsub1 hl1, hnf⟩
      exact ⟨k' + 1, Nat.succ_le_succ hk'le, hder.step (redStep_iff.2 (Or.inl hstep')) hCvars⟩

/-- **Lemma 46 (Section 5.2)**: For every CNF `Γ`,
`size_{RAT⁻}(Γ) ≤ (|var(Γ)| + 1) * size_{RAT⁻}(H(Γ))`. -/
theorem lemma46_sizeRATMinus_le_mul_guardH (Γ : CNF ℕ) :
    sizeRATMinus Γ ≤ ((Γ.vars.card + 1 : ℕ) : ENat) * sizeRATMinus (guardH Γ) := by
  by_cases htop : sizeRATMinus (guardH Γ) = ⊤
  · rw [htop, ENat.mul_top (by positivity)]
    exact le_top
  · obtain ⟨N, hNeq, hNproof⟩ := exists_redProofNoNewVars_of_lt_top (lt_top_iff_ne_top.2 htop)
    obtain ⟨Δ, hderiv, hempty⟩ := redProofNoNewVars_iff.1 hNproof
    let X := extVars (minERSeq Γ)
    let Vadd := X ∪ X.image (guardY Γ)
    let α : PartialAssign ℕ := fun z => if z ∈ Vadd then some true else none
    have hα_in : ∀ z ∈ Vadd, α z = some true := fun z hz => ite_eq_left hz
    have hdisjV : Disjoint Vadd Γ.vars := by
      refine Finset.disjoint_left.2 fun v hvV hvΓ => ?_
      rcases Finset.mem_union.1 hvV with hvX | hvY
      · exact Finset.disjoint_left.1 (minERSeq_disjoint_vars Γ) hvX hvΓ
      · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hvY
        exact guardY_not_mem_vars Γ x (CNF.vars_mono Finset.subset_union_left hvΓ)
    have hguardH_res : CNF.restrict α (guardH Γ) = Γ := by
      ext D
      rw [CNF.mem_restrict]
      constructor
      · rintro ⟨C, hC, hnsat, rfl⟩
        rcases Finset.mem_union.1 hC with hCΓ | hCB
        · have hEq : C.restrict α = C := by
            ext l
            simp only [Clause.mem_restrict, PartialAssign.falsifiesLit_iff, α]
            constructor
            · exact fun h => h.1
            · intro hl
              have hnV : l.1 ∉ Vadd := fun hv =>
                Finset.disjoint_left.1 hdisjV hv
                  (CNF.mem_vars.2 ⟨C, hCΓ, Clause.mem_vars.2 ⟨l.2, hl⟩⟩)
              simp [hl, hnV]
          rwa [hEq]
        · obtain ⟨x, hx, hCx⟩ := Finset.mem_biUnion.1 hCB
          simp only [Finset.mem_insert, Finset.mem_singleton] at hCx
          exfalso
          have hxV : x ∈ Vadd := Finset.mem_union_left _ hx
          have hyV : guardY Γ x ∈ Vadd :=
            Finset.mem_union_right _ (Finset.mem_image.2 ⟨x, hx, rfl⟩)
          rcases hCx with rfl | rfl
          · exact hnsat (PartialAssign.satisfiesClause_iff.2 ⟨(guardY Γ x, true),
              by simp [guardHClause1], PartialAssign.satisfiesLit_iff.2 (hα_in _ hyV)⟩)
          · exact hnsat (PartialAssign.satisfiesClause_iff.2 ⟨(x, true),
              by simp [guardHClause2], PartialAssign.satisfiesLit_iff.2 (hα_in _ hxV)⟩)
      · intro hD
        refine ⟨D, subset_guardH Γ hD, ?_, ?_⟩
        · rw [PartialAssign.satisfiesClause_iff]
          rintro ⟨l, hl, hs⟩
          rw [PartialAssign.satisfiesLit_iff] at hs
          have hnV : l.1 ∉ Vadd := fun hv =>
            Finset.disjoint_left.1 hdisjV hv (CNF.mem_vars.2 ⟨D, hD, Clause.mem_vars.2 ⟨l.2, hl⟩⟩)
          simp [α, hnV] at hs
        · ext l
          simp only [Clause.mem_restrict, PartialAssign.falsifiesLit_iff, α]
          constructor
          · exact fun h => h.1
          · intro hl
            have hnV : l.1 ∉ Vadd := fun hv =>
              Finset.disjoint_left.1 hdisjV hv
                (CNF.mem_vars.2 ⟨D, hD, Clause.mem_vars.2 ⟨l.2, hl⟩⟩)
            simp [hl, hnV]
    have hsim : ∀ {Θ : CNF ℕ} {M : ℕ}, RedDerivNoNewVars .rat (guardH Γ) Θ M →
        ∃ (Ψ : CNF ℕ) (M' : ℕ),
          RedDerivNoNewVars .rat Γ Ψ M' ∧
          M' ≤ M * (Γ.vars.card + 1) ∧
          CNF.restrict α Θ ⊆ Ψ ∧
          SubsumesCNF (CNF.restrict α Θ) Ψ := by
      intro Θ M hd
      induction hd with
      | refl =>
        rw [hguardH_res]
        exact ⟨Γ, 1, .refl, by omega, Finset.Subset.rfl, subsumesCNF_refl Γ⟩
      | @step Θ m C hprev hstep hCvars ih =>
        obtain ⟨Ψ, m', hΨ, hm'le, hsub, hsum⟩ := ih
        by_cases hsatC : α.SatisfiesClause C
        · rw [CNF.restrict_insert_of_satisfies hsatC]
          exact ⟨Ψ, m', hΨ, hm'le.trans (Nat.mul_le_mul_right _ (Nat.le_succ m)), hsub, hsum⟩
        · rw [CNF.restrict_insert_of_not_satisfies hsatC]
          have hCα_vars : (C.restrict α).vars ⊆ Γ.vars := by
            intro v hv
            obtain ⟨b, hb⟩ := Clause.mem_vars.1 hv
            obtain ⟨hbC, hbnf⟩ := Clause.mem_restrict.1 hb
            have hvH := hCvars (Clause.mem_vars.2 ⟨b, hbC⟩)
            rw [vars_guardH] at hvH
            rcases Finset.mem_union.1 hvH with hvGX | hvY
            · rcases Finset.mem_union.1 hvGX with hvΓ | hvX
              · exact hvΓ
              · exfalso
                have hvV : v ∈ Vadd := Finset.mem_union_left _ hvX
                cases b
                · exact hbnf (PartialAssign.falsifiesLit_iff.2 (by simp [α, hvV]))
                · exact hsatC (PartialAssign.satisfiesClause_iff.2
                    ⟨(v, true), hbC, PartialAssign.satisfiesLit_iff.2 (by simp [α, hvV])⟩)
            · exfalso
              have hvV : v ∈ Vadd := Finset.mem_union_right _ hvY
              cases b
              · exact hbnf (PartialAssign.falsifiesLit_iff.2 (by simp [α, hvV]))
              · exact hsatC (PartialAssign.satisfiesClause_iff.2
                  ⟨(v, true), hbC, PartialAssign.satisfiesLit_iff.2 (by simp [α, hvV])⟩)
          have hsingle : RedStep .rat Ψ (C.restrict α) →
              ∃ (Ψ' : CNF ℕ) (M' : ℕ),
                RedDerivNoNewVars .rat Γ Ψ' M' ∧
                M' ≤ (m + 1) * (Γ.vars.card + 1) ∧
                insert (C.restrict α) (CNF.restrict α Θ) ⊆ Ψ' ∧
                SubsumesCNF (insert (C.restrict α) (CNF.restrict α Θ)) Ψ' := by
            intro hst
            refine ⟨insert (C.restrict α) Ψ, m' + 1, hΨ.step hst hCα_vars, ?_,
              Finset.insert_subset_insert _ hsub, subsumesCNF_iff.2 fun E hE => ?_⟩
            · have : (m + 1) * (Γ.vars.card + 1) = m * (Γ.vars.card + 1) + (Γ.vars.card + 1) := by
                ring
              omega
            · rcases Finset.mem_insert.1 hE with rfl | hEΨ
              · exact ⟨C.restrict α, Finset.mem_insert_self _ _, subsumesClause_iff.2 Subset.rfl⟩
              · obtain ⟨D, hD, hDE⟩ := subsumesCNF_iff.1 hsum E hEΨ
                exact ⟨D, Finset.mem_insert_of_mem hD, hDE⟩
          rcases redStep_iff.1 hstep with hres | hrat
          · rcases resStep_iff.1 hres with ⟨D₁, hD1, D₂, hD2, v, hR⟩ | ⟨D₁, hD1, hw⟩
            · obtain ⟨hp1, hnp2, hClits⟩ := isResolvent_iff.1 hR
              by_cases hv : v ∈ Vadd
              · -- Case 1.1: `v ∈ Vadd`, so `α v = some true`, falsifying `(v, false) ∈ D₂`!
                have hns2 : ¬ α.SatisfiesClause D₂ := by
                  intro hs
                  obtain ⟨l, hl, hsatl⟩ := PartialAssign.satisfiesClause_iff.1 hs
                  by_cases hlv : l = (v, false)
                  · subst hlv; rw [PartialAssign.satisfiesLit_iff] at hsatl; simp [α, hv] at hsatl
                  · exact hsatC (PartialAssign.satisfiesClause_iff.2
                      ⟨l, hClits ▸ Finset.mem_union_right _ (Finset.mem_erase.2 ⟨hlv, hl⟩), hsatl⟩)
                refine hsingle (redStep_iff.2 (Or.inl (resStep_iff.2 (Or.inr
                  ⟨D₂.restrict α, hsub (CNF.mem_restrict.2 ⟨D₂, hD2, hns2, rfl⟩),
                    isWeakening_iff.2 fun l hl => ?_⟩))))
                obtain ⟨hl2, hnf⟩ := Clause.mem_restrict.1 hl
                have hne : l ≠ (v, false) := by
                  rintro rfl; exact hnf (PartialAssign.falsifiesLit_iff.2 (by simp [α, hv]))
                exact Clause.mem_restrict.2
                  ⟨hClits ▸ Finset.mem_union_right _ (Finset.mem_erase.2 ⟨hne, hl2⟩), hnf⟩
              · -- Case 1.2: `v ∉ Vadd`, resolution step on `v`!
                have hns1 : ¬ α.SatisfiesClause D₁ := by
                  intro hs
                  obtain ⟨l, hl, hsatl⟩ := PartialAssign.satisfiesClause_iff.1 hs
                  by_cases hlv : l = (v, true)
                  · subst hlv; rw [PartialAssign.satisfiesLit_iff] at hsatl; simp [α, hv] at hsatl
                  · exact hsatC (PartialAssign.satisfiesClause_iff.2
                      ⟨l, hClits ▸ Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hlv, hl⟩), hsatl⟩)
                have hns2 : ¬ α.SatisfiesClause D₂ := by
                  intro hs
                  obtain ⟨l, hl, hsatl⟩ := PartialAssign.satisfiesClause_iff.1 hs
                  by_cases hlv : l = (v, false)
                  · subst hlv; rw [PartialAssign.satisfiesLit_iff] at hsatl; simp [α, hv] at hsatl
                  · exact hsatC (PartialAssign.satisfiesClause_iff.2
                      ⟨l, hClits ▸ Finset.mem_union_right _ (Finset.mem_erase.2 ⟨hlv, hl⟩), hsatl⟩)
                refine hsingle (redStep_iff.2 (Or.inl (resStep_iff.2 (Or.inl
                  ⟨D₁.restrict α, hsub (CNF.mem_restrict.2 ⟨D₁, hD1, hns1, rfl⟩),
                   D₂.restrict α, hsub (CNF.mem_restrict.2 ⟨D₂, hD2, hns2, rfl⟩), v,
                   isResolvent_iff.2 ⟨?_, ?_, ?_⟩⟩))))
                · exact Clause.mem_restrict.2 ⟨hp1, by simp [PartialAssign.falsifiesLit_iff, α, hv]⟩
                · exact Clause.mem_restrict.2
                    ⟨hnp2, by simp [PartialAssign.falsifiesLit_iff, α, hv]⟩
                · ext l
                  simp only [Clause.mem_restrict, hClits, Finset.mem_union, Finset.mem_erase]
                  constructor
                  · rintro ⟨⟨hne, hl⟩ | ⟨hne, hl⟩, hnf⟩
                    · exact Or.inl ⟨hne, hl, hnf⟩
                    · exact Or.inr ⟨hne, hl, hnf⟩
                  · rintro (⟨hne, hl, hnf⟩ | ⟨hne, hl, hnf⟩)
                    · exact ⟨Or.inl ⟨hne, hl⟩, hnf⟩
                    · exact ⟨Or.inr ⟨hne, hl⟩, hnf⟩
            · -- Case 2: Weakening
              have hsub1 : D₁.lits ⊆ C.lits := isWeakening_iff.1 hw
              have hns1 : ¬ α.SatisfiesClause D₁ := fun hs => by
                obtain ⟨l, hl, hsatl⟩ := PartialAssign.satisfiesClause_iff.1 hs
                exact hsatC (PartialAssign.satisfiesClause_iff.2 ⟨l, hsub1 hl, hsatl⟩)
              refine hsingle (redStep_iff.2 (Or.inl (resStep_iff.2 (Or.inr
                ⟨D₁.restrict α, hsub (CNF.mem_restrict.2 ⟨D₁, hD1, hns1, rfl⟩),
                  isWeakening_iff.2 fun l hl => ?_⟩))))
              obtain ⟨hl1, hnf⟩ := Clause.mem_restrict.1 hl
              exact Clause.mem_restrict.2 ⟨hsub1 hl1, hnf⟩
          · -- Case 3: RAT step
            obtain ⟨p, hrat0⟩ := isRAT_iff.1 (isRed_rat_iff.1 hrat)
            obtain ⟨hpC, hratFor⟩ := isRATFor_iff.1 hrat0
            by_cases hpV : p.1 ∈ Vadd
            · -- Case 3.1: `p.1 ∈ Vadd`
              have hpb : p.2 = false := by
                cases h : p.2
                · rfl
                · exfalso
                  exact hsatC (PartialAssign.satisfiesClause_iff.2
                    ⟨p, hpC, PartialAssign.satisfiesLit_iff.2 (by rw [hα_in _ hpV, h])⟩)
              have hlitp : litNeg p = (p.1, true) := by
                rcases p with ⟨pv, pb⟩; dsimp only at hpb; subst hpb; rfl
              have hupCα : UPDerivesLitSet (CNF.restrict α Θ) (C.restrict α).lits := by
                have hcompanion : ∃ D ∈ Θ, litNeg p ∈ D.lits ∧
                    ∀ l ∈ D.lits.erase (litNeg p), α.FalsifiesLit l := by
                  rcases Finset.mem_union.1 hpV with hx | hy
                  · have hyV : guardY Γ p.1 ∈ Vadd :=
                      Finset.mem_union_right _ (Finset.mem_image.2 ⟨p.1, hx, rfl⟩)
                    refine ⟨guardHClause2 Γ p.1,
                      hprev.subset (Finset.mem_union_right _ (Finset.mem_biUnion.2
                        ⟨p.1, hx, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)),
                      by simp [guardHClause2, hlitp], fun l hl => ?_⟩
                    obtain ⟨hne, hlD⟩ := Finset.mem_erase.1 hl
                    simp only [guardHClause2, Clause.lits_pair, Finset.mem_insert,
                      Finset.mem_singleton] at hlD
                    rcases hlD with rfl | rfl
                    · exact absurd hlitp.symm hne
                    · exact PartialAssign.falsifiesLit_iff.2 (hα_in _ hyV)
                  · obtain ⟨x, hx, hxy⟩ := Finset.mem_image.1 hy
                    have hxV : x ∈ Vadd := Finset.mem_union_left _ hx
                    refine ⟨guardHClause1 Γ x,
                      hprev.subset (Finset.mem_union_right _ (Finset.mem_biUnion.2
                        ⟨x, hx, Finset.mem_insert_self _ _⟩)),
                      by simp [guardHClause1, hlitp, hxy], fun l hl => ?_⟩
                    obtain ⟨hne, hlD⟩ := Finset.mem_erase.1 hl
                    simp only [guardHClause1, Clause.lits_pair, Finset.mem_insert,
                      Finset.mem_singleton] at hlD
                    rcases hlD with rfl | rfl
                    · exact PartialAssign.falsifiesLit_iff.2 (hα_in _ hxV)
                    · exact absurd (by rw [hlitp, hxy]) hne
                obtain ⟨D, hDΘ, hnpD, hDfal⟩ := hcompanion
                set L := C.lits.erase p ∪ D.lits.erase (litNeg p)
                have hupL := hratFor D hDΘ hnpD
                have hnsatL : ¬ α.SatisfiesLitSet L := by
                  intro hs
                  obtain ⟨l, hl, hsatl⟩ := PartialAssign.satisfiesLitSet_iff.1 hs
                  rcases Finset.mem_union.1 hl with h1 | h2
                  · exact hsatC (PartialAssign.satisfiesClause_iff.2
                      ⟨l, (Finset.mem_erase.1 h1).2, hsatl⟩)
                  · have hfl := hDfal l h2
                    rw [PartialAssign.satisfiesLit_iff] at hsatl
                    rw [PartialAssign.falsifiesLit_iff, hsatl] at hfl
                    have hbeq := Option.some.inj hfl
                    cases hb : l.2 <;> simp [hb] at hbeq
                have hLres : LitSet.restrict α L = (C.restrict α).lits := by
                  ext l
                  simp only [LitSet.mem_restrict, L, Finset.mem_union, Finset.mem_erase,
                    Clause.mem_restrict]
                  constructor
                  · rintro ⟨⟨_, hlC⟩ | hlD, hnf⟩
                    · exact ⟨hlC, hnf⟩
                    · exact absurd (hDfal l (Finset.mem_erase.2 hlD)) hnf
                  · rintro ⟨hlC, hnf⟩
                    refine ⟨Or.inl ⟨?_, hlC⟩, hnf⟩
                    rintro rfl
                    exact hnf (PartialAssign.falsifiesLit_iff.2 (by simp [α, hpV, hpb]))
                simpa [hLres] using upDerivesLitSet_restrict hnsatL hupL
              have hupΨ : UPDerivesLitSet Ψ (C.restrict α).lits :=
                upDerivesLitSet_mono hsub Subset.rfl hupCα
              have hCα_Ψvars : (C.restrict α).vars ⊆ Ψ.vars := hΨ.vars_eq.symm ▸ hCα_vars
              obtain ⟨Ψ₁, k, hres1, hkle, hCmem1, -, hsum1⟩ :=
                exists_resDeriv_of_upDerivesClause hCα_Ψvars hupΨ
              let β : PartialAssign ℕ := fun v => if v ∈ Ψ.vars then none else some false
              have hβ_in : ∀ v ∈ Ψ.vars, β v = none := fun v hv => ite_eq_left hv
              obtain ⟨k', hk'le, hder2⟩ := resDeriv_restrict_noNewVars hres1
              have hCα_fix : (C.restrict α).restrict β = C.restrict α := by
                ext l
                rw [Clause.mem_restrict, PartialAssign.falsifiesLit_iff]
                constructor
                · exact fun h => h.1
                · intro hl
                  have hv : l.1 ∈ Ψ.vars := hCα_Ψvars (Clause.mem_vars.2 ⟨l.2, hl⟩)
                  exact ⟨hl, by rw [hβ_in _ hv]; simp⟩
              have hCα_nsatβ : ¬ β.SatisfiesClause (C.restrict α) := by
                rw [PartialAssign.satisfiesClause_iff]
                rintro ⟨l, hl, hs⟩
                rw [PartialAssign.satisfiesLit_iff] at hs
                have hv : l.1 ∈ Ψ.vars := hCα_Ψvars (Clause.mem_vars.2 ⟨l.2, hl⟩)
                rw [hβ_in _ hv] at hs
                cases hs
              have hCmem2 : C.restrict α ∈ CNF.restrict β Ψ₁ :=
                CNF.mem_restrict.2 ⟨C.restrict α, hCmem1, hCα_nsatβ, hCα_fix⟩
              have hΨcomb := hΨ.trans hder2
              refine ⟨CNF.restrict β Ψ₁, m' + k' - 1, hΨcomb, ?_, ?_, ?_⟩
              · rw [hΨ.vars_eq] at hkle
                have hmul : (m + 1) * (Γ.vars.card + 1) =
                    m * (Γ.vars.card + 1) + (Γ.vars.card + 1) := by ring
                have hpos := hΨ.pos
                omega
              · exact Finset.insert_subset hCmem2 (hsub.trans hder2.subset)
              · refine subsumesCNF_iff.2 fun E' hE' => ?_
                obtain ⟨E, hE1, -, rfl⟩ := CNF.mem_restrict.1 hE'
                obtain ⟨D, hDins, hDE⟩ := subsumesCNF_iff.1 hsum1 E hE1
                have hDEsub : D.lits ⊆ E.lits := subsumesClause_iff.1 hDE
                have hDvars : D.vars ⊆ Ψ.vars := by
                  rcases Finset.mem_insert.1 hDins with rfl | hDΨ
                  · exact hCα_Ψvars
                  · exact fun v hv => CNF.mem_vars.2 ⟨D, hDΨ, hv⟩
                have hDEβ : D.lits ⊆ (E.restrict β).lits := fun l hl =>
                  Clause.mem_restrict.2 ⟨hDEsub hl, by
                    simp [PartialAssign.falsifiesLit_iff,
                      hβ_in _ (hDvars (Clause.mem_vars.2 ⟨l.2, hl⟩))]⟩
                rcases Finset.mem_insert.1 hDins with rfl | hDΨ
                · exact ⟨C.restrict α, Finset.mem_insert_self _ _, subsumesClause_iff.2 hDEβ⟩
                · obtain ⟨F, hF, hFD⟩ := subsumesCNF_iff.1 hsum D hDΨ
                  exact ⟨F, Finset.mem_insert_of_mem hF,
                    subsumesClause_iff.2 ((subsumesClause_iff.1 hFD).trans hDEβ)⟩
            · -- Case 3.2: `p.1 ∉ Vadd`, RAT lifts via Lemma 17 and Lemma 37!
              have hratRes : IsRATFor (CNF.restrict α Θ) p (C.restrict α) := by
                refine isRATFor_iff.2 ⟨Clause.mem_restrict.2
                  ⟨hpC, by simp [PartialAssign.falsifiesLit_iff, α, hpV]⟩, fun D' hD' hnpD' => ?_⟩
                obtain ⟨D, hDΘ, hnsatD, rfl⟩ := CNF.mem_restrict.1 hD'
                have hnpD : litNeg p ∈ D.lits := (Clause.mem_restrict.1 hnpD').1
                set L := C.lits.erase p ∪ D.lits.erase (litNeg p)
                have hupL := hratFor D hDΘ hnpD
                by_cases hsatL : α.SatisfiesLitSet L
                · exfalso
                  obtain ⟨l, hl, hsatl⟩ := PartialAssign.satisfiesLitSet_iff.1 hsatL
                  rcases Finset.mem_union.1 hl with h1 | h2
                  · exact hsatC (PartialAssign.satisfiesClause_iff.2
                      ⟨l, (Finset.mem_erase.1 h1).2, hsatl⟩)
                  · exact hnsatD (PartialAssign.satisfiesClause_iff.2
                      ⟨l, (Finset.mem_erase.1 h2).2, hsatl⟩)
                · have hLres : LitSet.restrict α L =
                      (C.restrict α).lits.erase p ∪ (D.restrict α).lits.erase (litNeg p) := by
                    ext l
                    simp only [LitSet.mem_restrict, L, Finset.mem_union, Finset.mem_erase,
                      Clause.mem_restrict]
                    constructor
                    · rintro ⟨⟨hne, hl⟩ | ⟨hne, hl⟩, hnf⟩
                      · exact Or.inl ⟨hne, hl, hnf⟩
                      · exact Or.inr ⟨hne, hl, hnf⟩
                    · rintro (⟨hne, hl, hnf⟩ | ⟨hne, hl, hnf⟩)
                      · exact ⟨Or.inl ⟨hne, hl⟩, hnf⟩
                      · exact ⟨Or.inr ⟨hne, hl⟩, hnf⟩
                  simpa [hLres] using upDerivesLitSet_restrict hsatL hupL
              have hratΨ : IsRAT Ψ (C.restrict α) :=
                isRAT_iff.2 ⟨p, lemma37_isRATFor_of_subsumes hsub hsum hratRes⟩
              exact hsingle (redStep_iff.2 (Or.inr (isRed_rat_iff.2 hratΨ)))
    obtain ⟨Ψ, N', hΨ, hN'le, hsub, -⟩ := hsim hderiv
    have hemptyΨ : Clause.empty ∈ Ψ :=
      hsub (CNF.mem_restrict.2 ⟨Clause.empty, hempty, PartialAssign.not_satisfiesClause_empty α,
        Clause.restrict_empty α⟩)
    change (N : ENat) = sizeRATMinus (guardH Γ) at hNeq
    rw [← hNeq, ← Nat.cast_mul, mul_comm]
    exact (sizeRedMinus_le_of_proof (redProofNoNewVars_iff.2 ⟨Ψ, hΨ, hemptyΨ⟩)).trans
      (Nat.cast_le.2 hN'le)

/-- Exponential-over-quadratic bound for the `BPHP` separation threshold (`n₀ = 10880`). -/
private theorem seven_mul_sq_le_two_pow_div {n : ℕ} (hn : 10880 ≤ n) :
    7 * n ^ 2 ≤ 2 ^ (n / 272) := by
  have hind : ∀ m ≥ 40, 7 * (272 * m + 271) ^ 2 ≤ 2 ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
      have hsq : (272 * (m + 1) + 271) ^ 2 ≤ 2 * (272 * m + 271) ^ 2 := by nlinarith
      calc 7 * (272 * (m + 1) + 271) ^ 2
          ≤ 7 * (2 * (272 * m + 271) ^ 2) := Nat.mul_le_mul_left 7 hsq
        _ = 2 * (7 * (272 * m + 271) ^ 2) := by ring
        _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (m + 1) := by rw [pow_succ]; ring
  have hm : 40 ≤ n / 272 := by omega
  have hle : n ≤ 272 * (n / 272) + 271 := by omega
  have hsq : n ^ 2 ≤ (272 * (n / 272) + 271) ^ 2 := Nat.pow_le_pow_left hle 2
  exact (Nat.mul_le_mul_left 7 hsq).trans (hind (n / 272) hm)

theorem bphp_guardH_ratMinus_lower {n k : ℕ} (hn : 10880 ≤ n) (h2k_gt : n < 2 ^ k)
    (h2k_le : 2 ^ k ≤ 2 * n) :
    (2 ^ (n / 272) : ENat) ≤ sizeRATMinus (guardH (BPHP k)) := by
  have hn1 : 1 ≤ n := by omega
  have hk_le : k ≤ 2 * n := (Nat.le_of_lt Nat.lt_two_pow_self).trans h2k_le
  have hvars : (BPHP k).vars.card + 1 ≤ 7 * n ^ 2 := by
    rw [vars_BPHP, Finset.card_image_of_injective _ (bphpVar_injective k), Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have h1 : (2 ^ k + 1) * k ≤ (2 * n + 1) * (2 * n) := Nat.mul_le_mul (by omega) hk_le
    nlinarith
  have hlow := bussThapen_sizeRATMinus_BPHP k
  have hmul := lemma46_sizeRATMinus_le_mul_guardH (BPHP k)
  by_cases htop : sizeRATMinus (guardH (BPHP k)) = ⊤
  · rw [htop]; exact le_top
  · obtain ⟨N, hNeq, -⟩ := exists_redProofNoNewVars_of_lt_top (lt_top_iff_ne_top.2 htop)
    change (N : ENat) = sizeRATMinus (guardH (BPHP k)) at hNeq
    rw [← hNeq] at hmul ⊢
    suffices hnat : 2 ^ (n / 272) ≤ N by exact_mod_cast hnat
    have hleENat : (2 ^ (2 ^ k / 136) : ENat) ≤ (((BPHP k).vars.card + 1) * N : ℕ) := by
      simpa [Nat.cast_mul] using hlow.trans hmul
    have hleNat : 2 ^ (2 ^ k / 136) ≤ ((BPHP k).vars.card + 1) * N := by exact_mod_cast hleENat
    have hdiv : n / 272 + n / 272 ≤ 2 ^ k / 136 := by omega
    have hpow2 : 2 ^ (n / 272) * 2 ^ (n / 272) ≤ 2 ^ (2 ^ k / 136) := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) hdiv
    have h7 := seven_mul_sq_le_two_pow_div hn
    have hprod : 7 * n ^ 2 * 2 ^ (n / 272) ≤ 7 * n ^ 2 * N := by
      calc 7 * n ^ 2 * 2 ^ (n / 272)
          ≤ 2 ^ (n / 272) * 2 ^ (n / 272) := Nat.mul_le_mul_right _ h7
        _ ≤ 2 ^ (2 ^ k / 136) := hpow2
        _ ≤ ((BPHP k).vars.card + 1) * N := hleNat
        _ ≤ 7 * n ^ 2 * N := Nat.mul_le_mul_right _ hvars
    exact Nat.le_of_mul_le_mul_left hprod (by positivity)

/-- **Theorem 47 (Section 5.2)**: `GER⁻` is exponentially separated from `RAT⁻`. -/
theorem theorem47_gerMinus_sep_ratMinus : ExpSeparated sizeGERMinus sizeRATMinus := by
  refine expSeparated_iff.2
    ⟨fun n => guardH (BPHP (Nat.log 2 n + 1)), 680, 4, 272, 10880, by omega, fun n hn => ?_⟩
  set k := Nat.log 2 n + 1
  have hk1 : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le _)
  have h2k_gt : n < 2 ^ k := Nat.lt_pow_succ_log_self (by decide) n
  have h2k_le : 2 ^ k ≤ 2 * n := by
    have := Nat.pow_log_le_self 2 (by omega : n ≠ 0)
    dsimp [k]; rw [pow_succ]; omega
  refine ⟨fun hsat => BPHP_not_satisfiable k (CNF.satisfiable_mono (subset_guardH _) hsat), ?_,
    bphp_guardH_ratMinus_lower hn h2k_gt h2k_le⟩
  refine (lemma45_sizeGERMinus_guardH_le (BPHP k)).trans ((sizeER_BPHP_le hk1).trans ?_)
  rw [Nat.cast_le]
  have hpow4 : (2 ^ k) ^ 4 ≤ (2 * n) ^ 4 := Nat.pow_le_pow_left h2k_le 4
  have h2n4 : (2 * n) ^ 4 = 16 * n ^ 4 := by ring
  have hn4 : 1 ≤ n ^ 4 := Nat.one_le_pow 4 n (by omega)
  omega

/-- Corollary (Abstract / Section 5.2): `GER⁻` is exponentially separated from `BC⁻`. -/
theorem gerMinus_sep_bcMinus : ExpSeparated sizeGERMinus sizeBCMinus :=
  theorem47_gerMinus_sep_ratMinus.mono_right sizeRATMinus_le_sizeBCMinus

/-- **Theorem 2 (Section 1.2 & Section 5.2)**: `RAT⁻` and `GER⁻` are incomparable under
polynomial-size simulation (each is exponentially separated from the other). -/
theorem theorem2_ratMinus_gerMinus_incomparable :
    ExpSeparated sizeRATMinus sizeGERMinus ∧ ExpSeparated sizeGERMinus sizeRATMinus :=
  ⟨theorem44_ratMinus_sep_gerMinus, theorem47_gerMinus_sep_ratMinus⟩


end Papers.lipics_itcs_2023_101
