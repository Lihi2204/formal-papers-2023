module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugene Goldberg, "Verification Of Partial
   Quantifier Elimination", arXiv:2303.14928, https://arxiv.org/abs/2303.14928. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_14928.VerPQE

/-!
# Example 1, Joint Non-Vacuity Witnesses, and Hypothesis Sharpness

Formalization of Example 1 (`exmp:pqe_exmp`, `main.tex:456-467`) of Eugene Goldberg,
*"Verification Of Partial Quantifier Elimination"* (`arXiv:2303.14928`), together with
unconditional non-degenerate joint-hypothesis witnesses for all headline theorems and sharpness
counterexamples.

## Main definitions

* `Papers.arxiv_2303_14928.ex1C1`, `ex1C2`, `ex1C3`, `ex1C4`, `ex1F`, `ex1G`, `ex1X`, `ex1Y`,
  `ex1H`: the clauses, formula, variable partition `X = {x₃, x₄}`, `Y = {y₁, y₂}`, and solution
  `H = y₁` of Example 1 (`exmp:pqe_exmp`, indexed by `1, 2, 3, 4 : ℕ`).
* `Papers.arxiv_2303_14928.remOnlyF`, `remOnlyG`, `remOnlyX`, `remOnlyY`, `remOnlyH`: a
  non-degenerate PQE instance with 3 variables and 2 clauses in `G` where every `G`-boundary point
  is `Y`-removable, witnessing the exact `|H| + |G|` SAT-call theorem.

## Main results

* `Papers.arxiv_2303_14928.ex1_isPQESolution`: **Example 1 (`exmp:pqe_exmp`)** — `H = y₁` is a
  solution to taking `{C₁}` out of `∃ {x₃, x₄} [F]`.
* `Papers.arxiv_2303_14928.ex1_has_removable_boundaryPoint` and
  `Papers.arxiv_2303_14928.ex1_has_unremovable_boundaryPoint`: Example 1 possesses both a
  `Y`-removable and a `Y`-unremovable `{C₁}`-boundary point.
* `Papers.arxiv_2303_14928.ex1_joint_nonvacuity`: unconditional joint-hypothesis inhabitation
  for Propositions 1–3, `chkRed`, and `verPQE`.
* `Papers.arxiv_2303_14928.remOnly_satCalls_eq_three`: concrete witness of
  `verPQESatCalls_eq_card_add_card` (`verPQESatCalls = 1 + 2 = 3`).
* `Papers.arxiv_2303_14928.prop2_sharpness_quantified_H` and
  `Papers.arxiv_2303_14928.ex1_empty_not_isPQESolution`: sharpness witnesses for Proposition 2.
* `Papers.arxiv_2303_14928.sec5_varBoundaryPoint_witness`: concrete non-degenerate witness for
  the Section 5 resolution theorem (`not_empty_mem_of_isProofWithout_of_isVarBoundaryPoint`).
-/

public section

namespace Papers.arxiv_2303_14928

open Cslib.Logic.PL Cslib.BitString

/-! ### Example 1 (`exmp:pqe_exmp`, `main.tex:456-467`) -/

/-- Clause `C₁ = ¬x₃ ∨ x₄` of Example 1 (`main.tex:459`). -/
@[expose]
def ex1C1 : SetClause ℕ := {(3, false), (4, true)}

/-- Clause `C₂ = y₁ ∨ x₃` of Example 1 (`main.tex:459`). -/
@[expose]
def ex1C2 : SetClause ℕ := {(1, true), (3, true)}

/-- Clause `C₃ = y₁ ∨ ¬x₄` of Example 1 (`main.tex:460`). -/
@[expose]
def ex1C3 : SetClause ℕ := {(1, true), (4, false)}

/-- Clause `C₄ = y₂ ∨ x₄` of Example 1 (`main.tex:460`). -/
@[expose]
def ex1C4 : SetClause ℕ := {(2, true), (4, true)}

/-- Formula `F = C₁ ∧ C₂ ∧ C₃ ∧ C₄` of Example 1 (`main.tex:458`). -/
@[expose]
def ex1F : Formula ℕ := {ex1C1, ex1C2, ex1C3, ex1C4}

/-- Clause subset `G = {C₁}` to take out of quantifiers in Example 1 (`main.tex:462`). -/
@[expose]
def ex1G : Formula ℕ := {ex1C1}

/-- Quantified variables `X = {x₃, x₄}` of Example 1 (`main.tex:461`). -/
@[expose]
def ex1X : Finset ℕ := {3, 4}

/-- Unquantified variables `Y = {y₁, y₂}` of Example 1 (`main.tex:461`). -/
@[expose]
def ex1Y : Finset ℕ := {1, 2}

/-- Solution `H = y₁` of Example 1 (`main.tex:465`). -/
@[expose]
def ex1H : Formula ℕ := {{(1, true)}}

/-- Helper: characterizing total-assignment satisfaction of `ex1F`. -/
private theorem ex1F_sat_iff (σ : ℕ → Bool) :
    ex1F.Sat σ ↔
      (σ 3 = false ∨ σ 4 = true) ∧
      (σ 1 = true ∨ σ 3 = true) ∧
      (σ 1 = true ∨ σ 4 = false) ∧
      (σ 2 = true ∨ σ 4 = true) := by
  simp [ex1F, ex1C1, ex1C2, ex1C3, ex1C4, ClauseSet.Sat, exists_or]

/-- Helper: characterizing total-assignment satisfaction of `ex1F \ ex1G`. -/
private theorem ex1F_sdiff_sat_iff (σ : ℕ → Bool) :
    (ex1F \ ex1G).Sat σ ↔
      (σ 1 = true ∨ σ 3 = true) ∧
      (σ 1 = true ∨ σ 4 = false) ∧
      (σ 2 = true ∨ σ 4 = true) := by
  have hsdiff : ex1F \ ex1G = {ex1C2, ex1C3, ex1C4} := by decide
  rw [hsdiff]
  simp [ex1C2, ex1C3, ex1C4, ClauseSet.Sat, exists_or]

/-- Helper: characterizing total-assignment satisfaction of `ex1H`. -/
private theorem ex1H_sat_iff (σ : ℕ → Bool) : ex1H.Sat σ ↔ σ 1 = true := by
  simp [ex1H, ClauseSet.Sat]

/-- **Example 1 (`exmp:pqe_exmp`, `main.tex:456-467`)**: `H = y₁` is a solution to taking `{C₁}`
out of `∃ {x₃, x₄} [F]`. -/
theorem ex1_isPQESolution : IsPQESolution ex1X ex1F ex1G ex1H := by
  rw [isPQESolution_iff_eval]
  intro σ
  rw [exSat_iff, exSat_iff, ex1H_sat_iff]
  constructor
  · rintro ⟨τ, hτ, hFτ⟩
    have hF' := (ex1F_sat_iff τ).1 hFτ
    have h1 : τ 1 = σ 1 := hτ 1 (by decide)
    have hσ1 : σ 1 = true := by
      rw [← h1]
      cases hτ1 : τ 1 <;> cases hτ3 : τ 3 <;> cases hτ4 : τ 4 <;> simp_all
    exact ⟨hσ1, τ, hτ, (ex1F_sdiff_sat_iff τ).2 ⟨hF'.2.1, hF'.2.2.1, hF'.2.2.2⟩⟩
  · rintro ⟨hσ1, -, -, -⟩
    refine ⟨fun v ↦ if v = 3 then false else if v = 4 then true else σ v, ?_, ?_⟩
    · intro v hv
      have h3 : v ≠ 3 := fun h ↦ hv (by simp [ex1X, h])
      have h4 : v ≠ 4 := fun h ↦ hv (by simp [ex1X, h])
      simp [h3, h4]
    · rw [ex1F_sat_iff]
      simp [hσ1]

/-- Example 1 has a `Y`-removable `{C₁}`-boundary point `(x₃ = 1, x₄ = 0, y₁ = 0, y₂ = 1)`. -/
theorem ex1_has_removable_boundaryPoint :
    ∃ p : PartialAssignment ℕ,
      IsBoundaryPointOn (ex1X ∪ ex1Y) ex1F ex1G p ∧ IsYRemovable ex1X ex1F p := by
  let σ : ℕ → Bool := fun v ↦ if v = 2 ∨ v = 3 then true else false
  let p := restrictAssignment (ex1X ∪ ex1Y) σ
  have hFvars : formulaVars ex1F ⊆ ex1X ∪ ex1Y := by decide
  have hGvars : formulaVars ex1G ⊆ ex1X ∪ ex1Y := by decide
  refine ⟨p, (isBoundaryPointOn_restrictAssignment_iff hFvars hGvars σ).2 ?_, ?_⟩
  · constructor
    · intro hG
      obtain ⟨l, hl, hlσ⟩ := hG ex1C1 (Finset.mem_singleton_self ex1C1)
      simp only [ex1C1, Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl <;> simp [σ] at hlσ
    · rw [ex1F_sdiff_sat_iff]
      simp [σ]
  · rw [isYRemovable_iff_not_isYUnremovable,
      isYUnremovable_iff_exSat hFvars (isFullAssignmentOn_restrictAssignment _ _)
        (agrees_restrictAssignment _ _), exSat_iff]
    rintro ⟨τ, hτ, hFτ⟩
    have hF' := (ex1F_sat_iff τ).1 hFτ
    have hτ1 : τ 1 = false := by
      have h1 := hτ 1 (by decide)
      simpa [σ] using h1
    cases hτ3 : τ 3 <;> cases hτ4 : τ 4 <;> simp_all

/-- Example 1 also has a `Y`-unremovable `{C₁}`-boundary point `(x₃ = 1, x₄ = 0, y₁ = 1, y₂ = 1)`.
-/
theorem ex1_has_unremovable_boundaryPoint :
    ∃ p : PartialAssignment ℕ,
      IsBoundaryPointOn (ex1X ∪ ex1Y) ex1F ex1G p ∧ IsYUnremovable ex1X ex1F p := by
  let σ : ℕ → Bool := fun v ↦ if v = 1 ∨ v = 2 ∨ v = 3 then true else false
  let p := restrictAssignment (ex1X ∪ ex1Y) σ
  have hFvars : formulaVars ex1F ⊆ ex1X ∪ ex1Y := by decide
  have hGvars : formulaVars ex1G ⊆ ex1X ∪ ex1Y := by decide
  refine ⟨p, (isBoundaryPointOn_restrictAssignment_iff hFvars hGvars σ).2 ?_, ?_⟩
  · constructor
    · intro hG
      obtain ⟨l, hl, hlσ⟩ := hG ex1C1 (Finset.mem_singleton_self ex1C1)
      simp only [ex1C1, Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl <;> simp [σ] at hlσ
    · rw [ex1F_sdiff_sat_iff]
      simp [σ]
  · rw [isYUnremovable_iff_exSat hFvars (isFullAssignmentOn_restrictAssignment _ _)
        (agrees_restrictAssignment _ _), exSat_iff]
    refine ⟨fun v ↦ if v = 3 then false else if v = 4 then true else σ v, ?_, ?_⟩
    · intro v hv
      have h3 : v ≠ 3 := fun h ↦ hv (by simp [ex1X, h])
      have h4 : v ≠ 4 := fun h ↦ hv (by simp [ex1X, h])
      simp [h3, h4]
    · rw [ex1F_sat_iff]
      simp [σ]

/-- **Unconditional joint-hypothesis non-vacuity witness** on Example 1 for Propositions 1–3,
`chkRed`, and `verPQE`. -/
theorem ex1_joint_nonvacuity :
    ex1G ⊆ ex1F ∧
      ex1G.Nonempty ∧
      (∀ C ∈ ex1G, IsQuantifiedClause ex1X C) ∧
      Disjoint ex1X ex1Y ∧
      formulaVars ex1F ⊆ ex1X ∪ ex1Y ∧
      formulaVars ex1H ⊆ ex1Y ∧
      Disjoint (formulaVars ex1H) ex1X ∧
      IsPQESolution ex1X ex1F ex1G ex1H ∧
      Implies ex1F ex1H ∧
      IsRedundantWith ex1X ex1F ex1G ex1H ∧
      chkRed ex1X ex1F ex1H ex1C1 = true ∧
      verPQE ex1X ex1F ex1G ex1H = true := by
  have hGF : ex1G ⊆ ex1F := by decide
  have hGne : ex1G.Nonempty := ⟨ex1C1, Finset.mem_singleton_self ex1C1⟩
  have hGq : ∀ C ∈ ex1G, IsQuantifiedClause ex1X C := by
    intro C hC
    rw [Finset.mem_singleton.1 hC]
    exact isQuantifiedClause_iff.2 ⟨(3, false), by decide, by decide⟩
  have hXY : Disjoint ex1X ex1Y := by decide
  have hFvars : formulaVars ex1F ⊆ ex1X ∪ ex1Y := by decide
  have hHvars : formulaVars ex1H ⊆ ex1Y := by decide
  have hHX : Disjoint (formulaVars ex1H) ex1X := by decide
  have hsol : IsPQESolution ex1X ex1F ex1G ex1H := ex1_isPQESolution
  have ⟨himp, hredW⟩ := (isPQESolution_iff hHX).1 hsol
  have hGH : Disjoint ex1G ex1H := disjoint_of_forall_isQuantifiedClause hGq hHX
  have hred : IsRedundant ex1X (ex1F ∪ ex1H) {ex1C1} :=
    (isRedundantWith_iff_isRedundant_union hHX hGH).1 hredW
  have hchk : chkRed ex1X ex1F ex1H ex1C1 = true :=
    (chkRed_eq_true_iff hHX (by decide) (hGq ex1C1 (Finset.mem_singleton_self ex1C1))).2 hred
  have hver : verPQE ex1X ex1F ex1G ex1H = true := (verPQE_eq_true_iff hGF hGq hHX).2 hsol
  exact ⟨hGF, hGne, hGq, hXY, hFvars, hHvars, hHX, hsol, himp, hredW, hchk, hver⟩

/-! ### Non-degenerate witness for the removable-only `|H| + |G|` SAT-call theorem -/

/-- Clause `x₁ ∨ y₃` of the removable-only witness instance. -/
@[expose]
def remOnlyC1 : SetClause ℕ := {(1, true), (3, true)}

/-- Clause `¬x₁ ∨ x₂ ∨ y₃` of the removable-only witness instance. -/
@[expose]
def remOnlyC2 : SetClause ℕ := {(1, false), (2, true), (3, true)}

/-- Clause `¬x₂ ∨ y₃` of the removable-only witness instance. -/
@[expose]
def remOnlyC3 : SetClause ℕ := {(2, false), (3, true)}

/-- Formula `F = C₁ ∧ C₂ ∧ C₃` whose `G`-boundary points are all `Y`-removable. -/
@[expose]
def remOnlyF : Formula ℕ := {remOnlyC1, remOnlyC2, remOnlyC3}

/-- Subset `G = {C₁, C₂}` of 2 quantified clauses to eliminate. -/
@[expose]
def remOnlyG : Formula ℕ := {remOnlyC1, remOnlyC2}

/-- Quantified variables `X = {x₁, x₂}`. -/
@[expose]
def remOnlyX : Finset ℕ := {1, 2}

/-- Unquantified variable `Y = {y₃}`. -/
@[expose]
def remOnlyY : Finset ℕ := {3}

/-- PQE solution `H = {y₃}`. -/
@[expose]
def remOnlyH : Formula ℕ := {{(3, true)}}

/-- Helper: total-assignment characterization of `remOnlyF`. -/
private theorem remOnlyF_sat_iff (σ : ℕ → Bool) :
    remOnlyF.Sat σ ↔
      (σ 1 = true ∨ σ 3 = true) ∧
      (σ 1 = false ∨ σ 2 = true ∨ σ 3 = true) ∧
      (σ 2 = false ∨ σ 3 = true) := by
  simp [remOnlyF, remOnlyC1, remOnlyC2, remOnlyC3, ClauseSet.Sat, exists_or]

/-- **Concrete witness for Subsection 3.3 (`verPQESatCalls_eq_card_add_card`)**: on the
non-degenerate 3-variable, 2-eliminated-clause instance `remOnlyF`, there exists a `Y`-removable
`G`-boundary point, zero `Y`-unremovable `G`-boundary points, `H = {y₃}` is a valid PQE solution,
and `VerPQE` verifies it in exact total `|H| + |G| = 1 + 2 = 3` SAT calls. -/
theorem remOnly_satCalls_eq_three :
    (∃ p : PartialAssignment ℕ,
        IsBoundaryPoint remOnlyF remOnlyG p ∧ IsYRemovable remOnlyX remOnlyF p) ∧
      IsPQESolution remOnlyX remOnlyF remOnlyG remOnlyH ∧
      verPQE remOnlyX remOnlyF remOnlyG remOnlyH = true ∧
      verPQESatCalls remOnlyX remOnlyF remOnlyG remOnlyH = 3 := by
  have hGF : remOnlyG ⊆ remOnlyF := by decide
  have hGq : ∀ C ∈ remOnlyG, IsQuantifiedClause remOnlyX C := by
    intro C hC
    simp only [remOnlyG, Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl
    · exact isQuantifiedClause_iff.2 ⟨(1, true), by decide, by decide⟩
    · exact isQuantifiedClause_iff.2 ⟨(1, false), by decide, by decide⟩
  have hHX : Disjoint (formulaVars remOnlyH) remOnlyX := by decide
  have hF_imp_3 : ∀ σ : ℕ → Bool, remOnlyF.Sat σ → σ 3 = true := by
    intro σ hsat
    have h := (remOnlyF_sat_iff σ).1 hsat
    cases h1 : σ 1 <;> cases h2 : σ 2 <;> cases h3 : σ 3 <;> simp_all
  have hsdiff : remOnlyF \ remOnlyG = {remOnlyC3} := by decide
  have hsol : IsPQESolution remOnlyX remOnlyF remOnlyG remOnlyH := by
    rw [isPQESolution_iff_eval]
    intro σ
    rw [exSat_iff, exSat_iff, hsdiff]
    have hHsat : remOnlyH.Sat σ ↔ σ 3 = true := by simp [remOnlyH, ClauseSet.Sat]
    rw [hHsat]
    constructor
    · rintro ⟨τ, hτ, hFτ⟩
      have h3 : τ 3 = true := hF_imp_3 τ hFτ
      have hσ3 : σ 3 = true := (hτ 3 (by decide)).symm.trans h3
      refine ⟨hσ3, τ, hτ, ?_⟩
      simp [remOnlyC3, ClauseSet.Sat, exists_or, h3]
    · rintro ⟨hσ3, -, -, -⟩
      refine ⟨σ, fun _ _ ↦ rfl, (remOnlyF_sat_iff σ).2 ?_⟩
      simp [hσ3]
  have hnoUnrem : ∀ p : PartialAssignment ℕ,
      IsBoundaryPoint remOnlyF remOnlyG p → ¬ IsYUnremovable remOnlyX remOnlyF p := by
    intro p hbp hunrem
    rcases isBoundaryPointOn_iff.1 (isBoundaryPoint_iff.1 hbp) with ⟨hfull, hGfals, -⟩
    let σ : ℕ → Bool := p.fill (fun _ ↦ false)
    have hag : p.Agrees σ := PartialAssignment.agrees_fill p _
    have hdomG : ∀ v ∈ formulaVars remOnlyG, (p v).isSome :=
      fun v hv ↦ hfull.isSome_of_mem (formulaVars_subset_of_subset hGF hv)
    have hnotG : ¬ remOnlyG.Sat σ := (formulaFalsified_iff_not_sat hdomG hag).1 hGfals
    have hσ3 : σ 3 = false := by
      by_contra hne
      have h3 : σ 3 = true := Bool.eq_true_of_not_eq_false hne
      apply hnotG
      intro C hC
      simp only [remOnlyG, Finset.mem_insert, Finset.mem_singleton] at hC
      rcases hC with rfl | rfl
      · exact ⟨(3, true), by decide, h3⟩
      · exact ⟨(3, true), by decide, h3⟩
    have hExF : ExSat remOnlyX remOnlyF σ :=
      (isYUnremovable_iff_exSat Finset.Subset.rfl hfull hag).1 hunrem
    obtain ⟨τ, hτ, hFτ⟩ := exSat_iff.1 hExF
    have hτ3 : τ 3 = true := hF_imp_3 τ hFτ
    have h3eq : τ 3 = σ 3 := hτ 3 (by decide)
    rw [hτ3, hσ3] at h3eq
    exact Bool.noConfusion h3eq
  have hbpWitness : ∃ p : PartialAssignment ℕ,
      IsBoundaryPoint remOnlyF remOnlyG p ∧ IsYRemovable remOnlyX remOnlyF p := by
    let σ0 : ℕ → Bool := fun _ ↦ false
    let p0 := restrictAssignment (formulaVars remOnlyF) σ0
    have hbp0 : IsBoundaryPoint remOnlyF remOnlyG p0 := by
      rw [isBoundaryPoint_iff,
        isBoundaryPointOn_restrictAssignment_iff Finset.Subset.rfl
          (formulaVars_subset_of_subset hGF)]
      refine ⟨?_, ?_⟩
      · intro hG
        obtain ⟨l, hl, hlσ⟩ := hG remOnlyC1 (by decide)
        simp only [remOnlyC1, Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl <;> simp [σ0] at hlσ
      · rw [hsdiff]
        simp [remOnlyC3, ClauseSet.Sat, σ0]
    exact ⟨p0, hbp0, (isYRemovable_iff_not_isYUnremovable _ _ _).2 (hnoUnrem p0 hbp0)⟩
  obtain ⟨hver, hcalls⟩ := verPQESatCalls_eq_card_add_card hGF hGq hHX hsol hnoUnrem
  have hcard : remOnlyH.card + remOnlyG.card = 3 := by decide
  exact ⟨hbpWitness, hsol, hver, hcalls.trans hcard⟩

/-! ### Sharpness witnesses for Proposition 2 and Section 5 -/

/-- **Hypothesis sharpness for Proposition 2 (`prop:main`)**: without `Disjoint (formulaVars H) X`,
`Implies F H ∧ IsRedundantWith X F G H` does not imply `IsPQESolution X F G H`. -/
theorem prop2_sharpness_quantified_H :
    ∃ (X : Finset ℕ) (F G H : Formula ℕ),
      G ⊆ F ∧ Implies F H ∧ IsRedundantWith X F G H ∧ ¬ IsPQESolution X F G H := by
  let X : Finset ℕ := {0}
  let F : Formula ℕ := {{(0, true)}}
  have hExF : ∀ σ : ℕ → Bool, ExSat X F σ := fun σ ↦
    exSat_iff.2 ⟨Function.update σ 0 true,
      fun v hv ↦ Function.update_of_ne (by simpa [X] using hv) true σ,
      by simp [F, ClauseSet.Sat]⟩
  refine ⟨X, F, F, F, Finset.Subset.rfl, implies_refl F, ?_, ?_⟩
  · rw [isRedundantWith_iff_eval]
    intro σ
    simp only [Finset.sdiff_self]
    have hExEmp : ExSat X (∅ : Formula ℕ) σ := exSat_of_sat (sat_empty σ)
    simp [hExF σ, hExEmp]
  · intro hsol
    have h0 := (isPQESolution_iff_eval.1 hsol (fun _ ↦ false)).1 (hExF (fun _ ↦ false))
    simp [F, ClauseSet.Sat] at h0

/-- **Necessity of Proposition 2(b)** on Example 1: the tautology `H = ∅` is implied by `ex1F` and
mentions no quantified variables, yet fails redundancy and is rejected by `verPQE`. -/
theorem ex1_empty_not_isPQESolution :
    Disjoint (formulaVars (∅ : Formula ℕ)) ex1X ∧
      Implies ex1F ∅ ∧
      ¬ IsPQESolution ex1X ex1F ex1G ∅ ∧
      verPQE ex1X ex1F ex1G ∅ = false := by
  have hHX : Disjoint (formulaVars (∅ : Formula ℕ)) ex1X := by simp
  have himp : Implies ex1F ∅ := implies_iff.2 fun σ _ ↦ sat_empty σ
  have hnotSol : ¬ IsPQESolution ex1X ex1F ex1G ∅ := by
    intro hsol
    have hσ := (isPQESolution_iff_eval.1 hsol (fun v ↦ if v = 2 then true else false)).2
    have hExFG : ExSat ex1X (ex1F \ ex1G) (fun v ↦ if v = 2 then true else false) := by
      refine exSat_iff.2 ⟨fun v ↦ if v = 2 ∨ v = 3 then true else false, ?_, ?_⟩
      · intro v hv
        have h3 : v ≠ 3 := fun h ↦ hv (by simp [ex1X, h])
        simp [h3]
      · rw [ex1F_sdiff_sat_iff]
        simp
    obtain ⟨τ, hτ, hFτ⟩ := exSat_iff.1 (hσ ⟨sat_empty _, hExFG⟩)
    have hF' := (ex1F_sat_iff τ).1 hFτ
    have hτ1 : τ 1 = false := by simpa using hτ 1 (by decide)
    cases hτ3 : τ 3 <;> cases hτ4 : τ 4 <;> simp_all
  have hGF : ex1G ⊆ ex1F := by decide
  have hGq : ∀ C ∈ ex1G, IsQuantifiedClause ex1X C := by
    intro C hC
    rw [Finset.mem_singleton.1 hC]
    exact isQuantifiedClause_iff.2 ⟨(3, false), by decide, by decide⟩
  have hfalse : verPQE ex1X ex1F ex1G ∅ = false :=
    Bool.eq_false_iff.2 fun ht ↦ hnotSol ((verPQE_eq_true_iff hGF hGq hHX).1 ht)
  exact ⟨hHX, himp, hnotSol, hfalse⟩

/-- **Concrete non-degenerate witness for the Section 5 resolution theorem**: the unsatisfiable
2-variable CNF `(x₀ ∨ x₁) ∧ (¬x₀ ∨ x₁) ∧ (¬x₁)` has a resolution refutation, has a boundary point
with respect to variable `0`, and admits no resolution refutation avoiding resolutions on `0`. -/
theorem sec5_varBoundaryPoint_witness :
    let φ : CNF ℕ := [[(0, true), (1, true)], [(0, false), (1, true)], [(1, false)]]
    (∃ ls, φ.IsProof ls ∧ [] ∈ ls) ∧
      (∃ σ, IsVarBoundaryPoint φ 0 σ) ∧
      (∀ ls, IsProofWithout φ 0 ls → [] ∉ ls) := by
  intro φ
  have hbp : IsVarBoundaryPoint φ 0 (fun _ ↦ false) := by
    rw [isVarBoundaryPoint_iff]
    intro c hc hfalse
    simp only [φ, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact ⟨true, by decide⟩
    · simp [Clause.eval] at hfalse
    · simp [Clause.eval] at hfalse
  have href : ∃ ls, φ.IsProof ls ∧ [] ∈ ls := by
    let c1 : Clause ℕ := [(0, true), (1, true)]
    let c2 : Clause ℕ := [(0, false), (1, true)]
    let c3 : Clause ℕ := [(1, false)]
    let r0 : Clause ℕ := c1.resolvent c2 0
    let r1 : Clause ℕ := r0.resolvent c3 1
    have h0 : φ.IsProof [c3, c2, c1] :=
      CNF.IsProof.nil.mem (by simp [φ, c1]) |>.mem (by simp [φ, c2]) |>.mem (by simp [φ, c3])
    have h1 : φ.IsProof (r0 :: [c3, c2, c1]) :=
      h0.resolvent 0 (by simp) (by simp) (by simp [c1]) (by simp [c2])
    have h2 : φ.IsProof (r1 :: r0 :: [c3, c2, c1]) :=
      h1.resolvent 1 (by simp) (by simp) (by decide) (by simp [c3])
    have hr1 : r1 = [] := by decide
    exact ⟨r1 :: r0 :: [c3, c2, c1], h2, hr1 ▸ List.mem_cons_self⟩
  exact ⟨href, ⟨fun _ ↦ false, hbp⟩, fun ls hls ↦
    not_empty_mem_of_isProofWithout_of_isVarBoundaryPoint hbp hls⟩

end Papers.arxiv_2303_14928

end
