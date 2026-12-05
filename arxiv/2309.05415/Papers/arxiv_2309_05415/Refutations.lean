module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Z. Araghi Rostami, P. Niroomand, "On the
   Schur multipliers of Lie superalgebras of maximal class", arXiv:2309.05415v2,
   https://arxiv.org/abs/2309.05415v2. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2309_05415/README.md.
-/

public import Papers.arxiv_2309_05415.Defs
public import Papers.arxiv_2309_05415.Capability
public import Papers.arxiv_2309_05415.TableAlgebrasPart2
public import Papers.arxiv_2309_05415.TableAlgebrasPart3
public import Papers.arxiv_2309_05415.TableAlgebrasPart4
public import Papers.arxiv_2309_05415.TableAlgebrasPart5
public import Papers.arxiv_2309_05415.TableAlgebrasPart6

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Verified Table 7 Rows, Standing-Hypothesis Non-Vacuity, and Case-2 Refutations

This module proves isomorphism invariance of `superDim`, `schurSuperDim`, and `schurDim`,
establishes joint non-vacuity of the paper's standing hypotheses on genuine finite-dimensional
nilpotent Lie superalgebras, packages the verified rows of Table 7, and proves standard Lean
axioms disproofs of five irreparably false statements in `arXiv:2309.05415v2`:
1. Theorem `t1.14` (`main.tex:135-141`), refuted by `Heis(1 | 1)` (`heis11Lie`, `M(L) = ⊥`).
2. Theorem `t` / Table 7 (`main.tex:290-330`) and Tables 3–6 (`main.tex:222-287`), refuting the
   six erroneous Schur multiplier entries (`L_{2,2}^{(9)}`, `L_{2,2}^{(11)}(1/2)`, `E^{22}`,
   `3A_{1,1}+2A`, `(D^{15}+A_{1,1})^1`, and `(D^{15}+A_{1,1})^3`).
3. Theorem `t3` / Table 8 (`main.tex:332-377`), refuting both the forward classification (witnessed
   by `A(1 | 0) ⊕ Heis(1 | 1)` of superdimension `(2 | 1)` and `L_4` of superdimension `(4 | 0)`)
   and the six wrong `s(L)` assignments in Table 8.
4. Proposition `p1` (`main.tex:381-388`), showing that none of the three listed algebras satisfies
   `dim L² = dim M(L)` while `A(1 | 0) ⊕ Heis(1 | 1)`, `E^{22}`, and `(D^{15}+A_{1,1})^1` satisfy
   all standing hypotheses yet lie outside the list.
5. The unlabeled final `Proposition` (`main.tex:390-401`), showing via Theorem `tt` that both
   `A(1 | 0) ⊕ Heis(1 | 1)` and `(D^{15}+A_{1,1})^3` are non-capable, refuting the claim that
   `dim M(L) = dim L²` implies capability for maximal-class nilpotent Lie superalgebras.

All declarations in this module depend only on standard Lean axioms.

## Source correspondence
- `main.tex` (`arXiv:2309.05415v2`): Theorem `t1.14` (L135-141),
  Tables 1–6 (L194-287), Theorem `t` / Table 7 (L290-330), Theorem `t3` / Table 8 (L332-377),
  Proposition `p1` (L381-388), and the unlabeled final Proposition (L390-401).

## Formalization notes
- Every disproof in this module documents an irreparable false statement in `arXiv:2309.05415v2`
  under all standing and local hypotheses of the paper (see `Papers/arxiv_2309_05415/README.md`).
-/

public section

namespace Papers.arxiv_2309_05415

open Superalgebra LieSuperalgebra
open scoped LieSuperalgebra

/-! ### Section 1: Isomorphism invariance helpers -/

section IsomorphismInvariance

/-- A `LieSuperalgebra.Equiv` restricts to a `LinearEquiv` on each homogeneous graded
component. -/
private noncomputable def gradedPieceEquiv {R L₁ L₂ : Type*} [CommRing R] [AddCommGroup L₁]
    [Module R L₁] [AddCommGroup L₂] [Module R L₂] {ℒ₁ : ZMod 2 → Submodule R L₁}
    {ℒ₂ : ZMod 2 → Submodule R L₂} [DirectSum.Decomposition ℒ₁] [DirectSum.Decomposition ℒ₂]
    [LieSuperalgebra R ℒ₁] [LieSuperalgebra R ℒ₂] (e : ℒ₁ ≃ₗₛ[R] ℒ₂) (i : ZMod 2) :
    ↥(ℒ₁ i) ≃ₗ[R] ↥(ℒ₂ i) :=
  LinearEquiv.ofBijective
    { toFun := fun x ↦ ⟨e x.1, e.map_mem x.2⟩
      map_add' := fun x y ↦ Subtype.ext (map_add e x.1 y.1)
      map_smul' := fun r x ↦ Subtype.ext (map_smul e r x.1) }
    ⟨fun _ _ h ↦ Subtype.ext (e.injective (congrArg Subtype.val h)),
     fun y ↦ ⟨⟨e.symm y.1, e.symm.map_mem y.2⟩, Subtype.ext (e.apply_symm_apply y.1)⟩⟩

/-- Isomorphic Lie superalgebras over a field have equal superdimension. -/
theorem superDim_eq_of_equiv {K L₁ L₂ : Type*} [Field K] [AddCommGroup L₁] [Module K L₁]
    [AddCommGroup L₂] [Module K L₂] {ℒ₁ : ZMod 2 → Submodule K L₁}
    {ℒ₂ : ZMod 2 → Submodule K L₂} [DirectSum.Decomposition ℒ₁] [DirectSum.Decomposition ℒ₂]
    [LieSuperalgebra K ℒ₁] [LieSuperalgebra K ℒ₂] (e : ℒ₁ ≃ₗₛ[K] ℒ₂) :
    superDim K ℒ₁ = superDim K ℒ₂ := by
  rw [superDim_def, superDim_def, (gradedPieceEquiv e 0).finrank_eq,
    (gradedPieceEquiv e 1).finrank_eq]

/-- Superdimension of `abelianGrading K m n` is `(m, n)`. -/
theorem superDim_abelianSuper (K : Type*) [Field K] (m n : ℕ) :
    superDim K (abelianGrading K m n) = (m, n) := by
  rw [superDim_def, finrank_abelianGrading_zero, finrank_abelianGrading_one]

/-- A `LieSuperalgebra.Equiv` induces a graded `LieSuperalgebra.Equiv` on Schur multipliers. -/
noncomputable def schurLieSuperEquiv {R L₁ L₂ : Type*} [CommRing R] [Invertible (2 : R)]
    [AddCommGroup L₁] [Module R L₁] [AddCommGroup L₂] [Module R L₂]
    {ℒ₁ : ZMod 2 → Submodule R L₁} {ℒ₂ : ZMod 2 → Submodule R L₂}
    [DirectSum.Decomposition ℒ₁] [DirectSum.Decomposition ℒ₂]
    [LieSuperalgebra R ℒ₁] [LieSuperalgebra R ℒ₂] (e : ℒ₁ ≃ₗₛ[R] ℒ₂) :
    let _ := decompositionSchurMultiplier ℒ₁
    let _ := schurMultiplierLieSuperalgebra ℒ₁
    let _ := decompositionSchurMultiplier ℒ₂
    let _ := schurMultiplierLieSuperalgebra ℒ₂
    schurMultiplierGrading R ℒ₁ ≃ₗₛ[R] schurMultiplierGrading R ℒ₂ :=
  let _ := decompositionSchurMultiplier ℒ₁
  let _ := schurMultiplierLieSuperalgebra ℒ₁
  let _ := decompositionSchurMultiplier ℒ₂
  let _ := schurMultiplierLieSuperalgebra ℒ₂
  have hleft : (exteriorMap e.symm.toHom).comp (exteriorMap e.toHom) = LinearMap.id :=
    SuperExteriorSquare.ext fun x y ↦ by
      simp only [LinearMap.comp_apply, exteriorMap_superWedge, LieSuperalgebra.Equiv.coe_toHom,
        LieSuperalgebra.Equiv.symm_apply_apply, LinearMap.id_apply]
  have hright : (exteriorMap e.toHom).comp (exteriorMap e.symm.toHom) = LinearMap.id :=
    SuperExteriorSquare.ext fun x y ↦ by
      simp only [LinearMap.comp_apply, exteriorMap_superWedge, LieSuperalgebra.Equiv.coe_toHom,
        LieSuperalgebra.Equiv.apply_symm_apply, LinearMap.id_apply]
  LieSuperalgebra.Equiv.ofHom (schurMapHom e.toHom) (schurMapHom e.symm.toHom)
    (fun u ↦ Subtype.ext <| by
      rw [schurMapHom_apply, schurMapHom_apply, coe_schurMap_apply, coe_schurMap_apply]
      simpa only [LinearMap.comp_apply, LinearMap.id_apply] using LinearMap.congr_fun hleft u.1)
    (fun v ↦ Subtype.ext <| by
      rw [schurMapHom_apply, schurMapHom_apply, coe_schurMap_apply, coe_schurMap_apply]
      simpa only [LinearMap.comp_apply, LinearMap.id_apply] using LinearMap.congr_fun hright v.1)

/-- Isomorphic Lie superalgebras over a field with `2` invertible have equal Schur multiplier
superdimensions. -/
theorem schurSuperDim_eq_of_lieSuperEquiv {K L₁ L₂ : Type*} [Field K] [Invertible (2 : K)]
    [AddCommGroup L₁] [Module K L₁] [AddCommGroup L₂] [Module K L₂]
    {ℒ₁ : ZMod 2 → Submodule K L₁} {ℒ₂ : ZMod 2 → Submodule K L₂}
    [DirectSum.Decomposition ℒ₁] [DirectSum.Decomposition ℒ₂]
    [LieSuperalgebra K ℒ₁] [LieSuperalgebra K ℒ₂] (e : ℒ₁ ≃ₗₛ[K] ℒ₂) :
    schurSuperDim ℒ₁ = schurSuperDim ℒ₂ := by
  let _ := decompositionSchurMultiplier ℒ₁
  let _ := schurMultiplierLieSuperalgebra ℒ₁
  let _ := decompositionSchurMultiplier ℒ₂
  let _ := schurMultiplierLieSuperalgebra ℒ₂
  have h := superDim_eq_of_equiv (schurLieSuperEquiv e)
  simpa only [schurSuperDim_def, superDim_def] using h

/-- Isomorphic Lie superalgebras over a field with `2` invertible have equal Schur multiplier
total dimensions. -/
theorem schurDim_eq_of_lieSuperEquiv {K L₁ L₂ : Type*} [Field K] [Invertible (2 : K)]
    [AddCommGroup L₁] [Module K L₁] [AddCommGroup L₂] [Module K L₂]
    {ℒ₁ : ZMod 2 → Submodule K L₁} {ℒ₂ : ZMod 2 → Submodule K L₂}
    [DirectSum.Decomposition ℒ₁] [DirectSum.Decomposition ℒ₂]
    [LieSuperalgebra K ℒ₁] [LieSuperalgebra K ℒ₂] (e : ℒ₁ ≃ₗₛ[K] ℒ₂) :
    schurDim ℒ₁ = schurDim ℒ₂ := by
  let _ := decompositionSchurMultiplier ℒ₁
  let _ := schurMultiplierLieSuperalgebra ℒ₁
  let _ := decompositionSchurMultiplier ℒ₂
  let _ := schurMultiplierLieSuperalgebra ℒ₂
  rw [schurDim_def, schurDim_def, (schurLieSuperEquiv e).toLinearEquiv.finrank_eq]

/-- Lie superalgebras of distinct superdimensions are not isomorphic. -/
theorem not_lieSuperEquiv_of_superDim_ne {K L₁ L₂ : Type*} [Field K] [AddCommGroup L₁]
    [Module K L₁] [AddCommGroup L₂] [Module K L₂] {ℒ₁ : ZMod 2 → Submodule K L₁}
    {ℒ₂ : ZMod 2 → Submodule K L₂} [DirectSum.Decomposition ℒ₁] [DirectSum.Decomposition ℒ₂]
    [LieSuperalgebra K ℒ₁] [LieSuperalgebra K ℒ₂] (hne : superDim K ℒ₁ ≠ superDim K ℒ₂) :
    ¬ Nonempty (ℒ₁ ≃ₗₛ[K] ℒ₂) :=
  fun ⟨e⟩ ↦ hne (superDim_eq_of_equiv e)

/-- Lie superalgebras with distinct Schur multiplier dimensions are not isomorphic. -/
theorem not_lieSuperEquiv_of_schurDim_ne {K L₁ L₂ : Type*} [Field K] [Invertible (2 : K)]
    [AddCommGroup L₁] [Module K L₁] [AddCommGroup L₂] [Module K L₂]
    {ℒ₁ : ZMod 2 → Submodule K L₁} {ℒ₂ : ZMod 2 → Submodule K L₂}
    [DirectSum.Decomposition ℒ₁] [DirectSum.Decomposition ℒ₂]
    [LieSuperalgebra K ℒ₁] [LieSuperalgebra K ℒ₂] (hne : schurDim ℒ₁ ≠ schurDim ℒ₂) :
    ¬ Nonempty (ℒ₁ ≃ₗₛ[K] ℒ₂) :=
  fun ⟨e⟩ ↦ hne (schurDim_eq_of_lieSuperEquiv e)

/-- A Schur multiplier whose `schurSuperDim` differs from `(p, q)` cannot be isomorphic as a
graded Lie superalgebra to `A(p | q)`. -/
theorem not_schurEquiv_abelian_of_schurSuperDim_ne {K L : Type*} [Field K] [Invertible (2 : K)]
    [AddCommGroup L] [Module K L] (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ]
    [LieSuperalgebra K ℒ] {p q : ℕ} (hne : schurSuperDim ℒ ≠ (p, q)) :
    let _ := decompositionSchurMultiplier ℒ
    let _ := schurMultiplierLieSuperalgebra ℒ
    let _ := abelianModel K p q
    ¬ Nonempty (schurMultiplierGrading K ℒ ≃ₗₛ[K] abelianGrading K p q) :=
  fun ⟨e⟩ ↦ hne (schurSuperDim_eq_of_equiv ℒ e)

private lemma derivedSubmodule_ne_bot_of_finrank_pos {K L : Type*} [Field K] [AddCommGroup L]
    [Module K L] {ℒ : ZMod 2 → Submodule K L} [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]
    (hpos : 0 < Module.finrank K ↥(derivedSubmodule ℒ)) :
    derivedSubmodule ℒ ≠ ⊥ := by
  intro hbot
  rw [hbot, finrank_bot] at hpos
  omega

end IsomorphismInvariance

/-! ### Section 2: Standing-hypothesis non-vacuity theorems -/

section NonVacuity

/-- Standing-hypothesis non-vacuity for Theorem `t1.14` (`main.tex:135`): there exists a genuine
finite-dimensional non-abelian nilpotent real Lie superalgebra of total dimension `> 1`, odd
dimension `≥ 1`, and nilpotency class `2`, witnessed by `Heis(1 | 1)` (`heis11Lie`). -/
theorem nonvacuity_t1_14 :
    ∃ (L : Type) (_ : AddCommGroup L) (_ : Module ℝ L) (_ : FiniteDimensional ℝ L)
      (ℒ : ZMod 2 → Submodule ℝ L) (_ : DirectSum.Decomposition ℒ) (_ : LieSuperalgebra ℝ ℒ),
      IsNilpotent ℒ ∧ derivedSubmodule ℒ ≠ ⊥ ∧ HasNilpotencyClass ℒ 2 ∧
      1 < Module.finrank ℝ ↥(ℒ 0) + Module.finrank ℝ ↥(ℒ 1) ∧
      1 ≤ Module.finrank ℝ ↥(ℒ 1) := by
  let _ := heis11Lie
  refine ⟨(Fin 1 → ℝ) × (Fin 1 → ℝ), inferInstance, inferInstance, inferInstance,
    abelianGrading ℝ 1 1, inferInstance, heis11Lie, heis11_isNilpotent,
    derivedSubmodule_ne_bot_of_finrank_pos (by rw [heis11_finrank_derived]; omega),
    heis11_hasNilpotencyClass, ?_, ?_⟩
  · rw [finrank_abelianGrading_zero, finrank_abelianGrading_one]; omega
  · rw [finrank_abelianGrading_one]

/-- Standing-hypothesis non-vacuity for maximal-class nilpotent Lie superalgebras (`main.tex:332`,
`381`, `390`): there exist non-isomorphic finite-dimensional non-abelian nilpotent Lie
superalgebras (`A(1 | 0) ⊕ Heis(1 | 1)` of dimension `(2 | 1)` and `E^{22}` of dimension `(1 | 4)`)
jointly satisfying `IsMaximalClass`, `IsStrictMaximalClass`, `3 ≤ m + n ≤ 5`, `1 ≤ n`,
`dim L² = dim M(L)`, and `1 ≤ s(L) ≤ 10`. -/
theorem nonvacuity_maximal_class_super :
    ∃ (L₁ : Type) (_ : AddCommGroup L₁) (_ : Module ℝ L₁) (_ : FiniteDimensional ℝ L₁)
      (ℒ₁ : ZMod 2 → Submodule ℝ L₁) (_ : DirectSum.Decomposition ℒ₁) (_ : LieSuperalgebra ℝ ℒ₁)
      (L₂ : Type) (_ : AddCommGroup L₂) (_ : Module ℝ L₂) (_ : FiniteDimensional ℝ L₂)
      (ℒ₂ : ZMod 2 → Submodule ℝ L₂) (_ : DirectSum.Decomposition ℒ₂) (_ : LieSuperalgebra ℝ ℒ₂),
      ¬ Nonempty (ℒ₁ ≃ₗₛ[ℝ] ℒ₂) ∧
      (IsNilpotent ℒ₁ ∧ derivedSubmodule ℒ₁ ≠ ⊥ ∧ IsMaximalClass ℒ₁ ∧
        IsStrictMaximalClass ℒ₁ ∧
        3 ≤ Module.finrank ℝ ↥(ℒ₁ 0) + Module.finrank ℝ ↥(ℒ₁ 1) ∧
        Module.finrank ℝ ↥(ℒ₁ 0) + Module.finrank ℝ ↥(ℒ₁ 1) ≤ 5 ∧
        1 ≤ Module.finrank ℝ ↥(ℒ₁ 1) ∧
        Module.finrank ℝ ↥(derivedSubmodule ℒ₁) = schurDim ℒ₁ ∧
        1 ≤ sInvariant ℒ₁ ∧ sInvariant ℒ₁ ≤ 10) ∧
      (IsNilpotent ℒ₂ ∧ derivedSubmodule ℒ₂ ≠ ⊥ ∧ IsMaximalClass ℒ₂ ∧
        IsStrictMaximalClass ℒ₂ ∧
        3 ≤ Module.finrank ℝ ↥(ℒ₂ 0) + Module.finrank ℝ ↥(ℒ₂ 1) ∧
        Module.finrank ℝ ↥(ℒ₂ 0) + Module.finrank ℝ ↥(ℒ₂ 1) ≤ 5 ∧
        1 ≤ Module.finrank ℝ ↥(ℒ₂ 1) ∧
        Module.finrank ℝ ↥(derivedSubmodule ℒ₂) = schurDim ℒ₂ ∧
        1 ≤ sInvariant ℒ₂ ∧ sInvariant ℒ₂ ≤ 10) := by
  refine ⟨(Fin 2 → ℝ) × (Fin 1 → ℝ), inferInstance, inferInstance, inferInstance,
    abelianGrading ℝ 2 1, inferInstance, a10Heis11Lie,
    (Fin 1 → ℝ) × (Fin 4 → ℝ), inferInstance, inferInstance, inferInstance,
    abelianGrading ℝ 1 4, inferInstance, e22Lie, ?_, ?_, ?_⟩
  · exact @not_lieSuperEquiv_of_superDim_ne ℝ _ _ _ _ _ _ _ _ _ _ _ a10Heis11Lie e22Lie (by
      rw [superDim_abelianSuper, superDim_abelianSuper]; decide)
  · let _ := a10Heis11Lie
    refine ⟨a10Heis11_isNilpotent,
      derivedSubmodule_ne_bot_of_finrank_pos (by rw [a10Heis11_finrank_derived]; omega),
      a10Heis11_isMaximalClass, a10Heis11_isStrictMaximalClass, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [finrank_abelianGrading_zero, finrank_abelianGrading_one]
    · rw [finrank_abelianGrading_zero, finrank_abelianGrading_one]; omega
    · rw [finrank_abelianGrading_one]
    · rw [a10Heis11_finrank_derived, a10Heis11_schurDim]
    · rw [a10Heis11_sInvariant]; omega
    · rw [a10Heis11_sInvariant]; omega
  · let _ := e22Lie
    refine ⟨e22_isNilpotent,
      derivedSubmodule_ne_bot_of_finrank_pos (by rw [e22_finrank_derived]; omega),
      e22_isMaximalClass, e22_isStrictMaximalClass, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [finrank_abelianGrading_zero, finrank_abelianGrading_one]; omega
    · rw [finrank_abelianGrading_zero, finrank_abelianGrading_one]
    · rw [finrank_abelianGrading_one]; omega
    · rw [e22_finrank_derived, e22_schurDim]
    · rw [e22_sInvariant]; omega
    · rw [e22_sInvariant]; omega

end NonVacuity

/-! ### Section 3: Disproof 1 — Theorem `t1.14` (`main.tex:135`) -/

section RefuteT114

/-- Disproof of Theorem `t1.14` (`main.tex:135`, `arXiv:2309.05415v2`): the literal claim that every
finite-dimensional non-abelian nilpotent Lie superalgebra of total dimension `> 1` (even with
`n ≥ 1` and nilpotency class `2`) has non-trivial Schur multiplier `M(L) ≠ ⊥` is false, witnessed
by the `(1 | 1)`-dimensional Heisenberg Lie superalgebra `Heis(1 | 1)` (`heis11Lie`). -/
theorem refute_t1_14 :
    ¬ (∀ (L : Type) [AddCommGroup L] [Module ℝ L] [FiniteDimensional ℝ L]
        (ℒ : ZMod 2 → Submodule ℝ L) [DirectSum.Decomposition ℒ] [LieSuperalgebra ℝ ℒ],
        IsNilpotent ℒ →
        derivedSubmodule ℒ ≠ ⊥ →
        HasNilpotencyClass ℒ 2 →
        1 < Module.finrank ℝ ↥(ℒ 0) + Module.finrank ℝ ↥(ℒ 1) →
        1 ≤ Module.finrank ℝ ↥(ℒ 1) →
        SchurMultiplier ℝ ℒ ≠ ⊥) := by
  intro h
  let _ := heis11Lie
  exact h ((Fin 1 → ℝ) × (Fin 1 → ℝ)) (abelianGrading ℝ 1 1)
    heis11_isNilpotent
    (derivedSubmodule_ne_bot_of_finrank_pos (by rw [heis11_finrank_derived]; omega))
    heis11_hasNilpotencyClass
    (by rw [finrank_abelianGrading_zero, finrank_abelianGrading_one]; omega)
    (by rw [finrank_abelianGrading_one])
    heis11_schurMultiplier_eq_bot

end RefuteT114

/-! ### Section 4: Table 7 verified rows and Disproof 2 (`main.tex:290-330`) -/

section RefuteTable7

/-- All verified rows of Theorem `t` / Table 7 (`main.tex:290-330`) and Tables 1–6
(`main.tex:194-287`): the eight unconditionally valid entries (`L_{1,2}^{(1)}`, `L_{1,2}^{(2)}`,
`L_{1,2}^{(3)}`, `L_{1,3}^{(5)}`, `L_{2,2}^{(10)}`, `L_{2,2}^{(12)}(p)`, `(D^{15}+A_{1,1})^2`,
`(D^{15}+A_{1,1})^4`) plus `L_{2,2}^{(11)}(p)` for `p ≠ 1/2` and `p ≠ -1/2`. -/
theorem table7_valid_rows :
    (let _ := l12_1Lie; let _ := decompositionSchurMultiplier (abelianGrading ℝ 1 2)
      let _ := schurMultiplierLieSuperalgebra (abelianGrading ℝ 1 2)
      let _ := abelianModel ℝ 2 0
      Nonempty (schurMultiplierGrading ℝ (abelianGrading ℝ 1 2) ≃ₗₛ[ℝ]
        abelianGrading ℝ 2 0)) ∧
    (let _ := l12_2Lie; let _ := decompositionSchurMultiplier (abelianGrading ℝ 1 2)
      let _ := schurMultiplierLieSuperalgebra (abelianGrading ℝ 1 2)
      let _ := abelianModel ℝ 2 0
      Nonempty (schurMultiplierGrading ℝ (abelianGrading ℝ 1 2) ≃ₗₛ[ℝ]
        abelianGrading ℝ 2 0)) ∧
    (let _ := l12_3Lie; let _ := decompositionSchurMultiplier (abelianGrading ℝ 1 2)
      let _ := schurMultiplierLieSuperalgebra (abelianGrading ℝ 1 2)
      let _ := abelianModel ℝ 1 1
      Nonempty (schurMultiplierGrading ℝ (abelianGrading ℝ 1 2) ≃ₗₛ[ℝ]
        abelianGrading ℝ 1 1)) ∧
    (let _ := l13_5Lie; let _ := decompositionSchurMultiplier (abelianGrading ℝ 1 3)
      let _ := schurMultiplierLieSuperalgebra (abelianGrading ℝ 1 3)
      let _ := abelianModel ℝ 2 1
      Nonempty (schurMultiplierGrading ℝ (abelianGrading ℝ 1 3) ≃ₗₛ[ℝ]
        abelianGrading ℝ 2 1)) ∧
    (let _ := l22_10Lie; let _ := decompositionSchurMultiplier (abelianGrading ℝ 2 2)
      let _ := schurMultiplierLieSuperalgebra (abelianGrading ℝ 2 2)
      let _ := abelianModel ℝ 1 0
      Nonempty (schurMultiplierGrading ℝ (abelianGrading ℝ 2 2) ≃ₗₛ[ℝ]
        abelianGrading ℝ 1 0)) ∧
    (∀ p : ℝ, p ≠ 1 / 2 ∧ p ≠ -1 / 2 →
      let _ := l22_11Lie p; let _ := decompositionSchurMultiplier (abelianGrading ℝ 2 2)
      let _ := schurMultiplierLieSuperalgebra (abelianGrading ℝ 2 2)
      let _ := abelianModel ℝ 1 0
      Nonempty (schurMultiplierGrading ℝ (abelianGrading ℝ 2 2) ≃ₗₛ[ℝ]
        abelianGrading ℝ 1 0)) ∧
    (∀ p : ℝ,
      let _ := l22_12Lie p; let _ := decompositionSchurMultiplier (abelianGrading ℝ 2 2)
      let _ := schurMultiplierLieSuperalgebra (abelianGrading ℝ 2 2)
      let _ := abelianModel ℝ 1 0
      Nonempty (schurMultiplierGrading ℝ (abelianGrading ℝ 2 2) ≃ₗₛ[ℝ]
        abelianGrading ℝ 1 0)) ∧
    (let _ := d15_2Lie; let _ := decompositionSchurMultiplier (abelianGrading ℝ 2 3)
      let _ := schurMultiplierLieSuperalgebra (abelianGrading ℝ 2 3)
      let _ := abelianModel ℝ 1 1
      Nonempty (schurMultiplierGrading ℝ (abelianGrading ℝ 2 3) ≃ₗₛ[ℝ]
        abelianGrading ℝ 1 1)) ∧
    (let _ := d15_4Lie; let _ := decompositionSchurMultiplier (abelianGrading ℝ 2 3)
      let _ := schurMultiplierLieSuperalgebra (abelianGrading ℝ 2 3)
      let _ := abelianModel ℝ 1 1
      Nonempty (schurMultiplierGrading ℝ (abelianGrading ℝ 2 3) ≃ₗₛ[ℝ]
        abelianGrading ℝ 1 1)) :=
  ⟨⟨l12_1_schurEquiv⟩, ⟨l12_2_schurEquiv⟩, ⟨l12_3_schurEquiv⟩, ⟨l13_5_schurEquiv⟩,
    ⟨l22_10_schurEquiv⟩, fun _ hp ↦ ⟨l22_11_schurEquiv hp⟩, fun p ↦ ⟨l22_12_schurEquiv p⟩,
    ⟨d15_2_schurEquiv⟩, ⟨d15_4_schurEquiv⟩⟩

/-- Disproof of the `L_{2,2}^{(9)}` row of Table 3 (`main.tex:230`) and Table 7 (`main.tex:305`):
the paper claims `M(L_{2,2}^{(9)}) ≃ A(1 | 1)` (`dim = 2`), whereas `M ≃ A(1 | 0)` (`dim = 1`). -/
theorem refute_table7_l22_9 :
    let _ := l22_9Lie
    let _ := decompositionSchurMultiplier (abelianGrading ℝ 2 2)
    let _ := schurMultiplierLieSuperalgebra (abelianGrading ℝ 2 2)
    let _ := abelianModel ℝ 1 1
    schurSuperDim (abelianGrading ℝ 2 2) ≠ (1, 1) ∧
    schurDim (abelianGrading ℝ 2 2) ≠ 2 ∧
    ¬ Nonempty (schurMultiplierGrading ℝ (abelianGrading ℝ 2 2) ≃ₗₛ[ℝ]
      abelianGrading ℝ 1 1) := by
  let _ := l22_9Lie
  have hsd : schurSuperDim (abelianGrading ℝ 2 2) ≠ (1, 1) := by
    rw [l22_9_schurSuperDim]; decide
  exact ⟨hsd, by rw [l22_9_schurDim]; decide,
    not_schurEquiv_abelian_of_schurSuperDim_ne (abelianGrading ℝ 2 2) hsd⟩

/-- Disproof of the `L_{2,2}^{(11)}` row of Table 3 (`main.tex:232-233`) and Table 7
(`main.tex:303`) at the positive parameter `p = 1/2 > 0`: the paper claims `M ≃ A(1 | 0)`
(`dim = 1`) for all `p > 0`, whereas at `p = 1/2` we have `M ≃ A(1 | 1)` (`dim = 2`). -/
theorem refute_table7_l22_11_half :
    (0 : ℝ) < 1 / 2 ∧
    let _ := l22_11Lie (1 / 2)
    let _ := decompositionSchurMultiplier (abelianGrading ℝ 2 2)
    let _ := schurMultiplierLieSuperalgebra (abelianGrading ℝ 2 2)
    let _ := abelianModel ℝ 1 0
    schurSuperDim (abelianGrading ℝ 2 2) ≠ (1, 0) ∧
    schurDim (abelianGrading ℝ 2 2) ≠ 1 ∧
    ¬ Nonempty (schurMultiplierGrading ℝ (abelianGrading ℝ 2 2) ≃ₗₛ[ℝ]
      abelianGrading ℝ 1 0) := by
  refine ⟨by norm_num, ?_⟩
  let _ := l22_11Lie (1 / 2)
  have hsd : schurSuperDim (abelianGrading ℝ 2 2) ≠ (1, 0) := by
    rw [l22_11_half_schurSuperDim]; decide
  exact ⟨hsd, by rw [l22_11_half_schurDim]; decide,
    not_schurEquiv_abelian_of_schurSuperDim_ne (abelianGrading ℝ 2 2) hsd⟩

/-- Disproof of the `E^{22}` row of Table 4 (`main.tex:248`) and Table 7 (`main.tex:307`):
the paper claims `M(E^{22}) ≃ A(5 | 1)` (`dim = 6`), whereas `M ≃ A(2 | 1)` (`dim = 3`). -/
theorem refute_table7_e22 :
    let _ := e22Lie
    let _ := decompositionSchurMultiplier (abelianGrading ℝ 1 4)
    let _ := schurMultiplierLieSuperalgebra (abelianGrading ℝ 1 4)
    let _ := abelianModel ℝ 5 1
    schurSuperDim (abelianGrading ℝ 1 4) ≠ (5, 1) ∧
    schurDim (abelianGrading ℝ 1 4) ≠ 6 ∧
    ¬ Nonempty (schurMultiplierGrading ℝ (abelianGrading ℝ 1 4) ≃ₗₛ[ℝ]
      abelianGrading ℝ 5 1) := by
  let _ := e22Lie
  have hsd : schurSuperDim (abelianGrading ℝ 1 4) ≠ (5, 1) := by
    rw [e22_schurSuperDim]; decide
  exact ⟨hsd, by rw [e22_schurDim]; decide,
    not_schurEquiv_abelian_of_schurSuperDim_ne (abelianGrading ℝ 1 4) hsd⟩

/-- Disproof of the `3A_{1,1}+2A` row of Table 5 (`main.tex:262`) and Table 7 (`main.tex:309`):
the paper claims `M(3A_{1,1}+2A) ≃ A(1 | 2)` (`dim = 3`), whereas `M ≃ A(0 | 2)` (`dim = 2`). -/
theorem refute_table7_threeA11 :
    let _ := threeA11Lie
    let _ := decompositionSchurMultiplier (abelianGrading ℝ 3 2)
    let _ := schurMultiplierLieSuperalgebra (abelianGrading ℝ 3 2)
    let _ := abelianModel ℝ 1 2
    schurSuperDim (abelianGrading ℝ 3 2) ≠ (1, 2) ∧
    schurDim (abelianGrading ℝ 3 2) ≠ 3 ∧
    ¬ Nonempty (schurMultiplierGrading ℝ (abelianGrading ℝ 3 2) ≃ₗₛ[ℝ]
      abelianGrading ℝ 1 2) := by
  let _ := threeA11Lie
  have hsd : schurSuperDim (abelianGrading ℝ 3 2) ≠ (1, 2) := by
    rw [threeA11_schurSuperDim]; decide
  exact ⟨hsd, by rw [threeA11_schurDim]; decide,
    not_schurEquiv_abelian_of_schurSuperDim_ne (abelianGrading ℝ 3 2) hsd⟩

/-- Disproof of the `(D^{15}+A_{1,1})^1` row of Table 6 (`main.tex:275`) and Table 7
(`main.tex:311`): the paper claims `M ≃ A(0 | 1)` (`dim = 1`), whereas `M ≃ A(2 | 1)`
(`dim = 3`). -/
theorem refute_table7_d15_1 :
    let _ := d15_1Lie
    let _ := decompositionSchurMultiplier (abelianGrading ℝ 2 3)
    let _ := schurMultiplierLieSuperalgebra (abelianGrading ℝ 2 3)
    let _ := abelianModel ℝ 0 1
    schurSuperDim (abelianGrading ℝ 2 3) ≠ (0, 1) ∧
    schurDim (abelianGrading ℝ 2 3) ≠ 1 ∧
    ¬ Nonempty (schurMultiplierGrading ℝ (abelianGrading ℝ 2 3) ≃ₗₛ[ℝ]
      abelianGrading ℝ 0 1) := by
  let _ := d15_1Lie
  have hsd : schurSuperDim (abelianGrading ℝ 2 3) ≠ (0, 1) := by
    rw [d15_1_schurSuperDim]; decide
  exact ⟨hsd, by rw [d15_1_schurDim]; decide,
    not_schurEquiv_abelian_of_schurSuperDim_ne (abelianGrading ℝ 2 3) hsd⟩

/-- Disproof of the `(D^{15}+A_{1,1})^3` row of Table 6 (`main.tex:280`) and Table 7
(`main.tex:299`): the paper claims `M ≃ A(2 | 1)` (`dim = 3`), whereas `M ≃ A(1 | 1)`
(`dim = 2`). -/
theorem refute_table7_d15_3 :
    let _ := d15_3Lie
    let _ := decompositionSchurMultiplier (abelianGrading ℝ 2 3)
    let _ := schurMultiplierLieSuperalgebra (abelianGrading ℝ 2 3)
    let _ := abelianModel ℝ 2 1
    schurSuperDim (abelianGrading ℝ 2 3) ≠ (2, 1) ∧
    schurDim (abelianGrading ℝ 2 3) ≠ 3 ∧
    ¬ Nonempty (schurMultiplierGrading ℝ (abelianGrading ℝ 2 3) ≃ₗₛ[ℝ]
      abelianGrading ℝ 2 1) := by
  let _ := d15_3Lie
  have hsd : schurSuperDim (abelianGrading ℝ 2 3) ≠ (2, 1) := by
    rw [d15_3_schurSuperDim]; decide
  exact ⟨hsd, by rw [d15_3_schurDim]; decide,
    not_schurEquiv_abelian_of_schurSuperDim_ne (abelianGrading ℝ 2 3) hsd⟩

/-- Conjoined disproof of Theorem `t` / Table 7 (`main.tex:290-330`) and Tables 3–6
(`main.tex:222-287`): all six erroneous Schur multiplier rows fail. -/
theorem refute_t_table7 :
    (let _ := l22_9Lie; let _ := decompositionSchurMultiplier (abelianGrading ℝ 2 2)
      let _ := schurMultiplierLieSuperalgebra (abelianGrading ℝ 2 2)
      let _ := abelianModel ℝ 1 1
      ¬ Nonempty (schurMultiplierGrading ℝ (abelianGrading ℝ 2 2) ≃ₗₛ[ℝ]
        abelianGrading ℝ 1 1)) ∧
    (∃ p : ℝ, 0 < p ∧
      let _ := l22_11Lie p; let _ := decompositionSchurMultiplier (abelianGrading ℝ 2 2)
      let _ := schurMultiplierLieSuperalgebra (abelianGrading ℝ 2 2)
      let _ := abelianModel ℝ 1 0
      ¬ Nonempty (schurMultiplierGrading ℝ (abelianGrading ℝ 2 2) ≃ₗₛ[ℝ]
        abelianGrading ℝ 1 0)) ∧
    (let _ := e22Lie; let _ := decompositionSchurMultiplier (abelianGrading ℝ 1 4)
      let _ := schurMultiplierLieSuperalgebra (abelianGrading ℝ 1 4)
      let _ := abelianModel ℝ 5 1
      ¬ Nonempty (schurMultiplierGrading ℝ (abelianGrading ℝ 1 4) ≃ₗₛ[ℝ]
        abelianGrading ℝ 5 1)) ∧
    (let _ := threeA11Lie; let _ := decompositionSchurMultiplier (abelianGrading ℝ 3 2)
      let _ := schurMultiplierLieSuperalgebra (abelianGrading ℝ 3 2)
      let _ := abelianModel ℝ 1 2
      ¬ Nonempty (schurMultiplierGrading ℝ (abelianGrading ℝ 3 2) ≃ₗₛ[ℝ]
        abelianGrading ℝ 1 2)) ∧
    (let _ := d15_1Lie; let _ := decompositionSchurMultiplier (abelianGrading ℝ 2 3)
      let _ := schurMultiplierLieSuperalgebra (abelianGrading ℝ 2 3)
      let _ := abelianModel ℝ 0 1
      ¬ Nonempty (schurMultiplierGrading ℝ (abelianGrading ℝ 2 3) ≃ₗₛ[ℝ]
        abelianGrading ℝ 0 1)) ∧
    (let _ := d15_3Lie; let _ := decompositionSchurMultiplier (abelianGrading ℝ 2 3)
      let _ := schurMultiplierLieSuperalgebra (abelianGrading ℝ 2 3)
      let _ := abelianModel ℝ 2 1
      ¬ Nonempty (schurMultiplierGrading ℝ (abelianGrading ℝ 2 3) ≃ₗₛ[ℝ]
        abelianGrading ℝ 2 1)) :=
  ⟨refute_table7_l22_9.2.2, ⟨1 / 2, refute_table7_l22_11_half.1, refute_table7_l22_11_half.2.2.2⟩,
    refute_table7_e22.2.2, refute_table7_threeA11.2.2, refute_table7_d15_1.2.2,
    refute_table7_d15_3.2.2⟩

end RefuteTable7

/-! ### Section 5: Disproof 3 — Theorem `t3` / Table 8 (`main.tex:332-377`) -/

section RefuteTable8

/-- Membership in the 14-family classification list of Table 8 (`main.tex:336-366`):
`L_{1,2}^{(1..3)}`, `L_{1,3}^{(5)}`, `L_{2,2}^{(9..10)}`, `L_{2,2}^{(11)}(p)` (`p > 0`),
`L_{2,2}^{(12)}(p)` (`p > 0`), `E^{22}`, `3A_{1,1}+2A`, and `(D^{15}+A_{1,1})^{(1..4)}`. -/
def IsInTable8List {L : Type*} [AddCommGroup L] [Module ℝ L]
    (ℒ : ZMod 2 → Submodule ℝ L) [DirectSum.Decomposition ℒ] [LieSuperalgebra ℝ ℒ] : Prop :=
  (let _ := l12_1Lie; Nonempty (ℒ ≃ₗₛ[ℝ] abelianGrading ℝ 1 2)) ∨
  (let _ := l12_2Lie; Nonempty (ℒ ≃ₗₛ[ℝ] abelianGrading ℝ 1 2)) ∨
  (let _ := l12_3Lie; Nonempty (ℒ ≃ₗₛ[ℝ] abelianGrading ℝ 1 2)) ∨
  (let _ := l13_5Lie; Nonempty (ℒ ≃ₗₛ[ℝ] abelianGrading ℝ 1 3)) ∨
  (let _ := l22_9Lie; Nonempty (ℒ ≃ₗₛ[ℝ] abelianGrading ℝ 2 2)) ∨
  (let _ := l22_10Lie; Nonempty (ℒ ≃ₗₛ[ℝ] abelianGrading ℝ 2 2)) ∨
  (∃ p : ℝ, 0 < p ∧
    (let _ := l22_11Lie p; Nonempty (ℒ ≃ₗₛ[ℝ] abelianGrading ℝ 2 2))) ∨
  (∃ p : ℝ, 0 < p ∧
    (let _ := l22_12Lie p; Nonempty (ℒ ≃ₗₛ[ℝ] abelianGrading ℝ 2 2))) ∨
  (let _ := e22Lie; Nonempty (ℒ ≃ₗₛ[ℝ] abelianGrading ℝ 1 4)) ∨
  (let _ := threeA11Lie; Nonempty (ℒ ≃ₗₛ[ℝ] abelianGrading ℝ 3 2)) ∨
  (let _ := d15_1Lie; Nonempty (ℒ ≃ₗₛ[ℝ] abelianGrading ℝ 2 3)) ∨
  (let _ := d15_2Lie; Nonempty (ℒ ≃ₗₛ[ℝ] abelianGrading ℝ 2 3)) ∨
  (let _ := d15_3Lie; Nonempty (ℒ ≃ₗₛ[ℝ] abelianGrading ℝ 2 3)) ∨
  (let _ := d15_4Lie; Nonempty (ℒ ≃ₗₛ[ℝ] abelianGrading ℝ 2 3))

/-- Unapplied definitional equation for `IsInTable8List`. -/
theorem isInTable8List_def {L : Type*} [AddCommGroup L] [Module ℝ L]
    (ℒ : ZMod 2 → Submodule ℝ L) [DirectSum.Decomposition ℒ] [LieSuperalgebra ℝ ℒ] :
    IsInTable8List ℒ =
      ((let _ := l12_1Lie; Nonempty (ℒ ≃ₗₛ[ℝ] abelianGrading ℝ 1 2)) ∨
      (let _ := l12_2Lie; Nonempty (ℒ ≃ₗₛ[ℝ] abelianGrading ℝ 1 2)) ∨
      (let _ := l12_3Lie; Nonempty (ℒ ≃ₗₛ[ℝ] abelianGrading ℝ 1 2)) ∨
      (let _ := l13_5Lie; Nonempty (ℒ ≃ₗₛ[ℝ] abelianGrading ℝ 1 3)) ∨
      (let _ := l22_9Lie; Nonempty (ℒ ≃ₗₛ[ℝ] abelianGrading ℝ 2 2)) ∨
      (let _ := l22_10Lie; Nonempty (ℒ ≃ₗₛ[ℝ] abelianGrading ℝ 2 2)) ∨
      (∃ p : ℝ, 0 < p ∧
        (let _ := l22_11Lie p; Nonempty (ℒ ≃ₗₛ[ℝ] abelianGrading ℝ 2 2))) ∨
      (∃ p : ℝ, 0 < p ∧
        (let _ := l22_12Lie p; Nonempty (ℒ ≃ₗₛ[ℝ] abelianGrading ℝ 2 2))) ∨
      (let _ := e22Lie; Nonempty (ℒ ≃ₗₛ[ℝ] abelianGrading ℝ 1 4)) ∨
      (let _ := threeA11Lie; Nonempty (ℒ ≃ₗₛ[ℝ] abelianGrading ℝ 3 2)) ∨
      (let _ := d15_1Lie; Nonempty (ℒ ≃ₗₛ[ℝ] abelianGrading ℝ 2 3)) ∨
      (let _ := d15_2Lie; Nonempty (ℒ ≃ₗₛ[ℝ] abelianGrading ℝ 2 3)) ∨
      (let _ := d15_3Lie; Nonempty (ℒ ≃ₗₛ[ℝ] abelianGrading ℝ 2 3)) ∨
      (let _ := d15_4Lie; Nonempty (ℒ ≃ₗₛ[ℝ] abelianGrading ℝ 2 3))) := by rfl

/-- Every Lie superalgebra in Table 8 has superdimension in
`{(1, 2), (1, 3), (2, 2), (1, 4), (3, 2), (2, 3)}`. -/
theorem superDim_of_isInTable8List {L : Type*} [AddCommGroup L] [Module ℝ L]
    {ℒ : ZMod 2 → Submodule ℝ L} [DirectSum.Decomposition ℒ] [LieSuperalgebra ℝ ℒ]
    (h : IsInTable8List ℒ) :
    superDim ℝ ℒ = (1, 2) ∨ superDim ℝ ℒ = (1, 3) ∨ superDim ℝ ℒ = (2, 2) ∨
    superDim ℝ ℒ = (1, 4) ∨ superDim ℝ ℒ = (3, 2) ∨ superDim ℝ ℒ = (2, 3) := by
  rw [isInTable8List_def] at h
  rcases h with h | h | h | h | h | h | ⟨p, _, h⟩ | ⟨p, _, h⟩ |
    h | h | h | h | h | h
  · let _ := l12_1Lie; dsimp only at h; obtain ⟨e⟩ := h
    exact Or.inl ((superDim_eq_of_equiv e).trans (superDim_abelianSuper ℝ 1 2))
  · let _ := l12_2Lie; dsimp only at h; obtain ⟨e⟩ := h
    exact Or.inl ((superDim_eq_of_equiv e).trans (superDim_abelianSuper ℝ 1 2))
  · let _ := l12_3Lie; dsimp only at h; obtain ⟨e⟩ := h
    exact Or.inl ((superDim_eq_of_equiv e).trans (superDim_abelianSuper ℝ 1 2))
  · let _ := l13_5Lie; dsimp only at h; obtain ⟨e⟩ := h
    exact Or.inr (Or.inl ((superDim_eq_of_equiv e).trans (superDim_abelianSuper ℝ 1 3)))
  · let _ := l22_9Lie; dsimp only at h; obtain ⟨e⟩ := h
    exact Or.inr (Or.inr (Or.inl ((superDim_eq_of_equiv e).trans (superDim_abelianSuper ℝ 2 2))))
  · let _ := l22_10Lie; dsimp only at h; obtain ⟨e⟩ := h
    exact Or.inr (Or.inr (Or.inl ((superDim_eq_of_equiv e).trans (superDim_abelianSuper ℝ 2 2))))
  · let _ := l22_11Lie p; dsimp only at h; obtain ⟨e⟩ := h
    exact Or.inr (Or.inr (Or.inl ((superDim_eq_of_equiv e).trans (superDim_abelianSuper ℝ 2 2))))
  · let _ := l22_12Lie p; dsimp only at h; obtain ⟨e⟩ := h
    exact Or.inr (Or.inr (Or.inl ((superDim_eq_of_equiv e).trans (superDim_abelianSuper ℝ 2 2))))
  · let _ := e22Lie; dsimp only at h; obtain ⟨e⟩ := h
    exact Or.inr (Or.inr (Or.inr (Or.inl
      ((superDim_eq_of_equiv e).trans (superDim_abelianSuper ℝ 1 4)))))
  · let _ := threeA11Lie; dsimp only at h; obtain ⟨e⟩ := h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ((superDim_eq_of_equiv e).trans (superDim_abelianSuper ℝ 3 2))))))
  · let _ := d15_1Lie; dsimp only at h; obtain ⟨e⟩ := h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ((superDim_eq_of_equiv e).trans (superDim_abelianSuper ℝ 2 3))))))
  · let _ := d15_2Lie; dsimp only at h; obtain ⟨e⟩ := h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ((superDim_eq_of_equiv e).trans (superDim_abelianSuper ℝ 2 3))))))
  · let _ := d15_3Lie; dsimp only at h; obtain ⟨e⟩ := h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ((superDim_eq_of_equiv e).trans (superDim_abelianSuper ℝ 2 3))))))
  · let _ := d15_4Lie; dsimp only at h; obtain ⟨e⟩ := h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ((superDim_eq_of_equiv e).trans (superDim_abelianSuper ℝ 2 3))))))

/-- `A(1 | 0) ⊕ Heis(1 | 1)` (`a10Heis11Lie`, superdimension `(2 | 1)`) does not appear in
Table 8 (`main.tex:336-366`). -/
theorem a10Heis11_not_in_table8 :
    let _ := a10Heis11Lie
    ¬ IsInTable8List (abelianGrading ℝ 2 1) := by
  intro _ h
  have hsd := superDim_of_isInTable8List h
  rw [superDim_abelianSuper] at hsd
  rcases hsd with h' | h' | h' | h' | h' | h' <;> simp at h'

/-- The purely even filiform Lie algebra `L_4` (`l4Lie`, superdimension `(4 | 0)`) does not appear
in Table 8 (`main.tex:336-366`). -/
theorem l4_not_in_table8 :
    let _ := l4Lie
    ¬ IsInTable8List (abelianGrading ℝ 4 0) := by
  intro _ h
  have hsd := superDim_of_isInTable8List h
  rw [superDim_abelianSuper] at hsd
  rcases hsd with h' | h' | h' | h' | h' | h' <;> simp at h'

private lemma a10Heis11_hyps :
    let _ := a10Heis11Lie
    IsNilpotent (abelianGrading ℝ 2 1) ∧
    derivedSubmodule (abelianGrading ℝ 2 1) ≠ ⊥ ∧
    IsMaximalClass (abelianGrading ℝ 2 1) ∧
    IsStrictMaximalClass (abelianGrading ℝ 2 1) ∧
    3 ≤ Module.finrank ℝ ↥(abelianGrading ℝ 2 1 0) +
        Module.finrank ℝ ↥(abelianGrading ℝ 2 1 1) ∧
    Module.finrank ℝ ↥(abelianGrading ℝ 2 1 0) +
        Module.finrank ℝ ↥(abelianGrading ℝ 2 1 1) ≤ 5 ∧
    1 ≤ Module.finrank ℝ ↥(abelianGrading ℝ 2 1 1) := by
  let _ := a10Heis11Lie
  exact ⟨a10Heis11_isNilpotent,
    derivedSubmodule_ne_bot_of_finrank_pos (by rw [a10Heis11_finrank_derived]; omega),
    a10Heis11_isMaximalClass, a10Heis11_isStrictMaximalClass,
    by rw [finrank_abelianGrading_zero, finrank_abelianGrading_one],
    by rw [finrank_abelianGrading_zero, finrank_abelianGrading_one]; omega,
    by rw [finrank_abelianGrading_one]⟩

/-- Disproof of Theorem `t3` / Table 8 (`main.tex:332-377`, `arXiv:2309.05415v2`): even under all
strongest standing and local hypotheses (`IsNilpotent`, `derivedSubmodule ≠ ⊥`, `IsMaximalClass`,
`IsStrictMaximalClass`, `3 ≤ m + n ≤ 5`, `1 ≤ n`, `1 ≤ s(L) ≤ 10`), the classification omits
`A(1 | 0) ⊕ Heis(1 | 1)` (`a10Heis11Lie`, superdimension `(2 | 1)`, `s(L) = 2`). -/
theorem refute_t3_table8 :
    ¬ (∀ (L : Type) [AddCommGroup L] [Module ℝ L] [FiniteDimensional ℝ L]
        (ℒ : ZMod 2 → Submodule ℝ L) [DirectSum.Decomposition ℒ] [LieSuperalgebra ℝ ℒ],
        IsNilpotent ℒ →
        derivedSubmodule ℒ ≠ ⊥ →
        IsMaximalClass ℒ →
        IsStrictMaximalClass ℒ →
        3 ≤ Module.finrank ℝ ↥(ℒ 0) + Module.finrank ℝ ↥(ℒ 1) →
        Module.finrank ℝ ↥(ℒ 0) + Module.finrank ℝ ↥(ℒ 1) ≤ 5 →
        1 ≤ Module.finrank ℝ ↥(ℒ 1) →
        1 ≤ sInvariant ℒ →
        sInvariant ℒ ≤ 10 →
        IsInTable8List ℒ) := by
  intro h
  let _ := a10Heis11Lie
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := a10Heis11_hyps
  exact a10Heis11_not_in_table8 <|
    h ((Fin 2 → ℝ) × (Fin 1 → ℝ)) (abelianGrading ℝ 2 1) h1 h2 h3 h4 h5 h6 h7
      (by rw [a10Heis11_sInvariant]; omega) (by rw [a10Heis11_sInvariant]; omega)

/-- Disproof of the six incorrect `s(L)` row assignments in Table 8 (`main.tex:349-361`):
`L_{2,2}^{(9)}` (`5 ≠ 4`), `L_{2,2}^{(11)}(1/2)` (`4 ≠ 5`), `E^{22}` (`8 ≠ 5`),
`3A_{1,1}+2A` (`7 ≠ 6`), `(D^{15}+A_{1,1})^3` (`8 ≠ 7`), and `(D^{15}+A_{1,1})^1` (`7 ≠ 9`). -/
theorem refute_t3_table8_s_entries :
    (let _ := l22_9Lie;
      sInvariant (abelianGrading ℝ 2 2) = 5 ∧ sInvariant (abelianGrading ℝ 2 2) ≠ 4) ∧
    ((0 : ℝ) < 1 / 2 ∧
      let _ := l22_11Lie (1 / 2);
      sInvariant (abelianGrading ℝ 2 2) = 4 ∧ sInvariant (abelianGrading ℝ 2 2) ≠ 5) ∧
    (let _ := e22Lie;
      sInvariant (abelianGrading ℝ 1 4) = 8 ∧ sInvariant (abelianGrading ℝ 1 4) ≠ 5) ∧
    (let _ := threeA11Lie;
      sInvariant (abelianGrading ℝ 3 2) = 7 ∧ sInvariant (abelianGrading ℝ 3 2) ≠ 6) ∧
    (let _ := d15_3Lie;
      sInvariant (abelianGrading ℝ 2 3) = 8 ∧ sInvariant (abelianGrading ℝ 2 3) ≠ 7) ∧
    (let _ := d15_1Lie;
      sInvariant (abelianGrading ℝ 2 3) = 7 ∧ sInvariant (abelianGrading ℝ 2 3) ≠ 9) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · let _ := l22_9Lie; exact ⟨l22_9_sInvariant, by rw [l22_9_sInvariant]; decide⟩
  · refine ⟨by norm_num, ?_⟩
    let _ := l22_11Lie (1 / 2)
    exact ⟨l22_11_half_sInvariant, by rw [l22_11_half_sInvariant]; decide⟩
  · let _ := e22Lie; exact ⟨e22_sInvariant, by rw [e22_sInvariant]; decide⟩
  · let _ := threeA11Lie; exact ⟨threeA11_sInvariant, by rw [threeA11_sInvariant]; decide⟩
  · let _ := d15_3Lie; exact ⟨d15_3_sInvariant, by rw [d15_3_sInvariant]; decide⟩
  · let _ := d15_1Lie; exact ⟨d15_1_sInvariant, by rw [d15_1_sInvariant]; decide⟩

end RefuteTable8

/-! ### Section 6: Disproof 4 — Proposition `p1` (`main.tex:381-388`) -/

section RefutePropP1

/-- Membership in the three-algebra list of Proposition `p1` (`main.tex:381-388`):
`L_{2,2}^{(9)}`, `3A_{1,1}+2A`, or `(D^{15}+A_{1,1})^3`. -/
def IsInPropP1List {L : Type*} [AddCommGroup L] [Module ℝ L]
    (ℒ : ZMod 2 → Submodule ℝ L) [DirectSum.Decomposition ℒ] [LieSuperalgebra ℝ ℒ] : Prop :=
  (let _ := l22_9Lie; Nonempty (ℒ ≃ₗₛ[ℝ] abelianGrading ℝ 2 2)) ∨
  (let _ := threeA11Lie; Nonempty (ℒ ≃ₗₛ[ℝ] abelianGrading ℝ 3 2)) ∨
  (let _ := d15_3Lie; Nonempty (ℒ ≃ₗₛ[ℝ] abelianGrading ℝ 2 3))

/-- Unapplied definitional equation for `IsInPropP1List`. -/
theorem isInPropP1List_def {L : Type*} [AddCommGroup L] [Module ℝ L]
    (ℒ : ZMod 2 → Submodule ℝ L) [DirectSum.Decomposition ℒ] [LieSuperalgebra ℝ ℒ] :
    IsInPropP1List ℒ =
      ((let _ := l22_9Lie; Nonempty (ℒ ≃ₗₛ[ℝ] abelianGrading ℝ 2 2)) ∨
      (let _ := threeA11Lie; Nonempty (ℒ ≃ₗₛ[ℝ] abelianGrading ℝ 3 2)) ∨
      (let _ := d15_3Lie; Nonempty (ℒ ≃ₗₛ[ℝ] abelianGrading ℝ 2 3))) := by rfl

/-- Every Lie superalgebra in the Proposition `p1` list has superdimension `(2, 2)`, `(3, 2)`, or
`(2, 3)`. -/
theorem superDim_of_isInPropP1List {L : Type*} [AddCommGroup L] [Module ℝ L]
    {ℒ : ZMod 2 → Submodule ℝ L} [DirectSum.Decomposition ℒ] [LieSuperalgebra ℝ ℒ]
    (h : IsInPropP1List ℒ) :
    superDim ℝ ℒ = (2, 2) ∨ superDim ℝ ℒ = (3, 2) ∨ superDim ℝ ℒ = (2, 3) := by
  rw [isInPropP1List_def] at h
  rcases h with h | h | h
  · let _ := l22_9Lie; dsimp only at h; obtain ⟨e⟩ := h
    exact Or.inl ((superDim_eq_of_equiv e).trans (superDim_abelianSuper ℝ 2 2))
  · let _ := threeA11Lie; dsimp only at h; obtain ⟨e⟩ := h
    exact Or.inr (Or.inl ((superDim_eq_of_equiv e).trans (superDim_abelianSuper ℝ 3 2)))
  · let _ := d15_3Lie; dsimp only at h; obtain ⟨e⟩ := h
    exact Or.inr (Or.inr ((superDim_eq_of_equiv e).trans (superDim_abelianSuper ℝ 2 3)))

/-- Disproof of the converse / membership validity of Proposition `p1` (`main.tex:381-388`):
none of the three listed algebras (`L_{2,2}^{(9)}`, `3A_{1,1}+2A`, `(D^{15}+A_{1,1})^3`) satisfies
`dim L² = dim M(L)`. -/
theorem refute_p1_listed_fail :
    (let _ := l22_9Lie;
      Module.finrank ℝ ↥(derivedSubmodule (abelianGrading ℝ 2 2)) ≠
        schurDim (abelianGrading ℝ 2 2)) ∧
    (let _ := threeA11Lie;
      Module.finrank ℝ ↥(derivedSubmodule (abelianGrading ℝ 3 2)) ≠
        schurDim (abelianGrading ℝ 3 2)) ∧
    (let _ := d15_3Lie;
      Module.finrank ℝ ↥(derivedSubmodule (abelianGrading ℝ 2 3)) ≠
        schurDim (abelianGrading ℝ 2 3)) := by
  refine ⟨?_, ?_, ?_⟩
  · let _ := l22_9Lie; dsimp only; rw [l22_9_finrank_derived, l22_9_schurDim]; decide
  · let _ := threeA11Lie; dsimp only; rw [threeA11_finrank_derived, threeA11_schurDim]; decide
  · let _ := d15_3Lie; dsimp only; rw [d15_3_finrank_derived, d15_3_schurDim]; decide

/-- `A(1 | 0) ⊕ Heis(1 | 1)` (`a10Heis11Lie`, superdimension `(2 | 1)`) lies outside the
Proposition `p1` list. -/
theorem a10Heis11_not_in_p1 :
    let _ := a10Heis11Lie
    ¬ IsInPropP1List (abelianGrading ℝ 2 1) := by
  intro _ h
  have hsd := superDim_of_isInPropP1List h
  rw [superDim_abelianSuper] at hsd
  rcases hsd with h' | h' | h' <;> simp at h'

/-- Disproof of Proposition `p1` (`main.tex:381-388`, `arXiv:2309.05415v2`): even under all
strongest hypotheses (`IsNilpotent`, `derivedSubmodule ≠ ⊥`, `IsMaximalClass`,
`IsStrictMaximalClass`, `3 ≤ m + n ≤ 5`, `1 ≤ n`, and `dim L² = dim M(L)`), `L` need not be
isomorphic to `L_{2,2}^{(9)}`, `3A_{1,1}+2A`, or `(D^{15}+A_{1,1})^3`, witnessed by
`A(1 | 0) ⊕ Heis(1 | 1)` (`a10Heis11Lie`). -/
theorem refute_p1 :
    ¬ (∀ (L : Type) [AddCommGroup L] [Module ℝ L] [FiniteDimensional ℝ L]
        (ℒ : ZMod 2 → Submodule ℝ L) [DirectSum.Decomposition ℒ] [LieSuperalgebra ℝ ℒ],
        IsNilpotent ℒ →
        derivedSubmodule ℒ ≠ ⊥ →
        IsMaximalClass ℒ →
        IsStrictMaximalClass ℒ →
        3 ≤ Module.finrank ℝ ↥(ℒ 0) + Module.finrank ℝ ↥(ℒ 1) →
        Module.finrank ℝ ↥(ℒ 0) + Module.finrank ℝ ↥(ℒ 1) ≤ 5 →
        1 ≤ Module.finrank ℝ ↥(ℒ 1) →
        Module.finrank ℝ ↥(derivedSubmodule ℒ) = schurDim ℒ →
        IsInPropP1List ℒ) := by
  intro h
  let _ := a10Heis11Lie
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := a10Heis11_hyps
  exact a10Heis11_not_in_p1 <|
    h ((Fin 2 → ℝ) × (Fin 1 → ℝ)) (abelianGrading ℝ 2 1) h1 h2 h3 h4 h5 h6 h7
      (by rw [a10Heis11_finrank_derived, a10Heis11_schurDim])

/-- Additional counterexample to Proposition `p1` (`main.tex:381-388`): `E^{22}` (`e22Lie`,
superdimension `(1 | 4)`) satisfies all standing hypotheses including `IsStrictMaximalClass` and
`dim L² = dim M(L) = 3`, yet lies outside `IsInPropP1List`. -/
theorem e22_counterexample_p1 :
    let _ := e22Lie
    IsNilpotent (abelianGrading ℝ 1 4) ∧
    derivedSubmodule (abelianGrading ℝ 1 4) ≠ ⊥ ∧
    IsMaximalClass (abelianGrading ℝ 1 4) ∧
    IsStrictMaximalClass (abelianGrading ℝ 1 4) ∧
    3 ≤ Module.finrank ℝ ↥(abelianGrading ℝ 1 4 0) +
      Module.finrank ℝ ↥(abelianGrading ℝ 1 4 1) ∧
    Module.finrank ℝ ↥(abelianGrading ℝ 1 4 0) +
      Module.finrank ℝ ↥(abelianGrading ℝ 1 4 1) ≤ 5 ∧
    1 ≤ Module.finrank ℝ ↥(abelianGrading ℝ 1 4 1) ∧
    Module.finrank ℝ ↥(derivedSubmodule (abelianGrading ℝ 1 4)) =
      schurDim (abelianGrading ℝ 1 4) ∧
    ¬ IsInPropP1List (abelianGrading ℝ 1 4) := by
  let _ := e22Lie
  refine ⟨e22_isNilpotent,
    derivedSubmodule_ne_bot_of_finrank_pos (by rw [e22_finrank_derived]; omega),
    e22_isMaximalClass, e22_isStrictMaximalClass, ?_, ?_, ?_, ?_, ?_⟩
  · rw [finrank_abelianGrading_zero, finrank_abelianGrading_one]; omega
  · rw [finrank_abelianGrading_zero, finrank_abelianGrading_one]
  · rw [finrank_abelianGrading_one]; omega
  · rw [e22_finrank_derived, e22_schurDim]
  · intro h
    have hsd := superDim_of_isInPropP1List h
    rw [superDim_abelianSuper] at hsd
    rcases hsd with h' | h' | h' <;> simp at h'

/-- Additional counterexample to Proposition `p1` (`main.tex:381-388`): `(D^{15}+A_{1,1})^1`
(`d15_1Lie`, superdimension `(2 | 3)`) satisfies `IsNilpotent`, `IsMaximalClass`, `3 ≤ m + n ≤ 5`,
`1 ≤ n`, and `dim L² = dim M(L) = 3`, yet lies outside `IsInPropP1List` (distinguished from
`(D^{15}+A_{1,1})^3` by `schurDim = 3 ≠ 2`). -/
theorem d15_1_counterexample_p1 :
    let _ := d15_1Lie
    IsNilpotent (abelianGrading ℝ 2 3) ∧
    derivedSubmodule (abelianGrading ℝ 2 3) ≠ ⊥ ∧
    IsMaximalClass (abelianGrading ℝ 2 3) ∧
    3 ≤ Module.finrank ℝ ↥(abelianGrading ℝ 2 3 0) +
      Module.finrank ℝ ↥(abelianGrading ℝ 2 3 1) ∧
    Module.finrank ℝ ↥(abelianGrading ℝ 2 3 0) +
      Module.finrank ℝ ↥(abelianGrading ℝ 2 3 1) ≤ 5 ∧
    1 ≤ Module.finrank ℝ ↥(abelianGrading ℝ 2 3 1) ∧
    Module.finrank ℝ ↥(derivedSubmodule (abelianGrading ℝ 2 3)) =
      schurDim (abelianGrading ℝ 2 3) ∧
    ¬ IsInPropP1List (abelianGrading ℝ 2 3) := by
  let _ := d15_1Lie
  refine ⟨d15_1_isNilpotent,
    derivedSubmodule_ne_bot_of_finrank_pos (by rw [d15_1_finrank_derived]; omega),
    d15_1_isMaximalClass, ?_, ?_, ?_, ?_, ?_⟩
  · rw [finrank_abelianGrading_zero, finrank_abelianGrading_one]; omega
  · rw [finrank_abelianGrading_zero, finrank_abelianGrading_one]
  · rw [finrank_abelianGrading_one]; omega
  · rw [d15_1_finrank_derived, d15_1_schurDim]
  · intro h
    rw [isInPropP1List_def] at h
    rcases h with h | h | h
    · dsimp only at h; obtain ⟨e⟩ := h
      let _ := l22_9Lie
      have hsd := (superDim_eq_of_equiv e).trans (superDim_abelianSuper ℝ 2 2)
      rw [superDim_abelianSuper] at hsd; simp at hsd
    · dsimp only at h; obtain ⟨e⟩ := h
      let _ := threeA11Lie
      have hsd := (superDim_eq_of_equiv e).trans (superDim_abelianSuper ℝ 3 2)
      rw [superDim_abelianSuper] at hsd; simp at hsd
    · dsimp only at h; obtain ⟨e⟩ := h
      have hdim := @schurDim_eq_of_lieSuperEquiv ℝ _ _ _ _ _ _ _ _ _ _ _ _
        d15_1Lie d15_3Lie e
      rw [d15_1_schurDim, d15_3_schurDim] at hdim
      omega

end RefutePropP1

/-! ### Section 7: Disproof 5 — Unlabeled final `Proposition` (`main.tex:390-401`) -/

section RefuteFinalProposition

private lemma isGradedSubmodule_span_ev {m n : ℕ} (i : Fin m) :
    IsGradedSubmodule (abelianGrading ℝ m n)
      (Submodule.span ℝ ({ev ℝ i} : Set ((Fin m → ℝ) × (Fin n → ℝ)))) := by
  intro k x hx
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
  have h0 : c • (ev ℝ i : (Fin m → ℝ) × (Fin n → ℝ)) ∈ abelianGrading ℝ m n 0 :=
    Submodule.smul_mem _ c (ev_mem_zero ℝ i)
  rcases eq_zero_or_eq_one k with rfl | rfl
  · rw [proj_of_mem_same _ h0]
    exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton _))
  · rw [proj_of_mem_ne _ h0 (by decide)]
    exact zero_mem _

private lemma abelian11_schurDim :
    let _ := abelianModel ℝ 1 1
    schurDim (abelianGrading ℝ 1 1) = 2 := by
  let _ := abelianModel ℝ 1 1
  have hbr : ∀ x y : (Fin 1 → ℝ) × (Fin 1 → ℝ),
      (abelianModel ℝ 1 1).bracket x y = mkTableBracket 0 0 0 x y := fun x y ↦ by
    rw [abelianModel_bracket_apply, mkTableBracket_apply]
    ext <;> simp
  let u : Fin 1 → SuperExteriorSquare ℝ (abelianGrading ℝ 1 1) :=
    ![superWedge (abelianGrading ℝ 1 1) (od ℝ 0) (od ℝ 0)]
  let v : Fin 1 → SuperExteriorSquare ℝ (abelianGrading ℝ 1 1) :=
    ![superWedge (abelianGrading ℝ 1 1) (ev ℝ 0) (od ℝ 0)]
  let Φ0 : SuperExteriorSquare ℝ (abelianGrading ℝ 1 1) →ₗ[ℝ] ℝ :=
    evenCocycleLift 0 0 0 (abelianModel ℝ 1 1) hbr 0
      (mkFormBilinear (fun a b ↦ a 0 * b 0)
        (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
        (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
        (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
        (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring))
      (fun _ _ ↦ by simp) (fun _ ↦ by simp)
      (fun _ _ ↦ by simp [mkFormBilinear_apply]; ring)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
  let Ψ0 : SuperExteriorSquare ℝ (abelianGrading ℝ 1 1) →ₗ[ℝ] ℝ :=
    oddCocycleLift 0 0 0 (abelianModel ℝ 1 1) hbr
      (fun _ _ ↦ by simp)
      (mkFormBilinear (fun a b ↦ a 0 * b 0)
        (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
        (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
        (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
        (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring))
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
  let e := schurBasisEquivAbelian (abelianGrading ℝ 1 1) u v Fin.elim0 ![Φ0] ![Ψ0] Fin.elim0
    (fun i ↦ by
      fin_cases i
      rw [show (0 : ZMod 2) = 1 + 1 by decide]
      simpa [u] using superWedge_mem_grading (abelianGrading ℝ 1 1)
        (od_mem_one ℝ 0) (od_mem_one ℝ 0))
    (fun j ↦ by
      fin_cases j
      simpa [v] using superWedge_mem_grading (abelianGrading ℝ 1 1)
        (ev_mem_zero ℝ 0) (od_mem_one ℝ 0))
    (fun i ↦ by
      fin_cases i
      change exteriorKappa (abelianGrading ℝ 1 1)
        (superWedge (abelianGrading ℝ 1 1) (od ℝ 0) (od ℝ 0)) = 0
      rw [exteriorKappa_superWedge, abelianModel_bracket_apply])
    (fun j ↦ by
      fin_cases j
      change exteriorKappa (abelianGrading ℝ 1 1)
        (superWedge (abelianGrading ℝ 1 1) (ev ℝ 0) (od ℝ 0)) = 0
      rw [exteriorKappa_superWedge, abelianModel_bracket_apply])
    (span_superWedge_of_ev_od _
      (fun i j hij ↦ by omega)
      (fun i a ↦ by
        fin_cases i; fin_cases a
        exact Submodule.subset_span (Or.inl (Or.inr ⟨0, rfl⟩)))
      (fun a b _ ↦ by
        fin_cases a; fin_cases b
        exact Submodule.subset_span (Or.inl (Or.inl ⟨0, rfl⟩))))
    (fun i₁ i₂ ↦ by
      fin_cases i₁; fin_cases i₂
      change evenCocycleLift _ _ _ _ _ _ _ _ _ _ _ _ (superWedge _ _ _) = 1
      rw [evenCocycleLift_superWedge]; simp)
    (fun i j ↦ by
      fin_cases i; fin_cases j
      change evenCocycleLift _ _ _ _ _ _ _ _ _ _ _ _ (superWedge _ _ _) = 0
      rw [evenCocycleLift_superWedge]; simp)
    (fun j i ↦ by
      fin_cases j; fin_cases i
      change oddCocycleLift _ _ _ _ _ _ _ _ _ (superWedge _ _ _) = 0
      rw [oddCocycleLift_superWedge]; simp)
    (fun j₁ j₂ ↦ by
      fin_cases j₁; fin_cases j₂
      change oddCocycleLift _ _ _ _ _ _ _ _ _ (superWedge _ _ _) = 1
      rw [oddCocycleLift_superWedge]; simp)
    (fun l₁ _ ↦ Fin.elim0 l₁)
  exact schurDim_eq_of_equiv (abelianGrading ℝ 1 1) e

private lemma isCapable_zero_of_isCapable {L : Type} [AddCommGroup L] [Module ℝ L]
    [FiniteDimensional ℝ L] (ℒ : ZMod 2 → Submodule ℝ L) [DirectSum.Decomposition ℒ]
    [LieSuperalgebra ℝ ℒ] (h : IsCapable ℒ) :
    IsCapable.{0} ℒ := by
  rw [isCapable_def] at h
  rcases h with ⟨H, _, _, ℋ, _, _, ⟨e⟩⟩
  let _ := decompositionQuotientGrading ℋ (isGradedIdeal_centerSubmodule ℋ).isGradedSubmodule
  let _ := quotientLieSuperalgebra ℋ (isGradedIdeal_centerSubmodule ℋ)
  let π : ℋ →ₗₛ[ℝ] ℒ := e.symm.toHom.comp (mkQ ℋ (isGradedIdeal_centerSubmodule ℋ))
  have hsurj : Function.Surjective π :=
    e.symm.surjective.comp (mkQ_surjective ℋ (isGradedIdeal_centerSubmodule ℋ))
  have hker_pi : π.kerSubmodule = centerSubmodule ℋ := by
    ext x
    rw [Hom.mem_kerSubmodule_iff, Hom.comp_apply, LieSuperalgebra.Equiv.coe_toHom, mkQ_apply,
      Submodule.mkQ_apply, EmbeddingLike.map_eq_zero_iff, Submodule.Quotient.mk_eq_zero]
  let b0 := Module.finBasis ℝ ↥(ℒ 0)
  let b1 := Module.finBasis ℝ ↥(ℒ 1)
  have hv0 : ∀ i, ∃ x ∈ ℋ 0, π x = (b0 i : L) :=
    fun i ↦ Hom.exists_mem_preimage hsurj (b0 i).2
  have hv1 : ∀ j, ∃ x ∈ ℋ 1, π x = (b1 j : L) :=
    fun j ↦ Hom.exists_mem_preimage hsurj (b1 j).2
  choose v0 hv0_mem hv0_eq using hv0
  choose v1 hv1_mem hv1_eq using hv1
  let v : Fin (Module.finrank ℝ ↥(ℒ 0)) ⊕ Fin (Module.finrank ℝ ↥(ℒ 1)) → H := Sum.elim v0 v1
  let V : Submodule ℝ H := Submodule.span ℝ (Set.range v)
  have hV_surj : ∀ y : L, ∃ x ∈ V, π x = y := by
    intro y
    let c0 := b0.repr ⟨proj ℒ 0 y, proj_mem ℒ 0 y⟩
    let c1 := b1.repr ⟨proj ℒ 1 y, proj_mem ℒ 1 y⟩
    refine ⟨∑ i, c0 i • v0 i + ∑ j, c1 j • v1 j,
      add_mem
        (Submodule.sum_mem _ fun i _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl i, rfl⟩))
        (Submodule.sum_mem _ fun j _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr j, rfl⟩)), ?_⟩
    have hs0 := congrArg Subtype.val (b0.sum_repr ⟨proj ℒ 0 y, proj_mem ℒ 0 y⟩)
    have hs1 := congrArg Subtype.val (b1.sum_repr ⟨proj ℒ 1 y, proj_mem ℒ 1 y⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower] at hs0 hs1
    simp only [map_add, map_sum, map_smul, hv0_eq, hv1_eq]
    dsimp only [c0, c1]
    rw [hs0, hs1, proj_zero_add_proj_one]
  let S : Submodule ℝ H :=
    Submodule.span ℝ (Set.range v ∪ Set.range (fun p : _ × _ ↦ bracket ℋ (v p.1) (v p.2)))
  have _ : Module.Finite ℝ ↥S :=
    Module.Finite.span_of_finite ℝ ((Set.finite_range _).union (Set.finite_range _))
  have hV_le : V ≤ S := Submodule.span_mono Set.subset_union_left
  have hv_hom : ∀ s, v s ∈ ℋ 0 ∨ v s ∈ ℋ 1 :=
    Sum.rec (fun i ↦ Or.inl (hv0_mem i)) (fun j ↦ Or.inr (hv1_mem j))
  have hSg : IsGradedSubmodule ℋ S := by
    intro k x hx
    induction hx using Submodule.span_induction with
    | mem z hz =>
      rcases hz with ⟨s, rfl⟩ | ⟨p, rfl⟩
      · rcases hv_hom s with hs | hs
        · rcases eq_zero_or_eq_one k with rfl | rfl
          · rw [proj_of_mem_same ℋ hs]; exact Submodule.subset_span (Or.inl ⟨s, rfl⟩)
          · rw [proj_of_mem_ne ℋ hs (by decide)]; exact zero_mem _
        · rcases eq_zero_or_eq_one k with rfl | rfl
          · rw [proj_of_mem_ne ℋ hs (by decide)]; exact zero_mem _
          · rw [proj_of_mem_same ℋ hs]; exact Submodule.subset_span (Or.inl ⟨s, rfl⟩)
      · have hbr_hom : ∀ (a b : ZMod 2), v p.1 ∈ ℋ a → v p.2 ∈ ℋ b →
            proj ℋ k (bracket ℋ (v p.1) (v p.2)) ∈ S := fun a b ha hb ↦ by
          have hm := bracket_mem_grading ha hb
          by_cases hkab : a + b = k
          · subst hkab; rw [proj_of_mem_same ℋ hm]; exact Submodule.subset_span (Or.inr ⟨p, rfl⟩)
          · rw [proj_of_mem_ne ℋ hm hkab]; exact zero_mem _
        rcases hv_hom p.1 with h1 | h1 <;> rcases hv_hom p.2 with h2 | h2
        · exact hbr_hom 0 0 h1 h2
        · exact hbr_hom 0 1 h1 h2
        · exact hbr_hom 1 0 h1 h2
        · exact hbr_hom 1 1 h1 h2
    | zero => simp [zero_mem]
    | add _ _ _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul _ _ _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha
  have hV_br : ∀ a ∈ V, ∀ b ∈ V, bracket ℋ a b ∈ S := by
    intro a ha b hb
    induction ha using Submodule.span_induction with
    | mem _ ha' =>
      rcases ha' with ⟨s₁, rfl⟩
      induction hb using Submodule.span_induction with
      | mem _ hb' =>
        rcases hb' with ⟨s₂, rfl⟩
        exact Submodule.subset_span (Or.inr ⟨(s₁, s₂), rfl⟩)
      | zero => simp [zero_mem]
      | add _ _ _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
      | smul _ _ _ h1 => rw [map_smul]; exact Submodule.smul_mem _ _ h1
    | zero => simp [zero_mem]
    | add _ _ _ _ h1 h2 => simp only [map_add, LinearMap.add_apply]; exact add_mem h1 h2
    | smul _ _ _ h1 => simp only [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ _ h1
  have hS_br : ∀ a ∈ S, ∀ b ∈ S, bracket ℋ a b ∈ S := by
    intro a _ b _
    obtain ⟨a', ha'V, ha'eq⟩ := hV_surj (π a)
    obtain ⟨b', hb'V, hb'eq⟩ := hV_surj (π b)
    have haZ : a - a' ∈ centerSubmodule ℋ := by
      rw [← hker_pi, Hom.mem_kerSubmodule_iff, map_sub, ha'eq, sub_self]
    have hbZ : b - b' ∈ centerSubmodule ℋ := by
      rw [← hker_pi, Hom.mem_kerSubmodule_iff, map_sub, hb'eq, sub_self]
    have h1 : bracket ℋ a b = bracket ℋ a' b + bracket ℋ (a - a') b := by
      rw [← LinearMap.add_apply, ← map_add, add_sub_cancel]
    have h2 : bracket ℋ a' b = bracket ℋ a' b' + bracket ℋ a' (b - b') := by
      rw [← map_add, add_sub_cancel]
    have hz1 : bracket ℋ (a - a') b = 0 := (mem_centerSubmodule_iff ℋ).mp haZ b
    have hz2 : bracket ℋ a' (b - b') = 0 := by
      have hhom : ∀ {i j : ZMod 2} {x y : H},
          x ∈ ℋ i → y ∈ ℋ j → y ∈ centerSubmodule ℋ → bracket ℋ x y = 0 := fun hx hy hyZ ↦ by
        rw [bracket_skew hx hy, (mem_centerSubmodule_iff ℋ).mp hyZ _, smul_zero, neg_zero]
      have hz0 := isGradedSubmodule_centerSubmodule ℋ 0 (b - b') hbZ
      have hz1' := isGradedSubmodule_centerSubmodule ℋ 1 (b - b') hbZ
      rw [← proj_zero_add_proj_one ℋ a', ← proj_zero_add_proj_one ℋ (b - b')]
      simp only [map_add, LinearMap.add_apply,
        hhom (proj_mem ℋ 0 a') (proj_mem ℋ 0 _) hz0,
        hhom (proj_mem ℋ 1 a') (proj_mem ℋ 0 _) hz0,
        hhom (proj_mem ℋ 0 a') (proj_mem ℋ 1 _) hz1',
        hhom (proj_mem ℋ 1 a') (proj_mem ℋ 1 _) hz1', add_zero]
    rw [h1, h2, hz1, hz2, add_zero, add_zero]
    exact hV_br a' ha'V b' hb'V
  let _ := decompositionSubGrading ℋ hSg
  let _ := subalgebra ℋ hSg hS_br
  let ℋS := subGrading ℋ S
  let eFin : (Fin (Module.finrank ℝ ↥S) → ℝ) ≃ₗ[ℝ] ↥S := (Module.finBasis ℝ ↥S).equivFun.symm
  let 𝒢 := comapGrading ℋS eFin
  let inst𝒢 : LieSuperalgebra ℝ 𝒢 :=
    { bracket := LinearMap.mk₂ ℝ (fun x y ↦ eFin.symm (bracket ℋS (eFin x) (eFin y)))
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
      bracket_mem_grading := fun {i j x y} hx hy ↦ by
        rw [mem_comapGrading_iff] at hx hy ⊢
        simpa only [LinearMap.mk₂_apply, LinearEquiv.apply_symm_apply] using
          bracket_mem_grading hx hy
      bracket_skew := fun {i j x y} hx hy ↦ by
        rw [mem_comapGrading_iff] at hx hy
        have hb := congrArg eFin.symm (bracket_skew hx hy)
        rcases Int.units_eq_one_or (koszulSign i j) with hc | hc <;> simpa [hc] using hb
      bracket_jacobi := fun {i j x y} z hx hy ↦ by
        rw [mem_comapGrading_iff] at hx hy
        have hb := congrArg eFin.symm (bracket_jacobi (eFin z) hx hy)
        rcases Int.units_eq_one_or (koszulSign i j) with hc | hc <;> simpa [hc] using hb }
  let π₀ : 𝒢 →ₗₛ[ℝ] ℒ :=
    { toLinearMap := π.toLinearMap.comp (S.subtype.comp eFin.toLinearMap)
      map_mem' := fun {i x} hx ↦ by
        rw [mem_comapGrading_iff, mem_subGrading_iff] at hx
        exact π.map_mem hx
      map_bracket' := fun x y ↦ by
        change π (eFin (eFin.symm (bracket ℋS (eFin x) (eFin y))) : H) =
          bracket ℒ (π (eFin x : H)) (π (eFin y : H))
        rw [eFin.apply_symm_apply, coe_subalgebra_bracket, π.map_bracket] }
  have hsurj₀ : Function.Surjective π₀ := fun y ↦ by
    obtain ⟨x, hxV, hxy⟩ := hV_surj y
    refine ⟨eFin.symm ⟨x, hV_le hxV⟩, ?_⟩
    change π (eFin (eFin.symm ⟨x, hV_le hxV⟩) : H) = y
    rw [eFin.apply_symm_apply]; exact hxy
  have hker₀ : π₀.kerSubmodule = centerSubmodule 𝒢 := by
    ext x
    rw [Hom.mem_kerSubmodule_iff, mem_centerSubmodule_iff]
    constructor
    · intro hx y
      have hxZ : (eFin x : H) ∈ centerSubmodule ℋ := by
        rw [← hker_pi, Hom.mem_kerSubmodule_iff]; exact hx
      apply eFin.injective
      change eFin (eFin.symm (bracket ℋS (eFin x) (eFin y))) = eFin 0
      rw [eFin.apply_symm_apply, map_zero]
      apply Subtype.ext
      rw [coe_subalgebra_bracket, ZeroMemClass.coe_zero]
      exact (mem_centerSubmodule_iff ℋ).mp hxZ (eFin y : H)
    · intro hx
      change π (eFin x : H) = 0
      rw [← Hom.mem_kerSubmodule_iff, hker_pi, mem_centerSubmodule_iff]
      intro h
      obtain ⟨y, hyV, hy_eq⟩ := hV_surj (π h)
      have hhy : h - y ∈ centerSubmodule ℋ := by
        rw [← hker_pi, Hom.mem_kerSubmodule_iff, map_sub, hy_eq, sub_self]
      have hy0 : bracket ℋ (eFin x : H) y = 0 := by
        have hbx := congrArg (fun z : ↥S ↦ (z : H))
          (congrArg eFin (hx (eFin.symm ⟨y, hV_le hyV⟩)))
        change (eFin (eFin.symm (bracket ℋS (eFin x)
            (eFin (eFin.symm ⟨y, hV_le hyV⟩)))) : H) = (eFin 0 : H) at hbx
        rwa [eFin.apply_symm_apply, eFin.apply_symm_apply, coe_subalgebra_bracket, map_zero,
          ZeroMemClass.coe_zero] at hbx
      have hhy0 : bracket ℋ (eFin x : H) (h - y) = 0 := by
        have hhom : ∀ {i j : ZMod 2} {a b : H},
            a ∈ ℋ i → b ∈ ℋ j → b ∈ centerSubmodule ℋ → bracket ℋ a b = 0 := fun ha hb hbZ ↦ by
          rw [bracket_skew ha hb, (mem_centerSubmodule_iff ℋ).mp hbZ _, smul_zero, neg_zero]
        have hz0 := isGradedSubmodule_centerSubmodule ℋ 0 (h - y) hhy
        have hz1 := isGradedSubmodule_centerSubmodule ℋ 1 (h - y) hhy
        rw [← proj_zero_add_proj_one ℋ (eFin x : H), ← proj_zero_add_proj_one ℋ (h - y)]
        simp only [map_add, LinearMap.add_apply,
          hhom (proj_mem ℋ 0 _) (proj_mem ℋ 0 _) hz0,
          hhom (proj_mem ℋ 1 _) (proj_mem ℋ 0 _) hz0,
          hhom (proj_mem ℋ 0 _) (proj_mem ℋ 1 _) hz1,
          hhom (proj_mem ℋ 1 _) (proj_mem ℋ 1 _) hz1, add_zero]
      calc bracket ℋ (eFin x : H) h
          = bracket ℋ (eFin x : H) y + bracket ℋ (eFin x : H) (h - y) := by
            rw [← map_add, add_sub_cancel]
        _ = 0 := by rw [hy0, hhy0, add_zero]
  let hkerI := Hom.isGradedIdeal_kerSubmodule π₀
  let _ := decompositionQuotientGrading 𝒢 (isGradedIdeal_centerSubmodule 𝒢).isGradedSubmodule
  let _ := quotientLieSuperalgebra 𝒢 (isGradedIdeal_centerSubmodule 𝒢)
  let _ := decompositionQuotientGrading 𝒢 hkerI.isGradedSubmodule
  let _ := quotientLieSuperalgebra 𝒢 hkerI
  have eQ₀ := (quotientEquivOfEq 𝒢 (isGradedIdeal_centerSubmodule 𝒢) hkerI hker₀.symm).trans
    (quotientEquivOfSurjective π₀ hsurj₀)
  rw [isCapable_def]
  exact ⟨Fin (Module.finrank ℝ ↥S) → ℝ, inferInstance, inferInstance, 𝒢, inferInstance, inst𝒢,
    ⟨eQ₀.symm⟩⟩

/-- Non-capability of `A(1 | 0) ⊕ Heis(1 | 1)` (`a10Heis11Lie`): letting `N = L² = span {b}`
(`ev ℝ 1`), the quotient `L / N ≃ A(1 | 1)` has `dim M(L / N) = 2 = dim M(L) + dim(N ∩ L²)`,
so `N ≤ Z*(L)` by Theorem `tt` (`main.tex:152`), hence `Z*(L) ≠ ⊥` and `L` is not capable. -/
theorem a10Heis11_not_isCapable :
    let _ := a10Heis11Lie
    ¬ IsCapable (abelianGrading ℝ 2 1) := by
  let _ := a10Heis11Lie
  let _ := abelianModel ℝ 1 1
  let N : Submodule ℝ ((Fin 2 → ℝ) × (Fin 1 → ℝ)) := Submodule.span ℝ {ev ℝ 1}
  have hNZ : N ≤ centerSubmodule (abelianGrading ℝ 2 1) := by
    rw [Submodule.span_le, Set.singleton_subset_iff]
    exact a10Heis11_ev_mem_center 1
  have hN : IsGradedIdeal (abelianGrading ℝ 2 1) N :=
    isGradedIdeal_of_le_centerSubmodule _ (isGradedSubmodule_span_ev 1) hNZ
  let πLin : ((Fin 2 → ℝ) × (Fin 1 → ℝ)) →ₗ[ℝ] ((Fin 1 → ℝ) × (Fin 1 → ℝ)) :=
    { toFun := fun x ↦ (fun _ ↦ x.1 0, x.2)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let π : abelianGrading ℝ 2 1 →ₗₛ[ℝ] abelianGrading ℝ 1 1 :=
    { toLinearMap := πLin
      map_mem' := fun {i x} hx ↦ by
        rcases eq_zero_or_eq_one i with rfl | rfl
        · rw [mem_abelianSuper_zero_iff] at hx ⊢; exact hx
        · rw [mem_abelianSuper_one_iff] at hx ⊢
          funext _; change x.1 0 = 0; rw [hx]; rfl
      map_bracket' := fun x y ↦ by
        change πLin (a10Heis11Lie.bracket x y) = (abelianModel ℝ 1 1).bracket _ _
        rw [a10Heis11Lie_bracket, abelianModel_bracket_apply]
        refine Prod.ext (funext fun _ ↦ ?_) (funext fun _ ↦ rfl)
        change (if (0 : Fin 2) = 1 then x.2 0 * y.2 0 else 0) = 0
        simp }
  have hsurj : Function.Surjective π := fun y ↦
    ⟨(fun i ↦ if i = 0 then y.1 0 else 0, y.2),
      Prod.ext (funext fun i ↦ by
        fin_cases i; change (if (0 : Fin 2) = 0 then y.1 0 else 0) = y.1 0; simp)
        (funext fun _ ↦ rfl)⟩
  have hker : π.kerSubmodule = N := by
    ext x
    rw [Hom.mem_kerSubmodule_iff, Submodule.mem_span_singleton]
    constructor
    · intro hx
      refine ⟨x.1 1, Prod.ext (funext fun i ↦ ?_) (funext fun a ↦ ?_)⟩
      · have h0 : x.1 0 = 0 := congrFun (congrArg Prod.fst hx) 0
        rcases fin2_cases i with rfl | rfl <;> simp [h0]
      · have h1 : x.2 a = 0 := congrFun (congrArg Prod.snd hx) a
        simp [h1]
    · rintro ⟨c, rfl⟩
      rw [map_smul, smul_eq_zero]
      right
      change πLin (ev ℝ 1) = 0
      refine Prod.ext (funext fun _ ↦ ?_) (funext fun _ ↦ ?_) <;> simp [πLin]
  let _ := decompositionQuotientGrading (abelianGrading ℝ 2 1) hN.isGradedSubmodule
  let _ := quotientLieSuperalgebra (abelianGrading ℝ 2 1) hN
  let hkerI := Hom.isGradedIdeal_kerSubmodule π
  let _ := decompositionQuotientGrading (abelianGrading ℝ 2 1) hkerI.isGradedSubmodule
  let _ := quotientLieSuperalgebra (abelianGrading ℝ 2 1) hkerI
  have eQ := (quotientEquivOfEq (abelianGrading ℝ 2 1) hN hkerI hker.symm).trans
    (quotientEquivOfSurjective π hsurj)
  have hdimQ : schurDim (quotientGrading (abelianGrading ℝ 2 1) N) = 2 := by
    have h1 := @schurDim_eq_of_lieSuperEquiv ℝ _ _ _ _ _ _ _ _ _ _ _ _
      (quotientLieSuperalgebra (abelianGrading ℝ 2 1) hN)
      (abelianModel ℝ 1 1) eQ
    exact h1.trans abelian11_schurDim
  have hinter : Module.finrank ℝ ↥(N ⊓ derivedSubmodule (abelianGrading ℝ 2 1)) = 1 := by
    have heq : N ⊓ derivedSubmodule (abelianGrading ℝ 2 1) =
        derivedSubmodule (abelianGrading ℝ 2 1) := by
      rw [a10Heis11_derivedSubmodule, inf_idem]
    rw [heq, a10Heis11_finrank_derived]
  have hN_le : N ≤ epicenter (abelianGrading ℝ 2 1) :=
    ((theorem_tt (abelianGrading ℝ 2 1) hN hNZ).out 1 4).mp <| by
      rw [hdimQ, a10Heis11_schurDim, hinter]; norm_num
  dsimp only
  intro hcap
  have hepi := (isCapable_iff_epicenter_eq_bot _).mp (isCapable_zero_of_isCapable _ hcap)
  have hmem : (ev ℝ 1 : (Fin 2 → ℝ) × (Fin 1 → ℝ)) ∈ (⊥ : Submodule ℝ _) :=
    hepi ▸ hN_le (Submodule.subset_span (Set.mem_singleton _))
  exact ev_ne_zero ℝ (n := 1) (1 : Fin 2) ((Submodule.mem_bot ℝ).mp hmem)

/-- Non-capability of `(D^{15}+A_{1,1})^3` (`d15_3Lie`): letting `N = span {b}` (`ev ℝ 1`),
the quotient `(D^{15}+A_{1,1})^3 / N` is isomorphic to `L_{1,3}^{(5)}`, so
`dim M(L / N) = 3 = 2 + 1 = dim M(L) + dim(N ∩ L²)`, hence `N ≤ Z*(L)` by Theorem `tt`
(`main.tex:152`) and `(D^{15}+A_{1,1})^3` is not capable (refuting the final sentence of the proof
of the unlabeled final Proposition, `main.tex:399`). -/
theorem d15_3_not_isCapable :
    let _ := d15_3Lie
    ¬ IsCapable (abelianGrading ℝ 2 3) := by
  let _ := d15_3Lie
  let _ := l13_5Lie
  let N : Submodule ℝ ((Fin 2 → ℝ) × (Fin 3 → ℝ)) := Submodule.span ℝ {ev ℝ 1}
  have hNZ : N ≤ centerSubmodule (abelianGrading ℝ 2 3) := by
    rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, mem_centerSubmodule_iff]
    intro y
    rw [d15_3Lie_bracket, d15Lie_bracket]
    refine Prod.ext (funext fun i ↦ ?_) (funext fun k ↦ ?_)
    · rcases fin2_cases i with rfl | rfl <;> simp
    · rcases fin3_cases k with rfl | rfl | rfl <;> simp
  have hN : IsGradedIdeal (abelianGrading ℝ 2 3) N :=
    isGradedIdeal_of_le_centerSubmodule _ (isGradedSubmodule_span_ev 1) hNZ
  let πLin : ((Fin 2 → ℝ) × (Fin 3 → ℝ)) →ₗ[ℝ] ((Fin 1 → ℝ) × (Fin 3 → ℝ)) :=
    { toFun := fun x ↦ (fun _ ↦ x.1 0, x.2)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let π : abelianGrading ℝ 2 3 →ₗₛ[ℝ] abelianGrading ℝ 1 3 :=
    { toLinearMap := πLin
      map_mem' := fun {i x} hx ↦ by
        rcases eq_zero_or_eq_one i with rfl | rfl
        · rw [mem_abelianSuper_zero_iff] at hx ⊢; exact hx
        · rw [mem_abelianSuper_one_iff] at hx ⊢
          funext _; change x.1 0 = 0; rw [hx]; rfl
      map_bracket' := fun x y ↦ by
        change πLin (d15_3Lie.bracket x y) = l13_5Lie.bracket (πLin x) (πLin y)
        rw [d15_3Lie_bracket, d15Lie_bracket, l13_5Lie_bracket]
        refine Prod.ext (funext fun _ ↦ ?_) (funext fun k ↦ ?_)
        · dsimp only [πLin, LinearMap.coe_mk, AddHom.coe_mk]; simp
        · rcases fin3_cases k with rfl | rfl | rfl <;> simp [πLin] }
  have hsurj : Function.Surjective π := fun y ↦
    ⟨(fun i ↦ if i = 0 then y.1 0 else 0, y.2),
      Prod.ext (funext fun i ↦ by
        fin_cases i; change (if (0 : Fin 2) = 0 then y.1 0 else 0) = y.1 0; simp)
        (funext fun _ ↦ rfl)⟩
  have hker : π.kerSubmodule = N := by
    ext x
    rw [Hom.mem_kerSubmodule_iff, Submodule.mem_span_singleton]
    constructor
    · intro hx
      refine ⟨x.1 1, Prod.ext (funext fun i ↦ ?_) (funext fun a ↦ ?_)⟩
      · have h0 : x.1 0 = 0 := congrFun (congrArg Prod.fst hx) 0
        rcases fin2_cases i with rfl | rfl <;> simp [h0]
      · have h1 : x.2 a = 0 := congrFun (congrArg Prod.snd hx) a
        simp [h1]
    · rintro ⟨c, rfl⟩
      rw [map_smul, smul_eq_zero]
      right
      change πLin (ev ℝ 1) = 0
      refine Prod.ext (funext fun _ ↦ ?_) (funext fun _ ↦ ?_) <;> simp [πLin]
  let _ := decompositionQuotientGrading (abelianGrading ℝ 2 3) hN.isGradedSubmodule
  let _ := quotientLieSuperalgebra (abelianGrading ℝ 2 3) hN
  let hkerI := Hom.isGradedIdeal_kerSubmodule π
  let _ := decompositionQuotientGrading (abelianGrading ℝ 2 3) hkerI.isGradedSubmodule
  let _ := quotientLieSuperalgebra (abelianGrading ℝ 2 3) hkerI
  have eQ := (quotientEquivOfEq (abelianGrading ℝ 2 3) hN hkerI hker.symm).trans
    (quotientEquivOfSurjective π hsurj)
  have hdimQ : schurDim (quotientGrading (abelianGrading ℝ 2 3) N) = 3 := by
    have h1 := @schurDim_eq_of_lieSuperEquiv ℝ _ _ _ _ _ _ _ _ _ _ _ _
      (quotientLieSuperalgebra (abelianGrading ℝ 2 3) hN) l13_5Lie eQ
    exact h1.trans l13_5_schurDim
  have hN_le_der : N ≤ derivedSubmodule (abelianGrading ℝ 2 3) := by
    rw [d15_3_derivedSubmodule, Submodule.span_le, Set.singleton_subset_iff]
    exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
      (Set.mem_singleton _)))
  have hinter : Module.finrank ℝ ↥(N ⊓ derivedSubmodule (abelianGrading ℝ 2 3)) = 1 := by
    rw [inf_eq_left.mpr hN_le_der]
    exact finrank_span_singleton (ev_ne_zero ℝ (n := 3) (1 : Fin 2))
  have hN_le : N ≤ epicenter (abelianGrading ℝ 2 3) :=
    ((theorem_tt (abelianGrading ℝ 2 3) hN hNZ).out 1 4).mp <| by
      rw [hdimQ, d15_3_schurDim, hinter]; norm_num
  dsimp only
  intro hcap
  have hepi := (isCapable_iff_epicenter_eq_bot _).mp (isCapable_zero_of_isCapable _ hcap)
  have hmem : (ev ℝ 1 : (Fin 2 → ℝ) × (Fin 3 → ℝ)) ∈ (⊥ : Submodule ℝ _) :=
    hepi ▸ hN_le (Submodule.subset_span (Set.mem_singleton _))
  exact ev_ne_zero ℝ (n := 3) (1 : Fin 2) ((Submodule.mem_bot ℝ).mp hmem)

/-- Disproof of the unlabeled final `Proposition` (`main.tex:390-401`, `arXiv:2309.05415v2`):
even under all strongest standing and local hypotheses (`IsNilpotent`, `derivedSubmodule ≠ ⊥`,
`IsMaximalClass`, `IsStrictMaximalClass`, `3 ≤ m + n ≤ 5`, `1 ≤ n`, and `dim M(L) = dim L²`), a
nilpotent Lie superalgebra of maximal class need not be capable, witnessed by
`A(1 | 0) ⊕ Heis(1 | 1)` (`a10Heis11Lie`). -/
theorem refute_final_proposition :
    ¬ (∀ (L : Type) [AddCommGroup L] [Module ℝ L] [FiniteDimensional ℝ L]
        (ℒ : ZMod 2 → Submodule ℝ L) [DirectSum.Decomposition ℒ] [LieSuperalgebra ℝ ℒ],
        IsNilpotent ℒ →
        derivedSubmodule ℒ ≠ ⊥ →
        IsMaximalClass ℒ →
        IsStrictMaximalClass ℒ →
        3 ≤ Module.finrank ℝ ↥(ℒ 0) + Module.finrank ℝ ↥(ℒ 1) →
        Module.finrank ℝ ↥(ℒ 0) + Module.finrank ℝ ↥(ℒ 1) ≤ 5 →
        1 ≤ Module.finrank ℝ ↥(ℒ 1) →
        schurDim ℒ = Module.finrank ℝ ↥(derivedSubmodule ℒ) →
        IsCapable ℒ) := by
  intro h
  let _ := a10Heis11Lie
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := a10Heis11_hyps
  exact a10Heis11_not_isCapable <|
    h ((Fin 2 → ℝ) × (Fin 1 → ℝ)) (abelianGrading ℝ 2 1) h1 h2 h3 h4 h5 h6 h7
      (by rw [a10Heis11_schurDim, a10Heis11_finrank_derived])

end RefuteFinalProposition

/-! ### Section 8: Case-1 literal table-typo impossibility results -/

section Case1LiteralTableTypos

/-- Literal Table 1 typo for `L_{1,2}^{(3)}` (`main.tex:202`, `arXiv:2309.05415v2`): the printed
relation `[α, β] = α` violates `ℤ₂`-grading, since two odd elements bracket into the even part
`ℒ 0`, whereas `od ℝ 0` (`α`) has nonzero odd coordinate. -/
theorem l12_3_literal_table1_ungraded :
    ∀ (inst : LieSuperalgebra ℝ (abelianGrading ℝ 1 2)),
      inst.bracket (od ℝ 0) (od ℝ 1) ≠ od ℝ 0 := by
  intro inst h
  have hmem : inst.bracket (od ℝ 0) (od ℝ 1) ∈ abelianGrading ℝ 1 2 0 := by
    rw [show (0 : ZMod 2) = 1 + 1 by decide]
    exact inst.bracket_mem_grading (od_mem_one ℝ 0) (od_mem_one ℝ 1)
  rw [h, mem_abelianSuper_zero_iff, od_snd] at hmem
  have h0 := congrFun hmem 0
  simp at h0

/-- Literal Table 6 typo for `(D^{15}+A_{1,1})^2` (`main.tex:278`, `arXiv:2309.05415v2`): the table
simultaneously assigns `[a, γ] = β` and `[a, γ] = -b`, which cannot hold for any Lie superalgebra
on `(Fin 2 → ℝ) × (Fin 3 → ℝ)` because `β = od ℝ 1 ≠ -ev ℝ 1 = -b`. -/
theorem d15_2_literal_table6_contradictory :
    ¬ ∃ (inst : LieSuperalgebra ℝ (abelianGrading ℝ 2 3)),
      inst.bracket (ev ℝ 0) (od ℝ 2) = od ℝ 1 ∧
      inst.bracket (ev ℝ 0) (od ℝ 2) = -ev ℝ 1 := by
  rintro ⟨_, h1, h2⟩
  have hEq := h1.symm.trans h2
  have h0 := congrFun (congrArg Prod.snd hEq) 1
  rw [od_snd, Prod.snd_neg, ev_snd] at h0
  simp at h0

end Case1LiteralTableTypos

end Papers.arxiv_2309_05415
