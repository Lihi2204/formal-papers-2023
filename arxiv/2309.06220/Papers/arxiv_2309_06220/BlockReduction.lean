module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Fisher, Mengzhen Liu, "Minimisation of
   2-coverings of genus 2 Jacobians", arXiv:2309.06220, https://arxiv.org/abs/2309.06220, DOI:
   https://doi.org/10.1007/s00229-024-01602-x. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_06220.CaseReduction

import Mathlib.Data.Nat.Find
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Block-Diagonal Coordinate Changes, Minimal Cases, and Step 4/5 Bridges

Block-diagonal `GL_4(𝒪)` constructors (`blockDiag31GL`, `blockDiag121GL`, `blockDiag211GL`),
elementary upper-triangular transvections, local `GL_n(𝒪) → GL_n(k)` lifts, `NotEarlierCase`
minimality and duality (`revDualGLO`), and `MainAlgIter` Step 4/5 induction bridges, proved under
standard Lean axioms from Tom Fisher and Mengzhen Liu, *Minimisation of 2-coverings of genus 2
Jacobians* (`arXiv:2309.06220`, Sections 3 and 5).

## Source correspondence

`main.tex` (`arXiv:2309.06220`), Section 5 (`\label{sec:proof}`,
lines 677–929). Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2309_06220

open scoped Matrix

/-! ### 1. Minimality Predicate `NotEarlierCase` and `revDualGLO` Duality -/

section MinimalCaseAndDual

/-- `NotEarlierCase 𝒪 c H` expresses that neither `quadGLOAct H U` nor `dualQuad (quadGLOAct H U)`
satisfies `CaseTableHyp c'` for any strictly earlier case `c' < c`. -/
def NotEarlierCase (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (c : Fin 8) (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) : Prop :=
  ∀ c' : Fin 8, c' < c → ∀ U : GL (Fin 4) 𝒪,
    ¬ CaseTableHyp 𝒪 (K := K) c' (quadGLOAct H U) ∧
      ¬ CaseTableHyp 𝒪 (K := K) c' (dualQuad (quadGLOAct H U))

/-- Definitional unfolding of `NotEarlierCase`. -/
theorem notEarlierCase_def (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (c : Fin 8) (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) :
    NotEarlierCase 𝒪 (K := K) c H ↔
      ∀ c' : Fin 8, c' < c → ∀ U : GL (Fin 4) 𝒪,
        ¬ CaseTableHyp 𝒪 (K := K) c' (quadGLOAct H U) ∧
          ¬ CaseTableHyp 𝒪 (K := K) c' (dualQuad (quadGLOAct H U)) := by rfl

/-- `NotEarlierCase` is invariant under `quadGLOAct`. -/
theorem notEarlierCase_quadGLOAct (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (c : Fin 8) (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) (V : GL (Fin 4) 𝒪) :
    NotEarlierCase 𝒪 (K := K) c (quadGLOAct H V) ↔ NotEarlierCase 𝒪 (K := K) c H := by
  constructor
  · intro h c' hc' U
    simpa [quadGLOAct_mul] using h c' hc' (V⁻¹ * U)
  · intro h c' hc' U
    simpa [quadGLOAct_mul] using h c' hc' (V * U)

/-- `NotEarlierCase` is invariant under `dualQuad`. -/
theorem notEarlierCase_dualQuad (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (c : Fin 8) (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) :
    NotEarlierCase 𝒪 (K := K) c (dualQuad H) ↔ NotEarlierCase 𝒪 (K := K) c H := by
  have himp (H₀ : QuadraticForm 𝒪 (Fin 6 → 𝒪)) (h : NotEarlierCase 𝒪 (K := K) c H₀) :
      NotEarlierCase 𝒪 (K := K) c (dualQuad H₀) := by
    intro c' hc' U
    have h1 := h c' hc' (glInvTranspose U)
    have heq1 : quadGLOAct (dualQuad H₀) U = dualQuad (quadGLOAct H₀ (glInvTranspose U)) := by
      rw [dualQuad_quadGLOAct, glInvTranspose_glInvTranspose]
    have heq2 : dualQuad (quadGLOAct (dualQuad H₀) U) = quadGLOAct H₀ (glInvTranspose U) := by
      rw [dualQuad_quadGLOAct, dualQuad_dualQuad]
    rw [heq2, heq1]
    exact ⟨h1.2, h1.1⟩
  exact ⟨fun h ↦ by simpa using himp (dualQuad H) h, himp H⟩

/-- Any form satisfying `CaseTableHyp c₀ H` has a minimal case `c ≤ c₀` (up to `GL_4(𝒪)` and
`dualQuad`) satisfying both `CaseTableHyp c H₁` and `NotEarlierCase c H₁`. -/
theorem exists_minimal_caseTableHyp (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (π : 𝒪) (hπ : Irreducible π) {c₀ : Fin 8} {H : QuadraticForm 𝒪 (Fin 6 → 𝒪)}
    (hH : CaseTableHyp 𝒪 (K := K) c₀ H) :
    ∃ (c : Fin 8) (H₁ : QuadraticForm 𝒪 (Fin 6 → 𝒪)),
      c ≤ c₀ ∧ CaseTableHyp 𝒪 (K := K) c H₁ ∧ NotEarlierCase 𝒪 (K := K) c H₁ ∧
        (∀ n, MainAlgIter 𝒪 (K := K) π hπ n H ↔ MainAlgIter 𝒪 (K := K) π hπ n H₁) := by
  classical
  let P : ℕ → Prop := fun m ↦ ∃ (hm : m < 8) (U : GL (Fin 4) 𝒪),
    CaseTableHyp 𝒪 (K := K) ⟨m, hm⟩ (quadGLOAct H U) ∨
      CaseTableHyp 𝒪 (K := K) ⟨m, hm⟩ (dualQuad (quadGLOAct H U))
  have hex : ∃ m, P m := ⟨c₀.1, c₀.2, 1, Or.inl (by simpa using hH)⟩
  let m := Nat.find hex
  have hm_spec := Nat.find_spec hex
  have hm_le : m ≤ c₀.1 := Nat.find_min' hex ⟨c₀.2, 1, Or.inl (by simpa using hH)⟩
  obtain ⟨hm, U, hcase⟩ := hm_spec
  let c : Fin 8 := ⟨m, hm⟩
  have hnot (H₀ : QuadraticForm 𝒪 (Fin 6 → 𝒪))
      (heq : ∀ U' : GL (Fin 4) 𝒪, ∃ V : GL (Fin 4) 𝒪,
        (quadGLOAct H₀ U' = quadGLOAct H V ∧
          dualQuad (quadGLOAct H₀ U') = dualQuad (quadGLOAct H V)) ∨
        (quadGLOAct H₀ U' = dualQuad (quadGLOAct H V) ∧
          dualQuad (quadGLOAct H₀ U') = quadGLOAct H V)) :
      NotEarlierCase 𝒪 (K := K) c H₀ := by
    intro c' hc' U'
    have hlt : c'.1 < m := hc'
    have hno := Nat.find_min hex hlt
    obtain ⟨V, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := heq U'
    · exact ⟨fun hc ↦ hno ⟨c'.2, V, Or.inl (h1 ▸ hc)⟩,
        fun hc ↦ hno ⟨c'.2, V, Or.inr (h2 ▸ hc)⟩⟩
    · exact ⟨fun hc ↦ hno ⟨c'.2, V, Or.inr (h1 ▸ hc)⟩,
        fun hc ↦ hno ⟨c'.2, V, Or.inl (h2 ▸ hc)⟩⟩
  rcases hcase with h1 | h1
  · refine ⟨c, quadGLOAct H U, hm_le, h1, hnot (quadGLOAct H U) fun U' ↦
        ⟨U * U', Or.inl ⟨quadGLOAct_mul H U U', congrArg dualQuad (quadGLOAct_mul H U U')⟩⟩,
      fun n ↦ (mainAlgIter_quadGLOAct_iff 𝒪 π hπ n H U).symm⟩
  · refine ⟨c, dualQuad (quadGLOAct H U), hm_le, h1, hnot (dualQuad (quadGLOAct H U)) fun U' ↦
        ⟨U * glInvTranspose U', Or.inr ⟨by
          rw [dualQuad_quadGLOAct H U, quadGLOAct_mul, dualQuad_quadGLOAct,
            glInvTranspose_mul, glInvTranspose_glInvTranspose],
          by rw [dualQuad_quadGLOAct, dualQuad_dualQuad, quadGLOAct_mul]⟩⟩,
      fun n ↦ ?_⟩
    rw [mainAlgIter_dualQuad_iff, mainAlgIter_quadGLOAct_iff]

/-- Self-duality conjugation `H ↦ dualQuad (quadGLOAct H (permGL 𝒪 Fin.revPerm))`. -/
noncomputable def revDualGLO {𝒪 : Type*} [CommRing 𝒪] (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) :
    QuadraticForm 𝒪 (Fin 6 → 𝒪) :=
  dualQuad (quadGLOAct H (permGL 𝒪 Fin.revPerm))

/-- Definitional unfolding of `revDualGLO`. -/
theorem revDualGLO_def {𝒪 : Type*} [CommRing 𝒪] (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) :
    revDualGLO H = dualQuad (quadGLOAct H (permGL 𝒪 Fin.revPerm)) := by rfl

/-- `revDualGLO` is an involution. -/
@[simp] theorem revDualGLO_revDualGLO {𝒪 : Type*} [CommRing 𝒪]
    (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) :
    revDualGLO (revDualGLO H) = H := by
  rw [revDualGLO_def, revDualGLO_def, dualQuad_quadGLOAct, glInvTranspose_permGL,
    dualQuad_dualQuad, quadGLOAct_mul]
  have hsq : permGL 𝒪 Fin.revPerm * permGL 𝒪 Fin.revPerm = 1 := by
    apply Units.ext; ext i j
    rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp
  rw [hsq, quadGLOAct_one]

/-- `MainAlgIter` is invariant under `revDualGLO`. -/
theorem mainAlgIter_revDualGLO_iff (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (π : 𝒪) (hπ : Irreducible π) (n : ℕ) (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) :
    MainAlgIter 𝒪 (K := K) π hπ n (revDualGLO H) ↔ MainAlgIter 𝒪 (K := K) π hπ n H := by
  rw [revDualGLO_def, mainAlgIter_dualQuad_iff, mainAlgIter_quadGLOAct_iff]

/-- `NotEarlierCase` is invariant under `revDualGLO`. -/
theorem notEarlierCase_revDualGLO_iff (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (c : Fin 8) (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) :
    NotEarlierCase 𝒪 (K := K) c (revDualGLO H) ↔ NotEarlierCase 𝒪 (K := K) c H := by
  rw [revDualGLO_def, notEarlierCase_dualQuad, notEarlierCase_quadGLOAct]

private theorem coeffUpper_redQuad_revDualGLO_val (𝒪 : Type*) [CommRing 𝒪] [IsLocalRing 𝒪]
    (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) (z : Fin 6 → IsLocalRing.ResidueField 𝒪) :
    redQuad 𝒪 (revDualGLO H) z =
      redQuad 𝒪 H ![-z 0, z 1, -z 3, -z 2, z 4, -z 5] := by
  let k := IsLocalRing.ResidueField 𝒪
  have hSdet : (permGL k Fin.revPerm).1.det = 1 := by
    have hZ : (permGL ℤ Fin.revPerm).1.det = 1 := by rw [permGL_def]; decide
    have hmap : (permGL k Fin.revPerm).1 = (permGL ℤ Fin.revPerm).1.map (Int.castRingHom k) := by
      ext i j; simp [permGL_def, Matrix.one_apply]
    rw [hmap, ← RingHom.mapMatrix_apply, ← RingHom.map_det, hZ, map_one]
  have hdet : ((permGL k Fin.revPerm).det⁻¹ : kˣ) = 1 := Units.ext (by
    rw [Units.val_inv_eq_inv_val, Matrix.GeneralLinearGroup.val_det_apply, hSdet, inv_one]; rfl)
  rw [revDualGLO_def, redQuad_dualQuad, redQuad_quadGLOAct, dualQuad_apply, quadGLOAct_apply,
    map_permGL, hdet, Units.val_one, one_mul]
  congr 1
  ext p
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_six]
  fin_cases p <;> simp [wedge2_apply]

/-- Explicit residue-coefficient formula for `redQuad 𝒪 (revDualGLO H)` (swaps coordinates `2`
and `3` up to sign, and `1` and `4` up to sign). -/
theorem coeffUpper_redQuad_revDualGLO (𝒪 : Type*) [CommRing 𝒪] [IsLocalRing 𝒪]
    (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) :
    (∀ z, redQuad 𝒪 (revDualGLO H) z =
      redQuad 𝒪 H ![-z 0, z 1, -z 3, -z 2, z 4, -z 5]) ∧
    (coeffUpper (redQuad 𝒪 (revDualGLO H)) 2 4 = 0 ↔ coeffUpper (redQuad 𝒪 H) 3 4 = 0) ∧
    (coeffUpper (redQuad 𝒪 (revDualGLO H)) 3 4 = 0 ↔ coeffUpper (redQuad 𝒪 H) 2 4 = 0) ∧
    (coeffUpper (redQuad 𝒪 (revDualGLO H)) 2 5 = 0 ↔ coeffUpper (redQuad 𝒪 H) 3 5 = 0) ∧
    (coeffUpper (redQuad 𝒪 (revDualGLO H)) 3 5 = 0 ↔ coeffUpper (redQuad 𝒪 H) 2 5 = 0) := by
  have heval := coeffUpper_redQuad_revDualGLO_val 𝒪 H
  let k := IsLocalRing.ResidueField 𝒪
  let revVec (z : Fin 6 → k) : Fin 6 → k := ![-z 0, z 1, -z 3, -z 2, z 4, -z 5]
  have hrev_add (u v : Fin 6 → k) : revVec (u + v) = revVec u + revVec v := by
    ext i; fin_cases i <;> simp [revVec] <;> ring
  have hc_pos (a b a' b' : Fin 6) (hab : a ≠ b) (ha'b' : a' ≠ b')
      (h1 : revVec (Pi.single a 1) = -Pi.single a' 1)
      (h2 : revVec (Pi.single b 1) = -Pi.single b' 1) :
      coeffUpper (redQuad 𝒪 (revDualGLO H)) a b = 0 ↔
        coeffUpper (redQuad 𝒪 H) a' b' = 0 := by
    rw [coeffUpper_of_ne _ hab, coeffUpper_of_ne _ ha'b']
    change QuadraticMap.polar (redQuad 𝒪 (revDualGLO H)) (Pi.single a 1) (Pi.single b 1) = 0 ↔
      QuadraticMap.polar (redQuad 𝒪 H) (Pi.single a' 1) (Pi.single b' 1) = 0
    simp only [QuadraticMap.polar, heval]
    change (redQuad 𝒪 H) (revVec (Pi.single a 1 + Pi.single b 1)) -
        (redQuad 𝒪 H) (revVec (Pi.single a 1)) -
        (redQuad 𝒪 H) (revVec (Pi.single b 1)) = 0 ↔ _
    rw [hrev_add, h1, h2]
    have hm : (redQuad 𝒪 H) (-Pi.single a' 1 + -Pi.single b' 1) -
        (redQuad 𝒪 H) (-Pi.single a' 1) - (redQuad 𝒪 H) (-Pi.single b' 1) =
        (redQuad 𝒪 H) (Pi.single a' 1 + Pi.single b' 1) -
        (redQuad 𝒪 H) (Pi.single a' 1) - (redQuad 𝒪 H) (Pi.single b' 1) := by
      rw [show (-Pi.single a' (1 : k) : Fin 6 → k) + -Pi.single b' 1 =
        -(Pi.single a' 1 + Pi.single b' 1) by abel, QuadraticMap.map_neg, QuadraticMap.map_neg,
        QuadraticMap.map_neg]
    rw [hm]
  have hp2 : revVec (Pi.single 2 1) = -Pi.single 3 1 := by
    ext i; fin_cases i <;> simp [revVec]
  have hp3 : revVec (Pi.single 3 1) = -Pi.single 2 1 := by
    ext i; fin_cases i <;> simp [revVec]
  have hp4 : revVec (Pi.single 4 1) = Pi.single 4 1 := by
    ext i; fin_cases i <;> simp [revVec]
  have hp5 : revVec (Pi.single 5 1) = -Pi.single 5 1 := by
    ext i; fin_cases i <;> simp [revVec]
  have h24 : coeffUpper (redQuad 𝒪 (revDualGLO H)) 2 4 =
      -coeffUpper (redQuad 𝒪 H) 3 4 := by
    rw [coeffUpper_of_ne _ (by decide), coeffUpper_of_ne _ (by decide)]
    change QuadraticMap.polar (redQuad 𝒪 (revDualGLO H)) (Pi.single 2 1) (Pi.single 4 1) = _
    simp only [QuadraticMap.polar, heval]
    change (redQuad 𝒪 H) (revVec (Pi.single 2 1 + Pi.single 4 1)) -
        (redQuad 𝒪 H) (revVec (Pi.single 2 1)) -
        (redQuad 𝒪 H) (revVec (Pi.single 4 1)) = _
    rw [hrev_add, hp2, hp4]
    have hs := QuadraticMap.polar_neg_left (redQuad 𝒪 H) (Pi.single 3 1) (Pi.single 4 1)
    simpa [QuadraticMap.polar] using hs
  have h34 : coeffUpper (redQuad 𝒪 (revDualGLO H)) 3 4 =
      -coeffUpper (redQuad 𝒪 H) 2 4 := by
    rw [coeffUpper_of_ne _ (by decide), coeffUpper_of_ne _ (by decide)]
    change QuadraticMap.polar (redQuad 𝒪 (revDualGLO H)) (Pi.single 3 1) (Pi.single 4 1) = _
    simp only [QuadraticMap.polar, heval]
    change (redQuad 𝒪 H) (revVec (Pi.single 3 1 + Pi.single 4 1)) -
        (redQuad 𝒪 H) (revVec (Pi.single 3 1)) -
        (redQuad 𝒪 H) (revVec (Pi.single 4 1)) = _
    rw [hrev_add, hp3, hp4]
    have hs := QuadraticMap.polar_neg_left (redQuad 𝒪 H) (Pi.single 2 1) (Pi.single 4 1)
    simpa [QuadraticMap.polar] using hs
  refine ⟨heval, by simp [h24], by simp [h34],
    hc_pos 2 5 3 5 (by decide) (by decide) hp2 hp5,
    hc_pos 3 5 2 5 (by decide) (by decide) hp3 hp5⟩

/-- Self-dual `CaseTableHyp` preservation under `revDualGLO` for weights with `WeightEquiv (-w) w`
via `Fin.revPerm` (in particular Cases 1, 3, 4, and 7). -/
theorem caseTableHyp_revDualGLO_iff (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    {π : 𝒪} (hπ : Irreducible π) {c : Fin 8} (hc : ∃ k : ℤ,
      ∀ i : Fin 4, -(caseWeights8 c (Fin.revPerm i)) + k = caseWeights8 c i)
    (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) :
    CaseTableHyp 𝒪 (K := K) c (revDualGLO H) ↔ CaseTableHyp 𝒪 (K := K) c H := by
  obtain ⟨k, hk⟩ := hc
  have himp (H₀ : QuadraticForm 𝒪 (Fin 6 → 𝒪)) (h : CaseTableHyp 𝒪 (K := K) c H₀) :
      CaseTableHyp 𝒪 (K := K) c (revDualGLO H₀) := by
    rw [caseTableHyp_iff_valQuad_diagPi_pos 𝒪 hπ] at h ⊢
    have hDinv : glInvTranspose (diagPi 𝒪 (K := K) π hπ.ne_zero (caseWeights8 c)) =
        diagPi 𝒪 (K := K) π hπ.ne_zero (-(caseWeights8 c)) := by
      apply Units.ext; rw [coe_glInvTranspose, coe_diagPi]
      have hpi := (map_ne_zero_iff (algebraMap 𝒪 K) (IsFractionRing.injective 𝒪 K)).mpr hπ.ne_zero
      have hinv : ((diagPi 𝒪 (K := K) π hπ.ne_zero (caseWeights8 c))⁻¹ : GL (Fin 4) K) =
          diagPi 𝒪 (K := K) π hπ.ne_zero (-(caseWeights8 c)) := by
        apply inv_eq_of_mul_eq_one_right; apply Units.ext
        rw [Matrix.GeneralLinearGroup.coe_mul, coe_diagPi, coe_diagPi, Matrix.diagonal_mul_diagonal]
        ext i j; by_cases hij : i = j
        · subst hij
          simp only [Matrix.diagonal_apply, ↓reduceIte, Pi.neg_apply, zpow_neg,
            Matrix.GeneralLinearGroup.coe_one, Matrix.one_apply]
          exact mul_inv_cancel₀ (zpow_ne_zero _ hpi)
        · simp [hij]
      rw [hinv, coe_diagPi, Matrix.diagonal_transpose]
    have hpi : algebraMap 𝒪 K π ≠ 0 :=
      (map_ne_zero_iff (algebraMap 𝒪 K) (IsFractionRing.injective 𝒪 K)).mpr hπ.ne_zero
    let sc : Kˣ := Units.mk0 ((algebraMap 𝒪 K π) ^ k) (zpow_ne_zero k hpi)
    have hmat : permGL K Fin.revPerm * diagPi 𝒪 (K := K) π hπ.ne_zero (-(caseWeights8 c)) *
          Matrix.GeneralLinearGroup.scalar (Fin 4) sc =
        diagPi 𝒪 (K := K) π hπ.ne_zero (caseWeights8 c) * permGL K Fin.revPerm := by
      apply Units.ext; ext i j
      simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, coe_diagPi,
        Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.diagonal_apply, sc,
        Units.val_mk0, coe_permGL_apply, Pi.neg_apply, mul_ite, mul_zero, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      by_cases hij : i = Fin.revPerm j
      · subst hij
        have hj : -caseWeights8 c j + k = caseWeights8 c (Fin.revPerm j) := by
          simpa [Fin.revPerm_apply] using hk (Fin.revPerm j)
        rw [← hj, zpow_add₀ hpi]
        simp only [↓reduceIte]
        ring
      · have hij' : i ≠ j.rev := by simpa [Fin.revPerm_apply] using hij
        simp [hij']
    have hmk : Matrix.ProjGenLinGroup.mk
          (permGL K Fin.revPerm * diagPi 𝒪 (K := K) π hπ.ne_zero (-(caseWeights8 c))) =
        Matrix.ProjGenLinGroup.mk
          (diagPi 𝒪 (K := K) π hπ.ne_zero (caseWeights8 c) * permGL K Fin.revPerm) := by
      have hm := congrArg Matrix.ProjGenLinGroup.mk hmat
      simpa only [map_mul Matrix.ProjGenLinGroup.mk, Matrix.ProjGenLinGroup.mk_scalar, mul_one]
        using hm
    rw [revDualGLO_def, mapQuad_dualQuad, mapQuad_algebraMap_quadGLOAct,
      ← pglInvTranspose_pglInvTranspose
        (Matrix.ProjGenLinGroup.mk (diagPi 𝒪 (K := K) π hπ.ne_zero (caseWeights8 c))),
      ← dualQuad_quadPGLAct, valQuad_dualQuad, pglInvTranspose_mk, hDinv, quadPGLAct_mul,
      map_permGL, ← map_mul Matrix.ProjGenLinGroup.mk, hmk, map_mul Matrix.ProjGenLinGroup.mk,
      ← map_permGL (algebraMap 𝒪 K) Fin.revPerm, valQuad_quadPGLAct_mul_glO]
    exact h
  exact ⟨fun h ↦ by simpa using himp (revDualGLO H) h, himp H⟩

end MinimalCaseAndDual

/-! ### 2. Local Ring Surjective Lifts and Block-Diagonal / Upper-Triangular `GL_4` Helpers -/

section LiftsAndBlocks

/-- Surjectivity of modular reduction `GL_n(𝒪) →* GL_n(k)` for any local ring `𝒪` and `n : ℕ`. -/
theorem glFin_map_residue_surjective (n : ℕ) {𝒪 : Type*} [CommRing 𝒪] [IsLocalRing 𝒪] :
    Function.Surjective (Matrix.GeneralLinearGroup.map (IsLocalRing.residue 𝒪) :
      GL (Fin n) 𝒪 →* GL (Fin n) (IsLocalRing.ResidueField 𝒪)) := by
  intro A
  let M : Matrix (Fin n) (Fin n) 𝒪 :=
    Matrix.of fun i j ↦ Classical.choose (IsLocalRing.residue_surjective (A i j))
  have hM : M.map (IsLocalRing.residue 𝒪) = A.1 := by
    ext i j; exact Classical.choose_spec (IsLocalRing.residue_surjective (A i j))
  exact ⟨Matrix.GeneralLinearGroup.mk'' M (isUnit_of_map_unit (IsLocalRing.residue 𝒪) M.det <| by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hM]; exact A.det.isUnit),
    by ext i j; exact congrFun (congrFun hM i) j⟩

/-- Surjectivity of unit reduction `𝒪ˣ →* kˣ` for any local ring `𝒪`. -/
theorem unit_map_residue_surjective {𝒪 : Type*} [CommRing 𝒪] [IsLocalRing 𝒪]
    (u : (IsLocalRing.ResidueField 𝒪)ˣ) :
    ∃ u₀ : 𝒪ˣ, IsLocalRing.residue 𝒪 u₀.1 = u.1 := by
  obtain ⟨a, ha⟩ := IsLocalRing.residue_surjective u.1
  refine ⟨(isUnit_of_map_unit (IsLocalRing.residue 𝒪) a (ha ▸ u.isUnit)).unit, ?_⟩
  simpa using ha

/-- Lift an invertible `3 × 3` matrix over `k` to `GL (Fin 3) 𝒪`. -/
noncomputable def liftGL3 {𝒪 : Type*} [CommRing 𝒪] [IsLocalRing 𝒪]
    (M : Matrix (Fin 3) (Fin 3) (IsLocalRing.ResidueField 𝒪)) (hM : M.det ≠ 0) :
    { A : GL (Fin 3) 𝒪 //
      Matrix.GeneralLinearGroup.map (IsLocalRing.residue 𝒪) A =
        Matrix.GeneralLinearGroup.mk'' M (isUnit_iff_ne_zero.mpr hM) } :=
  let A_k := Matrix.GeneralLinearGroup.mk'' M (isUnit_iff_ne_zero.mpr hM)
  ⟨Classical.choose (glFin_map_residue_surjective 3 A_k),
    Classical.choose_spec (glFin_map_residue_surjective 3 A_k)⟩

/-- Lift an invertible `2 × 2` matrix over `k` to `GL (Fin 2) 𝒪`. -/
noncomputable def liftGL2 {𝒪 : Type*} [CommRing 𝒪] [IsLocalRing 𝒪]
    (M : Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField 𝒪)) (hM : M.det ≠ 0) :
    { A : GL (Fin 2) 𝒪 //
      Matrix.GeneralLinearGroup.map (IsLocalRing.residue 𝒪) A =
        Matrix.GeneralLinearGroup.mk'' M (isUnit_iff_ne_zero.mpr hM) } :=
  let A_k := Matrix.GeneralLinearGroup.mk'' M (isUnit_iff_ne_zero.mpr hM)
  ⟨Classical.choose (glFin_map_residue_surjective 2 A_k),
    Classical.choose_spec (glFin_map_residue_surjective 2 A_k)⟩

/-- Elementary upper-triangular transvection `I + t E_{r c}` (`r < c`) in `GL (Fin 4) R`. -/
def elementaryUpperGL {R : Type*} [CommRing R] (r c : Fin 4) (hrc : r < c) (t : R) :
    GL (Fin 4) R where
  val := 1 + t • Matrix.single r c (1 : R)
  inv := 1 + (-t) • Matrix.single r c (1 : R)
  val_inv := by
    ext i j
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply, Matrix.smul_apply,
      Matrix.single_apply, smul_eq_mul, Fin.sum_univ_four]
    fin_cases r <;> fin_cases c <;> first | exact absurd hrc (by decide) |
      (fin_cases i <;> fin_cases j <;> simp)
  inv_val := by
    ext i j
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply, Matrix.smul_apply,
      Matrix.single_apply, smul_eq_mul, Fin.sum_univ_four]
    fin_cases r <;> fin_cases c <;> first | exact absurd hrc (by decide) |
      (fin_cases i <;> fin_cases j <;> simp)

/-- `elementaryUpperGL` is upper triangular (`j < i → M i j = 0`). -/
theorem elementaryUpperGL_upperTri {R : Type*} [CommRing R] (r c : Fin 4) (hrc : r < c) (t : R) :
    ∀ i j : Fin 4, j < i → (elementaryUpperGL r c hrc t).1 i j = 0 := by
  intro i j hij
  change (1 + t • Matrix.single r c (1 : R)) i j = 0
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.single_apply,
    smul_eq_mul]
  have h1 : i ≠ j := ne_of_gt hij
  have h2 : ¬ (r = i ∧ c = j) := fun ⟨h1', h2'⟩ ↦ not_lt_of_gt (h1' ▸ h2' ▸ hrc) hij
  simp [h1, h2]

/-- Entrywise residue reduction of `elementaryUpperGL`. -/
@[simp] theorem map_elementaryUpperGL {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (r c : Fin 4) (hrc : r < c) (t : R) :
    Matrix.GeneralLinearGroup.map φ (elementaryUpperGL r c hrc t) =
      elementaryUpperGL r c hrc (φ t) := by
  apply Units.ext; ext i j
  change φ ((1 + t • Matrix.single r c (1 : R)) i j) =
    (1 + φ t • Matrix.single r c (1 : S)) i j
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.single_apply,
    smul_eq_mul]
  split_ifs <;> simp

/-- `elementaryUpperGL` preserves `CaseTableHyp c₀` for every `c₀ : Fin 8`. -/
theorem caseTableHyp_elementaryUpperGL (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    {π : 𝒪} (hπ : Irreducible π) {c₀ : Fin 8} (H : QuadraticForm 𝒪 (Fin 6 → 𝒪))
    (r c : Fin 4) (hrc : r < c) (t : 𝒪) (hH : CaseTableHyp 𝒪 (K := K) c₀ H) :
    CaseTableHyp 𝒪 (K := K) c₀ (quadGLOAct H (elementaryUpperGL r c hrc t)) :=
  caseTableHyp_quadGLOAct_of_upperTri 𝒪 hπ H _ (elementaryUpperGL_upperTri r c hrc t) hH

private theorem gl3_mul_inv_entry {R : Type*} [CommRing R] (A : GL (Fin 3) R) (a b : Fin 3) :
    A.1 a 0 * (A.1)⁻¹ 0 b + A.1 a 1 * (A.1)⁻¹ 1 b + A.1 a 2 * (A.1)⁻¹ 2 b =
      if a = b then 1 else 0 := by
  have hm := congrFun (congrFun (Units.mul_inv A) a) b
  simpa [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three, add_assoc] using hm

private theorem gl3_inv_mul_entry {R : Type*} [CommRing R] (A : GL (Fin 3) R) (a b : Fin 3) :
    (A.1)⁻¹ a 0 * A.1 0 b + (A.1)⁻¹ a 1 * A.1 1 b + (A.1)⁻¹ a 2 * A.1 2 b =
      if a = b then 1 else 0 := by
  have hm := congrFun (congrFun (Units.inv_mul A) a) b
  simpa [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three, add_assoc] using hm

private theorem gl2_mul_inv_entry {R : Type*} [CommRing R] (A : GL (Fin 2) R) (a b : Fin 2) :
    A.1 a 0 * (A.1)⁻¹ 0 b + A.1 a 1 * (A.1)⁻¹ 1 b = if a = b then 1 else 0 := by
  have hm := congrFun (congrFun (Units.mul_inv A) a) b
  simpa [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two] using hm

private theorem gl2_inv_mul_entry {R : Type*} [CommRing R] (A : GL (Fin 2) R) (a b : Fin 2) :
    (A.1)⁻¹ a 0 * A.1 0 b + (A.1)⁻¹ a 1 * A.1 1 b = if a = b then 1 else 0 := by
  have hm := congrFun (congrFun (Units.inv_mul A) a) b
  simpa [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two] using hm

/-- Block-diagonal `(3, 1)` matrix in `GL (Fin 4) R`. -/
def blockDiag31GL {R : Type*} [CommRing R] (A : GL (Fin 3) R) (d : Rˣ) : GL (Fin 4) R where
  val := Matrix.of fun i j : Fin 4 ↦
    if hi : i.1 < 3 then
      if hj : j.1 < 3 then A.1 ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
    else if j.1 < 3 then 0 else d.1
  inv := Matrix.of fun i j : Fin 4 ↦
    if hi : i.1 < 3 then
      if hj : j.1 < 3 then (A⁻¹ : GL (Fin 3) R).1 ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
    else if j.1 < 3 then 0 else (d⁻¹ : Rˣ).1
  val_inv := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp [gl3_mul_inv_entry]
  inv_val := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp [gl3_inv_mul_entry]

/-- Ring homomorphisms preserve `blockDiag31GL`. -/
@[simp] theorem map_blockDiag31GL {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (A : GL (Fin 3) R) (d : Rˣ) :
    Matrix.GeneralLinearGroup.map φ (blockDiag31GL A d) =
      blockDiag31GL (Matrix.GeneralLinearGroup.map φ A) (Units.map φ d) := by
  apply Units.ext; ext i j
  change φ ((blockDiag31GL A d).1 i j) = _
  fin_cases i <;> fin_cases j <;> simp [blockDiag31GL]

/-- Entry `(i, j)` vanishing criterion for `blockDiag31GL` when `caseWeights8 c 0 = ... = 2`. -/
theorem caseTableHyp_blockDiag31GL (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    {π : 𝒪} (hπ : Irreducible π) {c : Fin 8} (H : QuadraticForm 𝒪 (Fin 6 → 𝒪))
    (A : GL (Fin 3) 𝒪) (d : 𝒪ˣ)
    (hw : caseWeights8 c 0 = caseWeights8 c 1 ∧ caseWeights8 c 1 = caseWeights8 c 2)
    (hH : CaseTableHyp 𝒪 (K := K) c H) :
    CaseTableHyp 𝒪 (K := K) c (quadGLOAct H (blockDiag31GL A d)) := by
  refine caseTableHyp_quadGLOAct_of_weight_div 𝒪 hπ H _ (fun i j hij ↦ ?_) hH
  have hzero : (blockDiag31GL A d).1 i j = 0 := by
    fin_cases i <;> fin_cases j <;> simp_all [blockDiag31GL]
  rw [hzero]; exact dvd_zero _

/-- Block-diagonal `(1, 2, 1)` matrix in `GL (Fin 4) R`. -/
def blockDiag121GL {R : Type*} [CommRing R] (u0 : Rˣ) (A : GL (Fin 2) R) (u3 : Rˣ) :
    GL (Fin 4) R where
  val := Matrix.of fun i j : Fin 4 ↦
    ![ ![u0.1, 0, 0, 0],
       ![0, A.1 0 0, A.1 0 1, 0],
       ![0, A.1 1 0, A.1 1 1, 0],
       ![0, 0, 0, u3.1] ] i j
  inv := Matrix.of fun i j : Fin 4 ↦
    ![ ![u0⁻¹.1, 0, 0, 0],
       ![0, (A⁻¹ : GL (Fin 2) R).1 0 0, (A⁻¹ : GL (Fin 2) R).1 0 1, 0],
       ![0, (A⁻¹ : GL (Fin 2) R).1 1 0, (A⁻¹ : GL (Fin 2) R).1 1 1, 0],
       ![0, 0, 0, u3⁻¹.1] ] i j
  val_inv := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp [gl2_mul_inv_entry]
  inv_val := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp [gl2_inv_mul_entry]

/-- Ring homomorphisms preserve `blockDiag121GL`. -/
@[simp] theorem map_blockDiag121GL {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (u0 : Rˣ) (A : GL (Fin 2) R) (u3 : Rˣ) :
    Matrix.GeneralLinearGroup.map φ (blockDiag121GL u0 A u3) =
      blockDiag121GL (Units.map φ u0) (Matrix.GeneralLinearGroup.map φ A) (Units.map φ u3) := by
  apply Units.ext; ext i j
  change φ ((blockDiag121GL u0 A u3).1 i j) = _
  fin_cases i <;> fin_cases j <;> simp [blockDiag121GL]

/-- Preservation of `CaseTableHyp c` under `blockDiag121GL` whenever
`caseWeights8 c 1 = caseWeights8 c 2`. -/
theorem caseTableHyp_blockDiag121GL (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    {π : 𝒪} (hπ : Irreducible π) {c : Fin 8} (H : QuadraticForm 𝒪 (Fin 6 → 𝒪))
    (u0 : 𝒪ˣ) (A : GL (Fin 2) 𝒪) (u3 : 𝒪ˣ)
    (hw : caseWeights8 c 1 = caseWeights8 c 2) (hH : CaseTableHyp 𝒪 (K := K) c H) :
    CaseTableHyp 𝒪 (K := K) c (quadGLOAct H (blockDiag121GL u0 A u3)) := by
  refine caseTableHyp_quadGLOAct_of_weight_div 𝒪 hπ H _ (fun i j hij ↦ ?_) hH
  have hzero : (blockDiag121GL u0 A u3).1 i j = 0 := by
    fin_cases i <;> fin_cases j <;> simp_all [blockDiag121GL]
  rw [hzero]; exact dvd_zero _

/-- Block-diagonal `(2, 1, 1)` matrix in `GL (Fin 4) R`. -/
def blockDiag211GL {R : Type*} [CommRing R] (A : GL (Fin 2) R) (u2 u3 : Rˣ) : GL (Fin 4) R where
  val := Matrix.of fun i j : Fin 4 ↦
    ![ ![A.1 0 0, A.1 0 1, 0, 0],
       ![A.1 1 0, A.1 1 1, 0, 0],
       ![0, 0, u2.1, 0],
       ![0, 0, 0, u3.1] ] i j
  inv := Matrix.of fun i j : Fin 4 ↦
    ![ ![(A⁻¹ : GL (Fin 2) R).1 0 0, (A⁻¹ : GL (Fin 2) R).1 0 1, 0, 0],
       ![(A⁻¹ : GL (Fin 2) R).1 1 0, (A⁻¹ : GL (Fin 2) R).1 1 1, 0, 0],
       ![0, 0, u2⁻¹.1, 0],
       ![0, 0, 0, u3⁻¹.1] ] i j
  val_inv := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp [gl2_mul_inv_entry]
  inv_val := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp [gl2_inv_mul_entry]

/-- Ring homomorphisms preserve `blockDiag211GL`. -/
@[simp] theorem map_blockDiag211GL {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (A : GL (Fin 2) R) (u2 u3 : Rˣ) :
    Matrix.GeneralLinearGroup.map φ (blockDiag211GL A u2 u3) =
      blockDiag211GL (Matrix.GeneralLinearGroup.map φ A) (Units.map φ u2) (Units.map φ u3) := by
  apply Units.ext; ext i j
  change φ ((blockDiag211GL A u2 u3).1 i j) = _
  fin_cases i <;> fin_cases j <;> simp [blockDiag211GL]

/-- Preservation of `CaseTableHyp c` under `blockDiag211GL` whenever
`caseWeights8 c 0 = caseWeights8 c 1`. -/
theorem caseTableHyp_blockDiag211GL (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    {π : 𝒪} (hπ : Irreducible π) {c : Fin 8} (H : QuadraticForm 𝒪 (Fin 6 → 𝒪))
    (A : GL (Fin 2) 𝒪) (u2 u3 : 𝒪ˣ)
    (hw : caseWeights8 c 0 = caseWeights8 c 1) (hH : CaseTableHyp 𝒪 (K := K) c H) :
    CaseTableHyp 𝒪 (K := K) c (quadGLOAct H (blockDiag211GL A u2 u3)) := by
  refine caseTableHyp_quadGLOAct_of_weight_div 𝒪 hπ H _ (fun i j hij ↦ ?_) hH
  have hzero : (blockDiag211GL A u2 u3).1 i j = 0 := by
    fin_cases i <;> fin_cases j <;> simp_all [blockDiag211GL]
  rw [hzero]; exact dvd_zero _

/-- Block-diagonal `(2, 2)` matrix in `GL (Fin 4) R`. -/
def blockDiag22GL {R : Type*} [CommRing R] (A B : GL (Fin 2) R) : GL (Fin 4) R where
  val := Matrix.of fun i j : Fin 4 ↦
    ![ ![A.1 0 0, A.1 0 1, 0, 0],
       ![A.1 1 0, A.1 1 1, 0, 0],
       ![0, 0, B.1 0 0, B.1 0 1],
       ![0, 0, B.1 1 0, B.1 1 1] ] i j
  inv := Matrix.of fun i j : Fin 4 ↦
    ![ ![(A⁻¹ : GL (Fin 2) R).1 0 0, (A⁻¹ : GL (Fin 2) R).1 0 1, 0, 0],
       ![(A⁻¹ : GL (Fin 2) R).1 1 0, (A⁻¹ : GL (Fin 2) R).1 1 1, 0, 0],
       ![0, 0, (B⁻¹ : GL (Fin 2) R).1 0 0, (B⁻¹ : GL (Fin 2) R).1 0 1],
       ![0, 0, (B⁻¹ : GL (Fin 2) R).1 1 0, (B⁻¹ : GL (Fin 2) R).1 1 1] ] i j
  val_inv := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp [gl2_mul_inv_entry]
  inv_val := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp [gl2_inv_mul_entry]

/-- Ring homomorphisms preserve `blockDiag22GL`. -/
@[simp] theorem map_blockDiag22GL {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (A B : GL (Fin 2) R) :
    Matrix.GeneralLinearGroup.map φ (blockDiag22GL A B) =
      blockDiag22GL (Matrix.GeneralLinearGroup.map φ A)
        (Matrix.GeneralLinearGroup.map φ B) := by
  apply Units.ext; ext i j
  change φ ((blockDiag22GL A B).1 i j) = _
  fin_cases i <;> fin_cases j <;> simp [blockDiag22GL]

/-- Entrywise values of `blockDiag31GL A d`. -/
@[simp] theorem blockDiag31GL_apply {R : Type*} [CommRing R] (A : GL (Fin 3) R) (d : Rˣ)
    (i j : Fin 4) :
    (blockDiag31GL A d).1 i j =
      if hi : i.1 < 3 then
        if hj : j.1 < 3 then A.1 ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
      else if j.1 < 3 then 0 else d.1 := by rfl

/-- Entrywise values of `blockDiag121GL u0 A u3`. -/
@[simp] theorem blockDiag121GL_apply {R : Type*} [CommRing R] (u0 : Rˣ) (A : GL (Fin 2) R)
    (u3 : Rˣ) (i j : Fin 4) :
    (blockDiag121GL u0 A u3).1 i j =
      ![ ![u0.1, 0, 0, 0],
         ![0, A.1 0 0, A.1 0 1, 0],
         ![0, A.1 1 0, A.1 1 1, 0],
         ![0, 0, 0, u3.1] ] i j := by rfl

/-- Entrywise values of `blockDiag211GL A u2 u3`. -/
@[simp] theorem blockDiag211GL_apply {R : Type*} [CommRing R] (A : GL (Fin 2) R) (u2 u3 : Rˣ)
    (i j : Fin 4) :
    (blockDiag211GL A u2 u3).1 i j =
      ![ ![A.1 0 0, A.1 0 1, 0, 0],
         ![A.1 1 0, A.1 1 1, 0, 0],
         ![0, 0, u2.1, 0],
         ![0, 0, 0, u3.1] ] i j := by rfl

/-- Entrywise values of `blockDiag22GL A B`. -/
@[simp] theorem blockDiag22GL_apply {R : Type*} [CommRing R] (A B : GL (Fin 2) R)
    (i j : Fin 4) :
    (blockDiag22GL A B).1 i j =
      ![ ![A.1 0 0, A.1 0 1, 0, 0],
         ![A.1 1 0, A.1 1 1, 0, 0],
         ![0, 0, B.1 0 0, B.1 0 1],
         ![0, 0, B.1 1 0, B.1 1 1] ] i j := by rfl

/-- Given `(a, b) ≠ (0, 0)` in a field `k`, there exists `M : Matrix (Fin 2) (Fin 2) k` with
`M.det ≠ 0` and first column `(a, b)`. -/
theorem exists_det_ne_zero_col0 {k : Type*} [Field k] {a b : k} (hab : a ≠ 0 ∨ b ≠ 0) :
    ∃ M : Matrix (Fin 2) (Fin 2) k, M.det ≠ 0 ∧ M 0 0 = a ∧ M 1 0 = b := by
  rcases hab with ha | hb
  · exact ⟨Matrix.of ![![a, 0], ![b, 1]], by simp [Matrix.det_fin_two, ha], rfl, rfl⟩
  · exact ⟨Matrix.of ![![a, 1], ![b, 0]], by simp [Matrix.det_fin_two, hb], rfl, rfl⟩

/-- Monotonicity of `caseColumn` along `Fin 8`. -/
theorem caseColumn_mono : Monotone (fun c : Fin 8 ↦ (caseColumn c : ℕ)) := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all [caseColumn]

/-- Column-induction bridge: from `MainAlgIter` proved for all minimal cases strictly before
column `col`, deduce `MainAlgIter 𝒪 π hπ (col - 1) H₀` for any `H₀` satisfying `CaseTableHyp c'`
with `(caseColumn c' : ℕ) < col`. -/
theorem mainAlgIter_of_caseTableHyp_col_lt (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (π : 𝒪) (hπ : Irreducible π) {col : ℕ}
    (ih : ∀ col' < col, ∀ c' : Fin 8, (caseColumn c' : ℕ) = col' →
      ∀ H₀ : QuadraticForm 𝒪 (Fin 6 → 𝒪),
        CaseTableHyp 𝒪 (K := K) c' H₀ → NotEarlierCase 𝒪 (K := K) c' H₀ →
        MainAlgIter 𝒪 (K := K) π hπ col' H₀)
    {c' : Fin 8} (hcol : (caseColumn c' : ℕ) < col)
    {H₀ : QuadraticForm 𝒪 (Fin 6 → 𝒪)} (hH : CaseTableHyp 𝒪 (K := K) c' H₀) :
    MainAlgIter 𝒪 (K := K) π hπ (col - 1) H₀ := by
  obtain ⟨c'', H₁, hc'', htab, hnot, hequiv⟩ :=
    exists_minimal_caseTableHyp 𝒪 π hπ hH
  have hcol'' : (caseColumn c'' : ℕ) < col := lt_of_le_of_lt (caseColumn_mono hc'') hcol
  have hm := ih (caseColumn c'').1 hcol'' c'' rfl H₁ htab hnot
  exact (hequiv (col - 1)).mpr (mainAlgIter_mono 𝒪 π hπ (Nat.le_sub_one_of_lt hcol'') H₁ hm)

/-- `quadGLOAct` specialization of `mainAlgIter_of_caseTableHyp_col_lt`. -/
theorem mainAlgIter_of_caseTableHyp_quadGLOAct_col_lt (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (π : 𝒪) (hπ : Irreducible π) {col : ℕ}
    (ih : ∀ col' < col, ∀ c' : Fin 8, (caseColumn c' : ℕ) = col' →
      ∀ H₀ : QuadraticForm 𝒪 (Fin 6 → 𝒪),
        CaseTableHyp 𝒪 (K := K) c' H₀ → NotEarlierCase 𝒪 (K := K) c' H₀ →
        MainAlgIter 𝒪 (K := K) π hπ col' H₀)
    {c' : Fin 8} (hcol : (caseColumn c' : ℕ) < col)
    {H₀ : QuadraticForm 𝒪 (Fin 6 → 𝒪)} {U : GL (Fin 4) 𝒪}
    (hH : CaseTableHyp 𝒪 (K := K) c' (quadGLOAct H₀ U)) :
    MainAlgIter 𝒪 (K := K) π hπ (col - 1) H₀ :=
  (mainAlgIter_quadGLOAct_iff 𝒪 π hπ (col - 1) H₀ U).mp
    (mainAlgIter_of_caseTableHyp_col_lt 𝒪 π hπ ih hcol hH)

/-- Dual-`quadGLOAct` specialization of `mainAlgIter_of_caseTableHyp_col_lt`. -/
theorem mainAlgIter_of_caseTableHyp_dual_quadGLOAct_col_lt (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (π : 𝒪) (hπ : Irreducible π) {col : ℕ}
    (ih : ∀ col' < col, ∀ c' : Fin 8, (caseColumn c' : ℕ) = col' →
      ∀ H₀ : QuadraticForm 𝒪 (Fin 6 → 𝒪),
        CaseTableHyp 𝒪 (K := K) c' H₀ → NotEarlierCase 𝒪 (K := K) c' H₀ →
        MainAlgIter 𝒪 (K := K) π hπ col' H₀)
    {c' : Fin 8} (hcol : (caseColumn c' : ℕ) < col)
    {H₀ : QuadraticForm 𝒪 (Fin 6 → 𝒪)} {U : GL (Fin 4) 𝒪}
    (hH : CaseTableHyp 𝒪 (K := K) c' (dualQuad (quadGLOAct H₀ U))) :
    MainAlgIter 𝒪 (K := K) π hπ (col - 1) H₀ :=
  (mainAlgIter_quadGLOAct_iff 𝒪 π hπ (col - 1) H₀ U).mp
    ((mainAlgIter_dualQuad_iff 𝒪 π hπ (col - 1) _).mp
      (mainAlgIter_of_caseTableHyp_col_lt 𝒪 π hπ ih hcol hH))

end LiftsAndBlocks

end Papers.arxiv_2309_06220
