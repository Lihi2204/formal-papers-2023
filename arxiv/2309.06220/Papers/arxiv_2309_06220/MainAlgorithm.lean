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

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2309_06220.ToTryAlgorithm

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Main Minimisation Algorithm (Algorithm 2.4)

Formalization of Steps 1–6 of the iterative minimisation algorithm (`\label{main_alg}`), soundness
of Step 2, `PGL_4(K)`-coset structure and `≤ 2` branch bounds in Steps 3–5 (Remark 3.4), soundness
of `MainAlgAccepts`, `GL_4(𝒪)` covariance, `dualQuad` invariance, and uniform operation-count
bounds from Tom Fisher and Mengzhen Liu, *Minimisation of 2-coverings of genus 2 Jacobians*
(`arXiv:2309.06220`, Sections 2 and 3), proved under standard Lean axioms in
`namespace Papers.«arxiv-2309.06220»`.

## Source correspondence

`main.tex` (`arXiv:2309.06220`):
- Section 2, Algorithm 2.4 (`\label{main_alg}`, lines 365–400).
- Section 3, Remarks 3.3–3.4 (lines 487–529). Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2309_06220

open scoped Matrix

/-! ### 1. Step 2: Rank-One Reduction `z_{34}^2` and Common Isotropic `3`-Spaces -/

section Step2

/-- The rescaled hyperplane restriction `π⁻¹ H(z₁₂, z₁₃, z₂₃, z₁₄, z₂₄, 0)` over `K`. -/
noncomputable def step2SubForm (𝒪 : Type*) [CommRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K]
    (π : 𝒪) (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) : QuadraticForm K (Fin 6 → K) :=
  (algebraMap 𝒪 K π)⁻¹ • (mapQuad (algebraMap 𝒪 K) H).comp
    (Matrix.diagonal ![1, 1, 1, 1, 1, (0 : K)]).mulVecLin

/-- Definitional unfolding of `step2SubForm`. -/
theorem step2SubForm_def (𝒪 : Type*) [CommRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K]
    (π : 𝒪) (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) :
    step2SubForm 𝒪 (K := K) π H =
      (algebraMap 𝒪 K π)⁻¹ • (mapQuad (algebraMap 𝒪 K) H).comp
        (Matrix.diagonal ![1, 1, 1, 1, 1, (0 : K)]).mulVecLin := by rfl

/-- Pointwise evaluation of `step2SubForm`. -/
@[simp] theorem step2SubForm_apply (𝒪 : Type*) [CommRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K]
    (π : 𝒪) (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) (z : Fin 6 → K) :
    step2SubForm 𝒪 (K := K) π H z =
      (algebraMap 𝒪 K π)⁻¹ * mapQuad (algebraMap 𝒪 K) H ![z 0, z 1, z 2, z 3, z 4, 0] := by
  rw [step2SubForm_def, smul_apply, QuadraticMap.comp_apply, Matrix.mulVecLin_apply, smul_eq_mul]
  congr 2; ext i; fin_cases i <;> simp [Matrix.mulVec_diagonal]

private theorem coeffUpper_step2SubForm (𝒪 : Type*) [CommRing 𝒪] {K : Type*} [Field K]
    [Algebra 𝒪 K] (π : 𝒪) (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) (i j : Fin 6) :
    coeffUpper (step2SubForm 𝒪 (K := K) π H) i j =
      if i = 5 ∨ j = 5 then 0
      else (algebraMap 𝒪 K π)⁻¹ * algebraMap 𝒪 K (coeffUpper H i j) := by
  let M : Matrix (Fin 6) (Fin 6) K := Matrix.diagonal ![1, 1, 1, 1, 1, (0 : K)]
  have h0 : M *ᵥ Pi.single 5 (1 : K) = 0 := by
    ext a; fin_cases a <;> simp [M, Matrix.mulVec_diagonal]
  have hid (a : Fin 6) (ha : a ≠ 5) : M *ᵥ Pi.single a (1 : K) = Pi.single a 1 := by
    ext b; fin_cases a <;> fin_cases b <;> simp_all [M, Matrix.mulVec_diagonal]
  rw [step2SubForm_def, coeffUpper_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul]
  change (algebraMap 𝒪 K π)⁻¹ *
      coeffUpper ((mapQuad (algebraMap 𝒪 K) H).comp M.mulVecLin) i j = _
  by_cases hi : i = 5
  · subst hi; simp only [true_or, ↓reduceIte]
    have hcomp : coeffUpper ((mapQuad (algebraMap 𝒪 K) H).comp M.mulVecLin) 5 j = 0 := by
      by_cases hj : 5 = j
      · subst hj
        rw [coeffUpper_diag, QuadraticMap.comp_apply, Matrix.mulVecLin_apply, h0, map_zero]
      · rw [coeffUpper_of_ne _ hj, QuadraticMap.polar, QuadraticMap.comp_apply,
          QuadraticMap.comp_apply, QuadraticMap.comp_apply, Matrix.mulVecLin_apply,
          Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_add, h0, zero_add,
          map_zero, sub_zero, sub_self]
    rw [hcomp, mul_zero]
  · by_cases hj : j = 5
    · subst hj; simp only [or_true, ↓reduceIte]
      have hcomp : coeffUpper ((mapQuad (algebraMap 𝒪 K) H).comp M.mulVecLin) i 5 = 0 := by
        rw [coeffUpper_of_ne _ hi, QuadraticMap.polar, QuadraticMap.comp_apply,
          QuadraticMap.comp_apply, QuadraticMap.comp_apply, Matrix.mulVecLin_apply,
          Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_add, h0, add_zero,
          map_zero, sub_zero, sub_self]
      rw [hcomp, mul_zero]
    · simp only [hi, hj, or_self, ↓reduceIte]
      congr 1
      by_cases hij : i = j
      · subst hij
        rw [coeffUpper_diag, QuadraticMap.comp_apply, Matrix.mulVecLin_apply, hid i hi,
          ← coeffUpper_diag (mapQuad (algebraMap 𝒪 K) H) i, coeffUpper_mapQuad]
      · rw [coeffUpper_of_ne _ hij, QuadraticMap.polar, QuadraticMap.comp_apply,
          QuadraticMap.comp_apply, QuadraticMap.comp_apply, Matrix.mulVecLin_apply,
          Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_add, hid i hi, hid j hj,
          ← QuadraticMap.polar, ← coeffUpper_of_ne (mapQuad (algebraMap 𝒪 K) H) hij,
          coeffUpper_mapQuad]

/-- When `redQuad 𝒪 H = z_{34}^2`, `step2SubForm 𝒪 π H` has nonnegative valuation. -/
theorem valQuad_step2SubForm_nonneg (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    {π : 𝒪} (hπ : Irreducible π) (H : QuadraticForm 𝒪 (Fin 6 → 𝒪))
    (hred : redQuad 𝒪 H = QuadraticMap.proj 5 5) :
    0 ≤ valQuad 𝒪 (step2SubForm 𝒪 (K := K) π H) := by
  rw [valQuad_nonneg_iff]; intro i j
  rw [coeffUpper_step2SubForm]
  split_ifs with h5
  · simp
  · push Not at h5
    have hc0 : coeffUpper (redQuad 𝒪 H) i j = 0 := by
      rw [hred]
      by_cases hij : i = j
      · subst hij; simp [coeffUpper_diag, h5.1]
      · simp [coeffUpper_of_ne _ hij, QuadraticMap.polar, h5.1, h5.2]
    rw [coeffUpper_redQuad] at hc0
    have h1 := (valK_pos_iff_residue_eq_zero 𝒪 (K := K) (coeffUpper H i j)).mpr hc0
    rw [valK_mul, valK_inv, valK_algebraMap_pi 𝒪 hπ]
    cases hv : valK 𝒪 (algebraMap 𝒪 K (coeffUpper H i j))
    · simp
    · rw [hv, ← WithTop.coe_one, WithTop.coe_le_coe] at h1
      rw [← WithTop.coe_one, ← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_add,
        ← WithTop.coe_zero, WithTop.coe_le_coe]
      omega

/-- Modulo-`π` reduction of `π⁻¹ H(z₁₂, z₁₃, z₂₃, z₁₄, z₂₄, 0)` when `redQuad 𝒪 H = z_{34}^2`. -/
noncomputable def step2RedSubForm (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    {π : 𝒪} (hπ : Irreducible π) (H : QuadraticForm 𝒪 (Fin 6 → 𝒪))
    (hred : redQuad 𝒪 H = QuadraticMap.proj 5 5) :
    QuadraticForm (IsLocalRing.ResidueField 𝒪) (Fin 6 → IsLocalRing.ResidueField 𝒪) :=
  redQuad 𝒪 (Classical.choose ((exists_integral_lift_of_valQuad_nonneg 𝒪
    (H := step2SubForm 𝒪 (K := K) π H)).mp (valQuad_step2SubForm_nonneg 𝒪 hπ H hred)))

private theorem coeffUpper_step2RedSubForm (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    {π : 𝒪} (hπ : Irreducible π) (H : QuadraticForm 𝒪 (Fin 6 → 𝒪))
    (hred : redQuad 𝒪 H = QuadraticMap.proj 5 5) (i j : Fin 6) :
    coeffUpper (step2RedSubForm 𝒪 (K := K) hπ H hred) i j =
      IsLocalRing.residue 𝒪 (Classical.choose ((exists_integral_lift_of_valQuad_nonneg 𝒪
        (H := step2SubForm 𝒪 (K := K) π H)).mp (valQuad_step2SubForm_nonneg 𝒪 hπ H hred))
        |> fun H₀ ↦ coeffUpper H₀ i j) := by
  rw [step2RedSubForm, coeffUpper_redQuad]

private theorem algebraMap_lift_step2SubForm (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    {π : 𝒪} (hπ : Irreducible π) (H : QuadraticForm 𝒪 (Fin 6 → 𝒪))
    (hred : redQuad 𝒪 H = QuadraticMap.proj 5 5) :
    mapQuad (algebraMap 𝒪 K)
        (Classical.choose ((exists_integral_lift_of_valQuad_nonneg 𝒪
          (H := step2SubForm 𝒪 (K := K) π H)).mp (valQuad_step2SubForm_nonneg 𝒪 hπ H hred))) =
      step2SubForm 𝒪 (K := K) π H :=
  Classical.choose_spec ((exists_integral_lift_of_valQuad_nonneg 𝒪
    (H := step2SubForm 𝒪 (K := K) π H)).mp (valQuad_step2SubForm_nonneg 𝒪 hπ H hred))

/-- Characterization of `step2RedSubForm` against any integral lift `H₁` of `step2SubForm`. -/
theorem step2RedSubForm_eq_redQuad (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    {π : 𝒪} (hπ : Irreducible π) (H H₁ : QuadraticForm 𝒪 (Fin 6 → 𝒪))
    (hred : redQuad 𝒪 H = QuadraticMap.proj 5 5)
    (hH₁ : mapQuad (algebraMap 𝒪 K) H₁ = step2SubForm 𝒪 (K := K) π H) :
    step2RedSubForm 𝒪 (K := K) hπ H hred = redQuad 𝒪 H₁ := by
  rw [step2RedSubForm]
  congr 1
  exact mapQuad_algebraMap_injective 𝒪 K
    ((algebraMap_lift_step2SubForm 𝒪 hπ H hred).trans hH₁.symm)

/-- Witness data for Step 2: `U ∈ GL_4(𝒪)` normalizing `Hbar` to `z_{34}^2` together with a
common `3`-dimensional isotropic subspace `W ⊂ ker Hbar` for `G` and `Hbar_1`. -/
def Step2Witness (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (π : 𝒪) (hπ : Irreducible π)
    (H : QuadraticForm 𝒪 (Fin 6 → 𝒪))
    (U : GL (Fin 4) 𝒪)
    (W : Submodule (IsLocalRing.ResidueField 𝒪) (Fin 6 → IsLocalRing.ResidueField 𝒪)) : Prop :=
  ∃ hred : redQuad 𝒪 (quadGLOAct H U) = QuadraticMap.proj 5 5,
    W ∈ step2CommonIsotropicSet (step2RedSubForm 𝒪 (K := K) hπ (quadGLOAct H U) hred)

/-- Definitional unfolding of `Step2Witness`. -/
theorem step2Witness_def (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (π : 𝒪) (hπ : Irreducible π)
    (H : QuadraticForm 𝒪 (Fin 6 → 𝒪))
    (U : GL (Fin 4) 𝒪)
    (W : Submodule (IsLocalRing.ResidueField 𝒪) (Fin 6 → IsLocalRing.ResidueField 𝒪)) :
    Step2Witness 𝒪 (K := K) π hπ H U W ↔
      ∃ hred : redQuad 𝒪 (quadGLOAct H U) = QuadraticMap.proj 5 5,
        W ∈ step2CommonIsotropicSet (step2RedSubForm 𝒪 (K := K) hπ (quadGLOAct H U) hred) := by rfl

/-- Step 2 acceptance predicate for Algorithm 2.4: `rank Hbar = 1` and there exists a
`Step2Witness`. -/
def Step2Accepts (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (π : 𝒪) (hπ : Irreducible π)
    (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) : Prop :=
  rankQuad (redQuad 𝒪 H) = 1 ∧ ∃ U W, Step2Witness 𝒪 (K := K) π hπ H U W

/-- Definitional unfolding of `Step2Accepts`. -/
theorem step2Accepts_def (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (π : 𝒪) (hπ : Irreducible π)
    (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) :
    Step2Accepts 𝒪 (K := K) π hπ H ↔
      rankQuad (redQuad 𝒪 H) = 1 ∧ ∃ U W, Step2Witness 𝒪 (K := K) π hπ H U W := by rfl

private theorem valK_apply_ge_two_of_red_proj55_and_step2Red (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    {π : 𝒪} (hπ : Irreducible π) (H' : QuadraticForm 𝒪 (Fin 6 → 𝒪))
    (hred : redQuad 𝒪 H' = QuadraticMap.proj 5 5)
    (H₁ : QuadraticForm 𝒪 (Fin 6 → 𝒪))
    (hH₁ : mapQuad (algebraMap 𝒪 K) H₁ = step2SubForm 𝒪 (K := K) π H')
    (z : Fin 6 → 𝒪) (hz5 : IsLocalRing.residue 𝒪 (z 5) = 0)
    (hzH₁ : redQuad 𝒪 H₁ (fun i ↦ IsLocalRing.residue 𝒪 (z i)) = 0) :
    (2 : WithTop ℤ) ≤ valK 𝒪 (algebraMap 𝒪 K (H' z)) := by
  have hpi := (map_ne_zero_iff (algebraMap 𝒪 K) (IsFractionRing.injective 𝒪 K)).mpr hπ.ne_zero
  let z' : Fin 6 → 𝒪 := ![z 0, z 1, z 2, z 3, z 4, 0]
  have hz_split : z = z' + z 5 • Pi.single 5 (1 : 𝒪) := by
    ext i; fin_cases i <;> simp [z']
  have hadd : H' z = H' z' + QuadraticMap.polar H' z' (z 5 • Pi.single 5 1) +
      H' (z 5 • Pi.single 5 1) := by
    conv_lhs => rw [hz_split]
    simp only [QuadraticMap.polar]; ring
  have h1 : (2 : WithTop ℤ) ≤ valK 𝒪 (algebraMap 𝒪 K (H' z')) := by
    have hH₁z' : algebraMap 𝒪 K (H' z') =
        algebraMap 𝒪 K π * algebraMap 𝒪 K (H₁ z') := by
      have hm := mapQuad_apply_comp (algebraMap 𝒪 K) H₁ z'
      rw [hH₁, step2SubForm_apply] at hm
      have hvec : ![((algebraMap 𝒪 K ∘ z') 0), ((algebraMap 𝒪 K ∘ z') 1),
          ((algebraMap 𝒪 K ∘ z') 2), ((algebraMap 𝒪 K ∘ z') 3),
          ((algebraMap 𝒪 K ∘ z') 4), (0 : K)] = algebraMap 𝒪 K ∘ z' := by
        ext i; fin_cases i <;> simp [z']
      rw [hvec, mapQuad_apply_comp] at hm
      exact (inv_mul_eq_iff_eq_mul₀ hpi).mp hm
    have hred1 : redQuad 𝒪 H₁ (fun i ↦ IsLocalRing.residue 𝒪 (z' i)) = 0 := by
      have hdiff : redQuad 𝒪 H₁ (fun i ↦ IsLocalRing.residue 𝒪 (z i)) =
          redQuad 𝒪 H₁ (fun i ↦ IsLocalRing.residue 𝒪 (z' i)) := by
        congr 1; ext i; fin_cases i <;> simp [z', hz5]
      rwa [← hdiff]
    have hres_eq : IsLocalRing.residue 𝒪 (H₁ z') = 0 := by
      rw [← hred1, redQuad_def]
      symm
      exact mapQuad_apply_comp (IsLocalRing.residue 𝒪) H₁ z'
    have hge1 := (valK_pos_iff_residue_eq_zero 𝒪 (K := K) (H₁ z')).mpr hres_eq
    rw [hH₁z', valK_mul, valK_algebraMap_pi 𝒪 hπ]
    cases hv : valK 𝒪 (algebraMap 𝒪 K (H₁ z'))
    · simp
    · rw [hv, ← WithTop.coe_one, WithTop.coe_le_coe] at hge1
      rw [← WithTop.coe_one, ← WithTop.coe_add, ← WithTop.coe_ofNat, WithTop.coe_le_coe]
      omega
  have h2 : (2 : WithTop ℤ) ≤ valK 𝒪 (algebraMap 𝒪 K
      (QuadraticMap.polar H' z' (z 5 • Pi.single 5 1))) := by
    have hsum_pol : QuadraticMap.polar H' z' (Pi.single 5 1) =
        ∑ i ∈ ({0, 1, 2, 3, 4} : Finset (Fin 6)), z i * coeffUpper H' i 5 := by
      have hz'_sum : z' = ∑ i ∈ ({0, 1, 2, 3, 4} : Finset (Fin 6)), z i • Pi.single i (1 : 𝒪) := by
        ext a; fin_cases a <;> simp [z']
      conv_lhs => rw [hz'_sum, ← QuadraticMap.polarBilin_apply_apply, map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi5 : i ≠ 5 := by fin_cases i <;> simp at hi ⊢
      simp [QuadraticMap.polarBilin_apply_apply, coeffUpper_of_ne H' hi5]
    rw [QuadraticMap.polar_smul_right, smul_eq_mul, hsum_pol, map_mul, valK_mul]
    have hz5_1 : (1 : WithTop ℤ) ≤ valK 𝒪 (algebraMap 𝒪 K (z 5)) :=
      (valK_pos_iff_residue_eq_zero 𝒪 (z 5)).mpr hz5
    have hpol_1 : (1 : WithTop ℤ) ≤ valK 𝒪 (algebraMap 𝒪 K
        (∑ i ∈ ({0, 1, 2, 3, 4} : Finset (Fin 6)), z i * coeffUpper H' i 5)) := by
      rw [valK_pos_iff_residue_eq_zero, map_sum]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi5 : i ≠ 5 := by fin_cases i <;> simp at hi ⊢
      have hc0 : IsLocalRing.residue 𝒪 (coeffUpper H' i 5) = 0 := by
        rw [← coeffUpper_redQuad, hred, coeffUpper_of_ne _ hi5]
        simp [QuadraticMap.polar, hi5]
      simp [hc0]
    simpa [← WithTop.coe_one, ← WithTop.coe_add] using add_le_add hz5_1 hpol_1
  have h3 : (2 : WithTop ℤ) ≤ valK 𝒪 (algebraMap 𝒪 K (H' (z 5 • Pi.single 5 1))) := by
    rw [H'.map_smul, smul_eq_mul, map_mul, map_mul, valK_mul, valK_mul]
    have hz5_1 : (1 : WithTop ℤ) ≤ valK 𝒪 (algebraMap 𝒪 K (z 5)) :=
      (valK_pos_iff_residue_eq_zero 𝒪 (z 5)).mpr hz5
    have hH5 : 0 ≤ valK 𝒪 (algebraMap 𝒪 K (H' (Pi.single 5 1))) := valK_algebraMap_nonneg 𝒪 _
    have h2eq : (2 : WithTop ℤ) = (1 : WithTop ℤ) + 1 + 0 := rfl
    rw [h2eq]
    exact add_le_add (add_le_add hz5_1 hz5_1) hH5
  rw [hadd, map_add, map_add]
  exact le_trans (le_min (le_trans (le_min h1 h2) (valK_add_ge_min 𝒪 _ _)) h3)
    (valK_add_ge_min 𝒪 _ _)

/-- **Soundness of Step 2** (`main.tex` lines 377–378): given a `Step2Witness` `(U, W)` for `H`,
every `P ∈ toTrySet 𝒪 π hπ W` (and `toTrySet` is nonempty) satisfies `0 < valQuad` on
`quadGLOAct H U`. -/
theorem step2_toTrySet_valQuad_pos (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    {π : 𝒪} (hπ : Irreducible π) {H : QuadraticForm 𝒪 (Fin 6 → 𝒪)}
    {U : GL (Fin 4) 𝒪}
    {W : Submodule (IsLocalRing.ResidueField 𝒪) (Fin 6 → IsLocalRing.ResidueField 𝒪)}
    (hW : Step2Witness 𝒪 (K := K) π hπ H U W) :
    (toTrySet 𝒪 (K := K) π hπ.ne_zero W).Nonempty ∧
      ∀ P ∈ toTrySet 𝒪 (K := K) π hπ.ne_zero W,
        0 < valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) (quadGLOAct H U)) P) := by
  rcases hW with ⟨hred, hmem⟩
  rw [mem_step2CommonIsotropicSet_iff] at hmem
  have hne : (toTrySet 𝒪 (K := K) π hπ.ne_zero W).Nonempty :=
    toTrySet_nonempty_of_isTotallyIsotropic 𝒪 π hπ.ne_zero W
      (by rw [hmem.2.1]; decide) (by rw [hmem.2.1]) hmem.2.2.1
  refine ⟨hne, fun P hP ↦ ?_⟩
  rw [mem_toTrySet_iff] at hP
  rcases hP with ⟨branch, V, Pgl, rfl, htr⟩
  let H' := quadGLOAct H U
  let H'' := quadGLOAct H' V
  let V_bar := Matrix.GeneralLinearGroup.map (IsLocalRing.residue 𝒪) V
  let H₁ := Classical.choose ((exists_integral_lift_of_valQuad_nonneg 𝒪 (K := K)).mp
    (valQuad_step2SubForm_nonneg 𝒪 hπ H' hred))
  have hH₁ : mapQuad (algebraMap 𝒪 K) H₁ = step2SubForm 𝒪 (K := K) π H' :=
    algebraMap_lift_step2SubForm 𝒪 hπ H' hred
  rw [isToTryTrans_def] at htr
  have hP_eq : Matrix.ProjGenLinGroup.mk Pgl =
      Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) V) *
        Matrix.ProjGenLinGroup.mk (toTryOpMat 𝒪 π hπ.ne_zero branch) := by
    rw [htr.1, map_mul Matrix.ProjGenLinGroup.mk]
  rw [hP_eq, ← quadPGLAct_mul, ← mapQuad_algebraMap_quadGLOAct, quadPGLAct_mk]
  change 0 < valQuad 𝒪 (((toTryOpMat 𝒪 (K := K) π hπ.ne_zero branch).1.det)⁻¹ •
    (mapQuad (algebraMap 𝒪 K) H'').comp
      (wedge2 (toTryOpMat 𝒪 (K := K) π hπ.ne_zero branch).1).mulVecLin)
  have hfinish {S : Submodule (IsLocalRing.ResidueField 𝒪) (Fin 6 → IsLocalRing.ResidueField 𝒪)}
      {s : Finset (Fin 6)} (hs : S = spanFin6 s)
      (hcomap : W.comap (wedge2 V_bar.1).mulVecLin = S)
      (w : Fin 4 → ℤ) (hop : toTryOpMat 𝒪 (K := K) π hπ.ne_zero branch = diagPi 𝒪 π hπ.ne_zero w)
      (hwb : ∀ i j : Fin 6, weightBound w i j ≤
        if i ∈ s ∧ j ∈ s then 2 else if i ∈ s ∨ j ∈ s then 1 else 0) :
      0 < valQuad 𝒪 (((toTryOpMat 𝒪 (K := K) π hπ.ne_zero branch).1.det)⁻¹ •
        (mapQuad (algebraMap 𝒪 K) H'').comp
          (wedge2 (toTryOpMat 𝒪 (K := K) π hπ.ne_zero branch).1).mulVecLin) := by
    rw [hop, valQuad_diagPi_pos_iff_weightBound 𝒪 K hπ]
    intro i j
    have hmap : S.map (wedge2 V_bar.1).mulVecLin = W :=
      (comap_wedge2_eq_iff_map_eq V_bar W S).mp hcomap
    have hin_W {a : Fin 6} (ha : a ∈ s) :
        wedge2 V_bar.1 *ᵥ Pi.single a 1 ∈ W := by
      rw [← hmap]; refine ⟨Pi.single a 1, ?_, rfl⟩
      change Pi.single a 1 ∈ S
      rw [hs, mem_spanFin6_iff]; intro b hb
      by_cases hba : b = a
      · exact False.elim (hb (hba ▸ ha))
      · exact Pi.single_eq_of_ne hba 1
    have hcol_04 {a : Fin 6} (ha : a ∈ s) :
        (wedge2 V_bar.1 *ᵥ Pi.single a 1) 5 = 0 :=
      (mem_spanFin6_iff _ _).mp (hmem.1 (hin_W ha)) 5 (by decide)
    have hcol_ge2 {a : Fin 6} (ha : a ∈ s) :
        (2 : WithTop ℤ) ≤ valK 𝒪 (algebraMap 𝒪 K (coeffUpper H'' a a)) := by
      have haW := hin_W ha
      have ha5 := hcol_04 ha
      have haH₁ : step2RedSubForm 𝒪 (K := K) hπ H' hred (wedge2 V_bar.1 *ᵥ Pi.single a 1) = 0 :=
        hmem.2.2.2.apply_eq_zero haW
      let z : Fin 6 → 𝒪 := wedge2 V.1 *ᵥ Pi.single a 1
      have hz_res (m : Fin 6) : IsLocalRing.residue 𝒪 (z m) =
          (wedge2 V_bar.1 *ᵥ Pi.single a 1) m := by
        simp [z, V_bar, Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.single_apply]
      have hz5 : IsLocalRing.residue 𝒪 (z 5) = 0 := by rw [hz_res 5, ha5]
      have hzH₁ : redQuad 𝒪 H₁ (fun m ↦ IsLocalRing.residue 𝒪 (z m)) = 0 := by
        rw [show (fun m ↦ IsLocalRing.residue 𝒪 (z m)) =
          wedge2 V_bar.1 *ᵥ Pi.single a 1 from funext hz_res]
        exact haH₁
      have hge2 := valK_apply_ge_two_of_red_proj55_and_step2Red 𝒪 hπ H' hred H₁ hH₁ z hz5 hzH₁
      have hc : H'' (Pi.single a 1) = ((V.det⁻¹ : 𝒪ˣ) : 𝒪) * H' z := by
        simp [H'', z, quadGLOAct_apply]
      rw [coeffUpper_diag, hc, map_mul, valK_mul, valK_algebraMap_unit 𝒪 (V.det⁻¹ : 𝒪ˣ), zero_add]
      exact hge2
    have hpair_ge2 {a b : Fin 6} (ha : a ∈ s) (hb : b ∈ s) :
        (2 : WithTop ℤ) ≤ valK 𝒪 (algebraMap 𝒪 K (coeffUpper H'' a b)) := by
      by_cases hab : a = b
      · subst hab; exact hcol_ge2 ha
      · have hpol : QuadraticMap.polar H'' (Pi.single a 1) (Pi.single b 1) =
            H'' (Pi.single a 1 + Pi.single b 1) - H'' (Pi.single a 1) - H'' (Pi.single b 1) :=
          rfl
        have hwab : wedge2 V_bar.1 *ᵥ (Pi.single a 1 + Pi.single b 1) ∈ W := by
          rw [Matrix.mulVec_add]; exact W.add_mem (hin_W ha) (hin_W hb)
        let z : Fin 6 → 𝒪 := wedge2 V.1 *ᵥ (Pi.single a 1 + Pi.single b 1)
        have hz_res (m : Fin 6) : IsLocalRing.residue 𝒪 (z m) =
            (wedge2 V_bar.1 *ᵥ (Pi.single a 1 + Pi.single b 1)) m := by
          simp only [z, V_bar, Matrix.mulVec, dotProduct, Pi.add_apply, Pi.single_apply, map_sum,
            map_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [show (wedge2 (Matrix.GeneralLinearGroup.map (IsLocalRing.residue 𝒪) V).1) m k =
              IsLocalRing.residue 𝒪 (wedge2 V.1 m k) from by
            change wedge2 (V.1.map (IsLocalRing.residue 𝒪)) m k = _; rw [← map_wedge2]; rfl]
          split_ifs <;> simp
        have hzab : (2 : WithTop ℤ) ≤ valK 𝒪 (algebraMap 𝒪 K (H' z)) :=
          valK_apply_ge_two_of_red_proj55_and_step2Red 𝒪 hπ H' hred H₁ hH₁ z
            (by rw [hz_res 5]; exact (mem_spanFin6_iff _ _).mp (hmem.1 hwab) 5 (by decide))
            (by
              rw [show (fun m ↦ IsLocalRing.residue 𝒪 (z m)) =
                wedge2 V_bar.1 *ᵥ (Pi.single a 1 + Pi.single b 1) from funext hz_res]
              exact hmem.2.2.2.apply_eq_zero hwab)
        have hc_ab : (2 : WithTop ℤ) ≤
            valK 𝒪 (algebraMap 𝒪 K (H'' (Pi.single a 1 + Pi.single b 1))) := by
          have hc : H'' (Pi.single a 1 + Pi.single b 1) = ((V.det⁻¹ : 𝒪ˣ) : 𝒪) * H' z := by
            simp [H'', z, quadGLOAct_apply]
          rw [hc, map_mul, valK_mul, valK_algebraMap_unit 𝒪 (V.det⁻¹ : 𝒪ˣ), zero_add]; exact hzab
        have hca := coeffUpper_diag H'' a ▸ hcol_ge2 ha
        have hcb := coeffUpper_diag H'' b ▸ hcol_ge2 hb
        rw [coeffUpper_of_ne H'' hab, hpol, sub_eq_add_neg, sub_eq_add_neg, map_add, map_add,
          map_neg, map_neg]
        refine le_trans (le_min (le_trans (le_min hc_ab ?_) (valK_add_ge_min 𝒪 _ _)) ?_)
          (valK_add_ge_min 𝒪 _ _) <;> simpa [valK_neg] using ‹_›
    have hone {a b : Fin 6} (ha : a ∈ s) :
        (1 : WithTop ℤ) ≤ valK 𝒪 (algebraMap 𝒪 K (coeffUpper H'' a b)) := by
      rw [valK_pos_iff_residue_eq_zero, ← coeffUpper_redQuad, redQuad_quadGLOAct]
      have hVbar : V_bar = Matrix.GeneralLinearGroup.map (IsLocalRing.residue 𝒪) V := rfl
      rw [← hVbar, quadGLOAct_def, hred, coeffUpper_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul]
      have h50 : (wedge2 V_bar.1 *ᵥ Pi.single a 1) 5 = 0 := hcol_04 ha
      rw [mul_eq_zero]; right
      by_cases hab : a = b
      · subst hab
        rw [coeffUpper_diag, QuadraticMap.comp_apply, Matrix.mulVecLin_apply,
          QuadraticMap.proj_apply, h50, mul_zero]
      · rw [coeffUpper_of_ne _ hab, QuadraticMap.polar, QuadraticMap.comp_apply,
          QuadraticMap.comp_apply, QuadraticMap.comp_apply, Matrix.mulVecLin_apply,
          Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, QuadraticMap.proj_apply,
          QuadraticMap.proj_apply, QuadraticMap.proj_apply, Matrix.mulVec_add, Pi.add_apply, h50,
          zero_add, zero_mul, sub_zero, sub_self]
    refine le_trans (WithTop.coe_le_coe.mpr (hwb i j)) ?_
    split_ifs with h1 h2
    · exact hpair_ge2 h1.1 h1.2
    · rcases h2 with hi | hj
      · exact hone hi
      · rw [coeffUpper_symm]; exact hone hj
    · exact valK_algebraMap_nonneg 𝒪 _
  rcases htr.2 with ⟨hd, _⟩ | ⟨hd, _⟩ | ⟨hd, hbr⟩
  · have := hmem.2.1; omega
  · have := hmem.2.1; omega
  · rcases hbr with ⟨rfl, heq⟩ | ⟨rfl, heq⟩
    · refine hfinish (s := {0, 1, 2}) (by rw [alphaPlane_def, spanFin6_def]; congr 1; ext; simp)
        heq op1Weight ((toTryOpMat_op1 𝒪 π hπ.ne_zero).trans (op1Mat_def 𝒪 π hπ.ne_zero))
        fun i j ↦ ?_
      rw [op1Weight_def]; fin_cases i <;> fin_cases j <;> decide
    · refine hfinish (s := {0, 1, 3}) (by rw [betaPlane_def, spanFin6_def]; congr 1; ext; simp)
        heq op3Weight ((toTryOpMat_op3 𝒪 π hπ.ne_zero).trans (op3Mat_def 𝒪 π hπ.ne_zero))
        fun i j ↦ ?_
      rw [op3Weight_def]; fin_cases i <;> fin_cases j <;> decide

/-- `GL_4(𝒪)` invariance of `Step2Accepts`. -/
theorem step2Accepts_quadGLOAct_iff (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (π : 𝒪) (hπ : Irreducible π) (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) (V : GL (Fin 4) 𝒪) :
    Step2Accepts 𝒪 (K := K) π hπ (quadGLOAct H V) ↔ Step2Accepts 𝒪 (K := K) π hπ H := by
  have heq (H₀ : QuadraticForm 𝒪 (Fin 6 → 𝒪)) (V₀ : GL (Fin 4) 𝒪) :
      Step2Accepts 𝒪 (K := K) π hπ H₀ → Step2Accepts 𝒪 (K := K) π hπ (quadGLOAct H₀ V₀) := by
    rintro ⟨hrk, U, W, hred, hmem⟩
    refine ⟨by simpa using hrk, V₀⁻¹ * U, W, ?_⟩
    have hact : quadGLOAct (quadGLOAct H₀ V₀) (V₀⁻¹ * U) = quadGLOAct H₀ U := by
      rw [quadGLOAct_mul, mul_inv_cancel_left]
    exact ⟨by simpa only [hact] using hred, by simpa only [hact] using hmem⟩
  refine ⟨fun h ↦ ?_, heq H V⟩
  have h' := heq (quadGLOAct H V) V⁻¹ h
  rwa [quadGLOAct_mul, mul_inv_cancel, quadGLOAct_one] at h'

private theorem det_permGL_revPerm (R : Type*) [CommRing R] :
    (permGL R Fin.revPerm).1.det = 1 := by
  have hZ : (permGL ℤ Fin.revPerm).1.det = 1 := by rw [permGL_def]; decide
  have hmap : (permGL R Fin.revPerm).1 = (permGL ℤ Fin.revPerm).1.map (Int.castRingHom R) := by
    ext i j; simp [permGL_def, Matrix.one_apply]
  rw [hmap, ← RingHom.mapMatrix_apply, ← RingHom.map_det, hZ, map_one]

/-- Duality invariance of `Step2Accepts`. -/
theorem step2Accepts_dualQuad_iff (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (π : 𝒪) (hπ : Irreducible π) (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) :
    Step2Accepts 𝒪 (K := K) π hπ (dualQuad H) ↔ Step2Accepts 𝒪 (K := K) π hπ H := by
  have himp (H₀ : QuadraticForm 𝒪 (Fin 6 → 𝒪)) :
      Step2Accepts 𝒪 (K := K) π hπ H₀ → Step2Accepts 𝒪 (K := K) π hπ (dualQuad H₀) := by
    rintro ⟨hrk, U, W, hred, hmem⟩
    rw [mem_step2CommonIsotropicSet_iff] at hmem
    refine ⟨by simpa using hrk, glInvTranspose U * permGL 𝒪 Fin.revPerm, ?_, ?_⟩
    · exact W.map (bG (IsLocalRing.ResidueField 𝒪) *
        wedge2 (permGL (IsLocalRing.ResidueField 𝒪) Fin.revPerm).1).mulVecLin
    · let S_O := permGL 𝒪 Fin.revPerm
      let S_K := permGL K Fin.revPerm
      let S_k := permGL (IsLocalRing.ResidueField 𝒪) Fin.revPerm
      have hSdet : S_O.1.det = 1 := det_permGL_revPerm 𝒪
      have hSdet_k : S_k.1.det = 1 := det_permGL_revPerm (IsLocalRing.ResidueField 𝒪)
      have hSk : Matrix.GeneralLinearGroup.map (IsLocalRing.residue 𝒪) S_O = S_k :=
        map_permGL (IsLocalRing.residue 𝒪) Fin.revPerm
      have hred' : redQuad 𝒪 (quadGLOAct (dualQuad H₀) (glInvTranspose U * S_O)) =
          QuadraticMap.proj 5 5 := by
        rw [← quadGLOAct_mul, ← dualQuad_quadGLOAct, redQuad_quadGLOAct, redQuad_dualQuad, hred]
        ext z
        rw [quadGLOAct_apply, dualQuad_apply, QuadraticMap.proj_apply, hSk]
        have hdet : S_k.det = 1 := Units.ext (by
          change S_k.1.det = 1; exact hSdet_k)
        rw [hdet, inv_one, Units.val_one, one_mul]
        have h0 : (wedge2 S_k.1 *ᵥ z) 0 = -z 5 := by
          rw [Matrix.mulVec, dotProduct, Fin.sum_univ_six]; simp [S_k, wedge2_apply]
        simp only [QuadraticMap.proj_apply, Matrix.cons_val]
        rw [h0]; ring
      refine ⟨hred', ?_⟩
      let M_O : Matrix (Fin 6) (Fin 6) 𝒪 := bG 𝒪 * wedge2 S_O.1
      let M_K : Matrix (Fin 6) (Fin 6) K := bG K * wedge2 S_K.1
      let M_k : Matrix (Fin 6) (Fin 6) (IsLocalRing.ResidueField 𝒪) :=
        bG (IsLocalRing.ResidueField 𝒪) * wedge2 S_k.1
      have hM_O (z : Fin 6 → 𝒪) :
          M_O *ᵥ z = ![-z 0, z 1, -z 3, -z 2, z 4, -z 5] := by
        ext p; simp only [M_O, Matrix.mulVec, dotProduct, Fin.sum_univ_six, Matrix.mul_apply,
          S_O, wedge2_apply, bG_apply, coe_permGL_apply]
        fin_cases p <;> simp
      have hM_K (z : Fin 6 → K) :
          M_K *ᵥ z = ![-z 0, z 1, -z 3, -z 2, z 4, -z 5] := by
        ext p; simp only [M_K, Matrix.mulVec, dotProduct, Fin.sum_univ_six, Matrix.mul_apply,
          S_K, wedge2_apply, bG_apply, coe_permGL_apply]
        fin_cases p <;> simp
      have hM_k (z : Fin 6 → IsLocalRing.ResidueField 𝒪) :
          M_k *ᵥ z = ![-z 0, z 1, -z 3, -z 2, z 4, -z 5] := by
        ext p; simp only [M_k, Matrix.mulVec, dotProduct, Fin.sum_univ_six, Matrix.mul_apply,
          S_k, wedge2_apply, bG_apply, coe_permGL_apply]
        fin_cases p <;> simp
      have hMM_k : M_k * M_k = 1 := by
        ext i j
        have hv : M_k *ᵥ (M_k *ᵥ Pi.single j 1) = Pi.single j 1 := by
          rw [hM_k, hM_k]; ext a; fin_cases a <;> fin_cases j <;> simp
        rw [Matrix.mulVec_mulVec] at hv
        simpa [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.one_apply] using congrFun hv i
      have hG_M : (kleinG (IsLocalRing.ResidueField 𝒪)).comp M_k.mulVecLin =
          kleinG (IsLocalRing.ResidueField 𝒪) := by
        ext z; simp only [QuadraticMap.comp_apply, Matrix.mulVecLin_apply, hM_k, kleinG_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring
      have hsub_eq : step2SubForm 𝒪 (K := K) π (quadGLOAct (dualQuad H₀) (glInvTranspose U * S_O)) =
          (step2SubForm 𝒪 (K := K) π (quadGLOAct H₀ U)).comp M_K.mulVecLin := by
        ext z
        rw [step2SubForm_apply, QuadraticMap.comp_apply, Matrix.mulVecLin_apply, step2SubForm_apply]
        rw [← quadGLOAct_mul, ← dualQuad_quadGLOAct, mapQuad_algebraMap_quadGLOAct,
          mapQuad_dualQuad, quadPGLAct_mk]
        have hdet_S : (Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) S_O).1.det = 1 := by
          change (S_O.1.map (algebraMap 𝒪 K)).det = 1
          rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hSdet, map_one]
        have hmap_S : wedge2 (Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) S_O).1 =
            wedge2 S_K.1 := by
          rw [show Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) S_O = S_K from
            map_permGL (algebraMap 𝒪 K) Fin.revPerm]
        simp only [smul_apply, QuadraticMap.comp_apply, Matrix.mulVecLin_apply, smul_eq_mul,
          hdet_S, inv_one, one_mul, hmap_S, dualQuad_def]
        have hvec1 : ![z 0, z 1, z 2, z 3, z 4, (0 : K)] =
            Matrix.diagonal ![1, 1, 1, 1, 1, (0 : K)] *ᵥ z := by
          ext i; fin_cases i <;> simp [Matrix.mulVec_diagonal]
        have hvec2 : ![(M_K *ᵥ z) 0, (M_K *ᵥ z) 1, (M_K *ᵥ z) 2, (M_K *ᵥ z) 3, (M_K *ᵥ z) 4,
            (0 : K)] = M_K *ᵥ (Matrix.diagonal ![1, 1, 1, 1, 1, (0 : K)] *ᵥ z) := by
          rw [hM_K]; ext i; fin_cases i <;> simp [Matrix.mulVec_diagonal, hM_K]
        rw [hvec1, hvec2, Matrix.mulVec_mulVec]
      have hredSub : step2RedSubForm 𝒪 (K := K) hπ
            (quadGLOAct (dualQuad H₀) (glInvTranspose U * S_O)) hred' =
          (step2RedSubForm 𝒪 (K := K) hπ (quadGLOAct H₀ U) hred).comp M_k.mulVecLin := by
        let L₁ := Classical.choose ((exists_integral_lift_of_valQuad_nonneg 𝒪
          (H := step2SubForm 𝒪 (K := K) π
            (quadGLOAct (dualQuad H₀) (glInvTranspose U * S_O)))).mp
          (valQuad_step2SubForm_nonneg 𝒪 hπ
            (quadGLOAct (dualQuad H₀) (glInvTranspose U * S_O)) hred'))
        let L₀ := Classical.choose ((exists_integral_lift_of_valQuad_nonneg 𝒪
          (H := step2SubForm 𝒪 (K := K) π (quadGLOAct H₀ U))).mp
          (valQuad_step2SubForm_nonneg 𝒪 hπ (quadGLOAct H₀ U) hred))
        have hL1 : mapQuad (algebraMap 𝒪 K) L₁ =
            step2SubForm 𝒪 (K := K) π (quadGLOAct (dualQuad H₀) (glInvTranspose U * S_O)) :=
          algebraMap_lift_step2SubForm 𝒪 hπ _ hred'
        have hL0 : mapQuad (algebraMap 𝒪 K) L₀ =
            step2SubForm 𝒪 (K := K) π (quadGLOAct H₀ U) :=
          algebraMap_lift_step2SubForm 𝒪 hπ _ hred
        have hL_eq : L₁ = L₀.comp M_O.mulVecLin := by
          apply mapQuad_algebraMap_injective 𝒪 K
          rw [hL1, hsub_eq, mapQuad_comp_mulVecLin, hL0]
          have hmat : M_O.map (algebraMap 𝒪 K) = M_K := by
            dsimp [M_O, M_K, S_O, S_K]
            have hS : S_O.1.map (algebraMap 𝒪 K) = S_K.1 :=
              congrArg Units.val (map_permGL (algebraMap 𝒪 K) Fin.revPerm)
            rw [Matrix.map_mul, map_bG, map_wedge2, hS]
          rw [hmat]
        change redQuad 𝒪 L₁ = (redQuad 𝒪 L₀).comp M_k.mulVecLin
        rw [hL_eq, redQuad_def, redQuad_def, mapQuad_comp_mulVecLin]
        have hmat_k : M_O.map (IsLocalRing.residue 𝒪) = M_k := by
          dsimp [M_O, M_k, S_O, S_k]
          have hS : S_O.1.map (IsLocalRing.residue 𝒪) = S_k.1 :=
            congrArg Units.val (map_permGL (IsLocalRing.residue 𝒪) Fin.revPerm)
          rw [Matrix.map_mul, map_bG, map_wedge2, hS]
        rw [hmat_k]
      rcases hmem with ⟨hle, hdim, hG, hH₁⟩
      rw [mem_step2CommonIsotropicSet_iff]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rintro _ ⟨w, hw, rfl⟩
        rw [mem_spanFin6_iff]; intro i hi
        have hw5 := (mem_spanFin6_iff _ _).mp (hle hw) 5 (by decide)
        fin_cases i <;> simp at hi
        change (M_k *ᵥ w) 5 = 0
        rw [hM_k]; simp [hw5]
      · let e : (Fin 6 → IsLocalRing.ResidueField 𝒪) ≃ₗ[IsLocalRing.ResidueField 𝒪]
            (Fin 6 → IsLocalRing.ResidueField 𝒪) :=
          { toLinearMap := M_k.mulVecLin, invFun := M_k.mulVecLin
            left_inv := fun z ↦ by simp [Matrix.mulVec_mulVec, hMM_k]
            right_inv := fun z ↦ by simp [Matrix.mulVec_mulVec, hMM_k] }
        change Module.finrank (IsLocalRing.ResidueField 𝒪) (W.map e.toLinearMap) = 3
        rw [LinearEquiv.finrank_map_eq, hdim]
      · rw [QuadraticMap.isTotallyIsotropic_iff]; rintro _ ⟨w, hw, rfl⟩
        change (kleinG _).comp M_k.mulVecLin w = 0
        rw [hG_M]; exact hG.apply_eq_zero hw
      · rw [QuadraticMap.isTotallyIsotropic_iff]; rintro _ ⟨w, hw, rfl⟩
        change (step2RedSubForm _ _ _ _).comp M_k.mulVecLin w = 0
        rw [hredSub]
        simp only [QuadraticMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hMM_k,
          Matrix.one_mulVec]
        exact hH₁.apply_eq_zero hw
  exact ⟨fun h ↦ by simpa using himp (dualQuad H) h, himp H⟩

end Step2

/-! ### 2. Steps 3, 4, and 5 Candidate Sets and Remark 3.4 Bounds -/

section Steps345

/-- The Step-5 (and Step-3, when `r = 2`) candidate subspaces for `Hbar`: `{kerQuad Hbar}` if
`kerQuad Hbar` is totally `G`-isotropic, and `codimOneIsotropicSet k (kerQuad Hbar)` otherwise. -/
noncomputable def step5Subspaces (k : Type*) [Field k] (Q : QuadraticForm k (Fin 6 → k)) :
    Set (Submodule k (Fin 6 → k)) :=
  @ite _ (QuadraticMap.IsTotallyIsotropic (kleinG k) (kerQuad Q)) (Classical.propDecidable _)
    {kerQuad Q} (codimOneIsotropicSet k (kerQuad Q))

/-- Definitional unfolding of `step5Subspaces`. -/
theorem step5Subspaces_def (k : Type*) [Field k] (Q : QuadraticForm k (Fin 6 → k)) :
    step5Subspaces k Q =
      @ite _ (QuadraticMap.IsTotallyIsotropic (kleinG k) (kerQuad Q)) (Classical.propDecidable _)
        {kerQuad Q} (codimOneIsotropicSet k (kerQuad Q)) := by rfl

/-- Reduction of `step5Subspaces k Q` when `kerQuad Q` is totally `G`-isotropic. -/
theorem step5Subspaces_of_isTotallyIsotropic {k : Type*} [Field k]
    {Q : QuadraticForm k (Fin 6 → k)}
    (h : QuadraticMap.IsTotallyIsotropic (kleinG k) (kerQuad Q)) :
    step5Subspaces k Q = {kerQuad Q} := by
  rw [step5Subspaces_def]; split_ifs; rfl

/-- Reduction of `step5Subspaces k Q` when `kerQuad Q` is not totally `G`-isotropic. -/
theorem step5Subspaces_of_not_isTotallyIsotropic {k : Type*} [Field k]
    {Q : QuadraticForm k (Fin 6 → k)}
    (h : ¬ QuadraticMap.IsTotallyIsotropic (kleinG k) (kerQuad Q)) :
    step5Subspaces k Q = codimOneIsotropicSet k (kerQuad Q) := by
  rw [step5Subspaces_def]; split_ifs; rfl

/-- When `rankQuad Q = 2`, `kerQuad Q` is never `G`-isotropic so `step5Subspaces k Q =
codimOneIsotropicSet k (kerQuad Q)`. -/
theorem step5Subspaces_of_rankQuad_eq_two {k : Type*} [Field k] (Q : QuadraticForm k (Fin 6 → k))
    (hr : rankQuad Q = 2) :
    step5Subspaces k Q = codimOneIsotropicSet k (kerQuad Q) := by
  refine step5Subspaces_of_not_isTotallyIsotropic fun hiso ↦ ?_
  have h1 := finrank_le_three_of_isTotallyIsotropic_kleinG (kerQuad Q) hiso
  have h2 := finrank_kerQuad_add_rankQuad_eq_six Q
  omega

/-- `step5Subspaces k Q` has at most `2` elements for every `Q`. -/
theorem ncard_step5Subspaces_le_two {k : Type*} [Field k] (Q : QuadraticForm k (Fin 6 → k)) :
    (step5Subspaces k Q).Finite ∧ (step5Subspaces k Q).ncard ≤ 2 := by
  by_cases hiso : QuadraticMap.IsTotallyIsotropic (kleinG k) (kerQuad Q)
  · rw [step5Subspaces_of_isTotallyIsotropic hiso]
    exact ⟨Set.finite_singleton _, by simp⟩
  · rw [step5Subspaces_of_not_isTotallyIsotropic hiso]
    exact ⟨finite_codimOneIsotropicSet _ hiso, ncard_codimOneIsotropicSet_le_two _ hiso⟩

private theorem kerQuad_smul {k : Type*} [Field k] {c : k} (hc : c ≠ 0)
    (Q : QuadraticForm k (Fin 6 → k)) : kerQuad (c • Q) = kerQuad Q := by
  ext z
  simp only [mem_kerQuad_iff, smul_apply, smul_eq_mul, mul_eq_zero, hc, false_or,
    LinearMap.ext_iff, LinearMap.zero_apply, QuadraticMap.polarBilin_apply_apply,
    QuadraticMap.polar]
  exact and_congr_right fun _ ↦ forall_congr' fun _ ↦ by
    rw [← mul_sub, ← mul_sub, mul_eq_zero, or_iff_right hc]

/-- Covariance of `step5Subspaces` under `quadGLOAct`. -/
theorem step5Subspaces_quadGLOAct (𝒪 : Type*) [CommRing 𝒪] [IsLocalRing 𝒪]
    (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) (U : GL (Fin 4) 𝒪) :
    let U_bar := Matrix.GeneralLinearGroup.map (IsLocalRing.residue 𝒪) U
    step5Subspaces (IsLocalRing.ResidueField 𝒪) (redQuad 𝒪 (quadGLOAct H U)) =
      (fun W : Submodule (IsLocalRing.ResidueField 𝒪) (Fin 6 → IsLocalRing.ResidueField 𝒪) ↦
          W.comap (wedge2 U_bar.1).mulVecLin) ''
        step5Subspaces (IsLocalRing.ResidueField 𝒪) (redQuad 𝒪 H) := by
  intro U_bar
  let k := IsLocalRing.ResidueField 𝒪
  have hker : kerQuad (redQuad 𝒪 (quadGLOAct H U)) =
      (kerQuad (redQuad 𝒪 H)).comap (wedge2 U_bar.1).mulVecLin := by
    rw [redQuad_quadGLOAct, quadGLOAct_def, kerQuad_smul (Units.ne_zero _), kerQuad_comp_wedge2]
  have hiso_iff : QuadraticMap.IsTotallyIsotropic (kleinG k)
      (kerQuad (redQuad 𝒪 (quadGLOAct H U))) ↔
      QuadraticMap.IsTotallyIsotropic (kleinG k) (kerQuad (redQuad 𝒪 H)) := by
    rw [hker, comap_wedge2_eq_map_inv]
    refine ⟨fun h ↦ ?_, fun h ↦ isTotallyIsotropic_map_wedge2 _ h U_bar⁻¹⟩
    have hback := isTotallyIsotropic_map_wedge2 _ h U_bar
    rwa [← Submodule.map_comp, ← Matrix.mulVecLin_mul, ← wedge2_mul,
      ← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.GeneralLinearGroup.coe_one, wedge2_one, Matrix.mulVecLin_one, Submodule.map_id]
      at hback
  by_cases h1 : QuadraticMap.IsTotallyIsotropic (kleinG k) (kerQuad (redQuad 𝒪 (quadGLOAct H U)))
  · have h2 := hiso_iff.mp h1
    rw [step5Subspaces_of_isTotallyIsotropic h1, step5Subspaces_of_isTotallyIsotropic h2]
    simp [hker]
  · have h2 : ¬ QuadraticMap.IsTotallyIsotropic (kleinG k) (kerQuad (redQuad 𝒪 H)) :=
      fun h ↦ h1 (hiso_iff.mpr h)
    rw [step5Subspaces_of_not_isTotallyIsotropic h1, step5Subspaces_of_not_isTotallyIsotropic h2]
    ext W; simp only [Set.mem_image, mem_codimOneIsotropicSet_iff]
    constructor
    · rintro ⟨hle, hdim, hiso⟩
      refine ⟨W.map (wedge2 U_bar.1).mulVecLin, ⟨?_, ?_, ?_⟩, ?_⟩
      · rw [← (comap_wedge2_eq_iff_map_eq U_bar (kerQuad (redQuad 𝒪 H))
          (kerQuad (redQuad 𝒪 (quadGLOAct H U)))).mp hker.symm]
        exact Submodule.map_mono hle
      · rw [finrank_map_wedge2]
        rw [hker, comap_wedge2_eq_map_inv, finrank_map_wedge2] at hdim
        exact hdim
      · exact isTotallyIsotropic_map_wedge2 W hiso U_bar
      · rw [comap_wedge2_eq_map_inv, ← Submodule.map_comp, ← Matrix.mulVecLin_mul, ← wedge2_mul,
          ← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel,
          Matrix.GeneralLinearGroup.coe_one, wedge2_one, Matrix.mulVecLin_one, Submodule.map_id]
    · rintro ⟨W₀, ⟨hle0, hdim0, hiso0⟩, rfl⟩
      rw [hker]
      refine ⟨Submodule.comap_mono hle0, ?_, ?_⟩
      · rwa [comap_wedge2_eq_map_inv, finrank_map_wedge2, comap_wedge2_eq_map_inv,
          finrank_map_wedge2]
      · rw [comap_wedge2_eq_map_inv]
        exact isTotallyIsotropic_map_wedge2 W₀ hiso0 U_bar⁻¹

/-- Covariance of `step5Subspaces` under `dualQuad`. -/
theorem step5Subspaces_dualQuad (𝒪 : Type*) [CommRing 𝒪] [IsLocalRing 𝒪]
    (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) :
    step5Subspaces (IsLocalRing.ResidueField 𝒪) (redQuad 𝒪 (dualQuad H)) =
      (fun W : Submodule (IsLocalRing.ResidueField 𝒪) (Fin 6 → IsLocalRing.ResidueField 𝒪) ↦
          W.map (bG (IsLocalRing.ResidueField 𝒪)).mulVecLin) ''
        step5Subspaces (IsLocalRing.ResidueField 𝒪) (redQuad 𝒪 H) := by
  let k := IsLocalRing.ResidueField 𝒪
  let bGk := bG k
  let e : (Fin 6 → k) ≃ₗ[k] (Fin 6 → k) :=
    { toLinearMap := bGk.mulVecLin, invFun := bGk.mulVecLin
      left_inv := fun z ↦ by simp [bGk, Matrix.mulVec_mulVec]
      right_inv := fun z ↦ by simp [bGk, Matrix.mulVec_mulVec] }
  have he_eq (z : Fin 6 → k) : bGk *ᵥ (e z) = z := by simp [e, bGk, Matrix.mulVec_mulVec]
  have hker : kerQuad (redQuad 𝒪 (dualQuad H)) = (kerQuad (redQuad 𝒪 H)).map e.toLinearMap := by
    rw [redQuad_dualQuad, dualQuad_def]
    ext z; simp only [mem_kerQuad_iff, Submodule.mem_map, LinearEquiv.coe_coe,
      QuadraticMap.comp_apply, Matrix.mulVecLin_apply, LinearMap.ext_iff, LinearMap.zero_apply,
      QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, map_add]
    constructor
    · rintro ⟨hz, hp⟩
      refine ⟨bGk *ᵥ z, ⟨hz, fun y ↦ ?_⟩, he_eq z⟩
      have h := hp (bGk *ᵥ y)
      dsimp only [bGk] at h
      rwa [Matrix.mulVec_mulVec, bG_mul_self, Matrix.one_mulVec] at h
    · rintro ⟨w, ⟨hw, hp⟩, rfl⟩
      refine ⟨?_, fun y ↦ ?_⟩
      · have hww : bG (IsLocalRing.ResidueField 𝒪) *ᵥ e w = w := he_eq w
        change (redQuad 𝒪 H) (bG (IsLocalRing.ResidueField 𝒪) *ᵥ e w) = 0
        rwa [hww]
      · have h := hp (bGk *ᵥ y)
        change (redQuad 𝒪 H) (bG k *ᵥ e w + bG k *ᵥ y) - (redQuad 𝒪 H) (bG k *ᵥ e w) -
          (redQuad 𝒪 H) (bG k *ᵥ y) = 0
        rw [show bG k *ᵥ e w = w from he_eq w]
        exact h
  have hiso_iff : QuadraticMap.IsTotallyIsotropic (kleinG k) (kerQuad (redQuad 𝒪 (dualQuad H))) ↔
      QuadraticMap.IsTotallyIsotropic (kleinG k) (kerQuad (redQuad 𝒪 H)) := by
    rw [hker, QuadraticMap.isTotallyIsotropic_iff, QuadraticMap.isTotallyIsotropic_iff]
    constructor
    · intro h w hw
      have h1 := h (e w) ⟨w, hw, rfl⟩
      change (kleinG k).comp bGk.mulVecLin w = 0 at h1
      rwa [kleinG_comp_bG] at h1
    · rintro h _ ⟨w, hw, rfl⟩
      change (kleinG k).comp bGk.mulVecLin w = 0
      rw [kleinG_comp_bG]; exact h w hw
  by_cases h1 : QuadraticMap.IsTotallyIsotropic (kleinG k) (kerQuad (redQuad 𝒪 (dualQuad H)))
  · have h2 := hiso_iff.mp h1
    rw [step5Subspaces_of_isTotallyIsotropic h1, step5Subspaces_of_isTotallyIsotropic h2]
    simp [hker]; rfl
  · have h2 : ¬ QuadraticMap.IsTotallyIsotropic (kleinG k) (kerQuad (redQuad 𝒪 H)) :=
      fun h ↦ h1 (hiso_iff.mpr h)
    rw [step5Subspaces_of_not_isTotallyIsotropic h1, step5Subspaces_of_not_isTotallyIsotropic h2]
    ext W; simp only [Set.mem_image, mem_codimOneIsotropicSet_iff]
    constructor
    · rintro ⟨hle, hdim, hiso⟩
      refine ⟨W.map e.symm.toLinearMap, ⟨?_, ?_, ?_⟩, ?_⟩
      · rw [hker] at hle
        rintro _ ⟨w, hw, rfl⟩
        obtain ⟨y, hy, hyw⟩ := hle hw
        simpa [← hyw] using hy
      · have hWdim : Module.finrank k (W.map e.symm.toLinearMap) = Module.finrank k W :=
          LinearEquiv.finrank_map_eq e.symm W
        have hkerdim : Module.finrank k (kerQuad (redQuad 𝒪 (dualQuad H))) =
            Module.finrank k (kerQuad (redQuad 𝒪 H)) := by
          rw [hker]; exact LinearEquiv.finrank_map_eq e _
        change Module.finrank k (W.map e.symm.toLinearMap) + 1 = _
        rw [hWdim, hdim, hkerdim]
      · rw [QuadraticMap.isTotallyIsotropic_iff]; rintro _ ⟨w, hw, rfl⟩
        change (kleinG k).comp (bG k).mulVecLin w = 0
        rw [kleinG_comp_bG]; exact hiso.apply_eq_zero hw
      · rw [← Submodule.map_comp, show e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id by
          ext z; simp, Submodule.map_id]
    · rintro ⟨W₀, ⟨hle0, hdim0, hiso0⟩, rfl⟩
      rw [hker]
      refine ⟨Submodule.map_mono hle0, ?_, ?_⟩
      · have hWdim : Module.finrank k (W₀.map e.toLinearMap) = Module.finrank k W₀ :=
          LinearEquiv.finrank_map_eq e W₀
        have hkerdim : Module.finrank k ((kerQuad (redQuad 𝒪 H)).map e.toLinearMap) =
            Module.finrank k (kerQuad (redQuad 𝒪 H)) :=
          LinearEquiv.finrank_map_eq e _
        change Module.finrank k (W₀.map e.toLinearMap) + 1 =
          Module.finrank k ((kerQuad (redQuad 𝒪 H)).map e.toLinearMap)
        rw [hWdim, hkerdim]; exact hdim0
      · rw [QuadraticMap.isTotallyIsotropic_iff]; rintro _ ⟨w, hw, rfl⟩
        change (kleinG k).comp (bG k).mulVecLin w = 0
        rw [kleinG_comp_bG]; exact hiso0.apply_eq_zero hw

/-- Step 3 acceptance: `rank Hbar = 2` and some `P ∈ toTrySet` on a `W ∈ step5Subspaces` gives
`0 < valQuad`. -/
def Step3Accepts (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (π : 𝒪) (hπ : π ≠ 0)
    (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) : Prop :=
  rankQuad (redQuad 𝒪 H) = 2 ∧
    ∃ W ∈ step5Subspaces (IsLocalRing.ResidueField 𝒪) (redQuad 𝒪 H),
      ∃ P ∈ toTrySet 𝒪 (K := K) π hπ W,
        0 < valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H) P)

/-- Definitional unfolding of `Step3Accepts`. -/
theorem step3Accepts_def (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (π : 𝒪) (hπ : π ≠ 0)
    (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) :
    Step3Accepts 𝒪 (K := K) π hπ H ↔
      rankQuad (redQuad 𝒪 H) = 2 ∧
        ∃ W ∈ step5Subspaces (IsLocalRing.ResidueField 𝒪) (redQuad 𝒪 H),
          ∃ P ∈ toTrySet 𝒪 (K := K) π hπ W,
            0 < valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H) P) := by rfl

/-- Step-4 linear-factor candidate set in `PGL_4(K)`: valid when `rank Hbar ∈ {1, 2}` and `Hbar`
factors as a product of two linear forms over `k`, collecting `toTrySet` on `orthoG (ker ℓ)` for
each nonzero linear factor `ℓ` of `Hbar`. -/
def step4Candidates (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (π : 𝒪) (hπ : π ≠ 0)
    (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) : Set (Matrix.ProjGenLinGroup (Fin 4) K) :=
  let k := IsLocalRing.ResidueField 𝒪
  {P | (rankQuad (redQuad 𝒪 H) = 1 ∨ rankQuad (redQuad 𝒪 H) = 2) ∧
    ∃ (ℓ m : (Fin 6 → k) →ₗ[k] k), ℓ ≠ 0 ∧
      (∀ z : Fin 6 → k, redQuad 𝒪 H z = ℓ z * m z) ∧
      P ∈ toTrySet 𝒪 (K := K) π hπ (orthoG (LinearMap.ker ℓ))}

/-- Definitional unfolding of `step4Candidates`. -/
theorem step4Candidates_def (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (π : 𝒪) (hπ : π ≠ 0)
    (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) :
    step4Candidates 𝒪 (K := K) π hπ H =
      let k := IsLocalRing.ResidueField 𝒪
      {P | (rankQuad (redQuad 𝒪 H) = 1 ∨ rankQuad (redQuad 𝒪 H) = 2) ∧
        ∃ (ℓ m : (Fin 6 → k) →ₗ[k] k), ℓ ≠ 0 ∧
          (∀ z : Fin 6 → k, redQuad 𝒪 H z = ℓ z * m z) ∧
          P ∈ toTrySet 𝒪 (K := K) π hπ (orthoG (LinearMap.ker ℓ))} := by rfl

/-- Equivalence between `IsToTryTrans` on `orthoG (LinearMap.ker ℓ)` and an integral coordinate
change sending `ker ℓ` to `z_{34} = 0` followed by Operation 2 (`op2Mat`). -/
theorem mem_toTrySet_orthoG_ker_iff (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (π : 𝒪) (hπ : π ≠ 0) {ℓ : (Fin 6 → IsLocalRing.ResidueField 𝒪) →ₗ[IsLocalRing.ResidueField 𝒪]
      IsLocalRing.ResidueField 𝒪} (hℓ : ℓ ≠ 0) (P : Matrix.ProjGenLinGroup (Fin 4) K) :
    P ∈ toTrySet 𝒪 (K := K) π hπ (orthoG (LinearMap.ker ℓ)) ↔
      ∃ (U : GL (Fin 4) 𝒪) (Pgl : GL (Fin 4) K),
        Matrix.ProjGenLinGroup.mk Pgl = P ∧
        Pgl = Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) U * op2Mat 𝒪 π hπ ∧
        (LinearMap.ker ℓ).comap
            (wedge2 (Matrix.GeneralLinearGroup.map (IsLocalRing.residue 𝒪) U).1).mulVecLin =
          spanFin6 {0, 1, 2, 3, 4} := by
  let k := IsLocalRing.ResidueField 𝒪
  have hker_dim : Module.finrank k (LinearMap.ker ℓ) = 5 := by
    obtain ⟨u, hu⟩ : ∃ u, ℓ u ≠ 0 := by by_contra! h; exact hℓ (LinearMap.ext h)
    have hrng : LinearMap.range ℓ = ⊤ := eq_top_iff.mpr fun c _ ↦
      ⟨(c * (ℓ u)⁻¹) • u, by simp [mul_assoc, inv_mul_cancel₀ hu]⟩
    have hrk := LinearMap.finrank_range_add_finrank_ker ℓ
    rw [hrng, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrk
    change 1 + Module.finrank k (LinearMap.ker ℓ) = 6 at hrk
    omega
  have hdim1 : Module.finrank k (orthoG (LinearMap.ker ℓ)) = 1 := by
    have hsum := finrank_orthoG_add (LinearMap.ker ℓ)
    change Module.finrank k (LinearMap.ker ℓ) +
      Module.finrank k (orthoG (LinearMap.ker ℓ)) = 6 at hsum
    omega
  rw [mem_toTrySet_iff]
  constructor
  · rintro ⟨branch, U, Pgl, rfl, htr⟩
    rw [isToTryTrans_def] at htr
    rcases htr.2 with ⟨_, rfl, hcomap⟩ | ⟨hd, _⟩ | ⟨hd, _⟩
    · refine ⟨U, Pgl, rfl, by simpa only [toTryOpMat_op2] using htr.1, ?_⟩
      let U_bar := Matrix.GeneralLinearGroup.map (IsLocalRing.residue 𝒪) U
      have h' := congrArg orthoG hcomap
      rwa [comap_wedge2_eq_map_inv, orthoG_map_wedge2, orthoG_orthoG, ← comap_wedge2_eq_map_inv,
        ← orthoG_span04, orthoG_orthoG] at h'
    · change Module.finrank k (orthoG (LinearMap.ker ℓ)) = 2 at hd; omega
    · change Module.finrank k (orthoG (LinearMap.ker ℓ)) = 3 at hd; omega
  · rintro ⟨U, Pgl, rfl, rfl, hcomap⟩
    refine ⟨.op2, U, _, rfl, ?_⟩
    rw [isToTryTrans_def, toTryOpMat_op2]
    refine ⟨rfl, Or.inl ⟨hdim1, rfl, ?_⟩⟩
    rw [← orthoG_span04, ← hcomap, comap_wedge2_eq_map_inv, ← orthoG_map_wedge2,
      ← comap_wedge2_eq_map_inv]

/-- Step-5 candidate set in `PGL_4(K)`: `⋃ W ∈ step5Subspaces, toTrySet 𝒪 π hπ W` when
`rank Hbar ∈ {2, 3, 4, 5}`. -/
def step5Candidates (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (π : 𝒪) (hπ : π ≠ 0)
    (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) : Set (Matrix.ProjGenLinGroup (Fin 4) K) :=
  {P | (rankQuad (redQuad 𝒪 H) = 2 ∨ rankQuad (redQuad 𝒪 H) = 3 ∨
      rankQuad (redQuad 𝒪 H) = 4 ∨ rankQuad (redQuad 𝒪 H) = 5) ∧
    ∃ W ∈ step5Subspaces (IsLocalRing.ResidueField 𝒪) (redQuad 𝒪 H),
      P ∈ toTrySet 𝒪 (K := K) π hπ W}

/-- Definitional unfolding of `step5Candidates`. -/
theorem step5Candidates_def (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (π : 𝒪) (hπ : π ≠ 0)
    (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) :
    step5Candidates 𝒪 (K := K) π hπ H =
      {P | (rankQuad (redQuad 𝒪 H) = 2 ∨ rankQuad (redQuad 𝒪 H) = 3 ∨
          rankQuad (redQuad 𝒪 H) = 4 ∨ rankQuad (redQuad 𝒪 H) = 5) ∧
        ∃ W ∈ step5Subspaces (IsLocalRing.ResidueField 𝒪) (redQuad 𝒪 H),
          P ∈ toTrySet 𝒪 (K := K) π hπ W} := by rfl

/-- Set of linear-factor hyperplanes `ker ℓ` appearing in Step 4 for a quadratic form `Q`. -/
def step4Hyperplanes (k : Type*) [Field k] (Q : QuadraticForm k (Fin 6 → k)) :
    Set (Submodule k (Fin 6 → k)) :=
  {W | ∃ ℓ m : (Fin 6 → k) →ₗ[k] k,
    ℓ ≠ 0 ∧ (∀ z, Q z = ℓ z * m z) ∧ W = LinearMap.ker ℓ}

/-- Definitional unfolding of `step4Hyperplanes`. -/
theorem step4Hyperplanes_def (k : Type*) [Field k] (Q : QuadraticForm k (Fin 6 → k)) :
    step4Hyperplanes k Q =
      {W | ∃ ℓ m : (Fin 6 → k) →ₗ[k] k,
        ℓ ≠ 0 ∧ (∀ z, Q z = ℓ z * m z) ∧ W = LinearMap.ker ℓ} := by rfl

private theorem finrank_ker_linearForm {k : Type*} [Field k] {ℓ : (Fin 6 → k) →ₗ[k] k}
    (hℓ : ℓ ≠ 0) : Module.finrank k (LinearMap.ker ℓ) = 5 := by
  obtain ⟨u, hu⟩ : ∃ u, ℓ u ≠ 0 := by by_contra! h; exact hℓ (LinearMap.ext h)
  have hrng : LinearMap.range ℓ = ⊤ := eq_top_iff.mpr fun c _ ↦
    ⟨(c * (ℓ u)⁻¹) • u, by simp [mul_assoc, inv_mul_cancel₀ hu]⟩
  have hrk := LinearMap.finrank_range_add_finrank_ker ℓ
  rw [hrng, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrk
  change 1 + Module.finrank k (LinearMap.ker ℓ) = 6 at hrk
  omega

/-- Remark 3.4(ii): when `Q ≠ 0`, `step4Hyperplanes k Q` has at most `2` subspaces. -/
theorem ncard_step4Hyperplanes_le_two {k : Type*} [Field k] {Q : QuadraticForm k (Fin 6 → k)}
    (hQ : Q ≠ 0) : (step4Hyperplanes k Q).Finite ∧ (step4Hyperplanes k Q).ncard ≤ 2 := by
  by_cases hne : (step4Hyperplanes k Q).Nonempty
  · obtain ⟨W₀, ℓ₀, m₀, hℓ₀, hfac₀, rfl⟩ := hne
    have hm₀ : m₀ ≠ 0 := fun hm ↦ hQ <| QuadraticMap.ext fun z ↦ by
      rw [hfac₀ z, hm, LinearMap.zero_apply, mul_zero]; rfl
    have hsub : step4Hyperplanes k Q ⊆ {LinearMap.ker ℓ₀, LinearMap.ker m₀} := by
      rintro W ⟨ℓ, m, hℓ, hfac, rfl⟩
      have hiso : QuadraticMap.IsTotallyIsotropic Q (LinearMap.ker ℓ) := by
        rw [QuadraticMap.isTotallyIsotropic_iff]; intro z hz
        rw [hfac z, LinearMap.mem_ker.mp hz, zero_mul]
      have hsub_or : LinearMap.ker ℓ ≤ LinearMap.ker ℓ₀ ∨
          LinearMap.ker ℓ ≤ LinearMap.ker m₀ :=
        le_ker_or_le_ker_of_forall_eq_mul Q ℓ₀ m₀ hfac₀ (LinearMap.ker ℓ) hiso
      have hdim_ℓ := finrank_ker_linearForm hℓ
      rcases hsub_or with hle | hle
      · left; exact Submodule.eq_of_le_of_finrank_eq hle
          (hdim_ℓ.trans (finrank_ker_linearForm hℓ₀).symm)
      · right; exact Submodule.eq_of_le_of_finrank_eq hle
          (hdim_ℓ.trans (finrank_ker_linearForm hm₀).symm)
    have hfin : ({LinearMap.ker ℓ₀, LinearMap.ker m₀} : Set (Submodule k (Fin 6 → k))).Finite :=
      (Set.finite_singleton _).insert _
    refine ⟨hfin.subset hsub, (Set.ncard_le_ncard hsub hfin).trans ?_⟩
    exact (Set.ncard_insert_le _ _).trans (by simp)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne]; exact ⟨Set.finite_empty, by simp⟩

/-- Decomposition of `step4Candidates` as a union over `step4Hyperplanes` when
`rankQuad (redQuad 𝒪 H) ∈ {1, 2}`. -/
theorem step4Candidates_eq_biUnion (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (π : 𝒪) (hπ : π ≠ 0) (H : QuadraticForm 𝒪 (Fin 6 → 𝒪))
    (hrk : rankQuad (redQuad 𝒪 H) = 1 ∨ rankQuad (redQuad 𝒪 H) = 2) :
    step4Candidates 𝒪 (K := K) π hπ H =
      ⋃ W ∈ step4Hyperplanes (IsLocalRing.ResidueField 𝒪) (redQuad 𝒪 H),
        toTrySet 𝒪 (K := K) π hπ (orthoG W) := by
  ext P
  simp only [step4Candidates_def, Set.mem_ofPred_eq, Set.mem_iUnion, step4Hyperplanes_def,
    exists_prop]
  constructor
  · rintro ⟨_, ℓ, m, hℓ, hfac, hP⟩
    exact ⟨LinearMap.ker ℓ, ⟨ℓ, m, hℓ, hfac, rfl⟩, hP⟩
  · rintro ⟨W, ⟨ℓ, m, hℓ, hfac, rfl⟩, hP⟩
    exact ⟨hrk, ℓ, m, hℓ, hfac, hP⟩

private theorem exists_coset_reps_toTrySet_dim1 (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    {π : 𝒪} (hπ : Irreducible π)
    (W : Submodule (IsLocalRing.ResidueField 𝒪) (Fin 6 → IsLocalRing.ResidueField 𝒪))
    (h1 : Module.finrank (IsLocalRing.ResidueField 𝒪) W = 1) :
    ∃ s : Finset (Matrix.ProjGenLinGroup (Fin 4) K), s.card ≤ 1 ∧
      ∀ P ∈ toTrySet 𝒪 (K := K) π hπ.ne_zero W,
        ∃ P₀ ∈ s, ∃ Q : GL (Fin 4) 𝒪,
          P = P₀ * Matrix.ProjGenLinGroup.mk
            (Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) Q) := by
  by_cases hne : (toTrySet 𝒪 (K := K) π hπ.ne_zero W).Nonempty
  · obtain ⟨P₀, hP₀⟩ := hne
    rw [mem_toTrySet_iff] at hP₀
    obtain ⟨b₀, U₀, Pgl₀, rfl, htr₀⟩ := hP₀
    have hb0 : b₀ = .op2 := by
      rw [isToTryTrans_def] at htr₀
      rcases htr₀.2 with ⟨_, hb, _⟩ | ⟨hd, _⟩ | ⟨hd, _⟩
      · exact hb
      · omega
      · omega
    subst hb0
    refine ⟨{Matrix.ProjGenLinGroup.mk Pgl₀}, by simp, fun P hP ↦ ?_⟩
    rw [mem_toTrySet_iff] at hP
    obtain ⟨b, U, Pgl, rfl, htr⟩ := hP
    have hb : b = .op2 := by
      rw [isToTryTrans_def] at htr
      rcases htr.2 with ⟨_, hb, _⟩ | ⟨hd, _⟩ | ⟨hd, _⟩
      · exact hb
      · omega
      · omega
    subst hb
    obtain ⟨Q, hQ⟩ := isToTryTrans_right_coset_unique 𝒪 hπ htr₀ htr
    exact ⟨Matrix.ProjGenLinGroup.mk Pgl₀, by simp, Q, by
      rw [hQ, map_mul Matrix.ProjGenLinGroup.mk]⟩
  · exact ⟨∅, by simp, fun P hP ↦ False.elim (hne ⟨P, hP⟩)⟩

private theorem exists_coset_reps_toTrySet (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    {π : 𝒪} (hπ : Irreducible π)
    (W : Submodule (IsLocalRing.ResidueField 𝒪) (Fin 6 → IsLocalRing.ResidueField 𝒪)) :
    ∃ s : Finset (Matrix.ProjGenLinGroup (Fin 4) K), s.card ≤ 2 ∧
      ∀ P ∈ toTrySet 𝒪 (K := K) π hπ.ne_zero W,
        ∃ P₀ ∈ s, ∃ Q : GL (Fin 4) 𝒪,
          P = P₀ * Matrix.ProjGenLinGroup.mk
            (Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) Q) := by
  let S := toTrySet 𝒪 (K := K) π hπ.ne_zero W
  have pickBranch (b : ToTryBranch) :
      ∃ s : Finset (Matrix.ProjGenLinGroup (Fin 4) K), s.card ≤ 1 ∧
        ∀ U Pgl, IsToTryTrans 𝒪 (K := K) π hπ.ne_zero W b U Pgl →
          ∃ P₀ ∈ s, ∃ Q : GL (Fin 4) 𝒪,
            Matrix.ProjGenLinGroup.mk Pgl = P₀ * Matrix.ProjGenLinGroup.mk
              (Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) Q) := by
    by_cases h : ∃ U Pgl, IsToTryTrans 𝒪 (K := K) π hπ.ne_zero W b U Pgl
    · obtain ⟨U₀, Pgl₀, htr₀⟩ := h
      refine ⟨{Matrix.ProjGenLinGroup.mk Pgl₀}, by simp, fun U Pgl htr ↦ ?_⟩
      obtain ⟨Q, hQ⟩ := isToTryTrans_right_coset_unique 𝒪 hπ htr₀ htr
      exact ⟨Matrix.ProjGenLinGroup.mk Pgl₀, by simp, Q, by
        rw [hQ, map_mul Matrix.ProjGenLinGroup.mk]⟩
    · refine ⟨∅, by simp, fun U Pgl htr ↦ False.elim (h ⟨U, Pgl, htr⟩)⟩
  obtain ⟨s1, hs1, hrep1⟩ := pickBranch .op1
  obtain ⟨s3, hs3, hrep3⟩ := pickBranch .op3
  by_cases hdim1 : Module.finrank (IsLocalRing.ResidueField 𝒪) W = 1
  · obtain ⟨s, hs, hrep⟩ := exists_coset_reps_toTrySet_dim1 𝒪 (K := K) hπ W hdim1
    exact ⟨s, hs.trans (by omega), hrep⟩
  · classical
    refine ⟨s1 ∪ s3, (Finset.card_union_le s1 s3).trans (by omega), fun P hP ↦ ?_⟩
    rw [mem_toTrySet_iff] at hP
    obtain ⟨b, U, Pgl, rfl, htr⟩ := hP
    have h13 : b = .op1 ∨ b = .op3 := by
      rw [isToTryTrans_def] at htr
      rcases htr.2 with ⟨hd, _⟩ | ⟨_, hbr, _⟩ | ⟨_, hbr⟩
      · exact False.elim (hdim1 hd)
      · exact hbr
      · rcases hbr with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact Or.inl rfl; exact Or.inr rfl]
    rcases h13 with rfl | rfl
    · obtain ⟨P₀, hP₀, Q, hQ⟩ := hrep1 U Pgl htr
      exact ⟨P₀, Finset.mem_union_left _ hP₀, Q, hQ⟩
    · obtain ⟨P₀, hP₀, Q, hQ⟩ := hrep3 U Pgl htr
      exact ⟨P₀, Finset.mem_union_right _ hP₀, Q, hQ⟩

/-- Remark 3.4(ii): `step4Candidates` is covered by at most `2` right `GL_4(𝒪)`-cosets. -/
theorem exists_coset_reps_step4Candidates (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    {π : 𝒪} (hπ : Irreducible π) (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) :
    ∃ s : Finset (Matrix.ProjGenLinGroup (Fin 4) K), s.card ≤ 2 ∧
      ∀ P ∈ step4Candidates 𝒪 (K := K) π hπ.ne_zero H,
        ∃ P₀ ∈ s, ∃ Q : GL (Fin 4) 𝒪,
          P = P₀ * Matrix.ProjGenLinGroup.mk
            (Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) Q) := by
  by_cases hrk : rankQuad (redQuad 𝒪 H) = 1 ∨ rankQuad (redQuad 𝒪 H) = 2
  · have hQ : redQuad 𝒪 H ≠ 0 := fun h0 ↦ by
      have : rankQuad (redQuad 𝒪 H) = 0 := by
        rw [h0]; exact (rankQuad_eq_zero_iff_eq_zero _).mpr rfl
      omega
    obtain ⟨hfin, hcard⟩ := ncard_step4Hyperplanes_le_two hQ
    let fset : Finset
        (Submodule (IsLocalRing.ResidueField 𝒪) (Fin 6 → IsLocalRing.ResidueField 𝒪)) :=
      hfin.toFinset
    have hfcard : fset.card ≤ 2 := by
      rwa [← Set.ncard_coe_finset fset, Set.Finite.coe_toFinset hfin]
    have hrep (W : fset) :
        ∃ s : Finset (Matrix.ProjGenLinGroup (Fin 4) K), s.card ≤ 1 ∧
          ∀ P ∈ toTrySet 𝒪 (K := K) π hπ.ne_zero (orthoG W.1),
            ∃ P₀ ∈ s, ∃ Q : GL (Fin 4) 𝒪,
              P = P₀ * Matrix.ProjGenLinGroup.mk
                (Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) Q) := by
      have hWmem : W.1 ∈ step4Hyperplanes (IsLocalRing.ResidueField 𝒪) (redQuad 𝒪 H) :=
        hfin.mem_toFinset.mp W.2
      obtain ⟨ℓ, _, hℓ, _, hWeq⟩ := hWmem
      have hdim1 : Module.finrank (IsLocalRing.ResidueField 𝒪) (orthoG W.1) = 1 := by
        rw [hWeq]
        have := finrank_orthoG_add (LinearMap.ker ℓ)
        have := finrank_ker_linearForm hℓ
        omega
      exact exists_coset_reps_toTrySet_dim1 𝒪 (K := K) hπ _ hdim1
    choose reps hcard_reps hmem_reps using hrep
    classical
    refine ⟨fset.attach.biUnion reps, ?_, ?_⟩
    · refine (Finset.card_biUnion_le).trans ?_
      calc
        ∑ W ∈ fset.attach, (reps W).card
            ≤ ∑ _ ∈ fset.attach, 1 := Finset.sum_le_sum fun W _ ↦ hcard_reps W
        _ = fset.card := by simp
        _ ≤ 2 := hfcard
    · intro P hP
      rw [step4Candidates_eq_biUnion 𝒪 π hπ.ne_zero H hrk, Set.mem_iUnion₂] at hP
      obtain ⟨W, hW, hPW⟩ := hP
      have hWf : W ∈ fset := hfin.mem_toFinset.mpr hW
      obtain ⟨P₀, hP₀, Q, hQ⟩ := hmem_reps ⟨W, hWf⟩ P hPW
      exact ⟨P₀, Finset.mem_biUnion.mpr ⟨⟨W, hWf⟩, Finset.mem_attach _ _, hP₀⟩, Q, hQ⟩
  · refine ⟨∅, by simp, fun P hP ↦ False.elim (hrk hP.1)⟩

/-- Remark 3.4(i): `step5Candidates` is covered by at most `4` right `GL_4(𝒪)`-cosets. -/
theorem exists_coset_reps_step5Candidates (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    {π : 𝒪} (hπ : Irreducible π) (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) :
    ∃ s : Finset (Matrix.ProjGenLinGroup (Fin 4) K), s.card ≤ 4 ∧
      ∀ P ∈ step5Candidates 𝒪 (K := K) π hπ.ne_zero H,
        ∃ P₀ ∈ s, ∃ Q : GL (Fin 4) 𝒪,
          P = P₀ * Matrix.ProjGenLinGroup.mk
            (Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) Q) := by
  obtain ⟨hfin, hcard⟩ := ncard_step5Subspaces_le_two (redQuad 𝒪 H)
  let fset := hfin.toFinset
  have hfcard : fset.card ≤ 2 := by
    rwa [← Set.ncard_coe_finset fset, Set.Finite.coe_toFinset hfin]
  choose reps hcard_reps hmem_reps using
    fun W : fset ↦ exists_coset_reps_toTrySet 𝒪 (K := K) hπ W.1
  classical
  refine ⟨fset.attach.biUnion reps, ?_, ?_⟩
  · refine (Finset.card_biUnion_le).trans ?_
    calc
      ∑ W ∈ fset.attach, (reps W).card
          ≤ ∑ _ ∈ fset.attach, 2 := Finset.sum_le_sum fun W _ ↦ hcard_reps W
      _ = fset.card * 2 := by simp
      _ ≤ 4 := by omega
  · intro P hP
    obtain ⟨_, W, hW, hPW⟩ := hP
    have hWf : W ∈ fset := hfin.mem_toFinset.mpr hW
    obtain ⟨P₀, hP₀, Q, hQ⟩ := hmem_reps ⟨W, hWf⟩ P hPW
    exact ⟨P₀, Finset.mem_biUnion.mpr ⟨⟨W, hWf⟩, Finset.mem_attach _ _, hP₀⟩, Q, hQ⟩

end Steps345

end Papers.arxiv_2309_06220
