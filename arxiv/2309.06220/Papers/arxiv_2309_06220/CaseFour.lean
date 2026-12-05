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

public import Papers.arxiv_2309_06220.CasesOneToThree

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Section 5 Completeness: Case 4

Proof of `MainAlgIter` for minimal Case 4 (`c = 3`, `w = (0, 1, 1, 2)`, `col = 2`) of Fisher–Liu
(`arXiv:2309.06220`, Section 5, `\label{sec:proof}`), proved under standard Lean axioms in
`namespace Papers.«arxiv-2309.06220»`.

## Source correspondence

`main.tex` (`arXiv:2309.06220`), Section 5 (`\label{sec:proof}`,
Case 4, lines 815–854). Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2309_06220

open scoped Matrix

/-! ### 1. Kernel Containment, Formulae, and `(1, 2, 1)` Block-Diagonal Normalization -/

section Case4Helpers

/-- If `Q z = ℓ z * m z` and `Q ≠ 0`, then `kerQuad Q ≤ ker ℓ`. -/
theorem kerQuad_le_ker_of_eq_mul {k : Type*} [Field k] (Q : QuadraticForm k (Fin 6 → k))
    (hQ : Q ≠ 0) {ℓ m : (Fin 6 → k) →ₗ[k] k} (hfac : ∀ z, Q z = ℓ z * m z) :
    kerQuad Q ≤ LinearMap.ker ℓ := fun z hz ↦ by
  rw [LinearMap.mem_ker]
  have hQ0 : Q z = 0 := ((mem_kerQuad_iff Q z).mp hz).1
  have hpol : ∀ y, QuadraticMap.polar Q z y = 0 := fun y ↦ by
    rw [← QuadraticMap.polarBilin_apply_apply, ((mem_kerQuad_iff Q z).mp hz).2]; rfl
  by_contra hℓz
  have hmz : m z = 0 := (mul_eq_zero.mp ((hfac z).symm.trans hQ0)).resolve_left hℓz
  have hm0 : m = 0 := LinearMap.ext fun y ↦ by
    have hp := hpol y
    have hexp : QuadraticMap.polar Q z y = ℓ z * m y + ℓ y * m z := by
      simp only [QuadraticMap.polar, hfac, map_add]; ring
    rw [hexp, hmz, mul_zero, add_zero] at hp
    exact (mul_eq_zero.mp hp).resolve_left hℓz
  exact hQ (QuadraticMap.ext fun y ↦ by simp [hfac y, hm0])

private theorem case4_spanFin6_01_le_kerQuad {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    {H : QuadraticForm 𝒪 (Fin 6 → 𝒪)} (hH : CaseTableHyp 𝒪 (K := K) 3 H) :
    spanFin6 {0, 1} ≤ kerQuad (redQuad 𝒪 H) := by
  refine spanFin6_le_kerQuad_of_coeffUpper (redQuad 𝒪 H) {0, 1} fun i hi j ↦ ?_
  refine coeffUpper_redQuad_eq_zero_of_caseTableHyp hH ?_
  fin_cases i <;> fin_cases j <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hi <;>
    first | exact absurd hi (by decide) | decide

private theorem case4_coeffUpper_lt2_zero {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    {H : QuadraticForm 𝒪 (Fin 6 → 𝒪)} (hH : CaseTableHyp 𝒪 (K := K) 3 H) :
    coeffUpper (redQuad 𝒪 H) 2 2 = 0 ∧ coeffUpper (redQuad 𝒪 H) 2 3 = 0 ∧
      coeffUpper (redQuad 𝒪 H) 3 3 = 0 :=
  ⟨coeffUpper_redQuad_eq_zero_of_caseTableHyp hH (by decide),
   coeffUpper_redQuad_eq_zero_of_caseTableHyp hH (by decide),
   coeffUpper_redQuad_eq_zero_of_caseTableHyp hH (by decide)⟩

private theorem case4_redQuad_formula {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    {H : QuadraticForm 𝒪 (Fin 6 → 𝒪)} (hH : CaseTableHyp 𝒪 (K := K) 3 H)
    (z : Fin 6 → IsLocalRing.ResidueField 𝒪) :
    redQuad 𝒪 H z =
      coeffUpper (redQuad 𝒪 H) 2 4 * z 2 * z 4 +
      coeffUpper (redQuad 𝒪 H) 2 5 * z 2 * z 5 +
      coeffUpper (redQuad 𝒪 H) 3 4 * z 3 * z 4 +
      coeffUpper (redQuad 𝒪 H) 3 5 * z 3 * z 5 +
      coeffUpper (redQuad 𝒪 H) 4 4 * z 4 ^ 2 +
      coeffUpper (redQuad 𝒪 H) 4 5 * z 4 * z 5 +
      coeffUpper (redQuad 𝒪 H) 5 5 * z 5 ^ 2 := by
  have hz (i j : Fin 6) (hi : i < 2) : coeffUpper (redQuad 𝒪 H) i j = 0 := by
    refine coeffUpper_redQuad_eq_zero_of_caseTableHyp hH ?_
    fin_cases i <;> fin_cases j <;> simp only [Fin.isValue] at hi <;>
      first | exact absurd hi (by decide) | decide
  obtain ⟨h22, h23, h33⟩ := case4_coeffUpper_lt2_zero hH
  rw [quad_apply_eq_sum_coeffUpper, Fin.sum_univ_six]
  have s0 : Finset.Ici (0 : Fin 6) = {0, 1, 2, 3, 4, 5} := by decide
  have s1 : Finset.Ici (1 : Fin 6) = {1, 2, 3, 4, 5} := by decide
  have s2 : Finset.Ici (2 : Fin 6) = {2, 3, 4, 5} := by decide
  have s3 : Finset.Ici (3 : Fin 6) = {3, 4, 5} := by decide
  have s4 : Finset.Ici (4 : Fin 6) = {4, 5} := by decide
  have s5 : Finset.Ici (5 : Fin 6) = {5} := by decide
  rw [s0, s1, s2, s3, s4, s5]
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self,
    not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, hz 0 _ (by decide),
    hz 1 _ (by decide), h22, h23, h33, zero_mul, zero_add, add_zero]
  ring

private theorem case4_polar_formula {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    {H : QuadraticForm 𝒪 (Fin 6 → 𝒪)} (hH : CaseTableHyp 𝒪 (K := K) 3 H)
    (z w : Fin 6 → IsLocalRing.ResidueField 𝒪) :
    QuadraticMap.polar (redQuad 𝒪 H) z w =
      coeffUpper (redQuad 𝒪 H) 2 4 * (z 2 * w 4 + z 4 * w 2) +
      coeffUpper (redQuad 𝒪 H) 2 5 * (z 2 * w 5 + z 5 * w 2) +
      coeffUpper (redQuad 𝒪 H) 3 4 * (z 3 * w 4 + z 4 * w 3) +
      coeffUpper (redQuad 𝒪 H) 3 5 * (z 3 * w 5 + z 5 * w 3) +
      2 * coeffUpper (redQuad 𝒪 H) 4 4 * z 4 * w 4 +
      coeffUpper (redQuad 𝒪 H) 4 5 * (z 4 * w 5 + z 5 * w 4) +
      2 * coeffUpper (redQuad 𝒪 H) 5 5 * z 5 * w 5 := by
  simp only [QuadraticMap.polar, case4_redQuad_formula hH, Pi.add_apply]; ring

private theorem case4_exists_blockDiag121_vanish_col4 {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (π : 𝒪) (hπ : Irreducible π) {H : QuadraticForm 𝒪 (Fin 6 → 𝒪)}
    (hH : CaseTableHyp 𝒪 (K := K) 3 H) (hr : rankQuad (redQuad 𝒪 H) ≤ 3) :
    ∃ B : GL (Fin 4) 𝒪,
      CaseTableHyp 𝒪 (K := K) 3 (quadGLOAct H B) ∧
      coeffUpper (redQuad 𝒪 (quadGLOAct H B)) 2 4 = 0 ∧
      coeffUpper (redQuad 𝒪 (quadGLOAct H B)) 3 4 = 0 := by
  let k := IsLocalRing.ResidueField 𝒪
  let Q := redQuad 𝒪 H
  let c24 := coeffUpper Q 2 4
  let c25 := coeffUpper Q 2 5
  let c34 := coeffUpper Q 3 4
  let c35 := coeffUpper Q 3 5
  have hdet0 : c24 * c35 - c25 * c34 = 0 := by
    have hdim_ker : 3 ≤ Module.finrank k (kerQuad Q) := by
      have := finrank_kerQuad_add_rankQuad_eq_six Q
      change Module.finrank k (kerQuad Q) + rankQuad (redQuad 𝒪 H) = 6 at this
      omega
    obtain ⟨z, hz_ker, hz_nmem⟩ := IsConcreteLE.not_le_iff_exists.mp (fun hle : kerQuad Q ≤
        spanFin6 {0, 1} ↦ by
      have hsub := Submodule.finrank_mono hle
      have hcard := finrank_spanFin6 (k := k) {0, 1}
      have h2 : ({0, 1} : Finset (Fin 6)).card = 2 := by decide
      change Module.finrank k (kerQuad Q) ≤ Module.finrank k (spanFin6 {0, 1}) at hsub
      rw [hcard, h2] at hsub; omega)
    have hpol (j : Fin 6) : QuadraticMap.polar Q z (Pi.single j 1) = 0 := by
      rw [← QuadraticMap.polarBilin_apply_apply, ((mem_kerQuad_iff Q z).mp hz_ker).2]; rfl
    have p2 := hpol 2; have p3 := hpol 3; have p4 := hpol 4; have p5 := hpol 5
    rw [case4_polar_formula hH] at p2 p3 p4 p5
    simp only [Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero,
      add_zero, zero_add] at p2 p3 p4 p5
    by_contra hne
    have hz4 : z 4 = 0 := by
      have h1 : (c24 * c35 - c25 * c34) * z 4 = c35 * (c24 * z 4 + c25 * z 5) -
          c25 * (c34 * z 4 + c35 * z 5) := by ring
      rw [show c24 * z 4 + c25 * z 5 = 0 from p2, show c34 * z 4 + c35 * z 5 = 0 from p3] at h1
      simp only [mul_zero, sub_zero] at h1
      exact (mul_eq_zero.mp h1).resolve_left hne
    have hz5 : z 5 = 0 := by
      have h1 : (c24 * c35 - c25 * c34) * z 5 = c24 * (c34 * z 4 + c35 * z 5) -
          c34 * (c24 * z 4 + c25 * z 5) := by ring
      rw [show c24 * z 4 + c25 * z 5 = 0 from p2, show c34 * z 4 + c35 * z 5 = 0 from p3] at h1
      simp only [mul_zero, sub_zero] at h1
      exact (mul_eq_zero.mp h1).resolve_left hne
    rw [hz4, hz5] at p4 p5
    simp only [mul_zero, add_zero] at p4 p5
    have hz2 : z 2 = 0 := by
      have h1 : (c24 * c35 - c25 * c34) * z 2 = c35 * (c24 * z 2 + c34 * z 3) -
          c34 * (c25 * z 2 + c35 * z 3) := by ring
      rw [show c24 * z 2 + c34 * z 3 = 0 from p4, show c25 * z 2 + c35 * z 3 = 0 from p5] at h1
      simp only [mul_zero, sub_zero] at h1
      exact (mul_eq_zero.mp h1).resolve_left hne
    have hz3 : z 3 = 0 := by
      have h1 : (c24 * c35 - c25 * c34) * z 3 = c24 * (c25 * z 2 + c35 * z 3) -
          c25 * (c24 * z 2 + c34 * z 3) := by ring
      rw [show c24 * z 2 + c34 * z 3 = 0 from p4, show c25 * z 2 + c35 * z 3 = 0 from p5] at h1
      simp only [mul_zero, sub_zero] at h1
      exact (mul_eq_zero.mp h1).resolve_left hne
    exact hz_nmem ((mem_spanFin6_iff _ _).mpr fun i hi ↦ by
      fin_cases i <;> simp at hi <;> assumption)
  have hexM : ∃ M : Matrix (Fin 2) (Fin 2) k, M.det ≠ 0 ∧
      c24 * M 0 0 + c25 * M 1 0 = 0 ∧ c34 * M 0 0 + c35 * M 1 0 = 0 := by
    by_cases h2 : c24 ≠ 0 ∨ c25 ≠ 0
    · have hne : -c25 ≠ 0 ∨ c24 ≠ 0 := by
        rcases h2 with h | h
        · exact Or.inr h
        · exact Or.inl (neg_ne_zero.mpr h)
      obtain ⟨M, hdet, hc0, hc1⟩ := exists_det_ne_zero_col0 hne
      refine ⟨M, hdet, ?_, ?_⟩
      · rw [hc0, hc1]; ring
      · rw [hc0, hc1]; linear_combination hdet0
    · push Not at h2
      by_cases h3 : c34 ≠ 0 ∨ c35 ≠ 0
      · have hne : -c35 ≠ 0 ∨ c34 ≠ 0 := by
          rcases h3 with h | h
          · exact Or.inr h
          · exact Or.inl (neg_ne_zero.mpr h)
        obtain ⟨M, hdet, hc0, hc1⟩ := exists_det_ne_zero_col0 hne
        refine ⟨M, hdet, ?_, ?_⟩
        · rw [h2.1, h2.2]; ring
        · rw [hc0, hc1]; ring
      · push Not at h3
        exact ⟨1, by simp, by simp [h2.1, h2.2], by simp [h3.1, h3.2]⟩
  obtain ⟨M, hMdet, hM2, hM3⟩ := hexM
  obtain ⟨A, hA⟩ := liftGL2 M hMdet
  let B := blockDiag121GL 1 A 1
  have hB : CaseTableHyp 𝒪 (K := K) 3 (quadGLOAct H B) :=
    caseTableHyp_blockDiag121GL 𝒪 hπ H 1 A 1 rfl hH
  have hB_bar : Matrix.GeneralLinearGroup.map (IsLocalRing.residue 𝒪) B =
      blockDiag121GL 1 (Matrix.GeneralLinearGroup.mk'' M (isUnit_iff_ne_zero.mpr hMdet)) 1 := by
    simp [B, hA]
  have hQ' (z : Fin 6 → k) :
      redQuad 𝒪 (quadGLOAct H B) z =
        ((blockDiag121GL 1 (Matrix.GeneralLinearGroup.mk'' M
          (isUnit_iff_ne_zero.mpr hMdet)) 1).det⁻¹ : kˣ).1 *
          Q (wedge2 (blockDiag121GL 1 (Matrix.GeneralLinearGroup.mk'' M
            (isUnit_iff_ne_zero.mpr hMdet)) 1).1 *ᵥ z) := by
    rw [redQuad_quadGLOAct, quadGLOAct_apply, hB_bar]
  have hwedge (i : Fin 6) :
      wedge2 (blockDiag121GL 1 (Matrix.GeneralLinearGroup.mk'' M
        (isUnit_iff_ne_zero.mpr hMdet)) 1).1 *ᵥ Pi.single i 1 =
      match i with
      | 0 => M 0 0 • Pi.single 0 1 + M 1 0 • Pi.single 1 1
      | 1 => M 0 1 • Pi.single 0 1 + M 1 1 • Pi.single 1 1
      | 2 => M.det • Pi.single 2 1
      | 3 => Pi.single 3 1
      | 4 => M 0 0 • Pi.single 4 1 + M 1 0 • Pi.single 5 1
      | 5 => M 0 1 • Pi.single 4 1 + M 1 1 • Pi.single 5 1 := by
    fin_cases i <;> ext p <;> rw [Matrix.mulVec, dotProduct, Fin.sum_univ_six] <;>
      fin_cases p <;> simp [wedge2_apply, Matrix.det_fin_two]
  have hc_calc (a : Fin 6) (ha : a = 2 ∨ a = 3) :
      coeffUpper (redQuad 𝒪 (quadGLOAct H B)) a 4 = 0 := by
    have hne : a ≠ 4 := by rcases ha with rfl | rfl <;> decide
    rw [coeffUpper_of_ne _ hne, QuadraticMap.polar]
    simp only [hQ']
    rw [Matrix.mulVec_add]
    let W := wedge2 (blockDiag121GL 1 (Matrix.GeneralLinearGroup.mk'' M
      (isUnit_iff_ne_zero.mpr hMdet)) 1).1
    have hpol' : Q (W *ᵥ Pi.single a 1 + W *ᵥ Pi.single 4 1) -
        Q (W *ᵥ Pi.single a 1) - Q (W *ᵥ Pi.single 4 1) =
        QuadraticMap.polar Q (W *ᵥ Pi.single a 1) (W *ᵥ Pi.single 4 1) := rfl
    rw [← mul_sub, ← mul_sub]
    dsimp only [W] at hpol'
    rw [hpol', hwedge 4, case4_polar_formula hH]
    rcases ha with rfl | rfl
    · rw [hwedge 2]
      simp only [Pi.smul_apply, Pi.add_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq,
        ↓reduceIte, mul_one, mul_zero, add_zero, zero_add, smul_eq_mul]
      linear_combination ((blockDiag121GL 1 (Matrix.GeneralLinearGroup.mk'' M
        (isUnit_iff_ne_zero.mpr hMdet)) 1).det⁻¹ : kˣ).1 * M.det * hM2
    · rw [hwedge 3]
      simp only [Pi.smul_apply, Pi.add_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq,
        ↓reduceIte, mul_one, mul_zero, add_zero, zero_add, smul_eq_mul]
      linear_combination ((blockDiag121GL 1 (Matrix.GeneralLinearGroup.mk'' M
        (isUnit_iff_ne_zero.mpr hMdet)) 1).det⁻¹ : kˣ).1 * hM3
  exact ⟨B, hB, hc_calc 2 (Or.inl rfl), hc_calc 3 (Or.inr rfl)⟩

end Case4Helpers

/-! ### 2. Step-4 and Step-5 Transition Closures for Case 4 -/

section Case4Transitions

private theorem case4_op1_shift_mainAlgIter {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (π : 𝒪) (hπ : Irreducible π)
    (ih : ∀ col' < 2, ∀ c' : Fin 8, (caseColumn c' : ℕ) = col' →
      ∀ H₀ : QuadraticForm 𝒪 (Fin 6 → 𝒪),
        CaseTableHyp 𝒪 (K := K) c' H₀ → NotEarlierCase 𝒪 (K := K) c' H₀ →
        MainAlgIter 𝒪 (K := K) π hπ col' H₀)
    {H : QuadraticForm 𝒪 (Fin 6 → 𝒪)} (hH : CaseTableHyp 𝒪 (K := K) 3 H)
    (h1 : 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H)
      (Matrix.ProjGenLinGroup.mk (op1Mat 𝒪 π hπ.ne_zero)))) :
    MainAlgIter 𝒪 (K := K) π hπ 1 (liftIntegralAct 𝒪 H
      (Matrix.ProjGenLinGroup.mk (op1Mat 𝒪 π hπ.ne_zero)) h1) := by
  have h1d : 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H)
      (Matrix.ProjGenLinGroup.mk (diagPi 𝒪 π hπ.ne_zero op1Weight))) := by
    rwa [← op1Mat_def]
  have heq : liftIntegralAct 𝒪 H (Matrix.ProjGenLinGroup.mk (op1Mat 𝒪 π hπ.ne_zero)) h1 =
      liftIntegralAct 𝒪 H (Matrix.ProjGenLinGroup.mk (diagPi 𝒪 π hπ.ne_zero op1Weight)) h1d := by
    rw [liftIntegralAct_eq_iff, mapQuad_algebraMap_liftIntegralAct, op1Mat_def]
  rw [heq]
  obtain ⟨σ, k0, hσ⟩ := case4_op1_shift
  rw [← op1Weight_def] at hσ
  have htab := caseTableHyp_dual_permGL_liftIntegralAct_of_weightEquiv 𝒪 hπ H op1Weight hH
    h1d σ k0 hσ
  exact mainAlgIter_of_caseTableHyp_dual_quadGLOAct_col_lt 𝒪 π hπ ih (by simp) htab

private theorem case4_op3_shift_mainAlgIter {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (π : 𝒪) (hπ : Irreducible π)
    (ih : ∀ col' < 2, ∀ c' : Fin 8, (caseColumn c' : ℕ) = col' →
      ∀ H₀ : QuadraticForm 𝒪 (Fin 6 → 𝒪),
        CaseTableHyp 𝒪 (K := K) c' H₀ → NotEarlierCase 𝒪 (K := K) c' H₀ →
        MainAlgIter 𝒪 (K := K) π hπ col' H₀)
    {H : QuadraticForm 𝒪 (Fin 6 → 𝒪)} (hH : CaseTableHyp 𝒪 (K := K) 3 H)
    (h3 : 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H)
      (Matrix.ProjGenLinGroup.mk (op3Mat 𝒪 π hπ.ne_zero)))) :
    MainAlgIter 𝒪 (K := K) π hπ 1 (liftIntegralAct 𝒪 H
      (Matrix.ProjGenLinGroup.mk (op3Mat 𝒪 π hπ.ne_zero)) h3) := by
  have h3d : 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H)
      (Matrix.ProjGenLinGroup.mk (diagPi 𝒪 π hπ.ne_zero op3Weight))) := by
    rwa [← op3Mat_def]
  have heq : liftIntegralAct 𝒪 H (Matrix.ProjGenLinGroup.mk (op3Mat 𝒪 π hπ.ne_zero)) h3 =
      liftIntegralAct 𝒪 H (Matrix.ProjGenLinGroup.mk (diagPi 𝒪 π hπ.ne_zero op3Weight)) h3d := by
    rw [liftIntegralAct_eq_iff, mapQuad_algebraMap_liftIntegralAct, op3Mat_def]
  rw [heq]
  have hdom : WeightDominates (caseWeights8 3 - op3Weight) (caseWeights8 1) := by
    rw [op3Weight_def, case4_op3_shift]
  exact mainAlgIter_of_caseTableHyp_col_lt 𝒪 π hπ ih (by simp)
    (caseTableHyp_liftIntegralAct_of_weightDominates 𝒪 hπ H op3Weight hH h3d hdom)

private theorem case4_finish_alphaPlane {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (π : 𝒪) (hπ : Irreducible π)
    (ih : ∀ col' < 2, ∀ c' : Fin 8, (caseColumn c' : ℕ) = col' →
      ∀ H₀ : QuadraticForm 𝒪 (Fin 6 → 𝒪),
        CaseTableHyp 𝒪 (K := K) c' H₀ → NotEarlierCase 𝒪 (K := K) c' H₀ →
        MainAlgIter 𝒪 (K := K) π hπ col' H₀)
    {H : QuadraticForm 𝒪 (Fin 6 → 𝒪)} (hH : CaseTableHyp 𝒪 (K := K) 3 H)
    {P : Matrix.ProjGenLinGroup (Fin 4) K}
    (hP : 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H) P))
    (hmem : P ∈ toTrySet 𝒪 (K := K) π hπ.ne_zero
      (alphaPlane (IsLocalRing.ResidueField 𝒪))) :
    MainAlgIter 𝒪 (K := K) π hπ 1 (liftIntegralAct 𝒪 H P hP) := by
  rw [mem_toTrySet_iff] at hmem
  obtain ⟨br, U, Pgl, rfl, htr⟩ := hmem
  have h1 := valQuad_op1Mat_nonneg_of_caseTableHyp3 hπ hH
  have htr' := htr
  rw [isToTryTrans_def] at htr'
  have hbr : br = .op1 := by
    rcases htr'.2 with ⟨hd, _⟩ | ⟨hd, _⟩ | ⟨_, hbr'⟩
    · have := finrank_alphaPlane (IsLocalRing.ResidueField 𝒪); omega
    · have := finrank_alphaPlane (IsLocalRing.ResidueField 𝒪); omega
    · rcases hbr' with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · rfl
      · exfalso
        exact not_isToTryTrans_op1_and_op3_of_dim_three 𝒪 (finrank_alphaPlane _)
          (isToTryTrans_one_alphaPlane 𝒪 π hπ.ne_zero) htr
  subst hbr
  rw [mainAlgIter_liftIntegralAct_of_isToTryTrans 𝒪 hπ 1 H
    (isToTryTrans_one_alphaPlane 𝒪 π hπ.ne_zero) htr h1 hP]
  exact case4_op1_shift_mainAlgIter π hπ ih hH h1

private theorem case4_finish_betaPlane {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (π : 𝒪) (hπ : Irreducible π)
    (ih : ∀ col' < 2, ∀ c' : Fin 8, (caseColumn c' : ℕ) = col' →
      ∀ H₀ : QuadraticForm 𝒪 (Fin 6 → 𝒪),
        CaseTableHyp 𝒪 (K := K) c' H₀ → NotEarlierCase 𝒪 (K := K) c' H₀ →
        MainAlgIter 𝒪 (K := K) π hπ col' H₀)
    {H : QuadraticForm 𝒪 (Fin 6 → 𝒪)} (hH : CaseTableHyp 𝒪 (K := K) 3 H)
    {P : Matrix.ProjGenLinGroup (Fin 4) K}
    (hP : 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H) P))
    (hmem : P ∈ toTrySet 𝒪 (K := K) π hπ.ne_zero
      (betaPlane (IsLocalRing.ResidueField 𝒪))) :
    MainAlgIter 𝒪 (K := K) π hπ 1 (liftIntegralAct 𝒪 H P hP) := by
  rw [mem_toTrySet_iff] at hmem
  obtain ⟨br, U, Pgl, rfl, htr⟩ := hmem
  have h3 := valQuad_op3Mat_nonneg_of_caseTableHyp3 hπ hH
  have htr' := htr
  rw [isToTryTrans_def] at htr'
  have hbr : br = .op3 := by
    rcases htr'.2 with ⟨hd, _⟩ | ⟨hd, _⟩ | ⟨_, hbr'⟩
    · have := finrank_betaPlane (IsLocalRing.ResidueField 𝒪); omega
    · have := finrank_betaPlane (IsLocalRing.ResidueField 𝒪); omega
    · rcases hbr' with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exfalso
        exact not_isToTryTrans_op1_and_op3_of_dim_three 𝒪 (finrank_betaPlane _) htr
          (isToTryTrans_one_betaPlane 𝒪 π hπ.ne_zero)
      · rfl
  subst hbr
  rw [mainAlgIter_liftIntegralAct_of_isToTryTrans 𝒪 hπ 1 H
    (isToTryTrans_one_betaPlane 𝒪 π hπ.ne_zero) htr h3 hP]
  exact case4_op3_shift_mainAlgIter π hπ ih hH h3

private theorem case4_finish_span_e01 {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (π : 𝒪) (hπ : Irreducible π)
    (ih : ∀ col' < 2, ∀ c' : Fin 8, (caseColumn c' : ℕ) = col' →
      ∀ H₀ : QuadraticForm 𝒪 (Fin 6 → 𝒪),
        CaseTableHyp 𝒪 (K := K) c' H₀ → NotEarlierCase 𝒪 (K := K) c' H₀ →
        MainAlgIter 𝒪 (K := K) π hπ col' H₀)
    {H : QuadraticForm 𝒪 (Fin 6 → 𝒪)} (hH : CaseTableHyp 𝒪 (K := K) 3 H)
    {P : Matrix.ProjGenLinGroup (Fin 4) K}
    (hP : 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H) P))
    (hmem : P ∈ toTrySet 𝒪 (K := K) π hπ.ne_zero
      (Submodule.span (IsLocalRing.ResidueField 𝒪) {Pi.single 0 1, Pi.single 1 1})) :
    MainAlgIter 𝒪 (K := K) π hπ 1 (liftIntegralAct 𝒪 H P hP) := by
  rw [mem_toTrySet_iff] at hmem
  obtain ⟨br, U, Pgl, rfl, htr⟩ := hmem
  have hdim2 : Module.finrank (IsLocalRing.ResidueField 𝒪)
      (Submodule.span (IsLocalRing.ResidueField 𝒪)
        {(Pi.single 0 (1 : IsLocalRing.ResidueField 𝒪) : Fin 6 → IsLocalRing.ResidueField 𝒪),
          Pi.single 1 1}) = 2 := by
    rw [show Submodule.span (IsLocalRing.ResidueField 𝒪)
        {(Pi.single 0 (1 : IsLocalRing.ResidueField 𝒪) : Fin 6 → IsLocalRing.ResidueField 𝒪),
          Pi.single 1 1} = spanFin6 {0, 1} by rw [spanFin6_def]; congr 1; ext; simp,
      finrank_spanFin6]
    decide
  have htr' := htr
  rw [isToTryTrans_def] at htr'
  have hor : br = .op1 ∨ br = .op3 := by
    rcases htr'.2 with ⟨hd, _⟩ | ⟨_, hbr, _⟩ | ⟨hd, _⟩
    · omega
    · exact hbr
    · omega
  rcases hor with rfl | rfl
  · have h1 := valQuad_op1Mat_nonneg_of_caseTableHyp3 hπ hH
    rw [mainAlgIter_liftIntegralAct_of_isToTryTrans 𝒪 hπ 1 H
      (isToTryTrans_one_span_e01_op1 𝒪 π hπ.ne_zero) htr h1 hP]
    exact case4_op1_shift_mainAlgIter π hπ ih hH h1
  · have h3 := valQuad_op3Mat_nonneg_of_caseTableHyp3 hπ hH
    rw [mainAlgIter_liftIntegralAct_of_isToTryTrans 𝒪 hπ 1 H
      (isToTryTrans_one_span_e01_op3 𝒪 π hπ.ne_zero) htr h3 hP]
    exact case4_op3_shift_mainAlgIter π hπ ih hH h3

private theorem case4_op2_from_gl {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (π : 𝒪) (hπ : Irreducible π)
    (ih : ∀ col' < 2, ∀ c' : Fin 8, (caseColumn c' : ℕ) = col' →
      ∀ H₀ : QuadraticForm 𝒪 (Fin 6 → 𝒪),
        CaseTableHyp 𝒪 (K := K) c' H₀ → NotEarlierCase 𝒪 (K := K) c' H₀ →
        MainAlgIter 𝒪 (K := K) π hπ col' H₀)
    {H : QuadraticForm 𝒪 (Fin 6 → 𝒪)} {U₀ : GL (Fin 4) 𝒪}
    (hU_tab : CaseTableHyp 𝒪 (K := K) 3 (quadGLOAct H U₀))
    {ℓ : (Fin 6 → IsLocalRing.ResidueField 𝒪) →ₗ[IsLocalRing.ResidueField 𝒪]
      IsLocalRing.ResidueField 𝒪}
    (hU₀ : (LinearMap.ker ℓ).comap
        (wedge2 (Matrix.GeneralLinearGroup.map (IsLocalRing.residue 𝒪) U₀).1).mulVecLin =
      spanFin6 {0, 1, 2, 3, 4})
    {P : Matrix.ProjGenLinGroup (Fin 4) K}
    (hP : 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H) P))
    (hmem : P ∈ toTrySet 𝒪 (K := K) π hπ.ne_zero (orthoG (LinearMap.ker ℓ))) :
    MainAlgIter 𝒪 (K := K) π hπ 1 (liftIntegralAct 𝒪 H P hP) := by
  have h2 := valQuad_op2Mat_nonneg_of_caseTableHyp3 hπ hU_tab
  have hP2 : 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H)
      (Matrix.ProjGenLinGroup.mk
        (Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) U₀ * op2Mat 𝒪 π hπ.ne_zero))) := by
    rwa [map_mul Matrix.ProjGenLinGroup.mk, ← quadPGLAct_mul, ← mapQuad_algebraMap_quadGLOAct]
  rw [mainAlgIter_liftIntegralAct_of_step4 𝒪 hπ 1 H U₀ hU₀ hmem hP2 hP]
  have hP2d : 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) (quadGLOAct H U₀))
      (Matrix.ProjGenLinGroup.mk (diagPi 𝒪 π hπ.ne_zero op2Weight))) := by
    rwa [← op2Mat_def]
  have hlft : liftIntegralAct 𝒪 H
      (Matrix.ProjGenLinGroup.mk
        (Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) U₀ * op2Mat 𝒪 π hπ.ne_zero)) hP2 =
      liftIntegralAct 𝒪 (quadGLOAct H U₀)
        (Matrix.ProjGenLinGroup.mk (diagPi 𝒪 π hπ.ne_zero op2Weight)) hP2d := by
    rw [liftIntegralAct_eq_iff, mapQuad_algebraMap_liftIntegralAct, op2Mat_def,
      map_mul Matrix.ProjGenLinGroup.mk, ← quadPGLAct_mul, ← mapQuad_algebraMap_quadGLOAct]
  rw [hlft]
  obtain ⟨σ, k0, hσ⟩ := case4_op2_shift
  rw [← op2Weight_def] at hσ
  have htab := caseTableHyp_permGL_liftIntegralAct_of_weightEquiv 𝒪 hπ (quadGLOAct H U₀)
    op2Weight hU_tab hP2d σ k0 hσ
  exact mainAlgIter_of_caseTableHyp_quadGLOAct_col_lt 𝒪 π hπ ih (by simp) htab

/-- Any `Step5MinRankP` candidate lies in `toTrySet` for some `W ∈ step5Subspaces`. -/
theorem exists_mem_toTrySet_of_step5MinRankP {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    {π : 𝒪} {hπ : π ≠ 0} {H : QuadraticForm 𝒪 (Fin 6 → 𝒪)}
    {P : Matrix.ProjGenLinGroup (Fin 4) K}
    {hP : 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H) P)}
    (hmin : Step5MinRankP 𝒪 (K := K) π hπ H P hP) :
    ∃ W ∈ step5Subspaces (IsLocalRing.ResidueField 𝒪) (redQuad 𝒪 H),
      P ∈ toTrySet 𝒪 (K := K) π hπ W := by
  rw [step5MinRankP_def] at hmin
  have hm1 := hmin.1
  rw [step5Candidates_def, Set.mem_ofPred_eq] at hm1
  exact hm1.2

end Case4Transitions

/-! ### 3. Rank-`3` and Rank-`≤ 2` Subcases and `case4_mainAlgIter` -/

section Case4Subcases

private theorem case4_rank3 {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (π : 𝒪) (hπ : Irreducible π)
    (ih : ∀ col' < 2, ∀ c' : Fin 8, (caseColumn c' : ℕ) = col' →
      ∀ H₀ : QuadraticForm 𝒪 (Fin 6 → 𝒪),
        CaseTableHyp 𝒪 (K := K) c' H₀ → NotEarlierCase 𝒪 (K := K) c' H₀ →
        MainAlgIter 𝒪 (K := K) π hπ col' H₀)
    {H : QuadraticForm 𝒪 (Fin 6 → 𝒪)} (hH : CaseTableHyp 𝒪 (K := K) 3 H)
    (hr : rankQuad (redQuad 𝒪 H) = 3)
    (hc24 : coeffUpper (redQuad 𝒪 H) 2 4 = 0)
    (hc34 : coeffUpper (redQuad 𝒪 H) 3 4 = 0) :
    MainAlgIter 𝒪 (K := K) π hπ 2 H := by
  let k := IsLocalRing.ResidueField 𝒪
  let Q := redQuad 𝒪 H
  let c25 := coeffUpper Q 2 5
  let c35 := coeffUpper Q 3 5
  let c44 := coeffUpper Q 4 4
  let c45 := coeffUpper Q 4 5
  let c55 := coeffUpper Q 5 5
  have hQ (z : Fin 6 → k) : Q z =
      c25 * z 2 * z 5 + c35 * z 3 * z 5 + c44 * z 4 ^ 2 + c45 * z 4 * z 5 + c55 * z 5 ^ 2 := by
    rw [show Q = redQuad 𝒪 H from rfl, case4_redQuad_formula hH, hc24, hc34]; ring
  have hpol (z w : Fin 6 → k) : QuadraticMap.polar Q z w =
      c25 * (z 2 * w 5 + z 5 * w 2) + c35 * (z 3 * w 5 + z 5 * w 3) +
      2 * c44 * z 4 * w 4 + c45 * (z 4 * w 5 + z 5 * w 4) + 2 * c55 * z 5 * w 5 := by
    simp only [QuadraticMap.polar, hQ, Pi.add_apply]; ring
  have hc25_35 : c25 ≠ 0 ∨ c35 ≠ 0 := by
    by_contra! h0
    have hle4 : spanFin6 {0, 1, 2, 3} ≤ kerQuad Q := by
      refine spanFin6_le_kerQuad_of_coeffUpper Q {0, 1, 2, 3} fun i hi j ↦ ?_
      have h0j (a b : Fin 6) (ha : a < 2) : coeffUpper Q a b = 0 :=
        coeffUpper_redQuad_eq_zero_of_caseTableHyp hH
          (by fin_cases a <;> fin_cases b <;> simp only [Fin.isValue] at ha <;>
            first | exact absurd ha (by decide) | decide)
      obtain ⟨h22, h23, h33⟩ := case4_coeffUpper_lt2_zero hH
      fin_cases i <;> fin_cases j <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hi <;>
        first
        | exact absurd hi (by decide)
        | exact h0j _ _ (by decide)
        | (rw [coeffUpper_symm]; exact h0j _ _ (by decide))
        | exact h22
        | exact h23
        | (rw [coeffUpper_symm]; exact h23)
        | exact h33
        | exact hc24
        | exact hc34
        | exact h0.1
        | exact h0.2
    have hrle := rankQuad_le_of_spanFin6_le_kerQuad Q {0, 1, 2, 3} hle4
    have hc4 : ({0, 1, 2, 3} : Finset (Fin 6)).card = 4 := by decide
    change rankQuad (redQuad 𝒪 H) ≤ 6 - ({0, 1, 2, 3} : Finset (Fin 6)).card at hrle
    rw [hc4] at hrle; omega
  have hc44_ne : c44 ≠ 0 := by
    intro hc44
    let ℓ : (Fin 6 → k) →ₗ[k] k := LinearMap.proj 5
    let m : (Fin 6 → k) →ₗ[k] k :=
      { toFun := fun z ↦ c25 * z 2 + c35 * z 3 + c45 * z 4 + c55 * z 5
        map_add' := fun x y ↦ by simp only [Pi.add_apply]; ring
        map_smul' := fun c x ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
    have hfac (z : Fin 6 → k) : Q z = ℓ z * m z := by
      rw [hQ, hc44]; simp only [ℓ, m, LinearMap.proj_apply, LinearMap.coe_mk, AddHom.coe_mk]; ring
    have hker_le : LinearMap.ker ℓ ⊓ LinearMap.ker m ≤ kerQuad Q := fun z hz ↦ by
      rcases Submodule.mem_inf.mp hz with ⟨hzℓ, hzm⟩
      rw [LinearMap.mem_ker] at hzℓ hzm
      rw [mem_kerQuad_iff]
      refine ⟨by rw [hfac z, hzℓ, zero_mul], LinearMap.ext fun y ↦ ?_⟩
      simp only [LinearMap.zero_apply, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar,
        hfac, map_add, hzℓ, hzm, zero_add, mul_zero, sub_zero]
      ring
    have hdim_ge (φ : (Fin 6 → k) →ₗ[k] k) : 5 ≤ Module.finrank k (LinearMap.ker φ) := by
      have hrng : Module.finrank k (LinearMap.range φ) ≤ 1 :=
        (Submodule.finrank_le _).trans_eq (Module.finrank_self k)
      have hsum := LinearMap.finrank_range_add_finrank_ker φ
      rw [Module.finrank_fin_fun] at hsum; omega
    have hsup_le : Module.finrank k
        ((LinearMap.ker ℓ ⊔ LinearMap.ker m : Submodule k (Fin 6 → k))) ≤ 6 :=
      (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun k)
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker ℓ) (LinearMap.ker m)
    have h5ℓ := hdim_ge ℓ
    have h5m := hdim_ge m
    have hinf : 4 ≤ Module.finrank k
        ((LinearMap.ker ℓ ⊓ LinearMap.ker m : Submodule k (Fin 6 → k))) := by omega
    have hle_dim : 4 ≤ Module.finrank k (kerQuad Q) :=
      le_trans hinf (Submodule.finrank_mono hker_le)
    have := finrank_kerQuad_add_rankQuad_eq_six Q
    change Module.finrank k (kerQuad Q) + rankQuad (redQuad 𝒪 H) = 6 at this
    omega
  let a := c35
  let b := -c25
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    rcases hc25_35 with h25 | h35
    · exact Or.inr (neg_ne_zero.mpr h25)
    · exact Or.inl h35
  let v2 : Fin 6 → k := a • Pi.single 2 1 + b • Pi.single 3 1
  have hker3 : Module.finrank k (kerQuad Q) = 3 := by
    have := finrank_kerQuad_add_rankQuad_eq_six Q
    change Module.finrank k (kerQuad Q) + rankQuad (redQuad 𝒪 H) = 6 at this
    omega
  have hker_eq : kerQuad Q = Submodule.span k {Pi.single 0 1, Pi.single 1 1, v2} := by
    let s3 : Fin 3 → Fin 6 → k := ![Pi.single 0 (1 : k), Pi.single 1 1, v2]
    have hsub : Submodule.span k (Set.range s3) ≤ kerQuad Q := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      change s3 i ∈ kerQuad Q
      rw [mem_kerQuad_iff]
      fin_cases i
      · exact ⟨by simp [s3, hQ], LinearMap.ext fun w ↦ by simp [s3, hpol]⟩
      · exact ⟨by simp [s3, hQ], LinearMap.ext fun w ↦ by simp [s3, hpol]⟩
      · exact ⟨by simp [s3, hQ, v2, a, b],
          LinearMap.ext fun w ↦ by simp [s3, hpol, v2, a, b]; ring⟩
    have hli : LinearIndependent k s3 :=
      Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
        have hs : g 0 • Pi.single 0 (1 : k) + g 1 • Pi.single 1 1 + g 2 • v2 = 0 := by
          simpa [s3, Fin.sum_univ_three, add_assoc] using hg
        fin_cases i
        · simpa [s3, v2, Pi.single_apply] using congrFun hs 0
        · simpa [s3, v2, Pi.single_apply] using congrFun hs 1
        · rcases hab with ha | hb
          · simpa [s3, v2, ha, Pi.single_apply] using congrFun hs 2
          · simpa [s3, v2, hb, Pi.single_apply] using congrFun hs 3
    have hdim3 : Module.finrank k (Submodule.span k (Set.range s3)) = 3 := by
      rw [Module.finrank_eq_card_basis (Module.Basis.span hli), Fintype.card_fin]
    have hker_s3 : kerQuad Q = Submodule.span k (Set.range s3) :=
      (Submodule.eq_of_le_of_finrank_eq hsub (by rw [hdim3, hker3])).symm
    rw [hker_s3]
    congr 1; ext x; constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp [s3]
    · rintro (rfl | rfl | rfl) <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩]
  rw [mainAlgIter_succ]
  refine Or.inr ⟨not_immediateAccepts_of_rank_ge_three π hπ (by omega), ?_⟩
  have hn4 : ¬ Step4HasNonneg 𝒪 (K := K) π hπ.ne_zero H :=
    not_step4HasNonneg_of_rank_ge_three π hπ.ne_zero (by omega)
  simp only [hn4, ↓reduceIte]
  have h1 := valQuad_op1Mat_nonneg_of_caseTableHyp3 hπ hH
  have h3 := valQuad_op3Mat_nonneg_of_caseTableHyp3 hπ hH
  by_cases ha0 : a = 0
  · have hkerβ : kerQuad Q = betaPlane k := by
      refine Submodule.eq_of_le_of_finrank_eq ?_ (by rw [hker3, finrank_betaPlane])
      rw [hker_eq, Submodule.span_le]
      rintro z (rfl | rfl | rfl) <;> change _ ∈ betaPlane k <;> rw [mem_betaPlane_iff]
      · exact ⟨by simp, by simp, by simp⟩
      · exact ⟨by simp, by simp, by simp⟩
      · exact ⟨by simp [v2, ha0], by simp [v2], by simp [v2]⟩
    have hsub5 : step5Subspaces k (redQuad 𝒪 H) = {betaPlane k} := by
      rw [step5Subspaces_of_isTotallyIsotropic (hkerβ ▸ isTotallyIsotropic_betaPlane k), hkerβ]
    have h5 : Step5HasNonneg 𝒪 (K := K) π hπ.ne_zero H := by
      rw [step5HasNonneg_def]
      refine ⟨Matrix.ProjGenLinGroup.mk (op3Mat 𝒪 π hπ.ne_zero), ?_, h3⟩
      rw [step5Candidates_def, Set.mem_ofPred_eq, hsub5]
      exact ⟨Or.inr (Or.inl hr), betaPlane k, Set.mem_singleton _,
        (mem_toTrySet_iff _ _ _ _ _).mpr ⟨.op3, 1, op3Mat 𝒪 π hπ.ne_zero, rfl,
          isToTryTrans_one_betaPlane 𝒪 π hπ.ne_zero⟩⟩
    simp only [h5, ↓reduceIte]
    intro P hP hmin
    obtain ⟨W, hW, hPW⟩ := exists_mem_toTrySet_of_step5MinRankP hmin
    rw [hsub5, Set.mem_singleton_iff] at hW; subst hW
    exact case4_finish_betaPlane π hπ ih hH hP hPW
  · by_cases hb0 : b = 0
    · have hkerα : kerQuad Q = alphaPlane k := by
        refine Submodule.eq_of_le_of_finrank_eq ?_ (by rw [hker3, finrank_alphaPlane])
        rw [hker_eq, Submodule.span_le]
        rintro z (rfl | rfl | rfl) <;> change _ ∈ alphaPlane k <;> rw [mem_alphaPlane_iff]
        · exact ⟨by simp, by simp, by simp⟩
        · exact ⟨by simp, by simp, by simp⟩
        · exact ⟨by simp [v2, hb0], by simp [v2], by simp [v2]⟩
      have hsub5 : step5Subspaces k (redQuad 𝒪 H) = {alphaPlane k} := by
        rw [step5Subspaces_of_isTotallyIsotropic (hkerα ▸ isTotallyIsotropic_alphaPlane k),
          hkerα]
      have h5 : Step5HasNonneg 𝒪 (K := K) π hπ.ne_zero H := by
        rw [step5HasNonneg_def]
        refine ⟨Matrix.ProjGenLinGroup.mk (op1Mat 𝒪 π hπ.ne_zero), ?_, h1⟩
        rw [step5Candidates_def, Set.mem_ofPred_eq, hsub5]
        exact ⟨Or.inr (Or.inl hr), alphaPlane k, Set.mem_singleton _,
          (mem_toTrySet_iff _ _ _ _ _).mpr ⟨.op1, 1, op1Mat 𝒪 π hπ.ne_zero, rfl,
            isToTryTrans_one_alphaPlane 𝒪 π hπ.ne_zero⟩⟩
      simp only [h5, ↓reduceIte]
      intro P hP hmin
      obtain ⟨W, hW, hPW⟩ := exists_mem_toTrySet_of_step5MinRankP hmin
      rw [hsub5, Set.mem_singleton_iff] at hW; subst hW
      exact case4_finish_alphaPlane π hπ ih hH hP hPW
    · have hniso : ¬ QuadraticMap.IsTotallyIsotropic (kleinG k) (kerQuad Q) := by
        rw [hker_eq]; dsimp [v2]
        rw [isTotallyIsotropic_span_e0_e1_add_e2_e3_iff]; tauto
      have hsub5 : step5Subspaces k (redQuad 𝒪 H) =
          {Submodule.span k {Pi.single 0 1, Pi.single 1 1}} := by
        rw [step5Subspaces_of_not_isTotallyIsotropic hniso, hker_eq]
        exact codimOneIsotropicSet_span_e0_e1_add_e2_e3 ha0 hb0
      have h5 : Step5HasNonneg 𝒪 (K := K) π hπ.ne_zero H := by
        rw [step5HasNonneg_def]
        refine ⟨Matrix.ProjGenLinGroup.mk (op1Mat 𝒪 π hπ.ne_zero), ?_, h1⟩
        rw [step5Candidates_def, Set.mem_ofPred_eq, hsub5]
        exact ⟨Or.inr (Or.inl hr), _, Set.mem_singleton _,
          (mem_toTrySet_iff _ _ _ _ _).mpr ⟨.op1, 1, op1Mat 𝒪 π hπ.ne_zero, rfl,
            isToTryTrans_one_span_e01_op1 𝒪 π hπ.ne_zero⟩⟩
      simp only [h5, ↓reduceIte]
      intro P hP hmin
      obtain ⟨W, hW, hPW⟩ := exists_mem_toTrySet_of_step5MinRankP hmin
      rw [hsub5, Set.mem_singleton_iff] at hW; subst hW
      exact case4_finish_span_e01 π hπ ih hH hP hPW

private theorem caseTable3_lt_caseTable1 {i j : Fin 6}
    (hij : caseTable 3 i j < caseTable 1 i j) :
    (i = 2 ∧ j = 2) ∨ (i = 2 ∧ j = 4) ∨ (i = 2 ∧ j = 5) ∨
      (i = 4 ∧ j = 2) ∨ (i = 5 ∧ j = 2) := by
  fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | decide

private theorem caseTable3_ge_two {i j : Fin 6} (hi : (i : ℕ) < 2) (hj : (j : ℕ) < 4) :
    2 ≤ caseTable 3 i j := by
  fin_cases i <;> fin_cases j <;>
    first | exact absurd hi (by decide) | exact absurd hj (by decide) | decide

private theorem caseTable3_ge_one {i j : Fin 6} (hi : (i : ℕ) < 2) (hj : ¬ (j : ℕ) < 4) :
    1 ≤ caseTable 3 i j := by
  fin_cases i <;> fin_cases j <;>
    first | exact absurd hi (by decide) | exact absurd hj (by decide) | decide

private theorem case4_rank_le_two_of_c35_ne {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (π : 𝒪) (hπ : Irreducible π)
    (ih : ∀ col' < 2, ∀ c' : Fin 8, (caseColumn c' : ℕ) = col' →
      ∀ H₀ : QuadraticForm 𝒪 (Fin 6 → 𝒪),
        CaseTableHyp 𝒪 (K := K) c' H₀ → NotEarlierCase 𝒪 (K := K) c' H₀ →
        MainAlgIter 𝒪 (K := K) π hπ col' H₀)
    {H : QuadraticForm 𝒪 (Fin 6 → 𝒪)} (hH : CaseTableHyp 𝒪 (K := K) 3 H)
    (hnot : NotEarlierCase 𝒪 (K := K) 3 H)
    (hr : rankQuad (redQuad 𝒪 H) ≤ 2)
    (hc24 : coeffUpper (redQuad 𝒪 H) 2 4 = 0)
    (hc34 : coeffUpper (redQuad 𝒪 H) 3 4 = 0)
    (hc35 : coeffUpper (redQuad 𝒪 H) 3 5 ≠ 0) :
    MainAlgIter 𝒪 (K := K) π hπ 2 H := by
  let k := IsLocalRing.ResidueField 𝒪
  let Q := redQuad 𝒪 H
  let c25 := coeffUpper Q 2 5
  let c35 := coeffUpper Q 3 5
  let c44 := coeffUpper Q 4 4
  let c45 := coeffUpper Q 4 5
  let c55 := coeffUpper Q 5 5
  have hc44 : c44 = 0 := by
    by_contra hc44_ne
    have hker_le : kerQuad Q ≤ spanFin6 {0, 1, 2, 3} := fun z hz ↦ by
      have hp := fun j ↦ by
        have := ((mem_kerQuad_iff Q z).mp hz).2
        simpa using congrFun (congrArg DFunLike.coe this) (Pi.single j 1)
      have p3 := hp 3
      rw [case4_polar_formula hH, hc24, hc34] at p3
      simp only [Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero,
        add_zero, zero_add, zero_mul] at p3
      have hz5 : z 5 = 0 := (mul_eq_zero.mp p3).resolve_left hc35
      have hz0 := ((mem_kerQuad_iff Q z).mp hz).1
      rw [case4_redQuad_formula hH, hc24, hc34, hz5] at hz0
      simp only [mul_zero, zero_mul, add_zero, zero_add, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow] at hz0
      change c44 * z 4 ^ 2 = 0 at hz0
      have hz4 : z 4 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hz0).resolve_left hc44_ne)
      rw [mem_spanFin6_iff]; intro i hi; fin_cases i <;> simp at hi <;> assumption
    have hdim_le : Module.finrank k (kerQuad Q) ≤ 3 := by
      have h4 : Module.finrank k (spanFin6 (k := k) {0, 1, 2, 3}) = 4 := by
        rw [finrank_spanFin6]; decide
      by_contra hgt
      have hge4 : 4 ≤ Module.finrank k (kerQuad Q) := by omega
      have hker_dim := (Submodule.finrank_mono hker_le).trans_eq h4
      dsimp only [k, Q] at hge4 hker_dim
      have heq4 : Module.finrank (IsLocalRing.ResidueField 𝒪)
          (kerQuad (redQuad 𝒪 H)) = 4 := by omega
      have heq : kerQuad Q = spanFin6 (k := k) {0, 1, 2, 3} :=
        Submodule.eq_of_le_of_finrank_eq hker_le (heq4.trans h4.symm)
      have hp3 : Pi.single 3 (1 : k) ∈ spanFin6 (k := k) {0, 1, 2, 3} := by
        rw [mem_spanFin6_iff]; intro i hi; fin_cases i <;> simp at hi <;> simp
      have hpol35 := ((mem_kerQuad_iff Q _).mp (heq ▸ hp3)).2
      have hv := congrArg (fun φ : (Fin 6 → k) →ₗ[k] k ↦ φ (Pi.single 5 1)) hpol35
      rw [QuadraticMap.polarBilin_apply_apply, case4_polar_formula hH] at hv
      simp only [Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero,
        add_zero, zero_add, LinearMap.zero_apply] at hv
      exact hc35 hv
    have := finrank_kerQuad_add_rankQuad_eq_six Q
    change Module.finrank k (kerQuad Q) + rankQuad (redQuad 𝒪 H) = 6 at this
    omega
  let ℓ : (Fin 6 → k) →ₗ[k] k := LinearMap.proj 5
  let m : (Fin 6 → k) →ₗ[k] k :=
    { toFun := fun z ↦ c25 * z 2 + c35 * z 3 + c45 * z 4 + c55 * z 5
      map_add' := fun x y ↦ by simp only [Pi.add_apply]; ring
      map_smul' := fun c x ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hfac (z : Fin 6 → k) : Q z = ℓ z * m z := by
    dsimp [Q, c44] at hc44 ⊢
    rw [case4_redQuad_formula hH, hc24, hc34, hc44]
    simp only [ℓ, m, LinearMap.proj_apply, LinearMap.coe_mk, AddHom.coe_mk]; ring
  have hℓ : ℓ ≠ 0 := fun h0 ↦ (one_ne_zero : (1 : k) ≠ 0) (by
    simpa [ℓ] using congrFun (congrArg DFunLike.coe h0) (Pi.single 5 1))
  have hm : m ≠ 0 := fun h0 ↦ hc35 (by
    have hv := congrFun (congrArg DFunLike.coe h0) (Pi.single 3 1)
    simp only [m, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply, Pi.single_apply,
      Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add] at hv
    exact hv)
  have hr2 : rankQuad Q = 2 := by
    have hker_le : kerQuad Q ≤ LinearMap.ker (ℓ.prod m) := by
      intro z hz
      rw [LinearMap.mem_ker, LinearMap.prod_apply]
      have hpol := ((mem_kerQuad_iff Q z).mp hz).2
      have hpol_eq (y : Fin 6 → k) : ℓ z * m y + ℓ y * m z = 0 := by
        have hp := congrFun (congrArg DFunLike.coe hpol) y
        rw [QuadraticMap.polarBilin_apply_apply, LinearMap.zero_apply] at hp
        simp only [QuadraticMap.polar, hfac, map_add] at hp
        linear_combination hp
      have hm3 : m (Pi.single 3 1) = c35 := by simp [m]
      have hℓ3 : ℓ (Pi.single 3 1) = 0 := by simp [ℓ]
      have hℓz : ℓ z = 0 := by
        have h3 := hpol_eq (Pi.single 3 1)
        rw [hm3, hℓ3, zero_mul, add_zero] at h3
        exact (mul_eq_zero.mp h3).resolve_right hc35
      have hℓ5 : ℓ (Pi.single 5 1) = 1 := by simp [ℓ]
      have hmz : m z = 0 := by
        have h5 := hpol_eq (Pi.single 5 1)
        rw [hℓz, zero_mul, zero_add, hℓ5, one_mul] at h5
        exact h5
      exact Prod.ext hℓz hmz
    have hrng : LinearMap.range (ℓ.prod m) = ⊤ := eq_top_iff.mpr fun ⟨u, v⟩ _ ↦ by
      refine ⟨u • Pi.single 5 (1 : k) + ((v - u * c55) * c35⁻¹) • Pi.single 3 (1 : k), ?_⟩
      simp only [LinearMap.prod_apply, Function.prod_apply, map_add, map_smul, Prod.smul_mk,
        Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq]
      refine ⟨by simp [ℓ], ?_⟩
      have hm5 : m (Pi.single 5 1) = c55 := by simp [m]
      have hm3 : m (Pi.single 3 1) = c35 := by simp [m]
      rw [hm5, hm3, mul_assoc, inv_mul_cancel₀ hc35, mul_one]
      ring
    have hker_dim : Module.finrank k (LinearMap.ker (ℓ.prod m)) = 4 := by
      have := LinearMap.finrank_range_add_finrank_ker (ℓ.prod m)
      rw [hrng, finrank_top, Module.finrank_prod, Module.finrank_self,
        Module.finrank_fin_fun] at this
      omega
    have hdim_le : Module.finrank (IsLocalRing.ResidueField 𝒪) (kerQuad (redQuad 𝒪 H)) ≤ 4 :=
      (Submodule.finrank_mono hker_le).trans_eq hker_dim
    have := finrank_kerQuad_add_rankQuad_eq_six (redQuad 𝒪 H)
    dsimp only [Q]
    omega
  rw [mainAlgIter_succ]
  by_cases himm : ImmediateAccepts 𝒪 (K := K) π hπ H
  · exact Or.inl himm
  · refine Or.inr ⟨himm, ?_⟩
    have hker5 : LinearMap.ker ℓ = spanFin6 {0, 1, 2, 3, 4} := by
      ext z; simp only [ℓ, LinearMap.mem_ker, LinearMap.proj_apply, mem_spanFin6_iff]
      exact ⟨fun hz i hi ↦ by fin_cases i <;> simp at hi; exact hz, fun hz ↦ hz 5 (by decide)⟩
    have hortho5 : orthoG (LinearMap.ker ℓ) = Submodule.span k {Pi.single 0 1} := by
      rw [hker5, orthoG_span04]
    have h2 := valQuad_op2Mat_nonneg_of_caseTableHyp3 hπ hH
    have hmem_op2 : Matrix.ProjGenLinGroup.mk (op2Mat 𝒪 π hπ.ne_zero) ∈
        step4Candidates 𝒪 (K := K) π hπ.ne_zero H := by
      rw [step4Candidates_def, Set.mem_ofPred_eq]
      refine ⟨Or.inr hr2, ℓ, m, hℓ, hfac, ?_⟩
      rw [mem_toTrySet_iff, hortho5]
      exact ⟨.op2, 1, op2Mat 𝒪 π hπ.ne_zero, rfl, isToTryTrans_one_span_e0 𝒪 π hπ.ne_zero⟩
    have h4 : Step4HasNonneg 𝒪 (K := K) π hπ.ne_zero H := by
      rw [step4HasNonneg_def]
      exact ⟨Matrix.ProjGenLinGroup.mk (op2Mat 𝒪 π hπ.ne_zero), hmem_op2, h2⟩
    simp only [h4, ↓reduceIte]
    intro P hP hmin
    rw [step4MinRankP_def] at hmin
    have hm1 := hmin.1
    rw [step4Candidates_def, Set.mem_ofPred_eq] at hm1
    obtain ⟨_, ℓ', m', hℓ', hfac', hPmem⟩ := hm1
    have hiso_ℓ' : QuadraticMap.IsTotallyIsotropic Q (LinearMap.ker ℓ') := by
      rw [QuadraticMap.isTotallyIsotropic_iff]; intro z hz
      rw [hfac' z, LinearMap.mem_ker.mp hz, zero_mul]
    have hle_or := le_ker_or_le_ker_of_forall_eq_mul Q ℓ m hfac (LinearMap.ker ℓ') hiso_ℓ'
    have hdim_ker {φ : (Fin 6 → k) →ₗ[k] k} (hφ : φ ≠ 0) :
        Module.finrank k (LinearMap.ker φ) = 5 := by
      obtain ⟨u, hu⟩ : ∃ u, φ u ≠ 0 := by by_contra! h; exact hφ (LinearMap.ext h)
      have hrng : LinearMap.range φ = ⊤ := eq_top_iff.mpr fun c _ ↦
        ⟨(c * (φ u)⁻¹) • u, by simp [mul_assoc, inv_mul_cancel₀ hu]⟩
      have hrk := LinearMap.finrank_range_add_finrank_ker φ
      rw [hrng, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrk; omega
    rcases hle_or with hsub | hsub
    · have heq := Submodule.eq_of_le_of_finrank_eq hsub
        ((hdim_ker hℓ').trans (hdim_ker hℓ).symm)
      rw [heq] at hPmem
      exact case4_op2_from_gl π hπ ih (U₀ := 1)
        (by rw [quadGLOAct_one]; exact hH)
        (by simp [hker5]) hP hPmem
    · have heq := Submodule.eq_of_le_of_finrank_eq hsub
        ((hdim_ker hℓ').trans (hdim_ker hm).symm)
      rw [heq] at hPmem
      exfalso
      let w_m : Fin 6 → k := ![c55, -c45, c35, c25, 0, 0]
      have hw_m_ne : w_m ≠ 0 := fun h0 ↦ hc35 (by
        have hw2 : w_m 2 = 0 := congrFun h0 2
        exact hw2)
      have hortho_m : orthoG (LinearMap.ker m) = Submodule.span k {w_m} := by
        have hsub_o : Submodule.span k {w_m} ≤ orthoG (LinearMap.ker m) := by
          rw [Submodule.span_singleton_le_iff_mem, mem_orthoG_iff]
          intro z hz
          have hm0 : c25 * z 2 + c35 * z 3 + c45 * z 4 + c55 * z 5 = 0 :=
            LinearMap.mem_ker.mp hz
          rw [polar_kleinG]
          simpa [w_m] using by linear_combination hm0
        have hdim_o : Module.finrank k (orthoG (LinearMap.ker m)) = 1 := by
          have := finrank_orthoG_add (LinearMap.ker m); have := hdim_ker hm; omega
        exact (Submodule.eq_of_le_of_finrank_eq hsub_o
          (by rw [finrank_span_singleton hw_m_ne, hdim_o])).symm
      by_cases hc25 : c25 ≠ 0
      · obtain ⟨P', htr⟩ := (mem_toTrySet_iff _ _ _ _ _).mp hPmem
        have hiso_o := (finrank_and_isTotallyIsotropic_of_isToTryTrans 𝒪
          htr.choose_spec.choose_spec.2).2.2
        have hwm_iso : kleinG k w_m = 0 :=
          hiso_o.apply_eq_zero (hortho_m ▸ Submodule.mem_span_singleton_self _)
        have hmul0 : c35 * c25 = 0 := by simpa [w_m, kleinG_apply] using hwm_iso
        exact (mul_ne_zero hc35 hc25) hmul0
      · push Not at hc25
        have h22_val : valK 𝒪 (algebraMap 𝒪 K (coeffUpper H 2 2)) = 1 := by
          have hge1 : (1 : WithTop ℤ) ≤ valK 𝒪 (algebraMap 𝒪 K (coeffUpper H 2 2)) := by
            simpa [show caseTable 3 2 2 = 1 by decide] using
              (caseTableHyp_def 𝒪 (K := K) 3 H).mp hH 2 2
          by_contra hne1
          have hge2 : (2 : WithTop ℤ) ≤ valK 𝒪 (algebraMap 𝒪 K (coeffUpper H 2 2)) := by
            cases hv : valK 𝒪 (algebraMap 𝒪 K (coeffUpper H 2 2)) with
            | top => exact le_top
            | coe v =>
                rw [hv, ← WithTop.coe_one, WithTop.coe_le_coe] at hge1
                rw [hv, ← WithTop.coe_one, WithTop.coe_inj] at hne1
                rw [← WithTop.coe_ofNat, WithTop.coe_le_coe]; omega
          have hc1 : CaseTableHyp 𝒪 (K := K) 1 H := by
            refine caseTableHyp_of_le_diff hH fun i j hij ↦ ?_
            have hor : (i = 2 ∧ j = 2) ∨ (i = 2 ∧ j = 4) ∨ (i = 2 ∧ j = 5) ∨
                (i = 4 ∧ j = 2) ∨ (i = 5 ∧ j = 2) :=
              caseTable3_lt_caseTable1 hij
            rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
                ⟨rfl, rfl⟩
            · simpa [show caseTable 1 2 2 = 2 by decide] using hge2
            · simpa [show caseTable 1 2 4 = 1 by decide] using
                (one_le_valK_coeffUpper_iff_redQuad (K := K) H 2 4).mpr hc24
            · simpa [show caseTable 1 2 5 = 1 by decide] using
                (one_le_valK_coeffUpper_iff_redQuad (K := K) H 2 5).mpr hc25
            · rw [coeffUpper_symm]
              simpa [show caseTable 1 4 2 = 1 by decide] using
                (one_le_valK_coeffUpper_iff_redQuad (K := K) H 2 4).mpr hc24
            · rw [coeffUpper_symm]
              simpa [show caseTable 1 5 2 = 1 by decide] using
                (one_le_valK_coeffUpper_iff_redQuad (K := K) H 2 5).mpr hc25
          rw [notEarlierCase_def] at hnot
          exact (hnot 1 (by decide) 1).1 (by simpa using hc1)
        obtain ⟨U, Pgl, rfl, rfl, hUker⟩ :=
          (mem_toTrySet_orthoG_ker_iff 𝒪 π hπ.ne_zero hm _).mp hPmem
        let U_bar := Matrix.GeneralLinearGroup.map (IsLocalRing.residue 𝒪) U
        let u_O : Fin 6 → 𝒪 := wedge2 U.1 *ᵥ Pi.single 0 1
        let u_bar : Fin 6 → k := fun i ↦ IsLocalRing.residue 𝒪 (u_O i)
        have hu_bar : u_bar = wedge2 U_bar.1 *ᵥ Pi.single 0 1 := by
          ext p
          simp only [u_bar, u_O, U_bar, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite,
            mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          change IsLocalRing.residue 𝒪 (wedge2 U.1 p 0) =
            wedge2 (U.1.map (IsLocalRing.residue 𝒪)) p 0
          rw [← map_wedge2]; rfl
        have hu_ortho : u_bar ∈ orthoG (LinearMap.ker m) := by
          rw [comap_wedge2_eq_map_inv] at hUker
          have ho := congrArg orthoG hUker
          rw [orthoG_map_wedge2, orthoG_span04] at ho
          have hmem0 : Pi.single 0 (1 : k) ∈
              (orthoG (LinearMap.ker m)).map (wedge2 U_bar⁻¹.1).mulVecLin := by
            rw [ho]; exact Submodule.mem_span_singleton_self _
          obtain ⟨w, hw, hw0⟩ := hmem0
          have hw_eq : w = u_bar := by
            have := congrArg (wedge2 U_bar.1 *ᵥ ·) hw0
            simpa [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← wedge2_mul, U_bar.mul_inv,
              hu_bar] using this
          rwa [← hw_eq]
        have hu_ne : u_bar ≠ 0 := fun h0 ↦ by
          have hz : wedge2 U_bar⁻¹.1 *ᵥ u_bar = 0 := by rw [h0, Matrix.mulVec_zero]
          have h1 : wedge2 U_bar⁻¹.1 *ᵥ u_bar = Pi.single 0 (1 : k) := by
            rw [hu_bar, Matrix.mulVec_mulVec, ← wedge2_mul, U_bar.inv_mul, wedge2_one,
              Matrix.one_mulVec]
          have h00 := congrFun (h1.symm.trans hz) 0
          simp at h00
        rcases Submodule.mem_span_singleton.mp (hortho_m ▸ hu_ortho) with ⟨t, ht⟩
        have ht_ne : t ≠ 0 := fun h0 ↦ hu_ne (by rw [← ht, h0, zero_smul])
        have hu2_res : IsLocalRing.residue 𝒪 (u_O 2) ≠ 0 := by
          change u_bar 2 ≠ 0
          rw [← ht, Pi.smul_apply, smul_eq_mul]
          have hwm2 : w_m 2 = c35 := rfl
          rw [hwm2]
          exact mul_ne_zero ht_ne hc35
        have hu_ge1 (a : Fin 6) (ha : 3 ≤ (a : ℕ)) :
            (1 : WithTop ℤ) ≤ valK 𝒪 (algebraMap 𝒪 K (u_O a)) := by
          rw [valK_pos_iff_residue_eq_zero]
          change u_bar a = 0
          rw [← ht]
          have ha3 : a = 3 ∨ a = 4 ∨ a = 5 := by
            rcases (by omega : (a : ℕ) = 3 ∨ (a : ℕ) = 4 ∨ (a : ℕ) = 5) with ha' | ha' | ha'
            · exact Or.inl (Fin.ext ha')
            · exact Or.inr (Or.inl (Fin.ext ha'))
            · exact Or.inr (Or.inr (Fin.ext ha'))
          rcases ha3 with rfl | rfl | rfl <;> simp [w_m, hc25]
        have hu2_val : valK 𝒪 (algebraMap 𝒪 K (u_O 2)) = 0 := by
          have hnn := valK_algebraMap_nonneg 𝒪 (K := K) (u_O 2)
          have hnot1 : ¬ (1 : WithTop ℤ) ≤ valK 𝒪 (algebraMap 𝒪 K (u_O 2)) := by
            rwa [valK_pos_iff_residue_eq_zero]
          cases hv : valK 𝒪 (algebraMap 𝒪 K (u_O 2)) with
          | top => exact False.elim (hnot1 (hv ▸ le_top))
          | coe v =>
              rw [hv, ← WithTop.coe_zero, WithTop.coe_le_coe] at hnn
              rw [hv, ← WithTop.coe_one, WithTop.coe_le_coe] at hnot1
              rw [← WithTop.coe_zero, WithTop.coe_inj]; omega
        let T : Fin 6 → Fin 6 → K := fun i j ↦
          algebraMap 𝒪 K (coeffUpper H i j * (u_O i * u_O j))
        have hH_sum : algebraMap 𝒪 K (H u_O) = ∑ i : Fin 6, ∑ j ∈ Finset.Ici i, T i j := by
          conv_lhs => rw [← quadOfUpper_coeffUpper H, quadOfUpper_apply]
          simp only [map_sum, T, mul_assoc]
        let rest : K := ∑ i : Fin 6, ∑ j ∈ Finset.Ici i, if i = 2 ∧ j = 2 then 0 else T i j
        have hsplit : algebraMap 𝒪 K (H u_O) = T 2 2 + rest := by
          rw [hH_sum]
          have h22 : T 2 2 = ∑ i : Fin 6, ∑ j ∈ Finset.Ici i,
              if i = 2 ∧ j = 2 then T i j else 0 := by
            symm
            rw [Finset.sum_eq_single 2
              (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hi]) (by simp)]
            exact Finset.sum_eq_single 2 (fun j _ hj ↦ by simp [hj]) (by simp)
          conv_rhs => rw [h22, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
        have hT22 : valK 𝒪 (T 2 2) = 1 := by
          simp only [T, map_mul, valK_mul, h22_val, hu2_val, add_zero]
        have hrest : (2 : WithTop ℤ) ≤ valK 𝒪 rest := by
          refine le_valK_sum 𝒪 _ _ fun i _ ↦ le_valK_sum 𝒪 _ _ fun j hj ↦ ?_
          by_cases h22 : i = 2 ∧ j = 2
          · simp [h22]
          · simp only [h22, ↓reduceIte, T, map_mul, valK_mul]
            have hij : i ≤ j := Finset.mem_Ici.mp hj
            have h0c := valK_algebraMap_nonneg 𝒪 (K := K) (coeffUpper H i j)
            have h0i := valK_algebraMap_nonneg 𝒪 (K := K) (u_O i)
            have h0j := valK_algebraMap_nonneg 𝒪 (K := K) (u_O j)
            have hHtab := (caseTableHyp_def 𝒪 (K := K) 3 H).mp hH
            have h2a : (2 : WithTop ℤ) = 2 + (0 + 0) := rfl
            have h2b : (2 : WithTop ℤ) = 1 + (0 + 1) := rfl
            have h2c : (2 : WithTop ℤ) = 0 + (1 + 1) := rfl
            rcases Nat.lt_trichotomy (i : ℕ) 2 with hi2 | hi2 | hi2
            · by_cases hj4 : (j : ℕ) < 4
              · have hc2 : (caseTable 3 i j : WithTop ℤ) ≥ 2 := by
                  rw [ge_iff_le, ← WithTop.coe_ofNat]
                  exact WithTop.coe_le_coe.mpr (caseTable3_ge_two hi2 hj4)
                exact h2a ▸ add_le_add (hc2.trans (hHtab i j)) (add_le_add h0i h0j)
              · have hc1 : (caseTable 3 i j : WithTop ℤ) ≥ 1 := by
                  rw [ge_iff_le, ← WithTop.coe_one]
                  exact WithTop.coe_le_coe.mpr (caseTable3_ge_one hi2 hj4)
                exact h2b ▸ add_le_add (hc1.trans (hHtab i j))
                  (add_le_add h0i (hu_ge1 j (by omega)))
            · have hi' : i = 2 := Fin.ext hi2
              subst hi'
              have hj' : 2 ≤ (j : ℕ) := hij
              have hjne : (j : ℕ) ≠ 2 := fun h ↦ h22 ⟨rfl, Fin.ext h⟩
              have hj3 : j = 3 ∨ j = 4 ∨ j = 5 := by
                rcases (by omega : (j : ℕ) = 3 ∨ (j : ℕ) = 4 ∨ (j : ℕ) = 5) with h | h | h
                · exact Or.inl (Fin.ext h)
                · exact Or.inr (Or.inl (Fin.ext h))
                · exact Or.inr (Or.inr (Fin.ext h))
              rcases hj3 with rfl | rfl | rfl
              · have h23_val : (1 : WithTop ℤ) ≤ valK 𝒪 (algebraMap 𝒪 K (coeffUpper H 2 3)) := by
                  simpa [show caseTable 3 2 3 = 1 by decide] using hHtab 2 3
                exact h2b ▸ add_le_add h23_val (add_le_add h0i (hu_ge1 3 (by decide)))
              · exact h2b ▸ add_le_add
                  ((one_le_valK_coeffUpper_iff_redQuad (K := K) H 2 4).mpr hc24)
                  (add_le_add h0i (hu_ge1 4 (by decide)))
              · exact h2b ▸ add_le_add
                  ((one_le_valK_coeffUpper_iff_redQuad (K := K) H 2 5).mpr hc25)
                  (add_le_add h0i (hu_ge1 5 (by decide)))
            · exact h2c ▸ add_le_add h0c
                (add_le_add (hu_ge1 i (by omega)) (hu_ge1 j (by omega)))
        have hHu_val : valK 𝒪 (algebraMap 𝒪 K (H u_O)) = 1 := by
          rw [hsplit, valK_add_eq_left_of_lt 𝒪
            (by rw [hT22]; exact lt_of_lt_of_le (by decide) hrest), hT22]
        rw [map_mul Matrix.ProjGenLinGroup.mk, ← quadPGLAct_mul,
          ← mapQuad_algebraMap_quadGLOAct, op2Mat_def,
          valQuad_diagPi_nonneg_iff 𝒪 hπ] at hP
        have hP00 := hP 0 0
        have hwe00 : ((weightExp op2Weight 0 0 - 1 : ℤ) : WithTop ℤ) = 2 := by
          rw [weightExp_def, op2Weight_def]; decide
        have hc00 : coeffUpper (quadGLOAct H U) 0 0 =
            ((U.det⁻¹ : 𝒪ˣ) : 𝒪) * H u_O := by
          simp [coeffUpper_diag, quadGLOAct_apply, u_O]
        rw [hwe00, hc00, map_mul, valK_mul, valK_algebraMap_unit 𝒪 (U.det⁻¹ : 𝒪ˣ), zero_add,
          hHu_val] at hP00
        exact absurd hP00 (by decide)

private theorem case4_rank_le_two_of_c25_or_c35 {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (π : 𝒪) (hπ : Irreducible π)
    (ih : ∀ col' < 2, ∀ c' : Fin 8, (caseColumn c' : ℕ) = col' →
      ∀ H₀ : QuadraticForm 𝒪 (Fin 6 → 𝒪),
        CaseTableHyp 𝒪 (K := K) c' H₀ → NotEarlierCase 𝒪 (K := K) c' H₀ →
        MainAlgIter 𝒪 (K := K) π hπ col' H₀)
    {H : QuadraticForm 𝒪 (Fin 6 → 𝒪)} (hH : CaseTableHyp 𝒪 (K := K) 3 H)
    (hnot : NotEarlierCase 𝒪 (K := K) 3 H)
    (hr : rankQuad (redQuad 𝒪 H) ≤ 2)
    (hc24 : coeffUpper (redQuad 𝒪 H) 2 4 = 0)
    (hc34 : coeffUpper (redQuad 𝒪 H) 3 4 = 0)
    (h2535 : coeffUpper (redQuad 𝒪 H) 2 5 ≠ 0 ∨ coeffUpper (redQuad 𝒪 H) 3 5 ≠ 0) :
    MainAlgIter 𝒪 (K := K) π hπ 2 H := by
  by_cases hc35 : coeffUpper (redQuad 𝒪 H) 3 5 ≠ 0
  · exact case4_rank_le_two_of_c35_ne π hπ ih hH hnot hr hc24 hc34 hc35
  · have hc25 : coeffUpper (redQuad 𝒪 H) 2 5 ≠ 0 := h2535.resolve_right hc35
    rw [← mainAlgIter_revDualGLO_iff 𝒪 π hπ 2 H]
    have hdual_coeff := coeffUpper_redQuad_revDualGLO 𝒪 H
    have hc_sd : ∃ k : ℤ,
        ∀ i : Fin 4, -(caseWeights8 3 (Fin.revPerm i)) + k = caseWeights8 3 i :=
      ⟨2, fun i ↦ by fin_cases i <;> decide⟩
    exact case4_rank_le_two_of_c35_ne π hπ ih
      ((caseTableHyp_revDualGLO_iff 𝒪 hπ hc_sd H).mpr hH)
      ((notEarlierCase_revDualGLO_iff 𝒪 3 H).mpr hnot)
      (by simpa [revDualGLO_def] using hr)
      (hdual_coeff.2.1.mpr hc34)
      (hdual_coeff.2.2.1.mpr hc24)
      (mt hdual_coeff.2.2.2.2.mp hc25)

private theorem spanFin6_0123_le_kerQuad_case4 {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    {H : QuadraticForm 𝒪 (Fin 6 → 𝒪)} (hH : CaseTableHyp 𝒪 (K := K) 3 H)
    (hc24 : coeffUpper (redQuad 𝒪 H) 2 4 = 0)
    (hc34 : coeffUpper (redQuad 𝒪 H) 3 4 = 0)
    (hc25 : coeffUpper (redQuad 𝒪 H) 2 5 = 0)
    (hc35 : coeffUpper (redQuad 𝒪 H) 3 5 = 0) :
    spanFin6 {0, 1, 2, 3} ≤ kerQuad (redQuad 𝒪 H) := by
  refine spanFin6_le_kerQuad_of_coeffUpper (redQuad 𝒪 H) {0, 1, 2, 3} fun i hi j ↦ ?_
  have h0j (a b : Fin 6) (ha : a < 2) : coeffUpper (redQuad 𝒪 H) a b = 0 :=
    coeffUpper_redQuad_eq_zero_of_caseTableHyp hH
      (by fin_cases a <;> fin_cases b <;> simp only [Fin.isValue] at ha <;>
        first | exact absurd ha (by decide) | decide)
  obtain ⟨h22, h23, h33⟩ := case4_coeffUpper_lt2_zero hH
  fin_cases i <;> fin_cases j <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hi <;>
    first
    | exact absurd hi (by decide)
    | exact h0j _ _ (by decide)
    | (rw [coeffUpper_symm]; exact h0j _ _ (by decide))
    | exact h22
    | exact h23
    | (rw [coeffUpper_symm]; exact h23)
    | exact h33
    | exact hc24
    | exact hc34
    | exact hc25
    | exact hc35

private theorem codimOneIsotropicSet_spanFin6_0123 {k : Type*} [Field k] :
    codimOneIsotropicSet k (spanFin6 {0, 1, 2, 3}) = {alphaPlane k, betaPlane k} := by
  let V := spanFin6 (k := k) {0, 1, 2, 3}
  have hVdim : Module.finrank k V = 4 := by dsimp [V]; rw [finrank_spanFin6]; decide
  ext W; simp only [mem_codimOneIsotropicSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hle, hWdim, hiso⟩
    let ℓ₂ : (Fin 6 → k) →ₗ[k] k := LinearMap.proj 2
    let ℓ₃ : (Fin 6 → k) →ₗ[k] k := LinearMap.proj 3
    have hprod : ∀ v : V, ((kleinG k).restrict V) v =
        (ℓ₂.comp V.subtype) v * (ℓ₃.comp V.subtype) v := by
      rintro ⟨z, hz⟩
      have hz' := (mem_spanFin6_iff {0, 1, 2, 3} z).mp hz
      simp [kleinG_apply, ℓ₂, ℓ₃, hz' 4 (by decide), hz' 5 (by decide)]
    rcases le_ker_or_le_ker_of_forall_eq_mul ((kleinG k).restrict V)
        (ℓ₂.comp V.subtype) (ℓ₃.comp V.subtype) hprod (W.comap V.subtype)
        (hiso.restrict V) with h2 | h3
    · refine Or.inr (Submodule.eq_of_le_of_finrank_eq (fun z hz ↦ ?_)
        (by rw [finrank_betaPlane]; change Module.finrank k W + 1 = Module.finrank k V at hWdim;
            rw [hVdim] at hWdim; omega))
      have hzV := (mem_spanFin6_iff {0, 1, 2, 3} z).mp (hle hz)
      have hz2 : z 2 = 0 := LinearMap.mem_ker.mp (h2 (x := ⟨z, hle hz⟩) hz)
      exact (mem_betaPlane_iff z).mpr ⟨hz2, hzV 4 (by decide), hzV 5 (by decide)⟩
    · refine Or.inl (Submodule.eq_of_le_of_finrank_eq (fun z hz ↦ ?_)
        (by rw [finrank_alphaPlane]; change Module.finrank k W + 1 = Module.finrank k V at hWdim;
            rw [hVdim] at hWdim; omega))
      have hzV := (mem_spanFin6_iff {0, 1, 2, 3} z).mp (hle hz)
      have hz3 : z 3 = 0 := LinearMap.mem_ker.mp (h3 (x := ⟨z, hle hz⟩) hz)
      exact (mem_alphaPlane_iff z).mpr ⟨hz3, hzV 4 (by decide), hzV 5 (by decide)⟩
  · rintro (rfl | rfl)
    · refine ⟨fun z hz ↦ (mem_spanFin6_iff _ _).mpr fun i hi ↦ ?_,
        by rw [finrank_alphaPlane]; change 3 + 1 = Module.finrank k V; rw [hVdim],
        isTotallyIsotropic_alphaPlane k⟩
      rcases (mem_alphaPlane_iff z).mp hz with ⟨h3, h4, h5⟩
      fin_cases i <;> simp at hi <;> assumption
    · refine ⟨fun z hz ↦ (mem_spanFin6_iff _ _).mpr fun i hi ↦ ?_,
        by rw [finrank_betaPlane]; change 3 + 1 = Module.finrank k V; rw [hVdim],
        isTotallyIsotropic_betaPlane k⟩
      rcases (mem_betaPlane_iff z).mp hz with ⟨h2, h4, h5⟩
      fin_cases i <;> simp at hi <;> assumption

private theorem case4_rank_le_two_of_factors {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (π : 𝒪) (hπ : Irreducible π)
    (ih : ∀ col' < 2, ∀ c' : Fin 8, (caseColumn c' : ℕ) = col' →
      ∀ H₀ : QuadraticForm 𝒪 (Fin 6 → 𝒪),
        CaseTableHyp 𝒪 (K := K) c' H₀ → NotEarlierCase 𝒪 (K := K) c' H₀ →
        MainAlgIter 𝒪 (K := K) π hπ col' H₀)
    {H : QuadraticForm 𝒪 (Fin 6 → 𝒪)} (hH : CaseTableHyp 𝒪 (K := K) 3 H)
    (hr : rankQuad (redQuad 𝒪 H) ≤ 2) (hr0 : rankQuad (redQuad 𝒪 H) ≠ 0)
    (hc24 : coeffUpper (redQuad 𝒪 H) 2 4 = 0)
    (hc34 : coeffUpper (redQuad 𝒪 H) 3 4 = 0)
    (hc25 : coeffUpper (redQuad 𝒪 H) 2 5 = 0)
    (hc35 : coeffUpper (redQuad 𝒪 H) 3 5 = 0)
    (hfac_ex : ∃ ℓ m : (Fin 6 → IsLocalRing.ResidueField 𝒪) →ₗ[IsLocalRing.ResidueField 𝒪]
      IsLocalRing.ResidueField 𝒪, ℓ ≠ 0 ∧ ∀ z, redQuad 𝒪 H z = ℓ z * m z) :
    MainAlgIter 𝒪 (K := K) π hπ 2 H := by
  let k := IsLocalRing.ResidueField 𝒪
  let Q := redQuad 𝒪 H
  have hQ_ne : Q ≠ 0 := fun h0 ↦ hr0 ((rankQuad_eq_zero_iff_eq_zero Q).mpr h0)
  have hle_ker : spanFin6 {0, 1, 2, 3} ≤ kerQuad Q :=
    spanFin6_0123_le_kerQuad_case4 hH hc24 hc34 hc25 hc35
  have mk_U_of_factor (ℓ m : (Fin 6 → k) →ₗ[k] k) (hℓ : ℓ ≠ 0) (hfac : ∀ z, Q z = ℓ z * m z) :
      ∃ U : GL (Fin 4) 𝒪, CaseTableHyp 𝒪 (K := K) 3 (quadGLOAct H U) ∧
        (LinearMap.ker ℓ).comap
            (wedge2 (Matrix.GeneralLinearGroup.map (IsLocalRing.residue 𝒪) U).1).mulVecLin =
          spanFin6 {0, 1, 2, 3, 4} := by
    have hker_le := hle_ker.trans (kerQuad_le_ker_of_eq_mul Q hQ_ne hfac)
    have h03 (i : Fin 6) (hi : (i : ℕ) < 4) : ℓ (Pi.single i 1) = 0 := by
      rw [← LinearMap.mem_ker]
      refine hker_le ((mem_spanFin6_iff _ _).mpr fun j hj ↦ ?_)
      fin_cases i <;> fin_cases j <;>
        first | exact absurd hi (by decide) | exact absurd hj (by decide) | simp
    let a := ℓ (Pi.single 4 1)
    let b := ℓ (Pi.single 5 1)
    have hℓ_eq (z : Fin 6 → k) : ℓ z = a * z 4 + b * z 5 := by
      have hz : z = ∑ i : Fin 6, z i • Pi.single i (1 : k) := by
        ext p; simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
      conv_lhs => rw [hz, map_sum]
      simp only [map_smul, smul_eq_mul, Fin.sum_univ_six, h03 0 (by decide), h03 1 (by decide),
        h03 2 (by decide), h03 3 (by decide), mul_zero, zero_add]
      ring
    have hab : b ≠ 0 ∨ -a ≠ 0 := by
      by_contra! h0
      exact hℓ (LinearMap.ext fun z ↦ by
        simp [hℓ_eq z, h0.1, neg_eq_zero.mp h0.2])
    obtain ⟨M, hMdet, hM0, hM1⟩ := exists_det_ne_zero_col0 hab
    obtain ⟨A, hA⟩ := liftGL2 M hMdet
    let U := blockDiag121GL 1 A 1
    let U_bar := Matrix.GeneralLinearGroup.map (IsLocalRing.residue 𝒪) U
    refine ⟨U, caseTableHyp_blockDiag121GL 𝒪 hπ H 1 A 1 rfl hH, ?_⟩
    have hU_bar : U_bar = blockDiag121GL 1
        (Matrix.GeneralLinearGroup.mk'' M (isUnit_iff_ne_zero.mpr hMdet)) 1 := by
      simp [U_bar, U, hA]
    let w_ℓ : Fin 6 → k := ![b, -a, 0, 0, 0, 0]
    have hw_ℓ : wedge2 U_bar.1 *ᵥ Pi.single 0 1 = w_ℓ := by
      rw [hU_bar]; ext p; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_six]
      fin_cases p
      · simp [wedge2_apply, w_ℓ, hM0]
      · simp [wedge2_apply, w_ℓ, hM1]
      · simp [wedge2_apply, w_ℓ]
      · simp [wedge2_apply, w_ℓ]
      · simp [wedge2_apply, w_ℓ]
      · simp [wedge2_apply, w_ℓ]
    have hortho_ℓ : orthoG (LinearMap.ker ℓ) = Submodule.span k {w_ℓ} := by
      have hw_ne : w_ℓ ≠ 0 := fun h0 ↦ by
        rcases hab with hb | ha
        · exact hb (by simpa [w_ℓ] using congrFun h0 0)
        · exact ha (by simpa [w_ℓ] using congrFun h0 1)
      have hsub_o : Submodule.span k {w_ℓ} ≤ orthoG (LinearMap.ker ℓ) := by
        rw [Submodule.span_singleton_le_iff_mem, mem_orthoG_iff]
        intro z hz
        have hℓ0 : a * z 4 + b * z 5 = 0 := by simpa [hℓ_eq z] using LinearMap.mem_ker.mp hz
        rw [polar_kleinG]
        simpa [w_ℓ] using by linear_combination hℓ0
      have hdim_o : Module.finrank k (orthoG (LinearMap.ker ℓ)) = 1 := by
        obtain ⟨u, hu⟩ : ∃ u, ℓ u ≠ 0 := by by_contra! h; exact hℓ (LinearMap.ext h)
        have hrng : LinearMap.range ℓ = ⊤ := eq_top_iff.mpr fun c _ ↦
          ⟨(c * (ℓ u)⁻¹) • u, by simp [mul_assoc, inv_mul_cancel₀ hu]⟩
        have hrk := LinearMap.finrank_range_add_finrank_ker ℓ
        rw [hrng, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrk
        have := finrank_orthoG_add (LinearMap.ker ℓ); omega
      exact (Submodule.eq_of_le_of_finrank_eq hsub_o
        (by rw [finrank_span_singleton hw_ne, hdim_o])).symm
    have hortho_map : (Submodule.span k {Pi.single 0 (1 : k)}).map (wedge2 U_bar.1).mulVecLin =
        orthoG (LinearMap.ker ℓ) := by
      rw [hortho_ℓ, Submodule.map_span, Set.image_singleton, Matrix.mulVecLin_apply, hw_ℓ]
    have hmap_eq := congrArg orthoG hortho_map
    rw [orthoG_map_wedge2, ← orthoG_span04, orthoG_orthoG, orthoG_orthoG] at hmap_eq
    exact (comap_wedge2_eq_iff_map_eq U_bar (LinearMap.ker ℓ) _).mpr hmap_eq
  rw [mainAlgIter_succ]
  by_cases himm : ImmediateAccepts 𝒪 (K := K) π hπ H
  · exact Or.inl himm
  · refine Or.inr ⟨himm, ?_⟩
    obtain ⟨ℓ₀, m₀, hℓ₀, hfac₀⟩ := hfac_ex
    obtain ⟨U₀, hU₀_tab, hU₀_ker⟩ := mk_U_of_factor ℓ₀ m₀ hℓ₀ hfac₀
    have h2₀ := valQuad_op2Mat_nonneg_of_caseTableHyp3 hπ hU₀_tab
    let P₀ := Matrix.ProjGenLinGroup.mk
      (Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) U₀ * op2Mat 𝒪 π hπ.ne_zero)
    have h4 : Step4HasNonneg 𝒪 (K := K) π hπ.ne_zero H := by
      rw [step4HasNonneg_def]
      refine ⟨P₀, ?_, ?_⟩
      · rw [step4Candidates_def, Set.mem_ofPred_eq]
        refine ⟨by omega, ℓ₀, m₀, hℓ₀, hfac₀, ?_⟩
        rw [mem_toTrySet_orthoG_ker_iff 𝒪 π hπ.ne_zero hℓ₀]
        exact ⟨U₀, _, rfl, rfl, hU₀_ker⟩
      · dsimp only [P₀]
        rwa [map_mul Matrix.ProjGenLinGroup.mk, ← quadPGLAct_mul,
          ← mapQuad_algebraMap_quadGLOAct]
    simp only [h4, ↓reduceIte]
    intro P hP hmin
    rw [step4MinRankP_def] at hmin
    have hm1 := hmin.1
    rw [step4Candidates_def, Set.mem_ofPred_eq] at hm1
    obtain ⟨_, ℓ', m', hℓ', hfac', hPmem⟩ := hm1
    obtain ⟨U', hU'_tab, hU'_ker⟩ := mk_U_of_factor ℓ' m' hℓ' hfac'
    exact case4_op2_from_gl π hπ ih hU'_tab hU'_ker hP hPmem

private theorem case4_rank_le_two_of_irred {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (π : 𝒪) (hπ : Irreducible π)
    (ih : ∀ col' < 2, ∀ c' : Fin 8, (caseColumn c' : ℕ) = col' →
      ∀ H₀ : QuadraticForm 𝒪 (Fin 6 → 𝒪),
        CaseTableHyp 𝒪 (K := K) c' H₀ → NotEarlierCase 𝒪 (K := K) c' H₀ →
        MainAlgIter 𝒪 (K := K) π hπ col' H₀)
    {H : QuadraticForm 𝒪 (Fin 6 → 𝒪)} (hH : CaseTableHyp 𝒪 (K := K) 3 H)
    (hr : rankQuad (redQuad 𝒪 H) ≤ 2) (hr0 : rankQuad (redQuad 𝒪 H) ≠ 0)
    (hc24 : coeffUpper (redQuad 𝒪 H) 2 4 = 0)
    (hc34 : coeffUpper (redQuad 𝒪 H) 3 4 = 0)
    (hc25 : coeffUpper (redQuad 𝒪 H) 2 5 = 0)
    (hc35 : coeffUpper (redQuad 𝒪 H) 3 5 = 0)
    (hirr : ¬ ∃ ℓ m : (Fin 6 → IsLocalRing.ResidueField 𝒪) →ₗ[IsLocalRing.ResidueField 𝒪]
      IsLocalRing.ResidueField 𝒪, ℓ ≠ 0 ∧ ∀ z, redQuad 𝒪 H z = ℓ z * m z) :
    MainAlgIter 𝒪 (K := K) π hπ 2 H := by
  let k := IsLocalRing.ResidueField 𝒪
  let Q := redQuad 𝒪 H
  have hr2 : rankQuad Q = 2 := by
    have hne1 : rankQuad Q ≠ 1 := fun h1 ↦ by
      obtain ⟨ℓ, c, hℓ, _, hform⟩ := kerQuad_rankQuad_eq_one_exists_sq Q h1
      refine hirr ⟨c.1 • ℓ, ℓ, fun h0 ↦ hℓ (LinearMap.ext fun z ↦ ?_), fun z ↦ ?_⟩
      · have hz := congrFun (congrArg DFunLike.coe h0) z
        simpa [c.ne_zero] using hz
      · rw [show (redQuad 𝒪 H) z = Q z from rfl, hform z]
        simp only [LinearMap.smul_apply, smul_eq_mul]; ring
    dsimp only [Q] at hne1 ⊢
    omega
  have hle4 : spanFin6 {0, 1, 2, 3} ≤ kerQuad Q :=
    spanFin6_0123_le_kerQuad_case4 hH hc24 hc34 hc25 hc35
  have hker_eq : kerQuad Q = spanFin6 {0, 1, 2, 3} := by
    refine (Submodule.eq_of_le_of_finrank_eq hle4 ?_).symm
    have h4 : Module.finrank k (spanFin6 (k := k) {0, 1, 2, 3}) = 4 := by
      rw [finrank_spanFin6]; decide
    have := finrank_kerQuad_add_rankQuad_eq_six Q
    change Module.finrank k (kerQuad Q) + rankQuad Q = 6 at this
    rw [hr2] at this
    dsimp only [k, Q] at h4 this ⊢
    omega
  have hsub5 : step5Subspaces k Q = {alphaPlane k, betaPlane k} := by
    rw [step5Subspaces_of_rankQuad_eq_two Q hr2, hker_eq]
    exact codimOneIsotropicSet_spanFin6_0123
  rw [mainAlgIter_succ]
  by_cases himm : ImmediateAccepts 𝒪 (K := K) π hπ H
  · exact Or.inl himm
  · refine Or.inr ⟨himm, ?_⟩
    have hn4 : ¬ Step4HasNonneg 𝒪 (K := K) π hπ.ne_zero H := by
      intro h4
      rw [step4HasNonneg_def] at h4
      obtain ⟨P, hPmem, _⟩ := h4
      rw [step4Candidates_def, Set.mem_ofPred_eq] at hPmem
      rcases hPmem with ⟨_, ℓ, m, hℓ, hfac, _⟩
      exact hirr ⟨ℓ, m, hℓ, hfac⟩
    have h1 := valQuad_op1Mat_nonneg_of_caseTableHyp3 hπ hH
    have h5 : Step5HasNonneg 𝒪 (K := K) π hπ.ne_zero H := by
      rw [step5HasNonneg_def]
      refine ⟨Matrix.ProjGenLinGroup.mk (op1Mat 𝒪 π hπ.ne_zero), ?_, h1⟩
      rw [step5Candidates_def, Set.mem_ofPred_eq, hsub5]
      exact ⟨Or.inl hr2, alphaPlane k, Set.mem_insert _ _,
        (mem_toTrySet_iff _ _ _ _ _).mpr ⟨.op1, 1, op1Mat 𝒪 π hπ.ne_zero, rfl,
          isToTryTrans_one_alphaPlane 𝒪 π hπ.ne_zero⟩⟩
    simp only [hn4, ↓reduceIte, h5]
    intro P hP hmin
    obtain ⟨W, hW, hPW⟩ := exists_mem_toTrySet_of_step5MinRankP hmin
    rw [hsub5, Set.mem_insert_iff, Set.mem_singleton_iff] at hW
    rcases hW with rfl | rfl
    · exact case4_finish_alphaPlane π hπ ih hH hP hPW
    · exact case4_finish_betaPlane π hπ ih hH hP hPW

/-- **Section 5, Case 4**: any minimal Case 4 form (`c = 3`, `w = (0, 1, 1, 2)`) is accepted in
`fuel = 2` iterations. -/
theorem case4_mainAlgIter (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (π : 𝒪) (hπ : Irreducible π)
    (ih : ∀ col' < 2, ∀ c' : Fin 8, (caseColumn c' : ℕ) = col' →
      ∀ H₀ : QuadraticForm 𝒪 (Fin 6 → 𝒪),
        CaseTableHyp 𝒪 (K := K) c' H₀ → NotEarlierCase 𝒪 (K := K) c' H₀ →
        MainAlgIter 𝒪 (K := K) π hπ col' H₀)
    (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) (hH : CaseTableHyp 𝒪 (K := K) 3 H)
    (hnot : NotEarlierCase 𝒪 (K := K) 3 H) :
    MainAlgIter 𝒪 (K := K) π hπ 2 H := by
  let k := IsLocalRing.ResidueField 𝒪
  have hle_01 : spanFin6 {0, 1} ≤ kerQuad (redQuad 𝒪 H) := case4_spanFin6_01_le_kerQuad hH
  have hr_le : rankQuad (redQuad 𝒪 H) ≤ 4 := by
    have hr := rankQuad_le_of_spanFin6_le_kerQuad (redQuad 𝒪 H) {0, 1} hle_01
    have hc : ({0, 1} : Finset (Fin 6)).card = 2 := by decide
    omega
  have hr_ne : rankQuad (redQuad 𝒪 H) ≠ 0 := not_caseTable0_of_notEarlier (by decide) hnot
  by_cases hr4 : rankQuad (redQuad 𝒪 H) = 4
  · rw [mainAlgIter_succ]
    refine Or.inr ⟨not_immediateAccepts_of_rank_ge_three π hπ (by omega), ?_⟩
    have hn4 : ¬ Step4HasNonneg 𝒪 (K := K) π hπ.ne_zero H :=
      not_step4HasNonneg_of_rank_ge_three π hπ.ne_zero (by omega)
    have hker_eq : kerQuad (redQuad 𝒪 H) = spanFin6 {0, 1} := by
      refine (Submodule.eq_of_le_of_finrank_eq hle_01 ?_).symm
      rw [finrank_spanFin6]
      have hcard : ({0, 1} : Finset (Fin 6)).card = 2 := by decide
      have := finrank_kerQuad_add_rankQuad_eq_six (redQuad 𝒪 H)
      change Module.finrank k (kerQuad (redQuad 𝒪 H)) + rankQuad (redQuad 𝒪 H) = 6 at this
      rw [hr4] at this
      rw [hcard]
      dsimp only [k] at this ⊢
      omega
    have hiso01 : QuadraticMap.IsTotallyIsotropic (kleinG k) (spanFin6 {0, 1}) := by
      rw [QuadraticMap.isTotallyIsotropic_iff]; intro z hz
      have hz' := (mem_spanFin6_iff {0, 1} z).mp hz
      simp [kleinG_apply, hz' 2 (by decide), hz' 4 (by decide), hz' 5 (by decide)]
    have hsub5 : step5Subspaces k (redQuad 𝒪 H) =
        {Submodule.span k {Pi.single 0 1, Pi.single 1 1}} := by
      rw [step5Subspaces_of_isTotallyIsotropic (hker_eq ▸ hiso01), hker_eq, spanFin6_def]
      congr 2; ext; simp
    have h1 := valQuad_op1Mat_nonneg_of_caseTableHyp3 hπ hH
    have h5 : Step5HasNonneg 𝒪 (K := K) π hπ.ne_zero H := by
      rw [step5HasNonneg_def]
      refine ⟨Matrix.ProjGenLinGroup.mk (op1Mat 𝒪 π hπ.ne_zero), ?_, h1⟩
      rw [step5Candidates_def, Set.mem_ofPred_eq, hsub5]
      exact ⟨Or.inr (Or.inr (Or.inl hr4)), _, Set.mem_singleton _,
        (mem_toTrySet_iff _ _ _ _ _).mpr ⟨.op1, 1, op1Mat 𝒪 π hπ.ne_zero, rfl,
          isToTryTrans_one_span_e01_op1 𝒪 π hπ.ne_zero⟩⟩
    simp only [hn4, ↓reduceIte, h5]
    intro P hP hmin
    obtain ⟨W, hW, hPW⟩ := exists_mem_toTrySet_of_step5MinRankP hmin
    rw [hsub5, Set.mem_singleton_iff] at hW; subst hW
    exact case4_finish_span_e01 π hπ ih hH hP hPW
  · obtain ⟨B, hB, hc24, hc34⟩ :=
      case4_exists_blockDiag121_vanish_col4 π hπ hH (by omega)
    rw [← mainAlgIter_quadGLOAct_iff 𝒪 π hπ 2 H B]
    have hnotB : NotEarlierCase 𝒪 (K := K) 3 (quadGLOAct H B) :=
      (notEarlierCase_quadGLOAct 𝒪 3 H B).mpr hnot
    have hrB : rankQuad (redQuad 𝒪 (quadGLOAct H B)) = rankQuad (redQuad 𝒪 H) :=
      rankQuad_redQuad_quadGLOAct 𝒪 H B
    by_cases hr3 : rankQuad (redQuad 𝒪 (quadGLOAct H B)) = 3
    · exact case4_rank3 π hπ ih hB hr3 hc24 hc34
    · have hr2 : rankQuad (redQuad 𝒪 (quadGLOAct H B)) ≤ 2 := by omega
      have hr0 : rankQuad (redQuad 𝒪 (quadGLOAct H B)) ≠ 0 := by omega
      by_cases h2535 : coeffUpper (redQuad 𝒪 (quadGLOAct H B)) 2 5 ≠ 0 ∨
          coeffUpper (redQuad 𝒪 (quadGLOAct H B)) 3 5 ≠ 0
      · exact case4_rank_le_two_of_c25_or_c35 π hπ ih hB hnotB hr2 hc24 hc34 h2535
      · push Not at h2535
        by_cases hfac_ex : ∃ ℓ m : (Fin 6 → k) →ₗ[k] k,
            ℓ ≠ 0 ∧ ∀ z, redQuad 𝒪 (quadGLOAct H B) z = ℓ z * m z
        · exact case4_rank_le_two_of_factors π hπ ih hB hr2 hr0 hc24 hc34
            h2535.1 h2535.2 hfac_ex
        · exact case4_rank_le_two_of_irred π hπ ih hB hr2 hr0 hc24 hc34
            h2535.1 h2535.2 hfac_ex

end Case4Subcases

end Papers.arxiv_2309_06220
