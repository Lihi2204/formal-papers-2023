/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masao Okazaki, Kaoru Sano, "Northcott
   numbers for generalized weighted Weil heights", arXiv:2308.03981,
   https://arxiv.org/abs/2308.03981, DOI: https://doi.org/10.4064/aa230919-9-7. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2308.03981/README.md.
-/

public import Papers.arxiv_2308_03981.MatrixHeight

import Mathlib.Algebra.Module.PID
import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.AdjoinRoot
import TauCeti.NumberTheory.Height.FiniteOrder

/-!
# Section 5 Spectral Degree Bound and Lower Northcott Bound (`arxiv-2308.03981`)

This module formalizes the algebraic and finiteness ingredients of Section 5 (`\label{s}`) of Masao
Okazaki and Kaoru Sano, *Northcott numbers for generalized weighted Weil heights*
(`arXiv:2308.03981`, DOI `10.4064/aa230919-9-7`):

* The Section 5 remark example showing that `matDeg` is not invariant under similarity
  (`conjRel_deg_example`).
* Lemma `\label{deg vs deg}` bounding the projective eigenvalue degree by `n! · deg([A]_conj)`
  (`projDeg_eigenvalues_le_factorial_mul_conjDeg`).
* Finiteness of projective conjugacy classes over `AlgebraicClosure ℚ` whose eigenvalues (or
  eigenvalue ratios) lie in a given finite set, proved via the structure theorem for finitely
  generated torsion modules over the PID `(AlgebraicClosure ℚ)[X]`
  (`finite_conjMat_of_eigenvalues_mem`, `finite_conjMat_nilpotent`,
  `finite_conjMat_of_eigenvalues_div_mem`).
* Eigenvalue and eigenvalue-ratio degree bounds over subfields `L ⊆ AlgebraicClosure ℚ`
  (`eigenvalues_mem_boundedDegreeSet`, `eigenvalues_div_mem_boundedDegreeSet`).
* The general height-ball finiteness and lower Northcott-number bound for `Conj(M_n(L))` with
  respect to `weightedSpectralHeight w` (`finite_heightBall_conjMatSet_of_boundedDegree`,
  `northcottNumber_boundedDegree_div_factorial_le_conjMatSet`), feeding into the left inequality
  of Proposition `\label{spectral}`.

## Source correspondence

* `main.tex` (`arXiv:2308.03981`), Section 5 (`\label{s}`):
  * Remark example on `deg(A) < deg(B)` for `A ∼_conj B`: `conjRel_deg_example_of_sq`,
    `conjRel_deg_example`.
  * Lemma (`\label{deg vs deg}`): `projDeg_eigenvalues_le_factorial_mul_matDeg`,
    `projDeg_eigenvalues_le_factorial_mul_conjDeg`.
  * Proof of Proposition (`\label{spectral}`), left inequality:
    `finite_conjMat_of_eigenvalues_mem`, `finite_conjMat_nilpotent`,
    `finite_conjMat_of_eigenvalues_div_mem`, `eigenvalues_mem_boundedDegreeSet`,
    `eigenvalues_div_mem_boundedDegreeSet`, `finite_heightBall_conjMatSet_of_boundedDegree`,
    `northcottNumber_boundedDegree_div_factorial_le_conjMatSet`.
-/

public section

namespace Papers.arxiv_2308_03981

open DirectSum Filter Height IntermediateField Matrix Module NumberField Polynomial

/-! ### Section 5 remark example: `matDeg` is not conjugacy-invariant -/

private theorem deg_eq_two_of_sq_eq_neg_one {I : AlgebraicClosure ℚ} (hI : I ^ 2 = -1) :
    deg I = 2 := by
  have hle : deg I ≤ 2 := by
    rw [deg_eq_minpoly_natDegree]
    have hne : (X ^ 2 + 1 : ℚ[X]) ≠ 0 := by
      intro h0
      have h1 := congrArg (Polynomial.eval 0) h0
      norm_num at h1
    have haev : Polynomial.aeval I (X ^ 2 + 1 : ℚ[X]) = 0 := by
      simp [Polynomial.aeval_def, hI]
    exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ I haev) hne).trans (by compute_degree!)
  have hne1 : deg I ≠ 1 := by
    intro h1
    rw [deg_def] at h1
    have hbot : IntermediateField.adjoin ℚ ({I} : Set (AlgebraicClosure ℚ)) = ⊥ :=
      IntermediateField.finrank_eq_one_iff.mp h1
    have hmem : I ∈ (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) :=
      hbot ▸ IntermediateField.mem_adjoin_simple_self ℚ I
    obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hmem
    have hq2 : ((q ^ 2 + 1 : ℚ) : AlgebraicClosure ℚ) = 0 := by
      push_cast
      rw [show (q : AlgebraicClosure ℚ) = I from hq, hI]
      ring
    have hq0 : q ^ 2 + 1 = 0 := by exact_mod_cast hq2
    nlinarith [sq_nonneg q]
  have hpos : 1 ≤ deg I := one_le_deg I
  omega

/-- For any square root `I` of `-1` in `AlgebraicClosure ℚ`, the matrices
`A = !![1, 1; -1, 1]` and `B = !![1 + I, 0; 0, 1 - I]` satisfy `ConjRel 2 A B`,
`matDeg A = 1`, and `matDeg B = 2`. -/
theorem conjRel_deg_example_of_sq {I : AlgebraicClosure ℚ} (hI : I ^ 2 = -1) :
    let A : Matrix (Fin 2) (Fin 2) (AlgebraicClosure ℚ) := !![1, 1; -1, 1]
    let B : Matrix (Fin 2) (Fin 2) (AlgebraicClosure ℚ) := !![1 + I, 0; 0, 1 - I]
    ConjRel 2 A B ∧ matDeg A = 1 ∧ matDeg B = 2 ∧ matDeg A < matDeg B := by
  intro A B
  have htwo : (2 : AlgebraicClosure ℚ) ≠ 0 := by norm_num
  have h1I : (1 : AlgebraicClosure ℚ) + I ≠ 0 := by
    intro h
    have hIneg : I = -1 := eq_neg_of_add_eq_zero_right h
    rw [hIneg] at hI
    norm_num at hI
  let P : Matrix.GeneralLinearGroup (Fin 2) (AlgebraicClosure ℚ) :=
    { val := !![1, 1; I, -I]
      inv := !![(2 : AlgebraicClosure ℚ)⁻¹, -I * (2 : AlgebraicClosure ℚ)⁻¹;
        (2 : AlgebraicClosure ℚ)⁻¹, I * (2 : AlgebraicClosure ℚ)⁻¹]
      val_inv := by
        rw [Matrix.mul_fin_two]
        ext i j
        fin_cases i <;> fin_cases j <;> simp <;> field_simp [htwo] <;>
          (try rw [hI]) <;> ring
      inv_val := by
        rw [Matrix.mul_fin_two]
        ext i j
        fin_cases i <;> fin_cases j <;> simp <;> field_simp [htwo] <;>
          rw [hI] <;> ring }
  have hconj : ConjRel 2 A B := by
    rw [conjRel_def]
    refine ⟨P, 1, ?_⟩
    rw [Units.val_one, one_smul]
    change B = !![(2 : AlgebraicClosure ℚ)⁻¹, -I * (2 : AlgebraicClosure ℚ)⁻¹;
      (2 : AlgebraicClosure ℚ)⁻¹, I * (2 : AlgebraicClosure ℚ)⁻¹] *
      !![1, 1; -1, 1] * !![1, 1; I, -I]
    rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B] <;> field_simp [htwo] <;>
      ring_nf <;> rw [hI] <;> ring
  have hdegA : matDeg A = 1 := by
    rw [matDeg_def,
      Height.projDeg_of_ne_zero (i := (0, 0)) (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ))
        (by simp [A])]
    have hbot : IntermediateField.adjoin (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ))
        (Set.range fun p : Fin 2 × Fin 2 ↦ A p.1 p.2 / A 0 0) = ⊥ := by
      rw [eq_bot_iff, IntermediateField.adjoin_le_iff]
      rintro _ ⟨⟨i, j⟩, rfl⟩
      fin_cases i <;> fin_cases j <;> simp [A, one_mem]
    rw [hbot, IntermediateField.finrank_bot]
  have hdegB : matDeg B = 2 := by
    have hBdiag : B = Matrix.diagonal ![1 + I, 1 - I] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [B]
    have hscale : (![1 + I, 1 - I] : Fin 2 → AlgebraicClosure ℚ) = (1 + I) • ![1, -I] := by
      ext i; fin_cases i
      · simp
      · simp only [Pi.smul_apply, smul_eq_mul]
        change 1 - I = (1 + I) * (-I)
        linear_combination hI
    have hrange : Set.range (![1, -I] : Fin 2 → AlgebraicClosure ℚ) =
        Set.range (![-I, 1] : Fin 2 → AlgebraicClosure ℚ) := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩; fin_cases i
        · exact ⟨1, rfl⟩
        · exact ⟨0, rfl⟩
      · rintro ⟨i, rfl⟩; fin_cases i
        · exact ⟨1, rfl⟩
        · exact ⟨0, rfl⟩
    rw [hBdiag, matDeg_diagonal, hscale, Height.projDeg_smul _ h1I,
      projDeg_eq_of_range_eq _ hrange, ← deg_eq_projDeg_pair_one, deg_neg,
      deg_eq_two_of_sq_eq_neg_one hI]
  exact ⟨hconj, hdegA, hdegB, by omega⟩

/-- Remark example in Section 5 (`arXiv:2308.03981`): there exist `I ∈ ℚ̄` with `I ^ 2 = -1` and
projectively conjugate `2 × 2` matrices `A, B` with `matDeg A = 1 < 2 = matDeg B`. -/
theorem conjRel_deg_example :
    ∃ I : AlgebraicClosure ℚ, I ^ 2 = -1 ∧
      let A : Matrix (Fin 2) (Fin 2) (AlgebraicClosure ℚ) := !![1, 1; -1, 1]
      let B : Matrix (Fin 2) (Fin 2) (AlgebraicClosure ℚ) := !![1 + I, 0; 0, 1 - I]
      ConjRel 2 A B ∧ matDeg A = 1 ∧ matDeg B = 2 ∧ matDeg A < matDeg B := by
  have hdeg : (X ^ 2 + 1 : (AlgebraicClosure ℚ)[X]).degree ≠ 0 := by
    have hd : (X ^ 2 + 1 : (AlgebraicClosure ℚ)[X]).degree = 2 := by compute_degree!
    rw [hd]; decide
  obtain ⟨I, hI⟩ := IsAlgClosed.exists_root (X ^ 2 + 1 : (AlgebraicClosure ℚ)[X]) hdeg
  have hI2 : I ^ 2 = -1 := by
    simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one] at hI
    exact eq_neg_of_add_eq_zero_left hI
  exact ⟨I, hI2, conjRel_deg_example_of_sq hI2⟩

/-! ### Lemma 5.1 (`\label{deg vs deg}`): eigenvalue projective degree bound -/

private def restrictScalarsLinearEquiv {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    (K₁ : IntermediateField K Ω) (E : IntermediateField K₁ Ω) :
    (E.restrictScalars K) ≃ₗ[K] E where
  toFun x := x
  invFun x := x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

private theorem finrank_restrictScalars_eq_mul {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    (K₁ : IntermediateField K Ω) (E : IntermediateField K₁ Ω) :
    Module.finrank K (E.restrictScalars K) = Module.finrank K K₁ * Module.finrank K₁ E := by
  rw [(restrictScalarsLinearEquiv K₁ E).finrank_eq, Module.finrank_mul_finrank K K₁ E]

private theorem finiteDimensional_restrictScalars {K Ω : Type*} [Field K] [Field Ω]
    [Algebra K Ω] (K₁ : IntermediateField K Ω) (E : IntermediateField K₁ Ω)
    [FiniteDimensional K K₁] [FiniteDimensional K₁ E] :
    FiniteDimensional K (E.restrictScalars K) :=
  have : Module.Finite K E := Module.Finite.trans K₁ E
  Module.Finite.equiv (restrictScalarsLinearEquiv K₁ E).symm

private theorem restrictScalars_adjoin_bot_le {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    {S : Set Ω} {E : IntermediateField K Ω} (hSE : S ⊆ E) :
    (IntermediateField.adjoin (⊥ : IntermediateField K Ω) S).restrictScalars K ≤ E := by
  rw [IntermediateField.restrictScalars_adjoin, IntermediateField.adjoin_le_iff]
  rintro x (hx | hx)
  · exact (bot_le : (⊥ : IntermediateField K Ω) ≤ E) hx
  · exact hSE hx

private theorem finrank_le_of_le {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    {F E : IntermediateField K Ω} [FiniteDimensional K E] (h : F ≤ E) :
    Module.finrank K F ≤ Module.finrank K E :=
  Submodule.finrank_mono (show F.toSubmodule ≤ E.toSubmodule from h)

private theorem finrank_adjoin_roots_le_factorial.{u} {d : ℕ} :
    ∀ {Ω : Type u} [Field Ω] {K : Type u} [Field K] [Algebra K Ω] {f : K[X]},
      f ≠ 0 → f.natDegree ≤ d → ∀ {S : Finset Ω},
      (∀ α ∈ S, Polynomial.aeval α f = 0) →
      Module.finrank K (IntermediateField.adjoin K (S : Set Ω)) ≤ d.factorial := by
  induction d with
  | zero =>
    intro Ω _ K _ _ f hf hdeg S hS
    have hSempty : S = ∅ := by
      ext α
      simp only [Finset.notMem_empty, iff_false]
      intro hα
      have h0 : f.natDegree = 0 := Nat.eq_zero_of_le_zero hdeg
      have hfC : f = C (f.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0
      have hc0 : f.coeff 0 ≠ 0 := by intro hc; apply hf; rw [hfC, hc, map_zero]
      have hev := hS α hα
      rw [hfC, Polynomial.aeval_C] at hev
      exact hc0 ((algebraMap K Ω).injective (by simpa using hev))
    rw [hSempty, Finset.coe_empty, IntermediateField.adjoin_empty, IntermediateField.finrank_bot]
    exact le_rfl
  | succ m ih =>
    intro Ω _ K _ _ f hf hdeg S hS
    classical
    rcases S.eq_empty_or_nonempty with rfl | ⟨α, hα⟩
    · rw [Finset.coe_empty, IntermediateField.adjoin_empty, IntermediateField.finrank_bot]
      exact Nat.factorial_pos _
    have hα_int : IsIntegral K α := isAlgebraic_iff_isIntegral.mp ⟨f, hf, hS α hα⟩
    let K₁ : IntermediateField K Ω := IntermediateField.adjoin K ({α} : Set Ω)
    have hfinK₁ : Module.finrank K K₁ ≤ m + 1 := by
      rw [IntermediateField.adjoin.finrank hα_int]
      exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd K α (hS α hα)) hf).trans hdeg
    let α₁ : K₁ := ⟨α, IntermediateField.mem_adjoin_simple_self K α⟩
    let f₁ : K₁[X] := f.map (algebraMap K K₁)
    have hf₁_ne : f₁ ≠ 0 := by
      intro h0
      exact hf (Polynomial.map_injective (algebraMap K K₁) (algebraMap K K₁).injective
        (by simpa [f₁] using h0))
    have hf₁_deg : f₁.natDegree = f.natDegree :=
      Polynomial.natDegree_map_eq_of_injective (algebraMap K K₁).injective f
    have hα₁_root : f₁.IsRoot α₁ := by
      apply (algebraMap K₁ Ω).injective
      rw [map_zero, ← Polynomial.eval_map_apply, Polynomial.map_map,
        ← IsScalarTower.algebraMap_eq K K₁ Ω, Polynomial.eval_map_algebraMap]
      exact hS α hα
    obtain ⟨g, hg⟩ := Polynomial.dvd_iff_isRoot.mpr hα₁_root
    have hg_ne : g ≠ 0 := fun h0 ↦ hf₁_ne (by rw [hg, h0, mul_zero])
    have hg_deg : g.natDegree ≤ m := by
      have h1 : f₁.natDegree = (X - C α₁).natDegree + g.natDegree := by
        rw [hg, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero α₁) hg_ne]
      rw [hf₁_deg, Polynomial.natDegree_X_sub_C] at h1
      omega
    have hS'_roots : ∀ β ∈ S.erase α, Polynomial.aeval β g = 0 := by
      intro β hβ
      have hβα : β ≠ α := (Finset.mem_erase.mp hβ).1
      have hβS : β ∈ S := (Finset.mem_erase.mp hβ).2
      have hprod : Polynomial.aeval β ((X - C α₁) * g) = 0 := by
        rw [← hg, Polynomial.aeval_map_algebraMap]
        exact hS β hβS
      rw [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at hprod
      exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hβα)
    let E : IntermediateField K₁ Ω := IntermediateField.adjoin K₁ ((S.erase α : Finset Ω) : Set Ω)
    have hfinE : Module.finrank K₁ E ≤ m.factorial := ih hg_ne hg_deg hS'_roots
    have hE_eq : E.restrictScalars K = IntermediateField.adjoin K (S : Set Ω) := by
      dsimp only [E, K₁]
      rw [IntermediateField.adjoin_adjoin_left]
      congr 1
      ext y
      simp only [Set.mem_union, Set.mem_singleton_iff, Finset.mem_coe, Finset.mem_erase]
      exact ⟨fun h ↦ h.elim (fun hy ↦ hy ▸ hα) And.right,
        fun hy ↦ if hya : y = α then Or.inl hya else Or.inr ⟨hya, hy⟩⟩
    rw [← hE_eq, finrank_restrictScalars_eq_mul K₁ E, Nat.factorial_succ]
    exact Nat.mul_le_mul hfinK₁ hfinE

private theorem finrank_bot_eq_finrank_rat
    (F : IntermediateField (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) (AlgebraicClosure ℚ)) :
    Module.finrank (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) F =
      Module.finrank ℚ (F.restrictScalars ℚ) := by
  rw [finrank_restrictScalars_eq_mul (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) F,
    IntermediateField.finrank_bot, one_mul]

/-- Matrix-representative form of Lemma 5.1 (`\label{deg vs deg}`):
`deg(λ_1^(A), ..., λ_n^(A)) ≤ n! · deg(A)` for all `A ∈ M_n(ℚ̄)`. -/
theorem projDeg_eigenvalues_le_factorial_mul_matDeg {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ)) :
    Height.projDeg (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) (eigenvalues A) ≤
      n.factorial * matDeg A := by
  classical
  by_cases hA : A = 0
  · subst hA
    have h0 : eigenvalues (0 : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ)) = 0 := funext fun i ↦ by
      have hmem : n ≠ 0 ∧ eigenvalues (0 : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ)) i = 0 := by
        simpa [Matrix.charpoly_zero] using
          eigenvalues_mem_roots (0 : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ)) i
      exact hmem.2
    rw [h0, Height.projDeg_zero, matDeg_zero, mul_one]
    exact Nat.factorial_pos n
  have hex : ∃ i₀ j₀ : Fin n, A i₀ j₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hA (Matrix.ext hall)
  obtain ⟨i₀, j₀, hAij⟩ := hex
  let c : (AlgebraicClosure ℚ)ˣ := Units.mk0 (A i₀ j₀)⁻¹ (inv_ne_zero hAij)
  let A' : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ) := (c : AlgebraicClosure ℚ) • A
  have hA'1 : A' i₀ j₀ = 1 := by simp [A', c, inv_mul_cancel₀ hAij]
  have hrel : ConjRel n A A' := by rw [conjRel_def]; exact ⟨1, c, by simp [A']⟩
  rw [projDeg_eigenvalues_of_conjRel _ hrel, ← matDeg_smul A c.ne_zero]
  change Height.projDeg (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) (eigenvalues A') ≤
    n.factorial * matDeg A'
  let K : IntermediateField ℚ (AlgebraicClosure ℚ) :=
    IntermediateField.adjoin ℚ (Set.range fun p : Fin n × Fin n ↦ A' p.1 p.2)
  have hfinK : FiniteDimensional ℚ K :=
    IntermediateField.finiteDimensional_adjoin fun _ _ ↦ isIntegral_qbar _
  have hmatDeg_K : matDeg A' = Module.finrank ℚ K := by
    rw [matDeg_def,
      Height.projDeg_of_ne_zero (i := (i₀, j₀)) (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ))
        (by rw [hA'1]; exact one_ne_zero),
      finrank_bot_eq_finrank_rat]
    have hKeq : (IntermediateField.adjoin (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ))
        (Set.range fun p : Fin n × Fin n ↦ A' p.1 p.2 / A' i₀ j₀)).restrictScalars ℚ = K := by
      refine le_antisymm ?_ ?_
      · refine restrictScalars_adjoin_bot_le ?_
        rintro _ ⟨p, rfl⟩
        dsimp only
        rw [hA'1, div_one]
        exact IntermediateField.subset_adjoin ℚ _ ⟨p, rfl⟩
      · rw [IntermediateField.adjoin_le_iff]
        rintro _ ⟨p, rfl⟩
        change A' p.1 p.2 ∈ IntermediateField.adjoin
          (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ))
          (Set.range fun q : Fin n × Fin n ↦ A' q.1 q.2 / A' i₀ j₀)
        have hmem : A' p.1 p.2 / A' i₀ j₀ ∈
            IntermediateField.adjoin (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ))
              (Set.range fun q : Fin n × Fin n ↦ A' q.1 q.2 / A' i₀ j₀) :=
          IntermediateField.subset_adjoin _ _ ⟨p, rfl⟩
        simpa [hA'1] using hmem
    rw [hKeq]
  let AK : Matrix (Fin n) (Fin n) K := Matrix.of fun i j ↦
    ⟨A' i j, IntermediateField.subset_adjoin ℚ _ ⟨(i, j), rfl⟩⟩
  have hAK_map : AK.map (algebraMap K (AlgebraicClosure ℚ)) = A' := by
    ext i j; rfl
  have hAK_cp : AK.charpoly.map (algebraMap K (AlgebraicClosure ℚ)) = A'.charpoly := by
    rw [← Matrix.charpoly_map, hAK_map]
  let S : Finset (AlgebraicClosure ℚ) := Finset.univ.image (eigenvalues A')
  have hS_roots : ∀ α ∈ S, Polynomial.aeval α AK.charpoly = 0 := by
    intro α hα
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hα
    have hroot : A'.charpoly.IsRoot (eigenvalues A' i) :=
      Polynomial.isRoot_of_mem_roots (eigenvalues_mem_roots A' i)
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hAK_cp]
    exact hroot
  have hS_coe : (S : Set (AlgebraicClosure ℚ)) = Set.range (eigenvalues A') := by
    ext x; simp [S]
  let E : IntermediateField K (AlgebraicClosure ℚ) :=
    IntermediateField.adjoin K (Set.range (eigenvalues A'))
  have hfinE : FiniteDimensional K E :=
    IntermediateField.finiteDimensional_adjoin fun _ _ ↦ (isIntegral_qbar _).tower_top
  have hfinE_K : Module.finrank K E ≤ n.factorial := by
    have hE_eq : E = IntermediateField.adjoin K (S : Set _) :=
      congrArg (IntermediateField.adjoin K) hS_coe.symm
    rw [(IntermediateField.equivOfEq hE_eq).toLinearEquiv.finrank_eq]
    exact finrank_adjoin_roots_le_factorial AK.charpoly_monic.ne_zero
      (by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]) hS_roots
  let E₀ : IntermediateField ℚ (AlgebraicClosure ℚ) := E.restrictScalars ℚ
  have hfinE₀ : FiniteDimensional ℚ E₀ := finiteDimensional_restrictScalars K E
  have hfinE₀_le : Module.finrank ℚ E₀ ≤ n.factorial * matDeg A' := by
    rw [finrank_restrictScalars_eq_mul K E, ← hmatDeg_K, mul_comm]
    exact Nat.mul_le_mul_right _ hfinE_K
  let R₀ : IntermediateField ℚ (AlgebraicClosure ℚ) :=
    (Height.projRatioField (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ))
      (eigenvalues A')).restrictScalars ℚ
  have hratio_le : R₀ ≤ E₀ := by
    dsimp only [R₀]
    rw [Height.projRatioField_def]
    refine restrictScalars_adjoin_bot_le ?_
    rintro _ ⟨i, j, _, rfl⟩
    dsimp only [E₀]
    rw [SetLike.mem_coe, IntermediateField.mem_restrictScalars]
    have hi : eigenvalues A' i ∈ E :=
      IntermediateField.subset_adjoin K (Set.range (eigenvalues A')) ⟨i, rfl⟩
    have hj : eigenvalues A' j ∈ E :=
      IntermediateField.subset_adjoin K (Set.range (eigenvalues A')) ⟨j, rfl⟩
    exact div_mem hj hi
  calc Height.projDeg (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) (eigenvalues A')
      = Module.finrank ℚ R₀ := by rw [Height.projDeg_def, finrank_bot_eq_finrank_rat]
    _ ≤ Module.finrank ℚ E₀ := finrank_le_of_le hratio_le
    _ ≤ n.factorial * matDeg A' := hfinE₀_le

/-- Lemma 5.1 (`\label{deg vs deg}`): for every `A ∈ M_n(ℚ̄)`,
`deg(λ_1^(A), ..., λ_n^(A)) ≤ n! · deg([A]_conj)`. -/
theorem projDeg_eigenvalues_le_factorial_mul_conjDeg {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ)) :
    Height.projDeg (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) (eigenvalues A) ≤
      n.factorial * conjDeg (mkConj A) := by
  obtain ⟨B, hBA, hdegB⟩ := exists_rep_matDeg_eq_conjDeg (mkConj A)
  rw [← hdegB, ← projDeg_eigenvalues_of_conjRel _ (mkConj_eq.mp hBA)]
  exact projDeg_eigenvalues_le_factorial_mul_matDeg B

/-! ### Similarity-class finiteness via the PID structure theorem -/

/-- If two `n × n` matrices over `AlgebraicClosure ℚ` induce isomorphic `ℚ̄[X]`-modules via
`Module.AEval'`, then they are similar (hence projectively conjugate). -/
theorem isConj_of_aeval_linearEquiv {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ)}
    (e : Module.AEval' (Matrix.toLin' A) ≃ₗ[(AlgebraicClosure ℚ)[X]]
      Module.AEval' (Matrix.toLin' B)) :
    ConjRel n A B := by
  let f : (Fin n → AlgebraicClosure ℚ) ≃ₗ[AlgebraicClosure ℚ] (Fin n → AlgebraicClosure ℚ) :=
    (Module.AEval'.of (Matrix.toLin' A)).trans
      ((e.restrictScalars (AlgebraicClosure ℚ)).trans
        (Module.AEval'.of (Matrix.toLin' B)).symm)
  have hf_intertwine (v : Fin n → AlgebraicClosure ℚ) : f (A.mulVec v) = B.mulVec (f v) := by
    change (Module.AEval'.of (Matrix.toLin' B)).symm
      (e (Module.AEval'.of (Matrix.toLin' A) (Matrix.toLin' A v))) =
      Matrix.toLin' B ((Module.AEval'.of (Matrix.toLin' B)).symm
        (e (Module.AEval'.of (Matrix.toLin' A) v)))
    rw [← Module.AEval'.X_smul_of, e.map_smul, Module.AEval'.of_symm_X_smul]
  let P : Matrix.GeneralLinearGroup (Fin n) (AlgebraicClosure ℚ) :=
    { val := LinearMap.toMatrix' f.symm.toLinearMap
      inv := LinearMap.toMatrix' f.toLinearMap
      val_inv := by
        rw [← LinearMap.toMatrix'_comp,
          show f.symm.toLinearMap.comp f.toLinearMap = LinearMap.id by ext v i; simp,
          LinearMap.toMatrix'_id]
      inv_val := by
        rw [← LinearMap.toMatrix'_comp,
          show f.toLinearMap.comp f.symm.toLinearMap = LinearMap.id by ext v i; simp,
          LinearMap.toMatrix'_id] }
  rw [conjRel_def]
  refine ⟨P, 1, ?_⟩
  rw [Units.val_one, one_smul]
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun w ↦ ?_
  simp only [Matrix.toLin'_apply]
  symm
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hPv : P.val.mulVec w = f.symm w := by
    change (LinearMap.toMatrix' f.symm.toLinearMap).mulVec w = f.symm w
    rw [LinearMap.toMatrix'_mulVec]
    rfl
  have hPinv (u : Fin n → AlgebraicClosure ℚ) : P.inv.mulVec u = f u := by
    change (LinearMap.toMatrix' f.toLinearMap).mulVec u = f u
    rw [LinearMap.toMatrix'_mulVec]
    rfl
  rw [hPv, hPinv, hf_intertwine, f.apply_symm_apply]

private theorem isTorsion_aeval_matrix {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ)) :
    Module.IsTorsion (AlgebraicClosure ℚ)[X] (Module.AEval' (Matrix.toLin' A)) := by
  intro m
  refine ⟨⟨A.charpoly, mem_nonZeroDivisors_of_ne_zero A.charpoly_monic.ne_zero⟩, ?_⟩
  change A.charpoly • m = 0
  set v := (Module.AEval'.of (Matrix.toLin' A)).symm m
  have hm : m = Module.AEval'.of (Matrix.toLin' A) v := by simp [v]
  rw [hm, ← Module.AEval.of_aeval_smul]
  have haev : Polynomial.aeval (Matrix.toLin' A) A.charpoly = 0 := by
    have hmap : Matrix.toLinAlgEquiv' (Polynomial.aeval A A.charpoly) =
        Polynomial.aeval (Matrix.toLinAlgEquiv' A) A.charpoly :=
      (Polynomial.aeval_algHom_apply Matrix.toLinAlgEquiv'.toAlgHom A A.charpoly).symm
    change Polynomial.aeval (Matrix.toLinAlgEquiv' A) A.charpoly = 0
    rw [← hmap, Matrix.aeval_self_charpoly, map_zero]
  change Module.AEval'.of (Matrix.toLin' A) (Polynomial.aeval (Matrix.toLin' A) A.charpoly v) = 0
  rw [haev, LinearMap.zero_apply, map_zero]

private theorem exists_associated_X_sub_C_of_irreducible {p : (AlgebraicClosure ℚ)[X]}
    (hp : Irreducible p) :
    ∃ μ : AlgebraicClosure ℚ, Associated (X - C μ) p := by
  have hdeg1 : p.degree = 1 := IsAlgClosed.degree_eq_one_of_irreducible (k := AlgebraicClosure ℚ) hp
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_root p (by rw [hdeg1]; decide)
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hμ
  have hq_ne : q ≠ 0 := fun h0 ↦ hp.ne_zero (by rw [hq, h0, mul_zero])
  have hp_nat : p.natDegree = 1 := Polynomial.natDegree_eq_of_degree_eq_some hdeg1
  have hq_deg : q.natDegree = 0 := by
    have hmul := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero μ) hq_ne
    rw [← hq, hp_nat, Polynomial.natDegree_X_sub_C] at hmul
    omega
  have hq_unit : IsUnit q := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hq_deg, Polynomial.isUnit_C]
    refine isUnit_iff_ne_zero.mpr fun h0 ↦ hq_ne ?_
    rw [Polynomial.eq_C_of_natDegree_eq_zero hq_deg, h0, map_zero]
  exact ⟨μ, hq_unit.unit, hq.symm⟩

private abbrev JordanModel (k : ℕ) (f : Fin k → AlgebraicClosure ℚ × ℕ) : Type :=
  ⨁ j : Fin k, (AlgebraicClosure ℚ)[X] ⧸
    ((AlgebraicClosure ℚ)[X] ∙ (X - C (f j).1) ^ (f j).2)

private theorem exists_jordanModel_aeval {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ)) :
    ∃ (k : ℕ) (_ : k ≤ n) (f : Fin k → AlgebraicClosure ℚ × ℕ),
      (∀ j, (f j).1 ∈ Set.range (eigenvalues A)) ∧
      (∀ j, 1 ≤ (f j).2 ∧ (f j).2 ≤ n) ∧
      Nonempty (Module.AEval' (Matrix.toLin' A) ≃ₗ[(AlgebraicClosure ℚ)[X]] JordanModel k f) := by
  classical
  let Ω := AlgebraicClosure ℚ
  let R := Polynomial Ω
  let φ := Matrix.toLin' A
  obtain ⟨ι, hfin, p, hp, e, ⟨iso₀⟩⟩ :=
    Module.equiv_directSum_of_isTorsion (R := R) (M := Module.AEval' φ) (isTorsion_aeval_matrix A)
  let μ : ι → Ω := fun i ↦ (exists_associated_X_sub_C_of_irreducible (hp i)).choose
  have hμ_assoc (i : ι) : Associated (X - C (μ i)) (p i) :=
    (exists_associated_X_sub_C_of_irreducible (hp i)).choose_spec
  have hspan_eq (i : ι) :
      (R ∙ p i ^ e i) = (R ∙ (X - C (μ i)) ^ e i) := by
    obtain ⟨u, hu⟩ := (hμ_assoc i).symm
    refine Ideal.span_singleton_eq_span_singleton.mpr ⟨u ^ e i, ?_⟩
    rw [Units.val_pow_eq_pow_val, ← mul_pow, hu]
  let ι' := {i : ι // 0 < e i}
  let k : ℕ := Fintype.card ι'
  let σ : Fin k ≃ ι' := (Fintype.equivFin ι').symm
  let f : Fin k → Ω × ℕ := fun j ↦ (μ (σ j).1, e (σ j).1)
  have hpos_f (j : Fin k) : 1 ≤ (f j).2 := (σ j).2
  have hspan_f (j : Fin k) : (R ∙ p (σ j).1 ^ e (σ j).1) = (R ∙ (X - C (f j).1) ^ (f j).2) :=
    hspan_eq (σ j).1
  let e_filt : (⨁ i : ι, R ⧸ R ∙ p i ^ e i) ≃ₗ[R] (⨁ i : ι', R ⧸ R ∙ p i.1 ^ e i.1) :=
    LinearEquiv.ofLinearMap
      (DirectSum.toModule R ι _ fun i ↦
        if hi : 0 < e i then DirectSum.lof R ι' (fun t : ι' ↦ R ⧸ R ∙ p t.1 ^ e t.1) ⟨i, hi⟩
        else 0)
      (DirectSum.toModule R ι' _ fun t ↦
        DirectSum.lof R ι (fun i : ι ↦ R ⧸ R ∙ p i ^ e i) t.1)
      (by
        apply DirectSum.linearMap_ext
        intro t
        refine LinearMap.ext fun x ↦ ?_
        simp only [LinearMap.comp_apply, LinearMap.id_apply, DirectSum.toModule_lof]
        split_ifs with hi
        · rfl
        · exact (hi t.2).elim)
      (by
        apply DirectSum.linearMap_ext
        intro i
        refine LinearMap.ext fun x ↦ ?_
        simp only [LinearMap.comp_apply, LinearMap.id_apply, DirectSum.toModule_lof]
        split_ifs with hi
        · simp only [DirectSum.toModule_lof]
        · have he0 : e i = 0 := Nat.eq_zero_of_not_pos hi
          have htop : (R ∙ p i ^ e i) = ⊤ := by
            rw [he0, pow_zero, Ideal.submodule_span_eq, Ideal.span_singleton_one]
          have hx0 : x = 0 := by
            obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ x
            rw [Submodule.Quotient.mk_eq_zero, htop]; trivial
          simp [hx0])
  let e_idx : (⨁ i : ι', R ⧸ R ∙ p i.1 ^ e i.1) ≃ₗ[R]
      (⨁ j : Fin k, R ⧸ R ∙ p (σ j).1 ^ e (σ j).1) :=
    DirectSum.lequivCongrLeft R σ.symm
  let fwd : (⨁ j : Fin k, R ⧸ R ∙ p (σ j).1 ^ e (σ j).1) →ₗ[R] JordanModel k f :=
    DirectSum.lmap (R := R) (M := fun j : Fin k ↦ R ⧸ R ∙ p (σ j).1 ^ e (σ j).1)
      (N := fun j : Fin k ↦ R ⧸ R ∙ (X - C (f j).1) ^ (f j).2)
      (fun j ↦ (Submodule.quotEquivOfEq _ _ (hspan_f j)).toLinearMap)
  let bwd : JordanModel k f →ₗ[R] (⨁ j : Fin k, R ⧸ R ∙ p (σ j).1 ^ e (σ j).1) :=
    DirectSum.lmap (R := R) (M := fun j : Fin k ↦ R ⧸ R ∙ (X - C (f j).1) ^ (f j).2)
      (N := fun j : Fin k ↦ R ⧸ R ∙ p (σ j).1 ^ e (σ j).1)
      (fun j ↦ (Submodule.quotEquivOfEq _ _ (hspan_f j).symm).toLinearMap)
  let e_quot : (⨁ j : Fin k, R ⧸ R ∙ p (σ j).1 ^ e (σ j).1) ≃ₗ[R] JordanModel k f :=
    LinearEquiv.ofLinearMap fwd bwd
      (by
        apply DirectSum.linearMap_ext
        intro j
        refine LinearMap.ext fun x ↦ ?_
        obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        simp only [fwd, bwd, R, Ω, LinearMap.comp_apply, LinearMap.id_apply, DirectSum.lmap_lof,
          LinearEquiv.coe_coe, Submodule.quotEquivOfEq_mk])
      (by
        apply DirectSum.linearMap_ext
        intro j
        refine LinearMap.ext fun x ↦ ?_
        obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        simp only [fwd, bwd, LinearMap.comp_apply, LinearMap.id_apply, DirectSum.lmap_lof,
          LinearEquiv.coe_coe, Submodule.quotEquivOfEq_mk])
  let iso : Module.AEval' φ ≃ₗ[R] JordanModel k f :=
    iso₀.trans (e_filt.trans (e_idx.trans e_quot))
  have hsum : ∑ j : Fin k, (f j).2 = n := by
    have h1 : Module.finrank Ω (Module.AEval' φ) = n := by
      rw [← (Module.AEval'.of φ).finrank_eq, Module.finrank_fin_fun]
    have h2 : Module.finrank Ω (Module.AEval' φ) = Module.finrank Ω (JordanModel k f) :=
      (iso.restrictScalars Ω).finrank_eq
    have h3 : Module.finrank Ω (JordanModel k f) = ∑ j : Fin k, (f j).2 := by
      have (j : Fin k) : Module.Finite Ω (R ⧸ R ∙ (X - C (f j).1) ^ (f j).2) := by
        have hfr : Module.finrank Ω (R ⧸ Ideal.span {(X - C (f j).1) ^ (f j).2}) = (f j).2 := by
          rw [finrank_quotient_span_eq_natDegree, Polynomial.natDegree_pow,
            Polynomial.natDegree_X_sub_C, mul_one]
        exact Module.finite_of_finrank_pos (by
          change 0 < Module.finrank Ω (R ⧸ Ideal.span {(X - C (f j).1) ^ (f j).2})
          rw [hfr]; exact hpos_f j)
      rw [Module.finrank_directSum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change Module.finrank Ω (R ⧸ Ideal.span {(X - C (f j).1) ^ (f j).2}) = (f j).2
      rw [finrank_quotient_span_eq_natDegree, Polynomial.natDegree_pow,
        Polynomial.natDegree_X_sub_C, mul_one]
    omega
  have hk_le : k ≤ n := by
    calc k = ∑ _j : Fin k, 1 := by simp
      _ ≤ ∑ j : Fin k, (f j).2 := Finset.sum_le_sum fun j _ ↦ hpos_f j
      _ = n := hsum
  have hf_le (j : Fin k) : (f j).2 ≤ n := by
    rw [← hsum]
    exact Finset.single_le_sum (f := fun t : Fin k ↦ (f t).2)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  have heig (j : Fin k) : (f j).1 ∈ Set.range (eigenvalues A) := by
    rw [mem_range_eigenvalues_iff, Polynomial.mem_roots A.charpoly_monic.ne_zero]
    set lam : Ω := (f j).1
    set m : ℕ := (f j).2
    have hm : 1 ≤ m := hpos_f j
    let q₀ : R ⧸ R ∙ (X - C lam) ^ m := Submodule.Quotient.mk ((X - C lam) ^ (m - 1))
    have hq₀_ne : q₀ ≠ 0 := by
      intro h0
      rw [Submodule.Quotient.mk_eq_zero, Ideal.submodule_span_eq,
        Ideal.mem_span_singleton] at h0
      have hdeg := Polynomial.natDegree_le_of_dvd h0
        (pow_ne_zero (m - 1) (Polynomial.X_sub_C_ne_zero lam))
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_pow,
        Polynomial.natDegree_X_sub_C, mul_one, mul_one] at hdeg
      omega
    have hq₀_kill : (X - C lam) • q₀ = 0 := by
      change Submodule.Quotient.mk ((X - C lam) * (X - C lam) ^ (m - 1)) = 0
      rw [Submodule.Quotient.mk_eq_zero, ← pow_succ', Nat.sub_add_cancel hm]
      exact Submodule.subset_span (Set.mem_singleton _)
    let y : JordanModel k f := DirectSum.lof R (Fin k) _ j q₀
    have hy_ne : y ≠ 0 := by
      intro h0
      have h1 : y j = 0 := by rw [h0]; rfl
      exact hq₀_ne (by simpa [y, DirectSum.lof_eq_of, DirectSum.of_eq_same] using h1)
    have hy_kill : (X - C lam) • y = 0 := by
      rw [← map_smul, hq₀_kill, map_zero]
    let v : Fin n → Ω := (Module.AEval'.of φ).symm (iso.symm y)
    have hv_ne : v ≠ 0 := fun h0 ↦ hy_ne (iso.symm.injective
      ((Module.AEval'.of φ).symm.injective (by simpa [v] using h0)))
    have hv_eig : A.mulVec v = lam • v := by
      have h1 : (X - C lam) • (Module.AEval'.of φ v) = 0 := by
        have hmv : Module.AEval'.of φ v = iso.symm y := by simp [v]
        rw [hmv, ← iso.symm.map_smul, hy_kill, map_zero]
      rw [sub_smul, Module.AEval'.X_smul_of, Module.AEval.C_smul, ← map_smul,
        ← map_sub, map_eq_zero_iff _ (Module.AEval'.of φ).injective] at h1
      exact sub_eq_zero.mp h1
    rw [Polynomial.IsRoot, Matrix.eval_charpoly]
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, ?_⟩
    ext a
    simp [Matrix.sub_mulVec, Matrix.scalar_apply, hv_eig]
  exact ⟨k, hk_le, f, heig, fun j ↦ ⟨hpos_f j, hf_le j⟩, ⟨iso⟩⟩

/-- Over `AlgebraicClosure ℚ`, for any finite set `F`, there are only finitely many projective
conjugacy classes in `ConjMat n` represented by a matrix whose eigenvalues all belong to `F`. -/
theorem finite_conjMat_of_eigenvalues_mem {n : ℕ} {F : Set (AlgebraicClosure ℚ)} (hF : F.Finite) :
    {q : ConjMat n | ∃ A : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ),
      mkConj A = q ∧ ∀ i, eigenvalues A i ∈ F}.Finite := by
  classical
  have : Finite F := hF.to_subtype
  let Sig := Σ k : Fin (n + 1), Fin k.1 → F × Fin (n + 1)
  have : Finite Sig := inferInstance
  let S := {q : ConjMat n | ∃ A : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ),
    mkConj A = q ∧ ∀ i, eigenvalues A i ∈ F}
  have hex (q : S) : ∃ s : Sig,
      Nonempty (Module.AEval' (Matrix.toLin' q.2.choose) ≃ₗ[(AlgebraicClosure ℚ)[X]]
        JordanModel s.1.1 (fun j ↦ ((s.2 j).1.1, (s.2 j).2.1))) := by
    let A := q.2.choose
    have hAeig : ∀ i, eigenvalues A i ∈ F := q.2.choose_spec.2
    obtain ⟨k, hk, f, hf_eig, hf_bnd, ⟨iso⟩⟩ := exists_jordanModel_aeval A
    have hfF (j : Fin k) : (f j).1 ∈ F := by
      obtain ⟨i, hi⟩ := hf_eig j
      exact hi ▸ hAeig i
    let s : Sig := ⟨⟨k, Nat.lt_succ_of_le hk⟩,
      fun j ↦ (⟨(f j).1, hfF j⟩, ⟨(f j).2, Nat.lt_succ_of_le (hf_bnd j).2⟩)⟩
    exact ⟨s, ⟨iso⟩⟩
  let Φ : S → Sig := fun q ↦ (hex q).choose
  have hΦ_inj : Function.Injective Φ := by
    intro q₁ q₂ hEq
    obtain ⟨e₁⟩ := (hex q₁).choose_spec
    obtain ⟨e₂⟩ := (hex q₂).choose_spec
    have hEq' : (hex q₁).choose = (hex q₂).choose := hEq
    rw [hEq'] at e₁
    have hrel := isConj_of_aeval_linearEquiv (e₁.trans e₂.symm)
    exact Subtype.ext
      (q₁.2.choose_spec.1.symm.trans ((mkConj_eq.mpr hrel).trans q₂.2.choose_spec.1))
  exact Set.finite_coe_iff.mp (Finite.of_injective Φ hΦ_inj)

/-- There are only finitely many nilpotent projective conjugacy classes in `ConjMat n`. -/
theorem finite_conjMat_nilpotent (n : ℕ) :
    {q : ConjMat n | ∃ A : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ),
      mkConj A = q ∧ eigenvalues A = 0}.Finite := by
  refine (finite_conjMat_of_eigenvalues_mem (n := n) (Set.finite_singleton 0)).subset ?_
  rintro q ⟨A, rfl, h0⟩
  exact ⟨A, rfl, fun i ↦ by simp [h0]⟩

/-- For any finite set `F ⊆ AlgebraicClosure ℚ`, there are only finitely many projective conjugacy
classes in `ConjMat n` having a representative whose eigenvalue ratios `λ_i / λ_{i₀}` (for some
nonzero eigenvalue `λ_{i₀}`) all lie in `F`. -/
theorem finite_conjMat_of_eigenvalues_div_mem {n : ℕ} {F : Set (AlgebraicClosure ℚ)}
    (hF : F.Finite) :
    {q : ConjMat n | ∃ A : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ),
      mkConj A = q ∧ ∃ i₀ : Fin n, eigenvalues A i₀ ≠ 0 ∧
        ∀ i : Fin n, eigenvalues A i / eigenvalues A i₀ ∈ F}.Finite := by
  refine (finite_conjMat_of_eigenvalues_mem (n := n) hF).subset ?_
  rintro q ⟨A, rfl, i₀, hne, hmem⟩
  let c : (AlgebraicClosure ℚ)ˣ := Units.mk0 (eigenvalues A i₀)⁻¹ (inv_ne_zero hne)
  let A' : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ) := (c : AlgebraicClosure ℚ) • A
  refine ⟨A', mkConj_eq.mpr (by rw [conjRel_def]; exact ⟨1, c⁻¹, by simp [A', smul_smul]⟩),
    fun i ↦ ?_⟩
  have hroot : eigenvalues A' i ∈ A'.charpoly.roots := eigenvalues_mem_roots A' i
  rw [show A' = (c : AlgebraicClosure ℚ) • A from rfl, charpoly_roots_smul,
    Multiset.mem_map] at hroot
  obtain ⟨μ, hμ, hEq⟩ := hroot
  obtain ⟨j, rfl⟩ := (mem_range_eigenvalues_iff A).mpr hμ
  rw [← hEq]
  simpa [c, div_eq_inv_mul] using hmem j

/-! ### Eigenvalue-ratio degree bounds and general spectral Northcott lower bound -/

/-- Every eigenvalue of a matrix `A ∈ M_n(L)` has degree at most `n` over `L`. -/
theorem eigenvalues_mem_boundedDegreeSet {L : IntermediateField ℚ (AlgebraicClosure ℚ)} {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ)} (hA : ∀ i j, A i j ∈ L) (i : Fin n) :
    eigenvalues A i ∈ Height.boundedDegreeSet L n := by
  let AL : Matrix (Fin n) (Fin n) L := Matrix.of fun r s ↦ ⟨A r s, hA r s⟩
  have hAL_map : AL.map (algebraMap L (AlgebraicClosure ℚ)) = A := by ext r s; rfl
  have hAL_cp : AL.charpoly.map (algebraMap L (AlgebraicClosure ℚ)) = A.charpoly := by
    rw [← Matrix.charpoly_map, hAL_map]
  have haev : Polynomial.aeval (eigenvalues A i) AL.charpoly = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hAL_cp]
    exact Polynomial.isRoot_of_mem_roots (eigenvalues_mem_roots A i)
  rw [Height.mem_boundedDegreeSet,
    IntermediateField.adjoin.finrank (isIntegral_qbar (eigenvalues A i)).tower_top]
  exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd L _ haev) AL.charpoly_monic.ne_zero).trans_eq
    (by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin])

/-- Every eigenvalue ratio `λ_i / λ_j` of a matrix `A ∈ M_n(L)` lies in `L^(n^2)`. -/
theorem eigenvalues_div_mem_boundedDegreeSet {L : IntermediateField ℚ (AlgebraicClosure ℚ)} {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ)} (hA : ∀ i j, A i j ∈ L) (i j : Fin n) :
    eigenvalues A i / eigenvalues A j ∈ Height.boundedDegreeSet L (n ^ 2) := by
  set α := eigenvalues A i
  set β := eigenvalues A j
  let K₁ : IntermediateField L (AlgebraicClosure ℚ) := IntermediateField.adjoin L ({α} : Set _)
  let K₂ : IntermediateField K₁ (AlgebraicClosure ℚ) := IntermediateField.adjoin K₁ ({β} : Set _)
  have hα_deg : Module.finrank L K₁ ≤ n :=
    Height.mem_boundedDegreeSet.mp (eigenvalues_mem_boundedDegreeSet hA i)
  have hβ_deg : Module.finrank K₁ K₂ ≤ n := by
    rw [IntermediateField.adjoin.finrank (isIntegral_qbar β).tower_top]
    have hmem : Module.finrank L (IntermediateField.adjoin L ({β} : Set _)) ≤ n :=
      Height.mem_boundedDegreeSet.mp (eigenvalues_mem_boundedDegreeSet hA j)
    rw [IntermediateField.adjoin.finrank (isIntegral_qbar β).tower_top] at hmem
    have haev : Polynomial.aeval β ((minpoly L β).map (algebraMap L K₁)) = 0 := by
      rw [Polynomial.aeval_map_algebraMap]; exact minpoly.aeval L β
    have hne : (minpoly L β).map (algebraMap L K₁) ≠ 0 :=
      (minpoly.monic (isIntegral_qbar β).tower_top).map (algebraMap L K₁) |>.ne_zero
    calc (minpoly K₁ β).natDegree
        ≤ ((minpoly L β).map (algebraMap L K₁)).natDegree :=
          Polynomial.natDegree_le_of_dvd (minpoly.dvd K₁ β haev) hne
      _ = (minpoly L β).natDegree :=
          Polynomial.natDegree_map_eq_of_injective (algebraMap L K₁).injective _
      _ ≤ n := hmem
  have : FiniteDimensional L K₁ :=
    IntermediateField.adjoin.finiteDimensional (isIntegral_qbar α).tower_top
  have : FiniteDimensional K₁ K₂ :=
    IntermediateField.adjoin.finiteDimensional (isIntegral_qbar β).tower_top
  have : FiniteDimensional L (K₂.restrictScalars L) :=
    (Module.Finite.trans K₁ K₂ : Module.Finite L K₂)
  have hmem_div : α / β ∈ K₂.restrictScalars L :=
    div_mem (K₂.algebraMap_mem ⟨α, IntermediateField.mem_adjoin_simple_self L α⟩)
      (IntermediateField.mem_adjoin_simple_self K₁ β)
  have hle : IntermediateField.adjoin L ({α / β} : Set _) ≤ K₂.restrictScalars L := by
    rw [IntermediateField.adjoin_le_iff]; rintro _ rfl; exact hmem_div
  rw [Height.mem_boundedDegreeSet]
  calc Module.finrank L (IntermediateField.adjoin L ({α / β} : Set _))
      ≤ Module.finrank L (K₂.restrictScalars L) :=
        Submodule.finrank_mono (show (IntermediateField.adjoin L _).toSubmodule ≤
          (K₂.restrictScalars L).toSubmodule from hle)
    _ = Module.finrank L K₁ * Module.finrank K₁ K₂ := by
        change Module.finrank L K₂ = _
        exact (Module.finrank_mul_finrank L K₁ K₂).symm
    _ ≤ n * n := Nat.mul_le_mul hα_deg hβ_deg
    _ = n ^ 2 := (sq n).symm

private theorem deg_div_le_projDeg {n : ℕ} {v : Fin n → AlgebraicClosure ℚ} {i₀ : Fin n}
    (hi₀ : v i₀ ≠ 0) (i : Fin n) :
    deg (v i / v i₀) ≤ Height.projDeg (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) v := by
  rw [deg_eq_projDeg_pair_one]
  have hscale : (![v i / v i₀, 1] : Fin 2 → AlgebraicClosure ℚ) = (v i₀)⁻¹ • (v ∘ ![i, i₀]) := by
    ext k; fin_cases k
    · simp [div_eq_inv_mul]
    · simp [inv_mul_cancel₀ hi₀]
  rw [hscale, Height.projDeg_smul _ (inv_ne_zero hi₀), Height.projDeg_def, Height.projDeg_def]
  have hle : Height.projRatioField (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) (v ∘ ![i, i₀]) ≤
      Height.projRatioField (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) v := by
    rw [Height.projRatioField_def, Height.projRatioField_def, IntermediateField.adjoin_le_iff]
    rintro _ ⟨a, b, ha, rfl⟩
    exact IntermediateField.subset_adjoin _ _ ⟨![i, i₀] a, ![i, i₀] b, ha, rfl⟩
  have : FiniteDimensional (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ))
      (Height.projRatioField (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) v).toSubmodule :=
    inferInstanceAs (FiniteDimensional (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ))
      (Height.projRatioField (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) v))
  exact Submodule.finrank_mono
    (show (Height.projRatioField _ _).toSubmodule ≤
      (Height.projRatioField _ _).toSubmodule from hle)

private theorem absLogHeight₁_div_le_projLogHeight {n : ℕ} {v : Fin n → AlgebraicClosure ℚ}
    {i₀ : Fin n} (hi₀ : v i₀ ≠ 0) (i : Fin n) :
    NumberField.absLogHeight₁ (v i / v i₀) ≤ projLogHeight v := by
  have hpair : NumberField.absLogHeight₁ (v i / v i₀) = projLogHeight ![v i / v i₀, 1] := by
    rw [← TauCeti.absoluteLogHeightAff_fin_one, TauCeti.absoluteLogHeightAff_def,
      ← projLogHeight_def]
    refine projLogHeight_eq_of_range_eq (Set.ext fun x ↦ ?_)
    constructor
    · rintro ⟨k, rfl⟩; fin_cases k
      · exact ⟨1, rfl⟩
      · exact ⟨0, rfl⟩
    · rintro ⟨k, rfl⟩; fin_cases k
      · exact ⟨1, rfl⟩
      · exact ⟨0, rfl⟩
  have hscale : (![v i / v i₀, 1] : Fin 2 → AlgebraicClosure ℚ) = (v i₀)⁻¹ • (v ∘ ![i, i₀]) := by
    ext k; fin_cases k
    · simp [div_eq_inv_mul]
    · simp [inv_mul_cancel₀ hi₀]
  rw [hpair, hscale, projLogHeight_smul _ (inv_ne_zero hi₀), projLogHeight_def, projLogHeight_def]
  exact Real.log_le_log (TauCeti.absoluteProjectiveTupleHeight_pos _)
    (TauCeti.absoluteProjectiveTupleHeight_comp_le
      (fun _ ↦ Algebra.IsAlgebraic.isAlgebraic _) ![i, i₀])

/-- General height-ball finiteness helper for the left inequality of Proposition `\label{spectral}`:
if `w` is a non-decreasing weight with `w(d) / d` eventually non-increasing, and
`n! · C < Nor(L^(n^2), h^w)` for `C > 0`, then the `C`-ball in `Conj(M_n(L))` for
`weightedSpectralHeight w` is finite. -/
theorem finite_heightBall_conjMatSet_of_boundedDegree {n : ℕ} {w : ℕ → ℝ}
    (hw : IsWeight w) (hmono : IsNonDecreasingOnPos w)
    (hdiv : IsEventuallyNonIncreasing (fun d ↦ w d / (d : ℝ)))
    (L : IntermediateField ℚ (AlgebraicClosure ℚ)) {C : ℝ} (hC : 0 < C)
    (hlt : ENNReal.ofReal ((n.factorial : ℝ) * C) <
      Height.northcottNumber (Height.boundedDegreeSet L (n ^ 2)) (weightedHeight w)) :
    (Height.heightBall (conjMatSet L n) (weightedSpectralHeight w) C).Finite := by
  rw [isNonDecreasingOnPos_def] at hmono
  rw [isEventuallyNonIncreasing_def] at hdiv
  obtain ⟨M, _, hM⟩ := hdiv
  let F₂ : Set (AlgebraicClosure ℚ) :=
    Height.heightBall (Height.boundedDegreeSet (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ))
      (n.factorial * M)) NumberField.absLogHeight₁ (C / w 1)
  have hF₂_fin : F₂.Finite :=
    (Height.hasNorthcottSetProperty_boundedDegreeSet Height.hasNorthcottSetProperty_bot
      (n.factorial * M)).finite_heightBall (C / w 1)
  let F₃ : Set (AlgebraicClosure ℚ) :=
    Height.heightBall (Height.boundedDegreeSet L (n ^ 2)) (weightedHeight w)
      ((n.factorial : ℝ) * C)
  have hF₃_fin : F₃.Finite :=
    Height.finite_heightBall_of_ofReal_lt_northcottNumber
      (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos n)) hC) hlt
  refine (((finite_conjMat_nilpotent n).union
    (finite_conjMat_of_eigenvalues_div_mem hF₂_fin)).union
    (finite_conjMat_of_eigenvalues_div_mem hF₃_fin)).subset ?_
  intro q hq
  rw [Height.mem_heightBall, conjMatSet_def] at hq
  obtain ⟨⟨A, hAL, rfl⟩, hltC⟩ := hq
  by_cases h0 : eigenvalues A = 0
  · exact Or.inl (Or.inl ⟨A, rfl, h0⟩)
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp h0
  have hi₀' : eigenvalues A i₀ ≠ 0 := by simpa using hi₀
  have hspec : weightedSpectralHeight w (mkConj A) =
      w (conjDeg (mkConj A)) * projLogHeight (eigenvalues A) := by
    rw [weightedSpectralHeight_mkConj, spectralHeight_eq_projLogHeight_eigenvalues]
  rw [hspec] at hltC
  rcases le_total (conjDeg (mkConj A)) M with hleM | hgeM
  · refine Or.inl (Or.inr ⟨A, rfl, i₀, hi₀', fun i ↦ ?_⟩)
    rw [Height.mem_heightBall, Height.mem_boundedDegreeSet]
    refine ⟨?_, ?_⟩
    · rw [← Height.projDeg_pair_one, ← deg_eq_projDeg_pair_one]
      exact (deg_div_le_projDeg hi₀' i).trans
        ((projDeg_eigenvalues_le_factorial_mul_conjDeg A).trans
          (Nat.mul_le_mul_left n.factorial hleM))
    · have hw1_pos : 0 < w 1 := hw.pos le_rfl
      have hw1_le : w 1 ≤ w (conjDeg (mkConj A)) :=
        hmono 1 (conjDeg (mkConj A)) le_rfl (conjDeg_pos _)
      rw [lt_div_iff₀ hw1_pos]
      calc NumberField.absLogHeight₁ (eigenvalues A i / eigenvalues A i₀) * w 1
          = w 1 * NumberField.absLogHeight₁ (eigenvalues A i / eigenvalues A i₀) := mul_comm _ _
        _ ≤ w (conjDeg (mkConj A)) * projLogHeight (eigenvalues A) :=
            mul_le_mul hw1_le (absLogHeight₁_div_le_projLogHeight hi₀' i)
              (NumberField.zero_le_absLogHeight₁ _) (hw.pos (conjDeg_pos _)).le
        _ < C := hltC
  · refine Or.inr ⟨A, rfl, i₀, hi₀', fun i ↦ ?_⟩
    rw [Height.mem_heightBall]
    refine ⟨eigenvalues_div_mem_boundedDegreeSet hAL i i₀, ?_⟩
    set d : ℕ := conjDeg (mkConj A)
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (conjDeg_pos _)
    have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hratio := hM d (n.factorial * d) hgeM (Nat.le_mul_of_pos_left d (Nat.factorial_pos n))
    have hw_mul : w (n.factorial * d) ≤ (n.factorial : ℝ) * w d := by
      have h1 : w (n.factorial * d) / ((n.factorial : ℝ) * (d : ℝ)) ≤ w d / (d : ℝ) := by
        simpa [Nat.cast_mul] using hratio
      have h2 := mul_le_mul_of_nonneg_right h1 (mul_pos hfac_pos hd_pos).le
      have h3 : w (n.factorial * d) ≤ (w d / (d : ℝ)) * ((n.factorial : ℝ) * (d : ℝ)) := by
        rwa [div_mul_cancel₀ _ (mul_pos hfac_pos hd_pos).ne'] at h2
      have h4 : (w d / (d : ℝ)) * ((n.factorial : ℝ) * (d : ℝ)) = (n.factorial : ℝ) * w d := by
        field_simp [hd_pos.ne']
      linarith
    have hw_deg : w (deg (eigenvalues A i / eigenvalues A i₀)) ≤ (n.factorial : ℝ) * w d :=
      (hmono _ _ (one_le_deg _) ((deg_div_le_projDeg hi₀' i).trans
        (projDeg_eigenvalues_le_factorial_mul_conjDeg A))).trans hw_mul
    rw [weightedHeight_def]
    calc w (deg (eigenvalues A i / eigenvalues A i₀)) *
          NumberField.absLogHeight₁ (eigenvalues A i / eigenvalues A i₀)
        ≤ ((n.factorial : ℝ) * w d) * projLogHeight (eigenvalues A) :=
          mul_le_mul hw_deg (absLogHeight₁_div_le_projLogHeight hi₀' i)
            (NumberField.zero_le_absLogHeight₁ _) (mul_pos hfac_pos (hw.pos (conjDeg_pos _))).le
      _ = (n.factorial : ℝ) * (w d * projLogHeight (eigenvalues A)) := by ring
      _ < (n.factorial : ℝ) * C := mul_lt_mul_of_pos_left hltC hfac_pos

/-- General `ENNReal` lower bound for Proposition `\label{spectral}`:
`Nor(L^(n^2), h^w) / n! ≤ Nor(Conj(M_n(L)), h_s^w)`. -/
theorem northcottNumber_boundedDegree_div_factorial_le_conjMatSet {n : ℕ} {w : ℕ → ℝ}
    (hw : IsWeight w) (hmono : IsNonDecreasingOnPos w)
    (hdiv : IsEventuallyNonIncreasing (fun d ↦ w d / (d : ℝ)))
    (L : IntermediateField ℚ (AlgebraicClosure ℚ)) :
    Height.northcottNumber (Height.boundedDegreeSet L (n ^ 2)) (weightedHeight w) /
        ENNReal.ofReal (n.factorial : ℝ) ≤
      Height.northcottNumber (conjMatSet L n) (weightedSpectralHeight w) := by
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  rw [Height.northcottNumber_eq_iInf (conjMatSet L n)]
  refine le_iInf fun (C : ℝ) ↦ ?_
  refine le_iInf fun (hC : 0 < C) ↦ ?_
  refine le_iInf fun (hinf : (Height.heightBall (conjMatSet L n)
      (weightedSpectralHeight w) C).Infinite) ↦ ?_
  by_contra hlt
  rw [not_le] at hlt
  have hmul_lt : ENNReal.ofReal ((n.factorial : ℝ) * C) <
      Height.northcottNumber (Height.boundedDegreeSet L (n ^ 2)) (weightedHeight w) := by
    rw [ENNReal.ofReal_mul hfac_pos.le, mul_comm]
    exact (ENNReal.lt_div_iff_mul_lt (Or.inl (ENNReal.ofReal_pos.mpr hfac_pos).ne')
      (Or.inl ENNReal.ofReal_ne_top)).mp hlt
  exact hinf (finite_heightBall_conjMatSet_of_boundedDegree hw hmono hdiv L hC hmul_lt)

end Papers.arxiv_2308_03981
