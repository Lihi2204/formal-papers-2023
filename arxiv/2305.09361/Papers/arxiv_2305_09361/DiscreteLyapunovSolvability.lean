module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. A. Hamadi, K. Jbilou, A. Ratnani, "A
   model reduction method for large-scale linear multidimensional dynamical systems",
   arXiv:2305.09361, https://arxiv.org/abs/2305.09361. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2305_09361/README.md.
-/

public import Papers.arxiv_2305_09361.EinsteinTensor

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Solvability and Symmetry of Discrete Tensor Lyapunov Equations

This module formalizes the solvability theory of Section 5.1 (`\label{disclyap}`, equations
`\label{lyaptenequa}`, lines 781–797) of Hamadi, Jbilou, and Ratnani,
*A model reduction method for large-scale linear multidimensional dynamical systems*
(`arXiv:2305.09361`), inside `namespace Papers.arxiv_2305_09361`:

1. **Spectral bridge**: `isTensorEigenvalue4_iff_mem_spectrum` identifying complex eigenvalues of
   `tensor4ToTensor J₁ J₂ J₁ J₂ ℝ A` with `spectrum ℂ (A.map Complex.ofRealHom)`.
2. **Unique solvability & symmetry**: `existsUnique_matrix_discreteLyapunov`,
   `matrix_discreteLyapunov_transpose_eq_self`, `existsUnique_tensor_discreteLyapunov`,
   `existsUnique_tensor4_discreteLyapunov`, `tensor_discreteLyapunov_transpose_eq_self`, and
   `discreteLyapunov_transpose_eq_self` under full eigenvalue non-resonance
   `∀ μ ν, μ ∈ spec(A) → ν ∈ spec(A) → μ * ν ≠ 1`.
3. **Counterexample to same-index condition**: `section5_diag_eig_solvability_counterexample`
   refuting the printed condition `λ_{j₁j₂j₁j₂} λ_{j₁j₂j₁j₂} ≠ 1` (line 796) on `Tensor4 2 1 2 1 ℝ`.

## Source correspondence

Corresponds to `ML_MOR_arxiv_ver.tex`, Section 5.1 (lines 781–797):
* Equations (`lyaptenequa`, `lyaptenequa2`): `isTensorEigenvalue4_iff_mem_spectrum`,
  `existsUnique_matrix_discreteLyapunov`, `existsUnique_tensor_discreteLyapunov`,
  `existsUnique_tensor4_discreteLyapunov`, `discreteLyapunov_transpose_eq_self`,
  `section5_diag_eig_solvability_counterexample`.

## Formalization Notes

* Line 796 states only the same-index product condition `λ_{j₁j₂j₁j₂} λ_{j₁j₂j₁j₂} ≠ 1` rather
  than pairwise non-resonance `λ_i λ_j ≠ 1` across all eigenvalue pairs; `A = diag(2, 1/2)` gives
  a counterexample (`section5_diag_eig_solvability_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2305_09361

open scoped Matrix

/-- A complex scalar `μ` is an eigenvalue of `tensor4ToTensor J₁ J₂ J₁ J₂ ℝ A` iff `μ` lies in the
complex spectrum of `A`. -/
theorem isTensorEigenvalue4_iff_mem_spectrum {J₁ J₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (μ : ℂ) :
    IsTensorEigenvalue (tensor4ToTensor J₁ J₂ J₁ J₂ ℝ A) μ ↔
      μ ∈ spectrum ℂ (A.map Complex.ofRealHom) := by
  rw [isTensorEigenvalue_iff_mem_spectrum, Matrix.mem_spectrum_iff_exists_mulVec_eq_smul,
    Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
  let e : MultiIdx ![J₁, J₂] ≃ Fin J₁ × Fin J₂ := finTwoProdEquiv J₁ J₂
  have hmul : ∀ (v : Fin J₁ × Fin J₂ → ℂ),
      ((tensor4ToTensor J₁ J₂ J₁ J₂ ℝ A).map Complex.ofRealHom) *ᵥ (v ∘ e) =
        ((A.map Complex.ofRealHom) *ᵥ v) ∘ e := fun v ↦ by
    ext i
    simp only [Matrix.mulVec, dotProduct, Function.comp_apply, Matrix.map_apply,
      tensor4ToTensor_apply]
    exact e.sum_comp (fun p ↦ (A (e i) p : ℂ) * v p)
  constructor
  · rintro ⟨X, hX0, hAX⟩
    refine ⟨X ∘ e.symm, fun h0 ↦ hX0 ?_, ?_⟩
    · ext i
      have h := congrFun h0 (e i)
      simpa using h
    · have hX : (X ∘ e.symm) ∘ e = X := by ext i; simp
      ext p
      have hp := congrFun (hmul (X ∘ e.symm)) (e.symm p)
      rw [hX] at hp
      have hAXp := congrFun hAX (e.symm p)
      simpa using hp.symm.trans hAXp
  · rintro ⟨v, hv0, hAv⟩
    refine ⟨v ∘ e, fun h0 ↦ hv0 ?_, ?_⟩
    · ext p
      have h := congrFun h0 (e.symm p)
      simpa using h
    · rw [hmul v, hAv]
      rfl

private lemma spectrum_transpose_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) :
    spectrum ℂ Aᵀ = spectrum ℂ A := by
  ext μ
  simp only [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det]
  have htr : (algebraMap ℂ (Matrix ι ι ℂ) μ - A)ᵀ = algebraMap ℂ (Matrix ι ι ℂ) μ - Aᵀ := by
    ext i j
    rw [Matrix.transpose_apply, Matrix.sub_apply, Matrix.sub_apply, Matrix.transpose_apply,
      Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.smul_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.one_apply_ne hij, Matrix.one_apply_ne (Ne.symm hij)]
  rw [← htr, Matrix.det_transpose]

/-- Under full eigenvalue non-resonance `∀ μ ν, μ ∈ spec(A) → ν ∈ spec(A) → μ * ν ≠ 1`, the
discrete matrix Lyapunov equation `X - A * X * Aᵀ = Q` has a unique solution `X` for every `Q`. -/
theorem existsUnique_matrix_discreteLyapunov {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ)
    (hspec : ∀ μ ν : ℂ, μ ∈ spectrum ℂ (A.map Complex.ofRealHom) →
      ν ∈ spectrum ℂ (A.map Complex.ofRealHom) → μ * ν ≠ 1)
    (Q : Matrix ι ι ℝ) :
    ∃! X : Matrix ι ι ℝ, X - A * X * Aᵀ = Q := by
  let L : Matrix ι ι ℝ →ₗ[ℝ] Matrix ι ι ℝ :=
    { toFun := fun X ↦ X - A * X * Aᵀ
      map_add' := fun X Y ↦ by simp only [Matrix.mul_add, Matrix.add_mul]; abel
      map_smul' := fun r X ↦ by
        simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, smul_sub] }
  have hker : ∀ X : Matrix ι ι ℝ, L X = 0 → X = 0 := by
    intro X hX
    have hX_eq : X = A * X * Aᵀ := sub_eq_zero.mp hX
    let Aℂ : Matrix ι ι ℂ := A.map Complex.ofRealHom
    let Xℂ : Matrix ι ι ℂ := X.map Complex.ofRealHom
    have hXℂ_eq : Xℂ = Aℂ * Xℂ * Aℂᵀ := by
      have h := congrArg Complex.ofRealHom.mapMatrix hX_eq
      change X.map Complex.ofRealHom = Complex.ofRealHom.mapMatrix (A * X * Aᵀ) at h
      rw [map_mul, map_mul] at h
      simpa [Aℂ, Xℂ, Matrix.transpose_map] using h
    let f : Module.End ℂ (ι → ℂ) := Matrix.toLin' Aℂᵀ
    have hgen_zero : ∀ k : ℕ, ∀ μ : ℂ, ∀ v : ι → ℂ,
        v ∈ f.genEigenspace μ k → Xℂ *ᵥ v = 0 := by
      intro k
      induction k with
      | zero =>
        intro μ v hv
        have hv0 : v = 0 := by
          simpa [Module.End.mem_genEigenspace_nat] using hv
        simp [hv0]
      | succ k ih =>
        intro μ v hv
        have hv_pow : ((f - μ • 1) ^ (k + 1)) v = 0 := by
          rw [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker] at hv
          exact hv
        let w : ι → ℂ := (f - μ • 1) v
        have hw_mem : w ∈ f.genEigenspace μ k := by
          rw [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker]
          change ((f - μ • 1) ^ k) ((f - μ • 1) v) = 0
          rw [← mul_apply_eq_comp, ← pow_succ]
          exact hv_pow
        have hw_zero : Xℂ *ᵥ w = 0 := ih μ w hw_mem
        have hXv_mul : Xℂ *ᵥ (Aℂᵀ *ᵥ v) = μ • (Xℂ *ᵥ v) := by
          have hw_def : w = Aℂᵀ *ᵥ v - μ • v := rfl
          rw [hw_def, Matrix.mulVec_sub, Matrix.mulVec_smul, sub_eq_zero] at hw_zero
          exact hw_zero
        have hXv_rec : Xℂ *ᵥ v = μ • (Aℂ *ᵥ (Xℂ *ᵥ v)) := by
          calc
            Xℂ *ᵥ v = (Aℂ * Xℂ * Aℂᵀ) *ᵥ v := by rw [← hXℂ_eq]
            _ = Aℂ *ᵥ (Xℂ *ᵥ (Aℂᵀ *ᵥ v)) := by
                  simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
            _ = Aℂ *ᵥ (μ • (Xℂ *ᵥ v)) := by rw [hXv_mul]
            _ = μ • (Aℂ *ᵥ (Xℂ *ᵥ v)) := Matrix.mulVec_smul Aℂ μ _
        by_cases hμ0 : μ = 0
        · rw [hμ0, zero_smul] at hXv_rec
          exact hXv_rec
        · by_contra hy0
          have hv0 : v ≠ 0 := by
            intro h
            apply hy0
            rw [h, Matrix.mulVec_zero]
          have hμ_gen : f.HasGenEigenvalue μ (k + 1) := by
            rw [Module.End.hasGenEigenvalue_iff, ne_eq, Submodule.eq_bot_iff]
            intro hbot
            exact hv0 (hbot v hv)
          have hμ_spec : μ ∈ spectrum ℂ Aℂ := by
            rw [← spectrum_transpose_eq, ← Matrix.spectrum_toLin',
              ← Module.End.hasEigenvalue_iff_mem_spectrum]
            exact Module.End.hasEigenvalue_of_hasGenEigenvalue hμ_gen
          have hμinv_spec : μ⁻¹ ∈ spectrum ℂ Aℂ := by
            rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
            refine ⟨Xℂ *ᵥ v, hy0, ?_⟩
            calc
              Aℂ *ᵥ (Xℂ *ᵥ v) = μ⁻¹ • (μ • (Aℂ *ᵥ (Xℂ *ᵥ v))) := by
                rw [smul_smul, inv_mul_cancel₀ hμ0, one_smul]
              _ = μ⁻¹ • (Xℂ *ᵥ v) := by rw [← hXv_rec]
          exact hspec μ⁻¹ μ hμinv_spec hμ_spec (inv_mul_cancel₀ hμ0)
    have hmax : ∀ μ : ℂ, f.maxGenEigenspace μ ≤ LinearMap.ker (Matrix.toLin' Xℂ) := by
      intro μ v hv
      obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace f μ v).mp hv
      have hvk : v ∈ f.genEigenspace μ k := by
        rwa [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker]
      exact hgen_zero k μ v hvk
    have htop : ⊤ ≤ LinearMap.ker (Matrix.toLin' Xℂ) := by
      rw [← Module.End.iSup_maxGenEigenspace_eq_top f]
      exact iSup_le hmax
    have hXℂ_zero : ∀ v : ι → ℂ, Xℂ *ᵥ v = 0 := fun v ↦
      LinearMap.mem_ker.mp (htop trivial)
    ext i j
    have hij := congrFun (hXℂ_zero (Pi.single j 1)) i
    simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply,
      Pi.zero_apply] at hij
    exact Complex.ofReal_eq_zero.mp (by simpa [Xℂ] using hij)
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    exact hker
  have hsurj : Function.Surjective L := LinearMap.injective_iff_surjective.mp hinj
  obtain ⟨X, hXQ⟩ := hsurj Q
  exact ⟨X, hXQ, fun Y hYQ ↦ hinj (hYQ.trans hXQ.symm)⟩

/-- If `A` satisfies full eigenvalue non-resonance `∀ μ ν, ... → μ * ν ≠ 1` and `Q` is symmetric,
then any matrix solution `X` to `X - A * X * Aᵀ = Q` is itself symmetric (`Xᵀ = X`). -/
theorem matrix_discreteLyapunov_transpose_eq_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ)
    (hspec : ∀ μ ν : ℂ, μ ∈ spectrum ℂ (A.map Complex.ofRealHom) →
      ν ∈ spectrum ℂ (A.map Complex.ofRealHom) → μ * ν ≠ 1)
    {Q X : Matrix ι ι ℝ} (hQ : Qᵀ = Q) (hX : X - A * X * Aᵀ = Q) :
    Xᵀ = X := by
  have hXt : Xᵀ - A * Xᵀ * Aᵀ = Q := by
    calc
      Xᵀ - A * Xᵀ * Aᵀ = (X - A * X * Aᵀ)ᵀ := by
        rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
          Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = Qᵀ := by rw [hX]
      _ = Q := hQ
  obtain ⟨_, _, huniq⟩ := existsUnique_matrix_discreteLyapunov A hspec Q
  exact (huniq Xᵀ hXt).trans (huniq X hX).symm

/-- Unique solvability of the discrete tensor Lyapunov equation `X - A * X * Aᵀ = Q` on general
multi-mode tensors `Tensor J J ℝ` under full eigenvalue non-resonance. -/
theorem existsUnique_tensor_discreteLyapunov {N : ℕ} {J : Fin N → ℕ}
    (A : Tensor J J ℝ)
    (hspec : ∀ μ ν : ℂ, IsTensorEigenvalue A μ → IsTensorEigenvalue A ν → μ * ν ≠ 1)
    (Q : Tensor J J ℝ) :
    ∃! X : Tensor J J ℝ, X - A * X * Aᵀ = Q := by
  refine existsUnique_matrix_discreteLyapunov A (fun μ ν hμ hν ↦ ?_) Q
  exact hspec μ ν ((isTensorEigenvalue_iff_mem_spectrum A μ).mpr hμ)
    ((isTensorEigenvalue_iff_mem_spectrum A ν).mpr hν)

/-- Unique solvability of the 4th-order discrete tensor Lyapunov equation `X - A * X * Aᵀ = Q`
under full eigenvalue non-resonance `∀ μ ν, ... → μ * ν ≠ 1`. -/
theorem existsUnique_tensor4_discreteLyapunov {J₁ J₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ)
    (hspec : ∀ μ ν : ℂ, IsTensorEigenvalue (tensor4ToTensor J₁ J₂ J₁ J₂ ℝ A) μ →
      IsTensorEigenvalue (tensor4ToTensor J₁ J₂ J₁ J₂ ℝ A) ν → μ * ν ≠ 1)
    (Q : Tensor4 J₁ J₂ J₁ J₂ ℝ) :
    ∃! X : Tensor4 J₁ J₂ J₁ J₂ ℝ, X - A * X * Aᵀ = Q := by
  refine existsUnique_matrix_discreteLyapunov A (fun μ ν hμ hν ↦ ?_) Q
  exact hspec μ ν ((isTensorEigenvalue4_iff_mem_spectrum A μ).mpr hμ)
    ((isTensorEigenvalue4_iff_mem_spectrum A ν).mpr hν)

/-- Transpose symmetry for solutions to `X - A * X * Aᵀ = Q` on general `Tensor J J ℝ`. -/
theorem tensor_discreteLyapunov_transpose_eq_self {N : ℕ} {J : Fin N → ℕ}
    (A : Tensor J J ℝ)
    (hspec : ∀ μ ν : ℂ, IsTensorEigenvalue A μ → IsTensorEigenvalue A ν → μ * ν ≠ 1)
    {Q X : Tensor J J ℝ} (hQ : Qᵀ = Q) (hX : X - A * X * Aᵀ = Q) :
    Xᵀ = X :=
  matrix_discreteLyapunov_transpose_eq_self A
    (fun μ ν hμ hν ↦ hspec μ ν ((isTensorEigenvalue_iff_mem_spectrum A μ).mpr hμ)
      ((isTensorEigenvalue_iff_mem_spectrum A ν).mpr hν))
    hQ hX

/-- Under full eigenvalue non-resonance, if `Qᵀ = Q` and `X - A * X * Aᵀ = Q` on `Tensor4`, then
`Xᵀ = X`. -/
theorem discreteLyapunov_transpose_eq_self {J₁ J₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ)
    (hspec : ∀ μ ν : ℂ, IsTensorEigenvalue (tensor4ToTensor J₁ J₂ J₁ J₂ ℝ A) μ →
      IsTensorEigenvalue (tensor4ToTensor J₁ J₂ J₁ J₂ ℝ A) ν → μ * ν ≠ 1)
    {Q X : Tensor4 J₁ J₂ J₁ J₂ ℝ} (hQ : Qᵀ = Q) (hX : X - A * X * Aᵀ = Q) :
    Xᵀ = X :=
  matrix_discreteLyapunov_transpose_eq_self A
    (fun μ ν hμ hν ↦ hspec μ ν ((isTensorEigenvalue4_iff_mem_spectrum A μ).mpr hμ)
      ((isTensorEigenvalue4_iff_mem_spectrum A ν).mpr hν))
    hQ hX

/-- Counterexample to the same-index eigenvalue solvability condition `λ_i * λ_i ≠ 1`:
on `Tensor4 2 1 2 1 ℝ`, `A = diag(2, 1/2)` and `B = ![1, 0]` satisfy `μ * μ ≠ 1` for every
complex eigenvalue `μ` of `A` (`2` and `1/2`), yet `X - A * X * Aᵀ = B * Bᵀ` admits infinitely
many distinct solutions `X₁ ≠ X₂`, violating unique solvability. -/
theorem section5_diag_eig_solvability_counterexample :
    ∃ (A : Tensor4 2 1 2 1 ℝ) (B : Tensor4 2 1 1 1 ℝ),
      B ≠ 0 ∧
      (∀ μ : ℂ, IsTensorEigenvalue (tensor4ToTensor 2 1 2 1 ℝ A) μ → μ * μ ≠ 1) ∧
      (∃ X₁ X₂ : Tensor4 2 1 2 1 ℝ, X₁ ≠ X₂ ∧
        X₁ - A * X₁ * Aᵀ = B * Bᵀ ∧ X₂ - A * X₂ * Aᵀ = B * Bᵀ) ∧
      ¬ ∃! X : Tensor4 2 1 2 1 ℝ, X - A * X * Aᵀ = B * Bᵀ := by
  let A : Tensor4 2 1 2 1 ℝ :=
    Matrix.diagonal fun p : Fin 2 × Fin 1 ↦ if p.1 = 0 then (2 : ℝ) else 1 / 2
  let B : Tensor4 2 1 1 1 ℝ :=
    Matrix.of fun p _ ↦ if p.1 = 0 then (1 : ℝ) else 0
  let X₁ : Tensor4 2 1 2 1 ℝ :=
    Matrix.of fun p q ↦ if p.1 = 0 ∧ q.1 = 0 then -(1 / 3 : ℝ) else 0
  let X₂ : Tensor4 2 1 2 1 ℝ :=
    Matrix.of fun p q ↦
      if p.1 = 0 ∧ q.1 = 0 then -(1 / 3 : ℝ) else if p.1 ≠ q.1 then (1 : ℝ) else 0
  have hB0 : B ≠ 0 := by
    intro h
    have h0 := congr_fun (congr_fun h (0, 0)) (0, 0)
    simp [B] at h0
  have heig : ∀ μ : ℂ, IsTensorEigenvalue (tensor4ToTensor 2 1 2 1 ℝ A) μ → μ * μ ≠ 1 := by
    intro μ hμ
    rw [isTensorEigenvalue4_iff_mem_spectrum, Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hμ
    obtain ⟨v, hv0, hAv⟩ := hμ
    have hAm : A.map Complex.ofRealHom = Matrix.diagonal (fun p : Fin 2 × Fin 1 ↦
        if p.1 = 0 then (2 : ℂ) else 1 / 2) := by
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;> simp [A]
    rw [hAm] at hAv
    have h0 : (2 : ℂ) * v (0, 0) = μ * v (0, 0) := by
      have h0' := congrFun hAv (0, 0)
      rw [Matrix.mulVec_diagonal] at h0'
      simp only [↓reduceIte, Pi.smul_apply, smul_eq_mul] at h0'
      exact h0'
    have h1 : (1 / 2 : ℂ) * v (1, 0) = μ * v (1, 0) := by
      have h1' := congrFun hAv (1, 0)
      have h10 : ((1 : Fin 2) ≠ 0) := by decide
      rw [Matrix.mulVec_diagonal] at h1'
      simp only [ite_eq_right_iff.mpr (fun (h : (1 : Fin 2) = 0) ↦ absurd h h10),
        Pi.smul_apply, smul_eq_mul] at h1'
      exact h1'
    have hv_case : v (0, 0) ≠ 0 ∨ v (1, 0) ≠ 0 := by
      by_contra h
      push Not at h
      apply hv0
      ext ⟨i, j⟩
      fin_cases i <;> fin_cases j
      · exact h.1
      · exact h.2
    rcases hv_case with hne0 | hne1
    · have hμ2 : μ = 2 := by
        have hm : (μ - 2) * v (0, 0) = 0 := by linear_combination -h0
        exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right hne0)
      rw [hμ2]
      norm_num
    · have hμhalf : μ = 1 / 2 := by
        have hm : (μ - 1 / 2) * v (1, 0) = 0 := by linear_combination -h1
        exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right hne1)
      rw [hμhalf]
      norm_num
  have hne : X₁ ≠ X₂ := by
    intro h
    have h01 := congr_fun (congr_fun h (0, 0)) (1, 0)
    simp [X₁, X₂] at h01
  have hsol₁ : X₁ - A * X₁ * Aᵀ = B * Bᵀ := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
      simp [A, B, X₁, Matrix.mul_apply, Fintype.sum_prod_type] ; norm_num
  have hsol₂ : X₂ - A * X₂ * Aᵀ = B * Bᵀ := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
      simp [A, B, X₂, Matrix.mul_apply, Fintype.sum_prod_type] ; norm_num
  refine ⟨A, B, hB0, heig, ⟨X₁, X₂, hne, hsol₁, hsol₂⟩, ?_⟩
  rintro ⟨X, _, huniq⟩
  exact hne ((huniq X₁ hsol₁).trans (huniq X₂ hsol₂).symm)

end Papers.arxiv_2305_09361
