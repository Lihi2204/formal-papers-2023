module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shun Umekawa, Jaeha Lee, Naomichi Hatano,
   "Advantages of the Kirkwood-Dirac distribution among general quasi-probabilities for
   finite-state quantum systems", arXiv:2309.06836 (v1), https://arxiv.org/abs/2309.06836, DOI:
   https://doi.org/10.1093/ptep/ptae005. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_06836.QuasiClassicalization

import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Spin-1 Operators, Exponentials, and Three-State Kirkwood-Dirac Distributions

This module formalizes Section 4 (Subsections 4.1 and 4.2) of Shun Umekawa, Jaeha Lee, and
Naomichi Hatano, *Advantages of the Kirkwood-Dirac distribution among general quasi-probabilities
for finite-state quantum systems* (`arXiv:2309.06836v1`), developing the spin-1 representation of
`su(2)`, expectation-value non-distinguishability, closed-form spin-1 unitary exponentials
(with refutations of two printed misprints), and Propositions 4.1–4.3 on the discrete support,
complete state distinguishability, and reality criterion of the spin-1 `(J₁, J₂)` Kirkwood-Dirac
distribution under standard Lean axioms.

## Source correspondence

Corresponds to `umekawa-lee-hatano.tex` (`arXiv:2309.06836v1`),
Section 4, Subsections 4.1–4.2 (`\label{取り得る値　３次元}`, lines 1133–1375):
Propositions 4.1–4.3 and Equations (111)–(144).

## Formalization notes

- In Subsection 4.2, Equation (113) (lines 1189–1196) prints `(1/2)(e^{-is} + e^{is}) - 1` instead
  of `+ 1` in the `(3, 3)` entry of `exp(-i s J₁^{(1)})` (`0 ≠ 1` at `s = 0`).
- In Subsection 4.2, Equation (114) (lines 1197–1204) prints prefactor `1/4` instead of `1/2` and
  `- 1` instead of `+ 1` in the `(3, 3)` entry of `exp(-i t J₂^{(1)})` (`1/2 ≠ 1` at `(1, 1)`,
  `0 ≠ 1` at `(3, 3)`).
-/

public section

noncomputable section

namespace Papers.arxiv_2309_06836

open Complex Filter MeasureTheory Set
open scoped ComplexOrder ContDiff ENNReal FourierTransform InnerProductSpace Matrix SchwartzMap
  Topology

private lemma sum_dist_apply {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (g : ι → 𝓢'(E, ℂ)) (φ : 𝓢(E, ℂ)) :
    (∑ i ∈ s, g i) φ = ∑ i ∈ s, g i φ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => simp [ih]

private lemma sqrt_two_sq_real : Real.sqrt 2 ^ 2 = 2 :=
  Real.sq_sqrt (by norm_num)

private lemma sqrt_two_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

private lemma inv_sqrt_two_real : (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) * Real.sqrt 2 := by
  have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  field_simp [hne]; linarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private lemma ofReal_inv_sqrt_two :
    ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = (1 / 2 : ℂ) * (Real.sqrt 2 : ℂ) := by
  rw [← Complex.ofReal_inv, inv_sqrt_two_real, Complex.ofReal_mul]; norm_num

private lemma re_ofNat_two : (2 : ℂ).re = 2 := rfl
private lemma im_ofNat_two : (2 : ℂ).im = 0 := rfl

private lemma re_inv_sqrt_two : ((Real.sqrt 2 : ℝ)⁻¹ : ℂ).re = (Real.sqrt 2)⁻¹ := by
  rw [← Complex.ofReal_inv, Complex.ofReal_re]

private lemma im_inv_sqrt_two : ((Real.sqrt 2 : ℝ)⁻¹ : ℂ).im = 0 := by
  rw [← Complex.ofReal_inv, Complex.ofReal_im]

private lemma fin_sum_8 {α : Type*} [AddCommMonoid α] (g : Fin 8 → α) :
    (∑ k : Fin 8, g k) =
      g 0 + (g 1 + (g 2 + (g 3 + (g 4 + (g 5 + (g 6 + (g 7 + 0))))))) := by
  rw [Fin.sum_univ_def]; rfl

private lemma fin_sum_16 {α : Type*} [AddCommMonoid α] (g : Fin 16 → α) :
    (∑ k : Fin 16, g k) =
      g 0 + (g 1 + (g 2 + (g 3 + (g 4 + (g 5 + (g 6 + (g 7 + (g 8 + (g 9 + (g 10 + (g 11 +
        (g 12 + (g 13 + (g 14 + (g 15 + 0))))))))))))))) := by
  rw [Fin.sum_univ_def]; rfl

/-! ### 1. Spin-1 Generators, Spectral Projections, Exponentials, and Expectation Insufficiency -/

/-- The spin-1 generators `J₁^{(1)}, J₂^{(1)}, J₃^{(1)}` indexed by `Fin 3`. -/
def spinOne (i : Fin 3) : Matrix (Fin 3) (Fin 3) ℂ :=
  ![((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • Matrix.of ![![0, 1, 0], ![1, 0, 1], ![0, 1, 0]],
    ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) •
      Matrix.of ![![0, -Complex.I, 0], ![Complex.I, 0, -Complex.I], ![0, Complex.I, 0]],
    Matrix.of ![![1, 0, 0], ![0, 0, 0], ![0, 0, -1]]] i

/-- Definitional formula for `spinOne`. -/
theorem spinOne_def (i : Fin 3) :
    spinOne i =
      ![((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • Matrix.of ![![0, 1, 0], ![1, 0, 1], ![0, 1, 0]],
        ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) •
          Matrix.of ![![0, -Complex.I, 0], ![Complex.I, 0, -Complex.I], ![0, Complex.I, 0]],
        Matrix.of ![![1, 0, 0], ![0, 0, 0], ![0, 0, -1]]] i := by rfl

/-- Explicit `3 × 3` matrix entries of `spinOne 0`, `spinOne 1`, and `spinOne 2`. -/
theorem spinOne_entries :
    spinOne 0 =
        ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • Matrix.of ![![0, 1, 0], ![1, 0, 1], ![0, 1, 0]] ∧
      spinOne 1 =
        ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) •
          Matrix.of ![![0, -Complex.I, 0], ![Complex.I, 0, -Complex.I], ![0, Complex.I, 0]] ∧
      spinOne 2 = Matrix.of ![![1, 0, 0], ![0, 0, 0], ![0, 0, -1]] :=
  ⟨rfl, rfl, rfl⟩

/-- Each spin-1 generator `spinOne i` is Hermitian. -/
theorem isHermitian_spinOne (i : Fin 3) : (spinOne i).IsHermitian := by
  fin_cases i <;>
    (ext a b; fin_cases a <;> fin_cases b <;>
      simp [spinOne, Matrix.conjTranspose_apply, ← Complex.ofReal_inv])

/-- Each spin-1 generator `spinOne i` is traceless. -/
theorem trace_spinOne (i : Fin 3) : (spinOne i).trace = 0 := by
  fin_cases i <;> simp [spinOne, Matrix.trace, Fin.sum_univ_three]

private lemma spinOne_zero_sq :
    spinOne 0 * spinOne 0 =
      ((1 / 2 : ℝ) : ℂ) • Matrix.of ![![1, 0, 1], ![0, 2, 0], ![1, 0, 1]] := by
  rw [spinOne_entries.1, ofReal_inv_sqrt_two]
  ext a b; fin_cases a <;> fin_cases b <;>
    (dsimp; simp only [Matrix.mul_apply, Fin.sum_univ_three]; dsimp; push_cast;
      first | ring1 | { ring_nf; rw [sqrt_two_sq]; ring })

private lemma spinOne_one_sq :
    spinOne 1 * spinOne 1 =
      ((1 / 2 : ℝ) : ℂ) • Matrix.of ![![1, 0, -1], ![0, 2, 0], ![-1, 0, 1]] := by
  rw [spinOne_entries.2.1, ofReal_inv_sqrt_two]
  ext a b; fin_cases a <;> fin_cases b <;>
    (dsimp; simp only [Matrix.mul_apply, Fin.sum_univ_three]; dsimp; push_cast;
      first | ring1 | { ring_nf; rw [sqrt_two_sq, Complex.I_sq]; ring })

private lemma spinOne_two_sq :
    spinOne 2 * spinOne 2 = Matrix.of ![![1, 0, 0], ![0, 0, 0], ![0, 0, 1]] := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [spinOne, Matrix.mul_apply, Fin.sum_univ_three]

/-- Canonical `su(2)` commutation relations `[J₁, J₂] = i J₃`, `[J₂, J₃] = i J₁`, and
`[J₃, J₁] = i J₂` for `spinOne`. -/
theorem spinOne_commutator :
    (spinOne 0 * spinOne 1 - spinOne 1 * spinOne 0 = Complex.I • spinOne 2) ∧
      (spinOne 1 * spinOne 2 - spinOne 2 * spinOne 1 = Complex.I • spinOne 0) ∧
      (spinOne 2 * spinOne 0 - spinOne 0 * spinOne 2 = Complex.I • spinOne 1) := by
  rw [spinOne_entries.1, spinOne_entries.2.1, spinOne_entries.2.2, ofReal_inv_sqrt_two]
  refine ⟨?_, ?_, ?_⟩ <;>
    · ext a b; fin_cases a <;> fin_cases b <;>
        (dsimp; simp only [Matrix.mul_apply, Fin.sum_univ_three]; dsimp; push_cast;
          first | ring1 | { ring_nf; rw [sqrt_two_sq]; ring } |
            { ring_nf; rw [Complex.I_sq]; ring })

/-- Spin-1 Casimir identity `J₁² + J₂² + J₃² = 2 I`. -/
theorem spinOne_casimir :
    spinOne 0 * spinOne 0 + spinOne 1 * spinOne 1 + spinOne 2 * spinOne 2 =
      (2 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  rw [spinOne_zero_sq, spinOne_one_sq, spinOne_two_sq]
  ext a b; fin_cases a <;> fin_cases b <;> simp <;> norm_num

/-- Two distinct three-state density matrices can share all three spin-1 expectation values
`Tr[Jᵢ ρ]`. -/
theorem exists_distinct_densityMatrix_same_spinOne_expectation :
    ∃ ρ₁ ρ₂ : Matrix (Fin 3) (Fin 3) ℂ,
      ρ₁.IsDensityMatrix ∧ ρ₂.IsDensityMatrix ∧ ρ₁ ≠ ρ₂ ∧
        ∀ i : Fin 3, (spinOne i * ρ₁).trace = (spinOne i * ρ₂).trace := by
  let ρ₁ : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.diagonal ![((1 / 2 : ℝ) : ℂ), 0, ((1 / 2 : ℝ) : ℂ)]
  let ρ₂ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![0, 1, 0]
  have hρ₁ : ρ₁.IsDensityMatrix := by
    rw [Matrix.isDensityMatrix_iff]
    refine ⟨Matrix.PosSemidef.diagonal fun i ↦ by
      fin_cases i <;> (dsimp; rw [RCLike.nonneg_iff]; norm_num), ?_⟩
    simp [ρ₁, Matrix.trace, Fin.sum_univ_three]; norm_num
  have hρ₂ : ρ₂.IsDensityMatrix := by
    rw [Matrix.isDensityMatrix_iff]
    refine ⟨Matrix.PosSemidef.diagonal fun i ↦ by
      fin_cases i <;> (dsimp; rw [RCLike.nonneg_iff]; norm_num), ?_⟩
    simp [ρ₂, Matrix.trace, Fin.sum_univ_three]
  have hne : ρ₁ ≠ ρ₂ := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0; simp [ρ₁, ρ₂] at h00
  refine ⟨ρ₁, ρ₂, hρ₁, hρ₂, hne, fun i ↦ ?_⟩
  fin_cases i <;>
    simp [spinOne, ρ₁, ρ₂, Matrix.trace, Fin.sum_univ_three, Matrix.vecMul, dotProduct]

/-- Spin-1 minimal polynomial identity `Jᵢ³ = Jᵢ` for `i ∈ Fin 3`. -/
theorem spinOne_cube (i : Fin 3) : spinOne i * spinOne i * spinOne i = spinOne i := by
  fin_cases i
  · dsimp; rw [spinOne_zero_sq]
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [spinOne, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  · dsimp; rw [spinOne_one_sq]
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [spinOne, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  · dsimp; rw [spinOne_two_sq]
    ext a b; fin_cases a <;> fin_cases b <;> simp [spinOne, Matrix.mul_apply, Fin.sum_univ_three]

/-- Distinct eigenvalues of each spin-1 generator `spinOne i` are `{1, 0, -1}`. -/
theorem eigenvalueFinset_spinOne (i : Fin 3) :
    (isHermitian_spinOne i).eigenvalueFinset = {1, 0, -1} := by
  ext μ
  rw [(isHermitian_spinOne i).mem_eigenvalueFinset_iff_exists_eigenvector]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨v, hv, heig⟩
    have hcube : (spinOne i * spinOne i * spinOne i) *ᵥ v = ((μ : ℂ) ^ 3) • v := by
      have h1 : (spinOne i * spinOne i) *ᵥ v = ((μ : ℂ) ^ 2) • v := by
        rw [← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul, heig, smul_smul, ← sq]; rfl
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_smul, heig, smul_smul]
      congr 1
    rw [spinOne_cube i, heig] at hcube
    have hzero : ((μ : ℂ) ^ 3 - (μ : ℂ)) • v = 0 := by
      rw [sub_smul, ← hcube]; exact sub_self _
    rcases smul_eq_zero.mp hzero with hscal | hv0
    · have hreal : μ ^ 3 - μ = 0 := by exact_mod_cast hscal
      have hfac : μ * (μ - 1) * (μ + 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h12 | h3
      · rcases mul_eq_zero.mp h12 with h0 | h1
        · right; left; exact h0
        · left; linarith
      · right; right; linarith
    · exact absurd hv0 hv
  · intro hμ
    fin_cases i
    · rcases hμ with rfl | rfl | rfl
      · refine ⟨![1, (Real.sqrt 2 : ℂ), 1], fun h ↦ one_ne_zero (congrFun h 0), ?_⟩
        ext r; fin_cases r <;>
          (dsimp [spinOne, Matrix.mulVec, dotProduct]
           rw [Fin.sum_univ_three, ofReal_inv_sqrt_two]; dsimp
           first | ring1 | { ring_nf; rw [sqrt_two_sq]; ring })
      · refine ⟨![1, 0, -1], fun h ↦ one_ne_zero (congrFun h 0), ?_⟩
        ext r; fin_cases r <;>
          (dsimp [spinOne, Matrix.mulVec, dotProduct]; rw [Fin.sum_univ_three]; dsimp; ring)
      · refine ⟨![1, -(Real.sqrt 2 : ℂ), 1], fun h ↦ one_ne_zero (congrFun h 0), ?_⟩
        ext r; fin_cases r <;>
          (dsimp [spinOne, Matrix.mulVec, dotProduct]
           rw [Fin.sum_univ_three, ofReal_inv_sqrt_two]; dsimp; push_cast
           first | ring1 | { ring_nf; rw [sqrt_two_sq]; ring })
    · rcases hμ with rfl | rfl | rfl
      · refine ⟨![1, Complex.I * (Real.sqrt 2 : ℂ), -1], fun h ↦ one_ne_zero (congrFun h 0), ?_⟩
        ext r; fin_cases r <;>
          (dsimp [spinOne, Matrix.mulVec, dotProduct]
           rw [Fin.sum_univ_three, ofReal_inv_sqrt_two]; dsimp
           first | ring1 | { ring_nf; rw [sqrt_two_sq, Complex.I_sq]; ring })
      · refine ⟨![1, 0, 1], fun h ↦ one_ne_zero (congrFun h 0), ?_⟩
        ext r; fin_cases r <;>
          (dsimp [spinOne, Matrix.mulVec, dotProduct]; rw [Fin.sum_univ_three]; dsimp; ring)
      · refine ⟨![1, -Complex.I * (Real.sqrt 2 : ℂ), -1], fun h ↦ one_ne_zero (congrFun h 0), ?_⟩
        ext r; fin_cases r <;>
          (dsimp [spinOne, Matrix.mulVec, dotProduct]
           rw [Fin.sum_univ_three, ofReal_inv_sqrt_two]; dsimp; push_cast
           first | ring1 | { ring_nf; rw [sqrt_two_sq, Complex.I_sq]; ring })
    · rcases hμ with rfl | rfl | rfl
      · refine ⟨![1, 0, 0], fun h ↦ one_ne_zero (congrFun h 0), ?_⟩
        ext r; fin_cases r <;> simp [spinOne, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      · refine ⟨![0, 1, 0], fun h ↦ one_ne_zero (congrFun h 1), ?_⟩
        ext r; fin_cases r <;> simp [spinOne, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      · refine ⟨![0, 0, 1], fun h ↦ one_ne_zero (congrFun h 2), ?_⟩
        ext r; fin_cases r <;> simp [spinOne, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Algebraic formulas for the spin-1 spectral projections onto the `1`, `0`, and `-1`
eigenspaces. -/
theorem eigenvalueProj_spinOne (i : Fin 3) :
    (isHermitian_spinOne i).eigenvalueProj 1 =
        ((1 / 2 : ℝ) : ℂ) • (spinOne i * spinOne i + spinOne i) ∧
      (isHermitian_spinOne i).eigenvalueProj 0 = 1 - spinOne i * spinOne i ∧
      (isHermitian_spinOne i).eigenvalueProj (-1) =
        ((1 / 2 : ℝ) : ℂ) • (spinOne i * spinOne i - spinOne i) := by
  have heig := eigenvalueFinset_spinOne i
  have h10 : (1 : ℝ) ∉ ({0, -1} : Finset ℝ) := by norm_num
  have h01 : (0 : ℝ) ≠ -1 := by norm_num
  have hsum1 := (isHermitian_spinOne i).sum_eigenvalueProj
  rw [heig, Finset.sum_insert h10, Finset.sum_pair h01] at hsum1
  have hsum2 := (isHermitian_spinOne i).sum_smul_eigenvalueProj
  rw [heig, Finset.sum_insert h10, Finset.sum_pair h01] at hsum2
  have hmul := congrArg (spinOne i * ·) hsum2
  simp only [mul_add, mul_smul_comm, (isHermitian_spinOne i).mul_eigenvalueProj] at hmul
  refine ⟨?_, ?_, ?_⟩ <;>
    · ext a b
      have h1 := congrFun (congrFun hsum1 a) b
      have h2 := congrFun (congrFun hsum2 a) b
      have h3 := congrFun (congrFun hmul a) b
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        at h1 h2 h3 ⊢
      push_cast at h1 h2 h3 ⊢
      first
      | linear_combination (1 / 2 : ℂ) * h3 + (1 / 2 : ℂ) * h2
      | linear_combination h1 - h3
      | linear_combination (1 / 2 : ℂ) * h3 - (1 / 2 : ℂ) * h2

private lemma exp_neg_add_exp_pos (s : ℝ) :
    Complex.exp (-Complex.I * (s : ℂ)) + Complex.exp (Complex.I * (s : ℂ)) =
      2 * (Real.cos s : ℂ) := by
  rw [Complex.ofReal_cos, Complex.cos]; ring_nf

private lemma exp_neg_sub_exp_pos (s : ℝ) :
    Complex.exp (-Complex.I * (s : ℂ)) - Complex.exp (Complex.I * (s : ℂ)) =
      -2 * Complex.I * (Real.sin s : ℂ) := by
  rw [Complex.ofReal_sin, Complex.sin]
  field_simp [Complex.I_ne_zero]; ring_nf; rw [Complex.I_sq]; ring

/-- Closed-form matrix exponential `e^{-i s J₁^{(1)}}` in exponential form. -/
theorem unitaryExp_spinOne_zero (s : ℝ) :
    let ems := Complex.exp (-Complex.I * (s : ℂ))
    let eps := Complex.exp (Complex.I * (s : ℂ))
    let r := ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
    unitaryExp (spinOne 0) s =
      ((1 / 2 : ℝ) : ℂ) •
        Matrix.of
          ![![((1 / 2 : ℝ) : ℂ) * (ems + eps) + 1, r * (ems - eps),
              ((1 / 2 : ℝ) : ℂ) * (ems + eps) - 1],
            ![r * (ems - eps), ems + eps, r * (ems - eps)],
            ![((1 / 2 : ℝ) : ℂ) * (ems + eps) - 1, r * (ems - eps),
              ((1 / 2 : ℝ) : ℂ) * (ems + eps) + 1]] := by
  have hp := eigenvalueProj_spinOne 0
  rw [unitaryExp_eq_sum_eigenvalueProj (isHermitian_spinOne 0) s, eigenvalueFinset_spinOne 0,
    Finset.sum_insert (by norm_num), Finset.sum_pair (by norm_num), hp.1, hp.2.1, hp.2.2,
    spinOne_zero_sq]
  ext a b; fin_cases a <;> fin_cases b <;> simp [spinOne] <;> ring

/-- Closed-form matrix exponential `e^{-i s J₁^{(1)}}` in trigonometric form. -/
theorem unitaryExp_spinOne_zero_trig (s : ℝ) :
    unitaryExp (spinOne 0) s =
      ((1 / 2 : ℝ) : ℂ) •
        Matrix.of
          ![![(Real.cos s : ℂ) + 1, -Complex.I * (Real.sqrt 2 : ℂ) * (Real.sin s : ℂ),
              (Real.cos s : ℂ) - 1],
            ![-Complex.I * (Real.sqrt 2 : ℂ) * (Real.sin s : ℂ), 2 * (Real.cos s : ℂ),
              -Complex.I * (Real.sqrt 2 : ℂ) * (Real.sin s : ℂ)],
            ![(Real.cos s : ℂ) - 1, -Complex.I * (Real.sqrt 2 : ℂ) * (Real.sin s : ℂ),
              (Real.cos s : ℂ) + 1]] := by
  rw [unitaryExp_spinOne_zero, exp_neg_add_exp_pos, exp_neg_sub_exp_pos, ofReal_inv_sqrt_two]
  ext a b; fin_cases a <;> fin_cases b <;> dsimp <;> push_cast <;> ring

/-- Closed-form matrix exponential `e^{-i t J₂^{(1)}}` in exponential form. -/
theorem unitaryExp_spinOne_one (t : ℝ) :
    let emt := Complex.exp (-Complex.I * (t : ℂ))
    let ept := Complex.exp (Complex.I * (t : ℂ))
    let r := ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
    unitaryExp (spinOne 1) t =
      ((1 / 2 : ℝ) : ℂ) •
        Matrix.of
          ![![((1 / 2 : ℝ) : ℂ) * (emt + ept) + 1, (-Complex.I * r) * (emt - ept),
              ((-1 / 2 : ℝ) : ℂ) * (emt + ept) + 1],
            ![(Complex.I * r) * (emt - ept), emt + ept, (-Complex.I * r) * (emt - ept)],
            ![((-1 / 2 : ℝ) : ℂ) * (emt + ept) + 1, (Complex.I * r) * (emt - ept),
              ((1 / 2 : ℝ) : ℂ) * (emt + ept) + 1]] := by
  have hp := eigenvalueProj_spinOne 1
  rw [unitaryExp_eq_sum_eigenvalueProj (isHermitian_spinOne 1) t, eigenvalueFinset_spinOne 1,
    Finset.sum_insert (by norm_num), Finset.sum_pair (by norm_num), hp.1, hp.2.1, hp.2.2,
    spinOne_one_sq]
  ext a b; fin_cases a <;> fin_cases b <;> simp [spinOne] <;> ring

/-- Closed-form matrix exponential `e^{-i t J₂^{(1)}}` in trigonometric form. -/
theorem unitaryExp_spinOne_one_trig (t : ℝ) :
    unitaryExp (spinOne 1) t =
      ((1 / 2 : ℝ) : ℂ) •
        Matrix.of
          ![![(Real.cos t : ℂ) + 1, -(Real.sqrt 2 : ℂ) * (Real.sin t : ℂ),
              -(Real.cos t : ℂ) + 1],
            ![(Real.sqrt 2 : ℂ) * (Real.sin t : ℂ), 2 * (Real.cos t : ℂ),
              -(Real.sqrt 2 : ℂ) * (Real.sin t : ℂ)],
            ![-(Real.cos t : ℂ) + 1, (Real.sqrt 2 : ℂ) * (Real.sin t : ℂ),
              (Real.cos t : ℂ) + 1]] := by
  rw [unitaryExp_spinOne_one, exp_neg_add_exp_pos, exp_neg_sub_exp_pos, ofReal_inv_sqrt_two]
  ext a b; fin_cases a <;> fin_cases b <;> dsimp <;> push_cast <;>
    first | ring1 | { ring_nf; rw [Complex.I_sq]; ring }

/-- Closed-form diagonal matrix exponential `e^{-i u J₃^{(1)}}`. -/
theorem unitaryExp_spinOne_two (u : ℝ) :
    unitaryExp (spinOne 2) u =
      Matrix.diagonal
        ![Complex.exp (-Complex.I * (u : ℂ)), 1, Complex.exp (Complex.I * (u : ℂ))] := by
  have hp := eigenvalueProj_spinOne 2
  rw [unitaryExp_eq_sum_eigenvalueProj (isHermitian_spinOne 2) u, eigenvalueFinset_spinOne 2,
    Finset.sum_insert (by norm_num), Finset.sum_pair (by norm_num), hp.1, hp.2.1, hp.2.2,
    spinOne_two_sq]
  ext a b; fin_cases a <;> fin_cases b <;> simp [spinOne] <;> ring

/-- Counterexample refuting the printed `(3, 3)` entry `(1/2)((1/2)(e^{-is}+e^{is}) - 1)` of
`exp(-i s J₁^{(1)})` at `s = 0` (`0 ≠ 1`). -/
theorem unitaryExp_spinOne_zero_printed_counterexample :
    let printedEntry : ℝ → ℂ := fun s ↦
      ((1 / 2 : ℝ) : ℂ) *
        (((1 / 2 : ℝ) : ℂ) * (Complex.exp (-Complex.I * (s : ℂ)) +
          Complex.exp (Complex.I * (s : ℂ))) - 1)
    printedEntry 0 = 0 ∧ unitaryExp (spinOne 0) 0 2 2 = 1 ∧
      printedEntry 0 ≠ unitaryExp (spinOne 0) 0 2 2 := by
  refine ⟨by norm_num, ?_, ?_⟩ <;> (rw [unitaryExp_spinOne_zero]; norm_num)

/-- Counterexample refuting the printed prefactor `1/4` and `(3, 3)` sign `-1` of
`exp(-i t J₂^{(1)})` at `t = 0` (`1/2 ≠ 1` at `(1, 1)` and `0 ≠ 1` at `(3, 3)`). -/
theorem unitaryExp_spinOne_one_printed_counterexample :
    let printedEntry00 : ℝ → ℂ := fun t ↦
      ((1 / 4 : ℝ) : ℂ) *
        (((1 / 2 : ℝ) : ℂ) * (Complex.exp (-Complex.I * (t : ℂ)) +
          Complex.exp (Complex.I * (t : ℂ))) + 1)
    let printedEntry22 : ℝ → ℂ := fun t ↦
      ((1 / 4 : ℝ) : ℂ) *
        (((1 / 2 : ℝ) : ℂ) * (Complex.exp (-Complex.I * (t : ℂ)) +
          Complex.exp (Complex.I * (t : ℂ))) - 1)
    printedEntry00 0 = ((1 / 2 : ℝ) : ℂ) ∧ unitaryExp (spinOne 1) 0 0 0 = 1 ∧
      printedEntry00 0 ≠ unitaryExp (spinOne 1) 0 0 0 ∧
      printedEntry22 0 = 0 ∧ unitaryExp (spinOne 1) 0 2 2 = 1 ∧
      printedEntry22 0 ≠ unitaryExp (spinOne 1) 0 2 2 := by
  refine ⟨by dsimp; norm_num, ?_, ?_, by dsimp; norm_num, ?_, ?_⟩ <;>
    (rw [unitaryExp_spinOne_one]; dsimp; norm_num)

/-! ### 2. Possible Values and Discrete Support of Spin-1 Kirkwood-Dirac Distributions -/

/-- The nine-element finite set `{1, 0, -1} × {1, 0, -1}` of possible-value pairs for
`(J₁^{(1)}, J₂^{(1)})`. -/
def spinOnePossibleValues : Finset (EuclideanSpace ℝ (Fin 2)) :=
  {phaseVec2 1 1, phaseVec2 1 0, phaseVec2 1 (-1), phaseVec2 0 1, phaseVec2 0 0,
    phaseVec2 0 (-1), phaseVec2 (-1) 1, phaseVec2 (-1) 0, phaseVec2 (-1) (-1)}

/-- Membership characterization of `spinOnePossibleValues`. -/
theorem mem_spinOnePossibleValues_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ spinOnePossibleValues ↔
      p = phaseVec2 1 1 ∨ p = phaseVec2 1 0 ∨ p = phaseVec2 1 (-1) ∨
        p = phaseVec2 0 1 ∨ p = phaseVec2 0 0 ∨ p = phaseVec2 0 (-1) ∨
        p = phaseVec2 (-1) 1 ∨ p = phaseVec2 (-1) 0 ∨ p = phaseVec2 (-1) (-1) := by
  simp [spinOnePossibleValues]

/-- Agreement of `spinOnePossibleValues` with `possibleValueFinset` for
`![spinOne 0, spinOne 1]`. -/
theorem possibleValueFinset_spinOne_xy :
    possibleValueFinset
        (A := ![spinOne 0, spinOne 1])
        (fun k ↦ by fin_cases k <;> simp [isHermitian_spinOne]) =
      spinOnePossibleValues := by
  ext p
  rw [mem_possibleValueFinset_iff, isPossibleValue_iff, mem_spinOnePossibleValues_iff]
  have h0 := eigenvalueFinset_spinOne 0
  have h1 := eigenvalueFinset_spinOne 1
  constructor
  · intro hp
    have hp0 : p.ofLp 0 = 1 ∨ p.ofLp 0 = 0 ∨ p.ofLp 0 = -1 := by
      have := hp 0; simp only [Matrix.cons_val_zero] at this
      rwa [h0, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at this
    have hp1 : p.ofLp 1 = 1 ∨ p.ofLp 1 = 0 ∨ p.ofLp 1 = -1 := by
      have := hp 1; simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at this
      rwa [h1, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at this
    rw [← phaseVec2_eta p]
    rcases hp0 with h0' | h0' | h0' <;> rcases hp1 with h1' | h1' | h1' <;> simp [h0', h1']
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) k <;>
      fin_cases k <;> simp [h0, h1]

/-- The eight-point support `{ (±1, ±1), (±1, 0), (0, ±1) }` obtained by omitting `(0, 0)` from
`spinOnePossibleValues`. -/
def spinOneSupportFinset : Finset (EuclideanSpace ℝ (Fin 2)) :=
  {phaseVec2 1 1, phaseVec2 1 0, phaseVec2 1 (-1), phaseVec2 0 1, phaseVec2 0 (-1),
    phaseVec2 (-1) 1, phaseVec2 (-1) 0, phaseVec2 (-1) (-1)}

/-- Membership characterization of `spinOneSupportFinset`. -/
theorem mem_spinOneSupportFinset_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ spinOneSupportFinset ↔
      p = phaseVec2 1 1 ∨ p = phaseVec2 1 0 ∨ p = phaseVec2 1 (-1) ∨
        p = phaseVec2 0 1 ∨ p = phaseVec2 0 (-1) ∨ p = phaseVec2 (-1) 1 ∨
        p = phaseVec2 (-1) 0 ∨ p = phaseVec2 (-1) (-1) := by
  simp [spinOneSupportFinset]

/-- Inclusion `spinOneSupportFinset ⊆ spinOnePossibleValues`. -/
theorem spinOneSupportFinset_subset_possibleValues :
    spinOneSupportFinset ⊆ spinOnePossibleValues := by
  intro p hp; rw [mem_spinOneSupportFinset_iff] at hp; rw [mem_spinOnePossibleValues_iff]; tauto

/-- Summation expansion over the eight-point set `spinOneSupportFinset`. -/
theorem sum_spinOneSupportFinset {M : Type*} [AddCommMonoid M]
    (f : EuclideanSpace ℝ (Fin 2) → M) :
    ∑ α ∈ spinOneSupportFinset, f α =
      f (phaseVec2 1 1) + f (phaseVec2 1 0) + f (phaseVec2 1 (-1)) +
        f (phaseVec2 0 1) + f (phaseVec2 0 (-1)) + f (phaseVec2 (-1) 1) +
        f (phaseVec2 (-1) 0) + f (phaseVec2 (-1) (-1)) := by
  rw [spinOneSupportFinset, Finset.sum_insert (by simp [phaseVec2_inj]; norm_num),
    Finset.sum_insert (by simp [phaseVec2_inj]; norm_num),
    Finset.sum_insert (by simp [phaseVec2_inj]; norm_num),
    Finset.sum_insert (by simp [phaseVec2_inj]; norm_num),
    Finset.sum_insert (by simp [phaseVec2_inj]),
    Finset.sum_insert (by simp [phaseVec2_inj]; norm_num),
    Finset.sum_pair (by simp [phaseVec2_inj])]
  abel

/-- Joint spectral weight matrix `E_{J₁}(α₁) * E_{J₂}(α₂)` at phase-space point `α ∈ ℝ²` for the
spin-1 observables `(J₁, J₂)`. -/
def kdSpinOneWeight (α : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 3) (Fin 3) ℂ :=
  (isHermitian_spinOne 0).eigenvalueProj (α.ofLp 0) *
    (isHermitian_spinOne 1).eigenvalueProj (α.ofLp 1)

/-- Definitional formula for `kdSpinOneWeight`. -/
theorem kdSpinOneWeight_def (α : EuclideanSpace ℝ (Fin 2)) :
    kdSpinOneWeight α =
      (isHermitian_spinOne 0).eigenvalueProj (α.ofLp 0) *
        (isHermitian_spinOne 1).eigenvalueProj (α.ofLp 1) := by rfl

/-- Scalar Kirkwood-Dirac delta-weight `Tr[kdSpinOneWeight α * ρ]` at phase-space point `α ∈ ℝ²`
for the spin-1 observables `(J₁, J₂)` and state operator `ρ`. -/
def kdSpinOneCoeff (ρ : Matrix (Fin 3) (Fin 3) ℂ) (α : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (kdSpinOneWeight α * ρ).trace

/-- Definitional formula for `kdSpinOneCoeff`. -/
theorem kdSpinOneCoeff_def (ρ : Matrix (Fin 3) (Fin 3) ℂ) (α : EuclideanSpace ℝ (Fin 2)) :
    kdSpinOneCoeff ρ α = (kdSpinOneWeight α * ρ).trace := by rfl

private lemma eigenvalueProj_spinOne_zero_entries :
    let r := (Real.sqrt 2 : ℂ)
    (isHermitian_spinOne 0).eigenvalueProj 1 =
        ((1 / 4 : ℝ) : ℂ) • Matrix.of ![![1, r, 1], ![r, 2, r], ![1, r, 1]] ∧
      (isHermitian_spinOne 0).eigenvalueProj 0 =
        ((1 / 2 : ℝ) : ℂ) • Matrix.of ![![1, 0, -1], ![0, 0, 0], ![-1, 0, 1]] ∧
      (isHermitian_spinOne 0).eigenvalueProj (-1) =
        ((1 / 4 : ℝ) : ℂ) • Matrix.of ![![1, -r, 1], ![-r, 2, -r], ![1, -r, 1]] := by
  have hp := eigenvalueProj_spinOne 0
  refine ⟨?_, ?_, ?_⟩
  · rw [hp.1, spinOne_zero_sq, spinOne_entries.1, ofReal_inv_sqrt_two]
    ext a b; fin_cases a <;> fin_cases b <;> simp <;> ring
  · rw [hp.2.1, spinOne_zero_sq]
    ext a b; fin_cases a <;> fin_cases b <;> simp <;> norm_num
  · rw [hp.2.2, spinOne_zero_sq, spinOne_entries.1, ofReal_inv_sqrt_two]
    ext a b; fin_cases a <;> fin_cases b <;> simp <;> ring

private lemma eigenvalueProj_spinOne_one_entries :
    let ir := Complex.I * (Real.sqrt 2 : ℂ)
    (isHermitian_spinOne 1).eigenvalueProj 1 =
        ((1 / 4 : ℝ) : ℂ) • Matrix.of ![![1, -ir, -1], ![ir, 2, -ir], ![-1, ir, 1]] ∧
      (isHermitian_spinOne 1).eigenvalueProj 0 =
        ((1 / 2 : ℝ) : ℂ) • Matrix.of ![![1, 0, 1], ![0, 0, 0], ![1, 0, 1]] ∧
      (isHermitian_spinOne 1).eigenvalueProj (-1) =
        ((1 / 4 : ℝ) : ℂ) • Matrix.of ![![1, ir, -1], ![-ir, 2, ir], ![-1, -ir, 1]] := by
  have hp := eigenvalueProj_spinOne 1
  refine ⟨?_, ?_, ?_⟩
  · rw [hp.1, spinOne_one_sq, spinOne_entries.2.1, ofReal_inv_sqrt_two]
    ext a b; fin_cases a <;> fin_cases b <;> simp <;> ring
  · rw [hp.2.1, spinOne_one_sq]
    ext a b; fin_cases a <;> fin_cases b <;> simp <;> norm_num
  · rw [hp.2.2, spinOne_one_sq, spinOne_entries.2.1, ofReal_inv_sqrt_two]
    ext a b; fin_cases a <;> fin_cases b <;> simp <;> ring

/-- Vanishing of the `(0, 0)` spectral weight `E_{J₁}(0) E_{J₂}(0) = 0`. -/
theorem kdSpinOneWeight_zz : kdSpinOneWeight (phaseVec2 0 0) = 0 := by
  rw [kdSpinOneWeight_def, phaseVec2_ofLp_zero, phaseVec2_ofLp_one,
    eigenvalueProj_spinOne_zero_entries.2.1, eigenvalueProj_spinOne_one_entries.2.1]
  ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- Identical vanishing of the `(0, 0)` Kirkwood-Dirac coefficient `K^{(1)}_{00} = 0`. -/
theorem kdSpinOneCoeff_zz (ρ : Matrix (Fin 3) (Fin 3) ℂ) :
    kdSpinOneCoeff ρ (phaseVec2 0 0) = 0 := by
  rw [kdSpinOneCoeff_def, kdSpinOneWeight_zz, Matrix.zero_mul, Matrix.trace_zero]

/-- Explicit `3 × 3` matrix of the spin-1 Kirkwood-Dirac hashed operator `e^{-i s J₁} e^{-i t J₂}`
at `(s, t) ∈ ℝ²`. -/
theorem kirkwoodDiracHashedOp2_spinOne_xy_matrix (s t : ℝ) :
    let ems := Complex.exp (-Complex.I * (s : ℂ))
    let eps := Complex.exp (Complex.I * (s : ℂ))
    let emt := Complex.exp (-Complex.I * (t : ℂ))
    let ept := Complex.exp (Complex.I * (t : ℂ))
    let r := ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
    kirkwoodDiracHashedOp2 (spinOne 0) (spinOne 1) (phaseVec2 s t) =
      Matrix.of
        ![![(Complex.I / 8) * (ems - eps) * (emt - ept) +
              (1 / 4 : ℂ) * (ems + eps) + (1 / 4 : ℂ) * (emt + ept),
            ((1 / 4 : ℂ) * r) * (ems - eps) * (emt + ept) - ((Complex.I / 2) * r) * (emt - ept),
            (-Complex.I / 8) * (ems - eps) * (emt - ept) +
              (1 / 4 : ℂ) * (ems + eps) - (1 / 4 : ℂ) * (emt + ept)],
          ![((Complex.I / 4) * r) * (ems + eps) * (emt - ept) + ((1 / 2 : ℂ) * r) * (ems - eps),
            (1 / 4 : ℂ) * (ems + eps) * (emt + ept),
            ((-Complex.I / 4) * r) * (ems + eps) * (emt - ept) + ((1 / 2 : ℂ) * r) * (ems - eps)],
          ![(Complex.I / 8) * (ems - eps) * (emt - ept) +
              (1 / 4 : ℂ) * (ems + eps) - (1 / 4 : ℂ) * (emt + ept),
            ((1 / 4 : ℂ) * r) * (ems - eps) * (emt + ept) + ((Complex.I / 2) * r) * (emt - ept),
            (-Complex.I / 8) * (ems - eps) * (emt - ept) +
              (1 / 4 : ℂ) * (ems + eps) + (1 / 4 : ℂ) * (emt + ept)]] := by
  rw [kirkwoodDiracHashedOp2_apply, phaseVec2_ofLp_zero, phaseVec2_ofLp_one,
    unitaryExp_spinOne_zero, unitaryExp_spinOne_one]
  dsimp only; rw [ofReal_inv_sqrt_two]
  ext i j; fin_cases i <;> fin_cases j <;>
    (dsimp; simp only [Matrix.mul_apply, Fin.sum_univ_three]; dsimp; push_cast;
      first | ring1 | { ring_nf; rw [sqrt_two_sq]; ring })

/-- Plane-wave spectral decomposition of `kirkwoodDiracHashedOp2 (spinOne 0) (spinOne 1)` over the
eight-point support set `spinOneSupportFinset`. -/
theorem kirkwoodDiracHashedOp2_spinOne_xy_eq_planeWave_sum (p : EuclideanSpace ℝ (Fin 2)) :
    kirkwoodDiracHashedOp2 (spinOne 0) (spinOne 1) p =
      ∑ α ∈ spinOneSupportFinset,
        Complex.exp (-Complex.I * ⟪p, α⟫_ℝ) • kdSpinOneWeight α := by
  rw [kirkwoodDiracHashedOp2_apply, unitaryExp_eq_sum_eigenvalueProj (isHermitian_spinOne 0),
    unitaryExp_eq_sum_eigenvalueProj (isHermitian_spinOne 1), eigenvalueFinset_spinOne 0,
    eigenvalueFinset_spinOne 1, Finset.sum_insert (by norm_num), Finset.sum_pair (by norm_num),
    Finset.sum_insert (by norm_num), Finset.sum_pair (by norm_num), sum_spinOneSupportFinset]
  have hexp (x y : ℝ) :
      Complex.exp (-Complex.I * (p.ofLp 0 : ℂ) * (x : ℂ)) *
          Complex.exp (-Complex.I * (p.ofLp 1 : ℂ) * (y : ℂ)) =
        Complex.exp (-Complex.I * (⟪p, phaseVec2 x y⟫_ℝ : ℂ)) := by
    rw [← Complex.exp_add]
    have hp : ⟪p, phaseVec2 x y⟫_ℝ = p.ofLp 0 * x + p.ofLp 1 * y := by
      conv_lhs => rw [← phaseVec2_eta p]
      exact inner_phaseVec2 _ _ _ _
    rw [hp]; congr 1; push_cast; ring
  have hzz :
      ((isHermitian_spinOne 0).eigenvalueProj 0 *
        (isHermitian_spinOne 1).eigenvalueProj 0) = 0 := by
    simpa [kdSpinOneWeight_def] using kdSpinOneWeight_zz
  simp only [add_mul, mul_add, smul_mul_smul_comm, hexp, kdSpinOneWeight_def,
    phaseVec2_ofLp_zero, phaseVec2_ofLp_one, hzz, smul_zero, zero_add]
  abel

/-- Discrete Dirac-delta expansion of the spin-1 Kirkwood-Dirac distribution
`kirkwoodDiracDist2 (spinOne 0) (spinOne 1) ρ` over `spinOneSupportFinset`. -/
theorem kirkwoodDiracDist2_spinOne_xy_eq_sum (ρ : Matrix (Fin 3) (Fin 3) ℂ) :
    kirkwoodDiracDist2 (spinOne 0) (spinOne 1) ρ =
      ∑ α ∈ spinOneSupportFinset, kdSpinOneCoeff ρ α • TemperedDistribution.delta α := by
  rw [kirkwoodDiracDist2_def]
  exact qjpd_eq_sum_delta_of_planeWave_sum spinOneSupportFinset kdSpinOneWeight
    kirkwoodDiracHashedOp2_spinOne_xy_eq_planeWave_sum ρ

/-- The distributional support of `kirkwoodDiracDist2 (spinOne 0) (spinOne 1) ρ` is contained in
the eight-point set `spinOneSupportFinset` for every three-state operator `ρ`. -/
theorem dsupport_kirkwoodDiracDist2_spinOne_xy_subset_support (ρ : Matrix (Fin 3) (Fin 3) ℂ) :
    Distribution.dsupport (kirkwoodDiracDist2 (spinOne 0) (spinOne 1) ρ) ⊆
      (spinOneSupportFinset : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [kirkwoodDiracDist2_spinOne_xy_eq_sum]
  exact TemperedDistribution.dsupport_coe_sum_smul_delta_subset spinOneSupportFinset
    (kdSpinOneCoeff ρ)

/-- The distributional support of `kirkwoodDiracDist2 (spinOne 0) (spinOne 1) ρ` is contained in
the nine-point possible-value set `spinOnePossibleValues` for every three-state operator `ρ`. -/
theorem dsupport_kirkwoodDiracDist2_spinOne_xy_subset (ρ : Matrix (Fin 3) (Fin 3) ℂ) :
    Distribution.dsupport (kirkwoodDiracDist2 (spinOne 0) (spinOne 1) ρ) ⊆
      (spinOnePossibleValues : Set (EuclideanSpace ℝ (Fin 2))) :=
  (dsupport_kirkwoodDiracDist2_spinOne_xy_subset_support ρ).trans
    (Finset.coe_subset.mpr spinOneSupportFinset_subset_possibleValues)

/-- The spin-1 Kirkwood-Dirac distribution of `(J₁, J₂)` vanishes away from the eight-point
support `{(±1, ±1), (±1, 0), (0, ±1)}` for every three-state operator `ρ`. -/
theorem isVanishingOn_kirkwoodDiracDist2_spinOne_xy (ρ : Matrix (Fin 3) (Fin 3) ℂ) :
    Distribution.IsVanishingOn (kirkwoodDiracDist2 (spinOne 0) (spinOne 1) ρ)
      (spinOneSupportFinset : Set (EuclideanSpace ℝ (Fin 2)))ᶜ := by
  intro φ hφ
  rw [kirkwoodDiracDist2_spinOne_xy_eq_sum, sum_dist_apply]
  refine Finset.sum_eq_zero fun α hα ↦ ?_
  have hnotMem : α ∉ tsupport (φ : EuclideanSpace ℝ (Fin 2) → ℂ) := fun h ↦ hφ h hα
  simp [image_eq_zero_of_notMem_tsupport hnotMem]

/-! ### 3. Three-State Parametrization and State Distinguishability -/

/-- Eight-real-parameter `3 × 3` Hermitian trace-`1` matrix
`[[a, b - i c, d - i f], [b + i c, 1 - a - g, h - i k], [d + i f, h + i k, g]]`. -/
def densityMat3D (a b c d f g h k : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of
    ![![(a : ℂ), (b : ℂ) - Complex.I * (c : ℂ), (d : ℂ) - Complex.I * (f : ℂ)],
      ![(b : ℂ) + Complex.I * (c : ℂ), ((1 - a - g : ℝ) : ℂ), (h : ℂ) - Complex.I * (k : ℂ)],
      ![(d : ℂ) + Complex.I * (f : ℂ), (h : ℂ) + Complex.I * (k : ℂ), (g : ℂ)]]

/-- Definitional formula for `densityMat3D`. -/
theorem densityMat3D_def (a b c d f g h k : ℝ) :
    densityMat3D a b c d f g h k =
      Matrix.of
        ![![(a : ℂ), (b : ℂ) - Complex.I * (c : ℂ), (d : ℂ) - Complex.I * (f : ℂ)],
          ![(b : ℂ) + Complex.I * (c : ℂ), ((1 - a - g : ℝ) : ℂ), (h : ℂ) - Complex.I * (k : ℂ)],
          ![(d : ℂ) + Complex.I * (f : ℂ), (h : ℂ) + Complex.I * (k : ℂ), (g : ℂ)]] := by
  rfl

/-- `densityMat3D a b c d f g h k` is Hermitian for all real parameters. -/
theorem isHermitian_densityMat3D (a b c d f g h k : ℝ) :
    (densityMat3D a b c d f g h k).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [densityMat3D, Matrix.conjTranspose_apply] <;> ring

/-- `densityMat3D a b c d f g h k` has trace `1` for all real parameters. -/
theorem trace_densityMat3D (a b c d f g h k : ℝ) :
    (densityMat3D a b c d f g h k).trace = 1 := by
  simp [densityMat3D, Matrix.trace, Fin.sum_univ_three]; ring

/-- Every Hermitian trace-`1` `3 × 3` complex matrix is represented by `densityMat3D`. -/
theorem eq_densityMat3D {ρ : Matrix (Fin 3) (Fin 3) ℂ} (hH : ρ.IsHermitian)
    (htr : ρ.trace = 1) :
    ρ = densityMat3D (ρ 0 0).re (ρ 1 0).re (ρ 1 0).im (ρ 2 0).re (ρ 2 0).im
      (ρ 2 2).re (ρ 2 1).re (ρ 2 1).im := by
  have him (i : Fin 3) : (ρ i i).im = 0 := Complex.conj_eq_iff_im.mp
    (by simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH.eq i) i)
  have h01 : ρ 0 1 = star (ρ 1 0) := by
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq 0) 1).symm
  have h02 : ρ 0 2 = star (ρ 2 0) := by
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq 0) 2).symm
  have h12 : ρ 1 2 = star (ρ 2 1) := by
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq 1) 2).symm
  have h11 : ρ 1 1 = 1 - ρ 0 0 - ρ 2 2 := by
    have h := htr
    simp only [Matrix.trace, Fin.sum_univ_three, Matrix.diag_apply] at h
    linear_combination h
  ext i j; fin_cases i <;> fin_cases j <;> dsimp <;>
    (try rw [h01]) <;> (try rw [h02]) <;> (try rw [h11]) <;> (try rw [h12]) <;>
    apply Complex.ext <;> simp [densityMat3D, him 0, him 2]

/-- Injectivity of the eight-parameter representation `densityMat3D`. -/
theorem densityMat3D_inj {a₁ b₁ c₁ d₁ f₁ g₁ h₁ k₁ a₂ b₂ c₂ d₂ f₂ g₂ h₂ k₂ : ℝ} :
    densityMat3D a₁ b₁ c₁ d₁ f₁ g₁ h₁ k₁ = densityMat3D a₂ b₂ c₂ d₂ f₂ g₂ h₂ k₂ ↔
      a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ ∧ d₁ = d₂ ∧ f₁ = f₂ ∧ g₁ = g₂ ∧ h₁ = h₂ ∧ k₁ = k₂ := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [densityMat3D] using congrArg Complex.re (congrFun (congrFun h 0) 0)
    · simpa [densityMat3D] using congrArg Complex.re (congrFun (congrFun h 1) 0)
    · simpa [densityMat3D] using congrArg Complex.im (congrFun (congrFun h 1) 0)
    · simpa [densityMat3D] using congrArg Complex.re (congrFun (congrFun h 2) 0)
    · simpa [densityMat3D] using congrArg Complex.im (congrFun (congrFun h 2) 0)
    · simpa [densityMat3D] using congrArg Complex.re (congrFun (congrFun h 2) 2)
    · simpa [densityMat3D] using congrArg Complex.re (congrFun (congrFun h 2) 1)
    · simpa [densityMat3D] using congrArg Complex.im (congrFun (congrFun h 2) 1)
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl

/-- Explicit `(1, 1)` Kirkwood-Dirac coefficient `K^{(1)}_{++}` for `densityMat3D`. -/
theorem kdSpinOneCoeff_pp (a b c d f g h k : ℝ) :
    kdSpinOneCoeff (densityMat3D a b c d f g h k) (phaseVec2 1 1) =
      (1 / 4 : ℂ) - ((2 - Complex.I) / 8) * (a : ℂ) - ((2 + Complex.I) / 8) * (g : ℂ) +
        (((1 + Complex.I) / 4) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) * ((b : ℂ) + (c : ℂ)) +
        (1 / 4 : ℂ) * (f : ℂ) +
        (((1 - Complex.I) / 4) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) * ((h : ℂ) + (k : ℂ)) := by
  rw [kdSpinOneCoeff_def, kdSpinOneWeight_def, phaseVec2_ofLp_zero, phaseVec2_ofLp_one,
    eigenvalueProj_spinOne_zero_entries.1, eigenvalueProj_spinOne_one_entries.1,
    densityMat3D_def, ofReal_inv_sqrt_two, Matrix.trace]
  simp only [Fin.sum_univ_three, Matrix.diag_apply, Matrix.mul_apply]
  dsimp; push_cast; ring_nf; rw [sqrt_two_sq, Complex.I_sq]; ring

/-- Explicit `(1, 0)` Kirkwood-Dirac coefficient `K^{(1)}_{+0}` for `densityMat3D`. -/
theorem kdSpinOneCoeff_pz (a b c d f g h k : ℝ) :
    kdSpinOneCoeff (densityMat3D a b c d f g h k) (phaseVec2 1 0) =
      (1 / 4 : ℂ) * ((a : ℂ) + (g : ℂ)) +
        ((1 / 2 : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) * ((b : ℂ) - Complex.I * (c : ℂ)) +
        (1 / 2 : ℂ) * (d : ℂ) +
        ((1 / 2 : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) * ((h : ℂ) + Complex.I * (k : ℂ)) := by
  rw [kdSpinOneCoeff_def, kdSpinOneWeight_def, phaseVec2_ofLp_zero, phaseVec2_ofLp_one,
    eigenvalueProj_spinOne_zero_entries.1, eigenvalueProj_spinOne_one_entries.2.1,
    densityMat3D_def, ofReal_inv_sqrt_two, Matrix.trace]
  simp only [Fin.sum_univ_three, Matrix.diag_apply, Matrix.mul_apply]
  dsimp; push_cast; ring

/-- Explicit `(1, -1)` Kirkwood-Dirac coefficient `K^{(1)}_{+-}` for `densityMat3D`. -/
theorem kdSpinOneCoeff_pm (a b c d f g h k : ℝ) :
    kdSpinOneCoeff (densityMat3D a b c d f g h k) (phaseVec2 1 (-1)) =
      (1 / 4 : ℂ) - ((2 + Complex.I) / 8) * (a : ℂ) - ((2 - Complex.I) / 8) * (g : ℂ) +
        (((1 - Complex.I) / 4) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) * ((b : ℂ) - (c : ℂ)) -
        (1 / 4 : ℂ) * (f : ℂ) +
        (((1 + Complex.I) / 4) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) * ((h : ℂ) - (k : ℂ)) := by
  rw [kdSpinOneCoeff_def, kdSpinOneWeight_def, phaseVec2_ofLp_zero, phaseVec2_ofLp_one,
    eigenvalueProj_spinOne_zero_entries.1, eigenvalueProj_spinOne_one_entries.2.2,
    densityMat3D_def, ofReal_inv_sqrt_two, Matrix.trace]
  simp only [Fin.sum_univ_three, Matrix.diag_apply, Matrix.mul_apply]
  dsimp; push_cast; ring_nf; rw [sqrt_two_sq, Complex.I_sq]; ring

/-- Explicit `(0, 1)` Kirkwood-Dirac coefficient `K^{(1)}_{0+}` for `densityMat3D`. -/
theorem kdSpinOneCoeff_zp (a b c d f g h k : ℝ) :
    kdSpinOneCoeff (densityMat3D a b c d f g h k) (phaseVec2 0 1) =
      (1 / 4 : ℂ) * ((a : ℂ) + (g : ℂ)) -
        ((Complex.I / 2) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) * ((b : ℂ) + Complex.I * (c : ℂ)) -
        (1 / 2 : ℂ) * (d : ℂ) +
        ((Complex.I / 2) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) * ((h : ℂ) - Complex.I * (k : ℂ)) := by
  rw [kdSpinOneCoeff_def, kdSpinOneWeight_def, phaseVec2_ofLp_zero, phaseVec2_ofLp_one,
    eigenvalueProj_spinOne_zero_entries.2.1, eigenvalueProj_spinOne_one_entries.1,
    densityMat3D_def, ofReal_inv_sqrt_two, Matrix.trace]
  simp only [Fin.sum_univ_three, Matrix.diag_apply, Matrix.mul_apply]
  dsimp; push_cast; ring

/-- Explicit `(0, -1)` Kirkwood-Dirac coefficient `K^{(1)}_{0-}` for `densityMat3D`. -/
theorem kdSpinOneCoeff_zm (a b c d f g h k : ℝ) :
    kdSpinOneCoeff (densityMat3D a b c d f g h k) (phaseVec2 0 (-1)) =
      (1 / 4 : ℂ) * ((a : ℂ) + (g : ℂ)) +
        ((Complex.I / 2) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) * ((b : ℂ) + Complex.I * (c : ℂ)) -
        (1 / 2 : ℂ) * (d : ℂ) -
        ((Complex.I / 2) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) * ((h : ℂ) - Complex.I * (k : ℂ)) := by
  rw [kdSpinOneCoeff_def, kdSpinOneWeight_def, phaseVec2_ofLp_zero, phaseVec2_ofLp_one,
    eigenvalueProj_spinOne_zero_entries.2.1, eigenvalueProj_spinOne_one_entries.2.2,
    densityMat3D_def, ofReal_inv_sqrt_two, Matrix.trace]
  simp only [Fin.sum_univ_three, Matrix.diag_apply, Matrix.mul_apply]
  dsimp; push_cast; ring

/-- Explicit `(-1, 1)` Kirkwood-Dirac coefficient `K^{(1)}_{-+}` for `densityMat3D`. -/
theorem kdSpinOneCoeff_mp (a b c d f g h k : ℝ) :
    kdSpinOneCoeff (densityMat3D a b c d f g h k) (phaseVec2 (-1) 1) =
      (1 / 4 : ℂ) - ((2 + Complex.I) / 8) * (a : ℂ) - ((2 - Complex.I) / 8) * (g : ℂ) -
        (((1 - Complex.I) / 4) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) * ((b : ℂ) - (c : ℂ)) -
        (1 / 4 : ℂ) * (f : ℂ) -
        (((1 + Complex.I) / 4) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) * ((h : ℂ) - (k : ℂ)) := by
  rw [kdSpinOneCoeff_def, kdSpinOneWeight_def, phaseVec2_ofLp_zero, phaseVec2_ofLp_one,
    eigenvalueProj_spinOne_zero_entries.2.2, eigenvalueProj_spinOne_one_entries.1,
    densityMat3D_def, ofReal_inv_sqrt_two, Matrix.trace]
  simp only [Fin.sum_univ_three, Matrix.diag_apply, Matrix.mul_apply]
  dsimp; push_cast; ring_nf; rw [sqrt_two_sq, Complex.I_sq]; ring

/-- Explicit `(-1, 0)` Kirkwood-Dirac coefficient `K^{(1)}_{-0}` for `densityMat3D`. -/
theorem kdSpinOneCoeff_mz (a b c d f g h k : ℝ) :
    kdSpinOneCoeff (densityMat3D a b c d f g h k) (phaseVec2 (-1) 0) =
      (1 / 4 : ℂ) * ((a : ℂ) + (g : ℂ)) -
        ((1 / 2 : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) * ((b : ℂ) - Complex.I * (c : ℂ)) +
        (1 / 2 : ℂ) * (d : ℂ) -
        ((1 / 2 : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) * ((h : ℂ) + Complex.I * (k : ℂ)) := by
  rw [kdSpinOneCoeff_def, kdSpinOneWeight_def, phaseVec2_ofLp_zero, phaseVec2_ofLp_one,
    eigenvalueProj_spinOne_zero_entries.2.2, eigenvalueProj_spinOne_one_entries.2.1,
    densityMat3D_def, ofReal_inv_sqrt_two, Matrix.trace]
  simp only [Fin.sum_univ_three, Matrix.diag_apply, Matrix.mul_apply]
  dsimp; push_cast; ring

/-- Explicit `(-1, -1)` Kirkwood-Dirac coefficient `K^{(1)}_{--}` for `densityMat3D`. -/
theorem kdSpinOneCoeff_mm (a b c d f g h k : ℝ) :
    kdSpinOneCoeff (densityMat3D a b c d f g h k) (phaseVec2 (-1) (-1)) =
      (1 / 4 : ℂ) - ((2 - Complex.I) / 8) * (a : ℂ) - ((2 + Complex.I) / 8) * (g : ℂ) -
        (((1 + Complex.I) / 4) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) * ((b : ℂ) + (c : ℂ)) +
        (1 / 4 : ℂ) * (f : ℂ) -
        (((1 - Complex.I) / 4) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) * ((h : ℂ) + (k : ℂ)) := by
  rw [kdSpinOneCoeff_def, kdSpinOneWeight_def, phaseVec2_ofLp_zero, phaseVec2_ofLp_one,
    eigenvalueProj_spinOne_zero_entries.2.2, eigenvalueProj_spinOne_one_entries.2.2,
    densityMat3D_def, ofReal_inv_sqrt_two, Matrix.trace]
  simp only [Fin.sum_univ_three, Matrix.diag_apply, Matrix.mul_apply]
  dsimp; push_cast; ring_nf; rw [sqrt_two_sq, Complex.I_sq]; ring

/-- The `16 × 8` real transformation matrix `T` mapping `(a, g, b, c, d, f, h, k)ᵀ` to the real
and imaginary parts of the eight nonzero spin-1 Kirkwood-Dirac coefficients (minus offset). -/
def spinOneKDMatrix : Matrix (Fin 16) (Fin 8) ℝ :=
  let s := (1 / 4 : ℝ) * (Real.sqrt 2)⁻¹
  let t := (1 / 2 : ℝ) * (Real.sqrt 2)⁻¹
  Matrix.of
    ![![-1 / 4, -1 / 4, s, s, 0, 1 / 4, s, s], ![1 / 8, -1 / 8, s, s, 0, 0, -s, -s],
      ![1 / 4, 1 / 4, t, 0, 1 / 2, 0, t, 0], ![0, 0, 0, -t, 0, 0, 0, t],
      ![-1 / 4, -1 / 4, s, -s, 0, -1 / 4, s, -s], ![-1 / 8, 1 / 8, -s, s, 0, 0, s, -s],
      ![1 / 4, 1 / 4, 0, t, -1 / 2, 0, 0, t], ![0, 0, -t, 0, 0, 0, t, 0],
      ![1 / 4, 1 / 4, 0, -t, -1 / 2, 0, 0, -t], ![0, 0, t, 0, 0, 0, -t, 0],
      ![-1 / 4, -1 / 4, -s, s, 0, -1 / 4, -s, s], ![-1 / 8, 1 / 8, s, -s, 0, 0, -s, s],
      ![1 / 4, 1 / 4, -t, 0, 1 / 2, 0, -t, 0], ![0, 0, 0, t, 0, 0, 0, -t],
      ![-1 / 4, -1 / 4, -s, -s, 0, 1 / 4, -s, -s], ![1 / 8, -1 / 8, -s, -s, 0, 0, s, s]]

/-- Definitional formula for `spinOneKDMatrix`. -/
theorem spinOneKDMatrix_def :
    let s := (1 / 4 : ℝ) * (Real.sqrt 2)⁻¹
    let t := (1 / 2 : ℝ) * (Real.sqrt 2)⁻¹
    spinOneKDMatrix =
      Matrix.of
        ![![-1 / 4, -1 / 4, s, s, 0, 1 / 4, s, s], ![1 / 8, -1 / 8, s, s, 0, 0, -s, -s],
          ![1 / 4, 1 / 4, t, 0, 1 / 2, 0, t, 0], ![0, 0, 0, -t, 0, 0, 0, t],
          ![-1 / 4, -1 / 4, s, -s, 0, -1 / 4, s, -s], ![-1 / 8, 1 / 8, -s, s, 0, 0, s, -s],
          ![1 / 4, 1 / 4, 0, t, -1 / 2, 0, 0, t], ![0, 0, -t, 0, 0, 0, t, 0],
          ![1 / 4, 1 / 4, 0, -t, -1 / 2, 0, 0, -t], ![0, 0, t, 0, 0, 0, -t, 0],
          ![-1 / 4, -1 / 4, -s, s, 0, -1 / 4, -s, s], ![-1 / 8, 1 / 8, s, -s, 0, 0, -s, s],
          ![1 / 4, 1 / 4, -t, 0, 1 / 2, 0, -t, 0], ![0, 0, 0, t, 0, 0, 0, -t],
          ![-1 / 4, -1 / 4, -s, -s, 0, 1 / 4, -s, -s], ![1 / 8, -1 / 8, -s, -s, 0, 0, s, s]] := by
  rfl

/-- Constant offset vector `1/4` on the real parts of the four `(±1, ±1)` coefficients. -/
def spinOneKDOffset : Fin 16 → ℝ :=
  ![1 / 4, 0, 0, 0, 1 / 4, 0, 0, 0, 0, 0, 1 / 4, 0, 0, 0, 1 / 4, 0]

/-- Definitional formula for `spinOneKDOffset`. -/
theorem spinOneKDOffset_def :
    spinOneKDOffset = ![1 / 4, 0, 0, 0, 1 / 4, 0, 0, 0, 0, 0, 1 / 4, 0, 0, 0, 1 / 4, 0] := by rfl

/-- Sixteen-component real vector collecting the real and imaginary parts of the eight nonzero
spin-1 Kirkwood-Dirac coefficients of `ρ`. -/
def spinOneKDRowVec (ρ : Matrix (Fin 3) (Fin 3) ℂ) : Fin 16 → ℝ :=
  ![(kdSpinOneCoeff ρ (phaseVec2 1 1)).re, (kdSpinOneCoeff ρ (phaseVec2 1 1)).im,
    (kdSpinOneCoeff ρ (phaseVec2 1 0)).re, (kdSpinOneCoeff ρ (phaseVec2 1 0)).im,
    (kdSpinOneCoeff ρ (phaseVec2 1 (-1))).re, (kdSpinOneCoeff ρ (phaseVec2 1 (-1))).im,
    (kdSpinOneCoeff ρ (phaseVec2 0 1)).re, (kdSpinOneCoeff ρ (phaseVec2 0 1)).im,
    (kdSpinOneCoeff ρ (phaseVec2 0 (-1))).re, (kdSpinOneCoeff ρ (phaseVec2 0 (-1))).im,
    (kdSpinOneCoeff ρ (phaseVec2 (-1) 1)).re, (kdSpinOneCoeff ρ (phaseVec2 (-1) 1)).im,
    (kdSpinOneCoeff ρ (phaseVec2 (-1) 0)).re, (kdSpinOneCoeff ρ (phaseVec2 (-1) 0)).im,
    (kdSpinOneCoeff ρ (phaseVec2 (-1) (-1))).re, (kdSpinOneCoeff ρ (phaseVec2 (-1) (-1))).im]

/-- Definitional formula for `spinOneKDRowVec`. -/
theorem spinOneKDRowVec_def (ρ : Matrix (Fin 3) (Fin 3) ℂ) :
    spinOneKDRowVec ρ =
      ![(kdSpinOneCoeff ρ (phaseVec2 1 1)).re, (kdSpinOneCoeff ρ (phaseVec2 1 1)).im,
        (kdSpinOneCoeff ρ (phaseVec2 1 0)).re, (kdSpinOneCoeff ρ (phaseVec2 1 0)).im,
        (kdSpinOneCoeff ρ (phaseVec2 1 (-1))).re, (kdSpinOneCoeff ρ (phaseVec2 1 (-1))).im,
        (kdSpinOneCoeff ρ (phaseVec2 0 1)).re, (kdSpinOneCoeff ρ (phaseVec2 0 1)).im,
        (kdSpinOneCoeff ρ (phaseVec2 0 (-1))).re, (kdSpinOneCoeff ρ (phaseVec2 0 (-1))).im,
        (kdSpinOneCoeff ρ (phaseVec2 (-1) 1)).re, (kdSpinOneCoeff ρ (phaseVec2 (-1) 1)).im,
        (kdSpinOneCoeff ρ (phaseVec2 (-1) 0)).re, (kdSpinOneCoeff ρ (phaseVec2 (-1) 0)).im,
        (kdSpinOneCoeff ρ (phaseVec2 (-1) (-1))).re,
        (kdSpinOneCoeff ρ (phaseVec2 (-1) (-1))).im] := by rfl

private lemma spinOneKDMatrix_mulVec (a g b c d f h k : ℝ) :
    let s := (1 / 4 : ℝ) * (Real.sqrt 2)⁻¹
    let t := (1 / 2 : ℝ) * (Real.sqrt 2)⁻¹
    spinOneKDMatrix *ᵥ ![a, g, b, c, d, f, h, k] =
      ![-1 / 4 * a - 1 / 4 * g + s * b + s * c + 1 / 4 * f + s * h + s * k,
        1 / 8 * a - 1 / 8 * g + s * b + s * c - s * h - s * k,
        1 / 4 * a + 1 / 4 * g + t * b + 1 / 2 * d + t * h, -t * c + t * k,
        -1 / 4 * a - 1 / 4 * g + s * b - s * c - 1 / 4 * f + s * h - s * k,
        -1 / 8 * a + 1 / 8 * g - s * b + s * c + s * h - s * k,
        1 / 4 * a + 1 / 4 * g + t * c - 1 / 2 * d + t * k, -t * b + t * h,
        1 / 4 * a + 1 / 4 * g - t * c - 1 / 2 * d - t * k, t * b - t * h,
        -1 / 4 * a - 1 / 4 * g - s * b + s * c - 1 / 4 * f - s * h + s * k,
        -1 / 8 * a + 1 / 8 * g + s * b - s * c - s * h + s * k,
        1 / 4 * a + 1 / 4 * g - t * b + 1 / 2 * d - t * h, t * c - t * k,
        -1 / 4 * a - 1 / 4 * g - s * b - s * c + 1 / 4 * f - s * h - s * k,
        1 / 8 * a - 1 / 8 * g - s * b - s * c + s * h + s * k] := by
  ext i
  fin_cases i <;>
    (dsimp [spinOneKDMatrix, Matrix.mulVec, dotProduct]; rw [fin_sum_8]; dsimp; ring)

/-- Matrix-vector identity `K^{(1)} - offset = T *ᵥ ![a, g, b, c, d, f, h, k]` for
`densityMat3D a b c d f g h k`. -/
theorem spinOneKDRowVec_eq_mulVec (a b c d f g h k : ℝ) :
    spinOneKDRowVec (densityMat3D a b c d f g h k) - spinOneKDOffset =
      spinOneKDMatrix *ᵥ ![a, g, b, c, d, f, h, k] := by
  rw [spinOneKDMatrix_mulVec]
  ext i
  fin_cases i <;>
    · dsimp [spinOneKDRowVec, spinOneKDOffset]
      simp only [kdSpinOneCoeff_pp, kdSpinOneCoeff_pz, kdSpinOneCoeff_pm, kdSpinOneCoeff_zp,
        kdSpinOneCoeff_zm, kdSpinOneCoeff_mp, kdSpinOneCoeff_mz, kdSpinOneCoeff_mm,
        Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.div_ofNat_re,
        Complex.one_re, re_ofNat_two, Complex.I_re, Complex.ofReal_re, re_inv_sqrt_two,
        Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.div_ofNat_im,
        Complex.one_im, im_ofNat_two, Complex.I_im, Complex.ofReal_im, im_inv_sqrt_two]
      ring

/-- Explicit `8 × 16` left inverse of `spinOneKDMatrix`. -/
def spinOneKDLeftInv : Matrix (Fin 8) (Fin 16) ℝ :=
  let q := Real.sqrt 2 / 2
  let r := Real.sqrt 2
  Matrix.of
    ![![0, 2, 1 / 2, 0, 0, 0, 1 / 2, 0, 1 / 2, 0, 0, 0, 1 / 2, 0, 0, 2],
      ![0, -2, 1 / 2, 0, 0, 0, 1 / 2, 0, 1 / 2, 0, 0, 0, 1 / 2, 0, 0, -2],
      ![0, 0, q, 0, 0, 0, 0, 0, 0, r, 0, 0, -q, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, q, 0, -q, 0, 0, 0, 0, r, 0, 0],
      ![0, 0, 1 / 2, 0, 0, 0, -1 / 2, 0, -1 / 2, 0, 0, 0, 1 / 2, 0, 0, 0],
      ![1, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0],
      ![0, 0, q, 0, 0, 0, 0, 0, 0, -r, 0, 0, -q, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, q, 0, -q, 0, 0, 0, 0, -r, 0, 0]]

/-- Definitional formula for `spinOneKDLeftInv`. -/
theorem spinOneKDLeftInv_def :
    let q := Real.sqrt 2 / 2
    let r := Real.sqrt 2
    spinOneKDLeftInv =
      Matrix.of
        ![![0, 2, 1 / 2, 0, 0, 0, 1 / 2, 0, 1 / 2, 0, 0, 0, 1 / 2, 0, 0, 2],
          ![0, -2, 1 / 2, 0, 0, 0, 1 / 2, 0, 1 / 2, 0, 0, 0, 1 / 2, 0, 0, -2],
          ![0, 0, q, 0, 0, 0, 0, 0, 0, r, 0, 0, -q, 0, 0, 0],
          ![0, 0, 0, 0, 0, 0, q, 0, -q, 0, 0, 0, 0, r, 0, 0],
          ![0, 0, 1 / 2, 0, 0, 0, -1 / 2, 0, -1 / 2, 0, 0, 0, 1 / 2, 0, 0, 0],
          ![1, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0],
          ![0, 0, q, 0, 0, 0, 0, 0, 0, -r, 0, 0, -q, 0, 0, 0],
          ![0, 0, 0, 0, 0, 0, q, 0, -q, 0, 0, 0, 0, -r, 0, 0]] := by rfl

private lemma spinOneKDLeftInv_mulVec (v : Fin 16 → ℝ) :
    let q := Real.sqrt 2 / 2
    let r := Real.sqrt 2
    spinOneKDLeftInv *ᵥ v =
      ![(1 / 2) * (v 2 + v 6 + v 8 + v 12) + 2 * v 1 + 2 * v 15,
        (1 / 2) * (v 2 + v 6 + v 8 + v 12) - 2 * v 1 - 2 * v 15,
        q * (v 2 - v 12) + r * v 9, q * (v 6 - v 8) + r * v 13,
        (1 / 2) * (v 2 - v 6 - v 8 + v 12), v 0 - v 4 - v 10 + v 14,
        q * (v 2 - v 12) - r * v 9, q * (v 6 - v 8) - r * v 13] := by
  ext i
  fin_cases i <;>
    (dsimp [spinOneKDLeftInv, Matrix.mulVec, dotProduct]; rw [fin_sum_16]; dsimp; ring)

private lemma spinOneKDLeftInv_mul_spinOneKDMatrix_mulVec (v : Fin 8 → ℝ) :
    (spinOneKDLeftInv * spinOneKDMatrix) *ᵥ v = v := by
  have hv : v = ![v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] := by
    ext i; fin_cases i <;> rfl
  rw [← Matrix.mulVec_mulVec]
  conv_lhs => rhs; rw [hv, spinOneKDMatrix_mulVec]
  rw [spinOneKDLeftInv_mulVec]
  ext i
  fin_cases i <;> dsimp <;>
    first | ring1 | { rw [inv_sqrt_two_real]; ring_nf; rw [sqrt_two_sq_real]; ring }

/-- Left-inverse identity `spinOneKDLeftInv * spinOneKDMatrix = 1`. -/
theorem spinOneKDLeftInv_mul_spinOneKDMatrix : spinOneKDLeftInv * spinOneKDMatrix = 1 := by
  ext i j
  have h := congrFun (spinOneKDLeftInv_mul_spinOneKDMatrix_mulVec (Pi.single j 1)) i
  simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply, eq_comm] using h

/-- Full column rank `rank(T) = 8` of the spin-1 Kirkwood-Dirac transformation matrix `T`. -/
theorem rank_spinOneKDMatrix : spinOneKDMatrix.rank = 8 := by
  apply le_antisymm
  · simpa using Matrix.rank_le_width spinOneKDMatrix
  · have hrank : (1 : Matrix (Fin 8) (Fin 8) ℝ).rank ≤ spinOneKDMatrix.rank := by
      rw [← spinOneKDLeftInv_mul_spinOneKDMatrix]
      exact Matrix.rank_mul_le_right spinOneKDLeftInv spinOneKDMatrix
    simpa using hrank

private lemma spinOneKDRowVec_inv (a b c d f g h k : ℝ) :
    spinOneKDLeftInv *ᵥ (spinOneKDRowVec (densityMat3D a b c d f g h k) - spinOneKDOffset) =
      ![a, g, b, c, d, f, h, k] := by
  rw [spinOneKDRowVec_eq_mulVec, Matrix.mulVec_mulVec, spinOneKDLeftInv_mul_spinOneKDMatrix,
    Matrix.one_mulVec]

/-- Linear inversion formula recovering `a` from the spin-1 Kirkwood-Dirac coefficients. -/
theorem kdSpinOneCoeff_inv_a (a b c d f g h k : ℝ) :
    a = (1 / 2 : ℝ) * ((kdSpinOneCoeff (densityMat3D a b c d f g h k) (phaseVec2 1 0)).re +
        (kdSpinOneCoeff (densityMat3D a b c d f g h k) (phaseVec2 0 1)).re +
        (kdSpinOneCoeff (densityMat3D a b c d f g h k) (phaseVec2 0 (-1))).re +
        (kdSpinOneCoeff (densityMat3D a b c d f g h k) (phaseVec2 (-1) 0)).re) +
      2 * (kdSpinOneCoeff (densityMat3D a b c d f g h k) (phaseVec2 1 1)).im +
      2 * (kdSpinOneCoeff (densityMat3D a b c d f g h k) (phaseVec2 (-1) (-1))).im := by
  have h0 := congrFun (spinOneKDRowVec_inv a b c d f g h k) 0
  rw [spinOneKDLeftInv_mulVec] at h0
  simpa [spinOneKDRowVec_def, spinOneKDOffset_def] using h0.symm

/-- Linear inversion formula recovering `g` from the spin-1 Kirkwood-Dirac coefficients. -/
theorem kdSpinOneCoeff_inv_g (a b c d f g h k : ℝ) :
    g = (1 / 2 : ℝ) * ((kdSpinOneCoeff (densityMat3D a b c d f g h k) (phaseVec2 1 0)).re +
        (kdSpinOneCoeff (densityMat3D a b c d f g h k) (phaseVec2 0 1)).re +
        (kdSpinOneCoeff (densityMat3D a b c d f g h k) (phaseVec2 0 (-1))).re +
        (kdSpinOneCoeff (densityMat3D a b c d f g h k) (phaseVec2 (-1) 0)).re) -
      2 * (kdSpinOneCoeff (densityMat3D a b c d f g h k) (phaseVec2 1 1)).im -
      2 * (kdSpinOneCoeff (densityMat3D a b c d f g h k) (phaseVec2 (-1) (-1))).im := by
  have h0 := congrFun (spinOneKDRowVec_inv a b c d f g h k) 1
  rw [spinOneKDLeftInv_mulVec] at h0
  simpa [spinOneKDRowVec_def, spinOneKDOffset_def] using h0.symm

/-- Linear inversion formula recovering `b` from the spin-1 Kirkwood-Dirac coefficients. -/
theorem kdSpinOneCoeff_inv_b (a b c d f g h k : ℝ) :
    b = (Real.sqrt 2 / 2) *
        ((kdSpinOneCoeff (densityMat3D a b c d f g h k) (phaseVec2 1 0)).re -
          (kdSpinOneCoeff (densityMat3D a b c d f g h k) (phaseVec2 (-1) 0)).re) +
      Real.sqrt 2 * (kdSpinOneCoeff (densityMat3D a b c d f g h k) (phaseVec2 0 (-1))).im := by
  have h0 := congrFun (spinOneKDRowVec_inv a b c d f g h k) 2
  rw [spinOneKDLeftInv_mulVec] at h0
  simpa [spinOneKDRowVec_def, spinOneKDOffset_def] using h0.symm

/-- Linear inversion formula recovering `c` from the spin-1 Kirkwood-Dirac coefficients. -/
theorem kdSpinOneCoeff_inv_c (a b c d f g h k : ℝ) :
    c = (Real.sqrt 2 / 2) *
        ((kdSpinOneCoeff (densityMat3D a b c d f g h k) (phaseVec2 0 1)).re -
          (kdSpinOneCoeff (densityMat3D a b c d f g h k) (phaseVec2 0 (-1))).re) +
      Real.sqrt 2 * (kdSpinOneCoeff (densityMat3D a b c d f g h k) (phaseVec2 (-1) 0)).im := by
  have h0 := congrFun (spinOneKDRowVec_inv a b c d f g h k) 3
  rw [spinOneKDLeftInv_mulVec] at h0
  simpa [spinOneKDRowVec_def, spinOneKDOffset_def] using h0.symm

/-- Linear inversion formula recovering `d` from the spin-1 Kirkwood-Dirac coefficients. -/
theorem kdSpinOneCoeff_inv_d (a b c d f g h k : ℝ) :
    d = (1 / 2 : ℝ) * ((kdSpinOneCoeff (densityMat3D a b c d f g h k) (phaseVec2 1 0)).re -
        (kdSpinOneCoeff (densityMat3D a b c d f g h k) (phaseVec2 0 1)).re -
        (kdSpinOneCoeff (densityMat3D a b c d f g h k) (phaseVec2 0 (-1))).re +
        (kdSpinOneCoeff (densityMat3D a b c d f g h k) (phaseVec2 (-1) 0)).re) := by
  have h0 := congrFun (spinOneKDRowVec_inv a b c d f g h k) 4
  rw [spinOneKDLeftInv_mulVec] at h0
  simpa [spinOneKDRowVec_def, spinOneKDOffset_def] using h0.symm

/-- Linear inversion formula recovering `f` from the spin-1 Kirkwood-Dirac coefficients. -/
theorem kdSpinOneCoeff_inv_f (a b c d f g h k : ℝ) :
    f = (kdSpinOneCoeff (densityMat3D a b c d f g h k) (phaseVec2 1 1)).re -
      (kdSpinOneCoeff (densityMat3D a b c d f g h k) (phaseVec2 1 (-1))).re -
      (kdSpinOneCoeff (densityMat3D a b c d f g h k) (phaseVec2 (-1) 1)).re +
      (kdSpinOneCoeff (densityMat3D a b c d f g h k) (phaseVec2 (-1) (-1))).re := by
  have h0 := congrFun (spinOneKDRowVec_inv a b c d f g h k) 5
  rw [spinOneKDLeftInv_mulVec] at h0
  simp [spinOneKDRowVec_def, spinOneKDOffset_def] at h0
  linarith

/-- Linear inversion formula recovering `h` from the spin-1 Kirkwood-Dirac coefficients. -/
theorem kdSpinOneCoeff_inv_h (a b c d f g h k : ℝ) :
    h = (Real.sqrt 2 / 2) *
        ((kdSpinOneCoeff (densityMat3D a b c d f g h k) (phaseVec2 1 0)).re -
          (kdSpinOneCoeff (densityMat3D a b c d f g h k) (phaseVec2 (-1) 0)).re) -
      Real.sqrt 2 * (kdSpinOneCoeff (densityMat3D a b c d f g h k) (phaseVec2 0 (-1))).im := by
  have h0 := congrFun (spinOneKDRowVec_inv a b c d f g h k) 6
  rw [spinOneKDLeftInv_mulVec] at h0
  simpa [spinOneKDRowVec_def, spinOneKDOffset_def] using h0.symm

/-- Linear inversion formula recovering `k` from the spin-1 Kirkwood-Dirac coefficients. -/
theorem kdSpinOneCoeff_inv_k (a b c d f g h k : ℝ) :
    k = (Real.sqrt 2 / 2) *
        ((kdSpinOneCoeff (densityMat3D a b c d f g h k) (phaseVec2 0 1)).re -
          (kdSpinOneCoeff (densityMat3D a b c d f g h k) (phaseVec2 0 (-1))).re) -
      Real.sqrt 2 * (kdSpinOneCoeff (densityMat3D a b c d f g h k) (phaseVec2 (-1) 0)).im := by
  have h0 := congrFun (spinOneKDRowVec_inv a b c d f g h k) 7
  rw [spinOneKDLeftInv_mulVec] at h0
  simpa [spinOneKDRowVec_def, spinOneKDOffset_def] using h0.symm

/-- Two Hermitian trace-`1` three-state operators have the same `(J₁, J₂)` Kirkwood-Dirac
distribution if and only if they are equal. -/
theorem kirkwoodDiracDist2_spinOne_xy_eq_iff {ρ ρ' : Matrix (Fin 3) (Fin 3) ℂ}
    (hρH : ρ.IsHermitian) (hρtr : ρ.trace = 1) (hρ'H : ρ'.IsHermitian) (hρ'tr : ρ'.trace = 1) :
    kirkwoodDiracDist2 (spinOne 0) (spinOne 1) ρ =
        kirkwoodDiracDist2 (spinOne 0) (spinOne 1) ρ' ↔
      ρ = ρ' := by
  refine ⟨fun hdist ↦ ?_, fun h ↦ h ▸ rfl⟩
  rw [eq_densityMat3D hρH hρtr, eq_densityMat3D hρ'H hρ'tr] at hdist ⊢
  set a := (ρ 0 0).re; set b := (ρ 1 0).re; set c := (ρ 1 0).im; set d := (ρ 2 0).re
  set f := (ρ 2 0).im; set g := (ρ 2 2).re; set h := (ρ 2 1).re; set k := (ρ 2 1).im
  set a' := (ρ' 0 0).re; set b' := (ρ' 1 0).re; set c' := (ρ' 1 0).im; set d' := (ρ' 2 0).re
  set f' := (ρ' 2 0).im; set g' := (ρ' 2 2).re; set h' := (ρ' 2 1).re; set k' := (ρ' 2 1).im
  rw [kirkwoodDiracDist2_spinOne_xy_eq_sum, kirkwoodDiracDist2_spinOne_xy_eq_sum,
    TemperedDistribution.sum_smul_delta_eq_iff] at hdist
  have hpp := hdist (phaseVec2 1 1) (by simp [mem_spinOneSupportFinset_iff])
  have hpz := hdist (phaseVec2 1 0) (by simp [mem_spinOneSupportFinset_iff])
  have hpm := hdist (phaseVec2 1 (-1)) (by simp [mem_spinOneSupportFinset_iff])
  have hzp := hdist (phaseVec2 0 1) (by simp [mem_spinOneSupportFinset_iff])
  have hzm := hdist (phaseVec2 0 (-1)) (by simp [mem_spinOneSupportFinset_iff])
  have hmp := hdist (phaseVec2 (-1) 1) (by simp [mem_spinOneSupportFinset_iff])
  have hmz := hdist (phaseVec2 (-1) 0) (by simp [mem_spinOneSupportFinset_iff])
  have hmm := hdist (phaseVec2 (-1) (-1)) (by simp [mem_spinOneSupportFinset_iff])
  rw [densityMat3D_inj]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [kdSpinOneCoeff_inv_a a b c d f g h k, kdSpinOneCoeff_inv_a a' b' c' d' f' g' h' k',
      hpz, hzp, hzm, hmz, hpp, hmm]
  · rw [kdSpinOneCoeff_inv_b a b c d f g h k, kdSpinOneCoeff_inv_b a' b' c' d' f' g' h' k',
      hpz, hmz, hzm]
  · rw [kdSpinOneCoeff_inv_c a b c d f g h k, kdSpinOneCoeff_inv_c a' b' c' d' f' g' h' k',
      hzp, hzm, hmz]
  · rw [kdSpinOneCoeff_inv_d a b c d f g h k, kdSpinOneCoeff_inv_d a' b' c' d' f' g' h' k',
      hpz, hzp, hzm, hmz]
  · rw [kdSpinOneCoeff_inv_f a b c d f g h k, kdSpinOneCoeff_inv_f a' b' c' d' f' g' h' k',
      hpp, hpm, hmp, hmm]
  · rw [kdSpinOneCoeff_inv_g a b c d f g h k, kdSpinOneCoeff_inv_g a' b' c' d' f' g' h' k',
      hpz, hzp, hzm, hmz, hpp, hmm]
  · rw [kdSpinOneCoeff_inv_h a b c d f g h k, kdSpinOneCoeff_inv_h a' b' c' d' f' g' h' k',
      hpz, hmz, hzm]
  · rw [kdSpinOneCoeff_inv_k a b c d f g h k, kdSpinOneCoeff_inv_k a' b' c' d' f' g' h' k',
      hzp, hzm, hmz]

/-- The spin-1 Kirkwood-Dirac distribution of `(J₁, J₂)` completely distinguishes all three-state
density matrices. -/
theorem isStateDistinguishable_kirkwoodDiracDist2_spinOne_xy :
    IsStateDistinguishable (kirkwoodDiracDist2 (spinOne 0) (spinOne 1)) := by
  rw [isStateDistinguishable_iff]
  exact fun _ _ hρ hρ' hdist ↦ (kirkwoodDiracDist2_spinOne_xy_eq_iff hρ.isHermitian hρ.trace
    hρ'.isHermitian hρ'.trace).mp hdist

/-! ### 4. Reality Criterion for Spin-1 Kirkwood-Dirac Distributions -/

/-- Exact reality characterization for the spin-1 `(J₁, J₂)` Kirkwood-Dirac distribution:
`K_ρ` is real-valued if and only if `a = g`, `b = h`, and `c = k`. -/
theorem isRealDist_kirkwoodDiracDist2_spinOne_xy_iff (a b c d f g h k : ℝ) :
    IsRealDist (kirkwoodDiracDist2 (spinOne 0) (spinOne 1) (densityMat3D a b c d f g h k)) ↔
      a = g ∧ b = h ∧ c = k := by
  rw [isRealDist_iff, kirkwoodDiracDist2_spinOne_xy_eq_sum,
    TemperedDistribution.conjDist_sum_smul_delta_eq_self_iff]
  have him :
      (kdSpinOneCoeff (densityMat3D a b c d f g h k) (phaseVec2 1 1)).im =
          (a - g) / 8 + (Real.sqrt 2)⁻¹ * (b + c - h - k) / 4 ∧
        (kdSpinOneCoeff (densityMat3D a b c d f g h k) (phaseVec2 1 0)).im =
          (Real.sqrt 2)⁻¹ * (-c + k) / 2 ∧
        (kdSpinOneCoeff (densityMat3D a b c d f g h k) (phaseVec2 1 (-1))).im =
          -(a - g) / 8 + (Real.sqrt 2)⁻¹ * (-b + c + h - k) / 4 ∧
        (kdSpinOneCoeff (densityMat3D a b c d f g h k) (phaseVec2 0 1)).im =
          (Real.sqrt 2)⁻¹ * (-b + h) / 2 ∧
        (kdSpinOneCoeff (densityMat3D a b c d f g h k) (phaseVec2 0 (-1))).im =
          (Real.sqrt 2)⁻¹ * (b - h) / 2 ∧
        (kdSpinOneCoeff (densityMat3D a b c d f g h k) (phaseVec2 (-1) 1)).im =
          -(a - g) / 8 + (Real.sqrt 2)⁻¹ * (b - c - h + k) / 4 ∧
        (kdSpinOneCoeff (densityMat3D a b c d f g h k) (phaseVec2 (-1) 0)).im =
          (Real.sqrt 2)⁻¹ * (c - k) / 2 ∧
        (kdSpinOneCoeff (densityMat3D a b c d f g h k) (phaseVec2 (-1) (-1))).im =
          (a - g) / 8 + (Real.sqrt 2)⁻¹ * (-b - c + h + k) / 4 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      · simp only [kdSpinOneCoeff_pp, kdSpinOneCoeff_pz, kdSpinOneCoeff_pm, kdSpinOneCoeff_zp,
          kdSpinOneCoeff_zm, kdSpinOneCoeff_mp, kdSpinOneCoeff_mz, kdSpinOneCoeff_mm,
          Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.div_ofNat_re,
          Complex.one_re, re_ofNat_two, Complex.I_re, Complex.ofReal_re, re_inv_sqrt_two,
          Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.div_ofNat_im,
          Complex.one_im, im_ofNat_two, Complex.I_im, Complex.ofReal_im, im_inv_sqrt_two]
        ring
  rcases him with ⟨hpp, hpz, hpm, hzp, hzm, hmp, hmz, hmm⟩
  have hinv_ne : (Real.sqrt 2)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num))
  constructor
  · intro hall
    have e1 := hall (phaseVec2 1 1) (by simp [mem_spinOneSupportFinset_iff])
    have e5 := hall (phaseVec2 0 (-1)) (by simp [mem_spinOneSupportFinset_iff])
    have e7 := hall (phaseVec2 (-1) 0) (by simp [mem_spinOneSupportFinset_iff])
    rw [hzm] at e5; rw [hmz] at e7
    have hbh : b = h := by
      have hm : (Real.sqrt 2)⁻¹ * (b - h) = 0 := by linarith
      linarith [(mul_eq_zero.mp hm).resolve_left hinv_ne]
    have hck : c = k := by
      have hm : (Real.sqrt 2)⁻¹ * (c - k) = 0 := by linarith
      linarith [(mul_eq_zero.mp hm).resolve_left hinv_ne]
    rw [hpp, hbh, hck] at e1
    exact ⟨by linarith, hbh, hck⟩
  · rintro ⟨rfl, rfl, rfl⟩ α hα
    rw [mem_spinOneSupportFinset_iff] at hα
    rcases hα with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> linarith

/-- Explicit `z`-spin expectation `Tr[J₃^{(1)} ρ] = a - g` for `densityMat3D`. -/
theorem trace_spinOne_two_densityMat3D (a b c d f g h k : ℝ) :
    (spinOne 2 * densityMat3D a b c d f g h k).trace = ((a - g : ℝ) : ℂ) := by
  rw [spinOne_entries.2.2, densityMat3D_def, Matrix.trace]
  simp only [Fin.sum_univ_three, Matrix.diag_apply, Matrix.mul_apply]
  dsimp; push_cast; ring

/-- If the spin-1 `(J₁, J₂)` Kirkwood-Dirac distribution of a three-state density matrix `ρ` is
real-valued, then its `z`-spin expectation `Tr[J₃^{(1)} ρ]` vanishes. -/
theorem trace_spinOne_two_eq_zero_of_isRealDist {ρ : Matrix (Fin 3) (Fin 3) ℂ}
    (hρ : ρ.IsDensityMatrix) :
    IsRealDist (kirkwoodDiracDist2 (spinOne 0) (spinOne 1) ρ) → (spinOne 2 * ρ).trace = 0 := by
  intro hreal
  rw [eq_densityMat3D hρ.isHermitian hρ.trace] at hreal ⊢
  rw [isRealDist_kirkwoodDiracDist2_spinOne_xy_iff] at hreal
  rw [trace_spinOne_two_densityMat3D, hreal.1, sub_self, Complex.ofReal_zero]

/-- Counterexample showing the converse fails: a three-state density matrix with
`Tr[J₃^{(1)} ρ] = 0` need not have a real-valued `(J₁, J₂)` Kirkwood-Dirac distribution. -/
theorem exists_densityMatrix_trace_spinOne_two_zero_not_isRealDist :
    ∃ ρ : Matrix (Fin 3) (Fin 3) ℂ,
      ρ.IsDensityMatrix ∧ (spinOne 2 * ρ).trace = 0 ∧
        ¬ IsRealDist (kirkwoodDiracDist2 (spinOne 0) (spinOne 1) ρ) := by
  let ρ := densityMat3D (1 / 3) (1 / 3) 0 0 0 (1 / 3) 0 0
  have hdecomp :
      ρ = ((1 / 3 : ℝ) • Matrix.vecMulVec (![1, 1, 0] : Fin 3 → ℂ) (star ![1, 1, 0]) +
        (1 / 3 : ℝ) • Matrix.vecMulVec (![0, 0, 1] : Fin 3 → ℂ) (star ![0, 0, 1])) := by
    ext i j
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, Matrix.vecMulVec_apply]
    fin_cases i <;> fin_cases j <;> simp [ρ, densityMat3D]; norm_num
  have hρ : ρ.IsDensityMatrix := by
    rw [Matrix.isDensityMatrix_iff]
    refine ⟨?_, trace_densityMat3D _ _ _ _ _ _ _ _⟩
    rw [hdecomp]
    exact ((Matrix.posSemidef_vecMulVec_self_star _).smul (by norm_num)).add
      ((Matrix.posSemidef_vecMulVec_self_star _).smul (by norm_num))
  refine ⟨ρ, hρ, ?_, ?_⟩
  · rw [trace_spinOne_two_densityMat3D]; norm_num
  · rw [isRealDist_kirkwoodDiracDist2_spinOne_xy_iff]; norm_num

end Papers.arxiv_2309_06836
