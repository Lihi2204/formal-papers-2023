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

public import Papers.arxiv_2309_06836.BlochSphere

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# General Features of Spin-1/2 Kirkwood-Dirac Distributions

This module formalizes Subsection 3.3 of Shun Umekawa, Jaeha Lee, and Naomichi Hatano,
*Advantages of the Kirkwood-Dirac distribution among general quasi-probabilities for finite-state
quantum systems* (`arXiv:2309.06836v1`), establishing the discrete support, state
distinguishability, and Bloch-equatorial reality criterion of spin-1/2 Kirkwood-Dirac
distributions under standard Lean axioms.

## Main declarations

- **Discrete plane-wave decomposition and possible-value support**: `kdSpinHalfWeight`,
  `kdSpinHalfCoeff`, `mem_spinHalfPossibleValues_iff`, `spinHalfPossibleValues_eq`,
  `sum_spinHalfPossibleValues`, `kirkwoodDiracHashedOp2_spinHalf_xy_matrix`,
  `kirkwoodDiracHashedOp2_spinHalf_xy_eq_planeWave_sum`,
  `qjsd_kirkwoodDiracHashedOp2_spinHalf_xy_entries`, `kirkwoodDiracDist2_spinHalf_xy_eq_sum`,
  `dsupport_kirkwoodDiracDist2_spinHalf_xy_subset`, `isVanishingOn_kirkwoodDiracDist2_spinHalf_xy`.
- **Two-state parametrization and state distinguishability**: `densityMat2D`, `eq_densityMat2D`,
  `kdSpinHalfCoeff_pp`, `kdSpinHalfCoeff_pm`, `kdSpinHalfCoeff_mp`, `kdSpinHalfCoeff_mm`,
  `kdSpinHalfCoeff_inv_a`, `kdSpinHalfCoeff_inv_b`, `kdSpinHalfCoeff_inv_c`,
  `kirkwoodDiracDist2_spinHalf_xy_eq_iff`, `isStateDistinguishable_kirkwoodDiracDist2_spinHalf_xy`.
- **Bloch equatorial states and real Kirkwood-Dirac distributions**: `ketBloch`, `rhoBloch`,
  `rhoBloch_eq`, `blochVec_rhoBloch`, `rhoBloch_chord_mixture`,
  `exists_theta_phi_of_bloch_xy_plane`, `trace_spinHalf_two_eq_zero_iff_isRealDist`.

## Source correspondence

Corresponds to `umekawa-lee-hatano.tex` (`arXiv:2309.06836v1`),
Subsection 3.3 (`\label{取り得る値　２次元}`, lines 595–815): Proposition 3.1, Proposition 3.2,
Lemma 3.1, Proposition 3.3, and Equations (51)–(73).

## Formalization notes

No source formula adjustments were required in Subsection 3.3.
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

private lemma exp_I_mul_ofReal (φ : ℝ) :
    Complex.exp (Complex.I * (φ : ℂ)) = (Real.cos φ : ℂ) + Complex.I * (Real.sin φ : ℂ) := by
  have h := Complex.exp_mul_I (φ : ℂ)
  rw [Complex.ofReal_cos, Complex.ofReal_sin]
  calc Complex.exp (Complex.I * (φ : ℂ)) = Complex.exp ((φ : ℂ) * Complex.I) := by congr 1; ring
    _ = _ := by rw [h]; ring

private lemma exp_neg_I_mul_ofReal (φ : ℝ) :
    Complex.exp (-Complex.I * (φ : ℂ)) = (Real.cos φ : ℂ) - Complex.I * (Real.sin φ : ℂ) := by
  have h := Complex.exp_mul_I (-(φ : ℂ))
  rw [Complex.cos_neg, Complex.sin_neg] at h
  rw [Complex.ofReal_cos, Complex.ofReal_sin]
  calc Complex.exp (-Complex.I * (φ : ℂ)) = Complex.exp (-(φ : ℂ) * Complex.I) := by congr 1; ring
    _ = _ := by rw [h]; ring

/-! ### 1. Possible Values of Spin-1/2 Kirkwood-Dirac Distributions (Subsection 3.3) -/

private lemma eigenvalueProj_spinHalf_pair (i : Fin 3) :
    (isHermitian_spinHalf i).eigenvalueProj (1 / 2) = ((1 / 2 : ℝ) : ℂ) • (1 + pauliMat i) ∧
      (isHermitian_spinHalf i).eigenvalueProj (-1 / 2) = ((1 / 2 : ℝ) : ℂ) • (1 - pauliMat i) := by
  have heig := eigenvalueFinset_spinHalf i
  have hne : (1 / 2 : ℝ) ≠ -1 / 2 := by norm_num
  have hsum1 := (isHermitian_spinHalf i).sum_eigenvalueProj
  rw [heig, Finset.sum_pair hne] at hsum1
  have hsum2 := (isHermitian_spinHalf i).sum_smul_eigenvalueProj.trans (spinHalf_def i)
  rw [heig, Finset.sum_pair hne] at hsum2
  refine ⟨?_, ?_⟩ <;>
    · ext a b
      have h1 := congrFun (congrFun hsum1 a) b
      have h2 := congrFun (congrFun hsum2 a) b
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h1 h2 ⊢
      push_cast at h1 h2 ⊢
      first
      | linear_combination (1 / 2 : ℂ) * h1 + h2
      | linear_combination (1 / 2 : ℂ) * h1 - h2

/-- Membership characterization of the four-point possible-value set `spinHalfPossibleValues`. -/
theorem mem_spinHalfPossibleValues_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ spinHalfPossibleValues ↔
      p = phaseVec2 (1 / 2) (1 / 2) ∨ p = phaseVec2 (1 / 2) (-1 / 2) ∨
        p = phaseVec2 (-1 / 2) (1 / 2) ∨ p = phaseVec2 (-1 / 2) (-1 / 2) := by
  rw [← possibleValueFinset_spinHalf_xy, mem_possibleValueFinset_iff, isPossibleValue_iff]
  have h0 := eigenvalueFinset_spinHalf 0
  have h1 := eigenvalueFinset_spinHalf 1
  constructor
  · intro hp
    have hp0 : p.ofLp 0 = 1 / 2 ∨ p.ofLp 0 = -1 / 2 := by
      have := hp 0; simp only [Matrix.cons_val_zero] at this
      rwa [h0, Finset.mem_insert, Finset.mem_singleton] at this
    have hp1 : p.ofLp 1 = 1 / 2 ∨ p.ofLp 1 = -1 / 2 := by
      have := hp 1; simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at this
      rwa [h1, Finset.mem_insert, Finset.mem_singleton] at this
    rw [← phaseVec2_eta p]
    rcases hp0 with h0' | h0' <;> rcases hp1 with h1' | h1' <;> simp [h0', h1']
  · rintro (rfl | rfl | rfl | rfl) k <;> fin_cases k <;> simp [h0, h1]

/-- Explicit four-element `Finset` representation of `spinHalfPossibleValues`. -/
theorem spinHalfPossibleValues_eq :
    spinHalfPossibleValues =
      {phaseVec2 (1 / 2) (1 / 2), phaseVec2 (1 / 2) (-1 / 2),
        phaseVec2 (-1 / 2) (1 / 2), phaseVec2 (-1 / 2) (-1 / 2)} := by
  ext p; simp [mem_spinHalfPossibleValues_iff]

/-- Joint spectral weight matrix `E_{J₁}(α₁) * E_{J₂}(α₂)` at phase-space point `α ∈ ℝ²` for the
spin-1/2 observables `(J₁, J₂)`. -/
def kdSpinHalfWeight (α : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℂ :=
  (isHermitian_spinHalf 0).eigenvalueProj (α.ofLp 0) *
    (isHermitian_spinHalf 1).eigenvalueProj (α.ofLp 1)

/-- Definitional formula for `kdSpinHalfWeight`. -/
theorem kdSpinHalfWeight_def (α : EuclideanSpace ℝ (Fin 2)) :
    kdSpinHalfWeight α =
      (isHermitian_spinHalf 0).eigenvalueProj (α.ofLp 0) *
        (isHermitian_spinHalf 1).eigenvalueProj (α.ofLp 1) := by rfl

/-- Scalar Kirkwood-Dirac delta-weight `Tr[kdSpinHalfWeight α * ρ]` at phase-space point `α ∈ ℝ²`
for the spin-1/2 observables `(J₁, J₂)` and state operator `ρ`. -/
def kdSpinHalfCoeff (ρ : Matrix (Fin 2) (Fin 2) ℂ) (α : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (kdSpinHalfWeight α * ρ).trace

/-- Definitional formula for `kdSpinHalfCoeff`. -/
theorem kdSpinHalfCoeff_def (ρ : Matrix (Fin 2) (Fin 2) ℂ) (α : EuclideanSpace ℝ (Fin 2)) :
    kdSpinHalfCoeff ρ α = (kdSpinHalfWeight α * ρ).trace := by rfl

/-- Summation formula expanding any sum over the four-point set `spinHalfPossibleValues`. -/
theorem sum_spinHalfPossibleValues {M : Type*} [AddCommMonoid M]
    (f : EuclideanSpace ℝ (Fin 2) → M) :
    ∑ α ∈ spinHalfPossibleValues, f α =
      f (phaseVec2 (1 / 2) (1 / 2)) + f (phaseVec2 (1 / 2) (-1 / 2)) +
        f (phaseVec2 (-1 / 2) (1 / 2)) + f (phaseVec2 (-1 / 2) (-1 / 2)) := by
  have h12 : phaseVec2 (1 / 2) (1 / 2) ∉
      ({phaseVec2 (1 / 2) (-1 / 2), phaseVec2 (-1 / 2) (1 / 2),
        phaseVec2 (-1 / 2) (-1 / 2)} : Finset (EuclideanSpace ℝ (Fin 2))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, phaseVec2_inj]; norm_num
  have h23 : phaseVec2 (1 / 2) (-1 / 2) ∉
      ({phaseVec2 (-1 / 2) (1 / 2),
        phaseVec2 (-1 / 2) (-1 / 2)} : Finset (EuclideanSpace ℝ (Fin 2))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, phaseVec2_inj]; norm_num
  have h34 : phaseVec2 (-1 / 2) (1 / 2) ≠ phaseVec2 (-1 / 2) (-1 / 2) := by
    simp only [ne_eq, phaseVec2_inj]; norm_num
  rw [spinHalfPossibleValues_eq, Finset.sum_insert h12, Finset.sum_insert h23, Finset.sum_pair h34]
  abel

/-- Explicit `2 × 2` matrix of the spin-1/2 Kirkwood-Dirac hashed operator `e^{-i s J₁} e^{-i t J₂}`
at `(s, t) ∈ ℝ²`. -/
theorem kirkwoodDiracHashedOp2_spinHalf_xy_matrix (s t : ℝ) :
    kirkwoodDiracHashedOp2 (spinHalf 0) (spinHalf 1) (phaseVec2 s t) =
      Matrix.of
        ![![(Real.cos (s / 2) : ℂ) * (Real.cos (t / 2) : ℂ) -
              Complex.I * (Real.sin (s / 2) : ℂ) * (Real.sin (t / 2) : ℂ),
            -(Real.cos (s / 2) : ℂ) * (Real.sin (t / 2) : ℂ) -
              Complex.I * (Real.sin (s / 2) : ℂ) * (Real.cos (t / 2) : ℂ)],
          ![(Real.cos (s / 2) : ℂ) * (Real.sin (t / 2) : ℂ) -
              Complex.I * (Real.sin (s / 2) : ℂ) * (Real.cos (t / 2) : ℂ),
            (Real.cos (s / 2) : ℂ) * (Real.cos (t / 2) : ℂ) +
              Complex.I * (Real.sin (s / 2) : ℂ) * (Real.sin (t / 2) : ℂ)]] := by
  rw [kirkwoodDiracHashedOp2_apply, phaseVec2_ofLp_zero, phaseVec2_ofLp_one,
    unitaryExp_spinHalf_zero, unitaryExp_spinHalf_one]
  ext i j; fin_cases i <;> fin_cases j <;>
    (dsimp [Matrix.mul_apply]; simp only [Fin.sum_univ_two]; dsimp; ring)

private lemma kdSpinHalfWeight_matrices :
    kdSpinHalfWeight (phaseVec2 (1 / 2) (1 / 2)) =
        ((1 / 4 : ℝ) : ℂ) •
          Matrix.of ![![1 + Complex.I, 1 - Complex.I], ![1 + Complex.I, 1 - Complex.I]] ∧
      kdSpinHalfWeight (phaseVec2 (1 / 2) (-1 / 2)) =
        ((1 / 4 : ℝ) : ℂ) •
          Matrix.of ![![1 - Complex.I, 1 + Complex.I], ![1 - Complex.I, 1 + Complex.I]] ∧
      kdSpinHalfWeight (phaseVec2 (-1 / 2) (1 / 2)) =
        ((1 / 4 : ℝ) : ℂ) •
          Matrix.of ![![1 - Complex.I, -1 - Complex.I], ![-1 + Complex.I, 1 + Complex.I]] ∧
      kdSpinHalfWeight (phaseVec2 (-1 / 2) (-1 / 2)) =
        ((1 / 4 : ℝ) : ℂ) •
          Matrix.of ![![1 + Complex.I, -1 + Complex.I], ![-1 - Complex.I, 1 - Complex.I]] := by
  have hp0 := eigenvalueProj_spinHalf_pair 0
  have hp1 := eigenvalueProj_spinHalf_pair 1
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · rw [kdSpinHalfWeight_def, phaseVec2_ofLp_zero, phaseVec2_ofLp_one]
      simp only [hp0.1, hp0.2, hp1.1, hp1.2, pauliMat_entries.1, pauliMat_entries.2.1]
      ext i j; fin_cases i <;> fin_cases j <;>
        (dsimp [Matrix.mul_apply]
         simp only [Fin.sum_univ_two, Matrix.one_apply, ↓reduceIte, Fin.isValue, zero_ne_one,
           one_ne_zero]
         dsimp; push_cast; ring)

/-- Plane-wave spectral decomposition of `kirkwoodDiracHashedOp2 (spinHalf 0) (spinHalf 1)` over
the four possible-value points `(±1/2, ±1/2)`. -/
theorem kirkwoodDiracHashedOp2_spinHalf_xy_eq_planeWave_sum (p : EuclideanSpace ℝ (Fin 2)) :
    kirkwoodDiracHashedOp2 (spinHalf 0) (spinHalf 1) p =
      ∑ α ∈ spinHalfPossibleValues, Complex.exp (-Complex.I * ⟪p, α⟫_ℝ) • kdSpinHalfWeight α := by
  have hne : (1 / 2 : ℝ) ≠ -1 / 2 := by norm_num
  rw [kirkwoodDiracHashedOp2_apply, unitaryExp_eq_sum_eigenvalueProj (isHermitian_spinHalf 0),
    unitaryExp_eq_sum_eigenvalueProj (isHermitian_spinHalf 1), eigenvalueFinset_spinHalf 0,
    eigenvalueFinset_spinHalf 1, Finset.sum_pair hne, Finset.sum_pair hne,
    sum_spinHalfPossibleValues]
  have hexp (x y : ℝ) :
      Complex.exp (-Complex.I * (p.ofLp 0 : ℂ) * (x : ℂ)) *
          Complex.exp (-Complex.I * (p.ofLp 1 : ℂ) * (y : ℂ)) =
        Complex.exp (-Complex.I * (⟪p, phaseVec2 x y⟫_ℝ : ℂ)) := by
    rw [← Complex.exp_add]
    have hp : ⟪p, phaseVec2 x y⟫_ℝ = p.ofLp 0 * x + p.ofLp 1 * y := by
      conv_lhs => rw [← phaseVec2_eta p]
      exact inner_phaseVec2 _ _ _ _
    rw [hp]; congr 1; push_cast; ring
  simp only [add_mul, mul_add, smul_mul_smul_comm, hexp, kdSpinHalfWeight_def,
    phaseVec2_ofLp_zero, phaseVec2_ofLp_one]
  abel

/-- Explicit Dirac-delta entries of the spin-1/2 Kirkwood-Dirac quasi-joint-spectral distribution
`qjsd (kirkwoodDiracHashedOp2 (spinHalf 0) (spinHalf 1))`. -/
theorem qjsd_kirkwoodDiracHashedOp2_spinHalf_xy_entries :
    let Q := qjsd (kirkwoodDiracHashedOp2 (spinHalf 0) (spinHalf 1))
    let δpp := TemperedDistribution.delta (phaseVec2 (1 / 2) (1 / 2))
    let δpm := TemperedDistribution.delta (phaseVec2 (1 / 2) (-1 / 2))
    let δmp := TemperedDistribution.delta (phaseVec2 (-1 / 2) (1 / 2))
    let δmm := TemperedDistribution.delta (phaseVec2 (-1 / 2) (-1 / 2))
    Q 0 0 = ((1 + Complex.I) / 4 : ℂ) • δpp + ((1 - Complex.I) / 4 : ℂ) • δpm +
        ((1 - Complex.I) / 4 : ℂ) • δmp + ((1 + Complex.I) / 4 : ℂ) • δmm ∧
      Q 0 1 = ((1 - Complex.I) / 4 : ℂ) • δpp + ((1 + Complex.I) / 4 : ℂ) • δpm +
          ((-1 - Complex.I) / 4 : ℂ) • δmp + ((-1 + Complex.I) / 4 : ℂ) • δmm ∧
      Q 1 0 = ((1 + Complex.I) / 4 : ℂ) • δpp + ((1 - Complex.I) / 4 : ℂ) • δpm +
          ((-1 + Complex.I) / 4 : ℂ) • δmp + ((-1 - Complex.I) / 4 : ℂ) • δmm ∧
      Q 1 1 = ((1 - Complex.I) / 4 : ℂ) • δpp + ((1 + Complex.I) / 4 : ℂ) • δpm +
          ((1 + Complex.I) / 4 : ℂ) • δmp + ((1 - Complex.I) / 4 : ℂ) • δmm := by
  have hQ (i j : Fin 2) :=
    qjsd_eq_sum_delta_of_planeWave_sum spinHalfPossibleValues kdSpinHalfWeight
      kirkwoodDiracHashedOp2_spinHalf_xy_eq_planeWave_sum i j
  have hw := kdSpinHalfWeight_matrices
  have hc (z : ℂ) : (((1 / 4 : ℝ) : ℂ) * z) = z / 4 := by push_cast; ring
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · rw [hQ, sum_spinHalfPossibleValues, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2]
      dsimp; simp only [hc]

/-- Discrete Dirac-delta expansion of the spin-1/2 Kirkwood-Dirac distribution
`kirkwoodDiracDist2 (spinHalf 0) (spinHalf 1) ρ` over `(±1/2, ±1/2)`. -/
theorem kirkwoodDiracDist2_spinHalf_xy_eq_sum (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    kirkwoodDiracDist2 (spinHalf 0) (spinHalf 1) ρ =
      ∑ α ∈ spinHalfPossibleValues, kdSpinHalfCoeff ρ α • TemperedDistribution.delta α := by
  rw [kirkwoodDiracDist2_def]
  exact qjpd_eq_sum_delta_of_planeWave_sum spinHalfPossibleValues kdSpinHalfWeight
    kirkwoodDiracHashedOp2_spinHalf_xy_eq_planeWave_sum ρ

/-- The distributional support of the spin-1/2 Kirkwood-Dirac distribution of `(J₁, J₂)` is
contained in the four-point possible-value set `{(±1/2, ±1/2)}` for every two-state operator `ρ`. -/
theorem dsupport_kirkwoodDiracDist2_spinHalf_xy_subset (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    Distribution.dsupport (kirkwoodDiracDist2 (spinHalf 0) (spinHalf 1) ρ) ⊆
      (spinHalfPossibleValues : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [kirkwoodDiracDist2_spinHalf_xy_eq_sum]
  exact TemperedDistribution.dsupport_coe_sum_smul_delta_subset spinHalfPossibleValues
    (kdSpinHalfCoeff ρ)

/-- The spin-1/2 Kirkwood-Dirac distribution of `(J₁, J₂)` vanishes on the complement of
`{(±1/2, ±1/2)}` for every two-state operator `ρ`. -/
theorem isVanishingOn_kirkwoodDiracDist2_spinHalf_xy (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    Distribution.IsVanishingOn (kirkwoodDiracDist2 (spinHalf 0) (spinHalf 1) ρ)
      (spinHalfPossibleValues : Set (EuclideanSpace ℝ (Fin 2)))ᶜ := by
  intro φ hφ
  rw [kirkwoodDiracDist2_spinHalf_xy_eq_sum, sum_dist_apply]
  refine Finset.sum_eq_zero fun α hα ↦ ?_
  have hnotMem : α ∉ tsupport (φ : EuclideanSpace ℝ (Fin 2) → ℂ) := fun h ↦ hφ h hα
  simp [image_eq_zero_of_notMem_tsupport hnotMem]

/-! ### 2. State Distinguishability for Spin-1/2 (Subsection 3.3) -/

/-- Three-real-parameter `2 × 2` Hermitian trace-`1` matrix `[[a, b - i c], [b + i c, 1 - a]]`. -/
def densityMat2D (a b c : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![(a : ℂ), (b : ℂ) - Complex.I * (c : ℂ)],
    ![(b : ℂ) + Complex.I * (c : ℂ), ((1 - a : ℝ) : ℂ)]]

/-- Definitional formula for `densityMat2D`. -/
theorem densityMat2D_def (a b c : ℝ) :
    densityMat2D a b c =
      Matrix.of ![![(a : ℂ), (b : ℂ) - Complex.I * (c : ℂ)],
        ![(b : ℂ) + Complex.I * (c : ℂ), ((1 - a : ℝ) : ℂ)]] := by rfl

/-- `densityMat2D a b c` is Hermitian for all `a, b, c : ℝ`. -/
theorem isHermitian_densityMat2D (a b c : ℝ) : (densityMat2D a b c).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [densityMat2D, Matrix.conjTranspose_apply]
  ring

/-- `densityMat2D a b c` has trace `1` for all `a, b, c : ℝ`. -/
theorem trace_densityMat2D (a b c : ℝ) : (densityMat2D a b c).trace = 1 := by
  simp [densityMat2D, Matrix.trace, Fin.sum_univ_two]

/-- Every Hermitian trace-`1` `2 × 2` complex matrix equals
`densityMat2D (ρ 0 0).re (ρ 1 0).re (ρ 1 0).im`. -/
theorem eq_densityMat2D {ρ : Matrix (Fin 2) (Fin 2) ℂ} (hH : ρ.IsHermitian) (htr : ρ.trace = 1) :
    ρ = densityMat2D (ρ 0 0).re (ρ 1 0).re (ρ 1 0).im := by
  have h00_conj : star (ρ 0 0) = ρ 0 0 := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH.eq 0) 0
  have h00_im : (ρ 0 0).im = 0 := Complex.conj_eq_iff_im.mp h00_conj
  have h01 : ρ 0 1 = star (ρ 1 0) := by
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq 0) 1).symm
  have h11 : ρ 1 1 = 1 - ρ 0 0 := by
    have h := htr
    simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply] at h
    linear_combination h
  ext i j
  fin_cases i <;> fin_cases j <;> dsimp
  · apply Complex.ext <;> simp [densityMat2D, h00_im]
  · rw [h01]; apply Complex.ext <;> simp [densityMat2D]
  · apply Complex.ext <;> simp [densityMat2D]
  · rw [h11]; apply Complex.ext <;> simp [densityMat2D, h00_im]

/-- Injectivity of the real parametrization `densityMat2D`. -/
theorem densityMat2D_inj {a₁ b₁ c₁ a₂ b₂ c₂ : ℝ} :
    densityMat2D a₁ b₁ c₁ = densityMat2D a₂ b₂ c₂ ↔ a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  constructor
  · intro h
    have h00 := congrArg Complex.re (congrFun (congrFun h 0) 0)
    have h10_re := congrArg Complex.re (congrFun (congrFun h 1) 0)
    have h10_im := congrArg Complex.im (congrFun (congrFun h 1) 0)
    simp only [densityMat2D, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, Complex.add_im, Complex.mul_im] at h00 h10_re h10_im
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

/-- Explicit `(+, +)` Kirkwood-Dirac coefficient `K_{++}` for `densityMat2D a b c`. -/
theorem kdSpinHalfCoeff_pp (a b c : ℝ) :
    kdSpinHalfCoeff (densityMat2D a b c) (phaseVec2 (1 / 2) (1 / 2)) =
      (1 - Complex.I) / 4 + (Complex.I / 2) * (a : ℂ) + (1 / 2 : ℂ) * ((b : ℂ) + (c : ℂ)) := by
  rw [kdSpinHalfCoeff_def, kdSpinHalfWeight_matrices.1, densityMat2D_def, Matrix.trace]
  simp only [Fin.sum_univ_two, Matrix.mul_apply, Matrix.diag_apply, Matrix.smul_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
  push_cast; ring_nf; rw [Complex.I_sq]; ring

/-- Explicit `(+, -)` Kirkwood-Dirac coefficient `K_{+-}` for `densityMat2D a b c`. -/
theorem kdSpinHalfCoeff_pm (a b c : ℝ) :
    kdSpinHalfCoeff (densityMat2D a b c) (phaseVec2 (1 / 2) (-1 / 2)) =
      (1 + Complex.I) / 4 - (Complex.I / 2) * (a : ℂ) + (1 / 2 : ℂ) * ((b : ℂ) - (c : ℂ)) := by
  rw [kdSpinHalfCoeff_def, kdSpinHalfWeight_matrices.2.1, densityMat2D_def, Matrix.trace]
  simp only [Fin.sum_univ_two, Matrix.mul_apply, Matrix.diag_apply, Matrix.smul_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
  push_cast; ring_nf; rw [Complex.I_sq]; ring

/-- Explicit `(-, +)` Kirkwood-Dirac coefficient `K_{-+}` for `densityMat2D a b c`. -/
theorem kdSpinHalfCoeff_mp (a b c : ℝ) :
    kdSpinHalfCoeff (densityMat2D a b c) (phaseVec2 (-1 / 2) (1 / 2)) =
      (1 + Complex.I) / 4 - (Complex.I / 2) * (a : ℂ) - (1 / 2 : ℂ) * ((b : ℂ) - (c : ℂ)) := by
  rw [kdSpinHalfCoeff_def, kdSpinHalfWeight_matrices.2.2.1, densityMat2D_def, Matrix.trace]
  simp only [Fin.sum_univ_two, Matrix.mul_apply, Matrix.diag_apply, Matrix.smul_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
  push_cast; ring_nf; rw [Complex.I_sq]; ring

/-- Explicit `(-, -)` Kirkwood-Dirac coefficient `K_{--}` for `densityMat2D a b c`. -/
theorem kdSpinHalfCoeff_mm (a b c : ℝ) :
    kdSpinHalfCoeff (densityMat2D a b c) (phaseVec2 (-1 / 2) (-1 / 2)) =
      (1 - Complex.I) / 4 + (Complex.I / 2) * (a : ℂ) - (1 / 2 : ℂ) * ((b : ℂ) + (c : ℂ)) := by
  rw [kdSpinHalfCoeff_def, kdSpinHalfWeight_matrices.2.2.2, densityMat2D_def, Matrix.trace]
  simp only [Fin.sum_univ_two, Matrix.mul_apply, Matrix.diag_apply, Matrix.smul_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
  push_cast; ring_nf; rw [Complex.I_sq]; ring

/-- Linear inversion formula recovering `a` from `K_{++}` and `K_{--}`. -/
theorem kdSpinHalfCoeff_inv_a (a b c : ℝ) :
    (a : ℂ) =
      (1 + Complex.I) / 2 -
        Complex.I * kdSpinHalfCoeff (densityMat2D a b c) (phaseVec2 (1 / 2) (1 / 2)) -
        Complex.I * kdSpinHalfCoeff (densityMat2D a b c) (phaseVec2 (-1 / 2) (-1 / 2)) := by
  rw [kdSpinHalfCoeff_pp, kdSpinHalfCoeff_mm]; ring_nf; rw [Complex.I_sq]; ring

/-- Linear inversion formula recovering `b` from `K_{++}` and `K_{+-}`. -/
theorem kdSpinHalfCoeff_inv_b (a b c : ℝ) :
    (b : ℂ) =
      -(1 / 2 : ℂ) +
        kdSpinHalfCoeff (densityMat2D a b c) (phaseVec2 (1 / 2) (1 / 2)) +
        kdSpinHalfCoeff (densityMat2D a b c) (phaseVec2 (1 / 2) (-1 / 2)) := by
  rw [kdSpinHalfCoeff_pp, kdSpinHalfCoeff_pm]; ring

/-- Linear inversion formula recovering `c` from `K_{++}` and `K_{-+}`. -/
theorem kdSpinHalfCoeff_inv_c (a b c : ℝ) :
    (c : ℂ) =
      -(1 / 2 : ℂ) +
        kdSpinHalfCoeff (densityMat2D a b c) (phaseVec2 (1 / 2) (1 / 2)) +
        kdSpinHalfCoeff (densityMat2D a b c) (phaseVec2 (-1 / 2) (1 / 2)) := by
  rw [kdSpinHalfCoeff_pp, kdSpinHalfCoeff_mp]; ring

/-- Two Hermitian trace-`1` two-state operators have the same `(J₁, J₂)` Kirkwood-Dirac distribution
if and only if they are equal. -/
theorem kirkwoodDiracDist2_spinHalf_xy_eq_iff {ρ ρ' : Matrix (Fin 2) (Fin 2) ℂ}
    (hρH : ρ.IsHermitian) (hρtr : ρ.trace = 1) (hρ'H : ρ'.IsHermitian) (hρ'tr : ρ'.trace = 1) :
    kirkwoodDiracDist2 (spinHalf 0) (spinHalf 1) ρ =
        kirkwoodDiracDist2 (spinHalf 0) (spinHalf 1) ρ' ↔
      ρ = ρ' := by
  refine ⟨fun hdist ↦ ?_, fun h ↦ h ▸ rfl⟩
  rw [eq_densityMat2D hρH hρtr, eq_densityMat2D hρ'H hρ'tr] at hdist ⊢
  set a := (ρ 0 0).re; set b := (ρ 1 0).re; set c := (ρ 1 0).im
  set a' := (ρ' 0 0).re; set b' := (ρ' 1 0).re; set c' := (ρ' 1 0).im
  rw [kirkwoodDiracDist2_spinHalf_xy_eq_sum, kirkwoodDiracDist2_spinHalf_xy_eq_sum,
    TemperedDistribution.sum_smul_delta_eq_iff] at hdist
  have hpp := hdist (phaseVec2 (1 / 2) (1 / 2)) (by simp [mem_spinHalfPossibleValues_iff])
  have hpm := hdist (phaseVec2 (1 / 2) (-1 / 2)) (by simp [mem_spinHalfPossibleValues_iff])
  have hmp := hdist (phaseVec2 (-1 / 2) (1 / 2)) (by simp [mem_spinHalfPossibleValues_iff])
  have hmm := hdist (phaseVec2 (-1 / 2) (-1 / 2)) (by simp [mem_spinHalfPossibleValues_iff])
  have ha : (a : ℂ) = (a' : ℂ) := by
    rw [kdSpinHalfCoeff_inv_a a b c, kdSpinHalfCoeff_inv_a a' b' c', hpp, hmm]
  have hb : (b : ℂ) = (b' : ℂ) := by
    rw [kdSpinHalfCoeff_inv_b a b c, kdSpinHalfCoeff_inv_b a' b' c', hpp, hpm]
  have hc : (c : ℂ) = (c' : ℂ) := by
    rw [kdSpinHalfCoeff_inv_c a b c, kdSpinHalfCoeff_inv_c a' b' c', hpp, hmp]
  rw [densityMat2D_inj]
  exact ⟨Complex.ofReal_injective ha, Complex.ofReal_injective hb, Complex.ofReal_injective hc⟩

/-- The spin-1/2 Kirkwood-Dirac distribution of `(J₁, J₂)` completely distinguishes all two-state
density matrices. -/
theorem isStateDistinguishable_kirkwoodDiracDist2_spinHalf_xy :
    IsStateDistinguishable (kirkwoodDiracDist2 (spinHalf 0) (spinHalf 1)) := by
  rw [isStateDistinguishable_iff]
  exact fun _ _ hρ hρ' hdist ↦ (kirkwoodDiracDist2_spinHalf_xy_eq_iff hρ.isHermitian hρ.trace
    hρ'.isHermitian hρ'.trace).mp hdist

/-! ### 3. Bloch Equatorial Plane and Real Kirkwood-Dirac Distributions (Subsection 3.3) -/

/-- Pure Bloch state vector `|ψ(θ, φ)⟩ = (cos(θ/2), e^{i φ} sin(θ/2))ᵀ`. -/
def ketBloch (θ φ : ℝ) : Fin 2 → ℂ :=
  ![(Real.cos (θ / 2) : ℂ), Complex.exp (Complex.I * (φ : ℂ)) * (Real.sin (θ / 2) : ℂ)]

/-- Definitional formula for `ketBloch`. -/
theorem ketBloch_def (θ φ : ℝ) :
    ketBloch θ φ =
      ![(Real.cos (θ / 2) : ℂ),
        Complex.exp (Complex.I * (φ : ℂ)) * (Real.sin (θ / 2) : ℂ)] := by rfl

/-- Pure Bloch density matrix `|ψ(θ, φ)⟩⟨ψ(θ, φ)|` at spherical angles `(θ, φ)`. -/
def rhoBloch (θ φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.vecMulVec (ketBloch θ φ) (star (ketBloch θ φ))

/-- Definitional formula for `rhoBloch`. -/
theorem rhoBloch_def (θ φ : ℝ) :
    rhoBloch θ φ = Matrix.vecMulVec (ketBloch θ φ) (star (ketBloch θ φ)) := by rfl

/-- Explicit `2 × 2` matrix form of the pure Bloch density operator `rhoBloch θ φ`. -/
theorem rhoBloch_eq (θ φ : ℝ) :
    rhoBloch θ φ =
      ((1 / 2 : ℝ) : ℂ) •
        Matrix.of
          ![![1 + (Real.cos θ : ℂ),
              Complex.exp (-Complex.I * (φ : ℂ)) * (Real.sin θ : ℂ)],
            ![Complex.exp (Complex.I * (φ : ℂ)) * (Real.sin θ : ℂ),
              1 - (Real.cos θ : ℂ)]] := by
  have hcos : 2 * Real.cos (θ / 2) ^ 2 - 1 = Real.cos θ := by
    have h := Real.cos_two_mul (θ / 2)
    have harg : 2 * (θ / 2) = θ := by ring
    rw [harg] at h; linarith
  have hsin_sq : 1 - 2 * Real.sin (θ / 2) ^ 2 = Real.cos θ := by
    linarith [Real.cos_sq_add_sin_sq (θ / 2)]
  have hsin2 : 2 * Real.sin (θ / 2) * Real.cos (θ / 2) = Real.sin θ := by
    have h := Real.sin_two_mul (θ / 2)
    have harg : 2 * (θ / 2) = θ := by ring
    rw [harg] at h; linarith
  have hconj_exp : (starRingEnd ℂ) (Complex.exp (Complex.I * (φ : ℂ))) =
      Complex.exp (-Complex.I * (φ : ℂ)) := by rw [← Complex.exp_conj]; congr 1; simp
  have hmul_exp :
      Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (-Complex.I * (φ : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  ext i j
  fin_cases i <;> fin_cases j <;> dsimp [rhoBloch, ketBloch, Matrix.vecMulVec_apply]
  · simp only [Complex.conj_ofReal]; norm_cast; linarith
  · simp only [map_mul, Complex.conj_ofReal, hconj_exp]
    have h : ((Real.cos (θ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ)) =
        ((1 / 2 : ℝ) : ℂ) * (Real.sin θ : ℂ) := by norm_cast; linarith
    linear_combination Complex.exp (-Complex.I * (φ : ℂ)) * h
  · simp only [Complex.conj_ofReal]
    have h : ((Real.sin (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ)) =
        ((1 / 2 : ℝ) : ℂ) * (Real.sin θ : ℂ) := by norm_cast; linarith
    linear_combination Complex.exp (Complex.I * (φ : ℂ)) * h
  · simp only [map_mul, Complex.conj_ofReal, hconj_exp]
    have h : ((Real.sin (θ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ)) =
        ((1 / 2 : ℝ) : ℂ) * (1 - (Real.cos θ : ℂ)) := by norm_cast; linarith
    calc Complex.exp (Complex.I * (φ : ℂ)) * (Real.sin (θ / 2) : ℂ) *
            (Complex.exp (-Complex.I * (φ : ℂ)) * (Real.sin (θ / 2) : ℂ))
        = (Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (-Complex.I * (φ : ℂ))) *
            ((Real.sin (θ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ)) := by ring
      _ = ((1 / 2 : ℝ) : ℂ) * (1 - (Real.cos θ : ℂ)) := by rw [hmul_exp, one_mul, h]

/-- Every pure Bloch state `rhoBloch θ φ` is a density matrix. -/
theorem isDensityMatrix_rhoBloch (θ φ : ℝ) : (rhoBloch θ φ).IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]
  refine ⟨Matrix.posSemidef_vecMulVec_self_star _, ?_⟩
  rw [rhoBloch_eq, Matrix.trace]
  simp only [Fin.sum_univ_two, Matrix.diag_apply, Matrix.smul_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
  push_cast; ring

/-- Bloch expectation vector `(1/2)(sin θ cos φ, sin θ sin φ, cos θ)` of `rhoBloch θ φ`. -/
theorem blochVec_rhoBloch (θ φ : ℝ) :
    blochVec (rhoBloch θ φ) =
      ![(1 / 2) * Real.sin θ * Real.cos φ,
        (1 / 2) * Real.sin θ * Real.sin φ,
        (1 / 2) * Real.cos θ] := by
  ext i
  fin_cases i <;>
    · dsimp
      rw [blochVec_apply, rhoBloch_eq, spinHalf_def, pauliMat_def, exp_I_mul_ofReal,
        exp_neg_I_mul_ofReal, Matrix.trace]
      simp only [TauCeti.pauli_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.diag_apply,
        Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.single_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, Fin.reduceEq,
        smul_eq_mul]
      simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.neg_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re,
        Complex.one_im, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.neg_im]
      ring

/-- Vertical chord mixture `m • rhoBloch θ φ + (1 - m) • rhoBloch (π - θ) φ` connecting opposite
hemispheres of the Bloch sphere. -/
theorem rhoBloch_chord_mixture (m θ φ : ℝ) :
    m • rhoBloch θ φ + (1 - m) • rhoBloch (Real.pi - θ) φ =
      ((1 / 2 : ℝ) : ℂ) •
        Matrix.of
          ![![1 + ((2 * m - 1 : ℝ) : ℂ) * (Real.cos θ : ℂ),
              Complex.exp (-Complex.I * (φ : ℂ)) * (Real.sin θ : ℂ)],
            ![Complex.exp (Complex.I * (φ : ℂ)) * (Real.sin θ : ℂ),
              1 - ((2 * m - 1 : ℝ) : ℂ) * (Real.cos θ : ℂ)]] := by
  rw [rhoBloch_eq θ φ, rhoBloch_eq (Real.pi - θ) φ, Real.cos_pi_sub, Real.sin_pi_sub]
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Complex.real_smul,
       smul_eq_mul]
     dsimp; push_cast; ring)

/-- Linearity of spin expectations along the vertical Bloch chord between `rhoBloch θ φ` and
`rhoBloch (π - θ) φ`. -/
theorem blochVec_rhoBloch_chord_mixture (m θ φ : ℝ) (i : Fin 3) :
    blochVec (m • rhoBloch θ φ + (1 - m) • rhoBloch (Real.pi - θ) φ) i =
      m * blochVec (rhoBloch θ φ) i + (1 - m) * blochVec (rhoBloch (Real.pi - θ) φ) i := by
  simp only [blochVec_apply, mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
    Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]

/-- Polar parametrization of density matrices in the `xy`-plane of the Bloch ball: for any density
matrix `ρ`, `Tr[J₃ ρ] = 0` holds if and only if `ρ` has the equatorial form
`(1/2) [[1, e^{-i φ} sin θ], [e^{i φ} sin θ, 1]]` with `θ ∈ [0, π]` and `φ ∈ [0, 2π)`. -/
theorem exists_theta_phi_of_bloch_xy_plane {ρ : Matrix (Fin 2) (Fin 2) ℂ}
    (hρ : ρ.IsDensityMatrix) :
    (spinHalf 2 * ρ).trace = 0 ↔
      ∃ θ ∈ Set.Icc 0 Real.pi, ∃ φ ∈ Set.Ico 0 (2 * Real.pi),
        ρ = ((1 / 2 : ℝ) : ℂ) •
          Matrix.of
            ![![1, Complex.exp (-Complex.I * (φ : ℂ)) * (Real.sin θ : ℂ)],
              ![Complex.exp (Complex.I * (φ : ℂ)) * (Real.sin θ : ℂ), 1]] := by
  constructor
  · intro hz
    rcases isDensityMatrix_iff_blochVec.mp hρ with ⟨hH, htr, hball⟩
    have hb2 : blochVec ρ 2 = 0 := by simp [blochVec_apply, hz]
    let x : ℝ := 2 * blochVec ρ 0
    let y : ℝ := 2 * blochVec ρ 1
    have hxy_le : x ^ 2 + y ^ 2 ≤ 1 := by
      simp only [Fin.sum_univ_three, dotProduct, hb2] at hball; nlinarith
    let r : ℝ := Real.sqrt (x ^ 2 + y ^ 2)
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    have hr1 : r ≤ 1 := Real.sqrt_le_one.mpr hxy_le
    have hr_sq : r ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
    let θ : ℝ := Real.arcsin r
    have hθ_mem : θ ∈ Set.Icc 0 Real.pi :=
      ⟨Real.arcsin_nonneg.mpr hr0,
        (Real.arcsin_le_pi_div_two r).trans (by linarith [Real.pi_pos])⟩
    have hsinθ : Real.sin θ = r := Real.sin_arcsin (by linarith) hr1
    have hpolar : ∃ φ ∈ Set.Ico 0 (2 * Real.pi), r * Real.cos φ = x ∧ r * Real.sin φ = y := by
      rcases eq_or_lt_of_le hr0 with hr_zero | hr_pos
      · have hx0 : x = 0 := by nlinarith [hr_zero.symm]
        have hy0 : y = 0 := by nlinarith [hr_zero.symm]
        exact ⟨0, ⟨le_refl 0, Real.two_pi_pos⟩,
          by simp [← hr_zero, hx0], by simp [← hr_zero, hy0]⟩
      · have hr_ne : r ≠ 0 := hr_pos.ne'
        have hunit : (x / r) ^ 2 + (y / r) ^ 2 = 1 := by field_simp [hr_ne]; linarith
        have hx1 : -1 ≤ x / r := by nlinarith [sq_nonneg (y / r)]
        have hx2 : x / r ≤ 1 := by nlinarith [sq_nonneg (y / r)]
        let α : ℝ := Real.arccos (x / r)
        have hcosα : Real.cos α = x / r := Real.cos_arccos hx1 hx2
        have hsinα_sq : 1 - (x / r) ^ 2 = (y / r) ^ 2 := by linarith
        by_cases hy : 0 ≤ y
        · have hsinα : Real.sin α = y / r := by
            rw [Real.sin_arccos, hsinα_sq, Real.sqrt_sq (div_nonneg hy hr0)]
          exact ⟨α, ⟨Real.arccos_nonneg _,
            (Real.arccos_le_pi _).trans_lt (by linarith [Real.pi_pos])⟩,
            by rw [hcosα]; exact mul_div_cancel₀ x hr_ne,
            by rw [hsinα]; exact mul_div_cancel₀ y hr_ne⟩
        · push Not at hy
          have hyr_neg : y / r < 0 := div_neg_of_neg_of_pos hy hr_pos
          have hx_lt_one : x / r < 1 := by
            by_contra hge
            have hxeq : x / r = 1 := le_antisymm hx2 (le_of_not_gt hge)
            rw [hxeq] at hunit; nlinarith
          have hα_pos : 0 < α := Real.arccos_pos.mpr hx_lt_one
          have hα_le : α ≤ Real.pi := Real.arccos_le_pi _
          have hsinα : Real.sin α = -(y / r) := by
            rw [Real.sin_arccos, hsinα_sq, Real.sqrt_sq_eq_abs, abs_of_neg hyr_neg]
          exact ⟨2 * Real.pi - α, ⟨by linarith, by linarith⟩,
            by rw [Real.cos_two_pi_sub, hcosα]; exact mul_div_cancel₀ x hr_ne,
            by rw [Real.sin_two_pi_sub, hsinα, neg_neg]; exact mul_div_cancel₀ y hr_ne⟩
    rcases hpolar with ⟨φ, hφ_mem, hrcos, hrsin⟩
    refine ⟨θ, hθ_mem, φ, hφ_mem, ?_⟩
    have hexp_pos : Complex.exp (Complex.I * (φ : ℂ)) * (Real.sin θ : ℂ) =
        (x : ℂ) + Complex.I * (y : ℂ) := by
      rw [exp_I_mul_ofReal, hsinθ, ← hrcos, ← hrsin]; push_cast; ring
    have hexp_neg : Complex.exp (-Complex.I * (φ : ℂ)) * (Real.sin θ : ℂ) =
        (x : ℂ) - Complex.I * (y : ℂ) := by
      rw [exp_neg_I_mul_ofReal, hsinθ, ← hrcos, ← hrsin]; push_cast; ring
    rw [eq_half_one_add_pauli_blochVec hH htr, hexp_pos, hexp_neg]
    ext i j
    fin_cases i <;> fin_cases j <;>
      · rw [TauCeti.pauli_apply]
        dsimp [x, y]
        simp only [hb2, Matrix.one_apply, ↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero]
        push_cast; ring
  · rintro ⟨θ, -, φ, -, rfl⟩
    rw [spinHalf_def, pauliMat_entries.2.2, Matrix.trace]
    simp only [Fin.sum_univ_two, Matrix.mul_apply, Matrix.diag_apply, Matrix.smul_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    push_cast; ring

/-- For any two-state density matrix `ρ`, its `z`-spin expectation `Tr[J₃ ρ]` vanishes if and only
if the `(J₁, J₂)` Kirkwood-Dirac distribution `kirkwoodDiracDist2 (spinHalf 0) (spinHalf 1) ρ` is
real-valued. -/
theorem trace_spinHalf_two_eq_zero_iff_isRealDist {ρ : Matrix (Fin 2) (Fin 2) ℂ}
    (hρ : ρ.IsDensityMatrix) :
    (spinHalf 2 * ρ).trace = 0 ↔
      IsRealDist (kirkwoodDiracDist2 (spinHalf 0) (spinHalf 1) ρ) := by
  have hrep := eq_densityMat2D hρ.isHermitian hρ.trace
  set a := (ρ 0 0).re; set b := (ρ 1 0).re; set c := (ρ 1 0).im
  have htr_z : (spinHalf 2 * densityMat2D a b c).trace = ((a - 1 / 2 : ℝ) : ℂ) := by
    rw [spinHalf_def, pauliMat_entries.2.2, densityMat2D_def, Matrix.trace]
    simp only [Fin.sum_univ_two, Matrix.mul_apply, Matrix.diag_apply, Matrix.smul_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    push_cast; ring
  rw [hrep, htr_z, Complex.ofReal_eq_zero, isRealDist_iff, kirkwoodDiracDist2_spinHalf_xy_eq_sum,
    TemperedDistribution.conjDist_sum_smul_delta_eq_self_iff]
  have him_all :
      (kdSpinHalfCoeff (densityMat2D a b c) (phaseVec2 (1 / 2) (1 / 2))).im = (2 * a - 1) / 4 ∧
      (kdSpinHalfCoeff (densityMat2D a b c) (phaseVec2 (1 / 2) (-1 / 2))).im =
        -(2 * a - 1) / 4 ∧
      (kdSpinHalfCoeff (densityMat2D a b c) (phaseVec2 (-1 / 2) (1 / 2))).im =
        -(2 * a - 1) / 4 ∧
      (kdSpinHalfCoeff (densityMat2D a b c) (phaseVec2 (-1 / 2) (-1 / 2))).im =
        (2 * a - 1) / 4 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      · simp only [kdSpinHalfCoeff_pp, kdSpinHalfCoeff_pm, kdSpinHalfCoeff_mp, kdSpinHalfCoeff_mm,
          Complex.add_im, Complex.div_ofNat_im, Complex.sub_im, Complex.one_im, Complex.I_im,
          Complex.mul_im, Complex.I_re, Complex.div_ofNat_re, Complex.one_re, Complex.ofReal_re,
          Complex.ofReal_im]
        ring
  rcases him_all with ⟨him_pp, him_pm, him_mp, him_mm⟩
  constructor
  · intro ha α hα
    rw [mem_spinHalfPossibleValues_iff] at hα
    rcases hα with rfl | rfl | rfl | rfl <;> linarith
  · intro hall
    have hpp := hall (phaseVec2 (1 / 2) (1 / 2)) (by simp [mem_spinHalfPossibleValues_iff])
    linarith

end Papers.arxiv_2309_06836
