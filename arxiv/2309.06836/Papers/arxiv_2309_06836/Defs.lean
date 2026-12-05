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

public import PaperLib.Analysis.Distribution.FourierDelta
public import PaperLib.Analysis.Matrix.EigenvalueProjection
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Core Spectral, Distributional, and Quantization Framework

This module formalizes the core mathematical carriers and duality identities of Subsection 2.1
and Subsection 2.3 of Shun Umekawa, Jaeha Lee, and Naomichi Hatano, *Advantages of the
Kirkwood-Dirac distribution among general quasi-probabilities for finite-state quantum systems*
(`arXiv:2309.06836v1`), on canonical `Mathlib` and `PaperLib` carriers under standard Lean
axioms.

## Main declarations

- **Phase-space coordinates and unitary exponentials**: `phaseVec2`, `unitaryExp`,
  `continuous_unitaryExp`, `unitaryExp_eq_sum_eigenvalueProj`, `unitaryExp_conjTranspose`,
  `unitaryExp_add`, `unitaryExp_mem_unitaryGroup`, `norm_entry_le_one_of_mem_unitaryGroup`.
- **Born rule and single-observable functional calculus**: `bornProb`, `bornProb_nonneg`,
  `sum_bornProb`, `bornDist`, `schwartzFunctionalCalculus`,
  `bornDist_apply_eq_trace_schwartzFunctionalCalculus`.
- **Hashed operators, QJSD, QJPD, and quantization duality**: `IsAdmissibleHashedOp`, `qjsd`,
  `qjpdOfQJSD`, `qjpd`, `quantize`, `qjpdOfQJSD_pureState`, `qjpdOfQJSD_apply_eq_trace_quantize`,
  `qjpd_apply_eq_trace_quantize`, `qjsd_eq_sum_delta_of_planeWave_sum`,
  `qjpd_eq_sum_delta_of_planeWave_sum`.

## Source correspondence

Corresponds to `umekawa-lee-hatano.tex` (`arXiv:2309.06836v1`):
- Subsection 2.1 (`\label{Born rule}`, lines 130–266): `bornProb`,
  `schwartzFunctionalCalculus`, `qjsd`, `qjpdOfQJSD`, `qjpd`, `quantize`, `qjpdOfQJSD_pureState`,
  `qjpd_apply_eq_trace_quantize`.
- Subsection 2.3 (`\label{discritization of probability}`, lines 308–321): `bornDist`,
  `bornProb_nonneg`, `sum_bornProb`.

## Formalization notes

No source formula adjustments were required in the core definitions of Subsections 2.1 and 2.3.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_06836

open Complex Filter MeasureTheory Set
open scoped ComplexOrder ContDiff ENNReal FourierTransform InnerProductSpace Matrix SchwartzMap
  Topology

private theorem sum_dist_apply {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (g : ι → 𝓢'(E, ℂ)) (φ : 𝓢(E, ℂ)) :
    (∑ i ∈ s, g i) φ = ∑ i ∈ s, g i φ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => simp [ih]

/-! ### 1. Planar Phase-Space Coordinates and Unitary Matrix Exponentials -/

/-- Two-component Euclidean phase-space vector `(x, y) ∈ ℝ²`. -/
def phaseVec2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

/-- Definitional formula for `phaseVec2`. -/
theorem phaseVec2_def (x y : ℝ) : phaseVec2 x y = WithLp.toLp 2 ![x, y] := by rfl

@[simp]
theorem phaseVec2_ofLp_zero (x y : ℝ) : (phaseVec2 x y).ofLp 0 = x := by rfl

@[simp]
theorem phaseVec2_ofLp_one (x y : ℝ) : (phaseVec2 x y).ofLp 1 = y := by rfl

@[simp]
theorem phaseVec2_eta (p : EuclideanSpace ℝ (Fin 2)) :
    phaseVec2 (p.ofLp 0) (p.ofLp 1) = p := by
  ext i; fin_cases i <;> rfl

@[simp]
theorem phaseVec2_inj {x₁ y₁ x₂ y₂ : ℝ} :
    phaseVec2 x₁ y₁ = phaseVec2 x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg (fun p ↦ p.ofLp 0) h,
      by simpa using congrArg (fun p ↦ p.ofLp 1) h⟩
  · rintro ⟨rfl, rfl⟩; rfl

@[simp]
theorem phaseVec2_zero : phaseVec2 0 0 = 0 := by
  ext i; fin_cases i <;> rfl

@[simp]
theorem phaseVec2_neg (x y : ℝ) : -phaseVec2 x y = phaseVec2 (-x) (-y) := by
  ext i; fin_cases i <;> rfl

@[simp]
theorem phaseVec2_add (x₁ y₁ x₂ y₂ : ℝ) :
    phaseVec2 x₁ y₁ + phaseVec2 x₂ y₂ = phaseVec2 (x₁ + x₂) (y₁ + y₂) := by
  ext i; fin_cases i <;> rfl

@[simp]
theorem phaseVec2_smul (c x y : ℝ) : c • phaseVec2 x y = phaseVec2 (c * x) (c * y) := by
  ext i; fin_cases i <;> rfl

@[simp]
theorem inner_phaseVec2 (s t x y : ℝ) :
    ⟪phaseVec2 s t, phaseVec2 x y⟫_ℝ = s * x + t * y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [Fin.sum_univ_two, dotProduct, mul_comm]

section UnitaryExp

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The one-parameter unitary group `s ↦ exp (-i s A)` generated by a matrix `A`. -/
def unitaryExp (A : Matrix m m ℂ) (s : ℝ) : Matrix m m ℂ :=
  NormedSpace.exp ((-Complex.I * (s : ℂ)) • A)

/-- Definitional expansion of `unitaryExp`. -/
theorem unitaryExp_def (A : Matrix m m ℂ) (s : ℝ) :
    unitaryExp A s = NormedSpace.exp ((-Complex.I * (s : ℂ)) • A) := by rfl

@[simp]
theorem unitaryExp_zero (A : Matrix m m ℂ) : unitaryExp A 0 = 1 := by
  simp [unitaryExp]

/-- Continuity of `s ↦ unitaryExp A s`. -/
theorem continuous_unitaryExp (A : Matrix m m ℂ) : Continuous (unitaryExp A) := by
  unfold unitaryExp
  have hlin : Continuous fun s : ℝ ↦ (-Complex.I * (s : ℂ)) • A :=
    (continuous_const.mul Complex.continuous_ofReal).smul continuous_const
  open scoped Matrix.Norms.Operator in exact NormedSpace.exp_continuous.comp hlin

/-- Spectral expansion of `unitaryExp A s` along the distinct-eigenvalue projections of a
Hermitian matrix `A`. -/
theorem unitaryExp_eq_sum_eigenvalueProj {A : Matrix m m ℂ} (hA : A.IsHermitian) (s : ℝ) :
    unitaryExp A s =
      ∑ μ ∈ hA.eigenvalueFinset,
        Complex.exp (-Complex.I * (s : ℂ) * (μ : ℂ)) • hA.eigenvalueProj μ := by
  rw [unitaryExp_def, hA.exp_complex_smul_eq_sum_eigenvalueProj]

/-- Conjugate transpose of `unitaryExp A s` for a Hermitian matrix `A`. -/
theorem unitaryExp_conjTranspose {A : Matrix m m ℂ} (hA : A.IsHermitian) (s : ℝ) :
    (unitaryExp A s)ᴴ = unitaryExp A (-s) := by
  rw [unitaryExp_def, unitaryExp_def, ← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hA.eq]
  congr 2
  simp

/-- Group law `unitaryExp A (s + t) = unitaryExp A s * unitaryExp A t` for any matrix `A`. -/
theorem unitaryExp_add (A : Matrix m m ℂ) (s t : ℝ) :
    unitaryExp A (s + t) = unitaryExp A s * unitaryExp A t := by
  rw [unitaryExp_def, unitaryExp_def, unitaryExp_def]
  have hcomm : Commute ((-Complex.I * (s : ℂ)) • A) ((-Complex.I * (t : ℂ)) • A) :=
    (Commute.refl A).smul_left _ |>.smul_right _
  have hadd :
      (-Complex.I * ((s + t : ℝ) : ℂ)) • A =
        (-Complex.I * (s : ℂ)) • A + (-Complex.I * (t : ℂ)) • A := by
    rw [← add_smul]
    congr 1
    push_cast
    ring
  rw [hadd, Matrix.exp_add_of_commute _ _ hcomm]

/-- For a Hermitian matrix `A`, `unitaryExp A s` belongs to `Matrix.unitaryGroup m ℂ`. -/
theorem unitaryExp_mem_unitaryGroup {A : Matrix m m ℂ} (hA : A.IsHermitian) (s : ℝ) :
    unitaryExp A s ∈ Matrix.unitaryGroup m ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, unitaryExp_conjTranspose hA,
    ← unitaryExp_add, add_neg_cancel, unitaryExp_zero]

/-- Every entry of a unitary matrix has modulus at most `1`. -/
theorem norm_entry_le_one_of_mem_unitaryGroup {U : Matrix m m ℂ}
    (hU : U ∈ Matrix.unitaryGroup m ℂ) (i j : m) : ‖U i j‖ ≤ 1 := by
  have hmul : U * Uᴴ = 1 := by
    simpa [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] using hU
  have hdiag : (U * Uᴴ) i i = 1 := by rw [hmul]; simp
  have hre := congrArg Complex.re hdiag
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum, Complex.one_re] at hre
  have hterm : ∀ k : m, (U i k * star (U i k)).re = ‖U i k‖ ^ 2 := fun k ↦ by
    rw [mul_comm, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  simp_rw [hterm] at hre
  have hle : ‖U i j‖ ^ 2 ≤ ∑ k : m, ‖U i k‖ ^ 2 :=
    Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖U i k‖) (Finset.mem_univ j)
  rw [hre] at hle
  nlinarith [norm_nonneg (U i j)]

end UnitaryExp

/-! ### 2. Born Rule and Single-Observable Functional Calculus (Subsections 2.1 & 2.3) -/

section BornRule

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Born-rule probability `P_ρ(a) = Re Tr[E_A(a) ρ]` of obtaining real value `a` for a Hermitian
observable `A` in state `ρ`. -/
def bornProb {A : Matrix m m ℂ} (hA : A.IsHermitian) (ρ : Matrix m m ℂ) (a : ℝ) : ℝ :=
  ((hA.eigenvalueProj a * ρ).trace).re

/-- Definitional formula for `bornProb`. -/
theorem bornProb_def {A : Matrix m m ℂ} (hA : A.IsHermitian) (ρ : Matrix m m ℂ) (a : ℝ) :
    bornProb hA ρ a = ((hA.eigenvalueProj a * ρ).trace).re := by rfl

/-- For a Hermitian observable `A` and Hermitian `ρ`, `Tr[E_A(a) ρ]` is real. -/
theorem im_trace_eigenvalueProj_mul {A ρ : Matrix m m ℂ} (hA : A.IsHermitian) (hρ : ρ.IsHermitian)
    (a : ℝ) : ((hA.eigenvalueProj a * ρ).trace).im = 0 := by
  have hconj : star ((hA.eigenvalueProj a * ρ).trace) = (hA.eigenvalueProj a * ρ).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hρ.eq,
      hA.eigenvalueProj_conjTranspose, Matrix.trace_mul_comm]
  exact Complex.conj_eq_iff_im.mp hconj

/-- Coercing `bornProb hA ρ a` to `ℂ` recovers `Tr[E_A(a) ρ]` when `ρ` is Hermitian. -/
theorem ofReal_bornProb {A ρ : Matrix m m ℂ} (hA : A.IsHermitian) (hρ : ρ.IsHermitian) (a : ℝ) :
    (bornProb hA ρ a : ℂ) = (hA.eigenvalueProj a * ρ).trace := by
  apply Complex.ext
  · rfl
  · simp [im_trace_eigenvalueProj_mul hA hρ a]

/-- Born-rule probabilities are nonnegative for every positive semidefinite operator `ρ`. -/
theorem bornProb_nonneg {A ρ : Matrix m m ℂ} (hA : A.IsHermitian) (hρ : ρ.PosSemidef) (a : ℝ) :
    0 ≤ bornProb hA ρ a := by
  have hpsd_raw := hρ.conjTranspose_mul_mul_same (hA.eigenvalueProj a)ᴴ
  have hpsd : (hA.eigenvalueProj a * ρ * (hA.eigenvalueProj a)ᴴ).PosSemidef := by
    simpa [Matrix.mul_assoc] using hpsd_raw
  have htr : ((hA.eigenvalueProj a * ρ * (hA.eigenvalueProj a)ᴴ).trace).re = bornProb hA ρ a := by
    rw [hA.eigenvalueProj_conjTranspose, Matrix.trace_mul_cycle, hA.eigenvalueProj_mul_self,
      bornProb_def]
  rw [← htr]
  exact (RCLike.nonneg_iff.mp hpsd.trace_nonneg).1

/-- Born-rule probabilities over `hA.eigenvalueFinset` sum to `1` for any density matrix `ρ`. -/
theorem sum_bornProb {A ρ : Matrix m m ℂ} (hA : A.IsHermitian) (hρ : ρ.IsDensityMatrix) :
    ∑ a ∈ hA.eigenvalueFinset, bornProb hA ρ a = 1 := by
  have hsum :
      ∑ a ∈ hA.eigenvalueFinset, (hA.eigenvalueProj a * ρ).trace = 1 := by
    rw [← Matrix.trace_sum, ← Finset.sum_mul, hA.sum_eigenvalueProj, Matrix.one_mul,
      (Matrix.isDensityMatrix_iff.mp hρ).2]
  have hre := congrArg Complex.re hsum
  simpa [Complex.re_sum, bornProb] using hre

/-- Discrete Born-rule tempered distribution `P^A_ρ = ∑_{α ∈ σ(A)} P_ρ(α) δ_α` on `ℝ¹`. -/
def bornDist {A : Matrix m m ℂ} (hA : A.IsHermitian) (ρ : Matrix m m ℂ) :
    𝓢'(EuclideanSpace ℝ (Fin 1), ℂ) :=
  ∑ α ∈ hA.eigenvalueFinset,
    ((hA.eigenvalueProj α * ρ).trace) •
      TemperedDistribution.delta (WithLp.toLp 2 fun _ : Fin 1 ↦ α)

/-- Single-observable functional calculus `f(A) = ∑_{α ∈ σ(A)} f(α) E_A(α)` on Schwartz functions
`f : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)`. -/
def schwartzFunctionalCalculus {A : Matrix m m ℂ} (hA : A.IsHermitian)
    (f : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) : Matrix m m ℂ :=
  ∑ α ∈ hA.eigenvalueFinset, f (WithLp.toLp 2 fun _ : Fin 1 ↦ α) • hA.eigenvalueProj α

/-- Duality between the single-observable Born distribution and functional calculus:
`P^A_ρ(f) = Tr[f(A) ρ]`. -/
theorem bornDist_apply_eq_trace_schwartzFunctionalCalculus {A : Matrix m m ℂ} (hA : A.IsHermitian)
    (ρ : Matrix m m ℂ) (f : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) :
    bornDist hA ρ f = (schwartzFunctionalCalculus hA f * ρ).trace := by
  have heval :
      bornDist hA ρ f =
        ∑ α ∈ hA.eigenvalueFinset,
          (hA.eigenvalueProj α * ρ).trace * f (WithLp.toLp 2 fun _ : Fin 1 ↦ α) := by
    unfold bornDist
    rw [sum_dist_apply]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp
  rw [heval, schwartzFunctionalCalculus, Finset.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, mul_comm]

end BornRule

/-! ### 3. Hashed Operators, QJSD, QJPD, and Quantization Duality (Subsection 2.1) -/

section GeneralFramework

/-- Admissibility condition for a matrix-valued hashed operator `H : ℝⁿ → Mat_m(ℂ)`: continuity
and uniform entrywise boundedness, guaranteeing `L^∞` tempered-distribution inverse Fourier
transforms for every entry. -/
def IsAdmissibleHashedOp {n : ℕ} {m : Type*}
    (H : EuclideanSpace ℝ (Fin n) → Matrix m m ℂ) : Prop :=
  Continuous H ∧ ∃ C : ℝ, ∀ s i j, ‖H s i j‖ ≤ C

/-- Definitional characterization of `IsAdmissibleHashedOp`. -/
@[simp]
theorem isAdmissibleHashedOp_iff {n : ℕ} {m : Type*}
    {H : EuclideanSpace ℝ (Fin n) → Matrix m m ℂ} :
    IsAdmissibleHashedOp H ↔ Continuous H ∧ ∃ C : ℝ, ∀ s i j, ‖H s i j‖ ≤ C := by rfl

/-- Every continuous unitary-valued map `H : ℝⁿ → Mat_m(ℂ)` is an admissible hashed operator. -/
theorem isAdmissibleHashedOp_of_unitary {n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    {H : EuclideanSpace ℝ (Fin n) → Matrix m m ℂ} (hcont : Continuous H)
    (hunit : ∀ s, H s ∈ Matrix.unitaryGroup m ℂ) :
    IsAdmissibleHashedOp H :=
  ⟨hcont, 1, fun s i j ↦ norm_entry_le_one_of_mem_unitaryGroup (hunit s) i j⟩

/-- Rescaled entry `ξ ↦ H ((2π) • ξ) i j` of an admissible hashed operator belongs to
`L^∞(ℝⁿ, ℂ)`. -/
theorem IsAdmissibleHashedOp.memLp_rescaled {n : ℕ} {m : Type*}
    {H : EuclideanSpace ℝ (Fin n) → Matrix m m ℂ} (hH : IsAdmissibleHashedOp H) (i j : m) :
    MemLp (fun ξ : EuclideanSpace ℝ (Fin n) ↦ H ((2 * Real.pi) • ξ) i j) ⊤
      (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  rcases hH with ⟨hcont, C, hC⟩
  have hcont_entry : Continuous fun ξ : EuclideanSpace ℝ (Fin n) ↦ H ((2 * Real.pi) • ξ) i j := by
    fun_prop
  exact memLp_top_of_bound hcont_entry.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun ξ ↦ hC ((2 * Real.pi) • ξ) i j)

/-- Quasi-joint-spectral distribution (QJSD) `#_A(a) = (2π)^{-n/2} ℱ⁻¹(H)(a)` associated with a
hashed operator `H : ℝⁿ → Mat_m(ℂ)`, realized entrywise as a tempered distribution via the `2π`
rescaling `ξ ↦ H ((2π) • ξ)` matching Mathlib's `𝓕⁻`. -/
def qjsd {n : ℕ} {m : Type*} (H : EuclideanSpace ℝ (Fin n) → Matrix m m ℂ) :
    Matrix m m 𝓢'(EuclideanSpace ℝ (Fin n), ℂ) := fun i j ↦ by
  classical
  exact if h : MemLp (fun ξ : EuclideanSpace ℝ (Fin n) ↦ H ((2 * Real.pi) • ξ) i j) ⊤
      (volume : Measure (EuclideanSpace ℝ (Fin n))) then
    𝓕⁻ (((h.toLp fun ξ ↦ H ((2 * Real.pi) • ξ) i j) :
      Lp ℂ ⊤ (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
      𝓢'(EuclideanSpace ℝ (Fin n), ℂ))
  else 0

/-- Entry formula for `qjsd H` when `H` is an admissible hashed operator. -/
theorem qjsd_apply_of_admissible {n : ℕ} {m : Type*}
    {H : EuclideanSpace ℝ (Fin n) → Matrix m m ℂ} (hH : IsAdmissibleHashedOp H) (i j : m) :
    qjsd H i j =
      𝓕⁻ ((((hH.memLp_rescaled i j).toLp fun ξ ↦ H ((2 * Real.pi) • ξ) i j) :
        Lp ℂ ⊤ (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
        𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) := by
  unfold qjsd
  split_ifs with h
  · rfl
  · exact (h (hH.memLp_rescaled i j)).elim

/-- Quasi-joint-probability distribution `P_ρ(a) = Tr[Q(a) ρ]` generated by a QJSD matrix
`Q : Matrix m m 𝓢'(ℝⁿ, ℂ)` and a state `ρ : Matrix m m ℂ`. -/
def qjpdOfQJSD {n : ℕ} {m : Type*} [Fintype m]
    (Q : Matrix m m 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) (ρ : Matrix m m ℂ) :
    𝓢'(EuclideanSpace ℝ (Fin n), ℂ) :=
  ∑ i : m, ∑ j : m, ρ j i • Q i j

/-- Definitional expansion of `qjpdOfQJSD`. -/
theorem qjpdOfQJSD_def {n : ℕ} {m : Type*} [Fintype m]
    (Q : Matrix m m 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) (ρ : Matrix m m ℂ) :
    qjpdOfQJSD Q ρ = ∑ i : m, ∑ j : m, ρ j i • Q i j := by rfl

@[simp]
theorem qjpdOfQJSD_apply {n : ℕ} {m : Type*} [Fintype m]
    (Q : Matrix m m 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) (ρ : Matrix m m ℂ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    qjpdOfQJSD Q ρ φ = ∑ i : m, ∑ j : m, ρ j i * Q i j φ := by
  rw [qjpdOfQJSD_def, sum_dist_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sum_dist_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rfl

/-- Quasi-joint-probability distribution `P_ρ` associated directly with a hashed operator `H`. -/
def qjpd {n : ℕ} {m : Type*} [Fintype m]
    (H : EuclideanSpace ℝ (Fin n) → Matrix m m ℂ) (ρ : Matrix m m ℂ) :
    𝓢'(EuclideanSpace ℝ (Fin n), ℂ) :=
  qjpdOfQJSD (qjsd H) ρ

/-- Definitional relation `qjpd H ρ = qjpdOfQJSD (qjsd H) ρ`. -/
theorem qjpd_def {n : ℕ} {m : Type*} [Fintype m]
    (H : EuclideanSpace ℝ (Fin n) → Matrix m m ℂ) (ρ : Matrix m m ℂ) :
    qjpd H ρ = qjpdOfQJSD (qjsd H) ρ := by rfl

/-- Pure-state formula `P_ψ = ⟨ψ | Q | ψ⟩ = ∑_{i,j} conj(ψ_i) ψ_j Q_{ij}` for `ρ = |ψ⟩⟨ψ|`. -/
theorem qjpdOfQJSD_pureState {n : ℕ} {m : Type*} [Fintype m]
    (Q : Matrix m m 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) (ψ : m → ℂ) :
    qjpdOfQJSD Q (Matrix.vecMulVec ψ (star ψ)) =
      ∑ i : m, ∑ j : m, (star (ψ i) * ψ j) • Q i j := by
  rw [qjpdOfQJSD_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Matrix.vecMulVec_apply, mul_comm]

/-- Multivariable quantization `f(A) = ∫ f(a) Q(a) dⁿa` of a Schwartz symbol `f` with respect to a
quasi-joint-spectral distribution `Q`. -/
def quantize {n : ℕ} {m : Type*} (Q : Matrix m m 𝓢'(EuclideanSpace ℝ (Fin n), ℂ))
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) : Matrix m m ℂ :=
  fun i j ↦ Q i j f

@[simp]
theorem quantize_apply {n : ℕ} {m : Type*} (Q : Matrix m m 𝓢'(EuclideanSpace ℝ (Fin n), ℂ))
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (i j : m) :
    quantize Q f i j = Q i j f := by rfl

/-- Duality of quasi-classicalization and quantization: evaluating the quasi-joint-probability
distribution `P_ρ` on a Schwartz observable `f` equals the quantum expectation `Tr[f(A) ρ]`. -/
theorem qjpdOfQJSD_apply_eq_trace_quantize {n : ℕ} {m : Type*} [Fintype m]
    (Q : Matrix m m 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) (ρ : Matrix m m ℂ)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    qjpdOfQJSD Q ρ f = (quantize Q f * ρ).trace := by
  rw [qjpdOfQJSD_apply, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, quantize_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Duality of quasi-classicalization and quantization for a hashed operator `H`. -/
theorem qjpd_apply_eq_trace_quantize {n : ℕ} {m : Type*} [Fintype m]
    (H : EuclideanSpace ℝ (Fin n) → Matrix m m ℂ) (ρ : Matrix m m ℂ)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    qjpd H ρ f = (quantize (qjsd H) f * ρ).trace :=
  qjpdOfQJSD_apply_eq_trace_quantize (qjsd H) ρ f

/-- Any finite matrix-valued linear combination of plane waves `s ↦ ∑_{α ∈ S} exp(-i⟪s, α⟫) M_α`
on a finite state space is an admissible hashed operator. -/
theorem isAdmissibleHashedOp_sum_planeWave {n : ℕ} {m : Type*} [Finite m]
    (S : Finset (EuclideanSpace ℝ (Fin n))) (M : EuclideanSpace ℝ (Fin n) → Matrix m m ℂ) :
    IsAdmissibleHashedOp
      (fun s ↦ ∑ α ∈ S, Complex.exp (-Complex.I * ⟪s, α⟫_ℝ) • M α) := by
  cases nonempty_fintype m
  refine ⟨?_, ∑ α ∈ S, ∑ a : m, ∑ b : m, ‖M α a b‖, fun s i j ↦ ?_⟩
  · fun_prop
  · calc ‖(∑ α ∈ S, Complex.exp (-Complex.I * ⟪s, α⟫_ℝ) • M α) i j‖
        = ‖∑ α ∈ S, Complex.exp (-Complex.I * ⟪s, α⟫_ℝ) * M α i j‖ := by
            simp [Matrix.sum_apply, Matrix.smul_apply]
      _ ≤ ∑ α ∈ S, ‖Complex.exp (-Complex.I * ⟪s, α⟫_ℝ) * M α i j‖ := norm_sum_le S _
      _ = ∑ α ∈ S, ‖M α i j‖ := by
            refine Finset.sum_congr rfl fun α _ ↦ ?_
            have hnorm : ‖Complex.exp (-Complex.I * ⟪s, α⟫_ℝ)‖ = 1 := by
              have heq : -Complex.I * (⟪s, α⟫_ℝ : ℂ) = ↑(-⟪s, α⟫_ℝ) * Complex.I := by
                push_cast; ring
              rw [heq]
              exact Complex.norm_exp_ofReal_mul_I (-⟪s, α⟫_ℝ)
            rw [norm_mul, hnorm, one_mul]
      _ ≤ ∑ α ∈ S, ∑ a : m, ∑ b : m, ‖M α a b‖ := by
            refine Finset.sum_le_sum fun α _ ↦ ?_
            have h1 : ‖M α i j‖ ≤ ∑ b : m, ‖M α i b‖ :=
              Finset.single_le_sum (fun b _ ↦ norm_nonneg _) (Finset.mem_univ j)
            exact h1.trans <|
              Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ norm_nonneg _)
                (Finset.mem_univ i)

/-- Master plane-wave QJSD identity: if `H s = ∑_{α ∈ S} exp(-i⟪s, α⟫) • M α`, then every entry
`qjsd H i j` is the discrete Dirac delta combination `∑_{α ∈ S} M α i j • delta α`. -/
theorem qjsd_eq_sum_delta_of_planeWave_sum {n : ℕ} {m : Type*}
    {H : EuclideanSpace ℝ (Fin n) → Matrix m m ℂ}
    (S : Finset (EuclideanSpace ℝ (Fin n))) (M : EuclideanSpace ℝ (Fin n) → Matrix m m ℂ)
    (hH : ∀ s, H s = ∑ α ∈ S, Complex.exp (-Complex.I * ⟪s, α⟫_ℝ) • M α) (i j : m) :
    qjsd H i j = ∑ α ∈ S, (M α i j : ℂ) • TemperedDistribution.delta α := by
  have heqH : H = fun s ↦ ∑ α ∈ S, Complex.exp (-Complex.I * ⟪s, α⟫_ℝ) • M α := funext hH
  subst heqH
  let coeff : EuclideanSpace ℝ (Fin n) → ℂ := fun α ↦ M α i j
  let g : EuclideanSpace ℝ (Fin n) → ℂ := fun ξ ↦
    (∑ α ∈ S, Complex.exp (-Complex.I * ⟪(2 * Real.pi) • ξ, α⟫_ℝ) • M α) i j
  have hfun : ∀ ξ, g ξ = ∑ α ∈ S, coeff α * TemperedDistribution.planeWave α ξ := fun ξ ↦ by
    simp only [g, coeff, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      TemperedDistribution.planeWave_apply, real_inner_smul_left]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [mul_comm]
    congr 2
    push_cast
    ring
  have hg_mem : MemLp g ⊤ (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
    have hcont : Continuous g := by
      rw [funext hfun]
      have hsum_cont :
          ∀ T : Finset (EuclideanSpace ℝ (Fin n)),
            Continuous fun ξ ↦ ∑ α ∈ T, coeff α * TemperedDistribution.planeWave α ξ := by
        intro T
        induction T using Finset.cons_induction with
        | empty => simp [continuous_const]
        | cons a T _ ih =>
            simp_rw [Finset.sum_cons]
            exact (continuous_const.mul (TemperedDistribution.continuous_planeWave a)).add ih
      exact hsum_cont S
    refine memLp_top_of_bound hcont.aestronglyMeasurable (∑ α ∈ S, ‖coeff α‖)
      (Filter.Eventually.of_forall fun ξ ↦ ?_)
    rw [hfun ξ]
    calc ‖∑ α ∈ S, coeff α * TemperedDistribution.planeWave α ξ‖
        ≤ ∑ α ∈ S, ‖coeff α * TemperedDistribution.planeWave α ξ‖ := norm_sum_le S _
      _ = ∑ α ∈ S, ‖coeff α‖ := Finset.sum_congr rfl fun α _ ↦ by
          rw [norm_mul, TemperedDistribution.norm_planeWave, mul_one]
  have hqjsd :
      qjsd (fun s ↦ ∑ α ∈ S, Complex.exp (-Complex.I * ⟪s, α⟫_ℝ) • M α) i j =
        𝓕⁻ (((hg_mem.toLp g : Lp ℂ ⊤ (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
          𝓢'(EuclideanSpace ℝ (Fin n), ℂ))) := by
    unfold qjsd
    split_ifs with h
    · rfl
    · exact (h hg_mem).elim
  rw [hqjsd]
  let PW : EuclideanSpace ℝ (Fin n) → 𝓢'(EuclideanSpace ℝ (Fin n), ℂ) := fun α ↦
    (((TemperedDistribution.memLp_top_planeWave α).toLp
        (TemperedDistribution.planeWave α) :
      Lp ℂ ⊤ (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
      𝓢'(EuclideanSpace ℝ (Fin n), ℂ))
  have hdist :
      (((hg_mem.toLp g : Lp ℂ ⊤ (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
          𝓢'(EuclideanSpace ℝ (Fin n), ℂ))) =
        ∑ α ∈ S, coeff α • PW α := by
    ext φ
    rw [Lp.toTemperedDistribution_apply, sum_dist_apply]
    have hL :
        ∫ x, φ x • (hg_mem.toLp g : EuclideanSpace ℝ (Fin n) → ℂ) x =
          ∫ x, φ x * ∑ α ∈ S, coeff α * TemperedDistribution.planeWave α x := by
      refine integral_congr_ae ?_
      filter_upwards [hg_mem.coeFn_toLp] with x hx
      rw [smul_eq_mul, hx, hfun x]
    rw [hL]
    simp_rw [Finset.mul_sum]
    have hint_term (α : EuclideanSpace ℝ (Fin n)) :
        Integrable (fun x ↦ φ x * (coeff α * TemperedDistribution.planeWave α x)) volume := by
      have hmeas : AEStronglyMeasurable
          (fun x ↦ coeff α * TemperedDistribution.planeWave α x) volume :=
        (continuous_const.mul (TemperedDistribution.continuous_planeWave α)).aestronglyMeasurable
      have hbnd : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
          ‖coeff α * TemperedDistribution.planeWave α x‖ ≤ ‖coeff α‖ :=
        Filter.Eventually.of_forall fun x ↦ by
          rw [norm_mul, TemperedDistribution.norm_planeWave, mul_one]
      simpa only [mul_comm (φ _)] using φ.integrable.bdd_mul hmeas hbnd
    have hint_sum :
        ∀ T : Finset (EuclideanSpace ℝ (Fin n)),
          Integrable (fun x ↦ ∑ α ∈ T, φ x * (coeff α * TemperedDistribution.planeWave α x))
            volume ∧
            (∫ x, ∑ α ∈ T, φ x * (coeff α * TemperedDistribution.planeWave α x)) =
              ∑ α ∈ T, ∫ x, φ x * (coeff α * TemperedDistribution.planeWave α x) := by
      intro T
      induction T using Finset.cons_induction with
      | empty => simp
      | cons a T _ ih =>
          simp_rw [Finset.sum_cons]
          exact ⟨(hint_term a).add ih.1, by rw [integral_add (hint_term a) ih.1, ih.2]⟩
    rw [(hint_sum S).2]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp only [PW, smul_apply, Lp.toTemperedDistribution_apply, smul_eq_mul]
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [(TemperedDistribution.memLp_top_planeWave α).coeFn_toLp] with x hx
    rw [hx]
    ring
  rw [hdist]
  have hfinv_add (u v : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) : 𝓕⁻ (u + v) = 𝓕⁻ u + 𝓕⁻ v := by
    ext φ; simp [TemperedDistribution.fourierInv_apply]
  have hfinv_smul (c : ℂ) (u : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) : 𝓕⁻ (c • u) = c • 𝓕⁻ u := by
    ext φ; simp [TemperedDistribution.fourierInv_apply]
  have hmap_sum :
      ∀ T : Finset (EuclideanSpace ℝ (Fin n)),
        𝓕⁻ (∑ α ∈ T, coeff α • PW α) = ∑ α ∈ T, coeff α • TemperedDistribution.delta α := by
    intro T
    induction T using Finset.cons_induction with
    | empty => ext φ; simp
    | cons a T _ ih =>
        rw [Finset.sum_cons, Finset.sum_cons, hfinv_add, hfinv_smul, ih]
        simp [PW, TemperedDistribution.fourierInv_toLp_top_planeWave]
  exact hmap_sum S

/-- Master plane-wave QJPD identity: if `H s = ∑_{α ∈ S} exp(-i⟪s, α⟫) • M α`, then
`qjpd H ρ = ∑_{α ∈ S} Tr[M α * ρ] • delta α`. -/
theorem qjpd_eq_sum_delta_of_planeWave_sum {n : ℕ} {m : Type*} [Fintype m]
    {H : EuclideanSpace ℝ (Fin n) → Matrix m m ℂ}
    (S : Finset (EuclideanSpace ℝ (Fin n))) (M : EuclideanSpace ℝ (Fin n) → Matrix m m ℂ)
    (hH : ∀ s, H s = ∑ α ∈ S, Complex.exp (-Complex.I * ⟪s, α⟫_ℝ) • M α)
    (ρ : Matrix m m ℂ) :
    qjpd H ρ = ∑ α ∈ S, (M α * ρ).trace • TemperedDistribution.delta α := by
  rw [qjpd_def, qjpdOfQJSD_def]
  simp_rw [qjsd_eq_sum_delta_of_planeWave_sum S M hH, Finset.smul_sum]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext j
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  simp_rw [smul_smul, ← Finset.sum_smul]
  congr 1
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

end GeneralFramework

end Papers.arxiv_2309_06836
